import JuliaLean.Proofs.Compiler.src.ssair.IncrementalCompact.Checks

/-!
The IR of the bounded checks. `ends n` are the ways in which `n` blocks can end, and `mkIR` fills
the blocks with statements that show what compaction does to values: every block with a
predecessor starts with a φ-node, then comes a call that must stay and that uses the φ-node, a
call that can be deleted if nothing uses it, and the terminator.
-/

namespace JuliaLean.Proofs.Compiler.src.ssair.IncrementalCompact

open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR JuliaLean.Compiler.Optimize

/-- How a block ends. The condition of a branch is `none` if it is not known. -/
inductive End where
  | ret
  | goto (t : Int)
  | branch (c : Option Bool) (t : Int)
  deriving Repr, DecidableEq

/-- The ends of block `b` of `n` blocks, with jumps to the blocks from `lo` on. -/
def endsOf (n : Nat) (lo b : Int) : List End :=
  let targets := (ids n).filter (lo ≤ ·)
  .ret :: targets.map .goto ++ if b == n then [] else
    (targets.filter (· != b + 1)).flatMap fun t =>
      [.branch none t, .branch (some true) t, .branch (some false) t]

/-- Every choice of one entry of each list. -/
def choices {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: rest => xs.flatMap fun x => (choices rest).map (x :: ·)

/-- All ways in which `n` blocks can end, with jumps to the blocks from `lo` on. -/
def ends (n : Nat) (lo : Int) : List (List End) := choices ((ids n).map (endsOf n lo))

/-- Where the φ-nodes take a value from predecessor `p`: from the deletable call in `p`, or from
the one in block 1. -/
inductive Source where
  | pred
  | entry
  deriving DecidableEq

def mkIR (src : Source) (es : List End) : IRCode :=
  let n := es.length
  let bs := (ids n).zip es
  let succs := bs.map fun (b, e) => match e with
    | .ret => []
    | .goto t => [t]
    | .branch _ t => [t, b + 1]
  let preds := fun (b : Int) => (if b == 1 then [0] else []) ++
    ((ids n).zip succs).flatMap fun (p, s) => if s.contains b then [p] else []
  let hasPhi := fun b => !(preds b).isEmpty && preds b != [0]
  let size := fun b => if hasPhi b then (4 : Int) else 3
  let first := fun (b : Int) => ((ids n).filter (· < b)).foldl (fun a p => a + size p) 1
  let last := fun b => first b + size b - 1
  let stmts := bs.flatMap fun (b, e) =>
    let phi := first b
    let v := if hasPhi b then Opnd.ssa phi else .arg 3
    let value := fun (p : Int) =>
      if p == 0 then some (Opnd.lit (.int 0)) else some (.ssa (last (if src == .pred then p else 1) - 1))
    (if hasPhi b then [⟨.phi (preds b) ((preds b).map value), .any, 0, 0⟩] else []) ++
    [⟨.expr 10 [v], .any, 0, 0⟩, ⟨.expr 20 [v], .any, IR_FLAGS_REMOVABLE, 0⟩,
     ⟨match e with
      | .ret => .ret (some v)
      | .goto t => .goto t
      | .branch c t => .gotoifnot (match c with | some c => .lit (.bool c) | none => .arg 2) t, .any, 0, 0⟩]
  { stmts := stmts.toArray, argtypes := #[.any, .bool, .int]
    cfg := ⟨(bs.zip succs).toArray.map fun ((b, _), s) => ⟨first b, last b, (preds b).toArray, s.toArray⟩,
            ((ids n).drop 1).toArray.map first⟩ }

/-! ## New nodes -/

/-- `ir` with a new call at statement `k`, before or after it. The call uses what the first call
of the block uses, and the `return` of the block uses the new call. -/
def withNew (ir : IRCode) (k : Int) (after : Bool) : IRCode :=
  let stmts := ir.stmts.toList.zip (ids ir.stmts.size)
  match ir.cfg.blocks.toList.find? fun b => b.first ≤ k && k ≤ b.last with
  | none => ir
  | some b =>
    let inBlock := stmts.filter fun (_, j) => b.first ≤ j && j ≤ b.last
    let args := (inBlock.findSome? fun (i, _) => match i.stmt with
      | .expr _ vs => some vs | _ => none).getD []
    let new := Opnd.ssa (ir.stmts.size + 1)
    { ir with
      stmts := (stmts.map fun (i, j) => match i.stmt with
        | .ret _ => if j == b.last then { i with stmt := .ret (some new) } else i
        | _ => i).toArray
      newNodes := #[⟨⟨.expr 30 args, .any, 0, 0⟩, ⟨k, after⟩⟩] }

/-- Every valid place for one new node. -/
def withNews (ir : IRCode) : List IRCode :=
  ((ids ir.stmts.size).flatMap fun k => [withNew ir k false, withNew ir k true]).filter fun ir =>
    wellFormed (flatten ir) && ordered (flatten ir)

/-! ## What is checked -/

/-- `p` holds for what `x` returns, and `x` does not throw. -/
def okAnd {α : Type} (x : JM α) (p : α → Bool) : Bool :=
  match x with | .ok a => p a | .error _ => false

/-- `compact!` without CFG transforms: the counts are exact after every step, the result is well
formed without new nodes, it does the same as `ir`, and the edges are the same. -/
def plainOK (ir : IRCode) : Bool :=
  okAnd (runExact ir false) fun (counts, out) =>
    counts && out.newNodes.isEmpty && wellFormed out && sameRuns 2 4 ir out &&
      succLists out.cfg == succLists ir.cfg

/-- A second `compact!` changes nothing. -/
def twiceOK (ir : IRCode) : Bool :=
  okAnd (compact! ir) fun a => okAnd (compact! a) fun b =>
    decide (a.stmts.toList = b.stmts.toList) && succLists a.cfg == succLists b.cfg

/-- `compact!` with CFG transforms gives well formed IR that does the same as `ir`. -/
def transformOK (ir : IRCode) : Bool :=
  okAnd (compact! ir true) fun out =>
    out.newNodes.isEmpty && wellFormed out && sameRuns 2 4 ir out

/-- The use counts are exact after every step of `compact!` with CFG transforms. -/
def transformExact (ir : IRCode) : Bool := okAnd (runExact ir true) (·.1)

/-- The edges that must be left after `compact!` with CFG transforms: the branches with a known
condition keep one edge, and a block that is then unreachable loses its edges. Blocks that were
unreachable before are gone, and the other blocks keep their order. -/
def foldEdges (es : List End) : List (List Int) :=
  let blocks := (ids es.length).zip es
  let before := blocks.map fun (b, e) => match e with
    | .ret => []
    | .goto t => [t]
    | .branch _ t => [t, b + 1]
  let folded := blocks.map fun (b, e) => match e with
    | .ret => []
    | .goto t => [t]
    | .branch none t => [t, b + 1]
    | .branch (some true) _ => [b + 1]
    | .branch (some false) t => [t]
  let kept := live before
  ((ids es.length).zip folded).filterMap fun (b, s) =>
    if !kept.contains b then none
    else if (live folded).contains b then some (s.map fun t => (kept.countP (· ≤ t) : Nat))
    else some []

/-- `compact!` with CFG transforms loses and invents no edge. -/
def edgesOK (es : List End) : Bool :=
  okAnd (compact! (mkIR .pred es) true) fun out => succLists out.cfg == foldEdges es

/-- An unreachable block has two edges to the same unreachable block, so `kill_edge!` can come to
it twice. -/
def deadTwice (es : List End) : Bool :=
  match compact! (mkIR .pred es) true with
  | .error e => e == "julia:BoundsError"
  | .ok _ => false

end JuliaLean.Proofs.Compiler.src.ssair.IncrementalCompact
