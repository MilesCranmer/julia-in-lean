import JuliaLean.Compiler.src.ssair.IncrementalCompact

/-!
Checks on IR for the properties of `IncrementalCompact`, all as `Bool` functions that a kernel can
evaluate. They do not use the model of the code they check: reachability and dominance are plain
graph searches here.

* `wellFormed`: the checks of `verify_ir` (`Compiler/src/ssair/verify.jl`) for the statements of
  `IRCode.lean`, and that no operand names a statement that is `nothing`.
* `trace`: what a run of the IR does. Calls are not interpreted, so a value is a term.
* `exact`: the use counts of a `Compact` are the uses that its statements have.
-/

namespace JuliaLean.Proofs.Compiler.src.ssair.IncrementalCompact

open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR JuliaLean.Compiler.Optimize

/-- Entry `i` of a list, from 1. -/
def nth {α : Type} (xs : List α) (i : Int) (d : α) : α := if i ≤ 0 then d else xs.getD (i.toNat - 1) d

def ids (n : Nat) : List Int := (List.range n).map fun (i : Nat) => (i : Int) + 1

/-! ## Graphs -/

/-- The blocks that `n` rounds of following `succs` reach from `seen`. -/
def spread (succs : List (List Int)) : Nat → List Int → List Int
  | 0, seen => seen
  | n + 1, seen => spread succs n (seen.foldl (fun acc b =>
      (nth succs b []).foldl (fun acc s => if acc.contains s then acc else s :: acc) acc) seen)

/-- The blocks that are reachable from block 1. -/
def live (succs : List (List Int)) : List Int := spread succs succs.length [1]

/-- Every path from block 1 to `b` goes through `d`. -/
def dom (succs : List (List Int)) (d b : Int) : Bool :=
  d == b || d == 1 || !(spread (succs.zipIdx.map fun (s, i) => if (i : Int) + 1 == d then [] else s)
    succs.length [1]).contains b

def succLists (cfg : SCFG) : List (List Int) := cfg.blocks.toList.map (·.succs.toList)

/-! ## `verify_ir` -/

/-- `preds` and `succs` describe the same edges, and the ranges cover the statements in order. -/
def cfgOK (ir : IRCode) : Bool :=
  let bs := ir.cfg.blocks.toList
  let n := bs.length
  let bid := ids n
  let inRange := fun (b : Int) => 1 ≤ b && b ≤ n
  (bs.zip bid).all (fun (b, i) =>
    b.preds.toList.all (fun p => p == 0 || inRange p && (nth bs p default).succs.count i == b.preds.count p) &&
    b.succs.toList.all (fun s => inRange s && (nth bs s default).preds.count i == b.succs.count s) &&
    b.first ≤ b.last && b.first == (if i == 1 then 1 else (nth bs (i - 1) default).last + 1)) &&
  (nth bs n default).last == ir.stmts.size &&
  ir.cfg.index.toList == (bs.drop 1).map (·.first)

/-- The successors that a terminator asks for, `none` for a statement that throws. -/
def terminatorOK (b : Int) (succs : List Int) (i : Inst) : Bool :=
  match i.stmt with
  | .ret _ => succs.isEmpty
  | .goto l => succs == [l]
  | .gotoifnot _ d => d != b + 1 && (succs == [d, b + 1] || succs == [b + 1, d])
  | .enter d _ => if d == 0 then succs == [b + 1] else succs == [d, b + 1] || succs == [b + 1, d]
  | _ => succs == [b + 1] || (succs.isEmpty && i.ty == .bottom)

/-- `check_op`: the definition of an operand comes before the use on every path. It must also be a
statement that has a value, so not `nothing`. -/
def opOK (ir : IRCode) (succs : List (List Int)) (blockOf : Int → Int) (useBB useIdx : Int) : Opnd → Bool
  | .ssa id =>
    1 ≤ id && id ≤ ir.stmts.size &&
    (let d := blockOf id
     if d == useBB then id < useIdx else dom succs d useBB) &&
    match (nth ir.stmts.toList id default).stmt with
    | .goto _ | .gotoifnot .. | .ret _ => false
    | s => !s.isNothing
  | .old _ | .new _ => false
  | .arg n => 1 ≤ n && n ≤ ir.argtypes.size
  | .lit _ => true

/-- The checks of `verify_ir(ir)`. Like there, statements in unreachable blocks can be anything. -/
def wellFormed (ir : IRCode) : Bool :=
  let bs := ir.cfg.blocks.toList
  let bid := ids bs.length
  let succs := succLists ir.cfg
  let alive := live succs
  let blockOf := fun (i : Int) => (((bs.zip bid).find? fun (b, _) => b.first ≤ i && i ≤ b.last).map (·.2)).getD 0
  ir.newNodes.isEmpty && cfgOK ir &&
  (bs.zip bid).all fun (b, k) => !alive.contains k ||
    (let insts := (ir.stmts.toList.zip (ids ir.stmts.size)).filter fun (_, i) => b.first ≤ i && i ≤ b.last
     terminatorOK k b.succs.toList (nth ir.stmts.toList b.last default) &&
     (insts.dropWhile fun (i, _) => i.stmt.isValidPhiblock && !i.stmt.isTerminator).all (fun (i, _) => !i.stmt.isPhi) &&
     insts.all fun (inst, i) => match inst.stmt with
       | .phi edges values =>
         edges.length == values.length &&
         edges.all (fun e => edges.count e == 1 &&
           if e == 0 then k == 1 else b.preds.contains e) &&
         (edges.zip values).all (fun (e, v) => match v with
           | none => true
           | some v => e == 0 || !alive.contains e ||
             opOK ir succs blockOf e ((nth bs e default).last + 1) v)
       | s => (!s.isTerminator || i == b.last) && s.ops.all (opOK ir succs blockOf k i))

/-! ## Running IR -/

/-- A value, as the tokens of a term in prefix form. -/
abbrev Val := List Int

def litVal : Lit → Val
  | .nothing => [0]
  | .bool false => [1, 0]
  | .bool true => [1, 1]
  | .int n => [2, n]
  | .big n => [3, n]
  | .pr a b => 10 :: litVal a ++ litVal b
  | .pr1 a => 11 :: litVal a
  | .token u => [12, if u then 1 else 0]

/-- `undef` is an unassigned φ value, and `missing` is a φ-node without an entry for the edge. -/
def undefVal : Val := [4]
def missingVal : Val := [5]

/-- What a run does: calls that must stay, with the values of their arguments, and how it ends. -/
inductive Event where
  | call (f : Int) (args : List Val)
  | ret (v : Val)
  | unreachable
  | throws
  /-- The branch decisions or the steps of the check are used up. -/
  | cut
  deriving DecidableEq, Repr

abbrev Env := List (Int × Val)

/-- The value of a statement or argument. One whose type is `Const(v)` has the value `v`. -/
def constVal (t : Ty) (v : Val) : Val := match t with | .const l => litVal l | _ => v

def evalOp (ir : IRCode) (env : Env) : Opnd → Val
  | .ssa id => (env.lookup id).getD [6, id]
  | .arg n => constVal (nth ir.argtypes.toList n .any) [7, n]
  | .lit l => litVal l
  | .old id | .new id => [8, id]

/-- The statements of a block with their numbers, and with the new nodes at their places: φ-nodes
first among the nodes at one place, then the older one first. -/
def blockItems (ir : IRCode) (b : SBlock) : List (Int × Inst) :=
  let nn := ir.newNodes.toList.zip (ids ir.newNodes.size)
  let at_ := fun (i : Int) (after : Bool) =>
    let here := (nn.filter fun (n, _) => n.info.pos == i && n.info.attachAfter == after).map
      fun (n, k) => ((ir.stmts.size : Int) + k, n.inst)
    here.filter (·.2.stmt.isPhi) ++ here.filter (!·.2.stmt.isPhi)
  ((ir.stmts.toList.zip (ids ir.stmts.size)).filter fun (_, i) => b.first ≤ i && i ≤ b.last).flatMap
    fun (inst, i) => at_ i false ++ [(i, inst)] ++ at_ i true

/-- Where control goes after a statement. -/
inductive Next where
  | step (v : Val) (events : List Event)
  | jump (b : Int)
  | stop (e : Event)

/-- One statement that is not a φ-node. `d?` is the next decision, for a condition that is not a
constant. The `Bool` says whether it was used. -/
def execStmt (ir : IRCode) (env : Env) (b : Int) (i : Inst) (d? : Option Bool) : Next × Bool :=
  let ev := evalOp ir env
  match i.stmt with
  | .val v => (.step (constVal i.ty (ev v)) [], false)
  | .pi v _ => (.step (constVal i.ty (ev v)) [], false)
  | .expr f args =>
    let args := args.map ev
    let e := if hasFlag i.flag IR_FLAGS_REMOVABLE then [] else [Event.call f args]
    (.step (constVal i.ty ([9, f, args.length] ++ args.flatMap id)) e, false)
  | .goto l => (.jump l, false)
  | .gotoifnot c l => match ev c with
    | [1, 0] => (.jump l, false)
    | [1, 1] => (.jump (b + 1), false)
    | _ => match d? with
      | some true => (.jump (b + 1), true)
      | some false => (.jump l, true)
      | none => (.stop .cut, true)
  | .throwUndefIfNot c =>
    if hasFlag i.flag IR_FLAGS_REMOVABLE then (.step (constVal i.ty [0]) [], false) else
    match ev c, d? with
    | [1, 1], _ => (.step (constVal i.ty [0]) [], false)
    | [1, 0], _ => (.stop .throws, false)
    | _, some true => (.step (constVal i.ty [0]) [], true)
    | _, some false => (.stop .throws, true)
    | _, none => (.stop .cut, true)
  | .ret (some v) => (.stop (.ret (ev v)), false)
  | .ret none => (.stop .unreachable, false)
  -- Nothing throws into a catch block here, so these do nothing.
  | .enter .. | .leave _ | .upsilon _ => (.step [0] [], false)
  | .phic _ | .phi .. => (.step missingVal [], false)

/-- The statements after the φ-nodes. Gives the events in reverse. -/
def execItems (ir : IRCode) (b : Int) : List (Int × Inst) → Env → List Bool → List Event →
    Option Int × Env × List Bool × List Event
  | [], env, ds, tr => (some (b + 1), env, ds, tr)
  | (k, i) :: rest, env, ds, tr =>
    let (r, used) := execStmt ir env b i ds.head?
    let ds := if used then ds.drop 1 else ds
    match r with
    | .jump b => (some b, env, ds, tr)
    | .stop e => (none, env, ds, e :: tr)
    | .step v es =>
      let tr := es ++ tr
      if i.ty == .bottom then (none, env, ds, .throws :: tr)
      else execItems ir b rest ((k, v) :: env) ds tr

/-- Runs `n` blocks from block `b`, which is entered from block `p` (0 for the function entry). -/
def execBlocks (ir : IRCode) : Nat → Int → Int → Env → List Bool → List Event → List Event
  | 0, _, _, _, _, tr => .cut :: tr
  | n + 1, p, b, env, ds, tr =>
    let items := blockItems ir (nth ir.cfg.blocks.toList b default)
    let phis := items.takeWhile fun (_, i) => i.stmt.isPhi || i.stmt.isNothing
    let vals := phis.filterMap fun (k, i) => match i.stmt with
      | .phi edges values => some (k, constVal i.ty (match (edges.zip values).lookup p with
          | some (some v) => evalOp ir env v
          | some none => undefVal
          | none => missingVal))
      | _ => none
    match execItems ir b (items.drop phis.length) (vals ++ env) ds tr with
    | (none, _, _, tr) => tr
    | (some b', env, ds, tr) => execBlocks ir n b b' env ds tr

/-- What a run of at most `n` blocks does, with the decisions `ds` for the branches. -/
def trace (ir : IRCode) (n : Nat) (ds : List Bool) : List Event := (execBlocks ir n 0 1 [] ds []).reverse

/-- All lists of `n` decisions. -/
def decisions : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (decisions n).flatMap fun ds => [true :: ds, false :: ds]

/-- `a` and `b` do the same for every list of `n` decisions, for `steps` blocks. Compaction keeps
the blocks that run, so the number of blocks is the same on both sides. -/
def sameRuns (n steps : Nat) (a b : IRCode) : Bool :=
  (decisions n).all fun ds => trace a steps ds == trace b steps ds

/-- Every definition comes before its uses in the order of the statements, except for uses in
φ-nodes. `domsort_ssa!` orders blocks like this, and compaction needs it: it renames a statement
when it passes it. `verify_ir` does not check it. -/
def ordered (ir : IRCode) : Bool :=
  (ir.stmts.toList.zip (ids ir.stmts.size)).all fun (i, k) => match i.stmt with
    | .phi .. | .phic _ => true
    | s => s.ops.all fun v => match v with | .ssa id => id < k | _ => true

/-! ## IR without new nodes -/

/-- The IR with its new nodes put at their places, and nothing else changed. -/
def flatten (ir : IRCode) : IRCode :=
  let blocks := ir.cfg.blocks.toList.map fun b => (b, blockItems ir b)
  let order := blocks.flatMap fun (_, items) => items.map (·.1)
  let new := fun (id : Int) => ((order.findIdx (· == id) : Nat) : Int) + 1
  let fix := fun (v : Opnd) => match v with | .ssa id => Opnd.ssa (new id) | v => v
  let (cfg, _) := blocks.foldl (init := (([] : List SBlock), (1 : Int))) fun (acc, first) (b, items) =>
    (acc ++ [{ b with first, last := first + items.length - 1 }], first + items.length)
  { ir with
    stmts := (blocks.flatMap fun (_, items) => items.map fun (_, i) =>
      { i with stmt := (i.stmt.mapOps (m := Id) fix) }).toArray
    cfg := ⟨cfg.toArray, ((cfg.drop 1).map (·.first)).toArray⟩, newNodes := #[] }

/-! ## Use counts -/

/-- How often the statements use `v`. -/
def usesIn (stmts : List IR.Stmt) (v : Opnd) : Int := (stmts.map fun s => s.ops.count v).sum

/-- The statements that `compact` has so far, and its new nodes. -/
def compacted (c : Compact) : List IR.Stmt :=
  (c.result.toList.take (c.resultIdx - 1).toNat).filterMap (·.map (·.stmt)) ++
    c.newNewNodes.toList.map (·.inst.stmt)

/-- `used_ssas` and `new_new_used_ssas` are the numbers of uses. -/
def exact (c : Compact) : Bool :=
  let stmts := compacted c
  (c.usedSsas.toList.zip (ids c.usedSsas.size)).all (fun (n, i) => n == usesIn stmts (.ssa i)) &&
  (c.newNewUsedSsas.toList.zip (ids c.newNewUsedSsas.size)).all fun (n, i) => n == usesIn stmts (.new (-i))

/-- Runs `compact!` and says whether the counts were exact after every step and after `finish`. -/
def runExact (ir : IRCode) (allow : Bool) : JM (Bool × IRCode) := do
  let c ← Compact.new ir allow
  let rec go : Nat → Bool → CM Bool
    | 0, _ => throw "outOfBudget"
    | fuel + 1, ok => do
      match ← next with
      | none => return ok
      | some _ => go fuel (ok && exact (← get))
  let (ok, c) ← (go c.iterFuel true).run c
  let (ir, c) ← finish.run c
  return (ok && exact c, ir)

end JuliaLean.Proofs.Compiler.src.ssair.IncrementalCompact
