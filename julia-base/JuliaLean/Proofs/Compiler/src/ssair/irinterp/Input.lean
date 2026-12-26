import JuliaLean.Compiler.src.ssair.irinterp

/-!
Which `IRCode` is well formed, as a check that evaluates. The counterexamples of
`JuliaLean/Proofs/Compiler/src/ssair/irinterp/Refuted.lean` satisfy it, so that they are not about
broken input.
-/

namespace JuliaLean.Proofs.Compiler.src.ssair.irinterp

open JuliaLean.Compiler.Optimize hiding Stmt
open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR JuliaLean.Compiler.ssair.irinterp

/-- The type that `reprocess_instruction!` computes for a statement, from the types of its operands
in `ir`. `none` for a statement that has no such type. -/
def evalStmt (I : Interp) (ir : IRCode) : Stmt → JM (Option Ty)
  | .expr f args => do return some (← I.call f (← args.mapM ir.argextype)).1
  | .phi _ values => some <$> evalPhi I ir .bottom values
  | .upsilon (some v) => some <$> ir.argextype v
  | .pi v typ => do return some (I.tmeet (← ir.argextype v) (Ty.widenconst typ))
  | .val v => if (Stmt.val v).isNothing then pure none else some <$> ir.argextype v
  | _ => pure none

def isOk : JM Bool → Bool
  | .ok b => b
  | .error _ => false

def sameElems (a b : List Int) : Bool := a.all b.contains && b.all a.contains

/-- Block `bb` starts after the block before it, ends in the last statement or before the next
block, and has the edges of its last statement and no others. Its predecessor list has a 0 when it
is block 1 or a `catch` block. -/
def blockOk (ir : IRCode) (bb : Int) : JM Bool := do
  let blocks := ir.cfg.blocks
  let b ← aget blocks bb
  let start ← if bb == 1 then pure 1 else (·.last + 1) <$> aget blocks (bb - 1)
  let term := (← ir.get b.last).stmt
  let blockIds := irange 1 blocks.size
  let preds ← blockIds.filterM fun p => return (← aget blocks p).succs.contains bb
  let isCatch ← blockIds.anyM fun p => do
    return match (← ir.get (← aget blocks p).last).stmt with
      | .enter dest _ => dest == bb
      | _ => false
  let inner ← (irange b.first (b.last - 1)).allM fun i => return !(← ir.get i).stmt.isTerminator
  let next ← if bb == blocks.size then pure true
    else (fun i => i == b.last + 1) <$> aget ir.cfg.index bb
  return b.first == start && b.first ≤ b.last && (bb != blocks.size || b.last == ir.stmts.size) &&
    next && inner && (termSuccs term bb).all blockIds.contains && sameElems b.succs.toList (termSuccs term bb) &&
    b.succs.toList.Nodup && b.preds.toList.Nodup &&
    sameElems b.preds.toList (if bb == 1 || isCatch then 0 :: preds else preds)

/-- The value `d` is computed before control leaves block `use` (`atEnd`), or before statement `idx`
of that block. -/
def defReaches (ir : IRCode) (dt : GenericDomTree) (d use : Int) (idx : Option Int) : JM Bool := do
  if !(1 ≤ d && d ≤ ir.stmts.size) then return false
  let db ← ir.blockForInst d
  if db == use then return match idx with
    | some i => d < i
    | none => true
  dominates dt db use

/-- Operands exist and are computed before their use. A φ-node is at the start of its block, and
has one value for each predecessor. The type of the statement is no narrower than what abstract
interpretation gives. -/
def stmtOk (I : Interp) (ir : IRCode) (dt : GenericDomTree) (idx : Int) : JM Bool := do
  let bb ← ir.blockForInst idx
  let inst ← ir.get idx
  let b ← aget ir.cfg.blocks bb
  let opOk (use : Int) (at_ : Option Int) : Opnd → JM Bool
    | .ssa d => defReaches ir dt d use at_
    | .arg n => pure (1 ≤ n && n ≤ ir.argtypes.size)
    | .lit _ => pure true
    | _ => pure false
  let opsOk ← match inst.stmt with
    | .phi edges values => do
      let first ← (irange b.first (idx - 1)).allM fun i => return (← ir.get i).stmt.isPhi
      let vals ← (edges.zip values).allM fun (e, v) => match v with
        | some v => opOk e none v
        | none => pure false
      pure (first && vals && edges.length == values.length && edges.Nodup &&
        sameElems edges (b.preds.toList.filter (· != 0)))
    | stmt => stmt.ops.allM (opOk bb (some idx))
  let tyOk := match ← evalStmt I ir inst.stmt with
    | some rt => I.le rt inst.ty
    | none => true
  return opsOk && tyOk

def irOk (I : Interp) (ir : IRCode) : Bool := isOk do
  let dt ← constructDomtree ir.cfg.domBlocks
  return ir.newNodes.isEmpty && !ir.cfg.blocks.isEmpty &&
    ir.cfg.index.size + 1 == ir.cfg.blocks.size &&
    (← (irange 1 ir.cfg.blocks.size).allM (blockOk ir)) &&
    (← (irange 1 ir.stmts.size).allM (stmtOk I ir dt))

/-- Well-formed IR, and argument types that are no wider than those it was inferred with. -/
def inputOk (I : Interp) (ir : IRCode) (given : Array Ty) : Bool :=
  irOk I ir && given.size == ir.argtypes.size &&
    (given.toList.zip ir.argtypes.toList).all fun (g, a) => I.le g a

/-- Semi-concrete evaluation of `ir` with the argument types `given`. -/
def run (I : Interp) (fuel : Nat) (ir : IRCode) (given : Array Ty) : JM Result := do
  irAbstractConstantPropagation I fuel (← IRSV.new I ir given)

end JuliaLean.Proofs.Compiler.src.ssair.irinterp
