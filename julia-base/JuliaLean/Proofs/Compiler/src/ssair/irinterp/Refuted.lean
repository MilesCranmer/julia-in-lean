import JuliaLean.Proofs.Compiler.src.ssair.irinterp.Input

/-!
What `Compiler/src/ssair/irinterp.jl` should do and does not: end, throw no internal error, handle
every expression, reach a fixpoint, and visit a block once. Each counterexample is well-formed IR
(`inputOk`) with narrower argument types, and `smallInterp` as the interpreter.
-/

namespace JuliaLean.Proofs.Compiler.src.ssair.irinterp

open JuliaLean.Compiler.Optimize hiding Stmt
open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR JuliaLean.Compiler.ssair.irinterp
open JuliaLean.Compiler.inferencestate

/-- Semi-concrete evaluation ends: some number of steps of phase 2 is enough. -/
def Terminates : Prop :=
  ∀ ir given, inputOk smallInterp ir given = true → ∃ fuel, run smallInterp fuel ir given ≠ outOfBudget

/-- Semi-concrete evaluation throws no Julia error. -/
def NeverThrows : Prop :=
  ∀ ir given fuel e, inputOk smallInterp ir given = true → run smallInterp fuel ir given = .error e →
    e = "outOfBudget"

/-- `reprocess_instruction!` handles every head of an `Expr` that optimized IR can have
(`is_relevant_expr`, Compiler/src/ssair/ir.jl:675-683). -/
def HandlesHeads : Prop := ∀ head, isRelevantHead head = true → headAction head ≠ .error

/-- The result is a fixpoint: abstract interpretation of any statement that is left, with the types
of the result, does not give a narrower type than the one it has. Statements in blocks that have no
predecessors do not count. -/
def Fixpoint : Prop :=
  ∀ ir given fuel r, inputOk smallInterp ir given = true → run smallInterp fuel ir given = .ok r →
    ∀ idx inst bb b rt, r.sv.ir.get idx = .ok inst → r.sv.ir.blockForInst idx = .ok bb →
      aget r.sv.ir.cfg.blocks bb = .ok b → b.preds ≠ #[] →
      evalStmt smallInterp r.sv.ir inst.stmt = .ok (some rt) → leTy inst.ty rt = true

/-- `scan!` over an IR that does not change, with a list of the blocks in the order of the visits. -/
def visits (ir : IRCode) (forwardsOnly : Bool) : JM (Bool × List Int) := do
  let (completed, _, blocks) ← scan (fun _ => ir)
    (fun idx lstmt bb (blocks : List Int) =>
      pure (some true, if idx == lstmt then blocks ++ [bb] else blocks))
    forwardsOnly (scanFuel ir) (BBScanner.new ir.cfg.blocks.size) []
  return (completed, blocks)

/-- `scan!` visits a block at most once. `populate_def_use_map!` needs it: it writes every use that
it sees into the space of the uses that were counted. -/
def ScanOnce : Prop :=
  ∀ ir completed blocks, irOk smallInterp ir = true → visits ir false = .ok (completed, blocks) →
    blocks.Nodup

/-! ## Counterexamples -/

section
private def blk (first last : Int) (preds succs : List Int) : SBlock :=
  ⟨first, last, preds.toArray, succs.toArray⟩
private def mkIR (stmts : List (Stmt × Ty × UInt32)) (argtypes : List Ty) (blocks : List SBlock) : IRCode :=
  { stmts := (stmts.map fun (s, t, f) => ⟨s, t, f, 0⟩).toArray, argtypes := argtypes.toArray
    cfg := ⟨blocks.toArray, (blocks.tail.map (·.first)).toArray⟩ }
/-- The flags of a statement without effects. -/
private def pureFlags : UInt32 := IR_FLAGS_REMOVABLE ||| IR_FLAG_NOUB

/-- Two loops. The second sets `a = n` in each iteration when argument 3 is true. Without the edge
4 -> 6 each of the φ-nodes 4 and 7 is the constant 3, and each puts the other one on the worklist. -/
def twoLoops : IRCode := mkIR
  [(.nothing, .nothing, pureFlags),
   (.gotoifnot (.arg 1) 2, .any, 0),
   (.nothing, .nothing, pureFlags),
   (.phi [3, 6] [some (.arg 2), some (.ssa 7)], .int, pureFlags),
   (.gotoifnot (.arg 3) 6, .any, 0),
   (.nothing, .nothing, pureFlags),
   (.phi [4, 5] [some (.ssa 4), some (.arg 2)], .int, pureFlags),
   (.gotoifnot (.arg 1) 4, .any, 0),
   (.ret (some (.ssa 7)), .any, 0)]
  [.bool, .int, .bool]
  [blk 1 1 [0] [2], blk 2 2 [1, 2] [2, 3], blk 3 3 [2] [4], blk 4 5 [3, 6] [6, 5], blk 6 6 [4] [6],
   blk 7 8 [4, 5] [4, 7], blk 9 9 [6] []]
def twoLoopsArgs : Array Ty := #[.bool, .const (.int 3), .const (.bool true)]

/-- A loop, and then a `try` that is skipped because argument 2 is false. The `catch` block, block 7,
returns. -/
def skippedTry : IRCode := mkIR
  [(.nothing, .nothing, pureFlags),
   (.gotoifnot (.arg 1) 2, .any, 0),
   (.gotoifnot (.arg 2) 8, .any, 0),
   (.enter 7 none, .any, 0),
   (.leave [.ssa 4], .any, 0),
   (.goto 8, .any, 0),
   (.ret (some (.lit (.int 1))), .any, 0),
   (.ret (some (.lit (.int 2))), .any, 0)]
  [.bool, .bool]
  [blk 1 1 [0] [2], blk 2 2 [1, 2] [2, 3], blk 3 3 [2] [8, 4], blk 4 4 [3] [7, 5], blk 5 5 [4] [6],
   blk 6 6 [5] [8], blk 7 7 [4, 0] [], blk 8 8 [3, 6] []]

/-- A loop that ends in its first iteration, because argument 3 is true. -/
def oneIteration : IRCode := mkIR
  [(.nothing, .nothing, pureFlags),
   (.phi [1, 2] [some (.arg 1), some (.arg 2)], .intBool, pureFlags),
   (.gotoifnot (.arg 3) 2, .any, 0),
   (.ret (some (.ssa 2)), .any, 0)]
  [.int, .bool, .bool]
  [blk 1 1 [0] [2], blk 2 3 [1, 2] [2, 3], blk 4 4 [2] []]

/-- A CFG without a cycle, with an edge to a lower block number: 5 -> 2. -/
def jumpBack : IRCode := mkIR
  [(.goto 3, .any, 0),
   (.ret (some (.arg 1)), .any, 0),
   (.gotoifnot (.arg 1) 5, .any, 0),
   (.goto 5, .any, 0),
   (.goto 2, .any, 0)]
  [.bool]
  [blk 1 1 [0] [3], blk 2 2 [5] [], blk 3 3 [1] [5, 4], blk 4 4 [3] [5], blk 5 5 [3, 4] [2]]
end

/-! ## Proofs -/

deriving instance DecidableEq for SBlock, SCFG, NewInst, IRCode, SCCStackItem, DFSTree, SNCAData,
  DomTreeNode, GenericDomTree, CFGReachability, IRSV

/-- The worklist and the state with which phase 2 starts, if there is a phase 2. -/
def phase2Start (I : Interp) (sv : IRSV) : JM (Option (BSBMP × IRSV)) := do
  if !sv.ir.newNodes.isEmpty then throw "julia:AssertionError"
  let sc := BBScanner.new sv.ir.cfg.blocks.size
  let (completed, sc, st) ← scan (·.sv.ir) (fastStep I none) true (scanFuel sv.ir) sc
    ⟨sv, BSBMP.new 0, []⟩
  if completed then return none
  let st := { st with stmtIp := BSBMP.new st.sv.ir.stmts.size }
  let (_, sc, st) ← scan (·.sv.ir) slowStep false (scanFuel st.sv.ir) sc st
  let s := { st.sv with tpdum := ← st.sv.tpdum.complete! }
  let s ← populateDefUseMap sc.restart s
  return some (← seedUses s st.stmtIp, s)

theorem run_eq_converge {I : Interp} {ir : IRCode} {given : Array Ty} {ip : BSBMP} {s : IRSV}
    (h : (do phase2Start I (← IRSV.new I ir given)) = .ok (some (ip, s))) (fuel : Nat)
    (hc : converge I fuel ip s = outOfBudget) : run I fuel ir given = outOfBudget := by
  simp only [run, irAbstractConstantPropagation, phase2Start, slowPath, bind, Except.bind] at h ⊢
  repeat' split at h
  all_goals simp_all [outOfBudget, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- When every state of a list leads to a state of the list, phase 2 does not end. -/
theorem converge_cycle {I : Interp} {S : List (BSBMP × IRSV)}
    (h : ∀ p ∈ S, (p.1.isempty.toOption.map (·.1) = some false) ∧ ∃ q ∈ S, convergeStep I p.1 p.2 = .ok (some q)) :
    ∀ fuel, ∀ p ∈ S, converge I fuel p.1 p.2 = outOfBudget
  | 0, p, hp => by
    have := (h p hp).1
    simp only [converge]
    cases hi : p.1.isempty with
    | error e => simp [hi, Except.toOption] at this
    | ok r => simp [hi, Except.toOption] at this; simp [bind, Except.bind, this]
  | fuel + 1, p, hp => by
    obtain ⟨-, q, hq, hs⟩ := h p hp
    simp only [converge, hs, bind, Except.bind]
    exact converge_cycle h fuel q hq

/-- The next `n` states of phase 2. -/
def orbit (I : Interp) : Nat → BSBMP × IRSV → List (BSBMP × IRSV)
  | 0, _ => []
  | n + 1, p => p :: match convergeStep I p.1 p.2 with
    | .ok (some q) => orbit I n q
    | _ => []

/-- Phase 2 starts with a state from which it only reaches states of a list of `n`. -/
def cycleOk (I : Interp) (ir : IRCode) (given : Array Ty) (n : Nat) : Bool :=
  match (do phase2Start I (← IRSV.new I ir given)) with
  | .ok (some p) => (orbit I n p).any (decide <| p = ·) && (orbit I n p).all fun q =>
      q.1.isempty.toOption.map (·.1) == some false &&
        match convergeStep I q.1 q.2 with
        | .ok (some r) => (orbit I n p).any (decide <| r = ·)
        | _ => false
  | _ => false

theorem run_cycle {I : Interp} {ir : IRCode} {given : Array Ty} {n : Nat}
    (h : cycleOk I ir given n = true) (fuel : Nat) : run I fuel ir given = outOfBudget := by
  unfold cycleOk at h
  split at h
  · rename_i p hp
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, beq_iff_eq,
      exists_eq_right']  at h
    refine run_eq_converge hp fuel (converge_cycle (S := orbit I n p) (fun q hq => ?_) fuel p h.1)
    obtain ⟨h1, h2⟩ := h.2 q hq
    refine ⟨h1, ?_⟩
    split at h2
    · rename_i r hr
      exact ⟨r, by simpa using h2, hr⟩
    · cases h2
  · cases h

theorem terminates_refuted : ¬ Terminates := by
  intro h
  obtain ⟨fuel, h⟩ := h twoLoops twoLoopsArgs (by decide +kernel)
  exact h (run_cycle (n := 12) (by decide +kernel) fuel)

theorem neverThrows_refuted : ¬ NeverThrows := by
  intro h
  have h1 : (match run smallInterp 100 skippedTry #[.bool, .const (.bool false)] with
      | .error e => e == "julia:UndefRefError" | .ok _ => false) = true := by decide +kernel
  split at h1
  · rename_i e he
    have := h skippedTry #[.bool, .const (.bool false)] 100 e (by decide +kernel) he
    subst this
    exact absurd h1 (by decide)
  · cases h1

theorem handlesHeads_refuted : ¬ HandlesHeads := fun h => h "invoke_modify" (by decide) (by decide)

/-- Whether statement `idx` would get a narrower type. -/
private def narrower (ir : IRCode) (idx : Int) : Bool :=
  match (do
    let inst ← ir.get idx
    let b ← aget ir.cfg.blocks (← ir.blockForInst idx)
    return (b.preds != #[], inst.ty, ← evalStmt smallInterp ir inst.stmt) : JM _) with
  | .ok (true, ty, some rt) => !leTy ty rt
  | _ => false

private theorem narrower_spec {ir : IRCode} {idx : Int} (h : narrower ir idx = true) :
    ∃ inst bb b rt, ir.get idx = .ok inst ∧ ir.blockForInst idx = .ok bb ∧
      aget ir.cfg.blocks bb = .ok b ∧ b.preds ≠ #[] ∧
      evalStmt smallInterp ir inst.stmt = .ok (some rt) ∧ leTy inst.ty rt = false := by
  unfold narrower at h
  cases h1 : ir.get idx with
  | error e => simp [h1, bind, Except.bind] at h
  | ok inst =>
  cases h2 : ir.blockForInst idx with
  | error e => simp [h1, h2, bind, Except.bind] at h
  | ok bb =>
  cases h3 : aget ir.cfg.blocks bb with
  | error e => simp [h1, h2, h3, bind, Except.bind] at h
  | ok b =>
  cases h4 : evalStmt smallInterp ir inst.stmt with
  | error e => simp [h1, h2, h3, h4, bind, Except.bind] at h
  | ok rt =>
  simp only [h1, h2, h3, h4, bind, Except.bind, pure, Except.pure] at h
  split at h
  · rename_i heq
    simp only [Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨h5, rfl, rfl⟩ := heq
    exact ⟨inst, bb, b, _, rfl, rfl, h3, by simpa using h5, h4, by simpa using h⟩
  · cases h

theorem fixpoint_refuted : ¬ Fixpoint := by
  intro h
  have h1 : (match run smallInterp 0 oneIteration #[.int, .bool, .const (.bool true)] with
      | .ok r => narrower r.sv.ir 2 | .error _ => false) = true := by decide +kernel
  split at h1
  · rename_i r hr
    obtain ⟨inst, bb, b, rt, h2, h3, h4, h5, h6, h7⟩ := narrower_spec h1
    have := h oneIteration _ 0 r (by decide +kernel) hr 2 inst bb b rt h2 h3 h4 h5 h6
    rw [h7] at this; cases this
  · cases h1

theorem scanOnce_refuted : ¬ ScanOnce := by
  intro h
  have := h jumpBack true [1, 3, 4, 5, 2, 5] (by decide +kernel) (by decide +kernel)
  exact absurd this (by decide)

/-- The same counterexample: `scan!` takes an acyclic CFG for one with a backedge. -/
theorem jumpBack_false_backedge : visits jumpBack true = .ok (false, [1, 3, 4, 5, 2, 5]) := by
  decide +kernel

end JuliaLean.Proofs.Compiler.src.ssair.irinterp
