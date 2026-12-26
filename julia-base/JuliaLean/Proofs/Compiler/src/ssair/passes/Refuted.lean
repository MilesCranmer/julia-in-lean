import JuliaLean.Proofs.Compiler.src.ssair.passes.Props

/-! Counterexamples to the properties of `cfg_simplify!` at the pinned commit. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.passes

open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR JuliaLean.Compiler.ssair.passes

/-- IR from its blocks: the statements, the predecessors and the successors. -/
def mkIR (bs : List (List Stmt × List Int × List Int)) : IRCode :=
  let blocks := bs.foldl (fun (acc : Array SBlock × Int) (s, p, t) =>
    (acc.1.push ⟨acc.2, acc.2 + s.length - 1, p.toArray, t.toArray⟩, acc.2 + s.length)) (#[], 1)
  { stmts := (bs.flatMap (·.1)).toArray.map ({ stmt := · }), argtypes := #[], cfg := ⟨blocks.1, #[]⟩ }

/-- Block 1 goes to 2 and 3, 2 goes to 3 and 4, and 4 is an empty block that jumps to itself. -/
def selfLoopIR : IRCode := mkIR [
  ([.expr 1 [], .gotoifnot (.ssa 1) 4], [0], [4, 2]),
  ([.expr 1 [], .gotoifnot (.ssa 3) 4], [1], [4, 3]),
  ([.ret (some (.lit .nothing))], [2], []),
  ([.goto 4], [1, 2, 4], [4])]

theorem selfLoop_ok : IROK selfLoopIR := by unfold IROK; decide +kernel

/-- `mergeBlocks` drops block 4. -/
def selfLoopM : MergeState :=
  ⟨selfLoopIR, #[0, 0, 0, 0], #[0, 0, 0, 0], #[4]⟩

theorem selfLoopM_eq : mergeBlocks .pinned selfLoopIR = .ok selfLoopM := by with_unfolding_all rfl

/-- The state after the first visit of block 4. The next visit gives it again. -/
def stuck : RenameState := ⟨⟨[], 4, true, 4⟩, #[1, 2, 3, -4], 4⟩

theorem stuck_step (fuel : Nat) :
    renameLoop selfLoopM (fuel + 1) stuck = renameLoop selfLoopM fuel stuck := by with_unfolding_all rfl

theorem stuck_forever : ∀ fuel, renameLoop selfLoopM fuel stuck = .error "outOfBudget"
  | 0 => rfl
  | fuel + 1 => (stuck_step fuel).trans (stuck_forever fuel)

theorem numberingEnds_pinned_refuted : ¬ NumberingEnds .pinned := by
  intro h
  obtain ⟨fuel, h1, _⟩ := h _ _ selfLoop_ok selfLoopM_eq
  match fuel, h1 with
  | 0, h1 => exact h1 (by with_unfolding_all rfl)
  | 1, h1 => exact h1 (by with_unfolding_all rfl)
  | fuel + 2, h1 => exact h1 ((by with_unfolding_all rfl : _ = _).trans (stuck_forever fuel))

/-- `X` (block 4) goes to `J` (5), and also to `J` through the empty blocks `E1` (6) and `E2` (7).
Both have another predecessor. -/
def doubleEdgeIR : IRCode := mkIR [
  ([.expr 1 [], .gotoifnot (.ssa 1) 4], [0], [4, 2]),
  ([.expr 1 [], .gotoifnot (.ssa 3) 6], [1], [6, 3]),
  ([.goto 7], [2], [7]),
  ([.expr 1 [], .gotoifnot (.ssa 6) 6], [1], [6, 5]),
  ([.phi [4, 7] [some (.lit (.int 1)), some (.lit (.int 2))], .ret (some (.ssa 8))], [4, 7], []),
  ([.goto 7], [2, 4], [7]),
  ([.goto 5], [3, 6], [5])]

theorem doubleEdge_ok : IROK doubleEdgeIR := by unfold IROK; decide +kernel

/-- Some φ node of the result has a repeated edge. -/
def hasDoubleEdge : JM (Array Stmt × Array SBlock) → Bool
  | .ok (stmts, _) => stmts.any fun s => match s with
    | .phi edges _ => !decide edges.Nodup
    | _ => false
  | _ => false

theorem phiEdgesUnique_pinned_refuted : ¬ PhiEdgesUnique .pinned := by
  intro h
  have hd : hasDoubleEdge (cfgSimplify .pinned doubleEdgeIR) = true := by decide +kernel
  cases hr : cfgSimplify .pinned doubleEdgeIR with
  | error e => rw [hr] at hd; cases hd
  | ok r =>
    obtain ⟨stmts, blocks⟩ := r
    rw [hr] at hd
    simp only [hasDoubleEdge, Array.any_eq_true'] at hd
    obtain ⟨s, hs, hd⟩ := hd
    split at hd
    · rename_i edges values
      have := h _ _ _ doubleEdge_ok hr edges values hs
      simp [this] at hd
    · cases hd

/-- Block 4 falls through into 5, but a branch reaches 5 before anything reaches 4. -/
def fallthroughIR : IRCode := mkIR [
  ([.expr 1 [], .gotoifnot (.ssa 1) 3], [0], [3, 2]),
  ([.goto 5], [1], [5]),
  ([.goto 6], [1], [6]),
  ([.expr 2 []], [5, 6], [5]),
  ([.expr 1 [], .gotoifnot (.ssa 6) 4], [2, 4], [4, 6]),
  ([.expr 2 [], .goto 4], [3, 5], [4])]

theorem fallthrough_ok : IROK fallthroughIR := by unfold IROK; decide +kernel

/-- The outcome is this error. -/
def failsWith {α : Type} (e : String) : JM α → Bool
  | .error e' => e' == e
  | _ => false

theorem noAssertion_refuted (v : Version) : ¬ NoAssertion v := by
  intro h
  have hd : failsWith "julia:AssertionError" (cfgSimplify v fallthroughIR) = true := by
    cases v <;> decide +kernel
  apply h _ fallthrough_ok
  cases hr : cfgSimplify v fallthroughIR with
  | error e => rw [hr] at hd; simp only [failsWith, beq_iff_eq] at hd; rw [hd]
  | ok r => rw [hr] at hd; cases hd

end JuliaLean.Proofs.Compiler.src.ssair.passes
