import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.Sem

/-!
One check for `ssaOK` and `semOK`: both range over the same inputs and run the same model, so the
exhaustive proofs evaluate `bothOK`, which runs it once per input.
-/

namespace JuliaLean.Proofs.Compiler.src.ssair.slot2ssa

open JuliaLean.Compiler.ssair
open JuliaLean.Proofs.Compiler.src.ssair.domtree

/-- The checks of `ssaOK` and `semOK` on one input, with one run of the model and one run of the IR
that `construct_ssa!` hands to `domsort_ssa!`. `lowered` says whether to run the lowered code. -/
def inputOK (I : SSAInputs) (ir : SIR) (lowered : Bool) : Bool :=
  jmIs (slot2regParts I ir) fun (pre, post) =>
    ssaPropsOK post && post.newNodes.size == pre.newNodes.size &&
    oracles.all fun o =>
      let p := runIR I.slotnames I.nargs false semFuel pre o
      sameOutcome p (runIR I.slotnames I.nargs false semFuel post o) &&
      (!lowered || sameOutcome (runIR I.slotnames I.nargs true semFuel ir o) p)

/-- `inputOK` on every input of `ssaOK` and `semOK` for one CFG. -/
def bothOK (succs : List (List Int)) : Bool :=
  (allPats succs.length).all fun pats => [false, true].all fun isArg =>
    !readsAssigned succs pats isArg ||
    let (I, ir) := ssaCase succs pats isArg
    inputOK I ir (argEntryOK succs isArg)

theorem inputOK_iff (I : SSAInputs) (ir : SIR) (lowered : Bool) (h : inputOK I ir lowered = true) :
    jmIs (slot2regSsa I ir) ssaPropsOK = true ∧ domsortSemOK I ir = true ∧
      (!lowered || constructSemOK I ir) = true := by
  unfold inputOK at h
  unfold domsortSemOK constructSemOK
  rw [slot2regParts_snd]
  generalize hr : slot2regParts I ir = r at h
  cases r with
  | error e => simp [jmIs] at h
  | ok p =>
    obtain ⟨pre, post⟩ := p
    simp only [jmIs, Functor.map, Except.map, Bool.and_eq_true, List.all_eq_true] at h ⊢
    refine ⟨h.1.1, ⟨h.1.2, fun o ho => (h.2 o ho).1⟩, ?_⟩
    cases lowered with
    | false => rfl
    | true => simpa [List.all_eq_true] using fun o ho => (h.2 o ho).2

/-- `bothOK` on a 3-block CFG for one `isArg` and the patterns whose block 1 has pattern `p0`. One
kernel check of a whole CFG can take 6 GB. -/
def bothOKPart (succs : List (List Int)) (isArg : Bool) (p0 : Nat) : Bool :=
  ((allPats 2).map (p0 :: ·)).all fun pats =>
    !readsAssigned succs pats isArg ||
    let (I, ir) := ssaCase succs pats isArg
    inputOK I ir (argEntryOK succs isArg)

theorem bothOK_of_parts (succs : List (List Int)) (h : succs.length = 3)
    (h0 : bothOKPart succs false 0 = true) (h1 : bothOKPart succs false 1 = true)
    (h2 : bothOKPart succs false 2 = true) (h3 : bothOKPart succs false 3 = true)
    (a0 : bothOKPart succs true 0 = true) (a1 : bothOKPart succs true 1 = true)
    (a2 : bothOKPart succs true 2 = true) (a3 : bothOKPart succs true 3 = true) :
    bothOK succs = true := by
  unfold bothOK
  rw [h, show allPats 3 = [0, 1, 2, 3].flatMap (fun p => (allPats 2).map (p :: ·)) from rfl]
  unfold bothOKPart at h0 h1 h2 h3 a0 a1 a2 a3
  simp only [List.all_eq_true] at h0 h1 h2 h3 a0 a1 a2 a3 ⊢
  intro pats hp isArg _
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hp
  cases isArg <;> rcases hp with hp | hp | hp | hp
  · exact h0 pats hp
  · exact h1 pats hp
  · exact h2 pats hp
  · exact h3 pats hp
  · exact a0 pats hp
  · exact a1 pats hp
  · exact a2 pats hp
  · exact a3 pats hp

/-- CFG `j` (0-based) of `juliaCFGs 3`. -/
def cfg3 (j : Nat) : List (List Int) := (juliaCFGs 3).getD j []

theorem of_bothOK {succs : List (List Int)} (h : bothOK succs = true) :
    ssaOK succs = true ∧ semOK succs = true := by
  unfold bothOK at h
  unfold ssaOK semOK
  simp only [List.all_eq_true] at h ⊢
  constructor <;> intro pats hp isArg ha <;> have h := h pats hp isArg ha <;>
    cases hr : readsAssigned succs pats isArg <;> simp only [hr, Bool.not_true, Bool.false_or, Bool.not_false, Bool.true_or] at h ⊢ <;>
    have h := inputOK_iff _ _ _ h
  · exact h.1
  · rw [h.2.1]; exact h.2.2

end JuliaLean.Proofs.Compiler.src.ssair.slot2ssa
