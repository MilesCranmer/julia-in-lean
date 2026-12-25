import JuliaLean.Reasonable.Array
import JuliaLean.Proofs.base.multidimensional.RegistryProofs_Topic3
import JuliaLean.Proofs.base.multidimensional.region_geometry
import JuliaLean.Proofs.base.multidimensional.collection_contracts
import JuliaLean.Proofs.base.multidimensional.collection_allocation
import JuliaLean.Proofs.base.multidimensional.stored_iterator_steps
import JuliaLean.Proofs.base.multidimensional.stored_region_membership

namespace JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic4

open JuliaLean JuliaLean.base.multidimensional

/-! ## 1 & 2. `multidimensional-region-conversion-geometry` & `multidimensional-concrete-region-conversion-geometry` -/

section ConversionProofs

open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Proofs.base.multidimensional.Models1Group5
open JuliaLean.Proofs.base.multidimensional.Models1Group5.ConversionContracts

private theorem list_mapM_ok_rel {α β ε : Type} (f : α → Except ε β) (P : α → β → Prop) :
    ∀ (xs : List α), (∀ x ∈ xs, ∃ y, f x = .ok y ∧ P x y) →
      ∃ ys : List β, xs.mapM f = .ok ys ∧ ys.length = xs.length ∧
        (∀ y ∈ ys, ∃ x ∈ xs, P x y) ∧
        (∀ (k : Nat) (x : α) (y : β), xs[k]? = some x → ys[k]? = some y → P x y)
  | [], _ => ⟨[], rfl, rfl, by simp, fun _ _ _ hx _ => by cases hx⟩
  | x :: xs, h => by
      obtain ⟨y, hy, hP⟩ := h x List.mem_cons_self
      obtain ⟨ys, hys, hlen, hmem, hget⟩ :=
        list_mapM_ok_rel f P xs (fun z hz => h z (List.mem_cons_of_mem _ hz))
      refine ⟨y :: ys, ?_, by simp [hlen], ?_, ?_⟩
      · simp only [List.mapM_cons, hy, hys, bind, Except.bind, pure, Except.pure]
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact ⟨x, List.mem_cons_self, hP⟩
        · obtain ⟨w, hw, hPw⟩ := hmem z hz'
          exact ⟨w, List.mem_cons_of_mem _ hw, hPw⟩
      · intro k a b ha hb
        cases k with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
            subst ha hb
            exact hP
        | succ k =>
            exact hget k a b ha hb

private theorem list_mapM_err_first {α β ε : Type} (f : α → Except ε β)
    (Q : α → Prop) (err : ε) :
    ∀ (xs : List α),
      (∀ x ∈ xs, (¬ Q x → ∃ y, f x = .ok y) ∧ (Q x → f x = .error err)) →
      (∃ x ∈ xs, Q x) →
      xs.mapM f = .error err
  | [], _, ⟨_, h, _⟩ => by cases h
  | x :: xs, hall, ⟨w, hw, hQw⟩ => by
      simp only [List.mapM_cons]
      have hhead := hall x List.mem_cons_self
      open Classical in
      by_cases hQx : Q x
      · rw [hhead.2 hQx]; rfl
      · obtain ⟨y, hy⟩ := hhead.1 hQx
        rw [hy]
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact False.elim (hQx hQw)
        · rw [list_mapM_err_first f Q err xs
            (fun z hz => hall z (List.mem_cons_of_mem _ hz)) ⟨w, hw', hQw⟩]
          rfl

private theorem sameAxisValues_refl (r : OrdinalRange64) : SameAxisValues r r :=
  fun _ => rfl

private theorem sameStoredTag_refl (r : OrdinalRange64) : SameStoredTag r r := by
  cases r <;> trivial

private theorem unit_card_eq_progressionCount (r : OrdinalRange64)
    (hunit : ¬ IsStepTag r) :
    rangeCardinality r = ProgressionCount (rangeFirst r).val 1 (rangeLast r).val := by
  cases r with
  | stepped _ => exact False.elim (hunit trivial)
  | oneTo u =>
      unfold rangeCardinality ProgressionCount
      have h1 : (rangeFirst (.oneTo u)).val = 1 := by change (int 1).val = 1; decide
      have hs : (rangeStep (.oneTo u)).val = 1 := by change (int 1).val = 1; decide
      have he : rangeIsEmpty (.oneTo u) = decide (u.stop.val < 1) := by
        unfold rangeIsEmpty; dsimp only
        rw [JuliaLean.Proofs.base.int.ltSame_eq]
        rfl
      by_cases hle : 1 ≤ u.stop.val
      · have hcond : (0 < (1 : Int) ∧ (rangeFirst (.oneTo u)).val ≤ (rangeLast (.oneTo u)).val) ∨
            ((1 : Int) < 0 ∧ (rangeLast (.oneTo u)).val ≤ (rangeFirst (.oneTo u)).val) :=
          Or.inl ⟨by omega, by rw [h1]; exact hle⟩
        have hf : rangeIsEmpty (.oneTo u) = false := by rw [he]; exact decide_eq_false (by omega)
        rw [hf, if_pos hcond]
        simp only [Bool.false_eq_true, ↓reduceIte, h1, hs, rangeLast, Int.ediv_one,
          Int.natAbs_one, Nat.div_one]
        omega
      · have hcond : ¬ ((0 < (1 : Int) ∧ (rangeFirst (.oneTo u)).val ≤ (rangeLast (.oneTo u)).val) ∨
            ((1 : Int) < 0 ∧ (rangeLast (.oneTo u)).val ≤ (rangeFirst (.oneTo u)).val)) := by
          rw [h1]; change ¬ ((0 < (1 : Int) ∧ 1 ≤ u.stop.val) ∨ ((1 : Int) < 0 ∧ u.stop.val ≤ 1)); omega
        have ht : rangeIsEmpty (.oneTo u) = true := by rw [he]; exact decide_eq_true (by omega)
        rw [ht, if_neg hcond]; rfl
  | unit u =>
      unfold rangeCardinality ProgressionCount
      have hs : (rangeStep (.unit u)).val = 1 := by change (int 1).val = 1; decide
      have he : rangeIsEmpty (.unit u) = decide (u.stop.val < u.start.val) := by
        unfold rangeIsEmpty; dsimp only
        rw [JuliaLean.Proofs.base.int.ltSame_eq]
      by_cases hle : u.start.val ≤ u.stop.val
      · have hcond : (0 < (1 : Int) ∧ (rangeFirst (.unit u)).val ≤ (rangeLast (.unit u)).val) ∨
            ((1 : Int) < 0 ∧ (rangeLast (.unit u)).val ≤ (rangeFirst (.unit u)).val) :=
          Or.inl ⟨by omega, hle⟩
        have hf : rangeIsEmpty (.unit u) = false := by rw [he]; exact decide_eq_false (by omega)
        rw [hf, if_pos hcond]
        simp only [Bool.false_eq_true, ↓reduceIte, hs, rangeFirst, rangeLast, Int.ediv_one,
          Int.natAbs_one, Nat.div_one]
        omega
      · have hcond : ¬ ((0 < (1 : Int) ∧ (rangeFirst (.unit u)).val ≤ (rangeLast (.unit u)).val) ∨
            ((1 : Int) < 0 ∧ (rangeLast (.unit u)).val ≤ (rangeFirst (.unit u)).val)) := by
          change ¬ ((0 < (1 : Int) ∧ u.start.val ≤ u.stop.val) ∨ ((1 : Int) < 0 ∧ u.stop.val ≤ u.start.val)); omega
        have ht : rangeIsEmpty (.unit u) = true := by rw [he]; exact decide_eq_true (by omega)
        rw [ht, if_neg hcond]; rfl

private theorem sameAxisValues_of_unit_normalized (r out : OrdinalRange64)
    (hunit : ¬ IsStepTag r)
    (hnorm : NormalizedProgression (rangeFirst r).val 1 (rangeLast r).val out) :
    SameAxisValues r out := by
  have hstepR : (rangeStep r).val = 1 := by
    cases r with
    | stepped _ => exact False.elim (hunit trivial)
    | oneTo _ => change (int 1).val = 1; decide
    | unit _ => change (int 1).val = 1; decide
  have hcardR : rangeCardinality r = ProgressionCount (rangeFirst r).val 1 (rangeLast r).val :=
    unit_card_eq_progressionCount r hunit
  intro pos
  unfold AxisValueAt
  rw [hnorm.1, hnorm.2.1, ← hstepR, hnorm.2.2.1, ← hcardR]

private theorem rangeAsStep64_spec (r : OrdinalRange64) (hr : RangeConstructible r) :
    ∃ out, rangeAsStep64 r = .ok out ∧ RangeConstructible out ∧ SameAxisValues r out ∧ IsStepTag out := by
  have hsub10 : JuliaLean.base.int.sub (int 1) (int 0) = int 1 := by decide
  cases r with
  | stepped s =>
      exact ⟨.stepped s, rfl, hr, sameAxisValues_refl _, trivial⟩
  | oneTo u =>
      have h1ne : (int 1).val ≠ 0 := by decide
      obtain ⟨raw, hmake, _, _, hrc, hnorm⟩ :=
        RegistryProofsTopic3.makeStep_spec (int 1) (int 1) u.stop h1ne
      have hrun : rangeAsStep64 (.oneTo u) = .ok (.stepped raw) := by
        unfold rangeAsStep64 JuliaLean.base.range.StepRange_TS_AbstractRange
        dsimp only [JuliaLean.base.range.JFirst.first, JuliaLean.base.range.JStep.step,
          JuliaLean.base.range.JLast.last, JuliaLean.base.range.JConvert.convert,
          JuliaLean.base.range.JStepRangeTS.stepRangeTS, rangeFirst, rangeStep, rangeLast,
          JuliaLean.base.range.first_OneTo, Functor.map, Except.map, bind, Except.bind]
        rw [hsub10]
        erw [hmake]
      have h1v : (int 1).val = 1 := by decide
      have h1f : (rangeFirst (.oneTo u)).val = 1 := by change (int 1).val = 1; decide
      have hnorm' : NormalizedProgression (rangeFirst (.oneTo u)).val 1 (rangeLast (.oneTo u)).val (.stepped raw) := by
        rw [h1f]; change NormalizedProgression 1 1 u.stop.val (.stepped raw)
        simpa only [h1v] using hnorm
      exact ⟨.stepped raw, hrun, hrc, sameAxisValues_of_unit_normalized (.oneTo u) (.stepped raw) id hnorm', trivial⟩
  | unit u =>
      have h1ne : (int 1).val ≠ 0 := by decide
      obtain ⟨raw, hmake, _, _, hrc, hnorm⟩ :=
        RegistryProofsTopic3.makeStep_spec u.start (int 1) u.stop h1ne
      have hrun : rangeAsStep64 (.unit u) = .ok (.stepped raw) := by
        unfold rangeAsStep64 JuliaLean.base.range.StepRange_TS_AbstractRange
        dsimp only [JuliaLean.base.range.JFirst.first, JuliaLean.base.range.JStep.step,
          JuliaLean.base.range.JLast.last, JuliaLean.base.range.JConvert.convert,
          JuliaLean.base.range.JStepRangeTS.stepRangeTS, rangeFirst, rangeStep, rangeLast,
          Functor.map, Except.map, bind, Except.bind]
        rw [hsub10, hmake]
      have h1v : (int 1).val = 1 := by decide
      have hnorm' : NormalizedProgression (rangeFirst (.unit u)).val 1 (rangeLast (.unit u)).val (.stepped raw) := by
        change NormalizedProgression u.start.val 1 u.stop.val (.stepped raw)
        simpa only [h1v] using hnorm
      exact ⟨.stepped raw, hrun, hrc, sameAxisValues_of_unit_normalized (.unit u) (.stepped raw) id hnorm', trivial⟩

private theorem rangeAsAbstractUnit64_ok (r : OrdinalRange64) (hns : ¬ IsStepTag r) :
    rangeAsAbstractUnit64 r = .ok r := by
  cases r with
  | oneTo _ => rfl
  | unit _ => rfl
  | stepped _ => exact False.elim (hns trivial)

private theorem rangeAsUnitInt64_spec (r : OrdinalRange64) (hr : RangeConstructible r) (hns : ¬ IsStepTag r) :
    ∃ out, rangeAsUnitInt64 r = .ok out ∧ RangeConstructible out ∧ SameAxisValues r out ∧ IsUnitTag out := by
  cases r with
  | stepped _ => exact False.elim (hns trivial)
  | unit u =>
      exact ⟨.unit u, rfl, hr, sameAxisValues_refl _, trivial⟩
  | oneTo u =>
      obtain ⟨raw, hmake, _, hrc, hnorm⟩ := RegistryProofsTopic3.makeUnit_spec (int 1) u.stop
      have hrun : rangeAsUnitInt64 (.oneTo u) = .ok (.unit raw) := by
        have hwiden : ∀ x : I64, JuliaLean.base.int.widenTo .i64 x = x := fun x =>
          Subtype.ext (wrapInt_of_inRange .i64 x.val x.property)
        have hleEq : JuliaLean.base.int.le (int 1) u.stop = JuliaLean.base.int.leSame (int 1) u.stop := by
          change JuliaLean.base.int.leSame (JuliaLean.base.int.widenTo .i64 (int 1))
            (JuliaLean.base.int.widenTo .i64 u.stop) = JuliaLean.base.int.leSame (int 1) u.stop
          rw [hwiden, hwiden]
        unfold makeUnit JuliaLean.base.range.UnitRange_T_new at hmake
        dsimp only [JuliaLean.base.range.JUnitrangeLast.unitrangeLast] at hmake
        unfold unitStop JuliaLean.base.range.unitrange_last_Integer at hmake
        dsimp only [JuliaLean.base.range.JLe.le,
          JuliaLean.base.range.JRangeWrappingSub.rangeWrappingSub,
          JuliaLean.base.range.JOneunit.oneunit, JuliaLean.base.range.JConvert.convert,
          bind, Except.bind, pure, Except.pure] at hmake
        unfold rangeAsUnitInt64 JuliaLean.base.range.UnitRange_T_AbstractUnitRange
        dsimp only [JuliaLean.base.range.JFirst.first, JuliaLean.base.range.JLast.last,
          JuliaLean.base.range.JUnitRangeT.unitRangeT, rangeFirst, rangeLast,
          JuliaLean.base.range.first_OneTo, Functor.map, Except.map, bind, Except.bind]
        unfold JuliaLean.base.range.UnitRange_T_new
        dsimp only [JuliaLean.base.range.JUnitrangeLast.unitrangeLast]
        unfold JuliaLean.base.range.unitrange_last_Integer
        dsimp only [JuliaLean.base.range.JLe.le,
          JuliaLean.base.range.JRangeWrappingSub.rangeWrappingSub,
          JuliaLean.base.range.JOneunit.oneunit, JuliaLean.base.range.JConvert.convert,
          JuliaLean.base.range._range_wrapping_sub_BitInteger,
          JuliaLean.base.range.JWrappingSub.wrappingSub,
          bind, Except.bind, pure, Except.pure]
        have h1eq : JuliaLean.base.int.lit .i64 1 = int 1 := by decide
        simp only [h1eq, hleEq]
        by_cases hle : JuliaLean.base.int.leSame (int 1) u.stop = true
        · rw [if_pos hle] at hmake ⊢
          dsimp only at hmake ⊢
          have hraw := Except.ok.inj hmake
          rw [← hraw]
        · rw [if_neg hle] at hmake ⊢
          have h0 : JuliaLean.base.range.liftJl
              (JuliaLean.base.int.convert .i64 (JuliaLean.base.int.subWrap (int 1) (int 1))) =
              Except.ok (JuliaLean.base.int.sub_int (int 1) (int 1)) := by decide
          rw [h0]
          dsimp only at hmake ⊢
          have hraw := Except.ok.inj hmake
          rw [← hraw]
      have h1v : (int 1).val = 1 := by decide
      have h1f : (rangeFirst (.oneTo u)).val = 1 := by change (int 1).val = 1; decide
      have hnorm' : NormalizedProgression (rangeFirst (.oneTo u)).val 1 (rangeLast (.oneTo u)).val (.unit raw) := by
        rw [h1f]; change NormalizedProgression 1 1 u.stop.val (.unit raw)
        simpa only [h1v] using hnorm
      exact ⟨.unit raw, hrun, hrc, sameAxisValues_of_unit_normalized (.oneTo u) (.unit raw) hns hnorm', trivial⟩

private theorem rangeAsUnit64_spec (r : OrdinalRange64) (hns : ¬ IsStepTag r) :
    ∃ out, rangeAsUnit64 r = .ok out ∧ RangeConstructible out ∧ SameAxisValues r out ∧ IsUnitTag out := by
  cases r with
  | stepped _ => exact False.elim (hns trivial)
  | oneTo u =>
      obtain ⟨raw, hmake, _, hrc, hnorm⟩ := RegistryProofsTopic3.makeUnit_spec (int 1) u.stop
      have hrun : rangeAsUnit64 (.oneTo u) = .ok (.unit raw) := by
        unfold rangeAsUnit64 JuliaLean.base.range.UnitRange_AbstractUnitRange
        dsimp only [JuliaLean.base.range.JFirst.first, JuliaLean.base.range.JLast.last,
          JuliaLean.base.range.JUnitRange2.unitRange, rangeFirst, rangeLast,
          JuliaLean.base.range.first_OneTo, Functor.map, Except.map, bind, Except.bind]
        erw [hmake]
      have h1v : (int 1).val = 1 := by decide
      have h1f : (rangeFirst (.oneTo u)).val = 1 := by change (int 1).val = 1; decide
      have hnorm' : NormalizedProgression (rangeFirst (.oneTo u)).val 1 (rangeLast (.oneTo u)).val (.unit raw) := by
        rw [h1f]; change NormalizedProgression 1 1 u.stop.val (.unit raw)
        simpa only [h1v] using hnorm
      exact ⟨.unit raw, hrun, hrc, sameAxisValues_of_unit_normalized (.oneTo u) (.unit raw) hns hnorm', trivial⟩
  | unit u =>
      obtain ⟨raw, hmake, _, hrc, hnorm⟩ := RegistryProofsTopic3.makeUnit_spec u.start u.stop
      have hrun : rangeAsUnit64 (.unit u) = .ok (.unit raw) := by
        unfold rangeAsUnit64 JuliaLean.base.range.UnitRange_AbstractUnitRange
        dsimp only [JuliaLean.base.range.JFirst.first, JuliaLean.base.range.JLast.last,
          JuliaLean.base.range.JUnitRange2.unitRange, rangeFirst, rangeLast,
          Functor.map, Except.map, bind, Except.bind]
        rw [hmake]
      exact ⟨.unit raw, hrun, hrc, sameAxisValues_of_unit_normalized (.unit u) (.unit raw) hns hnorm, trivial⟩

private theorem outcome_ordinal (input : Region64) (hdom : Models1Group5.RegionDomain input) :
    ConversionOutcome .ordinal input (regionConvertOrdinal input) := by
  have hmap : input.mapM (fun r => (Except.ok r : RegionResult OrdinalRange64)) = .ok input := by
    clear hdom
    induction input with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.mapM_cons, ih, bind, Except.bind, pure, Except.pure]
  unfold regionConvertOrdinal regionConvertTuple64
  rw [hmap]
  refine ⟨trivial, hdom, ⟨rfl, ?_⟩, ?_⟩
  · intro k a b ha hb
    have hab : a = b := Option.some.inj (ha.symm.trans hb)
    subst hab; exact sameAxisValues_refl a
  · intro k a b ha hb
    have hab : a = b := Option.some.inj (ha.symm.trans hb)
    subst hab; exact sameStoredTag_refl a

private theorem outcome_stepped (input : Region64) (hdom : Models1Group5.RegionDomain input) :
    ConversionOutcome .stepped input (regionConvertStepped input) := by
  obtain ⟨out, hmap, hlen, hmem, hget⟩ :=
    list_mapM_ok_rel rangeAsStep64
      (fun a b => RangeConstructible b ∧ SameAxisValues a b ∧ IsStepTag b)
      input (fun r hr => rangeAsStep64_spec r (hdom.2 r hr))
  unfold regionConvertStepped regionConvertTuple64
  rw [hmap]
  refine ⟨trivial, ⟨?_, ?_⟩, ⟨hlen.symm, ?_⟩, ?_⟩
  · unfold TupleFits; rw [hlen]; exact hdom.1
  · intro y hy; obtain ⟨_, _, hrc, _, _⟩ := hmem y hy; exact hrc
  · intro k a b ha hb; exact (hget k a b ha hb).2.1
  · intro y hy; obtain ⟨_, _, _, _, hst⟩ := hmem y hy; exact hst

private theorem outcome_abstractUnit (input : Region64) (hdom : Models1Group5.RegionDomain input) :
    ConversionOutcome .abstractUnit input (regionConvertAbstractUnitInt input) := by
  unfold regionConvertAbstractUnitInt regionConvertTuple64
  open Classical in
  by_cases hacc : TargetAccepts .abstractUnit input
  · have hmap : input.mapM rangeAsAbstractUnit64 = .ok input := by
      have hall : ∀ r ∈ input, rangeAsAbstractUnit64 r = .ok r :=
        fun r hr => rangeAsAbstractUnit64_ok r (hacc r hr)
      clear hdom hacc
      induction input with
      | nil => rfl
      | cons x xs ih =>
          simp only [List.mapM_cons, hall x List.mem_cons_self,
            ih (fun y hy => hall y (List.mem_cons_of_mem _ hy)),
            bind, Except.bind, pure, Except.pure]
    rw [hmap]
    refine ⟨hacc, hdom, ⟨rfl, ?_⟩, ?_⟩
    · intro k a b ha hb
      have hab : a = b := Option.some.inj (ha.symm.trans hb)
      subst hab; exact sameAxisValues_refl a
    · intro k a b ha hb
      have hab : a = b := Option.some.inj (ha.symm.trans hb)
      subst hab; exact sameStoredTag_refl a
  · have hex : ∃ r ∈ input, IsStepTag r := by
      open Classical in
      exact Classical.byContradiction fun hne =>
        hacc fun r hr hst => hne ⟨r, hr, hst⟩
    have herr : input.mapM rangeAsAbstractUnit64 =
        .error (.jl (.methodError "AbstractUnitRange{Int64}")) := by
      apply list_mapM_err_first rangeAsAbstractUnit64 IsStepTag _ input _ hex
      intro r _
      refine ⟨fun hns => ⟨r, rangeAsAbstractUnit64_ok r hns⟩, fun hs => ?_⟩
      cases r with
      | oneTo _ => cases hs
      | unit _ => cases hs
      | stepped _ => rfl
    rw [herr]
    exact hacc

private theorem mapM_unitInt_outcome (input : Region64) (hdom : Models1Group5.RegionDomain input) :
    ConversionOutcome .unit input (input.mapM rangeAsUnitInt64) := by
  open Classical in
  by_cases hacc : TargetAccepts .unit input
  · obtain ⟨out, hmap, hlen, hmem, hget⟩ :=
      list_mapM_ok_rel rangeAsUnitInt64
        (fun a b => RangeConstructible b ∧ SameAxisValues a b ∧ IsUnitTag b)
        input (fun r hr => rangeAsUnitInt64_spec r (hdom.2 r hr) (hacc r hr))
    rw [hmap]
    refine ⟨hacc, ⟨?_, ?_⟩, ⟨hlen.symm, ?_⟩, ?_⟩
    · unfold TupleFits; rw [hlen]; exact hdom.1
    · intro y hy; obtain ⟨_, _, hrc, _, _⟩ := hmem y hy; exact hrc
    · intro k a b ha hb; exact (hget k a b ha hb).2.1
    · intro y hy; obtain ⟨_, _, _, _, hu⟩ := hmem y hy; exact hu
  · have hex : ∃ r ∈ input, IsStepTag r := by
      open Classical in
      exact Classical.byContradiction fun hne =>
        hacc fun r hr hst => hne ⟨r, hr, hst⟩
    have herr : input.mapM rangeAsUnitInt64 =
        .error (.jl (.methodError "UnitRange{Int64}")) := by
      apply list_mapM_err_first rangeAsUnitInt64 IsStepTag _ input _ hex
      intro r hr
      refine ⟨fun hns => ?_, fun hs => ?_⟩
      · obtain ⟨y, hy, _, _, _⟩ := rangeAsUnitInt64_spec r (hdom.2 r hr) hns
        exact ⟨y, hy⟩
      · cases r with
        | oneTo _ => cases hs
        | unit _ => cases hs
        | stepped _ => rfl
    rw [herr]
    exact hacc

private theorem outcome_unitInt (input : Region64) (hdom : Models1Group5.RegionDomain input) :
    ConversionOutcome .unit input (regionConvertUnitInt input) := by
  unfold regionConvertUnitInt regionConvertAbstractUnit regionConvertAbstractUnitInt regionConvertTuple64
  open Classical in
  by_cases hacc : TargetAccepts .unit input
  · have hmap : input.mapM rangeAsAbstractUnit64 = .ok input := by
      have hall : ∀ r ∈ input, rangeAsAbstractUnit64 r = .ok r :=
        fun r hr => rangeAsAbstractUnit64_ok r (hacc r hr)
      clear hdom hacc
      induction input with
      | nil => rfl
      | cons x xs ih =>
          simp only [List.mapM_cons, hall x List.mem_cons_self,
            ih (fun y hy => hall y (List.mem_cons_of_mem _ hy)),
            bind, Except.bind, pure, Except.pure]
    rw [hmap]
    exact mapM_unitInt_outcome input hdom
  · have hex : ∃ r ∈ input, IsStepTag r := by
      open Classical in
      exact Classical.byContradiction fun hne =>
        hacc fun r hr hst => hne ⟨r, hr, hst⟩
    have herr : input.mapM rangeAsAbstractUnit64 =
        .error (.jl (.methodError "AbstractUnitRange{Int64}")) := by
      apply list_mapM_err_first rangeAsAbstractUnit64 IsStepTag _ input _ hex
      intro r _
      refine ⟨fun hns => ⟨r, rangeAsAbstractUnit64_ok r hns⟩, fun hs => ?_⟩
      cases r with
      | oneTo _ => cases hs
      | unit _ => cases hs
      | stepped _ => rfl
    rw [herr]
    exact hacc

private theorem outcome_unit (input : Region64) (hdom : Models1Group5.RegionDomain input) :
    ConversionOutcome .unit input (regionConvertUnit input) := by
  unfold regionConvertUnit regionConvertAbstractUnit regionConvertAbstractUnitInt regionConvertTuple64
  open Classical in
  by_cases hacc : TargetAccepts .unit input
  · have hmap : input.mapM rangeAsAbstractUnit64 = .ok input := by
      have hall : ∀ r ∈ input, rangeAsAbstractUnit64 r = .ok r :=
        fun r hr => rangeAsAbstractUnit64_ok r (hacc r hr)
      clear hdom hacc
      induction input with
      | nil => rfl
      | cons x xs ih =>
          simp only [List.mapM_cons, hall x List.mem_cons_self,
            ih (fun y hy => hall y (List.mem_cons_of_mem _ hy)),
            bind, Except.bind, pure, Except.pure]
    rw [hmap]
    obtain ⟨out, hmap2, hlen, hmem, hget⟩ :=
      list_mapM_ok_rel rangeAsUnit64
        (fun a b => RangeConstructible b ∧ SameAxisValues a b ∧ IsUnitTag b)
        input (fun r hr => rangeAsUnit64_spec r (hacc r hr))
    simp only [bind, Except.bind, hmap2]
    refine ⟨hacc, ⟨?_, ?_⟩, ⟨hlen.symm, ?_⟩, ?_⟩
    · unfold TupleFits; rw [hlen]; exact hdom.1
    · intro y hy; obtain ⟨_, _, hrc, _, _⟩ := hmem y hy; exact hrc
    · intro k a b ha hb; exact (hget k a b ha hb).2.1
    · intro y hy; obtain ⟨_, _, _, _, hu⟩ := hmem y hy; exact hu
  · have hex : ∃ r ∈ input, IsStepTag r := by
      open Classical in
      exact Classical.byContradiction fun hne =>
        hacc fun r hr hst => hne ⟨r, hr, hst⟩
    have herr : input.mapM rangeAsAbstractUnit64 =
        .error (.jl (.methodError "AbstractUnitRange{Int64}")) := by
      apply list_mapM_err_first rangeAsAbstractUnit64 IsStepTag _ input _ hex
      intro r _
      refine ⟨fun hns => ⟨r, rangeAsAbstractUnit64_ok r hns⟩, fun hs => ?_⟩
      cases r with
      | oneTo _ => cases hs
      | unit _ => cases hs
      | stepped _ => rfl
    rw [herr]
    exact hacc

theorem regionConversionsPreserveCoordinates_proven : RegionConversionsPreserveCoordinates := by
  intro input hdom
  refine ⟨outcome_ordinal input hdom,
    outcome_stepped input hdom,
    outcome_abstractUnit input hdom,
    outcome_abstractUnit input hdom,
    outcome_unitInt input hdom,
    outcome_unit input hdom,
    outcome_abstractUnit input hdom,
    outcome_abstractUnit input hdom,
    outcome_unitInt input hdom,
    outcome_unitInt input hdom⟩

theorem concreteRegionConversionPreservesCoordinates_proven :
    ConcreteRegionConversionPreservesCoordinates := by
  intro input hdom
  constructor
  · have h := mapM_unitInt_outcome input hdom
    unfold regionConvertConcrete
    cases hrun : input.mapM rangeAsUnitInt64 with
    | error e =>
        rw [hrun] at h
        exact h
    | ok out =>
        rw [hrun] at h
        simpa only [bind, Except.bind, regionFromRanges, List.map_id, pure, Except.pure] using h
  · have h := outcome_stepped input hdom
    unfold regionConvertStepped regionConvertTuple64 at h
    unfold regionConvertConcrete
    cases hrun : input.mapM rangeAsStep64 with
    | error e =>
        rw [hrun] at h
        exact h
    | ok out =>
        rw [hrun] at h
        simpa only [bind, Except.bind, regionFromRanges, List.map_id, pure, Except.pure] using h

end ConversionProofs

/-! ## 3. `multidimensional-collection-geometry` (Full Refutation + Reasonable-Tier Proof) -/

section CollectionProofs

set_option maxRecDepth 1024

open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.base.multidimensional.Models1Group5.Collection
open JuliaLean.Proofs.base.multidimensional.Models1Group5
open JuliaLean.Proofs.base.multidimensional.Models1Group5.Collection
open JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9

private theorem collect_bind_liftStored {A B : Type} (action : StoredM A)
    (next : A → CollectM B) (heap : CollectionHeap) :
    ((liftStored action >>= next) heap).run =
      match action heap with
      | .error e => some (.error e)
      | .ok (v, h') => (next v h').run := by
  rw [collect7_collect_bind_run]
  unfold liftStored
  simp only [ExceptT.run, ExceptT.mk, Option.bind_some]
  cases action heap <;> rfl

private theorem collect_bind_liftRegion {A B : Type} (action : RegionResult A)
    (next : A → CollectM B) (heap : CollectionHeap) :
    ((liftStored (liftRegion action) >>= next) heap).run =
      match action with
      | .error e => some (.error (.inr e))
      | .ok v => (next v heap).run := by
  rw [collect_bind_liftStored]
  cases action <;> rfl

private theorem collect_bind_liftStored_ok {A B : Type} (action : StoredM A)
    (v : A) (heap heap' : CollectionHeap) (h : action heap = .ok (v, heap'))
    (next : A → CollectM B) :
    ((liftStored action >>= next) heap).run = (next v heap').run := by
  rw [collect_bind_liftStored, h]

private theorem collect_bind_liftRegion_ok {A B : Type} (action : RegionResult A) (v : A)
    (h : action = .ok v) (next : A → CollectM B) (heap : CollectionHeap) :
    ((liftStored (liftRegion action) >>= next) heap).run = (next v heap).run := by
  rw [collect_bind_liftRegion, h]

private theorem collect_ite_false {A : Type} (c : Bool) (hc : c = false)
    (t e : CollectM A) (heap : CollectionHeap) :
    ((if c = true then t else e) heap).run = (e heap).run := by
  subst hc; rfl

/-! ### 3a. Full-domain refutation -/

private def fullUnit : JuliaLean.base.range.UnitRange I64 :=
  ⟨int (-9223372036854775808), int 9223372036854775807⟩

private def fullUnitRegion : Region64 := [.unit fullUnit]

private def unitLayout : JuliaLean.base.array.MemoryLayout := ⟨8, false, false⟩

private theorem fullUnit_domain : RangeConstructible (.unit fullUnit) :=
  Or.inl (by decide)

private theorem fullUnit_regionDomain : Collection.RegionDomain fullUnitRegion := by
  refine ⟨by decide, ?_⟩
  intro a ha
  have h : a = .unit fullUnit := List.mem_singleton.mp ha
  rw [h]; exact fullUnit_domain

private theorem fullUnit_card : rangeCardinality (.unit fullUnit) = 18446744073709551616 := by
  have hne : rangeIsEmpty (.unit fullUnit) = false := by decide
  unfold rangeCardinality
  rw [hne]
  change ((((fullUnit.stop.val - fullUnit.start.val) / (int 1).val).toNat + 1) : Nat) = _
  decide

private theorem fullUnit_axes : regionAxes fullUnitRegion = .ok [.oneTo ⟨int 0⟩] := by
  obtain ⟨dims, _, hvals, haxes⟩ := collect7_dimensions_run fullUnitRegion fullUnit_regionDomain
  cases dims with
  | nil => simp [Collection.DimensionValues, fullUnitRegion] at hvals
  | cons d rest =>
      cases rest with
      | cons _ _ => simp [Collection.DimensionValues, fullUnitRegion] at hvals
      | nil =>
          simp only [List.map_cons, List.map_nil, Collection.DimensionValues, fullUnitRegion,
            List.cons.injEq, and_true] at hvals
          have hd0 : d = int 0 := by
            apply Subtype.ext
            rw [hvals]
            unfold Collection.DimensionValue Collection.Signed64
            dsimp only
            rw [fullUnit_card]
            decide
          subst hd0
          exact haxes

private theorem fullUnit_empty : RegionSetDependencies.regionIsEmpty64 fullUnitRegion = .ok true := by
  have hdom : Models1Group5.RegionDomain fullUnitRegion := fullUnit_regionDomain
  obtain ⟨_, _, _, emp, hemp, hiff⟩ := Models1G5RegionArrayMachineProduct_proven fullUnitRegion hdom
  have hzero : SetContracts.ArrayProductInput fullUnitRegion % ((2 : Int) ^ 64) = 0 := by
    unfold SetContracts.ArrayProductInput fullUnitRegion
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Int.mul_one, fullUnit_card]
    decide
  rw [hiff.mpr hzero] at hemp
  exact hemp

private theorem fullUnit_alloc :
    allocate unitLayout fullUnitRegion [int 0] [] = .ok (⟨0, 1, [0], [(1, 0)]⟩, [[]]) := by
  unfold allocate liftArray
  change ((JuliaLean.base.array.heapArrayUndef (fun _ : Nat => some unitLayout)
    fullUnitRegion.length [int 0]).run []).mapError Sum.inl = _
  rw [collect7_heapArrayUndef_run (fun _ : Nat => some unitLayout) fullUnitRegion.length unitLayout rfl [int 0] []]
  rfl

private theorem fullUnit_run :
    RunCollection .unit unitLayout fullUnitRegion [] =
      some (.ok (⟨0, 1, [0], [(1, 0)]⟩, [[]])) := by
  unfold RunCollection collectUnit
  rw [collect_bind_liftRegion, fullUnit_axes]
  dsimp only
  unfold collectIndices
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
    JuliaLean.base.array.collectIndicesOneTo, List.map_cons, List.map_nil, rangeLast]
  rw [collect_bind_liftStored, fullUnit_alloc]
  dsimp only
  rw [collect_bind_liftRegion, fullUnit_empty]
  rfl

theorem collectionGeometryAndErrors_refuted : ¬ CollectionGeometryAndErrors := by
  intro claim
  have h := claim .unit unitLayout fullUnitRegion []
    fullUnit_regionDomain (by simp [HeapDomain]) (by unfold LayoutForRegion; decide)
    (fun a ha => by
      have heq : a = .unit fullUnit := List.mem_singleton.mp ha
      rw [heq]; trivial)
  rw [fullUnit_run] at h
  obtain ⟨_, _, _, _, slots, hslots, hlen, _⟩ := h
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hslots
  subst hslots
  have hcard : Cardinality fullUnitRegion = 18446744073709551616 := by
    unfold Cardinality fullUnitRegion
    simp [fullUnit_card]
  rw [hcard] at hlen
  cases hlen

/-! ### 3b. Reasonable-input tier (`ReasonableShape` on true mathematical axis cardinalities) -/

/-- Reasonable-input tier of `CollectionGeometryAndErrors`: the true mathematical
shape of the Cartesian region satisfies `JuliaLean.Reasonable.ReasonableShape`
(rank ≤ 32, every axis cardinality ≤ 2^31, and exact total cardinality ≤ 2^31). -/
def CollectionGeometryAndErrorsReasonable : Prop :=
  ∀ (method : CollectionMethod) (layout : JuliaLean.base.array.MemoryLayout)
    (ranges : Region64) (heap : CollectionHeap),
    JuliaLean.Reasonable.ReasonableShape (ranges.map (fun axis => (rangeCardinality axis : Int))) →
    Collection.RegionDomain ranges → HeapDomain heap → LayoutForRegion layout ranges →
    MethodDomain method ranges →
    match RunCollection method layout ranges heap with
    | some (.ok (array, after)) => CollectedGeometry ranges heap array after
    | some (.error (.inl (.argument _))) => ¬ AllocationAdmitted layout (DimensionValues ranges)
    | some (.error (.inr .inboundsViolation)) => True
    | some (.error _) | none => False

theorem collectionGeometryAndErrorsReasonable_weaken :
    CollectionGeometryAndErrors → CollectionGeometryAndErrorsReasonable :=
  fun h method layout ranges heap _ hdom hheap hlay hmeth =>
    h method layout ranges heap hdom hheap hlay hmeth

private theorem shapeTotalLength_card (ranges : Region64) :
    JuliaLean.Reasonable.shapeTotalLength (ranges.map (fun axis => (rangeCardinality axis : Int))) =
      Cardinality ranges := by
  unfold JuliaLean.Reasonable.shapeTotalLength Cardinality
  have h : ∀ (xs : List OrdinalRange64) (acc : Nat),
      (xs.map (fun axis => (rangeCardinality axis : Int))).foldl (fun a d => a * d.toNat) acc =
        acc * (xs.map rangeCardinality).prod := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
        intro acc
        simp only [List.map_cons, List.foldl_cons, Int.toNat_natCast, List.prod_cons, ih, Nat.mul_assoc]
  simpa using h ranges 1

private theorem position_lt_card :
    ∀ {ranges : Region64} {c : CI} {p : Nat},
      Position ranges c p → p < Cardinality ranges
  | [], [], _, hp => by simp [Position] at hp; subst hp; decide
  | [], _ :: _, _, hp => False.elim hp
  | _ :: _, [], _, hp => False.elim hp
  | axis :: axes, x :: xs, p, hp => by
      obtain ⟨d, q, hd, _, hq, rfl⟩ := hp
      have hqLt := position_lt_card hq
      have hq1 : q + 1 ≤ Cardinality axes := hqLt
      have hmul : rangeCardinality axis * (q + 1) ≤ rangeCardinality axis * Cardinality axes :=
        Nat.mul_le_mul_left _ hq1
      change d + rangeCardinality axis * q < rangeCardinality axis * Cardinality axes
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega

private theorem regionPosition_iff_position :
    ∀ (ranges : Region64) (c : CI) (p : Nat),
      RegionPosition ranges c p ↔ Position ranges c p
  | [], [], _ => Iff.rfl
  | [], _ :: _, _ => Iff.rfl
  | _ :: _, [], _ => Iff.rfl
  | axis :: axes, x :: xs, p => by
      unfold RegionPosition Position
      constructor
      · rintro ⟨d, q, hd, hx, hq, heq⟩
        exact ⟨d, q, hd, hx, (regionPosition_iff_position axes xs q).mp hq, heq⟩
      · rintro ⟨d, q, hd, hx, hq, heq⟩
        exact ⟨d, q, hd, hx, (regionPosition_iff_position axes xs q).mpr hq, heq⟩

private theorem int_nat_val (n : Nat) (hn : n ≤ 2 ^ 31) :
    (int (n : Int)).val = (n : Int) := by
  exact wrapInt_of_inRange .i64 (n : Int) (by
    change -9223372036854775808 ≤ (n : Int) ∧ (n : Int) ≤ 9223372036854775807
    omega)

private theorem int_nat_add_one (n : Nat) (hn : n + 1 ≤ 2 ^ 31) :
    JuliaLean.base.int.add (int (n : Int)) (int 1) = int ((n + 1 : Nat) : Int) := by
  apply Subtype.ext
  unfold JuliaLean.base.int.add
  rw [JuliaLean.Proofs.base.int.add_int_val, int_nat_val n (by omega), int_nat_val (n + 1) hn]
  have h1 : (int 1).val = 1 := by decide
  rw [h1]
  have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by simp
  rw [hcast]
  exact wrapInt_of_inRange .i64 ((n : Int) + 1) (by
    change -9223372036854775808 ≤ (n : Int) + 1 ∧ (n : Int) + 1 ≤ 9223372036854775807
    omega)

private theorem int_nat_add_zero (n : Nat) (hn : n ≤ 2 ^ 31) :
    JuliaLean.base.int.add (int (n : Int)) (int 0) = int (n : Int) := by
  apply Subtype.ext
  unfold JuliaLean.base.int.add
  rw [JuliaLean.Proofs.base.int.add_int_val, int_nat_val n hn]
  have h0 : (int 0).val = 0 := by decide
  rw [h0, Int.add_zero]
  exact wrapInt_of_inRange .i64 (n : Int) (by
    change -9223372036854775808 ≤ (n : Int) ∧ (n : Int) ≤ 9223372036854775807
    omega)

private theorem signed64_nat_eq (n : Nat) (hn : n ≤ 2 ^ 31) :
    Signed64 (n : Int) = (n : Int) := by
  unfold Signed64
  omega

private theorem setDestination_ok (dest : CollectionArray) (val : CI) (k : Nat)
    (heap : CollectionHeap) (slots : List (Option CI))
    (hkLe : k + 1 ≤ 2 ^ 31)
    (hslots : heap[dest.handle]? = some slots)
    (hlt : k < slots.length) :
    setDestination dest val (int ((k + 1 : Nat) : Int)) heap =
      .ok (dest, heap.set dest.handle (slots.set k (some val))) := by
  have hkval : (int ((k + 1 : Nat) : Int)).val = ((k + 1 : Nat) : Int) := int_nat_val (k + 1) hkLe
  have hbounds : 1 ≤ (int ((k + 1 : Nat) : Int)).val ∧
      (int ((k + 1 : Nat) : Int)).val ≤ (slots.length : Int) := by
    rw [hkval]; omega
  have htoNat : ((int ((k + 1 : Nat) : Int)).val - 1).toNat = k := by
    rw [hkval]; omega
  have hget : JuliaLean.base.array.vectorGet slots (int ((k + 1 : Nat) : Int)) =
      .ok (slots[k]) := by
    unfold JuliaLean.base.array.vectorGet
    rw [if_pos hbounds, htoNat, List.getElem?_eq_getElem hlt]
  have hset : JuliaLean.base.array.heapSet dest.handle val (int ((k + 1 : Nat) : Int)) heap =
      .ok ((), heap.set dest.handle (slots.set k (some val))) := by
    simp only [JuliaLean.base.array.heapSet, collect7_loop_vector_bind_run, collect7_heapSlots_run,
      hslots, collect7_vector_lift_run, hget, Except.map, htoNat]
    rfl
  have hstore : storeInbounds (dest.handle, int ((k + 1 : Nat) : Int)) val heap =
      .ok ((), heap.set dest.handle (slots.set k (some val))) := by
    simp only [storeInbounds, collect7_stored_bind_run, collect7_stored_get_run, hslots,
      if_pos hbounds, liftArray, hset, Except.mapError]
  unfold setDestination JuliaLean.base.array.setindexScalar JuliaLean.base.array.setindexTyped
  simp only [↓reduceIte, id_eq, collect7_stored_bind_run, StateT.pure, Pure.pure, Except.pure,
    hstore]

private theorem fillLoop_pos (dest : CollectionArray) (ranges : Region64)
    (hdom : Collection.RegionDomain ranges) (hne : ranges ≠ [])
    (hcardLe : Cardinality ranges ≤ 2 ^ 31)
    (before : CollectionHeap) (hhandle : dest.handle = before.length) :
    ∀ (rem k : Nat) (c : CI) (heap : CollectionHeap) (slots : List (Option CI)),
      k + 1 + rem = Cardinality ranges →
      Position ranges c k →
      heap.length = before.length + 1 →
      (∀ h < before.length, heap[h]? = before[h]?) →
      heap[before.length]? = some slots →
      slots.length = Cardinality ranges →
      (∀ j ≤ k, ∃ p, slots[j]? = some (some p) ∧ Position ranges p j) →
      ∃ (after : CollectionHeap) (slots' : List (Option CI)),
        JuliaLean.base.reduce.whileLoop
          (fun (state : FillState) => do
            let item ← (match state.iterator with
              | none => iterateFirst ranges
              | some previous => iterateNext ranges previous).mapError Sum.inr
            match item with
            | none => return .inl (dest, state.heap)
            | some (value, next) =>
              let i := JuliaLean.base.int.add state.counter (int 1)
              let (_, heap) ← setDestination dest value i state.heap
              return .inr ⟨some next, i, heap⟩)
          ⟨some (.positive c), int ((k + 1 : Nat) : Int), heap⟩ =
        some (.ok (dest, after)) ∧
        (∀ h < before.length, after[h]? = before[h]?) ∧
        after[before.length]? = some slots' ∧
        slots'.length = Cardinality ranges ∧
        ∀ ord < Cardinality ranges, ∃ p, slots'[ord]? = some (some p) ∧ Position ranges p ord := by
  intro rem
  induction rem with
  | zero =>
      intro k c heap slots hsum hpos hlen hpres hslots hslen hfilled
      have hnext := storedIterationNextCorrect_proven ranges c k hdom
        ((regionPosition_iff_position ranges c k).mpr hpos)
      have hnone : iterateStoredNext ranges c = .ok none := by
        cases hrun : iterateStoredNext ranges c with
        | error e => rw [hrun] at hnext; exact False.elim hnext
        | ok item =>
            rw [hrun] at hnext
            cases item with
            | none => rfl
            | some pair =>
                have hlt := position_lt_card ((regionPosition_iff_position ranges pair.1 (k + 1)).mp hnext.2)
                omega
      have hit : iterateNext ranges (.positive c) = .ok none := by
        unfold iterateNext; dsimp only; rw [hnone]; rfl
      refine ⟨heap, slots, ?_, hpres, hslots, hslen, ?_⟩
      · rw [JuliaLean.base.reduce.whileLoop]
        simp only [hit, Except.mapError, bind, Except.bind, pure, Except.pure]
      · intro ord hord
        exact hfilled ord (by omega)
  | succ rem ih =>
      intro k c heap slots hsum hpos hlen hpres hslots hslen hfilled
      have hnext := storedIterationNextCorrect_proven ranges c k hdom
        ((regionPosition_iff_position ranges c k).mpr hpos)
      have hsome : ∃ c', iterateStoredNext ranges c = .ok (some (c', c')) ∧ Position ranges c' (k + 1) := by
        cases hrun : iterateStoredNext ranges c with
        | error e => rw [hrun] at hnext; exact False.elim hnext
        | ok item =>
            rw [hrun] at hnext
            cases item with
            | none =>
                change k + 1 = Cardinality ranges at hnext
                omega
            | some pair =>
                obtain ⟨c', st'⟩ := pair
                obtain ⟨hst, hpos'⟩ := hnext
                subst st'
                exact ⟨c', rfl, (regionPosition_iff_position ranges c' (k + 1)).mp hpos'⟩
      obtain ⟨c', hnextRun, hpos'⟩ := hsome
      have hit : iterateNext ranges (.positive c) = .ok (some (c', .positive c')) := by
        unfold iterateNext; dsimp only; rw [hnextRun]; rfl
      have hadd : JuliaLean.base.int.add (int ((k + 1 : Nat) : Int)) (int 1) =
          int ((k + 2 : Nat) : Int) := int_nat_add_one (k + 1) (by omega)
      have hslotsD : heap[dest.handle]? = some slots := by rw [hhandle]; exact hslots
      have hset := setDestination_ok dest c' (k + 1) heap slots (by omega) hslotsD (by omega)
      let slots1 := slots.set (k + 1) (some c')
      let heap1 := heap.set before.length slots1
      have hset' : setDestination dest c' (int ((k + 2 : Nat) : Int)) heap = .ok (dest, heap1) := by
        simpa only [heap1, slots1, hhandle] using hset
      have hpres1 : ∀ h < before.length, heap1[h]? = before[h]? := by
        intro h hh
        rw [List.getElem?_set_ne (by omega : before.length ≠ h)]
        exact hpres h hh
      have hslots1 : heap1[before.length]? = some slots1 := by
        rw [List.getElem?_set_self (by omega)]
      have hslen1 : slots1.length = Cardinality ranges := by simp [slots1, hslen]
      have hfilled1 : ∀ j ≤ k + 1, ∃ p, slots1[j]? = some (some p) ∧ Position ranges p j := by
        intro j hj
        by_cases hjeq : j = k + 1
        · subst hjeq
          exact ⟨c', by rw [List.getElem?_set_self (by omega)], hpos'⟩
        · rw [List.getElem?_set_ne (by omega : k + 1 ≠ j)]
          exact hfilled j (by omega)
      obtain ⟨after, slots', hloop, hpresA, hslotsA, hslenA, hfilledA⟩ :=
        ih (k + 1) c' heap1 slots1 (by omega) hpos' (by simp [heap1, hlen])
          hpres1 hslots1 hslen1 hfilled1
      refine ⟨after, slots', ?_, hpresA, hslotsA, hslenA, hfilledA⟩
      rw [JuliaLean.base.reduce.whileLoop]
      simp only [hit, Except.mapError, bind, Except.bind, hadd, hset', pure, Except.pure]
      exact hloop

private theorem fillDestination_spec (dest : CollectionArray) (ranges : Region64)
    (hdom : Collection.RegionDomain ranges) (hcardLe : Cardinality ranges ≤ 2 ^ 31)
    (before : CollectionHeap) (hhandle : dest.handle = before.length) :
    ∃ (after : CollectionHeap) (slots : List (Option CI)),
      (fillDestination dest ranges (int 0) (before ++ [List.replicate (Cardinality ranges) none])).run =
        some (.ok (dest, after)) ∧
      (∀ h < before.length, after[h]? = before[h]?) ∧
      after[before.length]? = some slots ∧
      slots.length = Cardinality ranges ∧
      ∀ ord < Cardinality ranges, ∃ p, slots[ord]? = some (some p) ∧ Position ranges p ord := by
  let heap0 := before ++ [List.replicate (Cardinality ranges) none]
  have hlen0 : heap0.length = before.length + 1 := by simp [heap0]
  have hpres0 : ∀ h < before.length, heap0[h]? = before[h]? := by
    intro h hh
    simp only [heap0]
    rw [List.getElem?_append_left hh]
  have hslots0 : heap0[before.length]? = some (List.replicate (Cardinality ranges) none) := by
    simp [heap0]
  cases ranges with
  | nil =>
      have hhit0 : iterateFirst [] = .ok (some ([], .zero true)) := rfl
      have hhit1 : iterateNext [] (.zero true) = .ok none := rfl
      have hadd0 : JuliaLean.base.int.add (int 0) (int 1) = int 1 := by decide
      have hset0 := setDestination_ok dest [] 0 heap0 (List.replicate 1 none) (by decide)
        (by rw [hhandle]; exact hslots0) (by decide)
      have hset0' : setDestination dest [] (int 1) heap0 =
          .ok (dest, heap0.set before.length [some []]) := by
        have h1 : (int ((0 + 1 : Nat) : Int)) = int 1 := by decide
        have h2 : (List.replicate 1 (none : Option CI)).set 0 (some []) = [some []] := rfl
        rw [h1, h2, hhandle] at hset0
        exact hset0
      let heap1 := heap0.set before.length [some []]
      refine ⟨heap1, [some []], ?_, ?_, ?_, rfl, ?_⟩
      · unfold fillDestination
        change JuliaLean.base.reduce.whileLoop _ (⟨none, int 0, heap0⟩ : FillState) = _
        rw [JuliaLean.base.reduce.whileLoop]
        simp only [hhit0, Except.mapError, bind, Except.bind, hadd0, hset0', pure, Except.pure]
        rw [JuliaLean.base.reduce.whileLoop]
        simp only [hhit1]
        rfl
      · intro h hh
        rw [List.getElem?_set_ne (by omega : before.length ≠ h)]
        exact hpres0 h hh
      · rw [List.getElem?_set_self (by omega)]
      · intro ord hord
        have hcard0 : Cardinality [] = 1 := rfl
        rw [hcard0] at hord
        have ho0 : ord = 0 := by omega
        subst ho0
        exact ⟨[], rfl, rfl⟩
  | cons a rest =>
      have hne : a :: rest ≠ [] := by simp
      have hfirst := storedIterationFirstCorrect_proven (a :: rest) hdom
      by_cases hcz : Cardinality (a :: rest) = 0
      · have hnone : iterateStoredFirst (a :: rest) = .ok none := by
          cases hrun : iterateStoredFirst (a :: rest) with
          | error e => rw [hrun] at hfirst; exact False.elim hfirst
          | ok item =>
              rw [hrun] at hfirst
              cases item with
              | none => rfl
              | some pair =>
                  have hlt := position_lt_card ((regionPosition_iff_position (a :: rest) pair.1 0).mp hfirst.2)
                  omega
        have hit : iterateFirst (a :: rest) = .ok none := by
          unfold iterateFirst
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hnone, Except.map, Option.map_none]
        refine ⟨heap0, List.replicate (Cardinality (a :: rest)) none, ?_, hpres0, hslots0,
          by simp, fun ord hord => by omega⟩
        unfold fillDestination
        change JuliaLean.base.reduce.whileLoop _ (⟨none, int 0, heap0⟩ : FillState) = _
        rw [JuliaLean.base.reduce.whileLoop]
        simp only [hit, Except.mapError, bind, Except.bind, pure, Except.pure]
      · have hsome : ∃ c0, iterateStoredFirst (a :: rest) = .ok (some (c0, c0)) ∧ Position (a :: rest) c0 0 := by
          cases hrun : iterateStoredFirst (a :: rest) with
          | error e => rw [hrun] at hfirst; exact False.elim hfirst
          | ok item =>
              rw [hrun] at hfirst
              cases item with
              | none =>
                  change Cardinality (a :: rest) = 0 at hfirst
                  exact False.elim (hcz hfirst)
              | some pair =>
                  obtain ⟨c0, st0⟩ := pair
                  obtain ⟨hst0, hpos0⟩ := hfirst
                  subst st0
                  exact ⟨c0, rfl, (regionPosition_iff_position (a :: rest) c0 0).mp hpos0⟩
        obtain ⟨c0, hfirstRun, hpos0⟩ := hsome
        have hit : iterateFirst (a :: rest) = .ok (some (c0, .positive c0)) := by
          unfold iterateFirst
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hfirstRun, Except.map, Option.map]
        have hadd0 : JuliaLean.base.int.add (int 0) (int 1) = int ((0 + 1 : Nat) : Int) := by decide
        have hset0 := setDestination_ok dest c0 0 heap0 (List.replicate (Cardinality (a :: rest)) none)
          (by omega) (by rw [hhandle]; exact hslots0) (by simp; omega)
        let slots1 := (List.replicate (Cardinality (a :: rest)) none).set 0 (some c0)
        let heap1 := heap0.set before.length slots1
        have hset0' : setDestination dest c0 (int ((0 + 1 : Nat) : Int)) heap0 = .ok (dest, heap1) := by
          simpa only [heap1, slots1, hhandle] using hset0
        have hpres1 : ∀ h < before.length, heap1[h]? = before[h]? := by
          intro h hh
          rw [List.getElem?_set_ne (by omega : before.length ≠ h)]
          exact hpres0 h hh
        have hslots1 : heap1[before.length]? = some slots1 := by
          rw [List.getElem?_set_self (by omega)]
        have hslen1 : slots1.length = Cardinality (a :: rest) := by simp [slots1]
        have hfilled1 : ∀ j ≤ 0, ∃ p, slots1[j]? = some (some p) ∧ Position (a :: rest) p j := by
          intro j hj
          have hj0 : j = 0 := by omega
          subst hj0
          exact ⟨c0, by rw [List.getElem?_set_self (by simp; omega)], hpos0⟩
        obtain ⟨after, slots', hloop, hpresA, hslotsA, hslenA, hfilledA⟩ :=
          fillLoop_pos dest (a :: rest) hdom hne hcardLe before hhandle (Cardinality (a :: rest) - 1) 0 c0
            heap1 slots1 (by omega) hpos0 (by simp [heap1, hlen0]) hpres1 hslots1 hslen1 hfilled1
        refine ⟨after, slots', ?_, hpresA, hslotsA, hslenA, hfilledA⟩
        unfold fillDestination
        let step : FillState → Except CollectionFailure (Sum (CollectionArray × CollectionHeap) FillState) :=
          fun state => do
            let item ← (match state.iterator with
              | none => iterateFirst (a :: rest)
              | some previous => iterateNext (a :: rest) previous).mapError Sum.inr
            match item with
            | none => return .inl (dest, state.heap)
            | some (value, next) =>
              let i := JuliaLean.base.int.add state.counter (int 1)
              let (_, heap) ← setDestination dest value i state.heap
              return .inr ⟨some next, i, heap⟩
        have hstep0 : step ⟨none, int 0, heap0⟩ =
            .ok (.inr ⟨some (.positive c0), int ((0 + 1 : Nat) : Int), heap1⟩) := by
          dsimp only [step]
          simp only [hit, Except.mapError, bind, Except.bind, hadd0, hset0', pure, Except.pure]
        change JuliaLean.base.reduce.whileLoop step ⟨none, int 0, heap0⟩ = _
        rw [JuliaLean.base.reduce.whileLoop, hstep0]
        exact hloop

private theorem checkindexOneTo_true_of_bounds (n i : Nat) (h1 : 1 ≤ i) (hle : i ≤ n) (hn : n ≤ 2 ^ 31) :
    JuliaLean.base.abstractarray.checkindexOneTo (int (n : Int)) (int (i : Int)) = true := by
  unfold JuliaLean.base.abstractarray.checkindexOneTo
  rw [decide_eq_true_eq]
  have hnv : (int (n : Int)).val = (n : Int) := int_nat_val n hn
  have hiv : (int (i : Int)).val = (i : Int) := int_nat_val i (by omega)
  have hsub : (int (i : Int) - JInt.lit .i64 1).val = ((i - 1 : Nat) : Int) := by
    change wrapInt .i64 ((int (i : Int)).val - (JInt.lit .i64 1).val) = _
    have h1v : (JInt.lit .i64 1).val = 1 := by decide
    rw [hiv, h1v]
    have hcast : (i : Int) - 1 = ((i - 1 : Nat) : Int) := by omega
    rw [hcast]
    exact wrapInt_of_inRange .i64 _ (by
      change -9223372036854775808 ≤ ((i - 1 : Nat) : Int) ∧ ((i - 1 : Nat) : Int) ≤ 9223372036854775807
      omega)
  have hrem1 : (JInt.rem IntTy.i64.toUnsigned (int (i : Int) - JInt.lit .i64 1)).val = ((i - 1 : Nat) : Int) := by
    change wrapInt .u64 (int (i : Int) - JInt.lit .i64 1).val = _
    rw [hsub]
    exact wrapInt_of_inRange .u64 _ (by
      change 0 ≤ ((i - 1 : Nat) : Int) ∧ ((i - 1 : Nat) : Int) ≤ 18446744073709551615
      omega)
  have hrem2 : (JInt.rem IntTy.i64.toUnsigned (int (n : Int))).val = (n : Int) := by
    change wrapInt .u64 (int (n : Int)).val = _
    rw [hnv]
    exact wrapInt_of_inRange .u64 _ (by
      change 0 ≤ (n : Int) ∧ (n : Int) ≤ 18446744073709551615
      omega)
  rw [hrem1, hrem2]
  omega

private theorem arrayProductInput_eq_card (ranges : Region64)
    (hnonneg : ∀ r ∈ ranges, match r with | .oneTo u => 0 ≤ u.stop.val | _ => True) :
    SetContracts.ArrayProductInput ranges = (Cardinality ranges : Int) := by
  unfold SetContracts.ArrayProductInput Cardinality
  induction ranges with
  | nil => simp
  | cons a rs ih =>
      have ha := hnonneg a List.mem_cons_self
      have hrs := ih (fun r hr => hnonneg r (List.mem_cons_of_mem _ hr))
      simp only [List.map_cons, List.prod_cons, Int.natCast_mul]
      rw [hrs]
      congr 1
      cases a with
      | oneTo u =>
          dsimp only at ha ⊢
          rw [mix7_oneTo_cardinality u.stop ha, Int.toNat_of_nonneg ha]
      | unit _ => rfl
      | stepped _ => rfl

private theorem regionLength64_reasonable (ranges : Region64)
    (hdom : Collection.RegionDomain ranges)
    (hnonneg : ∀ r ∈ ranges, match r with | .oneTo u => 0 ≤ u.stop.val | _ => True)
    (hcardLe : Cardinality ranges ≤ 2 ^ 31) :
    RegionSetDependencies.regionLength64 ranges = .ok (int (Cardinality ranges : Int)) ∧
    RegionSetDependencies.regionIsEmpty64 ranges = .ok (decide (Cardinality ranges = 0)) := by
  have hdom' : Models1Group5.RegionDomain ranges := hdom
  obtain ⟨len, hlen, hmod, emp, hemp, hiff⟩ := Models1G5RegionArrayMachineProduct_proven ranges hdom'
  have hprod : SetContracts.ArrayProductInput ranges = (Cardinality ranges : Int) :=
    arrayProductInput_eq_card ranges hnonneg
  have hlenEq : len = int (Cardinality ranges : Int) := by
    apply Subtype.ext
    rw [int_nat_val (Cardinality ranges) hcardLe]
    have hlb := len.property
    change -9223372036854775808 ≤ len.val ∧ len.val ≤ 9223372036854775807 at hlb
    rw [hprod] at hmod
    change (len.val - (Cardinality ranges : Int)) % 18446744073709551616 = 0 at hmod
    omega
  have hempEq : emp = decide (Cardinality ranges = 0) := by
    rw [hprod] at hiff
    by_cases hz : Cardinality ranges = 0
    · rw [decide_eq_true hz]
      exact hiff.mpr (by rw [hz]; decide)
    · rw [decide_eq_false hz]
      cases emp with
      | false => rfl
      | true =>
          have hm := hiff.mp rfl
          change ((Cardinality ranges : Int)) % 18446744073709551616 = 0 at hm
          omega
  rw [hlenEq] at hlen
  rw [hempEq] at hemp
  exact ⟨hlen, hemp⟩

private theorem copyToFresh_eval (dest : CollectionArray) (ranges : Region64)
    (heap0 : CollectionHeap) (lastVal : I64)
    (hemp : RegionSetDependencies.regionIsEmpty64 ranges = .ok false)
    (hfd : firstLinear (destinationLinear dest) = .ok (int 1))
    (hfs : firstLinear (linearIndicesUnitStored ranges) = .ok (int 1))
    (hleft : linearBounds (destinationLinear dest) (int 1) = .ok true)
    (hls : lastLinear (linearIndicesUnitStored ranges) = .ok lastVal)
    (hright : linearBounds (destinationLinear dest) lastVal = .ok true)
    (haddL : JuliaLean.base.int.add lastVal (int 0) = lastVal) :
    (copyToFresh dest ranges heap0).run = (fillDestination dest ranges (int 0) heap0).run := by
  have hsub11 : JuliaLean.base.int.sub (int 1) (int 1) = int 0 := Subtype.ext (by decide)
  have hadd10 : JuliaLean.base.int.add (int 1) (int 0) = int 1 := Subtype.ext (by decide)
  have hleft' : linearBounds (destinationLinear dest)
      (JuliaLean.base.int.add (int 1) (JuliaLean.base.int.sub (int 1) (int 1))) = .ok true := by
    rw [hsub11, hadd10]; exact hleft
  have hright' : linearBounds (destinationLinear dest)
      (JuliaLean.base.int.add lastVal (JuliaLean.base.int.sub (int 1) (int 1))) = .ok true := by
    rw [hsub11, haddL]; exact hright
  unfold copyToFresh
  refine (collect_bind_liftRegion_ok _ _ hemp _ heap0).trans ?_
  refine (collect_ite_false false rfl _ _ heap0).trans ?_
  refine (collect_bind_liftRegion_ok _ _ hfd _ heap0).trans ?_
  refine (collect_bind_liftRegion_ok _ _ hfs _ heap0).trans ?_
  refine (collect_bind_liftRegion_ok _ _ hleft' _ heap0).trans ?_
  refine (collect_bind_liftRegion_ok _ _ hls _ heap0).trans ?_
  refine (collect_bind_liftRegion_ok _ _ hright' _ heap0).trans ?_
  refine (collect_ite_false (!(true && true)) rfl _ _ heap0).trans ?_
  exact congrArg (fun k => (fillDestination dest ranges k heap0).run) hsub11

private theorem dest_axes_eq (dest : CollectionArray) (ranges : Region64)
    (hdestDims : dest.dimensions = ranges.map rangeCardinality) :
    arrayAxes dest = ranges.map (fun r => .oneTo ⟨int (rangeCardinality r : Int)⟩) := by
  unfold arrayAxes
  rw [hdestDims, List.map_map]
  rfl

private theorem dest_linear_inds (dest : CollectionArray) :
    (destinationLinear dest).indices = arrayAxes dest := by
  unfold destinationLinear
  cases arrayAxes dest <;> simp [JuliaLean.base.indices.LinearIndices_Tuple0]

private theorem dest_axes_domain (ranges : Region64) (hdom : Collection.RegionDomain ranges) :
    Collection.RegionDomain (ranges.map (fun r => OrdinalRange64.oneTo ⟨int (rangeCardinality r : Int)⟩)) := by
  refine ⟨?_, ?_⟩
  · rw [List.length_map]; exact hdom.1
  · intro a ha
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
    trivial

private theorem dest_axes_nonneg (ranges : Region64)
    (hcardAxisLe : ∀ r ∈ ranges, rangeCardinality r ≤ 2 ^ 31) :
    ∀ a ∈ ranges.map (fun r => OrdinalRange64.oneTo ⟨int (rangeCardinality r : Int)⟩),
      match a with | .oneTo u => 0 ≤ u.stop.val | _ => True := by
  intro a ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  dsimp only
  rw [int_nat_val (rangeCardinality r) (hcardAxisLe r hr)]
  exact Int.natCast_nonneg _

private theorem dest_axes_card :
    ∀ (ranges : Region64),
      (∀ r ∈ ranges, rangeCardinality r ≤ 2 ^ 31) →
      Cardinality (ranges.map (fun r => OrdinalRange64.oneTo ⟨int (rangeCardinality r : Int)⟩)) =
        Cardinality ranges
  | [], _ => rfl
  | r :: rs, hle => by
      have hrLe := hle r List.mem_cons_self
      have hnn : 0 ≤ (int (rangeCardinality r : Int)).val := by
        rw [int_nat_val (rangeCardinality r) hrLe]; exact Int.natCast_nonneg _
      have h1 : rangeCardinality (.oneTo ⟨int (rangeCardinality r : Int)⟩) = rangeCardinality r := by
        rw [mix7_oneTo_cardinality _ hnn, int_nat_val (rangeCardinality r) hrLe, Int.toNat_natCast]
      have ih := dest_axes_card rs (fun a ha => hle a (List.mem_cons_of_mem _ ha))
      unfold Cardinality at ih ⊢
      simp only [List.map_cons, List.prod_cons, h1, ih]

private theorem dest_firstLinear (dest : CollectionArray) (ranges : Region64)
    (hdestDims : dest.dimensions = ranges.map rangeCardinality) :
    firstLinear (destinationLinear dest) = .ok (int 1) := by
  have hdestAxesEq := dest_axes_eq dest ranges hdestDims
  unfold firstLinear
  rw [dest_linear_inds dest]
  cases hda : arrayAxes dest with
  | nil => rfl
  | cons x xs =>
      cases xs with
      | nil =>
          have hx : ∃ r ∈ ranges, x = .oneTo ⟨int (rangeCardinality r : Int)⟩ := by
            have hmem : x ∈ arrayAxes dest := by rw [hda]; exact List.mem_cons_self
            rw [hdestAxesEq] at hmem
            obtain ⟨r, hr, heq⟩ := List.mem_map.mp hmem
            exact ⟨r, hr, heq.symm⟩
          obtain ⟨r, _, rfl⟩ := hx
          unfold regionRangeAxis rangeLength
          rfl
      | cons _ _ => rfl

private theorem src_first_last_linear (ranges : Region64)
    (hlenR : RegionSetDependencies.regionLength64 ranges = .ok (int (Cardinality ranges : Int)))
    (haxes : regionAxes ranges = .ok (ranges.map (fun r => .oneTo ⟨int (rangeCardinality r : Int)⟩))) :
    firstLinear (linearIndicesUnitStored ranges) = .ok (int 1) ∧
    lastLinear (linearIndicesUnitStored ranges) = .ok (int (Cardinality ranges : Int)) := by
  have haxSingle : ∀ r, ranges = [r] →
      regionRangeAxis r = .ok (.oneTo ⟨int (rangeCardinality r : Int)⟩) := by
    intro r hr
    have hax := haxes
    rw [hr] at hax
    simp only [regionAxes, List.mapM_cons, List.mapM_nil, List.map_cons, List.map_nil,
      bind, Except.bind, pure, Except.pure] at hax
    cases hrr : regionRangeAxis r with
    | error e => rw [hrr] at hax; cases hax
    | ok y =>
        rw [hrr] at hax
        have hy := List.cons.inj (Except.ok.inj hax)
        rw [hy.1]
  constructor
  · unfold firstLinear linearIndicesUnitStored
    dsimp only
    cases hr : ranges with
    | nil => rfl
    | cons r rs =>
        cases rs with
        | nil =>
            dsimp only
            rw [haxSingle r hr]
            rfl
        | cons _ _ => rfl
  · unfold lastLinear linearIndicesUnitStored
    dsimp only
    cases hr : ranges with
    | nil => simpa [hr] using hlenR
    | cons r rs =>
        cases rs with
        | nil =>
            dsimp only
            have hcard1 : Cardinality [r] = rangeCardinality r := by unfold Cardinality; simp
            rw [haxSingle r hr, hcard1]
            rfl
        | cons _ _ => simpa [hr] using hlenR

private theorem dest_linearBounds (dest : CollectionArray) (ranges : Region64)
    (hdom : Collection.RegionDomain ranges)
    (hcardAxisLe : ∀ r ∈ ranges, rangeCardinality r ≤ 2 ^ 31)
    (hcardLe : Cardinality ranges ≤ 2 ^ 31)
    (hdestDims : dest.dimensions = ranges.map rangeCardinality)
    (k : Nat) (hk1 : 1 ≤ k) (hkle : k ≤ Cardinality ranges) :
    linearBounds (destinationLinear dest) (int (k : Int)) = .ok true := by
  have hdestAxesEq := dest_axes_eq dest ranges hdestDims
  have hdestDom : Collection.RegionDomain (arrayAxes dest) := by
    rw [hdestAxesEq]; exact dest_axes_domain ranges hdom
  have hdestNonneg : ∀ r ∈ arrayAxes dest, match r with | .oneTo u => 0 ≤ u.stop.val | _ => True := by
    rw [hdestAxesEq]; exact dest_axes_nonneg ranges hcardAxisLe
  have hdestCard : Cardinality (arrayAxes dest) = Cardinality ranges := by
    rw [hdestAxesEq]; exact dest_axes_card ranges hcardAxisLe
  unfold linearBounds
  rw [dest_linear_inds dest]
  have hchk : JuliaLean.base.abstractarray.checkindexOneTo
      (int (Cardinality ranges : Int)) (int (k : Int)) = true :=
    checkindexOneTo_true_of_bounds (Cardinality ranges) k hk1 hkle hcardLe
  have hlenD0 := (regionLength64_reasonable (arrayAxes dest) hdestDom hdestNonneg
    (hdestCard.symm ▸ hcardLe)).1
  rw [hdestCard] at hlenD0
  have honeTo := mix7_oneTo_nonneg (int (Cardinality ranges : Int)) (by
    rw [int_nat_val (Cardinality ranges) hcardLe]; exact Int.natCast_nonneg _)
  cases hda : arrayAxes dest with
  | nil =>
      rw [hda] at hlenD0
      dsimp only
      rw [hlenD0]
      simp only [bind, Except.bind, honeTo, pure, Except.pure, rangeLast, hchk]
  | cons x xs =>
      cases xs with
      | nil =>
          have hxEq : x = .oneTo ⟨int (Cardinality ranges : Int)⟩ := by
            cases hr : ranges with
            | nil => rw [hr] at hdestAxesEq; simp [hdestAxesEq] at hda
            | cons r rs =>
                cases rs with
                | nil =>
                    rw [hr] at hdestAxesEq
                    simp only [List.map_cons, List.map_nil] at hdestAxesEq
                    have hx := (List.cons.inj (hda.symm.trans hdestAxesEq)).1
                    have hcr : Cardinality [r] = rangeCardinality r := by unfold Cardinality; simp
                    rw [hx, hcr]
                | cons _ _ => rw [hr] at hdestAxesEq; simp [hdestAxesEq] at hda
          rw [hxEq]
          dsimp only
          have hax1 : regionRangeAxis (.oneTo ⟨int (Cardinality ranges : Int)⟩) =
              .ok (.oneTo ⟨int (Cardinality ranges : Int)⟩) := rfl
          rw [hax1]
          simp only [bind, Except.bind, pure, Except.pure, rangeLast, hchk]
      | cons y ys =>
          rw [hda] at hlenD0
          dsimp only
          rw [hlenD0]
          simp only [bind, Except.bind, honeTo, pure, Except.pure, rangeLast, hchk]

private theorem copyToFresh_reasonable (dest : CollectionArray) (ranges : Region64)
    (heap0 : CollectionHeap)
    (hdom : Collection.RegionDomain ranges)
    (hnonneg : ∀ r ∈ ranges, match r with | .oneTo u => 0 ≤ u.stop.val | _ => True)
    (hcardAxisLe : ∀ r ∈ ranges, rangeCardinality r ≤ 2 ^ 31)
    (hcardLe : Cardinality ranges ≤ 2 ^ 31)
    (hposC : 0 < Cardinality ranges)
    (hdestDims : dest.dimensions = ranges.map rangeCardinality)
    (haxes : regionAxes ranges = .ok (ranges.map (fun r => .oneTo ⟨int (rangeCardinality r : Int)⟩))) :
    (copyToFresh dest ranges heap0).run = (fillDestination dest ranges (int 0) heap0).run := by
  have ⟨hlenR, hempR⟩ := regionLength64_reasonable ranges hdom hnonneg hcardLe
  have hemp : RegionSetDependencies.regionIsEmpty64 ranges = .ok false := by
    rw [hempR, decide_eq_false (Nat.ne_of_gt hposC)]
  have hfd := dest_firstLinear dest ranges hdestDims
  have ⟨hfs, hls⟩ := src_first_last_linear ranges hlenR haxes
  have hleft : linearBounds (destinationLinear dest) (int 1) = .ok true := by
    simpa only [Int.natCast_one] using
      dest_linearBounds dest ranges hdom hcardAxisLe hcardLe hdestDims 1 (Nat.le_refl 1) hposC
  have hright := dest_linearBounds dest ranges hdom hcardAxisLe hcardLe hdestDims
    (Cardinality ranges) hposC (Nat.le_refl _)
  have haddL := int_nat_add_zero (Cardinality ranges) hcardLe
  exact copyToFresh_eval dest ranges heap0 (int (Cardinality ranges : Int))
    hemp hfd hfs hleft hls hright haddL

private theorem collectIndices_reasonable (layout : JuliaLean.base.array.MemoryLayout)
    (ranges : Region64) (dimensions : CI) (heap : CollectionHeap)
    (dest : CollectionArray) (heap0 : CollectionHeap)
    (hdimsLen : dimensions.length = ranges.length)
    (hallocOk : allocate layout ranges dimensions heap = .ok (dest, heap0))
    (hempR : RegionSetDependencies.regionIsEmpty64 ranges = .ok (decide (Cardinality ranges = 0))) :
    (collectIndices layout (dimensions.map (fun d => .oneTo ⟨d⟩)) ranges heap).run =
      if Cardinality ranges = 0 then some (.ok (dest, heap0))
      else (copyToFresh dest ranges heap0).run := by
  have haxesStops : (dimensions.map (fun d => OrdinalRange64.oneTo ⟨d⟩)).map rangeLast = dimensions :=
    scalar7_counts_stops dimensions
  cases hdimsCases : dimensions with
  | nil =>
      have hrnil : ranges = [] := by
        rw [hdimsCases] at hdimsLen
        cases ranges with
        | nil => rfl
        | cons _ _ => simp at hdimsLen
      subst hrnil
      have hallocNil : allocate layout [] [] heap = .ok (dest, heap0) := by
        simpa [hdimsCases] using hallocOk
      unfold collectIndices
      simp only [List.map_nil, List.isEmpty_nil, ↓reduceIte,
        JuliaLean.base.array.collectIndicesZero]
      rw [collect_bind_liftStored, hallocNil]
      dsimp only
      rw [collect_bind_liftRegion, hempR]
      have hne0 : ¬ (Cardinality [] = 0) := by decide
      simp only [decide_eq_false hne0, Bool.false_eq_true, ↓reduceIte, if_neg hne0]
  | cons d ds =>
      unfold collectIndices
      simp only [List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        JuliaLean.base.array.collectIndicesOneTo]
      have hstops : rangeLast (.oneTo ⟨d⟩) :: (ds.map (fun d => OrdinalRange64.oneTo ⟨d⟩)).map rangeLast =
          dimensions := by
        simpa [hdimsCases] using haxesStops
      rw [hstops, collect_bind_liftStored, hallocOk]
      dsimp only
      rw [collect_bind_liftRegion, hempR]
      by_cases hcz : Cardinality ranges = 0
      · rw [decide_eq_true hcz, if_pos hcz]; rfl
      · rw [decide_eq_false hcz, if_neg hcz]; rfl

private theorem collectGeneral_eval (layout : JuliaLean.base.array.MemoryLayout)
    (ranges : Region64) (dimensions : CI) (dest : CollectionArray)
    (heap heap' : CollectionHeap)
    (hsize : regionSize ranges = .ok dimensions)
    (halloc : allocate layout ranges dimensions heap = .ok (dest, heap')) :
    (collectGeneral layout ranges heap).run =
      (fillDestination dest ranges (int 0) heap').run := by
  unfold collectGeneral
  refine (collect_bind_liftRegion_ok _ _ hsize _ heap).trans ?_
  exact collect_bind_liftStored_ok _ _ _ _ halloc _

private theorem collectUnit_eval (layout : JuliaLean.base.array.MemoryLayout)
    (ranges axes : Region64) (heap : CollectionHeap)
    (haxes : regionAxes ranges = .ok axes) :
    (collectUnit layout ranges heap).run =
      (collectIndices layout axes ranges heap).run := by
  unfold collectUnit
  exact collect_bind_liftRegion_ok _ _ haxes _ heap

private def freshDest (ranges : Region64) (heap : CollectionHeap) : CollectionArray :=
  ⟨heap.length, ranges.length, ranges.map rangeCardinality,
    (ranges.map rangeCardinality).map (fun n => ((1 : Int), n))⟩

private theorem reasonable_nonneg (layout : JuliaLean.base.array.MemoryLayout)
    (ranges : Region64) (hadm : AllocationAdmitted layout (DimensionValues ranges)) :
    ∀ r ∈ ranges, match r with | .oneTo u => 0 ≤ u.stop.val | _ => True := by
  intro r hr
  cases r with
  | oneTo u => exact hadm.1 u.stop.val (List.mem_map.mpr ⟨.oneTo u, hr, rfl⟩)
  | unit _ => trivial
  | stepped _ => trivial

private theorem reasonable_axis_le (ranges : Region64)
    (hshape : JuliaLean.Reasonable.ReasonableShape (ranges.map (fun axis => (rangeCardinality axis : Int)))) :
    ∀ r ∈ ranges, rangeCardinality r ≤ 2 ^ 31 := by
  intro r hr
  have hb := hshape.2.1 (rangeCardinality r : Int) (List.mem_map.mpr ⟨r, hr, rfl⟩)
  have hpow : ((2 ^ 31 : Nat) : Int) = (2 : Int) ^ 31 := Int.natCast_pow 2 31
  exact Int.ofNat_le.mp (hpow.symm ▸ hb.2)

private theorem reasonable_dimValues :
    ∀ (ranges : Region64),
      (∀ r ∈ ranges, match r with | .oneTo u => 0 ≤ u.stop.val | _ => True) →
      (∀ r ∈ ranges, rangeCardinality r ≤ 2 ^ 31) →
      DimensionValues ranges = ranges.map (fun r => (rangeCardinality r : Int))
  | [], _, _ => rfl
  | r :: rs, hnn, hle => by
      have h1 : DimensionValue r = (rangeCardinality r : Int) := by
        have hrLe := hle r List.mem_cons_self
        have hrNn := hnn r List.mem_cons_self
        cases r with
        | oneTo u =>
            change u.stop.val = (rangeCardinality (.oneTo u) : Int)
            rw [mix7_oneTo_cardinality u.stop hrNn, Int.toNat_of_nonneg hrNn]
        | unit u => exact signed64_nat_eq (rangeCardinality (.unit u)) hrLe
        | stepped s => exact signed64_nat_eq (rangeCardinality (.stepped s)) hrLe
      have ih := reasonable_dimValues rs
        (fun a ha => hnn a (List.mem_cons_of_mem _ ha))
        (fun a ha => hle a (List.mem_cons_of_mem _ ha))
      unfold DimensionValues at ih ⊢
      simp only [List.map_cons, h1, ih]

private theorem reasonable_dims_toNat (ranges : Region64)
    (hdimVals : DimensionValues ranges = ranges.map (fun r => (rangeCardinality r : Int))) :
    (DimensionValues ranges).map Int.toNat = ranges.map rangeCardinality ∧
    (DimensionValues ranges).map (fun d => ((1 : Int), d.toNat)) =
      (ranges.map rangeCardinality).map (fun n => ((1 : Int), n)) := by
  rw [hdimVals]
  clear hdimVals
  induction ranges with
  | nil => exact ⟨rfl, rfl⟩
  | cons r rs ih =>
      simp only [List.map_cons, Int.toNat_natCast, ih.1, ih.2, and_self]

private theorem reasonable_dims_eq :
    ∀ (ranges : Region64) (dimensions : CI),
      dimensions.map (·.val) = ranges.map (fun r => (rangeCardinality r : Int)) →
      (∀ r ∈ ranges, rangeCardinality r ≤ 2 ^ 31) →
      dimensions = ranges.map (fun r => int (rangeCardinality r : Int))
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | r :: rs, d :: ds, h, hle => by
      simp only [List.map_cons, List.cons.injEq] at h
      have hd : d = int (rangeCardinality r : Int) := by
        apply Subtype.ext
        rw [h.1, int_nat_val (rangeCardinality r) (hle r List.mem_cons_self)]
      have hds := reasonable_dims_eq rs ds h.2 (fun a ha => hle a (List.mem_cons_of_mem _ ha))
      rw [hd, hds, List.map_cons]

private theorem reasonable_alloc_ok (layout : JuliaLean.base.array.MemoryLayout)
    (ranges : Region64) (dimensions : CI) (heap : CollectionHeap)
    (hvals : dimensions.map (·.val) = DimensionValues ranges)
    (hdimToNat : (DimensionValues ranges).map Int.toNat = ranges.map rangeCardinality)
    (hadm : AllocationAdmitted layout (DimensionValues ranges)) :
    allocate layout ranges dimensions heap =
      .ok (freshDest ranges heap, heap ++ [List.replicate (Cardinality ranges) none]) := by
  have hnone : collect7_arrayAllocError layout (dimensions.map (·.val)) = none :=
    (collect7_allocError_none_iff layout dimensions).mpr (by rw [hvals]; exact hadm)
  unfold allocate liftArray
  change ((JuliaLean.base.array.heapArrayUndef (fun _ : Nat => some layout)
    ranges.length dimensions).run heap).mapError Sum.inl = _
  rw [collect7_heapArrayUndef_run (fun _ : Nat => some layout) ranges.length layout rfl dimensions heap]
  unfold collect7_allocOutcome
  rw [hnone]
  simp only [Except.mapError, hvals, hdimToNat]
  rfl

private theorem collection_allocate_reasonable (layout : JuliaLean.base.array.MemoryLayout)
    (ranges : Region64) (heap : CollectionHeap)
    (hshape : JuliaLean.Reasonable.ReasonableShape (ranges.map (fun axis => (rangeCardinality axis : Int))))
    (hdom : Collection.RegionDomain ranges)
    (hadm : AllocationAdmitted layout (DimensionValues ranges)) :
    ∃ dimensions : CI,
      regionSize ranges = .ok dimensions ∧
      regionAxes ranges = .ok (dimensions.map (fun d => .oneTo ⟨d⟩)) ∧
      dimensions.length = ranges.length ∧
      dimensions = ranges.map (fun r => int (rangeCardinality r : Int)) ∧
      (∀ r ∈ ranges, match r with | .oneTo u => 0 ≤ u.stop.val | _ => True) ∧
      (∀ r ∈ ranges, rangeCardinality r ≤ 2 ^ 31) ∧
      Cardinality ranges ≤ 2 ^ 31 ∧
      (freshDest ranges heap).dimensions = (DimensionValues ranges).map Int.toNat ∧
      (freshDest ranges heap).axes = (DimensionValues ranges).map (fun d => ((1 : Int), d.toNat)) ∧
      allocate layout ranges dimensions heap =
        .ok (freshDest ranges heap, heap ++ [List.replicate (Cardinality ranges) none]) := by
  have hnonneg := reasonable_nonneg layout ranges hadm
  have hcardAxisLe := reasonable_axis_le ranges hshape
  have hcardLe : Cardinality ranges ≤ 2 ^ 31 := by
    rw [← shapeTotalLength_card ranges]
    exact hshape.2.2
  have hdimVals := reasonable_dimValues ranges hnonneg hcardAxisLe
  have ⟨hdimToNat, hdimAxes⟩ := reasonable_dims_toNat ranges hdimVals
  obtain ⟨dimensions, hsize, hvals, haxes⟩ := collect7_dimensions_run ranges hdom
  have hdimsEq := reasonable_dims_eq ranges dimensions (hvals.trans hdimVals) hcardAxisLe
  have hlenD : dimensions.length = ranges.length := by
    rw [hdimsEq, List.length_map]
  have hallocOk := reasonable_alloc_ok layout ranges dimensions heap hvals hdimToNat hadm
  exact ⟨dimensions, hsize, haxes, hlenD, hdimsEq, hnonneg, hcardAxisLe, hcardLe,
    hdimToNat.symm, hdimAxes.symm, hallocOk⟩

theorem collectionGeometryAndErrorsReasonable_proven : CollectionGeometryAndErrorsReasonable := by
  intro method layout ranges heap hshape hdom hheap hlay hmeth
  open Classical in
  by_cases hadm : AllocationAdmitted layout (DimensionValues ranges)
  · obtain ⟨dimensions, hsize, haxes, hlenD, hdimsEq, hnonneg, hcardAxisLe, hcardLe,
        hdestDims, hdestAxes, hallocOk⟩ :=
      collection_allocate_reasonable layout ranges heap hshape hdom hadm
    have hfillSpec := fillDestination_spec (freshDest ranges heap) ranges hdom hcardLe heap rfl
    have hgeneralOk : ∃ after, (collectGeneral layout ranges heap).run =
          some (.ok (freshDest ranges heap, after)) ∧
        CollectedGeometry ranges heap (freshDest ranges heap) after := by
      obtain ⟨after, slots, hfill, hpres, hslots, hslen, hfilled⟩ := hfillSpec
      refine ⟨after, ?_, ⟨rfl, hdestDims, hdestAxes, hpres, slots, hslots, hslen, hfilled⟩⟩
      rw [collectGeneral_eval layout ranges dimensions (freshDest ranges heap) heap _ hsize hallocOk]
      exact hfill
    have hunitOk : ∃ after, (collectUnit layout ranges heap).run =
          some (.ok (freshDest ranges heap, after)) ∧
        CollectedGeometry ranges heap (freshDest ranges heap) after := by
      have ⟨_, hempR⟩ := regionLength64_reasonable ranges hdom hnonneg hcardLe
      have hcollectInd := collectIndices_reasonable layout ranges dimensions heap
        (freshDest ranges heap) (heap ++ [List.replicate (Cardinality ranges) none]) hlenD hallocOk hempR
      by_cases hcz : Cardinality ranges = 0
      · refine ⟨heap ++ [List.replicate (Cardinality ranges) none], ?_, ?_⟩
        · rw [collectUnit_eval layout ranges _ heap haxes, hcollectInd, if_pos hcz]
        · refine ⟨rfl, hdestDims, hdestAxes, ?_, List.replicate (Cardinality ranges) none,
            by show (heap ++ [List.replicate (Cardinality ranges) none])[heap.length]? = _; simp,
            by simp, fun ord hord => by omega⟩
          intro h hh
          rw [List.getElem?_append_left hh]
      · have hposC : 0 < Cardinality ranges := by omega
        have haxesR : regionAxes ranges =
            .ok (ranges.map (fun r => .oneTo ⟨int (rangeCardinality r : Int)⟩)) := by
          rw [haxes, hdimsEq, List.map_map]; rfl
        have hcopy := copyToFresh_reasonable (freshDest ranges heap) ranges
          (heap ++ [List.replicate (Cardinality ranges) none]) hdom hnonneg hcardAxisLe hcardLe
          hposC rfl haxesR
        obtain ⟨after, slots, hfill, hpres, hslots, hslen, hfilled⟩ := hfillSpec
        refine ⟨after, ?_, ⟨rfl, hdestDims, hdestAxes, hpres, slots, hslots, hslen, hfilled⟩⟩
        rw [collectUnit_eval layout ranges _ heap haxes, hcollectInd, if_neg hcz, hcopy]
        exact hfill
    cases method with
    | unit =>
        obtain ⟨after, hrun, hgeom⟩ := hunitOk
        unfold RunCollection
        rw [hrun]
        exact hgeom
    | general =>
        obtain ⟨after, hrun, hgeom⟩ := hgeneralOk
        unfold RunCollection
        rw [hrun]
        exact hgeom
    | selected =>
        unfold RunCollection collectRegion
        by_cases hall : ranges.all LinearIndicesClosed.isUnitTag = true
        · rw [if_pos hall]
          obtain ⟨after, hrun, hgeom⟩ := hunitOk
          rw [hrun]; exact hgeom
        · rw [if_neg hall]
          obtain ⟨after, hrun, hgeom⟩ := hgeneralOk
          rw [hrun]; exact hgeom
  · obtain ⟨msg, hmsg⟩ :=
      (Models1G5CollectionAllocationErrors_proven method layout ranges heap hdom hheap hlay hmeth).mpr hadm
    rw [hmsg]
    exact hadm

end CollectionProofs

end JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic4
