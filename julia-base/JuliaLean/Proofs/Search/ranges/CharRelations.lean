import JuliaLean.Proofs.base.range
import JuliaLean.Registry.Types
import JuliaLean.Reasonable
import JuliaLean.Proofs.base.char

/-!
Additional range relations and the character boundary search.

The supplied `UnitRangeQueries` covers equality within one BitInteger type.  The
contract below also compares ranges whose element types differ, including signed
and unsigned types and differently sized types.  Its specification uses integer
element lists, so machine conversions are not part of the expected result.

Existing character constructor, iteration and membership contracts are reused
by the boundary search below.  Range hashing has no supplied model.
-/

namespace JuliaLean.Proofs.Search.ranges

open JuliaLean JuliaLean.base.range JuliaLean.Proofs.base.range
open scoped JuliaLean.Proofs.base.range
open JuliaLean.Reasonable
open JuliaLean.base.int (lit remT remSame)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Range equality is element equality even when the endpoint types differ.
Source: `base/range.jl:1163-1165`, the AbstractUnitRange equality method, and
the array equality contract (same shape and equal corresponding elements).
-/
def MixedUnitRangeElementEquality : Prop :=
  ∀ (t u : IntTy) (a b : JInt t) (c d : JInt u),
    ∃ (r : UnitRange (JInt t)) (q : UnitRange (JInt u)),
      JColon2.colon a b = .ok r ∧ JColon2.colon c d = .ok q ∧
      eq_AbstractUnitRange_AbstractUnitRange r q =
        .ok (decide (intsFromTo a.val b.val = intsFromTo c.val d.val))

theorem mixed_unit_eq (a b : JInt t) (c d : JInt u) :
    eq_AbstractUnitRange_AbstractUnitRange (⟨a, unitStop a b⟩ : UnitRange (JInt t))
        (⟨c, unitStop c d⟩ : UnitRange (JInt u)) =
      .ok (decide (intsFromTo a.val b.val = intsFromTo c.val d.val)) := by
  have hb := unitStop_val a b
  have hd := unitStop_val c d
  simp only [eq_AbstractUnitRange_AbstractUnitRange, isempty_unit, first_unit,
    last_unit, eq_iv, bind, Except.bind, pure, Except.pure, hb, hd]
  congr 1
  apply bool_eq_decide
  rw [intsFromTo_eq_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left
      constructor <;> split at * <;> omega
    · by_cases ha : a.val ≤ b.val <;> by_cases hc : c.val ≤ d.val <;>
        simp only [ha, hc, ite_true, ite_false] at h2 <;> omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left
      constructor <;> split <;> omega
    · right
      refine ⟨h1, ?_⟩
      split <;> split <;> omega

theorem mixedUnitRangeElementEquality_proven : MixedUnitRangeElementEquality := by
  intro t u a b c d
  exact ⟨_, _, colon_unit a b, colon_unit c d, mixed_unit_eq a b c d⟩

/-- OneTo equality compares integer elements across different element types.
Sources: OneTo's positive-index contract and `base/range.jl:1166`.
-/
def MixedOneToElementEquality : Prop :=
  ∀ (t u : IntTy) (m : JInt t) (n : JInt u),
    ∃ (r : OneTo (JInt t)) (q : OneTo (JInt u)),
      JOneTo1.oneTo m = .ok r ∧ JOneTo1.oneTo n = .ok q ∧
      eq_OneTo_OneTo r q =
        .ok (decide (intsFromTo 1 (max 0 m.val) = intsFromTo 1 (max 0 n.val)))

theorem mixedOneToElementEquality_proven : MixedOneToElementEquality := by
  intro t u m n
  refine ⟨_, _, oneTo_ok m, oneTo_ok n, ?_⟩
  have hm := oneToStop_val m
  have hn := oneToStop_val n
  have he : intsFromTo 1 (max 0 m.val) = intsFromTo 1 (max 0 n.val) ↔
      max 0 m.val = max 0 n.val := by
    rw [intsFromTo_eq_iff]
    have : (0 : Int) ≤ max 0 m.val := Int.le_max_left _ _
    have : (0 : Int) ≤ max 0 n.val := Int.le_max_left _ _
    omega
  simp [eq_OneTo_OneTo, hm, hn, he, bind, Except.bind, pure, Except.pure]

section MixedStepEquality

/-- Dispatch binding to the supplied method at `base/range.jl:1177`:
`_has_length_one(r::OrdinalRange) = first(r) == last(r)`.
-/
local instance {t s : IntTy} : JHasLengthOne (StepRange (JInt t) (JInt s)) :=
  ⟨_has_length_one_OrdinalRange⟩

/-- Ordinal equality compares the ordered integer sequences of step ranges
even when their endpoint and step types differ between the two ranges.
Sources: collection equality contract; `base/range.jl:1157-1161`.
-/
def MixedStepRangeElementEquality : Prop :=
  ∀ (t v : IntTy) (a s b : JInt t) (c u d : JInt v)
    (r : StepRange (JInt t) (JInt t)) (q : StepRange (JInt v) (JInt v)),
    JColon3.colon a s b = .ok r → JColon3.colon c u d = .ok q →
    eq_OrdinalRange_OrdinalRange r q =
      .ok (decide (stepInts a.val s.val b.val = stepInts c.val u.val d.val))

theorem mixedStepRangeElementEquality_proven : MixedStepRangeElementEquality := by
  intro t v a s b c u d r q hr hq
  by_cases hs : s.val = 0
  · rw [colon_step_zero a s b hs] at hr
    cases hr
  by_cases hu : u.val = 0
  · rw [colon_step_zero c u d hu] at hq
    cases hq
  obtain ⟨l, hc, -, hlv⟩ := colon_step a s b hs
  obtain ⟨k, hc2, -, hkv⟩ := colon_step c u d hu
  rw [hc] at hr
  cases hr
  rw [hc2] at hq
  cases hq
  have e1 := isempty_lastVal a.val s.val b.val hs
  have e2 := isempty_lastVal c.val u.val d.val hu
  have n0 := stepCount_nonneg a.val s.val b.val
  have m0 := stepCount_nonneg c.val u.val d.val
  simp only [eq_OrdinalRange_OrdinalRange, isempty_step, JHasLengthOne.hasLengthOne,
    _has_length_one_OrdinalRange, first_step, last_step, step_step, eq_iv, hlv, hkv, e1, e2,
    bind, Except.bind, pure, Except.pure]
  by_cases hn : stepCount a.val s.val b.val = 0
  · have : stepInts a.val s.val b.val = [] := (stepInts_nil_iff _ _ _).mpr hn
    have key : ([] = stepInts c.val u.val d.val) ↔ stepCount c.val u.val d.val = 0 := by
      rw [eq_comm]
      exact stepInts_nil_iff _ _ _
    simp only [hn, decide_true, ite_true, this, key]
  by_cases h1 : stepCount a.val s.val b.val = 1
  · have hl1 : lastVal a.val s.val b.val = a.val := by
      rw [lastVal_count _ _ _ hs (by omega), h1]
      simp
    have hsi : stepInts a.val s.val b.val = [a.val] := by simp [stepInts, h1]
    simp only [hn, decide_false, Bool.false_eq_true, ite_false, hl1, decide_true, ite_true, hsi]
    by_cases hm : stepCount c.val u.val d.val = 0
    · have : stepInts c.val u.val d.val = [] := (stepInts_nil_iff _ _ _).mpr hm
      rw [this]
      have : c.val ≠ lastVal c.val u.val d.val := by
        have := e2
        rw [hm] at this
        simp at this
        exact this.1
      simp [this]
    by_cases hm1 : stepCount c.val u.val d.val = 1
    · have hk1 : lastVal c.val u.val d.val = c.val := by
        rw [lastVal_count _ _ _ hu (by omega), hm1]
        simp
      have : stepInts c.val u.val d.val = [c.val] := by simp [stepInts, hm1]
      rw [this, hk1]
      simp
    · have hne : c.val ≠ lastVal c.val u.val d.val := by
        rw [lastVal_count _ _ _ hu (by omega)]
        intro h
        have : (stepCount c.val u.val d.val - 1) * u.val = 0 := by omega
        rcases Int.mul_eq_zero.mp this with h' | h' <;> omega
      have hlen : (stepInts c.val u.val d.val).length ≠ 1 := by
        have := stepInts_length c.val u.val d.val
        omega
      have hnot : ¬ ([a.val] = stepInts c.val u.val d.val) := fun h => hlen (by rw [← h]; rfl)
      simp [hne, hnot]
  · have hne : a.val ≠ lastVal a.val s.val b.val := by
      rw [lastVal_count _ _ _ hs (by omega)]
      intro h
      have : (stepCount a.val s.val b.val - 1) * s.val = 0 := by omega
      rcases Int.mul_eq_zero.mp this with h' | h' <;> omega
    simp only [hn, decide_false, Bool.false_eq_true, ite_false, hne, decide_false]
    simp only [stepInts_eq_iff a.val s.val b.val c.val u.val d.val hs hu (by omega)]
    simp [Bool.and_assoc]

/-- The full mixed-type constructor domain also permits an endpoint type and a
different step type within each range.  Successful promotion preserves endpoint
values; equality must then agree with both mathematical progressions.
Sources: `base/range.jl:64-75,1157-1161`.
-/
def FullyMixedStepRangeElementEquality : Prop :=
  ∀ (t s v w : IntTy) (a b : JInt t) (st : JInt s) (c d : JInt v) (ut : JInt w)
    (r : StepRange (JInt (pTy t s)) (JInt s))
    (q : StepRange (JInt (pTy v w)) (JInt w)),
    colon_T_step_T_Real a st b = .ok r → colon_T_step_T_Real c ut d = .ok q →
    eq_OrdinalRange_OrdinalRange r q =
      .ok (decide (stepInts a.val st.val b.val = stepInts c.val ut.val d.val))

private theorem rangeBatch_remPromoted_eq {s t : IntTy}
    (h : s.signed = t.signed) (x : JInt s) (y : JInt t) :
    remPromoted x y =
      if y.val = 0 then .error .divideError
      else .ok (lit (s.promote t) (x.val.tmod y.val)) := by
  unfold remPromoted
  rw [IntVal.remSame_eq]
  simp only [IntVal.remT_val, IntVal.widen_promote_left h,
    IntVal.widen_promote_right h]

private theorem rangeBatch_tmod_natAbs (x y : Int) :
    x.tmod (y.natAbs : Int) = x.tmod y := by
  by_cases hy : 0 ≤ y
  · have h : (y.natAbs : Int) = y := by omega
    rw [h]
  · have h : (y.natAbs : Int) = -y := by omega
    rw [h, Int.tmod_neg]

private theorem rangeBatch_remMixed_nonnegative {s t : IntTy}
    (x : JInt s) (y : JInt t) (hx : 0 ≤ x.val) (hy : y.val ≠ 0) :
    ∃ q : JInt (remTyR s t),
      (JRem.rem x y : JlX (JInt (remTyR s t))) = .ok q ∧
      q.val = x.val.tmod y.val := by
  by_cases heq : s.signed = t.signed
  · have hR : remTyR s t = s.promote t := by
      simp only [remTyR_eq, remTy, heq, ite_true]
    have hxP := wrapInt_bounds (s.promote t) x.val
    rw [IntVal.widen_promote_left heq x] at hxP
    have hrem := (IntVal.tmod_between x.val y.val).1 hx
    have hwrap : wrapInt (s.promote t) (x.val.tmod y.val) = x.val.tmod y.val :=
      wrapInt_of_inRange _ _ ⟨by have := min_le_zero (s.promote t); omega, by omega⟩
    simp only [JRem.rem, heq, ite_true, rangeBatch_remPromoted_eq heq,
      if_neg hy, Except.map, liftJl]
    refine ⟨_, rfl, ?_⟩
    rw [IntVal.remT_val, IntVal.lit_val, hR, hwrap, hwrap]
  · cases hs : s.signed
    · have ht : t.signed = true := by cases h : t.signed <;> simp_all
      have hu : t.toUnsigned.signed = false := by cases t <;> rfl
      have hsame : s.signed = t.toUnsigned.signed := hs.trans hu.symm
      have hR : remTyR s t = s.promote t.toUnsigned := by
        simp only [remTyR_eq, remTy, hs, ht, Bool.false_eq_true, ite_false]
      have hyabs := IntVal.unsigned_abs_val y
      have hnonzero : (JuliaLean.base.int.unsigned (JuliaLean.base.int.abs y)).val ≠ 0 := by
        rw [hyabs]
        omega
      have hxP := wrapInt_bounds (s.promote t.toUnsigned) x.val
      rw [IntVal.widen_promote_left hsame x] at hxP
      have hrem := (IntVal.tmod_between x.val y.val).1 hx
      have hwrap : wrapInt (s.promote t.toUnsigned) (x.val.tmod y.val) =
          x.val.tmod y.val :=
        wrapInt_of_inRange _ _ ⟨by have := min_le_zero (s.promote t.toUnsigned); omega, by omega⟩
      simp only [JRem.rem, hs, ht, ite_false, Bool.false_eq_true,
        JuliaLean.base.int.rem_Unsigned_BitSigned,
        JuliaLean.base.int.Generic.rem_Unsigned_BitSigned]
      rw [rangeBatch_remPromoted_eq hsame, if_neg hnonzero]
      refine ⟨_, rfl, ?_⟩
      rw [IntVal.remT_val, IntVal.lit_val, hyabs,
        rangeBatch_tmod_natAbs, hR, hwrap, hwrap]
    · have ht : t.signed = false := by cases h : t.signed <;> simp_all
      have hu : s.toUnsigned.signed = false := by cases s <;> rfl
      have hsame : s.toUnsigned.signed = t.signed := hu.trans ht.symm
      have hR : remTyR s t = (s.toUnsigned.promote t).toSigned := by
        simp only [remTyR_eq, remTy, hs, ht, Bool.true_eq_false, ite_false, ite_true]
      have hPs : (s.toUnsigned.promote t).toSigned.signed = true := by
        cases s <;> cases t <;> rfl
      have hxabs : (JuliaLean.base.int.unsigned (JuliaLean.base.int.abs x)).val = x.val := by
        rw [IntVal.unsigned_abs_val]
        omega
      have hmethod : JuliaLean.base.int.rem_BitSigned_Unsigned remPromoted x y =
          (do
            let r ← remPromoted (JuliaLean.base.int.unsigned (JuliaLean.base.int.abs x)) y
            pure (JuliaLean.base.int.flipsign (JuliaLean.base.int.signed r) x)) := rfl
      have hxP := wrapInt_bounds (s.toUnsigned.promote t)
        (JuliaLean.base.int.unsigned (JuliaLean.base.int.abs x)).val
      rw [IntVal.widen_promote_left hsame, hxabs] at hxP
      have hmax : s.max ≤ (s.toUnsigned.promote t).toSigned.max := by
        cases s <;> cases t <;>
          simp_all [IntTy.signed, IntTy.min, IntTy.max, IntTy.bits, IntTy.toUnsigned,
            IntTy.toSigned, IntTy.promote]
      have hrem := (IntVal.tmod_between x.val y.val).1 hx
      have hwrapP : wrapInt (s.toUnsigned.promote t) (x.val.tmod y.val) = x.val.tmod y.val :=
        wrapInt_of_inRange _ _ ⟨by have := min_le_zero (s.toUnsigned.promote t); omega, by omega⟩
      have hwrapS : wrapInt (s.toUnsigned.promote t).toSigned (x.val.tmod y.val) =
          x.val.tmod y.val :=
        wrapInt_of_inRange _ _
          ⟨by have := min_le_zero (s.toUnsigned.promote t).toSigned; omega,
            by have := x.property; omega⟩
      simp only [JRem.rem, hs, ht, Bool.true_eq_false, ite_false, ite_true, hmethod]
      rw [rangeBatch_remPromoted_eq hsame, if_neg hy]
      refine ⟨_, rfl, ?_⟩
      rw [IntVal.remT_val, JuliaLean.Proofs.base.int.flipsign_val hPs hs,
        if_neg (by omega), IntVal.signed_val, IntVal.lit_val, hxabs, hR,
        hwrapP, hwrapS, hwrapS, hwrapS]

private theorem rangeBatch_promote_absorb (t s : IntTy) :
    pTy (pTy t s) s = pTy t s := by
  cases t <;> cases s <;> rfl

private theorem rangeBatch_step_bounds {t s : IntTy} (h : pTy t s = t) :
    s.max ≤ t.max ∧ -s.min - 1 ≤ t.max := by
  cases t <;> cases s <;>
    simp_all [pTy, IntTy.min, IntTy.max, IntTy.bits, IntTy.signed]

private theorem rangeBatch_wrappingSub_mixed {t s : IntTy} (x : JInt t) (y : JInt s) :
    (JRangeWrappingSub.rangeWrappingSub x y : JInt (pTy t s)).val =
      wrapInt (pTy t s) (x.val - y.val) := by
  show (castJ (pTy_eq t s).symm
    (JuliaLean.base.int.binop JuliaLean.base.int.subWrap x y)).val = _
  rw [castJ_val, binop_val_sub JuliaLean.base.int.subWrap
    (fun x y => IntVal.sub_int_val x y), pTy_eq]

private theorem rangeBatch_wrappingAdd_mixed {t s : IntTy} (x : JInt t) (y : JInt s) :
    (JRangeWrappingAdd.rangeWrappingAdd x y : JInt (pTy t s)).val =
      wrapInt (pTy t s) (x.val + y.val) := by
  show (castJ (pTy_eq t s).symm
    (JuliaLean.base.int.binop JuliaLean.base.int.addWrap x y)).val = _
  rw [castJ_val, binop_val JuliaLean.base.int.addWrap
    (fun x y => IntVal.add_int_val x y), pTy_eq]

private theorem rangeBatch_emptyMixed {t s : IntTy}
    (a b : JInt t) (step : JInt s) (hp : pTy t s = t)
    (hne : a.val ≠ b.val) (hd : (0 < step.val) ≠ (a.val < b.val)) :
    ∃ l : JInt t,
      JSteprangeLastEmpty.steprangeLastEmpty a step b = .ok l ∧
      l.val = if 0 < step.val then a.val - 1 else a.val + 1 := by
  have ha := a.property
  have hb := b.property
  by_cases positive : 0 < step.val
  · have direction : b.val < a.val := by
      by_cases ordered : a.val < b.val <;> simp_all <;> omega
    let raw : JInt (pTy t s) := JRangeWrappingSub.rangeWrappingSub a
      (JOneunit.oneunit : JInt s)
    have value : raw.val = a.val - 1 := by
      dsimp only [raw]
      rw [rangeBatch_wrappingSub_mixed, oneunit_iv, hp]
      exact wrapInt_of_inRange _ _ ⟨by omega, by omega⟩
    have fit : t.min ≤ raw.val ∧ raw.val ≤ t.max := by rw [value]; omega
    refine ⟨⟨raw.val, fit⟩, ?_, ?_⟩
    · simp only [JSteprangeLastEmpty.steprangeLastEmpty, steprange_last_empty_Integer,
        lt_iv, zero_iv, positive, decide_true, ite_true]
      exact convert_ok fit.1 fit.2
    · simp only [positive, ite_true]
      exact value
  · have direction : a.val < b.val := by
      by_cases ordered : a.val < b.val <;> simp_all
    let raw : JInt (pTy t s) := JRangeWrappingAdd.rangeWrappingAdd a
      (JOneunit.oneunit : JInt s)
    have value : raw.val = a.val + 1 := by
      dsimp only [raw]
      rw [rangeBatch_wrappingAdd_mixed, oneunit_iv, hp]
      exact wrapInt_of_inRange _ _ ⟨by omega, by omega⟩
    have fit : t.min ≤ raw.val ∧ raw.val ≤ t.max := by rw [value]; omega
    refine ⟨⟨raw.val, fit⟩, ?_, ?_⟩
    · simp only [JSteprangeLastEmpty.steprangeLastEmpty, steprange_last_empty_Integer,
        lt_iv, zero_iv, positive, decide_false, Bool.false_eq_true, ite_false]
      exact convert_ok fit.1 fit.2
    · simp only [positive, ite_false]
      exact value

private theorem rangeBatch_unsignedDifference {t : IntTy}
    (a b : JInt t) (h : a.val < b.val) :
    (JUnsigned.unsigned (JRangeWrappingSub.rangeWrappingSub b a : JInt t) :
      JInt t.toUnsigned).val = b.val - a.val := by
  change (JuliaLean.base.int.unsigned _).val = _
  rw [IntVal.unsigned_val, wrappingSub_iv]
  have ha := a.property
  have hb := b.property
  cases t <;>
    simp_all [IntTy.signed, IntTy.min, IntTy.max, IntTy.bits, IntTy.toUnsigned, wrapInt] <;>
    omega

private theorem rangeBatch_nonoverflowDifference {t : IntTy}
    (a b : JInt t) (h : a.val < b.val)
    (noOverflow : ¬ (t.signed = true ∧ wrapInt t (b.val - a.val) < 0)) :
    wrapInt t (b.val - a.val) = b.val - a.val := by
  have ha := a.property
  have hb := b.property
  by_cases fit : b.val - a.val ≤ t.max
  · exact wrapInt_of_inRange _ _ ⟨by have := min_le_zero t; omega, fit⟩
  · exfalso
    cases signed : t.signed
    · have := IntVal.nonneg_of_unsigned signed a
      cases t <;> simp_all [IntTy.signed, IntTy.min, IntTy.max, IntTy.bits] <;> omega
    · apply noOverflow
      refine ⟨signed, ?_⟩
      cases t <;> simp_all [IntTy.signed, IntTy.min, IntTy.max, IntTy.bits, wrapInt] <;> omega

private theorem rangeBatch_steprange_lastMixed {t s : IntTy}
    (a b : JInt t) (step : JInt s) (hp : pTy t s = t) (hs : step.val ≠ 0) :
    ∃ l : JInt t,
      JSteprangeLast.steprangeLast a step b = .ok l ∧
      l.val = lastVal a.val step.val b.val := by
  have ha := a.property
  have hb := b.property
  have hstep := step.property
  have stepBounds := rangeBatch_step_bounds hp
  have hmin := min_le_zero t
  simp only [JSteprangeLast.steprangeLast, steprange_last, JType.isAbstractFloat,
    JType.isInteger, JIsinteger.isinteger, JuliaLean.base.number.isintegerInteger,
    Bool.or_false, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
    eq_iv, zero_iv, lt_iv, hs, decide_false, JType.isSigned]
  by_cases same : b.val = a.val
  · refine ⟨b, ?_, ?_⟩
    · simp [same, pure, Except.pure, bind, Except.bind, convert_self]
    · simp [lastVal, same]
  simp only [same, decide_false, Bool.false_eq_true, ite_false]
  by_cases direction : (0 < step.val) ≠ (a.val < b.val)
  · have test : (decide (0 < step.val) != decide (a.val < b.val)) = true := by
      by_cases p : 0 < step.val <;> by_cases q : a.val < b.val <;> simp_all
    obtain ⟨l, empty, value⟩ := rangeBatch_emptyMixed a b step hp (by omega) direction
    refine ⟨l, ?_, ?_⟩
    · simp [test, empty, convert_self, Functor.map, Except.map, bind, Except.bind,
        pure, Except.pure]
    · unfold lastVal
      rw [if_neg (show a.val ≠ b.val by omega), if_pos direction]
      exact value
  · have test : (decide (0 < step.val) != decide (a.val < b.val)) = false := by
      by_cases p : 0 < step.val <;> by_cases q : a.val < b.val <;> simp_all <;> omega
    simp only [test, Bool.false_eq_true, ite_false]
    have lastValue : lastVal a.val step.val b.val =
        if a.val < b.val then b.val - (b.val - a.val).tmod step.val
        else b.val + (a.val - b.val).tmod (-step.val) := by
      simp only [lastVal, show a.val ≠ b.val by omega, ite_false]
      rw [if_neg (by simpa using direction)]
    by_cases increasing : a.val < b.val
    · have positive : 0 < step.val := by
        by_cases p : 0 < step.val <;> simp_all
      simp only [increasing, decide_true, ite_true]
      have delta : (JRangeWrappingSub.rangeWrappingSub b a : JInt t).val =
          wrapInt t (b.val - a.val) := wrappingSub_iv b a
      by_cases overflow : t.signed = true ∧ wrapInt t (b.val - a.val) < 0
      · simp only [delta, overflow, decide_true, Bool.and_true, ite_true,
          steprange_last.overflow_case, rem_sum_inl, bind, Except.bind]
        have unsignedValue := rangeBatch_unsignedDifference a b increasing
        obtain ⟨q, remainder, value⟩ := rangeBatch_remMixed_nonnegative
          (JUnsigned.unsigned (JRangeWrappingSub.rangeWrappingSub b a : JInt t) : JInt t.toUnsigned)
          step (by rw [unsignedValue]; omega) hs
        rw [remainder]
        dsimp only
        have value' : q.val = (b.val - a.val).tmod step.val := by rw [value, unsignedValue]
        have remainderBounds := (IntVal.tmod_between (b.val - a.val) step.val).1 (by omega)
        have below : q.val < step.val := by rw [value']; exact Int.tmod_lt_of_pos _ positive
        rw [convert_ok (t := t) (x := q) (by omega) (by omega)]
        refine ⟨_, by simp [convert_self, pure, Except.pure]; rfl, ?_⟩
        simp only [sub_iv]
        rw [wrap_in t (by omega) (by omega), value', lastValue, if_pos increasing]
      · have noOverflow : (t.signed && decide (wrapInt t (b.val - a.val) < 0)) = false := by
          cases h : t.signed <;> simp_all
        simp only [delta, noOverflow, Bool.false_eq_true, ite_false, rem_sum_inl,
          bind, Except.bind]
        have deltaValue := rangeBatch_nonoverflowDifference a b increasing overflow
        obtain ⟨q, remainder, value⟩ := rangeBatch_remMixed_nonnegative
          (JRangeWrappingSub.rangeWrappingSub b a : JInt t) step
          (by rw [delta, deltaValue]; omega) hs
        rw [remainder]
        dsimp only
        have value' : q.val = (b.val - a.val).tmod step.val := by rw [value, delta, deltaValue]
        have remainderBounds := (IntVal.tmod_between (b.val - a.val) step.val).1 (by omega)
        have below : q.val < step.val := by rw [value']; exact Int.tmod_lt_of_pos _ positive
        rw [convert_ok (t := t) (x := q) (by omega) (by omega)]
        refine ⟨_, by simp [convert_self, pure, Except.pure]; rfl, ?_⟩
        simp only [sub_iv]
        rw [wrap_in t (by omega) (by omega), value', lastValue, if_pos increasing]
    · have decreasing : b.val < a.val := by omega
      have negative : step.val < 0 := by
        by_cases p : 0 < step.val <;> simp_all <;> omega
      simp only [increasing, decide_false, Bool.false_eq_true, ite_false]
      have delta : (JRangeWrappingSub.rangeWrappingSub a b : JInt t).val =
          wrapInt t (a.val - b.val) := wrappingSub_iv a b
      have negStep : (JNeg.neg step : JInt s).val = wrapInt s (-step.val) := neg_iv step
      have nonzero : (JNeg.neg step : JInt s).val ≠ 0 := by
        rw [negStep]
        rcases wrap_neg_cases step negative with h | ⟨h, _⟩ <;> omega
      by_cases overflow : t.signed = true ∧ wrapInt t (a.val - b.val) < 0
      · simp only [delta, overflow, decide_true, Bool.and_true, ite_true,
          steprange_last.overflow_case, rem_sum_inr, bind, Except.bind]
        have unsignedValue := rangeBatch_unsignedDifference b a decreasing
        obtain ⟨q, remainder, value⟩ := rangeBatch_remMixed_nonnegative
          (JUnsigned.unsigned (JRangeWrappingSub.rangeWrappingSub a b : JInt t) : JInt t.toUnsigned)
          (JNeg.neg step : JInt s) (by rw [unsignedValue]; omega) nonzero
        rw [remainder]
        dsimp only
        have value' : q.val = (a.val - b.val).tmod (-step.val) := by
          rw [value, unsignedValue, negStep, tmod_wrap_neg _ step negative]
        have remainderBounds := (IntVal.tmod_between (a.val - b.val) (-step.val)).1 (by omega)
        have below : q.val < -step.val := by rw [value']; exact Int.tmod_lt_of_pos _ (by omega)
        rw [convert_ok (t := t) (x := q) (by omega) (by omega)]
        refine ⟨_, by simp [convert_self, pure, Except.pure]; rfl, ?_⟩
        simp only [add_iv]
        rw [wrap_in t (by omega) (by omega), value', lastValue, if_neg increasing]
      · have noOverflow : (t.signed && decide (wrapInt t (a.val - b.val) < 0)) = false := by
          cases h : t.signed <;> simp_all
        simp only [delta, noOverflow, Bool.false_eq_true, ite_false, rem_sum_inr,
          bind, Except.bind]
        have deltaValue := rangeBatch_nonoverflowDifference b a decreasing overflow
        obtain ⟨q, remainder, value⟩ := rangeBatch_remMixed_nonnegative
          (JRangeWrappingSub.rangeWrappingSub a b : JInt t) (JNeg.neg step : JInt s)
          (by rw [delta, deltaValue]; omega) nonzero
        rw [remainder]
        dsimp only
        have value' : q.val = (a.val - b.val).tmod (-step.val) := by
          rw [value, delta, deltaValue, negStep, tmod_wrap_neg _ step negative]
        have remainderBounds := (IntVal.tmod_between (a.val - b.val) (-step.val)).1 (by omega)
        have below : q.val < -step.val := by rw [value']; exact Int.tmod_lt_of_pos _ (by omega)
        rw [convert_ok (t := t) (x := q) (by omega) (by omega)]
        refine ⟨_, by simp [convert_self, pure, Except.pure]; rfl, ?_⟩
        simp only [add_iv]
        rw [wrap_in t (by omega) (by omega), value', lastValue, if_neg increasing]

private theorem rangeBatch_mixedColon_values {t s : IntTy}
    (a b : JInt t) (step : JInt s)
    (r : StepRange (JInt (pTy t s)) (JInt s))
    (run : colon_T_step_T_Real a step b = .ok r) :
    r.start.val = a.val ∧ r.step = step ∧
      r.stop.val = lastVal a.val step.val b.val ∧ step.val ≠ 0 := by
  have fitA : InT (pTy t s) a.val := by
    classical
    by_cases good : InT (pTy t s) a.val
    · exact good
    · exfalso
      obtain ⟨error, failure⟩ := (mixedStepColon_proven t s a b step).1 good
      rw [failure] at run
      cases run
  have fitB : InT (pTy t s) b.val := by
    classical
    by_cases good : InT (pTy t s) b.val
    · exact good
    · exfalso
      obtain ⟨error, failure⟩ := (mixedStepColon_proven t s a b step).2.1 fitA good
      rw [failure] at run
      cases run
  have nonzero : step.val ≠ 0 := by
    intro zero
    have failure := (mixedStepColon_proven t s a b step).2.2 fitA fitB zero
    rw [failure] at run
    cases run
  let first : JInt (pTy t s) := ⟨a.val, fitA⟩
  let last : JInt (pTy t s) := ⟨b.val, fitB⟩
  obtain ⟨stop, lastRun, lastValue⟩ := rangeBatch_steprange_lastMixed first last step
    (rangeBatch_promote_absorb t s) nonzero
  have constructor : colon_T_step_T_Real a step b =
      .ok (⟨first, step, stop⟩ : StepRange (JInt (pTy t s)) (JInt s)) := by
    simp only [colon_T_step_T_Real, _colon_T_step_T, convert_iv,
      dif_pos fitA, dif_pos fitB, bind, Except.bind]
    simp only [JStepRange3.stepRange, StepRange_T_S_T, JStepRangeTS.stepRangeTS,
      StepRange_TS_new, convert_self, bind, Except.bind, lastRun, pure, Except.pure]
    dsimp only [first, last] at lastRun ⊢
    rw [lastRun]
  rw [constructor] at run
  cases run
  exact ⟨rfl, rfl, lastValue, nonzero⟩

private theorem rangeBatch_firstMixed {t s : IntTy} (r : StepRange (JInt t) (JInt s)) :
    JFirst.first r = .ok r.start := by
  simp [JFirst.first, first_OrdinalRange, JFieldStart.start]

private theorem rangeBatch_lastMixed {t s : IntTy} (r : StepRange (JInt t) (JInt s)) :
    JLast.last r = .ok r.stop := by
  simp [JLast.last, last_OrdinalRange, JFieldStop.stop]

private theorem rangeBatch_stepMixed {t s : IntTy} (r : StepRange (JInt t) (JInt s)) :
    JStep.step r = .ok r.step := rfl

private theorem rangeBatch_isemptyMixed {t s : IntTy} (r : StepRange (JInt t) (JInt s)) :
    JIsempty.isempty r = .ok (decide (r.start.val ≠ r.stop.val) &&
      (decide (0 < r.step.val) != decide (r.start.val < r.stop.val))) := by
  simp [JIsempty.isempty, isempty_StepRange, pure, Except.pure]

private theorem rangeBatch_fullyMixed : FullyMixedStepRangeElementEquality := by
  intro t s v w a b st c d ut r q hr hq
  obtain ⟨ha, hs, hlv, hsn⟩ := rangeBatch_mixedColon_values a b st r hr
  obtain ⟨hc, hu, hkv, hun⟩ := rangeBatch_mixedColon_values c d ut q hq
  have e1 := isempty_lastVal a.val st.val b.val hsn
  have e2 := isempty_lastVal c.val ut.val d.val hun
  have n0 := stepCount_nonneg a.val st.val b.val
  have m0 := stepCount_nonneg c.val ut.val d.val
  simp only [eq_OrdinalRange_OrdinalRange, rangeBatch_isemptyMixed,
    JHasLengthOne.hasLengthOne, _has_length_one_OrdinalRange, rangeBatch_firstMixed,
    rangeBatch_lastMixed, rangeBatch_stepMixed, eq_iv, ha, hc, hs, hu, hlv, hkv, e1, e2,
    bind, Except.bind, pure, Except.pure]
  by_cases hn : stepCount a.val st.val b.val = 0
  · have : stepInts a.val st.val b.val = [] := (stepInts_nil_iff _ _ _).mpr hn
    have key : ([] = stepInts c.val ut.val d.val) ↔ stepCount c.val ut.val d.val = 0 := by
      rw [eq_comm]
      exact stepInts_nil_iff _ _ _
    simp only [hn, decide_true, ite_true, this, key]
  by_cases h1 : stepCount a.val st.val b.val = 1
  · have hl1 : lastVal a.val st.val b.val = a.val := by
      rw [lastVal_count _ _ _ hsn (by omega), h1]
      simp
    have hsi : stepInts a.val st.val b.val = [a.val] := by simp [stepInts, h1]
    simp only [hn, decide_false, Bool.false_eq_true, ite_false, hl1, decide_true, ite_true, hsi]
    by_cases hm : stepCount c.val ut.val d.val = 0
    · have : stepInts c.val ut.val d.val = [] := (stepInts_nil_iff _ _ _).mpr hm
      rw [this]
      have : c.val ≠ lastVal c.val ut.val d.val := by
        have := e2
        rw [hm] at this
        simp at this
        exact this.1
      simp [this]
    by_cases hm1 : stepCount c.val ut.val d.val = 1
    · have hk1 : lastVal c.val ut.val d.val = c.val := by
        rw [lastVal_count _ _ _ hun (by omega), hm1]
        simp
      have : stepInts c.val ut.val d.val = [c.val] := by simp [stepInts, hm1]
      rw [this, hk1]
      simp
    · have hne : c.val ≠ lastVal c.val ut.val d.val := by
        rw [lastVal_count _ _ _ hun (by omega)]
        intro h
        have : (stepCount c.val ut.val d.val - 1) * ut.val = 0 := by omega
        rcases Int.mul_eq_zero.mp this with h' | h' <;> omega
      have hlen : (stepInts c.val ut.val d.val).length ≠ 1 := by
        have := stepInts_length c.val ut.val d.val
        omega
      have hnot : ¬ ([a.val] = stepInts c.val ut.val d.val) := fun h => hlen (by rw [← h]; rfl)
      simp [hne, hnot]
  · have hne : a.val ≠ lastVal a.val st.val b.val := by
      rw [lastVal_count _ _ _ hsn (by omega)]
      intro h
      have : (stepCount a.val st.val b.val - 1) * st.val = 0 := by omega
      rcases Int.mul_eq_zero.mp this with h' | h' <;> omega
    simp only [hn, decide_false, Bool.false_eq_true, ite_false, hne, decide_false]
    simp only [stepInts_eq_iff a.val st.val b.val c.val ut.val d.val hsn hun (by omega)]
    simp [Bool.and_assoc]


def FullyMixedStepRangeElementEqualityReasonable : Prop :=
  ∀ (t s v w : IntTy) (a b : JInt t) (st : JInt s) (c d : JInt v) (ut : JInt w)
    (r : StepRange (JInt (pTy t s)) (JInt s))
    (q : StepRange (JInt (pTy v w)) (JInt w)),
    ReasonableJInt a → ReasonableJInt b → ReasonableJInt st →
    ReasonableJInt c → ReasonableJInt d → ReasonableJInt ut →
    colon_T_step_T_Real a st b = .ok r → colon_T_step_T_Real c ut d = .ok q →
    eq_OrdinalRange_OrdinalRange r q =
      .ok (decide (stepInts a.val st.val b.val = stepInts c.val ut.val d.val))

theorem FullyMixedStepRangeElementEqualityReasonable_weaken :
    FullyMixedStepRangeElementEquality → FullyMixedStepRangeElementEqualityReasonable := by
  intro h t s v w a b st c d ut r q _ _ _ _ _ _ hr hq
  apply h t s v w a b st c d ut r q hr hq

theorem FullyMixedStepRangeElementEqualityReasonable_proven :
    FullyMixedStepRangeElementEqualityReasonable := by
  intro t s v w a b st c d ut r q _ _ _ _ _ _ hr hq
  exact rangeBatch_fullyMixed t s v w a b st c d ut r q hr hq

theorem FullyMixedStepRangeElementEquality_proven : FullyMixedStepRangeElementEquality :=
  rangeBatch_fullyMixed

end MixedStepEquality

open JuliaLean.base.char (char_UInt32 eq_Char)

open JuliaLean.Proofs.base.char in
private theorem canonicalCharEncoded (p : Nat) (c : VChar) (hp : p < 0x200000)
    (hc : char_UInt32 (UInt32.ofNat p) = .ok c.bits) : ProperlyEncoded c.bits p := by
  obtain ⟨bits, hbits, henc⟩ := (charOfNat p (by omega)).1 hp
  rw [hc] at hbits
  cases hbits
  exact henc

open JuliaLean.base.char in
theorem canonicalCharCodepoint (p : Nat) (c : VChar) (hp : p < 0x200000)
    (hc : char_UInt32 (UInt32.ofNat p) = .ok c.bits) : c.cp.val = p := by
  have henc := canonicalCharEncoded p c hp hc
  have hdecode := (JuliaLean.Proofs.base.char.codepointDecodesUtf8 c.bits p henc.1).2.1
  have he := c.hcp
  rw [charInt, constructor_Integer_AbstractChar, hdecode] at he
  change Except.ok (JuliaLean.base.int.remT .i64 (jUInt32 (UInt32.ofNat p))) = .ok c.cp at he
  rw [← Except.ok.inj he, IntVal.remT_val, jUInt32]
  change wrapInt .i64 (wrapInt .u32 (UInt32.ofNat p).toNat) = p
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [wrap_in .u32 (by change 0 ≤ (p : Int); omega) (by change (p : Int) ≤ 4294967295; omega)]
  exact i64_small' (by omega) (by omega)

open JuliaLean.base.char (isless_Char) in
theorem canonicalCharOrder (p q : Nat) (a b : VChar) (hp : p < 0x200000) (hq : q < 0x200000)
    (ha : char_UInt32 (UInt32.ofNat p) = .ok a.bits)
    (hb : char_UInt32 (UInt32.ofNat q) = .ok b.bits) :
    isless_Char a.bits b.bits = decide (p < q) ∧ eq_Char a.bits b.bits = decide (p = q) :=
  JuliaLean.Proofs.base.char.charOrderCodepoint a.bits b.bits p q
    (canonicalCharEncoded p a hp ha) (canonicalCharEncoded q b hq hb)

open JuliaLean.base.char in
private theorem canonicalCharHighByte (p : Nat) (c : VChar) (hp : p < 0x200000)
    (hc : char_UInt32 (UInt32.ofNat p) = .ok c.bits) :
    let high := Int32.ofInt (Int8.ofBitVec (UInt8.ofNat (ushr32 c.bits 24).toNat).toBitVec).toInt
    (p < 128 → high.toInt = p) ∧ (128 ≤ p → high.toInt < 0) := by
  dsimp only
  constructor
  · intro h
    have hb : c.bits = asc p := Except.ok.inj (hc.symm.trans (char_asc h))
    rw [hb, ushr_asc h]
    exact signedByte_ascii ⟨p, h⟩
  · intro h
    let k := (ushr32 c.bits 24).toNat
    let b := Int8.ofNat k
    change (Int32.ofInt b.toInt).toInt < 0
    have hb := b.minValue_le_toInt
    have hb' := b.toInt_lt
    rw [Int8.toInt_minValue] at hb
    have hcast : (Int32.ofInt b.toInt).toInt = b.toInt :=
      Int32.toInt_ofInt_of_le (by omega) (by omega)
    rw [hcast]
    have hnat : k = c.bits.toNat / 16777216 := by
      change ((c.bits >>> (24 : UInt32))).toNat = _
      exact JuliaLean.Proofs.base.char.uintShrToNat c.bits 24 (by decide)
    have upper := c.bits.toNat_lt
    have he := (JuliaLean.Proofs.base.char.properlyEncoded_toNat
      (canonicalCharEncoded p c hp hc)).1
    have lower : 128 ≤ k := by
      rw [hnat, he]
      simp only [JuliaLean.Proofs.base.char.encNat, show ¬ p < 0x80 by omega, ite_false]
      split
      · omega
      · split <;> omega
    have h8 : (k : Int) % 256 = k := Int.emod_eq_of_lt (by omega) (by omega)
    rw [show b = Int8.ofNat k from rfl, Int8.toInt_ofNat', Int.bmod_def]
    change ((if (k : Int) % 256 < 128 then (k : Int) % 256 else (k : Int) % 256 - 256) : Int) < 0
    rw [h8, ite_eq_right (by omega)]
    omega

section CanonicalArithmetic

open JuliaLean.base.char
open JuliaLean.Proofs.base.char (charOfNat exactUInt32_ok codepointDecodesUtf8)

private theorem canonicalInt32 (p : Nat) (c : VChar) (hp : p < 0x200000)
    (hc : char_UInt32 (UInt32.ofNat p) = .ok c.bits) :
    charToInt32 c.bits = .ok (Int32.ofInt p) := by
  have hdecode := (codepointDecodesUtf8 c.bits p (canonicalCharEncoded p c hp hc).1).2.1
  have hval : (JuliaLean.base.int.remT .i32 (jUInt32 (UInt32.ofNat p))).val = p := by
    rw [IntVal.remT_val, jUInt32]
    change wrapInt .i32 (wrapInt .u32 (UInt32.ofNat p).toNat) = p
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [wrap_in .u32 (by change 0 ≤ (p : Int); omega) (by change (p : Int) ≤ 4294967295; omega)]
    exact wrap_in .i32 (by change -2147483648 ≤ (p : Int); omega)
      (by change (p : Int) ≤ 2147483647; omega)
  simp [charToInt32, constructor_Integer_AbstractChar, hdecode, remUInt32ToIntTy,
    bind, Except.bind, pure, Except.pure, hval]

private theorem canonicalInt32Step (s : JInt64) (lo : -(2 ^ 31 : Int) ≤ s.val)
    (hi : s.val < 2 ^ 31) : int64ToInt32 s = .ok (Int32.ofInt s.val) := by
  have h : IntTy.i32.min ≤ s.val ∧ s.val ≤ IntTy.i32.max := by
    change -2147483648 ≤ s.val ∧ s.val ≤ 2147483647
    omega
  simp [int64ToInt32, JInt.convert, h, JuliaLean.base.char.liftJl,
    bind, Except.bind, pure, Except.pure]

private theorem canonicalCharFastWrite (z : Int) (n : JInt64) (hn : n.val = z)
    (lo : 0 ≤ z) (hi : z < 0x200000) (bits : JChar)
    (hbits : char_UInt32 (UInt32.ofNat z.toNat) = .ok bits) :
    (if nonnegativeInt64 n && belowAsciiInt64 n then
      (do let u ← int64ToUInt32 n; pure (shl32 u 24))
    else (do let u ← int64ToUInt32 n; char_UInt32 u)) = .ok bits := by
  have hconv : int64ToUInt32 n = .ok (UInt32.ofNat z.toNat) := by
    unfold int64ToUInt32
    rw [hn, exactUInt32_ok z lo (by omega)]
  by_cases hsmall : z < 128
  · have hchar : shl32 (UInt32.ofNat z.toNat) 24 = bits :=
      Except.ok.inj ((char_asc (p := z.toNat) (by omega)).symm.trans hbits)
    simp [nonnegativeInt64, belowAsciiInt64, hn, lo, hsmall, hconv, hchar,
      bind, Except.bind, pure, Except.pure]
  · simp [nonnegativeInt64, belowAsciiInt64, hn, hsmall, hconv, hbits, bind, Except.bind]

theorem canonicalCharArithmetic (p : Nat) (c : VChar) (s : JInt64) (subtract : Bool)
    (hp : p < 0x200000) (hc : char_UInt32 (UInt32.ofNat p) = .ok c.bits)
    (z : Int) (hz : z = if subtract then (p : Int) - s.val else (p : Int) + s.val)
    (lo : 0 ≤ z) (hi : z < 0x200000) :
    ∃ d : VChar,
      (if subtract then (c - s : JlX VChar) else (c + s : JlX VChar)) = .ok d ∧
      char_UInt32 (UInt32.ofNat z.toNat) = .ok d.bits ∧ d.cp.val = z := by
  obtain ⟨bits, hbits, henc⟩ := (charOfNat z.toNat (by omega)).1 (by omega)
  have hd := (codepointDecodesUtf8 bits z.toNat henc.1).2.1
  have hdecode : charInt bits =
      .ok (JuliaLean.base.int.remT .i64 (jUInt32 (UInt32.ofNat z.toNat))) := by
    rw [charInt, constructor_Integer_AbstractChar, hd]
    rfl
  let d : VChar := ⟨bits, _, hdecode⟩
  have hdv : d.cp.val = z := by
    rw [canonicalCharCodepoint z.toNat d (by omega) hbits, Int.toNat_of_nonneg lo]
  have hto : toVChar bits = .ok d := by
    unfold toVChar
    split
    · exact congrArg Except.ok (VChar.ext' rfl)
    · next e h => rw [hdecode] at h; cases h
  refine ⟨d, ?_, hbits, hdv⟩
  let u := Int32.ofInt (Int8.ofBitVec (UInt8.ofNat (ushr32 c.bits 24).toNat).toBitVec).toInt
  have hbyte := canonicalCharHighByte p c hp hc
  have raw : (if subtract then subWrap_AbstractChar_Integer charIntegerOps c.bits s
      else addWrap_AbstractChar_Integer charIntegerOps c.bits s) = .ok bits := by
    by_cases hascii : p < 128
    · have hu : u.toInt = p := hbyte.1 hascii
      have hu0 : 0 ≤ u.toInt := by rw [hu]; omega
      have hv : (int64PromoteInt32 u).val = p := by
        change wrapInt .i64 u.toInt = p
        rw [hu, i64_small' (by omega) (by omega)]
      cases subtract
      · simp only [Bool.false_eq_true, ite_false] at hz ⊢
        have hn : (addPromotedInt64 (int64PromoteInt32 u) s).val = z := by
          change wrapInt .i64 ((int64PromoteInt32 u).val + s.val) = z
          rw [hv, ← hz, i64_small' (by omega) (by omega)]
        unfold addWrap_AbstractChar_Integer
        change (if 0 ≤ u.toInt then _ else _) = _
        rw [ite_eq_left hu0]
        exact canonicalCharFastWrite z _ hn lo hi bits hbits
      · simp only [ite_true] at hz ⊢
        have hn : (subPromotedInt64 (int64PromoteInt32 u) s).val = z := by
          change wrapInt .i64 ((int64PromoteInt32 u).val - s.val) = z
          rw [hv, ← hz, i64_small' (by omega) (by omega)]
        unfold subWrap_AbstractChar_Integer
        change (if 0 ≤ u.toInt then _ else _) = _
        rw [ite_eq_left hu0]
        exact canonicalCharFastWrite z _ hn lo hi bits hbits
    · have hu : ¬ 0 ≤ u.toInt := Int.not_le.mpr (hbyte.2 (by omega))
      have hs0 : -(2 ^ 31 : Int) ≤ s.val := by cases subtract <;> simp at hz <;> omega
      have hs1 : s.val < 2 ^ 31 := by cases subtract <;> simp at hz <;> omega
      have hconv := canonicalInt32Step s hs0 hs1
      have hpc := canonicalInt32 p c hp hc
      have hpv : (Int32.ofInt (p : Int)).toInt = p :=
        Int32.toInt_ofInt_of_le (by omega) (by omega)
      have hsv := Int32.toInt_ofInt_of_le hs0 hs1
      have hwrite (w : Int32) (hw : w.toInt = z) : charFromInt32 w = .ok bits := by
        simp [charFromInt32, hw, exactUInt32_ok z lo (by omega), hbits, bind, Except.bind]
      cases subtract
      · simp only [Bool.false_eq_true, ite_false] at hz ⊢
        unfold addWrap_AbstractChar_Integer
        change (if 0 ≤ u.toInt then _ else
          (do let a ← charToInt32 c.bits; let b ← int64ToInt32 s; charFromInt32 (a + b))) = _
        rw [ite_eq_right hu]
        simp only [hpc, hconv, bind, Except.bind]
        apply hwrite
        rw [Int32.toInt_add, hpv, hsv, ← hz, Int.bmod_def]
        change (if z % 4294967296 < 2147483648 then z % 4294967296
          else z % 4294967296 - 4294967296) = z
        rw [Int.emod_eq_of_lt lo (by omega), ite_eq_left (by omega)]
      · simp only [ite_true] at hz ⊢
        unfold subWrap_AbstractChar_Integer
        change (if 0 ≤ u.toInt then _ else
          (do let a ← charToInt32 c.bits; let b ← int64ToInt32 s; charFromInt32 (a - b))) = _
        rw [ite_eq_right hu]
        simp only [hpc, hconv, bind, Except.bind]
        apply hwrite
        rw [Int32.toInt_sub, hpv, hsv, ← hz, Int.bmod_def]
        change (if z % 4294967296 < 2147483648 then z % 4294967296
          else z % 4294967296 - 4294967296) = z
        rw [Int.emod_eq_of_lt lo (by omega), ite_eq_left (by omega)]
  cases subtract
  · change (liftChar (addWrap_AbstractChar_Integer charIntegerOps c.bits s) >>= toVChar) = _
    rw [show addWrap_AbstractChar_Integer charIntegerOps c.bits s = .ok bits from raw]
    exact hto
  · change (liftChar (subWrap_AbstractChar_Integer charIntegerOps c.bits s) >>= toVChar) = _
    rw [show subWrap_AbstractChar_Integer charIntegerOps c.bits s = .ok bits from raw]
    exact hto

end CanonicalArithmetic

/-- The arithmetic progression contract for every codepoint accepted by Julia's
`Char(::UInt32)` constructor, including codepoints that are not Unicode scalar
values.  This extends the existing ASCII-only contracts.  The expected elements
are mathematical integers; operations under test are supplied character methods.
Sources: `base/char.jl:211-220`, `base/range.jl:64-75,353-401,776-792,883-884,1495-1501`.
-/
def CanonicalCharRangeQueries : Prop :=
  ∀ (p q : Nat) (a b : VChar) (s : JInt64), p < 0x200000 → q < 0x200000 →
    char_UInt32 (UInt32.ofNat p) = .ok a.bits →
    char_UInt32 (UInt32.ofNat q) = .ok b.bits →
    (s.val = 0 → (JColon3.colon a s b : JlX (StepRange VChar JInt64)) =
      .error (.jl (.argumentError "step cannot be zero"))) ∧
    (s.val ≠ 0 → ∃ r : StepRange VChar JInt64, JColon3.colon a s b = .ok r ∧
      JFirst.first r = .ok a ∧ JStep.step r = .ok s ∧
      (JLast.last r : JlX VChar).map (fun c => c.cp.val) =
        .ok (if stepCount p s.val q = 0 then (q : Int)
             else p + (stepCount p s.val q - 1) * s.val) ∧
      JIsempty.isempty r = .ok (decide (stepCount p s.val q = 0)) ∧
      (length_OrdinalRange r : JlX (JInt64 ⊕ JInt64)).map sumVal =
        .ok (stepCount p s.val q) ∧
      (checked_length_OrdinalRange r : JlX (JInt64 ⊕ JInt64)).map sumVal =
        (if stepCount p s.val q = 0 then .ok 0
         else .error (.jl (.methodError "checked_sub"))) ∧
      (stepCount p s.val q = 0 →
        minimum_AbstractRange r = (.error (.jl (.argumentError "range must be non-empty")) : JlX VChar) ∧
        maximum_AbstractRange r = (.error (.jl (.argumentError "range must be non-empty")) : JlX VChar)) ∧
      (stepCount p s.val q ≠ 0 →
        (minimum_AbstractRange r : JlX VChar).map (fun c => c.cp.val) =
          .ok (min (p : Int) (p + (stepCount p s.val q - 1) * s.val)) ∧
        (maximum_AbstractRange r : JlX VChar).map (fun c => c.cp.val) =
          .ok (max (p : Int) (p + (stepCount p s.val q - 1) * s.val))) ∧
      (∀ (m : Nat) (x : VChar), m < 0x200000 →
        char_UInt32 (UInt32.ofNat m) = .ok x.bits →
        in_AbstractChar_AbstractRange x r = .ok (decide ((m : Int) ∈ stepInts p s.val q))) ∧
      ∀ fuel, (stepCount p s.val q).toNat ≤ fuel → ∃ xs,
        iterList r fuel = .ok xs ∧ xs.map (fun c => c.cp.val) = stepInts p s.val q)

def CanonicalCharRangeQueriesReasonable : Prop :=
  ∀ (p q : Nat) (a b : VChar) (s : JInt64),
    ReasonableInt p → ReasonableInt q → ReasonableJInt a.cp → ReasonableJInt b.cp →
    ReasonableJInt s → p < 0x200000 → q < 0x200000 →
    char_UInt32 (UInt32.ofNat p) = .ok a.bits →
    char_UInt32 (UInt32.ofNat q) = .ok b.bits →
    (s.val = 0 → (JColon3.colon a s b : JlX (StepRange VChar JInt64)) =
      .error (.jl (.argumentError "step cannot be zero"))) ∧
    (s.val ≠ 0 → ∃ r : StepRange VChar JInt64, JColon3.colon a s b = .ok r ∧
      JFirst.first r = .ok a ∧ JStep.step r = .ok s ∧
      (JLast.last r : JlX VChar).map (fun c => c.cp.val) =
        .ok (if stepCount p s.val q = 0 then (q : Int)
             else p + (stepCount p s.val q - 1) * s.val) ∧
      JIsempty.isempty r = .ok (decide (stepCount p s.val q = 0)) ∧
      (length_OrdinalRange r : JlX (JInt64 ⊕ JInt64)).map sumVal =
        .ok (stepCount p s.val q) ∧
      (checked_length_OrdinalRange r : JlX (JInt64 ⊕ JInt64)).map sumVal =
        (if stepCount p s.val q = 0 then .ok 0
         else .error (.jl (.methodError "checked_sub"))) ∧
      (stepCount p s.val q = 0 →
        minimum_AbstractRange r = (.error (.jl (.argumentError "range must be non-empty")) : JlX VChar) ∧
        maximum_AbstractRange r = (.error (.jl (.argumentError "range must be non-empty")) : JlX VChar)) ∧
      (stepCount p s.val q ≠ 0 →
        (minimum_AbstractRange r : JlX VChar).map (fun c => c.cp.val) =
          .ok (min (p : Int) (p + (stepCount p s.val q - 1) * s.val)) ∧
        (maximum_AbstractRange r : JlX VChar).map (fun c => c.cp.val) =
          .ok (max (p : Int) (p + (stepCount p s.val q - 1) * s.val))) ∧
      (∀ (m : Nat) (x : VChar), ReasonableInt m → ReasonableJInt x.cp → m < 0x200000 →
        char_UInt32 (UInt32.ofNat m) = .ok x.bits →
        in_AbstractChar_AbstractRange x r = .ok (decide ((m : Int) ∈ stepInts p s.val q))) ∧
      ∀ fuel, ReasonableInt (Int.ofNat fuel) → (stepCount p s.val q).toNat ≤ fuel → ∃ xs,
        iterList r fuel = .ok xs ∧ xs.map (fun c => c.cp.val) = stepInts p s.val q)

theorem CanonicalCharRangeQueriesReasonable_weaken :
    CanonicalCharRangeQueries → CanonicalCharRangeQueriesReasonable := by
  intro h p q a b s _ _ _ _ _ hp hq ha hb
  obtain ⟨hz, hn⟩ := h p q a b s hp hq ha hb
  refine ⟨hz, fun hs => ?_⟩
  obtain ⟨r, hc, hf, hstep, hl, he, hlen, hchk, hem, hminmax, hin, hi⟩ := hn hs
  exact ⟨r, hc, hf, hstep, hl, he, hlen, hchk, hem, hminmax,
    fun m x _ _ => hin m x, fun fuel _ => hi fuel⟩

/-- The zero-step branch holds for every convertible character, without an
ASCII or canonical-encoding restriction. -/
theorem canonicalChar_zero_step (a b : VChar) (s : JInt64) (hs : s.val = 0) :
    (JColon3.colon a s b : JlX (StepRange VChar JInt64)) =
      .error (.jl (.argumentError "step cannot be zero")) := by
  rw [colon_vchar, char_last_zero a b s hs]
  rfl

/-- A nonempty Char range has no checked character subtraction.  This holds for
every stored range of convertible characters, including noncanonical values.
The restriction is explicitly documented at `base/range.jl:749-750`.
-/
theorem char_checked_length_nonempty (r : StepRange VChar JInt64)
    (h : JIsempty.isempty r = .ok false) :
    (checked_length_OrdinalRange r : JlX (JInt64 ⊕ JInt64)) =
      .error (.jl (.methodError "checked_sub")) := by
  simp only [checked_length_OrdinalRange, step_vchar, first_vchar, h,
    Bool.false_eq_true, ite_false, last_vchar, bind, Except.bind, pure, Except.pure]
  split <;> rfl

/-- The empty branch needs no checked character subtraction and returns zero.
No encoding restriction is used. -/
theorem char_checked_length_empty (r : StepRange VChar JInt64)
    (h : JIsempty.isempty r = .ok true) :
    (checked_length_OrdinalRange r : JlX (JInt64 ⊕ JInt64)).map sumVal = .ok 0 := by
  have hz : (r.start - r.start : JInt64).val = 0 := by
    rw [vsub_cp, sub_iv]
    simp
  simp only [checked_length_OrdinalRange, step_vchar, first_vchar, h,
    ite_true, bind, Except.bind, pure, Except.pure]
  rw [div64_ok _ _ (by rw [oneunit_iv]; omega)
    (by rw [hz]; simp [IntTy.min, IntTy.signed, IntTy.bits])]
  show Except.ok (JuliaLean.base.int.lit .i64
    ((r.start - r.start : JInt64).val.tdiv (JOneunit.oneunit : JInt64).val)).val = _
  rw [hz, IntVal.lit_val]
  simp

theorem canonicalCharEmptyQueries (p q : Nat) (a b : VChar) (s : JInt64)
    (hp : p < 0x200000) (hq : q < 0x200000)
    (ha : char_UInt32 (UInt32.ofNat p) = .ok a.bits)
    (hb : char_UInt32 (UInt32.ofNat q) = .ok b.bits)
    (hs : s.val ≠ 0) (hn : stepCount p s.val q = 0) :
    let r : StepRange VChar JInt64 := ⟨a, s, b⟩
    JColon3.colon a s b = .ok r ∧
    (JLast.last r : JlX VChar).map (fun c => c.cp.val) = .ok (q : Int) ∧
    JIsempty.isempty r = .ok true ∧
    (length_OrdinalRange r : JlX (JInt64 ⊕ JInt64)).map sumVal = .ok 0 ∧
    (checked_length_OrdinalRange r : JlX (JInt64 ⊕ JInt64)).map sumVal = .ok 0 ∧
    minimum_AbstractRange r = (.error (.jl (.argumentError "range must be non-empty")) : JlX VChar) ∧
    maximum_AbstractRange r = (.error (.jl (.argumentError "range must be non-empty")) : JlX VChar) ∧
    (∀ x : VChar, in_AbstractChar_AbstractRange x r = .ok false) ∧
    ∀ fuel, iterList r fuel = .ok ([] : List VChar) := by
  let r : StepRange VChar JInt64 := ⟨a, s, b⟩
  have hne : p ≠ q := by
    intro e
    subst q
    rw [stepCount_self _ _ hs] at hn
    omega
  have hdir : (decide (0 < s.val) != decide (p < q)) = true := by
    by_cases hpos : 0 < s.val <;> by_cases hpq : p < q
    · unfold stepCount at hn
      rw [ite_eq_left (show 0 < s.val ∧ (p : Int) ≤ q by omega)] at hn
      have := Int.tdiv_nonneg (a := (q : Int) - p) (b := s.val) (by omega) (by omega)
      omega
    · simp [hpos, hpq]
    · simp [hpos, hpq]
    · unfold stepCount at hn
      rw [ite_eq_right (show ¬ (0 < s.val ∧ (p : Int) ≤ q) by omega),
        ite_eq_left (show s.val < 0 ∧ (q : Int) ≤ p by omega)] at hn
      have := Int.tdiv_nonneg (a := (p : Int) - q) (b := -s.val) (by omega) (by omega)
      omega
  obtain ⟨hlt, heq⟩ := canonicalCharOrder p q a b hp hq ha hb
  have hrev := (canonicalCharOrder q p b a hq hp hb ha).2
  have he : JIsempty.isempty r = .ok true := by
    simp [r, isempty_vchar, isempty_StepRange, heq, hlt, hne, lt_iv, zero_iv, hdir]
  have hlast : (JSteprangeLast.steprangeLast a s b : JlX VChar) = .ok b := by
    simp [JSteprangeLast.steprangeLast, steprange_last, JType.isAbstractFloat, JType.isInteger,
      eq_iv, zero_iv, hs, hrev, Ne.symm hne, hlt, lt_iv, hdir,
      JSteprangeLastEmpty.steprangeLastEmpty, steprange_last_empty_Any, conv_vchar,
      Functor.map, Except.map, bind, Except.bind, pure, Except.pure]
  have hz : (a - a : JInt64).val = 0 := by rw [vsub_cp, sub_iv]; simp
  have hlen : (length_OrdinalRange r : JlX (JInt64 ⊕ JInt64)).map sumVal = .ok 0 := by
    simp only [length_OrdinalRange, step_vchar, first_vchar, he, ite_true, bind, Except.bind,
      pure, Except.pure]
    rw [div64_ok _ _ (by rw [oneunit_iv]; omega)
      (by rw [hz]; simp [IntTy.min, IntTy.bits, IntTy.signed])]
    show Except.ok (JuliaLean.base.int.lit .i64
      ((a - a : JInt64).val.tdiv (JOneunit.oneunit : JInt64).val)).val = _
    rw [hz, IntVal.lit_val]
    simp
  refine ⟨?_, ?_, he, hlen, char_checked_length_empty r he, ?_, ?_, ?_, ?_⟩
  · rw [colon_vchar, hlast]
    rfl
  · simp [r, canonicalCharCodepoint q b hq hb, Except.map]
  · change minimum_AbstractRange r = _
    simp only [minimum_AbstractRange, he, bind, Except.bind, ite_true]
    rfl
  · change maximum_AbstractRange r = _
    simp only [maximum_AbstractRange, he, bind, Except.bind, ite_true]
    rfl
  · intro x
    change in_AbstractChar_AbstractRange x r = _
    simp only [in_AbstractChar_AbstractRange, he, bind, Except.bind, ite_true]
    rfl
  · intro fuel
    change iterList r fuel = _
    simp only [iterList, JIterate1.iterate, iterate_OrdinalRange, he, bind, Except.bind,
      ite_true, pure, Except.pure]

private theorem canonicalCharLastNonempty (p q : Nat) (a b : VChar) (s : JInt64)
    (hp : p < 0x200000) (hq : q < 0x200000)
    (ha : char_UInt32 (UInt32.ofNat p) = .ok a.bits)
    (hb : char_UInt32 (UInt32.ofNat q) = .ok b.bits)
    (hs : s.val ≠ 0) (hn : 0 < stepCount p s.val q) :
    let z := (p : Int) + (stepCount p s.val q - 1) * s.val
    ∃ l : VChar, (JSteprangeLast.steprangeLast a s b : JlX VChar) = .ok l ∧
      char_UInt32 (UInt32.ofNat z.toNat) = .ok l.bits ∧ l.cp.val = z := by
  let z := (p : Int) + (stepCount p s.val q - 1) * s.val
  have z0 := stepCount_bound (p : Int) s.val q (stepCount p s.val q - 1) (by omega) (by omega)
  have lo : 0 ≤ z := by rcases z0 <;> dsimp only [z] <;> omega
  have hi : z < 0x200000 := by rcases z0 <;> dsimp only [z] <;> omega
  have hap := canonicalCharCodepoint p a hp ha
  have hbq := canonicalCharCodepoint q b hq hb
  have hlt := (canonicalCharOrder p q a b hp hq ha hb).1
  have heq := (canonicalCharOrder q p b a hq hp hb ha).2
  have hz := lastVal_count p s.val q hs hn
  change lastVal p s.val q = z at hz
  by_cases hpq : p = q
  · subst q
    refine ⟨b, ?_, ?_, ?_⟩
    · simp [JSteprangeLast.steprangeLast, steprange_last, JType.isAbstractFloat, JType.isInteger,
        eq_iv, zero_iv, hs, heq, conv_vchar, bind, Except.bind, pure, Except.pure]
    · simpa [z, stepCount_self _ _ hs] using hb
    · simpa [z, stepCount_self _ _ hs] using hbq
  have hdir : (0 < s.val) = ((p : Int) < q) := by
    by_cases h : (0 < s.val) = ((p : Int) < q)
    · exact h
    · rw [stepCount_mismatch p s.val q (by omega) h] at hn
      omega
  have hdirBool : (decide (0 < s.val) != decide (p < q)) = false := by
    by_cases h1 : 0 < s.val <;> by_cases h2 : p < q <;> simp_all <;> omega
  have hneq : ¬ (q : Int) = p := by omega
  have absdiff (x y : VChar) (xv yv : Nat)
      (hx : x.cp.val = xv) (hy : y.cp.val = yv) (hxv : xv < 0x200000) (hyv : yv < 0x200000) :
      (x.cp - y.cp).val = (xv : Int) - yv := by
    rw [sub_iv, hx, hy]
    exact i64_small' (by omega) (by omega)
  simp only [JSteprangeLast.steprangeLast, steprange_last, JType.isAbstractFloat, JType.isInteger,
    Bool.or_false, Bool.false_and, Bool.false_eq_true, ite_false, eq_iv, zero_iv, hs, decide_false,
    jeq_vchar, jlt_vchar, heq, Ne.symm hpq, hlt, lt_iv, hdirBool,
    JType.isSigned, Bool.true_and]
  by_cases hpos : p < q
  · have he : (b.cp - a.cp).val = (q : Int) - p := absdiff b a q p hbq hap hq hp
    obtain ⟨m, hm, hmv⟩ := rem_same_ok (b.cp - a.cp) s hs
    rw [he] at hmv
    have hval : z = (q : Int) - m.val := by
      rw [← hz, lastVal, if_neg (by omega), if_neg (by simp [hdir]), if_pos (by omega), hmv]
    obtain ⟨l, hl, hlbits, hlv⟩ := canonicalCharArithmetic q b m true hq hb z hval lo hi
    refine ⟨l, ?_, hlbits, hlv⟩
    simpa [hpos, rws_vchar, he, show ¬ ((q : Int) - p < 0) by omega, rem_sum_inl, hm,
      convert_self, convX_vchar, bind, Except.bind, pure, Except.pure] using hl
  · have hneg : s.val < 0 := by
      have hnot : ¬ 0 < s.val := by rw [hdir]; omega
      omega
    have hns : (JNeg.neg s : JInt64).val = wrapInt .i64 (-s.val) := neg_iv s
    have hns0 : (JNeg.neg s : JInt64).val ≠ 0 := by
      rw [hns]
      rcases wrap_neg_cases s hneg with h | ⟨h, _⟩ <;> omega
    have he : (a.cp - b.cp).val = (p : Int) - q := absdiff a b p q hap hbq hp hq
    obtain ⟨m, hm, hmv⟩ := rem_same_ok (a.cp - b.cp) (JNeg.neg s) hns0
    rw [he, hns, tmod_wrap_neg _ s hneg] at hmv
    have hval : z = (q : Int) + m.val := by
      rw [← hz, lastVal, if_neg (by omega), if_neg (by simp [hdir]), if_neg (by omega), hmv]
    obtain ⟨l, hl, hlbits, hlv⟩ := canonicalCharArithmetic q b m false hq hb z hval lo hi
    refine ⟨l, ?_, hlbits, hlv⟩
    simpa [hpos, rws_vchar, he, show ¬ ((p : Int) - q < 0) by omega, rem_sum_inr, hm,
      convert_self, convX_vchar, bind, Except.bind, pure, Except.pure] using hl

private theorem canonicalCharLengthNonempty (p q : Nat) (a l : VChar) (s : JInt64)
    (hp : p < 0x200000) (hq : q < 0x200000)
    (hs : s.val ≠ 0) (hn : 0 < stepCount p s.val q)
    (ha : a.cp.val = p) (hl : l.cp.val = p + (stepCount p s.val q - 1) * s.val)
    (hl0 : 0 ≤ l.cp.val) (hl1 : l.cp.val < 0x200000)
    (he : JIsempty.isempty (⟨a, s, l⟩ : StepRange VChar JInt64) = .ok false) :
    (length_OrdinalRange (⟨a, s, l⟩ : StepRange VChar JInt64) :
      JlX (JInt64 ⊕ JInt64)).map sumVal = .ok (stepCount p s.val q) := by
  let n := stepCount p s.val q
  have hbound : n ≤ 0x200000 := by
    unfold n stepCount
    split
    · have := Int.tdiv_le_self (a := (q : Int) - p) s.val (by omega)
      omega
    · split
      · have := Int.tdiv_le_self (a := (p : Int) - q) (-s.val) (by omega)
        omega
      · omega
  have hab : (a - l : JInt64).val = (p : Int) - l.cp.val := by
    rw [vsub_cp, sub_iv, ha]
    exact i64_small' (by omega) (by omega)
  have hba : (l - a : JInt64).val = l.cp.val - p := by
    rw [vsub_cp, sub_iv, ha]
    exact i64_small' (by omega) (by omega)
  have hfinish : (JuliaLean.base.int.lit .i64 (n - 1) + (JOneunit.oneunit : JInt64)).val = n := by
    rw [add_iv, IntVal.lit_val, oneunit_iv, i64_small' (z := n - 1) (by omega) (by omega),
      show n - 1 + 1 = n by omega, i64_small' (by omega) (by omega)]
  simp only [length_OrdinalRange, step_vchar, first_vchar, he, ite_false, Bool.false_eq_true,
    last_vchar, bind, Except.bind, pure, Except.pure, isless_iv, zero_iv]
  by_cases hneg : s.val < 0
  · have hnv : (JNeg.neg s : JInt64).val = wrapInt .i64 (-s.val) := neg_iv s
    have hnz : (JNeg.neg s : JInt64).val ≠ 0 := by
      rw [hnv]
      rcases wrap_neg_cases s hneg with h | ⟨h, _⟩ <;> omega
    have hv : (a - l : JInt64).val = (n - 1) * (JNeg.neg s : JInt64).val := by
      by_cases hn1 : n = 1
      · rw [hab, hl]
        change (p : Int) - ((p : Int) + (n - 1) * s.val) = _
        simp [hn1]
      · have hn2 : 1 ≤ n - 1 := by omega
        have key := Int.mul_le_mul_of_nonpos_right hn2 (show s.val ≤ 0 by omega)
        change l.cp.val = (p : Int) + (n - 1) * s.val at hl
        rw [hab, hl, hnv, i64_small' (by omega) (by omega), Int.mul_neg]
        omega
    have hmin : (a - l : JInt64).val ≠ IntTy.i64.min := by
      rw [hab]
      change (p : Int) - l.cp.val ≠ -9223372036854775808
      omega
    simp only [hneg, decide_true, ite_true, div_sum_inr']
    rw [div64_ok _ _ hnz hmin, hv, Int.mul_tdiv_cancel _ hnz]
    exact congrArg Except.ok hfinish
  · have hv : (l - a : JInt64).val = (n - 1) * s.val := by
      change l.cp.val = (p : Int) + (n - 1) * s.val at hl
      rw [hba, hl]
      omega
    have hmin : (l - a : JInt64).val ≠ IntTy.i64.min := by
      rw [hba]
      change l.cp.val - p ≠ -9223372036854775808
      omega
    simp only [hneg, decide_false, Bool.false_eq_true, ite_false, div_sum_inl']
    rw [div64_ok _ _ hs hmin, hv, Int.mul_tdiv_cancel _ hs]
    exact congrArg Except.ok hfinish

private theorem canonicalCharIteration (p q : Nat) (a l : VChar) (s : JInt64)
    (hp : p < 0x200000) (hq : q < 0x200000)
    (ha : char_UInt32 (UInt32.ofNat p) = .ok a.bits)
    (hs : s.val ≠ 0) (hn : 0 < stepCount p s.val q)
    (hl : char_UInt32 (UInt32.ofNat (p + (stepCount p s.val q - 1) * s.val : Int).toNat) =
      .ok l.bits)
    (he : JIsempty.isempty (⟨a, s, l⟩ : StepRange VChar JInt64) = .ok false)
    (fuel : Nat) (hf : (stepCount p s.val q).toNat ≤ fuel) :
    ∃ xs, iterList (⟨a, s, l⟩ : StepRange VChar JInt64) fuel = .ok xs ∧
      xs.map (fun c => c.cp.val) = stepInts p s.val q := by
  let n := (stepCount p s.val q).toNat
  let z (j : Nat) := (p : Int) + (j : Int) * s.val
  let r : StepRange VChar JInt64 := ⟨a, s, l⟩
  have hN : (n : Int) = stepCount p s.val q := Int.toNat_of_nonneg (by omega)
  have bound (j : Nat) (hj : j < n) : 0 ≤ z j ∧ z j < 0x200000 := by
    dsimp only [z]
    have hb := stepCount_bound (p : Int) s.val q j (by omega) (by omega)
    rcases hb <;> omega
  have hlast : char_UInt32 (UInt32.ofNat (z (n - 1)).toNat) = .ok l.bits := by
    have hc : ((n - 1 : Nat) : Int) = stepCount p s.val q - 1 := by omega
    simpa only [z, hc] using hl
  have advance : ∀ (fuel' j : Nat) (x : VChar), j < n → n - j ≤ fuel' →
      char_UInt32 (UInt32.ofNat (z j).toNat) = .ok x.bits →
      ∃ ys, iterFrom r fuel' x = .ok ys ∧
        ys.map (fun c => c.cp.val) =
          (List.range (n - j - 1)).map (fun k => z (j + 1 + k)) := by
    intro fuel'
    induction fuel' with
    | zero => intro j x hj hf'; omega
    | succ fuel' ih =>
      intro j x hj hf' hx
      by_cases hdone : j + 1 = n
      · have hj' : j = n - 1 := by omega
        have hbits : x.bits = l.bits := Except.ok.inj (hx.symm.trans (hj' ▸ hlast))
        refine ⟨[], ?_, ?_⟩
        · simp [iterFrom, iterate2_vchar_last r x hbits, bind, Except.bind, pure, Except.pure]
        · simp [show n - j - 1 = 0 by omega]
      · have hj1 : j + 1 < n := by omega
        have bx := bound j hj
        have by' := bound (j + 1) hj1
        have bl := bound (n - 1) (by omega)
        have hbits : x.bits ≠ l.bits := by
          intro hsame
          have hc1 := canonicalCharCodepoint (z j).toNat x (by omega) hx
          have hc2 := canonicalCharCodepoint (z (n - 1)).toNat l (by omega) hlast
          have hval := congrArg (fun c : VChar => c.cp.val) (VChar.ext' hsame)
          rw [hc1, hc2, Int.toNat_of_nonneg bx.1, Int.toNat_of_nonneg bl.1] at hval
          have hzero : ((j : Int) - ((n - 1 : Nat) : Int)) * s.val = 0 := by
            rw [Int.sub_mul]
            dsimp only [z] at hval
            omega
          rcases Int.mul_eq_zero.mp hzero with h | h <;> omega
        have hadd : z (j + 1) = ((z j).toNat : Int) + s.val := by
          rw [Int.toNat_of_nonneg bx.1]
          simp only [z, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
          omega
        obtain ⟨y, hy, hybits, hyv⟩ := canonicalCharArithmetic (z j).toNat x s false
          (by omega) hx (z (j + 1)) hadd by'.1 by'.2
        obtain ⟨ys, hys, hvals⟩ := ih (j + 1) y hj1 (by omega) hybits
        refine ⟨y :: ys, ?_, ?_⟩
        · simp [iterFrom, iterate2_vchar_step r x y hbits hy, hys, bind, Except.bind,
            pure, Except.pure]
        · rw [show n - j - 1 = (n - (j + 1) - 1) + 1 by omega, List.range_succ_eq_map]
          simp only [List.map_cons, List.map_map, hyv, hvals, Nat.add_zero, List.cons.injEq, true_and]
          apply List.map_congr_left
          intro k _
          simp only [Function.comp_apply]
          congr 1
          omega
  have hstart : char_UInt32 (UInt32.ofNat (z 0).toNat) = .ok a.bits := by simpa [z] using ha
  obtain ⟨xs, hxs, hxv⟩ := advance fuel 0 a (by omega) (by omega) hstart
  refine ⟨a :: xs, ?_, ?_⟩
  · simp [r, iterList, JIterate1.iterate, iterate_OrdinalRange, he, hxs,
      bind, Except.bind, pure, Except.pure]
  · rw [stepInts, show (stepCount p s.val q).toNat = (n - 1) + 1 by omega, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.zero_add, Nat.sub_zero, hxv,
      canonicalCharCodepoint p a hp ha, Int.natCast_zero, Int.zero_mul, Int.add_zero,
      List.cons.injEq, true_and]
    apply List.map_congr_left
    intro k _
    simp only [Function.comp_apply, z, Nat.add_comm 1 k]

private theorem canonicalCharLe (p q : Nat) (a b : VChar) (hp : p < 0x200000) (hq : q < 0x200000)
    (ha : char_UInt32 (UInt32.ofNat p) = .ok a.bits)
    (hb : char_UInt32 (UInt32.ofNat q) = .ok b.bits) :
    JLe.le a b = decide ((p : Int) ≤ q) := by
  obtain ⟨hlt, heq⟩ := canonicalCharOrder p q a b hp hq ha hb
  rw [jle_vchar, hlt, heq]
  apply bool_eq_decide
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem CanonicalCharRangeQueries_proven : CanonicalCharRangeQueries := by
  intro p q a b s hp hq ha hb
  refine ⟨canonicalChar_zero_step a b s, fun hs => ?_⟩
  let n := stepCount p s.val q
  by_cases h0 : n = 0
  · obtain ⟨hc, hl, he, hlen, hchk, hmin, hmax, hmem, hiter⟩ :=
      canonicalCharEmptyQueries p q a b s hp hq ha hb hs h0
    have hnil : stepInts p s.val q = [] := (stepInts_nil_iff _ _ _).mpr h0
    change stepCount (p : Int) s.val q = 0 at h0
    refine ⟨⟨a, s, b⟩, hc, rfl, rfl, ?_, ?_, ?_, ?_, fun _ => ⟨hmin, hmax⟩,
      fun h => False.elim (h h0), ?_, ?_⟩
    · simpa only [h0, ite_true] using hl
    · simpa only [h0, decide_true] using he
    · simpa only [h0] using hlen
    · simpa only [h0, ite_true] using hchk
    · intro m x _ _
      simpa [hnil] using hmem x
    · intro fuel _
      exact ⟨[], hiter fuel, by simp [hnil]⟩
  · have hn : 0 < n := by have := stepCount_nonneg p s.val q; omega
    change stepCount (p : Int) s.val q ≠ 0 at h0
    let z := (p : Int) + (n - 1) * s.val
    obtain ⟨l, hlast, hlbits, hlv⟩ := canonicalCharLastNonempty p q a b s hp hq ha hb hs hn
    change l.cp.val = z at hlv
    let r : StepRange VChar JInt64 := ⟨a, s, l⟩
    have hap := canonicalCharCodepoint p a hp ha
    have hz : 0 ≤ z ∧ z < 0x200000 := by
      have h := stepCount_bound (p : Int) s.val q (n - 1) (by omega) (by omega)
      rcases h <;> dsimp only [z] <;> omega
    have hl0 : z.toNat < 0x200000 := by omega
    obtain ⟨hlt, heq⟩ := canonicalCharOrder p z.toNat a l hp hl0 ha hlbits
    have hlt' := (canonicalCharOrder z.toNat p l a hl0 hp hlbits ha).1
    have c_lt : decide (p < z.toNat) = decide ((p : Int) < z) := by rw [decide_eq_decide]; omega
    have c_eq : decide (p = z.toNat) = decide ((p : Int) = z) := by rw [decide_eq_decide]; omega
    have c_lt' : decide (z.toNat < p) = decide (z < (p : Int)) := by rw [decide_eq_decide]; omega
    rw [c_lt] at hlt
    rw [c_eq] at heq
    rw [c_lt'] at hlt'
    have he : JIsempty.isempty r = .ok false := by
      have h := isempty_lastVal p s.val q hs
      rw [lastVal_count _ _ _ hs hn] at h
      have hnq : (!decide ((p : Int) = z)) = decide ((p : Int) ≠ z) := by
        by_cases h : (p : Int) = z <;> simp [h]
      simp only [h0, decide_false] at h
      simpa only [r, isempty_vchar, isempty_StepRange, jeq_vchar, jlt_vchar, heq, hlt, hnq,
        lt_iv, zero_iv, Except.ok.injEq] using h
    let lower := if z < (p : Int) then l else a
    let upper := if z < (p : Int) then a else l
    have hmin : JMinimum.minimum r = .ok lower := by
      simp [JMinimum.minimum, minimum_AbstractRange, he, r, JMin.min, hlt',
        bind, Except.bind, pure, Except.pure, lower]
    have hmax : JMaximum.maximum r = .ok upper := by
      simp [JMaximum.maximum, maximum_AbstractRange, he, r, JMax.max, hlt',
        bind, Except.bind, pure, Except.pure, upper]
    have hlo : lower.cp.val = min (p : Int) z := by
      by_cases hh : z < (p : Int)
      · rw [Int.min_eq_right (by omega)]
        simp [lower, hh, hlv]
      · rw [Int.min_eq_left (by omega)]
        simp [lower, hh, hap]
    have hup : upper.cp.val = max (p : Int) z := by
      by_cases hh : z < (p : Int)
      · rw [Int.max_eq_left (by omega)]
        simp [upper, hh, hap]
      · rw [Int.max_eq_right (by omega)]
        simp [upper, hh, hlv]
    refine ⟨r, ?_, rfl, rfl, ?_, ?_, canonicalCharLengthNonempty p q a l s hp hq hs hn hap
      hlv (by omega) (by omega) he, ?_, fun h => False.elim (h0 h), ?_, ?_,
      canonicalCharIteration p q a l s hp hq ha hs hn hlbits he⟩
    · rw [colon_vchar, hlast]
      rfl
    · simp [r, h0, hlv, Except.map, z, n]
    · simpa only [h0, decide_false] using he
    · rw [char_checked_length_nonempty r he]
      simp [h0, Except.map]
    · intro _
      change (JMinimum.minimum r : JlX VChar).map (fun c => c.cp.val) = _ ∧
        (JMaximum.maximum r : JlX VChar).map (fun c => c.cp.val) = _
      simp only [hmin, hmax, Except.map, hlo, hup, z, n, and_self]
    · intro m x hm hx
      have hvx := canonicalCharCodepoint m x hm hx
      have hle1 : JLe.le lower x = decide (lower.cp.val ≤ (m : Int)) := by
        by_cases hh : z < (p : Int)
        · rw [show lower = l by simp [lower, hh], canonicalCharLe z.toNat m l x hl0 hm hlbits hx,
            Int.toNat_of_nonneg hz.1, hlv]
        · rw [show lower = a by simp [lower, hh], canonicalCharLe p m a x hp hm ha hx, hap]
      have hle2 : JLe.le x upper = decide ((m : Int) ≤ upper.cp.val) := by
        by_cases hh : z < (p : Int)
        · rw [show upper = a by simp [upper, hh], canonicalCharLe m p x a hm hp hx ha, hap]
        · rw [show upper = l by simp [upper, hh], canonicalCharLe m z.toNat x l hm hl0 hx hlbits,
            Int.toNat_of_nonneg hz.1, hlv]
      have hmem : (m : Int) ∈ stepInts p s.val q ↔
          lower.cp.val ≤ (m : Int) ∧ (m : Int) ≤ upper.cp.val ∧ ((m : Int) - p).fmod s.val = 0 := by
        rw [mem_stepInts_fmod _ _ _ _ hs hn, Int.fmod_eq_fmod_iff_fmod_sub_eq_zero]
        change ((if z < (p : Int) then z else p) ≤ (m : Int) ∧
          (m : Int) ≤ (if z < (p : Int) then (p : Int) else z) ∧
          ((m : Int) - p).fmod s.val = 0) ↔ _
        by_cases hh : z < (p : Int) <;> simp only [lower, upper, hh, ite_true, ite_false, hap, hlv]
      have hdiff : wrapInt .i64 (x.cp.val - a.cp.val) = (m : Int) - p := by
        rw [hvx, hap]
        exact i64_small' (by omega) (by omega)
      have hstep : r.step.val ≠ 0 := hs
      simp only [in_AbstractChar_AbstractRange, he, step_vchar, first_vchar, iszero64, hstep,
        decide_false, Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure]
      simp only [hmin, hmax, hle1, hle2, ctor_vchar, bind, Except.bind]
      by_cases h1 : lower.cp.val ≤ (m : Int) <;> by_cases h2 : (m : Int) ≤ upper.cp.val
      · simp only [h1, h2, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, first_vchar,
          r, step_vchar, ctor_vchar, bind, Except.bind]
        rw [mod_iv _ _ hs]
        simp [hs, eq_iv, jint0_val, hdiff, hmem, h1, h2, pure, Except.pure]
      · simp [hstep, h1, h2, hmem, pure, Except.pure]
      · simp [hstep, h1, h2, hmem, pure, Except.pure]
      · simp [hstep, h1, h2, hmem, pure, Except.pure]

theorem CanonicalCharRangeQueriesReasonable_proven : CanonicalCharRangeQueriesReasonable :=
  CanonicalCharRangeQueriesReasonable_weaken CanonicalCharRangeQueries_proven

/-- Reversal preserves every successfully iterated Char sequence and reverses
its order.  This includes empty ranges and every Int64 step accepted by colon.
Sources: `reverse`'s collection contract; `base/range.jl:1445`.
-/
def CharReverseIteration : Prop :=
  ∀ (a b : VChar) (s : JInt64) (r : StepRange VChar JInt64)
    (fuel : Nat) (xs : List VChar),
    JColon3.colon a s b = .ok r → iterList r fuel = .ok xs →
    ∃ q : StepRange VChar JInt64,
      _reverse_OrdinalRange r ⟨⟩ = .ok q ∧ iterList q fuel = .ok xs.reverse

theorem charReverseIteration_refuted : ¬ CharReverseIteration := by
  intro h
  let a := vasc 97 (by decide)
  let b := vasc 122 (by decide)
  let s := JInt.lit .i64 IntTy.i64.min
  let r : StepRange VChar JInt64 := ⟨a, s, b⟩
  have hc : JColon3.colon a s b = .ok r := by decide +kernel
  have hi : iterList r 1 = .ok ([] : List VChar) := by decide +kernel
  obtain ⟨q, hq, he⟩ := h a b s r 1 [] hc hi
  have hr : (_reverse_OrdinalRange r ⟨⟩ : JlX (StepRange VChar JInt64)) =
      .ok ⟨b, s, b⟩ := by decide +kernel
  rw [hr] at hq
  cases hq
  have bad : iterList (⟨b, s, b⟩ : StepRange VChar JInt64) 1 ≠
      .ok ([] : List VChar) := by decide +kernel
  exact bad he

def CharReverseIterationReasonable : Prop :=
  ∀ (a b : VChar) (s : JInt64) (r : StepRange VChar JInt64)
    (fuel : Nat) (xs : List VChar),
    ReasonableJInt a.cp → ReasonableJInt b.cp → ReasonableJInt s →
    ReasonableJInt r.start.cp → ReasonableJInt r.step → ReasonableJInt r.stop.cp →
    ReasonableInt (Int.ofNat fuel) → ReasonableInt (Int.ofNat xs.length) →
    (∀ x ∈ xs, ReasonableJInt x.cp) →
    JColon3.colon a s b = .ok r → iterList r fuel = .ok xs →
    ∃ q : StepRange VChar JInt64,
      _reverse_OrdinalRange r ⟨⟩ = .ok q ∧ iterList q fuel = .ok xs.reverse

theorem charReverseIterationReasonable_weaken :
    CharReverseIteration → CharReverseIterationReasonable :=
  fun h a b s r fuel xs _ _ _ _ _ _ _ _ _ => h a b s r fuel xs

theorem charReverseIterationReasonable_refuted : ¬ CharReverseIterationReasonable := by
  intro h
  let a : VChar := ⟨0x61620000, JInt.lit .i64 97, rfl⟩
  let b := vasc 98 (by decide)
  let canon := vasc 97 (by decide)
  let s := JInt.lit .i64 1
  let r : StepRange VChar JInt64 := ⟨a, s, b⟩
  let q' : StepRange VChar JInt64 := ⟨b, JInt.lit .i64 (-1), canon⟩
  have hc : JColon3.colon a s b = .ok r := by decide +kernel
  have hi : iterList r 3 = .ok [a, b] := by decide +kernel
  have reasonableElements : ∀ x ∈ [a, b], ReasonableJInt x.cp := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide +kernel
  obtain ⟨q, hq, he⟩ := h a b s r 3 [a, b]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) reasonableElements hc hi
  have hr : (_reverse_OrdinalRange r ⟨⟩ : JlX (StepRange VChar JInt64)) = .ok q' :=
    by decide +kernel
  rw [hr] at hq
  cases hq
  exact (show iterList q' 3 ≠ .ok ([a, b] : List VChar).reverse by decide +kernel) he

/-- Exhaustive byte endpoints; the wider grid contains extrema and their two
neighbours, zero, both unit signs, and every representable signed power of two
or ten.  This is the same grid policy as the central range search. -/
def relationIntegerGrid (t : IntTy) : List Int :=
  if t.bits = 8 then
    (List.range 256).map fun k => t.min + Int.ofNat k
  else
    let boundaries := [t.min, t.min + 1, t.min + 2, t.max - 2, t.max - 1, t.max, -1, 0, 1]
    let twos := (List.range (t.bits + 1)).flatMap fun k =>
      let p : Int := 2 ^ k
      [p, -p]
    let tens := (List.range 40).flatMap fun k =>
      let p : Int := 10 ^ k
      [p, -p]
    ((boundaries ++ twos ++ tens).filter fun x => t.min ≤ x && x ≤ t.max).mergeSort (· ≤ ·)
      |>.eraseDups

/-- Exact values used by the reproducible boundary search.  Surrogates and values
above U+10FFFF are deliberately retained: Julia's constructor accepts them. -/
def charCodepointGrid : List Nat :=
  [0, 1, 2, 9, 10, 31, 32, 64, 65, 66, 126, 127, 128, 129, 254, 255, 256, 257,
   0x7fe, 0x7ff, 0x800, 0x801, 0xd7fe, 0xd7ff, 0xd800, 0xd801, 0xdffe, 0xdfff,
   0xe000, 0xe001, 0xfffe, 0xffff, 0x10000, 0x10001, 0x10fffe, 0x10ffff,
   0x110000, 0x110001, 0x1ffffe, 0x1fffff]

def charStepGrid : List Int :=
  (relationIntegerGrid .i64 ++ [-127, 127]).mergeSort (· ≤ ·) |>.eraseDups

/-- Raw character storage values: UInt32 extrema and their neighbours, signed
boundary neighbours, powers of two and ten, and the existing malformed-A witness.
Conversion failures are counted separately because `VChar` requires `Int(c)`.
-/
def charRawGrid : List Nat :=
  let boundaries := [0, 1, 2, 2^31 - 2, 2^31 - 1, 2^31, 2^31 + 1,
    2^32 - 3, 2^32 - 2, 2^32 - 1, 0x41000041]
  let twos := (List.range 33).map fun k => 2 ^ k
  let tens := (List.range 11).map fun k => 10 ^ k
  ((boundaries ++ twos ++ tens).filter (· < 2^32)).mergeSort (· ≤ ·) |>.eraseDups

def charFromCodepoint (p : Nat) : JlX VChar := do
  let bits ← liftChar (char_UInt32 (UInt32.ofNat p))
  toVChar bits

def charResultEq (r : JlX VChar) (n : Int) : Bool :=
  match r with
  | .ok c => c.cp.val == n
  | .error _ => false

def charArgumentError {α : Type} (r : JlX α) : Bool :=
  match r with
  | .error (.jl (.argumentError _)) => true
  | _ => false

def charCountEq (r : JlX (JInt64 ⊕ JInt64)) (n : Int) : Bool :=
  match r with
  | .ok v => sumVal v == n
  | .error _ => false

def charBoolEq (r : JlX Bool) (b : Bool) : Bool :=
  match r with
  | .ok v => v == b
  | .error _ => false

structure CharSearchCell where
  name : String
  tested : Nat := 0
  failed : Nat := 0
  first : Option (List Int) := none
  deriving Repr

def recordCharCheck (cells : Array CharSearchCell) (i : Nat) (ok : Bool)
    (args : List Int) : Array CharSearchCell :=
  cells.modify i fun c => { c with
    tested := c.tested + 1
    failed := c.failed + if ok then 0 else 1
    first := if ok || c.first.isSome then c.first else some args }

def mixedEqualityCheck (t u : IntTy) (av bv cv dv : Int) : Bool :=
  let a := JInt.lit t av
  let b := JInt.lit t bv
  let c := JInt.lit u cv
  let d := JInt.lit u dv
  match (JColon2.colon a b : JlX (UnitRange (JInt t))),
        (JColon2.colon c d : JlX (UnitRange (JInt u))) with
  | .ok r, .ok q =>
    charBoolEq (eq_AbstractUnitRange_AbstractUnitRange r q)
      (decide ((b.val < a.val ∧ d.val < c.val) ∨ (a.val = c.val ∧ b.val = d.val)))
  | _, _ => false

def mixedOneToEqualityCheck (t u : IntTy) (mv nv : Int) : Bool :=
  let m := JInt.lit t mv
  let n := JInt.lit u nv
  match (JOneTo1.oneTo m : JlX (OneTo (JInt t))),
        (JOneTo1.oneTo n : JlX (OneTo (JInt u))) with
  | .ok r, .ok q =>
    charBoolEq (eq_OneTo_OneTo r q) (max 0 m.val == max 0 n.val)
  | _, _ => false

def mixedStepEqualityCheck (t v : IntTy) (av sv bv cv uv dv : Int) : Option Bool :=
  let a := JInt.lit t av
  let s := JInt.lit t sv
  let b := JInt.lit t bv
  let c := JInt.lit v cv
  let u := JInt.lit v uv
  let d := JInt.lit v dv
  if s.val == 0 || u.val == 0 then none else
    letI : JHasLengthOne (StepRange (JInt t) (JInt t)) := ⟨_has_length_one_OrdinalRange⟩
    letI : JHasLengthOne (StepRange (JInt v) (JInt v)) := ⟨_has_length_one_OrdinalRange⟩
    match (JColon3.colon a s b : JlX (StepRange (JInt t) (JInt t))),
          (JColon3.colon c u d : JlX (StepRange (JInt v) (JInt v))) with
    | .ok r, .ok q =>
      let n := stepCount a.val s.val b.val
      let m := stepCount c.val u.val d.val
      some (charBoolEq (eq_OrdinalRange_OrdinalRange r q)
        ((n == 0 && m == 0) ||
         (n == m && a.val == c.val && (n == 1 || s.val == u.val))))
    | _, _ => some false

def fullyMixedStepEqualityCheck (t v : IntTy) (av sv bv cv uv dv : Int) : Option Bool :=
  let a := JInt.lit t av
  let s := JInt.lit v sv
  let b := JInt.lit t bv
  let c := JInt.lit v cv
  let u := JInt.lit t uv
  let d := JInt.lit v dv
  letI : JHasLengthOne (StepRange (JInt (pTy t v)) (JInt v)) := ⟨_has_length_one_OrdinalRange⟩
  letI : JHasLengthOne (StepRange (JInt (pTy v t)) (JInt t)) := ⟨_has_length_one_OrdinalRange⟩
  match (colon_T_step_T_Real a s b : JlX (StepRange (JInt (pTy t v)) (JInt v))),
        (colon_T_step_T_Real c u d : JlX (StepRange (JInt (pTy v t)) (JInt t))) with
  | .ok r, .ok q =>
    let n := stepCount a.val s.val b.val
    let m := stepCount c.val u.val d.val
    some (charBoolEq (eq_OrdinalRange_OrdinalRange r q)
      ((n == 0 && m == 0) ||
       (n == m && a.val == c.val && (n == 1 || s.val == u.val))))
  | _, _ => none

def runMixedEqualitySearch : IO Unit := do
  let types : List IntTy := [.i8, .u8, .i16, .u16, .i32, .u32, .i64, .u64, .i128, .u128]
  let chosen ← IO.getEnv "RANGES_RELATION_TYPES"
  for t in types do
    if chosen.isNone || chosen == some t.name then
      let grid := relationIntegerGrid t
      IO.println s!"RELATION_GRID {t.name} size={grid.length} values={grid}"
      for u in types do
        let mut cells : Array CharSearchCell :=
          #[{ name := "mixed_unit_equality" }, { name := "mixed_oneto_equality" },
            { name := "mixed_step_equality" }, { name := "fully_mixed_step_equality" }]
        for av in grid do
          for bv in grid do
            for cd in [(av, bv), (av + 1, bv), (av, bv + 1), (bv, av)] do
              let cv := (JInt.lit u cd.1).val
              let dv := (JInt.lit u cd.2).val
              cells := recordCharCheck cells 0 (mixedEqualityCheck t u av bv cv dv)
                [av, bv, cv, dv]
            let nv := (JInt.lit u bv).val
            cells := recordCharCheck cells 1 (mixedOneToEqualityCheck t u av nv) [av, nv]
            for sv in ([-1, 1] : List Int) do
              for uv in [sv, 2 * sv] do
                let cv := (JInt.lit u av).val
                let dv := (JInt.lit u bv).val
                match mixedStepEqualityCheck t u av sv bv cv uv dv with
                | none => pure ()
                | some ok => cells := recordCharCheck cells 2 ok [av, (JInt.lit t sv).val, bv, cv, (JInt.lit u uv).val, dv]
                match fullyMixedStepEqualityCheck t u av sv bv cv uv dv with
                | none => pure ()
                | some ok => cells := recordCharCheck cells 3 ok [av, (JInt.lit u sv).val, bv, cv, (JInt.lit t uv).val, dv]
        for cell in cells do
          IO.println s!"RESULT {t.name}/{u.name} {cell.name} tested={cell.tested} failed={cell.failed} first={repr cell.first}"

def charProgressionContains (p s q x : Int) : Bool :=
  let n := stepCount p s q
  let last := p + (n - 1) * s
  decide (0 < n ∧ min p last ≤ x ∧ x ≤ max p last ∧ (x - p) % s = 0)

def runCharSearch : IO Unit := do
  let names := #["constructor", "first", "step", "isempty", "length", "checked_length",
    "minimum", "maximum", "membership", "iteration", "last", "reverse"]
  let mut cells : Array CharSearchCell := names.map fun name => { name }
  IO.println s!"CHAR_GRID codepoints={charCodepointGrid} steps={charStepGrid}"
  IO.println "CHAR_GRID all endpoint pairs; all step seeds; every grid codepoint as membership query; full iteration when count <= 1024"
  for p in charCodepointGrid do
    for q in charCodepointGrid do
      for sv in charStepGrid do
        let args : List Int := [p, sv, q]
        match charFromCodepoint p, charFromCodepoint q with
        | .ok a, .ok b =>
          let s := JInt.lit .i64 sv
          let n := stepCount p sv q
          let expectedLast := (p : Int) + (n - 1) * sv
          let result : JlX (StepRange VChar JInt64) := JColon3.colon a s b
          if sv == 0 then
            cells := recordCharCheck cells 0 (charArgumentError result) args
          else
            match result with
            | .error _ => cells := recordCharCheck cells 0 false args
            | .ok r =>
              cells := recordCharCheck cells 0 true args
              cells := recordCharCheck cells 1 (charResultEq (JFirst.first r) p) args
              cells := recordCharCheck cells 2
                (match JStep.step r with | .ok v => v.val == sv | .error _ => false) args
              cells := recordCharCheck cells 10
                (charResultEq (JLast.last r) (if n == 0 then q else expectedLast)) args
              cells := recordCharCheck cells 3
                (charBoolEq (JIsempty.isempty r) (n == 0)) args
              cells := recordCharCheck cells 4 (charCountEq (length_OrdinalRange r) n) args
              let checked : JlX (JInt64 ⊕ JInt64) := checked_length_OrdinalRange r
              let checkedOk := if n == 0 then charCountEq checked 0 else
                match checked with
                | .error (.jl (.methodError "checked_sub")) => true
                | _ => false
              cells := recordCharCheck cells 5 checkedOk args
              cells := recordCharCheck cells 6
                (if n == 0 then charArgumentError (minimum_AbstractRange r : JlX VChar)
                 else charResultEq (minimum_AbstractRange r) (min p expectedLast)) args
              cells := recordCharCheck cells 7
                (if n == 0 then charArgumentError (maximum_AbstractRange r : JlX VChar)
                 else charResultEq (maximum_AbstractRange r) (max p expectedLast)) args
              for m in charCodepointGrid do
                match charFromCodepoint m with
                | .error _ => cells := recordCharCheck cells 8 false [p, sv, q, m]
                | .ok x =>
                  cells := recordCharCheck cells 8
                    (charBoolEq (in_AbstractChar_AbstractRange x r)
                      (charProgressionContains p sv q m)) [p, sv, q, m]
              if n ≤ 1024 then
                match iterList r n.toNat with
                | .error _ => cells := recordCharCheck cells 9 false args
                | .ok xs =>
                  cells := recordCharCheck cells 9
                    (xs.map (fun c => c.cp.val) == stepInts p sv q) args
                  let reverseOk := match
                      (_reverse_OrdinalRange r ⟨⟩ : JlX (StepRange VChar JInt64)) with
                    | .error _ => false
                    | .ok qr => match iterList qr (n.toNat + 1) with
                      | .error _ => false
                      | .ok ys => ys.map VChar.bits == (xs.reverse.map VChar.bits)
                  cells := recordCharCheck cells 11 reverseOk args
        | _, _ => cells := recordCharCheck cells 0 false args
  for cell in cells do
    IO.println s!"RESULT Char {cell.name} tested={cell.tested} failed={cell.failed} first={repr cell.first}"

/-- Reuses the supplied `CharRangeInEq` contract rather than declaring it again.
Only completed iterations are compared. -/
def runCharEqualitySearch : IO Unit := do
  let mut cells : Array CharSearchCell := #[{ name := "existing_CharRangeInEq" }]
  let mut rejected := 0
  let mut convertible := 0
  for raw in charRawGrid do
    match toVChar (UInt32.ofNat raw) with
    | .ok _ => convertible := convertible + 1
    | .error _ => rejected := rejected + 1
  IO.println s!"CHAR_RAW_GRID values={charRawGrid} convertible={convertible} rejected={rejected}"
  for p in charCodepointGrid do
    for q in charCodepointGrid do
      let n := stepCount p 1 q
      if n ≤ 1024 then
        match charFromCodepoint p, charFromCodepoint q with
        | .ok a, .ok b =>
          match (JColon2.colon a b : JlX (StepRange VChar JInt64)) with
          | .ok r =>
            match iterList r n.toNat with
            | .ok xs =>
              for raw in charRawGrid do
                match toVChar (UInt32.ofNat raw) with
                | .ok x =>
                  cells := recordCharCheck cells 0
                    (charBoolEq (in_AbstractChar_AbstractRange x r)
                      (xs.any fun c => eq_Char x.bits c.bits)) [p, q, raw]
                | .error _ => pure ()
            | .error _ => IO.println s!"CHAR_RAW_GRID unexpected iteration failure endpoints={[p,q]}"
          | .error _ => IO.println s!"CHAR_RAW_GRID unexpected constructor failure endpoints={[p,q]}"
        | _, _ => IO.println s!"CHAR_RAW_GRID unexpected endpoint conversion failure endpoints={[p,q]}"
  for cell in cells do
    IO.println s!"RESULT Char {cell.name} tested={cell.tested} failed={cell.failed} first={repr cell.first}"

#eval show IO Unit from do
  if (← IO.getEnv "RANGES_CHAR_SEARCH") == some "1" then do
    runCharSearch
    runCharEqualitySearch
  else
    IO.println "Character boundary search compiled. Set RANGES_CHAR_SEARCH=1 to execute it."

#eval show IO Unit from do
  if (← IO.getEnv "RANGES_RELATION_SEARCH") == some "1" then
    runMixedEqualitySearch
  else
    IO.println "Mixed integer equality search compiled. Set RANGES_RELATION_SEARCH=1 to execute it."

def charRelationsEntries : List JuliaLean.Registry.Entry := [
  { id := "search-ranges-mixed-unit-equality"
    juliaFile := "base/range.jl"
    juliaFns := ["==(::AbstractUnitRange, ::AbstractUnitRange)", "UnitRange"]
    statement := "Unit ranges of arbitrary, possibly different BitInteger types compare equal exactly when their mathematical integer element lists agree."
    source := "base/range.jl:1163-1165; array equality contract"
    status := .proven
    prop := ``MixedUnitRangeElementEquality
    thm := some ``mixedUnitRangeElementEquality_proven
    notes := "Extends the supplied same-element-type UnitRangeQueries equality clause to all pairs of BitInteger types." },
  { id := "search-ranges-mixed-oneto-equality"
    juliaFile := "base/range.jl"
    juliaFns := ["==(::OneTo, ::OneTo)", "OneTo"]
    statement := "OneTo ranges of arbitrary, possibly different BitInteger types compare equal exactly when their mathematical integer element lists agree."
    source := "OneTo docstring; base/range.jl:1166"
    status := .proven
    prop := ``MixedOneToElementEquality
    thm := some ``mixedOneToElementEquality_proven
    notes := "Extends the same-element-type equality clause of the supplied OneToOps contract." },
  { id := "search-ranges-mixed-step-equality"
    juliaFile := "base/range.jl"
    juliaFns := ["==(::OrdinalRange, ::OrdinalRange)", "StepRange"]
    statement := "Integer step ranges compare equal exactly when their ordered integer element lists agree, including comparisons between different endpoint and step types on the two sides."
    source := "Collection equality contract; base/range.jl:1157-1161"
    status := .proven
    prop := ``MixedStepRangeElementEquality
    thm := some ``mixedStepRangeElementEquality_proven
    notes := "Extends the same-element-type supplied GenericRangeEquality contract; each range uses one BitInteger type, and the two ranges may use different types." },
  { id := "search-ranges-fully-mixed-step-equality"
    juliaFile := "base/range.jl"
    juliaFns := ["==(::OrdinalRange, ::OrdinalRange)", "(:)(start::T, step, stop::T)"]
    statement := "After successful construction, integer step ranges compare by their ordered integer elements even when all four endpoint and step types are selected independently."
    source := "Collection equality contract; base/range.jl:64-75,1157-1161"
    status := .proven
    prop := ``FullyMixedStepRangeElementEquality
    thm := some ``FullyMixedStepRangeElementEquality_proven
    rprop := some ``FullyMixedStepRangeElementEqualityReasonable
    rweaken := some ``FullyMixedStepRangeElementEqualityReasonable_weaken
    rstatus := .proven
    rthm := some ``FullyMixedStepRangeElementEqualityReasonable_proven
    notes := "Independent endpoint and step types follow the source remainder and wrapping branches." },
  { id := "search-ranges-canonical-char-queries"
    juliaFile := "base/range.jl"
    juliaFns := ["StepRange", "first", "last", "step", "isempty", "length", "checked_length", "minimum", "maximum", "in", "iterate"]
    statement := "Ranges of all canonically constructed Char values follow their mathematical codepoint progression for construction, length, emptiness, extrema, membership and iteration."
    source := "base/char.jl:211-220; base/range.jl:64-75,353-401,776-792,883-884,1495-1501"
    status := .proven
    prop := ``CanonicalCharRangeQueries
    thm := some ``CanonicalCharRangeQueries_proven
    rprop := some ``CanonicalCharRangeQueriesReasonable
    rweaken := some ``CanonicalCharRangeQueriesReasonable_weaken
    rstatus := .proven
    rthm := some ``CanonicalCharRangeQueriesReasonable_proven
    notes := "The canonical encoding preserves codepoint order and decodes exactly across all four widths. A completed iteration advances through that encoding until the stored stop." },
  { id := "search-ranges-relations-char-reverse"
    juliaFile := "base/range.jl"
    juliaFns := ["reverse(::StepRange{Char,Int64})", "iterate", "isempty"]
    statement := "Reversing a constructed Char step range yields the same character elements in reverse order, including preservation of emptiness."
    source := "reverse collection contract; base/range.jl:1445"
    status := .refuted
    prop := ``CharReverseIteration
    thm := some ``charReverseIteration_refuted
    rprop := some ``CharReverseIterationReasonable
    rweaken := some ``charReverseIterationReasonable_weaken
    rstatus := .refuted
    rthm := some ``charReverseIterationReasonable_refuted
    notes := "Negating typemin(Int64) turns the empty 'a':typemin(Int64):'z' into singleton 'z'. With step 1, a = reinterpret(Char, UInt32(0x61620000)) yields a:1:'b' whose reverse normalizes the raw 'a' endpoint to 0x61000000. The latter uses only reasonable integer inputs." }
]

end JuliaLean.Proofs.Search.ranges
