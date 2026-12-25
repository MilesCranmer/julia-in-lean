import JuliaLean.Proofs.base.rational.ConversionContracts

namespace JuliaLean.Proofs.base.rational

open JuliaLean JuliaLean.Promotion
open JuliaLean.base.rational
attribute [local instance] instDecidableEqExceptTJlErrorOption

namespace Layer5

open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
set_option maxRecDepth 4096
open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
set_option maxRecDepth 4096

open JuliaLean.Proofs.base.int
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.rational.DivGcdCtorLemmas
open JuliaLean.Proofs.base.rational.ComparisonAndRoundingLemmas

def Widening.val {t s : IntTy} {W : Type} : Widening t s W → W → Int
  | .same .., w => w.val
  | .signedUnsigned .., w => w.val
  | .unsignedSigned .., w => w.val

private theorem widen_same_product_fits {t s wt ws : IntTy}
    (hs : t.signed = s.signed)
    (ht : JuliaLean.base.int.widenType t = some wt)
    (hu : JuliaLean.base.int.widenType s = some ws)
    (a : JInt t) (b : JInt s) :
    let P := wt.promote ws
    (wt.min ≤ a.val ∧ a.val ≤ wt.max) ∧
    (ws.min ≤ b.val ∧ b.val ≤ ws.max) ∧
    (P.min ≤ a.val ∧ a.val ≤ P.max) ∧
    (P.min ≤ b.val ∧ b.val ≤ P.max) ∧
    (P.min ≤ a.val * b.val ∧ a.val * b.val ≤ P.max) := by
  have ha := a.property
  have hb := b.property
  have hK : ∀ {u : IntTy} (x : JInt u), x.val.natAbs ≤ max u.min.natAbs u.max.natAbs := fun {u} x => by
    have := x.property
    cases u <;> simp_all [IntTy.signed, IntTy.min, IntTy.max, IntTy.bits] <;> omega
  have hbound := mul_natAbs_le (hK a) (hK b)
  have hnn : 0 ≤ a.val → 0 ≤ b.val → 0 ≤ a.val * b.val := Int.mul_nonneg
  cases t <;> cases s <;>
    simp only [JuliaLean.base.int.widenType, JuliaLean.base.int.widen_Int8,
      JuliaLean.base.int.widen_Int16, JuliaLean.base.int.widen_Int32,
      JuliaLean.base.int.widen_Int64, JuliaLean.base.int.widen_UInt8,
      JuliaLean.base.int.widen_UInt16, JuliaLean.base.int.widen_UInt32,
      JuliaLean.base.int.widen_UInt64, Option.some.injEq, reduceCtorEq] at ht hu
  all_goals (try contradiction)
  all_goals
    subst ht; subst hu
    try (simp [IntTy.signed] at hs)
    simp only [IntTy.promote, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at ha hb hbound ⊢
    simp at ha hb hbound ⊢
    omega
theorem widening_product_val {t s : IntTy} {W : Type} (w : Widening t s W)
    (a : JInt t) (b : JInt s) :
    w.val (w.product a b) = a.val * b.val := by
  cases w with
  | same wt ws hs ht hu =>
    dsimp only [Widening.product, Widening.val]
    have hok : JuliaLean.base.number.widemul
        (fun x => .ok (JuliaLean.base.int.widenTo wt x))
        (fun x => .ok (JuliaLean.base.int.widenTo ws x))
        (fun x y => .ok (JuliaLean.base.int.binop JuliaLean.base.int.mulSame x y)) a b =
      .ok (JuliaLean.base.int.binop JuliaLean.base.int.mulSame
        (JuliaLean.base.int.widenTo wt a) (JuliaLean.base.int.widenTo ws b)) := rfl
    rw [okOf_eq hok, binop_eq, mulSame_val, remT_val, remT_val, widenTo_val, widenTo_val]
    obtain ⟨hwt_a, hws_b, hP_a, hP_b, hP_prod⟩ := widen_same_product_fits hs ht hu a b
    rw [wrapInt_of_inRange wt a.val hwt_a,
        wrapInt_of_inRange ws b.val hws_b,
        wrapInt_of_inRange (wt.promote ws) a.val hP_a,
        wrapInt_of_inRange (wt.promote ws) b.val hP_b,
        wrapInt_of_inRange (wt.promote ws) (a.val * b.val) hP_prod]
  | signedUnsigned wt ws hs hu ht hw =>
    dsimp only [Widening.product, Widening.val]
    have hwt : ∀ x : JInt t, (JuliaLean.base.int.widenTo wt x).val = x.val := fun x => by
      have hx := x.property
      rw [widenTo_val]
      cases t <;>
        simp only [JuliaLean.base.int.widenType, JuliaLean.base.int.widen_Int8,
          JuliaLean.base.int.widen_Int16, JuliaLean.base.int.widen_Int32,
          JuliaLean.base.int.widen_Int64, Option.some.injEq, reduceCtorEq] at ht
      all_goals (try contradiction)
      all_goals (subst ht; exact wrapInt_of_inRange _ _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hx ⊢; omega))
    have hws : ∀ y : JInt s, (JuliaLean.base.int.widenTo ws y).val = y.val := fun y => by
      have hy := y.property
      rw [widenTo_val]
      cases s <;>
        simp only [JuliaLean.base.int.widenType, JuliaLean.base.int.widen_UInt8,
          JuliaLean.base.int.widen_UInt16, JuliaLean.base.int.widen_UInt32,
          JuliaLean.base.int.widen_UInt64, Option.some.injEq, reduceCtorEq] at hw
      all_goals (try contradiction)
      all_goals (subst hw; exact wrapInt_of_inRange _ _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hy ⊢; omega))
    exact (widemulExact_proven.1 t s wt ws hs hu ht hw
      (JuliaLean.base.int.widenTo wt) (JuliaLean.base.int.widenTo ws) hwt hws a b).1
  | unsignedSigned wt ws hs hu ht hw =>
    dsimp only [Widening.product, Widening.val]
    have hwt : ∀ x : JInt t, (JuliaLean.base.int.widenTo wt x).val = x.val := fun x => by
      have hx := x.property
      rw [widenTo_val]
      cases t <;>
        simp only [JuliaLean.base.int.widenType, JuliaLean.base.int.widen_UInt8,
          JuliaLean.base.int.widen_UInt16, JuliaLean.base.int.widen_UInt32,
          JuliaLean.base.int.widen_UInt64, Option.some.injEq, reduceCtorEq] at ht
      all_goals (try contradiction)
      all_goals (subst ht; exact wrapInt_of_inRange _ _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hx ⊢; omega))
    have hws : ∀ y : JInt s, (JuliaLean.base.int.widenTo ws y).val = y.val := fun y => by
      have hy := y.property
      rw [widenTo_val]
      cases s <;>
        simp only [JuliaLean.base.int.widenType, JuliaLean.base.int.widen_Int8,
          JuliaLean.base.int.widen_Int16, JuliaLean.base.int.widen_Int32,
          JuliaLean.base.int.widen_Int64, Option.some.injEq, reduceCtorEq] at hw
      all_goals (try contradiction)
      all_goals (subst hw; exact wrapInt_of_inRange _ _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hy ⊢; omega))
    have h := (widemulExact_proven.1 s t ws wt hu hs hw ht
      (JuliaLean.base.int.widenTo ws) (JuliaLean.base.int.widenTo wt) hws hwt b a).2
    simpa [JuliaLean.base.int.widemul_Unsigned_Signed] using h


/-- 1. `conversion_and_unary` (`rational-generic-numeric-values`). -/
theorem conversion_and_unary_aux {T U : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (x : Rational U) :
    let run := convertRat i j x
    (FitsPair i (rn j x) (rd j x) → ∃ y, run = .ok y ∧ Components i j y x) ∧
    (¬ FitsPair i (rn j x) (rd j x) → IsInexact run) ∧
    (FitsPair i (rn j x) (rd j x) → i.fits (-rn j x) →
      ∃ y z, run = .ok y ∧ neg i y = .ok z ∧ rn i z = -rn j x ∧ rd i z = rd j x) ∧
    (FitsPair i (rn j x) (rd j x) → ¬ i.fits (-rn j x) →
      ∃ y, run = .ok y ∧ IsOverflow (neg i y)) ∧
    (FitsPair i (rn j x) (rd j x) → ∃ y,
      unsafeRationalTypeSource T (fun n => i.ops.fromInt (val j n))
        (fun n => i.ops.fromInt (val j n)) x.num x.den = .ok y ∧ Components i j y x) := by
  cases i with | bits t =>
  cases j with | bits s =>
  intro run
  have huv := Layer4.unsafe_values_aux (.bits t) (.bits s) x.num x.den
  have hrun_eq : run = unsafeRationalTypeSource (JInt t)
      (fun n => (IntegerParameters.ops (.bits t)).fromInt (val (.bits s) n))
      (fun n => (IntegerParameters.ops (.bits t)).fromInt (val (.bits s) n)) x.num x.den := rfl
  refine ⟨fun hfp => ?_, fun hnot => ?_, fun hfp hf_neg => ?_, fun hfp hnf_neg => ?_, fun hfp => ?_⟩
  · obtain ⟨y, hy_ok, hyn, hyd⟩ := huv.1 hfp
    exact ⟨y, hy_ok, hyn, hyd⟩
  · exact huv.2 hnot
  · obtain ⟨y, hy_ok, hyn, hyd⟩ := huv.1 hfp
    have hneg_y : (IntegerParameters.fits (.bits t) (-rn (.bits t) y) →
        ∃ z, neg (.bits t) y = .ok z ∧ rn (.bits t) z = -rn (.bits t) y ∧ rd (.bits t) z = rd (.bits t) y) := by
      intro hf
      unfold neg at hf ⊢
      dsimp only [rn, rd, val, IntegerParameters.fits, IntegerParameters.ops, jintOps] at hf ⊢
      by_cases hs : t.signed = true
      · simp only [hs, negBitSignedSource]
        have hmin_val : (JInt.typemin t).val = t.min := by cases t <;> decide
        have hmin_eq := max_lt_neg_min_of_signed hs
        have hne : (y.num == JInt.typemin t) = false := by
          rw [beq_eq_false_iff_ne]; intro h; have : y.num.val = t.min := by rw [h, hmin_val]
          omega
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure, unsafeRationalSameSource_pair]
        refine ⟨⟨-y.num, y.den⟩, rfl, ?_, rfl⟩
        exact wrapInt_of_inRange t (-y.num.val) hf
      · simp only [hs, negUnsignedSource, eq_eq y.num (JInt.lit t 0)]
        have hu : t.signed = false := Bool.eq_false_iff.mpr hs
        have hmin0 := min_eq_zero_of_unsigned hu
        have hy0 := nonneg_of_unsigned hu y.num
        have h0_val : (JInt.lit t 0).val = 0 := by cases t <;> decide
        have hyn0 : y.num.val = 0 := by omega
        simp only [h0_val, hyn0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure]
        exact ⟨y, rfl, by omega, rfl⟩
    have hyn' : rn (.bits t) y = rn (.bits s) x := hyn
    have hyd' : rd (.bits t) y = rd (.bits s) x := hyd
    obtain ⟨z, hz_ok, hzn, hzd⟩ := hneg_y (by rw [hyn']; exact hf_neg)
    exact ⟨y, z, hy_ok, hz_ok, by rw [hzn, hyn'], by rw [hzd, hyd']⟩
  · obtain ⟨y, hy_ok, hyn, _⟩ := huv.1 hfp
    have hyn' : rn (.bits t) y = rn (.bits s) x := hyn
    refine ⟨y, hy_ok, ?_⟩
    unfold neg at hnf_neg ⊢
    dsimp only [rn, rd, val, IntegerParameters.fits, IntegerParameters.ops, jintOps] at hnf_neg ⊢
    by_cases hs : t.signed = true
    · simp only [hs, ↓reduceDIte, negBitSignedSource]
      have hmin_val : (JInt.typemin t).val = t.min := by cases t <;> decide
      have hmin_eq := max_lt_neg_min_of_signed hs
      have hy_prop := y.num.property
      have hxmin : y.num.val = t.min := by change y.num.val = x.num.val at hyn'; omega
      have heq : (y.num == JInt.typemin t) = true := by
        rw [beq_iff_eq]; exact Subtype.ext (hxmin.trans hmin_val.symm)
      simp only [heq, ↓reduceIte, throwNumeratorTypeminSource]; exact ⟨_, rfl⟩
    · simp only [hs, negUnsignedSource, eq_eq y.num (JInt.lit t 0)]
      have hu : t.signed = false := Bool.eq_false_iff.mpr hs
      have hmin0 := min_eq_zero_of_unsigned hu
      have hmax0 := zero_le_max t
      have hy0 := nonneg_of_unsigned hu y.num
      have h0_val : (JInt.lit t 0).val = 0 := by cases t <;> decide
      have hyn_nz : y.num.val ≠ 0 := by change y.num.val = x.num.val at hyn'; omega
      simp only [h0_val, decide_eq_false hyn_nz, Bool.not_false, ↓reduceIte]
      exact ⟨"cannot negate unsigned number", rfl⟩
  · obtain ⟨y, hy_ok, hyn, hyd⟩ := huv.1 hfp
    exact ⟨y, hy_ok, hyn, hyd⟩



theorem bool_rounding_aux (t : IntTy) (x : Rational Bool) (mode : Rounding)
    (hvalid : x.num = true ∨ x.den = true) :
    let run := roundBoolRationalSource (JInt t) true (boolInteger t) x mode
    (x.den = false → run = .error .divideError) ∧
    (x.den = true → ∃ out, run = .ok out ∧
      out.val = (if x.num then 1 else 0) ∧
      out.val * (if x.den then 1 else 0) = (if x.num then 1 else 0)) := by
  rcases x with ⟨num, den⟩
  cases t <;> cases num <;> cases den <;> cases mode <;> simp_all <;> decide

/-- 9. `typed_integer_construction` (`rational-native-typed-integer-construction`). -/
theorem typed_integer_construction_aux (t s : IntTy) (n : JInt s) :
    let run := rationalIntAsSource (JInt t) (JuliaLean.base.int.convert t)
      (fun _ => JInt.lit s 1) n
    ((t.min ≤ n.val ∧ n.val ≤ t.max) → ∃ q, run = .ok q ∧
      Normalized q ∧ q.num.val = n.val ∧ q.den.val = 1) ∧
    (¬ (t.min ≤ n.val ∧ n.val ≤ t.max) → IsInexact run) := by
  intro run
  unfold run rationalIntAsSource JuliaLean.base.int.convert
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hone_s : (JInt.lit s 1).val = 1 := by cases s <;> decide
  have hone_fit : t.min ≤ 1 ∧ 1 ≤ t.max := ⟨Int.le_trans (min_le_zero t) (by decide), one_le_max t⟩
  rw [hone_s, convert_of_fits hone_fit]
  refine ⟨fun hfit => ?_, fun hnot => ?_⟩
  · rw [convert_of_fits hfit]
    exact ⟨⟨⟨n.val, hfit⟩, ⟨1, hone_fit⟩⟩, rfl, ⟨by dsimp; decide, Nat.gcd_one_right _⟩, rfl, rfl⟩
  · rw [convert_of_not_fits hnot]
    exact ⟨_, rfl⟩

/-- 10. `native_divgcd_value` (`rational-native-divgcd-value`). -/
theorem native_divgcd_value_aux (t s : IntTy) (x : JInt t) (y : JInt s) :
    let g : Int := Nat.gcd x.val.natAbs y.val.natAbs
    (g = 0 → dg (.bits t) (.bits s) x y = .error .divideError) ∧
    (g ≠ 0 → ∃ a b, dg (.bits t) (.bits s) x y = .ok (a,b) ∧
      a.val = x.val.tdiv g ∧ b.val = y.val.tdiv g ∧
      Nat.gcd a.val.natAbs b.val.natAbs = 1 ∧ a.val*y.val = x.val*b.val) := by
  have h := dgBits_spec x y
  refine ⟨h.1, fun hnz => ?_⟩
  obtain ⟨a, b, hok, ha, hb, _, _, hcop, _, _, hcross, _, _⟩ := h.2 hnz
  exact ⟨a, b, hok, ha, hb, hcop, hcross⟩

/-- 11. `native_bool_value` (`rational-native-bool-value`). -/
theorem native_bool_value_aux (t : IntTy) (x : Rat t) (hx : Normalized x) :
    let run := boolOfRatSource
      (fun q => eqRatIntSource (fun n => JuliaLean.base.int.eq n (JInt.lit .i64 1))
        JuliaLean.base.int.eq q (JInt.lit .i64 0))
      (fun q => eqRatIntSource (fun n => JuliaLean.base.int.eq n (JInt.lit .i64 1))
        JuliaLean.base.int.eq q (JInt.lit .i64 1)) x inexactErrorCore
    (run = .ok false ↔ x.num.val = 0) ∧
    (run = .ok true ↔ x.den.val > 0 ∧ x.num.val = x.den.val) ∧
    (x.num.val ≠ 0 → (x.den.val = 0 ∨ x.num.val ≠ x.den.val) → IsInexact run) := by
  intro run
  have h0 : (JInt.lit .i64 0).val = 0 := rfl
  have h1 : (JInt.lit .i64 1).val = 1 := rfl
  have heq0 : eqRatIntSource (fun n => JuliaLean.base.int.eq n (JInt.lit .i64 1))
      JuliaLean.base.int.eq x (JInt.lit .i64 0) = decide (x.num.val = 0) := by
    unfold eqRatIntSource eqRatIntMethod bwand Bind.bind Id.instMonad; dsimp only
    rw [eq_eq x.den (JInt.lit .i64 1), eq_eq x.num (JInt.lit .i64 0), h0, h1]
    by_cases hn0 : x.num.val = 0
    · have hd1 : x.den.val = 1 := (normalized_extremes_full hx).1 hn0
      simp [hn0, hd1]
    · simp [hn0]
  have heq1 : eqRatIntSource (fun n => JuliaLean.base.int.eq n (JInt.lit .i64 1))
      JuliaLean.base.int.eq x (JInt.lit .i64 1) = decide (x.den.val > 0 ∧ x.num.val = x.den.val) := by
    unfold eqRatIntSource eqRatIntMethod bwand Bind.bind Id.instMonad; dsimp only
    rw [eq_eq x.den (JInt.lit .i64 1), eq_eq x.num (JInt.lit .i64 1), h1]
    by_cases hd1 : x.den.val = 1
    · by_cases hn1 : x.num.val = 1 <;> simp [hd1, hn1]
    · have hnot : ¬ (x.den.val > 0 ∧ x.num.val = x.den.val) := by
        rintro ⟨hd_pos, hnd⟩
        apply hd1
        have hg := hx.2
        rw [hnd, Nat.gcd_self] at hg
        omega
      simp [hd1, hnot]
  unfold run boolOfRatSource
  simp only [heq0, heq1]
  refine ⟨?_, ?_, fun hn0 hnot1 => ?_⟩
  · by_cases hn0 : x.num.val = 0
    · simp [hn0]
    · by_cases h1_cond : x.den.val > 0 ∧ x.num.val = x.den.val <;> simp [hn0, h1_cond]
  · by_cases h1_cond : x.den.val > 0 ∧ x.num.val = x.den.val
    · simp [h1_cond.1, h1_cond.2, show x.den.val ≠ 0 by omega]
    · by_cases hn0 : x.num.val = 0
      · simp [hn0, show ¬ (0 < x.den.val ∧ (0 : Int) = x.den.val) by omega]
      · simp [hn0, h1_cond]
  · have hnot_c1 : ¬ (x.den.val > 0 ∧ x.num.val = x.den.val) := by
      rcases hnot1 with hd0 | hne <;> omega
    simp [hn0, hnot_c1, IsInexact]

/-- 12. `native_integer_value` (`rational-native-integer-value`). -/
theorem native_integer_value_aux (t s : IntTy) (x : Rat s) (hx : Normalized x) :
    let run := intOfRatSource (JInt t) t.name
      (isIntegerRatSource (fun n => JuliaLean.base.int.eq n (JInt.lit .i64 1)))
      (JuliaLean.base.int.convert t) x inexactErrorCore
    (x.den.val > 0 → x.den.val ∣ x.num.val →
      (t.min ≤ x.num.val.tdiv x.den.val ∧ x.num.val.tdiv x.den.val ≤ t.max) →
      ∃ out, run = .ok out ∧ out.val*x.den.val = x.num.val) ∧
    ((x.den.val = 0 ∨ ¬ x.den.val ∣ x.num.val ∨
      ¬ (t.min ≤ x.num.val.tdiv x.den.val ∧ x.num.val.tdiv x.den.val ≤ t.max)) → IsInexact run) := by
  intro run
  have h1 : (JInt.lit .i64 1).val = 1 := rfl
  have hisint : isIntegerRatSource (fun n => JuliaLean.base.int.eq n (JInt.lit .i64 1)) x =
      decide (x.den.val = 1) := by
    unfold isIntegerRatSource; dsimp only; rw [eq_eq x.den (JInt.lit .i64 1), h1]
  have hd1_iff : x.den.val = 1 ↔ (x.den.val > 0 ∧ x.den.val ∣ x.num.val) := by
    constructor
    · intro hd1; rw [hd1]; exact ⟨by decide, Int.one_dvd _⟩
    · rintro ⟨hd_pos, hdvd⟩
      have hdvd_nat : x.den.val.natAbs ∣ x.num.val.natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
      have hd_gcd : x.den.val.natAbs ∣ Nat.gcd x.num.val.natAbs x.den.val.natAbs :=
        Nat.dvd_gcd hdvd_nat (Nat.dvd_refl _)
      rw [hx.2] at hd_gcd
      have : x.den.val.natAbs = 1 := Nat.eq_one_of_dvd_one hd_gcd
      omega
  unfold run intOfRatSource JuliaLean.base.int.convert
  rw [hisint]
  refine ⟨fun hd_pos hdvd hfit => ?_, fun hbad => ?_⟩
  · have hd1 : x.den.val = 1 := hd1_iff.mpr ⟨hd_pos, hdvd⟩
    rw [hd1, Int.tdiv_one] at hfit
    simp [hd1, convert_of_fits hfit]
  · by_cases hd1 : x.den.val = 1
    · have ⟨hd_pos, hdvd⟩ := hd1_iff.mp hd1
      have hnot_fit : ¬ (t.min ≤ x.num.val ∧ x.num.val ≤ t.max) := by
        rcases hbad with hd0 | hndvd | hnf
        · omega
        · exact absurd hdvd hndvd
        · rwa [hd1, Int.tdiv_one] at hnf
      simp [hd1, convert_of_not_fits hnot_fit, IsInexact]
    · simp [hd1, IsInexact]

/-- 13. `native_integer_rationalize` (`rational-native-integer-rationalize`). -/
theorem native_integer_rationalize_aux (t s : IntTy) (x : JInt s) :
    let run := rationalizeIntegerTypedSource (JInt t) (IntegerParameters.ops (.bits t))
      (fun n => JuliaLean.base.int.lt n (JInt.lit .i64 0))
      (fun n => JuliaLean.base.int.lt n (JInt.typemin t))
      (fun n => JuliaLean.base.int.lt (JInt.typemax t) n)
      (JuliaLean.base.int.convert t) (fun _ => JInt.lit s 1) x ()
    (t.signed = false → x.val < 0 → IsOverflow run) ∧
    (t.signed = true → x.val < t.min → ∃ q, run = .ok q ∧ Normalized q ∧ q.num.val = -1 ∧ q.den.val = 0) ∧
    (t.max < x.val → ∃ q, run = .ok q ∧ Normalized q ∧ q.num.val = 1 ∧ q.den.val = 0) ∧
    ((t.min ≤ x.val ∧ x.val ≤ t.max) → ∃ q, run = .ok q ∧
      Normalized q ∧ q.num.val = x.val ∧ q.den.val = 1) := by
  intro run
  have h0_i64 : (JInt.lit .i64 0).val = 0 := rfl
  have hmin_val : (JInt.typemin t).val = t.min := by cases t <;> decide
  have hmax_val : (JInt.typemax t).val = t.max := by cases t <;> decide
  have h0_t : (JInt.lit t 0).val = 0 := by cases t <;> decide
  have h1_t : (JInt.lit t 1).val = 1 := by cases t <;> decide
  unfold run rationalizeIntegerTypedSource
  simp only [IntegerParameters.ops, jintOps, lt_eq x (JInt.lit .i64 0),
    lt_eq x (JInt.typemin t), lt_eq (JInt.typemax t) x, h0_i64, hmin_val, hmax_val]
  refine ⟨fun hu hx_lt => ?_, fun hs hx_lt_min => ?_, fun hx_gt_max => ?_, fun hfit => ?_⟩
  · simp only [hu, Bool.not_false, decide_eq_true hx_lt, Bool.true_and, ↓reduceIte]
    exact ⟨"cannot negate unsigned number", rfl⟩
  · have hm1_t : (JInt.lit t (-1)).val = -1 := by
      cases t <;> simp_all [IntTy.signed] <;> decide
    simp only [hs, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true hx_lt_min, Pure.pure, Except.pure, unsafeRationalSameSource_pair]
    refine ⟨_, rfl, ⟨by rw [h0_t]; decide, by rw [hm1_t, h0_t]; decide⟩, hm1_t, h0_t⟩
  · have hnot_lt0 : decide (x.val < 0) = false := by
      have := zero_le_max t; exact decide_eq_false (by omega)
    have hnot_lt_min : decide (x.val < t.min) = false := by
      have := min_le_zero t; have := zero_le_max t; exact decide_eq_false (by omega)
    simp only [hnot_lt0, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      hnot_lt_min, decide_eq_true hx_gt_max, Pure.pure, Except.pure, unsafeRationalSameSource_pair]
    refine ⟨_, rfl, ⟨by rw [h0_t]; decide, by rw [h1_t, h0_t]; decide⟩, h1_t, h0_t⟩
  · have hnot_u_neg : (!t.signed && decide (x.val < 0)) = false := by
      by_cases hu : t.signed = false
      · have hmin0 := min_eq_zero_of_unsigned hu
        simp [hu, show ¬ x.val < 0 by omega]
      · have hs : t.signed = true := Decidable.byContradiction fun h => hu (Bool.eq_false_iff.mpr h)
        simp [hs]
    have hnot_lt_min : decide (x.val < t.min) = false := decide_eq_false (by omega)
    have hnot_gt_max : decide (t.max < x.val) = false := decide_eq_false (by omega)
    simp only [hnot_u_neg, Bool.false_eq_true, ↓reduceIte, hnot_lt_min, hnot_gt_max]
    exact (typed_integer_construction_aux t s x).1 hfit

/-- 14. `extended_exact_division` (`rational-native-extended-division`). -/
theorem extended_exact_division_aux (t s : IntTy) (x : Rat t) (y : Rat s)
    (hx : Normalized x) (hy : Normalized y) :
    let p := IntegerParameters.bits (t.promote s)
    let run := divRatRatSource (PromotionParameters.prom (.bits t s)) (dg p p) x y
    let gn : Int := Nat.gcd x.num.val.natAbs y.num.val.natAbs
    let gd : Int := Nat.gcd x.den.val.natAbs y.den.val.natAbs
    let a := x.num.val.tdiv gn
    let b := y.num.val.tdiv gn
    let c := x.den.val.tdiv gd
    let e := y.den.val.tdiv gd
    let flip := c = 0 ∧ b < 0
    let n := (if flip then -a else a)*e
    let d := c*b
    let safe := (flip → p.fits (-a)) ∧ FitsPair p n d ∧ (d < 0 → FitsPair p (-n) (-d))
    (¬ Converts (.bits t) (.bits s) p x y → IsInexact run) ∧
    (Converts (.bits t) (.bits s) p x y →
      ((gn = 0 ∨ gd = 0) → run = .error .divideError) ∧
      (gn ≠ 0 → gd ≠ 0 →
        (safe → ExactResult p run n d) ∧ (¬ safe → IsOverflow run))) := by
  intro p run gn gd a b c e flip n d safe
  have hed := Layer3.exact_division_aux t s x y hx hy
  have hrun_eq : run = divRatRatSource (jintPromoteOps t s) (Layer3.dg (.bits (t.promote s)) (.bits (t.promote s))) x y := rfl
  have hxd_fit : p.fits x.den.val :=
    ⟨Int.le_trans (min_le_zero (t.promote s)) hx.1, Int.le_trans x.den.property.2 (max_le_promote_left t s)⟩
  have hyd_fit : p.fits y.den.val :=
    ⟨Int.le_trans (min_le_zero (t.promote s)) hy.1, Int.le_trans y.den.property.2 (max_le_promote_right t s)⟩
  refine ⟨fun hnot_cv => ?_, fun hcv => ?_⟩
  · apply hed.1
    intro ⟨h1, h2, h3, h4⟩
    exact hnot_cv ⟨⟨h1, h2⟩, hxd_fit, ⟨h3, h4⟩, hyd_fit⟩
  · have hcf : (t.promote s).min ≤ x.num.val ∧ x.num.val ≤ (t.promote s).max ∧
        (t.promote s).min ≤ y.num.val ∧ y.num.val ≤ (t.promote s).max :=
      ⟨hcv.1.1, hcv.1.2, hcv.2.2.1.1, hcv.2.2.1.2⟩
    refine ⟨hed.2.1 hcf, fun hgn hgd => ?_⟩
    have hmain := hed.2.2.1 hcf hgn hgd
    refine ⟨fun ⟨hs1, ⟨hs2, hs3⟩, hs4⟩ => hmain.1 ⟨hs1, hs2, hs3, hs4⟩,
      fun hnot_s => hmain.2 fun ⟨hs1, hs2, hs3, hs4⟩ => hnot_s ⟨hs1, ⟨hs2, hs3⟩, hs4⟩⟩

/-- 15. `native_rational_equality` (`rational-native-rational-equality`). -/
theorem native_rational_equality_aux (t s : IntTy) (x : Rat t) (y : Rat s)
    (hx : Normalized x) (hy : Normalized y) :
    eqRatSource JuliaLean.base.int.eq JuliaLean.base.int.eq x y =
      decide (compareExtended x.num.val x.den.val y.num.val y.den.val = 0) :=
  eqRat_normalized_iff x y hx hy

/-- 16. `native_rational_order` (`rational-native-rational-order`). -/
theorem native_rational_order_aux (t s : IntTy) {W : Type} (wide : Widening t s W)
    (x : Rat t) (y : Rat s) (hx : Normalized x) (hy : Normalized y) :
    let c := compareExtended x.num.val x.den.val y.num.val y.den.val
    ltRatSource JuliaLean.base.int.eq JuliaLean.base.int.lt wide.product wide.product wide.less x y = decide (c < 0) ∧
    leRatSource JuliaLean.base.int.eq JuliaLean.base.int.le wide.product wide.product wide.le x y = decide (c ≤ 0) := by
  apply lt_le_Rat_normalized_iff wide.product wide.product wide.val wide.val
  · intro a b; exact widening_product_val wide a b
  · intro a b; exact widening_product_val wide a b
  · intro u v; cases wide <;> exact lt_eq u v
  · intro u v; cases wide <;> exact le_eq u v
  · exact hx
  · exact hy

/-- 17. `native_integer_equality` (`rational-native-integer-equality`). -/
theorem native_integer_equality_aux (t s : IntTy) (x : Rat t) (n : JInt s) (hx : Normalized x) :
    eqRatIntSource (fun d => JuliaLean.base.int.eq d (JInt.lit .i64 1))
      JuliaLean.base.int.eq x n = decide (x.den.val > 0 ∧ x.num.val = n.val*x.den.val) := by
  unfold eqRatIntSource eqRatIntMethod bwand Bind.bind Id.instMonad; dsimp only
  have h1 : (JInt.lit .i64 1).val = 1 := rfl
  rw [eq_eq x.den (JInt.lit .i64 1), eq_eq x.num n, h1]
  by_cases hd1 : x.den.val = 1
  · by_cases hnx : x.num.val = n.val <;> simp [hd1, hnx]
  · have hnot : ¬ (x.den.val > 0 ∧ x.num.val = n.val * x.den.val) := by
      rintro ⟨hd_pos, hmul⟩
      apply hd1
      have hdvd_int : x.den.val ∣ x.num.val := ⟨n.val, by rw [hmul, Int.mul_comm]⟩
      have hdvd_nat : x.den.val.natAbs ∣ x.num.val.natAbs := Int.natAbs_dvd_natAbs.mpr hdvd_int
      have hd_gcd : x.den.val.natAbs ∣ Nat.gcd x.num.val.natAbs x.den.val.natAbs :=
        Nat.dvd_gcd hdvd_nat (Nat.dvd_refl _)
      rw [hx.2] at hd_gcd
      have : x.den.val.natAbs = 1 := Nat.eq_one_of_dvd_one hd_gcd
      omega
    simp [hd1, hnot]

/-- 18. `native_integer_order` (`rational-native-integer-order`). -/
theorem native_integer_order_aux (t s : IntTy) {W V : Type}
    (wide : Widening t s W) (reverse : Widening s t V)
    (x : Rat t) (n : JInt s) (hx : Normalized x) :
    let c := compareExtended x.num.val x.den.val n.val 1
    ltRatIntSource wide.product wide.lessLeft x n = decide (c < 0) ∧
    leRatIntSource wide.product wide.leLeft x n = decide (c ≤ 0) ∧
    ltIntRatSource reverse.product reverse.lessRight n x = decide (0 < c) ∧
    leIntRatSource reverse.product reverse.leRight n x = decide (0 ≤ c) := by
  intro c
  unfold ltRatIntSource ltRatIntMethod leRatIntSource leRatIntMethod ltIntRatSource ltIntRatMethod leIntRatSource leIntRatMethod Bind.bind Id.instMonad Monad.toBind
  dsimp only
  have hltL : ∀ (a : JInt t) (w : W),
      wide.lessLeft a w = decide (a.val < wide.val w) := by intro a w; cases wide <;> exact lt_eq a w
  have hleL : ∀ (a : JInt t) (w : W),
      wide.leLeft a w = decide (a.val ≤ wide.val w) := by intro a w; cases wide <;> exact le_eq a w
  have hltR : ∀ (v : V) (b : JInt t),
      reverse.lessRight v b = decide (reverse.val v < b.val) := by intro v b; cases reverse <;> exact lt_eq v b
  have hleR : ∀ (v : V) (b : JInt t),
      reverse.leRight v b = decide (reverse.val v ≤ b.val) := by intro v b; cases reverse <;> exact le_eq v b
  rw [hltL, hleL, hltR, hleR, widening_product_val, widening_product_val]
  dsimp only [c, compareExtended, intCmp, intSign]
  by_cases hdx : x.den.val = 0
  · have hxn := (normalized_extremes_full hx).2 hdx
    simp only [hdx, show (1 : Int) ≠ 0 by decide, ↓reduceIte, Int.zero_mul, Int.mul_zero]
    rcases hxn.2 with h1 | h1 <;> simp [h1]
  · simp only [hdx, show (1 : Int) ≠ 0 by decide, ↓reduceIte, Int.mul_one, Int.mul_comm x.den.val n.val]
    by_cases hlt : x.num.val < n.val * x.den.val
    · simp [hlt, show x.num.val ≤ n.val * x.den.val by omega,
        show ¬ n.val * x.den.val < x.num.val by omega,
        show ¬ n.val * x.den.val ≤ x.num.val by omega]
    · by_cases hgt : n.val * x.den.val < x.num.val
      · simp [hlt, hgt, show ¬ x.num.val ≤ n.val * x.den.val by omega,
          show n.val * x.den.val ≤ x.num.val by omega]
      · have heq : x.num.val = n.val * x.den.val := by omega
        simp [heq]

/-- 19. `complex_equality` (`rational-complex-equality-value`). -/
theorem complex_equality_aux (t : IntTy) (z : C (Rat t)) (x : Rat t)
    (hr : Normalized z.re) (hi : Normalized z.im) (hx : Normalized x) :
    let expected := z.im.num.val = 0 ∧
      compareExtended z.re.num.val z.re.den.val x.num.val x.den.val = 0
    eqComplexRatSource
      (JuliaLean.base.complex.isreal_Complex (isZeroRationalSource (jintOps t).iszero))
      cre (eqRatSource JuliaLean.base.int.eq JuliaLean.base.int.eq) z x = decide expected ∧
    eqRatComplexSource
      (JuliaLean.base.complex.isreal_Complex (isZeroRationalSource (jintOps t).iszero))
      cre (eqRatSource JuliaLean.base.int.eq JuliaLean.base.int.eq) x z = decide expected := by
  intro expected
  unfold eqComplexRatSource eqComplexRatMethod eqRatComplexSource eqRatComplexMethod bwand Bind.bind Id.instMonad
    JuliaLean.base.complex.isreal_Complex cre JuliaLean.base.complex.real_Complex
    JuliaLean.base.complex.imag_Complex isZeroRationalSource numeratorRationalSource jintOps
  dsimp only
  rw [eqRat_normalized_iff z.re x hr hx]
  have hbwand : (match (z.im.num.val == 0),
        decide (ComparisonAndRoundingLemmas.compareExtended z.re.num.val z.re.den.val x.num.val x.den.val = 0) with
      | true, true => true | _, _ => false) = decide expected := by
    unfold expected compareExtended ComparisonAndRoundingLemmas.compareExtended
    by_cases h1 : z.im.num.val = 0 <;>
      by_cases h2 : (if z.re.den.val = 0 then if x.den.val = 0 then intCmp (intSign z.re.num.val) (intSign x.num.val) else intSign z.re.num.val else if x.den.val = 0 then -intSign x.num.val else intCmp (z.re.num.val * x.den.val) (x.num.val * z.re.den.val)) = 0 <;>
      simp [h1, h2]
  exact ⟨hbwand, hbwand⟩



theorem quotientOutcome_of_divBitIntegerMode (t : IntTy) (a b : JInt t) (mode : Rounding) :
    QuotientOutcome (.bits t) (JuliaLean.base.div.divBitIntegerMode a b (sourceMode mode))
      a.val b.val mode := by
  have hmode : sourceMode mode = sourceRoundingMode mode := by cases mode <;> rfl
  have h := divBitIntegerMode_spec a b mode
  rw [hmode]
  exact ⟨h.1, h.2.1, h.2.2⟩

private theorem checkedMulBits_spec {t : IntTy} (a b : JInt t) :
    ((IntegerParameters.bits t).fits (a.val * b.val) →
      ∃ r, JuliaLean.base.checked.checkedMulBits a b = .ok r ∧ r.val = a.val * b.val) ∧
    (¬ (IntegerParameters.bits t).fits (a.val * b.val) →
      IsOverflow (JuliaLean.base.checked.checkedMulBits a b)) := by
  have h := JuliaLean.Proofs.base.checked.mulExact t a b
  unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at h
  by_cases hf : t.min ≤ a.val * b.val ∧ a.val * b.val ≤ t.max
  · simp only [if_pos hf] at h; exact ⟨fun _ => h, fun hn => absurd hf hn⟩
  · simp only [if_neg hf] at h
    refine ⟨fun hc => absurd hc hf, fun _ => ?_⟩
    cases hcall : JuliaLean.base.checked.checkedMulBits a b with
    | ok _ => rw [hcall] at h; contradiction
    | error err => rw [hcall] at h; cases err <;> first | contradiction | exact ⟨_, rfl⟩

private theorem checkedMulMixedBits_spec {t s : IntTy} (a : JInt t) (b : JInt s) :
    let pp := Layer4.IntegerParameters.bits (t.promote s)
    (¬ (pp.fits a.val ∧ pp.fits b.val) →
      IsInexact (JuliaLean.base.checked.checkedMulMixedBits a b)) ∧
    ((pp.fits a.val ∧ pp.fits b.val) →
      (pp.fits (a.val * b.val) →
        ∃ out, JuliaLean.base.checked.checkedMulMixedBits a b = .ok out ∧
          out.val = a.val * b.val) ∧
      (¬ pp.fits (a.val * b.val) →
        IsOverflow (JuliaLean.base.checked.checkedMulMixedBits a b))) := by
  intro pp
  let i4 : Layer4.IntegerParameters (JInt t) := .bits t
  let j4 : Layer4.IntegerParameters (JInt s) := .bits s
  let m4 : Layer4.PromotionParameters i4 j4 pp := .bits t s
  have hs := Layer4.prom_checkedMulXY_spec m4 a b
  have heq : m4.prom.checkedMulXY a b = JuliaLean.base.checked.checkedMulMixedBits a b := rfl
  constructor
  · intro hnot
    have hnot4 : ¬ Layer4.FitsPair pp a.val b.val := by
      change ¬ (pp.fits a.val ∧ pp.fits b.val)
      exact hnot
    rcases hs.1 hnot4 with ⟨msg, herr⟩
    exact ⟨msg, by simpa [heq] using herr⟩
  · intro hf
    have hf4 : Layer4.FitsPair pp a.val b.val := by
      change pp.fits a.val ∧ pp.fits b.val
      exact hf
    obtain ⟨hfit, hov⟩ := hs.2 hf4
    refine ⟨?_, ?_⟩
    · intro hfitProd
      obtain ⟨out, hout, houtVal⟩ := hfit hfitProd
      have houtVal' : out.val = a.val * b.val := by
        change out.val = a.val * b.val at houtVal
        exact houtVal
      exact ⟨out, by simpa [heq] using hout, houtVal'⟩
    · intro hnotProd
      rcases hov hnotProd with ⟨msg, herr⟩
      exact ⟨msg, by simpa [heq] using herr⟩

theorem mixed_rounded_rationals_aux : mixed_rounded_rationals := by
  intro t s x y mode hx hy p gn gd xn yn xd yd n d cn cd run
  have hdg_eq : dg (.bits t) (.bits s) = dgBits := rfl
  have hdg_n := dgBits_spec x.num y.num
  have hdg_d := dgBits_spec x.den y.den
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hzero
    unfold run divRationalRationalRoundedSource
    rw [hdg_eq]
    rcases hzero with hgn0 | hgd0
    · rw [hdg_n.1 hgn0]; rfl
    · by_cases hgn0 : gn = 0
      · rw [hdg_n.1 hgn0]; rfl
      · obtain ⟨xnJ, ynJ, hnum, _, _, _, _, _, _, _, _, _, _⟩ := hdg_n.2 hgn0
        rw [hnum, hdg_d.1 hgd0]
        rfl
  · intro hgn hgd hnotCn
    obtain ⟨xnJ, ynJ, hnum, hxnVal, hynVal, _, _, _, _, _, _, _, _⟩ := hdg_n.2 hgn
    obtain ⟨xdJ, ydJ, hden, hxdVal, hydVal, _, _, _, _, _, _, _, _⟩ := hdg_d.2 hgd
    unfold run divRationalRationalRoundedSource
    rw [hdg_eq, hnum, hden]
    dsimp only [Bind.bind, Except.bind]
    have hnotMul : ¬
        ((Layer4.IntegerParameters.bits (t.promote s)).fits xnJ.val ∧
          (Layer4.IntegerParameters.bits (t.promote s)).fits ydJ.val) := by
      intro hfit
      apply hnotCn
      change p.fits xn ∧ p.fits yd
      constructor
      · simpa [p, IntegerParameters.fits, Layer4.IntegerParameters.fits, hxnVal] using hfit.1
      · simpa [p, IntegerParameters.fits, Layer4.IntegerParameters.fits, hydVal] using hfit.2
    obtain ⟨msg, herr⟩ := (checkedMulMixedBits_spec xnJ ydJ).1 hnotMul
    rw [herr]
    exact ⟨msg, rfl⟩
  · intro hgn hgd hcn hnotN
    obtain ⟨xnJ, ynJ, hnum, hxnVal, hynVal, _, _, _, _, _, _, _, _⟩ := hdg_n.2 hgn
    obtain ⟨xdJ, ydJ, hden, hxdVal, hydVal, _, _, _, _, _, _, _, _⟩ := hdg_d.2 hgd
    unfold run divRationalRationalRoundedSource
    rw [hdg_eq, hnum, hden]
    dsimp only [Bind.bind, Except.bind]
    have hfitMul1 :
        (Layer4.IntegerParameters.bits (t.promote s)).fits xnJ.val ∧
        (Layer4.IntegerParameters.bits (t.promote s)).fits ydJ.val := by
      simpa [p, cn, IntegerParameters.fits, Layer4.IntegerParameters.fits, hxnVal, hydVal] using hcn
    have hnotProd : ¬ (Layer4.IntegerParameters.bits (t.promote s)).fits (xnJ.val * ydJ.val) := by
      intro hfit
      apply hnotN
      simpa [p, n, IntegerParameters.fits, Layer4.IntegerParameters.fits, hxnVal, hydVal] using hfit
    obtain ⟨_, hoverflow⟩ := (checkedMulMixedBits_spec xnJ ydJ).2 hfitMul1
    rcases hoverflow hnotProd with ⟨msg, herr⟩
    rw [herr]
    exact ⟨msg, rfl⟩
  · intro hgn hgd hcn hpn hnotCd
    obtain ⟨xnJ, ynJ, hnum, hxnVal, hynVal, _, _, _, _, _, _, _, _⟩ := hdg_n.2 hgn
    obtain ⟨xdJ, ydJ, hden, hxdVal, hydVal, _, _, _, _, _, _, _, _⟩ := hdg_d.2 hgd
    unfold run divRationalRationalRoundedSource
    rw [hdg_eq, hnum, hden]
    dsimp only [Bind.bind, Except.bind]
    have hfitMul1 :
        (Layer4.IntegerParameters.bits (t.promote s)).fits xnJ.val ∧
        (Layer4.IntegerParameters.bits (t.promote s)).fits ydJ.val := by
      simpa [p, cn, IntegerParameters.fits, Layer4.IntegerParameters.fits, hxnVal, hydVal] using hcn
    have hfitN : (Layer4.IntegerParameters.bits (t.promote s)).fits (xnJ.val * ydJ.val) := by
      simpa [p, n, IntegerParameters.fits, Layer4.IntegerParameters.fits, hxnVal, hydVal] using hpn
    obtain ⟨_, ha_ok, _⟩ := ((checkedMulMixedBits_spec xnJ ydJ).2 hfitMul1).1 hfitN
    rw [ha_ok]
    dsimp only [Bind.bind, Except.bind]
    have hnotMul2 :
        ¬ ((Layer4.IntegerParameters.bits (t.promote s)).fits xdJ.val ∧
          (Layer4.IntegerParameters.bits (t.promote s)).fits ynJ.val) := by
      intro hfit
      apply hnotCd
      change p.fits xd ∧ p.fits yn
      constructor
      · simpa [p, IntegerParameters.fits, Layer4.IntegerParameters.fits, hxdVal] using hfit.1
      · simpa [p, IntegerParameters.fits, Layer4.IntegerParameters.fits, hynVal] using hfit.2
    obtain ⟨msg, herr⟩ := (checkedMulMixedBits_spec xdJ ynJ).1 hnotMul2
    rw [herr]
    exact ⟨msg, rfl⟩
  · intro hgn hgd hcn hpn hcd hnotD
    obtain ⟨xnJ, ynJ, hnum, hxnVal, hynVal, _, _, _, _, _, _, _, _⟩ := hdg_n.2 hgn
    obtain ⟨xdJ, ydJ, hden, hxdVal, hydVal, _, _, _, _, _, _, _, _⟩ := hdg_d.2 hgd
    unfold run divRationalRationalRoundedSource
    rw [hdg_eq, hnum, hden]
    dsimp only [Bind.bind, Except.bind]
    have hfitMul1 :
        (Layer4.IntegerParameters.bits (t.promote s)).fits xnJ.val ∧
        (Layer4.IntegerParameters.bits (t.promote s)).fits ydJ.val := by
      simpa [p, cn, IntegerParameters.fits, Layer4.IntegerParameters.fits, hxnVal, hydVal] using hcn
    have hfitMul2 :
        (Layer4.IntegerParameters.bits (t.promote s)).fits xdJ.val ∧
        (Layer4.IntegerParameters.bits (t.promote s)).fits ynJ.val := by
      simpa [p, cd, IntegerParameters.fits, Layer4.IntegerParameters.fits, hxdVal, hynVal] using hcd
    have hfitN : (Layer4.IntegerParameters.bits (t.promote s)).fits (xnJ.val * ydJ.val) := by
      simpa [p, n, IntegerParameters.fits, Layer4.IntegerParameters.fits, hxnVal, hydVal] using hpn
    have hnotProd : ¬ (Layer4.IntegerParameters.bits (t.promote s)).fits (xdJ.val * ynJ.val) := by
      intro hfit
      apply hnotD
      simpa [p, d, IntegerParameters.fits, Layer4.IntegerParameters.fits, hxdVal, hynVal] using hfit
    obtain ⟨_, ha_ok, _⟩ := ((checkedMulMixedBits_spec xnJ ydJ).2 hfitMul1).1 hfitN
    rw [ha_ok]
    dsimp only [Bind.bind, Except.bind]
    obtain ⟨_, hoverflow⟩ := (checkedMulMixedBits_spec xdJ ynJ).2 hfitMul2
    rcases hoverflow hnotProd with ⟨msg, herr⟩
    rw [herr]
    exact ⟨msg, rfl⟩
  · intro hgn hgd hcn hcd hpair
    obtain ⟨xnJ, ynJ, hnum, hxnVal, hynVal, _, _, _, _, _, _, _, _⟩ := hdg_n.2 hgn
    obtain ⟨xdJ, ydJ, hden, hxdVal, hydVal, _, _, _, _, _, _, _, _⟩ := hdg_d.2 hgd
    unfold run divRationalRationalRoundedSource
    rw [hdg_eq, hnum, hden]
    dsimp only [Bind.bind, Except.bind]
    rcases hpair with ⟨hpn, hpd⟩
    have hfitMul1 :
        (Layer4.IntegerParameters.bits (t.promote s)).fits xnJ.val ∧
        (Layer4.IntegerParameters.bits (t.promote s)).fits ydJ.val := by
      simpa [p, cn, IntegerParameters.fits, Layer4.IntegerParameters.fits, hxnVal, hydVal] using hcn
    have hfitMul2 :
        (Layer4.IntegerParameters.bits (t.promote s)).fits xdJ.val ∧
        (Layer4.IntegerParameters.bits (t.promote s)).fits ynJ.val := by
      simpa [p, cd, IntegerParameters.fits, Layer4.IntegerParameters.fits, hxdVal, hynVal] using hcd
    have hfitN : (Layer4.IntegerParameters.bits (t.promote s)).fits (xnJ.val * ydJ.val) := by
      simpa [p, n, IntegerParameters.fits, Layer4.IntegerParameters.fits, hxnVal, hydVal] using hpn
    have hfitD : (Layer4.IntegerParameters.bits (t.promote s)).fits (xdJ.val * ynJ.val) := by
      simpa [p, d, IntegerParameters.fits, Layer4.IntegerParameters.fits, hxdVal, hynVal] using hpd
    obtain ⟨a, ha_ok, haVal⟩ := ((checkedMulMixedBits_spec xnJ ydJ).2 hfitMul1).1 hfitN
    obtain ⟨b, hb_ok, hbVal⟩ := ((checkedMulMixedBits_spec xdJ ynJ).2 hfitMul2).1 hfitD
    rw [ha_ok, hb_ok]
    dsimp only [Bind.bind, Except.bind]
    have hq := quotientOutcome_of_divBitIntegerMode (t.promote s) a b mode
    have haVal' : a.val = n := by simpa [n, hxnVal, hydVal] using haVal
    have hbVal' : b.val = d := by simpa [d, hxdVal, hynVal] using hbVal
    rw [haVal', hbVal'] at hq
    exact hq


private theorem promote_same_sign_signed {t s : IntTy}
    (hs : t.signed = s.signed) : (t.promote s).signed = t.signed := by
  cases ht : t.signed with
  | false =>
    have hs' : s.signed = false := by rw [← hs, ht]
    have hp := JuliaLean.Proofs.base.rational.CoreLemmas.promote_unsigned ht hs'
    exact hp
  | true =>
    have hs' : s.signed = true := by rw [← hs, ht]
    have hp := JuliaLean.Proofs.base.int.promote_signed ht hs'
    exact hp

private theorem sameSignMode_quotientOutcome {t s : IntTy}
    (hs : t.signed = s.signed) (a : JInt t) (b : JInt s) (mode : Rounding) :
    QuotientOutcome (.bits (t.promote s)) (sameSignMode a b mode) a.val b.val mode := by
  have hdiv := quotientOutcome_of_divBitIntegerMode (t.promote s)
    (JuliaLean.base.int.promoteSameSign a b).1
    (JuliaLean.base.int.promoteSameSign a b).2 mode
  have ha : (JuliaLean.base.int.promoteSameSign a b).1.val = a.val := by
    change (JuliaLean.base.int.widenTo (t.promote s) a).val = a.val
    rw [JuliaLean.Proofs.base.int.widenTo_val,
      JuliaLean.Proofs.base.int.widen_promote_left hs]
  have hb : (JuliaLean.base.int.promoteSameSign a b).2.val = b.val := by
    change (JuliaLean.base.int.widenTo (t.promote s) b).val = b.val
    rw [JuliaLean.Proofs.base.int.widenTo_val,
      JuliaLean.Proofs.base.int.widen_promote_right hs]
  simpa [sameSignMode, ha, hb] using hdiv

theorem mixed_rounded_scalars_aux : mixed_rounded_scalars := by
  intro t s signedness x k mode hx p qr ql g n y d a ri ir
  have hsTP : t.signed = (t.promote s).signed :=
    (promote_same_sign_signed signedness).symm
  have hsST : (s.promote t).signed = t.signed :=
    (promote_same_sign_signed signedness.symm).trans signedness.symm
  have hdg_ri : dg (.bits t) (.bits s) = dgBits := rfl
  have hdg_ir : dg (.bits s) (.bits t) = dgBits := rfl
  have hg_ri := dgBits_spec x.num k
  have hg_ir := dgBits_spec k x.num

  have hgsym : (Nat.gcd k.val.natAbs x.num.val.natAbs : Int) = g := by
    dsimp [g]
    rw [Nat.gcd_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro hg0
    unfold ri ir divRationalIntegerRoundedSource divIntegerRationalRoundedSource
    rw [hdg_ri, hdg_ir, hg_ri.1 hg0, hg_ir.1 (hgsym.trans hg0)]
    exact ⟨rfl, rfl⟩
  · intro hg hfits
    obtain ⟨xnJ, yJ, hrun, hnVal, hyVal, _, _, _, _, _, _, _, _⟩ := hg_ri.2 hg
    unfold ri divRationalIntegerRoundedSource
    rw [hdg_ri, hrun]
    dsimp only [Bind.bind, Except.bind]
    have hfitMul :
        (Layer4.IntegerParameters.bits (t.promote s)).fits x.den.val ∧
        (Layer4.IntegerParameters.bits (t.promote s)).fits yJ.val := by
      simpa [p, y, IntegerParameters.fits, Layer4.IntegerParameters.fits, hyVal] using hfits
    refine ⟨?_, ?_⟩
    · intro hfitD
      have hfitProd : (Layer4.IntegerParameters.bits (t.promote s)).fits
          (x.den.val * yJ.val) := by
        simpa [p, d, y, IntegerParameters.fits, Layer4.IntegerParameters.fits, hyVal] using hfitD
      obtain ⟨dJ, hd_ok, hdVal⟩ :=
        ((checkedMulMixedBits_spec x.den yJ).2 hfitMul).1 hfitProd
      rw [hd_ok]
      dsimp only [Bind.bind, Except.bind]
      have hq := sameSignMode_quotientOutcome hsTP xnJ dJ mode
      have hnVal' : xnJ.val = n := by simpa [n] using hnVal
      have hdVal' : dJ.val = d := by simpa [d, y, hyVal] using hdVal
      rw [hnVal', hdVal'] at hq
      exact hq
    · intro hnotD
      have hnotProd : ¬ (Layer4.IntegerParameters.bits (t.promote s)).fits
          (x.den.val * yJ.val) := by
        intro hfit
        apply hnotD
        simpa [p, d, y, IntegerParameters.fits, Layer4.IntegerParameters.fits, hyVal] using hfit
      obtain ⟨_, hoverflow⟩ := (checkedMulMixedBits_spec x.den yJ).2 hfitMul
      rcases hoverflow hnotProd with ⟨msg, herr⟩
      rw [herr]
      exact ⟨msg, rfl⟩
  · intro hg hfits
    have hgInvNZ : (Nat.gcd k.val.natAbs x.num.val.natAbs : Int) ≠ 0 := by
      intro hg0'
      apply hg
      calc
        g = (Nat.gcd k.val.natAbs x.num.val.natAbs : Int) := hgsym.symm
        _ = 0 := hg0'
    obtain ⟨yJ, xnJ, hrun, hyVal, hnVal, _, _, _, _, _, _, _, _⟩ := hg_ir.2 hgInvNZ
    have hyValG : yJ.val = y := by
      rw [hyVal, hgsym]
    have hnValG : xnJ.val = n := by
      rw [hnVal, hgsym]
    unfold ir divIntegerRationalRoundedSource
    rw [hdg_ir, hrun]
    dsimp only [Bind.bind, Except.bind]
    have hfitMul :
        (Layer4.IntegerParameters.bits (s.promote t)).fits yJ.val ∧
        (Layer4.IntegerParameters.bits (s.promote t)).fits x.den.val := by
      simpa [y, IntegerParameters.fits, Layer4.IntegerParameters.fits, hyValG] using hfits
    refine ⟨?_, ?_⟩
    · intro hfitA
      have hfitProd : (Layer4.IntegerParameters.bits (s.promote t)).fits
          (yJ.val * x.den.val) := by
        simpa [a, y, IntegerParameters.fits, Layer4.IntegerParameters.fits, hyValG] using hfitA
      obtain ⟨aJ, ha_ok, haVal⟩ :=
        ((checkedMulMixedBits_spec yJ x.den).2 hfitMul).1 hfitProd
      rw [ha_ok]
      dsimp only [Bind.bind, Except.bind]
      have hq := sameSignMode_quotientOutcome hsST aJ xnJ mode
      have haVal' : aJ.val = a := by simpa [a, y, hyValG] using haVal
      have hnVal' : xnJ.val = n := hnValG
      rw [haVal', hnVal'] at hq
      exact hq
    · intro hnotA
      have hnotProd : ¬ (Layer4.IntegerParameters.bits (s.promote t)).fits
          (yJ.val * x.den.val) := by
        intro hfit
        apply hnotA
        simpa [a, y, IntegerParameters.fits, Layer4.IntegerParameters.fits, hyValG] using hfit
      obtain ⟨_, hoverflow⟩ := (checkedMulMixedBits_spec yJ x.den).2 hfitMul
      rcases hoverflow hnotProd with ⟨msg, herr⟩
      rw [herr]
      exact ⟨msg, rfl⟩
theorem rounded_quotients_aux {T : Type} (i : IntegerParameters T)
    (x y : Rational T) (k : T) (mode : Rounding)
    (_hx : Canonical i x) (_hy : Canonical i y) :
    let gn : Int := Nat.gcd (rn i x).natAbs (rn i y).natAbs
    let gd : Int := Nat.gcd (rd i x).natAbs (rd i y).natAbs
    let n := (rn i x).tdiv gn * (rd i y).tdiv gd
    let d := (rd i x).tdiv gd * (rn i y).tdiv gn
    let gk : Int := Nat.gcd (rn i x).natAbs (val i k).natAbs
    let nk := (rn i x).tdiv gk
    let dk := rd i x*(val i k).tdiv gk
    let gr : Int := Nat.gcd (val i k).natAbs (rn i x).natAbs
    let nr := (val i k).tdiv gr*rd i x
    let dr := (rn i x).tdiv gr
    let rr := divRationalRationalRoundedSource (dg i i) (dg i i)
      i.ops.checkedMul i.ops.checkedMul i.ops.divRound x y mode
    let ri := divRationalIntegerRoundedSource (dg i i) i.ops.checkedMul i.ops.divRound x k mode
    let ir := divIntegerRationalRoundedSource (dg i i) i.ops.checkedMul i.ops.divRound k x mode
    ((gn = 0 ∨ gd = 0) → rr = .error .divideError) ∧
    (gn ≠ 0 → gd ≠ 0 → ¬ FitsPair i n d → IsOverflow rr) ∧
    (gn ≠ 0 → gd ≠ 0 → FitsPair i n d → QuotientOutcome i rr n d mode) ∧
    (gk = 0 → ri = .error .divideError) ∧
    (gk ≠ 0 → ¬ i.fits dk → IsOverflow ri) ∧
    (gk ≠ 0 → i.fits dk → QuotientOutcome i ri nk dk mode) ∧
    (gr = 0 → ir = .error .divideError) ∧
    (gr ≠ 0 → ¬ i.fits nr → IsOverflow ir) ∧
    (gr ≠ 0 → i.fits nr → QuotientOutcome i ir nr dr mode) := by
  intro gn gd n d gk nk dk gr nr dr rr ri ir
  cases i with | bits t =>
  have hdg_eq : dg (.bits t) (.bits t) = dgBits := rfl
  have hdg_n := dgBits_spec x.num y.num
  have hdg_d := dgBits_spec x.den y.den
  have hdg_k := dgBits_spec x.num k
  have hdg_r := dgBits_spec k x.num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    unfold rr divRationalRationalRoundedSource; rw [hdg_eq]
    rcases h0 with hgn0 | hgd0
    · rw [hdg_n.1 hgn0]; rfl
    · by_cases hgn0 : gn = 0
      · rw [hdg_n.1 hgn0]; rfl
      · obtain ⟨xn, yn, h1, _, _, _, _, _, _, _, _, _, _⟩ := hdg_n.2 hgn0
        rw [h1, hdg_d.1 hgd0]; rfl
  · intro hgn hgd hnot_fp
    obtain ⟨xn, yn, h1, hxn_v, hyn_v, _, _, _, _, _, _, _, _⟩ := hdg_n.2 hgn
    obtain ⟨xd, yd, h2, hxd_v, hyd_v, _, _, _, _, _, _, _, _⟩ := hdg_d.2 hgd
    unfold rr divRationalRationalRoundedSource IntegerParameters.ops jintOps JuliaLean.base.rational.checkedMul; rw [hdg_eq]
    rw [h1, h2]; dsimp only [Bind.bind, Except.bind]
    by_cases hfn : (IntegerParameters.bits t).fits n
    · have hnot_fd : ¬ (IntegerParameters.bits t).fits d := fun hfd => hnot_fp ⟨hfn, hfd⟩
      obtain ⟨a, ha_ok, _⟩ := (checkedMulBits_spec xn yd).1 (by rw [hxn_v, hyd_v]; exact hfn)
      rw [ha_ok]; dsimp only
      obtain ⟨msg, herr⟩ := (checkedMulBits_spec xd yn).2 (by rw [hxd_v, hyn_v]; exact hnot_fd)
      rw [herr]; exact ⟨msg, rfl⟩
    · obtain ⟨msg, herr⟩ := (checkedMulBits_spec xn yd).2 (by rw [hxn_v, hyd_v]; exact hfn)
      rw [herr]; exact ⟨msg, rfl⟩
  · intro hgn hgd ⟨hfn, hfd⟩
    obtain ⟨xn, yn, h1, hxn_v, hyn_v, _, _, _, _, _, _, _, _⟩ := hdg_n.2 hgn
    obtain ⟨xd, yd, h2, hxd_v, hyd_v, _, _, _, _, _, _, _, _⟩ := hdg_d.2 hgd
    unfold rr divRationalRationalRoundedSource IntegerParameters.ops jintOps JuliaLean.base.rational.checkedMul; rw [hdg_eq]
    rw [h1, h2]; dsimp only [Bind.bind, Except.bind]
    obtain ⟨a, ha_ok, ha_v⟩ := (checkedMulBits_spec xn yd).1 (by rw [hxn_v, hyd_v]; exact hfn)
    obtain ⟨b, hb_ok, hb_v⟩ := (checkedMulBits_spec xd yn).1 (by rw [hxd_v, hyn_v]; exact hfd)
    rw [ha_ok, hb_ok]; dsimp only
    have hq := quotientOutcome_of_divBitIntegerMode t a b mode
    rw [ha_v, hb_v, hxn_v, hyd_v, hxd_v, hyn_v] at hq
    exact hq
  · intro hgk0
    unfold ri divRationalIntegerRoundedSource; rw [hdg_eq]
    rw [hdg_k.1 hgk0]; rfl
  · intro hgk hnot_fd
    obtain ⟨xn, yn, h1, _, hyn_v, _, _, _, _, _, _, _, _⟩ := hdg_k.2 hgk
    unfold ri divRationalIntegerRoundedSource IntegerParameters.ops jintOps JuliaLean.base.rational.checkedMul; rw [hdg_eq]
    rw [h1]; dsimp only [Bind.bind, Except.bind]
    obtain ⟨msg, herr⟩ := (checkedMulBits_spec x.den yn).2 (by rw [hyn_v]; exact hnot_fd)
    rw [herr]; exact ⟨msg, rfl⟩
  · intro hgk hfd
    obtain ⟨xn, yn, h1, hxn_v, hyn_v, _, _, _, _, _, _, _, _⟩ := hdg_k.2 hgk
    unfold ri divRationalIntegerRoundedSource IntegerParameters.ops jintOps JuliaLean.base.rational.checkedMul; rw [hdg_eq]
    rw [h1]; dsimp only [Bind.bind, Except.bind]
    obtain ⟨dJ, hdJ_ok, hdJ_v⟩ := (checkedMulBits_spec x.den yn).1 (by rw [hyn_v]; exact hfd)
    rw [hdJ_ok]; dsimp only
    have hq := quotientOutcome_of_divBitIntegerMode t xn dJ mode
    rw [hxn_v, hdJ_v, hyn_v] at hq
    exact hq
  · intro hgr0
    unfold ir divIntegerRationalRoundedSource; rw [hdg_eq]
    rw [hdg_r.1 hgr0]; rfl
  · intro hgr hnot_fn
    obtain ⟨xn, yn, h1, hxn_v, _, _, _, _, _, _, _, _, _⟩ := hdg_r.2 hgr
    unfold ir divIntegerRationalRoundedSource IntegerParameters.ops jintOps JuliaLean.base.rational.checkedMul; rw [hdg_eq]
    rw [h1]; dsimp only [Bind.bind, Except.bind]
    obtain ⟨msg, herr⟩ := (checkedMulBits_spec xn x.den).2 (by rw [hxn_v]; exact hnot_fn)
    rw [herr]; exact ⟨msg, rfl⟩
  · intro hgr hfn
    obtain ⟨xn, yn, h1, hxn_v, hyn_v, _, _, _, _, _, _, _, _⟩ := hdg_r.2 hgr
    unfold ir divIntegerRationalRoundedSource IntegerParameters.ops jintOps JuliaLean.base.rational.checkedMul; rw [hdg_eq]
    rw [h1]; dsimp only [Bind.bind, Except.bind]
    obtain ⟨nJ, hnJ_ok, hnJ_v⟩ := (checkedMulBits_spec xn x.den).1 (by rw [hxn_v]; exact hfn)
    rw [hnJ_ok]; dsimp only
    have hq := quotientOutcome_of_divBitIntegerMode t nJ yn mode
    rw [hnJ_v, hxn_v, hyn_v] at hq
    exact hq

theorem typed_integer_rounding_aux (t s : IntTy) (x : Rat s) (_hx : Normalized x) (mode : Rounding) :
    ∀ copySign convertInf,
    let run := integerRound t s copySign convertInf x mode
    let answer := rounded x.num.val x.den.val mode
    (x.den.val = 0 → run = .error .divideError) ∧
    (x.den.val > 0 → (s.min ≤ answer ∧ answer ≤ s.max) →
      ((t.min ≤ answer ∧ answer ≤ t.max) → ∃ out, run = .ok out ∧ out.val = answer) ∧
      (¬ (t.min ≤ answer ∧ answer ≤ t.max) → IsInexact run)) ∧
    (x.den.val > 0 → ¬ (s.min ≤ answer ∧ answer ≤ s.max) → run = .error .divideError) := by
  intro copySign convertInf run answer
  have hdiv := divBitIntegerMode_spec x.num x.den mode
  have hmode : sourceMode mode = sourceRoundingMode mode := by cases mode <;> rfl
  have hrun_eq : run = (do
      let q ← JuliaLean.base.div.divBitIntegerMode x.num x.den (sourceRoundingMode mode)
      JuliaLean.base.int.convert t q) := by
    unfold run integerRound roundRatTypedSource
    simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      numeratorRationalSource, denominatorRationalSource, hmode]
  refine ⟨fun hd0 => ?_, fun hd_pos hs_fit => ⟨fun ht_fit => ?_, fun hnot_t => ?_⟩,
    fun hd_pos hnot_s => ?_⟩
  · rw [hrun_eq, hdiv.1 hd0]; rfl
  · obtain ⟨q, hq_ok, hq_v⟩ := hdiv.2.1 (by omega) hs_fit
    change q.val = answer at hq_v
    rw [hrun_eq, hq_ok]; dsimp only [Bind.bind, Except.bind]
    unfold JuliaLean.base.int.convert
    rw [convert_of_fits (by rw [hq_v]; exact ht_fit)]
    exact ⟨_, rfl, hq_v⟩
  · obtain ⟨q, hq_ok, hq_v⟩ := hdiv.2.1 (by omega) hs_fit
    change q.val = answer at hq_v
    rw [hrun_eq, hq_ok]; dsimp only [Bind.bind, Except.bind]
    unfold JuliaLean.base.int.convert
    rw [convert_of_not_fits (by rw [hq_v]; exact hnot_t)]
    exact ⟨_, rfl⟩
  · rw [hrun_eq, hdiv.2.2 (by omega) hnot_s]; rfl

theorem conversion_and_unary_proven : conversion_and_unary := @conversion_and_unary_aux
theorem bool_rounding_proven : bool_rounding := @bool_rounding_aux
theorem typed_integer_construction_proven : typed_integer_construction := @typed_integer_construction_aux
theorem native_divgcd_value_proven : native_divgcd_value := @native_divgcd_value_aux
theorem native_bool_value_proven : native_bool_value := @native_bool_value_aux
theorem native_integer_value_proven : native_integer_value := @native_integer_value_aux
theorem native_integer_rationalize_proven : native_integer_rationalize := @native_integer_rationalize_aux
theorem extended_exact_division_proven : extended_exact_division := @extended_exact_division_aux
theorem native_rational_equality_proven : native_rational_equality := @native_rational_equality_aux
theorem native_rational_order_proven : native_rational_order := @native_rational_order_aux
theorem native_integer_equality_proven : native_integer_equality := @native_integer_equality_aux
theorem native_integer_order_proven : native_integer_order := @native_integer_order_aux
theorem complex_equality_proven : complex_equality := @complex_equality_aux
theorem rounded_quotients_proven : rounded_quotients := @rounded_quotients_aux
theorem typed_integer_rounding_proven : typed_integer_rounding := @typed_integer_rounding_aux
theorem mixed_rounded_rationals_proven : mixed_rounded_rationals := @mixed_rounded_rationals_aux
theorem mixed_rounded_scalars_proven : mixed_rounded_scalars := @mixed_rounded_scalars_aux

end Layer5
end JuliaLean.Proofs.base.rational
