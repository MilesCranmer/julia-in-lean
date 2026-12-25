import JuliaLean.Proofs.RemainingGaps.Arithmetic.RatOrder
import JuliaLean.Proofs.RemainingGaps.Arithmetic.Binary64
import JuliaLean.Proofs.RemainingGaps.Arithmetic.UnitValue
import JuliaLean.Proofs.RemainingGaps.Arithmetic.Zeros64

namespace JuliaLean.Proofs.RemainingGaps.FloatOperations

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov
open RationalRounding RationalOrder FloatOrdering FloatPacking Binary64Rounding

set_option maxRecDepth 8192

/-- The nonnegative closed interval from zero to one, excluding NaNs. -/
def BelowOne {T : FTy} (x : FV T) : Prop :=
  x.isnan = false ∧ x.signbit = false ∧ Fl.le x (Promotion.one T) = true

/-- The nonnegative interval from one through positive infinity, excluding NaNs. -/
def AboveOne {T : FTy} (x : FV T) : Prop :=
  x.isnan = false ∧ x.signbit = false ∧ Fl.le (Promotion.one T) x = true

theorem one_below (T : FTy) : BelowOne (Promotion.one T) := by
  unfold BelowOne
  cases T <;> decide

theorem one_above (T : FTy) : AboveOne (Promotion.one T) := by
  unfold AboveOne
  cases T <;> decide

theorem zero_below (T : FTy) : BelowOne (Fl.zero false : FV T) := by
  unfold BelowOne
  cases T <;> decide

theorem inf_above (T : FTy) : AboveOne (Fl.inf false : FV T) := by
  unfold AboveOne
  cases T <;> decide

theorem below_finite (T : FTy) (x : FV T) (hx : BelowOne x) :
    x.isfinite = true := by
  have ho := one_below T
  have hb := (nonnegative_le_iff x (Promotion.one T) hx.1 ho.1 hx.2.1 ho.2.1).mp hx.2.2
  rw [one_encoding, magnitude_bits T _ (one_magnitude_bound T)] at hb
  have hp : 0 < 2 ^ T.fmt.sb := Nat.pow_pos (by decide)
  have he : x.expField ≤ T.fmt.bias := by
    apply Nat.le_trans (Nat.mod_le _ _)
    simpa [Nat.mul_div_cancel _ hp] using
      (Nat.div_le_div_right (c := 2 ^ T.fmt.sb) hb)
  have hbias : T.fmt.bias < T.fmt.emax := by cases T <;> decide
  have hne : x.expField ≠ T.fmt.emax := by omega
  simp [Fl.isfinite, hne]

theorem above_nonzero (T : FTy) (x : FV T) (hx : AboveOne x) :
    x.iszero = false := by
  have ho := one_below T
  have hb := (nonnegative_le_iff (Promotion.one T) x ho.1 hx.1 ho.2.1 hx.2.1).mp hx.2.2
  rw [one_encoding, magnitude_bits T _ (one_magnitude_bound T)] at hb
  have hpos : 0 < T.fmt.bias * 2 ^ T.fmt.sb := by cases T <;> decide
  rw [nonnegative_zero x hx.2.1]
  simp [show x.toBits ≠ 0 by omega]

/-- Conversions preserve the lower unit interval, including underflow to zero. -/
theorem conv_below (S T : FTy) (x : FV S) (hx : BelowOne x) :
    BelowOne (FP.conv x : FV T) := by
  have hc := convert_class S T x hx.1
  refine ⟨hc.1, hc.2.trans hx.2.1, ?_⟩
  by_cases heq : T = S
  · subst T
    simpa only [FP.conv, Fl.convert, BEq.rfl, ite_true, NaNEncoding.ofBits_toBits] using hx.2.2
  · have hfmt : T.fmt ≠ S.fmt := by
      cases S <;> cases T <;> simp_all [FTy.fmt, half, single, double]
    have hf := below_finite S x hx
    have hi : x.isinf = false := by
      have he : x.expField ≠ S.fmt.emax := by simpa [Fl.isfinite] using hf
      simp [Fl.isinf, he]
    have hn := (finite_numerator_sign x hf).1 hx.2.1
    have hnd := (UnitValue.le_one_iff S x hf hx.2.1).mp hx.2.2
    simp only [FP.conv, Fl.convert, beq_iff_eq, hfmt, ite_false, hx.1,
      Bool.false_eq_true, hi, hx.2.1]
    exact roundRat_at_most_one T x.toRat.1 x.toRat.2
      (finite_denominator_positive x hf) hn hnd

/-- Conversions preserve the upper unit interval, including positive infinity. -/
theorem conv_above (S T : FTy) (x : FV S) (hx : AboveOne x) :
    AboveOne (FP.conv x : FV T) := by
  have hc := convert_class S T x hx.1
  refine ⟨hc.1, hc.2.trans hx.2.1, ?_⟩
  by_cases heq : T = S
  · subst T
    simpa only [FP.conv, Fl.convert, BEq.rfl, ite_true, NaNEncoding.ofBits_toBits] using hx.2.2
  · have hfmt : T.fmt ≠ S.fmt := by
      cases S <;> cases T <;> simp_all [FTy.fmt, half, single, double]
    simp only [FP.conv, Fl.convert, beq_iff_eq, hfmt, ite_false, hx.1,
      Bool.false_eq_true, hx.2.1]
    cases hi : x.isinf with
    | true =>
        simp only [ite_true]
        exact (inf_above T).2.2
    | false =>
        simp only [Bool.false_eq_true, ite_false]
        have hf := finite_of_not_nan_not_inf x hx.1 hi
        have hnd := (UnitValue.one_le_iff S x hf hx.2.1).mp hx.2.2
        exact roundRat_at_least_one T x.toRat.1 x.toRat.2 false
          (finite_denominator_positive x hf) hnd

/-- Away from the one-binade discrepancy between their early underflow tests,
the two supplied binary64 rational-rounding representations agree directly. -/
theorem ofF64_roundRat_above_underflow (n : Int) (d : Nat) (s : Bool)
    (hd : 0 < d) (hn : n ≠ 0)
    (he : -1075 ≤ Float.F64.floorLog2Rat n.natAbs d) :
    Fl.ofF64 (Float.F64.roundRat n d s) = (Fl.roundRat n d s : FV .f64) := by
  have hd0 : d ≠ 0 := by omega
  have hu : ¬ Float.F64.floorLog2Rat n.natAbs d < -1075 := by omega
  have hu' : ¬ Fl.floorLog2Rat n.natAbs d < -1076 := by
    change ¬ Float.F64.floorLog2Rat n.natAbs d < -1076
    omega
  have hlog : Float.F64.floorLog2Rat n.natAbs d = Fl.floorLog2Rat n.natAbs d := rfl
  have huF : ¬ Fl.floorLog2Rat n.natAbs d < -1075 := hu
  by_cases hover : Fl.floorLog2Rat n.natAbs d ≥ 1024
  · simp [Float.F64.roundRat, Fl.roundRat, hlog, hd0, hn, hover,
      FTy.fmt, double, Fmt.emax, Fmt.bias, ofF64_inf]
  · simp [Float.F64.roundRat, Fl.roundRat, hlog, hd0, hn, huF, hu', hover,
      FTy.fmt, double, Fmt.emax, Fmt.bias]
    exact ofF64_packRounded _ _ _

/-- The actual binary64 backend preserves the lower unit interval when
rounding a nonnegative exact rational. -/
theorem raw_round_below (n : Int) (d : Nat)
    (hd : 0 < d) (hn : 0 ≤ n) (hnd : n ≤ d) :
    BelowOne (T := .f64) (Fl.ofF64 (Float.F64.roundRat n d false)) := by
  have hc := Binary64Rounding.roundRat_class n d false hd
  have hs : (if n = 0 then false else decide (n < 0)) = false := by
    simp [show ¬ n < 0 by omega]
  refine ⟨?_, ?_, ?_⟩
  · exact (ofF64_isnan _).trans hc.1
  · exact (ofF64_signbit _).trans (hc.2.trans hs)
  · by_cases hz : n = 0
    · subst n
      have hd0 : d ≠ 0 := by omega
      simpa only [Float.F64.roundRat, beq_iff_eq, hd0, ite_false, ite_true, ofF64_zero]
        using (zero_below .f64).2.2
    · by_cases hu : Float.F64.floorLog2Rat n.natAbs d < -1075
      · have hover : ¬ Float.F64.floorLog2Rat n.natAbs d ≥ 1024 := by omega
        have hd0 : d ≠ 0 := by omega
        have hsign : ¬ n < 0 := by omega
        simpa only [Float.F64.roundRat, beq_iff_eq, hd0, hz, ite_false, hover,
          hu, ite_true, hsign, decide_false, ofF64_zero] using (zero_below .f64).2.2
      · rw [ofF64_roundRat_above_underflow n d false hd hz (by omega)]
        exact roundRat_at_most_one .f64 n d hd hn hnd

/-- The actual binary64 backend preserves the upper unit interval, including
overflow, when rounding an exact rational at least one. -/
theorem raw_round_above (n : Int) (d : Nat) (s : Bool)
    (hd : 0 < d) (hnd : (d : Int) ≤ n) :
    AboveOne (T := .f64) (Fl.ofF64 (Float.F64.roundRat n d s)) := by
  have hn : 0 < n := by omega
  have hn0 : n ≠ 0 := by omega
  have hc := Binary64Rounding.roundRat_class n d s hd
  have hs : (if n = 0 then s else decide (n < 0)) = false := by
    simp [hn0, show ¬ n < 0 by omega]
  have he : 0 ≤ Float.F64.floorLog2Rat n.natAbs d :=
    floorLog2Rat_nonnegative n.natAbs d (by omega)
  refine ⟨?_, ?_, ?_⟩
  · exact (ofF64_isnan _).trans hc.1
  · exact (ofF64_signbit _).trans (hc.2.trans hs)
  · rw [ofF64_roundRat_above_underflow n d s hd hn0 (by omega)]
    exact roundRat_at_least_one .f64 n d s hd hnd

theorem raw_mul_below_of_rat (x y : Float.F64)
    (hxf : Float.F64.isfinite x = true) (hyf : Float.F64.isfinite y = true)
    (hxs : Float.F64.signbit x = false) (hys : Float.F64.signbit y = false)
    (hxn : 0 ≤ (Float.F64.toRat x).1) (hyn : 0 ≤ (Float.F64.toRat y).1)
    (hxb : (Float.F64.toRat x).1 ≤ ((Float.F64.toRat x).2 : Int))
    (hyb : (Float.F64.toRat y).1 ≤ ((Float.F64.toRat y).2 : Int)) :
    BelowOne (T := .f64) (Fl.ofF64 (Float.F64.mul x y)) := by
  have hxd := Binary64Zeros.finite_denominator x hxf
  have hyd := Binary64Zeros.finite_denominator y hyf
  simp only [Float.F64.mul, Binary64Zeros.finite_not_nan x hxf,
    Binary64Zeros.finite_not_nan y hyf, Binary64Zeros.finite_not_inf x hxf,
    Binary64Zeros.finite_not_inf y hyf, hxs, hys, bne_self_eq_false,
    Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false]
  apply raw_round_below
  · exact Nat.mul_pos hxd hyd
  · exact Int.mul_nonneg hxn hyn
  · rw [Int.natCast_mul]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hxb hyn)
      (Int.mul_le_mul_of_nonneg_left hyb (Int.natCast_nonneg _))

theorem raw_mul_above_of_rat (x y : Float.F64)
    (hxf : Float.F64.isfinite x = true) (hyf : Float.F64.isfinite y = true)
    (hxs : Float.F64.signbit x = false) (hys : Float.F64.signbit y = false)
    (hxb : ((Float.F64.toRat x).2 : Int) ≤ (Float.F64.toRat x).1)
    (hyb : ((Float.F64.toRat y).2 : Int) ≤ (Float.F64.toRat y).1) :
    AboveOne (T := .f64) (Fl.ofF64 (Float.F64.mul x y)) := by
  have hxd := Binary64Zeros.finite_denominator x hxf
  have hyd := Binary64Zeros.finite_denominator y hyf
  have hxn : 0 ≤ (Float.F64.toRat x).1 := by omega
  simp only [Float.F64.mul, Binary64Zeros.finite_not_nan x hxf,
    Binary64Zeros.finite_not_nan y hyf, Binary64Zeros.finite_not_inf x hxf,
    Binary64Zeros.finite_not_inf y hyf, hxs, hys, bne_self_eq_false,
    Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false]
  apply raw_round_above
  · exact Nat.mul_pos hxd hyd
  · rw [Int.natCast_mul]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hxb (Int.natCast_nonneg _))
      (Int.mul_le_mul_of_nonneg_left hyb hxn)

theorem toD_below (T : FTy) (x : FV T) (hx : BelowOne x) :
    BelowOne (T := .f64) (Fl.ofF64 (FP.toD x)) := by
  have heq := ofF64_toF64 (Fl.convert x : FV .f64)
  exact Eq.mpr (congrArg (@BelowOne .f64) heq) (conv_below T .f64 x hx)

theorem toD_above (T : FTy) (x : FV T) (hx : AboveOne x) :
    AboveOne (T := .f64) (Fl.ofF64 (FP.toD x)) := by
  have heq := ofF64_toF64 (Fl.convert x : FV .f64)
  exact Eq.mpr (congrArg (@AboveOne .f64) heq) (conv_above T .f64 x hx)

theorem ofD_below (T : FTy) (x : Float.F64)
    (hx : BelowOne (T := .f64) (Fl.ofF64 x)) : BelowOne (FP.ofD x : FV T) :=
  conv_below .f64 T (Fl.ofF64 x) hx

theorem ofD_above (T : FTy) (x : Float.F64)
    (hx : AboveOne (T := .f64) (Fl.ofF64 x)) : AboveOne (FP.ofD x : FV T) :=
  conv_above .f64 T (Fl.ofF64 x) hx

theorem raw_finite_of_not_nan_not_inf (x : Float.F64)
    (hn : Float.F64.isnan x = false) (hi : Float.F64.isinf x = false) :
    Float.F64.isfinite x = true := by
  exact (ofF64_isfinite x).symm.trans (finite_of_not_nan_not_inf (Fl.ofF64 x)
    ((ofF64_isnan x).trans hn) ((UnitValue.ofF64_isinf x).trans hi))

theorem raw_nonnegative_numerator (x : Float.F64)
    (hf : Float.F64.isfinite x = true) (hs : Float.F64.signbit x = false) :
    0 ≤ (Float.F64.toRat x).1 := by
  rw [← UnitValue.ofF64_toRat x]
  exact (finite_numerator_sign (Fl.ofF64 x) ((ofF64_isfinite x).trans hf)).1
    ((ofF64_signbit x).trans hs)

theorem raw_below_ratio (x : Float.F64)
    (hx : BelowOne (T := .f64) (Fl.ofF64 x)) :
    (Float.F64.toRat x).1 ≤ ((Float.F64.toRat x).2 : Int) := by
  rw [← UnitValue.ofF64_toRat x]
  exact (UnitValue.le_one_iff .f64 (Fl.ofF64 x) (below_finite .f64 _ hx) hx.2.1).mp hx.2.2

theorem raw_above_ratio (x : Float.F64)
    (hx : AboveOne (T := .f64) (Fl.ofF64 x)) (hf : Float.F64.isfinite x = true) :
    ((Float.F64.toRat x).2 : Int) ≤ (Float.F64.toRat x).1 := by
  rw [← UnitValue.ofF64_toRat x]
  exact (UnitValue.one_le_iff .f64 (Fl.ofF64 x) ((ofF64_isfinite x).trans hf) hx.2.1).mp hx.2.2

/-- The actual binary64 multiplication backend closes the lower unit interval. -/
theorem raw_mul_below (x y : Float.F64)
    (hx : BelowOne (T := .f64) (Fl.ofF64 x))
    (hy : BelowOne (T := .f64) (Fl.ofF64 y)) :
    BelowOne (T := .f64) (Fl.ofF64 (Float.F64.mul x y)) := by
  have hxf := (ofF64_isfinite x).symm.trans (below_finite .f64 _ hx)
  have hyf := (ofF64_isfinite y).symm.trans (below_finite .f64 _ hy)
  have hxs := (ofF64_signbit x).symm.trans hx.2.1
  have hys := (ofF64_signbit y).symm.trans hy.2.1
  exact raw_mul_below_of_rat x y hxf hyf hxs hys
    (raw_nonnegative_numerator x hxf hxs) (raw_nonnegative_numerator y hyf hys)
    (raw_below_ratio x hx) (raw_below_ratio y hy)

/-- The actual binary64 multiplication backend closes the upper unit interval,
including every combination involving positive infinity. -/
theorem raw_mul_above (x y : Float.F64)
    (hx : AboveOne (T := .f64) (Fl.ofF64 x))
    (hy : AboveOne (T := .f64) (Fl.ofF64 y)) :
    AboveOne (T := .f64) (Fl.ofF64 (Float.F64.mul x y)) := by
  have hxn := (ofF64_isnan x).symm.trans hx.1
  have hyn := (ofF64_isnan y).symm.trans hy.1
  have hxs := (ofF64_signbit x).symm.trans hx.2.1
  have hys := (ofF64_signbit y).symm.trans hy.2.1
  have hxz := (UnitValue.ofF64_iszero x).symm.trans (above_nonzero .f64 _ hx)
  have hyz := (UnitValue.ofF64_iszero y).symm.trans (above_nonzero .f64 _ hy)
  cases hxi : Float.F64.isinf x <;> cases hyi : Float.F64.isinf y
  · have hxf := raw_finite_of_not_nan_not_inf x hxn hxi
    have hyf := raw_finite_of_not_nan_not_inf y hyn hyi
    exact raw_mul_above_of_rat x y hxf hyf hxs hys
      (raw_above_ratio x hx hxf) (raw_above_ratio y hy hyf)
  all_goals
    simpa only [Float.F64.mul, hxn, hyn, hxs, hys, hxz, hyz, hxi, hyi,
      Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.true_or, Bool.or_true,
      Bool.false_or, bne_self_eq_false, ite_false, ite_true, ofF64_inf] using inf_above .f64

/-- Widening, actual backend multiplication, and narrowing each preserve [0,1]. -/
theorem mul_below (T : FTy) (x y : FV T) (hx : BelowOne x) (hy : BelowOne y) :
    BelowOne (FP.mul x y) :=
  ofD_below T _ (raw_mul_below _ _ (toD_below T x hx) (toD_below T y hy))

/-- Widening, actual backend multiplication, and narrowing each preserve [1,+∞]. -/
theorem mul_above (T : FTy) (x y : FV T) (hx : AboveOne x) (hy : AboveOne y) :
    AboveOne (FP.mul x y) :=
  ofD_above T _ (raw_mul_above _ _ (toD_above T x hx) (toD_above T y hy))

theorem raw_positive_numerator (x : Float.F64)
    (hf : Float.F64.isfinite x = true) (hs : Float.F64.signbit x = false)
    (hz : Float.F64.iszero x = false) : 0 < (Float.F64.toRat x).1 := by
  have hn := raw_nonnegative_numerator x hf hs
  have hnz : (Float.F64.toRat x).1 ≠ 0 := by
    rw [← UnitValue.ofF64_toRat x]
    exact finite_nonzero_numerator (Fl.ofF64 x) ((ofF64_isfinite x).trans hf)
      ((UnitValue.ofF64_iszero x).trans hz)
  omega

theorem raw_one_nan : Float.F64.isnan Float.F64.one = false := by decide
theorem raw_one_inf : Float.F64.isinf Float.F64.one = false := by decide
theorem raw_one_zero : Float.F64.iszero Float.F64.one = false := by decide
theorem raw_one_sign : Float.F64.signbit Float.F64.one = false := by decide
theorem raw_one_rat : Float.F64.toRat Float.F64.one =
    ((4503599627370496 : Int), (4503599627370496 : Nat)) := by decide

/-- The exact rational passed to the backend's rounding operation for 1/y. -/
theorem raw_recip_finite (y : Float.F64)
    (hf : Float.F64.isfinite y = true) (hs : Float.F64.signbit y = false)
    (hz : Float.F64.iszero y = false) :
    Float.F64.div Float.F64.one y =
      Float.F64.roundRat (4503599627370496 * ((Float.F64.toRat y).2 : Int))
        (4503599627370496 * (Float.F64.toRat y).1.natAbs) false := by
  have hn := raw_positive_numerator y hf hs hz
  simp only [Float.F64.div, raw_one_nan, raw_one_inf, raw_one_zero, raw_one_sign,
    Binary64Zeros.finite_not_nan y hf, Binary64Zeros.finite_not_inf y hf, hs, hz,
    raw_one_rat, Bool.false_eq_true, Bool.and_false, Bool.false_or,
    bne_self_eq_false, ite_false, show ¬ (Float.F64.toRat y).1 < 0 by omega]

/-- Reciprocation sends [0,1] into [1,+∞]; IEEE division sends +0 to +∞. -/
theorem raw_recip_above_of_below (y : Float.F64)
    (hy : BelowOne (T := .f64) (Fl.ofF64 y)) :
    AboveOne (T := .f64) (Fl.ofF64 (Float.F64.div Float.F64.one y)) := by
  have hf := (ofF64_isfinite y).symm.trans (below_finite .f64 _ hy)
  have hs := (ofF64_signbit y).symm.trans hy.2.1
  cases hz : Float.F64.iszero y with
  | true =>
      simpa only [Float.F64.div, raw_one_nan, raw_one_inf, raw_one_zero, raw_one_sign,
        Binary64Zeros.finite_not_nan y hf, Binary64Zeros.finite_not_inf y hf, hs, hz,
        Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.false_or,
        bne_self_eq_false, ite_false, ite_true, ofF64_inf] using inf_above .f64
  | false =>
      have hn := raw_positive_numerator y hf hs hz
      have ha : 0 < (Float.F64.toRat y).1.natAbs := by omega
      rw [raw_recip_finite y hf hs hz]
      apply raw_round_above
      · exact Nat.mul_pos (by decide) ha
      · rw [Int.natCast_mul, Int.natAbs_of_nonneg (by omega)]
        exact Int.mul_le_mul_of_nonneg_left (raw_below_ratio y hy) (by decide)

/-- Reciprocation sends [1,+∞] into [0,1]; positive infinity maps to +0. -/
theorem raw_recip_below_of_above (y : Float.F64)
    (hy : AboveOne (T := .f64) (Fl.ofF64 y)) :
    BelowOne (T := .f64) (Fl.ofF64 (Float.F64.div Float.F64.one y)) := by
  have hnan := (ofF64_isnan y).symm.trans hy.1
  have hs := (ofF64_signbit y).symm.trans hy.2.1
  have hz := (UnitValue.ofF64_iszero y).symm.trans (above_nonzero .f64 _ hy)
  cases hi : Float.F64.isinf y with
  | true =>
      simpa only [Float.F64.div, raw_one_nan, raw_one_inf, raw_one_zero, raw_one_sign,
        hnan, hs, hz, hi, Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.false_or,
        bne_self_eq_false, ite_false, ite_true, ofF64_zero] using zero_below .f64
  | false =>
      have hf := raw_finite_of_not_nan_not_inf y hnan hi
      have hn := raw_positive_numerator y hf hs hz
      have ha : 0 < (Float.F64.toRat y).1.natAbs := by omega
      rw [raw_recip_finite y hf hs hz]
      apply raw_round_below
      · exact Nat.mul_pos (by decide) ha
      · exact Int.mul_nonneg (by decide) (Int.natCast_nonneg _)
      · rw [Int.natCast_mul, Int.natAbs_of_nonneg (by omega)]
        exact Int.mul_le_mul_of_nonneg_left (raw_above_ratio y hy hf) (by decide)

theorem toD_one (T : FTy) : FP.toD (Promotion.one T) = Float.F64.one := by
  cases T <;> decide

theorem recip_above_of_below (T : FTy) (x : FV T) (hx : BelowOne x) :
    AboveOne (FP.div (Promotion.one T) x) := by
  simp only [FP.div, toD_one]
  exact ofD_above T _ (raw_recip_above_of_below _ (toD_below T x hx))

theorem recip_below_of_above (T : FTy) (x : FV T) (hx : AboveOne x) :
    BelowOne (FP.div (Promotion.one T) x) := by
  simp only [FP.div, toD_one]
  exact ofD_below T _ (raw_recip_below_of_above _ (toD_above T x hx))

end JuliaLean.Proofs.RemainingGaps.FloatOperations
