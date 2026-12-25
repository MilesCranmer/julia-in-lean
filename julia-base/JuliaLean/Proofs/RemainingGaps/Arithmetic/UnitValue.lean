import JuliaLean.Proofs.RemainingGaps.Arithmetic.Ordering
import JuliaLean.Proofs.RemainingGaps.Arithmetic.Binary64

namespace JuliaLean.Proofs.RemainingGaps.UnitValue

open JuliaLean JuliaLean.Promotion
open FloatOrdering

theorem finite_not_nan {f : Fmt} (x : Fl f) (hf : x.isfinite = true) :
    x.isnan = false := by
  have he : x.expField ≠ f.emax := by simpa [Fl.isfinite] using hf
  simp [Fl.isnan, he]

theorem one_class (T : FTy) :
    (Promotion.one T).isnan = false ∧ (Promotion.one T).signbit = false := by
  cases T <;> decide

theorem one_bits (T : FTy) : (Promotion.one T).toBits = T.fmt.bias * 2 ^ T.fmt.sb := by
  rw [one_encoding, magnitude_bits T _ (one_magnitude_bound T)]

theorem nonnegative_bits_parts (T : FTy) (x : FV T) (hs : x.signbit = false) :
    x.toBits = x.frac + 2 ^ T.fmt.sb * x.expField := by
  rw [← NaNEncoding.magnitude_parts]
  exact (Nat.mod_eq_of_lt (nonnegative_bits x hs)).symm

theorem bits_le_one_iff (T : FTy) (x : FV T) (hs : x.signbit = false) :
    x.toBits ≤ T.fmt.bias * 2 ^ T.fmt.sb ↔
      x.expField < T.fmt.bias ∨ (x.expField = T.fmt.bias ∧ x.frac = 0) := by
  have hb := nonnegative_bits_parts T x hs
  have hm : x.frac < 2 ^ T.fmt.sb := Nat.mod_lt _ (Nat.pow_pos (by decide))
  cases T <;> simp [FTy.fmt, Fmt.bias, half, single, double] at * <;> omega

theorem one_le_bits_iff (T : FTy) (x : FV T) (hs : x.signbit = false) :
    T.fmt.bias * 2 ^ T.fmt.sb ≤ x.toBits ↔ T.fmt.bias ≤ x.expField := by
  have hb := nonnegative_bits_parts T x hs
  have hm : x.frac < 2 ^ T.fmt.sb := Nat.mod_lt _ (Nat.pow_pos (by decide))
  cases T <;> simp [FTy.fmt, Fmt.bias, half, single, double] at * <;> omega

theorem normal_toRat (T : FTy) (x : FV T)
    (hf : x.isfinite = true) (hs : x.signbit = false) (he : x.expField ≠ 0) :
    x.toRat =
      if (x.expField : Int) - T.fmt.bias - T.fmt.sb ≥ 0 then
        (((x.frac + 2 ^ T.fmt.sb : Nat) : Int) *
          (2 ^ ((x.expField : Int) - T.fmt.bias - T.fmt.sb).toNat : Nat), 1)
      else (((x.frac + 2 ^ T.fmt.sb : Nat) : Int),
        2 ^ (-((x.expField : Int) - T.fmt.bias - T.fmt.sb)).toNat) := by
  simp only [Fl.toRat, hf, Bool.not_true, Bool.false_eq_true, ite_false,
    beq_iff_eq, he, hs]

theorem subnormal_toRat (T : FTy) (x : FV T)
    (hf : x.isfinite = true) (hs : x.signbit = false) (he : x.expField = 0) :
    x.toRat = ((x.frac : Int), 2 ^ (-(1 - (T.fmt.bias : Int) - T.fmt.sb)).toNat) := by
  have hbp : 0 < T.fmt.bias := by cases T <;> decide
  have hsp : 0 < T.fmt.sb := by cases T <;> decide
  have hp : ¬ 1 - (T.fmt.bias : Int) - T.fmt.sb ≥ 0 := by omega
  simp only [Fl.toRat, hf, Bool.not_true, Bool.false_eq_true, ite_false,
    beq_iff_eq, he, ite_true, hs, Nat.add_zero, hp]

theorem toRat_lt_one_of_exponent_lt (T : FTy) (x : FV T)
    (hf : x.isfinite = true) (hs : x.signbit = false) (he : x.expField < T.fmt.bias) :
    x.toRat.1 < (x.toRat.2 : Int) := by
  have hm : x.frac < 2 ^ T.fmt.sb := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hb : 1 ≤ T.fmt.bias := by cases T <;> decide
  by_cases hz : x.expField = 0
  · rw [subnormal_toRat T x hf hs hz]
    have hp : T.fmt.sb ≤ (-(1 - (T.fmt.bias : Int) - T.fmt.sb)).toNat := by omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hp
    dsimp only
    omega
  · have hp : ¬ (x.expField : Int) - T.fmt.bias - T.fmt.sb ≥ 0 := by omega
    rw [normal_toRat T x hf hs hz, ite_eq_right hp]
    have hden : T.fmt.sb + 1 ≤ (-((x.expField : Int) - T.fmt.bias - T.fmt.sb)).toNat := by omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hden
    have hsig : x.frac + 2 ^ T.fmt.sb < 2 ^ (T.fmt.sb + 1) := by
      rw [Nat.pow_succ]
      omega
    dsimp only
    omega

theorem toRat_at_bias (T : FTy) (x : FV T)
    (hf : x.isfinite = true) (hs : x.signbit = false) (he : x.expField = T.fmt.bias) :
    x.toRat = (((x.frac + 2 ^ T.fmt.sb : Nat) : Int), 2 ^ T.fmt.sb) := by
  have hb : 0 < T.fmt.bias := by cases T <;> decide
  have hsp : 0 < T.fmt.sb := by cases T <;> decide
  have hz : x.expField ≠ 0 := by omega
  rw [normal_toRat T x hf hs hz, he]
  have hp : ¬ -(T.fmt.sb : Int) ≥ 0 := by omega
  simp only [Int.sub_self, Int.zero_sub, hp, ite_false, Int.neg_neg, Int.toNat_natCast]

theorem one_lt_toRat_of_exponent_gt (T : FTy) (x : FV T)
    (hf : x.isfinite = true) (hs : x.signbit = false) (he : T.fmt.bias < x.expField) :
    (x.toRat.2 : Int) < x.toRat.1 := by
  have hz : x.expField ≠ 0 := by omega
  rw [normal_toRat T x hf hs hz]
  split
  · have hsmall : 1 < 2 ^ T.fmt.sb := by cases T <;> decide
    have hscale : 0 < 2 ^ ((x.expField : Int) - T.fmt.bias - T.fmt.sb).toNat :=
      Nat.pow_pos (by decide)
    have hm := Nat.le_mul_of_pos_right (x.frac + 2 ^ T.fmt.sb) hscale
    have hprod : 1 < (x.frac + 2 ^ T.fmt.sb) *
        2 ^ ((x.expField : Int) - T.fmt.bias - T.fmt.sb).toNat := by omega
    have hi : (1 : Int) < ((x.frac + 2 ^ T.fmt.sb) *
        2 ^ ((x.expField : Int) - T.fmt.bias - T.fmt.sb).toNat : Nat) := by omega
    simpa only [Int.natCast_mul, Int.natCast_one] using hi
  · have hden : (-((x.expField : Int) - T.fmt.bias - T.fmt.sb)).toNat < T.fmt.sb := by omega
    have hpow := Nat.pow_lt_pow_right (by decide : 1 < 2) hden
    dsimp only
    omega

/-- For a finite nonnegative value, ordered comparison with one is exactly
comparison of its exact rational numerator and denominator. -/
theorem le_one_iff (T : FTy) (x : FV T)
    (hf : x.isfinite = true) (hs : x.signbit = false) :
    Fl.le x (Promotion.one T) = true ↔ x.toRat.1 ≤ (x.toRat.2 : Int) := by
  rw [nonnegative_le_iff x (Promotion.one T) (finite_not_nan x hf)
    (one_class T).1 hs (one_class T).2, one_bits, bits_le_one_iff T x hs]
  by_cases he : x.expField < T.fmt.bias
  · have hv := toRat_lt_one_of_exponent_lt T x hf hs he
    constructor
    · intro _
      exact Int.le_of_lt hv
    · intro _
      exact Or.inl he
  · by_cases heq : x.expField = T.fmt.bias
    · rw [toRat_at_bias T x hf hs heq]
      simp only [heq, Nat.lt_irrefl, false_or, true_and]
      omega
    · have hgt : T.fmt.bias < x.expField := by omega
      have hv := one_lt_toRat_of_exponent_gt T x hf hs hgt
      constructor
      · intro hl
        rcases hl with hl | ⟨hl, _⟩ <;> omega
      · intro hr
        exact False.elim (Int.not_le_of_gt hv hr)

theorem one_le_iff (T : FTy) (x : FV T)
    (hf : x.isfinite = true) (hs : x.signbit = false) :
    Fl.le (Promotion.one T) x = true ↔ (x.toRat.2 : Int) ≤ x.toRat.1 := by
  rw [nonnegative_le_iff (Promotion.one T) x (one_class T).1
    (finite_not_nan x hf) (one_class T).2 hs, one_bits, one_le_bits_iff T x hs]
  by_cases he : x.expField < T.fmt.bias
  · have hv := toRat_lt_one_of_exponent_lt T x hf hs he
    omega
  · by_cases heq : x.expField = T.fmt.bias
    · rw [toRat_at_bias T x hf hs heq]
      dsimp only
      omega
    · have hgt : T.fmt.bias < x.expField := by omega
      have hv := one_lt_toRat_of_exponent_gt T x hf hs hgt
      omega

theorem lt_one_iff (T : FTy) (x : FV T)
    (hf : x.isfinite = true) (hs : x.signbit = false) :
    Fl.lt x (Promotion.one T) = true ↔ x.toRat.1 < (x.toRat.2 : Int) := by
  have h := one_le_iff T x hf hs
  rw [nonnegative_le_iff (Promotion.one T) x (one_class T).1
    (finite_not_nan x hf) (one_class T).2 hs, one_bits] at h
  rw [nonnegative_lt_iff x (Promotion.one T) (finite_not_nan x hf)
    (one_class T).1 hs (one_class T).2, one_bits]
  simpa only [Nat.not_le, Int.not_le] using not_congr h

theorem one_lt_iff (T : FTy) (x : FV T)
    (hf : x.isfinite = true) (hs : x.signbit = false) :
    Fl.lt (Promotion.one T) x = true ↔ (x.toRat.2 : Int) < x.toRat.1 := by
  have h := le_one_iff T x hf hs
  rw [nonnegative_le_iff x (Promotion.one T) (finite_not_nan x hf)
    (one_class T).1 hs (one_class T).2, one_bits] at h
  rw [nonnegative_lt_iff (Promotion.one T) x (one_class T).1
    (finite_not_nan x hf) (one_class T).2 hs, one_bits]
  simpa only [Nat.not_le, Int.not_le] using not_congr h

/-! ## Exact binary64 representation bridges -/

open Binary64Rounding

theorem ofF64_bits (x : Float.F64) : (Fl.ofF64 x).toBits = Float.F64.toBits x := by
  simp [Fl.ofF64, Fl.ofBits, Fl.toBits, Float.F64.toBits,
    double, Fmt.width, Nat.mod_eq_of_lt x.isLt]

theorem ofF64_expField (x : Float.F64) :
    (Fl.ofF64 x).expField = Float.F64.exponentField x := by
  simp only [Fl.expField, ofF64_bits]
  rfl

theorem ofF64_frac (x : Float.F64) :
    (Fl.ofF64 x).frac = Float.F64.fraction x := by
  simp only [Fl.frac, ofF64_bits]
  rfl

/-- The two binary64 representations give exactly the same rational pair,
including the common nonfinite marker `(0,0)`. -/
theorem ofF64_toRat (x : Float.F64) : (Fl.ofF64 x).toRat = Float.F64.toRat x := by
  simp only [Fl.toRat, ofF64_isfinite, ofF64_expField, ofF64_frac, ofF64_signbit]
  simp [Float.F64.toRat, double, Fmt.bias, Int.sub_sub]

theorem raw_abs_bits (x : Float.F64) :
    Float.F64.toBits (Float.F64.abs x) = Float.F64.toBits x % 2 ^ 63 := by
  change (Float.F64.toBits x % 2 ^ 63) % 2 ^ 64 = Float.F64.toBits x % 2 ^ 63
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))

theorem ofF64_iszero (x : Float.F64) :
    (Fl.ofF64 x).iszero = Float.F64.iszero x := by
  simp only [Fl.iszero, Fl.magnitude, ofF64_bits, Float.F64.iszero, raw_abs_bits]
  rfl

theorem ofF64_isinf (x : Float.F64) :
    (Fl.ofF64 x).isinf = Float.F64.isinf x := by
  have hp := NaNEncoding.magnitude_parts (Fl.ofF64 x)
  simp only [Fl.magnitude, ofF64_bits, ofF64_frac, ofF64_expField] at hp
  change Float.F64.toBits x % 2 ^ 63 =
    Float.F64.fraction x + 2 ^ 52 * Float.F64.exponentField x at hp
  have hm : Float.F64.fraction x < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have he : Float.F64.exponentField x < 2048 := Nat.mod_lt _ (by decide)
  apply Bool.eq_iff_iff.mpr
  simp only [Fl.isinf, ofF64_expField, ofF64_frac, Float.F64.isinf,
    raw_abs_bits, Bool.and_eq_true, beq_iff_eq]
  change (Float.F64.exponentField x = 2047 ∧ Float.F64.fraction x = 0) ↔
    Float.F64.toBits x % 2 ^ 63 = 0x7ff0000000000000
  omega

theorem ofF64_eq (x y : Float.F64) :
    Fl.eq (Fl.ofF64 x) (Fl.ofF64 y) = Float.F64.eq x y := by
  simp only [Fl.eq, Float.F64.eq, ofF64_isnan, ofF64_iszero, ofF64_bits]

theorem ofF64_lt (x y : Float.F64) :
    Fl.lt (Fl.ofF64 x) (Fl.ofF64 y) = Float.F64.lt x y := by
  simp only [Fl.lt, Float.F64.lt, ofF64_isnan, ofF64_iszero, ofF64_signbit, ofF64_bits]

theorem ofF64_le (x y : Float.F64) :
    Fl.le (Fl.ofF64 x) (Fl.ofF64 y) = Float.F64.le x y := by
  simp only [Fl.le, Float.F64.le, ofF64_lt, ofF64_eq]

theorem ofF64_one : Fl.ofF64 Float.F64.one = Promotion.one .f64 := by
  rfl

end JuliaLean.Proofs.RemainingGaps.UnitValue
