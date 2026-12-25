import JuliaLean.Proofs.base.special.cbrt.Core

set_option maxRecDepth 4096

namespace JuliaLean.Proofs.base.special.cbrtArchiveSectionA

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov

structure CbrtMagnitudeBand {f : Fmt} (x : Fl f) (sign : Bool)
    (lowNumerator lowDenominator highNumerator highDenominator : Nat) : Prop where
  finite : x.isfinite = true
  nonzero : x.iszero = false
  normal : 0 < x.expField
  signbit : x.signbit = sign
  denominator : 0 < x.toRat.2
  numerator : 0 < x.toRat.1.natAbs
  lower : lowNumerator * x.toRat.2 ≤ x.toRat.1.natAbs * lowDenominator
  upper : x.toRat.1.natAbs * highDenominator ≤ highNumerator * x.toRat.2

structure CbrtRatioBand (n d : Nat)
    (lowNumerator lowDenominator highNumerator highDenominator : Nat) : Prop where
  denominator : 0 < d
  numerator : 0 < n
  lower : lowNumerator * d ≤ n * lowDenominator
  upper : n * highDenominator ≤ highNumerator * d

theorem cbrtI_bandRatio {f : Fmt} {x : Fl f} {s : Bool} {ln ld un ud : Nat}
    (band : CbrtMagnitudeBand x s ln ld un ud) :
    CbrtRatioBand x.toRat.1.natAbs x.toRat.2 ln ld un ud :=
  ⟨band.denominator, band.numerator, band.lower, band.upper⟩

theorem cbrtI_ratioMul {a b c d al ad au av bl bd bu bv : Nat}
    (left : CbrtRatioBand a b al ad au av)
    (right : CbrtRatioBand c d bl bd bu bv) :
    CbrtRatioBand (a * c) (b * d) (al * bl) (ad * bd) (au * bu) (av * bv) := by
  refine ⟨Nat.mul_pos left.denominator right.denominator,
    Nat.mul_pos left.numerator right.numerator, ?_, ?_⟩
  · simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      Nat.mul_le_mul left.lower right.lower
  · simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      Nat.mul_le_mul left.upper right.upper

theorem cbrtI_ratioDiv {a b c d al ad au av bl bd bu bv : Nat}
    (left : CbrtRatioBand a b al ad au av)
    (right : CbrtRatioBand c d bl bd bu bv) :
    CbrtRatioBand (a * d) (b * c) (al * bv) (ad * bu) (au * bd) (av * bl) := by
  refine ⟨Nat.mul_pos left.denominator right.numerator,
    Nat.mul_pos left.numerator right.denominator, ?_, ?_⟩
  · simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      Nat.mul_le_mul left.lower right.upper
  · simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      Nat.mul_le_mul left.upper right.lower

theorem cbrtI_ratioAdd {a b c d al ad au av bl bd bu bv : Nat}
    (left : CbrtRatioBand a b al ad au av)
    (right : CbrtRatioBand c d bl bd bu bv) :
    CbrtRatioBand (a * d + c * b) (b * d)
      (al * bd + bl * ad) (ad * bd) (au * bv + bu * av) (av * bv) := by
  have firstPositive : 0 < a * d := Nat.mul_pos left.numerator right.denominator
  refine ⟨Nat.mul_pos left.denominator right.denominator, by omega, ?_, ?_⟩
  · have first := Nat.mul_le_mul_right (bd * d) left.lower
    have second := Nat.mul_le_mul_right (ad * b) right.lower
    simpa only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      using Nat.add_le_add first second
  · have first := Nat.mul_le_mul_right (bv * d) left.upper
    have second := Nat.mul_le_mul_right (av * b) right.upper
    simpa only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      using Nat.add_le_add first second

theorem cbrtI_ratioRounded {a b c d ln ld un ud p q r : Nat}
    (source : CbrtRatioBand a b ln ld un ud)
    (numerator : 0 < c) (denominator : 0 < d)
    (low : p * a * d ≤ q * c * b)
    (high : q * c * b ≤ r * a * d) :
    CbrtRatioBand c d (p * ln) (q * ld) (r * un) (q * ud) := by
  refine ⟨denominator, numerator, ?_, ?_⟩
  · have first := Nat.mul_le_mul_right (p * d) source.lower
    have second := Nat.mul_le_mul_right ld low
    have middle : a * ld * (p * d) = p * a * d * ld := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [middle] at first
    have combined := Nat.le_trans first second
    apply Nat.le_of_mul_le_mul_right (c := b)
    · simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using combined
    · exact source.denominator
  · have first := Nat.mul_le_mul_right ud high
    have second := Nat.mul_le_mul_right (r * d) source.upper
    have middle : r * a * d * ud = a * ud * (r * d) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [middle] at first
    have combined := Nat.le_trans first second
    apply Nat.le_of_mul_le_mul_right (c := b)
    · simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using combined
    · exact source.denominator

theorem cbrtI_ratioTransfer {a b c d ln ld un ud : Nat}
    (source : CbrtRatioBand a b ln ld un ud)
    (numerator : 0 < c) (denominator : 0 < d)
    (equal : a * d = c * b) : CbrtRatioBand c d ln ld un ud := by
  simpa only [Nat.one_mul] using
    (cbrtI_ratioRounded (p := 1) (q := 1) (r := 1) source numerator denominator
      (by simpa only [Nat.one_mul] using Nat.le_of_eq equal)
      (by simpa only [Nat.one_mul] using Nat.le_of_eq equal.symm))

theorem cbrtI_ratioWiden {a b ln ld un ud ln' ld' un' ud' : Nat}
    (source : CbrtRatioBand a b ln ld un ud)
    (lowDenominator : 0 < ld) (highDenominator : 0 < ud)
    (lower : ln' * ld ≤ ln * ld') (upper : un * ud' ≤ un' * ud) :
    CbrtRatioBand a b ln' ld' un' ud' := by
  refine ⟨source.denominator, source.numerator, ?_, ?_⟩
  · have first := Nat.mul_le_mul_right b lower
    have second := Nat.mul_le_mul_right ld' source.lower
    have combined : (ln' * b) * ld ≤ (a * ld') * ld := by
      have middle : ln * ld' * b = ln * b * ld' := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [middle] at first
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
        Nat.le_trans first second
    exact Nat.le_of_mul_le_mul_right combined lowDenominator
  · have first := Nat.mul_le_mul_right ud' source.upper
    have second := Nat.mul_le_mul_right b upper
    have combined : (a * ud') * ud ≤ (un' * b) * ud := by
      have middle : un * b * ud' = un * ud' * b := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [middle] at first
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
        Nat.le_trans first second
    exact Nat.le_of_mul_le_mul_right combined highDenominator

theorem cbrtI_bandWiden {f : Fmt} {x : Fl f} {s : Bool}
    {ln ld un ud ln' ld' un' ud' : Nat}
    (source : CbrtMagnitudeBand x s ln ld un ud)
    (lowDenominator : 0 < ld) (highDenominator : 0 < ud)
    (lower : ln' * ld ≤ ln * ld') (upper : un * ud' ≤ un' * ud) :
    CbrtMagnitudeBand x s ln' ld' un' ud' := by
  have ratio := cbrtI_ratioWiden (cbrtI_bandRatio source)
    lowDenominator highDenominator lower upper
  exact ⟨source.finite, source.nonzero, source.normal, source.signbit,
    ratio.denominator, ratio.numerator, ratio.lower, ratio.upper⟩

theorem cbrtI_ratioSafe {a b ln ld un ud : Nat}
    (source : CbrtRatioBand a b ln ld un ud)
    (lowNumerator : 0 < ln) (highDenominator : 0 < ud) (power : Nat)
    (lower : ld ≤ ln * 2 ^ power) (upper : un < ud * 2 ^ power) :
    b ≤ a * 2 ^ power ∧ a < b * 2 ^ power := by
  constructor
  · have extra := Nat.mul_le_mul_left a lower
    have first := source.lower
    have upperBound : ln * b ≤ ln * (a * 2 ^ power) := by
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
        Nat.le_trans first extra
    exact Nat.le_of_mul_le_mul_left upperBound lowNumerator
  · have extra := Nat.mul_lt_mul_of_pos_right upper source.denominator
    have first := source.upper
    have upperBound : a * ud < (b * 2 ^ power) * ud := by
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
        Nat.lt_of_le_of_lt first extra
    exact Nat.lt_of_mul_lt_mul_right upperBound

theorem cbrtI_wideBand {x : FV .f32} {s : Bool} {ln ld un ud : Nat}
    (source : CbrtMagnitudeBand x s ln ld un ud) :
    CbrtMagnitudeBand (Fl.ofF64 (FP.toD x)) s ln ld un ud := by
  have widened := cbrtW_toD32 x source.normal source.finite
  dsimp only at widened
  have finite : (Fl.ofF64 (FP.toD x)).isfinite = true := by
    rw [cbrtR_ofF64Finite]
    exact widened.1
  have normal : 0 < (Fl.ofF64 (FP.toD x)).expField := by
    rw [cbrtR_ofF64Exponent]
    exact widened.2.2.2.1
  obtain ⟨denominator, numerator, _⟩ := cbrtI_normalFacts _ normal finite
  have cross : x.toRat.1.natAbs * (Fl.ofF64 (FP.toD x)).toRat.2 =
      (Fl.ofF64 (FP.toD x)).toRat.1.natAbs * x.toRat.2 := by
    rw [cbrtR_ofF64ToRat]
    exact widened.2.2.2.2.2.symm
  have ratio := cbrtI_ratioTransfer (cbrtI_bandRatio source) numerator denominator cross
  refine ⟨finite, ?_, normal, ?_, denominator, numerator, ratio.lower, ratio.upper⟩
  · rw [cbrtR_ofF64Zero]
    exact widened.2.1
  · rw [cbrtR_ofF64Signbit, widened.2.2.1, source.signbit]

theorem cbrtF32_exponentBand (x : FV .f32) (sign : Bool) (low high : Nat)
    (finite : x.isfinite = true) (nonzero : x.iszero = false)
    (normal : 0 < x.expField) (sameSign : x.signbit = sign)
    (lowerField : 127 ≤ x.expField + low) (upperField : x.expField + 1 ≤ 127 + high) :
    CbrtMagnitudeBand x sign 1 (2 ^ low) (2 ^ high) 1 := by
  let k : Int := (x.expField : Int) - 127 - 23
  let m := x.frac + 2 ^ 23
  have parts := cbrtW_normalParts x normal finite
  have facts := cbrtI_normalFacts x normal finite
  have numerator : x.toRat.1.natAbs = m * 2 ^ k.toNat := parts.1
  have denominator : x.toRat.2 = 2 ^ (-k).toNat := parts.2.1
  have fraction : x.frac < 2 ^ 23 := Nat.mod_lt _ (by decide)
  have mantissaLow : 2 ^ 23 ≤ m := by dsimp only [m]; omega
  have mantissaHigh : m ≤ 2 ^ 24 := by dsimp only [m]; omega
  have lowerScale : (-k).toNat ≤ 23 + k.toNat + low := by
    have split := Int.toNat_sub_toNat_neg k
    dsimp only [k] at split ⊢
    omega
  have upperScale : 24 + k.toNat ≤ high + (-k).toNat := by
    have split := Int.toNat_sub_toNat_neg k
    dsimp only [k] at split ⊢
    omega
  refine ⟨finite, nonzero, normal, sameSign, facts.1, facts.2.1, ?_, ?_⟩
  · rw [numerator, denominator, Nat.one_mul]
    have power := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) lowerScale
    have mantissa := Nat.mul_le_mul_right (2 ^ k.toNat * 2 ^ low) mantissaLow
    exact Nat.le_trans
      (by simpa only [Nat.pow_add, Nat.mul_assoc] using power)
      (by simpa only [Nat.mul_assoc] using mantissa)
  · rw [numerator, denominator, Nat.mul_one]
    have mantissa := Nat.mul_le_mul_right (2 ^ k.toNat) mantissaHigh
    have power := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) upperScale
    exact Nat.le_trans mantissa (by simpa only [Nat.pow_add] using power)

abbrev CbrtDoubleBand (x : Float.F64) (sign : Bool)
    (ln ld un ud : Nat) : Prop := CbrtMagnitudeBand (Fl.ofF64 x) sign ln ld un ud

theorem cbrt32_doubleRatio {x : Float.F64} {sign : Bool} {ln ld un ud : Nat}
    (band : CbrtDoubleBand x sign ln ld un ud) :
    CbrtRatioBand (Float.F64.toRat x).1.natAbs (Float.F64.toRat x).2 ln ld un ud := by
  simpa only [cbrtR_ofF64ToRat] using cbrtI_bandRatio band

theorem cbrt32_doubleNumeratorSign {x : Float.F64} {sign : Bool} {ln ld un ud : Nat}
    (band : CbrtDoubleBand x sign ln ld un ud) :
    decide ((Float.F64.toRat x).1 < 0) = sign := by
  have h := (cbrtI_normalFacts (Fl.ofF64 x) band.normal band.finite).2.2
  rw [cbrtR_ofF64ToRat] at h
  exact h.trans band.signbit

theorem cbrt32_ratioPowerSafe {a b low high : Nat}
    (band : CbrtRatioBand a b 1 (2 ^ low) (2 ^ high) 1)
    (lowBound : low ≤ 500) (highBound : high < 500) :
    b ≤ a * 2 ^ 500 ∧ a < b * 2 ^ 500 := by
  apply cbrtI_ratioSafe band (by decide) (by decide) 500
  · simpa only [Nat.one_mul] using
      Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) lowBound
  · simpa only [Nat.one_mul] using
      (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mpr highBound

theorem cbrt32_roundBand {ln ld un ud : Nat}
    (n : Int) (d : Nat) (zeroSign sign : Bool)
    (source : CbrtRatioBand n.natAbs d ln ld un ud)
    (sourceSign : decide (n < 0) = sign)
    (lowDenominator : 0 < ld) (highDenominator : 0 < ud)
    (safeLow : d ≤ n.natAbs * 2 ^ 500) (safeHigh : n.natAbs < d * 2 ^ 500) :
    CbrtDoubleBand (Float.F64.roundRat n d zeroSign) sign ln (2 * ld) (2 * un) ud := by
  let output := Float.F64.roundRat n d zeroSign
  have rounded := cbrtR_f64RoundRatWindow n d zeroSign (-500) 500
    (Int.natAbs_pos.mp source.numerator) source.denominator (by decide) (by decide)
    (by simpa only [show (-500 : Int).toNat = 0 from rfl,
      show (-(-500 : Int)).toNat = 500 from rfl, Nat.pow_zero, Nat.mul_one] using safeLow)
    (by simpa only [show (500 : Int).toNat = 500 from rfl,
      show (-(500 : Int)).toNat = 0 from rfl, Nat.pow_zero, Nat.mul_one] using safeHigh)
  change (Float.F64.isfinite output = true ∧ Float.F64.iszero output = false ∧
      Float.F64.signbit output = decide (n < 0) ∧ 0 < Float.F64.exponentField output) ∧
    (15 * n.natAbs * (Float.F64.toRat output).2 ≤
      16 * (Float.F64.toRat output).1.natAbs * d ∧
     16 * (Float.F64.toRat output).1.natAbs * d ≤
      17 * n.natAbs * (Float.F64.toRat output).2) at rounded
  have finite : (Fl.ofF64 output).isfinite = true := by
    rw [cbrtR_ofF64Finite]
    exact rounded.1.1
  have normal : 0 < (Fl.ofF64 output).expField := by
    rw [cbrtR_ofF64Exponent]
    exact rounded.1.2.2.2
  have facts := cbrtI_normalFacts (Fl.ofF64 output) normal finite
  rw [cbrtR_ofF64ToRat] at facts
  have ratio := cbrtI_ratioRounded source facts.2.1 facts.1 rounded.2.1 rounded.2.2
  have band : CbrtDoubleBand output sign (15 * ln) (16 * ld) (17 * un) (16 * ud) := by
    refine ⟨finite, ?_, normal, ?_, ?_, ?_, ?_, ?_⟩
    · rw [cbrtR_ofF64Zero]
      exact rounded.1.2.1
    · rw [cbrtR_ofF64Signbit, rounded.1.2.2.1, sourceSign]
    · simpa only [cbrtR_ofF64ToRat] using facts.1
    · simpa only [cbrtR_ofF64ToRat] using facts.2.1
    · simpa only [cbrtR_ofF64ToRat] using ratio.lower
    · simpa only [cbrtR_ofF64ToRat] using ratio.upper
  apply cbrtI_bandWiden band
  · exact Nat.mul_pos (by decide) lowDenominator
  · exact Nat.mul_pos (by decide) highDenominator
  · calc
      ln * (16 * ld) = 16 * (ln * ld) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ 30 * (ln * ld) := Nat.mul_le_mul_right (ln * ld) (by decide)
      _ = (15 * ln) * (2 * ld) := by
        change (15 * 2) * (ln * ld) = (15 * ln) * (2 * ld)
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  · calc
      (17 * un) * ud = 17 * (un * ud) := Nat.mul_assoc _ _ _
      _ ≤ 32 * (un * ud) := Nat.mul_le_mul_right (un * ud) (by decide)
      _ = (2 * un) * (16 * ud) := by
        change (2 * 16) * (un * ud) = (2 * un) * (16 * ud)
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem cbrt32_powerBandWiden {x : Float.F64} {sign : Bool} {low high low' high' : Nat}
    (source : CbrtDoubleBand x sign 1 (2 ^ low) (2 ^ high) 1)
    (lower : low ≤ low') (upper : high ≤ high') :
    CbrtDoubleBand x sign 1 (2 ^ low') (2 ^ high') 1 := by
  apply cbrtI_bandWiden source (Nat.pow_pos (by decide)) (by decide)
  · simpa only [Nat.one_mul] using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) lower
  · simpa only [Nat.mul_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) upper

theorem cbrt64_ratioPowerSafe {a b low high : Nat}
    (band : CbrtRatioBand a b 1 (2 ^ low) (2 ^ high) 1)
    (lowBound : low ≤ 700) (highBound : high < 700) :
    b ≤ a * 2 ^ 700 ∧ a < b * 2 ^ 700 := by
  apply cbrtI_ratioSafe band (by decide) (by decide) 700
  · simpa only [Nat.one_mul] using
      Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) lowBound
  · simpa only [Nat.one_mul] using
      (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mpr highBound

theorem cbrt64_roundBand {ln ld un ud low high : Nat}
    (n : Int) (d : Nat) (zeroSign sign : Bool)
    (source : CbrtRatioBand n.natAbs d ln ld un ud)
    (sourceSign : decide (n < 0) = sign)
    (safe : CbrtRatioBand n.natAbs d 1 (2 ^ low) (2 ^ high) 1)
    (lowBound : low ≤ 700) (highBound : high < 700) :
    let output := Float.F64.roundRat n d zeroSign
    CbrtDoubleBand output sign (15 * ln) (16 * ld) (17 * un) (16 * ud) ∧
      (15 * n.natAbs * (Float.F64.toRat output).2 ≤
        16 * (Float.F64.toRat output).1.natAbs * d ∧
       16 * (Float.F64.toRat output).1.natAbs * d ≤
        17 * n.natAbs * (Float.F64.toRat output).2) := by
  let output := Float.F64.roundRat n d zeroSign
  obtain ⟨safeLow, safeHigh⟩ := cbrt64_ratioPowerSafe safe lowBound highBound
  have rounded := cbrtR_f64RoundRatWindow n d zeroSign (-700) 700
    (Int.natAbs_pos.mp source.numerator) source.denominator (by decide) (by decide)
    (by simpa only [show (-700 : Int).toNat = 0 from rfl,
      show (-(-700 : Int)).toNat = 700 from rfl, Nat.pow_zero, Nat.mul_one] using safeLow)
    (by simpa only [show (700 : Int).toNat = 700 from rfl,
      show (-(700 : Int)).toNat = 0 from rfl, Nat.pow_zero, Nat.mul_one] using safeHigh)
  have finite : (Fl.ofF64 output).isfinite = true := by
    rw [cbrtR_ofF64Finite]
    exact rounded.1.1
  have normal : 0 < (Fl.ofF64 output).expField := by
    rw [cbrtR_ofF64Exponent]
    exact rounded.1.2.2.2
  have facts := cbrtI_normalFacts (Fl.ofF64 output) normal finite
  rw [cbrtR_ofF64ToRat] at facts
  have ratio := cbrtI_ratioRounded source facts.2.1 facts.1 rounded.2.1 rounded.2.2
  refine ⟨⟨finite, ?_, normal, ?_, ?_, ?_, ?_, ?_⟩, rounded.2⟩
  · rw [cbrtR_ofF64Zero]
    exact rounded.1.2.1
  · rw [cbrtR_ofF64Signbit, rounded.1.2.2.1, sourceSign]
  · simpa only [cbrtR_ofF64ToRat] using facts.1
  · simpa only [cbrtR_ofF64ToRat] using facts.2.1
  · simpa only [cbrtR_ofF64ToRat] using ratio.lower
  · simpa only [cbrtR_ofF64ToRat] using ratio.upper

theorem cbrt64_mulBand
    {x y : Float.F64} {sx sy : Bool} {xl xd xu xv yl yd yu yv ln ld un ud low high : Nat}
    (left : CbrtDoubleBand x sx xl xd xu xv) (right : CbrtDoubleBand y sy yl yd yu yv)
    (source : CbrtRatioBand ((Float.F64.toRat x).1.natAbs * (Float.F64.toRat y).1.natAbs)
      ((Float.F64.toRat x).2 * (Float.F64.toRat y).2) ln ld un ud)
    (safe : CbrtRatioBand ((Float.F64.toRat x).1.natAbs * (Float.F64.toRat y).1.natAbs)
      ((Float.F64.toRat x).2 * (Float.F64.toRat y).2) 1 (2 ^ low) (2 ^ high) 1)
    (lowBound : low ≤ 700) (highBound : high < 700) :
    let output := Float.F64.mul x y
    CbrtDoubleBand output (sx != sy) (15 * ln) (16 * ld) (17 * un) (16 * ud) ∧
      (15 * ((Float.F64.toRat x).1.natAbs * (Float.F64.toRat y).1.natAbs) *
          (Float.F64.toRat output).2 ≤
        16 * (Float.F64.toRat output).1.natAbs *
          ((Float.F64.toRat x).2 * (Float.F64.toRat y).2) ∧
       16 * (Float.F64.toRat output).1.natAbs *
          ((Float.F64.toRat x).2 * (Float.F64.toRat y).2) ≤
        17 * ((Float.F64.toRat x).1.natAbs * (Float.F64.toRat y).1.natAbs) *
          (Float.F64.toRat output).2) := by
  have leftRatio := cbrt32_doubleRatio left
  have rightRatio := cbrt32_doubleRatio right
  have finiteX : Float.F64.isfinite x = true := by
    simpa only [cbrtR_ofF64Finite] using left.finite
  have finiteY : Float.F64.isfinite y = true := by
    simpa only [cbrtR_ofF64Finite] using right.finite
  have sign := cbrtI_mulSign (Float.F64.toRat x).1 (Float.F64.toRat y).1
    (Int.natAbs_pos.mp leftRatio.numerator) (Int.natAbs_pos.mp rightRatio.numerator)
  rw [cbrt32_doubleNumeratorSign left, cbrt32_doubleNumeratorSign right] at sign
  dsimp only
  rw [cbrtR_f64MulEquation x y finiteX finiteY]
  have h := cbrt64_roundBand ((Float.F64.toRat x).1 * (Float.F64.toRat y).1)
    ((Float.F64.toRat x).2 * (Float.F64.toRat y).2)
    (Float.F64.signbit x != Float.F64.signbit y) (sx != sy)
    (by simpa only [Int.natAbs_mul] using source) sign
    (by simpa only [Int.natAbs_mul] using safe) lowBound highBound
  simpa only [Int.natAbs_mul] using h

end JuliaLean.Proofs.base.special.cbrtArchiveSectionA
