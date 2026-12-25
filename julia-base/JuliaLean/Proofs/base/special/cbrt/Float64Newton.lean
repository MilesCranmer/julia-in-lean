import JuliaLean.Proofs.base.special.cbrt.Float64Approx
import JuliaLean.Proofs.base.special.cbrt.Float64Poly

set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

namespace JuliaLean.Proofs.base.special.cbrtArchiveSectionA

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov

theorem cbrtL_f64DifferenceLower (x y : Float.F64) (lowX lowY bound : Nat)
    (normalX : 0 < Float.F64.exponentField x) (finiteX : Float.F64.isfinite x = true)
    (normalY : 0 < Float.F64.exponentField y) (finiteY : Float.F64.isfinite y = true)
    (lowerX : (Float.F64.toRat x).2 ≤ (Float.F64.toRat x).1.natAbs * 2 ^ lowX)
    (lowerY : (Float.F64.toRat y).2 ≤ (Float.F64.toRat y).1.natAbs * 2 ^ lowY)
    (boundX : lowX + 52 ≤ bound) (boundY : lowY + 52 ≤ bound)
    (nonzero : (Float.F64.toRat x).1 * ((Float.F64.toRat y).2 : Int) -
      (Float.F64.toRat y).1 * ((Float.F64.toRat x).2 : Int) ≠ 0) :
    (Float.F64.toRat x).2 * (Float.F64.toRat y).2 ≤
      ((Float.F64.toRat x).1 * ((Float.F64.toRat y).2 : Int) -
        (Float.F64.toRat y).1 * ((Float.F64.toRat x).2 : Int)).natAbs * 2 ^ bound := by
  obtain ⟨p, pBound, denominatorX⟩ := cbrtL_f64Denominator x lowX normalX finiteX lowerX
  obtain ⟨q, qBound, denominatorY⟩ := cbrtL_f64Denominator y lowY normalY finiteY lowerY
  rw [denominatorX, denominatorY] at nonzero ⊢
  exact cbrtL_differenceLower (Float.F64.toRat x).1 (Float.F64.toRat y).1 p q bound
    (Nat.le_trans pBound boundX) (Nat.le_trans qBound boundY) nonzero

theorem cbrtL_ofF64Neg (x : Float.F64) :
    Fl.ofF64 (Float.F64.neg x) = Fl.neg (Fl.ofF64 x) := by
  simp only [Float.F64.neg, Fl.neg, cbrtR_ofF64Signbit, cbrtR_ofF64Bits]
  split <;> exact cbrtR_ofF64OfBits _

theorem cbrtL_f64NegRat (x : Float.F64) :
    Float.F64.isfinite (Float.F64.neg x) = Float.F64.isfinite x ∧
      Float.F64.toRat (Float.F64.neg x) = (-(Float.F64.toRat x).1, (Float.F64.toRat x).2) ∧
      Float.F64.signbit (Float.F64.neg x) = !Float.F64.signbit x := by
  have rational := cbrtSNegRat (T := .f64) (Fl.ofF64 x : FV .f64)
  have sign := (cbrtSNegParts (T := .f64) (Fl.ofF64 x : FV .f64)).2
  have h1 : (Fl.ofF64 (Float.F64.neg x)).isfinite = (Fl.ofF64 x).isfinite := by
    rw [cbrtL_ofF64Neg]; exact rational.1
  have h2 : (Fl.ofF64 (Float.F64.neg x)).toRat = (-(Fl.ofF64 x).toRat.1, (Fl.ofF64 x).toRat.2) := by
    rw [cbrtL_ofF64Neg]; exact rational.2
  have h3 : (Fl.ofF64 (Float.F64.neg x)).signbit = !(Fl.ofF64 x).signbit := by
    rw [cbrtL_ofF64Neg]; exact sign
  simpa only [cbrtR_ofF64Finite, cbrtR_ofF64ToRat, cbrtR_ofF64Signbit]
    using And.intro h1 (And.intro h2 h3)

theorem cbrtL_f64SubEquation (x y : Float.F64)
    (finiteX : Float.F64.isfinite x = true) (finiteY : Float.F64.isfinite y = true) :
    Float.F64.sub x y =
      Float.F64.roundRat
        ((Float.F64.toRat x).1 * ((Float.F64.toRat y).2 : Int) -
          (Float.F64.toRat y).1 * ((Float.F64.toRat x).2 : Int))
        ((Float.F64.toRat x).2 * (Float.F64.toRat y).2)
        (Float.F64.signbit x && !Float.F64.signbit y) := by
  have negative := cbrtL_f64NegRat y
  have negativeFinite : Float.F64.isfinite (Float.F64.neg y) = true :=
    negative.1.trans finiteY
  simp only [Float.F64.sub, cbrtR_f64FiniteNotNaN x finiteX,
    cbrtR_f64FiniteNotNaN y finiteY, Bool.false_eq_true, ite_false]
  rw [cbrtR_f64AddEquation x (Float.F64.neg y) finiteX negativeFinite,
    negative.2.1, negative.2.2]
  simp only [Int.neg_mul, Int.sub_eq_add_neg]

theorem tailCbrtTinyEncoding (sign : Bool) (q : Nat) (small : q ≤ 2 ^ 52) :
    let y : FV .f64 := Fl.ofBits ((if sign then 2 ^ 63 else 0) + q)
    y.isfinite = true ∧ y.toRat.1.natAbs = q ∧ y.toRat.2 = 2 ^ 1074 := by
  let e := q / 2 ^ 52
  let r := q % 2 ^ 52
  let y : FV .f64 := Fl.ofBits ((if sign then 2 ^ 63 else 0) + q)
  have exponent : e ≤ 1 := by dsimp only [e]; omega
  have fraction : r < 2 ^ 52 := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))
  have decomposition : e * 2 ^ 52 + r = q := Nat.div_add_mod' q _
  have fields := cbrtR_encodingFields (f := double) sign e r
    (by change e < 2048; omega) fraction
  have representation : y =
      (Fl.ofBits ((if sign then 2 ^ (double.eb + double.sb) else 0) + e * 2 ^ double.sb + r) : FV .f64) := by
    apply congrArg Fl.ofBits
    change (if sign then 2 ^ 63 else 0) + q = (if sign then 2 ^ 63 else 0) + e * 2 ^ 52 + r
    rw [Nat.add_assoc, decomposition]
  have field : y.expField = e := by rw [representation]; exact fields.1
  have frac : y.frac = r := by rw [representation]; exact fields.2.1
  have bit : y.signbit = sign := by rw [representation]; exact fields.2.2.1
  have finite : y.isfinite = true := by
    simp only [Fl.isfinite, field, bne_iff_ne]
    change e ≠ 2047
    omega
  have rational : y.toRat =
      ((if sign then -(q : Int) else (q : Int)), 2 ^ 1074) := by
    by_cases below : q < 2 ^ 52
    · have eZero : e = 0 := Nat.div_eq_of_lt below
      have rValue : r = q := Nat.mod_eq_of_lt below
      simp only [Fl.toRat, finite, Bool.not_true, Bool.false_eq_true, ite_false,
        field, frac, bit, eZero, rValue, beq_self_eq_true, ite_true,
        Nat.add_zero]
      rfl
    · have equal : q = 2 ^ 52 := by omega
      have eOne : e = 1 := by
        change q / 2 ^ 52 = 1
        rw [equal, Nat.div_self (Nat.pow_pos (by decide : 0 < 2))]
      have rZero : r = 0 := by
        change q % 2 ^ 52 = 0
        rw [equal, Nat.mod_self]
      simp only [Fl.toRat, finite, Bool.not_true, Bool.false_eq_true, ite_false,
        field, frac, bit, eOne, rZero, equal]
      rfl
  dsimp only
  refine ⟨finite, ?_, ?_⟩
  · rw [rational]
    cases sign <;> simp
  · rw [rational]

theorem tailCbrtTinyPack (sign : Bool) (q : Nat) (small : q ≤ 2 ^ 52) :
    Float.F64.packRounded sign q (-1074) =
      Float.F64.ofBits ((if sign then 2 ^ 63 else 0) + q) := by
  by_cases zero : q = 0
  · subst q
    simp only [Float.F64.packRounded, beq_self_eq_true, ite_true,
      Float.F64.zero, Nat.add_zero]
  · have noCarry : ¬ q ≥ 2 ^ 53 := by omega
    have magnitude : (if q < 2 ^ 52 then q else 1 * 2 ^ 52 + (q - 2 ^ 52)) = q := by
      split <;> omega
    simp only [Float.F64.packRounded, beq_iff_eq, zero, ite_false, noCarry]
    change Float.F64.ofBits ((if sign then 2 ^ 63 else 0) +
      (if q < 2 ^ 52 then q else 1 * 2 ^ 52 + (q - 2 ^ 52))) = _
    rw [magnitude]

theorem tailCbrtF64TinyEncoding (sign : Bool) (q : Nat) (small : q ≤ 2 ^ 52) :
    let y := Float.F64.ofBits ((if sign then 2 ^ 63 else 0) + q)
    Float.F64.isfinite y = true ∧ (Float.F64.toRat y).1.natAbs = q ∧
      (Float.F64.toRat y).2 = 2 ^ 1074 := by
  have h := tailCbrtTinyEncoding sign q small
  dsimp only at h ⊢
  rw [← cbrtR_ofF64Finite, ← cbrtR_ofF64ToRat, cbrtR_ofF64OfBits]
  exact h

theorem tailCbrtF64TinyRound (n : Int) (d : Nat) (zeroSign : Bool)
    (numerator : n ≠ 0) (denominator : 0 < d)
    (tiny : Fl.floorLog2Rat n.natAbs d < -1022) :
    let y := Float.F64.roundRat n d zeroSign
    Float.F64.isfinite y = true ∧ 0 < (Float.F64.toRat y).2 ∧
      (Float.F64.toRat y).1.natAbs * 4 ≤ (Float.F64.toRat y).2 := by
  let e := Fl.floorLog2Rat n.natAbs d
  have nonzeroD : d ≠ 0 := by omega
  have magnitudePositive : 0 < n.natAbs := Int.natAbs_pos.mpr numerator
  have log : Float.F64.floorLog2Rat n.natAbs d = e := rfl
  have noOverflow : ¬ e ≥ 1024 := by dsimp only [e]; omega
  by_cases underflow : e < -1075
  · have rounded : Float.F64.roundRat n d zeroSign =
        Float.F64.zero (decide (n < 0)) := by
      simp only [Float.F64.roundRat, beq_iff_eq, nonzeroD, numerator,
        ite_false, log, noOverflow, underflow, ite_true]
    have zero := tailCbrtF64ZeroFacts (decide (n < 0))
    dsimp only
    simp only [rounded]
    refine ⟨zero.1, zero.2.2, ?_⟩
    simp only [zero.2.1, Int.natAbs_zero, Nat.zero_mul, Nat.zero_le]
  · have selected : max (e - 52) (-1074) = -1074 := by
      dsimp only [e] at *
      omega
    let q := Fl.roundQuotient (n.natAbs * 2 ^ 1074) d
    have quotientBound : q ≤ 2 ^ 52 := by
      have h := cbrtR_scaled_roundQuotient_bound n.natAbs d 51 (-1074)
        denominator (by dsimp only [e] at *; omega)
      change Fl.roundQuotient (n.natAbs * 2 ^ 1074) d ≤ 2 ^ 52 at h
      exact h
    have rounded : Float.F64.roundRat n d zeroSign =
        Float.F64.packRounded (decide (n < 0)) q (-1074) := by
      simp only [Float.F64.roundRat, beq_iff_eq, nonzeroD, numerator,
        ite_false, log, noOverflow, underflow, selected]
      rfl
    rw [tailCbrtTinyPack _ _ quotientBound] at rounded
    have fields := tailCbrtF64TinyEncoding (decide (n < 0)) q quotientBound
    have powerBound : 2 ^ 54 ≤ 2 ^ 1074 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 54 ≤ 1074)
    have productBound : q * 4 ≤ 2 ^ 1074 := by
      have h := Nat.mul_le_mul_right 4 quotientBound
      have boundary : 2 ^ 52 * 4 = 2 ^ 54 := by
        change 2 ^ 52 * 2 ^ 2 = 2 ^ 54
        rw [← Nat.pow_add]
      rw [boundary] at h
      exact Nat.le_trans h powerBound
    dsimp only
    simp only [rounded]
    refine ⟨fields.1, ?_, ?_⟩
    · rw [fields.2.2]
      exact Nat.pow_pos (by decide)
    · rw [fields.2.1, fields.2.2]
      exact productBound

theorem cbrtN_roundPower {low high : Nat}
    (n : Int) (d : Nat) (zeroSign sign : Bool)
    (source : CbrtRatioBand n.natAbs d 1 (2 ^ low) (2 ^ high) 1)
    (sourceSign : decide (n < 0) = sign)
    (lowBound : low ≤ 1000) (highBound : high < 1000) :
    let output := Float.F64.roundRat n d zeroSign
    CbrtDoubleBand output sign 1 (2 ^ (low + 1)) (2 ^ (high + 1)) 1 ∧
      (15 * n.natAbs * (Float.F64.toRat output).2 ≤
        16 * (Float.F64.toRat output).1.natAbs * d ∧
       16 * (Float.F64.toRat output).1.natAbs * d ≤
        17 * n.natAbs * (Float.F64.toRat output).2) := by
  have safe := cbrtI_ratioSafe source (by decide) (by decide) 1000
    (by simpa only [Nat.one_mul] using
      Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) lowBound)
    (by simpa only [Nat.one_mul] using
      (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mpr highBound)
  let output := Float.F64.roundRat n d zeroSign
  have rounded := cbrtR_f64RoundRatWindow n d zeroSign (-1000) 1000
    (Int.natAbs_pos.mp source.numerator) source.denominator (by decide) (by decide)
    (by simpa only [show (-1000 : Int).toNat = 0 from rfl,
      show (-(-1000 : Int)).toNat = 1000 from rfl, Nat.pow_zero, Nat.mul_one] using safe.1)
    (by simpa only [show (1000 : Int).toNat = 1000 from rfl,
      show (-(1000 : Int)).toNat = 0 from rfl, Nat.pow_zero, Nat.mul_one] using safe.2)
  have finite : (Fl.ofF64 output).isfinite = true := by
    rw [cbrtR_ofF64Finite]
    exact rounded.1.1
  have normal : 0 < (Fl.ofF64 output).expField := by
    rw [cbrtR_ofF64Exponent]
    exact rounded.1.2.2.2
  have facts := cbrtI_normalFacts (Fl.ofF64 output) normal finite
  rw [cbrtR_ofF64ToRat] at facts
  have ratio := cbrtI_ratioRounded source facts.2.1 facts.1 rounded.2.1 rounded.2.2
  have precise : CbrtDoubleBand output sign 15 (16 * 2 ^ low) (17 * 2 ^ high) 16 := by
    refine ⟨finite, ?_, normal, ?_, ?_, ?_, ?_, ?_⟩
    · rw [cbrtR_ofF64Zero]
      exact rounded.1.2.1
    · rw [cbrtR_ofF64Signbit, rounded.1.2.2.1, sourceSign]
    · simpa only [cbrtR_ofF64ToRat] using facts.1
    · simpa only [cbrtR_ofF64ToRat] using facts.2.1
    · simpa only [cbrtR_ofF64ToRat, Nat.mul_one] using ratio.lower
    · simpa only [cbrtR_ofF64ToRat, Nat.mul_one] using ratio.upper
  refine ⟨?_, rounded.2⟩
  apply cbrtI_bandWiden precise
  · exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  · decide
  · simp only [Nat.one_mul, Nat.pow_succ]
    omega
  · simp only [Nat.mul_one, Nat.pow_succ]
    omega

theorem cbrtN_sumPower {a b c d low high : Nat}
    (left : CbrtRatioBand a b 1 (2 ^ low) (2 ^ high) 1)
    (right : CbrtRatioBand c d 1 (2 ^ low) (2 ^ high) 1) :
    CbrtRatioBand (a * d + c * b) (b * d) 1 (2 ^ low) (2 ^ (high + 1)) 1 := by
  have raw := cbrtI_ratioAdd left right
  apply cbrtI_ratioWiden raw
  · exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  · decide
  · have h := Nat.mul_le_mul_right (2 ^ low) (Nat.le_add_right (2 ^ low) (2 ^ low))
    simpa only [Nat.one_mul] using h
  · simp only [Nat.one_mul, Nat.mul_one, Nat.pow_succ, Nat.mul_two]
    exact Nat.le_refl _

theorem cbrtN_addPower
    {x y : Float.F64} {sign : Bool} {low high : Nat}
    (left : CbrtDoubleBand x sign 1 (2 ^ low) (2 ^ high) 1)
    (right : CbrtDoubleBand y sign 1 (2 ^ low) (2 ^ high) 1)
    (lowBound : low ≤ 1000) (highBound : high + 1 < 1000) :
    let output := Float.F64.add x y
    CbrtDoubleBand output sign 1 (2 ^ (low + 1)) (2 ^ (high + 2)) 1 ∧
      (15 * ((Float.F64.toRat x).1.natAbs * (Float.F64.toRat y).2 +
        (Float.F64.toRat y).1.natAbs * (Float.F64.toRat x).2) *
          (Float.F64.toRat output).2 ≤
        16 * (Float.F64.toRat output).1.natAbs *
          ((Float.F64.toRat x).2 * (Float.F64.toRat y).2) ∧
       16 * (Float.F64.toRat output).1.natAbs *
          ((Float.F64.toRat x).2 * (Float.F64.toRat y).2) ≤
        17 * ((Float.F64.toRat x).1.natAbs * (Float.F64.toRat y).2 +
          (Float.F64.toRat y).1.natAbs * (Float.F64.toRat x).2) *
          (Float.F64.toRat output).2) := by
  have leftRatio := cbrt32_doubleRatio left
  have rightRatio := cbrt32_doubleRatio right
  have source := cbrtN_sumPower leftRatio rightRatio
  have finiteX : Float.F64.isfinite x = true := by
    simpa only [cbrtR_ofF64Finite] using left.finite
  have finiteY : Float.F64.isfinite y = true := by
    simpa only [cbrtR_ofF64Finite] using right.finite
  have sum := cbrtI_sameSignSum (Float.F64.toRat x).1 (Float.F64.toRat y).1
    (Float.F64.toRat x).2 (Float.F64.toRat y).2 sign
    (Int.natAbs_pos.mp leftRatio.numerator) (Int.natAbs_pos.mp rightRatio.numerator)
    leftRatio.denominator rightRatio.denominator
    (cbrt32_doubleNumeratorSign left) (cbrt32_doubleNumeratorSign right)
  dsimp only
  rw [cbrtR_f64AddEquation x y finiteX finiteY]
  have rounded := cbrtN_roundPower
    ((Float.F64.toRat x).1 * ((Float.F64.toRat y).2 : Int) +
      (Float.F64.toRat y).1 * ((Float.F64.toRat x).2 : Int))
    ((Float.F64.toRat x).2 * (Float.F64.toRat y).2)
    (Float.F64.signbit x && Float.F64.signbit y) sign
    (by simpa only [sum.1] using source) sum.2 lowBound highBound
  simpa only [sum.1, Nat.add_assoc] using rounded

theorem tailCbrtMaskLow30 (n : Nat) (bound : n < 2 ^ 64) :
    Nat.land n 0xffffffffc0000000 = (n / 2 ^ 30) * 2 ^ 30 := by
  let masked := Nat.land n 0xffffffffc0000000
  have high : masked / 2 ^ 30 = n / 2 ^ 30 := by
    change (n &&& 0xffffffffc0000000) / 2 ^ 30 = _
    rw [Nat.and_div_two_pow]
    change n / 2 ^ 30 &&& (2 ^ 34 - 1) = n / 2 ^ 30
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)
  have low : masked % 2 ^ 30 = 0 := by
    change (n &&& 0xffffffffc0000000) % 2 ^ 30 = _
    rw [Nat.and_mod_two_pow]
    change (n % 2 ^ 30 &&& 0) = 0
    exact Nat.and_zero _
  have decomposition := Nat.div_add_mod' masked (2 ^ 30)
  change masked = _
  omega

theorem tailCbrtF64RoundNewtonQuotient
    (n : Int) (d : Nat) (zeroSign : Bool)
    (denominator : 0 < d)
    (lower : -(2 : Int) * (d : Int) ≤ 3 * n)
    (upper : 3 * n ≤ 4 * (d : Int)) :
    let y := Float.F64.roundRat n d zeroSign
    Float.F64.isfinite y = true ∧ 0 < (Float.F64.toRat y).2 ∧
      -(3 : Int) * ((Float.F64.toRat y).2 : Int) ≤
        4 * (Float.F64.toRat y).1 ∧
      2 * (Float.F64.toRat y).1 ≤
        3 * ((Float.F64.toRat y).2 : Int) := by
  by_cases zero : n = 0
  · subst n
    have nonzeroD : d ≠ 0 := by omega
    have rounded : Float.F64.roundRat 0 d zeroSign = Float.F64.zero zeroSign := by
      simp only [Float.F64.roundRat, beq_iff_eq, nonzeroD, ite_false, ite_true]
    have facts := tailCbrtF64ZeroFacts zeroSign
    dsimp only
    simp only [rounded]
    refine ⟨facts.1, facts.2.2, ?_, ?_⟩
    all_goals rw [facts.2.1]; omega
  · let e := Fl.floorLog2Rat n.natAbs d
    by_cases tiny : e < -1022
    · have facts := tailCbrtF64TinyRound n d zeroSign zero denominator tiny
      dsimp only at facts ⊢
      refine ⟨facts.1, facts.2.1, ?_⟩
      have cast := Int.ofNat_le.mpr facts.2.2
      simp only [Int.natCast_mul] at cast
      by_cases negative : (Float.F64.toRat (Float.F64.roundRat n d zeroSign)).1 < 0
      · rw [Int.ofNat_natAbs_of_nonpos (by omega :
          (Float.F64.toRat (Float.F64.roundRat n d zeroSign)).1 ≤ 0)] at cast
        omega
      · rw [Int.natAbs_of_nonneg (by omega :
          0 ≤ (Float.F64.toRat (Float.F64.roundRat n d zeroSign)).1)] at cast
        omega
    · have normalLow : -1022 ≤ e := by omega
      have magnitudePositive : 0 < n.natAbs := Int.natAbs_pos.mpr zero
      have inputLow : d * 2 ^ e.toNat ≤ n.natAbs * 2 ^ (-e).toNat := by
        have h := cbrtR_scaled_numerator_ge n.natAbs d 0 e
          magnitudePositive denominator (by dsimp only [e]; omega)
        simpa only [Nat.pow_zero, Nat.mul_one] using h
      have magnitudeUpper : n.natAbs < d * 2 := by
        have castBound : (n.natAbs : Int) < (d * 2 : Nat) := by
          by_cases negative : n < 0
          · rw [Int.ofNat_natAbs_of_nonpos (by omega : n ≤ 0)]
            simp only [Int.natCast_mul]
            omega
          · rw [Int.natAbs_of_nonneg (by omega : 0 ≤ n)]
            simp only [Int.natCast_mul]
            omega
        exact Int.ofNat_lt.mp castBound
      have inputHigh : n.natAbs * 2 ^ (-(1 : Int)).toNat <
          d * 2 ^ (1 : Int).toNat := by
        rw [show (-(1 : Int)).toNat = 0 from rfl, show (1 : Int).toNat = 1 from rfl,
          Nat.pow_zero, Nat.mul_one, Nat.pow_one]
        exact magnitudeUpper
      have facts := tailCbrtF64RoundSigned n d zeroSign e 1 denominator
        normalLow (by decide) (fun _ => inputLow) (fun _ => inputHigh)
      let y := Float.F64.roundRat n d zeroSign
      let m := (Float.F64.toRat y).1
      let q := (Float.F64.toRat y).2
      have low := tailCbrtSignedLowerTransfer n m d q 3 0 2
        denominator facts.2.1 (by decide)
        (by omega) facts.2.2.1
      have negativeUpper :
          (4096 * (-n) - ((-n).natAbs : Int)) * (q : Int) ≤
            4096 * (-m) * (d : Int) := by
        have h := facts.2.2.2
        change 4096 * m * (d : Int) ≤
          (4096 * n + (n.natAbs : Int)) * (q : Int) at h
        simp only [Int.natAbs_neg, Int.mul_neg, Int.neg_mul,
          Int.sub_mul, Int.add_mul] at h ⊢
        omega
      have high := tailCbrtSignedLowerTransfer (-n) (-m) d q 3 0 4
        denominator facts.2.1 (by decide)
        (by omega) negativeUpper
      dsimp only
      refine ⟨facts.1, facts.2.1, ?_, ?_⟩
      · change -(3 : Int) * (q : Int) ≤ 4 * m
        simp only [Int.natCast_zero, Int.mul_zero,
          Int.zero_sub, Int.mul_assoc] at low
        omega
      · change 2 * m ≤ 3 * (q : Int)
        simp only [Int.natCast_zero, Int.mul_zero,
          Int.zero_sub, Int.mul_neg, Int.neg_mul, Int.mul_assoc] at high
        omega

def cbrtN_orient (sign : Bool) (n : Int) : Int :=
  if sign then -n else n

theorem cbrtN_orientAbs (sign : Bool) (n : Int) :
    (cbrtN_orient sign n).natAbs = n.natAbs := by
  cases sign <;> simp [cbrtN_orient]

theorem cbrtN_orientValue (sign : Bool) (n : Int)
    (sourceSign : decide (n < 0) = sign) :
    cbrtN_orient sign n = (n.natAbs : Int) := by
  cases sign
  · have nonnegative : 0 ≤ n := by
      simp only [decide_eq_false_iff_not] at sourceSign
      omega
    simp only [cbrtN_orient, Bool.false_eq_true, ite_false,
      Int.natAbs_of_nonneg nonnegative]
  · have nonpositive : n ≤ 0 := by
      simp only [decide_eq_true_eq] at sourceSign
      omega
    simp only [cbrtN_orient, ite_true, Int.ofNat_natAbs_of_nonpos nonpositive]

theorem cbrtN_orientSubMul (sign : Bool) (n m : Int) (d q : Nat) :
    cbrtN_orient sign (n * (d : Int) - m * (q : Int)) =
      cbrtN_orient sign n * (d : Int) - cbrtN_orient sign m * (q : Int) := by
  cases sign <;> simp only [cbrtN_orient, Bool.false_eq_true, ite_false, ite_true,
    Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.neg_mul]

theorem cbrtN_orientEnvelope (sign : Bool) (n m : Int) (d q : Nat)
    (lower : (4096 * n - (n.natAbs : Int)) * (q : Int) ≤ 4096 * m * (d : Int))
    (upper : 4096 * m * (d : Int) ≤ (4096 * n + (n.natAbs : Int)) * (q : Int)) :
    (4096 * cbrtN_orient sign n - (n.natAbs : Int)) * (q : Int) ≤
      4096 * cbrtN_orient sign m * (d : Int) ∧
    4096 * cbrtN_orient sign m * (d : Int) ≤
      (4096 * cbrtN_orient sign n + (n.natAbs : Int)) * (q : Int) := by
  cases sign
  · exact ⟨lower, upper⟩
  · simp only [cbrtN_orient, ite_true, Int.mul_neg, Int.neg_mul,
      Int.sub_mul, Int.add_mul, Int.mul_assoc] at lower upper ⊢
    omega

theorem cbrtN_subEnvelope (sign : Bool) (a t d q : Nat) (n m : Int)
    (source : cbrtN_orient sign n = (a : Int) - (t : Int))
    (lower : (4096 * n - (n.natAbs : Int)) * (q : Int) ≤ 4096 * m * (d : Int))
    (upper : 4096 * m * (d : Int) ≤ (4096 * n + (n.natAbs : Int)) * (q : Int)) :
    -17 * (t : Int) * (q : Int) ≤ 16 * cbrtN_orient sign m * (d : Int) ∧
      16 * cbrtN_orient sign m * (d : Int) ≤ 17 * (a : Int) * (q : Int) := by
  have oriented := cbrtN_orientEnvelope sign n m d q lower upper
  rw [source] at oriented
  have absolute : n.natAbs ≤ a + t := by
    rw [← cbrtN_orientAbs sign n, source]
    simpa only [Int.natAbs_natCast] using Int.natAbs_sub_le (a : Int) (t : Int)
  have absoluteCast : (n.natAbs : Int) ≤ (a : Int) + (t : Int) := by omega
  have scaleAbsolute := Int.mul_le_mul_of_nonneg_right absoluteCast
    (show (0 : Int) ≤ (q : Int) by omega)
  have aNonnegative : (0 : Int) ≤ (a : Int) * (q : Int) :=
    Int.mul_nonneg (by omega) (by omega)
  have tNonnegative : (0 : Int) ≤ (t : Int) * (q : Int) :=
    Int.mul_nonneg (by omega) (by omega)
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_assoc] at oriented scaleAbsolute ⊢
  omega

theorem cbrtN_cancel (a b : Int) (d : Nat) (positive : 0 < d)
    (comparison : a * (d : Int) ≤ b * (d : Int)) : a ≤ b := by
  apply Classical.byContradiction
  intro contrary
  have strict : b < a := by omega
  have multiplied := Int.mul_lt_mul_of_pos_right strict (show (0 : Int) < (d : Int) by omega)
  omega

theorem cbrtN_quotientInterval
    (a ad t td q D Dq : Nat) (m : Int)
    (positiveA : 0 < ad) (positiveT : 0 < td)
    (subLower : -17 * (t : Int) * (q : Int) ≤ 16 * m * (td : Int))
    (subUpper : 16 * m * (ad : Int) ≤ 17 * (a : Int) * (q : Int))
    (denominatorT : 225 * t * Dq ≤ 128 * D * td)
    (denominatorA : 15 * a * Dq ≤ 16 * D * ad) :
    -2 * ((q * D : Nat) : Int) ≤ 3 * (m * (Dq : Int)) ∧
      3 * (m * (Dq : Int)) ≤ 4 * ((q * D : Nat) : Int) := by
  have denT : (225 : Int) * (t : Int) * (Dq : Int) ≤
      128 * (D : Int) * (td : Int) := by
    have h := Int.ofNat_le.mpr denominatorT
    simp only [Int.natCast_mul] at h
    omega
  have denA : (15 : Int) * (a : Int) * (Dq : Int) ≤
      16 * (D : Int) * (ad : Int) := by
    have h := Int.ofNat_le.mpr denominatorA
    simp only [Int.natCast_mul] at h
    omega
  have qNonnegative : (0 : Int) ≤ (q : Int) := by omega
  have DqNonnegative : (0 : Int) ≤ (Dq : Int) := by omega
  have DNonnegative : (0 : Int) ≤ (D : Int) := by omega
  refine ⟨?_, ?_⟩
  · have first := Int.mul_le_mul_of_nonneg_right subLower
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 675) DqNonnegative)
    have second := Int.mul_le_mul_of_nonneg_right denT
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 51) qNonnegative)
    have nonnegative : (0 : Int) ≤ (D : Int) * (q : Int) * (td : Int) :=
      Int.mul_nonneg (Int.mul_nonneg DNonnegative qNonnegative) (by omega)
    have scaled : (-7200 * (D : Int) * (q : Int)) * (td : Int) ≤
        (10800 * m * (Dq : Int)) * (td : Int) := by
      calc (-7200 * (D : Int) * (q : Int)) * (td : Int)
          ≤ (-6528 * (D : Int) * (q : Int)) * (td : Int) := by
            have hd : (-6528 * (D : Int) * (q : Int)) * (td : Int) -
                (-7200 * (D : Int) * (q : Int)) * (td : Int) =
                672 * ((D : Int) * (q : Int) * (td : Int)) := by grind
            omega
        _ = -(128 * (D : Int) * (td : Int) * (51 * (q : Int))) := by grind
        _ ≤ -(225 * (t : Int) * (Dq : Int) * (51 * (q : Int))) := Int.neg_le_neg second
        _ = -17 * (t : Int) * (q : Int) * (675 * (Dq : Int)) := by grind
        _ ≤ 16 * m * (td : Int) * (675 * (Dq : Int)) := first
        _ = (10800 * m * (Dq : Int)) * (td : Int) := by grind
    have canceled := cbrtN_cancel (-7200 * (D : Int) * (q : Int))
      (10800 * m * (Dq : Int)) td positiveT scaled
    have h1 : -7200 * (D : Int) * (q : Int) = 3600 * (-2 * ((q * D : Nat) : Int)) := by
      rw [Int.natCast_mul]; grind
    have h2 : 10800 * m * (Dq : Int) = 3600 * (3 * (m * (Dq : Int))) := by grind
    rw [h1, h2] at canceled
    omega
  · have first := Int.mul_le_mul_of_nonneg_right subUpper
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 45) DqNonnegative)
    have second := Int.mul_le_mul_of_nonneg_right denA
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 51) qNonnegative)
    have nonnegative : (0 : Int) ≤ (D : Int) * (q : Int) * (ad : Int) :=
      Int.mul_nonneg (Int.mul_nonneg DNonnegative qNonnegative) (by omega)
    have scaled : (720 * m * (Dq : Int)) * (ad : Int) ≤
        (960 * (D : Int) * (q : Int)) * (ad : Int) := by
      calc (720 * m * (Dq : Int)) * (ad : Int)
          = 16 * m * (ad : Int) * (45 * (Dq : Int)) := by grind
        _ ≤ 17 * (a : Int) * (q : Int) * (45 * (Dq : Int)) := first
        _ = 15 * (a : Int) * (Dq : Int) * (51 * (q : Int)) := by grind
        _ ≤ 16 * (D : Int) * (ad : Int) * (51 * (q : Int)) := second
        _ = (816 * (D : Int) * (q : Int)) * (ad : Int) := by grind
        _ ≤ (960 * (D : Int) * (q : Int)) * (ad : Int) := by
            have hd : (960 * (D : Int) * (q : Int)) * (ad : Int) -
                (816 * (D : Int) * (q : Int)) * (ad : Int) =
                144 * ((D : Int) * (q : Int) * (ad : Int)) := by grind
            omega
    have canceled := cbrtN_cancel (720 * m * (Dq : Int))
      (960 * (D : Int) * (q : Int)) ad positiveA scaled
    have h1 : 720 * m * (Dq : Int) = 240 * (3 * (m * (Dq : Int))) := by grind
    have h2 : 960 * (D : Int) * (q : Int) = 240 * (4 * ((q * D : Nat) : Int)) := by
      rw [Int.natCast_mul]; grind
    rw [h1, h2] at canceled
    omega

theorem cbrtN_denominatorBounds
    (t td w wd a ad D Dq : Nat)
    (positiveT : 0 < td) (positiveW : 0 < wd) (positiveA : 0 < ad)
    (doubleLower : 15 * (t * td + t * td) * wd ≤ 16 * w * (td * td))
    (sumLower : 15 * (w * ad + a * wd) * Dq ≤ 16 * D * (wd * ad)) :
    225 * t * Dq ≤ 128 * D * td ∧ 15 * a * Dq ≤ 16 * D * ad := by
  have doubleScaled : (30 * t * wd) * td ≤ (16 * w * td) * td := by
    have hL : (30 * t * wd) * td = 15 * (t * td + t * td) * wd := by grind
    have hR : (16 * w * td) * td = 16 * w * (td * td) := by grind
    rw [hL, hR]
    exact doubleLower
  have doubleCanceled := Nat.le_of_mul_le_mul_right doubleScaled positiveT
  have doubleBound : 15 * t * wd ≤ 8 * w * td := by
    simp only [Nat.mul_assoc] at doubleCanceled ⊢
    omega
  have leftDropped : 15 * (w * ad) * Dq ≤ 16 * D * (wd * ad) :=
    Nat.le_trans
      (Nat.mul_le_mul_right Dq (Nat.mul_le_mul_left 15 (Nat.le_add_right _ _))) sumLower
  have rightDropped : 15 * (a * wd) * Dq ≤ 16 * D * (wd * ad) :=
    Nat.le_trans
      (Nat.mul_le_mul_right Dq (Nat.mul_le_mul_left 15 (Nat.le_add_left _ _))) sumLower
  have wBound : 15 * w * Dq ≤ 16 * D * wd := by
    apply Nat.le_of_mul_le_mul_right (c := ad) _ positiveA
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using leftDropped
  have aBound : 15 * a * Dq ≤ 16 * D * ad := by
    apply Nat.le_of_mul_le_mul_right (c := wd) _ positiveW
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using rightDropped
  refine ⟨?_, aBound⟩
  have first := Nat.mul_le_mul_right (15 * Dq) doubleBound
  have second := Nat.mul_le_mul_right (8 * td) wBound
  have combined : (225 * t * Dq) * wd ≤ (128 * D * td) * wd := by
    calc (225 * t * Dq) * wd = (15 * t * wd) * (15 * Dq) := by grind
      _ ≤ (8 * w * td) * (15 * Dq) := first
      _ = (15 * w * Dq) * (8 * td) := by grind
      _ ≤ (16 * D * wd) * (8 * td) := second
      _ = (128 * D * td) * wd := by grind
  exact Nat.le_of_mul_le_mul_right combined positiveW

theorem cbrtN_divNumerator (sign : Bool) (n denominator : Int) (d : Nat)
    (denominatorSign : decide (denominator < 0) = sign) :
    (if denominator < 0 then -(n * (d : Int)) else n * (d : Int)) =
      cbrtN_orient sign n * (d : Int) := by
  cases sign
  · have nonnegative : ¬ denominator < 0 := by
      simpa only [decide_eq_false_iff_not] using denominatorSign
    simp only [nonnegative, ite_false, cbrtN_orient, Bool.false_eq_true]
  · have negative : denominator < 0 := by
      simpa only [decide_eq_true_eq] using denominatorSign
    simp only [negative, ite_true, cbrtN_orient, Int.neg_mul]

theorem cbrtN_fmaSource (n r : Int) (d q : Nat)
    (numerator : n ≠ 0) (denominator : 0 < d) (ratioDenominator : 0 < q)
    (ratioLower : -3 * (q : Int) ≤ 4 * r)
    (ratioUpper : 4 * r ≤ 6 * (q : Int)) :
    let result := n * r * (d : Int) + n * ((d * q : Nat) : Int)
    let resultDenominator := d * q * d
    decide (result < 0) = decide (n < 0) ∧
      CbrtRatioBand result.natAbs resultDenominator n.natAbs (4 * d) (5 * n.natAbs) (2 * d) := by
  let factor : Int := r + (q : Int)
  have factorPositive : 0 < factor := by dsimp only [factor]; omega
  have factorAbsolute : (factor.natAbs : Int) = factor := Int.natAbs_of_nonneg (by omega)
  have factorLower : q ≤ 4 * factor.natAbs := by omega
  have factorUpper : 2 * factor.natAbs ≤ 5 * q := by omega
  have denominatorInt : (0 : Int) < (d : Int) := by omega
  have positiveFactor : (0 : Int) < (d : Int) * factor := Int.mul_pos denominatorInt factorPositive
  have expansion : n * r * (d : Int) + n * ((d * q : Nat) : Int) =
      n * ((d : Int) * factor) := by
    dsimp only [factor]
    simp only [Int.natCast_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have magnitude : (n * r * (d : Int) + n * ((d * q : Nat) : Int)).natAbs =
      n.natAbs * d * factor.natAbs := by
    rw [expansion]
    simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_assoc]
  have sign : decide ((n * ((d : Int) * factor)) < 0) = decide (n < 0) := by
    by_cases negative : n < 0
    · have productNegative := Int.mul_neg_of_neg_of_pos negative positiveFactor
      simp only [productNegative, negative, decide_true]
    · have nPositive : 0 < n := by omega
      have productPositive := Int.mul_pos nPositive positiveFactor
      have productNotNegative : ¬ n * ((d : Int) * factor) < 0 := by omega
      simp only [productNotNegative, negative, decide_false]
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [expansion]
    exact sign
  · refine ⟨Nat.mul_pos (Nat.mul_pos denominator ratioDenominator) denominator,
      ?_, ?_, ?_⟩
    · rw [magnitude]
      exact Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr numerator) denominator)
        (Int.natAbs_pos.mpr (by omega))
    · rw [magnitude]
      have scaled := Nat.mul_le_mul_left (n.natAbs * d * d) factorLower
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using scaled
    · rw [magnitude]
      have scaled := Nat.mul_le_mul_left (n.natAbs * d * d) factorUpper
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using scaled

theorem tailCbrtDyadicRelative (mx my p l r : Nat)
    (xl : 2 ^ p ≤ mx) (xu : mx ≤ 2 ^ (p + 1))
    (yl : 2 ^ p ≤ my) (yu : my ≤ 2 ^ (p + 1))
    (order : l ≤ r) (step : r ≤ l + 1) :
    mx * 2 ^ l ≤ 2 * (my * 2 ^ r) ∧
      my * 2 ^ r ≤ 4 * (mx * 2 ^ l) := by
  constructor
  · calc
      mx * 2 ^ l ≤ 2 ^ (p + 1) * 2 ^ l := Nat.mul_le_mul_right _ xu
      _ ≤ 2 ^ (p + 1) * 2 ^ r :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) order)
      _ = 2 * (2 ^ p * 2 ^ r) := by
        simp only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ 2 * (my * 2 ^ r) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ yl)
  · calc
      my * 2 ^ r ≤ 2 ^ (p + 1) * 2 ^ r := Nat.mul_le_mul_right _ yu
      _ ≤ 2 ^ (p + 1) * 2 ^ (l + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) step)
      _ = 4 * (2 ^ p * 2 ^ l) := by
        calc
          _ = (2 * 2) * (2 ^ p * 2 ^ l) := by
            simp only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          _ = _ := rfl
      _ ≤ 4 * (mx * 2 ^ l) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ xl)

theorem tailCbrtExponentRelative {f : Fmt} (x y : Fl f)
    (finiteX : x.isfinite = true) (normalX : 0 < x.expField)
    (finiteY : y.isfinite = true) (normalY : 0 < y.expField)
    (lower : x.expField ≤ y.expField) (upper : y.expField ≤ x.expField + 1) :
    x.toRat.1.natAbs * y.toRat.2 ≤ 2 * y.toRat.1.natAbs * x.toRat.2 ∧
      y.toRat.1.natAbs * x.toRat.2 ≤ 4 * x.toRat.1.natAbs * y.toRat.2 := by
  have xp := cbrtW_normalParts x normalX finiteX
  have yp := cbrtW_normalParts y normalY finiteY
  dsimp only at xp yp
  let kx : Int := (x.expField : Int) - f.bias - f.sb
  let ky : Int := (y.expField : Int) - f.bias - f.sb
  let l := kx.toNat + (-ky).toNat
  let r := ky.toNat + (-kx).toNat
  have xFraction : x.frac < 2 ^ f.sb := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have yFraction : y.frac < 2 ^ f.sb := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have xLow : 2 ^ f.sb ≤ x.frac + 2 ^ f.sb := by omega
  have xHigh : x.frac + 2 ^ f.sb ≤ 2 ^ (f.sb + 1) := by
    rw [Nat.pow_succ]
    omega
  have yLow : 2 ^ f.sb ≤ y.frac + 2 ^ f.sb := by omega
  have yHigh : y.frac + 2 ^ f.sb ≤ 2 ^ (f.sb + 1) := by
    rw [Nat.pow_succ]
    omega
  have order : l ≤ r := by
    have xSplit := Int.toNat_sub_toNat_neg kx
    have ySplit := Int.toNat_sub_toNat_neg ky
    dsimp only [kx, ky, l, r] at xSplit ySplit ⊢
    omega
  have step : r ≤ l + 1 := by
    have xSplit := Int.toNat_sub_toNat_neg kx
    have ySplit := Int.toNat_sub_toNat_neg ky
    dsimp only [kx, ky, l, r] at xSplit ySplit ⊢
    omega
  have relative := tailCbrtDyadicRelative (x.frac + 2 ^ f.sb)
    (y.frac + 2 ^ f.sb) f.sb l r xLow xHigh yLow yHigh order step
  rw [xp.1, xp.2.1, yp.1, yp.2.1]
  simpa only [l, r, kx, ky, Nat.pow_add, Nat.mul_assoc] using relative

private theorem ofBits_toBits_poly {f : Fmt} (n : Nat) :
    (Fl.ofBits n : Fl f).toBits = n % 2 ^ f.width := rfl

theorem tailCbrt64FullBandExponents {x : FV .f64} {sign : Bool}
    (band : CbrtMagnitudeBand x sign 1 (2 ^ 362) (2 ^ 359) 1) :
    661 ≤ x.expField ∧ x.expField ≤ 1382 := by
  have parts := cbrtW_normalParts x band.normal band.finite
  dsimp only at parts
  have fraction : x.frac < 2 ^ 52 := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))
  have floor : Fl.floorLog2Rat x.toRat.1.natAbs x.toRat.2 =
      (x.expField : Int) - 1023 := by
    rw [parts.1, parts.2.1, show (FTy.f64).fmt.sb = 52 from rfl,
      show (FTy.f64).fmt.bias = 1023 from rfl,
      show ((1023 : Nat) : Int) = 1023 from rfl, show ((52 : Nat) : Int) = 52 from rfl]
    have h := cbrtW_dyadicFloor (x.frac + 2 ^ 52) 52
      ((x.expField : Int) - 1023 - 52) (by omega) (by omega)
    rw [show ((52 : Nat) : Int) = 52 from rfl] at h
    simpa only [Int.sub_add_cancel] using h
  have low := cbrtR_exponentGeOfScaled x.toRat.1.natAbs x.toRat.2 0 (-362)
    band.denominator (by
      rw [show (-362 : Int).toNat = 0 from rfl, show (-(-362 : Int)).toNat = 362 from rfl,
        Nat.pow_zero, Nat.mul_one, Nat.mul_one]
      simpa only [Nat.one_mul] using band.lower)
  have powerStep : 2 ^ 359 < 2 ^ 360 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mpr (by decide)
  have strict : x.toRat.1.natAbs < x.toRat.2 * 2 ^ 360 := by
    have upper : x.toRat.1.natAbs ≤ 2 ^ 359 * x.toRat.2 := by
      simpa only [Nat.mul_one] using band.upper
    have step := Nat.mul_lt_mul_of_pos_right powerStep band.denominator
    simpa only [Nat.mul_comm] using Nat.lt_of_le_of_lt upper step
  have high := cbrtR_exponentLtOfScaled x.toRat.1.natAbs x.toRat.2 360
    band.numerator band.denominator (by
      rw [show (-(360 : Int)).toNat = 0 from rfl, show (360 : Int).toNat = 360 from rfl,
        Nat.pow_zero, Nat.mul_one]
      exact strict)
  rw [floor] at low high
  omega

theorem tailCbrt64FullMaskRelative {x : FV .f64} {sign : Bool}
    (band : CbrtMagnitudeBand x sign 1 (2 ^ 362) (2 ^ 359) 1) :
    let output : FV .f64 := Fl.ofBits
      (Nat.land ((x.toBits + 0x80000000) % 2 ^ 64) 0xffffffffc0000000)
    CbrtMagnitudeBand output sign 1 (2 ^ 363) (2 ^ 361) 1 ∧
      x.toRat.1.natAbs * output.toRat.2 ≤ 2 * output.toRat.1.natAbs * x.toRat.2 ∧
      output.toRat.1.natAbs * x.toRat.2 ≤ 4 * x.toRat.1.natAbs * output.toRat.2 := by
  let b := x.toBits
  let raw := b + 2 ^ 31
  let masked := (raw / 2 ^ 30) * 2 ^ 30
  let output : FV .f64 := Fl.ofBits masked
  have bitsBound : b < 2 ^ 64 := x.bits.isLt
  have inputExponent := tailCbrt64FullBandExponents band
  have field : x.expField = b / 2 ^ 52 % 2 ^ 11 := rfl
  rw [field] at inputExponent
  have rawBound : raw < 2 ^ 64 := by dsimp only [raw]; omega
  have maskedLow : b ≤ masked := by dsimp only [masked, raw]; omega
  have maskedHigh : masked ≤ b + 2 ^ 31 := by dsimp only [masked, raw]; omega
  have maskedBound : masked < 2 ^ 64 := by dsimp only [raw] at rawBound; omega
  have outputBits : output.toBits = masked := by
    dsimp only [output]
    rw [ofBits_toBits_poly, show (FTy.f64).fmt.width = 64 from rfl]
    exact Nat.mod_eq_of_lt maskedBound
  have outputField : output.expField = masked / 2 ^ 52 % 2 ^ 11 := by
    simp only [Fl.expField, outputBits]
    rfl
  have fields : 661 ≤ output.expField ∧ output.expField ≤ 1383 ∧
      x.expField ≤ output.expField ∧ output.expField ≤ x.expField + 1 := by
    rw [field, outputField]
    omega
  have finite : output.isfinite = true := by
    simp only [Fl.isfinite, bne_iff_ne]
    change output.expField ≠ 2047
    omega
  have nonzero : output.iszero = false := by
    simp only [Fl.iszero, Fl.magnitude, outputBits, beq_eq_false_iff_ne]
    change masked % 2 ^ 63 ≠ 0
    omega
  have normal : 0 < output.expField := by omega
  have sameSign : output.signbit = x.signbit := by
    simp only [Fl.signbit, outputBits]
    change decide (2 ^ 63 ≤ masked) = decide (2 ^ 63 ≤ b)
    by_cases negative : 2 ^ 63 ≤ b
    · have resultNegative : 2 ^ 63 ≤ masked := by omega
      simp only [negative, resultNegative, decide_true]
    · have resultPositive : ¬ 2 ^ 63 ≤ masked := by omega
      simp only [negative, resultPositive, decide_false]
  have facts := cbrtI_normalFacts output normal finite
  have relative := tailCbrtExponentRelative x output band.finite band.normal finite normal
    fields.2.2.1 fields.2.2.2
  have rounded := cbrtI_ratioRounded (cbrtI_bandRatio band) facts.2.1 facts.1
    (by rw [Nat.one_mul]; exact relative.1)
    (by
      have h := Nat.mul_le_mul_left 2 relative.2
      calc
        2 * output.toRat.1.natAbs * x.toRat.2 ≤
            (2 * 4) * x.toRat.1.natAbs * output.toRat.2 := by
          simpa only [Nat.mul_assoc] using h
        _ = 8 * x.toRat.1.natAbs * output.toRat.2 := rfl)
  have rawBand : CbrtMagnitudeBand output sign 1 (2 * 2 ^ 362) (8 * 2 ^ 359) 2 :=
    ⟨finite, nonzero, normal, sameSign.trans band.signbit, facts.1, facts.2.1,
      rounded.lower, rounded.upper⟩
  have finalBand : CbrtMagnitudeBand output sign 1 (2 ^ 363) (2 ^ 361) 1 := by
    apply cbrtI_bandWiden rawBand
    · exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    · decide
    · rw [Nat.one_mul]
      exact Nat.le_refl _
    · have identity : 8 * 2 ^ 359 = 2 ^ 361 * 2 := by
        rw [show (361 : Nat) = 359 + 2 from rfl, Nat.pow_add]
      simpa only [Nat.mul_one] using Nat.le_of_eq identity
  have sourceBits : Nat.land ((x.toBits + 0x80000000) % 2 ^ 64)
      0xffffffffc0000000 = masked := by
    change Nat.land (raw % 2 ^ 64) 0xffffffffc0000000 = masked
    rw [Nat.mod_eq_of_lt rawBound, tailCbrtMaskLow30 raw rawBound]
  dsimp only
  rw [sourceBits]
  exact ⟨finalBand, relative⟩

theorem tailCbrt64FullBitRound {x : Float.F64} {sign : Bool}
    (band : CbrtDoubleBand x sign 1 (2 ^ 362) (2 ^ 359) 1) :
    let output := MathFuncs.ofBitsU
      (Nat.land ((MathFuncs.bitsOf x + 0x80000000) % 2 ^ 64) 0xffffffffc0000000)
    CbrtDoubleBand output sign 1 (2 ^ 363) (2 ^ 361) 1 ∧
      (Float.F64.toRat x).1.natAbs * (Float.F64.toRat output).2 ≤
        2 * (Float.F64.toRat output).1.natAbs * (Float.F64.toRat x).2 ∧
      (Float.F64.toRat output).1.natAbs * (Float.F64.toRat x).2 ≤
        4 * (Float.F64.toRat x).1.natAbs * (Float.F64.toRat output).2 := by
  let fx : FV .f64 := Fl.ofF64 x
  have h := tailCbrt64FullMaskRelative (x := fx) band
  dsimp only at h ⊢
  let m := Nat.land ((MathFuncs.bitsOf x + 0x80000000) % 2 ^ 64) 0xffffffffc0000000
  have hm_lt : m < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_right
    (by change 18446744072635809792 < 18446744073709551616; omega)
  have hbits_x : fx.toBits = MathFuncs.bitsOf x := cbrtR_ofF64Bits x
  have hout : MathFuncs.ofBitsU m = Float.F64.ofBits m := by
    unfold MathFuncs.ofBitsU
    rw [Nat.mod_eq_of_lt hm_lt]
  have hfl : (Fl.ofBits m : FV .f64) = (Fl.ofF64 (MathFuncs.ofBitsU m) : FV .f64) := by
    rw [hout, cbrtR_ofF64OfBits]
  rw [hbits_x] at h
  change CbrtMagnitudeBand (Fl.ofBits m : FV .f64) sign 1 (2 ^ 363) (2 ^ 361) 1 ∧
    fx.toRat.1.natAbs * (Fl.ofBits m : FV .f64).toRat.2 ≤
      2 * (Fl.ofBits m : FV .f64).toRat.1.natAbs * fx.toRat.2 ∧
    (Fl.ofBits m : FV .f64).toRat.1.natAbs * fx.toRat.2 ≤
      4 * fx.toRat.1.natAbs * (Fl.ofBits m : FV .f64).toRat.2 at h
  rw [hfl] at h
  obtain ⟨hband, hrel1, hrel2⟩ := h
  refine ⟨hband, ?_, ?_⟩
  · simpa only [cbrtR_ofF64ToRat] using
      (show (Fl.ofF64 x).toRat.1.natAbs * (Fl.ofF64 (MathFuncs.ofBitsU m)).toRat.2 ≤
        2 * (Fl.ofF64 (MathFuncs.ofBitsU m)).toRat.1.natAbs * (Fl.ofF64 x).toRat.2 from hrel1)
  · simpa only [cbrtR_ofF64ToRat] using
      (show (Fl.ofF64 (MathFuncs.ofBitsU m)).toRat.1.natAbs * (Fl.ofF64 x).toRat.2 ≤
        4 * (Fl.ofF64 x).toRat.1.natAbs * (Fl.ofF64 (MathFuncs.ofBitsU m)).toRat.2 from hrel2)

def cbrtN_preMask (x t : FV .f64) : Float.F64 :=
  cbrtN_polynomial (FP.to64 t)
    (Float.F64.mul (Float.F64.mul (FP.to64 t) (FP.to64 t))
      (Float.F64.div (FP.to64 t) (FP.to64 x)))

theorem cbrtF64_subBounds
    {a estimate : Float.F64} {sign : Bool}
    (aBand : CbrtDoubleBand a sign 1 (2 ^ 401) (2 ^ 364) 1)
    (estimateBand : CbrtDoubleBand estimate sign 1 (2 ^ 363) (2 ^ 361) 1) :
    let difference := Float.F64.sub a estimate
    Float.F64.isfinite difference = true ∧ 0 < (Float.F64.toRat difference).2 ∧
      -17 * ((Float.F64.toRat estimate).1.natAbs : Int) *
          ((Float.F64.toRat difference).2 : Int) ≤
        16 * cbrtN_orient sign (Float.F64.toRat difference).1 *
          ((Float.F64.toRat estimate).2 : Int) ∧
      16 * cbrtN_orient sign (Float.F64.toRat difference).1 *
          ((Float.F64.toRat a).2 : Int) ≤
        17 * ((Float.F64.toRat a).1.natAbs : Int) *
          ((Float.F64.toRat difference).2 : Int) := by
  let A := (Float.F64.toRat a).1.natAbs
  let ad := (Float.F64.toRat a).2
  let T := (Float.F64.toRat estimate).1.natAbs
  let td := (Float.F64.toRat estimate).2
  let n := (Float.F64.toRat a).1 * (td : Int) -
    (Float.F64.toRat estimate).1 * (ad : Int)
  let d := ad * td
  let difference := Float.F64.sub a estimate
  have aValue := cbrt32_doubleRatio aBand
  have estimateValue := cbrt32_doubleRatio estimateBand
  have aFinite : Float.F64.isfinite a = true := by
    simpa only [cbrtR_ofF64Finite] using aBand.finite
  have estimateFinite : Float.F64.isfinite estimate = true := by
    simpa only [cbrtR_ofF64Finite] using estimateBand.finite
  have aNormal : 0 < Float.F64.exponentField a := by
    simpa only [cbrtR_ofF64Exponent] using aBand.normal
  have estimateNormal : 0 < Float.F64.exponentField estimate := by
    simpa only [cbrtR_ofF64Exponent] using estimateBand.normal
  have denominator : 0 < d := Nat.mul_pos aValue.denominator estimateValue.denominator
  have lower : n ≠ 0 → d ≤ n.natAbs * 2 ^ 453 := by
    intro nonzero
    apply cbrtL_f64DifferenceLower a estimate 401 363 453 aNormal aFinite
      estimateNormal estimateFinite
    · simpa only [Nat.one_mul] using aValue.lower
    · simpa only [Nat.one_mul] using estimateValue.lower
    · decide
    · decide
    · exact nonzero
  have absolute : n.natAbs ≤ A * td + T * ad := by
    have h := Int.natAbs_sub_le ((Float.F64.toRat a).1 * (td : Int))
      ((Float.F64.toRat estimate).1 * (ad : Int))
    simpa only [n, A, T, Int.natAbs_mul, Int.natAbs_natCast] using h
  have estimateUpper : T ≤ 2 ^ 364 * td := by
    have enlarged : 2 ^ 361 * td ≤ 2 ^ 364 * td :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide : 361 ≤ 364))
    exact Nat.le_trans (by simpa only [Nat.mul_one] using estimateValue.upper) enlarged
  have sumUpper : A * td + T * ad ≤ 2 ^ 365 * d := by
    have first : A * td ≤ 2 ^ 364 * ad * td := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_right td aValue.upper
    have second : T * ad ≤ 2 ^ 364 * td * ad := Nat.mul_le_mul_right ad estimateUpper
    have combined := Nat.add_le_add first second
    have hR : 2 ^ 364 * ad * td + 2 ^ 364 * td * ad = 2 ^ 365 * d := by
      rw [Nat.pow_succ]; dsimp only [d]; grind
    exact hR ▸ combined
  have upper : n.natAbs < d * 2 ^ 366 := by
    have strict : 2 ^ 365 * d < 2 ^ 366 * d :=
      Nat.mul_lt_mul_of_pos_right
        ((Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mpr (by decide : 365 < 366))
        denominator
    have h := Nat.lt_of_le_of_lt (Nat.le_trans absolute sumUpper) strict
    simpa only [Nat.mul_comm] using h
  have rounded := tailCbrtF64RoundSigned n d
    (Float.F64.signbit a && !Float.F64.signbit estimate) (-453) 366 denominator
    (by decide) (by decide)
    (by intro nonzero; simpa only [show (-453 : Int).toNat = 0 from rfl,
      show (-(-453 : Int)).toNat = 453 from rfl, Nat.pow_zero, Nat.mul_one] using lower nonzero)
    (by intro nonzero; simpa only [show (366 : Int).toNat = 366 from rfl,
      show (-(366 : Int)).toNat = 0 from rfl, Nat.pow_zero, Nat.mul_one] using upper)
  have equation : difference = Float.F64.roundRat n d
      (Float.F64.signbit a && !Float.F64.signbit estimate) :=
    cbrtL_f64SubEquation a estimate aFinite estimateFinite
  rw [← equation] at rounded
  have source : cbrtN_orient sign n = ((A * td : Nat) : Int) - ((T * ad : Nat) : Int) := by
    rw [cbrtN_orientSubMul,
      cbrtN_orientValue sign _ (cbrt32_doubleNumeratorSign aBand),
      cbrtN_orientValue sign _ (cbrt32_doubleNumeratorSign estimateBand)]
    simp only [Int.natCast_mul]
    rfl
  have envelope := cbrtN_subEnvelope sign (A * td) (T * ad) d
    (Float.F64.toRat difference).2 n (Float.F64.toRat difference).1
    source rounded.2.2.1 rounded.2.2.2
  dsimp only
  refine ⟨rounded.1, rounded.2.1, ?_, ?_⟩
  · apply cbrtN_cancel _ _ ad aValue.denominator
    simpa only [d, Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      using envelope.1
  · apply cbrtN_cancel _ _ td estimateValue.denominator
    simpa only [d, Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      using envelope.2

theorem cbrtF64_newtonRatio
    {a estimate : Float.F64} {sign : Bool}
    (aBand : CbrtDoubleBand a sign 1 (2 ^ 401) (2 ^ 364) 1)
    (estimateBand : CbrtDoubleBand estimate sign 1 (2 ^ 363) (2 ^ 361) 1) :
    let w := Float.F64.add estimate estimate
    let denominator := Float.F64.add w a
    let difference := Float.F64.sub a estimate
    let ratio := Float.F64.div difference denominator
    Float.F64.isfinite ratio = true ∧ 0 < (Float.F64.toRat ratio).2 ∧
      -3 * ((Float.F64.toRat ratio).2 : Int) ≤ 4 * (Float.F64.toRat ratio).1 ∧
      2 * (Float.F64.toRat ratio).1 ≤ 3 * ((Float.F64.toRat ratio).2 : Int) := by
  let w := Float.F64.add estimate estimate
  let denominator := Float.F64.add w a
  let difference := Float.F64.sub a estimate
  let ratio := Float.F64.div difference denominator
  have wRounded := cbrtN_addPower estimateBand estimateBand (by decide) (by decide)
  have wBand : CbrtDoubleBand w sign 1 (2 ^ 364) (2 ^ 363) 1 := wRounded.1
  have wWide := cbrt32_powerBandWiden wBand
    (by decide : 364 ≤ 401) (by decide : 363 ≤ 364)
  have denominatorRounded := cbrtN_addPower wWide aBand (by decide) (by decide)
  have denominatorBand : CbrtDoubleBand denominator sign 1 (2 ^ 402) (2 ^ 366) 1 :=
    denominatorRounded.1
  have aValue := cbrt32_doubleRatio aBand
  have estimateValue := cbrt32_doubleRatio estimateBand
  have wValue := cbrt32_doubleRatio wBand
  have denominatorValue := cbrt32_doubleRatio denominatorBand
  have denominatorBounds := cbrtN_denominatorBounds
    (Float.F64.toRat estimate).1.natAbs (Float.F64.toRat estimate).2
    (Float.F64.toRat w).1.natAbs (Float.F64.toRat w).2
    (Float.F64.toRat a).1.natAbs (Float.F64.toRat a).2
    (Float.F64.toRat denominator).1.natAbs (Float.F64.toRat denominator).2
    estimateValue.denominator wValue.denominator aValue.denominator
    wRounded.2.1 denominatorRounded.2.1
  have differenceBounds := cbrtF64_subBounds aBand estimateBand
  let numerator := cbrtN_orient sign (Float.F64.toRat difference).1 *
    ((Float.F64.toRat denominator).2 : Int)
  let denominatorValueNat := (Float.F64.toRat difference).2 *
    (Float.F64.toRat denominator).1.natAbs
  have exactBounds := cbrtN_quotientInterval
    (Float.F64.toRat a).1.natAbs (Float.F64.toRat a).2
    (Float.F64.toRat estimate).1.natAbs (Float.F64.toRat estimate).2
    (Float.F64.toRat difference).2 (Float.F64.toRat denominator).1.natAbs
    (Float.F64.toRat denominator).2 (cbrtN_orient sign (Float.F64.toRat difference).1)
    aValue.denominator estimateValue.denominator differenceBounds.2.2.1
    differenceBounds.2.2.2 denominatorBounds.1 denominatorBounds.2
  have denominatorPositive : 0 < denominatorValueNat :=
    Nat.mul_pos differenceBounds.2.1 denominatorValue.numerator
  have rounded := tailCbrtF64RoundNewtonQuotient numerator denominatorValueNat
    (Float.F64.signbit difference != Float.F64.signbit denominator)
    denominatorPositive exactBounds.1 exactBounds.2
  have denominatorFinite : Float.F64.isfinite denominator = true := by
    simpa only [cbrtR_ofF64Finite] using denominatorBand.finite
  have denominatorNonzero : Float.F64.iszero denominator = false := by
    simpa only [cbrtR_ofF64Zero] using denominatorBand.nonzero
  have equation : ratio = Float.F64.roundRat numerator denominatorValueNat
      (Float.F64.signbit difference != Float.F64.signbit denominator) := by
    dsimp only [ratio]
    rw [cbrtR_f64DivEquation difference denominator differenceBounds.1
      denominatorFinite denominatorNonzero]
    rw [cbrtN_divNumerator sign _ _ _ (cbrt32_doubleNumeratorSign denominatorBand)]
  rw [← equation] at rounded
  exact rounded

theorem cbrtF64_finalFma
    {estimate ratio : Float.F64} {sign : Bool}
    (estimateBand : CbrtDoubleBand estimate sign 1 (2 ^ 363) (2 ^ 361) 1)
    (ratioFinite : Float.F64.isfinite ratio = true)
    (ratioDenominator : 0 < (Float.F64.toRat ratio).2)
    (ratioLower : -3 * ((Float.F64.toRat ratio).2 : Int) ≤
      4 * (Float.F64.toRat ratio).1)
    (ratioUpper : 4 * (Float.F64.toRat ratio).1 ≤
      6 * ((Float.F64.toRat ratio).2 : Int)) :
    Float.F64.isfinite (Float.F64.muladd estimate ratio estimate) = true ∧
      Float.F64.iszero (Float.F64.muladd estimate ratio estimate) = false ∧
      Float.F64.signbit (Float.F64.muladd estimate ratio estimate) = sign := by
  let n := (Float.F64.toRat estimate).1
  let d := (Float.F64.toRat estimate).2
  let r := (Float.F64.toRat ratio).1
  let q := (Float.F64.toRat ratio).2
  let outputNumerator := n * r * (d : Int) + n * ((d * q : Nat) : Int)
  let outputDenominator := d * q * d
  have estimateValue := cbrt32_doubleRatio estimateBand
  have source := cbrtN_fmaSource n r d q (Int.natAbs_pos.mp estimateValue.numerator)
    estimateValue.denominator ratioDenominator ratioLower ratioUpper
  change decide (outputNumerator < 0) = decide (n < 0) ∧
    CbrtRatioBand outputNumerator.natAbs outputDenominator n.natAbs (4 * d)
      (5 * n.natAbs) (2 * d) at source
  have sourceSign : decide (outputNumerator < 0) = sign :=
    source.1.trans (cbrt32_doubleNumeratorSign estimateBand)
  have power365 : 4 * 2 ^ 363 = 2 ^ 365 := by
    change 2 ^ 2 * 2 ^ 363 = 2 ^ 365
    rw [← Nat.pow_add]
  have power364 : 8 * 2 ^ 361 = 2 ^ 364 := by
    change 2 ^ 3 * 2 ^ 361 = 2 ^ 364
    rw [← Nat.pow_add]
  have sourcePower : CbrtRatioBand outputNumerator.natAbs outputDenominator
      1 (2 ^ 365) (2 ^ 364) 1 := by
    apply cbrtI_ratioWiden source.2
      (Nat.mul_pos (by decide) estimateValue.denominator)
      (Nat.mul_pos (by decide) estimateValue.denominator)
    · have h := Nat.mul_le_mul_left 4 estimateValue.lower
      simp only [Nat.one_mul] at h
      change 4 * d ≤ 4 * (n.natAbs * 2 ^ 363) at h
      simpa only [Nat.one_mul, ← power365, Nat.mul_assoc, Nat.mul_comm,
        Nat.mul_left_comm] using h
    · have h := Nat.mul_le_mul_left 5 estimateValue.upper
      simp only [Nat.mul_one] at h
      change 5 * n.natAbs ≤ 5 * (2 ^ 361 * d) at h
      have enlarge : 5 * (2 ^ 361 * d) ≤ 16 * (2 ^ 361 * d) :=
        Nat.mul_le_mul_right _ (by decide)
      have result := Nat.le_trans h enlarge
      calc
        (5 * n.natAbs) * 1 = 5 * n.natAbs := Nat.mul_one _
        _ ≤ 16 * (2 ^ 361 * d) := result
        _ = 2 ^ 364 * (2 * d) := by
          rw [← power364]
          change (8 * 2) * (2 ^ 361 * d) = (8 * 2 ^ 361) * (2 * d)
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have safe := cbrt32_ratioPowerSafe sourcePower (by decide) (by decide)
  have estimateFinite : Float.F64.isfinite estimate = true := by
    simpa only [cbrtR_ofF64Finite] using estimateBand.finite
  rw [cbrtR_f64MuladdEquation estimate ratio estimate estimateFinite ratioFinite estimateFinite]
  have rounded := cbrt32_roundBand outputNumerator outputDenominator
    ((Float.F64.signbit estimate != Float.F64.signbit ratio) && Float.F64.signbit estimate)
    sign sourcePower sourceSign (Nat.pow_pos (by decide)) (by decide) safe.1 safe.2
  refine ⟨?_, ?_, ?_⟩
  · simpa only [cbrtR_ofF64Finite] using rounded.finite
  · simpa only [cbrtR_ofF64Zero] using rounded.nonzero
  · simpa only [cbrtR_ofF64Signbit] using rounded.signbit

theorem cbrtF64_squareWide {estimate : Float.F64} {sign : Bool}
    (band : CbrtDoubleBand estimate sign 1 (2 ^ 363) (2 ^ 361) 1) :
    let square := Float.F64.mul estimate estimate
    CbrtDoubleBand square false 1 (2 ^ 727) (2 ^ 723) 1 ∧
      (15 * ((Float.F64.toRat estimate).1.natAbs * (Float.F64.toRat estimate).1.natAbs) *
          (Float.F64.toRat square).2 ≤
        16 * (Float.F64.toRat square).1.natAbs *
          ((Float.F64.toRat estimate).2 * (Float.F64.toRat estimate).2) ∧
       16 * (Float.F64.toRat square).1.natAbs *
          ((Float.F64.toRat estimate).2 * (Float.F64.toRat estimate).2) ≤
        17 * ((Float.F64.toRat estimate).1.natAbs * (Float.F64.toRat estimate).1.natAbs) *
          (Float.F64.toRat square).2) := by
  have ratio := cbrt32_doubleRatio band
  have source := cbrtI_ratioMul ratio ratio
  simp only [Nat.one_mul, Nat.mul_one, ← Nat.pow_add] at source
  have signProof := cbrtI_mulSign (Float.F64.toRat estimate).1 (Float.F64.toRat estimate).1
    (Int.natAbs_pos.mp ratio.numerator) (Int.natAbs_pos.mp ratio.numerator)
  rw [bne_self_eq_false] at signProof
  have finite : Float.F64.isfinite estimate = true := by
    simpa only [cbrtR_ofF64Finite] using band.finite
  dsimp only
  rw [cbrtR_f64MulEquation estimate estimate finite finite]
  have rounded := cbrtN_roundPower
    ((Float.F64.toRat estimate).1 * (Float.F64.toRat estimate).1)
    ((Float.F64.toRat estimate).2 * (Float.F64.toRat estimate).2)
    (Float.F64.signbit estimate != Float.F64.signbit estimate) false
    (by simpa only [Int.natAbs_mul] using source) signProof (by decide) (by decide)
  simpa only [Int.natAbs_mul] using rounded

theorem cbrtF64_squareCorrelation
    {b d m n u v : Nat}
    (seedNumerator : 0 < b) (seedDenominator : 0 < d)
    (estimate : CbrtRatioBand m n b (16 * d) (2 ^ 18 * b) d)
    (squareNumerator : 0 < u) (squareDenominator : 0 < v)
    (roundLow : 15 * (m * m) * v ≤ 16 * u * (n * n))
    (roundHigh : 16 * u * (n * n) ≤ 17 * (m * m) * v) :
    CbrtRatioBand u v (b * b) (512 * (d * d)) (2 ^ 37 * (b * b)) (d * d) := by
  have source := cbrtI_ratioMul estimate estimate
  have lowDenominator : (16 * d) * (16 * d) = 256 * (d * d) := by
    change (16 * d) * (16 * d) = (16 * 16) * (d * d)
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have highNumerator : (2 ^ 18 * b) * (2 ^ 18 * b) = 2 ^ 36 * (b * b) := by
    have power : 2 ^ 18 * 2 ^ 18 = 2 ^ 36 := by rw [← Nat.pow_add]
    rw [← power]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [lowDenominator, highNumerator] at source
  have halfLow : 1 * (m * m) * v ≤ 2 * u * (n * n) := by
    simp only [Nat.one_mul, Nat.mul_assoc] at roundLow ⊢
    omega
  have doubleHigh : 2 * u * (n * n) ≤ 4 * (m * m) * v := by
    simp only [Nat.mul_assoc] at roundHigh ⊢
    omega
  have rounded := cbrtI_ratioRounded source squareNumerator squareDenominator halfLow doubleHigh
  apply cbrtI_ratioWiden rounded
  · exact Nat.mul_pos (by decide)
      (Nat.mul_pos (by decide) (Nat.mul_pos seedDenominator seedDenominator))
  · exact Nat.mul_pos (by decide) (Nat.mul_pos seedDenominator seedDenominator)
  · have doubled : 2 * (256 * (d * d)) = 512 * (d * d) := by omega
    simp only [Nat.one_mul, doubled]
    exact Nat.le_refl _
  · have power : 2 ^ 37 = 2 ^ 36 * 2 := Nat.pow_succ 2 36
    apply Nat.le_of_eq
    rw [power]
    change (2 * 2) * (2 ^ 36 * (b * b)) * (d * d) =
      ((2 ^ 36 * 2) * (b * b)) * (2 * (d * d))
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem cbrtF64_divisionCorrelation
    {b d a c u v : Nat}
    (seedNumerator : 0 < b) (seedDenominator : 0 < d)
    (inputNumerator : 0 < a) (inputDenominator : 0 < c)
    (initial : CbrtRatioBand ((b * b) * (b * c)) ((d * d) * (d * a)) 1 32 16 1)
    (square : CbrtRatioBand u v (b * b) (512 * (d * d)) (2 ^ 37 * (b * b)) (d * d)) :
    CbrtRatioBand (a * v) (c * u) b (2 ^ 41 * d) (2 ^ 14 * b) d := by
  have input : CbrtRatioBand a c ((b * b) * b) (16 * ((d * d) * d))
      (32 * ((b * b) * b)) ((d * d) * d) := by
    refine ⟨inputDenominator, inputNumerator, ?_, ?_⟩
    · simpa only [Nat.mul_one, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        using initial.upper
    · simpa only [Nat.one_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        using initial.lower
  have quotient := cbrtI_ratioDiv input square
  apply cbrtI_ratioWiden quotient
  · exact Nat.mul_pos
      (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos seedDenominator seedDenominator) seedDenominator))
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos seedNumerator seedNumerator))
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos seedDenominator seedDenominator) seedDenominator)
      (Nat.mul_pos seedNumerator seedNumerator)
  · have power : 2 ^ 41 = 16 * 2 ^ 37 := by
      change 2 ^ 41 = 2 ^ 4 * 2 ^ 37
      rw [← Nat.pow_add]
    apply Nat.le_of_eq
    rw [power]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  · have power : 2 ^ 14 = 32 * 512 := by decide
    apply Nat.le_of_eq
    rw [power]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem cbrtF64_finalNewton
    {x seed estimate : Float.F64} {sign : Bool}
    (inputFinite : Float.F64.isfinite x = true)
    (inputDenominator : 0 < (Float.F64.toRat x).2)
    (inputNumerator : 0 < (Float.F64.toRat x).1.natAbs)
    (inputSign : decide ((Float.F64.toRat x).1 < 0) = sign)
    (seedBand : CbrtDoubleBand seed sign 1 (2 ^ 359) (2 ^ 343) 1)
    (initial : CbrtRatioBand
      (((Float.F64.toRat seed).1.natAbs * (Float.F64.toRat seed).1.natAbs) *
        ((Float.F64.toRat seed).1.natAbs * (Float.F64.toRat x).2))
      (((Float.F64.toRat seed).2 * (Float.F64.toRat seed).2) *
        ((Float.F64.toRat seed).2 * (Float.F64.toRat x).1.natAbs)) 1 32 16 1)
    (estimateBand : CbrtDoubleBand estimate sign 1 (2 ^ 363) (2 ^ 361) 1)
    (estimateRelative : CbrtRatioBand (Float.F64.toRat estimate).1.natAbs
      (Float.F64.toRat estimate).2 (Float.F64.toRat seed).1.natAbs
      (16 * (Float.F64.toRat seed).2)
      (2 ^ 18 * (Float.F64.toRat seed).1.natAbs) (Float.F64.toRat seed).2) :
    let square := Float.F64.mul estimate estimate
    let a := Float.F64.div x square
    let w := Float.F64.add estimate estimate
    let ratio := Float.F64.div (Float.F64.sub a estimate) (Float.F64.add w a)
    let output := Float.F64.muladd estimate ratio estimate
    Float.F64.isfinite output = true ∧ Float.F64.iszero output = false ∧
      Float.F64.signbit output = sign := by
  let square := Float.F64.mul estimate estimate
  let a := Float.F64.div x square
  let w := Float.F64.add estimate estimate
  let ratio := Float.F64.div (Float.F64.sub a estimate) (Float.F64.add w a)
  let b := (Float.F64.toRat seed).1.natAbs
  let d := (Float.F64.toRat seed).2
  have seedValue := cbrt32_doubleRatio seedBand
  have squareFacts := cbrtF64_squareWide estimateBand
  have squareValue := cbrt32_doubleRatio squareFacts.1
  have squareRelative := cbrtF64_squareCorrelation seedValue.numerator seedValue.denominator
    estimateRelative squareValue.numerator squareValue.denominator squareFacts.2.1 squareFacts.2.2
  have correlated := cbrtF64_divisionCorrelation seedValue.numerator seedValue.denominator
    inputNumerator inputDenominator initial squareRelative
  have source : CbrtRatioBand
      ((Float.F64.toRat x).1.natAbs * (Float.F64.toRat square).2)
      ((Float.F64.toRat x).2 * (Float.F64.toRat square).1.natAbs)
      1 (2 ^ 400) (2 ^ 357) 1 := by
    apply cbrtI_ratioWiden correlated
      (Nat.mul_pos (Nat.pow_pos (by decide)) seedValue.denominator) seedValue.denominator
    · have bound := Nat.mul_le_mul_left (2 ^ 41) seedValue.lower
      have power : 2 ^ 41 * 2 ^ 359 = 2 ^ 400 := by rw [← Nat.pow_add]
      simpa only [Nat.one_mul, ← power, Nat.mul_assoc, Nat.mul_comm,
        Nat.mul_left_comm] using bound
    · have bound := Nat.mul_le_mul_left (2 ^ 14) seedValue.upper
      have power : 2 ^ 14 * 2 ^ 343 = 2 ^ 357 := by rw [← Nat.pow_add]
      simpa only [Nat.mul_one, ← power, Nat.mul_assoc] using bound
  have squareFinite : Float.F64.isfinite square = true := by
    simpa only [cbrtR_ofF64Finite] using squareFacts.1.finite
  have squareNonzero : Float.F64.iszero square = false := by
    simpa only [cbrtR_ofF64Zero] using squareFacts.1.nonzero
  let numerator := if (Float.F64.toRat square).1 < 0 then
    -((Float.F64.toRat x).1 * ((Float.F64.toRat square).2 : Int))
    else (Float.F64.toRat x).1 * ((Float.F64.toRat square).2 : Int)
  have numeratorSign := cbrtI_divSign (Float.F64.toRat x).1 (Float.F64.toRat square).1
    (Float.F64.toRat square).2 (Int.natAbs_pos.mp inputNumerator)
    (Int.natAbs_pos.mp squareValue.numerator) squareValue.denominator
  rw [inputSign, cbrt32_doubleNumeratorSign squareFacts.1] at numeratorSign
  have signFalse : (sign != false) = sign := by cases sign <;> rfl
  rw [signFalse] at numeratorSign
  have magnitude : numerator.natAbs =
      (Float.F64.toRat x).1.natAbs * (Float.F64.toRat square).2 := by
    dsimp only [numerator]
    split <;> simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
  have aRounded := cbrtN_roundPower numerator
    ((Float.F64.toRat x).2 * (Float.F64.toRat square).1.natAbs)
    (Float.F64.signbit x != Float.F64.signbit square) sign
    (by simpa only [magnitude] using source) numeratorSign (by decide) (by decide)
  have aRaw : CbrtDoubleBand a sign 1 (2 ^ 401) (2 ^ 358) 1 := by
    dsimp only [a]
    rw [cbrtR_f64DivEquation x square inputFinite squareFinite squareNonzero]
    exact aRounded.1
  have aBand : CbrtDoubleBand a sign 1 (2 ^ 401) (2 ^ 364) 1 :=
    cbrt32_powerBandWiden aRaw (by decide : 401 ≤ 401) (by decide : 358 ≤ 364)
  have ratioBounds := cbrtF64_newtonRatio aBand estimateBand
  change Float.F64.isfinite ratio = true ∧ 0 < (Float.F64.toRat ratio).2 ∧
    -3 * ((Float.F64.toRat ratio).2 : Int) ≤ 4 * (Float.F64.toRat ratio).1 ∧
    2 * (Float.F64.toRat ratio).1 ≤ 3 * ((Float.F64.toRat ratio).2 : Int) at ratioBounds
  exact cbrtF64_finalFma estimateBand ratioBounds.1 ratioBounds.2.1 ratioBounds.2.2.1 (by
    have upper := ratioBounds.2.2.2
    dsimp only [ratio, a, w, square] at upper ⊢
    omega)

theorem cbrtF64_maskCorrelation {b d m n u v : Nat}
    (seedDenominator : 0 < d)
    (source : CbrtRatioBand m n b (8 * d) (2 ^ 16 * b) d)
    (outputNumerator : 0 < u) (outputDenominator : 0 < v)
    (lower : m * v ≤ 2 * u * n) (upper : u * n ≤ 4 * m * v) :
    CbrtRatioBand u v b (16 * d) (2 ^ 18 * b) d := by
  have scaledUpper : 2 * u * n ≤ 8 * m * v := by
    have h := Nat.mul_le_mul_left 2 upper
    simp only [Nat.mul_assoc] at h ⊢
    omega
  have rounded := cbrtI_ratioRounded source outputNumerator outputDenominator
    (by rw [Nat.one_mul]; exact lower) scaledUpper
  apply cbrtI_ratioWiden rounded
  · exact Nat.mul_pos (by decide) (Nat.mul_pos (by decide) seedDenominator)
  · exact Nat.mul_pos (by decide) seedDenominator
  · have denominator : 2 * (8 * d) = 16 * d := by omega
    simp only [Nat.one_mul, denominator]
    exact Nat.le_refl _
  · have power : 2 ^ 18 = 2 ^ 16 * 4 := by
      change 2 ^ 18 = 2 ^ 16 * 2 ^ 2
      rw [← Nat.pow_add]
    apply Nat.le_of_eq
    rw [power]
    change (4 * 2) * (2 ^ 16 * b) * d = ((2 ^ 16 * 4) * b) * (2 * d)
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem cbrtF64_improveFromPreMask
    {x seed : FV .f64}
    (finite : x.isfinite = true) (nonzero : x.iszero = false)
    (seedBand : CbrtMagnitudeBand seed x.signbit 1 (2 ^ 359) (2 ^ 343) 1)
    (initial : CbrtRatioBand
      ((seed.toRat.1.natAbs * seed.toRat.1.natAbs) *
        (seed.toRat.1.natAbs * x.toRat.2))
      ((seed.toRat.2 * seed.toRat.2) *
        (seed.toRat.2 * x.toRat.1.natAbs)) 1 32 16 1)
    (preMask : CbrtDoubleBand (cbrtN_preMask x seed) x.signbit
      1 (2 ^ 362) (2 ^ 359) 1)
    (preRelative : CbrtRatioBand (Float.F64.toRat (cbrtN_preMask x seed)).1.natAbs
      (Float.F64.toRat (cbrtN_preMask x seed)).2 seed.toRat.1.natAbs
      (8 * seed.toRat.2) (2 ^ 16 * seed.toRat.1.natAbs) seed.toRat.2) :
    (JuliaLean.base.special.cbrt.improveCbrt64 x seed).isfinite = true ∧
      (JuliaLean.base.special.cbrt.improveCbrt64 x seed).iszero = false ∧
      (JuliaLean.base.special.cbrt.improveCbrt64 x seed).signbit = x.signbit := by
  let estimate := MathFuncs.ofBitsU
    (Nat.land ((MathFuncs.bitsOf (cbrtN_preMask x seed) + 0x80000000) % 2 ^ 64)
      0xffffffffc0000000)
  let sharedX := FP.to64 x
  let square := Float.F64.mul estimate estimate
  let a := Float.F64.div sharedX square
  let w := Float.F64.add estimate estimate
  let ratio := Float.F64.div (Float.F64.sub a estimate) (Float.F64.add w a)
  let output := Float.F64.muladd estimate ratio estimate
  have facts := cbrtW_finiteNonzeroFacts x finite nonzero
  have sharedFinite : Float.F64.isfinite sharedX = true := by
    rw [← cbrtR_ofF64Finite]
    exact (congrArg Fl.isfinite (cbrtW_ofToF64 x)).trans finite
  have sharedSeed := cbrt64_sharedBand seedBand
  have sharedInitial : CbrtRatioBand
      (((Float.F64.toRat (FP.to64 seed)).1.natAbs * (Float.F64.toRat (FP.to64 seed)).1.natAbs) *
        ((Float.F64.toRat (FP.to64 seed)).1.natAbs * (Float.F64.toRat sharedX).2))
      (((Float.F64.toRat (FP.to64 seed)).2 * (Float.F64.toRat (FP.to64 seed)).2) *
        ((Float.F64.toRat (FP.to64 seed)).2 * (Float.F64.toRat sharedX).1.natAbs)) 1 32 16 1 := by
    simpa only [sharedX, cbrtF64_to64Rat] using initial
  have masked := tailCbrt64FullBitRound preMask
  have maskRatio := cbrt32_doubleRatio masked.1
  have relative := cbrtF64_maskCorrelation seedBand.denominator preRelative
    maskRatio.numerator maskRatio.denominator masked.2.1 masked.2.2
  have sharedRelative : CbrtRatioBand (Float.F64.toRat estimate).1.natAbs
      (Float.F64.toRat estimate).2 (Float.F64.toRat (FP.to64 seed)).1.natAbs
      (16 * (Float.F64.toRat (FP.to64 seed)).2)
      (2 ^ 18 * (Float.F64.toRat (FP.to64 seed)).1.natAbs) (Float.F64.toRat (FP.to64 seed)).2 := by
    simpa only [cbrtF64_to64Rat] using relative
  have final := cbrtF64_finalNewton sharedFinite
    (by simpa only [sharedX, cbrtF64_to64Rat] using facts.1)
    (by simpa only [sharedX, cbrtF64_to64Rat] using facts.2.1)
    (by simpa only [sharedX, cbrtF64_to64Rat] using facts.2.2)
    sharedSeed sharedInitial masked.1 sharedRelative
  change (Fl.ofF64 output).isfinite = true ∧ (Fl.ofF64 output).iszero = false ∧
    (Fl.ofF64 output).signbit = x.signbit
  simpa only [cbrtR_ofF64Finite, cbrtR_ofF64Zero, cbrtR_ofF64Signbit] using final

theorem cbrt64_finiteFull (x : FV .f64)
    (finite : x.isfinite = true) (nonzero : x.iszero = false) :
    ∃ y : FV .f64,
      JuliaLean.base.special.cbrt.cbrt (.f64 x) = .f64 y ∧
      y.isfinite = true ∧ y.iszero = false ∧ y.signbit = x.signbit := by
  obtain ⟨seed, approximate, seedBand, exactRatio⟩ := cbrtF64_approxFull x finite nonzero
  let r := Float.F64.mul (Float.F64.mul (FP.to64 seed) (FP.to64 seed))
    (Float.F64.div (FP.to64 seed) (FP.to64 x))
  have rBand := cbrtF64_initialR finite nonzero seedBand exactRatio
  have polynomial := tailCbrt64PolynomialFull (FP.to64 seed) r x.signbit
    (cbrt64_sharedBand seedBand) rBand
  have initial : CbrtRatioBand
      ((seed.toRat.1.natAbs * seed.toRat.1.natAbs) *
        (seed.toRat.1.natAbs * x.toRat.2))
      ((seed.toRat.2 * seed.toRat.2) *
        (seed.toRat.2 * x.toRat.1.natAbs)) 1 32 16 1 :=
    cbrtI_ratioWiden exactRatio (by decide) (by decide) (by decide) (by decide)
  have preMask : CbrtDoubleBand (cbrtN_preMask x seed) x.signbit
      1 (2 ^ 362) (2 ^ 359) 1 := polynomial.1
  have preRelative : CbrtRatioBand (Float.F64.toRat (cbrtN_preMask x seed)).1.natAbs
      (Float.F64.toRat (cbrtN_preMask x seed)).2 seed.toRat.1.natAbs
      (8 * seed.toRat.2) (2 ^ 16 * seed.toRat.1.natAbs) seed.toRat.2 := by
    simpa only [cbrtN_preMask, r, cbrtF64_to64Rat] using polynomial.2
  have improved := cbrtF64_improveFromPreMask finite nonzero seedBand initial preMask preRelative
  refine ⟨JuliaLean.base.special.cbrt.improveCbrt64 x seed, ?_, improved.1,
    improved.2.1, improved.2.2⟩
  have seedValue :
      (match JuliaLean.base.special.cbrt.approxCbrt (.f64 x) with
        | .f64 value => value
        | .f32 _ => x) = seed := by
    rw [approximate]
  simp only [JuliaLean.base.special.cbrt.cbrt, FP.isfinite, FP.iszero, finite, nonzero,
    Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false]
  exact congrArg (fun value : FV .f64 =>
    JuliaLean.base.special.cbrt.Float32or64.f64
      (JuliaLean.base.special.cbrt.improveCbrt64 x value)) seedValue

end JuliaLean.Proofs.base.special.cbrtArchiveSectionA
