import JuliaLean.Proofs.base.special.cbrt.Bands

set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

namespace JuliaLean.Proofs.base.special.cbrtArchiveSectionA

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov

theorem cbrtW_ofD32Safe (x : Float.F64)
    (normal : 0 < Float.F64.exponentField x) (finite : Float.F64.isfinite x = true)
    (lower : (Float.F64.toRat x).2 ≤ (Float.F64.toRat x).1.natAbs * 2 ^ 51)
    (upper : (Float.F64.toRat x).1.natAbs < (Float.F64.toRat x).2 * 2 ^ 51) :
    let output := (FP.ofD x : FV .f32)
    (output.isfinite = true ∧ output.iszero = false ∧
      output.signbit = Float.F64.signbit x ∧ 0 < output.expField) ∧
      (15 * (Float.F64.toRat x).1.natAbs * output.toRat.2 ≤
        16 * output.toRat.1.natAbs * (Float.F64.toRat x).2 ∧
       16 * output.toRat.1.natAbs * (Float.F64.toRat x).2 ≤
        17 * (Float.F64.toRat x).1.natAbs * output.toRat.2) := by
  apply cbrtW_ofD32Window x normal finite (-51) 51 (by decide) (by decide)
  · simpa only [show (-51 : Int).toNat = 0 from rfl,
      show (-(-51 : Int)).toNat = 51 from rfl, Nat.pow_zero, Nat.mul_one] using lower
  · simpa only [show (51 : Int).toNat = 51 from rfl,
      show (-(51 : Int)).toNat = 0 from rfl, Nat.pow_zero, Nat.mul_one] using upper

theorem cbrtI_roundToSingleBand {ln ld un ud : Nat}
    (n : Int) (d : Nat) (zeroSign sign : Bool)
    (source : CbrtRatioBand n.natAbs d ln ld un ud)
    (sourceSign : decide (n < 0) = sign)
    (lowNumerator : 0 < ln) (lowDenominator : 0 < ld) (highDenominator : 0 < ud)
    (lower : ld ≤ ln * 2 ^ 50) (upper : un < ud * 2 ^ 50) :
    CbrtMagnitudeBand (FP.ofD (Float.F64.roundRat n d zeroSign) : FV .f32)
      sign (3 * ln) (4 * ld) (5 * un) (4 * ud) := by
  let wide := Float.F64.roundRat n d zeroSign
  let output : FV .f32 := FP.ofD wide
  have nonzero : n ≠ 0 := Int.natAbs_pos.mp source.numerator
  obtain ⟨safeLow, safeHigh⟩ := cbrtI_ratioSafe source lowNumerator highDenominator 50 lower upper
  have rounded := cbrtR_f64RoundRatWindow n d zeroSign (-50) 50
    nonzero source.denominator (by decide) (by decide)
    (by simpa only [show (-50 : Int).toNat = 0 from rfl,
      show (-(-50 : Int)).toNat = 50 from rfl, Nat.pow_zero, Nat.mul_one] using safeLow)
    (by simpa only [show (50 : Int).toNat = 50 from rfl,
      show (-(50 : Int)).toNat = 0 from rfl, Nat.pow_zero, Nat.mul_one] using safeHigh)
  change (Float.F64.isfinite wide = true ∧ Float.F64.iszero wide = false ∧
    Float.F64.signbit wide = decide (n < 0) ∧ 0 < Float.F64.exponentField wide) ∧
    (15 * n.natAbs * (Float.F64.toRat wide).2 ≤ 16 * (Float.F64.toRat wide).1.natAbs * d ∧
     16 * (Float.F64.toRat wide).1.natAbs * d ≤ 17 * n.natAbs * (Float.F64.toRat wide).2)
      at rounded
  have wideFinite : (Fl.ofF64 wide).isfinite = true := by
    rw [cbrtR_ofF64Finite]
    exact rounded.1.1
  have wideNormal : 0 < (Fl.ofF64 wide).expField := by
    rw [cbrtR_ofF64Exponent]
    exact rounded.1.2.2.2
  have wideFacts := cbrtI_normalFacts (Fl.ofF64 wide) wideNormal wideFinite
  rw [cbrtR_ofF64ToRat] at wideFacts
  have wideRatio := cbrtI_ratioRounded source wideFacts.2.1 wideFacts.1
    rounded.2.1 rounded.2.2
  have rawWindow : CbrtRatioBand n.natAbs d 1 (2 ^ 50) (2 ^ 50) 1 :=
    ⟨source.denominator, source.numerator, by simpa using safeLow, by omega⟩
  have wideWindow := cbrtI_ratioRounded rawWindow wideFacts.2.1 wideFacts.1
    rounded.2.1 rounded.2.2
  obtain ⟨narrowLow, narrowHigh⟩ := cbrtI_ratioSafe wideWindow
    (by decide) (by decide) 51 (by decide) (by decide)
  have narrowed := cbrtW_ofD32Safe wide rounded.1.2.2.2 rounded.1.1 narrowLow narrowHigh
  change (output.isfinite = true ∧ output.iszero = false ∧
    output.signbit = Float.F64.signbit wide ∧ 0 < output.expField) ∧
    (15 * (Float.F64.toRat wide).1.natAbs * output.toRat.2 ≤
       16 * output.toRat.1.natAbs * (Float.F64.toRat wide).2 ∧
     16 * output.toRat.1.natAbs * (Float.F64.toRat wide).2 ≤
       17 * (Float.F64.toRat wide).1.natAbs * output.toRat.2) at narrowed
  have outputFacts := cbrtI_normalFacts output narrowed.1.2.2.2 narrowed.1.1
  have outputRatio := cbrtI_ratioRounded wideRatio outputFacts.2.1 outputFacts.1
    narrowed.2.1 narrowed.2.2
  have outputBand : CbrtMagnitudeBand output sign
      (15 * (15 * ln)) (16 * (16 * ld)) (17 * (17 * un)) (16 * (16 * ud)) := by
    exact ⟨narrowed.1.1, narrowed.1.2.1, narrowed.1.2.2.2,
      narrowed.1.2.2.1.trans (rounded.1.2.2.1.trans sourceSign),
      outputFacts.1, outputFacts.2.1, outputRatio.lower, outputRatio.upper⟩
  apply cbrtI_bandWiden outputBand
  · exact Nat.mul_pos (by decide) (Nat.mul_pos (by decide) lowDenominator)
  · exact Nat.mul_pos (by decide) (Nat.mul_pos (by decide) highDenominator)
  · have comparison := Nat.mul_le_mul_right (ln * ld) (by decide : 768 ≤ 900)
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at comparison ⊢
    omega
  · have comparison := Nat.mul_le_mul_right (un * ud) (by decide : 1156 ≤ 1280)
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at comparison ⊢
    omega

theorem cbrtI_fpMulBand {x y : FV .f32} {sx sy : Bool}
    {al ad au av bl bd bu bv : Nat}
    (left : CbrtMagnitudeBand x sx al ad au av)
    (right : CbrtMagnitudeBand y sy bl bd bu bv)
    (lowNumerator : 0 < al * bl) (lowDenominator : 0 < ad * bd)
    (highDenominator : 0 < av * bv)
    (lower : ad * bd ≤ al * bl * 2 ^ 50)
    (upper : au * bu < av * bv * 2 ^ 50) :
    CbrtMagnitudeBand (FP.mul x y) (sx != sy)
      (3 * (al * bl)) (4 * (ad * bd)) (5 * (au * bu)) (4 * (av * bv)) := by
  let a := Float.F64.toRat (FP.toD x)
  let b := Float.F64.toRat (FP.toD y)
  have wideLeft := cbrtI_wideBand left
  have wideRight := cbrtI_wideBand right
  have leftRatio := cbrtI_bandRatio wideLeft
  have rightRatio := cbrtI_bandRatio wideRight
  rw [cbrtR_ofF64ToRat] at leftRatio rightRatio
  have leftFacts := cbrtI_normalFacts _ wideLeft.normal wideLeft.finite
  have rightFacts := cbrtI_normalFacts _ wideRight.normal wideRight.finite
  have leftSign : decide (a.1 < 0) = sx := by
    simpa only [cbrtR_ofF64ToRat] using leftFacts.2.2.trans wideLeft.signbit
  have rightSign : decide (b.1 < 0) = sy := by
    simpa only [cbrtR_ofF64ToRat] using rightFacts.2.2.trans wideRight.signbit
  have ratio : CbrtRatioBand (a.1 * b.1).natAbs (a.2 * b.2)
      (al * bl) (ad * bd) (au * bu) (av * bv) := by
    simpa only [Int.natAbs_mul] using cbrtI_ratioMul leftRatio rightRatio
  have sign : decide (a.1 * b.1 < 0) = (sx != sy) := by
    rw [cbrtI_mulSign _ _ (Int.natAbs_pos.mp leftRatio.numerator)
      (Int.natAbs_pos.mp rightRatio.numerator), leftSign, rightSign]
  have finiteLeft : Float.F64.isfinite (FP.toD x) = true := by
    rw [← cbrtR_ofF64Finite]
    exact wideLeft.finite
  have finiteRight : Float.F64.isfinite (FP.toD y) = true := by
    rw [← cbrtR_ofF64Finite]
    exact wideRight.finite
  unfold FP.mul
  rw [cbrtR_f64MulEquation _ _ finiteLeft finiteRight]
  exact cbrtI_roundToSingleBand (a.1 * b.1) (a.2 * b.2) _ (sx != sy)
    ratio sign lowNumerator lowDenominator highDenominator lower upper

theorem cbrtI_fpDivBand {x y : FV .f32} {sx sy : Bool}
    {al ad au av bl bd bu bv : Nat}
    (left : CbrtMagnitudeBand x sx al ad au av)
    (right : CbrtMagnitudeBand y sy bl bd bu bv)
    (lowNumerator : 0 < al * bv) (lowDenominator : 0 < ad * bu)
    (highDenominator : 0 < av * bl)
    (lower : ad * bu ≤ al * bv * 2 ^ 50)
    (upper : au * bd < av * bl * 2 ^ 50) :
    CbrtMagnitudeBand (FP.div x y) (sx != sy)
      (3 * (al * bv)) (4 * (ad * bu)) (5 * (au * bd)) (4 * (av * bl)) := by
  let a := Float.F64.toRat (FP.toD x)
  let b := Float.F64.toRat (FP.toD y)
  let n := if b.1 < 0 then -(a.1 * (b.2 : Int)) else a.1 * (b.2 : Int)
  have wideLeft := cbrtI_wideBand left
  have wideRight := cbrtI_wideBand right
  have leftRatio := cbrtI_bandRatio wideLeft
  have rightRatio := cbrtI_bandRatio wideRight
  rw [cbrtR_ofF64ToRat] at leftRatio rightRatio
  have leftFacts := cbrtI_normalFacts _ wideLeft.normal wideLeft.finite
  have rightFacts := cbrtI_normalFacts _ wideRight.normal wideRight.finite
  have leftSign : decide (a.1 < 0) = sx := by
    simpa only [cbrtR_ofF64ToRat] using leftFacts.2.2.trans wideLeft.signbit
  have rightSign : decide (b.1 < 0) = sy := by
    simpa only [cbrtR_ofF64ToRat] using rightFacts.2.2.trans wideRight.signbit
  have numerator : n.natAbs = a.1.natAbs * b.2 := by
    dsimp only [n]
    split <;> simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
  have ratio : CbrtRatioBand n.natAbs (a.2 * b.1.natAbs)
      (al * bv) (ad * bu) (au * bd) (av * bl) := by
    rw [numerator]
    exact cbrtI_ratioDiv leftRatio rightRatio
  have sign : decide (n < 0) = (sx != sy) := by
    rw [cbrtI_divSign _ _ _ (Int.natAbs_pos.mp leftRatio.numerator)
      (Int.natAbs_pos.mp rightRatio.numerator) rightRatio.denominator, leftSign, rightSign]
  have finiteLeft : Float.F64.isfinite (FP.toD x) = true := by
    rw [← cbrtR_ofF64Finite]
    exact wideLeft.finite
  have finiteRight : Float.F64.isfinite (FP.toD y) = true := by
    rw [← cbrtR_ofF64Finite]
    exact wideRight.finite
  have nonzeroRight : Float.F64.iszero (FP.toD y) = false := by
    rw [← cbrtR_ofF64Zero]
    exact wideRight.nonzero
  unfold FP.div
  rw [cbrtR_f64DivEquation _ _ finiteLeft finiteRight nonzeroRight]
  exact cbrtI_roundToSingleBand n (a.2 * b.1.natAbs) _ (sx != sy)
    ratio sign lowNumerator lowDenominator highDenominator lower upper

theorem cbrtI_fpAddBand {x y : FV .f32} {sign : Bool}
    {al ad au av bl bd bu bv : Nat}
    (left : CbrtMagnitudeBand x sign al ad au av)
    (right : CbrtMagnitudeBand y sign bl bd bu bv)
    (lowNumerator : 0 < al * bd + bl * ad) (lowDenominator : 0 < ad * bd)
    (highDenominator : 0 < av * bv)
    (lower : ad * bd ≤ (al * bd + bl * ad) * 2 ^ 50)
    (upper : au * bv + bu * av < av * bv * 2 ^ 50) :
    CbrtMagnitudeBand (FP.add x y) sign
      (3 * (al * bd + bl * ad)) (4 * (ad * bd))
      (5 * (au * bv + bu * av)) (4 * (av * bv)) := by
  let a := Float.F64.toRat (FP.toD x)
  let b := Float.F64.toRat (FP.toD y)
  have wideLeft := cbrtI_wideBand left
  have wideRight := cbrtI_wideBand right
  have leftRatio := cbrtI_bandRatio wideLeft
  have rightRatio := cbrtI_bandRatio wideRight
  rw [cbrtR_ofF64ToRat] at leftRatio rightRatio
  have leftFacts := cbrtI_normalFacts _ wideLeft.normal wideLeft.finite
  have rightFacts := cbrtI_normalFacts _ wideRight.normal wideRight.finite
  have leftSign : decide (a.1 < 0) = sign := by
    simpa only [cbrtR_ofF64ToRat] using leftFacts.2.2.trans wideLeft.signbit
  have rightSign : decide (b.1 < 0) = sign := by
    simpa only [cbrtR_ofF64ToRat] using rightFacts.2.2.trans wideRight.signbit
  have sum := cbrtI_sameSignSum a.1 b.1 a.2 b.2 sign
    (Int.natAbs_pos.mp leftRatio.numerator) (Int.natAbs_pos.mp rightRatio.numerator)
    leftRatio.denominator rightRatio.denominator leftSign rightSign
  have ratio : CbrtRatioBand (a.1 * (b.2 : Int) + b.1 * (a.2 : Int)).natAbs (a.2 * b.2)
      (al * bd + bl * ad) (ad * bd) (au * bv + bu * av) (av * bv) := by
    rw [sum.1]
    exact cbrtI_ratioAdd leftRatio rightRatio
  have finiteLeft : Float.F64.isfinite (FP.toD x) = true := by
    rw [← cbrtR_ofF64Finite]
    exact wideLeft.finite
  have finiteRight : Float.F64.isfinite (FP.toD y) = true := by
    rw [← cbrtR_ofF64Finite]
    exact wideRight.finite
  unfold FP.add
  rw [cbrtR_f64AddEquation _ _ finiteLeft finiteRight]
  exact cbrtI_roundToSingleBand (a.1 * (b.2 : Int) + b.1 * (a.2 : Int)) (a.2 * b.2)
    _ sign ratio sum.2 lowNumerator lowDenominator highDenominator lower upper

theorem cbrtI_twoBand :
    CbrtMagnitudeBand (FP.ofInt .f32 2) false 2 1 2 1 := by
  have encoded : FP.ofInt .f32 2 = (Fl.ofBits (128 * 2 ^ 23) : FV .f32) := by
    change (Fl.roundRat 2 1 false : Fl single) = _
    exact cbrtW_exactDyadicRound 2 1 1 0 1 false
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [encoded]
  have klass := cbrtR_normalEncodingClass (f := single) false 128 0
    (by decide) (by decide) (by decide)
  have parts := cbrtR_normalEncodingParts (f := single) false (2 ^ 23) 128
    (by decide) (by decide) (by decide) (by decide)
  change ((Fl.ofBits (128 * 2 ^ 23) : FV .f32).isfinite = true ∧
    (Fl.ofBits (128 * 2 ^ 23) : FV .f32).iszero = false ∧
    (Fl.ofBits (128 * 2 ^ 23) : FV .f32).signbit = false ∧
    0 < (Fl.ofBits (128 * 2 ^ 23) : FV .f32).expField) at klass
  change (Fl.ofBits (128 * 2 ^ 23) : FV .f32).toRat.1.natAbs = 2 ^ 23 ∧
    (Fl.ofBits (128 * 2 ^ 23) : FV .f32).toRat.2 = 2 ^ 22 at parts
  refine ⟨klass.1, klass.2.1, klass.2.2.2, klass.2.2.1, ?_, ?_, ?_, ?_⟩
  · rw [parts.2]
    decide
  · rw [parts.1]
    decide
  · rw [parts.1, parts.2]
    decide
  · rw [parts.1, parts.2]
    decide

theorem cbrtI_thirdBand :
    CbrtMagnitudeBand (FP.lit .f32 0x3eaaaaab) false 1 3 17 50 := by
  have klass := cbrtR_normalEncodingClass (f := single) false 125 2796203
    (by decide) (by decide) (by decide)
  have parts := cbrtR_normalEncodingParts (f := single) false 11184811 125
    (by decide) (by decide) (by decide) (by decide)
  change ((FP.lit .f32 0x3eaaaaab).isfinite = true ∧
    (FP.lit .f32 0x3eaaaaab).iszero = false ∧
    (FP.lit .f32 0x3eaaaaab).signbit = false ∧
    0 < (FP.lit .f32 0x3eaaaaab).expField) at klass
  change (FP.lit .f32 0x3eaaaaab).toRat.1.natAbs = 11184811 ∧
    (FP.lit .f32 0x3eaaaaab).toRat.2 = 2 ^ 25 at parts
  refine ⟨klass.1, klass.2.1, klass.2.2.2, klass.2.2.1, ?_, ?_, ?_, ?_⟩
  · rw [parts.2]
    decide
  · rw [parts.1]
    decide
  · rw [parts.1, parts.2]
    decide
  · rw [parts.1, parts.2]
    decide

theorem cbrtF16_seedBand (x : FV .f32)
    (inputLow : 102 ≤ x.expField) (inputHigh : x.expField ≤ 143) :
    let u := Bits.poshighword32 x
    let v := (u / 3 + 0x2a5119f2) % 2 ^ 32
    let t := FP.copysign (Bits.fromhighword32 v) x
    CbrtMagnitudeBand t x.signbit 1 (2 ^ 9) 64 1 ∧
      (x.expField : Int) + 251 ≤ 3 * (t.expField : Int) ∧
      3 * (t.expField : Int) ≤ (x.expField : Int) + 254 := by
  let u := Bits.poshighword32 x
  let v := (u / 3 + 0x2a5119f2) % 2 ^ 32
  let t := FP.copysign (Bits.fromhighword32 v) x
  have fields := cbrtF32_recipeFields x 0x2a5119f2 (by decide) (by decide)
  change t.isfinite = true ∧ t.iszero = false ∧ t.signbit = x.signbit ∧
    t.expField = v / 2 ^ 23 ∧ 76 ≤ t.expField ∧ t.expField ≤ 169 at fields
  have unsignedExponent : u / 2 ^ 23 = x.expField := by
    change (x.toBits % 2 ^ 31) / 2 ^ 23 = x.toBits / 2 ^ 23 % 2 ^ 8
    have bound : x.toBits < 2 ^ 32 := x.bits.isLt
    omega
  have unsignedLow : 102 * 2 ^ 23 ≤ u := by omega
  have unsignedHigh : u < 144 * 2 ^ 23 := by omega
  have rawFits : u / 3 + 0x2a5119f2 < 2 ^ 32 := by omega
  have rawEquation : v = u / 3 + 0x2a5119f2 := Nat.mod_eq_of_lt rawFits
  have exponents : 118 ≤ t.expField ∧ t.expField ≤ 132 := by
    rw [fields.2.2.2.1]
    omega
  have band := cbrtF32_exponentBand t x.signbit 9 6 fields.1 fields.2.1
    (by omega) fields.2.2.1 (by omega) (by omega)
  change CbrtMagnitudeBand t x.signbit 1 (2 ^ 9) 64 1 ∧
    (x.expField : Int) + 251 ≤ 3 * (t.expField : Int) ∧
    3 * (t.expField : Int) ≤ (x.expField : Int) + 254
  refine ⟨band, ?_, ?_⟩ <;> rw [fields.2.2.2.1] <;> omega

theorem cbrtF16_fieldBin (x : FV .f32) (sign : Bool) (lo hi : Nat)
    (finite : x.isfinite = true) (nonzero : x.iszero = false) (sameSign : x.signbit = sign)
    (positive : 0 < lo) (lowerField : lo ≤ x.expField) (upperField : x.expField ≤ hi)
    (maximum : hi ≤ 149) :
    CbrtMagnitudeBand x sign (2 ^ 23) (2 ^ (150 - lo)) (2 ^ 24) (2 ^ (150 - hi)) := by
  have normal : 0 < x.expField := by omega
  have facts := cbrtI_normalFacts x normal finite
  have parts := cbrtW_normalParts x normal finite
  dsimp only at parts
  have powerZero : (((x.expField : Int) - 127 - 23).toNat) = 0 := by omega
  have powerDen : (-((x.expField : Int) - 127 - 23)).toNat = 150 - x.expField := by omega
  have numerator : x.toRat.1.natAbs = x.frac + 2 ^ 23 := by
    have h : x.toRat.1.natAbs = (x.frac + 2 ^ 23) * 2 ^ ((x.expField : Int) - 127 - 23).toNat := parts.1
    simpa only [powerZero, Nat.pow_zero, Nat.mul_one] using h
  have denominator : x.toRat.2 = 2 ^ (150 - x.expField) := by
    have h : x.toRat.2 = 2 ^ (-((x.expField : Int) - 127 - 23)).toNat := parts.2.1
    simpa only [powerDen] using h
  have fraction : x.frac < 2 ^ 23 := Nat.mod_lt _ (by decide)
  have lowMantissa : 2 ^ 23 ≤ x.frac + 2 ^ 23 := by omega
  have highMantissa : x.frac + 2 ^ 23 ≤ 2 ^ 24 := by omega
  have lowPower : 2 ^ (150 - x.expField) ≤ 2 ^ (150 - lo) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega)
  have highPower : 2 ^ (150 - hi) ≤ 2 ^ (150 - x.expField) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega)
  refine ⟨finite, nonzero, normal, sameSign, facts.1, facts.2.1, ?_, ?_⟩
  · rw [numerator, denominator]
    exact Nat.mul_le_mul lowMantissa lowPower
  · rw [numerator, denominator]
    exact Nat.mul_le_mul highMantissa highPower

def Cbrt16Scale (p q : Nat) : Prop :=
  (p = 1 ∧ q = 512) ∨
  (p = 1 ∧ q = 256) ∨
  (p = 1 ∧ q = 128) ∨
  (p = 1 ∧ q = 64) ∨
  (p = 1 ∧ q = 32) ∨
  (p = 1 ∧ q = 16) ∨
  (p = 1 ∧ q = 8) ∨
  (p = 1 ∧ q = 4) ∨
  (p = 1 ∧ q = 2) ∨
  (p = 1 ∧ q = 1) ∨
  (p = 2 ∧ q = 1) ∨
  (p = 4 ∧ q = 1) ∨
  (p = 8 ∧ q = 1) ∨
  (p = 16 ∧ q = 1) ∨
  (p = 32 ∧ q = 1)

private theorem cbrt16Scale_bounds {p q : Nat} (scale : Cbrt16Scale p q) :
    1 ≤ p ∧ p ≤ 32 ∧ 1 ≤ q ∧ q ≤ 512 := by
  unfold Cbrt16Scale at scale
  rcases scale with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega

private theorem cbrt16_le_pow50 {a b c : Nat} (ha : a ≤ c) (hb : 1 ≤ b) (hc : c ≤ 2 ^ 50) :
    a ≤ b * 2 ^ 50 :=
  Nat.le_trans ha (Nat.le_trans hc (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2 ^ 50) hb))

private theorem cbrt16_lt_pow50 {a b c : Nat} (ha : a ≤ c) (hb : 1 ≤ b) (hc : c < 2 ^ 50) :
    a < b * 2 ^ 50 :=
  Nat.lt_of_le_of_lt ha (Nat.lt_of_lt_of_le hc (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2 ^ 50) hb))

private theorem cbrt16_mul_le_const {c₁ c₂ k : Nat} (h : c₁ ≤ c₂) : c₁ * k ≤ c₂ * k :=
  Nat.mul_le_mul_right k h

theorem tailCbrt16FirstScaled (p q : Nat) (x t : FV .f32) (sign : Bool)
    (scale : Cbrt16Scale p q)
    (input : CbrtMagnitudeBand x sign (p * p * p) (q * q * q)
      (8 * p * p * p) (q * q * q))
    (seed : CbrtMagnitudeBand t sign p (2 * q) (4 * p) q) :
    CbrtMagnitudeBand
      (FP.mul (FP.lit .f32 0x3eaaaaab)
        (FP.add (FP.mul (FP.ofInt .f32 2) t) (FP.div x (FP.mul t t))))
      sign p (8 * q) (34 * p) q := by
  obtain ⟨hp1, hp32, hq1, hq512⟩ := cbrt16Scale_bounds scale
  have hp2 : p * p ≤ 1024 := Nat.mul_le_mul hp32 hp32
  have hq2 : q * q ≤ 262144 := Nat.mul_le_mul hq512 hq512
  have hp3 : p * p * p ≤ 32768 := Nat.mul_le_mul hp2 hp32
  have hq3 : q * q * q ≤ 134217728 := Nat.mul_le_mul hq2 hq512
  have hp2p : 1 ≤ p * p := Nat.mul_pos hp1 hp1
  have hq2p : 1 ≤ q * q := Nat.mul_pos hq1 hq1
  have hp3p : 1 ≤ p * p * p := Nat.mul_pos hp2p hp1
  have hq3p : 1 ≤ q * q * q := Nat.mul_pos hq2p hq1
  have hpq : p * q ≤ 16384 := Nat.mul_le_mul hp32 hq512
  have hpqp : 1 ≤ p * q := Nat.mul_pos hp1 hq1
  have selfSign : (sign != sign) = false := by cases sign <;> rfl
  have leftSign : (false != sign) = sign := by cases sign <;> rfl
  have rightSign : (sign != false) = sign := by cases sign <;> rfl
  have squareRaw := cbrtI_fpMulBand seed seed hp2p
    (Nat.mul_pos (Nat.mul_pos (by decide) hq1) (Nat.mul_pos (by decide) hq1)) hq2p
    (cbrt16_le_pow50 (show (2 * q) * (2 * q) ≤ 1048576 by rw [show (2 * q) * (2 * q) = 4 * (q * q) by ac_rfl]; omega) hp2p (by decide))
    (cbrt16_lt_pow50 (show (4 * p) * (4 * p) ≤ 16384 by rw [show (4 * p) * (4 * p) = 16 * (p * p) by ac_rfl]; omega) hq2p (by decide))
  rw [selfSign] at squareRaw
  have square : CbrtMagnitudeBand (FP.mul t t) false (3 * p * p) (16 * q * q) (20 * p * p) (q * q) :=
    cbrtI_bandWiden squareRaw
      (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (by decide) hq1) (Nat.mul_pos (by decide) hq1)))
      (Nat.mul_pos (by decide) hq2p)
      (Nat.le_of_eq (by ac_rfl)) (Nat.le_of_eq (by ac_rfl))
  have quotientRaw := cbrtI_fpDivBand input square
    (Nat.mul_pos hp3p hq2p) (Nat.mul_pos hq3p (Nat.mul_pos (Nat.mul_pos (by decide) hp1) hp1))
    (Nat.mul_pos hq3p (Nat.mul_pos (Nat.mul_pos (by decide) hp1) hp1))
    (cbrt16_le_pow50
      (by
        rw [show q * q * q * (20 * p * p) = 20 * (p * p * (q * q * q)) by ac_rfl]
        exact Nat.mul_le_mul_left 20 (Nat.mul_le_mul hp2 hq3))
      (Nat.mul_pos hp3p hq2p) (by decide))
    (cbrt16_lt_pow50
      (by
        rw [show 8 * p * p * p * (16 * q * q) = 128 * (p * p * p * (q * q)) by ac_rfl]
        exact Nat.mul_le_mul_left 128 (Nat.mul_le_mul hp3 hq2))
      (Nat.mul_pos hq3p (Nat.mul_pos (Nat.mul_pos (by decide) hp1) hp1)) (by decide))
  rw [rightSign] at quotientRaw
  have quotient : CbrtMagnitudeBand (FP.div x (FP.mul t t)) sign (3 * p) (80 * q) (160 * p) (3 * q) :=
    cbrtI_bandWiden quotientRaw
      (Nat.mul_pos (by decide) (Nat.mul_pos hq3p (Nat.mul_pos (Nat.mul_pos (by decide) hp1) hp1)))
      (Nat.mul_pos (by decide) (Nat.mul_pos hq3p (Nat.mul_pos (Nat.mul_pos (by decide) hp1) hp1)))
      (Nat.le_of_eq (by ac_rfl)) (Nat.le_of_eq (by ac_rfl))
  have doubledRaw := cbrtI_fpMulBand cbrtI_twoBand seed
    (Nat.mul_pos (by decide) hp1) (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hq1))
    (Nat.mul_pos (by decide) hq1)
    (cbrt16_le_pow50 (by omega : 1 * (2 * q) ≤ 1024) (Nat.mul_pos (by decide) hp1) (by decide))
    (cbrt16_lt_pow50 (by omega : 2 * (4 * p) ≤ 256) (Nat.mul_pos (by decide) hq1) (by decide))
  rw [leftSign] at doubledRaw
  have doubled : CbrtMagnitudeBand (FP.mul (FP.ofInt .f32 2) t) sign (3 * p) (4 * q) (10 * p) q :=
    cbrtI_bandWiden doubledRaw
      (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hq1)))
      (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hq1))
      (Nat.le_of_eq (by ac_rfl)) (Nat.le_of_eq (by ac_rfl))
  have sumRaw := cbrtI_fpAddBand doubled quotient
    (Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos (by decide) hp1) (Nat.mul_pos (by decide) hq1)) _)
    (Nat.mul_pos (Nat.mul_pos (by decide) hq1) (Nat.mul_pos (by decide) hq1))
    (Nat.mul_pos hq1 (Nat.mul_pos (by decide) hq1))
    (cbrt16_le_pow50
      (show (4 * q) * (80 * q) ≤ 320 * 262144 by rw [show (4 * q) * (80 * q) = 320 * (q * q) by ac_rfl]; omega)
      (Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos (by decide) hp1) (Nat.mul_pos (by decide) hq1)) _) (by decide))
    (cbrt16_lt_pow50
      (show (10 * p) * (3 * q) + (160 * p) * q ≤ 190 * 16384 by
        rw [show (10 * p) * (3 * q) + (160 * p) * q = 190 * (p * q) by
          have h1 : (10 * p) * (3 * q) = 30 * (p * q) := by ac_rfl
          have h2 : (160 * p) * q = 160 * (p * q) := by ac_rfl
          rw [h1, h2, ← Nat.add_mul]]
        omega)
      (Nat.mul_pos hq1 (Nat.mul_pos (by decide) hq1)) (by decide))
  have sum : CbrtMagnitudeBand
      (FP.add (FP.mul (FP.ofInt .f32 2) t) (FP.div x (FP.mul t t))) sign (189 * p) (320 * q) (475 * p) (6 * q) :=
    cbrtI_bandWiden sumRaw
      (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (by decide) hq1) (Nat.mul_pos (by decide) hq1)))
      (Nat.mul_pos (by decide) (Nat.mul_pos hq1 (Nat.mul_pos (by decide) hq1)))
      (by
        have h1 : 3 * p * (80 * q) + 3 * p * (4 * q) = 252 * (p * q) := by
          have ha : 3 * p * (80 * q) = 240 * (p * q) := by ac_rfl
          have hb : 3 * p * (4 * q) = 12 * (p * q) := by ac_rfl
          rw [ha, hb, ← Nat.add_mul]
        rw [h1]
        exact Nat.le_of_eq (by ac_rfl))
      (by
        have h1 : 10 * p * (3 * q) + 160 * p * q = 190 * (p * q) := by
          have ha : 10 * p * (3 * q) = 30 * (p * q) := by ac_rfl
          have hb : 160 * p * q = 160 * (p * q) := by ac_rfl
          rw [ha, hb, ← Nat.add_mul]
        rw [h1]
        exact Nat.le_of_eq (by ac_rfl))
  have finalRaw := cbrtI_fpMulBand cbrtI_thirdBand sum
    (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hp1))
    (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hq1))
    (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hq1))
    (cbrt16_le_pow50 (by omega : 3 * (320 * q) ≤ 960 * 512) (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hp1)) (by decide))
    (cbrt16_lt_pow50 (by omega : 17 * (475 * p) ≤ 8075 * 32) (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hq1)) (by decide))
  rw [leftSign] at finalRaw
  exact cbrtI_bandWiden finalRaw
    (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hq1)))
    (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hq1)))
    (by
      rw [show p * (4 * (3 * (320 * q))) = 3840 * (p * q) by ac_rfl,
          show 3 * (1 * (189 * p)) * (8 * q) = 4536 * (p * q) by ac_rfl]
      exact cbrt16_mul_le_const (by decide))
    (by
      rw [show 5 * (17 * (475 * p)) * q = 40375 * (p * q) by ac_rfl,
          show 34 * p * (4 * (50 * (6 * q))) = 40800 * (p * q) by ac_rfl]
      exact cbrt16_mul_le_const (by decide))

theorem tailCbrt16SecondScaled (p q : Nat) (x t : FV .f32) (sign : Bool)
    (scale : Cbrt16Scale p q)
    (input : CbrtMagnitudeBand x sign (p * p * p) (q * q * q)
      (8 * p * p * p) (q * q * q))
    (seed : CbrtMagnitudeBand t sign p (8 * q) (34 * p) q) :
    CbrtMagnitudeBand
      (FP.mul (FP.lit .f32 0x3eaaaaab)
        (FP.add (FP.mul (FP.ofInt .f32 2) t) (FP.div x (FP.mul t t))))
      sign p (32 * q) (500 * p) q := by
  obtain ⟨hp1, hp32, hq1, hq512⟩ := cbrt16Scale_bounds scale
  have hp2 : p * p ≤ 1024 := Nat.mul_le_mul hp32 hp32
  have hq2 : q * q ≤ 262144 := Nat.mul_le_mul hq512 hq512
  have hp3 : p * p * p ≤ 32768 := Nat.mul_le_mul hp2 hp32
  have hq3 : q * q * q ≤ 134217728 := Nat.mul_le_mul hq2 hq512
  have hp2p : 1 ≤ p * p := Nat.mul_pos hp1 hp1
  have hq2p : 1 ≤ q * q := Nat.mul_pos hq1 hq1
  have hp3p : 1 ≤ p * p * p := Nat.mul_pos hp2p hp1
  have hq3p : 1 ≤ q * q * q := Nat.mul_pos hq2p hq1
  have hpq : p * q ≤ 16384 := Nat.mul_le_mul hp32 hq512
  have selfSign : (sign != sign) = false := by cases sign <;> rfl
  have leftSign : (false != sign) = sign := by cases sign <;> rfl
  have rightSign : (sign != false) = sign := by cases sign <;> rfl
  have squareRaw := cbrtI_fpMulBand seed seed hp2p
    (Nat.mul_pos (Nat.mul_pos (by decide) hq1) (Nat.mul_pos (by decide) hq1)) hq2p
    (cbrt16_le_pow50 (show (8 * q) * (8 * q) ≤ 64 * 262144 by rw [show (8 * q) * (8 * q) = 64 * (q * q) by ac_rfl]; omega) hp2p (by decide))
    (cbrt16_lt_pow50 (show (34 * p) * (34 * p) ≤ 1156 * 1024 by rw [show (34 * p) * (34 * p) = 1156 * (p * p) by ac_rfl]; omega) hq2p (by decide))
  rw [selfSign] at squareRaw
  have square : CbrtMagnitudeBand (FP.mul t t) false (3 * p * p) (256 * q * q) (1445 * p * p) (q * q) :=
    cbrtI_bandWiden squareRaw
      (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (by decide) hq1) (Nat.mul_pos (by decide) hq1)))
      (Nat.mul_pos (by decide) hq2p)
      (Nat.le_of_eq (by ac_rfl)) (Nat.le_of_eq (by ac_rfl))
  have quotientRaw := cbrtI_fpDivBand input square
    (Nat.mul_pos hp3p hq2p) (Nat.mul_pos hq3p (Nat.mul_pos (Nat.mul_pos (by decide) hp1) hp1))
    (Nat.mul_pos hq3p (Nat.mul_pos (Nat.mul_pos (by decide) hp1) hp1))
    (cbrt16_le_pow50
      (by
        rw [show q * q * q * (1445 * p * p) = 1445 * (p * p * (q * q * q)) by ac_rfl]
        exact Nat.mul_le_mul_left 1445 (Nat.mul_le_mul hp2 hq3))
      (Nat.mul_pos hp3p hq2p) (by decide))
    (cbrt16_lt_pow50
      (by
        rw [show 8 * p * p * p * (256 * q * q) = 2048 * (p * p * p * (q * q)) by ac_rfl]
        exact Nat.mul_le_mul_left 2048 (Nat.mul_le_mul hp3 hq2))
      (Nat.mul_pos hq3p (Nat.mul_pos (Nat.mul_pos (by decide) hp1) hp1)) (by decide))
  rw [rightSign] at quotientRaw
  have quotient : CbrtMagnitudeBand (FP.div x (FP.mul t t)) sign (3 * p) (5780 * q) (2560 * p) (3 * q) :=
    cbrtI_bandWiden quotientRaw
      (Nat.mul_pos (by decide) (Nat.mul_pos hq3p (Nat.mul_pos (Nat.mul_pos (by decide) hp1) hp1)))
      (Nat.mul_pos (by decide) (Nat.mul_pos hq3p (Nat.mul_pos (Nat.mul_pos (by decide) hp1) hp1)))
      (Nat.le_of_eq (by ac_rfl)) (Nat.le_of_eq (by ac_rfl))
  have doubledRaw := cbrtI_fpMulBand cbrtI_twoBand seed
    (Nat.mul_pos (by decide) hp1) (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hq1))
    (Nat.mul_pos (by decide) hq1)
    (cbrt16_le_pow50 (by omega : 1 * (8 * q) ≤ 4096) (Nat.mul_pos (by decide) hp1) (by decide))
    (cbrt16_lt_pow50 (by omega : 2 * (34 * p) ≤ 2176) (Nat.mul_pos (by decide) hq1) (by decide))
  rw [leftSign] at doubledRaw
  have doubled : CbrtMagnitudeBand (FP.mul (FP.ofInt .f32 2) t) sign (3 * p) (16 * q) (85 * p) q :=
    cbrtI_bandWiden doubledRaw
      (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hq1)))
      (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hq1))
      (Nat.le_of_eq (by ac_rfl)) (Nat.le_of_eq (by ac_rfl))
  have sumRaw := cbrtI_fpAddBand doubled quotient
    (Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos (by decide) hp1) (Nat.mul_pos (by decide) hq1)) _)
    (Nat.mul_pos (Nat.mul_pos (by decide) hq1) (Nat.mul_pos (by decide) hq1))
    (Nat.mul_pos hq1 (Nat.mul_pos (by decide) hq1))
    (cbrt16_le_pow50
      (show (16 * q) * (5780 * q) ≤ 92480 * 262144 by rw [show (16 * q) * (5780 * q) = 92480 * (q * q) by ac_rfl]; omega)
      (Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos (by decide) hp1) (Nat.mul_pos (by decide) hq1)) _) (by decide))
    (cbrt16_lt_pow50
      (show (85 * p) * (3 * q) + (2560 * p) * q ≤ 2815 * 16384 by
        rw [show (85 * p) * (3 * q) + (2560 * p) * q = 2815 * (p * q) by
          have h1 : (85 * p) * (3 * q) = 255 * (p * q) := by ac_rfl
          have h2 : (2560 * p) * q = 2560 * (p * q) := by ac_rfl
          rw [h1, h2, ← Nat.add_mul]]
        omega)
      (Nat.mul_pos hq1 (Nat.mul_pos (by decide) hq1)) (by decide))
  have sum : CbrtMagnitudeBand
      (FP.add (FP.mul (FP.ofInt .f32 2) t) (FP.div x (FP.mul t t))) sign (9 * p) (64 * q) (14075 * p) (12 * q) :=
    cbrtI_bandWiden sumRaw
      (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (by decide) hq1) (Nat.mul_pos (by decide) hq1)))
      (Nat.mul_pos (by decide) (Nat.mul_pos hq1 (Nat.mul_pos (by decide) hq1)))
      (by
        have h1 : 3 * p * (5780 * q) + 3 * p * (16 * q) = 17388 * (p * q) := by
          have ha : 3 * p * (5780 * q) = 17340 * (p * q) := by ac_rfl
          have hb : 3 * p * (16 * q) = 48 * (p * q) := by ac_rfl
          rw [ha, hb, ← Nat.add_mul]
        rw [h1,
          show 9 * p * (4 * (16 * q * (5780 * q))) = 3329280 * (p * (q * q)) by ac_rfl,
          show 3 * (17388 * (p * q)) * (64 * q) = 3338496 * (p * (q * q)) by ac_rfl]
        exact cbrt16_mul_le_const (by decide))
      (by
        have h1 : 85 * p * (3 * q) + 2560 * p * q = 2815 * (p * q) := by
          have ha : 85 * p * (3 * q) = 255 * (p * q) := by ac_rfl
          have hb : 2560 * p * q = 2560 * (p * q) := by ac_rfl
          rw [ha, hb, ← Nat.add_mul]
        rw [h1]
        exact Nat.le_of_eq (by ac_rfl))
  have finalRaw := cbrtI_fpMulBand cbrtI_thirdBand sum
    (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hp1))
    (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hq1))
    (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hq1))
    (cbrt16_le_pow50 (by omega : 3 * (64 * q) ≤ 192 * 512) (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hp1)) (by decide))
    (cbrt16_lt_pow50 (by omega : 17 * (14075 * p) ≤ 239275 * 32) (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hq1)) (by decide))
  rw [leftSign] at finalRaw
  exact cbrtI_bandWiden finalRaw
    (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hq1)))
    (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hq1)))
    (by
      rw [show p * (4 * (3 * (64 * q))) = 768 * (p * q) by ac_rfl,
          show 3 * (1 * (9 * p)) * (32 * q) = 864 * (p * q) by ac_rfl]
      exact cbrt16_mul_le_const (by decide))
    (by
      rw [show 5 * (17 * (14075 * p)) * q = 1196375 * (p * q) by ac_rfl,
          show 500 * p * (4 * (50 * (12 * q))) = 1200000 * (p * q) by ac_rfl]
      exact cbrt16_mul_le_const (by decide))

theorem cbrtF16_finiteRatio (x : FV .f16)
    (finite : x.isfinite = true) (nonzero : x.iszero = false) :
    CbrtRatioBand x.toRat.1.natAbs x.toRat.2 1 (2 ^ 24) (2 ^ 16) 1 := by
  by_cases exponent : x.expField = 0
  · have parts := cbrtW_subnormalParts x exponent finite nonzero
    have numerator : x.toRat.1.natAbs = x.frac := by
      have h := parts.2.1
      change x.toRat.1.natAbs = x.frac * 2 ^ (0 : Nat) at h
      simpa only [Nat.pow_zero, Nat.mul_one] using h
    have denominator : x.toRat.2 = 2 ^ 24 := parts.2.2.1
    have fraction : x.frac < 2 ^ 10 := Nat.mod_lt _ (by decide)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [denominator]
      exact Nat.pow_pos (by decide)
    · rw [numerator]
      exact parts.1
    · rw [numerator, denominator, Nat.one_mul]
      have h := Nat.mul_le_mul_right (2 ^ 24) (show 1 ≤ x.frac by have := parts.1; omega)
      simpa only [Nat.one_mul] using h
    · rw [numerator, denominator, Nat.mul_one, ← Nat.pow_add]
      have power := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat))
        (by decide : 10 ≤ 16 + 24)
      omega
  · have normal : 0 < x.expField := by omega
    have bound := cbrtW_normalExponentBound x finite
    change x.expField < 31 at bound
    have facts := cbrtI_normalFacts x normal finite
    have parts := cbrtW_normalParts x normal finite
    dsimp only at parts
    have fraction : x.frac < 2 ^ 10 := Nat.mod_lt _ (by decide)
    have floor : Fl.floorLog2Rat x.toRat.1.natAbs x.toRat.2 = (x.expField : Int) - 15 := by
      rw [parts.1, parts.2.1]
      change Fl.floorLog2Rat
        ((x.frac + 2 ^ 10) * 2 ^ ((x.expField : Int) - 15 - 10).toNat)
        (2 ^ (-((x.expField : Int) - 15 - 10)).toNat) = (x.expField : Int) - 15
      have h := cbrtW_dyadicFloor (x.frac + 2 ^ 10) 10
        ((x.expField : Int) - 15 - 10) (by omega) (by omega)
      rw [h]; omega
    have lower := cbrtR_scaled_numerator_ge x.toRat.1.natAbs x.toRat.2 0 (-24)
      facts.2.1 facts.1 (by rw [floor]; omega)
    have upper := cbrtR_scaled_numerator_lt x.toRat.1.natAbs x.toRat.2 15 0
      facts.1 (by rw [floor]; omega)
    refine ⟨facts.1, facts.2.1, ?_, ?_⟩
    · simpa only [show (-24 : Int).toNat = 0 from rfl,
        show (-(-24 : Int)).toNat = 24 from rfl, Nat.pow_zero,
        Nat.mul_one, Nat.one_mul] using lower
    · simpa only [show (0 : Int).toNat = 0 from rfl,
        show (-(0 : Int)).toNat = 0 from rfl, show (15 : Nat) + 1 = 16 from rfl,
        Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.mul_comm] using Nat.le_of_lt upper

theorem cbrtF16_converted (x : FV .f16)
    (finite : x.isfinite = true) (nonzero : x.iszero = false) :
    let y : FV .f32 := FP.conv x
    y.isfinite = true ∧ y.iszero = false ∧ y.signbit = x.signbit ∧
      0 < y.expField ∧ 102 ≤ y.expField ∧ y.expField ≤ 143 := by
  let y : FV .f32 := FP.conv x
  have source := cbrtF16_finiteRatio x finite nonzero
  have low : x.toRat.2 ≤ x.toRat.1.natAbs * 2 ^ 24 := by
    simpa only [Nat.one_mul] using source.lower
  have high : x.toRat.1.natAbs < x.toRat.2 * 2 ^ 17 := by
    have strict := Nat.mul_lt_mul_of_pos_right
      ((Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mpr (by decide : 16 < 17))
      source.denominator
    have upper : x.toRat.1.natAbs ≤ 2 ^ 16 * x.toRat.2 := by
      simpa only [Nat.mul_one] using source.upper
    simpa only [Nat.mul_comm] using Nat.lt_of_le_of_lt upper strict
  have rounded := cbrtW_convertFiniteWindow (target := single) x (by decide) (by decide)
    finite nonzero (-24) 17 (by decide) (by decide)
    (by simpa only [show (-24 : Int).toNat = 0 from rfl,
      show (-(-24 : Int)).toNat = 24 from rfl, Nat.pow_zero, Nat.mul_one] using low)
    (by simpa only [show (17 : Int).toNat = 17 from rfl,
      show (-(17 : Int)).toNat = 0 from rfl, Nat.pow_zero, Nat.mul_one] using high)
  have klass : y.isfinite = true ∧ y.iszero = false ∧ y.signbit = x.signbit ∧
      0 < y.expField := rounded.1
  have facts := cbrtI_normalFacts y klass.2.2.2 klass.1
  have ratio := cbrtI_ratioRounded source facts.2.1 facts.1 rounded.2.1 rounded.2.2
  have lower : y.toRat.2 ≤ y.toRat.1.natAbs * 2 ^ 25 := by
    have h := ratio.lower
    simp only [Nat.mul_one] at h
    have power : 16 * 2 ^ 24 = 8 * 2 ^ 25 := by decide
    rw [power] at h
    have reordered : y.toRat.1.natAbs * (8 * 2 ^ 25) =
        8 * (y.toRat.1.natAbs * 2 ^ 25) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [reordered] at h
    omega
  have upper : y.toRat.1.natAbs < y.toRat.2 * 2 ^ 17 := by
    have h : 16 * y.toRat.1.natAbs ≤ (17 * 2 ^ 16) * y.toRat.2 := by
      simpa only [Nat.one_mul, Nat.mul_one, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using ratio.upper
    have numerical : 17 * 2 ^ 16 < 16 * 2 ^ 17 := by
      rw [Nat.pow_succ]
      omega
    have strict := Nat.mul_lt_mul_of_pos_right numerical facts.1
    have combined := Nat.lt_of_le_of_lt h strict
    have reordered : (16 * 2 ^ 17) * y.toRat.2 = 16 * (y.toRat.2 * 2 ^ 17) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [reordered] at combined
    exact Nat.lt_of_mul_lt_mul_left combined
  have exponentLow := cbrtR_exponentGeOfScaled y.toRat.1.natAbs y.toRat.2 0 (-25) facts.1
    (by simpa only [show (-25 : Int).toNat = 0 from rfl,
      show (-(-25 : Int)).toNat = 25 from rfl, Nat.pow_zero, Nat.mul_one] using lower)
  have exponentHigh := cbrtR_exponentLtOfScaled y.toRat.1.natAbs y.toRat.2 17 facts.2.1 facts.1
    (by simpa only [show (17 : Int).toNat = 17 from rfl,
      show (-(17 : Int)).toNat = 0 from rfl, Nat.pow_zero, Nat.mul_one] using upper)
  have parts := cbrtW_normalParts y klass.2.2.2 klass.1
  dsimp only at parts
  have fraction : y.frac < 2 ^ 23 := Nat.mod_lt _ (by decide)
  have floor : Fl.floorLog2Rat y.toRat.1.natAbs y.toRat.2 = (y.expField : Int) - 127 := by
    rw [parts.1, parts.2.1]
    change Fl.floorLog2Rat
      ((y.frac + 2 ^ 23) * 2 ^ ((y.expField : Int) - 127 - 23).toNat)
      (2 ^ (-((y.expField : Int) - 127 - 23)).toNat) = (y.expField : Int) - 127
    have h := cbrtW_dyadicFloor (y.frac + 2 ^ 23) 23
      ((y.expField : Int) - 127 - 23) (by omega) (by omega)
    rw [h]; omega
  change y.isfinite = true ∧ y.iszero = false ∧ y.signbit = x.signbit ∧
    0 < y.expField ∧ 102 ≤ y.expField ∧ y.expField ≤ 143
  refine ⟨klass.1, klass.2.1, klass.2.2.1, klass.2.2.2, ?_, ?_⟩ <;>
    rw [floor] at exponentLow exponentHigh <;> omega

theorem tailCbrt16ScaleArithmetic (j : Nat) (range : j ≤ 14) :
    let p := 2 ^ (j - 9)
    let q := 2 ^ (9 - j)
    Cbrt16Scale p q ∧
    (p * p * p) * 2 ^ (150 - (100 + 3 * j)) ≤ 2 ^ 23 * (q * q * q) ∧
    2 ^ 24 * (q * q * q) ≤ (8 * p * p * p) * 2 ^ (150 - (102 + 3 * j)) ∧
    p * 2 ^ (150 - (117 + j)) ≤ 2 ^ 23 * (2 * q) ∧
    2 ^ 24 * q ≤ (4 * p) * 2 ^ (150 - (118 + j)) ∧
    32 * q ≤ p * 2 ^ 14 ∧
    500 * p ≤ 16000 * q := by
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega
  rcases cases with hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj
  all_goals (subst j; unfold Cbrt16Scale; decide)

theorem tailCbrt16ScaledInputs (x t : FV .f32) (sign : Bool)
    (inputFinite : x.isfinite = true) (inputNonzero : x.iszero = false)
    (inputSign : x.signbit = sign)
    (inputLow : 102 ≤ x.expField) (inputHigh : x.expField ≤ 143)
    (seed : CbrtMagnitudeBand t sign 1 (2 ^ 9) 64 1)
    (seedLow : (x.expField : Int) + 251 ≤ 3 * (t.expField : Int))
    (seedHigh : 3 * (t.expField : Int) ≤ (x.expField : Int) + 254) :
    ∃ p q : Nat, Cbrt16Scale p q ∧
      CbrtMagnitudeBand x sign (p * p * p) (q * q * q)
        (8 * p * p * p) (q * q * q) ∧
      CbrtMagnitudeBand t sign p (2 * q) (4 * p) q ∧
      32 * q ≤ p * 2 ^ 14 ∧ 500 * p ≤ 16000 * q := by
  let j := (x.expField - 100) / 3
  have range : j ≤ 14 := by dsimp only [j]; omega
  have lowerField : 100 + 3 * j ≤ x.expField := by dsimp only [j]; omega
  have upperField : x.expField ≤ 102 + 3 * j := by dsimp only [j]; omega
  have seedLowerField : 117 + j ≤ t.expField := by omega
  have seedUpperField : t.expField ≤ 118 + j := by omega
  have rawInput := cbrtF16_fieldBin x sign (100 + 3 * j) (102 + 3 * j)
    inputFinite inputNonzero inputSign (by omega) lowerField upperField (by omega)
  have rawSeed := cbrtF16_fieldBin t sign (117 + j) (118 + j)
    seed.finite seed.nonzero seed.signbit (by omega) seedLowerField seedUpperField (by omega)
  have arithmetic := tailCbrt16ScaleArithmetic j range
  dsimp only at arithmetic
  refine ⟨2 ^ (j - 9), 2 ^ (9 - j), arithmetic.1, ?_, ?_,
    arithmetic.2.2.2.2.2.1, arithmetic.2.2.2.2.2.2⟩
  · exact cbrtI_bandWiden rawInput (Nat.pow_pos (by decide))
      (Nat.pow_pos (by decide)) arithmetic.2.1 arithmetic.2.2.1
  · exact cbrtI_bandWiden rawSeed (Nat.pow_pos (by decide))
      (Nat.pow_pos (by decide)) arithmetic.2.2.2.1 arithmetic.2.2.2.2.1

theorem tailCbrt16FiniteFull (a : FV .f16)
    (finite : a.isfinite = true) (nonzero : a.iszero = false) :
    let output := JuliaLean.base.special.cbrt.cbrt16 a
    output.isfinite = true ∧ output.iszero = false ∧ output.signbit = a.signbit := by
  let x : FV .f32 := FP.conv a
  let u := Bits.poshighword32 x
  let v := (u / 3 + 0x2a5119f2) % 2 ^ 32
  let t := FP.copysign (Bits.fromhighword32 v) x
  let step (z : FV .f32) := FP.mul (FP.lit .f32 0x3eaaaaab)
    (FP.add (FP.mul (FP.ofInt .f32 2) z) (FP.div x (FP.mul z z)))
  have convertedInput := cbrtF16_converted a finite nonzero
  change x.isfinite = true ∧ x.iszero = false ∧ x.signbit = a.signbit ∧
    0 < x.expField ∧ 102 ≤ x.expField ∧ x.expField ≤ 143 at convertedInput
  have seed := cbrtF16_seedBand x convertedInput.2.2.2.2.1 convertedInput.2.2.2.2.2
  change CbrtMagnitudeBand t x.signbit 1 (2 ^ 9) 64 1 ∧
    (x.expField : Int) + 251 ≤ 3 * (t.expField : Int) ∧
    3 * (t.expField : Int) ≤ (x.expField : Int) + 254 at seed
  have seedSign : CbrtMagnitudeBand t a.signbit 1 (2 ^ 9) 64 1 := by
    rw [← convertedInput.2.2.1]
    exact seed.1
  obtain ⟨p, q, scale, input, scaledSeed, lowerScale, upperScale⟩ :=
    tailCbrt16ScaledInputs x t a.signbit convertedInput.1 convertedInput.2.1
      convertedInput.2.2.1 convertedInput.2.2.2.2.1 convertedInput.2.2.2.2.2
      seedSign seed.2.1 seed.2.2
  have first : CbrtMagnitudeBand (step t) a.signbit p (8 * q) (34 * p) q :=
    tailCbrt16FirstScaled p q x t a.signbit scale input scaledSeed
  have second : CbrtMagnitudeBand (step (step t)) a.signbit p (32 * q) (500 * p) q :=
    tailCbrt16SecondScaled p q x (step t) a.signbit scale input first
  have qpos : 0 < q := by
    unfold Cbrt16Scale at scale
    rcases scale with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  have final : CbrtMagnitudeBand (step (step t)) a.signbit 1 (2 ^ 14) 16000 1 :=
    cbrtI_bandWiden second (Nat.mul_pos (by decide) qpos) qpos
      (by simpa only [Nat.one_mul] using lowerScale)
      (by simpa only [Nat.mul_one] using upperScale)
  have lower : (step (step t)).toRat.2 * 2 ^ (-14 : Int).toNat ≤
      (step (step t)).toRat.1.natAbs * 2 ^ (-(-14 : Int)).toNat := by
    change (step (step t)).toRat.2 * 1 ≤ (step (step t)).toRat.1.natAbs * 2 ^ 14
    simpa only [Nat.one_mul, Nat.mul_one] using final.lower
  have upper : (step (step t)).toRat.1.natAbs * 2 ^ (-(15 : Int)).toNat <
      (step (step t)).toRat.2 * 2 ^ (15 : Int).toNat := by
    change (step (step t)).toRat.1.natAbs * 1 < (step (step t)).toRat.2 * 32768
    have bound := final.upper
    have positive := final.denominator
    omega
  have converted := cbrtW_convertWindow (source := single) (target := half)
    (step (step t)) (by decide) (by decide) final.normal final.finite (-14) 15
    (by decide) (by decide) lower upper
  have outputClass :
      (FP.conv (step (step t)) : FV .f16).isfinite = true ∧
      (FP.conv (step (step t)) : FV .f16).iszero = false ∧
      (FP.conv (step (step t)) : FV .f16).signbit = a.signbit :=
    ⟨converted.1.1, converted.1.2.1, converted.1.2.2.1.trans final.signbit⟩
  simpa only [JuliaLean.base.special.cbrt.cbrt16, FP.isfinite, FP.iszero,
    finite, nonzero, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false]
    using outputClass

end JuliaLean.Proofs.base.special.cbrtArchiveSectionA
