import JuliaLean.Proofs.base.special.cbrt.Bands

set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

namespace JuliaLean.Proofs.base.special.cbrtArchiveSectionA

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov

theorem cbrtR_f64MuladdEquation (x y z : Float.F64)
    (finiteX : Float.F64.isfinite x = true) (finiteY : Float.F64.isfinite y = true)
    (finiteZ : Float.F64.isfinite z = true) :
    Float.F64.muladd x y z =
      Float.F64.roundRat
        ((Float.F64.toRat x).1 * (Float.F64.toRat y).1 * ((Float.F64.toRat z).2 : Int) +
          (Float.F64.toRat z).1 * (((Float.F64.toRat x).2 * (Float.F64.toRat y).2 : Nat) : Int))
        ((Float.F64.toRat x).2 * (Float.F64.toRat y).2 * (Float.F64.toRat z).2)
        ((Float.F64.signbit x != Float.F64.signbit y) && Float.F64.signbit z) := by
  simp only [Float.F64.muladd, Float.F64.fma, cbrtR_f64FiniteNotNaN x finiteX,
    cbrtR_f64FiniteNotNaN y finiteY, cbrtR_f64FiniteNotNaN z finiteZ,
    cbrtR_f64FiniteNotInf x finiteX, cbrtR_f64FiniteNotInf y finiteY,
    cbrtR_f64FiniteNotInf z finiteZ, Bool.false_eq_true, ite_false,
    Bool.false_and, Bool.and_false, Bool.false_or]

theorem tailCbrtPreciseQuotientRelative (n d : Nat)
    (positive : 0 < d) (large : 2048 * d ≤ n) :
    4095 * n ≤ 4096 * Fl.roundQuotient n d * d ∧
      4096 * Fl.roundQuotient n d * d ≤ 4097 * n := by
  obtain ⟨lower, upper⟩ := cbrtR_roundQuotientHalfError n d positive
  have low := Nat.mul_le_mul_left 2048 lower
  have high := Nat.mul_le_mul_left 2048 upper
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at low high
  simp only [Nat.mul_assoc]
  omega

theorem tailCbrtPreciseRoundRatRelative {f : Fmt} (n : Int) (d : Nat) (zeroSign : Bool)
    (precision : 11 ≤ f.sb) (numerator : n ≠ 0) (denominator : 0 < d)
    (exponentLow : 1 - (f.bias : Int) ≤ Fl.floorLog2Rat n.natAbs d)
    (exponentHigh : Fl.floorLog2Rat n.natAbs d + 1 < (f.emax : Int) - f.bias) :
    let r := (Fl.roundRat n d zeroSign : Fl f)
    4095 * n.natAbs * r.toRat.2 ≤ 4096 * r.toRat.1.natAbs * d ∧
      4096 * r.toRat.1.natAbs * d ≤ 4097 * n.natAbs * r.toRat.2 := by
  let e := Fl.floorLog2Rat n.natAbs d
  let k := e - f.sb
  let up := 2 ^ k.toNat
  let down := 2 ^ (-k).toNat
  let scaledN := n.natAbs * down
  let scaledD := d * up
  let q := Fl.roundQuotient scaledN scaledD
  let r := (Fl.roundRat n d zeroSign : Fl f)
  have magnitudePositive : 0 < n.natAbs := Int.natAbs_pos.mpr numerator
  have nonzeroDenominator : d ≠ 0 := by omega
  have noOverflow : ¬ Fl.floorLog2Rat n.natAbs d ≥ (f.emax : Int) - f.bias := by omega
  have noUnderflow : ¬ Fl.floorLog2Rat n.natAbs d < -((f.bias : Int) + f.sb) - 1 := by omega
  have selected : max (Fl.floorLog2Rat n.natAbs d - f.sb) (1 - (f.bias : Int) - f.sb) = k := by
    dsimp only [e, k]
    omega
  have scaledPair :
      (if k ≥ 0 then (n.natAbs, d * 2 ^ k.toNat)
        else (n.natAbs * 2 ^ (-k).toNat, d)) = (scaledN, scaledD) := by
    by_cases nonnegative : k ≥ 0
    · have negativeZero : (-k).toNat = 0 := by omega
      simp only [nonnegative, ite_true, scaledN, scaledD, down, up,
        negativeZero, Nat.pow_zero, Nat.mul_one]
    · have positiveZero : k.toNat = 0 := by omega
      simp only [nonnegative, ite_false, scaledN, scaledD, down, up,
        positiveZero, Nat.pow_zero, Nat.mul_one]
  have formula : r = Fl.packRounded (decide (n < 0)) q k := by
    simp only [r, Fl.roundRat, beq_iff_eq, nonzeroDenominator, numerator, ite_false,
      noOverflow, noUnderflow, selected, scaledPair]
    rfl
  have mantissaLow : 2 ^ f.sb ≤ q := by
    have lower := cbrtR_scaled_roundQuotient_lower_bound n.natAbs d f.sb k
      magnitudePositive denominator (by dsimp only [k, e]; omega)
    simpa only [scaledPair] using lower
  have mantissaHigh : q ≤ 2 ^ (f.sb + 1) := by
    have upper := cbrtR_scaled_roundQuotient_bound n.natAbs d f.sb k
      denominator (by dsimp only [k, e]; omega)
    simpa only [scaledPair] using upper
  have magnitude := cbrtR_packMagnitude (f := f) (decide (n < 0)) q k
    mantissaLow mantissaHigh (by dsimp only [k, e]; omega)
    (by dsimp only [k, e]; omega)
  rw [← formula] at magnitude
  change r.toRat.1.natAbs * down = q * up * r.toRat.2 at magnitude
  have scaledDPositive : 0 < scaledD := Nat.mul_pos denominator (Nat.pow_pos (by decide))
  have downPositive : 0 < down := Nat.pow_pos (by decide)
  have scaledLower : scaledD * 2 ^ f.sb ≤ scaledN := by
    exact cbrtR_scaled_numerator_ge n.natAbs d f.sb k magnitudePositive denominator
      (by dsimp only [k, e]; omega)
  have precisionBound : 2048 ≤ 2 ^ f.sb :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) precision
  have large : 2048 * scaledD ≤ scaledN := by
    have mul := Nat.mul_le_mul_left scaledD precisionBound
    exact Nat.le_trans (by simpa only [Nat.mul_comm] using mul) scaledLower
  obtain ⟨low, high⟩ := tailCbrtPreciseQuotientRelative scaledN scaledD scaledDPositive large
  change 4095 * scaledN ≤ 4096 * q * scaledD at low
  change 4096 * q * scaledD ≤ 4097 * scaledN at high
  have low' := Nat.mul_le_mul_right r.toRat.2 low
  have high' := Nat.mul_le_mul_right r.toRat.2 high
  have regroup : 4096 * q * scaledD * r.toRat.2 =
      4096 * d * (q * up * r.toRat.2) := by
    dsimp only [scaledD]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [regroup, ← magnitude] at low' high'
  dsimp only
  constructor
  · apply Nat.le_of_mul_le_mul_right (c := down)
    · simpa only [scaledN, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using low'
    · exact downPositive
  · apply Nat.le_of_mul_le_mul_right (c := down)
    · simpa only [scaledN, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using high'
    · exact downPositive

theorem tailCbrtPreciseRoundRatWindow {f : Fmt} (n : Int) (d : Nat) (zeroSign : Bool)
    (low high : Int) (precision : 11 ≤ f.sb)
    (numerator : n ≠ 0) (denominator : 0 < d)
    (normalLow : 1 - (f.bias : Int) ≤ low)
    (normalHigh : high ≤ (f.emax : Int) - f.bias - 1)
    (lower : d * 2 ^ low.toNat ≤ n.natAbs * 2 ^ (-low).toNat)
    (upper : n.natAbs * 2 ^ (-high).toNat < d * 2 ^ high.toNat) :
    let r := (Fl.roundRat n d zeroSign : Fl f)
    (r.isfinite = true ∧ r.iszero = false ∧ r.signbit = decide (n < 0) ∧
      0 < r.expField) ∧
      (4095 * n.natAbs * r.toRat.2 ≤ 4096 * r.toRat.1.natAbs * d ∧
       4096 * r.toRat.1.natAbs * d ≤ 4097 * n.natAbs * r.toRat.2) := by
  have magnitudePositive : 0 < n.natAbs := Int.natAbs_pos.mpr numerator
  have exponentLow : low ≤ Fl.floorLog2Rat n.natAbs d := by
    have h := cbrtR_exponentGeOfScaled n.natAbs d 0 low denominator
      (by simpa only [Nat.pow_zero, Nat.mul_one] using lower)
    simpa only [Int.natCast_zero, Int.add_zero] using h
  have exponentHigh := cbrtR_exponentLtOfScaled n.natAbs d high
    magnitudePositive denominator upper
  exact ⟨cbrtR_roundRatNormal n d zeroSign numerator denominator (by omega) (by omega),
    tailCbrtPreciseRoundRatRelative n d zeroSign precision numerator denominator (by omega) (by omega)⟩

theorem tailCbrtPreciseF64RoundRatWindow (n : Int) (d : Nat) (s : Bool)
    (low high : Int) (numerator : n ≠ 0) (denominator : 0 < d)
    (normalLow : -1022 ≤ low) (normalHigh : high ≤ 1023)
    (lower : d * 2 ^ low.toNat ≤ n.natAbs * 2 ^ (-low).toNat)
    (upper : n.natAbs * 2 ^ (-high).toNat < d * 2 ^ high.toNat) :
    let r := Float.F64.roundRat n d s
    (Float.F64.isfinite r = true ∧ Float.F64.iszero r = false ∧
      Float.F64.signbit r = decide (n < 0) ∧ 0 < Float.F64.exponentField r) ∧
      (4095 * n.natAbs * (Float.F64.toRat r).2 ≤
        4096 * (Float.F64.toRat r).1.natAbs * d ∧
       4096 * (Float.F64.toRat r).1.natAbs * d ≤
        4097 * n.natAbs * (Float.F64.toRat r).2) := by
  have exponentLow : low ≤ Fl.floorLog2Rat n.natAbs d := by
    have h := cbrtR_exponentGeOfScaled n.natAbs d 0 low denominator
      (by simpa only [Nat.pow_zero, Nat.mul_one] using lower)
    simpa only [Int.natCast_zero, Int.add_zero] using h
  have exponentHigh := cbrtR_exponentLtOfScaled n.natAbs d high
    (Int.natAbs_pos.mpr numerator) denominator upper
  have bridge := cbrtR_ofF64RoundRat n d s numerator denominator (by omega) (by omega)
  have hlow : 1 - (double.bias : Int) ≤ low := by
    have : 1 - (double.bias : Int) = -1022 := by decide
    omega
  have hhigh : high ≤ (double.emax : Int) - double.bias - 1 := by
    have : (double.emax : Int) - double.bias - 1 = 1023 := by decide
    omega
  have rounded := tailCbrtPreciseRoundRatWindow (f := double) n d s low high (by decide)
    numerator denominator hlow hhigh lower upper
  change Fl.ofF64 (Float.F64.roundRat n d s) = (Fl.roundRat n d s : Fl double) at bridge
  rw [← bridge] at rounded
  simpa only [cbrtR_ofF64Finite, cbrtR_ofF64Zero, cbrtR_ofF64Signbit, cbrtR_ofF64ToRat,
    cbrtR_ofF64Exponent]
    using rounded

theorem cbrtL_differenceLower (n m : Int) (p q bound : Nat)
    (pBound : p ≤ bound) (qBound : q ≤ bound)
    (nonzero : n * (2 ^ q : Nat) - m * (2 ^ p : Nat) ≠ 0) :
    2 ^ p * 2 ^ q ≤
      (n * (2 ^ q : Nat) - m * (2 ^ p : Nat)).natAbs * 2 ^ bound := by
  by_cases order : p ≤ q
  · have power : 2 ^ q = 2 ^ (q - p) * 2 ^ p := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have factor : n * (2 ^ q : Nat) - m * (2 ^ p : Nat) =
        (n * (2 ^ (q - p) : Nat) - m) * (2 ^ p : Nat) := by
      rw [power]
      simp only [Int.natCast_mul, Int.sub_mul, Int.mul_assoc]
    have coefficient : n * (2 ^ (q - p) : Nat) - m ≠ 0 := by
      intro zero
      apply nonzero
      rw [factor, zero, Int.zero_mul]
    have magnitude : 1 ≤ (n * (2 ^ (q - p) : Nat) - m).natAbs := by
      have positive := Int.natAbs_pos.mpr coefficient
      omega
    have minimum : 2 ^ p ≤ (n * (2 ^ q : Nat) - m * (2 ^ p : Nat)).natAbs := by
      rw [factor, Int.natAbs_mul, Int.natAbs_natCast]
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2 ^ p) magnitude
    calc
      2 ^ p * 2 ^ q ≤ 2 ^ p * 2 ^ bound :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) qBound)
      _ ≤ _ := Nat.mul_le_mul_right _ minimum
  · have reversed : q ≤ p := by omega
    have power : 2 ^ p = 2 ^ (p - q) * 2 ^ q := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have factor : n * (2 ^ q : Nat) - m * (2 ^ p : Nat) =
        (n - m * (2 ^ (p - q) : Nat)) * (2 ^ q : Nat) := by
      rw [power]
      simp only [Int.natCast_mul, Int.sub_mul, Int.mul_assoc]
    have coefficient : n - m * (2 ^ (p - q) : Nat) ≠ 0 := by
      intro zero
      apply nonzero
      rw [factor, zero, Int.zero_mul]
    have magnitude : 1 ≤ (n - m * (2 ^ (p - q) : Nat)).natAbs := by
      have positive := Int.natAbs_pos.mpr coefficient
      omega
    have minimum : 2 ^ q ≤ (n * (2 ^ q : Nat) - m * (2 ^ p : Nat)).natAbs := by
      rw [factor, Int.natAbs_mul, Int.natAbs_natCast]
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2 ^ q) magnitude
    calc
      2 ^ p * 2 ^ q = 2 ^ q * 2 ^ p := Nat.mul_comm _ _
      _ ≤ 2 ^ q * 2 ^ bound :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) pBound)
      _ ≤ _ := Nat.mul_le_mul_right _ minimum

theorem cbrtL_denominatorExponent {f : Fmt} (x : Fl f) (low : Nat)
    (normal : 0 < x.expField) (finite : x.isfinite = true)
    (lower : x.toRat.2 ≤ x.toRat.1.natAbs * 2 ^ low) :
    ∃ power : Nat, power ≤ low + f.sb ∧ x.toRat.2 = 2 ^ power := by
  have parts := cbrtW_normalParts x normal finite
  dsimp only at parts
  have fraction : x.frac < 2 ^ f.sb := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have mantissaLow : 2 ^ f.sb ≤ x.frac + 2 ^ f.sb := by omega
  have mantissaHigh : x.frac + 2 ^ f.sb < 2 ^ (f.sb + 1) := by
    rw [Nat.pow_succ]
    omega
  have floor : Fl.floorLog2Rat x.toRat.1.natAbs x.toRat.2 =
      (x.expField : Int) - f.bias := by
    rw [parts.1, parts.2.1]
    have value := cbrtW_dyadicFloor (x.frac + 2 ^ f.sb) f.sb
      ((x.expField : Int) - f.bias - f.sb) mantissaLow mantissaHigh
    simpa only [Int.sub_add_cancel] using value
  have denominatorPositive : 0 < x.toRat.2 := by
    rw [parts.2.1]
    exact Nat.pow_pos (by decide)
  have negativePart : (-(low : Int)).toNat = 0 := by omega
  have positivePart : (-(-(low : Int))).toNat = low := by omega
  have floorLower := cbrtR_exponentGeOfScaled x.toRat.1.natAbs x.toRat.2 0
    (-(low : Int)) denominatorPositive
    (by simpa only [negativePart, positivePart, Nat.pow_zero, Nat.mul_one] using lower)
  rw [floor] at floorLower
  refine ⟨(-((x.expField : Int) - f.bias - f.sb)).toNat, ?_, parts.2.1⟩
  omega

theorem cbrtL_f64Denominator (x : Float.F64) (low : Nat)
    (normal : 0 < Float.F64.exponentField x) (finite : Float.F64.isfinite x = true)
    (lower : (Float.F64.toRat x).2 ≤ (Float.F64.toRat x).1.natAbs * 2 ^ low) :
    ∃ power : Nat, power ≤ low + 52 ∧ (Float.F64.toRat x).2 = 2 ^ power := by
  have value := cbrtL_denominatorExponent (Fl.ofF64 x) low
    (by simpa only [cbrtR_ofF64Exponent] using normal)
    (by simpa only [cbrtR_ofF64Finite] using finite)
    (by simpa only [cbrtR_ofF64ToRat] using lower)
  rcases value with ⟨power, hp, hden⟩
  exact ⟨power, hp, (cbrtR_ofF64ToRat x).symm ▸ hden⟩

theorem tailCbrtSignedBounds (n m : Int) (d q : Nat)
    (sameSign : decide (m < 0) = decide (n < 0))
    (lower : 4095 * n.natAbs * q ≤ 4096 * m.natAbs * d)
    (upper : 4096 * m.natAbs * d ≤ 4097 * n.natAbs * q) :
    (4096 * n - (n.natAbs : Int)) * (q : Int) ≤ 4096 * m * (d : Int) ∧
      4096 * m * (d : Int) ≤ (4096 * n + (n.natAbs : Int)) * (q : Int) := by
  have lowCast : (4095 : Int) * (n.natAbs : Int) * (q : Int) ≤
      4096 * (m.natAbs : Int) * (d : Int) := by
    have h := Int.ofNat_le.mpr lower
    simp only [Int.natCast_mul] at h
    omega
  have highCast : (4096 : Int) * (m.natAbs : Int) * (d : Int) ≤
      4097 * (n.natAbs : Int) * (q : Int) := by
    have h := Int.ofNat_le.mpr upper
    simp only [Int.natCast_mul] at h
    omega
  by_cases negative : n < 0
  · have negativeM : m < 0 := by
      have sign : decide (m < 0) = true := sameSign.trans (by simp [negative])
      simpa only [decide_eq_true_eq] using sign
    rw [Int.ofNat_natAbs_of_nonpos (by omega : n ≤ 0),
      Int.ofNat_natAbs_of_nonpos (by omega : m ≤ 0)] at lowCast highCast
    rw [Int.ofNat_natAbs_of_nonpos (by omega : n ≤ 0)]
    simp only [Int.mul_neg, Int.neg_mul, Int.sub_neg, Int.add_mul,
      Int.sub_mul, Int.mul_assoc] at lowCast highCast ⊢
    omega
  · have nonnegativeM : 0 ≤ m := by
      have sign : decide (m < 0) = false := sameSign.trans (by simp [negative])
      simp only [decide_eq_false_iff_not] at sign
      omega
    rw [Int.natAbs_of_nonneg (by omega : 0 ≤ n),
      Int.natAbs_of_nonneg nonnegativeM] at lowCast highCast
    rw [Int.natAbs_of_nonneg (by omega : 0 ≤ n)]
    simp only [Int.add_mul, Int.sub_mul, Int.mul_assoc] at lowCast highCast ⊢
    omega

theorem tailCbrtF64ZeroFacts (sign : Bool) :
    Float.F64.isfinite (Float.F64.zero sign) = true ∧
      (Float.F64.toRat (Float.F64.zero sign)).1 = 0 ∧
      0 < (Float.F64.toRat (Float.F64.zero sign)).2 := by
  cases sign <;> refine ⟨rfl, rfl, ?_⟩
  all_goals
    change 0 < 2 ^ 1074
    exact Nat.pow_pos (by decide)

theorem tailCbrtF64RoundSigned (n : Int) (d : Nat) (sign : Bool)
    (low high : Int) (denominator : 0 < d)
    (normalLow : -1022 ≤ low) (normalHigh : high ≤ 1023)
    (lower : n ≠ 0 → d * 2 ^ low.toNat ≤ n.natAbs * 2 ^ (-low).toNat)
    (upper : n ≠ 0 → n.natAbs * 2 ^ (-high).toNat < d * 2 ^ high.toNat) :
    let y := Float.F64.roundRat n d sign
    Float.F64.isfinite y = true ∧ 0 < (Float.F64.toRat y).2 ∧
      (4096 * n - (n.natAbs : Int)) * ((Float.F64.toRat y).2 : Int) ≤
        4096 * (Float.F64.toRat y).1 * (d : Int) ∧
      4096 * (Float.F64.toRat y).1 * (d : Int) ≤
        (4096 * n + (n.natAbs : Int)) * ((Float.F64.toRat y).2 : Int) := by
  by_cases zero : n = 0
  · subst n
    have nonzeroD : d ≠ 0 := by omega
    have rounded : Float.F64.roundRat 0 d sign = Float.F64.zero sign := by
      simp only [Float.F64.roundRat, beq_iff_eq, nonzeroD, ite_false, ite_true]
    have facts := tailCbrtF64ZeroFacts sign
    dsimp only
    simp only [rounded]
    refine ⟨facts.1, facts.2.2, ?_, ?_⟩ <;> simp [facts.2.1]
  · let y := Float.F64.roundRat n d sign
    have rounded := tailCbrtPreciseF64RoundRatWindow n d sign low high zero denominator
      normalLow normalHigh (lower zero) (upper zero)
    have yFinite : (Fl.ofF64 y).isfinite = true := by
      rw [cbrtR_ofF64Finite]
      exact rounded.1.1
    have yNormal : 0 < (Fl.ofF64 y).expField := by
      rw [cbrtR_ofF64Exponent]
      exact rounded.1.2.2.2
    have facts := cbrtI_normalFacts (Fl.ofF64 y) yNormal yFinite
    have ySign : decide ((Float.F64.toRat y).1 < 0) = decide (n < 0) := by
      have h := facts.2.2
      rw [cbrtR_ofF64ToRat, cbrtR_ofF64Signbit] at h
      exact h.trans rounded.1.2.2.1
    have signed := tailCbrtSignedBounds n (Float.F64.toRat y).1 d
      (Float.F64.toRat y).2 ySign rounded.2.1 rounded.2.2
    have yDenominator : 0 < (Float.F64.toRat y).2 := by
      simpa only [cbrtR_ofF64ToRat] using facts.1
    exact ⟨rounded.1.1, yDenominator, signed.1, signed.2⟩

theorem tailCbrtSignedLowerTransfer
    (n m : Int) (d q D P N : Nat)
    (denominator : 0 < d) (outputDenominator : 0 < q) (boundDenominator : 0 < D)
    (inputLower : ((P : Int) - (N : Int)) * (d : Int) ≤ n * (D : Int))
    (roundedLower : (4096 * n - (n.natAbs : Int)) * (q : Int) ≤
      4096 * m * (d : Int)) :
    ((4095 : Int) * (P : Int) - 4097 * (N : Int)) * (q : Int) ≤
      4096 * m * (D : Int) := by
  have dPositive : (0 : Int) < (d : Int) := by omega
  have qNonnegative : (0 : Int) ≤ (q : Int) := by omega
  have DNonnegative : (0 : Int) ≤ (D : Int) := by omega
  have PNonnegative : (0 : Int) ≤ (P : Int) := by omega
  have NNonnegative : (0 : Int) ≤ (N : Int) := by omega
  have pointwise :
      ((4095 : Int) * (P : Int) - 4097 * (N : Int)) * (d : Int) ≤
        (4096 * n - (n.natAbs : Int)) * (D : Int) := by
    by_cases negative : n < 0
    · rw [Int.ofNat_natAbs_of_nonpos (by omega : n ≤ 0)]
      have scale := Int.mul_le_mul_of_nonneg_left inputLower
        (by decide : (0 : Int) ≤ 4097)
      have positive := Int.mul_nonneg PNonnegative (show (0 : Int) ≤ d by omega)
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_neg, Int.sub_neg,
        Int.add_mul, Int.mul_assoc] at scale ⊢
      omega
    · rw [Int.natAbs_of_nonneg (by omega : 0 ≤ n)]
      have scale := Int.mul_le_mul_of_nonneg_left inputLower
        (by decide : (0 : Int) ≤ 4095)
      have positive := Int.mul_nonneg NNonnegative (show (0 : Int) ≤ d by omega)
      simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_assoc] at scale ⊢
      omega
  have first := Int.mul_le_mul_of_nonneg_right pointwise qNonnegative
  have second := Int.mul_le_mul_of_nonneg_right roundedLower DNonnegative
  have middle : (4096 * n - (n.natAbs : Int)) * (D : Int) * (q : Int) =
      (4096 * n - (n.natAbs : Int)) * (q : Int) * (D : Int) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [middle] at first
  have combined := Int.le_trans first second
  apply Classical.byContradiction
  intro contrary
  have strict : 4096 * m * (D : Int) <
      ((4095 : Int) * (P : Int) - 4097 * (N : Int)) * (q : Int) := by omega
  have multiplied := Int.mul_lt_mul_of_pos_right strict dPositive
  have comparison :
      (((4095 : Int) * (P : Int) - 4097 * (N : Int)) * (q : Int)) * (d : Int) ≤
        (4096 * m * (D : Int)) * (d : Int) := by
    simpa only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using combined
  omega

theorem tailCbrtIntSquareNonnegative (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by omega
    have h := Int.mul_nonneg hneg hneg
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using h

theorem tailCbrtLinearSquare (a b m n : Int) :
    (m * a - n * b) * (m * a - n * b) =
      (m * m) * (a * a) - (m * n + m * n) * (a * b) +
        (n * n) * (b * b) := by
  have aa : m * a * (m * a) = (m * m) * (a * a) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have ab : m * a * (n * b) = (m * n) * (a * b) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have ba : n * b * (m * a) = (m * n) * (a * b) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have bb : n * b * (n * b) = (n * n) * (b * b) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, aa, ab, ba, bb, Int.add_mul]
  omega

theorem tailCbrtQuarticCertificate (a b c : Int) :
    6718720 * (29 * (a * a) - 152 * (a * b) + 324 * (b * b) -
      378 * (b * c) + 375 * (c * c)) =
      57920 * ((58 * a - 152 * b) * (58 * a - 152 * b)) +
        (28960 * b - 43848 * c) * (28960 * b - 43848 * c) +
        596872896 * (c * c) := by
  rw [tailCbrtLinearSquare a b 58 152,
    tailCbrtLinearSquare b c 28960 43848]
  simp only [Int.mul_add, Int.mul_sub,
    ← Int.mul_assoc 6718720, ← Int.mul_assoc 57920]
  omega

theorem tailCbrtQuarticLower (a b c : Int) :
    80 * (c * c) ≤ 29 * (a * a) - 152 * (a * b) + 324 * (b * b) -
      378 * (b * c) + 375 * (c * c) := by
  have first := tailCbrtIntSquareNonnegative (58 * a - 152 * b)
  have second := tailCbrtIntSquareNonnegative (28960 * b - 43848 * c)
  have last := tailCbrtIntSquareNonnegative c
  have identity := tailCbrtQuarticCertificate a b c
  omega

theorem tailCbrtQuarticHomogeneous (n d : Int) :
    80 * ((d * d) * (d * d)) ≤
      29 * ((n * n) * (n * n)) - 152 * ((n * n) * (n * d)) +
        324 * ((n * d) * (n * d)) - 378 * ((n * d) * (d * d)) +
        375 * ((d * d) * (d * d)) :=
  tailCbrtQuarticLower (n * n) (n * d) (d * d)

theorem tailCbrtQuadraticLower (n d : Int) :
    250 * (d * d) ≤ 324 * (n * n) - 378 * (n * d) + 375 * (d * d) := by
  have identity :
      1296 * (324 * (n * n) - 378 * (n * d) + 375 * (d * d)) =
        (648 * n - 378 * d) * (648 * n - 378 * d) + 343116 * (d * d) := by
    rw [tailCbrtLinearSquare n d 648 378]
    simp only [Int.mul_add, Int.mul_sub, ← Int.mul_assoc 1296]
    omega
  have square := tailCbrtIntSquareNonnegative (648 * n - 378 * d)
  have denominator := tailCbrtIntSquareNonnegative d
  omega

theorem tailCbrtQuadraticCoefficientLower
    (n d scale a b c : Int) (hn : 0 ≤ n) (hd : 0 ≤ d)
    (hscale : 0 ≤ scale)
    (ha : 375 * scale ≤ 200 * a)
    (hb : 200 * b ≤ 378 * scale)
    (hc : 324 * scale ≤ 200 * c) :
    250 * scale * (d * d) ≤
      200 * (a * (d * d) - b * (n * d) + c * (n * n)) := by
  have ca := Int.mul_le_mul_of_nonneg_right ha (Int.mul_nonneg hd hd)
  have cb := Int.mul_le_mul_of_nonneg_right hb (Int.mul_nonneg hn hd)
  have cc := Int.mul_le_mul_of_nonneg_right hc (Int.mul_nonneg hn hn)
  have lower := Int.mul_le_mul_of_nonneg_left (tailCbrtQuadraticLower n d) hscale
  simp only [Int.mul_add, Int.mul_sub] at lower ⊢
  rw [Int.mul_left_comm scale 250 _, Int.mul_left_comm scale 324 _,
    Int.mul_left_comm scale 378 _, Int.mul_left_comm scale 375 _] at lower
  simp only [Int.mul_assoc] at ca cb cc ⊢
  omega

theorem tailCbrtPolynomialCoefficientLower
    (n d scale a b c e f : Int) (hn : 0 ≤ n) (hd : 0 ≤ d)
    (hscale : 0 ≤ scale)
    (ha : 375 * scale ≤ 200 * a)
    (hb : 200 * b ≤ 378 * scale)
    (hc : 324 * scale ≤ 200 * c)
    (he : 200 * e ≤ 152 * scale)
    (hf : 29 * scale ≤ 200 * f) :
    80 * scale * ((d * d) * (d * d)) ≤
      200 * (a * ((d * d) * (d * d)) - b * ((n * d) * (d * d)) +
        c * ((n * d) * (n * d)) - e * ((n * n) * (n * d)) +
        f * ((n * n) * (n * n))) := by
  have hnn := Int.mul_nonneg hn hn
  have hnd := Int.mul_nonneg hn hd
  have hdd := Int.mul_nonneg hd hd
  have h0 := Int.mul_nonneg hdd hdd
  have h1 := Int.mul_nonneg hnd hdd
  have h2 := Int.mul_nonneg hnd hnd
  have h3 := Int.mul_nonneg hnn hnd
  have h4 := Int.mul_nonneg hnn hnn
  have ca := Int.mul_le_mul_of_nonneg_right ha h0
  have cb := Int.mul_le_mul_of_nonneg_right hb h1
  have cc := Int.mul_le_mul_of_nonneg_right hc h2
  have ce := Int.mul_le_mul_of_nonneg_right he h3
  have cf := Int.mul_le_mul_of_nonneg_right hf h4
  have lower := Int.mul_le_mul_of_nonneg_left (tailCbrtQuarticHomogeneous n d) hscale
  simp only [Int.mul_add, Int.mul_sub] at lower ⊢
  rw [Int.mul_left_comm scale 80 _, Int.mul_left_comm scale 29 _,
    Int.mul_left_comm scale 152 _, Int.mul_left_comm scale 324 _,
    Int.mul_left_comm scale 378 _, Int.mul_left_comm scale 375 _] at lower
  simp only [Int.mul_assoc] at ca cb cc ce cf lower ⊢
  omega

theorem tailCbrtSignedAffineInput
    (r s A L P N D h q : Int) (hr : 0 ≤ r) (hs : 0 ≤ s) (hL : 0 ≤ L)
    (bound : (P - N) * q ≤ h * D) :
    (A * s * D + P * r * L - N * r * L) * (s * q * L) ≤
      (r * h * L + A * s * q) * (L * s * D) := by
  have multiplier : 0 ≤ r * s * L * L :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hr hs) hL) hL
  have scaled := Int.mul_le_mul_of_nonneg_left bound multiplier
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add] at scaled ⊢
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at scaled ⊢
  omega

theorem tailCbrtCancelIntFactor (a b k : Int) (positive : 0 < k)
    (bound : a * k ≤ b * k) : a ≤ b := by
  apply Classical.byContradiction
  intro contrary
  have strict : b < a := by omega
  have multiplied := Int.mul_lt_mul_of_pos_right strict positive
  omega

theorem tailCbrtExactHornerOuterLower
    (r s A B C L h q : Int) (hr : 0 ≤ r) (hs : 0 < s)
    (hq : 0 ≤ q) (hL : 0 ≤ L)
    (ha : 375 * (4096 * L) ≤ 200 * (4096 * A))
    (hb : 200 * (4097 * B) ≤ 378 * (4096 * L))
    (hc : 324 * (4096 * L) ≤ 200 * (4095 * C))
    (inner : (4095 * C * r - 4097 * B * s) * q ≤ 4096 * h * (L * s)) :
    5 * (s * q * L) ≤ 4 * (r * h * L + A * s * q) := by
  let H := (4096 * A) * (s * s) - (4097 * B) * (r * s) +
    (4095 * C) * (r * r)
  let value := r * h * L + A * s * q
  have quadratic := tailCbrtQuadraticCoefficientLower r s (4096 * L)
    (4096 * A) (4097 * B) (4095 * C) hr (by omega)
    (Int.mul_nonneg (by decide) hL) ha hb hc
  have lower : 5 * (4096 * L) * (s * s) ≤ 4 * H := by
    dsimp only [H]
    simp only [Int.mul_assoc] at quadratic ⊢
    omega
  have innerScaled := Int.mul_le_mul_of_nonneg_left inner hr
  have valueLower : H * q ≤ (4096 * s) * value := by
    dsimp only [H, value]
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul] at innerScaled ⊢
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at innerScaled ⊢
    omega
  have left := Int.mul_le_mul_of_nonneg_right lower hq
  have right := Int.mul_le_mul_of_nonneg_left valueLower (by decide : (0 : Int) ≤ 4)
  simp only [Int.mul_assoc] at left right
  have combined := Int.le_trans left right
  have cancel : (5 * (s * q * L)) * (4096 * s) ≤
      (4 * value) * (4096 * s) := by
    simpa only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using combined
  exact tailCbrtCancelIntFactor _ _ (4096 * s) (Int.mul_pos (by decide) hs) cancel

theorem tailCbrtSignedEnvelopeRescale
    (n N m : Int) (d D q : Nat) (denominator : 0 < d)
    (sameRatio : n * (D : Int) = N * (d : Int))
    (bound : (4096 * n - (n.natAbs : Int)) * (q : Int) ≤
      4096 * m * (d : Int)) :
    (4096 * N - (N.natAbs : Int)) * (q : Int) ≤
      4096 * m * (D : Int) := by
  have magnitude : (n.natAbs : Int) * (D : Int) =
      (N.natAbs : Int) * (d : Int) := by
    have h := congrArg (fun value : Int => (value.natAbs : Int)) sameRatio
    simpa only [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul] using h
  have left :
      ((4096 * n - (n.natAbs : Int)) * (q : Int)) * (D : Int) =
        ((4096 * N - (N.natAbs : Int)) * (q : Int)) * (d : Int) := by
    calc
      _ = (4096 * (n * (D : Int)) - (n.natAbs : Int) * (D : Int)) * (q : Int) := by
        simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = (4096 * (N * (d : Int)) - (N.natAbs : Int) * (d : Int)) * (q : Int) := by
        rw [sameRatio, magnitude]
      _ = _ := by
        simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have scaled := Int.mul_le_mul_of_nonneg_right bound (show (0 : Int) ≤ D by omega)
  rw [left] at scaled
  have right : 4096 * m * (d : Int) * (D : Int) =
      (4096 * m * (D : Int)) * (d : Int) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [right] at scaled
  exact tailCbrtCancelIntFactor _ _ (d : Int) (by omega) scaled

theorem tailCbrtSignedProductInput
    (v q h s P N D a b e c : Int)
    (hv : 0 ≤ v) (hs : 0 ≤ s) (hP : 0 ≤ P) (hN : 0 ≤ N)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (signedLower : (P - N) * s ≤ h * D)
    (positiveLower : a * q ≤ v * b)
    (positiveUpper : v * c ≤ e * q) :
    (P * a * c - N * e * b) * (q * s) ≤ v * h * (D * b * c) := by
  have signed := Int.mul_le_mul_of_nonneg_left signedLower
    (Int.mul_nonneg (Int.mul_nonneg hv hb) hc)
  have lower := Int.mul_le_mul_of_nonneg_left positiveLower
    (Int.mul_nonneg (Int.mul_nonneg hP hs) hc)
  have upper := Int.mul_le_mul_of_nonneg_left positiveUpper
    (Int.mul_nonneg (Int.mul_nonneg hN hs) hb)
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add] at signed ⊢
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at signed lower upper ⊢
  omega

theorem tailCbrtRoundedAffineLower
    (r s A L P N D q outDenominator : Nat) (h out : Int)
    (hs : 0 < s) (hL : 0 < L) (hD : 0 < D) (hq : 0 < q)
    (hout : 0 < outDenominator)
    (previous : ((P : Int) - (N : Int)) * (q : Int) ≤ h * (D : Int))
    (rounded :
      (4096 * ((r : Int) * h * (L : Int) + (A : Int) * (s : Int) * (q : Int)) -
        (((r : Int) * h * (L : Int) + (A : Int) * (s : Int) * (q : Int)).natAbs : Int)) *
          (outDenominator : Int) ≤ 4096 * out * ((s * q * L : Nat) : Int)) :
    ((4095 : Int) * ((A * s * D + P * r * L : Nat) : Int) -
      4097 * ((N * r * L : Nat) : Int)) * (outDenominator : Int) ≤
        4096 * out * ((L * s * D : Nat) : Int) := by
  have input := tailCbrtSignedAffineInput (r : Int) (s : Int) (A : Int) (L : Int)
    (P : Int) (N : Int) (D : Int) h (q : Int)
    (by omega) (by omega) (by omega) previous
  apply tailCbrtSignedLowerTransfer
    ((r : Int) * h * (L : Int) + (A : Int) * (s : Int) * (q : Int)) out
    (s * q * L) outDenominator (L * s * D)
    (A * s * D + P * r * L) (N * r * L)
    (Nat.mul_pos (Nat.mul_pos hs hq) hL) hout
    (Nat.mul_pos (Nat.mul_pos hL hs) hD)
  · simpa only [Int.natCast_mul, Int.natCast_add] using input
  · exact rounded

theorem tailCbrtRoundedSignedProductLower
    (v q s P N D a b e c outDenominator : Nat) (h out : Int)
    (hq : 0 < q) (hs : 0 < s) (hD : 0 < D) (hb : 0 < b) (hc : 0 < c)
    (hout : 0 < outDenominator)
    (signedLower : ((P : Int) - (N : Int)) * (s : Int) ≤ h * (D : Int))
    (positiveLower : a * q ≤ v * b)
    (positiveUpper : v * c ≤ e * q)
    (rounded : (4096 * ((v : Int) * h) - (((v : Int) * h).natAbs : Int)) *
      (outDenominator : Int) ≤ 4096 * out * ((q * s : Nat) : Int)) :
    ((4095 : Int) * ((P * a * c : Nat) : Int) -
      4097 * ((N * e * b : Nat) : Int)) * (outDenominator : Int) ≤
      4096 * out * ((D * b * c : Nat) : Int) := by
  have lower : (a : Int) * (q : Int) ≤ (v : Int) * (b : Int) := by
    simpa only [Int.natCast_mul] using Int.ofNat_le.mpr positiveLower
  have upper : (v : Int) * (c : Int) ≤ (e : Int) * (q : Int) := by
    simpa only [Int.natCast_mul] using Int.ofNat_le.mpr positiveUpper
  have input := tailCbrtSignedProductInput (v : Int) (q : Int) h (s : Int)
    (P : Int) (N : Int) (D : Int) (a : Int) (b : Int) (e : Int) (c : Int)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    signedLower lower upper
  apply tailCbrtSignedLowerTransfer ((v : Int) * h) out (q * s) outDenominator
    (D * b * c) (P * a * c) (N * e * b)
    (Nat.mul_pos hq hs) hout (Nat.mul_pos (Nat.mul_pos hD hb) hc)
  · simpa only [Int.natCast_mul] using input
  · exact rounded

theorem tailCbrtHornerPLower
    (r s A B C L q outDenominator : Nat) (h out : Int)
    (hs : 0 < s) (hL : 0 < L) (hq : 0 < q) (hout : 0 < outDenominator)
    (inner :
      (((4095 * C * r : Nat) : Int) - ((4097 * B * s : Nat) : Int)) * (q : Int) ≤
        4096 * h * ((L * s : Nat) : Int))
    (outer :
      (4096 * ((r : Int) * h * (L : Int) + (A : Int) * (s : Int) * (q : Int)) -
        (((r : Int) * h * (L : Int) + (A : Int) * (s : Int) * (q : Int)).natAbs : Int)) *
          (outDenominator : Int) ≤ 4096 * out * ((s * q * L : Nat) : Int)) :
    ((((4095 * 4096 * A : Nat) : Int) * ((s * s : Nat) : Int) -
        ((4097 * 4097 * B : Nat) : Int) * ((r * s : Nat) : Int) +
        ((4095 * 4095 * C : Nat) : Int) * ((r * r : Nat) : Int)) *
          (outDenominator : Int)) ≤
      ((4096 * 4096 * L : Nat) : Int) * out * ((s * s : Nat) : Int) := by
  have previous :
      (((4095 * C * r : Nat) : Int) - ((4097 * B * s : Nat) : Int)) * (q : Int) ≤
        h * ((4096 * L * s : Nat) : Int) := by
    simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at inner ⊢
    omega
  have raw := tailCbrtRoundedAffineLower r s A L (4095 * C * r)
    (4097 * B * s) (4096 * L * s) q outDenominator h out
    hs hL (Nat.mul_pos (Nat.mul_pos (by decide) hL) hs) hq hout previous outer
  apply tailCbrtCancelIntFactor _ _ (L : Int) (by omega)
  simp only [Int.natCast_mul, Int.natCast_add,
    show ((4095 : Nat) : Int) = 4095 from rfl,
    show ((4096 : Nat) : Int) = 4096 from rfl,
    show ((4097 : Nat) : Int) = 4097 from rfl,
    Int.mul_add, Int.add_mul,
    Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at raw ⊢
  omega

theorem tailCbrtHornerVLower
    (r s E D L z zDenominator qDenominator outDenominator : Nat) (q out : Int)
    (hs : 0 < s) (hL : 0 < L) (hzD : 0 < zDenominator)
    (hqD : 0 < qDenominator) (hout : 0 < outDenominator)
    (inner :
      (((4095 * E * r : Nat) : Int) - ((4097 * D * s : Nat) : Int)) *
        (qDenominator : Int) ≤ 4096 * q * ((L * s : Nat) : Int))
    (cubeLow : (4095 * 4095) * ((r * r) * r) * zDenominator ≤
      (4096 * 4096) * z * ((s * s) * s))
    (cubeHigh : (4096 * 4096) * z * ((s * s) * s) ≤
      (4097 * 4097) * ((r * r) * r) * zDenominator)
    (product : (4096 * ((z : Int) * q) - (((z : Int) * q).natAbs : Int)) *
      (outDenominator : Int) ≤ 4096 * out * ((zDenominator * qDenominator : Nat) : Int)) :
    ((((4095 * 4095 * 4095 * 4095 * E : Nat) : Int) * ((r * r * r * r : Nat) : Int) -
        ((4097 * 4097 * 4097 * 4097 * D : Nat) : Int) * ((r * r * r * s : Nat) : Int)) *
          (outDenominator : Int)) ≤
      ((4096 * 4096 * 4096 * 4096 * L : Nat) : Int) * out *
        ((s * s * s * s : Nat) : Int) := by
  have previous :
      (((4095 * E * r : Nat) : Int) - ((4097 * D * s : Nat) : Int)) *
        (qDenominator : Int) ≤ q * ((4096 * L * s : Nat) : Int) := by
    simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at inner ⊢
    omega
  have positive : 0 < 4096 * 4096 * ((s * s) * s) :=
    Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos hs hs) hs)
  have cubeLow' : (4095 * 4095 * ((r * r) * r)) * zDenominator ≤
      z * (4096 * 4096 * ((s * s) * s)) := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using cubeLow
  have cubeHigh' : z * (4096 * 4096 * ((s * s) * s)) ≤
      (4097 * 4097 * ((r * r) * r)) * zDenominator := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using cubeHigh
  have raw := tailCbrtRoundedSignedProductLower z zDenominator qDenominator
    (4095 * E * r) (4097 * D * s) (4096 * L * s)
    (4095 * 4095 * ((r * r) * r)) (4096 * 4096 * ((s * s) * s))
    (4097 * 4097 * ((r * r) * r)) (4096 * 4096 * ((s * s) * s))
    outDenominator q out hzD hqD (Nat.mul_pos (Nat.mul_pos (by decide) hL) hs)
    positive positive hout previous cubeLow' cubeHigh' product
  apply tailCbrtCancelIntFactor _ _ ((4096 * 4096 * ((s * s) * s) : Nat) : Int)
    (by omega)
  simp only [Int.natCast_mul, Int.natCast_add,
    show ((4095 : Nat) : Int) = 4095 from rfl,
    show ((4096 : Nat) : Int) = 4096 from rfl,
    show ((4097 : Nat) : Int) = 4097 from rfl,
    Int.mul_add, Int.add_mul,
    Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at raw ⊢
  omega

theorem tailCbrtAddLowerSameDenominator
    (P V common p pDenominator v vDenominator : Int)
    (hp : 0 ≤ pDenominator) (hv : 0 ≤ vDenominator)
    (pLower : P * pDenominator ≤ p * common)
    (vLower : V * vDenominator ≤ v * common) :
    (P + V) * (pDenominator * vDenominator) ≤
      (p * vDenominator + v * pDenominator) * common := by
  have first := Int.mul_le_mul_of_nonneg_right pLower hv
  have second := Int.mul_le_mul_of_nonneg_right vLower hp
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    at first second ⊢
  omega

theorem tailCbrt64CoefficientRationals :
    (Float.F64.toRat (MathFuncs.lit 0x3ffe03e60f61e692)) =
      (8448535936755346, 4503599627370496) ∧
    (Float.F64.toRat (MathFuncs.lit 0xbffe28e092f02420)) =
      (-8489194304316448, 4503599627370496) ∧
    (Float.F64.toRat (MathFuncs.lit 0x3ff9f1604a49d6c2)) =
      (7302270283273922, 4503599627370496) ∧
    (Float.F64.toRat (MathFuncs.lit 0xbfe844cbbee751d9)) =
      (-6831041312936409, 9007199254740992) ∧
    (Float.F64.toRat (MathFuncs.lit 0x3fc2b000d4e4edd7)) =
      (5260067199053271, 36028797018963968) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem tailCbrt64PerturbedCoefficientBounds :
    (375 : Int) * (36028797018963968 * (4096 * 4096 * 4096 * 4096)) ≤
      200 * (67588287494042768 * 4095 * (4096 * 4096 * 4096)) ∧
    (200 : Int) * (67913554434531584 * (4097 * 4097) * (4096 * 4096)) ≤
      378 * (36028797018963968 * (4096 * 4096 * 4096 * 4096)) ∧
    (324 : Int) * (36028797018963968 * (4096 * 4096 * 4096 * 4096)) ≤
      200 * (58418162266191376 * (4095 * 4095) * (4096 * 4096)) ∧
    (200 : Int) * (27324165251745636 * (4097 * 4097 * 4097 * 4097)) ≤
      152 * (36028797018963968 * (4096 * 4096 * 4096 * 4096)) ∧
    (29 : Int) * (36028797018963968 * (4096 * 4096 * 4096 * 4096)) ≤
      200 * (5260067199053271 * (4095 * 4095 * 4095 * 4095)) := by
  omega

theorem tailCbrt64PerturbedPolynomialLower (n d : Int)
    (hn : 0 ≤ n) (hd : 0 ≤ d) :
    80 * (36028797018963968 * (4096 * 4096 * 4096 * 4096)) * ((d * d) * (d * d)) ≤
      200 *
        ((67588287494042768 * 4095 * (4096 * 4096 * 4096)) * ((d * d) * (d * d)) -
        (67913554434531584 * (4097 * 4097) * (4096 * 4096)) * ((n * d) * (d * d)) +
        (58418162266191376 * (4095 * 4095) * (4096 * 4096)) * ((n * d) * (n * d)) -
        (27324165251745636 * (4097 * 4097 * 4097 * 4097)) * ((n * n) * (n * d)) +
        (5260067199053271 * (4095 * 4095 * 4095 * 4095)) * ((n * n) * (n * n))) := by
  obtain ⟨ha, hb, hc, he, hf⟩ := tailCbrt64PerturbedCoefficientBounds
  exact tailCbrtPolynomialCoefficientLower n d
    (36028797018963968 * (4096 * 4096 * 4096 * 4096))
    (67588287494042768 * 4095 * (4096 * 4096 * 4096))
    (67913554434531584 * (4097 * 4097) * (4096 * 4096))
    (58418162266191376 * (4095 * 4095) * (4096 * 4096))
    (27324165251745636 * (4097 * 4097 * 4097 * 4097))
    (5260067199053271 * (4095 * 4095 * 4095 * 4095))
    hn hd (by omega) ha hb hc he hf

theorem tailCbrt64QuarticSumLower (r s p pDenominator v vDenominator : Int)
    (hr : 0 ≤ r) (hs : 0 < s) (hpD : 0 < pDenominator) (hvD : 0 < vDenominator)
    (pLower :
      ((4095 * 4096 * 67588287494042768) * (s * s) -
        (4097 * 4097 * 67913554434531584) * (r * s) +
        (4095 * 4095 * 58418162266191376) * (r * r)) * pDenominator ≤
        (4096 * 4096 * 36028797018963968) * p * (s * s))
    (vLower :
      ((4095 * 4095 * 4095 * 4095 * 5260067199053271) * (r * r * r * r) -
        (4097 * 4097 * 4097 * 4097 * 27324165251745636) * (r * r * r * s)) *
          vDenominator ≤
        (4096 * 4096 * 4096 * 4096 * 36028797018963968) * v * (s * s * s * s)) :
    2 * (pDenominator * vDenominator) ≤
      5 * (p * vDenominator + v * pDenominator) := by
  let P :=
    (67588287494042768 * 4095 * 4096 * 4096 * 4096) * (s * s * s * s) -
      (67913554434531584 * 4097 * 4097 * 4096 * 4096) * (r * s * s * s) +
      (58418162266191376 * 4095 * 4095 * 4096 * 4096) * (r * r * s * s)
  let V :=
    (5260067199053271 * 4095 * 4095 * 4095 * 4095) * (r * r * r * r) -
      (27324165251745636 * 4097 * 4097 * 4097 * 4097) * (r * r * r * s)
  let common := (36028797018963968 * 4096 * 4096 * 4096 * 4096) * (s * s * s * s)
  have pScaled := Int.mul_le_mul_of_nonneg_right pLower
    (Int.mul_nonneg (by decide : (0 : Int) ≤ 4096 * 4096)
      (Int.mul_nonneg (by omega : 0 ≤ s) (by omega : 0 ≤ s)))
  have pCommon : P * pDenominator ≤ p * common := by
    simpa only [P, common, Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using pScaled
  have vCommon : V * vDenominator ≤ v * common := by
    simpa only [V, common, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using vLower
  have polynomial := tailCbrt64PerturbedPolynomialLower r s hr (by omega)
  have polynomialLower : 2 * common ≤ 5 * (P + V) := by
    apply tailCbrtCancelIntFactor _ _ 40 (by decide)
    rw [show 2 * common * 40 = 80 * common by omega,
        show 5 * (P + V) * 40 = 200 * (P + V) by omega]
    dsimp only [P, V, common]
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at polynomial ⊢
    omega
  have sumLower := tailCbrtAddLowerSameDenominator P V common p pDenominator
    v vDenominator (by omega) (by omega) pCommon vCommon
  have lowerScaled := Int.mul_le_mul_of_nonneg_right polynomialLower
    (Int.mul_nonneg (by omega : 0 ≤ pDenominator) (by omega : 0 ≤ vDenominator))
  have sumScaled := Int.mul_le_mul_of_nonneg_left sumLower (by decide : (0 : Int) ≤ 5)
  simp only [Int.mul_assoc] at lowerScaled sumScaled
  have combined := Int.le_trans lowerScaled sumScaled
  have positive : 0 < common :=
    Int.mul_pos (by decide) (Int.mul_pos (Int.mul_pos (Int.mul_pos hs hs) hs) hs)
  apply tailCbrtCancelIntFactor _ _ common positive
  simpa only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using combined

theorem tailCbrtSignedEnvelopeAbs (n m : Int) (d q : Nat)
    (lower : (4096 * n - (n.natAbs : Int)) * (q : Int) ≤
      4096 * m * (d : Int))
    (upper : 4096 * m * (d : Int) ≤
      (4096 * n + (n.natAbs : Int)) * (q : Int)) :
    4096 * m.natAbs * d ≤ 4097 * n.natAbs * q := by
  have left : -(n.natAbs : Int) ≤ n := by
    by_cases negative : n < 0
    · rw [Int.ofNat_natAbs_of_nonpos (by omega : n ≤ 0)]
      omega
    · rw [Int.natAbs_of_nonneg (by omega : 0 ≤ n)]
      omega
  have right : n ≤ (n.natAbs : Int) := by
    by_cases negative : n < 0
    · rw [Int.ofNat_natAbs_of_nonpos (by omega : n ≤ 0)]
      omega
    · rw [Int.natAbs_of_nonneg (by omega : 0 ≤ n)]
      exact Int.le_refl n
  have lowerPoint : -(4097 : Int) * (n.natAbs : Int) ≤
      4096 * n - (n.natAbs : Int) := by omega
  have upperPoint : 4096 * n + (n.natAbs : Int) ≤
      4097 * (n.natAbs : Int) := by omega
  have lowerWide := Int.le_trans
    (Int.mul_le_mul_of_nonneg_right lowerPoint (show (0 : Int) ≤ q by omega)) lower
  have upperWide := Int.le_trans upper
    (Int.mul_le_mul_of_nonneg_right upperPoint (show (0 : Int) ≤ q by omega))
  apply Int.ofNat_le.mp
  simp only [Int.natCast_mul]
  by_cases negative : m < 0
  · rw [Int.ofNat_natAbs_of_nonpos (by omega : m ≤ 0)]
    simp only [Int.mul_neg, Int.neg_mul, Int.mul_assoc] at lowerWide ⊢
    omega
  · rw [Int.natAbs_of_nonneg (by omega : 0 ≤ m)]
    exact upperWide

theorem tailCbrt64SignedCubeProduct
    {z q : Float.F64}
    (cube : CbrtDoubleBand z false 1 (2 ^ 17) (2 ^ 13) 1)
    (finiteQ : Float.F64.isfinite q = true)
    (denominatorQ : 0 < (Float.F64.toRat q).2)
    (lowerQ : (Float.F64.toRat q).1 ≠ 0 →
      (Float.F64.toRat q).2 ≤ (Float.F64.toRat q).1.natAbs * 2 ^ 113)
    (upperQ : (Float.F64.toRat q).1.natAbs ≤ 128 * (Float.F64.toRat q).2) :
    let n := (Float.F64.toRat z).1 * (Float.F64.toRat q).1
    let d := (Float.F64.toRat z).2 * (Float.F64.toRat q).2
    let y := Float.F64.mul z q
    Float.F64.isfinite y = true ∧ 0 < (Float.F64.toRat y).2 ∧
      (4096 * n - (n.natAbs : Int)) * ((Float.F64.toRat y).2 : Int) ≤
        4096 * (Float.F64.toRat y).1 * (d : Int) ∧
      4096 * (Float.F64.toRat y).1 * (d : Int) ≤
        (4096 * n + (n.natAbs : Int)) * ((Float.F64.toRat y).2 : Int) ∧
      4096 * (Float.F64.toRat y).1.natAbs * d ≤
        4097 * n.natAbs * (Float.F64.toRat y).2 := by
  let n := (Float.F64.toRat z).1 * (Float.F64.toRat q).1
  let d := (Float.F64.toRat z).2 * (Float.F64.toRat q).2
  let zeroSign := Float.F64.signbit z != Float.F64.signbit q
  let y := Float.F64.mul z q
  have ratio := cbrt32_doubleRatio cube
  have finiteZ : Float.F64.isfinite z = true := by
    simpa only [cbrtR_ofF64Finite] using cube.finite
  have denominator : 0 < d := Nat.mul_pos ratio.denominator denominatorQ
  have formula : y = Float.F64.roundRat n d zeroSign :=
    cbrtR_f64MulEquation z q finiteZ finiteQ
  have lower : n ≠ 0 → d ≤ n.natAbs * 2 ^ 130 := by
    intro nonzero
    have qNonzero : (Float.F64.toRat q).1 ≠ 0 := by
      intro zero
      apply nonzero
      dsimp only [n]
      rw [zero, Int.mul_zero]
    have product := Nat.mul_le_mul ratio.lower (lowerQ qNonzero)
    have powers : 2 ^ 17 * 2 ^ 113 = 2 ^ 130 := by rw [← Nat.pow_add]
    dsimp only [d, n]
    simpa only [Nat.one_mul, Int.natAbs_mul, Nat.mul_assoc,
      Nat.mul_comm, Nat.mul_left_comm, ← powers] using product
  have upper : n.natAbs < d * 2 ^ 21 := by
    have product := Nat.mul_le_mul ratio.upper upperQ
    have bound : n.natAbs ≤ 2 ^ 20 * d := by
      have powers : 2 ^ 13 * 128 = 2 ^ 20 := by
        change 2 ^ 13 * 2 ^ 7 = 2 ^ 20
        rw [← Nat.pow_add]
      calc
        n.natAbs ≤ (2 ^ 13 * 128) * d := by
          simpa only [n, d, Nat.one_mul, Nat.mul_one, Int.natAbs_mul, Nat.mul_assoc,
            Nat.mul_comm, Nat.mul_left_comm] using product
        _ = 2 ^ 20 * d := by rw [powers]
    have step : 2 ^ 20 < 2 ^ 21 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mpr (by decide)
    have strict := Nat.mul_lt_mul_of_pos_right step denominator
    simpa only [Nat.mul_comm] using Nat.lt_of_le_of_lt bound strict
  have signed := tailCbrtF64RoundSigned n d zeroSign (-130) 21 denominator
    (by decide) (by decide)
    (fun nonzero => by simpa only [show (-130 : Int).toNat = 0 from rfl,
      show (-(-130 : Int)).toNat = 130 from rfl, Nat.pow_zero, Nat.mul_one] using lower nonzero)
    (fun _ => by simpa only [show (21 : Int).toNat = 21 from rfl,
      show (-(21 : Int)).toNat = 0 from rfl, Nat.pow_zero, Nat.mul_one] using upper)
  rw [← formula] at signed
  have absolute := tailCbrtSignedEnvelopeAbs n (Float.F64.toRat y).1 d
    (Float.F64.toRat y).2 signed.2.2.1 signed.2.2.2
  exact ⟨signed.1, signed.2.1, signed.2.2.1, signed.2.2.2, absolute⟩

theorem cbrt64_affineSigned (r c b : Float.F64)
    (a v cp bp : Nat)
    (input : CbrtDoubleBand r false 1 32 16 1)
    (cFinite : Float.F64.isfinite c = true) (bFinite : Float.F64.isfinite b = true)
    (cRational : Float.F64.toRat c = ((a : Int), 2 ^ cp))
    (bRational : Float.F64.toRat b = (-(v : Int), 2 ^ bp))
    (cpBound : cp ≤ 55) (bpBound : bp ≤ 55)
    (aBound : a ≤ 2 * 2 ^ cp) (vBound : v ≤ 2 * 2 ^ bp) :
    let n := (Float.F64.toRat r).1 * (Float.F64.toRat c).1 *
        ((Float.F64.toRat b).2 : Int) +
      (Float.F64.toRat b).1 *
        (((Float.F64.toRat r).2 * (Float.F64.toRat c).2 : Nat) : Int)
    let d := (Float.F64.toRat r).2 * (Float.F64.toRat c).2 * (Float.F64.toRat b).2
    let y := Float.F64.muladd r c b
    Float.F64.isfinite y = true ∧ 0 < (Float.F64.toRat y).2 ∧
      (4096 * n - (n.natAbs : Int)) * ((Float.F64.toRat y).2 : Int) ≤
        4096 * (Float.F64.toRat y).1 * (d : Int) ∧
      4096 * (Float.F64.toRat y).1 * (d : Int) ≤
        (4096 * n + (n.natAbs : Int)) * ((Float.F64.toRat y).2 : Int) ∧
      (n ≠ 0 → Float.F64.iszero y = false ∧ 0 < Float.F64.exponentField y ∧
        (Float.F64.toRat y).2 ≤ (Float.F64.toRat y).1.natAbs * 2 ^ 113) := by
  let rn := (Float.F64.toRat r).1
  let rd := (Float.F64.toRat r).2
  let n := rn * (a : Int) * (2 ^ bp : Nat) - (v : Int) * ((rd * 2 ^ cp : Nat) : Int)
  let d := rd * 2 ^ cp * 2 ^ bp
  let zeroSign := (Float.F64.signbit r != Float.F64.signbit c) && Float.F64.signbit b
  let y := Float.F64.muladd r c b
  have ratio := cbrt32_doubleRatio input
  have finiteR : Float.F64.isfinite r = true := by
    simpa only [cbrtR_ofF64Finite] using input.finite
  have normalR : 0 < Float.F64.exponentField r := by
    simpa only [cbrtR_ofF64Exponent] using input.normal
  have lowerR : rd ≤ rn.natAbs * 2 ^ 5 := by
    simpa only [Nat.one_mul] using ratio.lower
  have upperR : rn.natAbs ≤ 16 * rd := by
    simpa only [Nat.mul_one] using ratio.upper
  have rNonnegative : 0 ≤ rn := by
    have sign := cbrt32_doubleNumeratorSign input
    simp only [decide_eq_false_iff_not] at sign
    dsimp only [rn]
    omega
  have rnValue : rn = (rn.natAbs : Int) :=
    (Int.natAbs_of_nonneg rNonnegative).symm
  obtain ⟨p, pBound, rDenominator⟩ :=
    cbrtL_f64Denominator r 5 normalR finiteR lowerR
  change rd = 2 ^ p at rDenominator
  have denominator : 0 < d :=
    Nat.mul_pos (Nat.mul_pos ratio.denominator (Nat.pow_pos (by decide)))
      (Nat.pow_pos (by decide))
  have formula : y = Float.F64.roundRat n d zeroSign := by
    dsimp only [y, n, d, zeroSign, rn, rd]
    rw [cbrtR_f64MuladdEquation r c b finiteR cFinite bFinite, cRational, bRational]
    simp only [Int.neg_mul, Int.sub_eq_add_neg]
  have low : n ≠ 0 → d ≤ n.natAbs * 2 ^ 112 := by
    intro nonzero
    have nonzero' :
        (rn * (a : Int)) * (2 ^ bp : Nat) -
          (v : Int) * (2 ^ (p + cp) : Nat) ≠ 0 := by
      simpa only [n, rDenominator, Nat.pow_add] using nonzero
    have bound := cbrtL_differenceLower (rn * (a : Int)) (v : Int)
      (p + cp) bp 112 (by omega) (by omega) nonzero'
    simpa only [n, d, rDenominator, Nat.pow_add] using bound
  let positive := rn.natAbs * a * 2 ^ bp
  let negative := v * (rd * 2 ^ cp)
  have numeratorFormula : n = (positive : Int) - (negative : Int) := by
    dsimp only [n, positive, negative]
    simp only [Int.natCast_mul]
    rw [← rnValue]
  have positiveBound : positive ≤ 32 * d := by
    have first := Nat.mul_le_mul_right (a * 2 ^ bp) upperR
    have second := Nat.mul_le_mul_right (16 * rd * 2 ^ bp) aBound
    calc
      positive = rn.natAbs * (a * 2 ^ bp) := by dsimp only [positive]; ac_rfl
      _ ≤ (16 * rd) * (a * 2 ^ bp) := first
      _ = a * (16 * rd * 2 ^ bp) := by ac_rfl
      _ ≤ (2 * 2 ^ cp) * (16 * rd * 2 ^ bp) := second
      _ = 32 * d := by dsimp only [d]; rw [show (32 : Nat) = 2 * 16 from rfl]; ac_rfl
  have negativeBound : negative ≤ 2 * d := by
    have bound := Nat.mul_le_mul_right (rd * 2 ^ cp) vBound
    simpa only [negative, d, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using bound
  have absoluteBound : n.natAbs ≤ 32 * d := by
    by_cases nonnegative : 0 ≤ n
    · have absolute := Int.natAbs_of_nonneg nonnegative
      omega
    · have absolute := Int.ofNat_natAbs_of_nonpos (show n ≤ 0 by omega)
      omega
  have high : n ≠ 0 → n.natAbs < d * 2 ^ 6 := by
    intro _
    have positiveD := denominator
    change n.natAbs < d * 64
    omega
  have lowerWindow : n ≠ 0 → d * 2 ^ (-112 : Int).toNat ≤
      n.natAbs * 2 ^ (-(-112 : Int)).toNat := by
    intro nonzero
    simpa only [show (-112 : Int).toNat = 0 from rfl,
      show (-(-112 : Int)).toNat = 112 from rfl, Nat.pow_zero, Nat.mul_one]
      using low nonzero
  have upperWindow : n ≠ 0 → n.natAbs * 2 ^ (-(6 : Int)).toNat <
      d * 2 ^ (6 : Int).toNat := by
    intro nonzero
    simpa only [show (-(6 : Int)).toNat = 0 from rfl,
      show (6 : Int).toNat = 6 from rfl, Nat.pow_zero, Nat.mul_one]
      using high nonzero
  have signed := tailCbrtF64RoundSigned n d zeroSign (-112) 6 denominator
    (by decide) (by decide) lowerWindow upperWindow
  rw [← formula] at signed
  have normalOutput : n ≠ 0 → Float.F64.iszero y = false ∧
      0 < Float.F64.exponentField y ∧
      (Float.F64.toRat y).2 ≤ (Float.F64.toRat y).1.natAbs * 2 ^ 113 := by
    intro nonzero
    have rounded := tailCbrtPreciseF64RoundRatWindow n d zeroSign (-112) 6
      nonzero denominator (by decide) (by decide) (lowerWindow nonzero) (upperWindow nonzero)
    rw [← formula] at rounded
    have finiteY : (Fl.ofF64 y).isfinite = true := by
      simpa only [cbrtR_ofF64Finite] using rounded.1.1
    have normalY : 0 < (Fl.ofF64 y).expField := by
      simpa only [cbrtR_ofF64Exponent] using rounded.1.2.2.2
    have facts := cbrtI_normalFacts (Fl.ofF64 y) normalY finiteY
    rw [cbrtR_ofF64ToRat] at facts
    have source : CbrtRatioBand n.natAbs d 1 (2 ^ 112) 64 1 :=
      ⟨denominator, Int.natAbs_pos.mpr nonzero,
        by simpa only [Nat.one_mul] using low nonzero,
        by
          have h := Nat.le_of_lt (high nonzero)
          change n.natAbs ≤ d * 64 at h
          simpa only [Nat.one_mul, Nat.mul_one, Nat.mul_comm] using h⟩
    have relative := cbrtI_ratioRounded source facts.2.1 facts.1 rounded.2.1 rounded.2.2
    have widened : CbrtRatioBand (Float.F64.toRat y).1.natAbs (Float.F64.toRat y).2
        1 (2 ^ 113) 128 1 := by
      apply cbrtI_ratioWiden relative
      · exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
      · decide
      · have comparison := Nat.mul_le_mul_right (2 ^ 112) (by decide : 4096 ≤ 8190)
        simp only [Nat.one_mul, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm,
          Nat.mul_left_comm] at comparison ⊢
        omega
      · decide
    exact ⟨rounded.1.2.1, rounded.1.2.2.2,
      by simpa only [Nat.one_mul] using widened.lower⟩
  have result : Float.F64.isfinite y = true ∧ 0 < (Float.F64.toRat y).2 ∧
      (4096 * n - (n.natAbs : Int)) * ((Float.F64.toRat y).2 : Int) ≤
        4096 * (Float.F64.toRat y).1 * (d : Int) ∧
      4096 * (Float.F64.toRat y).1 * (d : Int) ≤
        (4096 * n + (n.natAbs : Int)) * ((Float.F64.toRat y).2 : Int) ∧
      (n ≠ 0 → Float.F64.iszero y = false ∧ 0 < Float.F64.exponentField y ∧
        (Float.F64.toRat y).2 ≤ (Float.F64.toRat y).1.natAbs * 2 ^ 113) :=
    ⟨signed.1, signed.2.1, signed.2.2.1, signed.2.2.2, normalOutput⟩
  simpa only [cRational, bRational, n, d, y, rn, rd, Int.neg_mul,
    Int.sub_eq_add_neg] using result

theorem cbrt64_innerQuadraticSigned (r : Float.F64)
    (input : CbrtDoubleBand r false 1 32 16 1) :
    let c := MathFuncs.lit 0x3ff9f1604a49d6c2
    let b := MathFuncs.lit 0xbffe28e092f02420
    let n := (Float.F64.toRat r).1 * (Float.F64.toRat c).1 *
        ((Float.F64.toRat b).2 : Int) +
      (Float.F64.toRat b).1 *
        (((Float.F64.toRat r).2 * (Float.F64.toRat c).2 : Nat) : Int)
    let d := (Float.F64.toRat r).2 * (Float.F64.toRat c).2 * (Float.F64.toRat b).2
    let y := Float.F64.muladd r c b
    Float.F64.isfinite y = true ∧ 0 < (Float.F64.toRat y).2 ∧
      (4096 * n - (n.natAbs : Int)) * ((Float.F64.toRat y).2 : Int) ≤
        4096 * (Float.F64.toRat y).1 * (d : Int) ∧
      4096 * (Float.F64.toRat y).1 * (d : Int) ≤
        (4096 * n + (n.natAbs : Int)) * ((Float.F64.toRat y).2 : Int) ∧
      (n ≠ 0 → Float.F64.iszero y = false ∧ 0 < Float.F64.exponentField y ∧
        (Float.F64.toRat y).2 ≤ (Float.F64.toRat y).1.natAbs * 2 ^ 113) := by
  have coefficients := tailCbrt64CoefficientRationals
  exact cbrt64_affineSigned r (MathFuncs.lit 0x3ff9f1604a49d6c2)
    (MathFuncs.lit 0xbffe28e092f02420) 7302270283273922 8489194304316448 52 52
    input (by decide) (by decide) coefficients.2.2.1 coefficients.2.1
    (by decide) (by decide) (by decide) (by decide)

theorem cbrt64_innerLinearSigned (r : Float.F64)
    (input : CbrtDoubleBand r false 1 32 16 1) :
    let c := MathFuncs.lit 0x3fc2b000d4e4edd7
    let b := MathFuncs.lit 0xbfe844cbbee751d9
    let n := (Float.F64.toRat r).1 * (Float.F64.toRat c).1 *
        ((Float.F64.toRat b).2 : Int) +
      (Float.F64.toRat b).1 *
        (((Float.F64.toRat r).2 * (Float.F64.toRat c).2 : Nat) : Int)
    let d := (Float.F64.toRat r).2 * (Float.F64.toRat c).2 * (Float.F64.toRat b).2
    let y := Float.F64.muladd r c b
    Float.F64.isfinite y = true ∧ 0 < (Float.F64.toRat y).2 ∧
      (4096 * n - (n.natAbs : Int)) * ((Float.F64.toRat y).2 : Int) ≤
        4096 * (Float.F64.toRat y).1 * (d : Int) ∧
      4096 * (Float.F64.toRat y).1 * (d : Int) ≤
        (4096 * n + (n.natAbs : Int)) * ((Float.F64.toRat y).2 : Int) ∧
      (n ≠ 0 → Float.F64.iszero y = false ∧ 0 < Float.F64.exponentField y ∧
        (Float.F64.toRat y).2 ≤ (Float.F64.toRat y).1.natAbs * 2 ^ 113) := by
  have coefficients := tailCbrt64CoefficientRationals
  exact cbrt64_affineSigned r (MathFuncs.lit 0x3fc2b000d4e4edd7)
    (MathFuncs.lit 0xbfe844cbbee751d9) 5260067199053271 6831041312936409 55 53
    input (by decide) (by decide) coefficients.2.2.2.2 coefficients.2.2.2.1
    (by decide) (by decide) (by decide) (by decide)

theorem tailCbrt64PreciseRoundBand {ln ld un ud low high : Nat}
    (n : Int) (d : Nat) (zeroSign sign : Bool)
    (source : CbrtRatioBand n.natAbs d ln ld un ud)
    (sourceSign : decide (n < 0) = sign)
    (safe : CbrtRatioBand n.natAbs d 1 (2 ^ low) (2 ^ high) 1)
    (lowBound : low ≤ 700) (highBound : high < 700) :
    let output := Float.F64.roundRat n d zeroSign
    CbrtDoubleBand output sign (4095 * ln) (4096 * ld) (4097 * un) (4096 * ud) ∧
      (4095 * n.natAbs * (Float.F64.toRat output).2 ≤
        4096 * (Float.F64.toRat output).1.natAbs * d ∧
       4096 * (Float.F64.toRat output).1.natAbs * d ≤
        4097 * n.natAbs * (Float.F64.toRat output).2) := by
  let output := Float.F64.roundRat n d zeroSign
  obtain ⟨safeLow, safeHigh⟩ := cbrt64_ratioPowerSafe safe lowBound highBound
  have rounded := tailCbrtPreciseF64RoundRatWindow n d zeroSign (-700) 700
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

theorem tailCbrt64PreciseMulBand
    {x y : Float.F64} {sx sy : Bool} {xl xd xu xv yl yd yu yv ln ld un ud low high : Nat}
    (left : CbrtDoubleBand x sx xl xd xu xv) (right : CbrtDoubleBand y sy yl yd yu yv)
    (source : CbrtRatioBand ((Float.F64.toRat x).1.natAbs * (Float.F64.toRat y).1.natAbs)
      ((Float.F64.toRat x).2 * (Float.F64.toRat y).2) ln ld un ud)
    (safe : CbrtRatioBand ((Float.F64.toRat x).1.natAbs * (Float.F64.toRat y).1.natAbs)
      ((Float.F64.toRat x).2 * (Float.F64.toRat y).2) 1 (2 ^ low) (2 ^ high) 1)
    (lowBound : low ≤ 700) (highBound : high < 700) :
    let output := Float.F64.mul x y
    CbrtDoubleBand output (sx != sy) (4095 * ln) (4096 * ld) (4097 * un) (4096 * ud) ∧
      (4095 * ((Float.F64.toRat x).1.natAbs * (Float.F64.toRat y).1.natAbs) *
          (Float.F64.toRat output).2 ≤
        4096 * (Float.F64.toRat output).1.natAbs *
          ((Float.F64.toRat x).2 * (Float.F64.toRat y).2) ∧
       4096 * (Float.F64.toRat output).1.natAbs *
          ((Float.F64.toRat x).2 * (Float.F64.toRat y).2) ≤
        4097 * ((Float.F64.toRat x).1.natAbs * (Float.F64.toRat y).1.natAbs) *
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
  have h := tailCbrt64PreciseRoundBand ((Float.F64.toRat x).1 * (Float.F64.toRat y).1)
    ((Float.F64.toRat x).2 * (Float.F64.toRat y).2)
    (Float.F64.signbit x != Float.F64.signbit y) (sx != sy)
    (by simpa only [Int.natAbs_mul] using source) sign
    (by simpa only [Int.natAbs_mul] using safe) lowBound highBound
  simpa only [Int.natAbs_mul] using h

theorem tailCbrtCubeEnvelopes
    {rn rd sn sd cn cd p q h : Nat} (squareDenominator : 0 < sd)
    (squareLow : p * (rn * rn) * sd ≤ q * sn * (rd * rd))
    (squareHigh : q * sn * (rd * rd) ≤ h * (rn * rn) * sd)
    (cubeLow : p * (sn * rn) * cd ≤ q * cn * (sd * rd))
    (cubeHigh : q * cn * (sd * rd) ≤ h * (sn * rn) * cd) :
    (p * p) * ((rn * rn) * rn) * cd ≤ (q * q) * cn * ((rd * rd) * rd) ∧
      (q * q) * cn * ((rd * rd) * rd) ≤ (h * h) * ((rn * rn) * rn) * cd := by
  constructor
  · have first := Nat.mul_le_mul_right (p * rn * cd) squareLow
    have second := Nat.mul_le_mul_right (q * (rd * rd)) cubeLow
    have middle : q * sn * (rd * rd) * (p * rn * cd) =
        p * (sn * rn) * cd * (q * (rd * rd)) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [middle] at first
    have combined := Nat.le_trans first second
    apply Nat.le_of_mul_le_mul_right (c := sd)
    · simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using combined
    · exact squareDenominator
  · have first := Nat.mul_le_mul_right (q * (rd * rd)) cubeHigh
    have second := Nat.mul_le_mul_right (h * rn * cd) squareHigh
    have middle : h * (sn * rn) * cd * (q * (rd * rd)) =
        q * sn * (rd * rd) * (h * rn * cd) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [middle] at first
    have combined := Nat.le_trans first second
    apply Nat.le_of_mul_le_mul_right (c := sd)
    · simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using combined
    · exact squareDenominator

theorem tailCbrt64PreciseCube {r : Float.F64}
    (input : CbrtDoubleBand r false 1 32 16 1) :
    let cube := Float.F64.mul (Float.F64.mul r r) r
    CbrtDoubleBand cube false 1 (2 ^ 17) (2 ^ 13) 1 ∧
      (4095 * 4095) *
        (((Float.F64.toRat r).1.natAbs * (Float.F64.toRat r).1.natAbs) *
          (Float.F64.toRat r).1.natAbs) * (Float.F64.toRat cube).2 ≤
        (4096 * 4096) * (Float.F64.toRat cube).1.natAbs *
          (((Float.F64.toRat r).2 * (Float.F64.toRat r).2) * (Float.F64.toRat r).2) ∧
      (4096 * 4096) * (Float.F64.toRat cube).1.natAbs *
          (((Float.F64.toRat r).2 * (Float.F64.toRat r).2) * (Float.F64.toRat r).2) ≤
        (4097 * 4097) *
          (((Float.F64.toRat r).1.natAbs * (Float.F64.toRat r).1.natAbs) *
            (Float.F64.toRat r).1.natAbs) * (Float.F64.toRat cube).2 := by
  let square := Float.F64.mul r r
  let cube := Float.F64.mul square r
  have inputRatio := cbrt32_doubleRatio input
  have squareSource := cbrtI_ratioMul inputRatio inputRatio
  have squareSafe : CbrtRatioBand
      ((Float.F64.toRat r).1.natAbs * (Float.F64.toRat r).1.natAbs)
      ((Float.F64.toRat r).2 * (Float.F64.toRat r).2)
      1 (2 ^ 10) (2 ^ 8) 1 := by
    simpa only [Nat.one_mul, Nat.mul_one] using squareSource
  have squareRounded := tailCbrt64PreciseMulBand input input squareSource squareSafe
    (by decide) (by decide)
  have squareRatio := cbrt32_doubleRatio squareRounded.1
  have cubeSource := cbrtI_ratioMul squareRatio inputRatio
  have cubeSafe : CbrtRatioBand
      ((Float.F64.toRat square).1.natAbs * (Float.F64.toRat r).1.natAbs)
      ((Float.F64.toRat square).2 * (Float.F64.toRat r).2)
      1 (2 ^ 16) (2 ^ 13) 1 := by
    exact cbrtI_ratioWiden cubeSource (by decide) (by decide) (by decide) (by decide)
  have cubeRounded := tailCbrt64PreciseMulBand squareRounded.1 input cubeSource cubeSafe
    (by decide) (by decide)
  have cubeBand : CbrtDoubleBand cube false 1 (2 ^ 17) (2 ^ 13) 1 := by
    exact cbrtI_bandWiden cubeRounded.1 (by decide) (by decide) (by decide) (by decide)
  have envelope := tailCbrtCubeEnvelopes squareRatio.denominator
    squareRounded.2.1 squareRounded.2.2 cubeRounded.2.1 cubeRounded.2.2
  exact ⟨cubeBand, envelope⟩

theorem cbrt64_signedEnvelopeMagnitude (n m : Int) (d q : Nat)
    (denominator : 0 < d) (outputDenominator : 0 < q)
    (inputBound : n.natAbs ≤ 32 * d)
    (lower : (4096 * n - (n.natAbs : Int)) * (q : Int) ≤
      4096 * m * (d : Int))
    (upper : 4096 * m * (d : Int) ≤
      (4096 * n + (n.natAbs : Int)) * (q : Int)) :
    m.natAbs ≤ 33 * q := by
  have absoluteBound : (n.natAbs : Int) ≤ 32 * (d : Int) := by
    have h := Int.ofNat_le.mpr inputBound
    simp only [Int.natCast_mul] at h
    omega
  have inputBounds : -32 * (d : Int) ≤ n ∧ n ≤ 32 * (d : Int) := by
    by_cases nonnegative : 0 ≤ n
    · have magnitude := Int.natAbs_of_nonneg nonnegative
      omega
    · have magnitude := Int.ofNat_natAbs_of_nonpos (show n ≤ 0 by omega)
      omega
  have inputLow : (-33 : Int) * (4096 * (d : Int)) ≤
      4096 * n - (n.natAbs : Int) := by omega
  have inputHigh : 4096 * n + (n.natAbs : Int) ≤
      (33 : Int) * (4096 * (d : Int)) := by omega
  have scaledLow := Int.mul_le_mul_of_nonneg_right inputLow
    (show (0 : Int) ≤ (q : Int) by omega)
  have scaledHigh := Int.mul_le_mul_of_nonneg_right inputHigh
    (show (0 : Int) ≤ (q : Int) by omega)
  have low : -33 * (q : Int) ≤ m := by
    apply tailCbrtCancelIntFactor _ _ (4096 * (d : Int))
      (Int.mul_pos (by decide) (by omega))
    simpa only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using
      Int.le_trans scaledLow lower
  have high : m ≤ 33 * (q : Int) := by
    apply tailCbrtCancelIntFactor _ _ (4096 * (d : Int))
      (Int.mul_pos (by decide) (by omega))
    simpa only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using
      Int.le_trans upper scaledHigh
  by_cases nonnegative : 0 ≤ m
  · have magnitude := Int.natAbs_of_nonneg nonnegative
    omega
  · have magnitude := Int.ofNat_natAbs_of_nonpos (show m ≤ 0 by omega)
    omega

theorem cbrt64_outerQuadratic (r : Float.F64)
    (input : CbrtDoubleBand r false 1 32 16 1) :
    let R := (Float.F64.toRat r).1.natAbs
    let s := (Float.F64.toRat r).2
    let h := Float.F64.muladd r (MathFuncs.lit 0x3ff9f1604a49d6c2)
      (MathFuncs.lit 0xbffe28e092f02420)
    let a := MathFuncs.lit 0x3ffe03e60f61e692
    let n := (Float.F64.toRat r).1 * (Float.F64.toRat h).1 *
        ((Float.F64.toRat a).2 : Int) +
      (Float.F64.toRat a).1 *
        (((Float.F64.toRat r).2 * (Float.F64.toRat h).2 : Nat) : Int)
    let d := (Float.F64.toRat r).2 * (Float.F64.toRat h).2 * (Float.F64.toRat a).2
    let p := Float.F64.muladd r h a
    CbrtDoubleBand p false 1 1 1024 1 ∧
      (4096 * n - (n.natAbs : Int)) * ((Float.F64.toRat p).2 : Int) ≤
        4096 * (Float.F64.toRat p).1 * (d : Int) ∧
      4096 * (Float.F64.toRat p).1 * (d : Int) ≤
        (4096 * n + (n.natAbs : Int)) * ((Float.F64.toRat p).2 : Int) ∧
      ((((4095 * 4096 * 8448535936755346 : Nat) : Int) * ((s * s : Nat) : Int) -
          ((4097 * 4097 * 8489194304316448 : Nat) : Int) * ((R * s : Nat) : Int) +
          ((4095 * 4095 * 7302270283273922 : Nat) : Int) * ((R * R : Nat) : Int)) *
            ((Float.F64.toRat p).2 : Int)) ≤
        ((4096 * 4096 * 4503599627370496 : Nat) : Int) * (Float.F64.toRat p).1 *
          ((s * s : Nat) : Int) := by
  let rn := (Float.F64.toRat r).1
  let R := rn.natAbs
  let s := (Float.F64.toRat r).2
  let L : Nat := 4503599627370496
  let A : Nat := 8448535936755346
  let B : Nat := 8489194304316448
  let C : Nat := 7302270283273922
  let h := Float.F64.muladd r (MathFuncs.lit 0x3ff9f1604a49d6c2)
    (MathFuncs.lit 0xbffe28e092f02420)
  let hn := (Float.F64.toRat h).1
  let q := (Float.F64.toRat h).2
  let ni := rn * (C : Int) * (L : Int) - (B : Int) * ((s * L : Nat) : Int)
  let di := s * L * L
  let ni' := (C : Int) * rn - (B : Int) * (s : Int)
  let di' := L * s
  let n := rn * hn * (L : Int) + (A : Int) * ((s * q : Nat) : Int)
  let d := s * q * L
  let p := Float.F64.muladd r h (MathFuncs.lit 0x3ffe03e60f61e692)
  let zeroSign := (Float.F64.signbit r != Float.F64.signbit h) &&
    Float.F64.signbit (MathFuncs.lit 0x3ffe03e60f61e692)
  have coefficients := tailCbrt64CoefficientRationals
  have inner := cbrt64_innerQuadraticSigned r input
  have innerFacts : Float.F64.isfinite h = true ∧ 0 < q ∧
      (4096 * ni - (ni.natAbs : Int)) * (q : Int) ≤ 4096 * hn * (di : Int) ∧
      4096 * hn * (di : Int) ≤ (4096 * ni + (ni.natAbs : Int)) * (q : Int) := by
    have first := inner.1
    have second := inner.2.1
    have third := inner.2.2.1
    have fourth := inner.2.2.2.1
    refine ⟨first, second, ?_, ?_⟩
    · simpa only [coefficients.2.2.1, coefficients.2.1, ni, di, hn, q, rn, s,
        L, B, C, show ((7302270283273922 : Nat) : Int) = 7302270283273922 from rfl,
        show ((8489194304316448 : Nat) : Int) = 8489194304316448 from rfl,
        Int.neg_mul, Int.sub_eq_add_neg] using third
    · simpa only [coefficients.2.2.1, coefficients.2.1, ni, di, hn, q, rn, s,
        L, B, C, show ((7302270283273922 : Nat) : Int) = 7302270283273922 from rfl,
        show ((8489194304316448 : Nat) : Int) = 8489194304316448 from rfl,
        Int.neg_mul, Int.sub_eq_add_neg] using fourth
  have ratio := cbrt32_doubleRatio input
  have positiveS : 0 < s := ratio.denominator
  have positiveQ : 0 < q := innerFacts.2.1
  have positiveL : 0 < L := by decide
  have rNonnegative : 0 ≤ rn := by
    have sign := cbrt32_doubleNumeratorSign input
    simp only [decide_eq_false_iff_not] at sign
    dsimp only [rn]
    omega
  have rnValue : rn = (R : Int) := (Int.natAbs_of_nonneg rNonnegative).symm
  have rUpper : rn ≤ 16 * (s : Int) := by
    have bound := ratio.upper
    change R * 1 ≤ 16 * s at bound
    have cast := Int.ofNat_le.mpr bound
    simp only [Nat.mul_one, Int.natCast_mul] at cast
    rw [← rnValue] at cast
    exact cast
  have positiveDi : 0 < di := Nat.mul_pos (Nat.mul_pos positiveS positiveL) positiveL
  have positiveDi' : 0 < di' := Nat.mul_pos positiveL positiveS
  have sameRatio : ni * (di' : Int) = ni' * (di : Int) := by
    dsimp only [ni, ni', di, di']
    simp only [Int.natCast_mul, Int.sub_mul, Int.mul_sub,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have normalized := tailCbrtSignedEnvelopeRescale ni ni' hn di di' q
    positiveDi sameRatio innerFacts.2.2.1
  have transported := tailCbrtSignedLowerTransfer ni' hn di' q di' (C * R) (B * s)
    positiveDi' positiveQ positiveDi'
    (by simpa only [ni', rnValue, Int.natCast_mul] using
      (Int.le_refl (ni' * (di' : Int)))) normalized
  have innerLower :
      (4095 * (C : Int) * rn - 4097 * (B : Int) * (s : Int)) * (q : Int) ≤
        4096 * hn * ((L : Int) * (s : Int)) := by
    simpa only [di', Int.natCast_mul, rnValue, Int.mul_assoc] using transported
  have exactLower := tailCbrtExactHornerOuterLower rn (s : Int) (A : Int) (B : Int)
    (C : Int) (L : Int) hn (q : Int) rNonnegative (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) innerLower
  have lower : 5 * (d : Int) ≤ 4 * n := by
    simpa only [n, d, Int.natCast_mul, Int.mul_assoc] using exactLower
  have innerBounds : -32 * (di : Int) ≤ ni ∧ ni ≤ 32 * (di : Int) := by
    dsimp only [ni, di, L, B, C]
    simp only [Int.natCast_mul]
    omega
  have innerAbs : ni.natAbs ≤ 32 * di := by
    by_cases nonnegative : 0 ≤ ni
    · have magnitude := Int.natAbs_of_nonneg nonnegative
      omega
    · have magnitude := Int.ofNat_natAbs_of_nonpos (show ni ≤ 0 by omega)
      omega
  have innerMagnitude := cbrt64_signedEnvelopeMagnitude ni hn di q
    positiveDi positiveQ innerAbs innerFacts.2.2.1 innerFacts.2.2.2
  have hUpper : hn ≤ 33 * (q : Int) := by
    have cast : (hn.natAbs : Int) ≤ 33 * (q : Int) := by
      have h := Int.ofNat_le.mpr innerMagnitude
      simp only [Int.natCast_mul] at h
      omega
    by_cases nonnegative : 0 ≤ hn
    · rw [Int.natAbs_of_nonneg nonnegative] at cast
      exact cast
    · omega
  have exactUpper : n ≤ 530 * (d : Int) := by
    have hScaled := Int.mul_le_mul_of_nonneg_left hUpper
      (Int.mul_nonneg rNonnegative (show (0 : Int) ≤ (L : Int) by omega))
    have rScaled := Int.mul_le_mul_of_nonneg_right rUpper
      (show (0 : Int) ≤ 33 * (q : Int) * (L : Int) by
        exact Int.mul_nonneg (Int.mul_nonneg (by decide) (by omega)) (by omega))
    have coefficient : (A : Int) ≤ 2 * (L : Int) := by decide
    have aScaled := Int.mul_le_mul_of_nonneg_right coefficient
      (Int.mul_nonneg (show (0 : Int) ≤ (s : Int) by omega) (by omega : (0 : Int) ≤ (q : Int)))
    dsimp only [n, d]
    simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      at hScaled rScaled aScaled ⊢
    omega
  have denominator : 0 < d := Nat.mul_pos (Nat.mul_pos positiveS positiveQ) positiveL
  have nPositive : 0 < n := by omega
  have nNonzero : n ≠ 0 := by omega
  have magnitude : (n.natAbs : Int) = n := Int.natAbs_of_nonneg (by omega)
  have low : d ≤ n.natAbs := by omega
  have high : n.natAbs < d * 2 ^ 10 := by
    change n.natAbs < d * 1024
    omega
  have finiteR : Float.F64.isfinite r = true := by
    simpa only [cbrtR_ofF64Finite] using input.finite
  have formula : p = Float.F64.roundRat n d zeroSign := by
    dsimp only [p, n, d, zeroSign, rn, hn, s, q, A, L]
    rw [cbrtR_f64MuladdEquation r h (MathFuncs.lit 0x3ffe03e60f61e692)
      finiteR innerFacts.1 (by decide), coefficients.1]
    rfl
  have lowWindow : d * 2 ^ (0 : Int).toNat ≤ n.natAbs * 2 ^ (-(0 : Int)).toNat := by
    simpa only [show (0 : Int).toNat = 0 from rfl,
      show (-(0 : Int)).toNat = 0 from rfl, Nat.pow_zero, Nat.mul_one] using low
  have highWindow : n.natAbs * 2 ^ (-(10 : Int)).toNat < d * 2 ^ (10 : Int).toNat := by
    simpa only [show (-(10 : Int)).toNat = 0 from rfl,
      show (10 : Int).toNat = 10 from rfl, Nat.pow_zero, Nat.mul_one] using high
  have rounded := tailCbrtPreciseF64RoundRatWindow n d zeroSign 0 10 nNonzero denominator
    (by decide) (by decide) lowWindow highWindow
  rw [← formula] at rounded
  have finiteP : (Fl.ofF64 p).isfinite = true := by
    simpa only [cbrtR_ofF64Finite] using rounded.1.1
  have normalP : 0 < (Fl.ofF64 p).expField := by
    simpa only [cbrtR_ofF64Exponent] using rounded.1.2.2.2
  have facts := cbrtI_normalFacts (Fl.ofF64 p) normalP finiteP
  rw [cbrtR_ofF64ToRat] at facts
  have source : CbrtRatioBand n.natAbs d 5 4 530 1 := by
    refine ⟨denominator, Int.natAbs_pos.mpr nNonzero, ?_, ?_⟩ <;> omega
  have roundedRatio := cbrtI_ratioRounded source facts.2.1 facts.1 rounded.2.1 rounded.2.2
  have fullBand : CbrtDoubleBand p false (4095 * 5) (4096 * 4) (4097 * 530) 4096 := by
    refine ⟨finiteP, ?_, normalP, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [cbrtR_ofF64Zero] using rounded.1.2.1
    · rw [cbrtR_ofF64Signbit, rounded.1.2.2.1]
      simp only [show ¬ n < 0 by omega, decide_false]
    · simpa only [cbrtR_ofF64ToRat] using facts.1
    · simpa only [cbrtR_ofF64ToRat] using facts.2.1
    · simpa only [cbrtR_ofF64ToRat] using roundedRatio.lower
    · simpa only [cbrtR_ofF64ToRat] using roundedRatio.upper
  have band : CbrtDoubleBand p false 1 1 1024 1 :=
    cbrtI_bandWiden fullBand (by decide) (by decide) (by decide) (by decide)
  have signed := tailCbrtF64RoundSigned n d zeroSign 0 10 denominator
    (by decide) (by decide) (fun _ => lowWindow) (fun _ => highWindow)
  rw [← formula] at signed
  have polynomial := tailCbrtHornerPLower R s A B C L q (Float.F64.toRat p).2
    hn (Float.F64.toRat p).1 positiveS positiveL positiveQ signed.2.1
    (by
      simp only [rnValue, Int.natCast_mul, Int.mul_assoc] at innerLower ⊢
      omega)
    (by simpa only [n, d, rnValue, Int.natCast_mul, Int.mul_assoc] using signed.2.2.1)
  have result := And.intro band (And.intro signed.2.2.1 (And.intro signed.2.2.2 polynomial))
  simpa only [coefficients.1, n, d, p, h, rn, hn, R, s, q, A, B, C, L,
    show ((8448535936755346 : Nat) : Int) = 8448535936755346 from rfl] using result

theorem tailCbrtSignedSmallMagnitude (n m : Int) (d q : Nat)
    (denominator : 0 < d) (input : n.natAbs ≤ 2 * d)
    (lower : (4096 * n - (n.natAbs : Int)) * (q : Int) ≤
      4096 * m * (d : Int))
    (upper : 4096 * m * (d : Int) ≤
      (4096 * n + (n.natAbs : Int)) * (q : Int)) :
    m.natAbs ≤ 3 * q := by
  have envelope := tailCbrtSignedEnvelopeAbs n m d q lower upper
  have bound := Nat.mul_le_mul_right (4097 * q) input
  have right : 4097 * n.natAbs * q ≤ (8194 * q) * d := by
    calc
      4097 * n.natAbs * q ≤ (2 * 4097) * (q * d) := by
        simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using bound
      _ = (8194 * q) * d := by
        change 8194 * (q * d) = (8194 * q) * d
        exact (Nat.mul_assoc _ _ _).symm
  have combined : (4096 * m.natAbs) * d ≤ (8194 * q) * d :=
    Nat.le_trans envelope right
  have cancelled := Nat.le_of_mul_le_mul_right combined denominator
  omega

theorem tailCbrt64LinearMagnitude (r : Float.F64)
    (input : CbrtDoubleBand r false 1 32 16 1) :
    let q := Float.F64.muladd r (MathFuncs.lit 0x3fc2b000d4e4edd7)
      (MathFuncs.lit 0xbfe844cbbee751d9)
    Float.F64.isfinite q = true ∧ 0 < (Float.F64.toRat q).2 ∧
      (Float.F64.toRat q).1.natAbs ≤ 3 * (Float.F64.toRat q).2 ∧
      ((Float.F64.toRat q).1 ≠ 0 →
        (Float.F64.toRat q).2 ≤ (Float.F64.toRat q).1.natAbs * 2 ^ 113) := by
  let rn := (Float.F64.toRat r).1
  let rd := (Float.F64.toRat r).2
  let n := rn * 5260067199053271 * (2 ^ 53 : Nat) -
    6831041312936409 * ((rd * 2 ^ 55 : Nat) : Int)
  let d := rd * 2 ^ 55 * 2 ^ 53
  let q := Float.F64.muladd r (MathFuncs.lit 0x3fc2b000d4e4edd7)
    (MathFuncs.lit 0xbfe844cbbee751d9)
  let zeroSign := (Float.F64.signbit r !=
    Float.F64.signbit (MathFuncs.lit 0x3fc2b000d4e4edd7)) &&
      Float.F64.signbit (MathFuncs.lit 0xbfe844cbbee751d9)
  have coefficients := tailCbrt64CoefficientRationals
  have raw := cbrt64_innerLinearSigned r input
  have facts : Float.F64.isfinite q = true ∧ 0 < (Float.F64.toRat q).2 ∧
      (4096 * n - (n.natAbs : Int)) * ((Float.F64.toRat q).2 : Int) ≤
        4096 * (Float.F64.toRat q).1 * (d : Int) ∧
      4096 * (Float.F64.toRat q).1 * (d : Int) ≤
        (4096 * n + (n.natAbs : Int)) * ((Float.F64.toRat q).2 : Int) ∧
      (n ≠ 0 → Float.F64.iszero q = false ∧ 0 < Float.F64.exponentField q ∧
        (Float.F64.toRat q).2 ≤ (Float.F64.toRat q).1.natAbs * 2 ^ 113) := by
    simpa only [coefficients.2.2.2.2, coefficients.2.2.2.1,
      n, d, q, rn, rd, Int.neg_mul, Int.sub_eq_add_neg] using raw
  have ratio := cbrt32_doubleRatio input
  have sign := cbrt32_doubleNumeratorSign input
  have nonnegative : 0 ≤ rn := by
    simp only [decide_eq_false_iff_not] at sign
    dsimp only [rn]
    omega
  have rnMagnitude : (rn.natAbs : Int) = rn := Int.natAbs_of_nonneg nonnegative
  have rnUpper : rn ≤ 16 * (rd : Int) := by
    have h := ratio.upper
    change rn.natAbs * 1 ≤ 16 * rd at h
    have cast := Int.ofNat_le.mpr h
    simp only [Nat.mul_one, Int.natCast_mul] at cast
    rw [rnMagnitude] at cast
    exact cast
  have bounds : -2 * (d : Int) ≤ n ∧ n ≤ 2 * (d : Int) := by
    dsimp only [n, d]
    simp only [Int.natCast_mul]
    omega
  have small : n.natAbs ≤ 2 * d := by
    by_cases negative : n < 0
    · have magnitude := Int.ofNat_natAbs_of_nonpos (by omega : n ≤ 0)
      omega
    · have magnitude := Int.natAbs_of_nonneg (by omega : 0 ≤ n)
      omega
  have denominator : 0 < d :=
    Nat.mul_pos (Nat.mul_pos ratio.denominator (Nat.pow_pos (by decide)))
      (Nat.pow_pos (by decide))
  have magnitude := tailCbrtSignedSmallMagnitude n (Float.F64.toRat q).1 d
    (Float.F64.toRat q).2 denominator small facts.2.2.1 facts.2.2.2.1
  have finiteR : Float.F64.isfinite r = true := by
    simpa only [cbrtR_ofF64Finite] using input.finite
  have formula : q = Float.F64.roundRat n d zeroSign := by
    dsimp only [q, n, d, zeroSign, rn, rd]
    rw [cbrtR_f64MuladdEquation r (MathFuncs.lit 0x3fc2b000d4e4edd7)
      (MathFuncs.lit 0xbfe844cbbee751d9) finiteR (by decide) (by decide),
      coefficients.2.2.2.2, coefficients.2.2.2.1,
      show (36028797018963968 : Nat) = 2 ^ 55 by decide,
      show (9007199254740992 : Nat) = 2 ^ 53 by decide]
    simp only [Int.neg_mul, Int.sub_eq_add_neg]
  dsimp only
  refine ⟨facts.1, facts.2.1, magnitude, ?_⟩
  intro outputNonzero
  have sourceNonzero : n ≠ 0 := by
    intro sourceZero
    apply outputNonzero
    change (Float.F64.toRat q).1 = 0
    rw [formula, sourceZero]
    have nonzeroD : d ≠ 0 := Nat.ne_of_gt denominator
    have rounded : Float.F64.roundRat 0 d zeroSign = Float.F64.zero zeroSign := by
      simp only [Float.F64.roundRat, beq_iff_eq, nonzeroD, ite_false, ite_true]
    rw [rounded]
    exact (tailCbrtF64ZeroFacts zeroSign).2.1
  exact (facts.2.2.2.2 sourceNonzero).2.2

theorem tailCbrt64ProductMagnitude {z q : Float.F64}
    (cube : CbrtDoubleBand z false 1 (2 ^ 17) (2 ^ 13) 1)
    (qBound : (Float.F64.toRat q).1.natAbs ≤ 3 * (Float.F64.toRat q).2)
    (qDenominator : 0 < (Float.F64.toRat q).2)
    (envelope :
      4096 * (Float.F64.toRat (Float.F64.mul z q)).1.natAbs *
          ((Float.F64.toRat z).2 * (Float.F64.toRat q).2) ≤
        4097 * ((Float.F64.toRat z).1 * (Float.F64.toRat q).1).natAbs *
          (Float.F64.toRat (Float.F64.mul z q)).2) :
    (Float.F64.toRat (Float.F64.mul z q)).1.natAbs ≤
      24582 * (Float.F64.toRat (Float.F64.mul z q)).2 := by
  have ratio := cbrt32_doubleRatio cube
  have bound := Nat.mul_le_mul ratio.upper qBound
  simp only [Nat.mul_one] at bound
  have scaled := Nat.mul_le_mul_right
    (4097 * (Float.F64.toRat (Float.F64.mul z q)).2) bound
  have right :
      4097 * ((Float.F64.toRat z).1 * (Float.F64.toRat q).1).natAbs *
          (Float.F64.toRat (Float.F64.mul z q)).2 ≤
        (4096 * (24582 * (Float.F64.toRat (Float.F64.mul z q)).2)) *
          ((Float.F64.toRat z).2 * (Float.F64.toRat q).2) := by
    calc
      4097 * ((Float.F64.toRat z).1 * (Float.F64.toRat q).1).natAbs *
          (Float.F64.toRat (Float.F64.mul z q)).2 ≤
          (((2 ^ 13) * 3) * 4097) *
            ((Float.F64.toRat (Float.F64.mul z q)).2 *
              ((Float.F64.toRat z).2 * (Float.F64.toRat q).2)) := by
        simpa only [Int.natAbs_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          using scaled
      _ = (4096 * (24582 * (Float.F64.toRat (Float.F64.mul z q)).2)) *
          ((Float.F64.toRat z).2 * (Float.F64.toRat q).2) := by
        have coefficient : ((2 ^ 13) * 3) * 4097 = 4096 * 24582 := by decide
        rw [coefficient]
        simp only [Nat.mul_assoc]
  have combined := Nat.le_trans envelope right
  have cancelled := Nat.le_of_mul_le_mul_right combined
    (Nat.mul_pos ratio.denominator qDenominator)
  omega

theorem tailCbrt64PolynomialAdd {p v : Float.F64}
    (positive : CbrtDoubleBand p false 1 1 1024 1)
    (finiteV : Float.F64.isfinite v = true)
    (denominatorV : 0 < (Float.F64.toRat v).2)
    (magnitudeV : (Float.F64.toRat v).1.natAbs ≤ 24582 * (Float.F64.toRat v).2)
    (lower : 2 * (((Float.F64.toRat p).2 * (Float.F64.toRat v).2 : Nat) : Int) ≤
      5 * ((Float.F64.toRat p).1 * ((Float.F64.toRat v).2 : Int) +
        (Float.F64.toRat v).1 * ((Float.F64.toRat p).2 : Int))) :
    CbrtDoubleBand (Float.F64.add p v) false 1 4 (2 ^ 15) 1 := by
  let pn := (Float.F64.toRat p).1
  let pd := (Float.F64.toRat p).2
  let vn := (Float.F64.toRat v).1
  let vd := (Float.F64.toRat v).2
  let n := pn * (vd : Int) + vn * (pd : Int)
  let d := pd * vd
  have pRatio := cbrt32_doubleRatio positive
  have pSign := cbrt32_doubleNumeratorSign positive
  have pNonnegative : 0 ≤ pn := by
    simp only [decide_eq_false_iff_not] at pSign
    dsimp only [pn]
    omega
  have pUpper : pn ≤ 1024 * (pd : Int) := by
    have bound := pRatio.upper
    have cast := Int.ofNat_le.mpr bound
    simp only [Nat.mul_one, Int.natCast_mul] at cast
    rw [Int.natAbs_of_nonneg pNonnegative] at cast
    exact cast
  have vUpper : vn ≤ 24582 * (vd : Int) := by
    have cast := Int.ofNat_le.mpr magnitudeV
    simp only [Int.natCast_mul] at cast
    by_cases negative : vn < 0
    · omega
    · rw [Int.natAbs_of_nonneg (by omega : 0 ≤ vn)] at cast
      exact cast
  have upper : n ≤ 25606 * (d : Int) := by
    have first := Int.mul_le_mul_of_nonneg_right pUpper (show (0 : Int) ≤ vd by omega)
    have second := Int.mul_le_mul_of_nonneg_right vUpper (show (0 : Int) ≤ pd by omega)
    dsimp only [n, d]
    simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      at first second ⊢
    omega
  have denominator : 0 < d := Nat.mul_pos pRatio.denominator denominatorV
  have exactLower : 2 * (d : Int) ≤ 5 * n := lower
  have nPositive : 0 < n := by omega
  have magnitude : (n.natAbs : Int) = n := Int.natAbs_of_nonneg (by omega)
  have source : CbrtRatioBand n.natAbs d 2 5 25606 1 := by
    refine ⟨denominator, Int.natAbs_pos.mpr (by omega), ?_, ?_⟩ <;> omega
  have safe : CbrtRatioBand n.natAbs d 1 (2 ^ 2) (2 ^ 15) 1 :=
    cbrtI_ratioWiden source (by decide) (by decide) (by decide) (by decide)
  have nSign : decide (n < 0) = false := by
    simp only [decide_eq_false_iff_not]
    omega
  have finiteP : Float.F64.isfinite p = true := by
    simpa only [cbrtR_ofF64Finite] using positive.finite
  rw [cbrtR_f64AddEquation p v finiteP finiteV]
  have rounded := tailCbrt64PreciseRoundBand n d
    (Float.F64.signbit p && Float.F64.signbit v) false source nSign safe
    (by decide) (by decide)
  exact cbrtI_bandWiden rounded.1 (by decide) (by decide) (by decide) (by decide)

def cbrtN_polynomial (t r : Float.F64) : Float.F64 :=
  let p := MathFuncs.horner r [MathFuncs.lit 0x3ffe03e60f61e692,
    MathFuncs.lit 0xbffe28e092f02420, MathFuncs.lit 0x3ff9f1604a49d6c2]
  let q := MathFuncs.horner r [MathFuncs.lit 0xbfe844cbbee751d9,
    MathFuncs.lit 0x3fc2b000d4e4edd7]
  Float.F64.mul t (Float.F64.add p
    (Float.F64.mul (Float.F64.mul (Float.F64.mul r r) r) q))

theorem tailCbrtCommonAffineRatio (r s a aD b bD C B L : Int)
    (cScale : a * L = C * aD) (bScale : b * L = B * bD) :
    (r * a * bD - b * (s * aD)) * (L * s) =
      (C * r - B * s) * (s * aD * bD) := by
  have first : r * a * bD * (L * s) = (C * r) * (s * aD * bD) := by
    calc
      _ = (a * L) * (r * bD * s) := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = (C * aD) * (r * bD * s) := by rw [cScale]
      _ = _ := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have second : b * (s * aD) * (L * s) = (B * s) * (s * aD * bD) := by
    calc
      _ = (b * L) * (s * aD * s) := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = (B * bD) * (s * aD * s) := by rw [bScale]
      _ = _ := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  simpa only [Int.sub_mul, first, second]

theorem tailCbrt64InnerLinearLower (r : Float.F64)
    (input : CbrtDoubleBand r false 1 32 16 1) :
    let R := (Float.F64.toRat r).1.natAbs
    let s := (Float.F64.toRat r).2
    let q := Float.F64.muladd r (MathFuncs.lit 0x3fc2b000d4e4edd7)
      (MathFuncs.lit 0xbfe844cbbee751d9)
    (((4095 * 5260067199053271 * R : Nat) : Int) -
      ((4097 * 27324165251745636 * s : Nat) : Int)) * ((Float.F64.toRat q).2 : Int) ≤
      4096 * (Float.F64.toRat q).1 * ((36028797018963968 * s : Nat) : Int) := by
  let rn := (Float.F64.toRat r).1
  let R := rn.natAbs
  let s := (Float.F64.toRat r).2
  let L : Nat := 36028797018963968
  let E : Nat := 5260067199053271
  let D : Nat := 27324165251745636
  let b : Nat := 6831041312936409
  let bD : Nat := 9007199254740992
  let q := Float.F64.muladd r (MathFuncs.lit 0x3fc2b000d4e4edd7)
    (MathFuncs.lit 0xbfe844cbbee751d9)
  let n := rn * (E : Int) * (bD : Int) - (b : Int) * ((s * L : Nat) : Int)
  let d := s * L * bD
  let N := (E : Int) * rn - (D : Int) * (s : Int)
  let den := L * s
  have source := cbrt64_innerLinearSigned r input
  have coefficients := tailCbrt64CoefficientRationals
  have signed : (4096 * n - (n.natAbs : Int)) * ((Float.F64.toRat q).2 : Int) ≤
      4096 * (Float.F64.toRat q).1 * (d : Int) := by
    simpa only [coefficients.2.2.2.2, coefficients.2.2.2.1, n, d, q,
      rn, s, E, L, b, bD,
      show ((5260067199053271 : Nat) : Int) = 5260067199053271 from rfl,
      show ((6831041312936409 : Nat) : Int) = 6831041312936409 from rfl,
      Int.neg_mul, Int.sub_eq_add_neg] using source.2.2.1
  have inputRatio := cbrt32_doubleRatio input
  have positiveS : 0 < s := inputRatio.denominator
  have positiveD : 0 < d := Nat.mul_pos (Nat.mul_pos positiveS (by decide)) (by decide)
  have positiveDen : 0 < den := Nat.mul_pos (by decide) positiveS
  have nonnegative : 0 ≤ rn := by
    have sign := cbrt32_doubleNumeratorSign input
    simp only [decide_eq_false_iff_not] at sign
    dsimp only [rn]
    omega
  have rnValue : rn = (R : Int) := (Int.natAbs_of_nonneg nonnegative).symm
  have sameRatio : n * (den : Int) = N * (d : Int) := by
    have relation := tailCbrtCommonAffineRatio rn (s : Int) (E : Int) (L : Int)
      (b : Int) (bD : Int) (E : Int) (D : Int) (L : Int) (by rfl) (by decide)
    simpa only [n, den, N, d, Int.natCast_mul] using relation
  have normalized := tailCbrtSignedEnvelopeRescale n N (Float.F64.toRat q).1 d den
    (Float.F64.toRat q).2 positiveD sameRatio signed
  have transported := tailCbrtSignedLowerTransfer N (Float.F64.toRat q).1 den
    (Float.F64.toRat q).2 den (E * R) (D * s) positiveDen source.2.1 positiveDen
    (by simpa only [N, rnValue, Int.natCast_mul] using (Int.le_refl (N * (den : Int))))
    normalized
  simp only [den, E, D, L, q, R, rn, s, Int.natCast_mul, Int.mul_assoc] at transported ⊢
  omega

theorem tailCbrt64PolynomialBand (r : Float.F64)
    (input : CbrtDoubleBand r false 1 32 16 1) :
    CbrtDoubleBand
      (Float.F64.add
        (MathFuncs.horner r [MathFuncs.lit 0x3ffe03e60f61e692,
          MathFuncs.lit 0xbffe28e092f02420, MathFuncs.lit 0x3ff9f1604a49d6c2])
        (Float.F64.mul (Float.F64.mul (Float.F64.mul r r) r)
          (MathFuncs.horner r [MathFuncs.lit 0xbfe844cbbee751d9,
            MathFuncs.lit 0x3fc2b000d4e4edd7]))) false 1 4 (2 ^ 15) 1 := by
  let R := (Float.F64.toRat r).1.natAbs
  let s := (Float.F64.toRat r).2
  let q := Float.F64.muladd r (MathFuncs.lit 0x3fc2b000d4e4edd7)
    (MathFuncs.lit 0xbfe844cbbee751d9)
  let p := Float.F64.muladd r
    (Float.F64.muladd r (MathFuncs.lit 0x3ff9f1604a49d6c2)
      (MathFuncs.lit 0xbffe28e092f02420)) (MathFuncs.lit 0x3ffe03e60f61e692)
  let z := Float.F64.mul (Float.F64.mul r r) r
  let v := Float.F64.mul z q
  have rRatio := cbrt32_doubleRatio input
  have cube := tailCbrt64PreciseCube input
  have qFacts := tailCbrt64LinearMagnitude r input
  have pFacts := cbrt64_outerQuadratic r input
  have product := tailCbrt64SignedCubeProduct cube.1 qFacts.1 qFacts.2.1 qFacts.2.2.2
    (by have bound := qFacts.2.2.1; omega)
  have zRatio := cbrt32_doubleRatio cube.1
  have zNonnegative : 0 ≤ (Float.F64.toRat z).1 := by
    have sign := cbrt32_doubleNumeratorSign cube.1
    simp only [decide_eq_false_iff_not] at sign
    dsimp only [z]
    omega
  have zValue : (Float.F64.toRat z).1 = ((Float.F64.toRat z).1.natAbs : Int) :=
    (Int.natAbs_of_nonneg zNonnegative).symm
  have productLower :
      (4096 * (((Float.F64.toRat z).1.natAbs : Int) * (Float.F64.toRat q).1) -
        ((((Float.F64.toRat z).1.natAbs : Int) * (Float.F64.toRat q).1).natAbs : Int)) *
          ((Float.F64.toRat v).2 : Int) ≤
      4096 * (Float.F64.toRat v).1 *
        (((Float.F64.toRat z).2 * (Float.F64.toRat q).2 : Nat) : Int) := by
    simpa only [← zValue] using product.2.2.1
  have qLower := tailCbrt64InnerLinearLower r input
  have vCoefficient := tailCbrtHornerVLower R s 5260067199053271 27324165251745636
    36028797018963968 (Float.F64.toRat z).1.natAbs (Float.F64.toRat z).2
    (Float.F64.toRat q).2 (Float.F64.toRat v).2 (Float.F64.toRat q).1
    (Float.F64.toRat v).1 rRatio.denominator (by decide) zRatio.denominator
    qFacts.2.1 product.2.1 qLower cube.2.1 cube.2.2 productLower
  have pScaled := Int.mul_le_mul_of_nonneg_left pFacts.2.2.2
    (by decide : (0 : Int) ≤ 8)
  have pCoefficient :
      ((4095 * 4096 * 67588287494042768) * ((s : Int) * (s : Int)) -
        (4097 * 4097 * 67913554434531584) * ((R : Int) * (s : Int)) +
        (4095 * 4095 * 58418162266191376) * ((R : Int) * (R : Int))) *
          ((Float.F64.toRat p).2 : Int) ≤
      (4096 * 4096 * 36028797018963968) * (Float.F64.toRat p).1 *
        ((s : Int) * (s : Int)) := by
    rw [show (67588287494042768 : Int) = 8 * 8448535936755346 from by decide,
      show (67913554434531584 : Int) = 8 * 8489194304316448 from by decide,
      show (58418162266191376 : Int) = 8 * 7302270283273922 from by decide,
      show (36028797018963968 : Int) = 8 * 4503599627370496 from by decide]
    simp only [R, s, p, Int.natCast_mul, Int.mul_add, Int.add_mul, Int.mul_sub,
      Int.sub_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at pScaled ⊢
    omega
  have pRatio := cbrt32_doubleRatio pFacts.1
  have sumLower := tailCbrt64QuarticSumLower (R : Int) (s : Int)
    (Float.F64.toRat p).1 ((Float.F64.toRat p).2 : Int)
    (Float.F64.toRat v).1 ((Float.F64.toRat v).2 : Int)
    (by omega) (Int.natCast_pos.mpr rRatio.denominator)
    (Int.natCast_pos.mpr pRatio.denominator)
    (Int.natCast_pos.mpr product.2.1)
    pCoefficient (by simp only [Int.natCast_mul, Int.mul_assoc] at vCoefficient ⊢; omega)
  have magnitude := tailCbrt64ProductMagnitude cube.1 qFacts.2.2.1 qFacts.2.1
    product.2.2.2.2
  have final := tailCbrt64PolynomialAdd pFacts.1 product.1 product.2.1 magnitude
    (by simpa only [Int.natCast_mul] using sumLower)
  simpa only [p, q, z, v, MathFuncs.horner] using final

theorem tailCbrt64PolynomialFull (t r : Float.F64) (sign : Bool)
    (seed : CbrtDoubleBand t sign 1 (2 ^ 359) (2 ^ 343) 1)
    (input : CbrtDoubleBand r false 1 32 16 1) :
    CbrtDoubleBand (cbrtN_polynomial t r) sign 1 (2 ^ 362) (2 ^ 359) 1 ∧
      CbrtRatioBand (Float.F64.toRat (cbrtN_polynomial t r)).1.natAbs
        (Float.F64.toRat (cbrtN_polynomial t r)).2
        (Float.F64.toRat t).1.natAbs (8 * (Float.F64.toRat t).2)
        (2 ^ 16 * (Float.F64.toRat t).1.natAbs) (Float.F64.toRat t).2 := by
  let p := Float.F64.add
    (MathFuncs.horner r [MathFuncs.lit 0x3ffe03e60f61e692,
      MathFuncs.lit 0xbffe28e092f02420, MathFuncs.lit 0x3ff9f1604a49d6c2])
    (Float.F64.mul (Float.F64.mul (Float.F64.mul r r) r)
      (MathFuncs.horner r [MathFuncs.lit 0xbfe844cbbee751d9,
        MathFuncs.lit 0x3fc2b000d4e4edd7]))
  have polynomial : CbrtDoubleBand p false 1 4 (2 ^ 15) 1 :=
    tailCbrt64PolynomialBand r input
  have seedRatio := cbrt32_doubleRatio seed
  have polynomialRatio := cbrt32_doubleRatio polynomial
  have source := cbrtI_ratioMul seedRatio polynomialRatio
  have safe : CbrtRatioBand
      ((Float.F64.toRat t).1.natAbs * (Float.F64.toRat p).1.natAbs)
      ((Float.F64.toRat t).2 * (Float.F64.toRat p).2)
      1 (2 ^ 361) (2 ^ 358) 1 := by
    simpa only [show (361 : Nat) = 359 + 2 from rfl,
      show (358 : Nat) = 343 + 15 from rfl, Nat.pow_add, Nat.one_mul, Nat.mul_one]
      using source
  have rounded := tailCbrt64PreciseMulBand seed polynomial source safe (by decide) (by decide)
  have outputSign : (sign != false) = sign := by cases sign <;> rfl
  rw [outputSign] at rounded
  have global : CbrtDoubleBand (Float.F64.mul t p) sign 1 (2 ^ 362) (2 ^ 359) 1 := by
    apply cbrtI_bandWiden rounded.1
    · exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide))
    · decide
    · have bound := Nat.mul_le_mul_right (2 ^ 359) (by decide : 4096 * 4 ≤ 4095 * 8)
      simpa only [show (362 : Nat) = 359 + 3 from rfl, Nat.pow_add,
        Nat.one_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using bound
    · have bound := Nat.mul_le_mul_right (2 ^ 343)
        (by decide : 4097 * 2 ^ 15 ≤ 4096 * 2 ^ 16)
      simpa only [show (359 : Nat) = 343 + 16 from rfl, Nat.pow_add,
        Nat.one_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using bound
  let n := (Float.F64.toRat t).1.natAbs
  let d := (Float.F64.toRat t).2
  have exactSeed : CbrtRatioBand n d n d n d :=
    ⟨seedRatio.denominator, seedRatio.numerator, Nat.le_refl _, Nat.le_refl _⟩
  have sourceRelative := cbrtI_ratioMul exactSeed polynomialRatio
  have outputRatio := cbrt32_doubleRatio rounded.1
  have relative := cbrtI_ratioRounded sourceRelative outputRatio.numerator
    outputRatio.denominator rounded.2.1 rounded.2.2
  have relativeWide : CbrtRatioBand (Float.F64.toRat (Float.F64.mul t p)).1.natAbs
      (Float.F64.toRat (Float.F64.mul t p)).2 n (8 * d) (2 ^ 16 * n) d := by
    apply cbrtI_ratioWiden relative
    · exact Nat.mul_pos (by decide) (Nat.mul_pos seedRatio.denominator (by decide))
    · exact Nat.mul_pos (by decide) (Nat.mul_pos seedRatio.denominator (by decide))
    · have bound := Nat.mul_le_mul_right (n * d) (by decide : 4096 * 4 ≤ 4095 * 8)
      simpa only [Nat.one_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm,
        Nat.mul_left_comm] using bound
    · have bound := Nat.mul_le_mul_right (n * d)
        (by decide : 4097 * 2 ^ 15 ≤ 4096 * 2 ^ 16)
      simpa only [Nat.one_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm,
        Nat.mul_left_comm] using bound
  change CbrtDoubleBand (Float.F64.mul t p) sign 1 (2 ^ 362) (2 ^ 359) 1 ∧
    CbrtRatioBand (Float.F64.toRat (Float.F64.mul t p)).1.natAbs
      (Float.F64.toRat (Float.F64.mul t p)).2 n (8 * d) (2 ^ 16 * n) d
  exact ⟨global, relativeWide⟩

end JuliaLean.Proofs.base.special.cbrtArchiveSectionA
