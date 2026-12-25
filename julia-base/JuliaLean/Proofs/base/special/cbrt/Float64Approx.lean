import JuliaLean.Proofs.base.special.cbrt.Bands

set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

namespace JuliaLean.Proofs.base.special.cbrtArchiveSectionA

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov

theorem tailCbrtF64DivisionConstant64 :
    Float.F64.div (Float.F64.ofBits 0x409ff80000000000)
      (Float.F64.ofBits 0x4008000000000000) =
      Float.F64.ofBits 0x4085500000000000 := by
  rw [cbrtR_f64DivEquation _ _ (by decide) (by decide) (by decide)]
  change Float.F64.roundRat
      20262602563023104339548865298432
      29710560942849126597578981376 false = _
  exact tailCbrtRoundNatural
    20262602563023104339548865298432
    29710560942849126597578981376 9 5998935441145856
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem tailCbrtF64SubtractConstant64 :
    Float.F64.sub (Float.F64.ofBits 0x4085500000000000)
      (Float.F64.ofBits 0x3fa0ed8c97e0d750) =
      Float.F64.ofBits 0x40854fbc49cda07d := by
  have leftNaN : Float.F64.isnan (Float.F64.ofBits 0x4085500000000000) = false := by decide
  have rightNaN : Float.F64.isnan (Float.F64.ofBits 0x3fa0ed8c97e0d750) = false := by decide
  have negative : Float.F64.neg (Float.F64.ofBits 0x3fa0ed8c97e0d750) =
      Float.F64.ofBits 0xbfa0ed8c97e0d750 := by decide
  simp only [Float.F64.sub, leftNaN, rightNaN, Bool.false_eq_true, ite_false, negative]
  rw [cbrtR_f64AddEquation _ _ (by decide) (by decide)]
  change Float.F64.roundRat
      864495797839577590610832442523648
      1267650600228229401496703205376 false = _
  exact tailCbrtRoundNatural
    864495797839577590610832442523648
    1267650600228229401496703205376 9 5998644621582461
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem tailCbrtF64MultiplyConstant64 :
    Float.F64.mul (Float.F64.ofBits 0x40854fbc49cda07d)
      (Float.F64.ofBits 0x4130000000000000) =
      Float.F64.ofBits 0x41c54fbc49cda07d := by
  rw [cbrtR_f64MulEquation _ _ (by decide) (by decide)]
  change Float.F64.roundRat
      27015493682486801347059862470656 37778931862957161709568 false = _
  exact tailCbrtRoundNatural
    27015493682486801347059862470656 37778931862957161709568 29 5998644621582461
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem tailCbrtF64FloorConstant64 :
    Float.F64.floor (Float.F64.ofBits 0x41c54fbc49cda07d) =
      Float.F64.ofBits 0x41c54fbc49800000 := by
  change Float.F64.roundRat 715094163 1 false = _
  exact tailCbrtRoundNatural 715094163 1 29 5998644616495104
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem tailCbrtFP64OfInt2046 :
    FP.ofInt .f64 2046 = FP.lit .f64 0x409ff80000000000 := by
  change (Fl.roundRat 2046 1 false : Fl double) = _
  exact cbrtW_exactDyadicRound 2046 1 2046 10 0 false
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem tailCbrtFP64DivideConstant64 :
    FP.div (FP.ofInt .f64 2046) (FP.ofInt .f64 3) =
      FP.lit .f64 0x4085500000000000 := by
  rw [tailCbrtFP64OfInt2046, tailCbrtFP64OfInt3]
  simp only [FP.div, FP.toD, FP.ofD, cbrtW_convertSame]
  change Fl.ofF64 (Float.F64.div (Float.F64.ofBits 0x409ff80000000000)
    (Float.F64.ofBits 0x4008000000000000)) = _
  rw [tailCbrtF64DivisionConstant64]
  exact cbrtR_ofF64OfBits _

theorem tailCbrtFP64AdjConstant64 :
    FP.sub (FP.div (FP.ofInt .f64 2046) (FP.ofInt .f64 3))
      (FP.lit .f64 0x3fa0ed8c97e0d750) =
      FP.lit .f64 0x40854fbc49cda07d := by
  rw [tailCbrtFP64DivideConstant64]
  simp only [FP.sub, FP.toD, FP.ofD, cbrtW_convertSame]
  change Fl.ofF64 (Float.F64.sub (Float.F64.ofBits 0x4085500000000000)
    (Float.F64.ofBits 0x3fa0ed8c97e0d750)) = _
  rw [tailCbrtF64SubtractConstant64]
  exact cbrtR_ofF64OfBits _

theorem tailCbrtExp2_20 :
    MathFuncs.exp2Int (JInt.wrap .i64 20) =
      Float.F64.ofBits 0x4130000000000000 := by
  rfl

theorem tailCbrtFP64ScaledConstant64 :
    FP.mul (FP.sub (FP.div (FP.ofInt .f64 2046) (FP.ofInt .f64 3))
        (FP.lit .f64 0x3fa0ed8c97e0d750))
      (FP.of64 (MathFuncs.exp2Int (JInt.wrap .i64 20))) =
      FP.lit .f64 0x41c54fbc49cda07d := by
  rw [tailCbrtFP64AdjConstant64, tailCbrtExp2_20]
  simp only [FP.mul, FP.toD, FP.ofD, cbrtW_convertSame]
  change Fl.ofF64 (Float.F64.mul (Float.F64.ofBits 0x40854fbc49cda07d)
    (Float.F64.ofBits 0x4130000000000000)) = _
  rw [tailCbrtF64MultiplyConstant64]
  exact cbrtR_ofF64OfBits _

theorem tailCbrtFP64FloorConstant64 :
    FP.floor (FP.lit .f64 0x41c54fbc49cda07d) =
      FP.lit .f64 0x41c54fbc49800000 := by
  simp only [FP.floor, FP.roundI, FP.toD, FP.ofD, cbrtW_convertSame]
  change Fl.ofF64 (Float.F64.floor (Float.F64.ofBits 0x41c54fbc49cda07d)) = _
  rw [tailCbrtF64FloorConstant64]
  exact cbrtR_ofF64OfBits _

theorem tailCbrtFloorAdj64 :
    (FP.unsafeTrunc .u32 (FP.floor
      (FP.mul (FP.sub (FP.div (FP.ofInt .f64 2046) (FP.ofInt .f64 3))
          (FP.lit .f64 0x3fa0ed8c97e0d750))
        (FP.of64 (MathFuncs.exp2Int (JInt.wrap .i64 20)))))).val.toNat =
      0x2a9f7893 := by
  rw [tailCbrtFP64ScaledConstant64, tailCbrtFP64FloorConstant64]
  rfl

theorem tailCbrt64SeedCubeRatio (x t : FV .f64)
    (inputFinite : x.isfinite = true) (inputNormal : 0 < x.expField)
    (seedFinite : t.isfinite = true) (seedNormal : 0 < t.expField)
    (relationLow : (x.expField : Int) + 2043 ≤ 3 * (t.expField : Int))
    (relationHigh : 3 * (t.expField : Int) ≤ (x.expField : Int) + 2046) :
    CbrtRatioBand
      ((t.toRat.1.natAbs * t.toRat.1.natAbs) *
        (t.toRat.1.natAbs * x.toRat.2))
      ((t.toRat.2 * t.toRat.2) * (t.toRat.2 * x.toRat.1.natAbs))
      1 16 8 1 := by
  let mt := t.frac + 2 ^ 52
  let mx := x.frac + 2 ^ 52
  let kt : Int := (t.expField : Int) - 1023 - 52
  let kx : Int := (x.expField : Int) - 1023 - 52
  let up := kt.toNat + kt.toNat + (kt.toNat + (-kx).toNat)
  let down := (-kt).toNat + (-kt).toNat + ((-kt).toNat + kx.toNat)
  have tparts := cbrtW_normalParts t seedNormal seedFinite
  have xparts := cbrtW_normalParts x inputNormal inputFinite
  have tnumerator : t.toRat.1.natAbs = mt * 2 ^ kt.toNat := tparts.1
  have tdenominator : t.toRat.2 = 2 ^ (-kt).toNat := tparts.2.1
  have xnumerator : x.toRat.1.natAbs = mx * 2 ^ kx.toNat := xparts.1
  have xdenominator : x.toRat.2 = 2 ^ (-kx).toNat := xparts.2.1
  have tfraction : t.frac < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have xfraction : x.frac < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have mtLow : 2 ^ 52 ≤ mt := by dsimp only [mt]; omega
  have mtHigh : mt ≤ 2 ^ 53 := by dsimp only [mt]; omega
  have mxLow : 2 ^ 52 ≤ mx := by dsimp only [mx]; omega
  have mxHigh : mx ≤ 2 ^ 53 := by dsimp only [mx]; omega
  have cubeLow : 2 ^ 156 ≤ (mt * mt) * mt := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul mtLow mtLow) mtLow
    simpa only [← Nat.pow_add] using h
  have cubeHigh : (mt * mt) * mt ≤ 2 ^ 159 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul mtHigh mtHigh) mtHigh
    simpa only [← Nat.pow_add] using h
  have exponentLow : 104 + up ≤ down := by
    have splitT := Int.toNat_sub_toNat_neg kt
    have splitX := Int.toNat_sub_toNat_neg kx
    dsimp only [up, down, kt, kx] at splitT splitX ⊢
    omega
  have exponentHigh : down ≤ 107 + up := by
    have splitT := Int.toNat_sub_toNat_neg kt
    have splitX := Int.toNat_sub_toNat_neg kx
    dsimp only [up, down, kt, kx] at splitT splitX ⊢
    omega
  have numerator :
      ((t.toRat.1.natAbs * t.toRat.1.natAbs) *
        (t.toRat.1.natAbs * x.toRat.2)) = ((mt * mt) * mt) * 2 ^ up := by
    rw [tnumerator, xdenominator]
    simp only [up, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have denominator :
      ((t.toRat.2 * t.toRat.2) * (t.toRat.2 * x.toRat.1.natAbs)) =
        mx * 2 ^ down := by
    rw [tdenominator, xnumerator]
    simp only [down, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have tfacts := cbrtI_normalFacts t seedNormal seedFinite
  have xfacts := cbrtI_normalFacts x inputNormal inputFinite
  refine ⟨Nat.mul_pos (Nat.mul_pos tfacts.1 tfacts.1)
      (Nat.mul_pos tfacts.1 xfacts.2.1),
    Nat.mul_pos (Nat.mul_pos tfacts.2.1 tfacts.2.1)
      (Nat.mul_pos tfacts.2.1 xfacts.1), ?_, ?_⟩
  · rw [numerator, denominator, Nat.one_mul]
    have first := Nat.mul_le_mul_right (2 ^ down) mxHigh
    have power := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat))
      (show 53 + down ≤ 156 + up + 4 by omega)
    have second : 2 ^ 53 * 2 ^ down ≤ 2 ^ 156 * 2 ^ up * 16 := by
      simpa only [Nat.pow_add, show (2 : Nat) ^ 4 = 16 from rfl] using power
    have third := Nat.mul_le_mul_right 16 (Nat.mul_le_mul_right (2 ^ up) cubeLow)
    exact Nat.le_trans first (Nat.le_trans second third)
  · rw [numerator, denominator, Nat.mul_one]
    have first := Nat.mul_le_mul_right (2 ^ up) cubeHigh
    have power := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat))
      (show 159 + up ≤ 3 + 52 + down by omega)
    have second : 2 ^ 159 * 2 ^ up ≤ 8 * (2 ^ 52 * 2 ^ down) := by
      simpa only [Nat.pow_add, show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_assoc] using power
    have third := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right (2 ^ down) mxLow)
    exact Nat.le_trans first (Nat.le_trans second third)

theorem cbrtF64_exponentBand (x : FV .f64) (sign : Bool) (low high : Nat)
    (finite : x.isfinite = true) (nonzero : x.iszero = false)
    (normal : 0 < x.expField) (sameSign : x.signbit = sign)
    (lowerField : 1023 ≤ x.expField + low) (upperField : x.expField + 1 ≤ 1023 + high) :
    CbrtMagnitudeBand x sign 1 (2 ^ low) (2 ^ high) 1 := by
  let k : Int := (x.expField : Int) - 1023 - 52
  let m := x.frac + 2 ^ 52
  have parts := cbrtW_normalParts x normal finite
  have facts := cbrtI_normalFacts x normal finite
  have numerator : x.toRat.1.natAbs = m * 2 ^ k.toNat := parts.1
  have denominator : x.toRat.2 = 2 ^ (-k).toNat := parts.2.1
  have fraction : x.frac < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have mantissaLow : 2 ^ 52 ≤ m := by dsimp only [m]; omega
  have mantissaHigh : m ≤ 2 ^ 53 := by dsimp only [m]; omega
  have lowerScale : (-k).toNat ≤ 52 + k.toNat + low := by
    have split := Int.toNat_sub_toNat_neg k
    dsimp only [k] at split ⊢
    omega
  have upperScale : 53 + k.toNat ≤ high + (-k).toNat := by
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

private theorem ofBits_toBits_poly {f : Fmt} (n : Nat) :
    (Fl.ofBits n : Fl f).toBits = n % 2 ^ f.width := rfl

private theorem cbrtF64_hi_mag0 (v : Nat) (v31 : v < 2 ^ 31) :
    (Bits.fromhighword64 v).magnitude = v * 2 ^ 32 := by
  have p2 : (0 : Nat) < 2 := by decide
  have p32 : 0 < 2 ^ 32 := Nat.pow_pos p2
  have v32 : v < 2 ^ 32 :=
    Nat.lt_trans v31 (Nat.pow_lt_pow_right (by decide) (by decide : 31 < 32))
  have s63 : v * 2 ^ 32 < 2 ^ 63 := by
    rw [show (63 : Nat) = 31 + 32 from rfl, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right v31 p32
  have s64 : v * 2 ^ 32 < 2 ^ 64 := by
    rw [show (64 : Nat) = 32 + 32 from rfl, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right v32 p32
  unfold Bits.fromhighword64 Fl.magnitude
  rw [ofBits_toBits_poly, show (FTy.f64).fmt.width = 64 from rfl,
    show (FTy.f64).fmt.eb + (FTy.f64).fmt.sb = 63 from rfl,
    Nat.mod_eq_of_lt v32, Nat.mod_eq_of_lt s64, Nat.mod_eq_of_lt s63]

private theorem cbrtF64_hi_bits (s : Bool) (v : Nat) (v31 : v < 2 ^ 31) :
    (Fl.ofBits ((Bits.fromhighword64 v).magnitude +
      if s then 2 ^ ((FTy.f64).fmt.eb + (FTy.f64).fmt.sb) else 0) : FV .f64).toBits =
      v * 2 ^ 32 + if s then 2 ^ 63 else 0 := by
  have p2 : (0 : Nat) < 2 := by decide
  have p32 : 0 < 2 ^ 32 := Nat.pow_pos p2
  have v32 : v < 2 ^ 32 :=
    Nat.lt_trans v31 (Nat.pow_lt_pow_right (by decide) (by decide : 31 < 32))
  have s63 : v * 2 ^ 32 < 2 ^ 63 := by
    rw [show (63 : Nat) = 31 + 32 from rfl, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right v31 p32
  have s64 : v * 2 ^ 32 < 2 ^ 64 := by
    rw [show (64 : Nat) = 32 + 32 from rfl, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right v32 p32
  have hsum64 : v * 2 ^ 32 + (if s then 2 ^ 63 else 0) < 2 ^ 64 := by
    cases s
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      exact s64
    · simp only [ite_true]
      rw [show (64 : Nat) = 63 + 1 from rfl, Nat.pow_succ, Nat.mul_two]
      exact Nat.add_lt_add_right s63 (2 ^ 63)
  rw [cbrtF64_hi_mag0 v v31, show (FTy.f64).fmt.eb + (FTy.f64).fmt.sb = 63 from rfl,
    ofBits_toBits_poly, show (FTy.f64).fmt.width = 64 from rfl]
  exact Nat.mod_eq_of_lt hsum64

private theorem cbrtF64_hi_fields (t : FV .f64) (s : Bool) (v : Nat)
    (hlo : 664 * 2 ^ 20 ≤ v) (hhi : v < 1365 * 2 ^ 20)
    (hbits : t.toBits = v * 2 ^ 32 + if s then 2 ^ 63 else 0) :
    t.isfinite = true ∧ t.iszero = false ∧ t.signbit = s ∧
      t.expField = v / 2 ^ 20 ∧ 664 ≤ t.expField ∧ t.expField ≤ 1364 := by
  have p2 : (0 : Nat) < 2 := by decide
  have p20 : 0 < 2 ^ 20 := Nat.pow_pos p2
  have p32 : 0 < 2 ^ 32 := Nat.pow_pos p2
  have p52 : 0 < 2 ^ 52 := Nat.pow_pos p2
  have v31 : v < 2 ^ 31 := by
    have h1 : 1365 * 2 ^ 20 ≤ 2 ^ 31 := by
      rw [show (31 : Nat) = 11 + 20 from rfl, Nat.pow_add]
      exact Nat.mul_le_mul_right (2 ^ 20) (by decide : 1365 ≤ 2 ^ 11)
    exact Nat.lt_of_lt_of_le hhi h1
  have s63 : v * 2 ^ 32 < 2 ^ 63 := by
    rw [show (63 : Nat) = 31 + 32 from rfl, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right v31 p32
  have hmag : t.magnitude = v * 2 ^ 32 := by
    unfold Fl.magnitude
    rw [hbits, show (FTy.f64).fmt.eb + (FTy.f64).fmt.sb = 63 from rfl]
    cases s
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      exact Nat.mod_eq_of_lt s63
    · simp only [ite_true, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt s63
  have hsign : t.signbit = s := by
    unfold Fl.signbit
    rw [hbits, show (FTy.f64).fmt.eb + (FTy.f64).fmt.sb = 63 from rfl]
    cases s
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero, decide_eq_false_iff_not]
      exact Nat.not_le.mpr s63
    · simp only [ite_true, decide_eq_true_eq]
      exact Nat.le_add_left _ _
  have hloE : 664 ≤ v / 2 ^ 20 := (Nat.le_div_iff_mul_le p20).mpr hlo
  have hhiE : v / 2 ^ 20 ≤ 1364 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul p20).mpr hhi)
  have hlt2048 : v / 2 ^ 20 < 2 ^ 11 :=
    Nat.lt_of_le_of_lt hhiE (by decide : 1364 < 2 ^ 11)
  have hexp : t.expField = v / 2 ^ 20 := by
    unfold Fl.expField
    rw [hbits, show (FTy.f64).fmt.sb = 52 from rfl, show (FTy.f64).fmt.eb = 11 from rfl]
    have hdiv0 : v * 2 ^ 32 / 2 ^ 52 = v / 2 ^ 20 := by
      rw [show (52 : Nat) = 20 + 32 from rfl, Nat.pow_add]
      exact Nat.mul_div_mul_right v (2 ^ 20) p32
    cases s
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero, hdiv0]
      exact Nat.mod_eq_of_lt hlt2048
    · simp only [ite_true]
      rw [show (63 : Nat) = 52 + 11 from rfl, Nat.pow_add, Nat.mul_comm (2 ^ 52) (2 ^ 11),
        Nat.add_mul_div_right _ _ p52, hdiv0, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt hlt2048
  have hfin : t.isfinite = true := by
    unfold Fl.isfinite
    rw [hexp, bne_iff_ne, show (FTy.f64).fmt.emax = 2047 from rfl]
    exact Nat.ne_of_lt (Nat.lt_of_le_of_lt hhiE (by decide : 1364 < 2047))
  have hnz : t.iszero = false := by
    unfold Fl.iszero
    rw [hmag, beq_eq_false_iff_ne]
    have hvpos : 0 < v := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide : 0 < 664) p20) hlo
    exact Nat.ne_of_gt (Nat.mul_pos hvpos p32)
  exact ⟨hfin, hnz, hsign, hexp, hexp.symm ▸ hloE, hexp.symm ▸ hhiE⟩

theorem cbrtF64_recipeFields (x : FV .f64) (magic : Nat)
    (magicLow : 696569320 ≤ magic) (magicHigh : magic ≤ 715094163) :
    let u := Bits.poshighword64 x
    let v := (u / 3 + magic) % 2 ^ 32
    let t := FP.copysign (Bits.fromhighword64 v) x
    t.isfinite = true ∧ t.iszero = false ∧ t.signbit = x.signbit ∧
      t.expField = v / 2 ^ 20 ∧ 664 ≤ t.expField ∧ t.expField ≤ 1364 := by
  let u := Bits.poshighword64 x
  let v := (u / 3 + magic) % 2 ^ 32
  have unsigned : u < 2 ^ 31 := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))
  have hu3 : u / 3 < 683 * 2 ^ 20 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 3)]
    have h2 : 2 ^ 31 ≤ 683 * 2 ^ 20 * 3 := by
      rw [show (31 : Nat) = 11 + 20 from rfl, Nat.pow_add, Nat.mul_right_comm]
      exact Nat.mul_le_mul_right (2 ^ 20) (by decide : 2 ^ 11 ≤ 683 * 3)
    exact Nat.lt_of_lt_of_le unsigned h2
  have hmhi : magic ≤ 682 * 2 ^ 20 :=
    Nat.le_trans magicHigh (by decide : 715094163 ≤ 682 * 2 ^ 20)
  have rawLow : 664 * 2 ^ 20 ≤ u / 3 + magic :=
    Nat.le_trans (by decide : 664 * 2 ^ 20 ≤ 696569320)
      (Nat.le_trans magicLow (Nat.le_add_left magic (u / 3)))
  have rawHigh : u / 3 + magic < 1365 * 2 ^ 20 := by
    have hsum : 683 * 2 ^ 20 + 682 * 2 ^ 20 = 1365 * 2 ^ 20 := by
      rw [← Nat.add_mul]
    rw [← hsum]
    exact Nat.add_lt_add_of_lt_of_le hu3 hmhi
  have rawFits : u / 3 + magic < 2 ^ 32 := by
    have h32 : 1365 * 2 ^ 20 ≤ 2 ^ 32 := by
      rw [show (32 : Nat) = 12 + 20 from rfl, Nat.pow_add]
      exact Nat.mul_le_mul_right (2 ^ 20) (by decide : 1365 ≤ 2 ^ 12)
    exact Nat.lt_of_lt_of_le rawHigh h32
  have rawEquation : v = u / 3 + magic := Nat.mod_eq_of_lt rawFits
  have valueLow : 664 * 2 ^ 20 ≤ v := by rw [rawEquation]; exact rawLow
  have valueHigh : v < 1365 * 2 ^ 20 := by rw [rawEquation]; exact rawHigh
  have v31 : v < 2 ^ 31 := by
    have h1 : 1365 * 2 ^ 20 ≤ 2 ^ 31 := by
      rw [show (31 : Nat) = 11 + 20 from rfl, Nat.pow_add]
      exact Nat.mul_le_mul_right (2 ^ 20) (by decide : 1365 ≤ 2 ^ 11)
    exact Nat.lt_of_lt_of_le valueHigh h1
  exact cbrtF64_hi_fields (FP.copysign (Bits.fromhighword64 v) x) x.signbit v
    valueLow valueHigh (cbrtF64_hi_bits x.signbit v v31)

theorem cbrtF64_recipeBand (x : FV .f64) (magic : Nat)
    (magicLow : 696569320 ≤ magic) (magicHigh : magic ≤ 715094163) :
    let u := Bits.poshighword64 x
    let v := (u / 3 + magic) % 2 ^ 32
    let t := FP.copysign (Bits.fromhighword64 v) x
    CbrtMagnitudeBand t x.signbit 1 (2 ^ 359) (2 ^ 343) 1 := by
  have fields := cbrtF64_recipeFields x magic magicLow magicHigh
  dsimp only at fields ⊢
  apply cbrtF64_exponentBand _ x.signbit 359 343 fields.1 fields.2.1
    (by have lower := fields.2.2.2.2.1; omega) fields.2.2.1
  · have lower := fields.2.2.2.2.1
    omega
  · have upper := fields.2.2.2.2.2
    omega

theorem cbrtF64_recipeNormalRelation (x : FV .f64) :
    let u := Bits.poshighword64 x
    let v := (u / 3 + 715094163) % 2 ^ 32
    let t := FP.copysign (Bits.fromhighword64 v) x
    (x.expField : Int) + 2043 ≤ 3 * (t.expField : Int) ∧
      3 * (t.expField : Int) ≤ (x.expField : Int) + 2046 := by
  let u := Bits.poshighword64 x
  let v := (u / 3 + 715094163) % 2 ^ 32
  let t := FP.copysign (Bits.fromhighword64 v) x
  have fields := cbrtF64_recipeFields x 715094163 (by decide) (by decide)
  change t.isfinite = true ∧ t.iszero = false ∧ t.signbit = x.signbit ∧
    t.expField = v / 2 ^ 20 ∧ 664 ≤ t.expField ∧ t.expField ≤ 1364 at fields
  have unsigned : u < 2 ^ 31 := Nat.mod_lt _ (by decide)
  have unsignedExponent : u / 2 ^ 20 = x.expField := by
    change ((x.toBits / 2 ^ 32 % 2 ^ 32) % 2 ^ 31) / 2 ^ 20 =
      x.toBits / 2 ^ 52 % 2 ^ 11
    have bits : x.toBits < 2 ^ 64 := x.bits.isLt
    omega
  have rawFits : u / 3 + 715094163 < 2 ^ 32 := by omega
  have rawEquation : v = u / 3 + 715094163 := Nat.mod_eq_of_lt rawFits
  change (x.expField : Int) + 2043 ≤ 3 * (t.expField : Int) ∧
    3 * (t.expField : Int) ≤ (x.expField : Int) + 2046
  rw [fields.2.2.2.1]
  constructor <;> omega

theorem cbrtF64_recipeSubnormalRelation (x : FV .f64) :
    let u := Bits.poshighword64 x
    let v := (u / 3 + 696569320) % 2 ^ 32
    let t := FP.copysign (Bits.fromhighword64 v) x
    (x.expField : Int) + 1990 ≤ 3 * (t.expField : Int) ∧
      3 * (t.expField : Int) ≤ (x.expField : Int) + 1993 := by
  let u := Bits.poshighword64 x
  let v := (u / 3 + 696569320) % 2 ^ 32
  let t := FP.copysign (Bits.fromhighword64 v) x
  have fields := cbrtF64_recipeFields x 696569320 (by decide) (by decide)
  change t.isfinite = true ∧ t.iszero = false ∧ t.signbit = x.signbit ∧
    t.expField = v / 2 ^ 20 ∧ 664 ≤ t.expField ∧ t.expField ≤ 1364 at fields
  have unsigned : u < 2 ^ 31 := Nat.mod_lt _ (by decide)
  have unsignedExponent : u / 2 ^ 20 = x.expField := by
    change ((x.toBits / 2 ^ 32 % 2 ^ 32) % 2 ^ 31) / 2 ^ 20 =
      x.toBits / 2 ^ 52 % 2 ^ 11
    have bits : x.toBits < 2 ^ 64 := x.bits.isLt
    omega
  have rawFits : u / 3 + 696569320 < 2 ^ 32 := by omega
  have rawEquation : v = u / 3 + 696569320 := Nat.mod_eq_of_lt rawFits
  change (x.expField : Int) + 1990 ≤ 3 * (t.expField : Int) ∧
    3 * (t.expField : Int) ≤ (x.expField : Int) + 1993
  rw [fields.2.2.2.1]
  constructor <;> omega

theorem cbrtF64_seedCubeRatioShift (x t : FV .f64) (shift : Nat)
    (inputFinite : x.isfinite = true) (inputNormal : 0 < x.expField)
    (seedFinite : t.isfinite = true) (seedNormal : 0 < t.expField)
    (relationLow : (x.expField : Int) + 2043 ≤ 3 * (t.expField : Int) + shift)
    (relationHigh : 3 * (t.expField : Int) + shift ≤ (x.expField : Int) + 2046) :
    CbrtRatioBand
      ((t.toRat.1.natAbs * t.toRat.1.natAbs) *
        (t.toRat.1.natAbs * x.toRat.2))
      ((t.toRat.2 * t.toRat.2) * (t.toRat.2 * x.toRat.1.natAbs))
      1 (2 ^ (shift + 4)) 8 (2 ^ shift) := by
  let mt := t.frac + 2 ^ 52
  let mx := x.frac + 2 ^ 52
  let kt : Int := (t.expField : Int) - 1023 - 52
  let kx : Int := (x.expField : Int) - 1023 - 52
  let up := kt.toNat + kt.toNat + (kt.toNat + (-kx).toNat)
  let down := (-kt).toNat + (-kt).toNat + ((-kt).toNat + kx.toNat)
  have tparts := cbrtW_normalParts t seedNormal seedFinite
  have xparts := cbrtW_normalParts x inputNormal inputFinite
  have tnumerator : t.toRat.1.natAbs = mt * 2 ^ kt.toNat := tparts.1
  have tdenominator : t.toRat.2 = 2 ^ (-kt).toNat := tparts.2.1
  have xnumerator : x.toRat.1.natAbs = mx * 2 ^ kx.toNat := xparts.1
  have xdenominator : x.toRat.2 = 2 ^ (-kx).toNat := xparts.2.1
  have tfraction : t.frac < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have xfraction : x.frac < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have mtLow : 2 ^ 52 ≤ mt := by dsimp only [mt]; omega
  have mtHigh : mt ≤ 2 ^ 53 := by dsimp only [mt]; omega
  have mxLow : 2 ^ 52 ≤ mx := by dsimp only [mx]; omega
  have mxHigh : mx ≤ 2 ^ 53 := by dsimp only [mx]; omega
  have cubeLow : 2 ^ 156 ≤ (mt * mt) * mt := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul mtLow mtLow) mtLow
    simpa only [← Nat.pow_add] using h
  have cubeHigh : (mt * mt) * mt ≤ 2 ^ 159 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul mtHigh mtHigh) mtHigh
    simpa only [← Nat.pow_add] using h
  have exponentLow : 104 + up + shift ≤ down := by
    have splitT := Int.toNat_sub_toNat_neg kt
    have splitX := Int.toNat_sub_toNat_neg kx
    dsimp only [up, down, kt, kx] at splitT splitX ⊢
    omega
  have exponentHigh : down ≤ 107 + up + shift := by
    have splitT := Int.toNat_sub_toNat_neg kt
    have splitX := Int.toNat_sub_toNat_neg kx
    dsimp only [up, down, kt, kx] at splitT splitX ⊢
    omega
  have numerator :
      ((t.toRat.1.natAbs * t.toRat.1.natAbs) *
        (t.toRat.1.natAbs * x.toRat.2)) = ((mt * mt) * mt) * 2 ^ up := by
    rw [tnumerator, xdenominator]
    simp only [up, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have denominator :
      ((t.toRat.2 * t.toRat.2) * (t.toRat.2 * x.toRat.1.natAbs)) =
        mx * 2 ^ down := by
    rw [tdenominator, xnumerator]
    simp only [down, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have tfacts := cbrtI_normalFacts t seedNormal seedFinite
  have xfacts := cbrtI_normalFacts x inputNormal inputFinite
  refine ⟨Nat.mul_pos (Nat.mul_pos tfacts.1 tfacts.1)
      (Nat.mul_pos tfacts.1 xfacts.2.1),
    Nat.mul_pos (Nat.mul_pos tfacts.2.1 tfacts.2.1)
      (Nat.mul_pos tfacts.2.1 xfacts.1), ?_, ?_⟩
  · rw [numerator, denominator, Nat.one_mul]
    have first := Nat.mul_le_mul_right (2 ^ down) mxHigh
    have power := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat))
      (show 53 + down ≤ 156 + up + (shift + 4) by omega)
    have second : 2 ^ 53 * 2 ^ down ≤ 2 ^ 156 * 2 ^ up * 2 ^ (shift + 4) := by
      simpa only [Nat.pow_add] using power
    have third := Nat.mul_le_mul_right (2 ^ (shift + 4)) (Nat.mul_le_mul_right (2 ^ up) cubeLow)
    exact Nat.le_trans first (Nat.le_trans second third)
  · rw [numerator, denominator]
    have first := Nat.mul_le_mul_right (2 ^ shift) (Nat.mul_le_mul_right (2 ^ up) cubeHigh)
    have power := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat))
      (show 159 + up + shift ≤ 3 + 52 + down by omega)
    have second : 2 ^ 159 * 2 ^ up * 2 ^ shift ≤ 8 * (2 ^ 52 * 2 ^ down) := by
      simpa only [Nat.pow_add, show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_assoc] using power
    have third := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right (2 ^ down) mxLow)
    exact Nat.le_trans first (Nat.le_trans second third)

theorem tailCbrtMaxintfloat64 :
    Bits.maxintfloat .f64 = FP.lit .f64 0x4340000000000000 := by
  change (Fl.roundRat (2 ^ 53 : Int) 1 false : Fl double) = _
  exact cbrtW_exactDyadicRound (2 ^ 53 : Int) 1 1 0 53 false
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem tailCbrtMaxintfloatExponent64 :
    Bits.exponentFiniteNonzero (Bits.maxintfloat .f64) = 53 := by
  rw [tailCbrtMaxintfloat64]
  rfl

theorem tailCbrtFP64OfInt53 :
    FP.ofInt .f64 53 = FP.lit .f64 0x404a800000000000 := by
  change (Fl.roundRat 53 1 false : Fl double) = _
  exact cbrtW_exactDyadicRound 53 1 53 5 0 false
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem tailCbrtF64Div53By3 :
    Float.F64.div (Float.F64.ofBits 0x404a800000000000)
      (Float.F64.ofBits 0x4008000000000000) =
      Float.F64.ofBits 0x4031aaaaaaaaaaab := by
  rw [cbrtR_f64DivEquation _ _ (by decide) (by decide) (by decide)]
  change Float.F64.roundRat
      16796370453024039569831317471232
      950737950171172051122527404032 false = _
  exact tailCbrtRoundNatural
    16796370453024039569831317471232
    950737950171172051122527404032 4 4972724588554923
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem tailCbrtFP64Div53By3 :
    FP.div (FP.ofInt .f64 53) (FP.ofInt .f64 3) =
      FP.lit .f64 0x4031aaaaaaaaaaab := by
  rw [tailCbrtFP64OfInt53, tailCbrtFP64OfInt3]
  simp only [FP.div, FP.toD, FP.ofD, cbrtW_convertSame]
  change Fl.ofF64 (Float.F64.div (Float.F64.ofBits 0x404a800000000000)
    (Float.F64.ofBits 0x4008000000000000)) = _
  rw [tailCbrtF64Div53By3]
  exact cbrtR_ofF64OfBits _

theorem tailCbrtF64Subtract53Third :
    Float.F64.sub (Float.F64.ofBits 0x40854fbc49cda07d)
      (Float.F64.ofBits 0x4031aaaaaaaaaaab) =
      Float.F64.ofBits 0x4084c266f4784b28 := by
  have leftNaN : Float.F64.isnan (Float.F64.ofBits 0x40854fbc49cda07d) = false := by decide
  have rightNaN : Float.F64.isnan (Float.F64.ofBits 0x4031aaaaaaaaaaab) = false := by decide
  have negative : Float.F64.neg (Float.F64.ofBits 0x4031aaaaaaaaaaab) =
      Float.F64.ofBits 0xc031aaaaaaaaaaab := by decide
  simp only [Float.F64.sub, leftNaN, rightNaN, Bool.false_eq_true, ite_false, negative]
  rw [cbrtR_f64AddEquation _ _ (by decide) (by decide)]
  change Float.F64.roundRat
      1644727807100674978212774674432
      2475880078570760549798248448 false = _
  exact tailCbrtRoundNatural
    1644727807100674978212774674432
    2475880078570760549798248448 9 5843246978190120
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem tailCbrtFP64SubnormalAdj64 :
    FP.sub (FP.sub (FP.div (FP.ofInt .f64 2046) (FP.ofInt .f64 3))
      (FP.lit .f64 0x3fa0ed8c97e0d750))
      (FP.div (FP.ofInt .f64 53) (FP.ofInt .f64 3)) =
      FP.lit .f64 0x4084c266f4784b28 := by
  rw [tailCbrtFP64AdjConstant64, tailCbrtFP64Div53By3]
  simp only [FP.sub, FP.toD, FP.ofD, cbrtW_convertSame]
  change Fl.ofF64 (Float.F64.sub (Float.F64.ofBits 0x40854fbc49cda07d)
    (Float.F64.ofBits 0x4031aaaaaaaaaaab)) = _
  rw [tailCbrtF64Subtract53Third]
  exact cbrtR_ofF64OfBits _

theorem tailCbrtF64MultiplySubnormal64 :
    Float.F64.mul (Float.F64.ofBits 0x4084c266f4784b28)
      (Float.F64.ofBits 0x4130000000000000) =
      Float.F64.ofBits 0x41c4c266f4784b28 := by
  rw [cbrtR_f64MulEquation _ _ (by decide) (by decide)]
  change Float.F64.roundRat
      26315644913610801199516766699520
      37778931862957161709568 false = _
  exact tailCbrtRoundNatural
    26315644913610801199516766699520
    37778931862957161709568 29 5843246978190120
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem tailCbrtF64FloorSubnormal64 :
    Float.F64.floor (Float.F64.ofBits 0x41c4c266f4784b28) =
      Float.F64.ofBits 0x41c4c266f4000000 := by
  change Float.F64.roundRat 696569320 1 false = _
  exact tailCbrtRoundNatural 696569320 1 29 5843246970306560
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem tailCbrtFP64ScaledSubnormal64 :
    FP.mul (FP.sub (FP.sub (FP.div (FP.ofInt .f64 2046) (FP.ofInt .f64 3))
        (FP.lit .f64 0x3fa0ed8c97e0d750))
        (FP.div (FP.ofInt .f64 53) (FP.ofInt .f64 3)))
      (FP.of64 (MathFuncs.exp2Int (JInt.wrap .i64 20))) =
      FP.lit .f64 0x41c4c266f4784b28 := by
  rw [tailCbrtFP64SubnormalAdj64, tailCbrtExp2_20]
  simp only [FP.mul, FP.toD, FP.ofD, cbrtW_convertSame]
  change Fl.ofF64 (Float.F64.mul (Float.F64.ofBits 0x4084c266f4784b28)
    (Float.F64.ofBits 0x4130000000000000)) = _
  rw [tailCbrtF64MultiplySubnormal64]
  exact cbrtR_ofF64OfBits _

theorem tailCbrtFP64FloorSubnormal64 :
    FP.floor (FP.lit .f64 0x41c4c266f4784b28) =
      FP.lit .f64 0x41c4c266f4000000 := by
  simp only [FP.floor, FP.roundI, FP.toD, FP.ofD, cbrtW_convertSame]
  change Fl.ofF64 (Float.F64.floor (Float.F64.ofBits 0x41c4c266f4784b28)) = _
  rw [tailCbrtF64FloorSubnormal64]
  exact cbrtR_ofF64OfBits _

theorem tailCbrtFloorAdj64Subnormal :
    (FP.unsafeTrunc .u32 (FP.floor
      (FP.mul (FP.sub (FP.sub (FP.div (FP.ofInt .f64 2046) (FP.ofInt .f64 3))
          (FP.lit .f64 0x3fa0ed8c97e0d750))
          (FP.div (FP.ofInt .f64 53) (FP.ofInt .f64 3)))
        (FP.of64 (MathFuncs.exp2Int (JInt.wrap .i64 20)))))).val.toNat =
      0x2984cde8 := by
  rw [tailCbrtFP64ScaledSubnormal64, tailCbrtFP64FloorSubnormal64]
  rfl

theorem cbrtF64_cubeScaleTransfer {tn td xn xd sn sd : Nat}
    (tnPositive : 0 < tn) (tdPositive : 0 < td) (xnPositive : 0 < xn) (xdPositive : 0 < xd)
    (cube : CbrtRatioBand ((tn * tn) * (tn * sd)) ((td * td) * (td * sn))
      1 (2 ^ 57) 8 (2 ^ 53))
    (scale : CbrtRatioBand (sn * xd) (sd * xn) (15 * 2 ^ 53) 16 (17 * 2 ^ 53) 16) :
    CbrtRatioBand ((tn * tn) * (tn * xd)) ((td * td) * (td * xn)) 15 256 17 2 := by
  have product := cbrtI_ratioMul cube scale
  have transfer := cbrtI_ratioTransfer product
    (Nat.mul_pos (Nat.mul_pos tnPositive tnPositive) (Nat.mul_pos tnPositive xdPositive))
    (Nat.mul_pos (Nat.mul_pos tdPositive tdPositive) (Nat.mul_pos tdPositive xnPositive))
    (by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm])
  exact cbrtI_ratioWiden transfer (by decide) (by decide) (by decide) (by decide)

theorem cbrtF64_quotientRatio {tn td xn xd : Nat}
    (tnPositive : 0 < tn) (tdPositive : 0 < td) (xnPositive : 0 < xn) (xdPositive : 0 < xd)
    (seed : CbrtRatioBand tn td 1 (2 ^ 359) (2 ^ 343) 1)
    (cube : CbrtRatioBand ((tn * tn) * (tn * xd)) ((td * td) * (td * xn)) 15 256 17 2) :
    CbrtRatioBand (tn * xd) (td * xn) 1 (2 ^ 700) (2 ^ 724) 1 := by
  have square := cbrtI_ratioMul seed seed
  simp only [Nat.one_mul, Nat.mul_one, ← Nat.pow_add] at square
  have quotient := cbrtI_ratioDiv cube square
  have transferred := cbrtI_ratioTransfer quotient (Nat.mul_pos tnPositive xdPositive)
    (Nat.mul_pos tdPositive xnPositive)
    (by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm])
  apply cbrtI_ratioWiden transferred
    (by exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (by decide)
  · have powers : 2 ^ 700 = 2 ^ 14 * 2 ^ 686 := by rw [← Nat.pow_add]
    simp only [Nat.one_mul, Nat.mul_one, powers, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right (2 ^ 686) (by decide : 256 ≤ 15 * 2 ^ 14)
  · have powers : 2 ^ 724 = 2 ^ 6 * 2 ^ 718 := by rw [← Nat.pow_add]
    simp only [Nat.one_mul, Nat.mul_one, powers]
    have coefficient := Nat.mul_le_mul_right (2 ^ 718) (by decide : 17 ≤ 2 ^ 6 * 2)
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using coefficient

theorem cbrt64_sharedBand {x : FV .f64} {sign : Bool} {ln ld un ud : Nat}
    (source : CbrtMagnitudeBand x sign ln ld un ud) :
    CbrtDoubleBand (FP.to64 x) sign ln ld un ud := by
  change CbrtMagnitudeBand (Fl.ofF64 (Fl.toF64 x)) sign ln ld un ud
  have hof : (Fl.ofF64 (Fl.toF64 x) : FV .f64) = x := cbrtW_ofToF64 x
  exact hof.symm ▸ source

theorem cbrt64_productEnvelopes {a b c d n e m f p q r : Nat}
    (firstLow : p * a * e ≤ q * n * b) (firstHigh : q * n * b ≤ r * a * e)
    (secondLow : p * c * f ≤ q * m * d) (secondHigh : q * m * d ≤ r * c * f) :
    (p * p) * (a * c) * (e * f) ≤ (q * q) * (n * m) * (b * d) ∧
      (q * q) * (n * m) * (b * d) ≤ (r * r) * (a * c) * (e * f) := by
  constructor
  · simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      Nat.mul_le_mul firstLow secondLow
  · simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      Nat.mul_le_mul firstHigh secondHigh

theorem tailCbrt64SubnormalScale (x : FV .f64)
    (finite : x.isfinite = true) (nonzero : x.iszero = false)
    (exponent : x.expField = 0) :
    let output := FP.mul x (Bits.maxintfloat .f64)
    CbrtMagnitudeBand output x.signbit 1 (2 ^ 1022) 1 (2 ^ 968) ∧
      15 * (x.toRat.1.natAbs * 2 ^ 53) * output.toRat.2 ≤
        16 * output.toRat.1.natAbs * x.toRat.2 ∧
      16 * output.toRat.1.natAbs * x.toRat.2 ≤
        17 * (x.toRat.1.natAbs * 2 ^ 53) * output.toRat.2 := by
  let xx := FP.to64 x
  let kk := FP.to64 (Bits.maxintfloat .f64)
  let n := x.toRat.1 * (2 ^ 53 : Nat)
  let d := x.toRat.2
  let y := Float.F64.mul xx kk
  have parts := cbrtW_subnormalParts x exponent finite nonzero
  have numeratorX : x.toRat.1.natAbs = x.frac := by
    have h := parts.2.1
    change x.toRat.1.natAbs = x.frac * 2 ^ (0 : Nat) at h
    simpa only [Nat.pow_zero, Nat.mul_one] using h
  have denominatorX : x.toRat.2 = 2 ^ 1074 := parts.2.2.1
  have fraction : x.frac < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have facts := cbrtW_finiteNonzeroFacts x finite nonzero
  have magnitude : n.natAbs = x.frac * 2 ^ 53 := by
    simp only [n, Int.natAbs_mul, Int.natAbs_natCast, numeratorX]
  have denominator : 0 < d := facts.1
  have numerator : n ≠ 0 := by
    apply Int.natAbs_pos.mp
    rw [magnitude]
    exact Nat.mul_pos parts.1 (Nat.pow_pos (by decide))
  have lower : d ≤ n.natAbs * 2 ^ 1021 := by
    rw [magnitude]
    change x.toRat.2 ≤ x.frac * 2 ^ 53 * 2 ^ 1021
    rw [denominatorX, Nat.mul_assoc, ← Nat.pow_add]
    have h := Nat.mul_le_mul_right (2 ^ 1074) (show 1 ≤ x.frac by have := parts.1; omega)
    simpa only [Nat.one_mul] using h
  have upper : n.natAbs * 2 ^ 969 < d := by
    rw [magnitude]
    change x.frac * 2 ^ 53 * 2 ^ 969 < x.toRat.2
    rw [denominatorX, Nat.mul_assoc, ← Nat.pow_add]
    have h := Nat.mul_lt_mul_of_pos_right fraction
      (Nat.pow_pos (n := 1022) (by decide : 0 < (2 : Nat)))
    simpa only [← Nat.pow_add] using h
  have xRational : Float.F64.toRat xx = x.toRat := by
    rw [← cbrtR_ofF64ToRat]
    exact congrArg Fl.toRat (cbrtW_ofToF64 x)
  have xFinite : Float.F64.isfinite xx = true := by
    rw [← cbrtR_ofF64Finite]
    exact (congrArg Fl.isfinite (cbrtW_ofToF64 x)).trans finite
  have xSign : Float.F64.signbit xx = x.signbit := by
    rw [← cbrtR_ofF64Signbit]
    exact congrArg Fl.signbit (cbrtW_ofToF64 x)
  have kValue : kk = Float.F64.ofBits 0x4340000000000000 := by
    dsimp only [kk]
    rw [tailCbrtMaxintfloat64]
    rfl
  have kRational : Float.F64.toRat kk = (((2 ^ 53 : Nat) : Int), 1) := by
    rw [kValue]
    rfl
  have formula : y = Float.F64.roundRat n d (x.signbit != false) := by
    dsimp only [y]
    rw [cbrtR_f64MulEquation xx kk xFinite (by rw [kValue]; decide),
      xRational, kRational, xSign]
    have kSign : Float.F64.signbit kk = false := by rw [kValue]; decide
    simp only [kSign, Nat.mul_one]
    rfl
  have sign : decide (n < 0) = x.signbit := by
    have h := cbrtI_mulSign x.toRat.1 (2 ^ 53 : Nat)
      (Int.natAbs_pos.mp facts.2.1) (by
        have positive := Nat.pow_pos (n := 53) (by decide : 0 < (2 : Nat))
        omega)
    have constantSign : decide ((2 ^ 53 : Nat) < (0 : Int)) = false := by
      simp only [decide_eq_false_iff_not]
      omega
    rw [facts.2.2, constantSign] at h
    have copied : (x.signbit != false) = x.signbit := by cases x.signbit <;> rfl
    exact h.trans copied
  have rounded := cbrtR_f64RoundRatWindow n d (x.signbit != false) (-1021) (-969)
    numerator denominator (by decide) (by decide)
    (by simpa only [show (-1021 : Int).toNat = 0 from rfl,
      show (-(-1021 : Int)).toNat = 1021 from rfl, Nat.pow_zero, Nat.mul_one] using lower)
    (by simpa only [show (-969 : Int).toNat = 0 from rfl,
      show (-(-969 : Int)).toNat = 969 from rfl, Nat.pow_zero, Nat.mul_one] using upper)
  rw [← formula] at rounded
  have yFinite : (Fl.ofF64 y).isfinite = true := by
    simpa only [cbrtR_ofF64Finite] using rounded.1.1
  have yNormal : 0 < (Fl.ofF64 y).expField := by
    simpa only [cbrtR_ofF64Exponent] using rounded.1.2.2.2
  have yFacts := cbrtI_normalFacts (Fl.ofF64 y) yNormal yFinite
  rw [cbrtR_ofF64ToRat] at yFacts
  have source : CbrtRatioBand n.natAbs d 1 (2 ^ 1021) 1 (2 ^ 969) :=
    ⟨denominator, Int.natAbs_pos.mpr numerator,
      by simpa only [Nat.one_mul] using lower,
      by simpa only [Nat.one_mul] using Nat.le_of_lt upper⟩
  have ratio := cbrtI_ratioRounded source yFacts.2.1 yFacts.1 rounded.2.1 rounded.2.2
  have rawBand : CbrtDoubleBand y x.signbit 15 (16 * 2 ^ 1021) 17 (16 * 2 ^ 969) := by
    refine ⟨yFinite, ?_, yNormal, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [cbrtR_ofF64Zero] using rounded.1.2.1
    · simpa only [cbrtR_ofF64Signbit, sign] using rounded.1.2.2.1
    · simpa only [cbrtR_ofF64ToRat] using yFacts.1
    · simpa only [cbrtR_ofF64ToRat] using yFacts.2.1
    · simpa only [cbrtR_ofF64ToRat, Nat.mul_one] using ratio.lower
    · simpa only [cbrtR_ofF64ToRat, Nat.mul_one] using ratio.upper
  have band : CbrtDoubleBand y x.signbit 1 (2 ^ 1022) 1 (2 ^ 968) := by
    apply cbrtI_bandWiden rawBand
    · exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    · exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    · simp only [Nat.one_mul, show (1022 : Nat) = 1021 + 1 from rfl, Nat.pow_succ]
      omega
    · simp only [Nat.one_mul, show (969 : Nat) = 968 + 1 from rfl, Nat.pow_succ]
      omega
  have output : FP.mul x (Bits.maxintfloat .f64) = Fl.ofF64 y := by
    have hcx : (Fl.convert x : Fl double) = (x : Fl double) := cbrtW_convertSame (f := double) x
    have hck : (Fl.convert (Bits.maxintfloat .f64) : Fl double) = (Bits.maxintfloat .f64 : Fl double) :=
      cbrtW_convertSame (f := double) (Bits.maxintfloat .f64)
    have hcy : (Fl.convert (Fl.ofF64 y) : FV .f64) = Fl.ofF64 y :=
      cbrtW_convertSame (f := double) (Fl.ofF64 y)
    simp only [FP.mul, FP.toD, FP.ofD, hcx, hck]
    exact hcy
  dsimp only
  rw [output]
  refine ⟨band, ?_, ?_⟩
  · have h := rounded.2.1
    rw [← cbrtR_ofF64ToRat] at h
    simp only [n, d, Int.natAbs_mul, Int.natAbs_natCast] at h
    exact h
  · have h := rounded.2.2
    rw [← cbrtR_ofF64ToRat] at h
    simp only [n, d, Int.natAbs_mul, Int.natAbs_natCast] at h
    exact h

theorem cbrtF64_ratioPowerSafe {a b low high : Nat}
    (band : CbrtRatioBand a b 1 (2 ^ low) (2 ^ high) 1)
    (lowBound : low ≤ 1000) (highBound : high < 1000) :
    b ≤ a * 2 ^ 1000 ∧ a < b * 2 ^ 1000 := by
  apply cbrtI_ratioSafe band (by decide) (by decide) 1000
  · simpa only [Nat.one_mul] using
      Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) lowBound
  · simpa only [Nat.one_mul] using
      (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mpr highBound

theorem cbrtF64_roundBand {ln ld un ud low high : Nat}
    (n : Int) (d : Nat) (zeroSign sign : Bool)
    (source : CbrtRatioBand n.natAbs d ln ld un ud)
    (sourceSign : decide (n < 0) = sign)
    (safe : CbrtRatioBand n.natAbs d 1 (2 ^ low) (2 ^ high) 1)
    (lowBound : low ≤ 1000) (highBound : high < 1000) :
    let output := Float.F64.roundRat n d zeroSign
    CbrtDoubleBand output sign (15 * ln) (16 * ld) (17 * un) (16 * ud) ∧
      (15 * n.natAbs * (Float.F64.toRat output).2 ≤
        16 * (Float.F64.toRat output).1.natAbs * d ∧
       16 * (Float.F64.toRat output).1.natAbs * d ≤
        17 * n.natAbs * (Float.F64.toRat output).2) := by
  let output := Float.F64.roundRat n d zeroSign
  obtain ⟨safeLow, safeHigh⟩ := cbrtF64_ratioPowerSafe safe lowBound highBound
  have rounded := cbrtR_f64RoundRatWindow n d zeroSign (-1000) 1000
    (Int.natAbs_pos.mp source.numerator) source.denominator (by decide) (by decide)
    (by simpa only [show (-1000 : Int).toNat = 0 from rfl,
      show (-(-1000 : Int)).toNat = 1000 from rfl, Nat.pow_zero, Nat.mul_one] using safeLow)
    (by simpa only [show (1000 : Int).toNat = 1000 from rfl,
      show (-(1000 : Int)).toNat = 0 from rfl, Nat.pow_zero, Nat.mul_one] using safeHigh)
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

theorem cbrtF64_mulBand
    {x y : Float.F64} {sx sy : Bool} {xl xd xu xv yl yd yu yv ln ld un ud low high : Nat}
    (left : CbrtDoubleBand x sx xl xd xu xv) (right : CbrtDoubleBand y sy yl yd yu yv)
    (source : CbrtRatioBand ((Float.F64.toRat x).1.natAbs * (Float.F64.toRat y).1.natAbs)
      ((Float.F64.toRat x).2 * (Float.F64.toRat y).2) ln ld un ud)
    (safe : CbrtRatioBand ((Float.F64.toRat x).1.natAbs * (Float.F64.toRat y).1.natAbs)
      ((Float.F64.toRat x).2 * (Float.F64.toRat y).2) 1 (2 ^ low) (2 ^ high) 1)
    (lowBound : low ≤ 1000) (highBound : high < 1000) :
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
  have h := cbrtF64_roundBand ((Float.F64.toRat x).1 * (Float.F64.toRat y).1)
    ((Float.F64.toRat x).2 * (Float.F64.toRat y).2)
    (Float.F64.signbit x != Float.F64.signbit y) (sx != sy)
    (by simpa only [Int.natAbs_mul] using source) sign
    (by simpa only [Int.natAbs_mul] using safe) lowBound highBound
  simpa only [Int.natAbs_mul] using h

theorem cbrtF64_divBandFinite
    {x y : Float.F64} {sx sy : Bool} {ln ld un ud low high : Nat}
    (finiteX : Float.F64.isfinite x = true) (finiteY : Float.F64.isfinite y = true)
    (nonzeroY : Float.F64.iszero y = false)
    (positiveX : 0 < (Float.F64.toRat x).1.natAbs)
    (positiveY : 0 < (Float.F64.toRat y).1.natAbs)
    (denominatorY : 0 < (Float.F64.toRat y).2)
    (signX : decide ((Float.F64.toRat x).1 < 0) = sx)
    (signY : decide ((Float.F64.toRat y).1 < 0) = sy)
    (source : CbrtRatioBand ((Float.F64.toRat x).1.natAbs * (Float.F64.toRat y).2)
      ((Float.F64.toRat x).2 * (Float.F64.toRat y).1.natAbs) ln ld un ud)
    (safe : CbrtRatioBand ((Float.F64.toRat x).1.natAbs * (Float.F64.toRat y).2)
      ((Float.F64.toRat x).2 * (Float.F64.toRat y).1.natAbs) 1 (2 ^ low) (2 ^ high) 1)
    (lowBound : low ≤ 1000) (highBound : high < 1000) :
    let output := Float.F64.div x y
    CbrtDoubleBand output (sx != sy) (15 * ln) (16 * ld) (17 * un) (16 * ud) ∧
      (15 * ((Float.F64.toRat x).1.natAbs * (Float.F64.toRat y).2) *
          (Float.F64.toRat output).2 ≤
        16 * (Float.F64.toRat output).1.natAbs *
          ((Float.F64.toRat x).2 * (Float.F64.toRat y).1.natAbs) ∧
       16 * (Float.F64.toRat output).1.natAbs *
          ((Float.F64.toRat x).2 * (Float.F64.toRat y).1.natAbs) ≤
        17 * ((Float.F64.toRat x).1.natAbs * (Float.F64.toRat y).2) *
          (Float.F64.toRat output).2) := by
  let n := if (Float.F64.toRat y).1 < 0 then
    -((Float.F64.toRat x).1 * ((Float.F64.toRat y).2 : Int))
    else (Float.F64.toRat x).1 * ((Float.F64.toRat y).2 : Int)
  have sign := cbrtI_divSign (Float.F64.toRat x).1 (Float.F64.toRat y).1
    (Float.F64.toRat y).2 (Int.natAbs_pos.mp positiveX)
    (Int.natAbs_pos.mp positiveY) denominatorY
  rw [signX, signY] at sign
  have magnitude : n.natAbs =
      (Float.F64.toRat x).1.natAbs * (Float.F64.toRat y).2 := by
    dsimp only [n]
    split <;> simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
  dsimp only
  rw [cbrtR_f64DivEquation x y finiteX finiteY nonzeroY]
  have h := cbrtF64_roundBand n ((Float.F64.toRat x).2 * (Float.F64.toRat y).1.natAbs)
    (Float.F64.signbit x != Float.F64.signbit y) (sx != sy)
    (by simpa only [magnitude] using source) sign
    (by simpa only [magnitude] using safe) lowBound highBound
  simpa only [magnitude] using h

theorem cbrtF64_to64Rat (x : FV .f64) : Float.F64.toRat (FP.to64 x) = x.toRat := by
  rw [← cbrtR_ofF64ToRat]
  exact congrArg Fl.toRat (cbrtW_ofToF64 x)

theorem cbrtF64_to64Finite (x : FV .f64) : Float.F64.isfinite (FP.to64 x) = x.isfinite := by
  rw [← cbrtR_ofF64Finite]
  exact congrArg Fl.isfinite (cbrtW_ofToF64 x)

theorem cbrtF64_to64Zero (x : FV .f64) : Float.F64.iszero (FP.to64 x) = x.iszero := by
  rw [← cbrtR_ofF64Zero]
  exact congrArg Fl.iszero (cbrtW_ofToF64 x)

theorem cbrtF64_approxFull (x : FV .f64)
    (finite : x.isfinite = true) (nonzero : x.iszero = false) :
    ∃ t : FV .f64,
      JuliaLean.base.special.cbrt.approxCbrt (.f64 x) = .f64 t ∧
      CbrtMagnitudeBand t x.signbit 1 (2 ^ 359) (2 ^ 343) 1 ∧
      CbrtRatioBand
        ((t.toRat.1.natAbs * t.toRat.1.natAbs) *
          (t.toRat.1.natAbs * x.toRat.2))
        ((t.toRat.2 * t.toRat.2) * (t.toRat.2 * x.toRat.1.natAbs))
        15 256 17 2 := by
  let u := Bits.poshighword64 x
  have unsignedExponent : u / 2 ^ 20 = x.expField := by
    change ((x.toBits / 2 ^ 32 % 2 ^ 32) % 2 ^ 31) / 2 ^ 20 =
      x.toBits / 2 ^ 52 % 2 ^ 11
    have bits : x.toBits < 2 ^ 64 := x.bits.isLt
    omega
  have minimumBits : Bits.highword64 (FP.floatminT .f64) = 2 ^ 20 := by rfl
  by_cases exponent : x.expField = 0
  · let s := FP.mul x (Bits.maxintfloat .f64)
    let su := Bits.poshighword64 s
    let v := (su / 3 + 696569320) % 2 ^ 32
    let t := FP.copysign (Bits.fromhighword64 v) s
    have scaled := tailCbrt64SubnormalScale x finite nonzero exponent
    have seed : CbrtMagnitudeBand t s.signbit 1 (2 ^ 359) (2 ^ 343) 1 :=
      cbrtF64_recipeBand s 696569320 (by decide) (by decide)
    have relation := cbrtF64_recipeSubnormalRelation s
    change (s.expField : Int) + 1990 ≤ 3 * (t.expField : Int) ∧
      3 * (t.expField : Int) ≤ (s.expField : Int) + 1993 at relation
    have cube : CbrtRatioBand
        ((t.toRat.1.natAbs * t.toRat.1.natAbs) * (t.toRat.1.natAbs * s.toRat.2))
        ((t.toRat.2 * t.toRat.2) * (t.toRat.2 * s.toRat.1.natAbs))
        1 (2 ^ 57) 8 (2 ^ 53) :=
      cbrtF64_seedCubeRatioShift s t 53 scaled.1.finite scaled.1.normal seed.finite seed.normal
        (by have h := relation.1; omega) (by have h := relation.2; omega)
    have xfacts := cbrtW_finiteNonzeroFacts x finite nonzero
    have scaleRatio : CbrtRatioBand (s.toRat.1.natAbs * x.toRat.2)
        (s.toRat.2 * x.toRat.1.natAbs) (15 * 2 ^ 53) 16 (17 * 2 ^ 53) 16 := by
      refine ⟨Nat.mul_pos scaled.1.denominator xfacts.2.1,
        Nat.mul_pos scaled.1.numerator xfacts.1, ?_, ?_⟩
      · simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using scaled.2.1
      · simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using scaled.2.2
    have ratio := cbrtF64_cubeScaleTransfer seed.numerator seed.denominator xfacts.2.1 xfacts.1
      cube scaleRatio
    have copied : CbrtMagnitudeBand t x.signbit 1 (2 ^ 359) (2 ^ 343) 1 := by
      rw [← scaled.1.signbit]
      exact seed
    refine ⟨t, ?_, copied, ratio⟩
    have subnormalBranch : ¬ u ≥ 2 ^ 20 := by omega
    change JuliaLean.base.special.cbrt.Float32or64.f64
      (if u ≥ Bits.highword64 (FP.floatminT .f64) then _ else _) = .f64 t
    rw [minimumBits, if_neg subnormalBranch]
    change JuliaLean.base.special.cbrt.Float32or64.f64
      (FP.copysign (Bits.fromhighword64
        ((su / 3 + (FP.unsafeTrunc .u32 (FP.floor
          (FP.mul (FP.sub (FP.sub (FP.div (FP.ofInt .f64 2046) (FP.ofInt .f64 3))
              (FP.lit .f64 0x3fa0ed8c97e0d750))
              (FP.div (FP.ofInt .f64 (Bits.exponentFiniteNonzero (Bits.maxintfloat .f64)))
                (FP.ofInt .f64 3)))
            (FP.of64 (MathFuncs.exp2Int (JInt.wrap .i64 20)))))).val.toNat) % 2 ^ 32)) s) =
        .f64 t
    rw [tailCbrtMaxintfloatExponent64, tailCbrtFloorAdj64Subnormal]
  · let v := (u / 3 + 715094163) % 2 ^ 32
    let t := FP.copysign (Bits.fromhighword64 v) x
    have seed : CbrtMagnitudeBand t x.signbit 1 (2 ^ 359) (2 ^ 343) 1 :=
      cbrtF64_recipeBand x 715094163 (by decide) (by decide)
    have relation := cbrtF64_recipeNormalRelation x
    change (x.expField : Int) + 2043 ≤ 3 * (t.expField : Int) ∧
      3 * (t.expField : Int) ≤ (x.expField : Int) + 2046 at relation
    have raw := tailCbrt64SeedCubeRatio x t finite (by omega) seed.finite seed.normal
      relation.1 relation.2
    have ratio : CbrtRatioBand
        ((t.toRat.1.natAbs * t.toRat.1.natAbs) * (t.toRat.1.natAbs * x.toRat.2))
        ((t.toRat.2 * t.toRat.2) * (t.toRat.2 * x.toRat.1.natAbs))
        15 256 17 2 :=
      cbrtI_ratioWiden raw (by decide) (by decide) (by decide) (by decide)
    refine ⟨t, ?_, seed, ratio⟩
    have normalBranch : u ≥ 2 ^ 20 := by omega
    change JuliaLean.base.special.cbrt.Float32or64.f64
      (if u ≥ Bits.highword64 (FP.floatminT .f64) then _ else _) = .f64 t
    rw [minimumBits, if_pos normalBranch]
    change JuliaLean.base.special.cbrt.Float32or64.f64
      (FP.copysign (Bits.fromhighword64
        ((u / 3 + (FP.unsafeTrunc .u32 (FP.floor
          (FP.mul (FP.sub (FP.div (FP.ofInt .f64 2046) (FP.ofInt .f64 3))
              (FP.lit .f64 0x3fa0ed8c97e0d750))
            (FP.of64 (MathFuncs.exp2Int (JInt.wrap .i64 20)))))).val.toNat) % 2 ^ 32)) x) =
        .f64 t
    rw [tailCbrtFloorAdj64]

theorem cbrtF64_initialR {x t : FV .f64}
    (finite : x.isfinite = true) (nonzero : x.iszero = false)
    (seed : CbrtMagnitudeBand t x.signbit 1 (2 ^ 359) (2 ^ 343) 1)
    (exactRatio : CbrtRatioBand
      ((t.toRat.1.natAbs * t.toRat.1.natAbs) *
        (t.toRat.1.natAbs * x.toRat.2))
      ((t.toRat.2 * t.toRat.2) * (t.toRat.2 * x.toRat.1.natAbs))
      15 256 17 2) :
    CbrtDoubleBand
      (Float.F64.mul (Float.F64.mul (FP.to64 t) (FP.to64 t))
        (Float.F64.div (FP.to64 t) (FP.to64 x))) false 1 32 16 1 := by
  let tx := FP.to64 t
  let xx := FP.to64 x
  let square := Float.F64.mul tx tx
  let quotient := Float.F64.div tx xx
  have xfacts := cbrtW_finiteNonzeroFacts x finite nonzero
  have wideSeed := cbrt64_sharedBand seed
  have seedRatio := cbrt32_doubleRatio wideSeed
  have squareSource := cbrtI_ratioMul seedRatio seedRatio
  simp only [Nat.one_mul, Nat.mul_one, ← Nat.pow_add] at squareSource
  have squareRounded := cbrtF64_mulBand wideSeed wideSeed squareSource squareSource
    (by decide) (by decide)
  rw [bne_self_eq_false] at squareRounded
  have quotientRaw := cbrtF64_quotientRatio seed.numerator seed.denominator
    xfacts.2.1 xfacts.1 (cbrtI_bandRatio seed) exactRatio
  have quotientSource : CbrtRatioBand
      ((Float.F64.toRat tx).1.natAbs * (Float.F64.toRat xx).2)
      ((Float.F64.toRat tx).2 * (Float.F64.toRat xx).1.natAbs)
      1 (2 ^ 700) (2 ^ 724) 1 := by
    simpa only [tx, xx, cbrtF64_to64Rat] using quotientRaw
  have finiteT : Float.F64.isfinite tx = true := by
    simpa only [tx, cbrtF64_to64Finite] using seed.finite
  have finiteX : Float.F64.isfinite xx = true := by
    simpa only [xx, cbrtF64_to64Finite] using finite
  have nonzeroX : Float.F64.iszero xx = false := by
    simpa only [xx, cbrtF64_to64Zero] using nonzero
  have quotientRounded := cbrtF64_divBandFinite finiteT finiteX nonzeroX
    seedRatio.numerator
    (by simpa only [xx, cbrtF64_to64Rat] using xfacts.2.1)
    (by simpa only [xx, cbrtF64_to64Rat] using xfacts.1)
    (cbrt32_doubleNumeratorSign wideSeed)
    (by simpa only [xx, cbrtF64_to64Rat] using xfacts.2.2)
    quotientSource quotientSource (by decide) (by decide)
  rw [bne_self_eq_false] at quotientRounded
  have squareRatio := cbrt32_doubleRatio squareRounded.1
  have quotientRatio := cbrt32_doubleRatio quotientRounded.1
  have sharedExact : CbrtRatioBand
      (((Float.F64.toRat tx).1.natAbs * (Float.F64.toRat tx).1.natAbs) *
        ((Float.F64.toRat tx).1.natAbs * (Float.F64.toRat xx).2))
      (((Float.F64.toRat tx).2 * (Float.F64.toRat tx).2) *
        ((Float.F64.toRat tx).2 * (Float.F64.toRat xx).1.natAbs)) 15 256 17 2 := by
    simpa only [tx, xx, cbrtF64_to64Rat] using exactRatio
  have envelope := cbrt64_productEnvelopes squareRounded.2.1 squareRounded.2.2
    quotientRounded.2.1 quotientRounded.2.2
  have productRatio := cbrtI_ratioRounded sharedExact
    (Nat.mul_pos squareRatio.numerator quotientRatio.numerator)
    (Nat.mul_pos squareRatio.denominator quotientRatio.denominator)
    envelope.1 envelope.2
  change CbrtRatioBand
    ((Float.F64.toRat square).1.natAbs * (Float.F64.toRat quotient).1.natAbs)
    ((Float.F64.toRat square).2 * (Float.F64.toRat quotient).2)
    3375 65536 4913 512 at productRatio
  have safe : CbrtRatioBand
      ((Float.F64.toRat square).1.natAbs * (Float.F64.toRat quotient).1.natAbs)
      ((Float.F64.toRat square).2 * (Float.F64.toRat quotient).2)
      1 (2 ^ 5) (2 ^ 4) 1 := by
    exact cbrtI_ratioWiden productRatio (by decide) (by decide) (by decide) (by decide)
  have final := cbrt64_mulBand squareRounded.1 quotientRounded.1 productRatio safe
    (by decide) (by decide)
  exact cbrtI_bandWiden final.1 (by decide) (by decide) (by decide) (by decide)

end JuliaLean.Proofs.base.special.cbrtArchiveSectionA
