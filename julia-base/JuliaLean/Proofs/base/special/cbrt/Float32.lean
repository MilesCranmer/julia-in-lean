import JuliaLean.Proofs.base.special.cbrt.Bands

set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

namespace JuliaLean.Proofs.base.special.cbrtArchiveSectionA

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov

theorem tailCbrtF64DivisionConstant :
    Float.F64.div (Float.F64.ofBits 0x406fc00000000000)
      (Float.F64.ofBits 0x4008000000000000) =
      Float.F64.ofBits 0x40552aaaaaaaaaab := by
  rw [cbrtR_f64DivEquation _ _ (by decide) (by decide) (by decide)]
  change Float.F64.roundRat
      20123953278623141748760163385344
      237684487542793012780631851008 false = _
  exact tailCbrtRoundNatural
    20123953278623141748760163385344
    237684487542793012780631851008 6 5957887007042219
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem tailCbrtF64SubtractConstant :
    Float.F64.sub (Float.F64.ofBits 0x40552aaaaaaaaaab)
      (Float.F64.ofBits 0x3fa0ed8c97e0d750) =
      Float.F64.ofBits 0x4055288cf917ae90 := by
  have leftNaN : Float.F64.isnan (Float.F64.ofBits 0x40552aaaaaaaaaab) = false := by decide
  have rightNaN : Float.F64.isnan (Float.F64.ofBits 0x3fa0ed8c97e0d750) = false := by decide
  have negative : Float.F64.neg (Float.F64.ofBits 0x3fa0ed8c97e0d750) =
      Float.F64.ofBits 0xbfa0ed8c97e0d750 := by decide
  simp only [Float.F64.sub, leftNaN, rightNaN, Bool.false_eq_true, ite_false, negative]
  rw [cbrtR_f64AddEquation _ _ (by decide) (by decide)]
  change Float.F64.roundRat
      858286714425988539639476514717696
      10141204801825835211973625643008 false = _
  exact tailCbrtRoundNatural
    858286714425988539639476514717696
    10141204801825835211973625643008 6 5955560450535056
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem tailCbrtF64MultiplyConstant :
    Float.F64.mul (Float.F64.ofBits 0x4055288cf917ae90)
      (Float.F64.ofBits 0x4160000000000000) =
      Float.F64.ofBits 0x41c5288cf917ae90 := by
  rw [cbrtR_f64MulEquation _ _ (by decide) (by decide)]
  change Float.F64.roundRat
      26821459825812141476705548107776 37778931862957161709568 false = _
  exact tailCbrtRoundNatural
    26821459825812141476705548107776 37778931862957161709568 29 5955560450535056
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem tailCbrtF64FloorConstant :
    Float.F64.floor (Float.F64.ofBits 0x41c5288cf917ae90) =
      Float.F64.ofBits 0x41c5288cf9000000 := by
  change Float.F64.roundRat 709958130 1 false = _
  exact tailCbrtRoundNatural 709958130 1 29 5955560448983040
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem tailCbrtFP64OfInt254 :
    FP.ofInt .f64 254 = FP.lit .f64 0x406fc00000000000 := by
  change (Fl.roundRat 254 1 false : Fl double) = _
  exact cbrtW_exactDyadicRound 254 1 254 7 0 false
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem tailCbrtFP64DivideConstant :
    FP.div (FP.ofInt .f64 254) (FP.ofInt .f64 3) =
      FP.lit .f64 0x40552aaaaaaaaaab := by
  rw [tailCbrtFP64OfInt254, tailCbrtFP64OfInt3]
  simp only [FP.div, FP.toD, FP.ofD, cbrtW_convertSame]
  change Fl.ofF64 (Float.F64.div (Float.F64.ofBits 0x406fc00000000000)
    (Float.F64.ofBits 0x4008000000000000)) = _
  rw [tailCbrtF64DivisionConstant]
  exact cbrtR_ofF64OfBits _

theorem tailCbrtFP64AdjConstant :
    FP.sub (FP.div (FP.ofInt .f64 254) (FP.ofInt .f64 3))
      (FP.lit .f64 0x3fa0ed8c97e0d750) =
      FP.lit .f64 0x4055288cf917ae90 := by
  rw [tailCbrtFP64DivideConstant]
  simp only [FP.sub, FP.toD, FP.ofD, cbrtW_convertSame]
  change Fl.ofF64 (Float.F64.sub (Float.F64.ofBits 0x40552aaaaaaaaaab)
    (Float.F64.ofBits 0x3fa0ed8c97e0d750)) = _
  rw [tailCbrtF64SubtractConstant]
  exact cbrtR_ofF64OfBits _

theorem tailCbrtExp2_23 :
    MathFuncs.exp2Int (JInt.wrap .i64 23) =
      Float.F64.ofBits 0x4160000000000000 := by
  rfl

theorem tailCbrtFP64ScaledConstant :
    FP.mul (FP.sub (FP.div (FP.ofInt .f64 254) (FP.ofInt .f64 3))
        (FP.lit .f64 0x3fa0ed8c97e0d750))
      (FP.of64 (MathFuncs.exp2Int (JInt.wrap .i64 23))) =
      FP.lit .f64 0x41c5288cf917ae90 := by
  rw [tailCbrtFP64AdjConstant, tailCbrtExp2_23]
  simp only [FP.mul, FP.toD, FP.ofD, cbrtW_convertSame]
  change Fl.ofF64 (Float.F64.mul (Float.F64.ofBits 0x4055288cf917ae90)
    (Float.F64.ofBits 0x4160000000000000)) = _
  rw [tailCbrtF64MultiplyConstant]
  exact cbrtR_ofF64OfBits _

theorem tailCbrtFP64FloorConstant :
    FP.floor (FP.lit .f64 0x41c5288cf917ae90) =
      FP.lit .f64 0x41c5288cf9000000 := by
  simp only [FP.floor, FP.roundI, FP.toD, FP.ofD, cbrtW_convertSame]
  change Fl.ofF64 (Float.F64.floor (Float.F64.ofBits 0x41c5288cf917ae90)) = _
  rw [tailCbrtF64FloorConstant]
  exact cbrtR_ofF64OfBits _

theorem tailCbrtFloorAdj32 :
    (FP.unsafeTrunc .u32 (FP.floor
      (FP.mul (FP.sub (FP.div (FP.ofInt .f64 254) (FP.ofInt .f64 3))
          (FP.lit .f64 0x3fa0ed8c97e0d750))
        (FP.of64 (MathFuncs.exp2Int (JInt.wrap .i64 23)))))).val.toNat =
      0x2a5119f2 := by
  rw [tailCbrtFP64ScaledConstant, tailCbrtFP64FloorConstant]
  rfl

theorem cbrt32_correlatedIdentity (a b : Nat)
    (numerator : 0 < a) (denominator : 0 < b) :
    CbrtRatioBand a b a (2 * b) (8 * a) b := by
  refine ⟨denominator, numerator, ?_, ?_⟩
  · have h := Nat.mul_le_mul_right (a * b) (by decide : 1 ≤ 2)
    simpa only [Nat.one_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  · have h := Nat.mul_le_mul_right (a * b) (by decide : 1 ≤ 8)
    simpa only [Nat.one_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

theorem cbrt32_correlatedSumRatio {a b c d p q r s : Nat}
    (left : CbrtRatioBand p q a (2 * b) (8 * a) b)
    (right : CbrtRatioBand r s c (2 * d) (8 * c) d)
    (positiveB : 0 < b) (positiveD : 0 < d) :
    CbrtRatioBand (p * s + r * q) (q * s)
      (a * d + c * b) (2 * (b * d))
      (8 * (a * d + c * b)) (b * d) := by
  have added := cbrtI_ratioAdd left right
  apply cbrtI_ratioWiden added
  · exact Nat.mul_pos (Nat.mul_pos (by decide) positiveB)
      (Nat.mul_pos (by decide) positiveD)
  · exact Nat.mul_pos positiveB positiveD
  · apply Nat.le_of_eq
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  · apply Nat.le_of_eq
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem cbrt32_commonQuotientRatio {n e m f r d : Nat}
    (numerator : CbrtRatioBand n e r (4 * d) (16 * r) d)
    (denominator : CbrtRatioBand m f r (4 * d) (16 * r) d)
    (positiveR : 0 < r) (positiveD : 0 < d) :
    CbrtRatioBand (n * f) (e * m) 1 64 64 1 := by
  have divided := cbrtI_ratioDiv numerator denominator
  apply cbrtI_ratioWiden divided
  · exact Nat.mul_pos (Nat.mul_pos (by decide) positiveD)
      (Nat.mul_pos (by decide) positiveR)
  · exact Nat.mul_pos positiveD positiveR
  · apply Nat.le_of_eq
    calc
      1 * ((4 * d) * (16 * r)) = (4 * 16) * (d * r) := by
        simp only [Nat.one_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = (r * d) * 64 := by
        change 64 * (d * r) = (r * d) * 64
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  · apply Nat.le_of_eq
    calc
      ((16 * r) * (4 * d)) * 1 = (16 * 4) * (r * d) := by
        simp only [Nat.mul_one, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = 64 * (d * r) := by
        change 64 * (r * d) = 64 * (d * r)
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem tailCbrtMaxintfloat32 :
    Bits.maxintfloat .f32 = FP.lit .f32 0x4b800000 := by
  change (Fl.roundRat (2 ^ 24 : Int) 1 false : Fl single) = _
  exact cbrtW_exactDyadicRound (2 ^ 24 : Int) 1 1 0 24 false
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem tailCbrtMaxintfloatExponent32 :
    Bits.exponentFiniteNonzero (Bits.maxintfloat .f32) = 24 := by
  rw [tailCbrtMaxintfloat32]
  rfl

theorem tailCbrtFP64OfInt24 :
    FP.ofInt .f64 24 = FP.lit .f64 0x4038000000000000 := by
  change (Fl.roundRat 24 1 false : Fl double) = _
  exact cbrtW_exactDyadicRound 24 1 24 4 0 false
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem tailCbrtF64Div24By3 :
    Float.F64.div (Float.F64.ofBits 0x4038000000000000)
      (Float.F64.ofBits 0x4008000000000000) =
      Float.F64.ofBits 0x4020000000000000 := by
  rw [cbrtR_f64DivEquation _ _ (by decide) (by decide) (by decide)]
  change Float.F64.roundRat
      15211807202738752817960438464512
      1901475900342344102245054808064 false = _
  exact tailCbrtRoundNatural
    15211807202738752817960438464512
    1901475900342344102245054808064 3 4503599627370496
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem tailCbrtFP64Div24By3 :
    FP.div (FP.ofInt .f64 24) (FP.ofInt .f64 3) =
      FP.lit .f64 0x4020000000000000 := by
  rw [tailCbrtFP64OfInt24, tailCbrtFP64OfInt3]
  simp only [FP.div, FP.toD, FP.ofD, cbrtW_convertSame]
  change Fl.ofF64 (Float.F64.div (Float.F64.ofBits 0x4038000000000000)
    (Float.F64.ofBits 0x4008000000000000)) = _
  rw [tailCbrtF64Div24By3]
  exact cbrtR_ofF64OfBits _

theorem tailCbrtF64Subtract8 :
    Float.F64.sub (Float.F64.ofBits 0x4055288cf917ae90)
      (Float.F64.ofBits 0x4020000000000000) =
      Float.F64.ofBits 0x4053288cf917ae90 := by
  have leftNaN : Float.F64.isnan (Float.F64.ofBits 0x4055288cf917ae90) = false := by decide
  have rightNaN : Float.F64.isnan (Float.F64.ofBits 0x4020000000000000) = false := by decide
  have negative : Float.F64.neg (Float.F64.ofBits 0x4020000000000000) =
      Float.F64.ofBits 0xc020000000000000 := by decide
  simp only [Float.F64.sub, leftNaN, rightNaN, Bool.false_eq_true, ite_false, negative]
  rw [cbrtR_f64AddEquation _ _ (by decide) (by decide)]
  change Float.F64.roundRat
      3035769828169460334214017712128
      39614081257132168796771975168 false = _
  exact tailCbrtRoundNatural
    3035769828169460334214017712128
    39614081257132168796771975168 6 5392610497113744
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem tailCbrtFP64SubnormalAdj32 :
    FP.sub (FP.sub (FP.div (FP.ofInt .f64 254) (FP.ofInt .f64 3))
      (FP.lit .f64 0x3fa0ed8c97e0d750))
      (FP.div (FP.ofInt .f64 24) (FP.ofInt .f64 3)) =
      FP.lit .f64 0x4053288cf917ae90 := by
  rw [tailCbrtFP64AdjConstant, tailCbrtFP64Div24By3]
  simp only [FP.sub, FP.toD, FP.ofD, cbrtW_convertSame]
  change Fl.ofF64 (Float.F64.sub (Float.F64.ofBits 0x4055288cf917ae90)
    (Float.F64.ofBits 0x4020000000000000)) = _
  rw [tailCbrtF64Subtract8]
  exact cbrtR_ofF64OfBits _

theorem tailCbrtF64MultiplySubnormal32 :
    Float.F64.mul (Float.F64.ofBits 0x4053288cf917ae90)
      (Float.F64.ofBits 0x4160000000000000) =
      Float.F64.ofBits 0x41c3288cf917ae90 := by
  rw [cbrtR_f64MulEquation _ _ (by decide) (by decide)]
  change Float.F64.roundRat
      24286158625355682673712141697024
      37778931862957161709568 false = _
  exact tailCbrtRoundNatural
    24286158625355682673712141697024
    37778931862957161709568 29 5392610497113744
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem tailCbrtF64FloorSubnormal32 :
    Float.F64.floor (Float.F64.ofBits 0x41c3288cf917ae90) =
      Float.F64.ofBits 0x41c3288cf9000000 := by
  change Float.F64.roundRat 642849266 1 false = _
  exact tailCbrtRoundNatural 642849266 1 29 5392610495561728
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem tailCbrtFP64ScaledSubnormal32 :
    FP.mul (FP.sub (FP.sub (FP.div (FP.ofInt .f64 254) (FP.ofInt .f64 3))
        (FP.lit .f64 0x3fa0ed8c97e0d750))
        (FP.div (FP.ofInt .f64 24) (FP.ofInt .f64 3)))
      (FP.of64 (MathFuncs.exp2Int (JInt.wrap .i64 23))) =
      FP.lit .f64 0x41c3288cf917ae90 := by
  rw [tailCbrtFP64SubnormalAdj32, tailCbrtExp2_23]
  simp only [FP.mul, FP.toD, FP.ofD, cbrtW_convertSame]
  change Fl.ofF64 (Float.F64.mul (Float.F64.ofBits 0x4053288cf917ae90)
    (Float.F64.ofBits 0x4160000000000000)) = _
  rw [tailCbrtF64MultiplySubnormal32]
  exact cbrtR_ofF64OfBits _

theorem tailCbrtFP64FloorSubnormal32 :
    FP.floor (FP.lit .f64 0x41c3288cf917ae90) =
      FP.lit .f64 0x41c3288cf9000000 := by
  simp only [FP.floor, FP.roundI, FP.toD, FP.ofD, cbrtW_convertSame]
  change Fl.ofF64 (Float.F64.floor (Float.F64.ofBits 0x41c3288cf917ae90)) = _
  rw [tailCbrtF64FloorSubnormal32]
  exact cbrtR_ofF64OfBits _

theorem tailCbrtFloorAdj32Subnormal :
    (FP.unsafeTrunc .u32 (FP.floor
      (FP.mul (FP.sub (FP.sub (FP.div (FP.ofInt .f64 254) (FP.ofInt .f64 3))
          (FP.lit .f64 0x3fa0ed8c97e0d750))
          (FP.div (FP.ofInt .f64 24) (FP.ofInt .f64 3)))
        (FP.of64 (MathFuncs.exp2Int (JInt.wrap .i64 23)))))).val.toNat =
      0x265119f2 := by
  rw [tailCbrtFP64ScaledSubnormal32, tailCbrtFP64FloorSubnormal32]
  rfl

theorem cbrtF32_recipeBand (x : FV .f32) (magic : Nat)
    (magicLow : 642849266 ≤ magic) (magicHigh : magic ≤ 709958130) :
    let u := Bits.poshighword32 x
    let v := (u / 3 + magic) % 2 ^ 32
    let t := FP.copysign (Bits.fromhighword32 v) x
    CbrtMagnitudeBand t x.signbit 1 (2 ^ 51) (2 ^ 44) 1 := by
  have fields := cbrtF32_recipeFields x magic magicLow magicHigh
  dsimp only at fields ⊢
  apply cbrtF32_exponentBand _ x.signbit 51 44 fields.1 fields.2.1
    (by have lower := fields.2.2.2.2.1; omega) fields.2.2.1
  · have lower := fields.2.2.2.2.1
    omega
  · have upper := fields.2.2.2.2.2
    omega

theorem cbrt32_mulBand
    {x y : Float.F64} {sx sy : Bool} {xl xd xu xv yl yd yu yv ln ld un ud low high : Nat}
    (left : CbrtDoubleBand x sx xl xd xu xv) (right : CbrtDoubleBand y sy yl yd yu yv)
    (source : CbrtRatioBand ((Float.F64.toRat x).1.natAbs * (Float.F64.toRat y).1.natAbs)
      ((Float.F64.toRat x).2 * (Float.F64.toRat y).2) ln ld un ud)
    (safe : CbrtRatioBand ((Float.F64.toRat x).1.natAbs * (Float.F64.toRat y).1.natAbs)
      ((Float.F64.toRat x).2 * (Float.F64.toRat y).2) 1 (2 ^ low) (2 ^ high) 1)
    (lowBound : low ≤ 500) (highBound : high < 500)
    (lowDenominator : 0 < ld) (highDenominator : 0 < ud) :
    CbrtDoubleBand (Float.F64.mul x y) (sx != sy) ln (2 * ld) (2 * un) ud := by
  have leftRatio := cbrt32_doubleRatio left
  have rightRatio := cbrt32_doubleRatio right
  have finiteX : Float.F64.isfinite x = true := by
    simpa only [cbrtR_ofF64Finite] using left.finite
  have finiteY : Float.F64.isfinite y = true := by
    simpa only [cbrtR_ofF64Finite] using right.finite
  have sign := cbrtI_mulSign (Float.F64.toRat x).1 (Float.F64.toRat y).1
    (Int.natAbs_pos.mp leftRatio.numerator) (Int.natAbs_pos.mp rightRatio.numerator)
  rw [cbrt32_doubleNumeratorSign left, cbrt32_doubleNumeratorSign right] at sign
  obtain ⟨safeLow, safeHigh⟩ := cbrt32_ratioPowerSafe safe lowBound highBound
  rw [cbrtR_f64MulEquation x y finiteX finiteY]
  apply cbrt32_roundBand _ _ _ _
  · simpa only [Int.natAbs_mul] using source
  · exact sign
  · exact lowDenominator
  · exact highDenominator
  · simpa only [Int.natAbs_mul] using safeLow
  · simpa only [Int.natAbs_mul] using safeHigh

theorem cbrt32_addBand
    {x y : Float.F64} {sign : Bool} {xl xd xu xv yl yd yu yv ln ld un ud low high : Nat}
    (left : CbrtDoubleBand x sign xl xd xu xv) (right : CbrtDoubleBand y sign yl yd yu yv)
    (source : CbrtRatioBand
      ((Float.F64.toRat x).1.natAbs * (Float.F64.toRat y).2 +
        (Float.F64.toRat y).1.natAbs * (Float.F64.toRat x).2)
      ((Float.F64.toRat x).2 * (Float.F64.toRat y).2) ln ld un ud)
    (safe : CbrtRatioBand
      ((Float.F64.toRat x).1.natAbs * (Float.F64.toRat y).2 +
        (Float.F64.toRat y).1.natAbs * (Float.F64.toRat x).2)
      ((Float.F64.toRat x).2 * (Float.F64.toRat y).2) 1 (2 ^ low) (2 ^ high) 1)
    (lowBound : low ≤ 500) (highBound : high < 500)
    (lowDenominator : 0 < ld) (highDenominator : 0 < ud) :
    CbrtDoubleBand (Float.F64.add x y) sign ln (2 * ld) (2 * un) ud := by
  have leftRatio := cbrt32_doubleRatio left
  have rightRatio := cbrt32_doubleRatio right
  have finiteX : Float.F64.isfinite x = true := by
    simpa only [cbrtR_ofF64Finite] using left.finite
  have finiteY : Float.F64.isfinite y = true := by
    simpa only [cbrtR_ofF64Finite] using right.finite
  have sum := cbrtI_sameSignSum (Float.F64.toRat x).1 (Float.F64.toRat y).1
    (Float.F64.toRat x).2 (Float.F64.toRat y).2 sign
    (Int.natAbs_pos.mp leftRatio.numerator) (Int.natAbs_pos.mp rightRatio.numerator)
    leftRatio.denominator rightRatio.denominator
    (cbrt32_doubleNumeratorSign left) (cbrt32_doubleNumeratorSign right)
  obtain ⟨safeLow, safeHigh⟩ := cbrt32_ratioPowerSafe safe lowBound highBound
  rw [cbrtR_f64AddEquation x y finiteX finiteY]
  apply cbrt32_roundBand _ _ _ _
  · simpa only [sum.1] using source
  · exact sum.2
  · exact lowDenominator
  · exact highDenominator
  · simpa only [sum.1] using safeLow
  · simpa only [sum.1] using safeHigh

theorem cbrt32_divBand
    {x y : Float.F64} {sx sy : Bool} {xl xd xu xv yl yd yu yv ln ld un ud low high : Nat}
    (left : CbrtDoubleBand x sx xl xd xu xv) (right : CbrtDoubleBand y sy yl yd yu yv)
    (source : CbrtRatioBand ((Float.F64.toRat x).1.natAbs * (Float.F64.toRat y).2)
      ((Float.F64.toRat x).2 * (Float.F64.toRat y).1.natAbs) ln ld un ud)
    (safe : CbrtRatioBand ((Float.F64.toRat x).1.natAbs * (Float.F64.toRat y).2)
      ((Float.F64.toRat x).2 * (Float.F64.toRat y).1.natAbs) 1 (2 ^ low) (2 ^ high) 1)
    (lowBound : low ≤ 500) (highBound : high < 500)
    (lowDenominator : 0 < ld) (highDenominator : 0 < ud) :
    CbrtDoubleBand (Float.F64.div x y) (sx != sy) ln (2 * ld) (2 * un) ud := by
  have leftRatio := cbrt32_doubleRatio left
  have rightRatio := cbrt32_doubleRatio right
  have finiteX : Float.F64.isfinite x = true := by
    simpa only [cbrtR_ofF64Finite] using left.finite
  have finiteY : Float.F64.isfinite y = true := by
    simpa only [cbrtR_ofF64Finite] using right.finite
  have nonzeroY : Float.F64.iszero y = false := by
    simpa only [cbrtR_ofF64Zero] using right.nonzero
  have sign := cbrtI_divSign (Float.F64.toRat x).1 (Float.F64.toRat y).1
    (Float.F64.toRat y).2 (Int.natAbs_pos.mp leftRatio.numerator)
    (Int.natAbs_pos.mp rightRatio.numerator) rightRatio.denominator
  rw [cbrt32_doubleNumeratorSign left, cbrt32_doubleNumeratorSign right] at sign
  have magnitude :
      (if (Float.F64.toRat y).1 < 0 then
          -((Float.F64.toRat x).1 * ((Float.F64.toRat y).2 : Int))
        else (Float.F64.toRat x).1 * ((Float.F64.toRat y).2 : Int)).natAbs =
      (Float.F64.toRat x).1.natAbs * (Float.F64.toRat y).2 := by
    split <;> simp [Int.natAbs_mul]
  obtain ⟨safeLow, safeHigh⟩ := cbrt32_ratioPowerSafe safe lowBound highBound
  rw [cbrtR_f64DivEquation x y finiteX finiteY nonzeroY]
  apply cbrt32_roundBand _ _ _ _
  · simpa only [magnitude] using source
  · exact sign
  · exact lowDenominator
  · exact highDenominator
  · simpa only [magnitude] using safeLow
  · simpa only [magnitude] using safeHigh

theorem cbrt32_ratioExact (n d : Nat) (numerator : 0 < n) (denominator : 0 < d) :
    CbrtRatioBand n d n d n d := ⟨denominator, numerator, Nat.le_refl _, Nat.le_refl _⟩

theorem cbrt32_mulPower
    {x y : Float.F64} {sx sy : Bool} {xl xu yl yu : Nat}
    (left : CbrtDoubleBand x sx 1 (2 ^ xl) (2 ^ xu) 1)
    (right : CbrtDoubleBand y sy 1 (2 ^ yl) (2 ^ yu) 1)
    (lowBound : xl + yl ≤ 500) (highBound : xu + yu < 500) :
    CbrtDoubleBand (Float.F64.mul x y) (sx != sy)
      1 (2 ^ (xl + yl + 1)) (2 ^ (xu + yu + 1)) 1 := by
  have source := cbrtI_ratioMul (cbrt32_doubleRatio left) (cbrt32_doubleRatio right)
  simp only [Nat.one_mul, Nat.mul_one, ← Nat.pow_add] at source
  have output := cbrt32_mulBand left right source source lowBound highBound
    (Nat.pow_pos (by decide)) (by decide)
  simpa only [Nat.pow_succ, Nat.mul_comm] using output

theorem cbrt32_addSourcePower {a b c d : Nat}
    (left : CbrtRatioBand a b 1 (2 ^ 350) (2 ^ 230) 1)
    (right : CbrtRatioBand c d 1 (2 ^ 350) (2 ^ 230) 1) :
    CbrtRatioBand (a * d + c * b) (b * d) 1 (2 ^ 350) (2 ^ 231) 1 := by
  have raw := cbrtI_ratioAdd left right
  apply cbrtI_ratioWiden raw
  · exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  · decide
  · have h := Nat.mul_le_mul_right (2 ^ 350) (Nat.le_add_right (2 ^ 350) (2 ^ 350))
    simpa only [Nat.one_mul] using h
  · have power : 2 ^ 231 = 2 ^ 230 * 2 := Nat.pow_succ 2 230
    simp only [Nat.one_mul, Nat.mul_one, power, Nat.mul_two]
    exact Nat.le_refl _

theorem cbrt32_twoBand : CbrtDoubleBand (Float.F64.ofInt 2) false 1 1 4 1 := by
  have exactRatio : CbrtRatioBand (2 : Int).natAbs 1 2 1 2 1 :=
    ⟨by decide, by decide, by decide, by decide⟩
  have safe : CbrtRatioBand (2 : Int).natAbs 1 1 (2 ^ 0) (2 ^ 2) 1 :=
    ⟨by decide, by decide, by decide, by decide⟩
  obtain ⟨safeLow, safeHigh⟩ := cbrt32_ratioPowerSafe safe (by decide) (by decide)
  have rounded := cbrt32_roundBand 2 1 false false exactRatio (by decide)
    (by decide) (by decide) safeLow safeHigh
  change CbrtDoubleBand (Float.F64.roundRat 2 1 false) false 1 1 4 1
  apply cbrtI_bandWiden rounded <;> decide

theorem cbrt32_twoMulRelative
    {x : Float.F64} {sign : Bool} {low high : Nat}
    (band : CbrtDoubleBand x sign 1 (2 ^ low) (2 ^ high) 1)
    (lowBound : low ≤ 500) (highBound : high + 2 < 500) :
    CbrtRatioBand (Float.F64.toRat (Float.F64.mul (Float.F64.ofInt 2) x)).1.natAbs
      (Float.F64.toRat (Float.F64.mul (Float.F64.ofInt 2) x)).2
      (Float.F64.toRat x).1.natAbs (2 * (Float.F64.toRat x).2)
      (8 * (Float.F64.toRat x).1.natAbs) (Float.F64.toRat x).2 := by
  have oldRatio := cbrt32_doubleRatio band
  have exactRatio := cbrt32_ratioExact (Float.F64.toRat x).1.natAbs (Float.F64.toRat x).2
    oldRatio.numerator oldRatio.denominator
  have source := cbrtI_ratioMul (cbrt32_doubleRatio cbrt32_twoBand) exactRatio
  simp only [Nat.one_mul, Nat.mul_one] at source
  have safe := cbrtI_ratioMul (cbrt32_doubleRatio cbrt32_twoBand) oldRatio
  have safePower : CbrtRatioBand
      ((Float.F64.toRat (Float.F64.ofInt 2)).1.natAbs * (Float.F64.toRat x).1.natAbs)
      ((Float.F64.toRat (Float.F64.ofInt 2)).2 * (Float.F64.toRat x).2)
      1 (2 ^ low) (2 ^ (high + 2)) 1 := by
    have power : 4 * 2 ^ high = 2 ^ (high + 2) := by
      rw [Nat.pow_add]
      change 4 * 2 ^ high = 2 ^ high * 4
      exact Nat.mul_comm _ _
    simpa only [Nat.one_mul, Nat.mul_one, power] using safe
  have output := cbrt32_mulBand cbrt32_twoBand band source safePower
    lowBound highBound oldRatio.denominator oldRatio.denominator
  have result := cbrt32_doubleRatio output
  have upper : 2 * (4 * (Float.F64.toRat x).1.natAbs) =
      8 * (Float.F64.toRat x).1.natAbs := by omega
  simpa only [upper] using result

def cbrt32HalleyStep (x estimate : Float.F64) : Float.F64 :=
  let cube := Float.F64.mul (Float.F64.mul estimate estimate) estimate
  Float.F64.mul estimate (Float.F64.div
    (Float.F64.add (Float.F64.mul (Float.F64.ofInt 2) x) cube)
    (Float.F64.add x (Float.F64.mul (Float.F64.ofInt 2) cube)))

theorem cbrtF32_halleyBand {x estimate : Float.F64} {sign : Bool} {low high : Nat}
    (input : CbrtDoubleBand x sign 1 (2 ^ 150) (2 ^ 129) 1)
    (seed : CbrtDoubleBand estimate sign 1 (2 ^ low) (2 ^ high) 1)
    (lowBound : low ≤ 114) (highBound : high ≤ 74) :
    CbrtDoubleBand (cbrt32HalleyStep x estimate) sign
      1 (2 ^ (low + 8)) (2 ^ (high + 8)) 1 := by
  let square := Float.F64.mul estimate estimate
  let cube := Float.F64.mul square estimate
  let twiceX := Float.F64.mul (Float.F64.ofInt 2) x
  let twiceCube := Float.F64.mul (Float.F64.ofInt 2) cube
  let numerator := Float.F64.add twiceX cube
  let denominator := Float.F64.add x twiceCube
  let quotient := Float.F64.div numerator denominator
  have falseSign : (false != sign) = sign := by cases sign <;> rfl
  have rightFalseSign : (sign != false) = sign := by cases sign <;> rfl
  have squareBand : CbrtDoubleBand square false
      1 (2 ^ (low + low + 1)) (2 ^ (high + high + 1)) 1 := by
    simpa only [bne_self_eq_false] using cbrt32_mulPower seed seed (by omega) (by omega)
  have cubeBand := cbrt32_mulPower squareBand seed (by omega) (by omega)
  rw [falseSign] at cubeBand
  have twoPower : CbrtDoubleBand (Float.F64.ofInt 2) false 1 (2 ^ 0) (2 ^ 2) 1 :=
    cbrt32_twoBand
  have twiceXBand := cbrt32_mulPower twoPower input (by decide) (by decide)
  rw [falseSign] at twiceXBand
  have twiceCubeBand := cbrt32_mulPower twoPower cubeBand (by omega) (by omega)
  rw [falseSign] at twiceCubeBand
  have inputCommon := cbrt32_powerBandWiden (low' := 350) (high' := 230) input
    (by decide) (by decide)
  have cubeCommon := cbrt32_powerBandWiden (low' := 350) (high' := 230) cubeBand
    (by omega) (by omega)
  have twiceXCommon := cbrt32_powerBandWiden (low' := 350) (high' := 230) twiceXBand
    (by decide) (by decide)
  have twiceCubeCommon := cbrt32_powerBandWiden (low' := 350) (high' := 230) twiceCubeBand
    (by omega) (by omega)
  have inputRatio := cbrt32_doubleRatio input
  have cubeRatio := cbrt32_doubleRatio cubeBand
  let a := (Float.F64.toRat x).1.natAbs
  let b := (Float.F64.toRat x).2
  let c := (Float.F64.toRat cube).1.natAbs
  let d := (Float.F64.toRat cube).2
  let total := a * d + c * b
  let commonDenominator := b * d
  have positiveB : 0 < b := inputRatio.denominator
  have positiveD : 0 < d := cubeRatio.denominator
  have positiveTotal : 0 < total := by
    have positive := Nat.mul_pos inputRatio.numerator positiveD
    dsimp only [total, a, b, c, d] at positive ⊢
    omega
  have positiveCommon : 0 < commonDenominator := Nat.mul_pos positiveB positiveD
  have twiceXRelative := cbrt32_twoMulRelative input (by decide) (by decide)
  have twiceCubeRelative := cbrt32_twoMulRelative cubeBand (by omega) (by omega)
  have inputRelative := cbrt32_correlatedIdentity a b inputRatio.numerator positiveB
  have cubeRelative := cbrt32_correlatedIdentity c d cubeRatio.numerator positiveD
  have numeratorSource := cbrt32_correlatedSumRatio twiceXRelative cubeRelative positiveB positiveD
  have denominatorSource := cbrt32_correlatedSumRatio inputRelative twiceCubeRelative positiveB positiveD
  have numeratorSafe := cbrt32_addSourcePower (cbrt32_doubleRatio twiceXCommon)
    (cbrt32_doubleRatio cubeCommon)
  have denominatorSafe := cbrt32_addSourcePower (cbrt32_doubleRatio inputCommon)
    (cbrt32_doubleRatio twiceCubeCommon)
  have twoTwo : 2 * (2 * commonDenominator) = 4 * commonDenominator := by omega
  have twoEight : 2 * (8 * total) = 16 * total := by omega
  have numeratorBand : CbrtDoubleBand numerator sign total
      (4 * commonDenominator) (16 * total) commonDenominator := by
    have h := cbrt32_addBand twiceXBand cubeBand numeratorSource numeratorSafe
      (by decide) (by decide) (Nat.mul_pos (by decide) positiveCommon) positiveCommon
    change CbrtDoubleBand numerator sign total
      (2 * (2 * commonDenominator)) (2 * (8 * total)) commonDenominator at h
    simpa only [twoTwo, twoEight] using h
  have denominatorBand : CbrtDoubleBand denominator sign total
      (4 * commonDenominator) (16 * total) commonDenominator := by
    have h := cbrt32_addBand input twiceCubeBand denominatorSource denominatorSafe
      (by decide) (by decide) (Nat.mul_pos (by decide) positiveCommon) positiveCommon
    change CbrtDoubleBand denominator sign total
      (2 * (2 * commonDenominator)) (2 * (8 * total)) commonDenominator at h
    simpa only [twoTwo, twoEight] using h
  have quotientRatio := cbrt32_commonQuotientRatio (cbrt32_doubleRatio numeratorBand)
    (cbrt32_doubleRatio denominatorBand) positiveTotal positiveCommon
  have quotientPower : CbrtRatioBand
      ((Float.F64.toRat numerator).1.natAbs * (Float.F64.toRat denominator).2)
      ((Float.F64.toRat numerator).2 * (Float.F64.toRat denominator).1.natAbs)
      1 (2 ^ 6) (2 ^ 6) 1 := quotientRatio
  have quotientBand : CbrtDoubleBand quotient false 1 (2 ^ 7) (2 ^ 7) 1 := by
    have h := cbrt32_divBand numeratorBand denominatorBand quotientPower quotientPower
      (by decide) (by decide) (by decide) (by decide)
    simpa only [bne_self_eq_false] using h
  have result := cbrt32_mulPower seed quotientBand (by omega) (by omega)
  rw [rightFalseSign] at result
  simpa only [cbrt32HalleyStep, square, cube, twiceX, twiceCube, numerator, denominator,
    quotient, Nat.add_assoc] using result

theorem cbrtF32_improveBand {x seed : FV .f32} {sign : Bool}
    (input : CbrtDoubleBand (FP.toD x) sign 1 (2 ^ 150) (2 ^ 129) 1)
    (initial : CbrtMagnitudeBand seed sign 1 (2 ^ 51) (2 ^ 44) 1) :
    let result := JuliaLean.base.special.cbrt.improveCbrt32 x seed
    result.isfinite = true ∧ result.iszero = false ∧ result.signbit = sign ∧
      0 < result.expField := by
  have wideInput := input
  have wideSeed := cbrtI_wideBand initial
  have first := cbrtF32_halleyBand wideInput wideSeed (by decide) (by decide)
  have second := cbrtF32_halleyBand wideInput first (by decide) (by decide)
  let wide := cbrt32HalleyStep (FP.toD x) (cbrt32HalleyStep (FP.toD x) (FP.toD seed))
  change CbrtDoubleBand wide sign 1 (2 ^ 67) (2 ^ 60) 1 at second
  have ratio := cbrt32_doubleRatio second
  have normalWide : 0 < Float.F64.exponentField wide := by
    simpa only [cbrtR_ofF64Exponent] using second.normal
  have finiteWide : Float.F64.isfinite wide = true := by
    simpa only [cbrtR_ofF64Finite] using second.finite
  have signWide : Float.F64.signbit wide = sign := by
    simpa only [cbrtR_ofF64Signbit] using second.signbit
  have lower : (Float.F64.toRat wide).2 ≤ (Float.F64.toRat wide).1.natAbs * 2 ^ 67 := by
    simpa only [Nat.one_mul] using ratio.lower
  have upper : (Float.F64.toRat wide).1.natAbs < (Float.F64.toRat wide).2 * 2 ^ 61 := by
    have power : 2 ^ 60 < 2 ^ 61 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mpr (by decide)
    have expanded := Nat.mul_lt_mul_of_pos_right power ratio.denominator
    have closed : (Float.F64.toRat wide).1.natAbs ≤ 2 ^ 60 * (Float.F64.toRat wide).2 := by
      simpa only [Nat.mul_one] using ratio.upper
    exact Nat.lt_of_le_of_lt closed (by simpa only [Nat.mul_comm] using expanded)
  have narrowed := cbrtW_ofD32Window wide normalWide finiteWide (-67) 61
    (by decide) (by decide)
    (by simpa only [show (-67 : Int).toNat = 0 from rfl,
      show (-(-67 : Int)).toNat = 67 from rfl, Nat.pow_zero, Nat.mul_one] using lower)
    (by simpa only [show (61 : Int).toNat = 61 from rfl,
      show (-(61 : Int)).toNat = 0 from rfl, Nat.pow_zero, Nat.mul_one] using upper)
  have klass := narrowed.1
  rw [signWide] at klass
  change (FP.ofD wide : FV .f32).isfinite = true ∧
    (FP.ofD wide : FV .f32).iszero = false ∧
    (FP.ofD wide : FV .f32).signbit = sign ∧ 0 < (FP.ofD wide : FV .f32).expField
  exact klass

theorem cbrtF32_subnormalRatio (x : FV .f32)
    (finite : x.isfinite = true) (nonzero : x.iszero = false) (exponent : x.expField = 0) :
    CbrtRatioBand x.toRat.1.natAbs x.toRat.2 1 (2 ^ 149) 1 (2 ^ 126) := by
  have parts := cbrtW_subnormalParts x exponent finite nonzero
  have numerator : x.toRat.1.natAbs = x.frac := by
    have h := parts.2.1
    change x.toRat.1.natAbs = x.frac * 2 ^ (0 : Nat) at h
    simpa only [Nat.pow_zero, Nat.mul_one] using h
  have denominator : x.toRat.2 = 2 ^ 149 := parts.2.2.1
  have fraction : x.frac < 2 ^ 23 := Nat.mod_lt _ (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [denominator]
    exact Nat.pow_pos (by decide)
  · rw [numerator]
    exact parts.1
  · rw [numerator, denominator, Nat.one_mul]
    have h := Nat.mul_le_mul_right (2 ^ 149) (show 1 ≤ x.frac by have := parts.1; omega)
    simpa only [Nat.one_mul] using h
  · rw [numerator, denominator, Nat.one_mul]
    have h := Nat.mul_le_mul_right (2 ^ 126) (Nat.le_of_lt fraction)
    simpa only [← Nat.pow_add] using h

theorem cbrtF32_finiteRatio (x : FV .f32)
    (finite : x.isfinite = true) (nonzero : x.iszero = false) :
    CbrtRatioBand x.toRat.1.natAbs x.toRat.2 1 (2 ^ 149) (2 ^ 128) 1 := by
  by_cases exponent : x.expField = 0
  · have source := cbrtF32_subnormalRatio x finite nonzero exponent
    apply cbrtI_ratioWiden source (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    · exact Nat.le_refl _
    · simp only [Nat.one_mul, Nat.mul_one, ← Nat.pow_add]
      have positive := Nat.pow_pos (n := 128 + 126) (by decide : 0 < (2 : Nat))
      omega
  · have normal : 0 < x.expField := by omega
    have exponentBound := cbrtW_normalExponentBound x finite
    change x.expField < 255 at exponentBound
    have facts := cbrtI_normalFacts x normal finite
    have parts := cbrtW_normalParts x normal finite
    dsimp only at parts
    have fraction : x.frac < 2 ^ 23 := Nat.mod_lt _ (by decide)
    have floor : Fl.floorLog2Rat x.toRat.1.natAbs x.toRat.2 = (x.expField : Int) - 127 := by
      rw [parts.1, parts.2.1]
      change Fl.floorLog2Rat
        ((x.frac + 2 ^ 23) * 2 ^ ((x.expField : Int) - 127 - 23).toNat)
        (2 ^ (-((x.expField : Int) - 127 - 23)).toNat) = (x.expField : Int) - 127
      have h := cbrtW_dyadicFloor (x.frac + 2 ^ 23) 23
        ((x.expField : Int) - 127 - 23) (by omega) (by omega)
      rw [h]; omega
    have lower := cbrtR_scaled_numerator_ge x.toRat.1.natAbs x.toRat.2 0 (-149)
      facts.2.1 facts.1 (by rw [floor]; omega)
    have upper := cbrtR_scaled_numerator_lt x.toRat.1.natAbs x.toRat.2 127 0
      facts.1 (by rw [floor]; omega)
    refine ⟨facts.1, facts.2.1, ?_, ?_⟩
    · simpa only [show (-149 : Int).toNat = 0 from rfl,
        show (-(-149 : Int)).toNat = 149 from rfl, Nat.pow_zero,
        Nat.mul_one, Nat.one_mul] using lower
    · have h := Nat.le_of_lt upper
      simpa only [show (0 : Int).toNat = 0 from rfl,
        show (-(0 : Int)).toNat = 0 from rfl, show (127 : Nat) + 1 = 128 from rfl,
        Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.mul_comm] using h

theorem cbrtF32_wideRatio {ln ld un ud : Nat} (x : FV .f32)
    (finite : x.isfinite = true) (nonzero : x.iszero = false)
    (source : CbrtRatioBand x.toRat.1.natAbs x.toRat.2 ln ld un ud) :
    CbrtDoubleBand (FP.toD x) x.signbit (15 * ln) (16 * ld) (17 * un) (16 * ud) := by
  let output := (Fl.convert x : FV .f64)
  have global := cbrtF32_finiteRatio x finite nonzero
  have low : x.toRat.2 ≤ x.toRat.1.natAbs * 2 ^ 149 := by
    simpa only [Nat.one_mul] using global.lower
  have high : x.toRat.1.natAbs < x.toRat.2 * 2 ^ 129 := by
    have step := Nat.mul_lt_mul_of_pos_right
      ((Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mpr (by decide : 128 < 129))
      global.denominator
    have upper : x.toRat.1.natAbs ≤ 2 ^ 128 * x.toRat.2 := by
      simpa only [Nat.mul_one] using global.upper
    simpa only [Nat.mul_comm] using Nat.lt_of_le_of_lt upper step
  have rounded := cbrtW_convertFiniteWindow (target := double) x (by decide) (by decide)
    finite nonzero (-149) 129 (by decide) (by decide)
    (by simpa only [show (-149 : Int).toNat = 0 from rfl,
      show (-(-149 : Int)).toNat = 149 from rfl, Nat.pow_zero, Nat.mul_one] using low)
    (by simpa only [show (129 : Int).toNat = 129 from rfl,
      show (-(129 : Int)).toNat = 0 from rfl, Nat.pow_zero, Nat.mul_one] using high)
  have facts := cbrtI_normalFacts output rounded.1.2.2.2 rounded.1.1
  have ratio := cbrtI_ratioRounded source facts.2.1 facts.1 rounded.2.1 rounded.2.2
  have band : CbrtMagnitudeBand output x.signbit (15 * ln) (16 * ld) (17 * un) (16 * ud) :=
    ⟨rounded.1.1, rounded.1.2.1, rounded.1.2.2.2, rounded.1.2.2.1,
      facts.1, facts.2.1, ratio.lower, ratio.upper⟩
  change CbrtMagnitudeBand (Fl.ofF64 (Fl.toF64 output)) x.signbit
    (15 * ln) (16 * ld) (17 * un) (16 * ud)
  have hof : (Fl.ofF64 (Fl.toF64 output) : FV .f64) = output := cbrtW_ofToF64 output
  exact hof.symm ▸ band

theorem cbrtF32_wideFinite (x : FV .f32)
    (finite : x.isfinite = true) (nonzero : x.iszero = false) :
    CbrtDoubleBand (FP.toD x) x.signbit 1 (2 ^ 150) (2 ^ 129) 1 := by
  have precise := cbrtF32_wideRatio x finite nonzero (cbrtF32_finiteRatio x finite nonzero)
  apply cbrtI_bandWiden precise
  · exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  · decide
  · have power : 2 ^ 150 = 2 ^ 149 * 2 := Nat.pow_succ 2 149
    simp only [Nat.mul_one, Nat.one_mul, power]
    omega
  · have power : 2 ^ 129 = 2 ^ 128 * 2 := Nat.pow_succ 2 128
    simp only [Nat.mul_one, power]
    omega

theorem cbrtF32_maxintfloatBand :
    CbrtMagnitudeBand (Bits.maxintfloat .f32) false (2 ^ 24) 1 (2 ^ 24) 1 := by
  rw [tailCbrtMaxintfloat32]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem cbrtF32_scaleSubnormalSign (x : FV .f32)
    (finite : x.isfinite = true) (nonzero : x.iszero = false) (exponent : x.expField = 0) :
    (FP.mul x (Bits.maxintfloat .f32)).signbit = x.signbit := by
  have input := cbrtF32_wideRatio x finite nonzero
    (cbrtF32_subnormalRatio x finite nonzero exponent)
  have constant := cbrtI_wideBand cbrtF32_maxintfloatBand
  have source := cbrtI_ratioMul (cbrt32_doubleRatio input) (cbrt32_doubleRatio constant)
  simp only [Nat.mul_one] at source
  have power150 : 2 ^ 24 * 2 ^ 126 = 2 ^ 149 * 2 := by
    rw [← Nat.pow_add, show 24 + 126 = 149 + 1 from rfl, Nat.pow_succ]
  have power25 : 2 ^ 24 * 2 = 2 ^ 25 := (Nat.pow_succ 2 24).symm
  have safe : CbrtRatioBand
      ((Float.F64.toRat (FP.toD x)).1.natAbs *
        (Float.F64.toRat (FP.toD (Bits.maxintfloat .f32))).1.natAbs)
      ((Float.F64.toRat (FP.toD x)).2 *
        (Float.F64.toRat (FP.toD (Bits.maxintfloat .f32))).2)
      1 (2 ^ 126) (2 ^ 0) 1 := by
    apply cbrtI_ratioWiden source
      (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
      (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
    · simp only [Nat.one_mul, Nat.mul_assoc, power150]
      omega
    · have comparison := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by decide : 25 ≤ 126)
      rw [← power25] at comparison
      have scaled := Nat.mul_le_mul_left 16 comparison
      simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_one, Nat.mul_assoc] at scaled ⊢
      omega
  have product := cbrt64_mulBand input constant source safe (by decide) (by decide)
  have outputSign : (x.signbit != false) = x.signbit := by cases x.signbit <;> rfl
  rw [outputSign] at product
  let wide := Float.F64.mul (FP.toD x) (FP.toD (Bits.maxintfloat .f32))
  have productBand : CbrtDoubleBand wide x.signbit
      (225 * 2 ^ 24) (256 * 2 ^ 149) (289 * 2 ^ 24) (256 * 2 ^ 126) := by
    simpa only [← Nat.mul_assoc] using product.1
  have narrowedBand : CbrtDoubleBand wide x.signbit 1 (2 ^ 126) 1 (2 ^ 100) := by
    apply cbrtI_bandWiden productBand
      (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
      (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
    · simp only [Nat.one_mul, Nat.mul_assoc, power150]
      omega
    · have power124 : 2 ^ 24 * 2 ^ 100 = 2 ^ 124 := by rw [← Nat.pow_add]
      have power126 : 2 ^ 126 = 2 ^ 124 * 4 := by
        change 2 ^ 126 = 2 ^ 124 * 2 ^ 2
        rw [← Nat.pow_add]
      simp only [Nat.one_mul, Nat.mul_assoc, power124, power126]
      omega
  have rational := cbrt32_doubleRatio narrowedBand
  have normal : 0 < Float.F64.exponentField wide := by
    simpa only [cbrtR_ofF64Exponent] using narrowedBand.normal
  have finiteWide : Float.F64.isfinite wide = true := by
    simpa only [cbrtR_ofF64Finite] using narrowedBand.finite
  have signWide : Float.F64.signbit wide = x.signbit := by
    simpa only [cbrtR_ofF64Signbit] using narrowedBand.signbit
  have low : (Float.F64.toRat wide).2 ≤ (Float.F64.toRat wide).1.natAbs * 2 ^ 126 := by
    simpa only [Nat.one_mul] using rational.lower
  have high : (Float.F64.toRat wide).1.natAbs * 2 ^ 99 < (Float.F64.toRat wide).2 := by
    have strict := Nat.mul_lt_mul_of_pos_left
      ((Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mpr (by decide : 99 < 100))
      rational.numerator
    have closed : (Float.F64.toRat wide).1.natAbs * 2 ^ 100 ≤ (Float.F64.toRat wide).2 := by
      simpa only [Nat.one_mul] using rational.upper
    exact Nat.lt_of_lt_of_le strict closed
  have converted := cbrtW_ofD32Window wide normal finiteWide (-126) (-99)
    (by decide) (by decide)
    (by simpa only [show (-126 : Int).toNat = 0 from rfl,
      show (-(-126 : Int)).toNat = 126 from rfl, Nat.pow_zero, Nat.mul_one] using low)
    (by simpa only [show (-99 : Int).toNat = 0 from rfl,
      show (-(-99 : Int)).toNat = 99 from rfl, Nat.pow_zero, Nat.mul_one] using high)
  change (FP.ofD wide : FV .f32).signbit = x.signbit
  exact converted.1.2.2.1.trans signWide

theorem cbrtF32_approxFinite (x : FV .f32)
    (finite : x.isfinite = true) (nonzero : x.iszero = false) :
    ∃ t : FV .f32,
      JuliaLean.base.special.cbrt.approxCbrt (.f32 x) = .f32 t ∧
      CbrtMagnitudeBand t x.signbit 1 (2 ^ 51) (2 ^ 44) 1 := by
  let u := Bits.poshighword32 x
  have minimumBits : Bits.highword32 (FP.floatminT .f32) = 2 ^ 23 := by rfl
  by_cases normalBranch : u ≥ 2 ^ 23
  · let v := (u / 3 + 0x2a5119f2) % 2 ^ 32
    let t := FP.copysign (Bits.fromhighword32 v) x
    have band : CbrtMagnitudeBand t x.signbit 1 (2 ^ 51) (2 ^ 44) 1 :=
      cbrtF32_recipeBand x 0x2a5119f2 (by decide) (by decide)
    refine ⟨t, ?_, band⟩
    change JuliaLean.base.special.cbrt.Float32or64.f32
      (if u ≥ Bits.highword32 (FP.floatminT .f32) then _ else _) = .f32 t
    rw [minimumBits, if_pos normalBranch]
    change JuliaLean.base.special.cbrt.Float32or64.f32
      (FP.copysign (Bits.fromhighword32
        ((u / 3 + (FP.unsafeTrunc .u32 (FP.floor
          (FP.mul (FP.sub (FP.div (FP.ofInt .f64 254) (FP.ofInt .f64 3))
              (FP.lit .f64 0x3fa0ed8c97e0d750))
            (FP.of64 (MathFuncs.exp2Int (JInt.wrap .i64 23)))))).val.toNat) % 2 ^ 32)) x) =
        .f32 t
    rw [tailCbrtFloorAdj32]
  · have unsignedExponent : u / 2 ^ 23 = x.expField := by
      change (x.toBits % 2 ^ 31) / 2 ^ 23 = x.toBits / 2 ^ 23 % 2 ^ 8
      have bound : x.toBits < 2 ^ 32 := x.bits.isLt
      omega
    have exponent : x.expField = 0 := by omega
    let scaled := FP.mul x (Bits.maxintfloat .f32)
    let su := Bits.poshighword32 scaled
    let v := (su / 3 + 0x265119f2) % 2 ^ 32
    let t := FP.copysign (Bits.fromhighword32 v) scaled
    have scaleSign : scaled.signbit = x.signbit :=
      cbrtF32_scaleSubnormalSign x finite nonzero exponent
    have band : CbrtMagnitudeBand t x.signbit 1 (2 ^ 51) (2 ^ 44) 1 := by
      have h := cbrtF32_recipeBand scaled 0x265119f2 (by decide) (by decide)
      rw [scaleSign] at h
      exact h
    refine ⟨t, ?_, band⟩
    change JuliaLean.base.special.cbrt.Float32or64.f32
      (if u ≥ Bits.highword32 (FP.floatminT .f32) then _ else _) = .f32 t
    rw [minimumBits, if_neg normalBranch]
    change JuliaLean.base.special.cbrt.Float32or64.f32
      (FP.copysign (Bits.fromhighword32
        ((su / 3 + (FP.unsafeTrunc .u32 (FP.floor
          (FP.mul
            (FP.sub (FP.sub (FP.div (FP.ofInt .f64 254) (FP.ofInt .f64 3))
              (FP.lit .f64 0x3fa0ed8c97e0d750))
              (FP.div
                (FP.ofInt .f64 (Bits.exponentFiniteNonzero (Bits.maxintfloat .f32)))
                (FP.ofInt .f64 3)))
            (FP.of64 (MathFuncs.exp2Int (JInt.wrap .i64 23)))))).val.toNat) % 2 ^ 32)) scaled) =
        .f32 t
    rw [tailCbrtMaxintfloatExponent32, tailCbrtFloorAdj32Subnormal]

theorem cbrt32_finiteFull (x : FV .f32)
    (finite : x.isfinite = true) (nonzero : x.iszero = false) :
    ∃ y : FV .f32,
      JuliaLean.base.special.cbrt.cbrt (.f32 x) = .f32 y ∧
      y.isfinite = true ∧ y.iszero = false ∧ y.signbit = x.signbit := by
  have input := cbrtF32_wideFinite x finite nonzero
  obtain ⟨seed, approximate, seedBand⟩ := cbrtF32_approxFinite x finite nonzero
  have improved := cbrtF32_improveBand input seedBand
  refine ⟨JuliaLean.base.special.cbrt.improveCbrt32 x seed, ?_, improved.1,
    improved.2.1, improved.2.2.1⟩
  have seedValue :
      (match JuliaLean.base.special.cbrt.approxCbrt (.f32 x) with
        | .f32 value => value
        | .f64 _ => x) = seed := by
    rw [approximate]
  simp only [JuliaLean.base.special.cbrt.cbrt, FP.isfinite, FP.iszero, finite, nonzero,
    Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false]
  exact congrArg (fun value : FV .f32 =>
    JuliaLean.base.special.cbrt.Float32or64.f32
      (JuliaLean.base.special.cbrt.improveCbrt32 x value)) seedValue

end JuliaLean.Proofs.base.special.cbrtArchiveSectionA
