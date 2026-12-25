import JuliaLean.Proofs.base.special.exp.Expm1Bounds

namespace JuliaLean.Proofs.base.special.exp.Expm1Arithmetic

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov
open JuliaLean.Proofs.RemainingGaps
open RationalRounding RationalScale Binary64Rounding

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096

private theorem quotient_zero (a d : Nat) (h : 2*a < d) : Fl.roundQuotient a d = 0 := by
  have ha : a < d := by omega
  simp [Fl.roundQuotient, Nat.div_eq_of_lt ha, Nat.mod_eq_of_lt ha,
    Nat.not_lt_of_ge (Nat.le_of_lt h), Nat.ne_of_lt h]

/-- The two binary64 implementations agree even in the extra binade where
only one of them reaches the significand rounding code. -/
theorem raw_round_eq (n : Int) (d : Nat) (s : Bool) (hd : 0 < d) :
    Fl.ofF64 (Float.F64.roundRat n d s) = (Fl.roundRat n d s : FV .f64) := by
  have hd0 := Nat.ne_of_gt hd
  by_cases hn : n = 0
  · simp only [Float.F64.roundRat, Fl.roundRat, beq_iff_eq, hd0, hn, ite_false,
      ite_true, ofF64_zero]
    rfl
  by_cases he : -1075 ≤ Fl.floorLog2Rat n.natAbs d
  · exact FloatOperations.ofF64_roundRat_above_underflow n d s hd hn he
  let e := Fl.floorLog2Rat n.natAbs d
  change ¬ -1075 ≤ e at he
  have hraw : Float.F64.roundRat n d s = Float.F64.zero (decide (n < 0)) := by
    have hE : Float.F64.floorLog2Rat n.natAbs d = e := rfl
    simp only [Float.F64.roundRat, beq_iff_eq, hd0, hn, ite_false, hE,
      show ¬ 1024 ≤ e by omega, show e < -1075 by omega, ite_true]
  rw [hraw, ofF64_zero]
  have hF : ¬ e ≥ (FTy.f64.fmt.emax : Int) - FTy.f64.fmt.bias := by
    change ¬ e ≥ 1024
    omega
  by_cases hE : e < -1076
  · simp only [Fl.roundRat, beq_iff_eq, hd0, hn, ite_false,
      show ¬ Fl.floorLog2Rat n.natAbs d ≥ (FTy.f64.fmt.emax : Int) - FTy.f64.fmt.bias from hF,
      show Fl.floorLog2Rat n.natAbs d < -((FTy.f64.fmt.bias : Int) + FTy.f64.fmt.sb) - 1 from hE,
      ite_true]
    rfl
  · have heq : e = -1076 := by omega
    have hb : Fl.floorLog2Rat n.natAbs d ≤ (-1076 : Int) + (0 : Nat) := by
      change e ≤ -1076
      omega
    have h1 := scaled_numerator_lt n.natAbs d 0 (-1076) hd hb
    simp only [show (-1076 : Int).toNat = 0 by decide,
      show (-(-1076 : Int)).toNat = 1076 by decide, Nat.pow_zero, Nat.mul_one,
      Nat.zero_add, Nat.pow_one] at h1
    change n.natAbs * 2^(1074+2) < d*2 at h1
    have h2 : 2 * (n.natAbs * 2^1074) < d := by
      have cancel (a b : Nat) (h : a*2^2 < b*2) : 2*a < b := by omega
      apply cancel
      rwa [Nat.pow_add, ← Nat.mul_assoc] at h1
    let u := n.natAbs * 2^1074
    have hq : Fl.roundQuotient u d = 0 := quotient_zero u d h2
    have hround : (Fl.roundRat n d s : FV .f64) =
        Fl.packRounded (decide (n < 0)) (Fl.roundQuotient u d) (-1074) := by
      unfold Fl.roundRat
      change (if d == 0 then _ else if n == 0 then _ else if e ≥ 1024 then _
        else if e < -1076 then _ else _) = _
      have hval : Fl.floorLog2Rat n.natAbs d = -1076 := heq
      have hk : max ((-1076 : Int) - FTy.f64.fmt.sb) (1 - (FTy.f64.fmt.bias : Int) -
        FTy.f64.fmt.sb) = -1074 := by decide
      simp only [beq_iff_eq, hd0, hn, ite_false, heq, hval, hk,
        show ¬(-1076 : Int) ≥ 1024 by decide, show ¬(-1074 : Int) ≥ 0 by decide,
        show ¬(-1076 : Int) < -1076 by decide]
      rfl
    rw [hround, hq]
    rfl

theorem round_num_side (T : FTy) (n : Int) (d : Nat) (s : Bool) (hd : 0 < d)
    (hf : (Fl.roundRat n d s : FV T).isfinite = true) :
    (n ≤ 0 → (Fl.roundRat n d s : FV T).toRat.1 ≤ 0) ∧
    (0 ≤ n → 0 ≤ (Fl.roundRat n d s : FV T).toRat.1) := by
  let r : FV T := Fl.roundRat n d s
  have hr := RationalRounding.roundRat_sign T n d s hd
  have hs := finite_numerator_sign r hf
  by_cases hn : n = 0
  · have h : r = Fl.zero s := by
      simp only [r, Fl.roundRat, beq_iff_eq, hn, Nat.ne_of_gt hd, ite_false, ite_true]
    change (n ≤ 0 → r.toRat.1 ≤ 0) ∧ (0 ≤ n → 0 ≤ r.toRat.1)
    rw [h, DecodedPacking.zero_numerator (f := T.fmt) s]
    exact ⟨fun _ => Int.le_refl _, fun _ => Int.le_refl _⟩
  exact ⟨fun h => hs.2 (by simpa only [hn, ite_false, decide_eq_true (show n < 0 by omega)] using hr),
    fun h => hs.1 (by simpa only [hn, ite_false, decide_eq_false (show ¬ n < 0 by omega)] using hr)⟩

private theorem toD64 (x : FV .f64) : FP.toD x = Fl.toF64 x := by
  change Fl.toF64 (Fl.ofBits x.toBits : FV .f64) = _
  rw [NaNEncoding.ofBits_toBits]

private theorem ofD64 (x : Float.F64) : (FP.ofD x : FV .f64) = Fl.ofF64 x := by
  change (Fl.ofBits (Fl.ofF64 x).toBits : FV .f64) = _
  exact NaNEncoding.ofBits_toBits _

theorem mul64_eq_roundRat (x y : FV .f64) (hx : x.isfinite = true)
    (hy : y.isfinite = true) :
    FP.mul x y = Fl.roundRat (x.toRat.1*y.toRat.1) (x.toRat.2*y.toRat.2)
      (x.signbit != y.signbit) := by
  have ha := (toF64_isfinite x).trans hx
  have hb := (toF64_isfinite y).trans hy
  unfold FP.mul
  rw [ofD64, toD64, toD64]
  simp only [Float.F64.mul, Binary64Zeros.finite_not_nan _ ha, Binary64Zeros.finite_not_nan _ hb,
    Binary64Zeros.finite_not_inf _ ha, Binary64Zeros.finite_not_inf _ hb,
    Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
    toF64_signbit, ← UnitValue.ofF64_toRat, ofF64_toF64]
  exact raw_round_eq _ _ _ (Nat.mul_pos (finite_denominator_positive x hx)
    (finite_denominator_positive y hy))

theorem div64_eq_roundRat_positive (x y : FV .f64) (hx : x.isfinite = true)
    (hy : y.isfinite = true) (hyn : 0 < y.toRat.1) :
    FP.div x y = Fl.roundRat (x.toRat.1*(y.toRat.2 : Int))
      (x.toRat.2*y.toRat.1.natAbs) (x.signbit != y.signbit) := by
  have ha := (toF64_isfinite x).trans hx
  have hb := (toF64_isfinite y).trans hy
  have hz : y.iszero = false := by
    cases h : y.iszero
    · rfl
    · have hz := DivisionZero.iszero_encoding y h
      have hv : y.toRat.1 = 0 :=
        (congrArg (fun v : FV .f64 => v.toRat.1) hz).trans
          (DivisionZero.zero_rat_numerator .f64 y.signbit)
      omega
  have hzb : (Fl.toF64 y).iszero = false :=
    (UnitValue.ofF64_iszero (Fl.toF64 y)).symm.trans
      ((congrArg Fl.iszero (ofF64_toF64 y)).trans hz)
  unfold FP.div
  rw [ofD64, toD64, toD64]
  simp only [Float.F64.div, Binary64Zeros.finite_not_nan _ ha, Binary64Zeros.finite_not_nan _ hb,
    Binary64Zeros.finite_not_inf _ ha, Binary64Zeros.finite_not_inf _ hb, hzb,
    Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
    toF64_signbit, ← UnitValue.ofF64_toRat, ofF64_toF64]
  have hpos : ¬ (Fl.toRat (f := double) y).1 < 0 := Int.not_lt.mpr (Int.le_of_lt hyn)
  rw [if_neg hpos]
  have hp : 0 < y.toRat.1.natAbs := by omega
  exact raw_round_eq (x.toRat.1*(y.toRat.2 : Int)) (x.toRat.2*y.toRat.1.natAbs)
    (x.signbit != y.signbit) (Nat.mul_pos (finite_denominator_positive x hx) hp)

theorem fma64_eq_roundRat (x y z : FV .f64) (hx : x.isfinite = true)
    (hy : y.isfinite = true) (hz : z.isfinite = true) :
    FP.fma x y z = Fl.roundRat
      (x.toRat.1*y.toRat.1*(z.toRat.2 : Int) + z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int))
      (x.toRat.2*y.toRat.2*z.toRat.2) ((x.signbit != y.signbit) && z.signbit) := by
  have ha := (toF64_isfinite x).trans hx
  have hb := (toF64_isfinite y).trans hy
  have hc := (toF64_isfinite z).trans hz
  change (FP.ofD (Float.F64.fma (FP.toD x) (FP.toD y) (FP.toD z)) : FV .f64) = _
  rw [ofD64, toD64, toD64, toD64]
  simp only [Float.F64.fma, Binary64Zeros.finite_not_nan _ ha, Binary64Zeros.finite_not_nan _ hb,
    Binary64Zeros.finite_not_nan _ hc, Binary64Zeros.finite_not_inf _ ha,
    Binary64Zeros.finite_not_inf _ hb, Binary64Zeros.finite_not_inf _ hc,
    Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
    toF64_signbit, ← UnitValue.ofF64_toRat, ofF64_toF64]
  exact raw_round_eq _ _ _ (Nat.mul_pos (Nat.mul_pos (finite_denominator_positive x hx)
    (finite_denominator_positive y hy)) (finite_denominator_positive z hz))

theorem add64_eq_roundRat (x y : FV .f64) (hx : x.isfinite = true)
    (hy : y.isfinite = true) :
    FP.add x y = Fl.roundRat (x.toRat.1*(y.toRat.2 : Int) + y.toRat.1*(x.toRat.2 : Int))
      (x.toRat.2*y.toRat.2) (x.signbit && y.signbit) := by
  have ha := (toF64_isfinite x).trans hx
  have hb := (toF64_isfinite y).trans hy
  unfold FP.add
  rw [ofD64, toD64, toD64]
  simp only [Float.F64.add, Binary64Zeros.finite_not_nan _ ha, Binary64Zeros.finite_not_nan _ hb,
    Binary64Zeros.finite_not_inf _ ha, Binary64Zeros.finite_not_inf _ hb,
    Bool.false_eq_true, ite_false, toF64_signbit, ← UnitValue.ofF64_toRat, ofF64_toF64]
  exact raw_round_eq _ _ _ (Nat.mul_pos (finite_denominator_positive x hx)
    (finite_denominator_positive y hy))

theorem sub64_eq_add_neg (x y : FV .f64) (hx : x.isfinite = true)
    (hy : y.isfinite = true) : FP.sub x y = FP.add x (FP.neg y) := by
  have ha := (toF64_isfinite x).trans hx
  have hb := (toF64_isfinite y).trans hy
  have hb' : (Fl.toF64 y).toBits = y.toBits := by
    change y.toBits % 2^64 = y.toBits
    exact Nat.mod_eq_of_lt y.bits.isLt
  have hn : (Fl.toF64 y).neg = Fl.toF64 (FP.neg y) := by
    have hp (n : Nat) : Fl.toF64 (Fl.ofBits n : FV .f64) = Float.F64.ofBits n := by
      apply BitVec.eq_of_toNat_eq
      change (n % 2^64) % 2^64 = n % 2^64
      exact Nat.mod_mod _ _
    unfold FP.neg Float.F64.neg Fl.neg
    rw [toF64_signbit, hb']
    split <;> simpa only [hp, show FTy.f64.fmt.eb + FTy.f64.fmt.sb = 63 by decide]
  unfold FP.sub FP.add
  rw [toD64, toD64, toD64]
  simp only [Float.F64.sub, Binary64Zeros.finite_not_nan _ ha,
    Binary64Zeros.finite_not_nan _ hb, Bool.false_eq_true, ite_false, hn]

theorem add32_widen (x y : FV .f32) :
    FP.add x y = FP.conv (FP.add (T := .f64) (FP.conv x) (FP.conv y)) := by
  change FP.ofD (Float.F64.add (FP.toD x) (FP.toD y)) = _
  unfold FP.add
  rw [ofD64, toD64, toD64]
  rfl

theorem sub32_widen (x y : FV .f32) :
    FP.sub x y = FP.conv (FP.sub (T := .f64) (FP.conv x) (FP.conv y)) := by
  change FP.ofD (Float.F64.sub (FP.toD x) (FP.toD y)) = _
  unfold FP.sub
  rw [ofD64, toD64, toD64]
  rfl

theorem div32_widen (x y : FV .f32) :
    FP.div x y = FP.conv (FP.div (T := .f64) (FP.conv x) (FP.conv y)) := by
  change FP.ofD (Float.F64.div (FP.toD x) (FP.toD y)) = _
  unfold FP.div
  rw [ofD64, toD64, toD64]
  rfl

private theorem floatMul_finite {f : Fmt} (x y : Fl f) (hx : x.isfinite = true)
    (hy : y.isfinite = true) :
    JuliaLean.C.floatMul x y = Fl.roundRat (x.toRat.1*y.toRat.1) (x.toRat.2*y.toRat.2)
      (x.signbit != y.signbit) := by
  simp only [JuliaLean.C.floatMul, DivisionZero.finite_not_nan x hx, DivisionZero.finite_not_nan y hy,
    DivisionZero.finite_not_inf x hx, DivisionZero.finite_not_inf y hy, Bool.false_and,
    Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false]

open JuliaLean.base.float in
theorem source_mul32 (x y : JuliaLean.Promotion.FV .f32) (hx : x.isfinite = true)
    (hy : y.isfinite = true) : mul_float (T := .f32) x y = FP.mul x y := by
  rw [RoundBound.mul32_eq_roundRat x y hx hy]
  change JuliaLean.C.finishFloat (JuliaLean.C.floatMul (f := single) x y) = _
  apply Eq.trans (DivisionZero.finish_ieee .f32 _)
  exact floatMul_finite x y hx hy

open JuliaLean.base.float in
theorem source_mul64 (x y : JuliaLean.Promotion.FV .f64) (hx : x.isfinite = true)
    (hy : y.isfinite = true) : mul_float (T := .f64) x y = FP.mul x y := by
  rw [mul64_eq_roundRat x y hx hy]
  change JuliaLean.C.finishFloat (JuliaLean.C.floatMul (f := double) x y) = _
  apply Eq.trans (DivisionZero.finish_ieee .f64 _)
  exact floatMul_finite x y hx hy

open JuliaLean.base.float in
theorem source_neg32 (x : JuliaLean.Promotion.FV .f32) :
    neg_float (T := .f32) x = FP.neg x := by
  have hh : (JuliaLean.base.float.FTy.f32.fmt == half) = false := by decide
  simp only [neg_float, JuliaLean.C.jlNegFloat, JuliaLean.C.unaryFloat,
    DivisionZero.finish_ieee, hh, Bool.false_and, Bool.false_eq_true, ite_false]
  rfl

private theorem floatSub_finite {f : Fmt} (x y : Fl f) (hx : x.isfinite = true)
    (hy : y.isfinite = true) (hf : y.neg.isfinite = true) :
    JuliaLean.C.floatSub x y =
      Fl.roundRat (x.toRat.1*(y.neg.toRat.2 : Int) + y.neg.toRat.1*(x.toRat.2 : Int))
        (x.toRat.2*y.neg.toRat.2) (x.signbit && y.neg.signbit) := by
  simp only [JuliaLean.C.floatSub, JuliaLean.C.floatAdd, DivisionZero.finite_not_nan x hx,
    DivisionZero.finite_not_nan y hy, DivisionZero.finite_not_nan y.neg hf,
    DivisionZero.finite_not_inf x hx, DivisionZero.finite_not_inf y.neg hf,
    Bool.false_eq_true, ite_false]

open JuliaLean.base.float in
theorem source_sub64 (x y : JuliaLean.Promotion.FV .f64) (hx : x.isfinite = true)
    (hy : y.isfinite = true) : sub_float (T := .f64) x y = FP.sub x y := by
  have hf := (DivisionZero.neg_finite .f64 y).trans hy
  rw [sub64_eq_add_neg x y hx hy, add64_eq_roundRat x (FP.neg y) hx hf]
  change JuliaLean.C.finishFloat (JuliaLean.C.floatSub (f := double) x y) = _
  apply Eq.trans (DivisionZero.finish_ieee .f64 _)
  exact floatSub_finite x y hx hy hf

private theorem floatAdd_finite {f : Fmt} (x y : Fl f) (hx : x.isfinite = true)
    (hy : y.isfinite = true) :
    JuliaLean.C.floatAdd x y =
      Fl.roundRat (x.toRat.1*(y.toRat.2 : Int) + y.toRat.1*(x.toRat.2 : Int))
        (x.toRat.2*y.toRat.2) (x.signbit && y.signbit) := by
  simp only [JuliaLean.C.floatAdd, DivisionZero.finite_not_nan x hx, DivisionZero.finite_not_nan y hy,
    DivisionZero.finite_not_inf x hx, DivisionZero.finite_not_inf y hy, Bool.false_eq_true, ite_false]

theorem source_add64 (x y : FV .f64) (hx : x.isfinite = true) (hy : y.isfinite = true) :
    JuliaLean.base.float.add_IEEEFloat (T := .f64) x y = FP.add x y := by
  rw [add64_eq_roundRat x y hx hy]
  change JuliaLean.C.finishFloat (JuliaLean.C.floatAdd (f := double) x y) = _
  apply Eq.trans (DivisionZero.finish_ieee .f64 _)
  exact floatAdd_finite x y hx hy

private theorem floatFma_finite {f : Fmt} (x y z : Fl f) (hx : x.isfinite = true)
    (hy : y.isfinite = true) (hz : z.isfinite = true) :
    JuliaLean.C.floatFma x y z = Fl.roundRat
      (x.toRat.1*y.toRat.1*(z.toRat.2 : Int) + z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int))
      (x.toRat.2*y.toRat.2*z.toRat.2) ((x.signbit != y.signbit) && z.signbit) := by
  simp only [JuliaLean.C.floatFma, DivisionZero.finite_not_nan x hx, DivisionZero.finite_not_nan y hy,
    DivisionZero.finite_not_nan z hz, DivisionZero.finite_not_inf x hx,
    DivisionZero.finite_not_inf y hy, DivisionZero.finite_not_inf z hz,
    Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false]

theorem source_fma64 (x y z : FV .f64) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) : JuliaLean.C.jlFmaFloat (f := double) x y z = FP.fma x y z := by
  rw [fma64_eq_roundRat x y z hx hy hz]
  change JuliaLean.C.finishFloat (JuliaLean.C.floatFma (f := double) x y z) = _
  apply Eq.trans (DivisionZero.finish_ieee .f64 _)
  exact floatFma_finite x y z hx hy hz

theorem source_neg64 (x : FV .f64) : JuliaLean.base.float.neg_IEEEFloat (T := .f64) x = FP.neg x := by
  have hh : (JuliaLean.base.float.FTy.f64.fmt == half) = false := by decide
  have hb : (JuliaLean.base.float.FTy.f64.fmt == JuliaLean.C.bfloat) = false := by decide
  simp only [JuliaLean.base.float.neg_IEEEFloat, JuliaLean.base.float.neg_float,
    JuliaLean.C.jlNegFloat, JuliaLean.C.unaryFloat, JuliaLean.C.finishFloat,
    hh, hb, Bool.false_and, Bool.false_eq_true, ite_false]
  rfl

end JuliaLean.Proofs.base.special.exp.Expm1Arithmetic
