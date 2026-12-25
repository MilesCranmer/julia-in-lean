import JuliaLean.base.special.exp
import JuliaLean.Registry.Types
import JuliaLean.Reasonable
import JuliaLean.Proofs.base.special.exp.RoundBound
import JuliaLean.Proofs.base.special.exp.Float32Reduction
import JuliaLean.Proofs.base.special.exp.Float64Nonnegative
import JuliaLean.Proofs.base.special.exp.Expm1Small32
import JuliaLean.Proofs.base.special.exp.Expm1Small64
import JuliaLean.Proofs.base.special.exp.Expm1Range16
import JuliaLean.Proofs.base.special.exp.Expm1Range32
import JuliaLean.Proofs.base.special.exp.Expm1Range64

namespace JuliaLean.Proofs.base.special.exp
open JuliaLean JuliaLean.Promotion JuliaLean.MathCov JuliaLean.MathCov.FP
open JuliaLean.MathFuncs (ExpBase)
open JuliaLean.base.special.exp JuliaLean.Registry

def PositiveFinite {T : FTy} (x : FV T) : Prop :=
  x.isfinite = true ∧ x.signbit = false ∧ x.iszero = false

def NegativeFinite {T : FTy} (x : FV T) : Prop :=
  x.isfinite = true ∧ x.signbit = true ∧ x.iszero = false

def ReductionThresholds : Prop :=
  magicRoundConst64.toRat.1 = 6755399441055744 * (magicRoundConst64.toRat.2 : Int) ∧
  magicRoundConst32.toRat.1 = 10485760 * (magicRoundConst32.toRat.2 : Int) ∧
  ∀ b : ExpBase,
    PositiveFinite (maxExp64 b) ∧ PositiveFinite (maxExp32 b) ∧
    NegativeFinite (minExp64 b) ∧ NegativeFinite (minExp32 b) ∧
    PositiveFinite (subnormExp64 b) ∧ PositiveFinite (subnormExp32 b) ∧
    FP.lt (subnormExp64 b) (maxExp64 b) = true ∧
    FP.lt (subnormExp32 b) (maxExp32 b) = true

def LogarithmicReductionConstants : Prop :=
  ∀ b : ExpBase,
    PositiveFinite (logBo256Inv b) ∧ NegativeFinite (logBo256U b) ∧
    PositiveFinite (logBInv32 b) ∧ NegativeFinite (logBU32 b) ∧
    NegativeFinite (logB16 b) ∧
    (match b with
      | .two => (logBo256L b).iszero = true ∧ (logBL32 b).iszero = true
      | .e | .ten => NegativeFinite (logBo256L b) ∧ NegativeFinite (logBL32 b))

def ReducedKernel64Sign : Prop :=
  ∀ (b : ExpBase) (x : F64),
    x.isfinite = true → FP.le (FP.abs x) (Fl.ofBits 0x3f70000000000000) = true →
    (expm1bKernel b x).isfinite = true ∧ (expm1bKernel b x).signbit = x.signbit

def ReducedKernel32Range : Prop :=
  ∀ (b : ExpBase) (x : F32),
    x.isfinite = true → FP.le (FP.abs x) (Fl.ofBits 0x3b800000) = true →
    (expbKernel32 b x).isfinite = true ∧
    FP.lt (FP.zero .f32) (expbKernel32 b x) = true

def TableValueRanges : Prop :=
  ∀ ind : JInt .i32,
    let (hi, lo) := tableUnpack ind
    hi.isfinite = true ∧ lo.isfinite = true ∧
    FP.le (FP.ofInt .f64 1) hi = true ∧ FP.lt hi (FP.ofInt .f64 2) = true ∧
    FP.lt (FP.zero .f64) lo = true ∧
    FP.lt lo (Fl.ofBits 0x3cc0000000000000) = true

def Exponential64Nonnegative : Prop :=
  ∀ (b : ExpBase) (x : F64), x.isnan = false →
    (expImpl64 x b).isnan = false ∧ (expImpl64 x b).signbit = false

def Exponential32Nonnegative : Prop :=
  ∀ (b : ExpBase) (x : F32), x.isnan = false →
    (expImpl32 x b).isnan = false ∧ (expImpl32 x b).signbit = false

def Exponential16Nonnegative : Prop :=
  ∀ (b : ExpBase) (x : FV .f16), x.isnan = false →
    (expImpl16 x b).isnan = false ∧ (expImpl16 x b).signbit = false

def ExtendedExponentialExceptionalValues : Prop :=
  ∀ (b : ExpBase) (x lo : F64),
    (x.isnan = true → expImpl64Lo x lo b = x) ∧
    (FP.le (maxExp64 b) x = true → expImpl64Lo x lo b = FP.inf .f64) ∧
    (FP.le x (minExp64 b) = true → expImpl64Lo x lo b = FP.zero .f64)

def FastExponentialNonnegative : Prop :=
  (∀ (b : ExpBase) (x : F64), x.isnan = false →
    (expImplFast64 x b).isnan = false ∧ (expImplFast64 x b).signbit = false) ∧
  (∀ (b : ExpBase) (x : F32), x.isnan = false →
    (expImplFast32 x b).isnan = false ∧ (expImplFast32 x b).signbit = false)

def PublicExponentialNonnegative : Prop :=
  ∀ (T : FTy) (x : FV T), x.isnan = false →
    (exp2 x).isnan = false ∧ (exp2 x).signbit = false ∧
    (exp x).isnan = false ∧ (exp x).signbit = false ∧
    (exp10 x).isnan = false ∧ (exp10 x).signbit = false

def IntegerPowerOfTwo : Prop :=
  ∀ (t : IntTy) (x : JInt t),
    (1023 < x.val → exp2Int x = FP.inf .f64) ∧
    (x.val < -1074 → exp2Int x = FP.zero .f64) ∧
    (-1074 ≤ x.val → x.val ≤ 1023 →
      let result := (exp2Int x).toRat
      if 0 ≤ x.val then result.1 = (2 ^ x.val.toNat : Int) * (result.2 : Int)
      else result.1 * (2 ^ (-x.val).toNat : Int) = (result.2 : Int))

theorem reductionThresholds_proven : ReductionThresholds := by
  refine ⟨by decide, by decide, ?_⟩
  intro b
  cases b <;> unfold PositiveFinite NegativeFinite <;> decide

theorem logarithmicReductionConstants_proven : LogarithmicReductionConstants := by
  intro b
  cases b <;> dsimp only <;> unfold PositiveFinite NegativeFinite <;> decide



open JuliaLean JuliaLean.Promotion JuliaLean.MathCov JuliaLean.MathCov.FP
open JuliaLean.base.special.exp

def Expm1ReductionConstants : Prop :=
  PositiveFinite expm1Limits.max64 ∧ NegativeFinite expm1Limits.min64 ∧
  PositiveFinite expm1Limits.max32 ∧ NegativeFinite expm1Limits.min32 ∧
  PositiveFinite expm1Limits.max16 ∧ NegativeFinite expm1Limits.min16 ∧
  PositiveFinite ln2Values.inv64 ∧ NegativeFinite ln2Values.neg64 ∧
  PositiveFinite ln2Values.inv32 ∧ NegativeFinite ln2Values.neg32

theorem expm1ReductionConstants_proven : Expm1ReductionConstants := by
  unfold Expm1ReductionConstants PositiveFinite NegativeFinite
  decide

def Expm1Small64Sign : Prop :=
  ∀ (haveFma : FTy → Bool) (x : F64),
    FP.le (Fl.ofBits 0xbfd269621134db92) x = true →
    FP.le x (Fl.ofBits 0x3fcc8ff7c79a9a22) = true →
    (expm1Small64With haveFma x).isfinite = true ∧
    (expm1Small64With haveFma x).signbit = x.signbit

def Expm1Small32Sign : Prop :=
  ∀ (haveFma : FTy → Bool) (x : F32),
    FP.le (Fl.ofBits 0xbe934b11) x = true → FP.le x (Fl.ofBits 0x3e647fbe) = true →
    (expm1Small32With haveFma x).isfinite = true ∧
    (expm1Small32With haveFma x).signbit = x.signbit

def Expm164Range : Prop :=
  ∀ (haveFma : FTy → Bool) (x : F64), x.isnan = false →
    (expm164With haveFma x).isnan = false ∧
    FP.le (FP.ofInt .f64 (-1)) (expm164With haveFma x) = true

def Expm132Range : Prop :=
  ∀ (haveFma : FTy → Bool) (x : F32), x.isnan = false →
    (expm1_32With haveFma x).isnan = false ∧
    FP.le (FP.ofInt .f32 (-1)) (expm1_32With haveFma x) = true

def Expm116Range : Prop :=
  ∀ x : FV .f16, x.isnan = false →
    (expm1_16 x).isnan = false ∧ FP.le (FP.ofInt .f16 (-1)) (expm1_16 x) = true

def PublicFastExponentialNonnegative : Prop :=
  (∀ x : F32, x.isnan = false →
    (exp2Fast32 x).isnan = false ∧ (exp2Fast32 x).signbit = false ∧
    (expFast32 x).isnan = false ∧ (expFast32 x).signbit = false ∧
    (exp10Fast32 x).isnan = false ∧ (exp10Fast32 x).signbit = false) ∧
  (∀ x : F64, x.isnan = false →
    (exp2Fast64 x).isnan = false ∧ (exp2Fast64 x).signbit = false ∧
    (expFast64 x).isnan = false ∧ (expFast64 x).signbit = false ∧
    (exp10Fast64 x).isnan = false ∧ (exp10Fast64 x).signbit = false)

private def expTableWordCheck (j : Nat) : Bool :=
  let hi : F64 := FP.lit .f64
    (Nat.lor 0x3ff0000000000000 (Nat.land j (2 ^ 52 - 1)))
  let lo : F64 := FP.lit .f64 (Nat.lor 0x3c00000000000000 (j / 256))
  hi.isfinite && lo.isfinite &&
    FP.le (FP.ofInt .f64 1) hi && FP.lt hi (FP.ofInt .f64 2) &&
    FP.lt (FP.zero .f64) lo && FP.lt lo (Fl.ofBits 0x3cc0000000000000)

private def expTableChunk (off : Nat) : Bool :=
  (List.range 16).all fun i => expTableWordCheck (JuliaLean.MathFuncs.jTable.getD (i + off) 0)

private theorem expTableChunk_spec {off n : Nat} (h : expTableChunk off = true)
    (lo : off ≤ n) (hi : n < off + 16) :
    expTableWordCheck (JuliaLean.MathFuncs.jTable.getD n 0) = true := by
  unfold expTableChunk at h
  rw [List.all_eq_true] at h
  have hn := h (n - off) (List.mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel lo] at hn

private theorem expTableChunk0 : expTableChunk 0 = true := by decide +kernel
private theorem expTableChunk1 : expTableChunk 16 = true := by decide +kernel
private theorem expTableChunk2 : expTableChunk 32 = true := by decide +kernel
private theorem expTableChunk3 : expTableChunk 48 = true := by decide +kernel
private theorem expTableChunk4 : expTableChunk 64 = true := by decide +kernel
private theorem expTableChunk5 : expTableChunk 80 = true := by decide +kernel
private theorem expTableChunk6 : expTableChunk 96 = true := by decide +kernel
private theorem expTableChunk7 : expTableChunk 112 = true := by decide +kernel
private theorem expTableChunk8 : expTableChunk 128 = true := by decide +kernel
private theorem expTableChunk9 : expTableChunk 144 = true := by decide +kernel
private theorem expTableChunk10 : expTableChunk 160 = true := by decide +kernel
private theorem expTableChunk11 : expTableChunk 176 = true := by decide +kernel
private theorem expTableChunk12 : expTableChunk 192 = true := by decide +kernel
private theorem expTableChunk13 : expTableChunk 208 = true := by decide +kernel
private theorem expTableChunk14 : expTableChunk 224 = true := by decide +kernel
private theorem expTableChunk15 : expTableChunk 240 = true := by decide +kernel

private theorem expTableWordValid (n : Nat) (hn : n < 256) :
    expTableWordCheck (JuliaLean.MathFuncs.jTable.getD n 0) = true := by
  by_cases h0 : n < 16
  · exact expTableChunk_spec expTableChunk0 (by omega) (by omega)
  by_cases h1 : n < 32
  · exact expTableChunk_spec expTableChunk1 (by omega) (by omega)
  by_cases h2 : n < 48
  · exact expTableChunk_spec expTableChunk2 (by omega) (by omega)
  by_cases h3 : n < 64
  · exact expTableChunk_spec expTableChunk3 (by omega) (by omega)
  by_cases h4 : n < 80
  · exact expTableChunk_spec expTableChunk4 (by omega) (by omega)
  by_cases h5 : n < 96
  · exact expTableChunk_spec expTableChunk5 (by omega) (by omega)
  by_cases h6 : n < 112
  · exact expTableChunk_spec expTableChunk6 (by omega) (by omega)
  by_cases h7 : n < 128
  · exact expTableChunk_spec expTableChunk7 (by omega) (by omega)
  by_cases h8 : n < 144
  · exact expTableChunk_spec expTableChunk8 (by omega) (by omega)
  by_cases h9 : n < 160
  · exact expTableChunk_spec expTableChunk9 (by omega) (by omega)
  by_cases h10 : n < 176
  · exact expTableChunk_spec expTableChunk10 (by omega) (by omega)
  by_cases h11 : n < 192
  · exact expTableChunk_spec expTableChunk11 (by omega) (by omega)
  by_cases h12 : n < 208
  · exact expTableChunk_spec expTableChunk12 (by omega) (by omega)
  by_cases h13 : n < 224
  · exact expTableChunk_spec expTableChunk13 (by omega) (by omega)
  by_cases h14 : n < 240
  · exact expTableChunk_spec expTableChunk14 (by omega) (by omega)
  exact expTableChunk_spec expTableChunk15 (by omega) (by omega)

theorem tableValueRanges_proven : TableValueRanges := by
  intro ind
  have h := expTableWordValid (ind.val % 256).toNat (by omega)
  simp only [expTableWordCheck, Bool.and_eq_true, and_assoc] at h
  exact h

private theorem expAbs64_bits (x : F64) :
    (FP.abs x).toBits = x.toBits % 0x8000000000000000 := by
  change (x.toBits % 0x8000000000000000) % 0x10000000000000000 = _
  exact Nat.mod_eq_of_lt (by have := Nat.mod_lt x.toBits (by decide : 0 < 0x8000000000000000); omega)

private theorem expLe_positive_right (x y : F64) (xs : x.signbit = false)
    (ys : y.signbit = false) (yz : y.iszero = false) (yn : y.isnan = false)
    (h : FP.le x y = true) : x.toBits ≤ y.toBits := by
  change Fl.le x y = true at h
  cases hx : x.isnan <;> simp [Fl.le, Fl.lt, Fl.eq, xs, ys, yz, yn, hx] at h
  omega

private theorem exp64_insideBand (b : ExpBase) (x : F64)
    (h : FP.le (FP.abs x) (subnormExp64 b) = true) :
    x.isnan = false ∧ FP.le (maxExp64 b) x = false ∧ FP.le x (minExp64 b) = false := by
  obtain ⟨hs, hn, hz⟩ : (subnormExp64 b).signbit = false ∧
      (subnormExp64 b).isnan = false ∧ (subnormExp64 b).iszero = false := by
    cases b <;> decide
  have ha : (FP.abs x).signbit = false := by
    change decide (0x8000000000000000 ≤ (FP.abs x).toBits) = false
    rw [expAbs64_bits]
    exact decide_eq_false (Nat.not_le_of_gt (Nat.mod_lt _ (by decide)))
  have hm := expLe_positive_right _ _ ha hs hz hn h
  rw [expAbs64_bits] at hm
  obtain ⟨mxs, mxn, mxz, mns, mnn, mnz, mx, mn, hi⟩ :
      (maxExp64 b).signbit = false ∧ (maxExp64 b).isnan = false ∧
      (maxExp64 b).iszero = false ∧
      (minExp64 b).signbit = true ∧ (minExp64 b).isnan = false ∧
      (minExp64 b).iszero = false ∧
      (subnormExp64 b).toBits < (maxExp64 b).toBits ∧
      (subnormExp64 b).toBits + 0x8000000000000000 < (minExp64 b).toBits ∧
      (subnormExp64 b).toBits < 0x7ff0000000000000 := by
    cases b <;> decide
  have hb : x.toBits < 0x10000000000000000 := x.bits.isLt
  have hxn : x.isnan = false := by
    change (x.toBits / 0x10000000000000 % 2048 == 2047 &&
      x.toBits % 0x10000000000000 != 0) = false
    have he : x.toBits / 0x10000000000000 % 2048 ≠ 2047 := by omega
    simp [he]
  refine ⟨hxn, ?_, ?_⟩
  · cases hx : x.signbit
    · have hp : x.toBits < 0x8000000000000000 := by
        exact Nat.lt_of_not_ge (of_decide_eq_false hx)
      have hlt : x.toBits < (maxExp64 b).toBits := by omega
      simp [FP.le, Fl.le, Fl.lt, Fl.eq, mxs, mxn, mxz, hx, hxn,
        Nat.not_lt_of_ge (Nat.le_of_lt hlt), (Nat.ne_of_lt hlt).symm]
    · have hp : 0x8000000000000000 ≤ x.toBits := of_decide_eq_true hx
      have hlt : (maxExp64 b).toBits < x.toBits := by
        have hmax : (maxExp64 b).toBits < 0x8000000000000000 := by cases b <;> decide
        omega
      simp [FP.le, Fl.le, Fl.lt, Fl.eq, mxs, mxn, mxz, hx, hxn, Nat.ne_of_lt hlt]
  · cases hx : x.signbit
    · have hp : x.toBits < 0x8000000000000000 := Nat.lt_of_not_ge (of_decide_eq_false hx)
      have hlt : x.toBits < (minExp64 b).toBits := by omega
      simp [FP.le, Fl.le, Fl.lt, Fl.eq, mns, mnn, mnz, hx, hxn, Nat.ne_of_lt hlt]
    · have hp : 0x8000000000000000 ≤ x.toBits := of_decide_eq_true hx
      have hlt : x.toBits < (minExp64 b).toBits := by omega
      simp [FP.le, Fl.le, Fl.lt, Fl.eq, mns, mnn, mnz, hx, hxn,
        Nat.not_lt_of_ge (Nat.le_of_lt hlt), Nat.ne_of_lt hlt]

theorem extendedExponentialExceptionalValues_proven : ExtendedExponentialExceptionalValues := by
  intro b x lo
  refine ⟨?_, ?_, ?_⟩
  · intro hn
    have h : FP.le (FP.abs x) (subnormExp64 b) = false := by
      cases hb : FP.le (FP.abs x) (subnormExp64 b)
      · rfl
      · have := (exp64_insideBand b x hb).1
        simp [hn] at this
    simp [expImpl64Lo, FP.isnan, h, hn]
  · intro hmax
    have h : FP.le (FP.abs x) (subnormExp64 b) = false := by
      cases hb : FP.le (FP.abs x) (subnormExp64 b)
      · rfl
      · have := (exp64_insideBand b x hb).2.1
        simp [hmax] at this
    cases hn : x.isnan
    · simp [expImpl64Lo, FP.isnan, h, hn, hmax]
    · simp [FP.le, Fl.le, Fl.lt, Fl.eq, hn] at hmax
  · intro hmin
    have h : FP.le (FP.abs x) (subnormExp64 b) = false := by
      cases hb : FP.le (FP.abs x) (subnormExp64 b)
      · rfl
      · have := (exp64_insideBand b x hb).2.2
        simp [hmin] at this
    cases hn : x.isnan
    · have hmax : FP.le (maxExp64 b) x = false := by
        obtain ⟨mns, mnn, mnz, mxs, mxn, mxz, hmnbits, hmxbits⟩ :
            (minExp64 b).signbit = true ∧ (minExp64 b).isnan = false ∧
            (minExp64 b).iszero = false ∧ (maxExp64 b).signbit = false ∧
            (maxExp64 b).isnan = false ∧ (maxExp64 b).iszero = false ∧
            0x8000000000000000 ≤ (minExp64 b).toBits ∧
            (maxExp64 b).toBits < 0x8000000000000000 := by
          cases b <;> decide
        cases hx : x.signbit
        · have hp : x.toBits < 0x8000000000000000 := Nat.lt_of_not_ge (of_decide_eq_false hx)
          have hne : x.toBits ≠ (minExp64 b).toBits := by omega
          simp [FP.le, Fl.le, Fl.lt, Fl.eq, hx, hn, mns, mnn, mnz, hne] at hmin
        · have hp : 0x8000000000000000 ≤ x.toBits := of_decide_eq_true hx
          have hne : (maxExp64 b).toBits ≠ x.toBits := by omega
          simp [FP.le, Fl.le, Fl.lt, Fl.eq, hx, hn, mxs, mxn, mxz, hne]
      simp [expImpl64Lo, FP.isnan, h, hn, hmax, hmin]
    · simp [FP.le, Fl.le, Fl.lt, Fl.eq, hn] at hmin

private theorem exp2_wrap_small (t : IntTy) (z : Int) (lo : 0 ≤ z) (hi : z ≤ 51) :
    (JInt.wrap t z).val = z := by
  apply wrapInt_of_inRange
  cases t <;> simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] <;> omega

private theorem exp2_subnormal_rat (p : Nat) (hp : p < 2^52) :
    (Fl.ofBits (f := double) p).toRat = ((p : Int), 2^1074) := by
  let a : F64 := Fl.ofBits p
  have hb : a.toBits = p := Nat.mod_eq_of_lt (by change p < 2^64; omega)
  have he : a.expField = 0 := by
    change a.toBits / 2^52 % 2048 = 0
    rw [hb, Nat.div_eq_of_lt hp]
  have hs : a.signbit = false := by
    change decide (2^63 ≤ a.toBits) = false
    rw [hb]
    exact decide_eq_false (by omega)
  have hf : a.frac = p := by
    change a.toBits % 2^52 = p
    rw [hb, Nat.mod_eq_of_lt hp]
  have hfin : a.isfinite = true := by
    change (a.expField != 2047) = true
    simp [he]
  change a.toRat = _
  simp only [Fl.toRat, hfin, Bool.not_true, Bool.false_eq_true, if_false, he, beq_self_eq_true,
    if_true, Nat.add_zero, hs, hf]
  rfl

private theorem exp2_word_bits (w : Nat) (hw : w < 0x10000000000000000) :
    (Fl.ofBits (f := double) w).toBits = w :=
  Nat.mod_eq_of_lt hw

private theorem exp2_normal_bits (n : Nat) (hi : n < 2047) :
    (Fl.ofBits (f := double) (n * 0x10000000000000)).toBits = n * 0x10000000000000 := by
  rw [Nat.mul_comm n]
  apply exp2_word_bits
  calc
    0x10000000000000 * n < 0x10000000000000 * 2047 :=
      Nat.mul_lt_mul_of_pos_left hi (by decide)
    _ < 0x10000000000000000 := by decide +kernel

private theorem exp2_normal_exp (n : Nat) (hi : n < 2047) :
    (Fl.ofBits (f := double) (n * 0x10000000000000)).expField = n := by
  change (Fl.ofBits (f := double) _).toBits / 0x10000000000000 % 2048 = n
  rw [exp2_normal_bits n hi]
  exact (congrArg (· % 2048) (Nat.mul_div_cancel n (by decide))).trans
    (Nat.mod_eq_of_lt (Nat.lt_trans hi (Nat.lt_succ_self 2047)))

private theorem exp2_normal_sign (n : Nat) (hi : n < 2047) :
    (Fl.ofBits (f := double) (n * 0x10000000000000)).signbit = false := by
  change decide (0x8000000000000000 ≤ (Fl.ofBits (f := double) _).toBits) = false
  rw [exp2_normal_bits n hi]
  exact decide_eq_false (by omega)

private theorem exp2_normal_frac (n : Nat) (hi : n < 2047) :
    (Fl.ofBits (f := double) (n * 0x10000000000000)).frac = 0 := by
  change (Fl.ofBits (f := double) _).toBits % 0x10000000000000 = 0
  rw [exp2_normal_bits n hi, Nat.mul_mod_left]

private theorem exp2_normal_finite (n : Nat) (hi : n < 2047) :
    (Fl.ofBits (f := double) (n * 0x10000000000000)).isfinite = true := by
  change ((Fl.ofBits (f := double) _).expField != 2047) = true
  rw [exp2_normal_exp n hi]
  simp [Nat.ne_of_lt hi]

private theorem exp2_normal_rat (z : Int) (lo : -1022 ≤ z) (hi : z ≤ 1023) :
    (Fl.ofBits (f := double) ((1023 + z).toNat * 2^52)).toRat =
      if 0 ≤ z - 52 then ((2 : Int)^52 * 2^(z - 52).toNat, 1)
      else ((2 : Int)^52, 2^(52 - z).toNat) := by
  let n := (1023 + z).toNat
  let a : F64 := Fl.ofBits (n * 2^52)
  have hn : 0 < n ∧ n < 2047 := by dsimp [n]; omega
  have hnz : (n : Int) = 1023 + z := by dsimp [n]; omega
  have he : a.expField = n := exp2_normal_exp n hn.2
  have hs : a.signbit = false := exp2_normal_sign n hn.2
  have hf : a.frac = 0 := exp2_normal_frac n hn.2
  have hfin : a.isfinite = true := exp2_normal_finite n hn.2
  change a.toRat = _
  have ep : (n : Int) - 1023 - 52 = z - 52 := by omega
  have en : -(z - 52) = 52 - z := by omega
  simp only [Fl.toRat, hfin, Bool.not_true, Bool.false_eq_true, if_false, he,
    show (n == 0) = false by simp [show n ≠ 0 by omega], Nat.zero_add, hs, hf]
  change (if 0 ≤ (n : Int) - 1023 - 52 then ((2 : Int)^52 * ((2 ^ ((n : Int) - 1023 - 52).toNat : Nat) : Int), 1)
      else ((2 : Int)^52, 2^(-((n : Int) - 1023 - 52)).toNat)) = _
  rw [ep, en, Int.natCast_pow] <;> rfl

private theorem exp2_cast_pow (n : Nat) : ((2^n : Nat) : Int) = (2 : Int)^n := by
  rw [Int.natCast_pow] <;> rfl

theorem integerPowerOfTwo_proven : IntegerPowerOfTwo := by
  intro t x
  refine ⟨fun h => by simp [exp2Int, h], fun h => by
    simp [exp2Int, h, show ¬ 1023 < x.val by omega], ?_⟩
  intro lo hi
  have hhi : ¬ 1023 < x.val := Int.not_lt.mpr hi
  have hlo : ¬ x.val < -1074 := Int.not_lt.mpr lo
  by_cases hsub : x.val ≤ -1023
  · have hs := exp2_wrap_small (IntTy.promote t .i64) (x.val + 1074) (by omega) (by omega)
    have hu := exp2_wrap_small .u64 (x.val + 1074) (by omega) (by omega)
    have hp : 2 ^ (x.val + 1074).toNat < (2^52 : Nat) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    have hneg : ¬ 0 ≤ x.val := by omega
    have hadd : (x.val + 1074).toNat + (-x.val).toNat = 1074 := by omega
    simp only [exp2Int, hhi, hlo, hsub, if_false, if_true, hs, hu, hneg]
    have hdec : (Fl.ofBits (f := FTy.f64.fmt) (2 ^ (x.val + 1074).toNat)).toRat =
        (((2 ^ (x.val + 1074).toNat : Nat) : Int), 2^1074) :=
      exp2_subnormal_rat _ hp
    rw [hdec]
    change ((2 ^ (x.val + 1074).toNat : Nat) : Int) * 2 ^ (-x.val).toNat =
      ((2 ^ 1074 : Nat) : Int)
    rw [exp2_cast_pow, ← Int.pow_add, hadd, exp2_cast_pow]
  · have h64 : (JInt.wrap .i64 x.val).val = x.val := by
      apply wrapInt_of_inRange .i64
      change -(2^63 : Int) ≤ x.val ∧ x.val ≤ 2^63 - 1
      omega
    have he : (JInt.wrap .i64 (1023 + x.val)).val = 1023 + x.val := by
      apply wrapInt_of_inRange .i64
      change -(2^63 : Int) ≤ 1023 + x.val ∧ 1023 + x.val ≤ 2^63 - 1
      omega
    have hm : (JInt.wrap .i64 ((1023 + x.val) * 2^52)).val = (1023 + x.val) * 2^52 := by
      apply wrapInt_of_inRange .i64
      change -(2^63 : Int) ≤ (1023 + x.val) * 2^52 ∧ (1023 + x.val) * 2^52 ≤ 2^63 - 1
      omega
    have hu : (JInt.wrap .u64 ((1023 + x.val) * 2^52)).val = (1023 + x.val) * 2^52 := by
      apply wrapInt_of_inRange .u64
      change 0 ≤ (1023 + x.val) * 2^52 ∧ (1023 + x.val) * 2^52 ≤ 2^64 - 1
      omega
    have hbits : (((1023 + x.val) * 2^52 : Int)).toNat = (1023 + x.val).toNat * 2^52 := by
      rw [Int.toNat_mul (by omega) (by decide)]
      rfl
    simp only [exp2Int, hhi, hlo, hsub, if_false, h64, he, hm, hu, hbits]
    have hdec : (Fl.ofBits (f := FTy.f64.fmt) ((1023 + x.val).toNat * 2^52)).toRat = _ :=
      exp2_normal_rat x.val (by omega) hi
    rw [hdec]
    by_cases hlarge : 0 ≤ x.val - 52
    · have hpos : 0 ≤ x.val := by omega
      have hadd : 52 + (x.val - 52).toNat = x.val.toNat := by omega
      rw [if_pos hlarge, if_pos hpos]
      change (2 : Int)^52 * 2^(x.val - 52).toNat = 2^x.val.toNat * 1
      rw [Int.mul_one, ← Int.pow_add, hadd]
    · by_cases hpos : 0 ≤ x.val
      · have hadd : x.val.toNat + (52 - x.val).toNat = 52 := by omega
        rw [if_neg hlarge, if_pos hpos]
        change (2 : Int)^52 = 2^x.val.toNat * ((2^(52 - x.val).toNat : Nat) : Int)
        rw [exp2_cast_pow, ← Int.pow_add, hadd]
      · have hadd : 52 + (-x.val).toNat = (52 - x.val).toNat := by omega
        rw [if_neg hlarge, if_neg hpos]
        change (2 : Int)^52 * 2^(-x.val).toNat = ((2^(52 - x.val).toNat : Nat) : Int)
        rw [exp2_cast_pow, ← Int.pow_add, hadd]

open JuliaLean.Registry
open JuliaLean.Reasonable

def ReducedKernel64SignReasonable : Prop :=
  ∀ (b : ExpBase) (x : F64), ReasonableFl x →
    x.isfinite = true → FP.le (FP.abs x) (Fl.ofBits 0x3f70000000000000) = true →
    (expm1bKernel b x).isfinite = true ∧ (expm1bKernel b x).signbit = x.signbit

theorem ReducedKernel64SignReasonable_weaken : ReducedKernel64Sign → ReducedKernel64SignReasonable :=
  fun h b x _ => h b x

def ReducedKernel32RangeReasonable : Prop :=
  ∀ (b : ExpBase) (x : F32), ReasonableFl x →
    x.isfinite = true → FP.le (FP.abs x) (Fl.ofBits 0x3b800000) = true →
    (expbKernel32 b x).isfinite = true ∧
    FP.lt (FP.zero .f32) (expbKernel32 b x) = true

theorem ReducedKernel32RangeReasonable_weaken : ReducedKernel32Range → ReducedKernel32RangeReasonable :=
  fun h b x _ => h b x

def Exponential64NonnegativeReasonable : Prop :=
  ∀ (b : ExpBase) (x : F64), ReasonableFl x → x.isnan = false →
    (expImpl64 x b).isnan = false ∧ (expImpl64 x b).signbit = false

theorem Exponential64NonnegativeReasonable_weaken : Exponential64Nonnegative → Exponential64NonnegativeReasonable :=
  fun h b x _ => h b x

def Exponential32NonnegativeReasonable : Prop :=
  ∀ (b : ExpBase) (x : F32), ReasonableFl x → x.isnan = false →
    (expImpl32 x b).isnan = false ∧ (expImpl32 x b).signbit = false

theorem Exponential32NonnegativeReasonable_weaken : Exponential32Nonnegative → Exponential32NonnegativeReasonable :=
  fun h b x _ => h b x

def Exponential16NonnegativeReasonable : Prop :=
  ∀ (b : ExpBase) (x : FV .f16), ReasonableFl x → x.isnan = false →
    (expImpl16 x b).isnan = false ∧ (expImpl16 x b).signbit = false

theorem Exponential16NonnegativeReasonable_weaken : Exponential16Nonnegative → Exponential16NonnegativeReasonable :=
  fun h b x _ => h b x

def FastExponentialNonnegativeReasonable : Prop :=
  (∀ (b : ExpBase) (x : F64), ReasonableFl x → x.isnan = false →
    (expImplFast64 x b).isnan = false ∧ (expImplFast64 x b).signbit = false) ∧
  (∀ (b : ExpBase) (x : F32), ReasonableFl x → x.isnan = false →
    (expImplFast32 x b).isnan = false ∧ (expImplFast32 x b).signbit = false)

theorem FastExponentialNonnegativeReasonable_weaken : FastExponentialNonnegative → FastExponentialNonnegativeReasonable :=
  fun h => ⟨fun b x _ => h.1 b x, fun b x _ => h.2 b x⟩

def PublicExponentialNonnegativeReasonable : Prop :=
  ∀ (T : FTy) (x : FV T), ReasonableFl x → x.isnan = false →
    (exp2 x).isnan = false ∧ (exp2 x).signbit = false ∧
    (exp x).isnan = false ∧ (exp x).signbit = false ∧
    (exp10 x).isnan = false ∧ (exp10 x).signbit = false

theorem PublicExponentialNonnegativeReasonable_weaken : PublicExponentialNonnegative → PublicExponentialNonnegativeReasonable :=
  fun h T x _ => h T x

def Expm1Small64SignReasonable : Prop :=
  ∀ (haveFma : FTy → Bool) (x : F64), ReasonableFl x →
    FP.le (Fl.ofBits 0xbfd269621134db92) x = true →
    FP.le x (Fl.ofBits 0x3fcc8ff7c79a9a22) = true →
    (expm1Small64With haveFma x).isfinite = true ∧
    (expm1Small64With haveFma x).signbit = x.signbit

theorem Expm1Small64SignReasonable_weaken : Expm1Small64Sign → Expm1Small64SignReasonable :=
  fun h haveFma x _ => h haveFma x

def Expm1Small32SignReasonable : Prop :=
  ∀ (haveFma : FTy → Bool) (x : F32), ReasonableFl x →
    FP.le (Fl.ofBits 0xbe934b11) x = true → FP.le x (Fl.ofBits 0x3e647fbe) = true →
    (expm1Small32With haveFma x).isfinite = true ∧
    (expm1Small32With haveFma x).signbit = x.signbit

theorem Expm1Small32SignReasonable_weaken : Expm1Small32Sign → Expm1Small32SignReasonable :=
  fun h haveFma x _ => h haveFma x

def Expm164RangeReasonable : Prop :=
  ∀ (haveFma : FTy → Bool) (x : F64), ReasonableFl x → x.isnan = false →
    (expm164With haveFma x).isnan = false ∧
    FP.le (FP.ofInt .f64 (-1)) (expm164With haveFma x) = true

theorem Expm164RangeReasonable_weaken : Expm164Range → Expm164RangeReasonable :=
  fun h haveFma x _ => h haveFma x

def Expm132RangeReasonable : Prop :=
  ∀ (haveFma : FTy → Bool) (x : F32), ReasonableFl x → x.isnan = false →
    (expm1_32With haveFma x).isnan = false ∧
    FP.le (FP.ofInt .f32 (-1)) (expm1_32With haveFma x) = true

theorem Expm132RangeReasonable_weaken : Expm132Range → Expm132RangeReasonable :=
  fun h haveFma x _ => h haveFma x

def Expm116RangeReasonable : Prop :=
  ∀ x : FV .f16, ReasonableFl x → x.isnan = false →
    (expm1_16 x).isnan = false ∧ FP.le (FP.ofInt .f16 (-1)) (expm1_16 x) = true

theorem Expm116RangeReasonable_weaken : Expm116Range → Expm116RangeReasonable :=
  fun h x _ => h x

def PublicFastExponentialNonnegativeReasonable : Prop :=
  (∀ x : F32, ReasonableFl x → x.isnan = false →
    (exp2Fast32 x).isnan = false ∧ (exp2Fast32 x).signbit = false ∧
    (expFast32 x).isnan = false ∧ (expFast32 x).signbit = false ∧
    (exp10Fast32 x).isnan = false ∧ (exp10Fast32 x).signbit = false) ∧
  (∀ x : F64, ReasonableFl x → x.isnan = false →
    (exp2Fast64 x).isnan = false ∧ (exp2Fast64 x).signbit = false ∧
    (expFast64 x).isnan = false ∧ (expFast64 x).signbit = false ∧
    (exp10Fast64 x).isnan = false ∧ (exp10Fast64 x).signbit = false)

theorem PublicFastExponentialNonnegativeReasonable_weaken : PublicFastExponentialNonnegative → PublicFastExponentialNonnegativeReasonable :=
  fun h => ⟨fun x _ => h.1 x, fun x _ => h.2 x⟩



open JuliaLean JuliaLean.Promotion JuliaLean.MathCov JuliaLean.MathCov.FP
open JuliaLean.MathFuncs (ExpBase)
open JuliaLean.base.special.exp JuliaLean.Reasonable

/-!
The thirteen reasonable-input declarations and their weakening theorems are
already present above in this module. This appendix reuses them unchanged.
The reduced Float64 and Float32 kernels are settled below. Private reductions
and exceptional-branch lemmas support the eleven contracts that remain open.
Additional private polynomial and narrowing lemmas record partial progress
without claiming a registry settlement for those open contracts.
-/
private theorem expAppendix_inf_shape (T : FTy) :
    (FP.inf T).isnan = false ∧ (FP.inf T).signbit = false := by
  cases T <;> decide

private theorem expAppendix_zero_shape (T : FTy) :
    (FP.zero T).isnan = false ∧ (FP.zero T).signbit = false := by
  cases T <;> decide

private theorem expAppendix_public_pick (T : FTy) (x : FV T) (b : ExpBase)
    (h : (exp2 x).isnan = false ∧ (exp2 x).signbit = false ∧
      (exp x).isnan = false ∧ (exp x).signbit = false ∧
      (exp10 x).isnan = false ∧ (exp10 x).signbit = false) :
    (expImpl b T x).isnan = false ∧ (expImpl b T x).signbit = false := by
  cases b with
  | two => exact ⟨h.1, h.2.1⟩
  | e => exact ⟨h.2.2.1, h.2.2.2.1⟩
  | ten => exact h.2.2.2.2

private theorem expAppendix_public_join (T : FTy) (x : FV T)
    (h : ∀ b : ExpBase,
      (expImpl b T x).isnan = false ∧ (expImpl b T x).signbit = false) :
    (exp2 x).isnan = false ∧ (exp2 x).signbit = false ∧
      (exp x).isnan = false ∧ (exp x).signbit = false ∧
      (exp10 x).isnan = false ∧ (exp10 x).signbit = false := by
  exact ⟨(h .two).1, (h .two).2, (h .e).1, (h .e).2,
    (h .ten).1, (h .ten).2⟩

private theorem expAppendix_fast32_pick (x : F32) (b : ExpBase)
    (h : (exp2Fast32 x).isnan = false ∧ (exp2Fast32 x).signbit = false ∧
      (expFast32 x).isnan = false ∧ (expFast32 x).signbit = false ∧
      (exp10Fast32 x).isnan = false ∧ (exp10Fast32 x).signbit = false) :
    (expImplFast32 x b).isnan = false ∧ (expImplFast32 x b).signbit = false := by
  cases b with
  | two => exact ⟨h.1, h.2.1⟩
  | e => exact ⟨h.2.2.1, h.2.2.2.1⟩
  | ten => exact h.2.2.2.2

private theorem expAppendix_fast64_pick (x : F64) (b : ExpBase)
    (h : (exp2Fast64 x).isnan = false ∧ (exp2Fast64 x).signbit = false ∧
      (expFast64 x).isnan = false ∧ (expFast64 x).signbit = false ∧
      (exp10Fast64 x).isnan = false ∧ (exp10Fast64 x).signbit = false) :
    (expImplFast64 x b).isnan = false ∧ (expImplFast64 x b).signbit = false := by
  cases b with
  | two => exact ⟨h.1, h.2.1⟩
  | e => exact ⟨h.2.2.1, h.2.2.2.1⟩
  | ten => exact h.2.2.2.2

private theorem expAppendix_high64 (b : ExpBase) (x : F64)
    (hmax : FP.le (maxExp64 b) x = true) : expImpl64 x b = FP.inf .f64 := by
  have hn : x.isnan = false := by
    cases hxn : x.isnan
    · rfl
    · simp [FP.le, Fl.le, Fl.lt, Fl.eq, hxn] at hmax
  have hb : FP.le (FP.abs x) (subnormExp64 b) = false := by
    cases hband : FP.le (FP.abs x) (subnormExp64 b)
    · rfl
    · have hc := (exp64_insideBand b x hband).2.1
      simp [hmax] at hc
  simp [expImpl64, FP.isnan, hb, hn, hmax]

private theorem expAppendix_low64 (b : ExpBase) (x : F64)
    (hmin : FP.le x (minExp64 b) = true) : expImpl64 x b = FP.zero .f64 := by
  have hn : x.isnan = false := by
    cases hxn : x.isnan
    · rfl
    · simp [FP.le, Fl.le, Fl.lt, Fl.eq, hxn] at hmin
  have hb : FP.le (FP.abs x) (subnormExp64 b) = false := by
    cases hband : FP.le (FP.abs x) (subnormExp64 b)
    · rfl
    · have hc := (exp64_insideBand b x hband).2.2
      simp [hmin] at hc
  have hmax : FP.le (maxExp64 b) x = false := by
    obtain ⟨mns, mnn, mnz, mxs, mxn, mxz, hmnbits, hmxbits⟩ :
        (minExp64 b).signbit = true ∧ (minExp64 b).isnan = false ∧
        (minExp64 b).iszero = false ∧ (maxExp64 b).signbit = false ∧
        (maxExp64 b).isnan = false ∧ (maxExp64 b).iszero = false ∧
        0x8000000000000000 ≤ (minExp64 b).toBits ∧
        (maxExp64 b).toBits < 0x8000000000000000 := by
      cases b <;> decide
    cases hx : x.signbit
    · have hp : x.toBits < 0x8000000000000000 :=
        Nat.lt_of_not_ge (of_decide_eq_false hx)
      have hne : x.toBits ≠ (minExp64 b).toBits := by omega
      simp [FP.le, Fl.le, Fl.lt, Fl.eq, hx, hn, mns, mnn, mnz, hne] at hmin
    · have hp : 0x8000000000000000 ≤ x.toBits := of_decide_eq_true hx
      have hne : (maxExp64 b).toBits ≠ x.toBits := by omega
      simp [FP.le, Fl.le, Fl.lt, Fl.eq, hx, hn, mxs, mxn, mxz, hne]
  simp [expImpl64, FP.isnan, hb, hn, hmax, hmin]

/-! Reasonable-input contracts: exact public/internal reductions. -/

private theorem PublicExponentialNonnegativeReasonable_iff_components :
    PublicExponentialNonnegativeReasonable ↔
      Exponential64NonnegativeReasonable ∧
      Exponential32NonnegativeReasonable ∧
      Exponential16NonnegativeReasonable := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro b x hr hn
      exact expAppendix_public_pick .f64 x b (h .f64 x hr hn)
    · intro b x hr hn
      exact expAppendix_public_pick .f32 x b (h .f32 x hr hn)
    · intro b x hr hn
      exact expAppendix_public_pick .f16 x b (h .f16 x hr hn)
  · intro h T x hr hn
    apply expAppendix_public_join T x
    intro b
    cases T with
    | f16 => exact h.2.2 b x hr hn
    | f32 => exact h.2.1 b x hr hn
    | f64 => exact h.1 b x hr hn

private theorem PublicFastExponentialNonnegativeReasonable_iff_internal :
    PublicFastExponentialNonnegativeReasonable ↔
      FastExponentialNonnegativeReasonable := by
  constructor
  · intro h
    constructor
    · intro b x hr hn
      exact expAppendix_fast64_pick x b (h.2 x hr hn)
    · intro b x hr hn
      exact expAppendix_fast32_pick x b (h.1 x hr hn)
  · intro h
    constructor
    · intro x hr hn
      exact ⟨(h.2 .two x hr hn).1, (h.2 .two x hr hn).2,
        (h.2 .e x hr hn).1, (h.2 .e x hr hn).2,
        (h.2 .ten x hr hn).1, (h.2 .ten x hr hn).2⟩
    · intro x hr hn
      exact ⟨(h.1 .two x hr hn).1, (h.1 .two x hr hn).2,
        (h.1 .e x hr hn).1, (h.1 .e x hr hn).2,
        (h.1 .ten x hr hn).1, (h.1 .ten x hr hn).2⟩

/-! These partial results cover only the exceptional branches stated explicitly. -/

private theorem exponential64NonnegativeReasonable_outside (b : ExpBase) (x : F64)
    (_hr : ReasonableFl x)
    (h : FP.le (maxExp64 b) x = true ∨ FP.le x (minExp64 b) = true) :
    (expImpl64 x b).isnan = false ∧ (expImpl64 x b).signbit = false := by
  cases h with
  | inl hh =>
    rw [expAppendix_high64 b x hh]
    exact expAppendix_inf_shape .f64
  | inr hl =>
    rw [expAppendix_low64 b x hl]
    exact expAppendix_zero_shape .f64

private theorem exponential32NonnegativeReasonable_outside (b : ExpBase) (x : F32)
    (_hr : ReasonableFl x)
    (h : FP.lt (maxExp32 b) x = true ∨ FP.lt x (minExp32 b) = true) :
    (expImpl32 x b).isnan = false ∧ (expImpl32 x b).signbit = false := by
  by_cases hh : FP.lt (maxExp32 b) x = true
  · simpa [expImpl32, hh] using expAppendix_inf_shape .f32
  · have hl : FP.lt x (minExp32 b) = true := h.resolve_left hh
    simpa [expImpl32, hh, hl] using expAppendix_zero_shape .f32

private theorem fastExponential64NonnegativeReasonable_outside (b : ExpBase) (x : F64)
    (_hr : ReasonableFl x)
    (h : FP.le (maxExp64 b) x = true ∨
      FP.le x (FP.neg (subnormExp64 b)) = true) :
    (expImplFast64 x b).isnan = false ∧ (expImplFast64 x b).signbit = false := by
  by_cases hh : FP.le (maxExp64 b) x = true
  · simpa [expImplFast64, hh] using expAppendix_inf_shape .f64
  · have hl : FP.le x (FP.neg (subnormExp64 b)) = true := h.resolve_left hh
    simpa [expImplFast64, hh, hl] using expAppendix_zero_shape .f64

private theorem fastExponential32NonnegativeReasonable_outside (b : ExpBase) (x : F32)
    (_hr : ReasonableFl x)
    (h : FP.le (maxExp32 b) x = true ∨
      FP.le x (FP.neg (subnormExp32 b)) = true) :
    (expImplFast32 x b).isnan = false ∧ (expImplFast32 x b).signbit = false := by
  by_cases hh : FP.le (maxExp32 b) x = true
  · simpa [expImplFast32, hh] using expAppendix_inf_shape .f32
  · have hl : FP.le x (FP.neg (subnormExp32 b)) = true := h.resolve_left hh
    simpa [expImplFast32, hh, hl] using expAppendix_zero_shape .f32

/-! Full contracts: the same wrapper reductions, with no domain changes. -/

private theorem PublicExponentialNonnegative_iff_components :
    PublicExponentialNonnegative ↔
      Exponential64Nonnegative ∧ Exponential32Nonnegative ∧ Exponential16Nonnegative := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro b x hn
      exact expAppendix_public_pick .f64 x b (h .f64 x hn)
    · intro b x hn
      exact expAppendix_public_pick .f32 x b (h .f32 x hn)
    · intro b x hn
      exact expAppendix_public_pick .f16 x b (h .f16 x hn)
  · intro h T x hn
    apply expAppendix_public_join T x
    intro b
    cases T with
    | f16 => exact h.2.2 b x hn
    | f32 => exact h.2.1 b x hn
    | f64 => exact h.1 b x hn

private theorem PublicFastExponentialNonnegative_iff_internal :
    PublicFastExponentialNonnegative ↔ FastExponentialNonnegative := by
  constructor
  · intro h
    constructor
    · intro b x hn
      exact expAppendix_fast64_pick x b (h.2 x hn)
    · intro b x hn
      exact expAppendix_fast32_pick x b (h.1 x hn)
  · intro h
    constructor
    · intro x hn
      exact ⟨(h.2 .two x hn).1, (h.2 .two x hn).2,
        (h.2 .e x hn).1, (h.2 .e x hn).2,
        (h.2 .ten x hn).1, (h.2 .ten x hn).2⟩
    · intro x hn
      exact ⟨(h.1 .two x hn).1, (h.1 .two x hn).2,
        (h.1 .e x hn).1, (h.1 .e x hn).2,
        (h.1 .ten x hn).1, (h.1 .ten x hn).2⟩

private theorem expAppendix_word64_shape (negative : Bool) (mag : Nat)
    (hmag : mag < 2047 * 2^52) :
    JuliaLean.Float.F64.isnan
        (JuliaLean.Float.F64.ofBits ((if negative then 2^63 else 0) + mag)) = false ∧
    JuliaLean.Float.F64.signbit
        (JuliaLean.Float.F64.ofBits ((if negative then 2^63 else 0) + mag)) = negative := by
  cases negative
  · have hbits : mag % 2^64 = mag := Nat.mod_eq_of_lt (by omega)
    have he : mag / 2^52 % 2048 ≠ 2047 := by omega
    constructor
    · change ((0 + mag) % 2^64 / 2^52 % 2048 == 2047 &&
        (0 + mag) % 2^64 % 2^52 != 0) = false
      simp [hbits, he]
    · change decide (2^63 ≤ (0 + mag) % 2^64) = false
      simp only [Nat.zero_add]
      rw [hbits]
      exact decide_eq_false (by omega)
  · have hbits : (2^63 + mag) % 2^64 = 2^63 + mag := Nat.mod_eq_of_lt (by omega)
    have he : (2^63 + mag) / 2^52 % 2048 ≠ 2047 := by omega
    constructor
    · change ((2^63 + mag) % 2^64 / 2^52 % 2048 == 2047 &&
        (2^63 + mag) % 2^64 % 2^52 != 0) = false
      simp [hbits, he]
    · change decide (2^63 ≤ (2^63 + mag) % 2^64) = true
      simp only [decide_eq_true_eq, hbits]
      simp

private theorem expAppendix_pack64_shape (negative : Bool) (q : Nat) (k : Int)
    (hq : q < 2^54) :
    JuliaLean.Float.F64.isnan (JuliaLean.Float.F64.packRounded negative q k) = false ∧
    JuliaLean.Float.F64.signbit (JuliaLean.Float.F64.packRounded negative q k) = negative := by
  have hz : JuliaLean.Float.F64.isnan (JuliaLean.Float.F64.zero negative) = false ∧
      JuliaLean.Float.F64.signbit (JuliaLean.Float.F64.zero negative) = negative := by
    cases negative <;> decide
  have hi : JuliaLean.Float.F64.isnan (JuliaLean.Float.F64.inf negative) = false ∧
      JuliaLean.Float.F64.signbit (JuliaLean.Float.F64.inf negative) = negative := by
    cases negative <;> decide
  by_cases hq0 : q = 0
  · simpa [JuliaLean.Float.F64.packRounded, hq0] using hz
  let m := if q ≥ 2^53 then q / 2 else q
  let p := if q ≥ 2^53 then k + 1 else k
  have hm : m < 2^53 := by
    dsimp only [m]
    split <;> omega
  have heq : JuliaLean.Float.F64.packRounded negative q k =
      if p + 1075 ≥ 2047 then JuliaLean.Float.F64.inf negative
      else JuliaLean.Float.F64.ofBits
        ((if negative then 2^63 else 0) +
          (if m < 2^52 then m else (p + 1075).toNat * 2^52 + (m - 2^52))) := by
    simp [JuliaLean.Float.F64.packRounded, hq0, m, p]
  rw [heq]
  split
  · exact hi
  · apply expAppendix_word64_shape
    split <;> omega

private theorem expAppendix_pow2_mono {a b : Nat} (h : a ≤ b) : 2^a ≤ 2^b := by
  have hp : 1 ≤ 2^(b-a) := by
    have := Nat.pow_pos (n := b-a) (by decide : 0 < 2)
    omega
  have he : a + (b-a) = b := by omega
  calc
    2^a = 2^a * 1 := by omega
    _ ≤ 2^a * 2^(b-a) := Nat.mul_le_mul_left _ hp
    _ = 2^b := by rw [← Nat.pow_add, he]

private theorem expAppendix_floorLog2_dyadic (a D : Nat) (ha : a ≠ 0) :
    JuliaLean.Float.F64.floorLog2Rat a (2^D) = (a.log2 : Int) - D := by
  have hbase : 2^a.log2 ≤ a := Nat.log2_self_le ha
  have hpow : (2^D).log2 = D := Nat.log2_two_pow
  let e : Int := (a.log2 : Int) - D
  have hnot : ¬(if e ≥ 0 then a < 2^D * 2^e.toNat else a * 2^(-e).toNat < 2^D) := by
    split
    · have hexp : D + e.toNat = a.log2 := by dsimp [e]; omega
      rw [← Nat.pow_add, hexp]
      omega
    · have hexp : a.log2 + (-e).toNat = D := by dsimp [e]; omega
      have hmul := Nat.mul_le_mul_right (2^(-e).toNat) hbase
      rw [← Nat.pow_add, hexp] at hmul
      omega
  simp only [JuliaLean.Float.F64.floorLog2Rat, hpow]
  change (if (if e ≥ 0 then a < 2^D * 2^e.toNat else a * 2^(-e).toNat < 2^D)
    then e - 1 else e) = e
  rw [if_neg hnot]


private theorem expAppendix_scaled53 (a D : Nat) (k : Int)
    (hk : (a.log2 : Int) - D - 52 ≤ k) :
    (if k ≥ 0 then a / (2^D * 2^k.toNat)
      else (a * 2^(-k).toNat) / 2^D) < 2^53 := by
  split
  · rename_i hk0
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.pow_pos (by decide))
      (Nat.pow_pos (by decide)))).mpr
    have he : a.log2 + 1 ≤ 53 + (D + k.toNat) := by omega
    calc
      a < 2^(a.log2 + 1) := Nat.lt_log2_self
      _ ≤ 2^(53 + (D + k.toNat)) := expAppendix_pow2_mono he
      _ = 2^53 * (2^D * 2^k.toNat) := by rw [Nat.pow_add, Nat.pow_add]
  · rename_i hk0
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    have he : a.log2 + 1 + (-k).toNat ≤ 53 + D := by omega
    calc
      a * 2^(-k).toNat < 2^(a.log2 + 1) * 2^(-k).toNat :=
        Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.pow_pos (by decide))
      _ = 2^(a.log2 + 1 + (-k).toNat) := by simp only [Nat.pow_add]
      _ ≤ 2^(53 + D) := expAppendix_pow2_mono he
      _ = 2^53 * 2^D := by rw [Nat.pow_add]

private theorem expAppendix_roundQ53 (a d : Nat) (h : a / d < 2^53) :
    JuliaLean.Float.F64.roundQuotient a d < 2^54 := by
  unfold JuliaLean.Float.F64.roundQuotient
  dsimp only
  split <;> omega

/-- Every exact dyadic rational rounds to a non-NaN, retaining its mathematical
sign; the supplied sign is used only for an exact zero. -/
private theorem expAppendix_roundRat_dyadic_shape (n : Int) (D : Nat) (zs : Bool) :
    JuliaLean.Float.F64.isnan (JuliaLean.Float.F64.roundRat n (2^D) zs) = false ∧
    JuliaLean.Float.F64.signbit (JuliaLean.Float.F64.roundRat n (2^D) zs) =
      (if n = 0 then zs else decide (n < 0)) := by
  have hd : (2^D : Nat) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
  have hdb : ((2^D : Nat) == 0) = false := by simp [hd]
  by_cases hn : n = 0
  · subst n
    simp only [JuliaLean.Float.F64.roundRat, hdb, Bool.false_eq_true, ite_false]
    simp only [BEq.rfl, ite_true, if_true]
    cases zs <;> decide
  · have hnb : (n == 0) = false := by simp [hn]
    have ha : n.natAbs ≠ 0 := fun hz => hn (Int.natAbs_eq_zero.mp hz)
    simp only [JuliaLean.Float.F64.roundRat, hdb, hnb, Bool.false_eq_true,
      ite_false, if_neg hn]
    split
    · cases decide (n < 0) <;> decide
    · split
      · cases decide (n < 0) <;> decide
      · apply expAppendix_pack64_shape
        let k := max (JuliaLean.Float.F64.floorLog2Rat n.natAbs (2^D) - 52) (-1074)
        have hk : (n.natAbs.log2 : Int) - D - 52 ≤ k := by
          dsimp only [k]
          rw [expAppendix_floorLog2_dyadic n.natAbs D ha]
          exact Int.le_max_left _ _
        have hq := expAppendix_scaled53 n.natAbs D k hk
        change JuliaLean.Float.F64.roundQuotient
          (if k ≥ 0 then (n.natAbs, 2^D * 2^k.toNat)
            else (n.natAbs * 2^(-k).toNat, 2^D)).1
          (if k ≥ 0 then (n.natAbs, 2^D * 2^k.toNat)
            else (n.natAbs * 2^(-k).toNat, 2^D)).2 < 2^54
        by_cases hk0 : k ≥ 0
        · have h : n.natAbs / (2^D * 2^k.toNat) < 2^53 := by
            simpa only [hk0, ite_true] using hq
          simpa only [hk0, ite_true] using
            expAppendix_roundQ53 n.natAbs (2^D * 2^k.toNat) h
        · have h : (n.natAbs * 2^(-k).toNat) / 2^D < 2^53 := by
            simpa only [hk0, ite_false] using hq
          simpa only [hk0, ite_false] using
            expAppendix_roundQ53 (n.natAbs * 2^(-k).toNat) (2^D) h


private theorem expAppendix_rawFinite_shape (x : JuliaLean.Float.F64)
    (hf : JuliaLean.Float.F64.isfinite x = true) :
    JuliaLean.Float.F64.isnan x = false ∧ JuliaLean.Float.F64.isinf x = false := by
  have he : JuliaLean.Float.F64.exponentField x ≠ 2047 := by
    intro he
    simp [JuliaLean.Float.F64.isfinite, he] at hf
  refine ⟨by simp [JuliaLean.Float.F64.isnan, he], ?_⟩
  have hm : JuliaLean.Float.F64.toBits x % 2^63 < 2^64 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have hi : JuliaLean.Float.F64.toBits x % 2^63 ≠ 0x7ff0000000000000 := by
    intro hi
    apply he
    change JuliaLean.Float.F64.toBits x / 2^52 % 2048 = 2047
    omega
  change (((JuliaLean.Float.F64.toBits x % 2^63) % 2^64) ==
    0x7ff0000000000000) = false
  simp [Nat.mod_eq_of_lt hm, hi]

private theorem expAppendix_rawFinite_denominator (x : JuliaLean.Float.F64)
    (hf : JuliaLean.Float.F64.isfinite x = true) :
    ∃ D : Nat, (JuliaLean.Float.F64.toRat x).2 = 2^D := by
  simp only [JuliaLean.Float.F64.toRat, hf, Bool.not_true, Bool.false_eq_true, ite_false]
  split
  · exact ⟨1074, rfl⟩
  · split
    · exact ⟨0, rfl⟩
    · exact ⟨_, rfl⟩

/-- Finite factors cannot produce a NaN, even if the product overflows. -/
private theorem expAppendix_rawMul_nonNaN (x y : JuliaLean.Float.F64)
    (hx : JuliaLean.Float.F64.isfinite x = true)
    (hy : JuliaLean.Float.F64.isfinite y = true) :
    JuliaLean.Float.F64.isnan (JuliaLean.Float.F64.mul x y) = false := by
  obtain ⟨hxn, hxi⟩ := expAppendix_rawFinite_shape x hx
  obtain ⟨hyn, hyi⟩ := expAppendix_rawFinite_shape y hy
  obtain ⟨Dx, hDx⟩ := expAppendix_rawFinite_denominator x hx
  obtain ⟨Dy, hDy⟩ := expAppendix_rawFinite_denominator y hy
  simp only [JuliaLean.Float.F64.mul, hxn, hyn, hxi, hyi,
    Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false]
  rw [hDx, hDy, ← Nat.pow_add]
  exact (expAppendix_roundRat_dyadic_shape _ _ _).1

/-- A fused operation on three finite values cannot produce a NaN, even when
its separately rounded product would overflow. -/
private theorem expAppendix_rawFma_nonNaN (x y z : JuliaLean.Float.F64)
    (hx : JuliaLean.Float.F64.isfinite x = true)
    (hy : JuliaLean.Float.F64.isfinite y = true)
    (hz : JuliaLean.Float.F64.isfinite z = true) :
    JuliaLean.Float.F64.isnan (JuliaLean.Float.F64.fma x y z) = false := by
  obtain ⟨hxn, hxi⟩ := expAppendix_rawFinite_shape x hx
  obtain ⟨hyn, hyi⟩ := expAppendix_rawFinite_shape y hy
  obtain ⟨hzn, hzi⟩ := expAppendix_rawFinite_shape z hz
  obtain ⟨Dx, hDx⟩ := expAppendix_rawFinite_denominator x hx
  obtain ⟨Dy, hDy⟩ := expAppendix_rawFinite_denominator y hy
  obtain ⟨Dz, hDz⟩ := expAppendix_rawFinite_denominator z hz
  simp only [JuliaLean.Float.F64.fma, hxn, hyn, hzn, hxi, hyi, hzi,
    Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false]
  simp only [hDx, hDy, hDz, ← Nat.pow_add]
  exact (expAppendix_roundRat_dyadic_shape _ _ _).1


private theorem expAppendix_roundQ_bounds (a d : Nat) :
    a / d ≤ JuliaLean.Float.F64.roundQuotient a d ∧
    JuliaLean.Float.F64.roundQuotient a d ≤ a / d + 1 := by
  unfold JuliaLean.Float.F64.roundQuotient
  dsimp only
  split <;> omega

/-- A dyadic between 1/64 and 4 rounds to a positive finite binary64 no larger
than 4. This is a structural rounding bound, with no mantissa enumeration. -/
private theorem expAppendix_roundRat64_smallPositive (a D : Nat) (zs : Bool)
    (ha : 0 < a) (hlo : 2^D ≤ 64*a) (hhi : a < 4*2^D) :
    ∃ w : Nat, 0 < w ∧ w ≤ 0x4010000000000000 ∧
      JuliaLean.Float.F64.roundRat (a : Int) (2^D) zs =
        JuliaLean.Float.F64.ofBits w := by
  let e : Int := (a.log2 : Int) - D
  let k : Int := e - 52
  have hane : a ≠ 0 := Nat.ne_of_gt ha
  have hloglo := Nat.log2_self_le hane
  have hloghi : a < 2^(a.log2+1) := Nat.lt_log2_self
  have helo : -6 ≤ e := by
    by_cases h : -6 ≤ e
    · exact h
    · have hexp : a.log2 + 7 ≤ D := by dsimp only [e] at h; omega
      have hm := Nat.mul_lt_mul_of_pos_right hloghi (by decide : 0 < 64)
      have hp : 2^(a.log2+1) * 64 = 2^(a.log2+7) := by
        change 2^(a.log2+1) * 2^6 = _
        rw [← Nat.pow_add]
      rw [hp] at hm
      have hpow := expAppendix_pow2_mono hexp
      omega
  have hehi : e ≤ 1 := by
    by_cases h : e ≤ 1
    · exact h
    · have hexp : D + 2 ≤ a.log2 := by dsimp only [e] at h; omega
      have hpow := Nat.le_trans (expAppendix_pow2_mono hexp) hloglo
      rw [Nat.pow_add] at hpow
      omega
  have hklo : -58 ≤ k := by dsimp only [k]; omega
  have hkhi : k ≤ -51 := by dsimp only [k]; omega
  have hk0 : ¬ k ≥ 0 := by omega
  have hkmax : max (e-52) (-1074) = k := by
    dsimp only [k]
    exact Int.max_eq_left (by omega)
  let q := JuliaLean.Float.F64.roundQuotient (a * 2^(-k).toNat) (2^D)
  have hexpLo : a.log2 + (-k).toNat = D + 52 := by
    dsimp only [k, e]
    omega
  have hexpHi : a.log2 + 1 + (-k).toNat = D + 53 := by omega
  have hscaledLo : 2^52 ≤ (a * 2^(-k).toNat) / 2^D := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
    have hm := Nat.mul_le_mul_right (2^(-k).toNat) hloglo
    rw [← Nat.pow_add, hexpLo, Nat.pow_add] at hm
    simpa only [Nat.mul_comm (2^D) (2^52)] using hm
  have hscaledHi : (a * 2^(-k).toNat) / 2^D < 2^53 := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    have hm : a * 2^(-k).toNat < 2^(a.log2+1) * 2^(-k).toNat :=
      Nat.mul_lt_mul_of_pos_right hloghi (Nat.pow_pos (by decide))
    rw [← Nat.pow_add, hexpHi, Nat.pow_add] at hm
    simpa only [Nat.mul_comm (2^D) (2^53)] using hm
  have hqBounds : 2^52 ≤ q ∧ q ≤ 2^53 := by
    have hb := expAppendix_roundQ_bounds (a * 2^(-k).toNat) (2^D)
    change (a * 2^(-k).toNat) / 2^D ≤ q ∧
      q ≤ (a * 2^(-k).toNat) / 2^D + 1 at hb
    omega
  have hfloor : JuliaLean.Float.F64.floorLog2Rat a (2^D) = e :=
    expAppendix_floorLog2_dyadic a D hane
  have hr : JuliaLean.Float.F64.roundRat (a : Int) (2^D) zs =
      JuliaLean.Float.F64.packRounded false q k := by
    have hd : (2^D : Nat) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
    have hdb : ((2^D : Nat) == 0) = false := by simp [hd]
    have hnb : ((a : Int) == 0) = false := by simp [hane]
    have hneg : decide ((a : Int) < 0) = false := decide_eq_false (by omega)
    have heHigh : ¬ e ≥ 1024 := by omega
    have heLow : ¬ e < -1075 := by omega
    simp only [JuliaLean.Float.F64.roundRat, hdb, hnb, hneg,
      Bool.false_eq_true, ite_false, Int.natAbs_natCast, hfloor]
    change (if e ≥ 1024 then JuliaLean.Float.F64.inf false
      else if e < -1075 then JuliaLean.Float.F64.zero false
      else JuliaLean.Float.F64.packRounded false
        (JuliaLean.Float.F64.roundQuotient
          (if max (e-52) (-1074) ≥ 0 then
            (a, 2^D * 2^(max (e-52) (-1074)).toNat)
            else (a * 2^(-(max (e-52) (-1074))).toNat, 2^D)).1
          (if max (e-52) (-1074) ≥ 0 then
            (a, 2^D * 2^(max (e-52) (-1074)).toNat)
            else (a * 2^(-(max (e-52) (-1074))).toNat, 2^D)).2)
        (max (e-52) (-1074))) = JuliaLean.Float.F64.packRounded false q k
    rw [if_neg heHigh, if_neg heLow, hkmax, if_neg hk0]
  by_cases hc : q ≥ 2^53
  · have hq : q = 2^53 := by omega
    let w := (k+1076).toNat * 2^52
    refine ⟨w, by dsimp only [w]; omega, by dsimp only [w]; omega, ?_⟩
    rw [hr]
    have he : k+1+1075 = k+1076 := by omega
    have hf : ¬ k+1076 ≥ 2047 := by omega
    simp [JuliaLean.Float.F64.packRounded, hq, he, hf, w]
  · let w := (k+1075).toNat * 2^52 + (q-2^52)
    refine ⟨w, by dsimp only [w]; omega, by dsimp only [w]; omega, ?_⟩
    rw [hr]
    have hq0 : q ≠ 0 := by omega
    have hsmall : ¬ q < 2^52 := by omega
    have hf : ¬ k+1075 ≥ 2047 := by omega
    simp [JuliaLean.Float.F64.packRounded, hq0, hc, hsmall, hf, w]

/-- The exact Horner step remains between 1/64 and 4 under the common bounds
used by the three reduced Float64 kernels. -/
private theorem expAppendix_horner_numerator (x y z dx dy dz : Int)
    (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz)
    (hxlo : -dx ≤ 128*x) (hxhi : 128*x ≤ dx)
    (hylo : 0 ≤ y) (hyhi : y ≤ 4*dy)
    (hzlo : 3*dz ≤ 64*z) (hzhi : z ≤ 3*dz) :
    let n := x*y*dz + z*(dx*dy)
    let d := dx*dy*dz
    0 < n ∧ d ≤ 64*n ∧ n < 4*d := by
  have hdxn : 0 ≤ dx := by omega
  have hdyn : 0 ≤ dy := by omega
  have hdzn : 0 ≤ dz := by omega
  have hyz := Int.mul_nonneg hylo hdzn
  have hdxz := Int.mul_nonneg hdxn hdzn
  have hdxdy := Int.mul_nonneg hdxn hdyn
  have hxL : -(dx*y*dz) ≤ 128*(x*y*dz) := by
    have h := Int.mul_le_mul_of_nonneg_right hxlo hyz
    simpa only [Int.mul_assoc, Int.neg_mul] using h
  have hxU : 128*(x*y*dz) ≤ dx*y*dz := by
    have h := Int.mul_le_mul_of_nonneg_right hxhi hyz
    simpa only [Int.mul_assoc] using h
  have hyU : dx*y*dz ≤ 4*(dx*dy*dz) := by
    have h := Int.mul_le_mul_of_nonneg_left hyhi hdxz
    simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h
  have hzL : 3*(dx*dy*dz) ≤ 64*(z*(dx*dy)) := by
    have h := Int.mul_le_mul_of_nonneg_right hzlo hdxdy
    simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h
  have hzU : z*(dx*dy) ≤ 3*(dx*dy*dz) := by
    have h := Int.mul_le_mul_of_nonneg_right hzhi hdxdy
    simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h
  have hd : 0 < dx*dy*dz := Int.mul_pos (Int.mul_pos hdx hdy) hdz
  dsimp only
  omega


private theorem expAppendix_toD64_bits (x : F64) :
    JuliaLean.Float.F64.toBits (FP.toD x) = x.toBits := by
  change (x.toBits % 2^64) % 2^64 = x.toBits
  have hb : x.toBits < 2^64 := x.bits.isLt
  simp [Nat.mod_eq_of_lt hb]

private theorem expAppendix_raw_small_decode (x : JuliaLean.Float.F64)
    (hb : JuliaLean.Float.F64.toBits x % 2^63 ≤ 0x3f70000000000000) :
    JuliaLean.Float.F64.isfinite x = true ∧
      ∃ m D : Nat,
        JuliaLean.Float.F64.toRat x =
          (if JuliaLean.Float.F64.signbit x then -(m : Int) else (m : Int), 2^D) ∧
        128*m ≤ 2^D := by
  let e := JuliaLean.Float.F64.exponentField x
  have he : e ≤ 1015 := by
    change JuliaLean.Float.F64.toBits x / 2^52 % 2048 ≤ 1015
    omega
  have hf : JuliaLean.Float.F64.isfinite x = true := by
    have hne : e ≠ 2047 := by omega
    simpa only [e, JuliaLean.Float.F64.isfinite] using
      (show (e != 2047) = true by simp [hne])
  let m := JuliaLean.Float.F64.fraction x + if e == 0 then 0 else 2^52
  let p : Int := if e == 0 then -1074 else (e : Int) - 1075
  have hfrac : JuliaLean.Float.F64.fraction x < 2^52 := Nat.mod_lt _ (by decide)
  have hm : m < 2^53 := by dsimp only [m]; split <;> omega
  have hp : p ≤ -60 := by
    dsimp only [p]
    split <;> omega
  let D := (-p).toNat
  have hD : 60 ≤ D := by dsimp only [D]; omega
  have hpow : 2^60 ≤ 2^D := expAppendix_pow2_mono hD
  have hbound : 128*m ≤ 2^D := by omega
  refine ⟨hf, m, D, ?_, hbound⟩
  simp only [JuliaLean.Float.F64.toRat, hf, Bool.not_true, Bool.false_eq_true,
    ite_false]
  change (if p ≥ 0 then
    ((if JuliaLean.Float.F64.signbit x then -(m : Int) else (m : Int)) *
      (2^p.toNat : Nat), 1)
    else (if JuliaLean.Float.F64.signbit x then -(m : Int) else (m : Int),
      2^(-p).toNat)) = _
  rw [if_neg (show ¬ p ≥ 0 by omega)]

private theorem expAppendix_raw_positive_decode (x : JuliaLean.Float.F64)
    (hb0 : 0 < JuliaLean.Float.F64.toBits x)
    (hb : JuliaLean.Float.F64.toBits x ≤ 0x4010000000000000) :
    JuliaLean.Float.F64.isfinite x = true ∧
    JuliaLean.Float.F64.signbit x = false ∧
      ∃ m D : Nat, JuliaLean.Float.F64.toRat x = ((m : Int), 2^D) ∧
        0 < m ∧ m ≤ 4*2^D := by
  let e := JuliaLean.Float.F64.exponentField x
  have he : e ≤ 1025 := by
    change JuliaLean.Float.F64.toBits x / 2^52 % 2048 ≤ 1025
    omega
  have hf : JuliaLean.Float.F64.isfinite x = true := by
    have hne : e ≠ 2047 := by omega
    simpa only [e, JuliaLean.Float.F64.isfinite] using
      (show (e != 2047) = true by simp [hne])
  have hs : JuliaLean.Float.F64.signbit x = false := by
    change decide (2^63 ≤ JuliaLean.Float.F64.toBits x) = false
    exact decide_eq_false (by omega)
  let m := JuliaLean.Float.F64.fraction x + if e == 0 then 0 else 2^52
  let p : Int := if e == 0 then -1074 else (e : Int) - 1075
  let D := (-p).toNat
  have hfrac : JuliaLean.Float.F64.fraction x < 2^52 := Nat.mod_lt _ (by decide)
  have hm : m < 2^53 := by dsimp only [m]; split <;> omega
  have hm0 : 0 < m := by
    by_cases he0 : e = 0
    · have hfrac0 : 0 < JuliaLean.Float.F64.fraction x := by
        change 0 < JuliaLean.Float.F64.toBits x % 2^52
        change JuliaLean.Float.F64.toBits x / 2^52 % 2048 = 0 at he0
        omega
      simpa [m, he0] using hfrac0
    · simp [m, he0] <;> omega
  have hp : p ≤ -50 := by dsimp only [p]; split <;> omega
  have hbound : m ≤ 4*2^D := by
    by_cases he1025 : e = 1025
    · have hfrac0 : JuliaLean.Float.F64.fraction x = 0 := by
        change JuliaLean.Float.F64.toBits x % 2^52 = 0
        change JuliaLean.Float.F64.toBits x / 2^52 % 2048 = 1025 at he1025
        omega
      have hD : D = 50 := by simp [D, p, he1025]
      simp [m, he1025, hfrac0, hD]
    · have hp' : p ≤ -51 := by dsimp only [p]; split <;> omega
      have hD : 51 ≤ D := by dsimp only [D]; omega
      have hpow := Nat.mul_le_mul_left 4 (expAppendix_pow2_mono hD)
      omega
  refine ⟨hf, hs, m, D, ?_, hm0, hbound⟩
  simp only [JuliaLean.Float.F64.toRat, hf, Bool.not_true, Bool.false_eq_true,
    ite_false, hs]
  change (if p ≥ 0 then ((m : Int) * (2^p.toNat : Nat), 1)
    else ((m : Int), 2^(-p).toNat)) = _
  rw [if_neg (show ¬ p ≥ 0 by omega)]

private theorem expAppendix_raw_word_positive (w : Nat)
    (hw0 : 0 < w) (hw : w ≤ 0x4010000000000000) :
    JuliaLean.Float.F64.isfinite (JuliaLean.Float.F64.ofBits w) = true ∧
    JuliaLean.Float.F64.signbit (JuliaLean.Float.F64.ofBits w) = false ∧
    JuliaLean.Float.F64.iszero (JuliaLean.Float.F64.ofBits w) = false := by
  have hm : w % 2^64 = w := Nat.mod_eq_of_lt (by omega)
  have hs : w % 2^63 = w := Nat.mod_eq_of_lt (by omega)
  have he : w / 2^52 % 2048 ≠ 2047 := by omega
  constructor
  · change (w % 2^64 / 2^52 % 2048 != 2047) = true
    simp [hm, he]
  constructor
  · change decide (2^63 ≤ w % 2^64) = false
    simp only [decide_eq_false_iff_not, hm]
    omega
  · change ((w % 2^64 % 2^63) % 2^64 == 0) = false
    simp [hm, hs, Nat.ne_of_gt hw0]

private theorem expAppendix_ofD64_word (w : Nat) :
    (FP.ofD (JuliaLean.Float.F64.ofBits w) : F64) = Fl.ofBits w := by
  change (Fl.ofBits ((w % 2^64) % 2^64) : F64) = Fl.ofBits w
  simp [Fl.ofBits, FTy.fmt, Fmt.width, double, Nat.mod_mod]


private def expAppendix_HornerVal (x : F64) : Prop :=
  0 < x.toBits ∧ x.toBits ≤ 0x4010000000000000

private def expAppendix_Coeff64 (x : F64) : Prop :=
  expAppendix_HornerVal x ∧
  3 * ((JuliaLean.Float.F64.toRat (FP.toD x)).2 : Int) ≤
    64 * (JuliaLean.Float.F64.toRat (FP.toD x)).1 ∧
  (JuliaLean.Float.F64.toRat (FP.toD x)).1 ≤
    3 * ((JuliaLean.Float.F64.toRat (FP.toD x)).2 : Int)

private theorem expAppendix_horner64_step (x y z : F64)
    (hx : x.toBits % 2^63 ≤ 0x3f70000000000000)
    (hy : expAppendix_HornerVal y) (hz : expAppendix_Coeff64 z) :
    expAppendix_HornerVal (FP.muladd x y z) := by
  obtain ⟨hxf, mx, Dx, hxr, hxb⟩ := expAppendix_raw_small_decode (FP.toD x)
    (by simpa only [expAppendix_toD64_bits] using hx)
  obtain ⟨hyf, hys, my, Dy, hyr, hmy, hyb⟩ :=
    expAppendix_raw_positive_decode (FP.toD y)
      (by simpa only [expAppendix_toD64_bits] using hy.1)
      (by simpa only [expAppendix_toD64_bits] using hy.2)
  obtain ⟨hzf, hzs, mz, Dz, hzr, hmz, hzb⟩ :=
    expAppendix_raw_positive_decode (FP.toD z)
      (by simpa only [expAppendix_toD64_bits] using hz.1.1)
      (by simpa only [expAppendix_toD64_bits] using hz.1.2)
  have hzlo : (3 : Int) * (2^Dz : Nat) ≤ 64 * (mz : Int) := by
    simpa only [hzr] using hz.2.1
  have hzhi : (mz : Int) ≤ (3 : Int) * (2^Dz : Nat) := by
    simpa only [hzr] using hz.2.2
  have hdx : (0 : Int) < (2^Dx : Nat) := by
    have := Nat.pow_pos (n := Dx) (by decide : 0 < 2)
    omega
  have hdy : (0 : Int) < (2^Dy : Nat) := by
    have := Nat.pow_pos (n := Dy) (by decide : 0 < 2)
    omega
  have hdz : (0 : Int) < (2^Dz : Nat) := by
    have := Nat.pow_pos (n := Dz) (by decide : 0 < 2)
    omega
  have hxlo : -((2^Dx : Nat) : Int) ≤
      128 * (if JuliaLean.Float.F64.signbit (FP.toD x) then -(mx : Int) else (mx : Int)) := by
    cases JuliaLean.Float.F64.signbit (FP.toD x) <;> (try simp only [ite_false, ite_true]) <;> omega
  have hxhi : 128 * (if JuliaLean.Float.F64.signbit (FP.toD x) then -(mx : Int) else (mx : Int)) ≤
      ((2^Dx : Nat) : Int) := by
    cases JuliaLean.Float.F64.signbit (FP.toD x) <;> (try simp only [ite_false, ite_true]) <;> omega
  have hylo : (0 : Int) ≤ my := by omega
  have hyhi : (my : Int) ≤ (4 : Int) * (2^Dy : Nat) := by omega
  let n : Int :=
    (if JuliaLean.Float.F64.signbit (FP.toD x) then -(mx : Int) else (mx : Int)) *
      (my : Int) * (2^Dz : Nat) + (mz : Int) * ((2^Dx : Nat) * (2^Dy : Nat))
  have hd : 2^Dx * 2^Dy * 2^Dz = 2^(Dx+Dy+Dz) := by
    rw [Nat.pow_add, Nat.pow_add]
  have hdi : ((2^Dx : Nat) : Int) * (2^Dy : Nat) * (2^Dz : Nat) =
      ((2^(Dx+Dy+Dz) : Nat) : Int) := by
    rw [← Int.natCast_mul, ← Int.natCast_mul, hd]
  have hn := expAppendix_horner_numerator
    (if JuliaLean.Float.F64.signbit (FP.toD x) then -(mx : Int) else (mx : Int))
    (my : Int) (mz : Int) (2^Dx : Nat) (2^Dy : Nat) (2^Dz : Nat)
    hdx hdy hdz hxlo hxhi hylo hyhi hzlo hzhi
  dsimp only at hn
  rw [hdi] at hn
  change 0 < n ∧ ((2^(Dx+Dy+Dz) : Nat) : Int) ≤ 64*n ∧
    n < 4 * ((2^(Dx+Dy+Dz) : Nat) : Int) at hn
  let a := n.toNat
  have haInt : (a : Int) = n := Int.toNat_of_nonneg (by omega)
  have ha : 0 < a := by omega
  have hlo : 2^(Dx+Dy+Dz) ≤ 64*a := by omega
  have hhi : a < 4*2^(Dx+Dy+Dz) := by omega
  obtain ⟨w, hw0, hw, hround⟩ :=
    expAppendix_roundRat64_smallPositive a (Dx+Dy+Dz) false ha hlo hhi
  obtain ⟨hxn, hxi⟩ := expAppendix_rawFinite_shape (FP.toD x) hxf
  obtain ⟨hyn, hyi⟩ := expAppendix_rawFinite_shape (FP.toD y) hyf
  obtain ⟨hzn, hzi⟩ := expAppendix_rawFinite_shape (FP.toD z) hzf
  have hraw : JuliaLean.Float.F64.fma (FP.toD x) (FP.toD y) (FP.toD z) =
      JuliaLean.Float.F64.roundRat n (2^(Dx+Dy+Dz)) false := by
    simp only [JuliaLean.Float.F64.fma, hxn, hyn, hzn, hxi, hyi, hzi, hzs,
      Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
      hxr, hyr, hzr, hd] <;> rfl
  have hword : JuliaLean.Float.F64.fma (FP.toD x) (FP.toD y) (FP.toD z) =
      JuliaLean.Float.F64.ofBits w := by
    rw [hraw, ← haInt]
    exact hround
  change 0 < (FP.ofD (JuliaLean.Float.F64.fma (FP.toD x) (FP.toD y) (FP.toD z)) : F64).toBits ∧
    (FP.ofD (JuliaLean.Float.F64.fma (FP.toD x) (FP.toD y) (FP.toD z)) : F64).toBits ≤
      0x4010000000000000
  rw [hword, expAppendix_ofD64_word]
  change 0 < w % 2^64 ∧ w % 2^64 ≤ 0x4010000000000000
  rw [Nat.mod_eq_of_lt (show w < 2^64 by omega)]
  exact ⟨hw0, hw⟩

private theorem expAppendix_rawWord_finite (negative : Bool) (mag : Nat)
    (hm : mag < 2047 * 2^52) :
    JuliaLean.Float.F64.isfinite
      (JuliaLean.Float.F64.ofBits ((if negative then 2^63 else 0) + mag)) = true := by
  cases negative
  · have hmod : mag % 2^64 = mag := Nat.mod_eq_of_lt (by omega)
    have he : mag / 2^52 % 2048 ≠ 2047 := by omega
    change ((0 + mag) % 2^64 / 2^52 % 2048 != 2047) = true
    simp [hmod, he]
  · have hmod : (2^63 + mag) % 2^64 = 2^63 + mag := Nat.mod_eq_of_lt (by omega)
    have he : (2^63 + mag) / 2^52 % 2048 ≠ 2047 := by omega
    change ((2^63 + mag) % 2^64 / 2^52 % 2048 != 2047) = true
    simp [hmod, he]

private theorem expAppendix_rawZero_finite (negative : Bool) :
    JuliaLean.Float.F64.isfinite (JuliaLean.Float.F64.zero negative) = true := by
  simpa only [JuliaLean.Float.F64.zero, Nat.add_zero] using
    expAppendix_rawWord_finite negative 0 (by omega)

private theorem expAppendix_pack64_finite (negative : Bool) (q : Nat) (k : Int)
    (hq : q < 2^54) (hk : k ≤ 970) :
    JuliaLean.Float.F64.isfinite (JuliaLean.Float.F64.packRounded negative q k) = true := by
  by_cases hq0 : q = 0
  · simpa [JuliaLean.Float.F64.packRounded, hq0] using
      expAppendix_rawZero_finite negative
  let m := if q ≥ 2^53 then q / 2 else q
  let p := if q ≥ 2^53 then k + 1 else k
  have hm : m < 2^53 := by dsimp only [m]; split <;> omega
  have hp : p ≤ 971 := by dsimp only [p]; split <;> omega
  have he : ¬ p + 1075 ≥ 2047 := by omega
  have hqb : (q == 0) = false := by simp [hq0]
  simp only [JuliaLean.Float.F64.packRounded, hqb, Bool.false_eq_true, ite_false]
  change JuliaLean.Float.F64.isfinite
    (if p + 1075 ≥ 2047 then JuliaLean.Float.F64.inf negative
      else JuliaLean.Float.F64.ofBits ((if negative then 2^63 else 0) +
        (if m < 2^52 then m else (p + 1075).toNat * 2^52 + (m - 2^52)))) = true
  rw [if_neg he]
  apply expAppendix_rawWord_finite
  split <;> omega

private theorem expAppendix_roundRat_dyadic_finite (n : Int) (D : Nat) (zs : Bool)
    (hnBound : n.natAbs ≤ 2^D) :
    JuliaLean.Float.F64.isfinite (JuliaLean.Float.F64.roundRat n (2^D) zs) = true := by
  have hd : (2^D : Nat) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
  by_cases hn : n = 0
  · simpa [JuliaLean.Float.F64.roundRat, hd, hn] using
      expAppendix_rawZero_finite zs
  have ha : n.natAbs ≠ 0 := fun h => hn (Int.natAbs_eq_zero.mp h)
  have hp : 0 < 2^D := Nat.pow_pos (by decide)
  have hlt : n.natAbs < 2^(D+1) := by
    rw [Nat.pow_add]
    omega
  have hlog : n.natAbs.log2 ≤ D := by
    have hl := (Nat.log2_lt ha).mpr hlt
    omega
  let e := JuliaLean.Float.F64.floorLog2Rat n.natAbs (2^D)
  let k := max (e-52) (-1074)
  have he : e ≤ 0 := by
    dsimp only [e]
    rw [expAppendix_floorLog2_dyadic n.natAbs D ha]
    omega
  have hk : k ≤ 970 := by
    dsimp only [k]
    exact Int.max_le.mpr ⟨by omega, by omega⟩
  have hkBase : (n.natAbs.log2 : Int) - D - 52 ≤ k := by
    dsimp only [k, e]
    rw [expAppendix_floorLog2_dyadic n.natAbs D ha]
    exact Int.le_max_left _ _
  have hqBase := expAppendix_scaled53 n.natAbs D k hkBase
  have hq : JuliaLean.Float.F64.roundQuotient
      (if k ≥ 0 then (n.natAbs, 2^D * 2^k.toNat)
        else (n.natAbs * 2^(-k).toNat, 2^D)).1
      (if k ≥ 0 then (n.natAbs, 2^D * 2^k.toNat)
        else (n.natAbs * 2^(-k).toNat, 2^D)).2 < 2^54 := by
    by_cases hk0 : k ≥ 0
    · have h : n.natAbs / (2^D * 2^k.toNat) < 2^53 := by
        simpa only [hk0, ite_true] using hqBase
      simpa only [hk0, ite_true] using
        expAppendix_roundQ53 n.natAbs (2^D * 2^k.toNat) h
    · have h : (n.natAbs * 2^(-k).toNat) / 2^D < 2^53 := by
        simpa only [hk0, ite_false] using hqBase
      simpa only [hk0, ite_false] using
        expAppendix_roundQ53 (n.natAbs * 2^(-k).toNat) (2^D) h
  have hdb : ((2^D : Nat) == 0) = false := by simp [hd]
  have hnb : (n == 0) = false := by simp [hn]
  simp only [JuliaLean.Float.F64.roundRat, hdb, hnb,
    Bool.false_eq_true, ite_false]
  change JuliaLean.Float.F64.isfinite
    (if e ≥ 1024 then JuliaLean.Float.F64.inf (decide (n < 0))
      else if e < -1075 then JuliaLean.Float.F64.zero (decide (n < 0))
      else JuliaLean.Float.F64.packRounded (decide (n < 0))
        (JuliaLean.Float.F64.roundQuotient
          (if k ≥ 0 then (n.natAbs, 2^D * 2^k.toNat)
            else (n.natAbs * 2^(-k).toNat, 2^D)).1
          (if k ≥ 0 then (n.natAbs, 2^D * 2^k.toNat)
            else (n.natAbs * 2^(-k).toNat, 2^D)).2) k) = true
  rw [if_neg (show ¬ e ≥ 1024 by omega)]
  split
  · exact expAppendix_rawZero_finite _
  · exact expAppendix_pack64_finite _ _ _ hq hk

private theorem expAppendix_toD64_sign (x : F64) :
    JuliaLean.Float.F64.signbit (FP.toD x) = x.signbit := by
  unfold JuliaLean.Float.F64.signbit
  rw [expAppendix_toD64_bits] <;> rfl

private theorem expAppendix_ofD64_sign (x : JuliaLean.Float.F64) :
    (FP.ofD x : F64).signbit = JuliaLean.Float.F64.signbit x := by
  have hx : x.toNat < 2^64 := x.toFin.isLt
  change decide (2^63 ≤ (x.toNat % 2^64) % 2^64) = decide (2^63 ≤ x.toNat)
  simp only [Nat.mod_eq_of_lt hx]

private theorem expAppendix_ofD64_finite (x : JuliaLean.Float.F64) :
    (FP.ofD x : F64).isfinite = JuliaLean.Float.F64.isfinite x := by
  have hx : x.toNat < 2^64 := x.toFin.isLt
  change (((x.toNat % 2^64) % 2^64) / 2^52 % 2048 != 2047) =
    (x.toNat / 2^52 % 2048 != 2047)
  simp only [Nat.mod_eq_of_lt hx]

private theorem expAppendix_mul_small_positive (x y : F64)
    (hx : x.toBits % 2^63 ≤ 0x3f70000000000000)
    (hy : expAppendix_HornerVal y) :
    (FP.mul x y).isfinite = true ∧ (FP.mul x y).signbit = x.signbit := by
  obtain ⟨hxf, mx, Dx, hxr, hxb⟩ := expAppendix_raw_small_decode (FP.toD x)
    (by simpa only [expAppendix_toD64_bits] using hx)
  obtain ⟨hyf, hys, my, Dy, hyr, hmy, hyb⟩ :=
    expAppendix_raw_positive_decode (FP.toD y)
      (by simpa only [expAppendix_toD64_bits] using hy.1)
      (by simpa only [expAppendix_toD64_bits] using hy.2)
  obtain ⟨hxn, hxi⟩ := expAppendix_rawFinite_shape (FP.toD x) hxf
  obtain ⟨hyn, hyi⟩ := expAppendix_rawFinite_shape (FP.toD y) hyf
  let n : Int :=
    (if JuliaLean.Float.F64.signbit (FP.toD x) then -(mx : Int) else (mx : Int)) *
      (my : Int)
  have hprod : mx * my ≤ 2^(Dx+Dy) := by
    calc
      mx * my ≤ mx * (4 * 2^Dy) := Nat.mul_le_mul_left mx hyb
      _ = (4*mx) * 2^Dy := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ 2^Dx * 2^Dy := Nat.mul_le_mul_right (2^Dy) (by omega)
      _ = 2^(Dx+Dy) := by rw [Nat.pow_add]
  have hnbound : n.natAbs ≤ 2^(Dx+Dy) := by
    cases hs : JuliaLean.Float.F64.signbit (FP.toD x) <;>
      simpa [n, hs, Int.natAbs_mul] using hprod
  have hsprod :
      (if n = 0 then JuliaLean.Float.F64.signbit (FP.toD x) else decide (n < 0)) =
        JuliaLean.Float.F64.signbit (FP.toD x) := by
    cases hs : JuliaLean.Float.F64.signbit (FP.toD x)
    · have hn0 : 0 ≤ n := by
        dsimp only [n]
        simp only [hs, Bool.false_eq_true, ite_false]
        exact Int.mul_nonneg (by omega) (by omega)
      have hb : decide (n < 0) = false := decide_eq_false (by omega)
      simp [hs, hb]
    · by_cases hn0 : n = 0
      · simp [hn0, hs]
      · have hnn : n ≤ 0 := by
          dsimp only [n]
          simp only [hs, ite_true]
          exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        have hb : decide (n < 0) = true := decide_eq_true (by omega)
        simp [hn0, hs, hb]
  have hd : 2^Dx * 2^Dy = 2^(Dx+Dy) := by rw [Nat.pow_add]
  have hm : JuliaLean.Float.F64.mul (FP.toD x) (FP.toD y) =
      JuliaLean.Float.F64.roundRat n (2^(Dx+Dy))
        (JuliaLean.Float.F64.signbit (FP.toD x)) := by
    simp [JuliaLean.Float.F64.mul, hxn, hyn, hxi, hyi, hys, hxr, hyr, hd, n]
  have hfinite : JuliaLean.Float.F64.isfinite
      (JuliaLean.Float.F64.mul (FP.toD x) (FP.toD y)) = true := by
    rw [hm]
    exact expAppendix_roundRat_dyadic_finite n (Dx+Dy) _ hnbound
  have hsign : JuliaLean.Float.F64.signbit
      (JuliaLean.Float.F64.mul (FP.toD x) (FP.toD y)) =
        JuliaLean.Float.F64.signbit (FP.toD x) := by
    rw [hm]
    exact (expAppendix_roundRat_dyadic_shape n (Dx+Dy) _).2.trans hsprod
  change (FP.ofD (JuliaLean.Float.F64.mul (FP.toD x) (FP.toD y)) : F64).isfinite = true ∧
    (FP.ofD (JuliaLean.Float.F64.mul (FP.toD x) (FP.toD y)) : F64).signbit = x.signbit
  rw [expAppendix_ofD64_finite, expAppendix_ofD64_sign]
  exact ⟨hfinite, hsign.trans (expAppendix_toD64_sign x)⟩

private theorem expAppendix_reduced64_magnitude (x : F64)
    (h : FP.le (FP.abs x) (Fl.ofBits 0x3f70000000000000) = true) :
    x.toBits % 2^63 ≤ 0x3f70000000000000 := by
  have hs : (FP.abs x).signbit = false := by
    change decide (2^63 ≤ (FP.abs x).toBits) = false
    rw [expAbs64_bits]
    exact decide_eq_false (Nat.not_le_of_gt (Nat.mod_lt _ (by decide)))
  have hm := expLe_positive_right (FP.abs x) (Fl.ofBits 0x3f70000000000000)
    hs (by decide) (by decide) (by decide) h
  rw [expAbs64_bits] at hm
  exact hm

private theorem expAppendix_horner64_four (x c0 c1 c2 c3 : F64)
    (hx : x.toBits % 2^63 ≤ 0x3f70000000000000)
    (h0 : expAppendix_Coeff64 c0) (h1 : expAppendix_Coeff64 c1)
    (h2 : expAppendix_Coeff64 c2) (h3 : expAppendix_HornerVal c3) :
    expAppendix_HornerVal (FP.muladd x (FP.muladd x (FP.muladd x c3 c2) c1) c0) := by
  exact expAppendix_horner64_step x _ c0 hx
    (expAppendix_horner64_step x _ c1 hx
      (expAppendix_horner64_step x c3 c2 hx h3 h2) h1) h0

private theorem expAppendix_reduced64_kernel (b : ExpBase) (x : F64)
    (hx : x.toBits % 2^63 ≤ 0x3f70000000000000) :
    (expm1bKernel b x).isfinite = true ∧ (expm1bKernel b x).signbit = x.signbit := by
  cases b with
  | two =>
    exact expAppendix_mul_small_positive x _ hx
      (expAppendix_horner64_four x (FP.lit .f64 0x3fe62e42fefa39b9) (FP.lit .f64 0x3fcebfbdff82c58a) (FP.lit .f64 0x3fac6b090da323ac) (FP.lit .f64 0x3f83b2ab7edf14f2) hx
        (by unfold expAppendix_Coeff64 expAppendix_HornerVal; decide) (by unfold expAppendix_Coeff64 expAppendix_HornerVal; decide)
        (by unfold expAppendix_Coeff64 expAppendix_HornerVal; decide) (by unfold expAppendix_HornerVal; decide))
  | e =>
    exact expAppendix_mul_small_positive x _ hx
      (expAppendix_horner64_four x (FP.lit .f64 0x3fefffffffffffb1) (FP.lit .f64 0x3fdffffffffffffb) (FP.lit .f64 0x3fc555557e55efed) (FP.lit .f64 0x3fa5555565bbf98f) hx
        (by unfold expAppendix_Coeff64 expAppendix_HornerVal; decide) (by unfold expAppendix_Coeff64 expAppendix_HornerVal; decide)
        (by unfold expAppendix_Coeff64 expAppendix_HornerVal; decide) (by unfold expAppendix_HornerVal; decide))
  | ten =>
    exact expAppendix_mul_small_positive x _ hx
      (expAppendix_horner64_four x (FP.lit .f64 0x40026bb1bbb554e8) (FP.lit .f64 0x40053524c73cea65) (FP.lit .f64 0x40004705b127214d) (FP.lit .f64 0x3ff2bd761865db6c) hx
        (by unfold expAppendix_Coeff64 expAppendix_HornerVal; decide) (by unfold expAppendix_Coeff64 expAppendix_HornerVal; decide)
        (by unfold expAppendix_Coeff64 expAppendix_HornerVal; decide) (by unfold expAppendix_HornerVal; decide))

theorem ReducedKernel64SignReasonable_proven : ReducedKernel64SignReasonable := by
  intro b x _ _ hx
  exact expAppendix_reduced64_kernel b x (expAppendix_reduced64_magnitude x hx)

theorem ReducedKernel64Sign_proven : ReducedKernel64Sign := by
  intro b x _ hx
  exact expAppendix_reduced64_kernel b x (expAppendix_reduced64_magnitude x hx)

private theorem expAppendix_single_low_rat (x : F32)
    (hf : x.isfinite = true) (he : x.expField ≤ 129) :
    let m := x.frac + if x.expField == 0 then 0 else 2^23
    let p : Int := if x.expField == 0 then -149 else (x.expField : Int) - 150
    x.toRat =
      (if x.signbit then -(m : Int) else (m : Int), 2^(-p).toNat) := by
  let e := x.expField
  let m := x.frac + if e == 0 then 0 else 2^23
  let p : Int := if e == 0 then -149 else (e : Int) - 150
  change x.toRat = (if x.signbit then -(m : Int) else (m : Int), 2^(-p).toNat)
  have hp : p < 0 := by
    dsimp only [p]
    change e ≤ 129 at he
    split <;> omega
  have hscale :
      (if e == 0 then (1 : Int) - 127 - 23 else (e : Int) - 127 - 23) = p := by
    by_cases he0 : e = 0 <;> simp [p, he0] <;> omega
  simp only [Fl.toRat, hf, Bool.not_true, Bool.false_eq_true, ite_false]
  change
    (if (if e == 0 then (1 : Int) - 127 - 23 else (e : Int) - 127 - 23) ≥ 0 then
      ((if x.signbit then -(m : Int) else (m : Int)) *
        (2^(if e == 0 then (1 : Int) - 127 - 23 else (e : Int) - 127 - 23).toNat : Nat), 1)
    else (if x.signbit then -(m : Int) else (m : Int),
      2^(-(if e == 0 then (1 : Int) - 127 - 23 else (e : Int) - 127 - 23)).toNat)) = _
  rw [hscale, if_neg (show ¬ p ≥ 0 by omega)]

private theorem expAppendix_single_small_decode (x : F32)
    (hx : x.magnitude ≤ 0x3b800000) :
    x.isfinite = true ∧ ∃ m D : Nat,
      x.toRat = (if x.signbit then -(m : Int) else (m : Int), 2^D) ∧
        128*m ≤ 2^D := by
  change x.toBits % 2^31 ≤ 0x3b800000 at hx
  let e := x.expField
  have he : e ≤ 119 := by
    change x.toBits / 2^23 % 256 ≤ 119
    omega
  have hf : x.isfinite = true := by
    have hne : e ≠ 255 := by omega
    change (e != 255) = true
    simp [hne]
  let m := x.frac + if e == 0 then 0 else 2^23
  let p : Int := if e == 0 then -149 else (e : Int) - 150
  let D := (-p).toNat
  have hfrac : x.frac < 2^23 := Nat.mod_lt _ (by decide)
  have hm : m < 2^24 := by dsimp only [m]; split <;> omega
  have hp : p ≤ -31 := by dsimp only [p]; split <;> omega
  have hD : 31 ≤ D := by dsimp only [D]; omega
  have hpow : 2^31 ≤ 2^D := expAppendix_pow2_mono hD
  have hbound : 128*m ≤ 2^D := by omega
  refine ⟨hf, m, D, ?_, hbound⟩
  exact expAppendix_single_low_rat x hf (by change e ≤ 129; omega)
-- The upper word is the exact encoding of 4 / 2^j. Each coefficient
-- has enough margin from zero to keep the next fused sum positive.
private def exp32HornerWord (j : Nat) (x : F32) : Prop :=
  0 < x.toBits ∧ x.toBits ≤ (129-j)*2^23

private theorem exp32WordDecode (j : Nat) (hj : j ≤ 18) (x : F32)
    (hx : exp32HornerWord j x) : x.isfinite = true ∧ x.signbit = false ∧
    x.iszero = false ∧ ∃ D : Nat, x.toRat.2 = 2^D ∧ 0 ≤ x.toRat.1 ∧
      (2^j : Nat) * x.toRat.1 ≤ 4 * (2^D : Nat) := by
  rcases hx with ⟨h0, hw⟩
  have hsmall : x.toBits < 2^31 := by omega
  have he : x.expField ≤ 129-j := by
    change x.toBits / 2^23 % 256 ≤ 129-j
    omega
  have hf : x.isfinite = true := by
    change (x.expField != 255) = true
    simp [show x.expField ≠ 255 by omega]
  have hs : x.signbit = false := by
    change decide (2^31 ≤ x.toBits) = false
    exact decide_eq_false (by omega)
  have hz : x.iszero = false := by
    change (x.toBits % 2^31 == 0) = false
    simp [Nat.mod_eq_of_lt hsmall, Nat.ne_of_gt h0]
  let m := x.frac + if x.expField == 0 then 0 else 2^23
  let p : Int := if x.expField == 0 then -149 else (x.expField : Int) - 150
  let D := (-p).toNat
  have hr : x.toRat = ((m : Int), 2^D) := by
    simpa only [hs, Bool.false_eq_true, ite_false] using
      expAppendix_single_low_rat x hf (by omega)
  have hfrac : x.frac < 2^23 := Nat.mod_lt _ (by decide)
  have hm : m < 2^24 := by dsimp only [m]; split <;> omega
  have hb : 2^j * m ≤ 4 * 2^D := by
    by_cases heq : x.expField = 129 - j
    · have he0 : (x.expField == 0) = false := by simp [show x.expField ≠ 0 by omega]
      have hfrac0 : x.frac = 0 := by
        change x.toBits % 2^23 = 0
        change x.toBits / 2^23 % 256 = 129 - j at heq
        omega
      have hD : D = j + 21 := by
        simp only [D, p, he0, Bool.false_eq_true, ite_false]
        omega
      simp only [m, hfrac0, he0, Bool.false_eq_true, ite_false, Nat.zero_add, hD]
      rw [Nat.pow_add]
      calc
        2^j * 2^23 = 2^j * (4 * 2^21) := rfl
        _ = 4 * (2^j * 2^21) := Nat.mul_left_comm ..
        _ ≤ _ := Nat.le_refl _
    · have hD : j + 22 ≤ D := by
        dsimp only [D, p]
        split <;> omega
      calc
        2^j * m ≤ 2^j * 2^24 := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * 2^(j+22) := by
          rw [Nat.pow_add]
          exact (Nat.mul_left_comm (2^j) 4 (2^22))
        _ ≤ 4 * 2^D := Nat.mul_le_mul_left _ (expAppendix_pow2_mono hD)
  refine ⟨hf, hs, hz, D, congrArg Prod.snd hr, ?_, ?_⟩
  · rw [hr]
    omega
  · rw [hr]
    change ((2^j : Nat) : Int)*(m : Int) ≤ 4*((2^D : Nat) : Int)
    exact_mod_cast hb

private theorem exp32PackBits (q : Nat) (k : Int) (hqlo : 2^23 ≤ q)
    (hqhi : q ≤ 2^24) (hkhi : k ≤ -22) :
    (Fl.packRounded false q k : F32) = Fl.ofBits
      (if q ≥ 2^24 then (k+151).toNat * 2^23
       else (k+150).toNat * 2^23 + (q-2^23)) := by
  have hq0 : (q == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp only [Fl.packRounded, hq0, Bool.false_eq_true, ite_false, Nat.zero_add,
    show FTy.f32.fmt.sb = 23 by rfl, show FTy.f32.fmt.bias = 127 by rfl,
    show FTy.f32.fmt.emax = 255 by rfl]
  change (if (if q ≥ 2^24 then k+1 else k) + 127 + 23 ≥ 255 then Fl.inf false else
    Fl.ofBits (if (if q ≥ 2^24 then q/2 else q) < 2^23 then
      if q ≥ 2^24 then q/2 else q
      else ((if q ≥ 2^24 then k+1 else k)+127+23).toNat*2^23 +
        ((if q ≥ 2^24 then q/2 else q)-2^23))) = _
  by_cases hc : q ≥ 2^24
  · have he : k+1+127+23 = k+151 := by omega
    have hf : ¬ k+151 ≥ 255 := by omega
    have hq : q/2 = 2^23 := by omega
    rw [if_pos hc, he, if_neg hf, if_pos hc, hq, if_neg (Nat.lt_irrefl _)]
    rw [Nat.sub_self, Nat.add_zero, if_pos hc]
  · have he : k+127+23 = k+150 := by omega
    have hf : ¬ k+150 ≥ 255 := by omega
    simp only [hc, ite_false, he, if_neg hf, if_neg (Nat.not_lt.mpr hqlo)]

private theorem exp32PackWord (j : Nat) (hj : j ≤ 18) (q : Nat) (k : Int)
    (hqlo : 2^23 ≤ q) (hqhi : q ≤ 2^24) (hklo : -43 ≤ k)
    (hkhi : k + (j : Int) ≤ -22) : exp32HornerWord j (Fl.packRounded false q k) := by
  rw [exp32PackBits q k hqlo hqhi (by omega)]
  apply show ∀ w : Nat, (0 < w ∧ w ≤ (129-j)*2^23) → exp32HornerWord j (Fl.ofBits w) from ?_
  · split <;> omega
  · intro w hw
    change 0 < w % 2^32 ∧ w % 2^32 ≤ _
    rwa [Nat.mod_eq_of_lt (show w < 2^32 by omega)]

private theorem exp32RoundWord (j : Nat) (hj : j ≤ 18) (a D : Nat)
    (ha : 0 < a) (hlo : 2^D ≤ 1048576*a) (hhi : a*2^j < 2^(D+2)) :
    exp32HornerWord j (Fl.roundRat (a : Int) (2^D) false) := by
  let e : Int := (a.log2 : Int) - D
  let k : Int := e-23
  have hane : a ≠ 0 := Nat.ne_of_gt ha
  have hloglo := Nat.log2_self_le hane
  have hloghi : a < 2^(a.log2+1) := Nat.lt_log2_self
  have helo : -20 ≤ e := by
    by_cases h : -20 ≤ e
    · exact h
    · have hexp : a.log2+21 ≤ D := by dsimp only [e] at h; omega
      have hm := Nat.mul_lt_mul_of_pos_right hloghi (by decide : 0 < 1048576)
      have hp : 2^(a.log2+1) * 1048576 = 2^(a.log2+21) := by
        change 2^(a.log2+1) * 2^20 = _
        rw [← Nat.pow_add]
      rw [hp] at hm
      have hpow := expAppendix_pow2_mono hexp
      omega
  have ha2 : (2:Nat)^a.log2 * 2^j ≤ a*2^j := Nat.mul_le_mul_right _ hloglo
  rw [← Nat.pow_add] at ha2
  have hexp : a.log2+j < D+2 := by
    by_cases h : a.log2+j < D+2
    · exact h
    · have hp := expAppendix_pow2_mono (show D+2 ≤ a.log2+j by omega)
      omega
  have hklo : -43 ≤ k := by dsimp only [k]; omega
  have hkhi : k + (j : Int) ≤ -22 := by dsimp only [k, e]; omega
  have hk0 : ¬ k ≥ 0 := by omega
  have hkmax : max (e-23) (-149) = k := by
    dsimp only [k]
    exact Int.max_eq_left (by omega)
  let q := Fl.roundQuotient (a * 2^(-k).toNat) (2^D)
  have hexpLo : a.log2+(-k).toNat = D+23 := by
    dsimp only [k, e]
    omega
  have hexpHi : a.log2+1+(-k).toNat = D+24 := by omega
  have hscaledLo : 2^23 ≤ (a * 2^(-k).toNat) / 2^D := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
    have hm := Nat.mul_le_mul_right (2^(-k).toNat) hloglo
    rw [← Nat.pow_add, hexpLo, Nat.pow_add] at hm
    simpa only [Nat.mul_comm (2^D) (2^23)] using hm
  have hscaledHi : (a * 2^(-k).toNat) / 2^D < 2^24 := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    have hm : a * 2^(-k).toNat < 2^(a.log2+1) * 2^(-k).toNat :=
      Nat.mul_lt_mul_of_pos_right hloghi (Nat.pow_pos (by decide))
    rw [← Nat.pow_add, hexpHi, Nat.pow_add] at hm
    simpa only [Nat.mul_comm (2^D) (2^24)] using hm
  have hqlo : 2^23 ≤ q := by
    have hb := expAppendix_roundQ_bounds (a * 2^(-k).toNat) (2^D)
    change (a * 2^(-k).toNat) / 2^D ≤ q ∧
      q ≤ (a * 2^(-k).toNat) / 2^D+1 at hb
    omega
  have hqhi : q ≤ 2^24 := by
    have hb := expAppendix_roundQ_bounds (a * 2^(-k).toNat) (2^D)
    change (a * 2^(-k).toNat) / 2^D ≤ q ∧
      q ≤ (a * 2^(-k).toNat) / 2^D+1 at hb
    omega
  have hfloor : Fl.floorLog2Rat a (2^D) = e := expAppendix_floorLog2_dyadic a D hane
  have hr : (Fl.roundRat (a : Int) (2^D) false : F32) = Fl.packRounded false q k := by
    have hd : (2^D : Nat) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
    have hdb : ((2^D : Nat) == 0) = false := by simp [hd]
    have hnb : ((a : Int) == 0) = false := by simp [hane]
    have hneg : decide ((a : Int) < 0) = false := decide_eq_false (by omega)
    have heHigh : ¬ e ≥ 128 := by omega
    have heLow : ¬ e < -151 := by omega
    simp only [Fl.roundRat, hdb, hnb, hneg, Bool.false_eq_true, ite_false,
      Int.natAbs_natCast, hfloor]
    change (if e ≥ 128 then Fl.inf false
      else if e < -151 then Fl.zero false
      else Fl.packRounded false
        (Fl.roundQuotient
          (if max (e-23) (-149) ≥ 0 then (a, 2^D * 2^(max (e-23) (-149)).toNat)
            else (a * 2^(-(max (e-23) (-149))).toNat, 2^D)).1
          (if max (e-23) (-149) ≥ 0 then (a, 2^D * 2^(max (e-23) (-149)).toNat)
            else (a * 2^(-(max (e-23) (-149))).toNat, 2^D)).2)
        (max (e-23) (-149)) : F32) = _
    rw [if_neg heHigh, if_neg heLow, hkmax, if_neg hk0]
  rw [hr]
  exact exp32PackWord j hj q k hqlo hqhi hklo hkhi

private theorem expAppendix_single_denominator (z : F32) (hz : z.isfinite = true) :
    ∃ D : Nat, z.toRat.2 = 2^D := by
  simp only [Fl.toRat, hz, Bool.not_true, Bool.false_eq_true, ite_false]
  split <;> split
  · exact ⟨0, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨_, rfl⟩

private theorem expAppendix_int_pow2_pos (D : Nat) : (0 : Int) < (2^D : Nat) := by
  have := Nat.pow_pos (n := D) (by decide : 0 < 2)
  omega

private theorem expAppendix_single_positive_order (v : F32)
    (hf : v.isfinite = true) (hs : v.signbit = false) (hz : v.iszero = false) :
    FP.lt (FP.zero .f32) v = true := by
  have he : v.expField ≠ 255 := by
    change (v.expField != 255) = true at hf
    exact bne_iff_ne.mp hf
  have hn : v.isnan = false := by
    change (v.expField == 255 && v.frac != 0) = false
    simp [he]
  have hb : 0 < v.toBits := by
    have hnz : v.toBits ≠ 0 := by
      intro hb
      change (v.toBits % 2^31 == 0) = false at hz
      simp [hb] at hz
    omega
  have hzn : (FP.zero .f32).isnan = false := by decide
  have hzs : (FP.zero .f32).signbit = false := by decide
  have hzb : (FP.zero .f32).toBits = 0 := by decide
  simp [FP.lt, Fl.lt, hzn, hn, hz, hzs, hs, hzb, hb]

private theorem expAppendix_horner32_fma_nonzero (x y z : F32)
    (hxf : x.isfinite = true) (hyf : y.isfinite = true) (hzf : z.isfinite = true)
    (Dx Dy Dz : Nat) (hDx : x.toRat.2 = 2^Dx) (hDy : y.toRat.2 = 2^Dy)
    (hDz : z.toRat.2 = 2^Dz)
    (hn : x.toRat.1*y.toRat.1*(2^Dz : Nat) +
      z.toRat.1*((2^Dx * 2^Dy : Nat) : Int) ≠ 0) :
    FP.fma x y z =
      Fl.roundRat (x.toRat.1*y.toRat.1*(2^Dz : Nat) +
        z.toRat.1*((2^Dx * 2^Dy : Nat) : Int)) (2^(Dx+Dy+Dz)) false := by
  have hT : FTy.f32 ≠ .f64 := by decide
  have hnb : ((x.toRat.1*y.toRat.1*(2^Dz : Nat) +
      z.toRat.1*((2^Dx * 2^Dy : Nat) : Int)) == 0) = false := beq_eq_false_iff_ne.mpr hn
  have hd : 2^Dx * 2^Dy * 2^Dz = 2^(Dx+Dy+Dz) := by rw [Nat.pow_add, Nat.pow_add]
  simp only [FP.fma, hT, ite_false, hxf, hyf, hzf, Bool.true_and,
    hDx, hDy, hDz, hnb, Bool.false_eq_true, ite_true, hd]

private theorem expAppendix_abs32_bits (x : F32) :
    (FP.abs x).toBits = x.magnitude := by
  change (x.toBits % 2^31) % 2^32 = x.toBits % 2^31
  exact Nat.mod_eq_of_lt (by
    have := Nat.mod_lt x.toBits (by decide : 0 < 2^31)
    omega)

private theorem expAppendix_le32_positive_right (x y : F32)
    (xs : x.signbit = false) (ys : y.signbit = false)
    (yz : y.iszero = false) (yn : y.isnan = false)
    (h : FP.le x y = true) : x.toBits ≤ y.toBits := by
  change Fl.le x y = true at h
  cases hx : x.isnan <;> simp [Fl.le, Fl.lt, Fl.eq, xs, ys, yz, yn, hx] at h
  omega

private theorem expAppendix_reduced32_magnitude (x : F32)
    (h : FP.le (FP.abs x) (Fl.ofBits 0x3b800000) = true) :
    x.magnitude ≤ 0x3b800000 := by
  have hs : (FP.abs x).signbit = false := by
    change decide (2^31 ≤ (FP.abs x).toBits) = false
    rw [expAppendix_abs32_bits]
    exact decide_eq_false (Nat.not_le_of_gt (Nat.mod_lt _ (by decide)))
  have hm := expAppendix_le32_positive_right (FP.abs x) (Fl.ofBits 0x3b800000)
    hs (by decide) (by decide) (by decide) h
  rw [expAppendix_abs32_bits] at hm
  exact hm

private theorem exp32Numerator (x y z dx dy dz U V : Int)
    (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz) (hU : 0 < U) (hV : 0 < V)
    (hxlo : -dx ≤ 128*x) (hxhi : 128*x ≤ dx)
    (hylo : 0 ≤ y) (hyhi : U*y ≤ 4*dy)
    (hzlo : (U+32768)*dz ≤ (1048576*U)*z)
    (hzhi : (32*U*V)*z < (128*U-V)*dz) :
    let n := x*y*dz + z*(dx*dy)
    let d := dx*dy*dz
    0 < n ∧ d ≤ 1048576*n ∧ n*V < 4*d := by
  let l := x*y*dz
  let r := z*(dx*dy)
  let d := dx*dy*dz
  have hP : 0 ≤ dx*dz := Int.mul_nonneg (by omega) (by omega)
  have hYZ : 0 ≤ (U*y)*dz := Int.mul_nonneg (Int.mul_nonneg (by omega) hylo) (by omega)
  have hDy : (U*y)*(dx*dz) ≤ (4*dy)*(dx*dz) :=
    Int.mul_le_mul_of_nonneg_right hyhi hP
  have hDy' : dx*((U*y)*dz) ≤ 4*d := by
    simpa only [d, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using hDy
  have hxL : -(dx*((U*y)*dz)) ≤ 128*(U*l) := by
    have h := Int.mul_le_mul_of_nonneg_right hxlo hYZ
    rw [Int.neg_mul] at h
    simpa only [l, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h
  have hxU : 128*(U*l) ≤ dx*((U*y)*dz) := by
    have h := Int.mul_le_mul_of_nonneg_right hxhi hYZ
    simpa only [l, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h
  have hdxy : 0 < dx*dy := Int.mul_pos hdx hdy
  have hd : 0 < d := Int.mul_pos hdxy hdz
  have hzL : (U+32768)*d ≤ (1048576*U)*r := by
    have h := Int.mul_le_mul_of_nonneg_right hzlo (show 0 ≤ dx*dy by omega)
    simpa only [r, d, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h
  have hzU : (32*U*V)*r < (128*U-V)*d := by
    have h := Int.mul_lt_mul_of_pos_right hzhi hdxy
    simpa only [r, d, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h
  have hlo : U*d ≤ U*(1048576*(l+r)) := by
    have hL : -32768*d ≤ 1048576*(U*l) := by omega
    have hr : (1048576*U)*r = 1048576*(U*r) := Int.mul_assoc ..
    have h : U*d ≤ 1048576*(U*l) + 1048576*(U*r) := by
      rw [hr, Int.add_mul] at hzL
      omega
    calc
      U*d ≤ 1048576*(U*l) + 1048576*(U*r) := h
      _ = 1048576*(U*l + U*r) := (Int.mul_add ..).symm
      _ = U*(1048576*(l+r)) := by rw [← Int.mul_add]; ac_rfl
  have hbLo := Int.le_of_mul_le_mul_left hlo hU
  have hbHi : (l+r)*V < 4*d := by
    have h1 : 32*(U*l) ≤ d := by omega
    have h2 : (32*U)*(V*l) ≤ V*d := by
      have h := Int.mul_le_mul_of_nonneg_left h1 (show 0 ≤ V by omega)
      simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h
    have h3 : (32*U)*(V*r) < (32*U)*(4*d)-V*d := by
      have hm : (32*U*V)*r = (32*U)*(V*r) := by ac_rfl
      have hd' : (128*U)*d = (32*U)*(4*d) := by
        change ((32*4)*U)*d = (32*U)*(4*d)
        ac_rfl
      rwa [hm, Int.sub_mul, hd'] at hzU
    have h4 : (32*U)*(V*(l+r)) < (32*U)*(4*d) := by
      rw [Int.mul_add V, Int.mul_add (32*U)]
      omega
    have h5 := Int.lt_of_mul_lt_mul_left h4 (show 0 ≤ 32*U by omega)
    simpa only [Int.mul_comm V (l+r)] using h5
  exact ⟨by omega, hbLo, hbHi⟩

private def exp32CoeffMargin (j k : Nat) (z : F32) : Prop :=
  z.isfinite = true ∧
  (((2:Nat)^j : Int)+32768)*(z.toRat.2 : Int) ≤ (1048576*((2:Nat)^j : Int))*z.toRat.1 ∧
  (32*((2:Nat)^j : Int)*((2:Nat)^k : Int))*z.toRat.1 <
    (128*((2:Nat)^j : Int)-((2:Nat)^k : Int))*(z.toRat.2 : Int)

private theorem exp32HornerStep (j k : Nat) (hj : j ≤ 18) (hk : k ≤ 18) (x y z : F32)
    (hx : x.magnitude ≤ 0x3b800000) (hy : exp32HornerWord j y) (hz : exp32CoeffMargin j k z) :
    exp32HornerWord k (FP.muladd x y z) := by
  obtain ⟨hxf, mx, Dx, hxr, hxb⟩ := expAppendix_single_small_decode x hx
  obtain ⟨hyf, _, _, Dy, hDy, hylo, hyhi⟩ := exp32WordDecode j hj y hy
  obtain ⟨Dz, hDz⟩ := expAppendix_single_denominator z hz.1
  have hDx : x.toRat.2 = 2^Dx := congrArg Prod.snd hxr
  have hxlo : -((2^Dx : Nat) : Int) ≤ 128*x.toRat.1 := by
    rw [hxr]
    cases x.signbit <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hxhi : 128*x.toRat.1 ≤ ((2^Dx : Nat) : Int) := by
    rw [hxr]
    cases x.signbit <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  let n := x.toRat.1*y.toRat.1*(2^Dz : Nat) + z.toRat.1*((2^Dx * 2^Dy : Nat) : Int)
  have hd : 2^Dx * 2^Dy * 2^Dz = 2^(Dx+Dy+Dz) := by simp only [Nat.pow_add]
  have hb := exp32Numerator x.toRat.1 y.toRat.1 z.toRat.1
    (2^Dx : Nat) (2^Dy : Nat) (2^Dz : Nat) (2^j : Nat) (2^k : Nat)
    (expAppendix_int_pow2_pos Dx) (expAppendix_int_pow2_pos Dy) (expAppendix_int_pow2_pos Dz)
    (expAppendix_int_pow2_pos j) (expAppendix_int_pow2_pos k) hxlo hxhi hylo hyhi
    (by simpa only [hDz, Int.natCast_pow] using hz.2.1)
    (by simpa only [hDz, Int.natCast_pow] using hz.2.2)
  dsimp only at hb
  rw [← Int.natCast_mul, ← Int.natCast_mul, hd] at hb
  change 0 < n ∧ ((2^(Dx+Dy+Dz) : Nat) : Int) ≤ 1048576*n ∧
    n * (2^k : Nat) < 4*((2^(Dx+Dy+Dz) : Nat) : Int) at hb
  have hn : n ≠ 0 := by omega
  let a := n.toNat
  have haI : (a : Int) = n := Int.toNat_of_nonneg (by omega)
  have ha : 0 < a := by omega
  have hLo : 2^(Dx+Dy+Dz) ≤ 1048576*a := by omega
  have hHi : a*2^k < 2^(Dx+Dy+Dz+2) := by
    have h := hb.2.2
    rw [← haI, ← Int.natCast_mul, show (4:Int) = ((2^2:Nat):Int) by rfl,
      ← Int.natCast_mul, ← Nat.pow_add, Nat.add_comm 2 (Dx+Dy+Dz)] at h
    exact Int.ofNat_lt.mp h
  change exp32HornerWord k (FP.fma x y z)
  rw [expAppendix_horner32_fma_nonzero x y z hxf hyf hz.1 Dx Dy Dz hDx hDy hDz hn]
  change exp32HornerWord k (Fl.roundRat n (2^(Dx+Dy+Dz)) false)
  rw [← haI]
  exact exp32RoundWord k hk a (Dx+Dy+Dz) ha hLo hHi

private theorem exp32WordPositive (x : F32) (hx : exp32HornerWord 1 x) :
    x.isfinite = true ∧ FP.lt (FP.zero .f32) x = true := by
  obtain ⟨hf, hs, hz, _⟩ := exp32WordDecode 1 (by decide) x hx
  exact ⟨hf, expAppendix_single_positive_order x hf hs hz⟩

private theorem expAppendix_reduced32_kernel (b : ExpBase) (x : F32)
    (hx : x.magnitude ≤ 0x3b800000) :
    (expbKernel32 b x).isfinite = true ∧ FP.lt (FP.zero .f32) (expbKernel32 b x) = true := by
  cases b with
  | two =>
    exact exp32WordPositive _ (
      exp32HornerStep 2 1 (by decide) (by decide) x _ (FP.lit .f32 0x3f800000) hx (
        exp32HornerStep 4 2 (by decide) (by decide) x _ (FP.lit .f32 0x3f317218) hx (
          exp32HornerStep 6 4 (by decide) (by decide) x _ (FP.lit .f32 0x3e75fdf0) hx (
            exp32HornerStep 8 6 (by decide) (by decide) x _ (FP.lit .f32 0x3d635847) hx (
              exp32HornerStep 11 8 (by decide) (by decide) x _ (FP.lit .f32 0x3c1d94ec) hx (
                exp32HornerStep 14 11 (by decide) (by decide) x _ (FP.lit .f32 0x3aaec38b) hx (
                  exp32HornerStep 17 14 (by decide) (by decide) x _ (FP.lit .f32 0x3922363f) hx (show exp32HornerWord 17 (FP.lit .f32 0x37807bdb) by unfold exp32HornerWord; decide)
                  (by unfold exp32CoeffMargin; decide))
                (by unfold exp32CoeffMargin; decide))
              (by unfold exp32CoeffMargin; decide))
            (by unfold exp32CoeffMargin; decide))
          (by unfold exp32CoeffMargin; decide))
        (by unfold exp32CoeffMargin; decide))
      (by unfold exp32CoeffMargin; decide))
  | e =>
    exact exp32WordPositive _ (
      exp32HornerStep 1 1 (by decide) (by decide) x _ (FP.lit .f32 0x3f800000) hx (
        exp32HornerStep 2 1 (by decide) (by decide) x _ (FP.lit .f32 0x3f800000) hx (
          exp32HornerStep 4 2 (by decide) (by decide) x _ (FP.lit .f32 0x3f000000) hx (
            exp32HornerStep 6 4 (by decide) (by decide) x _ (FP.lit .f32 0x3e2aaaab) hx (
              exp32HornerStep 8 6 (by decide) (by decide) x _ (FP.lit .f32 0x3d2aaa32) hx (
                exp32HornerStep 11 8 (by decide) (by decide) x _ (FP.lit .f32 0x3c08882e) hx (
                  exp32HornerStep 14 11 (by decide) (by decide) x _ (FP.lit .f32 0x3ab6d3ab) hx (show exp32HornerWord 14 (FP.lit .f32 0x3950eb8a) by unfold exp32HornerWord; decide)
                  (by unfold exp32CoeffMargin; decide))
                (by unfold exp32CoeffMargin; decide))
              (by unfold exp32CoeffMargin; decide))
            (by unfold exp32CoeffMargin; decide))
          (by unfold exp32CoeffMargin; decide))
        (by unfold exp32CoeffMargin; decide))
      (by unfold exp32CoeffMargin; decide))
  | ten =>
    exact exp32WordPositive _ (
      exp32HornerStep 0 1 (by decide) (by decide) x _ (FP.lit .f32 0x3f800000) hx (
        exp32HornerStep 0 0 (by decide) (by decide) x _ (FP.lit .f32 0x40135d8e) hx (
          exp32HornerStep 0 0 (by decide) (by decide) x _ (FP.lit .f32 0x4029a926) hx (
            exp32HornerStep 1 0 (by decide) (by decide) x _ (FP.lit .f32 0x4002382d) hx (
              exp32HornerStep 2 1 (by decide) (by decide) x _ (FP.lit .f32 0x3f95eb47) hx (
                exp32HornerStep 4 2 (by decide) (by decide) x _ (FP.lit .f32 0x3f0a14a4) hx (
                  exp32HornerStep 5 4 (by decide) (by decide) x _ (FP.lit .f32 0x3e54dfee) hx (show exp32HornerWord 5 (FP.lit .f32 0x3d8c0798) by unfold exp32HornerWord; decide)
                  (by unfold exp32CoeffMargin; decide))
                (by unfold exp32CoeffMargin; decide))
              (by unfold exp32CoeffMargin; decide))
            (by unfold exp32CoeffMargin; decide))
          (by unfold exp32CoeffMargin; decide))
        (by unfold exp32CoeffMargin; decide))
      (by unfold exp32CoeffMargin; decide))

theorem ReducedKernel32RangeReasonable_proven : ReducedKernel32RangeReasonable := by
  intro b x _ _ hx
  exact expAppendix_reduced32_kernel b x (expAppendix_reduced32_magnitude x hx)

theorem ReducedKernel32Range_proven : ReducedKernel32Range := by
  intro b x _ hx
  exact expAppendix_reduced32_kernel b x (expAppendix_reduced32_magnitude x hx)

theorem expm1Small64With_zero (haveFma : FTy → Bool) (s : Bool) :
    expm1Small64With haveFma (FP.zero .f64 s) = FP.zero .f64 s := by
  change expm1Small64With (fun _ => haveFma .f64) (FP.zero .f64 s) = _
  cases s <;> cases (haveFma .f64) <;> decide +kernel

theorem Expm1Small64Sign_proven : Expm1Small64Sign :=
  Expm1Small64.small_sign

theorem Expm1Small64SignReasonable_proven : Expm1Small64SignReasonable :=
  Expm1Small64SignReasonable_weaken Expm1Small64Sign_proven

theorem expm1Small32With_zero (haveFma : FTy → Bool) (s : Bool) :
    expm1Small32With haveFma (FP.zero .f32 s) = FP.zero .f32 s := by
  change expm1Small32With (fun _ => haveFma .f32) (FP.zero .f32 s) = _
  cases s <;> cases (haveFma .f32) <;> decide +kernel

theorem Expm1Small32Sign_proven : Expm1Small32Sign :=
  Expm1Small32.small_sign

theorem Expm1Small32SignReasonable_proven : Expm1Small32SignReasonable :=
  Expm1Small32SignReasonable_weaken Expm1Small32Sign_proven

theorem expm1_32With_range_outside (haveFma : FTy → Bool) (x : F32)
    (h : FP.lt expm1Limits.max32 x = true ∨ FP.lt x expm1Limits.min32 = true) :
    (expm1_32With haveFma x).isnan = false ∧
      FP.le (FP.ofInt .f32 (-1)) (expm1_32With haveFma x) = true := by
  by_cases hh : FP.lt expm1Limits.max32 x = true
  · simpa only [expm1_32With, hh, ite_true] using
      (show (FP.inf .f32).isnan = false ∧ FP.le (FP.ofInt .f32 (-1)) (FP.inf .f32) = true by decide)
  · have hl := h.resolve_left hh
    simp only [expm1_32With, ite_eq_right hh, ite_eq_left hl]
    decide

theorem Expm132Range_proven : Expm132Range := by
  intro haveFma x hn
  by_cases hhi : FP.lt expm1Limits.max32 x = true
  · exact expm1_32With_range_outside haveFma x (Or.inl hhi)
  by_cases hlo : FP.lt x expm1Limits.min32 = true
  · exact expm1_32With_range_outside haveFma x (Or.inr hlo)
  have hhi' := Bool.eq_false_iff.mpr hhi
  have hlo' := Bool.eq_false_iff.mpr hlo
  unfold expm1_32With
  simp only [hhi', hlo', Bool.false_eq_true, ite_false]
  split
  · rename_i h
    have h' : FP.le (Fl.ofBits 0xbe934b11) x = true ∧ FP.le x (Fl.ofBits 0x3e647fbe) = true :=
      Bool.and_eq_true_iff.mp h
    exact Expm1Small32.small_range haveFma x h'.1 h'.2
  · exact Expm1Range32.reduced_range x hn hlo' hhi'

theorem Expm132RangeReasonable_proven : Expm132RangeReasonable :=
  Expm132RangeReasonable_weaken Expm132Range_proven

private theorem expm164_abs_le_min (x : F64) :
    FP.le (FP.abs x) expm1Limits.min64 = false := by
  have ha : (FP.abs x).signbit = false := by
    change decide (0x8000000000000000 ≤ (FP.abs x).toBits) = false
    rw [expAbs64_bits]
    exact decide_eq_false (Nat.not_le_of_gt (Nat.mod_lt _ (by decide)))
  have hb : (FP.abs x).toBits ≠ expm1Limits.min64.toBits := by
    rw [expAbs64_bits]
    have hh := Nat.mod_lt x.toBits (by decide : 0 < 0x8000000000000000)
    have hm : 0x8000000000000000 ≤ expm1Limits.min64.toBits := by decide
    omega
  have hs : expm1Limits.min64.signbit = true := by decide
  have hz : expm1Limits.min64.iszero = false := by decide
  simp [FP.le, Fl.le, Fl.lt, Fl.eq, ha, hb, hs, hz]

theorem expm164With_range_outside (haveFma : FTy → Bool) (x : F64)
    (hn : x.isnan = false)
    (h : FP.lt expm1Limits.max64 x = true ∨ FP.lt x expm1Limits.min64 = true) :
    (expm164With haveFma x).isnan = false ∧
      FP.le (FP.ofInt .f64 (-1)) (expm164With haveFma x) = true := by
  let lo : F64 := Fl.ofBits 0xbfd269621134db92
  let hi : F64 := Fl.ofBits 0x3fcc8ff7c79a9a22
  obtain ⟨mxn, mxs, mxz, mnn, mns, mnz, los, lon, loz, his, hin, hiz, hlo, hhi⟩ :
      expm1Limits.max64.isnan = false ∧ expm1Limits.max64.signbit = false ∧
      expm1Limits.max64.iszero = false ∧ expm1Limits.min64.isnan = false ∧
      expm1Limits.min64.signbit = true ∧ expm1Limits.min64.iszero = false ∧
      lo.signbit = true ∧ lo.isnan = false ∧ lo.iszero = false ∧
      hi.signbit = false ∧ hi.isnan = false ∧ hi.iszero = false ∧
      lo.toBits < expm1Limits.min64.toBits ∧ hi.toBits < expm1Limits.max64.toBits := by decide
  by_cases hx : FP.lt expm1Limits.max64 x = true
  · have hh : FP.le x hi = false := by
      cases hs : x.signbit
      · have hx' : expm1Limits.max64.toBits < x.toBits := by
          simpa [FP.lt, Fl.lt, mxn, mxs, mxz, hn, hs] using hx
        have hlt : hi.toBits < x.toBits := by omega
        simp [FP.le, Fl.le, Fl.lt, Fl.eq, hn, hs, hin, his, hiz,
          Nat.not_lt_of_ge (Nat.le_of_lt hlt), (Nat.ne_of_lt hlt).symm]
      · simp [FP.lt, Fl.lt, mxn, mxs, mxz, hn, hs] at hx
    have hsmall : (FP.le lo x && FP.le x hi) = false := by simp only [hh, Bool.and_false]
    unfold expm164With
    split
    · rename_i hw
      change (FP.le lo x && FP.le x hi) = true at hw
      simp only [hsmall, Bool.false_eq_true] at hw
    · simp only [expm164_abs_le_min, FP.isnan, hn,
        Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
      decide
  · have hx' := h.resolve_left hx
    have hl : FP.le lo x = false := by
      cases hs : x.signbit
      · simp [FP.lt, Fl.lt, mnn, mns, mnz, hn, hs] at hx'
      · have hx'' : expm1Limits.min64.toBits < x.toBits := by
          simpa [FP.lt, Fl.lt, mnn, mns, mnz, hn, hs] using hx'
        have hlt : lo.toBits < x.toBits := by omega
        simp [FP.le, Fl.le, Fl.lt, Fl.eq, hn, hs, lon, los, loz,
          Nat.not_lt_of_ge (Nat.le_of_lt hlt), Nat.ne_of_lt hlt]
    have hsmall : (FP.le lo x && FP.le x hi) = false := by simp only [hl, Bool.false_and]
    unfold expm164With
    split
    · rename_i hw
      change (FP.le lo x && FP.le x hi) = true at hw
      simp only [hsmall, Bool.false_eq_true] at hw
    · simp only [expm164_abs_le_min, FP.isnan, hn,
        Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
      decide

theorem Expm164Range_proven : Expm164Range := by
  intro haveFma x hn
  by_cases hhi : FP.lt expm1Limits.max64 x = true
  · exact expm164With_range_outside haveFma x hn (Or.inl hhi)
  by_cases hlo : FP.lt x expm1Limits.min64 = true
  · exact expm164With_range_outside haveFma x hn (Or.inr hlo)
  have hhi' := Bool.eq_false_iff.mpr hhi
  have hlo' := Bool.eq_false_iff.mpr hlo
  unfold expm164With
  split
  · rename_i h
    have h' : FP.le (Fl.ofBits 0xbfd269621134db92) x = true ∧
        FP.le x (Fl.ofBits 0x3fcc8ff7c79a9a22) = true := Bool.and_eq_true_iff.mp h
    exact Expm1Small64.small_range haveFma x h'.1 h'.2
  · simp only [expm164_abs_le_min, FP.isnan, hn, hhi', hlo',
      Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    exact Expm1Range64.table_range x hn hlo' hhi'

theorem Expm164RangeReasonable_proven : Expm164RangeReasonable :=
  Expm164RangeReasonable_weaken Expm164Range_proven

theorem expm1_16_range_outside (x : FV .f16)
    (h : FP.lt expm1Limits.max16 x = true ∨ FP.lt x expm1Limits.min16 = true) :
    (expm1_16 x).isnan = false ∧ FP.le (FP.ofInt .f16 (-1)) (expm1_16 x) = true := by
  by_cases hh : FP.lt expm1Limits.max16 x = true
  · simpa only [expm1_16, hh, ite_true] using
      (show (FP.inf .f16).isnan = false ∧ FP.le (FP.ofInt .f16 (-1)) (FP.inf .f16) = true by decide)
  · have hl := h.resolve_left hh
    simpa only [expm1_16, ite_eq_right hh, ite_eq_left hl] using
      (show (FP.ofInt .f16 (-1)).isnan = false ∧
        FP.le (FP.ofInt .f16 (-1)) (FP.ofInt .f16 (-1)) = true by decide)

open RoundBound in
private theorem expbKernel32_two_tail (x : F32) (hx : Box32 (-4202693) 4202693 x) :
    Box32 0 6951902 (JuliaLean.MathCov.Exp.horner x
      (JuliaLean.MathCov.C.expbKernel32Two.drop 1)) := by
  have step := horner_box32 4202693
  have h₁ := step 129 1297 1298 0 1364 x _
    (FP.lit .f32 0x3922363f) (by decide) hx
    (by decide : Box32 0 129 (FP.lit .f32 0x37807bdb)) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have h₂ := step 1364 11184 11185 0 11870 x _ (FP.lit .f32 0x3aaec38b)
    (by decide) hx h₁ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₃ := step 11870 80681 80682 0 86630 x _ (FP.lit .f32 0x3c1d94ec)
    (by decide) hx h₂ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₄ := step 86630 465602 465603 0 509006 x _ (FP.lit .f32 0x3d635847)
    (by decide) hx h₃ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₅ := step 509006 2015166 2015166 0 2270180 x _ (FP.lit .f32 0x3e75fdf0)
    (by decide) hx h₄ (by decide) (by decide) (by decide) (by decide) (by decide)
  exact step 2270180 5814540 5814540 0 6951902 x _ (FP.lit .f32 0x3f317218)
    (by decide) hx h₅ (by decide) (by decide) (by decide) (by decide) (by decide)

open RoundBound in
theorem expbKernel32_two_box (x : F32) (hx : Box32 (-4202693) 4202693 x) :
    Box32 4194304 11903921 (expbKernel32 .two x) :=
  horner_box32 4202693 6951902 8388608 8388608 4194304 11903921 x _ (FP.lit .f32 0x3f800000)
    (by decide) hx (expbKernel32_two_tail x hx) (by decide) (by decide) (by decide) (by decide) (by decide)

open RoundBound JuliaLean.Proofs.RemainingGaps in
theorem expbKernel32_two_unit (x : F32) (hx : Box32 (-4202693) 4202693 x) :
    (x.toRat.1 ≤ 0 → FP.le (expbKernel32 .two x) (FP.ofInt .f32 1) = true) ∧
    (0 ≤ x.toRat.1 → FP.le (FP.ofInt .f32 1) (expbKernel32 .two x) = true) := by
  let p := JuliaLean.MathCov.Exp.horner x (JuliaLean.MathCov.C.expbKernel32Two.drop 1)
  let o : F32 := FP.ofInt .f32 1
  let d := x.toRat.2*p.toRat.2*o.toRat.2
  let a := x.toRat.1*p.toRat.1*(o.toRat.2 : Int)
  have ho : o.isfinite = true := by decide
  have hov : o.toRat.1 = (o.toRat.2 : Int) := by decide
  have hp := expbKernel32_two_tail x hx
  have hpn : 0 ≤ p.toRat.1 := by
    have h := hp.2.1
    change 0*(p.toRat.2 : Int) ≤ 8388608*p.toRat.1 at h
    omega
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos
    (finite_denominator_positive x hx.1) (finite_denominator_positive p hp.1))
    (finite_denominator_positive o ho)
  obtain ⟨s, hs⟩ := fma32_eq_roundRat x p o hx.1 hp.1 ho
  have h : expbKernel32 .two x = Fl.roundRat (a+d) d s := by
    change FP.fma x p o = _
    rw [hs, hov]
    simp only [a, d, Int.natCast_mul]
    rw [Int.mul_comm (o.toRat.2 : Int)]
  have hh := expbKernel32_two_box x hx
  rw [h] at hh
  have hpos : 0 < a+(d : Int) := by
    have hsign := hh.nonnegative _ _ _ (by decide)
    have hn := RationalRounding.roundRat_sign .f32 (a+d) d s hd
    change (Fl.roundRat (a+d) d s : F32).signbit =
      (if a+(d : Int) = 0 then s else decide (a+(d : Int) < 0)) at hn
    by_cases hn' : a+(d : Int) < 0
    · have hn0 : a+(d : Int) ≠ 0 := Int.ne_of_lt hn'
      simp only [hn0, ite_false, decide_eq_true hn', hsign, Bool.false_eq_true] at hn
    · by_cases hzero : a+(d : Int) = 0
      · have hz' : (Fl.roundRat (a+d) d s : F32) = Fl.zero s := by
          rw [hzero]
          simp [Fl.roundRat, Nat.ne_of_gt hd]
        have hnum : (Fl.zero s : F32).toRat.1 = 0 := by cases s <;> decide
        have hfinite : (Fl.zero s : F32).isfinite = true := by cases s <;> decide
        have hden : 0 < (Fl.zero s : F32).toRat.2 := finite_denominator_positive _ hfinite
        rw [hz'] at hh
        have hl := hh.2.1
        rw [hnum] at hl
        omega
      · omega
  have hs0 : (Fl.roundRat (a+d) d s : F32) = Fl.roundRat (a+d) d false := by
    simp only [Fl.roundRat, beq_iff_eq, show a+(d : Int) ≠ 0 by omega, ite_false]
  constructor
  · intro hn
    have ha : a ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg
      (Int.mul_nonpos_of_nonpos_of_nonneg hn hpn) (Int.natCast_nonneg _)
    rw [h, hs0]
    exact RationalOrder.roundRat_at_most_one .f32 _ _ hd (by omega) (by omega)
  · intro hn
    have ha : 0 ≤ a := Int.mul_nonneg (Int.mul_nonneg hn hpn) (Int.natCast_nonneg _)
    rw [h]
    exact RationalOrder.roundRat_at_least_one .f32 _ _ _ hd (by omega)

open RoundBound in
/-- The three binary32 kernels are positive on intervals wide enough for the
base-specific reductions, including the widened Float16 implementation. -/
theorem expbKernel32_box (b : ExpBase) (x : F32)
    (hx : Box32 (-(match b with | .two => 4202693 | .e => 2919236 | .ten => 1275069))
      (match b with | .two => 4202693 | .e => 2919236 | .ten => 1275069) x) :
    Box32 1 11903921 (expbKernel32 b x) := by
  cases b with
  | two =>
    obtain ⟨hf, hl, hu⟩ := expbKernel32_two_box x hx
    exact ⟨hf, Int.le_trans (by
      have hd := JuliaLean.Proofs.RemainingGaps.finite_denominator_positive (expbKernel32 .two x) hf
      omega) hl, hu⟩
  | e =>
    have step := horner_box32 2919236
    have h₁ := step 1672 11700 11701 0 12284 x _
      (FP.lit .f32 0x3ab6d3ab) (by decide) hx
      (by decide : Box32 0 1672 (FP.lit .f32 0x3950eb8a)) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have h₂ := step 12284 69904 69905 0 74181 x _ (FP.lit .f32 0x3c08882e)
      (by decide) hx h₁ (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₃ := step 74181 349521 349522 0 375338 x _ (FP.lit .f32 0x3d2aaa32)
      (by decide) hx h₂ (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₄ := step 375338 1398101 1398102 0 1528721 x _ (FP.lit .f32 0x3e2aaaab)
      (by decide) hx h₃ (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₅ := step 1528721 4194304 4194304 0 4726300 x _ (FP.lit .f32 0x3f000000)
      (by decide) hx h₄ (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₆ := step 4726300 8388608 8388608 0 10033362 x _ (FP.lit .f32 0x3f800000)
      (by decide) hx h₅ (by decide) (by decide) (by decide) (by decide) (by decide)
    exact step 10033362 8388608 8388608 1 11903921 x _ (FP.lit .f32 0x3f800000)
      (by decide) hx h₆ (by decide) (by decide) (by decide) (by decide) (by decide)
  | ten =>
    have step := horner_box32 1275069
    have h₁ := step 573562 1743869 1743870 0 1831053 x _
      (FP.lit .f32 0x3e54dfee) (by decide) hx
      (by decide : Box32 0 573562 (FP.lit .f32 0x3d8c0798)) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have h₂ := step 1831053 4524626 4524626 0 4802948 x _ (FP.lit .f32 0x3f0a14a4)
      (by decide) hx h₁ (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₃ := step 4802948 9825095 9825095 0 10555145 x _ (FP.lit .f32 0x3f95eb47)
      (by decide) hx h₂ (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₄ := step 10555145 17068122 17068122 0 18672506 x _ (FP.lit .f32 0x4002382d)
      (by decide) hx h₃ (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₅ := step 18672506 22237772 22237772 0 25075996 x _ (FP.lit .f32 0x4029a926)
      (by decide) hx h₄ (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₆ := step 25075996 19315484 19315484 0 23127039 x _ (FP.lit .f32 0x40135d8e)
      (by decide) hx h₅ (by decide) (by decide) (by decide) (by decide) (by decide)
    exact step 23127039 8388608 8388608 1 11903921 x _ (FP.lit .f32 0x3f800000)
      (by decide) hx h₆ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem scale32_word (p : Int) (hlo : 0 ≤ p) (hhi : p ≤ 254) :
    JuliaLean.base.float.bitcast_to_float .f32
      (JInt.wrap .u32 ((JInt.wrap .i32 p).val * 2^23)) = (Fl.ofBits (p.toNat * 2^23) : F32) := by
  have hn : (JInt.wrap .i32 p).val = p :=
    wrapInt_of_inRange .i32 p (by change -2147483648 ≤ p ∧ p ≤ 2147483647; omega)
  have hu : (JInt.wrap .u32 (p * 2^23)).val = p * 2^23 :=
    wrapInt_of_inRange .u32 (p*2^23) (by change 0 ≤ p*8388608 ∧ p*8388608 ≤ 4294967295; omega)
  rw [hn]
  simp only [JuliaLean.base.float.bitcast_to_float, JuliaLean.C.jlBitcast,
    JuliaLean.C.fromJInt, BitVec.toNat_ofInt, hu]
  have hword : (p*2^23) % 2^32 = p*2^23 := Int.emod_eq_of_lt (by omega) (by omega)
  change (Fl.ofBits (((p*2^23)%2^32).toNat) : F32) = Fl.ofBits (p.toNat * 2^23)
  rw [hword]
  congr 1
  omega

private theorem scale32_bits (p : Int) (hlo : 0 ≤ p) (hhi : p ≤ 254) :
    let n := JInt.wrap .i32 p
    let x := JuliaLean.base.float.bitcast_to_float .f32 (JInt.wrap .u32 (n.val * 2^23))
    x.isfinite = true ∧ x.signbit = false := by
  dsimp only
  rw [scale32_word p hlo hhi]
  have hb : p.toNat * 2^23 < 255 * 2^23 := by omega
  have hx := JuliaLean.Proofs.RemainingGaps.FloatPacking.magnitude_finite .f32 false _ hb
  have hs := JuliaLean.Proofs.RemainingGaps.FloatPacking.magnitude_class .f32 false _
    (Nat.le_of_lt hb)
  change (Fl.ofBits (p.toNat * 2^23) : F32).isfinite = true ∧
    (Fl.ofBits (p.toNat * 2^23) : F32).signbit = false
  simpa only [Bool.false_eq_true, ite_false, Nat.zero_add] using And.intro hx hs.2

private theorem scale32_magnitude (p : Int) (hlo : 0 ≤ p) (hhi : p ≤ 254) :
    let x : F32 := JuliaLean.base.float.bitcast_to_float .f32
      (JInt.wrap .u32 ((JInt.wrap .i32 p).val * 2^23))
    x.magnitude = p.toNat * 2^23 := by
  dsimp only
  rw [scale32_word p hlo hhi]
  have hb : p.toNat * 2^23 ≤ (.f32 : FTy).fmt.emax * 2 ^ (.f32 : FTy).fmt.sb := by
    change p.toNat * 8388608 ≤ 255 * 8388608
    omega
  have hm := JuliaLean.Proofs.RemainingGaps.FloatOrdering.magnitude_bits .f32 _ hb
  change (Fl.ofBits (p.toNat * 2^23) : F32).toBits % 2147483648 = _
  rw [hm]
  exact Nat.mod_eq_of_lt (by change p.toNat * 8388608 < 2147483648; omega)

open RoundBound in
/-- For the widened Float16 kernel, the polynomial and exponent bounds
are sufficient for the final multiply and narrowing. -/
theorem expImpl16_nonnegative_of_reduction (a : FV .f16) (b : ExpBase)
    (hna : a.isnan = false)
    (h : let x : F32 := FP.conv a
         let n := FP.roundI (FP.mul x (logBInv32 b))
         FP.le (FP.abs x) (FP.ofInt .f32 25) = true →
           (-127 ≤ (FP.unsafeTrunc .i32 n).val ∧ (FP.unsafeTrunc .i32 n).val ≤ 127) ∧
           Box32 (-(match b with | .two => 4202693 | .e => 2919236 | .ten => 1275069))
             (match b with | .two => 4202693 | .e => 2919236 | .ten => 1275069)
             (FP.muladd n (logB16 b) x)) :
    (expImpl16 a b).isnan = false ∧ (expImpl16 a b).signbit = false := by
  let x : F32 := FP.conv a
  let n := FP.roundI (FP.mul x (logBInv32 b))
  let p := (FP.unsafeTrunc .i32 n).val + 127
  let s := expbKernel32 b (FP.muladd n (logB16 b) x)
  by_cases hab : FP.le (FP.abs x) (FP.ofInt .f32 25) = true
  · obtain ⟨⟨hnl, hnh⟩, hr⟩ := h hab
    change -127 ≤ (FP.unsafeTrunc .i32 n).val at hnl
    change (FP.unsafeTrunc .i32 n).val ≤ 127 at hnh
    have hp := scale32_bits p (by dsimp only [p]; omega) (by dsimp only [p]; omega)
    have hk : Box32 1 11903921 s := expbKernel32_box b _ hr
    have hc := mul32_nonnegative _ s hp.1 hk.1 hp.2 (hk.nonnegative _ _ _ (by decide))
    have conv := JuliaLean.Proofs.RemainingGaps.RationalRounding.convert_class .f32 .f16 _ hc.1
    have hr : expImpl16 a b =
        FP.conv (FP.mul (T := .f32) (JuliaLean.base.float.bitcast_to_float .f32
          (JInt.wrap .u32 ((JInt.wrap .i32 p).val * 2^23))) s) := by
      unfold expImpl16
      change (if !(FP.le (FP.abs x) (FP.ofInt .f32 25)) then _ else _) = _
      simp only [hab, Bool.not_true, Bool.false_eq_true, ite_false]
      rfl
    rw [hr]
    exact ⟨conv.1, conv.2.trans hc.2⟩
  · have hnx := JuliaLean.Proofs.RemainingGaps.RationalRounding.convert_not_nan .f16 .f32 a hna
    change x.isnan = false at hnx
    have h25 : (FP.ofInt .f32 25).signbit = false ∧
        (FP.ofInt .f32 25).isnan = false ∧ (FP.ofInt .f32 25).iszero = false := by decide
    have ho : FP.lt (FP.ofInt .f32 16) x = true ∨ FP.lt x (FP.ofInt .f32 25) = true := by
      cases hs : x.signbit
      · left
        have hw : x.toBits < 2^31 := of_decide_eq_false hs |> Nat.lt_of_not_ge
        have ha : FP.abs x = x := by
          change Fl.ofBits (x.toBits % 2^31) = x
          rw [Nat.mod_eq_of_lt hw, JuliaLean.Proofs.RemainingGaps.NaNEncoding.ofBits_toBits]
        have hle := JuliaLean.Proofs.RemainingGaps.FloatOrdering.nonnegative_le_iff
          x (FP.ofInt .f32 25) hnx h25.2.1 hs h25.1
        have hbig : (FP.ofInt .f32 25).toBits < x.toBits := by
          rw [ha] at hab
          exact Nat.lt_of_not_ge (fun hh => hab (hle.mpr hh))
        apply (JuliaLean.Proofs.RemainingGaps.FloatOrdering.nonnegative_lt_iff
          (FP.ofInt .f32 16) x (by decide) hnx (by decide) hs).mpr
        exact Nat.lt_trans (by decide : (FP.ofInt .f32 16).toBits < (FP.ofInt .f32 25).toBits) hbig
      · right
        simp [FP.lt, Fl.lt, hnx, h25.1, h25.2.1, h25.2.2, hs]
    have hab' : FP.le (FP.abs (FP.conv a : F32)) (FP.ofInt .f32 25) = false := by
      change FP.le (FP.abs x) (FP.ofInt .f32 25) = false
      cases h' : FP.le (FP.abs x) (FP.ofInt .f32 25) <;> simp_all
    change FP.lt (FP.ofInt .f32 16) (FP.conv a) = true ∨
      FP.lt (FP.conv a : F32) (FP.ofInt .f32 25) = true at ho
    by_cases htop : FP.lt (FP.ofInt .f32 16) (FP.conv a) = true
    · simpa only [expImpl16, hab', htop, Bool.not_false, ite_true] using expAppendix_inf_shape .f16
    · have hbottom := ho.resolve_left htop
      simpa only [expImpl16, hab', ite_eq_right htop, hbottom, Bool.not_false, ite_true]
        using expAppendix_zero_shape .f16

private theorem exp16_widened_input_bound (x : F32)
    (h : FP.le (FP.abs x) (FP.ofInt .f32 25) = true) :
    x.isfinite = true ∧ x.toRat.1.natAbs ≤ 25*x.toRat.2 := by
  have hs : (FP.abs x).signbit = false := by
    change decide (2^31 ≤ (FP.abs x).toBits) = false
    rw [expAppendix_abs32_bits]
    exact decide_eq_false (Nat.not_le_of_gt (Nat.mod_lt _ (by decide)))
  have hm := expAppendix_le32_positive_right (FP.abs x) (FP.ofInt .f32 25)
    hs (by decide) (by decide) (by decide) h
  rw [expAppendix_abs32_bits] at hm
  change x.toBits % 2147483648 ≤ 1103626240 at hm
  let e := x.expField
  have he : e ≤ 131 := by
    change x.toBits / 8388608 % 256 ≤ 131
    omega
  have hf : x.isfinite = true := by
    change (e != 255) = true
    simp [show e ≠ 255 by omega]
  refine ⟨hf, ?_⟩
  have hrat := JuliaLean.Proofs.RemainingGaps.RoundTrip.toRat_dyadic x hf
  let m := JuliaLean.Proofs.RemainingGaps.RoundTrip.decodedSignificand x
  let k := JuliaLean.Proofs.RemainingGaps.RoundTrip.decodedScale x
  change x.toRat = JuliaLean.Proofs.RemainingGaps.DecodedPacking.dyadicPair x.signbit m k at hrat
  rw [hrat]
  obtain ⟨hN, hD⟩ := JuliaLean.Proofs.RemainingGaps.RoundTrip.dyadicPair_parts x.signbit m k
  rw [hN, hD]
  have hmhi : m < 2^24 :=
    (JuliaLean.Proofs.RemainingGaps.RoundTrip.decodedSignificand_bounds x).1
  have hkdef : k = (if e = 0 then 1 else (e : Int)) - 150 := by
    simp only [k, JuliaLean.Proofs.RemainingGaps.RoundTrip.decodedScale]
    change (if e = 0 then 1 else (e : Int)) - 127 - 23 = _
    omega
  by_cases htop : e = 131
  · have hk : k = -19 := by rw [hkdef, htop]; decide
    have hfrac : x.frac ≤ 4718592 := by
      change x.toBits % 8388608 ≤ 4718592
      change x.toBits / 8388608 % 256 = 131 at htop
      omega
    have hmant : m = x.frac + 8388608 := by
      change x.frac + (if e = 0 then 0 else 8388608) = _
      rw [ite_eq_right (by omega : e ≠ 0)]
    rw [hk, hmant]
    rw [show (-19 : Int).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one,
      show (-(-19 : Int)).toNat = 19 by decide]
    omega
  · have hk : k ≤ -20 := by rw [hkdef]; split <;> omega
    have hp := Nat.pow_le_pow_right (n := 2) (by decide)
      (show 20 ≤ (-k).toNat by omega)
    rw [show k.toNat = 0 by omega]
    simp only [Nat.pow_zero, Nat.mul_one]
    omega

private def exp16ReductionCap : ExpBase → Int
  | .two => 4202693
  | .e => 2919236
  | .ten => 1275069

private theorem exp16_residual_arith (b : ExpBase) (u j d : Int)
    (_hd : 0 < d) (huL : -25*d ≤ u) (huU : u ≤ 25*d)
    (hl : -65537*(d*(logBInv32 b).toRat.2) ≤
      131072*(j*(logBInv32 b).toRat.2 - u*(logBInv32 b).toRat.1))
    (hh : 131072*(j*(logBInv32 b).toRat.2 - u*(logBInv32 b).toRat.1) ≤
      65537*(d*(logBInv32 b).toRat.2)) :
    let L := (logB16 b).toRat
    let m := exp16ReductionCap b
    (-m+1)*(d*(L.2 : Int)) ≤ 8388608*(j*L.1+u*L.2) ∧
      8388608*(j*L.1+u*L.2) ≤ (m-1)*(d*(L.2 : Int)) := by
  have hc (b : ExpBase) : (logBInv32 b).toRat =
      (match b with
       | .two => (8388608, 8388608)
       | .e => (12102203, 8388608)
       | .ten => (13933176, 4194304)) := by cases b <;> decide
  have hL (b : ExpBase) : (logB16 b).toRat =
      (match b with
       | .two => (-8388608, 8388608)
       | .e => (-11629080, 16777216)
       | .ten => (-10100891, 33554432)) := by cases b <;> decide
  rw [hc] at hl hh
  rw [hL]
  cases b <;> dsimp only [exp16ReductionCap] at hl hh ⊢ <;> constructor <;> omega

open RoundBound JuliaLean.Proofs.RemainingGaps in
private theorem exp16_reduction_bound_of_rat (b : ExpBase) (x : F32)
    (hx : x.isfinite = true) (hxb : x.toRat.1.natAbs ≤ 25*x.toRat.2) :
    let n := FP.roundI (FP.mul x (logBInv32 b))
    (-127 ≤ (FP.unsafeTrunc .i32 n).val ∧ (FP.unsafeTrunc .i32 n).val ≤ 127) ∧
    Box32 (-(match b with | .two => 4202693 | .e => 2919236 | .ten => 1275069))
      (match b with | .two => 4202693 | .e => 2919236 | .ten => 1275069)
      (FP.muladd n (logB16 b) x) := by
  let c := logBInv32 b
  let l := logB16 b
  let u := x.toRat.1
  let d := x.toRat.2
  let m := exp16ReductionCap b
  let n := FP.roundI (FP.mul x c)
  have hd := finite_denominator_positive x hx
  have hdI : (0 : Int) < d := Int.natCast_pos.mpr hd
  have hc : c.isfinite = true ∧ 25*c.toRat.1.natAbs ≤ 84*c.toRat.2 := by
    cases b <;> decide
  have hl : l.isfinite = true := by cases b <;> decide
  have hcd := finite_denominator_positive c hc.1
  have hld := finite_denominator_positive l hl
  have hmul : (u*c.toRat.1).natAbs ≤ (d*c.toRat.2)*84 := by
    rw [Int.natAbs_mul]
    calc
      _ ≤ (25*d)*c.toRat.1.natAbs := Nat.mul_le_mul_right _ hxb
      _ = d*(25*c.toRat.1.natAbs) := by ac_rfl
      _ ≤ d*(84*c.toRat.2) := Nat.mul_le_mul_left _ hc.2
      _ = _ := by ac_rfl
  have hround := roundThenInt32 (u*c.toRat.1) (d*c.toRat.2)
    (x.signbit != c.signbit) (Nat.mul_pos hd hcd) (by omega)
  have hn : n = FP.roundI (Fl.roundRat (u*c.toRat.1) (d*c.toRat.2)
      (x.signbit != c.signbit)) := congrArg FP.roundI (mul32_eq_roundRat x c hx hc.1)
  change ∃ j : Int, j.natAbs ≤ 160 ∧
    (FP.roundI (Fl.roundRat (u*c.toRat.1) (d*c.toRat.2) (x.signbit != c.signbit) : F32)).isfinite = true ∧
    (FP.roundI (Fl.roundRat (u*c.toRat.1) (d*c.toRat.2) (x.signbit != c.signbit) : F32)).toRat.1 =
      j*((FP.roundI (Fl.roundRat (u*c.toRat.1) (d*c.toRat.2) (x.signbit != c.signbit) : F32)).toRat.2 : Int) ∧
    _ at hround
  rw [← hn] at hround
  obtain ⟨j, hj, hnf, hnr, hnearL, hnearU⟩ := hround
  have hnd := finite_denominator_positive n hnf
  have htrunc : (FP.unsafeTrunc .i32 n).val = j := by
    change wrapInt .i32 (n.toRat.1.tdiv (n.toRat.2 : Int)) = j
    rw [hnr]
    have hz : (n.toRat.2 : Int) ≠ 0 := by omega
    rw [Int.tdiv_eq_ediv_of_dvd (show (n.toRat.2 : Int) ∣ j*(n.toRat.2 : Int) from
      ⟨j, Int.mul_comm _ _⟩), Int.mul_ediv_cancel _ hz]
    apply wrapInt_of_inRange
    change -2147483648 ≤ j ∧ j ≤ 2147483647
    omega
  have hjRange : -127 ≤ j ∧ j ≤ 127 := by
    let D : Int := (d*c.toRat.2 : Nat)
    have hD : 0 < D := Int.natCast_pos.mpr (Nat.mul_pos hd hcd)
    have hb := hmul
    change (u*c.toRat.1).natAbs ≤ (d*c.toRat.2)*84 at hb
    change -65537*D ≤ 131072*(j*D-u*c.toRat.1) at hnearL
    change 131072*(j*D-u*c.toRat.1) ≤ 65537*D at hnearU
    constructor
    · by_cases hjlo : -127 ≤ j
      · exact hjlo
      · have hz := Int.mul_le_mul_of_nonneg_right (show j ≤ -128 by omega) (Int.le_of_lt hD)
        omega
    · by_cases hjhi : j ≤ 127
      · exact hjhi
      · have hz := Int.mul_le_mul_of_nonneg_right (show 128 ≤ j by omega) (Int.le_of_lt hD)
        omega
  change (-127 ≤ (FP.unsafeTrunc .i32 n).val ∧ (FP.unsafeTrunc .i32 n).val ≤ 127) ∧
    Box32 (-m) m (FP.muladd n l x)
  refine ⟨by rw [htrunc]; exact hjRange, ?_⟩
  simp only [Int.natCast_mul, ← Int.mul_assoc] at hnearL hnearU
  have hr := exp16_residual_arith b u (j*d) d hdI
    (by change -25*(d : Int) ≤ u; omega) (by change u ≤ 25*(d : Int); omega)
    (by simpa only [Int.mul_assoc] using hnearL) (by simpa only [Int.mul_assoc] using hnearU)
  let v := (j*(d : Int))*l.toRat.1 + u*(l.toRat.2 : Int)
  let e := d*l.toRat.2
  have he : 0 < e := Nat.mul_pos hd hld
  have hres : (-m+1)*(e : Int) ≤ 8388608*v ∧ 8388608*v ≤ (m-1)*(e : Int) := by
    change (-m+1)*((d : Int)*(l.toRat.2 : Int)) ≤ 8388608*v ∧
      8388608*v ≤ (m-1)*((d : Int)*(l.toRat.2 : Int)) at hr
    simpa only [e, Int.natCast_mul] using hr
  have hcap : v.natAbs < e*2^2 := by
    have hmo : m ≤ 8388608 := by cases b <;> decide
    have hm1 : 0 ≤ m := by cases b <;> decide
    have hU := Int.mul_le_mul_of_nonneg_right (show m-1 ≤ 8388607 by omega)
      (Int.natCast_nonneg e)
    have hL := Int.mul_le_mul_of_nonneg_right (show -8388607 ≤ -m+1 by omega)
      (Int.natCast_nonneg e)
    omega
  obtain ⟨s, hs⟩ := fma32_eq_roundRat n l x hnf hl hx
  have hF : FP.muladd n l x = Fl.roundRat v e s := by
    change FP.fma n l x = _
    rw [hs, hnr]
    apply ratios_round_equal s (Nat.mul_pos (Nat.mul_pos hnd hld) hd) he
    simp only [v, e, u, d, Int.natCast_mul, Int.add_mul]
    congr 1 <;> ac_rfl
  rw [hF]
  exact round_between .f32 v e s 2 (-m) m he (by decide) hcap hres.1 hres.2

open RoundBound in
private theorem exp16_reduction_bound (b : ExpBase) (x : F32)
    (h : FP.le (FP.abs x) (FP.ofInt .f32 25) = true) :
    let n := FP.roundI (FP.mul x (logBInv32 b))
    (-127 ≤ (FP.unsafeTrunc .i32 n).val ∧ (FP.unsafeTrunc .i32 n).val ≤ 127) ∧
    Box32 (-(match b with | .two => 4202693 | .e => 2919236 | .ten => 1275069))
      (match b with | .two => 4202693 | .e => 2919236 | .ten => 1275069)
      (FP.muladd n (logB16 b) x) :=
  let h := exp16_widened_input_bound x h
  exp16_reduction_bound_of_rat b x h.1 h.2

theorem Exponential16Nonnegative_proven : Exponential16Nonnegative := by
  intro b a hna
  apply expImpl16_nonnegative_of_reduction a b hna
  exact exp16_reduction_bound b _

theorem Exponential16NonnegativeReasonable_proven : Exponential16NonnegativeReasonable :=
  Exponential16NonnegativeReasonable_weaken Exponential16Nonnegative_proven

theorem Expm116Range_proven : Expm116Range := by
  intro a hn
  by_cases hhi : FP.lt expm1Limits.max16 a = true
  · exact expm1_16_range_outside a (Or.inl hhi)
  by_cases hlo : FP.lt a expm1Limits.min16 = true
  · exact expm1_16_range_outside a (Or.inr hlo)
  have hhi' := Bool.eq_false_iff.mpr hhi
  have hlo' := Bool.eq_false_iff.mpr hlo
  let x : F32 := FP.conv a
  let n := FP.roundI (FP.mul x ln2Values.inv32)
  let j := (FP.unsafeTrunc .i32 n).val
  let r := FP.muladd n ln2Values.neg32 x
  have hx := Expm1Range16.input a hn hlo' hhi'
  unfold expm1_16
  simp only [hhi', hlo', Bool.false_eq_true, ite_false]
  split
  · rename_i h
    have h' : FP.le (Fl.ofBits 0xbe934b11) x = true ∧ FP.le x (Fl.ofBits 0x3e647fbe) = true :=
      Bool.and_eq_true_iff.mp h
    exact Expm1Range16.small_range x h'.1 h'.2
  · have hj := Expm1Range16.index x hx.1 hx.2
    have h := hx.2
    change x.toRat.1.natAbs ≤ 12*x.toRat.2 at h
    have hr := (exp16_reduction_bound_of_rat .e x hx.1 (by omega)).2
    exact Expm1Range16.reduced_range j r hj.1 hj.2 hr

theorem Expm116RangeReasonable_proven : Expm116RangeReasonable :=
  Expm116RangeReasonable_weaken Expm116Range_proven

open RoundBound JuliaLean.Proofs.RemainingGaps in
private theorem exp32_adjust_kernel (k c : F32) (hk : Box32 1 11903921 k)
    (hc : c.isfinite = true) (hcs : c.signbit = false)
    (hcB : c.toRat.1.natAbs ≤ 2*c.toRat.2) :
    (FP.mul k c).isfinite = true ∧ (FP.mul k c).signbit = false := by
  have hks := hk.nonnegative _ _ _ (by decide)
  have hd := finite_denominator_positive k hk.1
  have he := finite_denominator_positive c hc
  have hkn := (finite_numerator_sign k hk.1).1 hks
  have hkb : 2*k.toRat.1.natAbs ≤ 3*k.toRat.2 := by
    have h := hk.2.2
    omega
  have hP := Nat.mul_le_mul hkb hcB
  let d := k.toRat.2*c.toRat.2
  let n := k.toRat.1*c.toRat.1
  have hmul : 2*n.natAbs ≤ 6*d := by
    rw [Int.natAbs_mul]
    change (2*k.toRat.1.natAbs)*c.toRat.1.natAbs ≤ (3*k.toRat.2)*(2*c.toRat.2)
      at hP
    dsimp only [d]
    calc
      _ ≤ (3*k.toRat.2)*(2*c.toRat.2) := by simpa only [Nat.mul_assoc] using hP
      _ = 6*(k.toRat.2*c.toRat.2) := by rw [← show 3*2=6 by decide]; ac_rfl
  have hdP : 0 < d := Nat.mul_pos hd he
  have hfin : (FP.mul k c).isfinite = true := by
    rw [mul32_eq_roundRat k c hk.1 hc]
    exact (round_error_below_pow .f32 n d _ 2 hdP (by decide) (by omega)).1
  exact ⟨hfin, (mul32_nonnegative k c hk.1 hc hks hcs).2⟩

open RoundBound in
theorem Exponential32Nonnegative_proven : Exponential32Nonnegative := by
  intro b x hn
  by_cases ht : FP.lt (maxExp32 b) x = true
  · simpa only [expImpl32, ht, ite_true] using expAppendix_inf_shape .f32
  by_cases hb : FP.lt x (minExp32 b) = true
  · simpa only [expImpl32, ite_eq_right ht, hb, ite_true] using expAppendix_zero_shape .f32
  have htop : FP.lt (maxExp32 b) x = false := by cases h : FP.lt (maxExp32 b) x <;> simp_all
  have hbot : FP.lt x (minExp32 b) = false := by cases h : FP.lt x (minExp32 b) <;> simp_all
  let n := FP.roundI (FP.mul x (logBInv32 b))
  let j := (FP.unsafeTrunc .i32 n).val
  let r := FP.muladd n (logBL32 b) (FP.muladd n (logBU32 b) x)
  let k := expbKernel32 b r
  let p := JInt.wrap .i32 (j+127)
  let sub := FP.le x (FP.neg (subnormExp32 b))
  let word (q : Int) : F32 := JuliaLean.base.float.bitcast_to_float .f32
    (JInt.wrap .u32 ((JInt.wrap .i32 q).val*2^23))
  let tiny : F32 := FP.lit .f32 0x33800000
  let two : F32 := FP.ofInt .f32 2
  obtain ⟨bounds, hnormal, hsmall, hr⟩ := Float32Reduction.reduce b x hn htop hbot
  change -150 ≤ j ∧ j ≤ 128 at bounds
  change sub = false → -126 ≤ j at hnormal
  change sub = true → j ≤ 0 at hsmall
  have hk : Box32 1 11903921 k := by
    apply expbKernel32_box b r
    exact hr
  have hks := hk.nonnegative _ _ _ (by decide)
  have hp : p.val = j+127 := wrapInt_of_inRange .i32 _ (by
    change -2147483648 ≤ j+127 ∧ j+127 ≤ 2147483647
    omega)
  have hout : expImpl32 x b =
      (let z := if sub then (JInt.wrap .i32 (p.val+24), FP.mul k tiny) else (p,k)
       let z := if j == 128 then (JInt.wrap .i32 (z.1.val-1), FP.mul z.2 two) else z
       FP.mul z.2 (word z.1.val)) := by
    unfold expImpl32
    simp only [htop, hbot, Bool.false_eq_true, ite_false]
    rfl
  rw [hout]
  cases hs : sub
  · have hj := hnormal hs
    simp only [hs, Bool.false_eq_true, ite_false]
    by_cases h128 : j = 128
    · simp only [h128, beq_self_eq_true, ite_true]
      have hq : (JInt.wrap .i32 (p.val-1)).val = 254 := by rw [hp, h128]; decide
      rw [hq]
      have hscale := scale32_bits 254 (by decide) (by decide)
      have hK := exp32_adjust_kernel k two hk (by decide) (by decide) (by decide)
      exact mul32_nonnegative _ _ hK.1 hscale.1 hK.2 hscale.2
    · simp only [beq_iff_eq, h128, ite_false]
      have hscale := scale32_bits (j+127) (by omega) (by omega)
      rw [hp]
      exact mul32_nonnegative _ _ hk.1 hscale.1 hks hscale.2
  · have hj := hsmall hs
    have hn128 : j ≠ 128 := by omega
    simp only [hs, ite_true, beq_iff_eq, hn128, ite_false]
    have hq : (JInt.wrap .i32 (p.val+24)).val = j+151 := by
      rw [hp]
      have h : j+127+24 = j+151 := by omega
      rw [h]
      exact wrapInt_of_inRange .i32 _ (by change -2147483648 ≤ j+151 ∧ j+151 ≤ 2147483647; omega)
    rw [hq]
    have hscale := scale32_bits (j+151) (by omega) (by omega)
    have hK := exp32_adjust_kernel k tiny hk (by decide) (by decide) (by decide)
    exact mul32_nonnegative _ _ hK.1 hscale.1 hK.2 hscale.2

open RoundBound JuliaLean.Proofs.RemainingGaps in
private theorem exp32_mul_unit (x y : F32) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hsx : x.signbit = false) (hsy : y.signbit = false) :
    let a := x.toRat.1*y.toRat.1
    let d := x.toRat.2*y.toRat.2
    (a ≤ (d : Int) → FP.le (FP.mul x y) (FP.ofInt .f32 1) = true) ∧
      ((d : Int) ≤ a → FP.le (FP.ofInt .f32 1) (FP.mul x y) = true) := by
  let a := x.toRat.1*y.toRat.1
  let d := x.toRat.2*y.toRat.2
  have hd := Nat.mul_pos (finite_denominator_positive x hx) (finite_denominator_positive y hy)
  have ha := Int.mul_nonneg ((finite_numerator_sign x hx).1 hsx) ((finite_numerator_sign y hy).1 hsy)
  change (a ≤ (d : Int) → Fl.le (FP.mul x y) (Promotion.one .f32) = true) ∧
    ((d : Int) ≤ a → Fl.le (Promotion.one .f32) (FP.mul x y) = true)
  rw [mul32_eq_roundRat x y hx hy, hsx, hsy]
  exact ⟨RationalOrder.roundRat_at_most_one .f32 a d hd ha,
    RationalOrder.roundRat_at_least_one .f32 a d false hd⟩

open RoundBound JuliaLean.Proofs.RemainingGaps in
private theorem exp32_scale_bounds (p : Int) (hp : 0 ≤ p) (hq : p ≤ 254) :
    let x : F32 := JuliaLean.base.float.bitcast_to_float .f32
      (JInt.wrap .u32 ((JInt.wrap .i32 p).val*2^23))
    (p ≤ 126 → 2*x.toRat.1 ≤ (x.toRat.2 : Int)) ∧
      (128 ≤ p → 2*(x.toRat.2 : Int) ≤ x.toRat.1) ∧
      (p ≤ 150 → x.toRat.1 ≤ 8388608*(x.toRat.2 : Int)) := by
  let x : F32 := JuliaLean.base.float.bitcast_to_float .f32
    (JInt.wrap .u32 ((JInt.wrap .i32 p).val*2^23))
  have hf := (scale32_bits p hp hq).1
  have hs := (scale32_bits p hp hq).2
  have hm := scale32_magnitude p hp hq
  change x.isfinite = true at hf
  change x.signbit = false at hs
  change x.magnitude = p.toNat*2^23 at hm
  have hn := (finite_numerator_sign x hf).1 hs
  refine ⟨?_, ?_, ?_⟩
  · intro hb
    let y : F32 := FP.lit .f32 0x3f000000
    have h := magnitude_rat_le .f32 x y hf (by decide) (by
      change x.magnitude ≤ y.magnitude
      rw [hm]
      change p.toNat*8388608 ≤ 1056964608
      omega)
    change x.toRat.1.natAbs*y.toRat.2 ≤ y.toRat.1.natAbs*x.toRat.2 at h
    rw [show y.toRat = (8388608,16777216) by decide] at h
    change x.toRat.1.natAbs*16777216 ≤ 8388608*x.toRat.2 at h
    change 2*x.toRat.1 ≤ (x.toRat.2 : Int)
    omega
  · intro hb
    let y : F32 := FP.lit .f32 0x40000000
    have h := magnitude_rat_le .f32 y x (by decide) hf (by
      change y.magnitude ≤ x.magnitude
      rw [hm]
      change 1073741824 ≤ p.toNat*8388608
      omega)
    change y.toRat.1.natAbs*x.toRat.2 ≤ x.toRat.1.natAbs*y.toRat.2 at h
    rw [show y.toRat = (8388608,4194304) by decide] at h
    change 8388608*x.toRat.2 ≤ x.toRat.1.natAbs*4194304 at h
    change 2*(x.toRat.2 : Int) ≤ x.toRat.1
    omega
  · intro hb
    let y : F32 := FP.lit .f32 0x4b000000
    have h := magnitude_rat_le .f32 x y hf (by decide) (by
      change x.magnitude ≤ y.magnitude
      rw [hm]
      change p.toNat*8388608 ≤ 1258291200
      omega)
    change x.toRat.1.natAbs*y.toRat.2 ≤ y.toRat.1.natAbs*x.toRat.2 at h
    rw [show y.toRat = (8388608,1) by decide] at h
    change x.toRat.1.natAbs*1 ≤ 8388608*x.toRat.2 at h
    change x.toRat.1 ≤ 8388608*(x.toRat.2 : Int)
    omega

open RoundBound JuliaLean.Proofs.RemainingGaps in
private theorem exp32_tiny_adjust (k : F32) (hk : Box32 1 11903921 k) :
    let v := FP.mul k (FP.lit .f32 0x33800000)
    v.isfinite = true ∧ v.signbit = false ∧ 8388608*v.toRat.1 ≤ (v.toRat.2 : Int) := by
  let t := FP.lit .f32 0x33800000
  let v := FP.mul k t
  let a := k.toRat.1*t.toRat.1
  let d := k.toRat.2*t.toRat.2
  have hs := hk.nonnegative _ _ _ (by decide)
  have hsgn := (mul32_nonnegative k t hk.1 (by decide) hs (by decide)).2
  have ha : 0 ≤ a := Int.mul_nonneg ((finite_numerator_sign k hk.1).1 hs) (by decide)
  have hd : 0 < d := Nat.mul_pos (finite_denominator_positive k hk.1) (by decide)
  have hA : 33554432*a ≤ 3*(d : Int) := by
    have ht : t.toRat = (8388608,140737488355328) := by decide
    have h := hk.2.2
    simp only [a, d, ht, Prod.fst, Prod.snd, Int.natCast_mul]
    omega
  have hv : v = Fl.roundRat a d false := by
    change FP.mul k t = _
    rw [mul32_eq_roundRat k t hk.1 (by decide), hs, show t.signbit = false by decide]
    rfl
  have he := round_error_below_pow .f32 a d false 0 hd (by decide) (by
    rw [Nat.pow_zero, Nat.mul_one]
    omega)
  change (Fl.roundRat a d false : F32).isfinite = true ∧ _ at he
  rw [← hv] at he
  refine ⟨he.1, hsgn, ?_⟩
  have hE := he.2
  change 33554432*(v.toRat.1*(d : Int)-a*(v.toRat.2 : Int)).natAbs ≤ d*v.toRat.2 at hE
  have hE' : 33554432 * (v.toRat.1*d - a*v.toRat.2) ≤ (d : Int)*v.toRat.2 := by
    have h := Int.ofNat_le.mpr hE
    simp only [Int.natCast_mul, show ((33554432 : Nat) : Int) = 33554432 from rfl] at h
    omega
  have hb := Int.mul_le_mul_of_nonneg_right hA (Int.natCast_nonneg v.toRat.2)
  rw [Int.mul_sub] at hE'
  have hL : 33554432 * (v.toRat.1 * (d : Int)) ≤ 4 * ((d : Int) * v.toRat.2) := by
    have ha' : 33554432 * (a * (v.toRat.2 : Int)) = (33554432 * a) * v.toRat.2 := by ac_rfl
    rw [← ha'] at hb
    rw [show 3 * (d : Int) * v.toRat.2 = 3 * ((d : Int) * v.toRat.2) by ac_rfl] at hb
    omega
  change 8388608*v.toRat.1 ≤ (v.toRat.2 : Int)
  apply (Int.mul_le_mul_right (Int.natCast_pos.mpr hd)).mp
  rw [Int.mul_comm (v.toRat.2 : Int) (d : Int)]
  have he' : 33554432 * (v.toRat.1 * (d : Int)) = 4 * ((8388608*v.toRat.1) * (d : Int)) := by
    calc
      _ = ((4 : Int) * 8388608) * (v.toRat.1 * (d : Int)) := rfl
      _ = _ := by ac_rfl
  rw [he'] at hL
  omega

open RoundBound JuliaLean.Proofs.RemainingGaps in
private theorem exp32_middle_unit (x : F32) (hn : x.isnan = false)
    (hhi : FP.lt (maxExp32 .two) x = false) (hlo : FP.lt x (minExp32 .two) = false) :
    (x.toRat.1 ≤ 0 → FP.le (expImpl32 x .two) (FP.ofInt .f32 1) = true) ∧
      (0 ≤ x.toRat.1 → FP.le (FP.ofInt .f32 1) (expImpl32 x .two) = true) := by
  let n := FP.roundI (FP.mul x (logBInv32 .two))
  let j := (FP.unsafeTrunc .i32 n).val
  let r := FP.muladd n (logBL32 .two) (FP.muladd n (logBU32 .two) x)
  let k := expbKernel32 .two r
  let p := JInt.wrap .i32 (j+127)
  let t := FP.neg (subnormExp32 .two)
  let sub := FP.le x t
  let tiny := FP.lit .f32 0x33800000
  let two := FP.ofInt .f32 2
  let word (q : Int) : F32 := JuliaLean.base.float.bitcast_to_float .f32
    (JInt.wrap .u32 ((JInt.wrap .i32 q).val*2^23))
  have hf := (Float32Reduction.reduction_input .two x hn hhi hlo).1
  obtain ⟨hj, hnormal, hsub, hr⟩ := Float32Reduction.reduce .two x hn hhi hlo
  change -150 ≤ j ∧ j ≤ 128 at hj
  change sub = false → -126 ≤ j at hnormal
  change sub = true → j ≤ 0 at hsub
  change Box32 (-4202693) 4202693 r at hr
  obtain ⟨hjL, hjU, hzero⟩ := Float32Reduction.reduce_two_order x hn hhi hlo
  change x.toRat.1 ≤ 0 → j ≤ 0 at hjL
  change 0 ≤ x.toRat.1 → 0 ≤ j at hjU
  change j = 0 → r.toRat = x.toRat at hzero
  have hk : Box32 4194304 11903921 k := expbKernel32_two_box r hr
  have hks := hk.nonnegative _ _ _ (by decide)
  have hkn := (finite_numerator_sign k hk.1).1 hks
  have hkw : Box32 1 11903921 k := expbKernel32_box .two r hr
  have hp : p.val = j+127 := wrapInt_of_inRange .i32 _ (by
    change -2147483648 ≤ j+127 ∧ j+127 ≤ 2147483647
    omega)
  have hout : expImpl32 x .two =
      (let z := if sub then (JInt.wrap .i32 (p.val+24), FP.mul k tiny) else (p,k)
       let z := if j == 128 then (JInt.wrap .i32 (z.1.val-1), FP.mul z.2 two) else z
       FP.mul z.2 (word z.1.val)) := by
    unfold expImpl32
    simp only [hhi, hlo, Bool.false_eq_true, ite_false]
    rfl
  rw [hout]
  cases hs : sub
  · have hJ := hnormal hs
    simp only [hs, Bool.false_eq_true, ite_false]
    by_cases h128 : j = 128
    · have hq : (JInt.wrap .i32 (p.val-1)).val = 254 := by rw [hp, h128]; decide
      simp only [h128, beq_self_eq_true, ite_true, hq]
      have hK := exp32_adjust_kernel k two hkw (by decide) (by decide) (by decide)
      have hscale := scale32_bits 254 (by decide) (by decide)
      have ha : FloatOperations.AboveOne (FP.mul k two) := by
        have hu := (exp32_mul_unit k two hk.1 (by decide) hks (by decide)).2
        have hl := hk.2.1
        change 4194304*(k.toRat.2 : Int) ≤ 8388608*k.toRat.1 at hl
        have ht : two.toRat = (8388608,4194304) := by decide
        change ((k.toRat.2*two.toRat.2 : Nat) : Int) ≤ k.toRat.1*two.toRat.1 →
          Fl.le (Promotion.one .f32) (FP.mul k two) = true at hu
        refine ⟨UnitValue.finite_not_nan _ hK.1, hK.2, hu ?_⟩
        rw [ht]
        simp only [Prod.fst, Prod.snd, Int.natCast_mul, show ((4194304 : Nat) : Int) = 4194304 from rfl]
        omega
      have hb : FloatOperations.AboveOne (word 254) := by
        change FloatOperations.AboveOne (T := .f32) (JuliaLean.base.float.bitcast_to_float .f32
          (JInt.wrap .u32 ((JInt.wrap .i32 254).val * 2^23)))
        rw [scale32_word 254 (by decide) (by decide)]
        exact ⟨by decide, by decide, by decide⟩
      exact ⟨fun h => False.elim (by have := hjL h; omega),
        fun _ => (FloatOperations.mul_above .f32 _ _ ha hb).2.2⟩
    · simp only [beq_iff_eq, h128, ite_false, hp]
      let w := word (j+127)
      have hw := scale32_bits (j+127) (by omega) (by omega)
      have hb := exp32_scale_bounds (j+127) (by omega) (by omega)
      have hu := exp32_mul_unit k w hk.1 hw.1 hks hw.2
      by_cases hj0 : j = 0
      · have he : w = FP.ofInt .f32 1 := by
          change word (j+127) = _
          rw [hj0, Int.zero_add]
          change JuliaLean.base.float.bitcast_to_float .f32
            (JInt.wrap .u32 ((JInt.wrap .i32 127).val * 2^23)) = _
          rw [scale32_word 127 (by decide) (by decide)]
          rfl
        have hR := hzero hj0
        have hunit := expbKernel32_two_unit r hr
        have ha : k.toRat.1 ≤ (k.toRat.2 : Int) ↔ FP.le k (FP.ofInt .f32 1) = true :=
          (UnitValue.le_one_iff .f32 k hk.1 hks).symm
        have hb' : (k.toRat.2 : Int) ≤ k.toRat.1 ↔ FP.le (FP.ofInt .f32 1) k = true :=
          (UnitValue.one_le_iff .f32 k hk.1 hks).symm
        have he' : w.toRat = (8388608,8388608) := by rw [he]; decide
        refine ⟨fun hn => hu.1 ?_, fun hn => hu.2 ?_⟩
        · have h := ha.mpr (hunit.1 (by rw [hR]; exact hn))
          change k.toRat.1*w.toRat.1 ≤ ((k.toRat.2*w.toRat.2 : Nat) : Int)
          rw [he']
          simp only [Prod.fst, Prod.snd, Int.natCast_mul, show ((8388608 : Nat) : Int) = 8388608 from rfl]
          omega
        · have h := hb'.mpr (hunit.2 (by rw [hR]; exact hn))
          change ((k.toRat.2*w.toRat.2 : Nat) : Int) ≤ k.toRat.1*w.toRat.1
          rw [he']
          simp only [Prod.fst, Prod.snd, Int.natCast_mul, show ((8388608 : Nat) : Int) = 8388608 from rfl]
          omega
      · refine ⟨fun h => hu.1 ?_, fun h => hu.2 ?_⟩
        · have hA : k.toRat.1 ≤ 2*(k.toRat.2 : Int) := by have := hk.2.2; omega
          have hB : 2*w.toRat.1 ≤ (w.toRat.2 : Int) := hb.1 (by have := hjL h; omega)
          have hW := (finite_numerator_sign w hw.1).1 hw.2
          change k.toRat.1*w.toRat.1 ≤ ((k.toRat.2*w.toRat.2 : Nat) : Int)
          rw [Int.natCast_mul]
          calc
            _ ≤ (2*(k.toRat.2 : Int))*w.toRat.1 := Int.mul_le_mul_of_nonneg_right hA hW
            _ = (k.toRat.2 : Int)*(2*w.toRat.1) := by ac_rfl
            _ ≤ _ := Int.mul_le_mul_of_nonneg_left hB (Int.natCast_nonneg _)
        · have hA : (k.toRat.2 : Int) ≤ 2*k.toRat.1 := by have := hk.2.1; omega
          have hB : 2*(w.toRat.2 : Int) ≤ w.toRat.1 := hb.2.1 (by have := hjU h; omega)
          change ((k.toRat.2*w.toRat.2 : Nat) : Int) ≤ k.toRat.1*w.toRat.1
          rw [Int.natCast_mul]
          calc
            _ ≤ (2*k.toRat.1)*(w.toRat.2 : Int) := Int.mul_le_mul_of_nonneg_right hA (Int.natCast_nonneg _)
            _ = k.toRat.1*(2*(w.toRat.2 : Int)) := by ac_rfl
            _ ≤ _ := Int.mul_le_mul_of_nonneg_left hB hkn
  · have hJ := hsub hs
    have hn128 : j ≠ 128 := by omega
    simp only [hs, ite_true, beq_iff_eq, hn128, ite_false]
    have ht : t.isnan = false ∧ t.isfinite = true ∧ t.signbit = true ∧ t.iszero = false := by decide
    have hxs : x.signbit = true := by
      cases hx : x.signbit
      · have hbits : x.toBits ≠ t.toBits := by
          have hl := FloatOrdering.nonnegative_bits x hx
          have hu : 2^31 ≤ t.toBits := of_decide_eq_true ht.2.2.1
          change x.toBits < 2^31 at hl
          omega
        change Fl.le x t = true at hs
        simp [Fl.le, Fl.lt, Fl.eq, hn, ht.1, ht.2.2.1, ht.2.2.2, hx, hbits] at hs
      · rfl
    have hm : t.magnitude ≤ x.magnitude := by
      have h := hs
      change Fl.le x t = true at h
      have hword : t.toBits ≤ x.toBits := by
        have heq : Fl.eq x t = (x.toBits == t.toBits) := by
          simp [Fl.eq, hn, ht.1, ht.2.2.2]
        have hlt : Fl.lt x t = decide (t.toBits < x.toBits) := by
          simp [Fl.lt, hn, ht.1, ht.2.2.1, ht.2.2.2, hxs]
        simp only [Fl.le, hlt, heq, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        omega
      change t.toBits % 2147483648 ≤ x.toBits % 2147483648
      have hxw : x.toBits < 4294967296 := x.bits.isLt
      have hxl : 2147483648 ≤ x.toBits := of_decide_eq_true hxs
      have htl : 2147483648 ≤ t.toBits := of_decide_eq_true ht.2.2.1
      have htw : t.toBits < 4294967296 := t.bits.isLt
      omega
    have hX := magnitude_rat_le .f32 t x ht.2.1 hf hm
    change t.toRat.1.natAbs*x.toRat.2 ≤ x.toRat.1.natAbs*t.toRat.2 at hX
    have htv : t.toRat = (-16515073,131072) := by decide
    rw [htv] at hX
    change 16515073*x.toRat.2 ≤ x.toRat.1.natAbs*131072 at hX
    have hxn := (finite_numerator_sign x hf).2 hxs
    have hd := finite_denominator_positive x hf
    have hJ' : j < 0 := by
      by_cases h : j = 0
      · have hrL := hr.2.1
        rw [hzero h] at hrL
        omega
      · omega
    have hq : (JInt.wrap .i32 (p.val+24)).val = j+151 := by
      rw [hp, show j+127+24 = j+151 by omega]
      exact wrapInt_of_inRange .i32 _ (by change -2147483648 ≤ j+151 ∧ j+151 ≤ 2147483647; omega)
    rw [hq]
    let w := word (j+151)
    let v := FP.mul k tiny
    have hw := scale32_bits (j+151) (by omega) (by omega)
    have hb := (exp32_scale_bounds (j+151) (by omega) (by omega)).2.2 (by omega)
    have hv := exp32_tiny_adjust k hkw
    have hwn := (finite_numerator_sign w hw.1).1 hw.2
    have hVn := (finite_numerator_sign v hv.1).1 hv.2.1
    have hR := (exp32_mul_unit v w hv.1 hw.1 hv.2.1 hw.2).1
    refine ⟨fun _ => hR ?_, fun h => False.elim (by omega)⟩
    change v.toRat.1*w.toRat.1 ≤ ((v.toRat.2*w.toRat.2 : Nat) : Int)
    rw [Int.natCast_mul]
    calc
      _ ≤ v.toRat.1*(8388608*(w.toRat.2 : Int)) := Int.mul_le_mul_of_nonneg_left hb hVn
      _ = (8388608*v.toRat.1)*(w.toRat.2 : Int) := by ac_rfl
      _ ≤ _ := Int.mul_le_mul_of_nonneg_right hv.2.2 (Int.natCast_nonneg _)

open JuliaLean.Proofs.RemainingGaps in
theorem expImpl32_two_unit (x : F32) (hf : x.isfinite = true) :
    (x.toRat.1 ≤ 0 → FP.le (expImpl32 x .two) (FP.ofInt .f32 1) = true) ∧
      (0 ≤ x.toRat.1 → FP.le (FP.ofInt .f32 1) (expImpl32 x .two) = true) := by
  have hn := UnitValue.finite_not_nan x hf
  let u := maxExp32 .two
  let l := minExp32 .two
  have hu : u.isnan = false ∧ u.signbit = false ∧ u.iszero = false := by decide
  have hl : l.isnan = false ∧ l.signbit = true ∧ l.iszero = false := by decide
  by_cases hhi : FP.lt u x = true
  · have hs : x.signbit = false := by
      cases hs : x.signbit
      · rfl
      · change Fl.lt u x = true at hhi
        simp [Fl.lt, hn, hu.1, hu.2.1, hu.2.2, hs] at hhi
    have hz : x.iszero = false := by
      cases hz : x.iszero
      · rfl
      · have he := DivisionZero.iszero_encoding x hz
        rw [hs] at he
        rw [he] at hhi
        exact False.elim ((show FP.lt u (Fl.zero false : F32) = false by decide).symm.trans hhi |> Bool.false_ne_true)
    have hp := finite_nonzero_numerator x hf hz
    have hnon := (finite_numerator_sign x hf).1 hs
    change FP.lt (maxExp32 .two) x = true at hhi
    simp only [expImpl32, hhi, ite_true]
    exact ⟨fun h => False.elim (by omega), fun _ => by decide⟩
  · have hhi' := Bool.eq_false_iff.mpr hhi
    by_cases hlo : FP.lt x l = true
    · have hs : x.signbit = true := by
        cases hs : x.signbit
        · change Fl.lt x l = true at hlo
          simp [Fl.lt, hn, hl.1, hl.2.1, hl.2.2, hs] at hlo
        · rfl
      have hz : x.iszero = false := by
        cases hz : x.iszero
        · rfl
        · have he := DivisionZero.iszero_encoding x hz
          rw [hs] at he
          rw [he] at hlo
          exact False.elim ((show FP.lt (Fl.zero true : F32) l = false by decide).symm.trans hlo |> Bool.false_ne_true)
      have hp := finite_nonzero_numerator x hf hz
      have hnon := (finite_numerator_sign x hf).2 hs
      change FP.lt (maxExp32 .two) x = false at hhi'
      change FP.lt x (minExp32 .two) = true at hlo
      simp only [expImpl32, hhi', hlo, Bool.false_eq_true, ite_false, ite_true]
      exact ⟨fun _ => by decide, fun h => False.elim (by omega)⟩
    · exact exp32_middle_unit x hn hhi' (Bool.eq_false_iff.mpr hlo)

theorem Exponential32NonnegativeReasonable_proven : Exponential32NonnegativeReasonable :=
  Exponential32NonnegativeReasonable_weaken Exponential32Nonnegative_proven

open RoundBound JuliaLean.Proofs.RemainingGaps in
private theorem exp32_inf_mul_kernel (x : F32) (hx : Box32 1 11903921 x) :
    FP.mul (FP.inf .f32) x = FP.inf .f32 := by
  let y := FP.toD x
  let a := x.toRat.1
  let d := x.toRat.2
  have hd : (0 : Int) < d := Int.natCast_pos.mpr (finite_denominator_positive x hx.1)
  have hp : 0 < a := by
    have h := hx.2.1
    change (1 : Int)*(d : Int) ≤ 8388608*a at h
    omega
  have hf : y.isfinite = true := (widen32_exact x hx.1).1
  have he : y.toRat.1 * (d : Int) = a*(y.toRat.2 : Int) := (widen32_exact x hx.1).2
  have hyz : y.iszero = false := by
    cases hz : y.iszero
    · rfl
    · have h := DivisionZero.numerator_of_iszero .f64 (Fl.ofF64 y)
        (by change (Fl.ofF64 y).iszero = true; rw [UnitValue.ofF64_iszero]; exact hz)
      change (Fl.ofF64 y).toRat.1 = 0 at h
      rw [UnitValue.ofF64_toRat] at h
      rw [h, Int.zero_mul] at he
      exact False.elim ((Int.ne_of_gt (Int.mul_pos hp (Int.natCast_pos.mpr
        (Binary64Zeros.finite_denominator y hf)))) he.symm)
  have hs : y.signbit = false := by
    change Float.F64.signbit (Fl.toF64 (Fl.convert x : FV .f64)) = false
    rw [Binary64Rounding.toF64_signbit,
      RationalRounding.convert_sign .f32 .f64 x (UnitValue.finite_not_nan x hx.1)]
    exact hx.nonnegative _ _ _ (by decide)
  change FP.ofD (Float.F64.mul (FP.toD (FP.inf .f32)) y) = FP.inf .f32
  rw [show FP.toD (FP.inf .f32) = Float.F64.inf false by decide]
  rw [show Float.F64.mul (Float.F64.inf false) y = Float.F64.inf false by
    simp only [Float.F64.mul, show (Float.F64.inf false).isnan = false by decide,
      show (Float.F64.inf false).isinf = true by decide,
      show (Float.F64.inf false).iszero = false by decide,
      show (Float.F64.inf false).signbit = false by decide,
      Binary64Zeros.finite_not_nan y hf, hyz, hs, Bool.false_eq_true,
      Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or, ite_false, ite_true, bne_self_eq_false]]
  rfl

open RoundBound in
theorem expImplFast32_nonnegative (b : ExpBase) (x : F32) (hn : x.isnan = false) :
    (expImplFast32 x b).isnan = false ∧ (expImplFast32 x b).signbit = false := by
  by_cases hhi : FP.le (maxExp32 b) x = true
  · simpa only [expImplFast32, hhi, ite_true] using expAppendix_inf_shape .f32
  by_cases hlo : FP.le x (FP.neg (subnormExp32 b)) = true
  · simpa only [expImplFast32, ite_eq_right hhi, hlo, ite_true] using expAppendix_zero_shape .f32
  have hhi' : FP.lt (maxExp32 b) x = false := by
    have h : FP.le (maxExp32 b) x = false := Bool.eq_false_iff.mpr hhi
    exact (Bool.or_eq_false_iff.mp h).1
  have hlo' : FP.lt x (minExp32 b) = false := by
    cases hs : x.signbit
    · have hm : (minExp32 b).signbit = true := by cases b <;> decide
      simp [FP.lt, Fl.lt, hs, hm]
    · let t := FP.neg (subnormExp32 b)
      have ht : t.isnan = false ∧ t.signbit = true ∧ t.iszero = false ∧
          t.toBits < (minExp32 b).toBits := by cases b <;> decide
      have ht' : FP.lt x t = false := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hlo)).1
      have hb : x.toBits ≤ t.toBits := by
        simpa [FP.lt, Fl.lt, hn, hs, ht.1, ht.2.1, ht.2.2.1] using ht'
      have hm : (minExp32 b).isnan = false ∧ (minExp32 b).signbit = true ∧
          (minExp32 b).iszero = false := by cases b <;> decide
      simp [FP.lt, Fl.lt, hn, hs, hm.1, hm.2.1, hm.2.2,
        Nat.not_lt_of_ge (Nat.le_trans hb (Nat.le_of_lt ht.2.2.2))]
  let n := FP.roundI (FP.mul x (logBInv32 b))
  let j := (FP.unsafeTrunc .i32 n).val
  let r := FP.muladd n (logBL32 b) (FP.muladd n (logBU32 b) x)
  let k := expbKernel32 b r
  let word (q : Int) : F32 := JuliaLean.base.float.bitcast_to_float .f32
    (JInt.wrap .u32 ((JInt.wrap .i32 q).val*2^23))
  obtain ⟨bound, hnormal, _, hr⟩ := Float32Reduction.reduce b x hn hhi' hlo'
  have hjlo : -126 ≤ j := hnormal (Bool.eq_false_iff.mpr hlo)
  have hjhi : j ≤ 128 := bound.2
  have hk : Box32 1 11903921 k := expbKernel32_box b r hr
  have he : expImplFast32 x b = FP.mul (word (j+127)) k := by
    simp only [expImplFast32, ite_eq_right hhi, ite_eq_right hlo]
    rfl
  rw [he]
  by_cases h : j = 128
  · rw [h, show word (128+127) = FP.inf .f32 by rfl, exp32_inf_mul_kernel k hk]
    exact expAppendix_inf_shape .f32
  · have hscale := scale32_bits (j+127) (by omega) (by omega)
    exact mul32_nonnegative _ _ hscale.1 hk.1 hscale.2 (hk.nonnegative _ _ _ (by decide))

theorem Exponential64Nonnegative_proven : Exponential64Nonnegative :=
  Float64Nonnegative.expImpl64_nonnegative

theorem FastExponentialNonnegative_proven : FastExponentialNonnegative :=
  ⟨Float64Nonnegative.expImplFast64_nonnegative, expImplFast32_nonnegative⟩

theorem PublicExponentialNonnegative_proven : PublicExponentialNonnegative :=
  PublicExponentialNonnegative_iff_components.mpr
    ⟨Exponential64Nonnegative_proven, Exponential32Nonnegative_proven, Exponential16Nonnegative_proven⟩

theorem PublicFastExponentialNonnegative_proven : PublicFastExponentialNonnegative :=
  PublicFastExponentialNonnegative_iff_internal.mpr FastExponentialNonnegative_proven

theorem Exponential64NonnegativeReasonable_proven : Exponential64NonnegativeReasonable :=
  Exponential64NonnegativeReasonable_weaken Exponential64Nonnegative_proven

theorem FastExponentialNonnegativeReasonable_proven : FastExponentialNonnegativeReasonable :=
  FastExponentialNonnegativeReasonable_weaken FastExponentialNonnegative_proven

theorem PublicExponentialNonnegativeReasonable_proven : PublicExponentialNonnegativeReasonable :=
  PublicExponentialNonnegativeReasonable_weaken PublicExponentialNonnegative_proven

theorem PublicFastExponentialNonnegativeReasonable_proven : PublicFastExponentialNonnegativeReasonable :=
  PublicFastExponentialNonnegativeReasonable_weaken PublicFastExponentialNonnegative_proven

def entries : List Entry := [
  { id := "exp-reduction-thresholds", juliaFile := "base/special/exp.jl"
    juliaFns := ["MAGIC_ROUND_CONST", "MAX_EXP", "MIN_EXP", "SUBNORM_EXP"]
    statement := "The rounding offsets have their exact integer values and the exponential overflow, underflow and subnormal thresholds have the required signs and order."
    source := "base/special/exp.jl:6-33", status := .proven
    prop := ``ReductionThresholds, thm := some ``reductionThresholds_proven },
  { id := "exp-logarithmic-reduction-constants", juliaFile := "base/special/exp.jl"
    juliaFns := ["LogBo256INV", "LogBo256U", "LogBo256L", "LogBINV", "LogBU", "LogBL", "LogB"]
    statement := "Logarithmic range-reduction constants are finite with the expected signs, and base-two low corrections are zero."
    source := "base/special/exp.jl:36-70", status := .proven
    prop := ``LogarithmicReductionConstants, thm := some ``logarithmicReductionConstants_proven },
  { id := "exp-reduced-kernel64-sign", juliaFile := "base/special/exp.jl"
    juliaFns := ["expm1b_kernel"]
    statement := "For every finite reduced argument with magnitude at most 2^-8, the Float64 exponential-minus-one kernel is finite and has the input sign."
    source := "base/special/exp.jl:73-84", status := .proven
    thm := some ``ReducedKernel64Sign_proven
    prop := ``ReducedKernel64Sign,
    rprop := some ``ReducedKernel64SignReasonable, rweaken := some ``ReducedKernel64SignReasonable_weaken,
    rstatus := .proven, rthm := some ``ReducedKernel64SignReasonable_proven },
  { id := "exp-reduced-kernel32-range", juliaFile := "base/special/exp.jl"
    juliaFns := ["expb_kernel"]
    statement := "For every finite reduced argument with magnitude at most 2^-8, the Float32 exponential kernel is positive and finite."
    source := "base/special/exp.jl:86-100", status := .proven
    thm := some ``ReducedKernel32Range_proven
    prop := ``ReducedKernel32Range,
    rprop := some ``ReducedKernel32RangeReasonable, rweaken := some ``ReducedKernel32RangeReasonable_weaken,
    rstatus := .proven, rthm := some ``ReducedKernel32RangeReasonable_proven },
  { id := "exp-table-value-ranges", juliaFile := "base/special/exp.jl"
    juliaFns := ["table_unpack"]
    statement := "For every Int32 index, table unpacking returns a finite high component in [1,2) and a positive finite low component below 2^-51."
    source := "base/special/exp.jl:178-184", status := .proven
    prop := ``TableValueRanges, thm := some ``tableValueRanges_proven },
  { id := "exp-float64-nonnegative", juliaFile := "base/special/exp.jl"
    juliaFns := ["exp_impl(::Float64,base)"]
    statement := "For every non-NaN Float64 input and exponential base, the result is non-NaN and nonnegative."
    source := "base/special/exp.jl:207-231", status := .proven
    prop := ``Exponential64Nonnegative, thm := some ``Exponential64Nonnegative_proven,
    rprop := some ``Exponential64NonnegativeReasonable, rweaken := some ``Exponential64NonnegativeReasonable_weaken,
    rstatus := .proven, rthm := some ``Exponential64NonnegativeReasonable_proven },
  { id := "exp-extended-exceptional-values", juliaFile := "base/special/exp.jl"
    juliaFns := ["exp_impl(::Float64,::Float64,base)"]
    statement := "The extended Float64 exponential preserves NaN inputs and returns positive infinity or zero at the overflow and underflow thresholds, independently of the low component."
    source := "base/special/exp.jl:233-259", status := .proven
    prop := ``ExtendedExponentialExceptionalValues, thm := some ``extendedExponentialExceptionalValues_proven },
  { id := "exp-fast-nonnegative", juliaFile := "base/special/exp.jl"
    juliaFns := ["exp_impl_fast"]
    statement := "For every non-NaN Float32 or Float64 input and exponential base, the fast exponential result is non-NaN and nonnegative."
    source := "base/special/exp.jl:260-274,297-308", status := .proven
    prop := ``FastExponentialNonnegative, thm := some ``FastExponentialNonnegative_proven,
    rprop := some ``FastExponentialNonnegativeReasonable, rweaken := some ``FastExponentialNonnegativeReasonable_weaken,
    rstatus := .proven, rthm := some ``FastExponentialNonnegativeReasonable_proven },
  { id := "exp-float32-nonnegative", juliaFile := "base/special/exp.jl"
    juliaFns := ["exp_impl(::Float32,base)"]
    statement := "For every non-NaN Float32 input and exponential base, the result is non-NaN and nonnegative."
    source := "base/special/exp.jl:276-295", status := .proven
    prop := ``Exponential32Nonnegative, thm := some ``Exponential32Nonnegative_proven,
    rprop := some ``Exponential32NonnegativeReasonable, rweaken := some ``Exponential32NonnegativeReasonable_weaken,
    rstatus := .proven, rthm := some ``Exponential32NonnegativeReasonable_proven },
  { id := "exp-float16-nonnegative", juliaFile := "base/special/exp.jl"
    juliaFns := ["exp_impl(::Float16,base)"]
    statement := "For every non-NaN Float16 input and exponential base, the result is non-NaN and nonnegative."
    source := "base/special/exp.jl:310-323", status := .proven
    prop := ``Exponential16Nonnegative, thm := some ``Exponential16Nonnegative_proven,
    rprop := some ``Exponential16NonnegativeReasonable, rweaken := some ``Exponential16NonnegativeReasonable_weaken,
    rstatus := .proven, rthm := some ``Exponential16NonnegativeReasonable_proven },
  { id := "exp-public-nonnegative", juliaFile := "base/special/exp.jl"
    juliaFns := ["exp2", "exp", "exp10"]
    statement := "For every non-NaN native floating input, public exponential functions return non-NaN nonnegative values."
    source := "base/special/exp.jl:329", status := .proven
    prop := ``PublicExponentialNonnegative, thm := some ``PublicExponentialNonnegative_proven,
    rprop := some ``PublicExponentialNonnegativeReasonable, rweaken := some ``PublicExponentialNonnegativeReasonable_weaken,
    rstatus := .proven, rthm := some ``PublicExponentialNonnegativeReasonable_proven },
  { id := "exp-public-fast-nonnegative", juliaFile := "base/special/exp.jl"
    juliaFns := ["exp2_fast", "exp_fast", "exp10_fast"]
    statement := "For every non-NaN Float32 or Float64 input, public fast exponential functions return non-NaN nonnegative values."
    source := "base/special/exp.jl:330", status := .proven
    prop := ``PublicFastExponentialNonnegative, thm := some ``PublicFastExponentialNonnegative_proven,
    rprop := some ``PublicFastExponentialNonnegativeReasonable, rweaken := some ``PublicFastExponentialNonnegativeReasonable_weaken,
    rstatus := .proven, rthm := some ``PublicFastExponentialNonnegativeReasonable_proven },
  { id := "exp-integer-power-of-two", juliaFile := "base/special/exp.jl"
    juliaFns := ["exp2(::BitInteger)"]
    statement := "Integer exp2 returns the exact representable power of two, positive infinity above exponent 1023, and zero below exponent -1074."
    source := "base/special/exp.jl:391-405", status := .proven
    prop := ``IntegerPowerOfTwo, thm := some ``integerPowerOfTwo_proven },
  { id := "exp-expm1-reduction-constants", juliaFile := "base/special/exp.jl"
    juliaFns := ["MAX_EXP", "MIN_EXP", "Ln2INV", "Ln2"]
    statement := "Exponential-minus-one limits and logarithm constants are finite with the required signs in every native floating format."
    source := "base/special/exp.jl:408-418", status := .proven
    prop := ``Expm1ReductionConstants, thm := some ``expm1ReductionConstants_proven },
  { id := "exp-expm1-small64-sign", juliaFile := "base/special/exp.jl"
    juliaFns := ["expm1_small(::Float64)"]
    statement := "Across its complete reduction interval, the Float64 small exponential-minus-one kernel is finite and preserves input sign with or without hardware FMA."
    source := "base/special/exp.jl:421-427", status := .proven
    prop := ``Expm1Small64Sign, thm := some ``Expm1Small64Sign_proven,
    rprop := some ``Expm1Small64SignReasonable, rweaken := some ``Expm1Small64SignReasonable_weaken,
    rstatus := .proven, rthm := some ``Expm1Small64SignReasonable_proven },
  { id := "exp-expm1-small32-sign", juliaFile := "base/special/exp.jl"
    juliaFns := ["expm1_small(::Float32)"]
    statement := "Across its complete reduction interval, the Float32 small exponential-minus-one kernel is finite and preserves input sign with or without hardware FMA."
    source := "base/special/exp.jl:428-433", status := .proven
    prop := ``Expm1Small32Sign, thm := some ``Expm1Small32Sign_proven,
    rprop := some ``Expm1Small32SignReasonable, rweaken := some ``Expm1Small32SignReasonable_weaken,
    rstatus := .proven, rthm := some ``Expm1Small32SignReasonable_proven },
  { id := "exp-expm1-float64-range", juliaFile := "base/special/exp.jl"
    juliaFns := ["expm1(::Float64)"]
    statement := "Every non-NaN Float64 input produces a non-NaN exponential-minus-one value at least -1, with either hardware-FMA setting."
    source := "base/special/exp.jl:435-459", status := .proven
    prop := ``Expm164Range, thm := some ``Expm164Range_proven,
    rprop := some ``Expm164RangeReasonable, rweaken := some ``Expm164RangeReasonable_weaken,
    rstatus := .proven, rthm := some ``Expm164RangeReasonable_proven },
  { id := "exp-expm1-float32-range", juliaFile := "base/special/exp.jl"
    juliaFns := ["expm1(::Float32)"]
    statement := "Every non-NaN Float32 input produces a non-NaN exponential-minus-one value at least -1, with either hardware-FMA setting."
    source := "base/special/exp.jl:461-476", status := .proven
    prop := ``Expm132Range, thm := some ``Expm132Range_proven,
    rprop := some ``Expm132RangeReasonable, rweaken := some ``Expm132RangeReasonable_weaken,
    rstatus := .proven, rthm := some ``Expm132RangeReasonable_proven },
  { id := "exp-expm1-float16-range", juliaFile := "base/special/exp.jl"
    juliaFns := ["expm1(::Float16)"]
    statement := "Every non-NaN Float16 input produces a non-NaN exponential-minus-one value at least -1."
    source := "base/special/exp.jl:478-492", status := .proven
    prop := ``Expm116Range, thm := some ``Expm116Range_proven,
    rprop := some ``Expm116RangeReasonable, rweaken := some ``Expm116RangeReasonable_weaken,
    rstatus := .proven, rthm := some ``Expm116RangeReasonable_proven }
]

end JuliaLean.Proofs.base.special.exp
