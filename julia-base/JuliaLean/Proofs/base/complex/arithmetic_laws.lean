import JuliaLean.Proofs.base.complex.binary64

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex

open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.Registry JuliaLean.base.complex

/-! ## 7-14: Proven properties (preserved and strengthened from `JuliaLean.Complex`) -/

/-- `conj(conj(z))` is bit-identical to `z` on `ComplexF64` and `Complex (JInt t)`, and `conj` is a ring automorphism on `Complex (JInt t)`. -/
def ConjInvolution : Prop :=
  (∀ z : ComplexF64, conj_Complex F64.neg (conj_Complex F64.neg z) = z) ∧
  (∀ (t : IntTy) (z : Complex (JInt t)), conj_Complex Neg.neg (conj_Complex Neg.neg z) = z) ∧
  (∀ (t : IntTy) (z w : Complex (JInt t)),
    conj_Complex Neg.neg (add_Complex (· + ·) z w) =
      add_Complex (· + ·) (conj_Complex Neg.neg z) (conj_Complex Neg.neg w) ∧
    conj_Complex Neg.neg (sub_Complex (· - ·) z w) =
      sub_Complex (· - ·) (conj_Complex Neg.neg z) (conj_Complex Neg.neg w) ∧
    conj_Complex Neg.neg (mul_Complex (· * ·) (· - ·) (· + ·) z w) =
      mul_Complex (· * ·) (· - ·) (· + ·) (conj_Complex Neg.neg z) (conj_Complex Neg.neg w))

theorem conjInvolution_proven : ConjInvolution := by
  refine ⟨?_, ?_, ?_⟩
  · intro z; cases z; simp [conj_Complex, real_Complex, imag_Complex, neg_neg_f64]
  · intro t z; cases z; simp [conj_Complex, real_Complex, imag_Complex, neg_neg_jint]
  · intro t z w
    refine ⟨?_, ?_, ?_⟩
    · ext <;> simp [conj_Complex, add_Complex, real_Complex, imag_Complex]
      congr 1; omega
    · ext <;> simp [conj_Complex, sub_Complex, real_Complex, imag_Complex]
      congr 1; omega
    · ext <;> simp [conj_Complex, mul_Complex, real_Complex, imag_Complex]
      · congr 1; grind
      · congr 1; grind

/-- `isequal` implies equal `hash` for complex/complex and complex/real pairs in both argument orders. -/
def HashIsequal : Prop := ∀ H : F64 → UInt64 → UInt64,
  (∀ x y h, F64.isequal x y = true → H x h = H y h) →
  ∀ hImag h : UInt64,
    let h0 := hash_0_imag H Fl64.pzero
    (∀ z w : ComplexF64,
      isequal_Complex F64.isequal z w = true →
      hash_Complex H hImag (H Fl64.pzero hImag) z h = hash_Complex H hImag (H Fl64.pzero hImag) w h) ∧
    (∀ (z : ComplexF64) (x : F64),
      isequal_Complex_Real F64.isequal zero_F64 z x = true →
      hash_Complex H hImag (H Fl64.pzero hImag) z h = H x h) ∧
    (∀ (x : F64) (z : ComplexF64),
      isequal_Real_Complex F64.isequal zero_F64 x z = true →
      hash_Complex H hImag (H Fl64.pzero hImag) z h = H x h) ∧
    h0 = H Fl64.pzero h_imag

theorem hashIsequal_proven : HashIsequal := by
  intro H hH hImag h
  refine ⟨?_, ?_, ?_, rfl⟩
  · intro z w hzw
    simp only [isequal_Complex, real_Complex, imag_Complex, Bool.and_eq_true] at hzw
    unfold hash_Complex real_Complex imag_Complex
    rw [hH z.im w.im hImag hzw.2, hH z.re w.re _ hzw.1]
  · intro z x hzx
    simp only [isequal_Complex_Real, zero_F64, real_Complex, imag_Complex, Bool.and_eq_true] at hzx
    unfold hash_Complex real_Complex imag_Complex
    rw [hH z.im Fl64.pzero hImag hzx.2, hH z.re x _ hzx.1]
    simp [UInt64.xor_assoc, UInt64.xor_self]
  · intro x z hxz
    simp only [isequal_Real_Complex, zero_F64, real_Complex, imag_Complex, Bool.and_eq_true] at hxz
    unfold hash_Complex real_Complex imag_Complex
    rw [← hH Fl64.pzero z.im hImag hxz.2, ← hH x z.re _ hxz.1]
    simp [UInt64.xor_assoc, UInt64.xor_self]

/-- `isequal(z, real(z))` implies `isreal(z)`, for non-NaN real part `isreal(z) == (z == real(z))`, complex/real equality is symmetric, range membership `z in r` requires `isreal(z)`, and converting a complex number to a real type succeeds iff `isreal(z)`. -/
def IsrealDoc : Prop := ∀ z : ComplexF64,
  (isequal_Complex_Real F64.isequal zero_F64 z (real_Complex z) = true →
    isreal_Complex F64.iszero z = true) ∧
  (F64.isnan (real_Complex z) = false →
    isreal_Complex F64.iszero z = eq_Complex_Real F64.iszero F64.eq z (real_Complex z)) ∧
  (∀ x : F64, eq_Complex_Real F64.iszero F64.eq z x = eq_Real_Complex F64.iszero F64.eq x z) ∧
  (∀ w : ComplexF64, eq_Complex F64.eq z w = (F64.eq z.re w.re && F64.eq z.im w.im)) ∧
  (∀ (r : List F64), isreal_Complex F64.iszero z = false →
    in_Complex_AbstractRange F64.iszero mem_List_F64 z r = false) ∧
  (Type_T_Complex (isreal_Complex F64.iszero) .ok "Float64" z =
    if isreal_Complex F64.iszero z then .ok (real_Complex z) else .error (.inexactError "Float64"))

theorem isrealDoc_proven : IsrealDoc := by
  intro z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hz
    simp only [isequal_Complex_Real, zero_F64, real_Complex, imag_Complex, Bool.and_eq_true] at hz
    have h2 := hz.2
    have hn : F64.isnan Fl64.pzero = false := by decide
    simp only [F64.isequal, hn, Bool.and_false, Bool.false_or, beq_iff_eq] at h2
    have him : z.im = Fl64.pzero := BitVec.eq_of_toNat_eq h2
    simp only [isreal_Complex, imag_Complex, him]
    decide
  · intro hn
    simp only [eq_Complex_Real, real_Complex, eq_self_of_not_nan z.re hn, Bool.and_true]
  · intro x; rfl
  · intro w; rfl
  · intro r hnr
    simp [in_Complex_AbstractRange, hnr]
  · rfl

/-- `false * z` and `z * false` are signed zeros in both components (retaining component signbits and clearing NaNs/Infs), and `true * z = z * true = z`. -/
def FalseStrongZero : Prop := ∀ z : ComplexF64,
  iszero_Complex F64.iszero (mul_Bool_Complex Fl64.mulBool false z) = true ∧
  isnan_Complex F64.isnan (mul_Bool_Complex Fl64.mulBool false z) = false ∧
  F64.signbit (real_Complex (mul_Bool_Complex Fl64.mulBool false z)) = F64.signbit (real_Complex z) ∧
  F64.signbit (imag_Complex (mul_Bool_Complex Fl64.mulBool false z)) = F64.signbit (imag_Complex z) ∧
  iszero_Complex F64.iszero (mul_Complex_Bool Fl64.mulBoolRight z false) = true ∧
  isnan_Complex F64.isnan (mul_Complex_Bool Fl64.mulBoolRight z false) = false ∧
  mul_Bool_Complex Fl64.mulBool true z = z ∧
  mul_Complex_Bool Fl64.mulBoolRight z true = z

theorem falseStrongZero_proven : FalseStrongZero := by
  have key : ∀ y : F64,
      F64.iszero (Fl64.mulBool false y) = true ∧ F64.isnan (Fl64.mulBool false y) = false := by
    intro y
    simp only [Fl64.mulBool, Fl64.copysign, Bool.false_eq_true, ↓reduceIte]
    split <;> decide
  have keyR : ∀ y : F64,
      F64.iszero (Fl64.mulBoolRight y false) = true ∧ F64.isnan (Fl64.mulBoolRight y false) = false := by
    intro y
    simp only [Fl64.mulBoolRight, Fl64.copysign, Bool.false_eq_true, ↓reduceIte]
    split <;> decide
  intro z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [iszero_Complex, mul_Bool_Complex, real_Complex, imag_Complex, (key z.re).1, (key z.im).1]
  · simp [isnan_Complex, mul_Bool_Complex, real_Complex, imag_Complex, (key z.re).2, (key z.im).2]
  · simp [mul_Bool_Complex, real_Complex, Fl64.mulBool, signbit_copysign]
  · simp [mul_Bool_Complex, imag_Complex, Fl64.mulBool, signbit_copysign]
  · simp [iszero_Complex, mul_Complex_Bool, real_Complex, imag_Complex, (keyR z.re).1, (keyR z.im).1]
  · simp [isnan_Complex, mul_Complex_Bool, real_Complex, imag_Complex, (keyR z.re).2, (keyR z.im).2]
  · cases z; rfl
  · cases z; rfl

/-- `Complex{Bool}` multiplication and mixed `Bool`/`Real`/`Complex{Bool}` and `Bool`/`Complex` arithmetic agree with promotion to integer complex numbers, and `im * im == -1 + 0im`. -/
def BoolMulPromotes : Prop :=
  (∀ z w : Complex Bool,
    mul_ComplexBool z w =
      mul_Complex (· * ·) (· - ·) (· + ·) (toComplexInt_Bool z) (toComplexInt_Bool w)) ∧
  mul_ComplexBool im im = ⟨JInt.lit .i64 (-1), JInt.lit .i64 0⟩ ∧
  (∀ (b : Bool) (z : Complex Bool),
    let bi : Complex (JInt .i64) := ⟨JInt.lit .i64 (if b then 1 else 0), JInt.lit .i64 0⟩
    add_Bool_ComplexBool b z = add_Complex (· + ·) bi (toComplexInt_Bool z) ∧
    add_ComplexBool_Bool z b = add_Complex (· + ·) (toComplexInt_Bool z) bi ∧
    sub_Bool_ComplexBool b z = sub_Complex (· - ·) bi (toComplexInt_Bool z) ∧
    sub_ComplexBool_Bool z b = sub_Complex (· - ·) (toComplexInt_Bool z) bi ∧
    toComplexInt_Bool (mul_Bool_ComplexBool b z) =
      mul_Complex (· * ·) (· - ·) (· + ·) bi (toComplexInt_Bool z) ∧
    toComplexInt_Bool (mul_ComplexBool_Bool z b) =
      mul_Complex (· * ·) (· - ·) (· + ·) (toComplexInt_Bool z) bi) ∧
  (∀ (x : JInt .i64) (z : Complex Bool),
    let xi : Complex (JInt .i64) := ⟨x, JInt.lit .i64 0⟩
    add_Real_ComplexBool add_JInt_Bool promote_Int_Bool x z =
      add_Complex (· + ·) xi (toComplexInt_Bool z) ∧
    add_ComplexBool_Real add_Bool_JInt promote_Int_Bool z x =
      add_Complex (· + ·) (toComplexInt_Bool z) xi ∧
    sub_Real_ComplexBool sub_JInt_Bool oftype_JInt_Bool Neg.neg x z =
      sub_Complex (· - ·) xi (toComplexInt_Bool z) ∧
    sub_ComplexBool_Real sub_Bool_JInt promote_Int_Bool z x =
      sub_Complex (· - ·) (toComplexInt_Bool z) xi ∧
    mul_Real_ComplexBool mul_JInt_Bool x z =
      mul_Complex (· * ·) (· - ·) (· + ·) xi (toComplexInt_Bool z) ∧
    mul_ComplexBool_Real mul_Bool_JInt z x =
      mul_Complex (· * ·) (· - ·) (· + ·) (toComplexInt_Bool z) xi) ∧
  (∀ (t : IntTy) (b : Bool) (z : Complex (JInt t)),
    let bi : Complex (JInt t) := ⟨ofBool_JInt t b, JInt.lit t 0⟩
    add_Bool_Complex add_Bool_JInt promote_same b z =
      add_Complex (· + ·) bi z ∧
    add_Complex_Bool add_JInt_Bool promote_same z b =
      add_Complex (· + ·) z bi ∧
    sub_Bool_Complex sub_Bool_JInt Neg.neg promote_same b z =
      sub_Complex (· - ·) bi z ∧
    sub_Complex_Bool sub_JInt_Bool promote_same z b =
      sub_Complex (· - ·) z bi)

theorem boolMulPromotes_proven : BoolMulPromotes := by
  refine ⟨?_, by decide, ?_, ?_, ?_⟩
  · intro z w
    cases z with | mk a b => cases w with | mk c d =>
      cases a <;> cases b <;> cases c <;> cases d <;> decide
  · intro b z
    cases z with | mk re im =>
      cases b <;> cases re <;> cases im <;> decide
  · intro x z
    cases z with | mk re im =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (cases re <;> cases im <;> ext <;>
          simp [add_Real_ComplexBool, add_ComplexBool_Real, sub_Real_ComplexBool,
            sub_ComplexBool_Real, mul_Real_ComplexBool, mul_ComplexBool_Real,
            add_JInt_Bool, add_Bool_JInt, sub_JInt_Bool, sub_Bool_JInt,
            mul_JInt_Bool, mul_Bool_JInt, oftype_JInt_Bool, ofBool_JInt,
            complexOfPromoted, promote_Int_Bool, toComplexInt_Bool,
            add_Complex, sub_Complex, mul_Complex, real_Complex, imag_Complex] <;>
          try (congr 1; decide))
  · intro t b z
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      ext <;> simp [add_Bool_Complex, add_Complex_Bool, sub_Bool_Complex, sub_Complex_Bool,
        add_Bool_JInt, add_JInt_Bool, sub_Bool_JInt, sub_JInt_Bool, ofBool_JInt, promote_same,
        complexOfPromoted, add_Complex, sub_Complex, real_Complex, imag_Complex]

/-- `abs(conj(z))` and `abs(-z)` are bit-identical to `abs(z)` on `ComplexF64`, and `abs2(conj(z)) = abs2(-z) = abs2(z)` on `Complex (JInt t)` and non-NaN `ComplexF64`. -/
def AbsConjNeg : Prop :=
  (∀ z : ComplexF64,
    abs_Complex Fl64.hypot (conj_Complex F64.neg z) = abs_Complex Fl64.hypot z ∧
    abs_Complex Fl64.hypot (neg_Complex F64.neg z) = abs_Complex Fl64.hypot z) ∧
  (∀ z : ComplexF64, F64.isnan z.re = false → F64.isnan z.im = false →
    abs2_Complex F64.mul F64.add (conj_Complex F64.neg z) = abs2_Complex F64.mul F64.add z ∧
    abs2_Complex F64.mul F64.add (neg_Complex F64.neg z) = abs2_Complex F64.mul F64.add z) ∧
  (∀ (t : IntTy) (z : Complex (JInt t)),
    abs2_Complex (· * ·) (· + ·) (conj_Complex Neg.neg z) = abs2_Complex (· * ·) (· + ·) z ∧
    abs2_Complex (· * ·) (· + ·) (neg_Complex Neg.neg z) = abs2_Complex (· * ·) (· + ·) z)

theorem absConjNeg_proven : AbsConjNeg := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    unfold abs_Complex conj_Complex neg_Complex real_Complex imag_Complex
    exact ⟨hypot_neg_right z.re z.im, (hypot_neg_left z.re (F64.neg z.im)).trans (hypot_neg_right z.re z.im)⟩
  · intro z hre him
    unfold abs2_Complex conj_Complex neg_Complex real_Complex imag_Complex
    rw [mul_neg_neg_of_not_nan z.im z.im him him, mul_neg_neg_of_not_nan z.re z.re hre hre]
    exact ⟨rfl, rfl⟩
  · intro t z
    have hsq : ∀ x : JInt t, (-x) * (-x) = x * x := by
      intro x
      apply Subtype.ext
      change wrapInt t (wrapInt t (-x.val) * wrapInt t (-x.val)) = wrapInt t (x.val * x.val)
      rw [wrapInt_mul_left, wrapInt_mul_right]
      have : (-x.val) * (-x.val) = x.val * x.val := by grind
      rw [this]
    constructor <;>
      simp only [abs2_Complex, conj_Complex, neg_Complex, real_Complex, imag_Complex, hsq]

/-! ## 15-24: Additional specification properties across `base/complex.jl` -/

/-- `Complex (JInt t)` satisfies commutative ring identities, `z * conj(z) = ⟨abs2(z), 0⟩`, Brahmagupta-Fibonacci multiplicativity `abs2(z * w) = abs2(z) * abs2(w)`, wrapping operator agreement, mixed `Real` embedding, and `muladd` / `_mulsub` agreement. -/
def GaussianRingLaws : Prop := ∀ (t : IntTy) (z w x : Complex (JInt t)) (r s : JInt t),
  let ri : Complex (JInt t) := ⟨r, JInt.lit t 0⟩
  let mma (a b c : JInt t) : JInt t := a * b + c
  pos_Complex id z = z ∧
  add_Complex (· + ·) z w = add_Complex (· + ·) w z ∧
  add_Complex (· + ·) z (neg_Complex Neg.neg z) = ⟨JInt.lit t 0, JInt.lit t 0⟩ ∧
  mul_Complex (· * ·) (· - ·) (· + ·) z w = mul_Complex (· * ·) (· - ·) (· + ·) w z ∧
  mul_Complex (· * ·) (· - ·) (· + ·) z ⟨JInt.lit t 1, JInt.lit t 0⟩ = z ∧
  mul_Complex (· * ·) (· - ·) (· + ·) z (conj_Complex Neg.neg z) =
    ⟨abs2_Complex (· * ·) (· + ·) z, JInt.lit t 0⟩ ∧
  abs2_Complex (· * ·) (· + ·) (mul_Complex (· * ·) (· - ·) (· + ·) z w) =
    abs2_Complex (· * ·) (· + ·) z * abs2_Complex (· * ·) (· + ·) w ∧
  negWrap_Complex Neg.neg z = neg_Complex Neg.neg z ∧
  addWrap_Complex (· + ·) z w = add_Complex (· + ·) z w ∧
  subWrap_Complex (· - ·) z w = sub_Complex (· - ·) z w ∧
  mulWrap_Complex (· * ·) (· - ·) (· + ·) z w = mul_Complex (· * ·) (· - ·) (· + ·) z w ∧
  add_Real_Complex (· + ·) promote_same r z = add_Complex (· + ·) ri z ∧
  add_Complex_Real (· + ·) promote_same z r = add_Complex (· + ·) z ri ∧
  sub_Real_Complex (· - ·) oftype_JInt Neg.neg r z = sub_Complex (· - ·) ri z ∧
  sub_Complex_Real (· - ·) promote_same z r = sub_Complex (· - ·) z ri ∧
  mul_Real_Complex (· * ·) r z = mul_Complex (· * ·) (· - ·) (· + ·) ri z ∧
  mul_Complex_Real (· * ·) z r = mul_Complex (· * ·) (· - ·) (· + ·) z ri ∧
  muladd_Complex_Complex_Complex mma Neg.neg z w x =
    add_Complex (· + ·) (mul_Complex (· * ·) (· - ·) (· + ·) z w) x ∧
  muladd_Complex_Real_Real mma (· * ·) promote_same z r s =
    add_Complex (· + ·) (mul_Complex_Real (· * ·) z r) ⟨s, JInt.lit t 0⟩ ∧
  muladd_Complex_Real_Complex mma z r w =
    add_Complex (· + ·) (mul_Complex_Real (· * ·) z r) w ∧
  muladd_Real_Real_Complex mma promote_same r s z =
    add_Real_Complex (· + ·) promote_same (r * s) z ∧
  muladd_Complex_Complex_Real mma (_mulsub_Real mma Neg.neg) Neg.neg (· * ·) z w r =
    add_Complex_Real (· + ·) promote_same (mul_Complex (· * ·) (· - ·) (· + ·) z w) r

theorem gaussianRingLaws_proven : GaussianRingLaws := by
  intro t z w x r s
  refine ⟨by cases z; rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext <;> simp [add_Complex, real_Complex, imag_Complex] <;> congr 1 <;> omega
  · ext <;> simp [add_Complex, neg_Complex, real_Complex, imag_Complex] <;> congr 1 <;> omega
  · ext <;> simp [mul_Complex, real_Complex, imag_Complex] <;> congr 1 <;> grind
  · cases z; ext <;> simp [mul_Complex, real_Complex, imag_Complex]
  · ext <;> simp [mul_Complex, conj_Complex, abs2_Complex, real_Complex, imag_Complex] <;> congr 1 <;> grind
  · apply Subtype.ext
    simp [mul_Complex, abs2_Complex, real_Complex, imag_Complex]
    congr 1; grind
  · ext <;> simp [add_Real_Complex, promote_same, complexOfPromoted, add_Complex, real_Complex, imag_Complex]
  · ext <;> simp [add_Complex_Real, promote_same, complexOfPromoted, add_Complex, real_Complex, imag_Complex] <;> congr 1 <;> omega
  · ext <;> simp [sub_Real_Complex, oftype_JInt, sub_Complex, real_Complex, imag_Complex]
  · ext <;> simp [sub_Complex_Real, promote_same, complexOfPromoted, sub_Complex, real_Complex, imag_Complex]
  · ext <;> simp [mul_Real_Complex, mul_Complex, real_Complex, imag_Complex]
  · ext <;> simp [mul_Complex_Real, mul_Complex, real_Complex, imag_Complex] <;> congr 1 <;> grind
  · ext <;> simp [muladd_Complex_Complex_Complex, _mulsub_Real, add_Complex, mul_Complex, real_Complex, imag_Complex] <;>
      congr 1 <;> omega
  · ext <;> simp [muladd_Complex_Real_Real, promote_same, complexOfPromoted, add_Complex, mul_Complex_Real, real_Complex, imag_Complex] <;>
      congr 1 <;> grind
  · ext <;> simp [muladd_Complex_Real_Complex, add_Complex, mul_Complex_Real, real_Complex, imag_Complex] <;>
      congr 1 <;> grind
  · rfl
  · ext <;> simp [muladd_Complex_Complex_Real, promote_same, _mulsub_Real, add_Complex_Real, complexOfPromoted, mul_Complex, real_Complex, imag_Complex] <;>
      congr 1 <;> omega


end JuliaLean.Proofs.base.complex
