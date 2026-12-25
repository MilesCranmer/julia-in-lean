import JuliaLean.Proofs.base.complex.binary64

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex

open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.Registry JuliaLean.base.complex

/-- Widening a signed `Complex (JInt t)` (`t` below 128 bits) via `widen(::Type{Complex{T}})` prevents overflow in complex `+` and `-`, and `promote_rule` on `Complex` is commutative, associative, and idempotent. -/
def WidenPromoteLaws : Prop :=
  (∀ (t w : IntTy), widenSignedInt t = some w → ∀ z u : Complex (JInt t),
    ∃ zw uw,
      Complex_T_Complex (constructTypedComplex (fun a => .ok (widen_JInt w a)) (fun a => .ok (widen_JInt w a))) z = .ok zw ∧
      Complex_T_Complex (constructTypedComplex (fun a => .ok (widen_JInt w a)) (fun a => .ok (widen_JInt w a))) u = .ok uw ∧
      widen_Type_Complex widen_IntTy t = .complex w ∧
      fits w (z.re.val + u.re.val) ∧ fits w (z.im.val + u.im.val) ∧
      fits w (z.re.val - u.re.val) ∧ fits w (z.im.val - u.im.val) ∧
      (add_Complex (· + ·) zw uw).re.val = z.re.val + u.re.val ∧
      (add_Complex (· + ·) zw uw).im.val = z.im.val + u.im.val ∧
      (sub_Complex (· - ·) zw uw).re.val = z.re.val - u.re.val ∧
      (sub_Complex (· - ·) zw uw).im.val = z.im.val - u.im.val) ∧
  (∀ t s u : IntTy,
    promote_rule_Complex_Complex IntTy.promote t s = promote_rule_Complex_Real IntTy.promote t s ∧
    promote_rule_Complex_Complex IntTy.promote t s = promote_rule_Complex_Complex IntTy.promote s t ∧
    promote_rule_Complex_Complex IntTy.promote t t = .complex t ∧
    IntTy.promote (IntTy.promote t s) u = IntTy.promote t (IntTy.promote s u))

theorem widenPromoteLaws_proven : WidenPromoteLaws := by
  constructor
  · intro t w hw z u
    have hzr := z.re.property
    have hzi := z.im.property
    have hur := u.re.property
    have hui := u.im.property
    have hadd_re : (JInt.lit w z.re.val + JInt.lit w u.re.val).val = wrapInt w (z.re.val + u.re.val) := by
      change wrapInt w (wrapInt w z.re.val + wrapInt w u.re.val) = _
      rw [wrapInt_add_left, wrapInt_add_right]
    have hadd_im : (JInt.lit w z.im.val + JInt.lit w u.im.val).val = wrapInt w (z.im.val + u.im.val) := by
      change wrapInt w (wrapInt w z.im.val + wrapInt w u.im.val) = _
      rw [wrapInt_add_left, wrapInt_add_right]
    have hsub_re : (JInt.lit w z.re.val - JInt.lit w u.re.val).val = wrapInt w (z.re.val - u.re.val) := by
      change wrapInt w (wrapInt w z.re.val - wrapInt w u.re.val) = _
      rw [wrapInt_sub_left, wrapInt_sub_right]
    have hsub_im : (JInt.lit w z.im.val - JInt.lit w u.im.val).val = wrapInt w (z.im.val - u.im.val) := by
      change wrapInt w (wrapInt w z.im.val - wrapInt w u.im.val) = _
      rw [wrapInt_sub_left, wrapInt_sub_right]
    refine ⟨⟨widen_JInt w z.re, widen_JInt w z.im⟩, ⟨widen_JInt w u.re, widen_JInt w u.im⟩, rfl, rfl, ?_⟩
    dsimp only [add_Complex, sub_Complex, real_Complex, imag_Complex, widen_JInt]
    simp only [widen_Type_Complex, hadd_re, hadd_im, hsub_re, hsub_im, fits]
    cases t <;> simp [widenSignedInt] at hw <;> subst hw <;>
      simp_all [widen_IntTy, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, wrapInt] <;> omega
  · intro t s u
    cases t <;> cases s <;> cases u <;> decide

/-- `isfinite(z) == (!isnan(z) && !isinf(z))` on `ComplexF64`, `isinteger(z)` holds iff `z.im == 0` and `isinteger(z.re)`, embedding a real `x` via `complex(x)` round-trips through `(::Type{T})(z)` while nonzero imaginary parts throw `InexactError`, and type-level `real` and `complex` satisfy `real(complex(T)) = real(T)` and `complex(complex(T)) = complex(T)`. -/
def TypeAndPredicateAlgebra : Prop :=
  (∀ z : ComplexF64,
    isfinite_Complex F64.isfinite z = (!isnan_Complex F64.isnan z && !isinf_Complex F64.isinf z) ∧
    (isinf_Complex F64.isinf z = true → isfinite_Complex F64.isfinite z = false)) ∧
  (∀ (t : IntTy) (z : Complex (JInt t)) (isint : JInt t → Bool),
    (z.im.val ≠ 0 → isinteger_Complex iszero_JInt isint z = false) ∧
    (isinteger_Complex iszero_JInt isint z = true ↔ (z.im.val = 0 ∧ isint z.re = true))) ∧
  (∀ (t : IntTy) (x : JInt t),
    ∃ z,
      complex_Real (fun a => .ok (zero_JInt a)) (Complex_Real_Real (fun a b => .ok (a, b))) x = .ok z ∧
      Complex_Complex z = z ∧
      complex_Complex z = z ∧
      Complex_T_Real (constructTypedComplex .ok (fun n => .ok (JInt.lit t n.val))) x = .ok z ∧
      real_Real x = x ∧
      imag_Real zero_JInt x = JInt.lit t 0 ∧
      isreal_Real x = true ∧
      reim real_Complex imag_Complex z = (x, JInt.lit t 0) ∧
      isreal_Complex iszero_JInt z = true ∧
      iszero_Complex iszero_JInt z = (x.val == 0) ∧
      isone_Complex isone_JInt iszero_JInt z = (x.val == 1) ∧
      Type_T_Complex (isreal_Complex iszero_JInt) convert_JInt_ok t.name z = .ok x) ∧
  (∀ (t : IntTy) (x y : JInt t), y.val ≠ 0 →
    Type_T_Complex (isreal_Complex iszero_JInt) convert_JInt_ok t.name ⟨x, y⟩ =
      .error (.inexactError t.name)) ∧
  (∀ t : IntTy,
    complex_Type_Complex t = complex_Type_Real t ∧
    float_Type_Complex_AbstractFloat t = .complex t ∧
    float_Type_Complex id t = .complex t ∧
    real_Type_Complex fieldtype1_ComplexTy (complex_Type_Real t) =
      real_Type_Real t ∧
    (real_Type_Bottom (R := IntTy)) = .bottom ∧
    (complex_Type_Bottom (R := IntTy)) = .bottom ∧
    real_Type_Bottom_slurp (R := IntTy) [t] = .error (.methodError "real") ∧
    complex_Type_Bottom_slurp (R := IntTy) [t] = .error (.methodError "complex"))

theorem typeAndPredicateAlgebra_proven : TypeAndPredicateAlgebra := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [isfinite_Complex_iff z]
    refine ⟨rfl, ?_⟩
    intro hinf
    simp [hinf]
  · intro t z isint
    constructor
    · intro him
      simp [isinteger_Complex, isreal_Complex, iszero_JInt, imag_Complex, him]
    · simp [isinteger_Complex, isreal_Complex, iszero_JInt, real_Complex, imag_Complex]
  · intro t x
    have h0 : wrapInt t 0 = 0 := by cases t <;> decide
    refine ⟨⟨x, zero_JInt x⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simp [isreal_Complex, iszero_JInt, imag_Complex, zero_JInt, h0]
    · simp [iszero_Complex, iszero_JInt, real_Complex, imag_Complex, zero_JInt, h0]
    · simp [isone_Complex, isone_JInt, iszero_JInt, real_Complex, imag_Complex, zero_JInt, h0]
    · simp [Type_T_Complex, isreal_Complex, iszero_JInt, real_Complex, imag_Complex, zero_JInt, convert_JInt_ok, h0]
  · intro t x y hy
    simp [Type_T_Complex, isreal_Complex, iszero_JInt, imag_Complex, hy]
  · intro t
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `flipsign` and `bswap` are involutions, `read` after `write` on a stream recovers `(z, rest)`, `show` formats compact vs non-compact spacing, strips the leading `'-'` of negative imaginary parts (when `signbit(im) && !isnan(im)`, including `-0.0` and `-Inf`), and inserts `"*"` before `"im"` iff `!(isaSigned || (isaAbstractFloat && isfinite(im)))` (distinguishing `Signed`, `Unsigned`, finite `AbstractFloat`, and non-finite `AbstractFloat` `Inf`/`NaN`), `show_unquoted` wraps `show(z)` in `"(" ... ")"` when `prec >= operator_precedence(:+)` and leaves it unparenthesized when `prec < operator_precedence(:+)`, and `show(io, z::Complex{Bool})` prints `"im"` iff `z = im`. -/
def FlipsignBswapIO : Prop :=
  (∀ (z : ComplexF64) (y : F64),
    flipsign_Complex_Real F64.signbit F64.neg (flipsign_Complex_Real F64.signbit F64.neg z y) y = z) ∧
  (∀ (t : IntTy) (z : Complex (JInt t)) (y : JInt t),
    flipsign_Complex_Real signbit_JInt Neg.neg
      (flipsign_Complex_Real signbit_JInt Neg.neg z y) y = z) ∧
  (∀ (z : ComplexF64),
    bswap_Complex F64.neg (bswap_Complex F64.neg z) = z) ∧
  (∀ (t : IntTy) (z : Complex (JInt t)) (rest : List (JInt t)),
    read_Complex read_List (write_Complex write2_List rest z) = .ok (z, rest)) ∧
  (∀ z : Complex Bool, show_Complex_Bool z = "im" ↔ z = im) ∧
  (∀ (z : ComplexF64) (compact isaSigned isaAbstractFloat : Bool),
    let s := show_Complex show_F64 compact isaSigned isaAbstractFloat F64.isfinite z
    let sep :=
      if F64.signbit z.im && !F64.isnan z.im then (if compact then "-" else " - ")
      else (if compact then "+" else " + ")
    let star := if !(isaSigned || (isaAbstractFloat && (!F64.isnan z.im && !F64.isinf z.im))) then "*" else ""
    s = show_F64 z.re ++ sep ++ show_F64 (F64.abs z.im) ++ star ++ "im" ∧
    s.startsWith "(" = false) ∧
  (∀ (z : ComplexF64) (indent prec : JInt .i64),
    let plusPrec := JInt.lit .i64 11
    let s := show_Complex show_F64 false false true F64.isfinite z
    let u := show_unquoted_Complex plusPrec (show_Complex show_F64 false false true F64.isfinite) z indent prec
    (11 ≤ prec.val → u.startsWith "(" = true ∧ u = "(" ++ s ++ ")") ∧
    (prec.val < 11 → u.startsWith "(" = false ∧ u = s))

theorem show_F64_abs (x : F64) :
    show_F64 (F64.abs x) =
      if F64.isnan x then "NaN"
      else if F64.isinf x then "Inf"
      else if F64.iszero x then "0.0"
      else "1.0" := by
  have hs : F64.signbit (F64.abs x) = false := by
    unfold F64.signbit F64.abs F64.toBits F64.ofBits
    simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have hn : F64.isnan (F64.abs x) = F64.isnan x := by
    unfold F64.isnan F64.exponentField F64.fraction F64.abs F64.toBits F64.ofBits
    simp only [BitVec.toNat_ofNat]
    have h1 : x.toNat % 2^63 % 2^64 / 2^52 % 2048 = x.toNat / 2^52 % 2048 := by omega
    have h2 : x.toNat % 2^63 % 2^64 % 2^52 = x.toNat % 2^52 := by omega
    rw [h1, h2]
  have hi : F64.isinf (F64.abs x) = F64.isinf x := by
    unfold F64.isinf F64.abs F64.toBits F64.ofBits
    simp only [BitVec.toNat_ofNat]
    have : x.toNat % 2^63 % 2^64 % 2^63 % 2^64 = x.toNat % 2^63 % 2^64 := by omega
    rw [this]
  have hz : F64.iszero (F64.abs x) = F64.iszero x := by
    unfold F64.iszero F64.abs F64.toBits F64.ofBits
    simp only [BitVec.toNat_ofNat]
    have : x.toNat % 2^63 % 2^64 % 2^63 % 2^64 = x.toNat % 2^63 % 2^64 := by omega
    rw [this]
  unfold show_F64
  simp [hs, hn, hi, hz]

theorem show_Complex_show_F64_Format (sr nr ir zr si ni ii zi compact isaSigned isaAbstractFloat : Bool) :
    let rStr := (if sr && !nr then "-" else "") ++ (if nr then "NaN" else if ir then "Inf" else if zr then "0.0" else "1.0")
    let iMag := if ni then "NaN" else if ii then "Inf" else if zi then "0.0" else "1.0"
    let iBuf := (if si && !ni then "-" else "") ++ iMag
    let mid :=
      if iBuf.toList.head? == some '-' then
        (if compact then "-" else " - ") ++ String.ofList iBuf.toList.tail
      else
        (if compact then "+" else " + ") ++ iBuf
    let star := if !(isaSigned || (isaAbstractFloat && (!ni && !ii))) then "*" else ""
    let sep := if si && !ni then (if compact then "-" else " - ") else (if compact then "+" else " + ")
    let s := rStr ++ mid ++ star ++ "im"
    (s = rStr ++ sep ++ iMag ++ star ++ "im" ∧ s.startsWith "(" = false) ∧
    ("(" ++ s ++ ")").startsWith "(" = true := by
  cases sr <;> cases nr <;> cases ir <;> cases zr <;>
    cases si <;> cases ni <;> cases ii <;> cases zi <;>
    cases compact <;> cases isaSigned <;> cases isaAbstractFloat <;> simp

theorem flipsignBswapIO_proven : FlipsignBswapIO := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z y
    cases z
    by_cases hs : F64.signbit y = true
    · simp [flipsign_Complex_Real, real_Complex, imag_Complex, hs, neg_neg_f64]
    · simp [flipsign_Complex_Real, hs]
  · intro t z y
    cases z
    by_cases hs : signbit_JInt y = true
    · simp [flipsign_Complex_Real, real_Complex, imag_Complex, hs, neg_neg_jint]
    · simp [flipsign_Complex_Real, hs]
  · intro z
    cases z
    simp [bswap_Complex, real_Complex, imag_Complex, neg_neg_f64]
  · intro t z rest
    cases z
    rfl
  · intro z
    cases z with | mk a b => cases a <;> cases b <;> decide
  · intro z compact isaSigned isaAbstractFloat
    cases z with | mk r i =>
      have hfmt := (show_Complex_show_F64_Format r.signbit r.isnan r.isinf r.iszero
        i.signbit i.isnan i.isinf i.iszero compact isaSigned isaAbstractFloat).1
      rw [show_F64_abs i]
      simp only [show_Complex, show_F64, reim, real_Complex, imag_Complex,
        isfinite_iff_not_nan_not_inf i] at hfmt ⊢
      exact hfmt
  · intro z indent prec
    cases z with | mk r i =>
      have hfmt := show_Complex_show_F64_Format r.signbit r.isnan r.isinf r.iszero
        i.signbit i.isnan i.isinf i.iszero false false true
      constructor
      · intro hp
        have hle : (JInt.lit .i64 11 ≤ prec) := by change 11 ≤ prec.val; exact hp
        unfold show_unquoted_Complex
        simp only [hle, ↓reduceIte, and_true]
        have h2 := hfmt.2
        simp only [show_Complex, show_F64, reim, real_Complex, imag_Complex,
          isfinite_iff_not_nan_not_inf i] at h2 ⊢
        exact h2
      · intro hp
        have hle : ¬ (JInt.lit .i64 11 ≤ prec) := by change ¬ (11 ≤ prec.val); omega
        unfold show_unquoted_Complex
        simp only [hle, ↓reduceIte, and_true]
        have h12 := hfmt.1.2
        simp only [show_Complex, show_F64, reim, real_Complex, imag_Complex,
          isfinite_iff_not_nan_not_inf i] at h12 ⊢
        exact h12


end JuliaLean.Proofs.base.complex
