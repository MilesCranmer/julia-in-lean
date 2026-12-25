import JuliaLean.Registry.Types
import JuliaLean.base.special.cbrt
import JuliaLean.base.floatfuncs
import JuliaLean.Proofs.base.special.cbrt.Float16
import JuliaLean.Proofs.base.special.cbrt.Float32
import JuliaLean.Proofs.base.special.cbrt.Float64Newton

/-!
Statements over the source-mirrored cbrt entry points. No generic
AbstractFloat callback is instantiated or assumed correct.
-/

namespace JuliaLean.Proofs.base.special.cbrt

open JuliaLean JuliaLean.Promotion

/-- Format-tag adapter to the existing source `isnan` model. -/
def sourceIsNaN : (T : FTy) → FV T → Bool
  | .f16, x => JuliaLean.base.float.isnan_IEEEFloat (T := .f16) x
  | .f32, x => JuliaLean.base.float.isnan_IEEEFloat (T := .f32) x
  | .f64, x => JuliaLean.base.float.isnan_IEEEFloat (T := .f64) x

/-- Format-tag adapter to the existing source `isinf` model. -/
def sourceIsInf : (T : FTy) → FV T → Bool
  | .f16, x => JuliaLean.base.float.isinf_IEEEFloat (T := .f16) x
  | .f32, x => JuliaLean.base.float.isinf_IEEEFloat (T := .f32) x
  | .f64, x => JuliaLean.base.float.isinf_IEEEFloat (T := .f64) x

/-- Format-tag adapter to the existing source `isfinite` model. -/
def sourceIsFinite : (T : FTy) → FV T → Bool
  | .f16, x => JuliaLean.base.float.isfinite_IEEEFloat (T := .f16) x
  | .f32, x => JuliaLean.base.float.isfinite_IEEEFloat (T := .f32) x
  | .f64, x => JuliaLean.base.float.isfinite_IEEEFloat (T := .f64) x

/-- Bound source float equality with zero, not a supplied classifier. -/
def sourceIsZero : (T : FTy) → FV T → Bool
  | .f16, x => JuliaLean.base.float.iszero_float (T := .f16) x
  | .f32, x => JuliaLean.base.float.iszero_float (T := .f32) x
  | .f64, x => JuliaLean.base.float.iszero_float (T := .f64) x

/-- Format-tag adapter to source signbit, including signed zeros. -/
def sourceSignbit : (T : FTy) → FV T → Bool
  | .f16, x => JuliaLean.base.floatfuncs.signbit_Float16 x
  | .f32, x => JuliaLean.base.floatfuncs.signbit_Float32 x
  | .f64, x => JuliaLean.base.floatfuncs.signbit_Float64 x

/-- Independent real-root class/sign postcondition, not a Julia function copy. -/
def RootClassAndSign (T : FTy) (x y : FV T) : Prop :=
  if sourceIsNaN T x then sourceIsNaN T y = true
  else if sourceIsInf T x then y = x
  else if sourceIsZero T x then y = x
  else sourceIsFinite T y = true ∧ sourceIsZero T y = false ∧
    sourceSignbit T y = sourceSignbit T x

end JuliaLean.Proofs.base.special.cbrt

namespace JuliaLean.Proofs.base.special.cbrtArchiveSectionA

open JuliaLean.Proofs.base.special.cbrt
open JuliaLean JuliaLean.Promotion

/-- Cbrt returns a finite nonzero root of the input's sign on every finite nonzero IEEE input, preserves both signed zeros and infinities, and returns NaN on every NaN.
Julia source: base/special/cbrt.jl:144-167 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
Julia documentation: base/special/cbrt.jl:17-24 (real cube root and negative-root acceptance); doc/src/base/math.md:252-258 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-/
def CbrtIEEEClassAndSign : Prop :=
  (∀ x : FV .f32,
    match JuliaLean.base.special.cbrt.cbrt (.f32 x) with
    | .f32 y => RootClassAndSign .f32 x y
    | .f64 _ => False) ∧
  (∀ x : FV .f64,
    match JuliaLean.base.special.cbrt.cbrt (.f64 x) with
    | .f64 y => RootClassAndSign .f64 x y
    | .f32 _ => False) ∧
  (∀ x : FV .f16,
    RootClassAndSign .f16 x (JuliaLean.base.special.cbrt.cbrt16 x))

end JuliaLean.Proofs.base.special.cbrtArchiveSectionA

namespace JuliaLean.Derived.Topic4.Group23
open JuliaLean JuliaLean.Promotion JuliaLean.MathCov
open JuliaLean.Proofs.base.special.cbrt

/-- The source NaN predicate agrees with the raw IEEE classification in all three formats. -/
theorem cbrt_sourceIsNaN_eq (T : FTy) (x : FV T) :
    sourceIsNaN T x = x.isnan := by
  cases T <;>
    simp [sourceIsNaN, JuliaLean.base.float.isnan_IEEEFloat,
      JuliaLean.base.float.isnan_AbstractFloat, JuliaLean.base.float.eq_IEEEFloat,
      JuliaLean.base.float.eq_float, JuliaLean.C.jlEqFloat,
      Fl.eq] <;> rfl

/-- Every NaN takes the early return, independent of its payload or sign. -/
theorem cbrt_nan_not_finite {f : Fmt} (x : Fl f) (h : x.isnan = true) :
    x.isfinite = false := by
  simp only [Fl.isnan, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  simp only [Fl.isfinite, h.1, bne_self_eq_false]

/-- Format preservation for every binary32 input, including the numerical branch. -/
theorem cbrt_format32 (x : FV .f32) :
    ∃ y, JuliaLean.base.special.cbrt.cbrt (.f32 x) = .f32 y := by
  simp only [JuliaLean.base.special.cbrt.cbrt]
  split <;> exact ⟨_, rfl⟩

/-- Format preservation for every binary64 input, including the numerical branch. -/
theorem cbrt_format64 (x : FV .f64) :
    ∃ y, JuliaLean.base.special.cbrt.cbrt (.f64 x) = .f64 y := by
  simp only [JuliaLean.base.special.cbrt.cbrt]
  split <;> exact ⟨_, rfl⟩

theorem cbrt_nonfinite32 (x : FV .f32) (h : x.isfinite = false) :
    JuliaLean.base.special.cbrt.cbrt (.f32 x) = .f32 x := by
  simp only [JuliaLean.base.special.cbrt.cbrt, FP.isfinite, h,
    Bool.not_false, Bool.true_or, ite_true]

theorem cbrt_nonfinite64 (x : FV .f64) (h : x.isfinite = false) :
    JuliaLean.base.special.cbrt.cbrt (.f64 x) = .f64 x := by
  simp only [JuliaLean.base.special.cbrt.cbrt, FP.isfinite, h,
    Bool.not_false, Bool.true_or, ite_true]

theorem cbrt_nonfinite16 (x : FV .f16) (h : x.isfinite = false) :
    JuliaLean.base.special.cbrt.cbrt16 x = x := by
  simp only [JuliaLean.base.special.cbrt.cbrt16, FP.isfinite, h,
    Bool.not_false, Bool.true_or, ite_true]

/-- The full class/sign postcondition holds for every binary32 NaN. -/
theorem cbrt_nan32 (x : FV .f32) (h : sourceIsNaN .f32 x = true) :
    match JuliaLean.base.special.cbrt.cbrt (.f32 x) with
    | .f32 y => RootClassAndSign .f32 x y
    | .f64 _ => False := by
  have hn : x.isnan = true := (cbrt_sourceIsNaN_eq .f32 x).symm.trans h
  rw [cbrt_nonfinite32 x (cbrt_nan_not_finite x hn)]
  simp only [RootClassAndSign, h, ite_true]

/-- The full class/sign postcondition holds for every binary64 NaN. -/
theorem cbrt_nan64 (x : FV .f64) (h : sourceIsNaN .f64 x = true) :
    match JuliaLean.base.special.cbrt.cbrt (.f64 x) with
    | .f64 y => RootClassAndSign .f64 x y
    | .f32 _ => False := by
  have hn : x.isnan = true := (cbrt_sourceIsNaN_eq .f64 x).symm.trans h
  rw [cbrt_nonfinite64 x (cbrt_nan_not_finite x hn)]
  simp only [RootClassAndSign, h, ite_true]

/-- The full class/sign postcondition holds for every binary16 NaN. -/
theorem cbrt_nan16 (x : FV .f16) (h : sourceIsNaN .f16 x = true) :
    RootClassAndSign .f16 x (JuliaLean.base.special.cbrt.cbrt16 x) := by
  have hn : x.isnan = true := (cbrt_sourceIsNaN_eq .f16 x).symm.trans h
  rw [cbrt_nonfinite16 x (cbrt_nan_not_finite x hn)]
  simp only [RootClassAndSign, h, ite_true]

/-- Both signed zeros satisfy the contract in binary32. -/
theorem cbrt_signedZero32 (s : Bool) :
    match JuliaLean.base.special.cbrt.cbrt (.f32 (Fl.zero s)) with
    | .f32 y => RootClassAndSign .f32 (Fl.zero s) y
    | .f64 _ => False := by
  cases s <;> rfl

/-- Both signed zeros satisfy the contract in binary64. -/
theorem cbrt_signedZero64 (s : Bool) :
    match JuliaLean.base.special.cbrt.cbrt (.f64 (Fl.zero s)) with
    | .f64 y => RootClassAndSign .f64 (Fl.zero s) y
    | .f32 _ => False := by
  cases s <;> rfl

/-- Both signed zeros satisfy the contract in binary16. -/
theorem cbrt_signedZero16 (s : Bool) :
    RootClassAndSign .f16 (Fl.zero s) (JuliaLean.base.special.cbrt.cbrt16 (Fl.zero s)) := by
  cases s <;> rfl

/-- Both signed infinities satisfy the contract in binary32. -/
theorem cbrt_signedInf32 (s : Bool) :
    match JuliaLean.base.special.cbrt.cbrt (.f32 (Fl.inf s)) with
    | .f32 y => RootClassAndSign .f32 (Fl.inf s) y
    | .f64 _ => False := by
  cases s <;> rfl

/-- Both signed infinities satisfy the contract in binary64. -/
theorem cbrt_signedInf64 (s : Bool) :
    match JuliaLean.base.special.cbrt.cbrt (.f64 (Fl.inf s)) with
    | .f64 y => RootClassAndSign .f64 (Fl.inf s) y
    | .f32 _ => False := by
  cases s <;> rfl

/-- Both signed infinities satisfy the contract in binary16. -/
theorem cbrt_signedInf16 (s : Bool) :
    RootClassAndSign .f16 (Fl.inf s) (JuliaLean.base.special.cbrt.cbrt16 (Fl.inf s)) := by
  cases s <;> rfl

end JuliaLean.Derived.Topic4.Group23

namespace JuliaLean.Proofs.base.special.cbrtArchiveSectionA

open JuliaLean JuliaLean.Promotion JuliaLean.C JuliaLean.MathCov
open JuliaLean.base.int JuliaLean.base.floatfuncs
open JuliaLean.base.float hiding FTy FV
open JuliaLean.Proofs.base.special.cbrt
open JuliaLean.Derived.Topic4.Group23

private theorem cbrtSOfBits {f : Fmt} (x : Fl f) : Fl.ofBits x.toBits = x := by
  obtain ⟨⟨v, hv⟩⟩ := x
  simp only [Fl.ofBits, Fl.toBits, Nat.mod_eq_of_lt hv]

private theorem cbrtSExt {f : Fmt} {x y : Fl f} (h : x.toBits = y.toBits) : x = y := by
  rw [← cbrtSOfBits x, ← cbrtSOfBits y, h]

private theorem cbrtSFiniteNotNan {f : Fmt} {x : Fl f} (h : x.isfinite = true) :
    x.isnan = false := by
  simp only [Fl.isfinite, bne_iff_ne] at h
  simp only [Fl.isnan, beq_eq_false_iff_ne.mpr h, Bool.false_and]

private theorem cbrtSFiniteNotInf {f : Fmt} {x : Fl f} (h : x.isfinite = true) :
    x.isinf = false := by
  simp only [Fl.isfinite, bne_iff_ne] at h
  simp only [Fl.isinf, beq_eq_false_iff_ne.mpr h, Bool.false_and]

private theorem cbrtSFinish {T : JuliaLean.base.float.FTy} (v : JuliaLean.base.float.FV T) :
    finishFloat v = v := by
  unfold finishFloat
  have : (T.fmt == bfloat) = false := by cases T <;> decide
  rw [this]
  rfl

private theorem cbrtSIsnan {T : JuliaLean.base.float.FTy} (x : JuliaLean.base.float.FV T) :
    isnan_IEEEFloat x = x.isnan := by
  unfold isnan_IEEEFloat isnan_AbstractFloat eq_IEEEFloat eq_float jlEqFloat Fl.eq
  simp only [beq_self_eq_true, Bool.true_or, Bool.and_true, Bool.and_self, Bool.not_not]

private theorem cbrtSDenominator {f : Fmt} (x : Fl f) (hf : x.isfinite = true) :
    0 < x.toRat.2 := by
  unfold Fl.toRat
  simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split <;> split
  all_goals first | exact Nat.zero_lt_one | exact Nat.two_pow_pos _

private theorem cbrtSNaNMag {T : JuliaLean.base.float.FTy} (x : JuliaLean.base.float.FV T) :
    x.isnan = true ↔ T.fmt.emax * 2 ^ T.fmt.sb < x.magnitude := by
  have hM := (cbrtSSplit x).2
  have hE : T.fmt.emax + 1 = 2 ^ T.fmt.eb := by cases T <;> decide
  have hP := Nat.two_pow_pos T.fmt.sb
  have hdiv : x.expField < 2 ^ T.fmt.eb := by
    rw [cbrtSExponent]
    apply Nat.div_lt_of_lt_mul
    rw [← Nat.pow_add, Nat.add_comm]
    exact hM
  have hm : x.magnitude = x.expField * 2 ^ T.fmt.sb + x.frac := by
    rw [cbrtSExponent, cbrtSFraction]
    simpa only [Nat.mul_comm] using (Nat.div_add_mod x.magnitude (2 ^ T.fmt.sb)).symm
  have hf : x.frac < 2 ^ T.fmt.sb := by
    rw [cbrtSFraction]
    exact Nat.mod_lt _ hP
  simp only [Fl.isnan, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨he, hfr⟩
    rw [hm, he]
    omega
  · intro hgt
    have he : x.expField = T.fmt.emax := by
      rcases Nat.lt_or_ge x.expField T.fmt.emax with hlt | hge
      · have : (x.expField + 1) * 2 ^ T.fmt.sb ≤ T.fmt.emax * 2 ^ T.fmt.sb :=
          Nat.mul_le_mul_right _ hlt
        rw [Nat.succ_mul] at this
        omega
      · omega
    exact ⟨he, by rw [hm, he] at hgt; omega⟩

private theorem cbrtSQuietMag {T : JuliaLean.base.float.FTy} (x : JuliaLean.base.float.FV T) :
    (quietFloat x).magnitude = x.magnitude ||| 2 ^ (T.fmt.sb - 1) := by
  have hq : 2 ^ (T.fmt.sb - 1) < 2 ^ (T.fmt.eb + T.fmt.sb) := by
    cases T <;> decide
  have hqw : 2 ^ (T.fmt.sb - 1) < 2 ^ T.fmt.width := by
    rw [cbrtSWidth]
    omega
  unfold quietFloat Fl.magnitude
  change ((x.toBits ||| 2 ^ (T.fmt.sb - 1)) % 2 ^ T.fmt.width) %
    2 ^ (T.fmt.eb + T.fmt.sb) = x.toBits % 2 ^ (T.fmt.eb + T.fmt.sb) ||| 2 ^ (T.fmt.sb - 1)
  have hor : (x.toBits ||| 2 ^ (T.fmt.sb - 1)) < 2 ^ T.fmt.width :=
    Nat.or_lt_two_pow x.bits.isLt hqw
  rw [Nat.mod_eq_of_lt hor, Nat.or_mod_two_pow, Nat.mod_eq_of_lt hq]

private theorem cbrtSQuietNan {T : JuliaLean.base.float.FTy} (x : JuliaLean.base.float.FV T)
    (hx : x.isnan = true) :
    (quietFloat x).isnan = true := by
  rw [cbrtSNaNMag] at hx ⊢
  rw [cbrtSQuietMag]
  exact Nat.lt_of_lt_of_le hx Nat.left_le_or

private theorem cbrtSFinite {T : JuliaLean.base.float.FTy} (x : JuliaLean.base.float.FV T) :
    isfinite_IEEEFloat x = x.isfinite := by
  unfold isfinite_IEEEFloat isfinite_AbstractFloat sub_IEEEFloat sub_float jlSubFloat
  rw [cbrtSIsnan, cbrtSFinish]
  unfold floatSub floatAdd
  obtain ⟨hneg_mag, hneg_sign⟩ : (Fl.neg x).magnitude = x.magnitude ∧ (Fl.neg x).signbit = !x.signbit := by
    cases T
    · exact cbrtSNegParts (T := .f16) x
    · exact cbrtSNegParts (T := .f32) x
    · exact cbrtSNegParts (T := .f64) x
  have hneg_rat : (Fl.neg x).toRat = (-x.toRat.1, x.toRat.2) := by
    cases T
    · exact (cbrtSNegRat (T := .f16) x).2
    · exact (cbrtSNegRat (T := .f32) x).2
    · exact (cbrtSNegRat (T := .f64) x).2
  have hneg_exp : (Fl.neg x).expField = x.expField := by
    rw [cbrtSExponent, cbrtSExponent, hneg_mag]
  have hneg_frac : (Fl.neg x).frac = x.frac := by
    rw [cbrtSFraction, cbrtSFraction, hneg_mag]
  have hneg_nan : (Fl.neg x).isnan = x.isnan := by
    unfold Fl.isnan
    rw [hneg_exp, hneg_frac]
  have hneg_inf : (Fl.neg x).isinf = x.isinf := by
    unfold Fl.isinf
    rw [hneg_exp, hneg_frac]
  rw [hneg_nan, hneg_inf, hneg_sign, hneg_rat]
  have hinv_nan : (invalidFloat T.fmt).isnan = true := by cases T <;> decide
  have hzero_nan : (Fl.zero false : JuliaLean.base.float.FV T).isnan = false := by cases T <;> decide
  by_cases hfin : x.isfinite = true
  · simp only [hfin, cbrtSFiniteNotNan hfin, cbrtSFiniteNotInf hfin,
      Bool.false_eq_true, ↓reduceIte]
    have hd_pos : 0 < x.toRat.2 := cbrtSDenominator x hfin
    have hd_ne : (x.toRat.2 * x.toRat.2 == 0) = false :=
      beq_eq_false_iff_ne.mpr (by have := Nat.mul_pos hd_pos hd_pos; omega)
    have h0 : x.toRat.1 * (x.toRat.2 : Int) + -x.toRat.1 * (x.toRat.2 : Int) = 0 := by
      rw [Int.neg_mul, Int.add_right_neg]
    have hs : (x.signbit && !x.signbit) = false := by cases x.signbit <;> rfl
    rw [h0, hs]
    simp only [Fl.roundRat, hd_ne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      hzero_nan, Bool.not_false]
  · have hnf : x.isfinite = false := Bool.eq_false_iff.mpr hfin
    rw [hnf]
    cases hn : x.isnan
    · have hi : x.isinf = true := by
        unfold Fl.isfinite at hnf
        unfold Fl.isnan at hn
        unfold Fl.isinf
        simp only [bne_eq_false_iff_eq] at hnf
        simp only [hnf, beq_self_eq_true, Bool.true_and, bne_eq_false_iff_eq] at hn
        simp only [hnf, hn, beq_self_eq_true, Bool.and_self]
      have hne_s : (x.signbit != !x.signbit) = true := by cases x.signbit <;> rfl
      simp only [Bool.false_eq_true, ↓reduceIte, hi, hne_s,
        Bool.and_self, hinv_nan, Bool.not_true]
    · simp only [↓reduceIte, cbrtSQuietNan x hn, Bool.not_true]

private theorem cbrtS_SignFromInt64 (x : JInt .i64) : (fromJInt x).toInt = x.val := by
  have hx : -9223372036854775808 ≤ x.val ∧ x.val ≤ 9223372036854775807 := x.property
  simp only [fromJInt, BitVec.toInt_ofInt, IntTy.bits, Int.bmod_def]
  split <;> omega

/-- Same-signed promotion to Int64 preserves the sign predicate of smaller types. -/

private theorem cbrtS_SignIntegerValue {t : IntTy}
    (ht : t = .i16 ∨ t = .i32 ∨ t = .i64) (x : JInt t) :
    JuliaLean.base.int.signbit x = decide (x.val < 0) := by
  have hx := x.property
  have hw : wrapInt .i64 x.val = x.val := by
    apply wrapInt_of_inRange
    rcases ht with rfl | rfl | rfl <;>
      simp only [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, ite_true] at hx ⊢ <;> omega
  rcases ht with rfl | rfl | rfl
  all_goals
    change decide ((fromJInt (widenTo .i64 x)).toInt <
      (fromJInt (widenTo .i64 (lit .i64 0))).toInt) = decide (x.val < 0)
    rw [cbrtS_SignFromInt64, cbrtS_SignFromInt64]
    change decide (wrapInt .i64 x.val < 0) = decide (x.val < 0)
    rw [hw]

/-- The float-to-signed-integer cast exposes the signed interpretation of its bits. -/

private theorem cbrtS_SignCast16 (x : JuliaLean.base.float.FV .f16) :
    (bitcast_from_float .i16 x).val =
      ((x.toBits : Int) + 32768) % 65536 - 32768 := by
  have hb : x.toBits < 65536 := x.bits.isLt
  unfold bitcast_from_float JuliaLean.base.int.bitcastFloat
  change wrapInt .i16 (BitVec.ofNat 16 x.toBits).toInt = _
  rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
  simp only [wrapInt, IntTy.signed, IntTy.bits, ite_true, Int.bmod_def]
  split <;> omega

private theorem cbrtS_SignCast32 (x : JuliaLean.base.float.FV .f32) :
    (bitcast_from_float .i32 x).val =
      ((x.toBits : Int) + 2147483648) % 4294967296 - 2147483648 := by
  have hb : x.toBits < 4294967296 := x.bits.isLt
  unfold bitcast_from_float JuliaLean.base.int.bitcastFloat
  change wrapInt .i32 (BitVec.ofNat 32 x.toBits).toInt = _
  rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
  simp only [wrapInt, IntTy.signed, IntTy.bits, ite_true, Int.bmod_def]
  split <;> omega

private theorem cbrtS_SignCast64 (x : JuliaLean.base.float.FV .f64) :
    (bitcast_from_float .i64 x).val =
      ((x.toBits : Int) + 9223372036854775808) % 18446744073709551616 - 9223372036854775808 := by
  have hb : x.toBits < 18446744073709551616 := x.bits.isLt
  unfold bitcast_from_float JuliaLean.base.int.bitcastFloat
  change wrapInt .i64 (BitVec.ofNat 64 x.toBits).toInt = _
  rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
  simp only [wrapInt, IntTy.signed, IntTy.bits, ite_true, Int.bmod_def]
  split <;> omega

private theorem cbrtS_MagnitudeDecomp {f : Fmt} (x : Fl f) :
    x.magnitude = x.expField * 2 ^ f.sb + x.frac ∧
      x.frac < 2 ^ f.sb := by
  constructor
  · rw [cbrtSExponent, cbrtSFraction]
    simpa only [Nat.mul_comm] using
      (Nat.div_add_mod x.magnitude (2 ^ f.sb)).symm
  · rw [cbrtSFraction]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem cbrtS_IsInf {T : JuliaLean.base.float.FTy} (x : JuliaLean.base.float.FV T) :
    isinf_IEEEFloat x = x.isinf := by
  unfold isinf_IEEEFloat egal_float abs_IEEEFloat abs_float jlAbsFloat unaryFloat
    oftype_float inf_float
  rw [cbrtSFinish]
  have hinf_bits : (Fl.inf false : JuliaLean.base.float.FV T).toBits = T.fmt.emax * 2 ^ T.fmt.sb := by
    cases T <;> decide
  have habs_bits : ∀ y : JuliaLean.base.float.FV T,
      (Fl.ofBits y.magnitude : JuliaLean.base.float.FV T).toBits = y.magnitude := by
    intro y
    have bound : y.magnitude < 2 ^ T.fmt.width := by
      have hm := (cbrtSSplit y).2
      have hw := cbrtSWidth T.fmt
      omega
    rw [cbrtSBitsOfBits, Nat.mod_eq_of_lt bound]
  rw [hinf_bits, habs_bits]
  by_cases hnan : x.isnan = true
  · have hnot_inf : x.isinf = false := by
      unfold Fl.isnan at hnan
      unfold Fl.isinf
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hnan
      simp [hnan.1, hnan.2]
    rw [hnot_inf]
    have hq_nan : (if T.fmt == half && x.isnan then quietFloat x else x).isnan = true := by
      split
      · exact cbrtSQuietNan x hnan
      · exact hnan
    have hm_gt : T.fmt.emax * 2 ^ T.fmt.sb <
        (if T.fmt == half && x.isnan then quietFloat x else x).magnitude :=
      (cbrtSNaNMag _).mp hq_nan
    rw [beq_eq_false_iff_ne]
    omega
  · have hnan' : x.isnan = false := Bool.eq_false_iff.mpr hnan
    simp only [hnan', Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hm, hf⟩ := cbrtS_MagnitudeDecomp x
    have hP := Nat.two_pow_pos T.fmt.sb
    rw [hm]
    unfold Fl.isinf
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro h
      have he : x.expField = T.fmt.emax := by
        rcases Nat.lt_trichotomy x.expField T.fmt.emax with hlt | h_eq | hgt
        · have : (x.expField + 1) * 2 ^ T.fmt.sb ≤ T.fmt.emax * 2 ^ T.fmt.sb :=
            Nat.mul_le_mul_right _ hlt
          rw [Nat.succ_mul] at this
          omega
        · exact h_eq
        · have : (T.fmt.emax + 1) * 2 ^ T.fmt.sb ≤ x.expField * 2 ^ T.fmt.sb :=
            Nat.mul_le_mul_right _ hgt
          rw [Nat.succ_mul] at this
          omega
      exact ⟨he, by rw [he] at h; omega⟩
    · rintro ⟨he, hzero⟩
      rw [he, hzero] <;> omega

private theorem cbrtS_IsZero {T : JuliaLean.base.float.FTy} (x : JuliaLean.base.float.FV T) :
    iszero_float x = x.iszero := by
  have hzero : (zero_float T).iszero = true ∧ (zero_float T).isnan = false := by
    cases T <;> decide
  cases hz : x.iszero
  · have hbits : x.toBits ≠ (zero_float T).toBits := by
      intro heq
      have same : x = zero_float T := cbrtSExt heq
      have h : x.iszero = true := by rw [same]; exact hzero.1
      rw [hz] at h
      cases h
    have hbits' : (x.toBits == (zero_float T).toBits) = false :=
      beq_eq_false_iff_ne.mpr hbits
    unfold iszero_float eq_float jlEqFloat Fl.eq
    simp only [hz, hbits', Bool.false_and, Bool.or_false, Bool.and_false]
  · have hm : x.magnitude = 0 := by simpa only [Fl.iszero, beq_iff_eq] using hz
    have hnan : x.isnan = false := by
      simp only [Fl.isnan, cbrtSFraction, hm, Nat.zero_mod,
        bne_self_eq_false, Bool.and_false]
    unfold iszero_float eq_float jlEqFloat Fl.eq
    simp only [hz, hnan, hzero.1, hzero.2, Bool.false_or, Bool.not_false,
      Bool.and_self, Bool.or_true, Bool.true_and]

private theorem cbrtS_sourceFinite (T : FTy) (x : FV T) :
    sourceIsFinite T x = x.isfinite := by
  cases T
  · exact cbrtSFinite (T := .f16) x
  · exact cbrtSFinite (T := .f32) x
  · exact cbrtSFinite (T := .f64) x

private theorem cbrtS_sourceInf (T : FTy) (x : FV T) :
    sourceIsInf T x = x.isinf := by
  cases T
  · exact cbrtS_IsInf (T := .f16) x
  · exact cbrtS_IsInf (T := .f32) x
  · exact cbrtS_IsInf (T := .f64) x

private theorem cbrtS_sourceZero (T : FTy) (x : FV T) :
    sourceIsZero T x = x.iszero := by
  cases T
  · exact cbrtS_IsZero (T := .f16) x
  · exact cbrtS_IsZero (T := .f32) x
  · exact cbrtS_IsZero (T := .f64) x

private theorem cbrtS_sourceSign (T : FTy) (x : FV T) :
    sourceSignbit T x = x.signbit := by
  cases T
  · let y : JuliaLean.base.float.FV .f16 := x
    change signbit_Float16 y = y.signbit
    have hb : y.toBits < 65536 := y.bits.isLt
    unfold signbit_Float16
    rw [cbrtS_SignIntegerValue (Or.inl rfl), cbrtS_SignCast16 y]
    unfold Fl.signbit
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    change (((y.toBits : Int) + 32768) % 65536 - 32768 < 0) ↔
      32768 ≤ y.toBits
    omega
  · let y : JuliaLean.base.float.FV .f32 := x
    change signbit_Float32 y = y.signbit
    have hb : y.toBits < 4294967296 := y.bits.isLt
    unfold signbit_Float32
    rw [cbrtS_SignIntegerValue (Or.inr (Or.inl rfl)), cbrtS_SignCast32 y]
    unfold Fl.signbit
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    change (((y.toBits : Int) + 2147483648) % 4294967296 - 2147483648 < 0) ↔
      2147483648 ≤ y.toBits
    omega
  · let y : JuliaLean.base.float.FV .f64 := x
    change signbit_Float64 y = y.signbit
    have hb : y.toBits < 18446744073709551616 := y.bits.isLt
    unfold signbit_Float64
    rw [cbrtS_SignIntegerValue (Or.inr (Or.inr rfl)), cbrtS_SignCast64 y]
    unfold Fl.signbit
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    change (((y.toBits : Int) + 9223372036854775808) % 18446744073709551616 -
      9223372036854775808 < 0) ↔ 9223372036854775808 ≤ y.toBits
    omega

private theorem cbrtS_ClassFinite {T : FTy} {x y : FV T}
    (hx : x.isfinite = true) (hz : x.iszero = false)
    (hy : y.isfinite = true) (hyz : y.iszero = false)
    (hs : y.signbit = x.signbit) : RootClassAndSign T x y := by
  simp only [RootClassAndSign, cbrt_sourceIsNaN_eq, cbrtS_sourceInf,
    cbrtS_sourceZero, cbrtS_sourceFinite, cbrtS_sourceSign,
    cbrtSFiniteNotNan hx, cbrtSFiniteNotInf hx, hz,
    Bool.false_eq_true, ↓reduceIte]
  exact ⟨hy, hyz, hs⟩

private theorem cbrtS_ClassEarly (T : FTy) (x : FV T)
    (h : x.isfinite = false ∨ x.iszero = true) : RootClassAndSign T x x := by
  by_cases hn : x.isnan = true
  · simp only [RootClassAndSign, cbrt_sourceIsNaN_eq, hn, ↓reduceIte]
  · have hnn : x.isnan = false := Bool.eq_false_iff.mpr hn
    rcases h with hf | hz
    · have he : x.expField = T.fmt.emax := by
        simpa only [Fl.isfinite, bne_eq_false_iff_eq] using hf
      have hfrac : x.frac = 0 := by
        simpa only [Fl.isnan, he, beq_self_eq_true, Bool.true_and,
          bne_eq_false_iff_eq] using hnn
      have hi : x.isinf = true := by
        simp only [Fl.isinf, he, hfrac, beq_self_eq_true, Bool.and_self]
      simp only [RootClassAndSign, cbrt_sourceIsNaN_eq, hnn,
        cbrtS_sourceInf, hi, Bool.false_eq_true, ↓reduceIte]
    · simp [RootClassAndSign, cbrt_sourceIsNaN_eq, hnn, cbrtS_sourceZero, hz]

private theorem cbrtS_Class32 (x : FV .f32)
    (finite : x.isfinite = true → x.iszero = false →
      ∃ y : FV .f32, JuliaLean.base.special.cbrt.cbrt (.f32 x) = .f32 y ∧
        y.isfinite = true ∧ y.iszero = false ∧ y.signbit = x.signbit) :
    match JuliaLean.base.special.cbrt.cbrt (.f32 x) with
    | .f32 y => RootClassAndSign .f32 x y
    | .f64 _ => False := by
  cases hf : x.isfinite
  · rw [cbrt_nonfinite32 x hf]
    exact cbrtS_ClassEarly .f32 x (Or.inl hf)
  · cases hz : x.iszero
    · obtain ⟨y, heq, hy, hyz, hs⟩ := finite hf hz
      rw [heq]
      exact cbrtS_ClassFinite hf hz hy hyz hs
    · have heq : JuliaLean.base.special.cbrt.cbrt (.f32 x) = .f32 x := by
        simp only [JuliaLean.base.special.cbrt.cbrt, FP.iszero, hz,
          Bool.or_true, ↓reduceIte]
      rw [heq]
      exact cbrtS_ClassEarly .f32 x (Or.inr hz)

private theorem cbrtS_Class64 (x : FV .f64)
    (finite : x.isfinite = true → x.iszero = false →
      ∃ y : FV .f64, JuliaLean.base.special.cbrt.cbrt (.f64 x) = .f64 y ∧
        y.isfinite = true ∧ y.iszero = false ∧ y.signbit = x.signbit) :
    match JuliaLean.base.special.cbrt.cbrt (.f64 x) with
    | .f64 y => RootClassAndSign .f64 x y
    | .f32 _ => False := by
  cases hf : x.isfinite
  · rw [cbrt_nonfinite64 x hf]
    exact cbrtS_ClassEarly .f64 x (Or.inl hf)
  · cases hz : x.iszero
    · obtain ⟨y, heq, hy, hyz, hs⟩ := finite hf hz
      rw [heq]
      exact cbrtS_ClassFinite hf hz hy hyz hs
    · have heq : JuliaLean.base.special.cbrt.cbrt (.f64 x) = .f64 x := by
        simp only [JuliaLean.base.special.cbrt.cbrt, FP.iszero, hz,
          Bool.or_true, ↓reduceIte]
      rw [heq]
      exact cbrtS_ClassEarly .f64 x (Or.inr hz)

private theorem cbrtS_Class16 (x : FV .f16)
    (finite : x.isfinite = true → x.iszero = false →
      (JuliaLean.base.special.cbrt.cbrt16 x).isfinite = true ∧
      (JuliaLean.base.special.cbrt.cbrt16 x).iszero = false ∧
      (JuliaLean.base.special.cbrt.cbrt16 x).signbit = x.signbit) :
    RootClassAndSign .f16 x (JuliaLean.base.special.cbrt.cbrt16 x) := by
  cases hf : x.isfinite
  · rw [cbrt_nonfinite16 x hf]
    exact cbrtS_ClassEarly .f16 x (Or.inl hf)
  · cases hz : x.iszero
    · obtain ⟨hy, hyz, hs⟩ := finite hf hz
      exact cbrtS_ClassFinite hf hz hy hyz hs
    · have heq : JuliaLean.base.special.cbrt.cbrt16 x = x := by
        simp only [JuliaLean.base.special.cbrt.cbrt16, FP.iszero, hz,
          Bool.or_true, ↓reduceIte]
      rw [heq]
      exact cbrtS_ClassEarly .f16 x (Or.inr hz)

theorem CbrtIEEEClassAndSign_proven : CbrtIEEEClassAndSign := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact cbrtS_Class32 x (cbrt32_finiteFull x)
  · intro x
    exact cbrtS_Class64 x (cbrt64_finiteFull x)
  · intro x
    exact cbrtS_Class16 x (tailCbrt16FiniteFull x)

end JuliaLean.Proofs.base.special.cbrtArchiveSectionA

namespace JuliaLean.Proofs.base.special.cbrt

open JuliaLean.Registry

def entries : List Entry := [
  { id := "mathfuncs-cbrt-special-v2", juliaFile := "base/special/cbrt.jl",
    juliaFns := ["cbrt"],
    statement := "For every Float16, Float32, and Float64 input, cbrt preserves the format, returns a finite nonzero result of the input sign on finite nonzero inputs, preserves signed zeros and infinities, and propagates NaN.",
    source := "base/special/cbrt.jl:17-24,144-167 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027", status := .proven,
    prop := ``JuliaLean.Proofs.base.special.cbrtArchiveSectionA.CbrtIEEEClassAndSign,
    thm := some ``JuliaLean.Proofs.base.special.cbrtArchiveSectionA.CbrtIEEEClassAndSign_proven }
]

end JuliaLean.Proofs.base.special.cbrt
