import JuliaLean.Proofs.RemainingGaps.Division.Source
import JuliaLean.Proofs.RemainingGaps.Arithmetic.DivisionZero

namespace JuliaLean.Proofs.RemainingGaps.RemainderSigned

open JuliaLean JuliaLean.C JuliaLean.base.float
open JuliaLean.Promotion (Fl Fmt)
open DivisionZero RemainderLoop DecodedPacking

/-- The sign-toggle intrinsic changes exactly the sign bit. -/
theorem neg_signbit {f : Fmt} (x : Fl f) : x.neg.signbit = !x.signbit := by
  have hw : 2 ^ f.width = 2 * 2 ^ (f.eb + f.sb) := by
    simp only [Fmt.width, Nat.pow_add, Nat.pow_one, Nat.mul_assoc]
  have hb : x.toBits < 2 * 2 ^ (f.eb + f.sb) := by
    rw [← hw]
    exact x.bits.isLt
  have hp : 0 < 2 ^ (f.eb + f.sb) := Nat.pow_pos (by decide)
  simp only [Fl.neg]
  split
  · rename_i hs
    have hle : 2 ^ (f.eb + f.sb) ≤ x.toBits := of_decide_eq_true hs
    have hlt : x.toBits - 2 ^ (f.eb + f.sb) < 2 ^ f.width := by rw [hw]; omega
    have hbits : (Fl.ofBits (x.toBits - 2 ^ (f.eb + f.sb)) : Fl f).toBits =
        x.toBits - 2 ^ (f.eb + f.sb) := Nat.mod_eq_of_lt hlt
    have hsign : (Fl.ofBits (x.toBits - 2 ^ (f.eb + f.sb)) : Fl f).signbit = false := by
      unfold Fl.signbit
      rw [hbits]
      exact decide_eq_false (by omega)
    rw [hsign, hs]
    rfl
  · rename_i hs
    have hltS : x.toBits < 2 ^ (f.eb + f.sb) := by
      simp only [Fl.signbit, decide_eq_true_eq] at hs
      omega
    have hlt : x.toBits + 2 ^ (f.eb + f.sb) < 2 ^ f.width := by rw [hw]; omega
    have hbits : (Fl.ofBits (x.toBits + 2 ^ (f.eb + f.sb)) : Fl f).toBits =
        x.toBits + 2 ^ (f.eb + f.sb) := Nat.mod_eq_of_lt hlt
    have hsign : (Fl.ofBits (x.toBits + 2 ^ (f.eb + f.sb)) : Fl f).signbit = true := by
      unfold Fl.signbit
      rw [hbits]
      exact decide_eq_true (by omega)
    have hfalse : x.signbit = false := Bool.eq_false_iff.mpr hs
    rw [hsign, hfalse]
    rfl

/-- Exact rational decoding commutes with sign negation on finite values. -/
theorem neg_toRat (T : FTy) (x : FV T) (hf : x.isfinite = true) :
    x.neg.toRat = (-x.toRat.1, x.toRat.2) := by
  have hfields := neg_fields T x
  simp only [Fl.toRat, neg_finite T x, hf, Bool.not_true, Bool.false_eq_true,
    ite_false, hfields.1, hfields.2.1, neg_signbit]
  split <;> split <;> cases hs : x.signbit <;> simp [Int.neg_mul]

/-- The source subtraction used by `isfinite` returns an exact signed zero for
every finite value, independently of its magnitude. -/
theorem subtract_self_zero (T : FTy) (x : FV T) (hf : x.isfinite = true) :
    sub_float x x = Fl.zero (x.signbit && x.neg.signbit) := by
  have hn := finite_not_nan x hf
  have hi := finite_not_inf x hf
  have hnf : x.neg.isfinite = true := by rw [neg_finite T x, hf]
  have hnn := finite_not_nan x.neg hnf
  have hni := finite_not_inf x.neg hnf
  have hd : x.toRat.2 * x.toRat.2 ≠ 0 :=
    Nat.ne_of_gt (Nat.mul_pos (finite_denominator_positive x hf) (finite_denominator_positive x hf))
  simp only [sub_float, jlSubFloat, floatSub, hn, Bool.false_eq_true, ite_false,
    floatAdd, hnn, hi, hni, neg_toRat T x hf, Int.neg_mul, Int.add_right_neg,
    Fl.roundRat, beq_iff_eq, hd, ite_true, finish_ieee]

theorem source_isfinite_finite (T : FTy) (x : FV T) (hf : x.isfinite = true) :
    isfinite_callee x = true := by
  rw [isfinite_callee, subtract_self_zero T x hf]
  simp [eq_float, jlEqFloat, Fl.eq, zero_not_nan]

theorem abs_source (T : FTy) (x : FV T) (hf : x.isfinite = true) :
    abs_float x = Fl.ofBits x.magnitude := by
  simp only [abs_float, jlAbsFloat, unaryFloat, finite_not_nan x hf,
    Bool.and_false, Bool.false_eq_true, ite_false, finish_ieee]

theorem abs_fields (T : FTy) (x : FV T) (hf : x.isfinite = true) :
    (abs_float x).expField = x.expField ∧ (abs_float x).frac = x.frac ∧
      (abs_float x).signbit = false := by
  have hh := encoding_fields (f := T.fmt) false x.expField x.frac
    (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.mod_lt _ (Nat.two_pow_pos _))
  rw [abs_source T x hf, NaNEncoding.magnitude_parts]
  simpa only [Bool.false_eq_true, ite_false, Nat.zero_add, Nat.add_comm, Nat.mul_comm] using hh

theorem abs_finite (T : FTy) (x : FV T) (hf : x.isfinite = true) :
    (abs_float x).isfinite = true := by
  simpa only [Fl.isfinite, (abs_fields T x hf).1] using hf

theorem abs_iszero (T : FTy) (x : FV T) (hf : x.isfinite = true) :
    (abs_float x).iszero = x.iszero := by
  simp only [Fl.iszero, NaNEncoding.magnitude_parts,
    (abs_fields T x hf).1, (abs_fields T x hf).2.1]

theorem abs_units (T : FTy) (x : FV T) (hf : x.isfinite = true) :
    dyadicUnits (abs_float x) = dyadicUnits x := by
  simp only [dyadicUnits, (abs_fields T x hf).1, (abs_fields T x hf).2.1]

theorem copysign_fields (T : FTy) (x y : FV T) :
    (copysign_float x y).expField = x.expField ∧
      (copysign_float x y).frac = x.frac ∧
      (copysign_float x y).signbit = y.signbit := by
  have hh := encoding_fields (f := T.fmt) y.signbit x.expField x.frac
    (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.mod_lt _ (Nat.two_pow_pos _))
  simp only [copysign_float, jlCopysignFloat, finish_ieee, NaNEncoding.magnitude_parts]
  simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, Nat.mul_comm] using hh

theorem copysign_finite (T : FTy) (x y : FV T) :
    (copysign_float x y).isfinite = x.isfinite := by
  simp only [Fl.isfinite, (copysign_fields T x y).1]

theorem copysign_units (T : FTy) (x y : FV T) :
    dyadicUnits (copysign_float x y) = dyadicUnits x := by
  simp only [dyadicUnits, (copysign_fields T x y).1, (copysign_fields T x y).2.1]

theorem source_isinf_finite (T : FTy) (x : FV T) (hf : x.isfinite = true) :
    isinf_callee x = false := by
  have hne : (abs_float x).toBits ≠ (Fl.inf false : FV T).toBits := by
    intro h
    have hh : (abs_float x).isfinite = (Fl.inf false : FV T).isfinite := by
      simp only [Fl.isfinite, Fl.expField, h]
    rw [abs_finite T x hf, inf_nonfinite] at hh
    contradiction
  simpa only [isinf_callee, egal_float, inf_float, beq_eq_false_iff_ne] using hne

theorem neg_units (T : FTy) (x : FV T) : dyadicUnits x.neg = dyadicUnits x := by
  simp only [dyadicUnits, (neg_fields T x).1, (neg_fields T x).2.1]

/-- Integer magnitude units agree with signed exact rational decoding. -/
theorem signed_units_value (T : FTy) (x : FV T) (hf : x.isfinite = true) :
    x.toRat.1 * (2 ^ (T.fmt.bias + T.fmt.sb - 1) : Nat) =
      signedMantissa x.signbit (dyadicUnits x) * x.toRat.2 := by
  cases hs : x.signbit with
  | false =>
    simpa only [signedMantissa, Bool.false_eq_true, ite_false] using
      dyadicUnits_value T x hf hs
  | true =>
    have hnf : x.neg.isfinite = true := by rw [neg_finite T x, hf]
    have hns : x.neg.signbit = false := by rw [neg_signbit, hs]; rfl
    have hv := dyadicUnits_value T x.neg hnf hns
    rw [neg_toRat T x hf, neg_units T x] at hv
    simp only [Int.neg_mul] at hv
    simp only [signedMantissa, ite_true, Int.neg_mul]
    omega

/-- The complete actual signed remainder routine is finite, restores the
dividend's sign (also on zero), and computes exact magnitude remainder in
minimum-subnormal units on finite nonzero inputs. -/
theorem rem_IEEEFloat_units (T : FTy) (x y : FV T)
    (hxf : x.isfinite = true) (hyf : y.isfinite = true)
    (hxz : x.iszero = false) (hyz : y.iszero = false) :
    let r := rem_IEEEFloat x y
    r.isfinite = true ∧ r.signbit = x.signbit ∧
      dyadicUnits r = dyadicUnits x % dyadicUnits y := by
  have hcore := rem_internal_units T (abs_float x) (abs_float y)
    (abs_finite T x hxf) (abs_finite T y hyf)
    (by rw [abs_iszero T x hxf]; exact hxz)
    (by rw [abs_iszero T y hyf]; exact hyz)
    (abs_fields T x hxf).2.2 (abs_fields T y hyf).2.2
  dsimp only
  simp only [rem_IEEEFloat, source_isfinite_finite T x hxf, source_isfinite_finite T y hyf,
    source_iszero_nonzero T x hxz, source_iszero_nonzero T y hyz,
    Bool.not_false, Bool.true_and, ite_true]
  refine ⟨?_, (copysign_fields T _ x).2.2, ?_⟩
  · rw [copysign_finite T]
    exact hcore.1
  · rw [copysign_units T, hcore.2.2, abs_units T x hxf, abs_units T y hyf]

/-- Exact signed rational form of the full source remainder semantics. -/
theorem rem_IEEEFloat_value (T : FTy) (x y : FV T)
    (hxf : x.isfinite = true) (hyf : y.isfinite = true)
    (hxz : x.iszero = false) (hyz : y.iszero = false) :
    let r := rem_IEEEFloat x y
    r.toRat.1 * (2 ^ (T.fmt.bias + T.fmt.sb - 1) : Nat) =
      signedMantissa x.signbit (dyadicUnits x % dyadicUnits y) * r.toRat.2 := by
  have hr := rem_IEEEFloat_units T x y hxf hyf hxz hyz
  have hv := signed_units_value T (rem_IEEEFloat x y) hr.1
  simpa only [hr.2.1, hr.2.2] using hv

end JuliaLean.Proofs.RemainingGaps.RemainderSigned
