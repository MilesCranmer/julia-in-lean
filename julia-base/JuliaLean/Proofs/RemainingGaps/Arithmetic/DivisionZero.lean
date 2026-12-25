import JuliaLean.Proofs.RemainingGaps.Arithmetic
import JuliaLean.Proofs.RemainingGaps.NaN.Encoding

namespace JuliaLean.Proofs.RemainingGaps.DivisionZero

open JuliaLean
open JuliaLean.Promotion (Fl Fmt half single double)
open JuliaLean.base.float
open JuliaLean.C
open JuliaLean.Proofs.base.div.gaps

set_option maxRecDepth 8192

/-- The runtime's special bfloat finishing step does not affect Julia's three formats. -/
theorem finish_ieee (T : FTy) (x : FV T) : finishFloat x = x := by
  cases T <;> rfl

theorem finite_not_nan {f : Fmt} (x : Fl f) (h : x.isfinite = true) :
    x.isnan = false := by
  have he : x.expField ≠ f.emax := by simpa [Fl.isfinite] using h
  simp [Fl.isnan, he]

theorem finite_not_inf {f : Fmt} (x : Fl f) (h : x.isfinite = true) :
    x.isinf = false := by
  have he : x.expField ≠ f.emax := by simpa [Fl.isfinite] using h
  simp [Fl.isinf, he]

theorem zero_magnitude (T : FTy) (s : Bool) : (Fl.zero s : FV T).magnitude = 0 := by
  cases T <;> cases s <;> decide

theorem zero_iszero (T : FTy) (s : Bool) : (Fl.zero s : FV T).iszero = true := by
  simp [Fl.iszero, zero_magnitude]

theorem zero_finite (T : FTy) (s : Bool) : (Fl.zero s : FV T).isfinite = true := by
  cases T <;> cases s <;> decide

theorem zero_not_nan (T : FTy) (s : Bool) : (Fl.zero s : FV T).isnan = false :=
  finite_not_nan _ (zero_finite T s)

theorem zero_not_inf (T : FTy) (s : Bool) : (Fl.zero s : FV T).isinf = false :=
  finite_not_inf _ (zero_finite T s)

theorem zero_rat_numerator (T : FTy) (s : Bool) : (Fl.zero s : FV T).toRat.1 = 0 := by
  cases T <;> cases s <;> decide

theorem zero_neg (T : FTy) (s : Bool) : (Fl.zero s : FV T).neg = Fl.zero (!s) := by
  cases T <;> cases s <;> rfl

theorem zero_sign (T : FTy) (s : Bool) : (Fl.zero s : FV T).signbit = s := by
  cases T <;> cases s <;> decide

/-- The iszero predicate recognizes exactly the two signed-zero encodings.
The argument is independent of the exponent and significand widths. -/
theorem iszero_encoding {f : Fmt} (x : Fl f) (h : x.iszero = true) :
    x = Fl.zero x.signbit := by
  let m := 2 ^ (f.eb + f.sb)
  have hm : 0 < m := Nat.pow_pos (by decide)
  have hmod : x.toBits % m = 0 := eq_of_beq h
  have hb : x.toBits < 2 * m := by
    have hb := x.bits.isLt
    simpa [Fl.toBits, m, Fmt.width, Nat.add_assoc, Nat.pow_add] using hb
  have hq : x.toBits / m < 2 := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
  have hcases : x.toBits = 0 ∨ x.toBits = m := by
    have hd := Nat.mod_add_div x.toBits m
    have hqcases : x.toBits / m = 0 ∨ x.toBits / m = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ hq)
    rcases hqcases with hq | hq
    · left
      simpa [hmod, hq] using hd.symm
    · right
      simpa [hmod, hq] using hd.symm
  have heq : x.toBits = (if x.signbit then m else 0) := by
    rcases hcases with hz | hs
    · simp [Fl.signbit, hz, show ¬2 ^ (f.eb + f.sb) ≤ 0 by exact Nat.not_le.mpr hm]
    · simp [Fl.signbit, hs, m]
  calc
    x = Fl.ofBits x.toBits := (NaNEncoding.ofBits_toBits x).symm
    _ = Fl.zero x.signbit := by rw [heq]; rfl

theorem expField_from_magnitude {f : Fmt} (x : Fl f) :
    x.expField = x.magnitude / 2 ^ f.sb := by
  simp only [Fl.expField, Fl.magnitude, Nat.pow_add]
  exact (Nat.mod_mul_left_div_self x.toBits (2 ^ f.sb) (2 ^ f.eb)).symm

theorem frac_from_magnitude {f : Fmt} (x : Fl f) :
    x.frac = x.magnitude % 2 ^ f.sb := by
  have hd : 2 ^ f.sb ∣ 2 ^ (f.eb + f.sb) := by
    refine ⟨2 ^ f.eb, ?_⟩
    rw [Nat.pow_add, Nat.mul_comm]
  exact (Nat.mod_mod_of_dvd x.toBits hd).symm

/-- Toggling the sign preserves magnitude for every bit width. -/
theorem neg_magnitude {f : Fmt} (x : Fl f) : x.neg.magnitude = x.magnitude := by
  have hd : 2 ^ (f.eb + f.sb) ∣ 2 ^ f.width := by
    refine ⟨2, ?_⟩
    simp [Fmt.width, Nat.add_assoc, Nat.pow_add, Nat.mul_comm]
  simp only [Fl.neg]
  split
  · rename_i hs
    have hle : 2 ^ (f.eb + f.sb) ≤ x.toBits := of_decide_eq_true hs
    simp only [Fl.magnitude, Fl.ofBits, Fl.toBits, Nat.mod_mod_of_dvd _ hd]
    calc
      (x.toBits - 2 ^ (f.eb + f.sb)) % 2 ^ (f.eb + f.sb) =
          (x.toBits - 2 ^ (f.eb + f.sb) + 2 ^ (f.eb + f.sb)) %
            2 ^ (f.eb + f.sb) := by simp
      _ = x.toBits % 2 ^ (f.eb + f.sb) := by rw [Nat.sub_add_cancel hle]
  · simp only [Fl.magnitude, Fl.ofBits, Fl.toBits, Nat.mod_mod_of_dvd _ hd]
    simp

/-- Toggling the sign leaves every non-sign field unchanged. -/
theorem neg_fields (T : FTy) (x : FV T) :
    x.neg.expField = x.expField ∧ x.neg.frac = x.frac ∧ x.neg.magnitude = x.magnitude := by
  simp only [expField_from_magnitude, frac_from_magnitude, neg_magnitude, and_self]

theorem neg_finite (T : FTy) (x : FV T) : x.neg.isfinite = x.isfinite := by
  simp only [Fl.isfinite, (neg_fields T x).1]

theorem neg_iszero (T : FTy) (x : FV T) : x.neg.iszero = x.iszero := by
  simp only [Fl.iszero, (neg_fields T x).2.2]

theorem neg_source (T : FTy) (x : FV T) (hx : x.isfinite = true) :
    neg_IEEEFloat x = x.neg := by
  simp only [neg_IEEEFloat, neg_float, jlNegFloat, unaryFloat,
    finite_not_nan x hx, Bool.and_false, Bool.false_eq_true, ite_false, finish_ieee]

theorem neg_source_finite (T : FTy) (x : FV T) (hx : x.isfinite = true) :
    (neg_IEEEFloat x).isfinite = true := by
  rw [neg_source T x hx, neg_finite, hx]

theorem neg_source_nonzero (T : FTy) (x : FV T) (hx : x.isfinite = true)
    (hz : x.iszero = false) : (neg_IEEEFloat x).iszero = false := by
  rw [neg_source T x hx, neg_iszero, hz]

theorem source_iszero_zero (T : FTy) (s : Bool) :
    iszero_float (Fl.zero s : FV T) = true := by
  simp [iszero_float, eq_float, jlEqFloat, Fl.eq, zero_float, zero_not_nan, zero_iszero]

theorem source_iszero_nonzero (T : FTy) (x : FV T) (hz : x.iszero = false) :
    iszero_float x = false := by
  have hb : x.toBits ≠ 0 := by
    intro hb
    simp [Fl.iszero, Fl.magnitude, hb] at hz
  have hzero : (Fl.zero false : FV T).toBits = 0 := by cases T <;> rfl
  simp [iszero_float, eq_float, jlEqFloat, Fl.eq, zero_float, hz, hzero, hb]

theorem source_isnan_finite (T : FTy) (x : FV T) (hx : x.isfinite = true) :
    isnan_callee x = false := by
  simp [isnan_callee, eq_float, jlEqFloat, Fl.eq, finite_not_nan x hx]

theorem source_isinf_zero (T : FTy) (s : Bool) :
    isinf_callee (Fl.zero s : FV T) = false := by
  cases T <;> cases s <;> decide

theorem copysign_zero (T : FTy) (s : Bool) (y : FV T) :
    copysign_float (Fl.zero s) y = Fl.zero y.signbit := by
  unfold copysign_float jlCopysignFloat
  rw [zero_magnitude, Nat.zero_add, finish_ieee]
  rfl

/-- The source remainder method returns the zero dividend unchanged. -/
theorem rem_zero (T : FTy) (s : Bool) (y : FV T)
    (hy : y.isfinite = true) (hz : y.iszero = false) :
    rem_IEEEFloat (Fl.zero s) y = Fl.zero s := by
  simp [rem_IEEEFloat, source_iszero_zero, source_isinf_zero,
    source_isnan_finite T y hy, source_iszero_nonzero T y hz]

/-- The source modulo method can change the sign of a zero, but not its value. -/
theorem mod_zero (T : FTy) (s : Bool) (y : FV T)
    (hy : y.isfinite = true) (hz : y.iszero = false) :
    ∃ sign, mod_AbstractFloat (Fl.zero s) y = Fl.zero sign := by
  simp only [mod_AbstractFloat, mod_generic]
  split
  · exact ⟨s, rfl⟩
  · rw [rem_zero T s y hy hz]
    change ∃ sign, (if iszero_float (Fl.zero s : FV T) then
      copysign_float (Fl.zero s) y else _) = Fl.zero sign
    rw [source_iszero_zero]
    exact ⟨y.signbit, copysign_zero T s y⟩

theorem rem_directed_zero (T : FTy) (s : Bool) (y : FV T) (r : RoundingMode)
    (hy : y.isfinite = true) (hz : y.iszero = false) :
    ∃ sign, remFloatDirected (Fl.zero s) y r = Fl.zero sign := by
  cases r <;> simp only [remFloatDirected]
  all_goals first
    | exact ⟨s, rem_zero T s y hy hz⟩
    | exact mod_zero T s y hy hz
    | exact mod_zero T s (neg_IEEEFloat y) (neg_source_finite T y hy)
        (neg_source_nonzero T y hy hz)

/-- Exact division of either zero by any finite nonzero denominator is zero. -/
theorem divide_zero (T : FTy) (s : Bool) (y : FV T)
    (hy : y.isfinite = true) (hz : y.iszero = false) :
    div_IEEEFloat (Fl.zero s) y = Fl.zero (s != y.signbit) := by
  have hya : 0 < y.toRat.1.natAbs := by
    have hn := finite_nonzero_numerator y hy hz
    exact Nat.pos_of_ne_zero (by simpa using hn)
  have hd : (Fl.zero s : FV T).toRat.2 * y.toRat.1.natAbs ≠ 0 :=
    Nat.ne_of_gt (Nat.mul_pos (finite_denominator_positive _ (zero_finite T s)) hya)
  simp [div_IEEEFloat, div_float, jlDivFloat, floatDiv,
    zero_not_nan, finite_not_nan y hy, zero_not_inf, finite_not_inf y hy,
    zero_iszero, hz, zero_sign, zero_rat_numerator, Fl.roundRat, hd, finish_ieee]

theorem subtract_zeros (T : FTy) (s t : Bool) :
    sub_IEEEFloat (Fl.zero s : FV T) (Fl.zero t) = Fl.zero (s && !t) := by
  have hd : (Fl.zero s : FV T).toRat.2 * (Fl.zero (!t) : FV T).toRat.2 ≠ 0 :=
    Nat.ne_of_gt (Nat.mul_pos (finite_denominator_positive _ (zero_finite T s))
      (finite_denominator_positive _ (zero_finite T (!t))))
  simp [sub_IEEEFloat, sub_float, jlSubFloat, floatSub, floatAdd, zero_neg,
    zero_not_nan, zero_not_inf, zero_sign, zero_rat_numerator, Fl.roundRat, hd, finish_ieee]

theorem round_zero (T : FTy) (s : Bool) :
    round_Nearest_llvm (Fl.zero s : FV T) = Fl.zero s := by
  simp [round_Nearest_llvm, rint_llvm, jlRintLlvm, unaryFloat, roundFloat,
    zero_not_nan, zero_iszero, finish_ieee]

/-- The whole supplied source expression returns a signed zero for any mode.
In particular this covers RoundToZero, RoundDown, and RoundUp. -/
theorem directed_divide_zero (T : FTy) (s : Bool) (y : FV T) (r : RoundingMode)
    (hy : y.isfinite = true) (hz : y.iszero = false) :
    ∃ sign, divFloatDirected (Fl.zero s) y r = Fl.zero sign := by
  obtain ⟨t, ht⟩ := rem_directed_zero T s y r hy hz
  refine ⟨(s != y.signbit) && !(t != y.signbit), ?_⟩
  simp only [divFloatDirected, JuliaLean.base.div.div_AbstractFloat, ht,
    divide_zero T s y hy hz, divide_zero T t y hy hz, subtract_zeros, round_zero]

theorem finite_of_iszero (T : FTy) (x : FV T) (hx : x.iszero = true) :
    x.isfinite = true := by
  rw [iszero_encoding x hx]
  exact zero_finite T _

theorem numerator_of_iszero (T : FTy) (x : FV T) (hx : x.iszero = true) :
    x.toRat.1 = 0 := by
  rw [iszero_encoding x hx]
  exact zero_rat_numerator T _

theorem quotient_zero_numerator (T : FTy) (x y : FV T) (hx : x.iszero = true) :
    (quotParts x y).1 = 0 := by
  simp only [quotParts, numerator_of_iszero T x hx, Int.zero_mul, Int.neg_zero]
  split <;> rfl

/-- The registered magnitude precondition holds automatically at a zero dividend. -/
theorem zero_quotient_in_range (T : FTy) (x y : FV T)
    (hx : x.iszero = true) (hy : y.isfinite = true) (hz : y.iszero = false) :
    quotInIntRange x y := by
  have hd := quotient_denominator_positive T x y (finite_of_iszero T x hx) hy hz
  refine ⟨hd, ?_⟩
  simp only [quotient_zero_numerator T x y hx, Int.natAbs_zero, Int.natCast_zero]
  exact Int.mul_pos (Int.pow_pos (by decide)) hd

/-- The exact value conclusion holds for every zero encoding and every mode;
the denominator is arbitrary except for finiteness and nonzeroness. -/
theorem directed_divide_zero_exact (T : FTy) (x y : FV T) (r : RoundingMode)
    (hx : x.iszero = true) (hy : y.isfinite = true) (hz : y.iszero = false) :
    let result := divFloatDirected x y r
    let exact := match r with
      | .ToZero => (quotParts x y).1.tdiv (quotParts x y).2
      | .Down => (quotParts x y).1.fdiv (quotParts x y).2
      | _ => ratCeil (quotParts x y).1 (quotParts x y).2
    result.isfinite = true ∧ result.toRat.1 = exact * (result.toRat.2 : Int) := by
  obtain ⟨s, hs⟩ := directed_divide_zero T x.signbit y r hy hz
  have hr : divFloatDirected x y r = Fl.zero s := by
    simpa only [← iszero_encoding x hx] using hs
  dsimp
  rw [hr]
  cases r <;> simp [zero_finite, zero_rat_numerator, quotient_zero_numerator T x y hx,
    ratCeil]

/-- The full registered directed-division implication, specialized only by the
additional zero-numerator hypothesis.  This is a partial result, not a claim
that `DivFloatDirectedExact` has been settled for nonzero numerators. -/
theorem DivFloatDirectedExact_zero :
    ∀ (T : FTy) (x y : FV T) (r : RoundingMode),
      x.iszero = true →
      r = .ToZero ∨ r = .Down ∨ r = .Up →
      x.isfinite → y.isfinite → (y.iszero = false) →
      quotInIntRange x y →
      let result := divFloatDirected x y r
      let exact := match r with
        | .ToZero => (quotParts x y).1.tdiv (quotParts x y).2
        | .Down => (quotParts x y).1.fdiv (quotParts x y).2
        | _ => ratCeil (quotParts x y).1 (quotParts x y).2
      result.isfinite = true ∧ result.toRat.1 = exact * (result.toRat.2 : Int) := by
  intro T x y r hx _ _ hy hz _
  exact directed_divide_zero_exact T x y r hx hy hz

end JuliaLean.Proofs.RemainingGaps.DivisionZero
