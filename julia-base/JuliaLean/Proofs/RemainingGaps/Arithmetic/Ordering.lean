import JuliaLean.Proofs.RemainingGaps.Arithmetic.Packing

namespace JuliaLean.Proofs.RemainingGaps.FloatOrdering

open JuliaLean JuliaLean.Promotion
open FloatPacking

/-- The unsigned encoding of a nonnegative value has its sign bit clear. -/
theorem nonnegative_bits {f : Fmt} (x : Fl f) (hs : x.signbit = false) :
    x.toBits < 2 ^ (f.eb + f.sb) := by
  simpa only [Fl.signbit, decide_eq_false_iff_not, Nat.not_le] using hs

theorem nonnegative_zero {f : Fmt} (x : Fl f) (hs : x.signbit = false) :
    x.iszero = (x.toBits == 0) := by
  have hb := nonnegative_bits x hs
  simp only [Fl.iszero, Fl.magnitude, Nat.mod_eq_of_lt hb]

/-- For nonnegative non-NaN values, the IEEE order is exactly the unsigned
encoding order. No finite-value precondition is needed, so infinity is included. -/
theorem nonnegative_le_iff {f : Fmt} (x y : Fl f)
    (hx : x.isnan = false) (hy : y.isnan = false)
    (hsx : x.signbit = false) (hsy : y.signbit = false) :
    Fl.le x y = true ↔ x.toBits ≤ y.toBits := by
  simp only [Fl.le, Fl.lt, Fl.eq, hx, hy, hsx, hsy,
    Bool.false_or, Bool.not_false, Bool.true_and, Bool.false_eq_true,
    ite_false, bne_self_eq_false, nonnegative_zero x hsx, nonnegative_zero y hsy]
  by_cases hz : x.toBits = 0 ∧ y.toBits = 0
  · simp [hz.1, hz.2]
  · have hb : (x.toBits == 0 && y.toBits == 0) = false := by simpa using hz
    simp only [hb, Bool.false_eq_true, ite_false, Bool.or_false,
      Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    omega

theorem nonnegative_lt_iff {f : Fmt} (x y : Fl f)
    (hx : x.isnan = false) (hy : y.isnan = false)
    (hsx : x.signbit = false) (hsy : y.signbit = false) :
    Fl.lt x y = true ↔ x.toBits < y.toBits := by
  simp only [Fl.lt, hx, hy, hsx, hsy, Bool.false_or,
    Bool.false_eq_true, ite_false, bne_self_eq_false,
    nonnegative_zero x hsx, nonnegative_zero y hsy]
  by_cases hz : x.toBits = 0 ∧ y.toBits = 0
  · simp [hz.1, hz.2]
  · have hb : (x.toBits == 0 && y.toBits == 0) = false := by simpa using hz
    simp only [hb, Bool.false_eq_true, ite_false, decide_eq_true_eq]

theorem magnitude_bits (T : FTy) (m : Nat)
    (hm : m ≤ T.fmt.emax * 2 ^ T.fmt.sb) :
    (Fl.ofBits m : FV T).toBits = m := by
  apply Nat.mod_eq_of_lt
  cases T <;> simp [FTy.fmt, Fmt.width, Fmt.emax, half, single, double] at * <;> omega

theorem magnitude_le_iff (T : FTy) (m n : Nat)
    (hm : m ≤ T.fmt.emax * 2 ^ T.fmt.sb)
    (hn : n ≤ T.fmt.emax * 2 ^ T.fmt.sb) :
    Fl.le (Fl.ofBits m : FV T) (Fl.ofBits n) = true ↔ m ≤ n := by
  have hx := magnitude_class T false m hm
  have hy := magnitude_class T false n hn
  simp only [Bool.false_eq_true, ite_false, Nat.zero_add] at hx hy
  rw [nonnegative_le_iff _ _ hx.1 hy.1 hx.2 hy.2,
    magnitude_bits T m hm, magnitude_bits T n hn]

theorem magnitude_lt_iff (T : FTy) (m n : Nat)
    (hm : m ≤ T.fmt.emax * 2 ^ T.fmt.sb)
    (hn : n ≤ T.fmt.emax * 2 ^ T.fmt.sb) :
    Fl.lt (Fl.ofBits m : FV T) (Fl.ofBits n) = true ↔ m < n := by
  have hx := magnitude_class T false m hm
  have hy := magnitude_class T false n hn
  simp only [Bool.false_eq_true, ite_false, Nat.zero_add] at hx hy
  rw [nonnegative_lt_iff _ _ hx.1 hy.1 hx.2 hy.2,
    magnitude_bits T m hm, magnitude_bits T n hn]

theorem one_encoding (T : FTy) :
    Promotion.one T = Fl.ofBits (T.fmt.bias * 2 ^ T.fmt.sb) := by
  cases T <;> decide

theorem one_magnitude_bound (T : FTy) :
    T.fmt.bias * 2 ^ T.fmt.sb ≤ T.fmt.emax * 2 ^ T.fmt.sb := by
  cases T <;> decide

theorem magnitude_at_most_one (T : FTy) (m : Nat)
    (hm : m ≤ T.fmt.emax * 2 ^ T.fmt.sb) :
    Fl.le (Fl.ofBits m) (Promotion.one T) = true ↔ m ≤ T.fmt.bias * 2 ^ T.fmt.sb := by
  rw [one_encoding, magnitude_le_iff T m _ hm (one_magnitude_bound T)]

theorem magnitude_at_least_one (T : FTy) (m : Nat)
    (hm : m ≤ T.fmt.emax * 2 ^ T.fmt.sb) :
    Fl.le (Promotion.one T) (Fl.ofBits m) = true ↔ T.fmt.bias * 2 ^ T.fmt.sb ≤ m := by
  rw [one_encoding, magnitude_le_iff T _ m (one_magnitude_bound T) hm]

end JuliaLean.Proofs.RemainingGaps.FloatOrdering
