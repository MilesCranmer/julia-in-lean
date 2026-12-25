import JuliaLean.Proofs.Search.parse.IntegerArithmetic
import JuliaLean.base.parsers.ints

/-!
Bounds for the supplied parser's unchecked digit prefix.

These are supporting lemmas for positional exactness and overflow rejection.
The budget proof follows the actual `IntParse.natDigits` recursion for every
fuel value.  The digit-fold bound is mathematical; no alternate parser is
introduced.  Together they justify the parser's `safedigits` budget without
assuming that the complete numeral fits the accumulator.

Model source: `JuliaLean/base/parsers/ints.lean:705-712`.
-/

namespace JuliaLean.Proofs.Search.parse.IntegerPrefixBounds

open JuliaLean JuliaLean.ParsePrint

/-- Even a fuel-truncated digit count never overstates the lower power bound
of a positive integer. -/
theorem natDigits_power_bound (base : Nat) (hb : 0 < base) :
    ∀ fuel n : Nat, 0 < n →
      base ^ (IntParse.natDigits base fuel n - 1) ≤ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    simp only [IntParse.natDigits, Nat.zero_sub, Nat.pow_zero]
    omega
  | succ fuel ih =>
    intro n hn
    by_cases hsmall : n < base
    · simp only [IntParse.natDigits, hsmall, ite_true, Nat.sub_self,
        Nat.pow_zero]
      omega
    · simp only [IntParse.natDigits, hsmall, ite_false, Nat.add_sub_cancel]
      have hq : 0 < n / base := Nat.div_pos (by omega) hb
      have hi := ih (n / base) hq
      by_cases hzero : IntParse.natDigits base fuel (n / base) = 0
      · simp only [hzero, Nat.pow_zero]
        omega
      · have he : (IntParse.natDigits base fuel (n / base) - 1).succ =
            IntParse.natDigits base fuel (n / base) := by omega
        have hm := Nat.le_trans (Nat.mul_le_mul_right base hi)
          (Nat.div_mul_le_self n base)
        simpa only [← Nat.pow_succ, he] using hm

/-- The actual unsigned parsing budget is conservative. This holds without
an upper bound on the radix, whenever the radix is at least two. -/
theorem safe_digit_budget_bound {u : IntTy}
    (hu : u = .u64 ∨ u = .u128) (base : Int) (hblo : 2 ≤ base) :
    base ^ (IntParse.safedigits u base).toNat ≤ u.max := by
  have hn : 0 < 2 ^ u.bits - 1 := by
    rcases hu with rfl | rfl <;> decide
  have hmax : ((2 ^ u.bits - 1 : Nat) : Int) = u.max := by
    rcases hu with rfl | rfl <;> decide
  have hb : 0 < base.toNat := by omega
  have hbound := natDigits_power_bound base.toNat hb 130 (2 ^ u.bits - 1) hn
  have hcast : ((base.toNat ^
      (IntParse.natDigits base.toNat 130 (2 ^ u.bits - 1) - 1) : Nat) : Int) ≤
      ((2 ^ u.bits - 1 : Nat) : Int) := Int.ofNat_le.mpr hbound
  rw [Int.natCast_pow, Int.toNat_of_nonneg (by omega), hmax] at hcast
  have hcount : (IntParse.safedigits u base).toNat =
      IntParse.natDigits base.toNat 130 (2 ^ u.bits - 1) - 1 := by
    unfold IntParse.safedigits
    omega
  rw [hcount]
  exact hcast

/-- A valid positional digit sequence is strictly below the next power
multiple for every nonnegative initial accumulator. -/
theorem digit_fold_lt_power (base : Int) (hb : 0 ≤ base) :
    ∀ digits : List Int, (∀ d ∈ digits, 0 ≤ d ∧ d < base) →
      ∀ start : Int, 0 ≤ start →
        digits.foldl (fun n d => n * base + d) start <
          (start + 1) * base ^ digits.length := by
  intro digits
  induction digits with
  | nil =>
    intro hds start hs
    simp
    omega
  | cons d ds ih =>
    intro hds start hs
    have hd := hds d (by simp)
    have htail : ∀ digit ∈ ds, 0 ≤ digit ∧ digit < base := by
      intro digit hmem
      exact hds digit (by simp [hmem])
    have hnext : 0 ≤ start * base + d :=
      Int.add_nonneg (Int.mul_nonneg hs hb) hd.1
    have hfold := ih htail (start * base + d) hnext
    have hcoef : start * base + d + 1 ≤ (start + 1) * base := by
      rw [Int.add_mul, Int.one_mul]
      omega
    have hmul := Int.mul_le_mul_of_nonneg_right hcoef
      (Int.pow_nonneg (m := ds.length) hb)
    have hbound := Int.lt_of_lt_of_le hfold hmul
    simpa only [List.foldl_cons, List.length_cons, Int.pow_succ',
      Int.mul_assoc] using hbound

/-- Every valid digit prefix of at most the actual `safedigits` budget fits
the unsigned accumulator, regardless of the remaining numeral's magnitude. -/
theorem safe_digit_prefix_fits {u : IntTy}
    (hu : u = .u64 ∨ u = .u128) (base : Int)
    (hblo : 2 ≤ base) (_hbhi : base ≤ 62) (digits : List Int)
    (hds : ∀ d ∈ digits, 0 ≤ d ∧ d < base)
    (hlength : digits.length ≤ (IntParse.safedigits u base).toNat) :
    digits.foldl (fun n d => n * base + d) 0 ≤ u.max := by
  have hfold := digit_fold_lt_power base (by omega) digits hds 0 (by decide)
  simp only [Int.zero_add, Int.one_mul] at hfold
  have hbudget := safe_digit_budget_bound hu base hblo
  have hpower : base ^ digits.length ≤
      base ^ (IntParse.safedigits u base).toNat := by
    by_cases he : digits.length = (IntParse.safedigits u base).toNat
    · rw [he]
      exact Int.le_refl _
    · exact Int.le_of_lt (Int.pow_lt_pow_of_lt (by omega) (by omega))
  exact Int.le_trans (Int.le_of_lt hfold) (Int.le_trans hpower hbudget)

end JuliaLean.Proofs.Search.parse.IntegerPrefixBounds
