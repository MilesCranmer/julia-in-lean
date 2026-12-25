import JuliaLean.Proofs.Search.parse.IntegerCheckedLoop

/-!
Overflow classification of the actual checked integer parsing loop.

The statements concern arbitrary finite valid digit sequences, with no bound
on their mathematical value. Both multiplication overflow and addition
overflow are justified by the supplied arithmetic implementation. A valid
remaining suffix makes `overflowfailure` preserve the overflow classification.
Source invariant: supplied `JuliaLean/base/parsers/ints.lean:701-703,777-789`.
-/

namespace JuliaLean.Proofs.Search.parse.IntegerCheckedOverflow

open JuliaLean JuliaLean.ParsePrint IntegerArithmetic IntegerCheckedLoop

theorem digitsAt_lt_base (s : IntParse.Bytes) (base : Int) :
    ∀ (digits : List Int) (i : Int), DigitsAt s base i digits →
      (∀ d ∈ digits, d < base) → ∀ k : Nat, k < digits.length →
      (IntParse.digitvalue (IntParse.cu s (i + (k : Int))) base).val < base := by
  intro digits
  induction digits with
  | nil => intro i hread hds k hk; simp only [List.length_nil] at hk; omega
  | cons d ds ih =>
    intro i hread hds k hk
    cases k with
    | zero =>
      have hzero : (IntParse.digitvalue (IntParse.cu s i) base).val = d := hread.1
      simpa [hzero] using hds d (by simp)
    | succ k =>
      have hi : i + ((k + 1 : Nat) : Int) = (i + 1) + (k : Int) := by omega
      rw [hi]
      exact ih (i + 1) hread.2
        (fun x hx => hds x (by simp [hx])) k
        (by simp only [List.length_cons] at hk; omega)

theorem overflowfailure_of_digits (s : IntParse.Bytes) (base i j : Int)
    (digits : List Int) (hspan : j + 1 = i + (digits.length : Int))
    (hread : DigitsAt s base i digits) (hds : ∀ d ∈ digits, d < base) :
    IntParse.overflowfailure s i j base = true := by
  have hlength : (j - i + 1).toNat = digits.length := by omega
  simp only [IntParse.overflowfailure, hlength, List.all_eq_true, List.mem_range,
    decide_eq_true_eq]
  exact digitsAt_lt_base s base digits i hread hds

/-- The disjunction of the exact multiplication and addition flags agrees
with overflow of the unbounded Horner step. If multiplication fits, its
wrapped result is the exact product; otherwise its flag already suffices. -/
theorem checked_step_overflow_flag {u : IntTy} (hu : u = .u64 ∨ u = .u128)
    (n : JInt u) (base digit : Int) (hb : 0 ≤ base) (hd : 0 ≤ digit) :
    (decide (u.max < n.val * base) ||
      decide (u.max < (JInt.wrap u (n.val * base)).val + digit)) =
      decide (u.max < n.val * base + digit) := by
  by_cases hp : u.max < n.val * base
  · have hsum : u.max < n.val * base + digit := by omega
    simp [hp, hsum]
  · have hprod := unsigned_wrap_value hu (n.val * base)
      (Int.mul_nonneg (unsigned_value_nonnegative hu n) hb) (by omega)
    simp [hp, hprod]

/-- Every valid digit sequence whose final mathematical fold exceeds the
accumulator maximum returns the model's `overflow` result. The input can
have arbitrary length and arbitrarily many leading zeros. -/
theorem checkedLoopOverflow {u : IntTy} (hu : u = .u64 ∨ u = .u128)
    (t : IntTy) (s : IntParse.Bytes) (base : Int) (hblo : 2 ≤ base) (hbhi : base ≤ 62) :
    ∀ (digits : List Int) (i j : Int) (fuel : Nat) (n : JInt u),
      j + 1 = i + (digits.length : Int) → digits.length ≤ fuel →
      (∀ d ∈ digits, 0 ≤ d ∧ d < base) → DigitsAt s base i digits →
      u.max < digits.foldl (fun value digit => value * base + digit) n.val →
      IntParse.checkedLoop t s j base fuel (n, i) = .ok (.inr .overflow) := by
  intro digits
  induction digits with
  | nil =>
    intro i j fuel n hspan hfuel hds hread hoverflow
    have hn := n.property.2
    simp only [List.foldl_nil] at hoverflow
    omega
  | cons d ds ih =>
    intro i j fuel n hspan hfuel hds hread hoverflow
    have hd : 0 ≤ d ∧ d < base := hds d (by simp)
    have htail : ∀ x ∈ ds, 0 ≤ x ∧ x < base := by
      intro x hx
      exact hds x (by simp [hx])
    have hread0 : (IntParse.digitvalue (IntParse.cu s i) base).val = d := hread.1
    have hreadTail : DigitsAt s base (i + 1) ds := hread.2
    have hi : i ≤ j := by simp only [List.length_cons, Int.natCast_add] at hspan; omega
    have hspanTail : j + 1 = (i + 1) + (ds.length : Int) := by
      simp only [List.length_cons, Int.natCast_add] at hspan
      omega
    have hb : 0 ≤ base ∧ base ≤ u.max :=
      ⟨by omega, Int.le_trans hbhi (unsigned_max_ge_62 hu)⟩
    have hdBound : 0 ≤ d ∧ d ≤ u.max := ⟨hd.1, by omega⟩
    have hrem : JInt.rem u (IntParse.digitvalue (IntParse.cu s i) base) = JInt.wrap u d := by
      unfold JInt.rem
      rw [hread0]
    change u.max < ds.foldl (fun value digit => value * base + digit) (n.val * base + d)
      at hoverflow
    cases fuel with
    | zero => simp only [List.length_cons] at hfuel; omega
    | succ fuel =>
      simp only [IntParse.checkedLoop, hi, ite_true, hread0,
        show ¬ d ≥ base by omega, ite_false]
      by_cases hstepFit : n.val * base + d ≤ u.max
      · obtain ⟨hmul, hadd, hstepVal⟩ :=
          checkedMultiplyAdd_noOverflow hu n base d hb hdBound hstepFit
        simp only [hmul, Bind.bind, Except.bind, hrem, hadd,
          Bool.false_or, Bool.false_eq_true, ite_false]
        apply ih (i + 1) j fuel (JInt.wrap u (n.val * base + d)) hspanTail
          (by simp only [List.length_cons] at hfuel; omega) htail hreadTail
        rw [hstepVal]
        exact hoverflow
      · have hbase := unsigned_wrap_value hu base hb.1 hb.2
        have hdigit := unsigned_wrap_value hu d hdBound.1 hdBound.2
        simp only [unsignedCheckedMulSpecification hu, hbase, Bind.bind, Except.bind,
          hrem, unsignedCheckedAddSpecification hu, hdigit]
        have hflags : (decide (u.max < n.val * base) ||
            decide (u.max < (JInt.wrap u (n.val * base)).val + d)) = true := by
          rw [checked_step_overflow_flag hu n base d hb.1 hd.1]
          exact decide_eq_true (by omega)
        have hrest := overflowfailure_of_digits s base (i + 1) j ds hspanTail hreadTail
          (fun x hx => (htail x hx).2)
        simp [hflags, hrest, Pure.pure, Except.pure]

/-- Complete mathematical result classification on valid input: the checked
loop returns the exact fold when it fits, and `overflow` otherwise. -/
theorem checkedLoopValueOrOverflow {u : IntTy} (hu : u = .u64 ∨ u = .u128)
    (t : IntTy) (s : IntParse.Bytes) (base : Int) (hblo : 2 ≤ base) (hbhi : base ≤ 62)
    (digits : List Int) (i j : Int) (fuel : Nat) (n : JInt u)
    (hspan : j + 1 = i + (digits.length : Int)) (hfuel : digits.length ≤ fuel)
    (hds : ∀ d ∈ digits, 0 ≤ d ∧ d < base) (hread : DigitsAt s base i digits) :
    IntParse.checkedLoop t s j base fuel (n, i) =
      .ok (if digits.foldl (fun value digit => value * base + digit) n.val ≤ u.max
        then .inl (JInt.wrap u (digits.foldl (fun value digit => value * base + digit) n.val))
        else .inr .overflow) := by
  by_cases hfit : digits.foldl (fun value digit => value * base + digit) n.val ≤ u.max
  · simp only [hfit, ite_true]
    exact checkedLoopExact hu t s base hblo hbhi digits i j fuel n hspan hfuel hds hread hfit
  · simp only [hfit, ite_false]
    exact checkedLoopOverflow hu t s base hblo hbhi digits i j fuel n hspan hfuel hds hread
      (by omega)

end JuliaLean.Proofs.Search.parse.IntegerCheckedOverflow
