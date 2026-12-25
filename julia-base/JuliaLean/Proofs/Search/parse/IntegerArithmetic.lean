import JuliaLean.base.checked

/-!
Arithmetic support for positional exactness of the supplied integer parser.

The parser accumulates in `UInt64` or `UInt128`.  For `UInt128`, multiplication
checks overflow by comparing against `fld(typemax(UInt128), y)`; the lemmas
below relate that threshold to unbounded multiplication.  They are supporting
lemmas for parsing, not separately registered promises about `checked.jl`.

Sources: supplied `JuliaLean/base/checked.lean` (`IntArith.Checked`), mirroring
`base/checked.jl:238-280`; supplied `JuliaLean/base/parsers/ints.lean:777-837`.
-/

namespace JuliaLean.Proofs.Search.parse.IntegerArithmetic

open JuliaLean JuliaLean.ParsePrint

theorem unsigned_min_zero {u : IntTy} (hu : u = .u64 ∨ u = .u128) :
    u.min = 0 := by
  rcases hu with rfl | rfl <;> rfl

theorem unsigned_max_nonnegative {u : IntTy} (hu : u = .u64 ∨ u = .u128) :
    0 ≤ u.max := by
  rcases hu with rfl | rfl <;> decide

theorem unsigned_max_ge_62 {u : IntTy} (hu : u = .u64 ∨ u = .u128) :
    62 ≤ u.max := by
  rcases hu with rfl | rfl <;> decide

theorem unsigned_value_nonnegative {u : IntTy} (hu : u = .u64 ∨ u = .u128)
    (x : JInt u) : 0 ≤ x.val := by
  have hx := x.property.1
  have hm := unsigned_min_zero hu
  omega

theorem typemax_value (t : IntTy) : (JInt.typemax t).val = t.max := by
  change wrapInt t t.max = t.max
  apply wrapInt_of_inRange
  exact ⟨by cases t <;> decide, Int.le_refl _⟩

theorem unsigned_wrap_value {u : IntTy} (hu : u = .u64 ∨ u = .u128)
    (x : Int) (hlo : 0 ≤ x) (hhi : x ≤ u.max) :
    (JInt.wrap u x).val = x := by
  apply wrapInt_of_inRange
  exact ⟨by simpa [unsigned_min_zero hu] using hlo, hhi⟩

theorem wrap_existing_value {u : IntTy} (x : JInt u) : JInt.wrap u x.val = x := by
  apply Subtype.ext
  exact wrapInt_of_inRange u x.val x.property

/-- The actual checked multiply returns the wrapping mathematical product;
its overflow flag is true exactly when the nonnegative product exceeds the
unsigned accumulator maximum. All possible accumulator inputs are covered. -/
theorem unsignedCheckedMulSpecification {u : IntTy}
    (hu : u = .u64 ∨ u = .u128) (x y : JInt u) :
    IntArith.Checked.mulWithOverflow x y =
      .ok (JInt.wrap u (x.val * y.val), decide (u.max < x.val * y.val)) := by
  rcases hu with rfl | rfl
  · have hp := Int.mul_nonneg
      (unsigned_value_nonnegative (Or.inl rfl) x)
      (unsigned_value_nonnegative (Or.inl rfl) y)
    change Except.ok (JInt.wrap .u64 (x.val * y.val),
        decide (¬ (IntTy.u64.min ≤ x.val * y.val ∧ x.val * y.val ≤ IntTy.u64.max))) =
      Except.ok (JInt.wrap .u64 (x.val * y.val), decide (IntTy.u64.max < x.val * y.val))
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and, decide_eq_decide]
    change ¬ (0 ≤ x.val * y.val ∧ x.val * y.val ≤ IntTy.u64.max) ↔
      IntTy.u64.max < x.val * y.val
    omega
  · have hx := unsigned_value_nonnegative (Or.inr rfl) x
    have hy0 := unsigned_value_nonnegative (Or.inr rfl) y
    have hmax := unsigned_max_nonnegative (u := .u128) (Or.inr rfl)
    by_cases hy : 0 < y.val
    · have hne : y.val ≠ 0 := by omega
      have hdiv : JInt.fld (JInt.typemax .u128) y =
          .ok (JInt.wrap .u128 (IntTy.u128.max / y.val)) := by
        simp [JInt.fld, JInt.div, IntTy.signed, hne, typemax_value,
          Int.tdiv_eq_ediv_of_nonneg hmax, Bind.bind, Except.bind,
          Pure.pure, Except.pure]
      have hquot : (JInt.wrap .u128 (IntTy.u128.max / y.val)).val =
          IntTy.u128.max / y.val :=
        unsigned_wrap_value (Or.inr rfl) _ (Int.ediv_nonneg hmax hy0)
          (Int.ediv_le_self y.val hmax)
      simp only [IntArith.Checked.mulWithOverflow, reduceCtorEq, ite_false,
        ite_true, hy, hdiv, Bind.bind, Except.bind, Pure.pure, Except.pure]
      change Except.ok (JInt.wrap .u128 (x.val * y.val),
          decide ((JInt.wrap .u128 (IntTy.u128.max / y.val)).val < x.val)) =
        Except.ok (JInt.wrap .u128 (x.val * y.val),
          decide (IntTy.u128.max < x.val * y.val))
      rw [hquot]
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and, decide_eq_decide]
      exact Int.ediv_lt_iff_lt_mul hy
    · have hz : y.val = 0 := by omega
      simp only [IntArith.Checked.mulWithOverflow, reduceCtorEq, ite_false,
        ite_true, hy, Bind.bind, Except.bind, Pure.pure, Except.pure]
      change Except.ok (JInt.wrap .u128 (x.val * y.val), false) =
        Except.ok (JInt.wrap .u128 (x.val * y.val),
          decide (IntTy.u128.max < x.val * y.val))
      simp [hz, Int.not_lt.mpr hmax]

/-- The checked addition following multiplication has the analogous exact
overflow flag for every possible unsigned accumulator and addend. -/
theorem unsignedCheckedAddSpecification {u : IntTy}
    (hu : u = .u64 ∨ u = .u128) (x y : JInt u) :
    IntArith.Checked.addWithOverflow x y =
      (JInt.wrap u (x.val + y.val), decide (u.max < x.val + y.val)) := by
  have hp := Int.add_nonneg (unsigned_value_nonnegative hu x)
    (unsigned_value_nonnegative hu y)
  change (JInt.wrap u (x.val + y.val),
      decide (¬ (u.min ≤ x.val + y.val ∧ x.val + y.val ≤ u.max))) =
    (JInt.wrap u (x.val + y.val), decide (u.max < x.val + y.val))
  have hm := unsigned_min_zero hu
  simp only [Prod.mk.injEq, true_and, decide_eq_decide]
  omega

/-- A complete checked Horner step is exact whenever its mathematical result
fits. The proof separately justifies the product and the subsequent sum. -/
theorem checkedMultiplyAdd_noOverflow {u : IntTy}
    (hu : u = .u64 ∨ u = .u128) (n : JInt u) (base digit : Int)
    (hb : 0 ≤ base ∧ base ≤ u.max) (hd : 0 ≤ digit ∧ digit ≤ u.max)
    (hfit : n.val * base + digit ≤ u.max) :
    let product := JInt.wrap u (n.val * base)
    let result := JInt.wrap u (n.val * base + digit)
    IntArith.Checked.mulWithOverflow n (JInt.wrap u base) = .ok (product, false) ∧
      IntArith.Checked.addWithOverflow product (JInt.wrap u digit) = (result, false) ∧
      result.val = n.val * base + digit := by
  have hprod0 := Int.mul_nonneg (unsigned_value_nonnegative hu n) hb.1
  have hprodhi : n.val * base ≤ u.max := by omega
  have hbase := unsigned_wrap_value hu base hb.1 hb.2
  have hdigit := unsigned_wrap_value hu digit hd.1 hd.2
  have hprod := unsigned_wrap_value hu (n.val * base) hprod0 hprodhi
  dsimp only
  constructor
  · rw [unsignedCheckedMulSpecification hu, hbase]
    simp [show ¬ u.max < n.val * base by omega]
  · constructor
    · rw [unsignedCheckedAddSpecification hu, hprod, hdigit]
      simp [show ¬ u.max < n.val * base + digit by omega]
    · exact unsigned_wrap_value hu _ (Int.add_nonneg hprod0 hd.1) hfit

/-- The mathematical reference fold stays nonnegative on nonnegative digits. -/
theorem nonnegative_digit_fold (base : Int) (hb : 0 ≤ base) (digits : List Int)
    (hd : ∀ d ∈ digits, 0 ≤ d) (start : Int) (hs : 0 ≤ start) :
    0 ≤ digits.foldl (fun n d => n * base + d) start := by
  revert start
  revert hd
  induction digits with
  | nil => intro hd start hs; exact hs
  | cons d ds ih =>
    intro hd start hs
    have hd0 := hd d (by simp)
    have hds : ∀ x ∈ ds, 0 ≤ x := by
      intro x hx
      exact hd x (by simp [hx])
    exact ih hds (start * base + d) (Int.add_nonneg (Int.mul_nonneg hs hb) hd0)

/-- In any positive integer base, a nonnegative Horner accumulator cannot
decrease as further nonnegative digits are appended. -/
theorem digit_fold_ge_start (base : Int) (hb : 1 ≤ base) (digits : List Int)
    (hd : ∀ d ∈ digits, 0 ≤ d) (start : Int) (hs : 0 ≤ start) :
    start ≤ digits.foldl (fun n d => n * base + d) start := by
  revert start
  revert hd
  induction digits with
  | nil => intro hd start hs; exact Int.le_refl _
  | cons d ds ih =>
    intro hd start hs
    have hd0 := hd d (by simp)
    have hds : ∀ x ∈ ds, 0 ≤ x := by
      intro x hx
      exact hd x (by simp [hx])
    have hm := Int.mul_le_mul_of_nonneg_left hb hs
    simp only [Int.mul_one] at hm
    have hstep : start ≤ start * base + d := by omega
    exact Int.le_trans hstep (ih hds (start * base + d) (by omega))

end JuliaLean.Proofs.Search.parse.IntegerArithmetic
