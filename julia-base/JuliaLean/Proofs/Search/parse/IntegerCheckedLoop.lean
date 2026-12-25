import JuliaLean.Proofs.Search.parse.IntegerArithmetic
import JuliaLean.base.parsers.ints

/-!
Arbitrary-length positional arithmetic for the actual supplied checked loop.
`DigitsAt` is a relation between buffer positions and their mathematical
digit values.  It does not implement parsing.  The conclusion is about
`IntParse.checkedLoop` itself, including both checked arithmetic operations.

Source invariant: supplied `JuliaLean/base/parsers/ints.lean:777-789`, whose
source citation is `base/parsers/ints.jl:146-153`.
-/

namespace JuliaLean.Proofs.Search.parse.IntegerCheckedLoop

open JuliaLean JuliaLean.ParsePrint IntegerArithmetic

/-- Consecutive bytes decode to the specified mathematical digit sequence. -/
def DigitsAt (s : IntParse.Bytes) (base : Int) (i : Int) : List Int → Prop
  | [] => True
  | d :: ds =>
    (IntParse.digitvalue (IntParse.cu s i) base).val = d ∧
      DigitsAt s base (i + 1) ds

/-- Every length of valid suffix is accumulated exactly if its mathematical
Horner value fits the unsigned accumulator. All initial accumulator values,
buffer positions, supported bases, and sufficient fuel amounts are covered. -/
theorem checkedLoopExact {u : IntTy} (hu : u = .u64 ∨ u = .u128)
    (t : IntTy) (s : IntParse.Bytes) (base : Int) (hblo : 2 ≤ base) (hbhi : base ≤ 62) :
    ∀ (digits : List Int) (i j : Int) (fuel : Nat) (n : JInt u),
      j + 1 = i + (digits.length : Int) → digits.length ≤ fuel →
      (∀ d ∈ digits, 0 ≤ d ∧ d < base) → DigitsAt s base i digits →
      digits.foldl (fun value digit => value * base + digit) n.val ≤ u.max →
      IntParse.checkedLoop t s j base fuel (n, i) =
        .ok (.inl (JInt.wrap u
          (digits.foldl (fun value digit => value * base + digit) n.val))) := by
  intro digits
  induction digits with
  | nil =>
    intro i j fuel n hspan hfuel hds hread hfit
    have hi : ¬ i ≤ j := by simp only [List.length_nil] at hspan; omega
    cases fuel <;>
      simp [IntParse.checkedLoop, hi, wrap_existing_value, Pure.pure, Except.pure]
  | cons d ds ih =>
    intro i j fuel n hspan hfuel hds hread hfit
    have hd : 0 ≤ d ∧ d < base := hds d (by simp)
    have htail : ∀ x ∈ ds, 0 ≤ x ∧ x < base := by
      intro x hx
      exact hds x (by simp [hx])
    have htail0 : ∀ x ∈ ds, 0 ≤ x := fun x hx => (htail x hx).1
    have hread0 : (IntParse.digitvalue (IntParse.cu s i) base).val = d := hread.1
    have hreadTail : DigitsAt s base (i + 1) ds := hread.2
    have hi : i ≤ j := by simp only [List.length_cons, Int.natCast_add] at hspan; omega
    have hstep0 : 0 ≤ n.val * base + d :=
      Int.add_nonneg (Int.mul_nonneg (unsigned_value_nonnegative hu n) (by omega)) hd.1
    have hstepLe := digit_fold_ge_start base (by omega) ds htail0
      (n.val * base + d) hstep0
    change ds.foldl (fun value digit => value * base + digit) (n.val * base + d) ≤ u.max
      at hfit
    have hstepFit : n.val * base + d ≤ u.max := Int.le_trans hstepLe hfit
    have hb : 0 ≤ base ∧ base ≤ u.max :=
      ⟨by omega, Int.le_trans hbhi (unsigned_max_ge_62 hu)⟩
    have hdBound : 0 ≤ d ∧ d ≤ u.max := ⟨hd.1, by omega⟩
    obtain ⟨hmul, hadd, hstepVal⟩ := checkedMultiplyAdd_noOverflow hu n base d hb hdBound hstepFit
    have hrem : JInt.rem u (IntParse.digitvalue (IntParse.cu s i) base) = JInt.wrap u d := by
      unfold JInt.rem
      rw [hread0]
    cases fuel with
    | zero => simp only [List.length_cons] at hfuel; omega
    | succ fuel =>
      simp only [IntParse.checkedLoop, hi, ite_true, hread0,
        show ¬ d ≥ base by omega, ite_false, hmul, Bind.bind, Except.bind,
        hrem, hadd, Bool.false_or, Bool.false_eq_true]
      have hspanTail : j + 1 = (i + 1) + (ds.length : Int) := by
        simp only [List.length_cons, Int.natCast_add] at hspan
        omega
      have hfitTail : ds.foldl (fun value digit => value * base + digit)
          (JInt.wrap u (n.val * base + d)).val ≤ u.max := by
        rw [hstepVal]
        exact hfit
      have hresult := ih (i + 1) j fuel (JInt.wrap u (n.val * base + d))
        hspanTail (by simp only [List.length_cons] at hfuel; omega)
        htail hreadTail hfitTail
      simpa only [List.foldl_cons, hstepVal] using hresult

end JuliaLean.Proofs.Search.parse.IntegerCheckedLoop
