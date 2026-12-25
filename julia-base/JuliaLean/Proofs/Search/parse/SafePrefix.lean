import JuliaLean.Proofs.Search.parse.IntegerCheckedLoop

namespace JuliaLean.Proofs.Search.parse.SafePrefix

open JuliaLean JuliaLean.ParsePrint IntegerArithmetic IntegerCheckedLoop

/-!
Exactness support for the supplied scalar unchecked prefix loop. A
nonnegative positional prefix cannot exceed the complete positional value,
so representability of the latter justifies every wrapping operation here.
This is a theorem about the supplied loop, not a replacement implementation.
Source: base/parsers/ints.jl:137-143, mirrored by IntParse.safeLoop.
-/

/-- Every valid digit span is accumulated exactly by the scalar prefix loop
when its complete mathematical result fits the unsigned accumulator. -/
theorem safeLoopExact {u : IntTy} (hu : u = .u64 ∨ u = .u128)
    (s : IntParse.Bytes) (base : Int) (hblo : 2 ≤ base) (hbhi : base ≤ 62) :
    ∀ (digits : List Int) (i k : Int) (fuel : Nat) (n : JInt u),
      k + 1 = i + (digits.length : Int) → digits.length ≤ fuel →
      (∀ d ∈ digits, 0 ≤ d ∧ d < base) → DigitsAt s base i digits →
      digits.foldl (fun value digit => value * base + digit) n.val ≤ u.max →
      IntParse.safeLoop s k base fuel (n, i) =
        some (JInt.wrap u
          (digits.foldl (fun value digit => value * base + digit) n.val), k + 1) := by
  intro digits
  induction digits with
  | nil =>
    intro i k fuel n hspan hfuel hds hread hfit
    have hi : ¬ i ≤ k := by simp only [List.length_nil] at hspan; omega
    have he : i = k + 1 := by simp only [List.length_nil] at hspan; omega
    cases fuel with
    | zero => simp [IntParse.safeLoop, he, wrap_existing_value]
    | succ fuel =>
      simp only [IntParse.safeLoop, hi, ite_false, List.foldl_nil, wrap_existing_value]
      simp only [he]
  | cons d ds ih =>
    intro i k fuel n hspan hfuel hds hread hfit
    have hd : 0 ≤ d ∧ d < base := hds d (by simp)
    have htail : ∀ x ∈ ds, 0 ≤ x ∧ x < base := by
      intro x hx
      exact hds x (by simp [hx])
    have hread0 : (IntParse.digitvalue (IntParse.cu s i) base).val = d := hread.1
    have hreadTail : DigitsAt s base (i + 1) ds := hread.2
    have hi : i ≤ k := by simp only [List.length_cons, Int.natCast_add] at hspan; omega
    have hn0 := unsigned_value_nonnegative hu n
    have hprod0 := Int.mul_nonneg hn0 (show 0 ≤ base by omega)
    have hstep0 : 0 ≤ n.val * base + d := Int.add_nonneg hprod0 hd.1
    have hstepLe := digit_fold_ge_start base (by omega) ds
      (fun x hx => (htail x hx).1) (n.val * base + d) hstep0
    change ds.foldl (fun value digit => value * base + digit)
      (n.val * base + d) ≤ u.max at hfit
    have hstepFit : n.val * base + d ≤ u.max := Int.le_trans hstepLe hfit
    have hbmax : base ≤ u.max := Int.le_trans hbhi (unsigned_max_ge_62 hu)
    have hbase := unsigned_wrap_value hu base (by omega) hbmax
    have hdigit := unsigned_wrap_value hu d hd.1 (by omega)
    have hmul : (n * JInt.wrap u base).val = n.val * base := by
      change wrapInt u (n.val * (JInt.wrap u base).val) = n.val * base
      rw [hbase]
      exact unsigned_wrap_value hu _ hprod0 (by omega)
    have hrem : JInt.rem u (IntParse.digitvalue (IntParse.cu s i) base) =
        JInt.wrap u d := by
      unfold JInt.rem
      rw [hread0]
    have hstep : n * JInt.wrap u base +
        JInt.rem u (IntParse.digitvalue (IntParse.cu s i) base) =
        JInt.wrap u (n.val * base + d) := by
      rw [hrem]
      apply Subtype.ext
      change wrapInt u ((n * JInt.wrap u base).val + (JInt.wrap u d).val) =
        wrapInt u (n.val * base + d)
      rw [hmul, hdigit]
    have hstepVal := unsigned_wrap_value hu (n.val * base + d) hstep0 hstepFit
    cases fuel with
    | zero => simp only [List.length_cons] at hfuel; omega
    | succ fuel =>
      simp only [IntParse.safeLoop, hi, ite_true, hread0,
        show ¬ d ≥ base by omega, ite_false, hstep]
      have hspanTail : k + 1 = (i + 1) + (ds.length : Int) := by
        simp only [List.length_cons, Int.natCast_add] at hspan
        omega
      have hfitTail : ds.foldl (fun value digit => value * base + digit)
          (JInt.wrap u (n.val * base + d)).val ≤ u.max := by
        rw [hstepVal]
        exact hfit
      have hresult := ih (i + 1) k fuel (JInt.wrap u (n.val * base + d))
        hspanTail (by simp only [List.length_cons] at hfuel; omega)
        htail hreadTail hfitTail
      simpa only [List.foldl_cons, hstepVal] using hresult

end JuliaLean.Proofs.Search.parse.SafePrefix
