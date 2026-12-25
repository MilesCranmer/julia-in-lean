import JuliaLean.base.gmp
import JuliaLean.Reasonable.Array

namespace JuliaLean.Proofs.base.gmp.ExtendedContracts

open JuliaLean JuliaLean.Registry JuliaLean.Reasonable JuliaLean.base.gmp

private def ParseAt (s : String) (base i : Clong) (negative : Bool) : Prop :=
  let run := tryparseInternal (fun _ : String => JInt.wrap .i64 1)
    (fun s => JInt.wrap .i64 s.length) (fun s => .ok s) (fun s _ _ => .ok s)
    (fun x : Clong => .ok x) (fun _ _ _ _ _ => .ok (negative, base, i))
    s (JInt.wrap .i64 1) (JInt.wrap .i64 s.length) base
  2 ≤ base.val → base.val ≤ 62 → i.val ≠ 0 → s.toList.contains (Char.ofNat 0) = true →
    run false = .ok none ∧ run true = .error (.argumentError "invalid BigInt")

def ParseNul : Prop := ∀ s base i negative, ParseAt s base i negative

def ParseNulReasonable : Prop := ∀ (s : String) base i negative,
  ReasonableAxis 1 s.toUTF8.size → ReasonableJInt base → ReasonableJInt i → ParseAt s base i negative

theorem parseNul_proven : ParseNul := by
  intro s base i negative lo hi next nul
  have err : (JInt.wrap .i64 (-1)).val ≠ 0 := by decide
  have mem := List.contains_iff_mem.mp nul
  simp [tryparseInternal, lo, hi, next, mem, err, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw]

theorem parseNul_weaken : ParseNul → ParseNulReasonable := fun p s base i negative _ _ _ => p s base i negative
theorem parseNul_reasonable : ParseNulReasonable := parseNul_weaken parseNul_proven

private def PowerAt (x y : Int) : Prop :=
  let run := JuliaLean.BigNums.bigintPow x y
  (x = 1 → run = .ok 1) ∧
  (x = -1 → y % 2 = 0 → run = .ok 1) ∧
  (x = -1 → y % 2 = 1 → run = .ok (-1)) ∧
  (x ≠ 1 → x ≠ -1 → y < 0 → run = .error (.domainError "`y` cannot be negative.")) ∧
  (0 ≤ y → y ≤ 2 ^ 64 - 1 → x ≠ 1 → x ≠ -1 → run = .ok (x ^ y.toNat)) ∧
  (2 ^ 64 - 1 < y → x ≠ 1 → x ≠ -1 → x ≠ 0 →
    run = .error (.overflowError "exponent is too large")) ∧
  (2 ^ 64 - 1 < y → x = 0 → run = .ok 0)

def Power : Prop := ∀ x y, PowerAt x y

def PowerReasonable : Prop := ∀ x y, ReasonableInt x → ReasonableInt y → PowerAt x y

theorem power_proven : Power := by
  intro x y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hx; simp [JuliaLean.BigNums.bigintPow, hx]
  · intro hx even; simp [JuliaLean.BigNums.bigintPow, hx, even]
  · intro hx odd; simp [JuliaLean.BigNums.bigintPow, hx, odd]
  · intro one negOne neg; simp [JuliaLean.BigNums.bigintPow, one, negOne, neg]
  · intro nonneg bound one negOne
    change y ≤ 18446744073709551615 at bound
    simp [JuliaLean.BigNums.bigintPow, one, negOne, Int.not_lt.mpr nonneg, Int.not_lt.mpr bound]
  · intro large one negOne zero
    change 18446744073709551615 < y at large
    simp [JuliaLean.BigNums.bigintPow, large, one, negOne, zero, show ¬ y < 0 by omega]
  · intro large zero
    change 18446744073709551615 < y at large
    simp [JuliaLean.BigNums.bigintPow, large, zero, show ¬ y < 0 by omega]

theorem power_weaken : Power → PowerReasonable := fun p x y _ _ => p x y
theorem power_reasonable : PowerReasonable := power_weaken power_proven

private def StringAt (negativeBase : Clong → BigInt → Clong → Bool → Jl String)
    (digits : BigInt → Clong → Jl Clong) (n : BigInt) (base pad : Clong) : Prop :=
  (0 ≤ base.val → (base.val < 2 ∨ 62 < base.val) →
    string negativeBase digits n base pad = .error (.argumentError "invalid base")) ∧
  (2 ≤ base.val → base.val ≤ 62 → iszero n = true → pad.val < 1 →
    string negativeBase digits n base pad = .ok "") ∧
  (2 ≤ base.val → base.val ≤ 62 → isnegative n = true → iszero n = false →
    ∀ size, digits n base = .ok size → ∃ suffix,
      string negativeBase digits n base pad = .ok ("-" ++ suffix))

def StringPadding : Prop := ∀ negativeBase digits n base pad, StringAt negativeBase digits n base pad

def StringPaddingReasonable : Prop := ∀ negativeBase digits (n : BigInt) base pad,
  ReasonableInt n.val → ReasonableJInt base → ReasonableJInt pad → StringAt negativeBase digits n base pad

theorem stringPadding_proven : StringPadding := by
  intro negativeBase digits n base pad
  refine ⟨?_, ?_, ?_⟩
  · intro nonneg bad
    have invalid : ¬ (2 ≤ base.val ∧ base.val ≤ 62) := by omega
    simp [string, Int.not_lt.mpr nonneg, invalid, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · intro lo hi zero small
    simp [string, Int.not_lt.mpr (show 0 ≤ base.val by omega), lo, hi, zero, small, pure, Except.pure,
      bind, Except.bind]
  · intro lo hi negative nonzero size sizeOk
    refine ⟨String.ofList (List.replicate (max size.val pad.val - size.val).toNat '0') ++
      String.ofList ((MPZ.getStr (JInt.wrap .i32 base.val) n).toList.drop 1), ?_⟩
    simp [string, Int.not_lt.mpr (show 0 ≤ base.val by omega), lo, hi, negative, nonzero, sizeOk,
      pure, Except.pure, bind, Except.bind, String.append_assoc]

theorem stringPadding_weaken : StringPadding → StringPaddingReasonable :=
  fun p negativeBase digits n base pad _ _ _ => p negativeBase digits n base pad

theorem stringPadding_reasonable : StringPaddingReasonable := stringPadding_weaken stringPadding_proven

private theorem mapM_length {E A B : Type} (f : A → Except E B) {xs : List A} {ys : List B}
    (run : xs.mapM f = .ok ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at run
    subst ys
    rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at run
    cases hx : f x <;> cases ht : xs.mapM f <;>
      simp [hx, ht, Bind.bind, Pure.pure, Except.bind, Except.pure] at run
    subst ys
    simp only [List.length_cons]
    rw [ih ht]

private def DigitsAt {T : Type} (ops : DigitOps T) (format : BigInt → Clong → Jl String)
    (fallback : DigitVector T → BigInt → Clong → Except ExportError (DigitVector T))
    (a : DigitVector T) (n : BigInt) (base : Clong) : Prop :=
  (base.val < 2 → digitsBang ops format fallback a n base = fallback a n base) ∧
  (2 ≤ base.val → base.val ≤ 62 → ∀ output, digitsBang ops format fallback a n base = .ok output →
    output.data.length = a.data.length ∧ output.firstIndex = a.firstIndex ∧
      output.stride = a.stride ∧ output.strided = a.strided)

def Digits : Prop := ∀ {T : Type} (ops : DigitOps T) format fallback a n base,
  DigitsAt ops format fallback a n base

def DigitsReasonable : Prop := ∀ {T : Type} (ops : DigitOps T) format fallback (a : DigitVector T) (n : BigInt) base,
  ReasonableAxis a.firstIndex.val a.data.length → ReasonableInt n.val → ReasonableJInt base →
  DigitsAt ops format fallback a n base

theorem digits_proven : Digits := by
  intro T ops format fallback a n base
  constructor
  · intro small
    simp [digitsBang, Int.not_le.mpr small]
  · intro lo hi output run
    simp only [digitsBang, ge_iff_le, lo, hi, if_true, bind, Except.bind] at run
    cases rendered : (format n base).mapError ExportError.julia with
    | error e => simp [rendered] at run
    | ok s =>
      rw [rendered] at run
      let count := min a.data.length (s.toList.reverse.length - if isnegative n then 1 else 0)
      let portion := s.toList.reverse.take count
      let convert := fun c => (ops.fromByte (decodeOutputDigit base.val c)).mapError ExportError.julia
      simp only [Pure.pure, Except.pure] at run
      cases converted : portion.mapM convert with
      | error e =>
        simp only [portion, count, convert] at converted
        simp only [converted] at run
        cases run
      | ok vs =>
        have hcount : count ≤ a.data.length := Nat.min_le_left ..
        have hchars : count ≤ s.toList.reverse.length := by
          exact Nat.le_trans (Nat.min_le_right ..) (Nat.sub_le ..)
        have hlen : (vs ++ List.replicate (a.data.length-count) ops.zero).length = a.data.length := by
          have h := mapM_length convert converted
          simp only [portion, List.length_take, Nat.min_eq_left hchars] at h
          simp only [List.length_append, List.length_replicate]
          omega
        have original := converted
        simp only [portion, count, convert] at original
        simp only [original] at run
        by_cases neg : isnegative n = true
        · simp only [neg, ite_true] at run
          cases mapped : (vs ++ List.replicate (a.data.length-count) ops.zero).mapM
              (fun x => (ops.neg x).mapError ExportError.julia) with
          | error e =>
            simp only [count, neg, ite_true] at mapped
            simp only [mapped] at run
            cases run
          | ok result =>
            have originalMap := mapped
            simp only [count, neg, ite_true] at originalMap
            simp only [originalMap] at run
            cases run
            exact ⟨by simpa only [count, neg, ite_true] using (mapM_length _ mapped).trans hlen,
              rfl, rfl, rfl⟩
        · simp only [neg, ite_false] at run
          cases run
          exact ⟨by simpa only [count, neg, ite_false] using hlen, rfl, rfl, rfl⟩

theorem digits_weaken : Digits → DigitsReasonable :=
  fun p {_} ops format fallback a n base _ _ _ => p ops format fallback a n base

theorem digits_reasonable : DigitsReasonable := digits_weaken digits_proven

private def entry (id fn source summary : String) (p t rp w rt : Lean.Name) : Entry :=
  { id := id, juliaFile := "base/gmp.jl", juliaFns := [fn], source := "base/gmp.jl:" ++ source,
    statement := summary, status := .proven, prop := p, thm := some t, rprop := some rp,
    rweaken := some w, rstatus := .proven, rthm := some rt }

def entries : List Entry := [
  entry "gmp-tryparse-embedded-nul" "tryparse_internal(::Type{BigInt}, ...)" "307-331"
    "A valid preamble cannot make an input with embedded NUL parse as a BigInt; the raise flag selects error or nothing."
    ``ParseNul ``parseNul_proven ``ParseNulReasonable ``parseNul_weaken ``parseNul_reasonable,
  entry "gmp-bigint-power-edge-cases" "bigint_pow" "641-661"
    "BigInt exponentiation respects parity at minus one, handles terminal bases, and distinguishes negative, admissible and excessive exponents."
    ``Power ``power_proven ``PowerReasonable ``power_weaken ``power_reasonable,
  entry "gmp-string-sign-and-base" "string(::BigInt; base, pad)" "765-782"
    "BigInt formatting rejects invalid nonnegative bases, omits zero when pad is below one, and places a negative sign before padding."
    ``StringPadding ``stringPadding_proven ``StringPaddingReasonable ``stringPadding_weaken ``stringPadding_reasonable,
  entry "gmp-digits-text-route-extent" "digits!(::AbstractVector, ::BigInt; base)" "784-810"
    "The textual digits route preserves destination length and indexing metadata, and bases below two reach the generic fallback."
    ``Digits ``digits_proven ``DigitsReasonable ``digits_weaken ``digits_reasonable
]

end JuliaLean.Proofs.base.gmp.ExtendedContracts
