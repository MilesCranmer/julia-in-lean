import JuliaLean.base.intfuncs
import JuliaLean.Proofs.Search.roundints.Grid
import JuliaLean.Reasonable

/-! New nextpow relationships and exact kernel counterexamples. This module
uses only supplied models; universal previous-power derivations in Powers.lean
separately reuse the supplied mathematical theorems. -/

namespace JuliaLean.Proofs.Search.roundints.Powers

open JuliaLean JuliaLean.Registry JuliaLean.base.intfuncs

local instance : DecidableEq (Jl Int)
  | .ok a, .ok b => match decEq a b with
    | .isTrue h => .isTrue (congrArg Except.ok h)
    | .isFalse h => .isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b => match decEq a b with
    | .isTrue h => .isTrue (congrArg Except.error h)
    | .isFalse h => .isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => .isFalse (fun e => nomatch e)
  | .error _, .ok _ => .isFalse (fun e => nomatch e)

/-- A positive successful power-of-two ceiling is fixed by another ceiling.
This is a relationship of public `nextpow` calls, with every logarithm callee
allowed because the base-two integer branch does not invoke it. -/
def NextIdempotent : Prop :=
  ∀ (t : IntTy) (log : JInt .i64 → JInt t → Jl Int) (x y : JInt t),
  0 < x.val → 0 < y.val →
  nextpowBits log (JuliaLean.base.int.lit .i64 2) x = .ok y.val →
  nextpowBits log (JuliaLean.base.int.lit .i64 2) y = .ok y.val

/-- A smallest-power ceiling should be monotone on its documented positive
input domain. Unlike `NextIdempotent`, this does not assume that the successful
result stayed positive. The existing lower-bound failure suggests checking
this separate, cross-call promise explicitly. -/
def NextMonotone : Prop :=
  ∀ (s t : IntTy) (logX : JInt .i64 → JInt s → Jl Int)
    (logY : JInt .i64 → JInt t → Jl Int) (x : JInt s) (y : JInt t) (a b : Int),
  0 < x.val → x.val ≤ y.val →
  nextpowBits logX (JuliaLean.base.int.lit .i64 2) x = .ok a →
  nextpowBits logY (JuliaLean.base.int.lit .i64 2) y = .ok b → a ≤ b

/-- Every successful result advertised as an integer power is an actual
mathematical power of the base. This extends the supplied exactness promise
to successful calls whose mathematical answer does not fit: such calls must
not silently return an unrelated wrapped value. No accuracy assumption on
the logarithm callee is needed to require that a returned power be a power.
Source: base/intfuncs.jl:626-631 and overflow checks at 663-668. -/
def NextResultIsPower : Prop :=
  ∀ (a t : IntTy) (log : JInt a → JInt t → Jl Int)
    (base : JInt a) (x : JInt t) (result : Int),
  1 < base.val → 0 < x.val → nextpowBits log base x = .ok result →
  ∃ k : Nat, result = base.val ^ k

theorem next_result_is_power_refuted : ¬ NextResultIsPower := by
  intro h
  obtain ⟨k, hk⟩ := h .i8 .i8 (fun _ _ => .ok 2)
    (JuliaLean.base.int.lit .i8 17) (JuliaLean.base.int.lit .i8 18) 33
    (by decide) (by decide) (by rfl)
  change (33 : Int) = 17 ^ k at hk
  cases k with
  | zero => simp at hk
  | succ k =>
    rw [Int.pow_succ] at hk
    have hmod := congrArg (fun z : Int => z % 17) hk
    simp at hmod

theorem next_monotone_refuted : ¬ NextMonotone := by
  intro h
  have hle := h .i8 .i8 (fun _ _ => .ok 0) (fun _ _ => .ok 0)
    (JuliaLean.base.int.lit .i8 64) (JuliaLean.base.int.lit .i8 65) 64 (-128)
    (by decide) (by decide) (by rfl) (by rfl)
  exact (by decide : ¬ ((64 : Int) ≤ -128)) hle

/-- A pointwise logarithm law, including one exponent of rounding tolerance.
It avoids requiring an unrelated global callback law when specifying a
single call. The exponent k is the mathematical ceiling exponent. -/
def CeilSeedAt {a t : IntTy} (log : JInt a → JInt t → Jl Int)
    (base : JInt a) (x : JInt t) : Prop :=
  ∃ n : Int, ∃ k : Nat, log base x = .ok n ∧ 0 ≤ n ∧
    (n = (k : Int) - 1 ∨ n = k ∨ n = (k : Int) + 1) ∧
    x.val ≤ base.val ^ k ∧ ∀ j : Nat, j < k → base.val ^ j < x.val

/-- A successful integer ceiling with a valid logarithm seed covers its
input, even when overflow occurs. This is the general-base promise omitted
by the supplied base-two-only lower-bound statement. -/
def NextSuccessfulLowerBound : Prop :=
  ∀ (a t : IntTy) (log : JInt a → JInt t → Jl Int)
    (base : JInt a) (x : JInt t) (result : Int),
  1 < base.val → 0 < x.val → CeilSeedAt log base x →
  nextpowBits log base x = .ok result → x.val ≤ result

theorem next_successful_lower_bound_refuted : ¬ NextSuccessfulLowerBound := by
  intro h
  have seed : CeilSeedAt (fun (_ : JInt .i8) (_ : JInt .i8) => .ok 3)
      (JuliaLean.base.int.lit .i8 7) (JuliaLean.base.int.lit .i8 100) := by
    refine ⟨3, 3, rfl, by decide, Or.inr (Or.inl rfl), by decide, ?_⟩
    intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide
  have bad := h .i8 .i8 (fun _ _ => .ok 3)
    (JuliaLean.base.int.lit .i8 7) (JuliaLean.base.int.lit .i8 100) 97
    (by decide) (by decide) seed (by rfl)
  exact (by decide : ¬ ((100 : Int) ≤ 97)) bad

set_option maxRecDepth 8192 in
/-- Base case for the pending ceiling-idempotence proof, including both
signed and unsigned machine integer families and every logarithm callee. -/
theorem next_one (t : IntTy) (log : JInt .i64 → JInt t → Jl Int) :
    nextpowBits log (JuliaLean.base.int.lit .i64 2)
      (JuliaLean.base.int.lit t 1) = .ok 1 := by
  have fast : nextpowBits log (JuliaLean.base.int.lit .i64 2)
      (JuliaLean.base.int.lit t 1) = .ok (nextpow2Bits (JuliaLean.base.int.lit t 1)).val := by
    cases t <;> rfl
  rw [fast]
  cases t <;> decide +kernel

open JuliaLean.Reasonable (ReasonableJInt)

def NextMonotoneReasonable : Prop :=
  ∀ (s t : IntTy) (logX : JInt .i64 → JInt s → Jl Int)
    (logY : JInt .i64 → JInt t → Jl Int) (x : JInt s) (y : JInt t) (a b : Int),
    ReasonableJInt x → ReasonableJInt y → 0 < x.val → x.val ≤ y.val →
    nextpowBits logX (JuliaLean.base.int.lit .i64 2) x = .ok a →
    nextpowBits logY (JuliaLean.base.int.lit .i64 2) y = .ok b → a ≤ b

theorem nextMonotoneReasonable_weaken : NextMonotone → NextMonotoneReasonable :=
  fun h s t lx ly x y a b _ _ => h s t lx ly x y a b

theorem nextMonotoneReasonable_refuted : ¬ NextMonotoneReasonable := by
  intro h
  have hle := h .i8 .i8 (fun _ _ => .ok 0) (fun _ _ => .ok 0)
    (JuliaLean.base.int.lit .i8 64) (JuliaLean.base.int.lit .i8 65) 64 (-128)
    (by decide) (by decide) (by decide) (by decide) rfl rfl
  exact (by decide : ¬ ((64 : Int) ≤ -128)) hle

def NextResultIsPowerReasonable : Prop :=
  ∀ (a t : IntTy) (log : JInt a → JInt t → Jl Int)
    (base : JInt a) (x : JInt t) (result : Int),
    ReasonableJInt base → ReasonableJInt x →
    1 < base.val → 0 < x.val → nextpowBits log base x = .ok result →
    ∃ k : Nat, result = base.val ^ k

theorem nextResultIsPowerReasonable_weaken : NextResultIsPower → NextResultIsPowerReasonable :=
  fun h a t log b x r _ _ => h a t log b x r

theorem nextResultIsPowerReasonable_refuted : ¬ NextResultIsPowerReasonable := by
  intro h
  obtain ⟨k, hk⟩ := h .i8 .i8 (fun _ _ => .ok 2)
    (JuliaLean.base.int.lit .i8 17) (JuliaLean.base.int.lit .i8 18) 33
    (by decide) (by decide) (by decide) (by decide) rfl
  change (33 : Int) = 17 ^ k at hk
  cases k with
  | zero => simp at hk
  | succ k =>
    rw [Int.pow_succ] at hk
    have hmod := congrArg (fun z : Int => z % 17) hk
    simp at hmod

def NextSuccessfulLowerBoundReasonable : Prop :=
  ∀ (a t : IntTy) (log : JInt a → JInt t → Jl Int)
    (base : JInt a) (x : JInt t) (result : Int),
    ReasonableJInt base → ReasonableJInt x →
    1 < base.val → 0 < x.val → CeilSeedAt log base x →
    nextpowBits log base x = .ok result → x.val ≤ result

theorem nextSuccessfulLowerBoundReasonable_weaken :
    NextSuccessfulLowerBound → NextSuccessfulLowerBoundReasonable :=
  fun h a t log b x r _ _ => h a t log b x r

theorem nextSuccessfulLowerBoundReasonable_refuted : ¬ NextSuccessfulLowerBoundReasonable := by
  intro h
  have seed : CeilSeedAt (fun (_ : JInt .i8) (_ : JInt .i8) => .ok 3)
      (JuliaLean.base.int.lit .i8 7) (JuliaLean.base.int.lit .i8 100) := by
    refine ⟨3, 3, rfl, by decide, Or.inr (Or.inl rfl), by decide, ?_⟩
    intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide
  have bad := h .i8 .i8 (fun _ _ => .ok 3)
    (JuliaLean.base.int.lit .i8 7) (JuliaLean.base.int.lit .i8 100) 97
    (by decide) (by decide) (by decide) (by decide) seed rfl
  exact (by decide : ¬ ((100 : Int) ≤ 97)) bad

namespace NextResults

def entries : List Entry := [
  { id := "roundints-powers-next-monotone", juliaFile := "base/intfuncs.jl",
    juliaFns := ["nextpow"], statement := "The power-of-two ceiling is monotone on positive inputs when both calls succeed.",
    source := "docstring base/intfuncs.jl:626-631", status := .refuted,
    prop := ``NextMonotone, thm := some ``next_monotone_refuted,
    rprop := some ``NextMonotoneReasonable, rweaken := some ``nextMonotoneReasonable_weaken,
    rstatus := .refuted, rthm := some ``nextMonotoneReasonable_refuted,
    issue := "#45880; #59681 (supplied registry references for the same base-two overflow mechanism)",
    notes := "nextpow(2, Int8(64)) = 64 but nextpow(2, Int8(65)) = -128; runtime check supplied." },
  { id := "roundints-powers-next-result-is-power", juliaFile := "base/intfuncs.jl",
    juliaFns := ["nextpow"], statement := "A successful integer nextpow result is a mathematical power of its base.",
    source := "docstring base/intfuncs.jl:626-631; overflow checks 663-668", status := .refuted,
    prop := ``NextResultIsPower, thm := some ``next_result_is_power_refuted,
    rprop := some ``NextResultIsPowerReasonable, rweaken := some ``nextResultIsPowerReasonable_weaken,
    rstatus := .refuted, rthm := some ``nextResultIsPowerReasonable_refuted,
    issue := "none found",
    notes := "nextpow(Int8(17), Int8(18)) returns 33, which is not a power of 17; runtime check supplied." },
  { id := "roundints-powers-next-lower-bound", juliaFile := "base/intfuncs.jl",
    juliaFns := ["nextpow"], statement := "A successful integer nextpow with a valid ceiling-log seed is no smaller than its input.",
    source := "docstring base/intfuncs.jl:626-631; final return at 668", status := .refuted,
    prop := ``NextSuccessfulLowerBound, thm := some ``next_successful_lower_bound_refuted,
    rprop := some ``NextSuccessfulLowerBoundReasonable,
    rweaken := some ``nextSuccessfulLowerBoundReasonable_weaken,
    rstatus := .refuted, rthm := some ``nextSuccessfulLowerBoundReasonable_refuted,
    issue := "none found",
    notes := "nextpow(Int8(7),Int8(100)) returns 97 after wrapped candidates 49,87,97; the ceiling-log seed 3 is exact." }
]

end NextResults

end JuliaLean.Proofs.Search.roundints.Powers
