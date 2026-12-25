import JuliaLean.Core
import JuliaLean.Registry.Types
import JuliaLean.Reasonable.Array
import JuliaLean.Proofs.base.combinatorics.Integer
import JuliaLean.Proofs.base.combinatorics.Permutation
import JuliaLean.Proofs.base.combinatorics.Matrix
import JuliaLean.Proofs.base.combinatorics.Nextprod

/-!
`base/combinatorics.jl` and the integer `binomial` methods in
`base/intfuncs.jl`/`base/gmp.jl`, master `bbfa0ce4150`. The pinned
`base/combinatorics.jl` contains no `multinomial`, permutation parity/sign, or
`circshift!`; those functions therefore have no entries in this area.
-/

namespace JuliaLean.Combinatorics

open JuliaLean.Registry

open JuliaLean.Reasonable in
/-- Reasonable-input tier of `InvpermEveryPermutation`: 1-based vector axis of length `≤ 2^31`. -/
def InvpermEveryPermutationReasonable : Prop := ∀ (first : Int) (p : List Int),
  ReasonableArray [(first, first + p.length - 1)] p.length →
  isperm p = true → ∃ ip, invpermWithFirstIndex first p = .ok ip

theorem invpermEveryPermutationReasonable_weaken :
    InvpermEveryPermutation → InvpermEveryPermutationReasonable :=
  fun h first p _ hp => h first p hp

theorem invpermEveryPermutationReasonable_proven : InvpermEveryPermutationReasonable := by
  intro first p harr hp
  have haxis : JuliaLean.Reasonable.ReasonableAxis first (first + (p.length : Int) - 1) :=
    harr.1.2.1 (first, first + (p.length : Int) - 1) (List.mem_singleton.mpr rfl)
  have hfirst : first = 1 := haxis.1
  obtain ⟨ip, hpda, -⟩ := (JuliaLean.ReinterpretArrays.permutedCorrect p p rfl).2 hp
  cases hinv : JuliaLean.ReinterpretArrays.invperm p with
  | error e =>
    unfold JuliaLean.ReinterpretArrays.pdaNew at hpda
    simp [hinv, bind, Except.bind] at hpda
  | ok inv =>
    refine ⟨inv, ?_⟩
    unfold invpermWithFirstIndex
    rw [if_pos hfirst]
    exact hinv

open JuliaLean.Reasonable in
/-- Reasonable-input tier of `SwapBoundsChecked`: bounded axis length and indices. -/
def SwapBoundsCheckedReasonable : Prop := ∀ (axisLength i j : Int),
  ReasonableInt axisLength → ReasonableInt i → ReasonableInt j →
  0 ≤ axisLength → (i < 1 ∨ axisLength < i ∨ j < 1 ∨ axisLength < j) →
  swapAxis axisLength i j = .error .boundsError

theorem swapBoundsCheckedReasonable_weaken :
    SwapBoundsChecked → SwapBoundsCheckedReasonable :=
  fun h axisLength i j _ _ _ => h axisLength i j

theorem swapBoundsCheckedReasonable_refuted : ¬ SwapBoundsCheckedReasonable := by
  intro h
  have bad := h 2 3 3 (by decide) (by decide) (by decide) (by omega) (by omega)
  simp [swapAxis] at bad

open JuliaLean.Reasonable in
/-- Reasonable-input tier of `PermuteColsCorrect`: 1-based bounded columns and reasonable entries. -/
def PermuteColsCorrectReasonable : Prop := ∀ (t : IntTy) (cols : List Int) (p : List (JInt t)),
  ReasonableArray [(1, cols.length)] cols.length →
  (∀ c ∈ cols, ReasonableInt c) →
  (∀ x ∈ p, ReasonableJInt x) →
  cols.length = p.length → typedIsperm p = true →
  permuteCols cols p = .ok (gatherCols cols p, p) ∧
  (∀ ip, JuliaLean.ReinterpretArrays.invperm (p.map (·.val)) = .ok ip →
    invPermuteCols cols p = .ok (ip.map (fun i => get1 cols i), p)) ∧
  permuteColsBangBang cols p = .ok (gatherCols cols p, List.replicate p.length (JInt.lit t 0))

theorem permuteColsCorrectReasonable_weaken :
    PermuteColsCorrect → PermuteColsCorrectReasonable :=
  fun h t cols p _ _ _ => h t cols p

theorem permuteColsCorrectReasonable_refuted : ¬ PermuteColsCorrectReasonable := by
  intro h
  have bad := (h .u8 [1, 2, 3] [JInt.lit .u8 3, JInt.lit .u8 1, JInt.lit .u8 2]
    (by decide) (by decide) (by decide) rfl rfl).1
  revert bad
  decide +kernel

open JuliaLean.Reasonable in
/-- Reasonable-input tier of `NextprodLeast`: bounded factor list length, factors, and target `x`. -/
def NextprodLeastReasonable : Prop := ∀ (a : List Nat) (x : Nat),
  ReasonableInt (a.length : Int) →
  (∀ factor ∈ a, ReasonableInt (factor : Int)) →
  ReasonableInt (x : Int) →
  0 < x → (∀ factor ∈ a, 2 ≤ factor) →
  ∃ y, nextprod a x = .ok y ∧ IsFactorProduct a y ∧ x ≤ y ∧
    ∀ z, IsFactorProduct a z → x ≤ z → y ≤ z

theorem nextprodLeastReasonable_weaken :
    NextprodLeast → NextprodLeastReasonable :=
  fun h a x _ _ _ => h a x

theorem nextprodLeastReasonable_refuted : ¬ NextprodLeastReasonable := by
  intro h
  obtain ⟨y, hy, _⟩ := h [] 1 (by decide) (by simp) (by decide) (by omega) (by simp)
  simp [nextprod] at hy

/-- Registry entries of this area. -/
def entries : List Entry := [
  { id := "combinatorics-isperm-definition", juliaFile := "base/combinatorics.jl"
    juliaFns := ["isperm", "_isperm"]
    statement := "For every BitInteger element type and vector, isperm is true exactly when every value 1:length(p) occurs once."
    source := "base/combinatorics.jl:62-101 (isperm docstring and implementations)", status := .proven
    prop := ``IspermTypedDefinition, thm := some ``ispermTypedDefinition_proven
    notes := "Covers empty and non-Int vectors; the normalized differential corpus matched release and nightly." },
  { id := "combinatorics-invperm-inverse", juliaFile := "base/combinatorics.jl"
    juliaFns := ["invperm", "isperm"]
    statement := "For one-based Int permutations, invperm accepts exactly valid permutations and computes the inverse index mapping."
    source := "base/combinatorics.jl:245-316 (invperm docstring and implementations)", status := .proven
    prop := ``InvpermInverse, thm := some ``invpermInverse_proven
    notes := "Reuses the source model and universal inverse-index proof in ReinterpretArrays.ProofIndex." },
  { id := "combinatorics-invperm-offset", juliaFile := "base/combinatorics.jl"
    juliaFns := ["invperm(::AbstractVector)", "isperm(::AbstractVector)"]
    statement := "invperm returns an inverse for every AbstractVector that isperm classifies as a permutation, independent of its axes."
    source := "base/combinatorics.jl:245-251 (invperm docstring; no one-based restriction)", status := .refuted
    prop := ``InvpermEveryPermutation, thm := some ``invpermEveryPermutation_refuted
    rprop := some ``InvpermEveryPermutationReasonable
    rweaken := some ``invpermEveryPermutationReasonable_weaken
    rstatus := .proven, rthm := some ``invpermEveryPermutationReasonable_proven
    issue := "none found (queries: invperm offset array, invperm require_one_based, isperm offset array invperm, invperm one based indexing)"
    notes := "An AbstractVector with axes 0:2 and values [2,3,1] passes isperm but invperm throws ArgumentError." },
  { id := "combinatorics-permute-semantics", juliaFile := "base/combinatorics.jl"
    juliaFns := ["permute!", "invpermute!"]
    statement := "permute! implements v .= v[p] and invpermute! implements v[p] = v, including documented unchecked duplicate indices and preflight errors on invalid bounds or shape."
    source := "base/combinatorics.jl:184-243 (docstrings and one-line implementations)", status := .proven
    prop := ``PermuteSemantics, thm := some ``permuteSemantics_proven
    notes := "Out-of-range and shape-error cases leave v unchanged because indexing/shape checks precede assignment; duplicate p values are not rejected, as the docstring explicitly says no permutation check is done." },
  { id := "combinatorics-permute-roundtrip", juliaFile := "base/combinatorics.jl"
    juliaFns := ["permute!", "invpermute!"]
    statement := "Applying a permutation and then its inverse restores every vector."
    source := "base/combinatorics.jl:184-243 (permute! and invpermute! docstrings)", status := .proven
    prop := ``PermuteRoundtrip, thm := some ``permuteRoundtrip_proven },
  { id := "combinatorics-swap-equal-bounds", juliaFile := "base/combinatorics.jl"
    juliaFns := ["swapcols!", "swaprows!"]
    statement := "swapcols! and swaprows! throw BoundsError whenever either scalar index is outside the relevant matrix axis."
    source := "invariant; explicit checks at base/combinatorics.jl:103-123", status := .refuted
    prop := ``SwapBoundsChecked, thm := some ``swapBoundsChecked_refuted
    rprop := some ``SwapBoundsCheckedReasonable
    rweaken := some ``swapBoundsCheckedReasonable_weaken
    rstatus := .refuted, rthm := some ``swapBoundsCheckedReasonable_refuted
    issue := "none found (queries: swapcols BoundsError, swaprows BoundsError)"
    notes := "Equal out-of-bounds indices return before either explicit bounds check." },
  { id := "combinatorics-permutecols-unsigned", juliaFile := "base/combinatorics.jl"
    juliaFns := ["permutecols!!", "permutecols!", "permuterows!", "invpermutecols!", "invpermuterows!", "_permute!", "_invpermute!"]
    statement := "The in-place matrix cycle algorithms produce the requested permutation for every valid AbstractVector{<:Integer}, restore p for the non-destructive variants, and zero p for permutecols!!."
    source := "invariant and declared signatures; base/combinatorics.jl:125-182", status := .refuted
    prop := ``PermuteColsCorrect, thm := some ``permuteColsCorrect_refuted
    rprop := some ``PermuteColsCorrectReasonable
    rweaken := some ``permuteColsCorrectReasonable_weaken
    rstatus := .refuted, rthm := some ``permuteColsCorrectReasonable_refuted
    issue := "none found (queries: permutecols unsigned, _permute! UInt)"
    notes := "With UInt[3,1,2], the sign-marker variants leave the matrix unchanged and replace p by wrapped negative values; permutecols!! works." },
  { id := "combinatorics-factorial-wide-error", juliaFile := "base/combinatorics.jl"
    juliaFns := ["factorial_lookup", "factorial(::BitInteger)", "factorial(::BigInt)"]
    statement := "Factorial returns exact results within its fixed-width or GMP argument range, DomainError for negative n, and an intentional OverflowError when an argument exceeds an implementation limit."
    source := "base/intfuncs.jl:1305-1324 (factorial docstring); base/combinatorics.jl:21-40; base/gmp.jl:717", status := .refuted
    prop := ``FactorialContract, thm := some ``factorialContract_refuted
    rprop := some ``FactorialContractReasonable, rweaken := some ``FactorialContractReasonable_weaken
    rstatus := .proven, rthm := some ``FactorialContractReasonable_proven
    issue := "none found (queries: factorial UInt64 InexactError, factorial UInt128 InexactError, factorial Int128 InexactError)"
    notes := "Fixed values outside machine Int range and BigInt values above typemax(Culong) throw narrowing InexactError before an intentional classification." },
  { id := "combinatorics-factorial-bigint", juliaFile := "base/gmp.jl"
    juliaFns := ["factorial(::BigInt)"]
    statement := "BigInt factorial returns the exact mathematical factorial throughout GMP's Culong argument range and DomainError for every negative input."
    source := "base/intfuncs.jl:1305-1324 (factorial docstring); base/gmp.jl:717", status := .proven
    prop := ``FactorialBigWithinCulong, thm := some ``factorialBigWithinCulong_proven },
  { id := "combinatorics-binomial-bigint", juliaFile := "base/gmp.jl"
    juliaFns := ["binomial(::BigInt, ::Integer)"]
    statement := "BigInt binomial is exact when k fits Culong, returns zero for k<0 or nonnegative n<k, and uses an explicit resource OverflowError beyond the GMP exponent range."
    source := "base/intfuncs.jl:1339-1354 (definition); base/gmp.jl:719-728", status := .proven
    prop := ``BinomialBigExact, thm := some ``binomialBigExact_proven },
  { id := "combinatorics-nextprod-empty", juliaFile := "base/combinatorics.jl"
    juliaFns := ["nextprod"]
    statement := "For positive x and factors at least two, nextprod returns the least factor product at least x, including the empty tuple's product one."
    source := "base/combinatorics.jl:318-373 (nextprod docstring and implementation)", status := .refuted
    prop := ``NextprodLeast, thm := some ``nextprodLeast_refuted
    rprop := some ``NextprodLeastReasonable
    rweaken := some ``nextprodLeastReasonable_weaken
    rstatus := .refuted, rthm := some ``nextprodLeastReasonable_refuted
    issue := "none found (queries: nextprod BoundsError, nextprod empty tuple, nextprod factors empty)"
    notes := "nextprod((),1) throws BoundsError at mx[1]; ordinary positive nonempty cases matched a brute-force oracle. The UInt/typemax hang reduces to catalogued nextpow issue #45880." }
]

end JuliaLean.Combinatorics
