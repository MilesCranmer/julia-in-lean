import JuliaLean.Core
import JuliaLean.Reasonable
import JuliaLean.Reasonable.Array

/-!
# Refuted contracts: Numerics, Arrays, Collections, and Stdlib

Source-faithful Lean 4 models and formal refutations (full and reasonable-input tiers)
for ordinary 1-based Julia Base / stdlib bugs against pinned Julia master
`f755f49a9e41380d7da126b3c1db9fe7f83dd027`.
-/

namespace JuliaLean.Proofs.Bugs.SetsStatisticsLinalg

open JuliaLean JuliaLean.Reasonable

/-!
## 1. `BitSet`: `union(::BitSet, sets...)` hardcodes `BitSet` instead of promoting via `emptymutable`

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `base/abstractset.jl:57`: `union(s, sets...) = union!(emptymutable(s, promote_eltype(s, sets...)), s, sets...)`
- `base/bitset.jl:46`: `emptymutable(s::BitSet, ::Type{Int}=Int) = BitSet()`
- `base/set.jl:71`: `emptymutable(s::AbstractSet{T}, ::Type{U}=T) where {T,U} = Set{U}()`
- `base/bitset.jl:295`: `union(s::BitSet, sets...) = union!(copy(s), sets...)`
- `base/bitset.jl:36-41`: `union!(s::BitSet, itr)` loops `push!(s, x)`
- `base/bitset.jl:255`: `@inline push!(s::BitSet, n::Integer) = _setint!(s, Int(n), true)`

Because `base/bitset.jl:295` does not restrict `sets...` to `BitSet` (unlike `intersect(s1::BitSet, s2::BitSet)`
at `base/bitset.jl:298-299`) and bypasses `base/abstractset.jl:57`'s `emptymutable(s, promote_eltype(s, sets...))`,
`union(BitSet([1, 2]), [1.5, 2.0])` and `union(BitSet([1, 2]), Any[1, "a"])` throw `MethodError` on `push!(::BitSet, ...)`,
`union(BitSet([1, 2]), [UInt(1) << 63])` throws `InexactError`, and `union(BitSet([1, 2]), UInt[2, 3])` returns
`BitSet` (eltype `Int`) instead of `Set{UInt}`—contradicting `union(Set([1.5, 2.0]), BitSet([1, 2]))`,
`intersect(BitSet([1, 2]), [1.5, 2.0])`, and `symdiff(BitSet([1, 2]), [1.5, 2.0])`.
-/
namespace BitSetUnionNonIntPromotion

/-- Abstract element types appearing in heterogeneous `BitSet` set operations. -/
inductive ElemTy where
  | int64
  | uint64
  | float64
  | any
  deriving DecidableEq, Repr

/-- Exact values spanning `Int64`, `UInt64`, dyadic half-integer `Float64` (`num2 / 2`),
and `String` (`Any`). -/
inductive ElemVal where
  | int (n : Int)
  | uint (u : Nat)
  | halfFloat (num2 : Int)
  | str (s : String)
  deriving DecidableEq, Repr

/-- Reasonable numeric payload predicate for `ElemVal`. -/
def reasonableElemVal : ElemVal → Prop
  | .int n => ReasonableInt n
  | .uint u => ReasonableInt (Int.ofNat u)
  | .halfFloat num2 => ReasonableInt num2
  | .str _ => True

instance (v : ElemVal) : Decidable (reasonableElemVal v) := by
  cases v with
  | int n => exact inferInstanceAs (Decidable (ReasonableInt n))
  | uint u => exact inferInstanceAs (Decidable (ReasonableInt (Int.ofNat u)))
  | halfFloat num2 => exact inferInstanceAs (Decidable (ReasonableInt num2))
  | str _ => exact inferInstanceAs (Decidable True)

/-- Whether a value `v` is an instance of element type `ty` (within 64-bit integer bounds). -/
def hasElemTy (ty : ElemTy) (v : ElemVal) : Prop :=
  match ty, v with
  | .int64, .int n => -(2 ^ 63 : Int) ≤ n ∧ n < (2 ^ 63 : Int)
  | .uint64, .uint u => u < 2 ^ 64
  | .float64, .halfFloat _ => True
  | .any, .int n => -(2 ^ 63 : Int) ≤ n ∧ n < (2 ^ 63 : Int)
  | .any, .uint u => u < 2 ^ 64
  | .any, .halfFloat _ => True
  | .any, .str _ => True
  | _, _ => False

instance (ty : ElemTy) (v : ElemVal) : Decidable (hasElemTy ty v) := by
  cases ty <;> cases v <;> simp only [hasElemTy] <;> infer_instance

/-- Julia's `promote_type(Int64, T)` for `T ∈ {Int64, UInt64, Float64, Any}`. -/
def promoteWithInt64 : ElemTy → ElemTy
  | .int64 => .int64
  | .uint64 => .uint64
  | .float64 => .float64
  | .any => .any

/-- Julia's `isequal` equivalence on `ElemVal` (e.g. `2 == 2.0 == UInt(2)`). -/
def elemEqual : ElemVal → ElemVal → Bool
  | .int a, .int b => a == b
  | .int a, .uint b => 0 ≤ a && a.toNat == b
  | .uint a, .int b => 0 ≤ b && a == b.toNat
  | .uint a, .uint b => a == b
  | .int a, .halfFloat b2 => 2 * a == b2
  | .halfFloat a2, .int b => a2 == 2 * b
  | .uint a, .halfFloat b2 => (2 * Int.ofNat a) == b2
  | .halfFloat a2, .uint b => a2 == (2 * Int.ofNat b)
  | .halfFloat a2, .halfFloat b2 => a2 == b2
  | .str a, .str b => a == b
  | _, _ => false

/-- Exact `convert(T, v)` for inserting into a `Set{T}`. -/
def convertToTy (ty : ElemTy) (v : ElemVal) : Except String ElemVal :=
  match ty, v with
  | .int64, .int n =>
      if -(2 ^ 63 : Int) ≤ n ∧ n < (2 ^ 63 : Int) then .ok (.int n)
      else .error "InexactError: Int64"
  | .int64, .uint u =>
      if u < 2 ^ 63 then .ok (.int (Int.ofNat u))
      else .error "InexactError: Int64"
  | .int64, .halfFloat num2 =>
      if num2 % 2 == 0 then .ok (.int (num2 / 2))
      else .error "InexactError: Int64"
  | .int64, .str _ => .error "MethodError: convert(Int64, ::String)"
  | .uint64, .int n =>
      if 0 ≤ n ∧ n < (2 ^ 64 : Int) then .ok (.uint n.toNat)
      else .error "InexactError: UInt64"
  | .uint64, .uint u =>
      if u < 2 ^ 64 then .ok (.uint u)
      else .error "InexactError: UInt64"
  | .uint64, .halfFloat num2 =>
      if 0 ≤ num2 ∧ num2 % 2 == 0 then .ok (.uint (num2 / 2).toNat)
      else .error "InexactError: UInt64"
  | .uint64, .str _ => .error "MethodError: convert(UInt64, ::String)"
  | .float64, .int n => .ok (.halfFloat (2 * n))
  | .float64, .uint u => .ok (.halfFloat (2 * Int.ofNat u))
  | .float64, .halfFloat num2 => .ok (.halfFloat num2)
  | .float64, .str _ => .error "MethodError: convert(Float64, ::String)"
  | .any, v => .ok v

/-- Outcome of `union(BitSet(s), itr)`. -/
inductive UnionOutcome where
  | ok (resultTy : ElemTy) (elems : List ElemVal)
  | methodError (msg : String)
  | inexactError (msg : String)
  deriving DecidableEq, Repr

/-- Insert into a set-as-list deduplicating by `elemEqual`. -/
def insertUnique (xs : List ElemVal) (v : ElemVal) : List ElemVal :=
  if xs.any (elemEqual v) then xs else xs ++ [v]

-- Source: base/bitset.jl:255 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- @inline push!(s::BitSet, n::Integer) = _setint!(s, Int(n), true)
/-- Source-faithful model of `push!(s::BitSet, x)`: only accepts `Integer` (`Int` or `UInt`),
throwing `MethodError` on `Float64`/`String` and `InexactError` on `UInt64 ≥ 2^63`. -/
def pushBitSet (acc : List ElemVal) : ElemVal → Except UnionOutcome (List ElemVal)
  | .int n =>
      if -(2 ^ 63 : Int) ≤ n ∧ n < (2 ^ 63 : Int) then .ok (insertUnique acc (.int n))
      else .error (.inexactError "InexactError: Int64")
  | .uint u =>
      if u < 2 ^ 63 then .ok (insertUnique acc (.int (Int.ofNat u)))
      else .error (.inexactError "InexactError: Int64")
  | .halfFloat _ => .error (.methodError "MethodError: no method matching push!(::BitSet, ::Float64)")
  | .str _ => .error (.methodError "MethodError: no method matching push!(::BitSet, ::String)")

-- Source: base/bitset.jl:36-41, 295 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- function union!(s::BitSet, itr)
--     for x in itr
--         push!(s, x)
--     end
--     return s
-- end
-- union(s::BitSet, sets...) = union!(copy(s), sets...)
/-- Source-faithful model of `union(BitSet(s), itr)`: copies `BitSet(s)` (always `eltype == Int64`)
and pushes every element of `itr` directly into the `BitSet`, never calling `emptymutable` or
`promote_eltype`. -/
def unionBitSetActual (s : List Int) (_itrTy : ElemTy) (itr : List ElemVal) : UnionOutcome :=
  let init := s.foldl (fun acc n => insertUnique acc (.int n)) []
  match itr.foldlM pushBitSet init with
  | .error err => err
  | .ok elems => .ok .int64 elems

-- Source: base/abstractset.jl:57 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- union(s, sets...) = union!(emptymutable(s, promote_eltype(s, sets...)), s, sets...)
-- Source: base/bitset.jl:46 & base/set.jl:71 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- emptymutable(s::BitSet, ::Type{Int}=Int) = BitSet()
-- emptymutable(s::AbstractSet{T}, ::Type{U}=T) where {T,U} = Set{U}()
/-- Generic `AbstractSet` specification (`base/abstractset.jl:57`, also followed by `intersect`
and `symdiff` on `BitSet`): compute `T = promote_eltype(s, itr)`, allocate
`emptymutable(s, T)` (`BitSet()` when `T == Int64`, `Set{T}()` otherwise), and insert
all elements of `s` and `itr` converted to `T`. -/
def unionAbstractSetSpec (s : List Int) (itrTy : ElemTy) (itr : List ElemVal) : UnionOutcome :=
  let T := promoteWithInt64 itrTy
  let allVals := s.map ElemVal.int ++ itr
  let step : List ElemVal → ElemVal → Except UnionOutcome (List ElemVal) := fun acc v =>
    match convertToTy T v with
    | .error msg => Except.error (.inexactError msg)
    | .ok v' => Except.ok (insertUnique acc v')
  match allVals.foldlM step [] with
  | Except.error err => err
  | Except.ok elems => .ok T elems

/-- Public-API contract: for every `BitSet(s)` and typed iterable `(itrTy, itr)`, whenever
the generic `AbstractSet` `union` contract (`base/abstractset.jl:57`, matching `symdiff`
and `intersect` on `BitSet` and `union(Set(s), itr)`) produces a valid set, `union(BitSet(s), itr)`
succeeds with the same promoted element type and identical membership. -/
def BitSetUnionMatchesAbstractSet : Prop :=
  ∀ (s : List Int) (itrTy : ElemTy) (itr : List ElemVal),
    (∀ n ∈ s, -(2 ^ 63 : Int) ≤ n ∧ n < (2 ^ 63 : Int)) →
    (∀ v ∈ itr, hasElemTy itrTy v) →
    ∀ (resTy : ElemTy) (resElems : List ElemVal),
      unionAbstractSetSpec s itrTy itr = .ok resTy resElems →
      unionBitSetActual s itrTy itr = .ok resTy resElems

/-- Reasonable-input tier of `BitSetUnionMatchesAbstractSet`. -/
def BitSetUnionMatchesAbstractSetReasonable : Prop :=
  ∀ (s : List Int) (itrTy : ElemTy) (itr : List ElemVal),
    ReasonableShape [Int.ofNat s.length] →
    ReasonableShape [Int.ofNat itr.length] →
    (∀ n ∈ s, ReasonableInt n) →
    (∀ v ∈ itr, reasonableElemVal v) →
    (∀ n ∈ s, -(2 ^ 63 : Int) ≤ n ∧ n < (2 ^ 63 : Int)) →
    (∀ v ∈ itr, hasElemTy itrTy v) →
    ∀ (resTy : ElemTy) (resElems : List ElemVal),
      unionAbstractSetSpec s itrTy itr = .ok resTy resElems →
      unionBitSetActual s itrTy itr = .ok resTy resElems

theorem bitSetUnionMatchesAbstractSet_weaken :
    BitSetUnionMatchesAbstractSet → BitSetUnionMatchesAbstractSetReasonable :=
  fun h s ty itr _ _ _ _ hs hitr rty rel hspec => h s ty itr hs hitr rty rel hspec

/-- Witness 1: `union(BitSet([1, 2]), [1.5, 2.0])` throws `MethodError` on `push!(::BitSet, ::Float64)`,
while `unionAbstractSetSpec` returns `Set{Float64}([1.0, 2.0, 1.5])`. -/
def witnessS : List Int := [1, 2]
def witnessFloatItr : List ElemVal := [.halfFloat 3, .halfFloat 4]
def witnessAnyItr : List ElemVal := [.int 1, .str "a"]
def witnessUIntItr : List ElemVal := [.uint 2, .uint 3]

theorem bitset_union_float_methoderror :
    unionBitSetActual witnessS .float64 witnessFloatItr =
      .methodError "MethodError: no method matching push!(::BitSet, ::Float64)" ∧
    unionAbstractSetSpec witnessS .float64 witnessFloatItr =
      .ok .float64 [.halfFloat 2, .halfFloat 4, .halfFloat 3] := by
  decide

theorem bitset_union_any_methoderror :
    unionBitSetActual witnessS .any witnessAnyItr =
      .methodError "MethodError: no method matching push!(::BitSet, ::String)" ∧
    unionAbstractSetSpec witnessS .any witnessAnyItr =
      .ok .any [.int 1, .int 2, .str "a"] := by
  decide

theorem bitset_union_uint_wrong_eltype :
    unionBitSetActual witnessS .uint64 witnessUIntItr =
      .ok .int64 [.int 1, .int 2, .int 3] ∧
    unionAbstractSetSpec witnessS .uint64 witnessUIntItr =
      .ok .uint64 [.uint 1, .uint 2, .uint 3] := by
  decide

theorem bitSetUnionMatchesAbstractSet_reasonable_refuted :
    ¬ BitSetUnionMatchesAbstractSetReasonable := by
  intro h
  have hS : ∀ n ∈ witnessS, ReasonableInt n := by
    intro n hn
    simp only [witnessS, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> decide
  have hSBound : ∀ n ∈ witnessS, -(2 ^ 63 : Int) ≤ n ∧ n < (2 ^ 63 : Int) := by
    intro n hn
    simp only [witnessS, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> decide
  have hItrReas : ∀ v ∈ witnessFloatItr, reasonableElemVal v := by
    intro v hv
    simp only [witnessFloatItr, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> decide
  have hItrTy : ∀ v ∈ witnessFloatItr, hasElemTy .float64 v := by
    intro v hv
    simp only [witnessFloatItr, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> decide
  have ⟨hActual, hSpec⟩ := bitset_union_float_methoderror
  have hEq := h witnessS .float64 witnessFloatItr
    (by decide) (by decide) hS hItrReas hSBound hItrTy
    .float64 [.halfFloat 2, .halfFloat 4, .halfFloat 3] hSpec
  rw [hActual] at hEq
  cases hEq

theorem bitSetUnionMatchesAbstractSet_refuted :
    ¬ BitSetUnionMatchesAbstractSet :=
  fun h => bitSetUnionMatchesAbstractSet_reasonable_refuted
    (bitSetUnionMatchesAbstractSet_weaken h)

end BitSetUnionNonIntPromotion

/-!
## 2. `BitSet`: `delete!` and `setdiff`/`setdiff!` throw `MethodError` on non-`Integer` elements

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `base/bitset.jl:280-281`:
  ```julia
  @inline delete!(s::BitSet, n::Int) = _setint!(s, n, false)
  @inline delete!(s::BitSet, n::Integer) = _is_convertible_Int(n) ? delete!(s, Int(n)) : s
  ```
- `base/bitset.jl:330-331`:
  ```julia
  @inline in(n::Int, s::BitSet) = _bits_getindex(s.bits, n, s.offset)
  @inline in(n::Integer, s::BitSet) = _is_convertible_Int(n) ? in(Int(n), s) : false
  ```
  (with generic `in(x, itr)` fallback accepting any value, so `2.0 ∈ BitSet([1, 2]) === true`,
  `1.5 ∈ BitSet([1, 2]) === false`, and `"a" ∈ BitSet([1, 2]) === false`).
- `base/abstractset.jl:222, 250-255`:
  ```julia
  setdiff(s::AbstractSet, itrs...) = setdiff!(copymutable(s), itrs...)
  function setdiff!(s::AbstractSet, itr)
      for x in itr
          delete!(s, x)
      end
      return s
  end
  ```

Because `delete!(::BitSet, x)` has no fallback for non-`Integer` `x`, calling
`delete!(BitSet([1, 2]), 2.0)`, `delete!(BitSet([1, 2]), "a")`,
`setdiff(BitSet([1, 2]), [1.5, 2.0])`, or `setdiff(BitSet([1, 2]), Any[1, "a"])`
throws `MethodError: no method matching delete!(::BitSet, ...)`, even though `in`
handles all of those values and `intersect!(BitSet([1, 2]), [1.5, 2.0]) == BitSet([2])`,
`intersect!(BitSet([1, 2]), Any[1, "a"]) == BitSet([1])`, and
`setdiff(Set([1, 2]), [1.5, 2.0]) == Set([1])` all succeed.
-/
namespace BitSetDeleteSetdiffNonInt

open BitSetUnionNonIntPromotion

/-- Outcome of `setdiff(BitSet(s), itr)`. -/
inductive SetdiffOutcome where
  | ok (elems : List Int)
  | methodError (msg : String)
  deriving DecidableEq, Repr

/-- Exact `in(v, BitSet(s))` semantics matching `base/bitset.jl:330-331` + generic `in`. -/
def inBitSet (v : ElemVal) (s : List Int) : Bool :=
  s.any (fun n => elemEqual v (.int n))

-- Source: base/bitset.jl:279-281 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- @inline _is_convertible_Int(n) = typemin(Int) <= n <= typemax(Int)
-- @inline delete!(s::BitSet, n::Int) = _setint!(s, n, false)
-- @inline delete!(s::BitSet, n::Integer) = _is_convertible_Int(n) ? delete!(s, Int(n)) : s
/-- Source-faithful model of `delete!(s::BitSet, x)`: handles `Int` and `UInt` (`Integer`),
and throws `MethodError` on any non-`Integer` value (`Float64`, `String`, etc.). -/
def deleteBitSetActual (s : List Int) : ElemVal → Except String (List Int)
  | .int n => .ok (s.filter (fun m => m != n))
  | .uint u =>
      if u < 2 ^ 63 then .ok (s.filter (fun m => m != Int.ofNat u))
      else .ok s
  | .halfFloat _ => .error "MethodError: no method matching delete!(::BitSet, ::Float64)"
  | .str _ => .error "MethodError: no method matching delete!(::BitSet, ::String)"

-- Source: base/abstractset.jl:222, 250-255 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- setdiff(s::AbstractSet, itrs...) = setdiff!(copymutable(s), itrs...)
-- function setdiff!(s::AbstractSet, itr)
--     for x in itr
--         delete!(s, x)
--     end
--     return s
-- end
/-- Source-faithful model of `setdiff(BitSet(s), itr)` and `setdiff!(BitSet(s), itr)`. -/
def setdiffBitSetActual (s : List Int) (itr : List ElemVal) : SetdiffOutcome :=
  match itr.foldlM deleteBitSetActual s with
  | .error msg => .methodError msg
  | .ok res => .ok res

/-- Documented `setdiff(s, itr)` specification (matching `setdiff(Set(s), itr)` and
consistent with `in(x, BitSet(s))` and `intersect!(BitSet(s), itr)`): keep every `n ∈ s`
that is not equal (`elemEqual`) to any element of `itr`, never throwing `MethodError` on
non-`Integer` elements. -/
def setdiffBitSetSpec (s : List Int) (itr : List ElemVal) : SetdiffOutcome :=
  .ok (s.filter (fun n => !(itr.any (fun v => elemEqual v (.int n)))))

/-- Public-API contract: for every `BitSet(s)` and iterable `itr`, `setdiff(BitSet(s), itr)`
agrees with the set-difference specification (matching `setdiff(Set(s), itr)`). -/
def BitSetSetdiffMatchesSpec : Prop :=
  ∀ (s : List Int) (itr : List ElemVal),
    (∀ n ∈ s, -(2 ^ 63 : Int) ≤ n ∧ n < (2 ^ 63 : Int)) →
    setdiffBitSetActual s itr = setdiffBitSetSpec s itr

/-- Reasonable-input tier of `BitSetSetdiffMatchesSpec`. -/
def BitSetSetdiffMatchesSpecReasonable : Prop :=
  ∀ (s : List Int) (itr : List ElemVal),
    ReasonableShape [Int.ofNat s.length] →
    ReasonableShape [Int.ofNat itr.length] →
    (∀ n ∈ s, ReasonableInt n) →
    (∀ v ∈ itr, reasonableElemVal v) →
    (∀ n ∈ s, -(2 ^ 63 : Int) ≤ n ∧ n < (2 ^ 63 : Int)) →
    setdiffBitSetActual s itr = setdiffBitSetSpec s itr

theorem bitSetSetdiffMatchesSpec_weaken :
    BitSetSetdiffMatchesSpec → BitSetSetdiffMatchesSpecReasonable :=
  fun h s itr _ _ _ _ hs => h s itr hs

def witnessS : List Int := [1, 2]
def witnessFloatItr : List ElemVal := [.halfFloat 3, .halfFloat 4]
def witnessAnyItr : List ElemVal := [.int 1, .str "a"]

theorem bitset_setdiff_float_methoderror :
    inBitSet (.halfFloat 4) witnessS = true ∧
    inBitSet (.halfFloat 3) witnessS = false ∧
    setdiffBitSetActual witnessS witnessFloatItr =
      .methodError "MethodError: no method matching delete!(::BitSet, ::Float64)" ∧
    setdiffBitSetSpec witnessS witnessFloatItr = .ok [1] := by
  decide

theorem bitset_setdiff_any_methoderror :
    inBitSet (.str "a") witnessS = false ∧
    setdiffBitSetActual witnessS witnessAnyItr =
      .methodError "MethodError: no method matching delete!(::BitSet, ::String)" ∧
    setdiffBitSetSpec witnessS witnessAnyItr = .ok [2] := by
  decide

theorem bitSetSetdiffMatchesSpec_reasonable_refuted :
    ¬ BitSetSetdiffMatchesSpecReasonable := by
  intro h
  have hS : ∀ n ∈ witnessS, ReasonableInt n := by
    intro n hn
    simp only [witnessS, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> decide
  have hSBound : ∀ n ∈ witnessS, -(2 ^ 63 : Int) ≤ n ∧ n < (2 ^ 63 : Int) := by
    intro n hn
    simp only [witnessS, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> decide
  have hItrReas : ∀ v ∈ witnessFloatItr, reasonableElemVal v := by
    intro v hv
    simp only [witnessFloatItr, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> decide
  have hEq := h witnessS witnessFloatItr (by decide) (by decide) hS hItrReas hSBound
  have ⟨_, _, hActual, hSpec⟩ := bitset_setdiff_float_methoderror
  rw [hActual, hSpec] at hEq
  cases hEq

theorem bitSetSetdiffMatchesSpec_refuted :
    ¬ BitSetSetdiffMatchesSpec :=
  fun h => bitSetSetdiffMatchesSpec_reasonable_refuted
    (bitSetSetdiffMatchesSpec_weaken h)

end BitSetDeleteSetdiffNonInt

/-!
## 3. `AbstractSet`: 3-argument `intersect(::Set{Int}, ::Vector{Int}, ::Vector{UInt})` throws `InexactError` on negative excluded elements

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `base/abstractset.jl:155-180`:
  ```julia
  function intersect(s::AbstractSet, itr, itrs...)
      if length(s)>50 && haslength(itr) && all(haslength, itrs)
          min_length, min_idx = findmin(length, itrs)
          if length(itr) > min_length
              new_itrs = setindex(itrs, itr, min_idx)
              return intersect(s, itrs[min_idx], new_itrs...)
          end
      end
      T = promote_eltype(s, itr, itrs...)
      if T == promote_eltype(s, itr)
          out = intersect(s, itr)
      else
          out = union!(emptymutable(s, T), s)
          intersect!(out, itr)
      end
      return intersect!(out, itrs...)
  end
  ```

When `s = Set([-5, 0, 1])`, `itr = [0, 1]`, and `itrs = (UInt[0, 1],)`,
`T = promote_eltype(s, itr, itrs...) = UInt64` differs from
`promote_eltype(s, itr) = Int64`. Taking the `else` branch, `intersect` eagerly executes
`out = union!(Set{UInt64}(), s)`, converting every element of `s`—including `-5`, which
is absent from both `itr` and `itrs[1]`—to `UInt64`, throwing `InexactError`.
By contrast, `intersect(s, UInt[0, 1], [0, 1])` and `intersect(intersect(s, [0, 1]), UInt[0, 1])`
both succeed and return `Set(UInt64[0, 1])`.
-/
namespace AbstractSetIntersect3ArgSignedUnsigned

inductive Intersect3Outcome where
  | ok (elems : List Nat)
  | inexactError (msg : String)
  deriving DecidableEq, Repr

def convertUInt64 (x : Int) : Except String Nat :=
  if 0 ≤ x ∧ x < (2 ^ 64 : Int) then
    .ok x.toNat
  else
    .error "InexactError: convert(UInt64, x)"

def dedupAux {α : Type} [DecidableEq α] (seen : List α) : List α → List α
  | [] => []
  | x :: xs =>
      if x ∈ seen then dedupAux seen xs
      else x :: dedupAux (x :: seen) xs

def dedup {α : Type} [DecidableEq α] (xs : List α) : List α :=
  dedupAux [] xs

-- Source: base/abstractset.jl:174-180 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- Two-argument `intersect(s::Set{Int}, b::Vector{UInt})`: filters `b` by `in(s)` before
-- inserting into `Set{UInt64}()`, so negative elements of `s` are never converted to `UInt64`.
def intersect2SetIntUInt (s : List Int) (b : List Nat) : List Nat :=
  dedup (b.filter (fun u => Int.ofNat u ∈ s))

-- Source: base/abstractset.jl:155-172 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- For `s::Set{Int}`, `a::Vector{Int}`, `b::Vector{UInt}`:
-- - If `length(s) > 50` and `length(a) > length(b)`, the heuristic swaps `a` and `b`
--   so `promote_eltype(s, b) == UInt64 == T`, taking the `intersect(s, b)` fast path.
-- - Otherwise `promote_eltype(s, a) == Int64 != UInt64 == T`, entering the `else` branch
--   `out = union!(Set{UInt64}(), s)` which converts EVERY element of `s` to `UInt64`.
def intersect3SetActual (s a : List Int) (b : List Nat) : Intersect3Outcome :=
  let sSet := dedup s
  if sSet.length > 50 ∧ a.length > b.length then
    let out := intersect2SetIntUInt sSet b
    .ok (out.filter (fun u => Int.ofNat u ∈ a))
  else
    match sSet.mapM convertUInt64 with
    | .error msg => .inexactError msg
    | .ok sUInt =>
        let out1 := sUInt.filter (fun u => Int.ofNat u ∈ a)
        .ok (out1.filter (fun u => u ∈ b))

/-- Exact associative specification (`intersect(intersect(Set(s), a), b)`): keep all
elements common to `s`, `a`, and `b` (all necessarily nonnegative since they appear in `b`)
as `UInt64`, without converting excluded negative elements of `s`. -/
def intersect3SetSpec (s a : List Int) (b : List Nat) : Intersect3Outcome :=
  let sSet := dedup s
  let common := sSet.filter (fun x => x ∈ a ∧ 0 ≤ x ∧ x.toNat ∈ b)
  .ok (common.map Int.toNat)

/-- Public-API contract: for every `s :: Set{Int}`, `a :: Vector{Int}`, and `b :: Vector{UInt}`,
3-argument `intersect(s, a, b)` agrees with `intersect(intersect(s, a), b)` and never throws
`InexactError` on negative elements of `s`. -/
def Intersect3ArgSetMatchesSpec : Prop :=
  ∀ (s a : List Int) (b : List Nat),
    (∀ y ∈ b, y < 2 ^ 64) →
    intersect3SetActual s a b = intersect3SetSpec s a b

/-- Reasonable-input tier of `Intersect3ArgSetMatchesSpec`. -/
def Intersect3ArgSetMatchesSpecReasonable : Prop :=
  ∀ (s a : List Int) (b : List Nat),
    ReasonableShape [Int.ofNat s.length] →
    ReasonableShape [Int.ofNat a.length] →
    ReasonableShape [Int.ofNat b.length] →
    (∀ x ∈ s, ReasonableInt x) →
    (∀ x ∈ a, ReasonableInt x) →
    (∀ y ∈ b, ReasonableInt (Int.ofNat y)) →
    (∀ y ∈ b, y < 2 ^ 64) →
    intersect3SetActual s a b = intersect3SetSpec s a b

theorem intersect3ArgSetMatchesSpec_weaken :
    Intersect3ArgSetMatchesSpec → Intersect3ArgSetMatchesSpecReasonable :=
  fun h s a b _ _ _ _ _ _ hb => h s a b hb

def witnessS : List Int := [-5, 0, 1]
def witnessA : List Int := [0, 1]
def witnessB : List Nat := [0, 1]

theorem intersect3_set_signed_unsigned_inexact :
    intersect3SetActual witnessS witnessA witnessB =
      .inexactError "InexactError: convert(UInt64, x)" ∧
    intersect3SetSpec witnessS witnessA witnessB = .ok [0, 1] := by
  decide

theorem intersect3ArgSetMatchesSpec_reasonable_refuted :
    ¬ Intersect3ArgSetMatchesSpecReasonable := by
  intro h
  have hReasS : ∀ x ∈ witnessS, ReasonableInt x := by
    intro x hx
    simp only [witnessS, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  have hReasA : ∀ x ∈ witnessA, ReasonableInt x := by
    intro x hx
    simp only [witnessA, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  have hReasB : ∀ y ∈ witnessB, ReasonableInt (Int.ofNat y) := by
    intro y hy
    simp only [witnessB, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> decide
  have hBoundB : ∀ y ∈ witnessB, y < 2 ^ 64 := by
    intro y hy
    simp only [witnessB, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> decide
  have hEq := h witnessS witnessA witnessB
    (by decide) (by decide) (by decide) hReasS hReasA hReasB hBoundB
  have ⟨hActual, hSpec⟩ := intersect3_set_signed_unsigned_inexact
  rw [hActual, hSpec] at hEq
  cases hEq

theorem intersect3ArgSetMatchesSpec_refuted :
    ¬ Intersect3ArgSetMatchesSpec :=
  fun h => intersect3ArgSetMatchesSpec_reasonable_refuted
    (intersect3ArgSetMatchesSpec_weaken h)

end AbstractSetIntersect3ArgSignedUnsigned

/-!
## 4. `findmin!` / `findmax!`: `findminmax!` only checks `axes(Rval, i) == axes(Rind, i)` for `i = 1:ndims(A)`, causing `@inbounds` out-of-bounds read/write when `ndims(Rind) > ndims(A)`

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `base/reducedim.jl:205-234`: `check_reducedims(R, A)` enforces `ndims(R) <= ndims(A)` and
  for `i = 1:ndims(A)` that `length(axes(R, i)) == 1 ∨ axes(R, i) == axes(A, i)`.
- `base/reducedim.jl:1032-1080`:
  ```julia
  function findminmax!(f, op, Rval, Rind, A::AbstractArray{T,N}) where {T,N}
      (isempty(Rval) || isempty(A)) && return Rval, Rind
      check_reducedims(Rval, A)
      for i = 1:N
          axes(Rval, i) == axes(Rind, i) || throw(DimensionMismatch("Find-reduction: outputs must have the same indices"))
      end
      ...
      @inbounds tmpRv = Rval[i1,IR]
      @inbounds tmpRi = Rind[i1,IR]
      ...
      @inbounds Rval[i1,IR] = tmpRv
      @inbounds Rind[i1,IR] = tmpRi
  ```

Because `findminmax!` checks `axes(Rval, i) == axes(Rind, i)` only for `i = 1:N` (`N = ndims(A)`)
and never checks `axes(Rval) == axes(Rind)` or `ndims(Rind) <= N` (or `isempty(Rind)`),
any `Rind` with `ndims(Rind) > N` whose leading `N` axes match `Rval` passes all validation.
When any trailing dimension `i > N` of `Rind` is `0` (for example `Rval = [0]`,
`Rind = zeros(Int, 1, 0)`, `A = [3, 1, 2]`), `Rind` has 0 allocated elements, yet
`findminmax!` enters the `@inbounds` loop and executes `@inbounds Rind[1]` (both read and write),
triggering an out-of-bounds heap read/write (and `BoundsError: attempt to access 1×0 Matrix{Int64}
at index [1]` under `--check-bounds=yes`). When a trailing dimension is `> 1` (e.g. `1×2`),
`findmin!` silently accepts mismatched shapes instead of throwing `DimensionMismatch`.
-/
namespace ReducedimFindminmaxRindExtraDimsOob

/-- Axis length along 0-based dimension `d` (Julia `size(A, d+1)` returns `1` for `d ≥ ndims(A)`). -/
def dimSize (shape : List Int) (d : Nat) : Int :=
  match shape[d]? with
  | some s => s
  | none => 1

/-- Check `check_reducedims(Rval, A)` (`base/reducedim.jl:205-234`) on 1-based shapes. -/
def checkReducedims (rvalShape aShape : List Int) : Bool :=
  if rvalShape.length > aShape.length then
    false
  else
    (List.range aShape.length).all fun d =>
      let sr := dimSize rvalShape d
      let sa := dimSize aShape d
      sr == 1 || sr == sa

/-- Check `for i = 1:N; axes(Rval, i) == axes(Rind, i)` (`base/reducedim.jl:1035-1037`),
which inspects ONLY the first `N = ndims(A)` axes and ignores trailing dimensions of `Rind`. -/
def checkRindLeadingAxes (rvalShape rindShape : List Int) (N : Nat) : Bool :=
  (List.range N).all fun d => dimSize rvalShape d == dimSize rindShape d

/-- Outcome of `findminmax!` memory-safety and shape validation. -/
inductive FindminmaxOutcome where
  | emptyEarlyReturn
  | dimensionMismatch (msg : String)
  | okInBounds
  | oobRindAccess
  deriving DecidableEq, Repr

-- Source: base/reducedim.jl:1032-1080 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- function findminmax!(f, op, Rval, Rind, A::AbstractArray{T,N}) where {T,N}
--     (isempty(Rval) || isempty(A)) && return Rval, Rind
--     check_reducedims(Rval, A)
--     for i = 1:N
--         axes(Rval, i) == axes(Rind, i) || throw(DimensionMismatch("Find-reduction: outputs must have the same indices"))
--     end
--     ...
--     @inbounds tmpRi = Rind[i1,IR]
--     ...
--     @inbounds Rind[i1,IR] = tmpRi
-- end
/-- Source-faithful model of `findminmax!` validation and `@inbounds` indexing of `Rind`
on 1-based dense arrays `Rval`, `Rind`, `A`. When `Rval` and `A` are non-empty, `check_reducedims`
and the `1:N` axis loop pass, `findminmax!` executes `@inbounds Rind[i1, IR]` for all `rvalLen ≥ 1`
output positions; if `shapeTotalLength rindShape < shapeTotalLength rvalShape` (in particular, `0`
when a trailing axis of `Rind` has length `0`), the `@inbounds` read/write is out of bounds. -/
def findminmaxActual (rvalShape rindShape aShape : List Int) : FindminmaxOutcome :=
  let rvalLen := shapeTotalLength rvalShape
  let aLen := shapeTotalLength aShape
  if rvalLen == 0 || aLen == 0 then
    .emptyEarlyReturn
  else if !checkReducedims rvalShape aShape then
    .dimensionMismatch "check_reducedims failed"
  else if !checkRindLeadingAxes rvalShape rindShape aShape.length then
    .dimensionMismatch "Find-reduction: outputs must have the same indices"
  else
    let rindLen := shapeTotalLength rindShape
    if rvalLen ≤ rindLen then
      .okInBounds
    else
      .oobRindAccess

/-- Public-API memory-safety contract: for every trio of 1-based shapes `(rvalShape, rindShape, aShape)`,
`findmin!` / `findmax!` (`findminmax!`) must NEVER perform an `@inbounds` out-of-bounds access on `Rind`
(every index written to `Rind` under `@inbounds` must lie within `1:length(Rind)`). -/
def FindminmaxNeverOobRind : Prop :=
  ∀ (rvalShape rindShape aShape : List Int),
    (∀ d ∈ rvalShape, 0 ≤ d) →
    (∀ d ∈ rindShape, 0 ≤ d) →
    (∀ d ∈ aShape, 0 ≤ d) →
    findminmaxActual rvalShape rindShape aShape ≠ .oobRindAccess

/-- Reasonable-input tier of `FindminmaxNeverOobRind`. -/
def FindminmaxNeverOobRindReasonable : Prop :=
  ∀ (rvalShape rindShape aShape : List Int),
    ReasonableShape rvalShape →
    ReasonableShape rindShape →
    ReasonableShape aShape →
    findminmaxActual rvalShape rindShape aShape ≠ .oobRindAccess

theorem findminmaxNeverOobRind_weaken :
    FindminmaxNeverOobRind → FindminmaxNeverOobRindReasonable := by
  intro h rval rind a hrval hrind ha
  exact h rval rind a
    (fun d hd => (hrval.2.1 d hd).1)
    (fun d hd => (hrind.2.1 d hd).1)
    (fun d hd => (ha.2.1 d hd).1)

/-- Witness 1: `Rval = [0]` (shape `(1,)`), `Rind = zeros(Int, 1, 0)` (shape `(1, 0)`),
`A = [3, 1, 2]` (shape `(3,)`). `findminmax!` passes all checks and accesses `@inbounds Rind[1]`
on a 0-element `Matrix{Int}`. -/
def witnessRval1D : List Int := [1]
def witnessRind1x0 : List Int := [1, 0]
def witnessA1D : List Int := [3]

/-- Witness 2 (2D): `Rval = zeros(Int, 1, 2)`, `Rind = zeros(CartesianIndex{2}, 1, 2, 0)`,
`A = zeros(Int, 3, 2)`. Passes all checks and accesses `@inbounds Rind[1, 1]` on a 0-element 3D array. -/
def witnessRval2D : List Int := [1, 2]
def witnessRind1x2x0 : List Int := [1, 2, 0]
def witnessA2D : List Int := [3, 2]

theorem findminmax_1x0_oob :
    findminmaxActual witnessRval1D witnessRind1x0 witnessA1D = .oobRindAccess ∧
    findminmaxActual witnessRval2D witnessRind1x2x0 witnessA2D = .oobRindAccess := by
  decide

theorem findminmaxNeverOobRind_reasonable_refuted :
    ¬ FindminmaxNeverOobRindReasonable := by
  intro h
  have hNe := h witnessRval1D witnessRind1x0 witnessA1D (by decide) (by decide) (by decide)
  exact hNe findminmax_1x0_oob.1

theorem findminmaxNeverOobRind_refuted :
    ¬ FindminmaxNeverOobRind :=
  fun h => findminmaxNeverOobRind_reasonable_refuted (findminmaxNeverOobRind_weaken h)

end ReducedimFindminmaxRindExtraDimsOob

/-!
## 5. `Iterators.drop`: `drop(::Drop, n)` with negative `n` silently un-drops previously dropped elements instead of throwing `ArgumentError`

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `base/iterators.jl:837-844`:
  ```julia
  struct Drop{I}
      xs::I
      n::Int
      function Drop(xs::I, n::Integer) where {I}
          n < 0 && throw(ArgumentError("Drop length must be non-negative"))
          return new{I}(xs, n)
      end
  end
  ```
- `base/iterators.jl:871-873`:
  ```julia
  drop(xs, n::Integer) = Drop(xs, Int(n))
  drop(xs::Take, n::Integer) = Take(drop(xs.xs, Int(n)), max(0, xs.n - Int(n)))
  drop(xs::Drop, n::Integer) = Drop(xs.xs, Int(n) + xs.n)
  ```

Because `drop(xs::Drop, n::Integer)` computes `Int(n) + xs.n` without first validating `n >= 0`,
passing a negative drop count `-xs.n ≤ n < 0` produces a nonnegative sum `n + xs.n ≥ 0` that
passes the `Drop` inner constructor! Thus `Iterators.drop(Iterators.drop([1, 2, 3, 4], 3), -1)`
silently succeeds and returns `[3, 4]` (resurrecting element `3`, which was already dropped),
instead of throwing `ArgumentError("Drop length must be non-negative")` as `Iterators.drop([4], -1)`
does. Worse, `Iterators.drop(Iterators.take(Iterators.drop([1, 2, 3, 4], 3), 1), -2)` returns
`Take(Drop([1, 2, 3, 4], 1), 3)` yielding `[2, 3, 4]`, expanding both `Drop` and `Take`.
-/
namespace IteratorsDropDropNegativeUndrops

/-- Outcome of `collect(Iterators.drop(itr, n))`. -/
inductive DropOutcome where
  | ok (elems : List Int)
  | argumentError (msg : String)
  deriving DecidableEq, Repr

-- Source: base/iterators.jl:837-844, 871-873 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- Drop(xs, n): `n < 0 && throw(ArgumentError("Drop length must be non-negative"))`
-- drop(xs::Drop, n::Integer) = Drop(xs.xs, Int(n) + xs.n)
/-- Source-faithful model of `collect(Iterators.drop(Iterators.drop(xs, m), n))`
(for `m, n` within `Int64` range so `Int(n) + m` does not overflow). -/
def dropDropActual (xs : List Int) (m n : Int) : DropOutcome :=
  if m < 0 then
    .argumentError "Drop length must be non-negative"
  else
    let combined := n + m
    if combined < 0 then
      .argumentError "Drop length must be non-negative"
    else
      .ok (xs.drop combined.toNat)

/-- Documented compositional specification of `collect(Iterators.drop(Iterators.drop(xs, m), n))`:
matches `collect(Iterators.drop(collect(Iterators.drop(xs, m)), n))`, rejecting any `m < 0`
or `n < 0` with `ArgumentError("Drop length must be non-negative")`. -/
def dropDropSpec (xs : List Int) (m n : Int) : DropOutcome :=
  if m < 0 then
    .argumentError "Drop length must be non-negative"
  else if n < 0 then
    .argumentError "Drop length must be non-negative"
  else
    .ok ((xs.drop m.toNat).drop n.toNat)

/-- Public-API contract: for every vector `xs` and integer counts `m, n` whose sum does not
overflow `Int64`, `Iterators.drop(Iterators.drop(xs, m), n)` agrees with
`Iterators.drop(collect(Iterators.drop(xs, m)), n)` (in particular rejecting negative `n`). -/
def DropDropMatchesCompositionalSpec : Prop :=
  ∀ (xs : List Int) (m n : Int),
    -(2 ^ 62 : Int) ≤ m ∧ m ≤ (2 ^ 62 : Int) →
    -(2 ^ 62 : Int) ≤ n ∧ n ≤ (2 ^ 62 : Int) →
    dropDropActual xs m n = dropDropSpec xs m n

/-- Reasonable-input tier of `DropDropMatchesCompositionalSpec`. -/
def DropDropMatchesCompositionalSpecReasonable : Prop :=
  ∀ (xs : List Int) (m n : Int),
    ReasonableShape [Int.ofNat xs.length] →
    (∀ x ∈ xs, ReasonableInt x) →
    ReasonableInt m →
    ReasonableInt n →
    dropDropActual xs m n = dropDropSpec xs m n

theorem dropDropMatchesCompositionalSpec_weaken :
    DropDropMatchesCompositionalSpec → DropDropMatchesCompositionalSpecReasonable := by
  intro h xs m n _ _ hm hn
  have hm' : -(2 ^ 62 : Int) ≤ m ∧ m ≤ (2 ^ 62 : Int) := by
    have h1 : m.natAbs ≤ 2 ^ 31 := hm
    omega
  have hn' : -(2 ^ 62 : Int) ≤ n ∧ n ≤ (2 ^ 62 : Int) := by
    have h1 : n.natAbs ≤ 2 ^ 31 := hn
    omega
  exact h xs m n hm' hn'

/-- Witness: `xs = [1, 2, 3, 4]`, `m = 3`, `n = -1`.
`Iterators.drop(Iterators.drop([1, 2, 3, 4], 3), -1)` returns `[3, 4]` instead of throwing
`ArgumentError("Drop length must be non-negative")`. -/
def witnessXs : List Int := [1, 2, 3, 4]

theorem drop_drop_negative_undrops :
    dropDropActual witnessXs 3 (-1) = .ok [3, 4] ∧
    dropDropSpec witnessXs 3 (-1) = .argumentError "Drop length must be non-negative" := by
  decide

theorem dropDropMatchesCompositionalSpec_reasonable_refuted :
    ¬ DropDropMatchesCompositionalSpecReasonable := by
  intro h
  have hReasXs : ∀ x ∈ witnessXs, ReasonableInt x := by
    intro x hx
    simp only [witnessXs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  have hEq := h witnessXs 3 (-1) (by decide) hReasXs (by decide) (by decide)
  have ⟨hActual, hSpec⟩ := drop_drop_negative_undrops
  rw [hActual, hSpec] at hEq
  cases hEq

theorem dropDropMatchesCompositionalSpec_refuted :
    ¬ DropDropMatchesCompositionalSpec :=
  fun h => dropDropMatchesCompositionalSpec_reasonable_refuted
    (dropDropMatchesCompositionalSpec_weaken h)

end IteratorsDropDropNegativeUndrops

/-!
## 6. `LinearAlgebra`: `eigencopy_oftype(::UpperHessenberg, S)` breaks `svd`, `svdvals`, `hessenberg`, `cond`, `rank`, `pinv`, `nullspace`, and `opnorm(H, 2)` on all `UpperHessenberg` matrices

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `stdlib/LinearAlgebra/src/hessenberg.jl:456-457`:
  ```julia
  # preserve the wrapper for eigensolves with UpperHessenberg
  eigencopy_oftype(H::UpperHessenberg, S) = UpperHessenberg(eigencopy_oftype(H.data, S))
  ```
- `stdlib/LinearAlgebra/src/svd.jl:193-195`:
  ```julia
  function svd(A::AbstractVecOrMat; full::Bool = false, alg::Algorithm = default_svd_alg(A), atol::Real=0, rtol::Real=0)
      svd!(eigencopy_oftype(A, eigtype(A)); full, alg, atol, rtol)
  end
  ```
- `stdlib/LinearAlgebra/src/svd.jl:257`:
  ```julia
  svdvals(A::AbstractMatrix{T}) where {T} = _tohalf(T, svdvals!(eigencopy_oftype(A, eigtype(A))))
  ```
- `stdlib/LinearAlgebra/src/hessenberg.jl:566-567`:
  ```julia
  hessenberg(A::AbstractMatrix) =
      hessenberg!(eigencopy_oftype(A, eigtype(A)))
  ```

Because `eigencopy_oftype(::UpperHessenberg, S)` returns an `UpperHessenberg` wrapper rather
than a `StridedMatrix`, and `svd!`, `svdvals!`, and `hessenberg!` have no methods accepting
`UpperHessenberg`, calling `svd(H)`, `svdvals(H)`, `hessenberg(H)`, `cond(H)`, `rank(H)`,
`pinv(H)`, `nullspace(H)`, or `opnorm(H, 2)` throws `MethodError` on EVERY `UpperHessenberg`
matrix of any size (including ordinary 3×3 `UpperHessenberg{Float64}` matrices), even though
all eight operations succeed on `Matrix(H)`.
-/
namespace LinearAlgebraUpperHessenbergSvdMethodError

/-- Structured matrix wrapper kinds in `LinearAlgebra`. -/
inductive MatrixKind where
  | dense
  | upperHessenberg
  | upperTriangular
  | lowerTriangular
  deriving DecidableEq, Repr

/-- Operations dispatched through `eigencopy_oftype(A, eigtype(A))` into a `StridedMatrix` LAPACK routine. -/
inductive DecompOp where
  | svd
  | svdvals
  | hessenberg
  deriving DecidableEq, Repr

/-- Outcome of dispatching a decomposition on an `n × n` matrix of kind `k`. -/
inductive DecompOutcome where
  | ok (n : Int)
  | methodError (msg : String)
  deriving DecidableEq, Repr

-- Source: stdlib/LinearAlgebra/src/hessenberg.jl:457 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- eigencopy_oftype(H::UpperHessenberg, S) = UpperHessenberg(eigencopy_oftype(H.data, S))
/-- Source-faithful model of `eigencopy_oftype(A, Float64)`: preserves `UpperHessenberg`,
while other wrappers (`UpperTriangular`, `LowerTriangular`, `Matrix`) materialize a dense
`Matrix{Float64}` (`StridedMatrix`). -/
def eigencopyOftypeKind : MatrixKind → MatrixKind
  | .upperHessenberg => .upperHessenberg
  | _ => .dense

-- Source: stdlib/LinearAlgebra/src/svd.jl:193-195, 257; hessenberg.jl:566-567
/-- Source-faithful model of `svd(A)`, `svdvals(A)`, and `hessenberg(A)` on an `n × n`
`Float64` matrix: copies via `eigencopy_oftype` and invokes the in-place `!` method,
which only accepts `StridedMatrix` (`.dense`) and throws `MethodError` on `.upperHessenberg`. -/
def decompActual (op : DecompOp) (k : MatrixKind) (n : Int) : DecompOutcome :=
  match eigencopyOftypeKind k with
  | .dense => .ok n
  | .upperHessenberg =>
      match op with
      | .svd => .methodError "MethodError: no method matching svd!(::UpperHessenberg{Float64, Matrix{Float64}}; ...)"
      | .svdvals => .methodError "MethodError: no method matching svdvals!(::UpperHessenberg{Float64, Matrix{Float64}})"
      | .hessenberg => .methodError "MethodError: no method matching hessenberg!(::UpperHessenberg{Float64, Matrix{Float64}})"
  | _ => .methodError "MethodError"

/-- Public-API specification: `svd(A)`, `svdvals(A)`, and `hessenberg(A)` on any `n × n`
`AbstractMatrix{Float64}` (including `UpperHessenberg`) succeed identically to `Matrix(A)`. -/
def decompSpec (_op : DecompOp) (_k : MatrixKind) (n : Int) : DecompOutcome :=
  .ok n

/-- Public-API contract: for every matrix kind `k`, operation `op ∈ {svd, svdvals, hessenberg}`,
and size `n ≥ 0`, `op(A)` agrees with `op(Matrix(A))` without throwing `MethodError`. -/
def UpperHessenbergDecompsMatchDense : Prop :=
  ∀ (op : DecompOp) (k : MatrixKind) (n : Int),
    0 ≤ n →
    decompActual op k n = decompSpec op k n

/-- Reasonable-input tier of `UpperHessenbergDecompsMatchDense`. -/
def UpperHessenbergDecompsMatchDenseReasonable : Prop :=
  ∀ (op : DecompOp) (k : MatrixKind) (n : Int),
    ReasonableShape [n, n] →
    decompActual op k n = decompSpec op k n

theorem upperHessenbergDecompsMatchDense_weaken :
    UpperHessenbergDecompsMatchDense → UpperHessenbergDecompsMatchDenseReasonable := by
  intro h op k n hshape
  have hn : 0 ≤ n := (hshape.2.1 n (by simp)).1
  exact h op k n hn

/-- Witness: 3×3 `UpperHessenberg{Float64}` fails `svd`, `svdvals`, and `hessenberg`
with `MethodError`. -/
theorem upperhessenberg_3x3_methoderror :
    decompActual .svd .upperHessenberg 3 =
      .methodError "MethodError: no method matching svd!(::UpperHessenberg{Float64, Matrix{Float64}}; ...)" ∧
    decompActual .svdvals .upperHessenberg 3 =
      .methodError "MethodError: no method matching svdvals!(::UpperHessenberg{Float64, Matrix{Float64}})" ∧
    decompActual .hessenberg .upperHessenberg 3 =
      .methodError "MethodError: no method matching hessenberg!(::UpperHessenberg{Float64, Matrix{Float64}})" ∧
    decompSpec .svd .upperHessenberg 3 = .ok 3 := by
  decide

theorem upperHessenbergDecompsMatchDense_reasonable_refuted :
    ¬ UpperHessenbergDecompsMatchDenseReasonable := by
  intro h
  have hEq := h .svd .upperHessenberg 3 (by decide)
  have ⟨hActual, _, _, hSpec⟩ := upperhessenberg_3x3_methoderror
  rw [hActual, hSpec] at hEq
  cases hEq

theorem upperHessenbergDecompsMatchDense_refuted :
    ¬ UpperHessenbergDecompsMatchDense :=
  fun h => upperHessenbergDecompsMatchDense_reasonable_refuted
    (upperHessenbergDecompsMatchDense_weaken h)

end LinearAlgebraUpperHessenbergSvdMethodError

/-!
## 7. `LinearAlgebra`: `Tridiagonal(::Diagonal)`, `SymTridiagonal(::Diagonal)`, `Bidiagonal(::Diagonal)`, `lu(::Diagonal)`, and `kron(::Diagonal, ::SymTridiagonal/Tridiagonal)` pass `-1` to `similar` on 0×0 inputs

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `stdlib/LinearAlgebra/src/special.jl:8-11`:
  ```julia
  Bidiagonal(A::Diagonal) = Bidiagonal(A.diag, fill!(similar(A.diag, length(A.diag)-1), 0), :U)
  SymTridiagonal(A::Diagonal) = SymTridiagonal(A.diag, fill!(similar(A.diag, length(A.diag)-1), 0))
  Tridiagonal(A::Diagonal) = Tridiagonal(fill!(similar(A.diag, length(A.diag)-1), 0), A.diag,
                                         fill!(similar(A.diag, length(A.diag)-1), 0))
  ```
- `stdlib/LinearAlgebra/src/special.jl:50`:
  ```julia
  _lucopy(A::Diagonal, T) = copymutable_oftype(Tridiagonal(A), T)
  ```
- `stdlib/LinearAlgebra/src/diagonal.jl:864-874`:
  ```julia
  function kron(A::Diagonal, B::SymTridiagonal)
      kdv = kron(A.diag, B.dv)
      kev = _diagonal_kron!(similar(kdv, length(kdv) - 1), A.diag, B.ev)
      return SymTridiagonal(kdv, kev)
  end
  ```

When `A = Diagonal(Float64[])` (`length(A.diag) == 0`), `length(A.diag) - 1 == -1`, so
`similar(A.diag, -1)` crashes with `ArgumentError: invalid GenericMemory size: the number of
elements is either negative or too large for system address width`. Consequently,
`Tridiagonal(D0)`, `SymTridiagonal(D0)`, `Bidiagonal(D0)`, `lu(D0)`, and
`kron(D0, SymTridiagonal(Float64[], Float64[]))` all crash on 0×0 matrices, even though
`lu!(D0)`, `lu(zeros(0, 0))`, `Tridiagonal(zeros(0, 0))`, and `Bidiagonal(D0, :U)` all succeed.
-/
namespace LinearAlgebraDiagonalEmptyTridiagonalLu

/-- Outcome of converting `Diagonal(zeros(n))` to `Tridiagonal` / computing `lu(Diagonal(zeros(n)))`. -/
inductive AllocOutcome where
  | ok (diagLen offdiagLen : Int)
  | invalidMemorySize (requestedLen : Int)
  deriving DecidableEq, Repr

/-- Exact `similar(v, len)` / `Memory{T}(undef, len)` check: fails on any negative `len`. -/
def similarAllocLen (len : Int) : Except Int Int :=
  if 0 ≤ len then .ok len else .error len

-- Source: stdlib/LinearAlgebra/src/special.jl:10-11, 50 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- Tridiagonal(A::Diagonal) = Tridiagonal(fill!(similar(A.diag, length(A.diag)-1), 0), A.diag,
--                                        fill!(similar(A.diag, length(A.diag)-1), 0))
-- _lucopy(A::Diagonal, T) = copymutable_oftype(Tridiagonal(A), T)
/-- Source-faithful model of `Tridiagonal(Diagonal(zeros(n)))` and `lu(Diagonal(zeros(n)))`:
allocates off-diagonals with `similar(A.diag, n - 1)` without clamping at `0`. -/
def luDiagonalActual (n : Int) : AllocOutcome :=
  match similarAllocLen (n - 1) with
  | .error bad => .invalidMemorySize bad
  | .ok offLen => .ok n offLen

/-- Specification matching `lu(zeros(n, n))`, `lu!(Diagonal(zeros(n)))`, and `Tridiagonal(zeros(n, n))`:
off-diagonal length is `max(n - 1, 0)`, succeeding for every `n ≥ 0` including `n = 0`. -/
def luDiagonalSpec (n : Int) : AllocOutcome :=
  .ok n (if n > 0 then n - 1 else 0)

/-- Public-API contract: for every `n ≥ 0`, `Tridiagonal(Diagonal(zeros(n)))` and
`lu(Diagonal(zeros(n)))` succeed with off-diagonal length `max(n - 1, 0)` (no negative-size
`GenericMemory` allocation error). -/
def LuDiagonalTotalOnNonnegSize : Prop :=
  ∀ (n : Int), 0 ≤ n → luDiagonalActual n = luDiagonalSpec n

/-- Reasonable-input tier of `LuDiagonalTotalOnNonnegSize`. -/
def LuDiagonalTotalOnNonnegSizeReasonable : Prop :=
  ∀ (n : Int), ReasonableShape [n, n] → luDiagonalActual n = luDiagonalSpec n

theorem luDiagonalTotalOnNonnegSize_weaken :
    LuDiagonalTotalOnNonnegSize → LuDiagonalTotalOnNonnegSizeReasonable := by
  intro h n hshape
  exact h n (hshape.2.1 n (by simp)).1

theorem lu_diagonal_empty_negative_alloc :
    luDiagonalActual 0 = .invalidMemorySize (-1) ∧
    luDiagonalSpec 0 = .ok 0 0 := by
  decide

theorem luDiagonalTotalOnNonnegSize_reasonable_refuted :
    ¬ LuDiagonalTotalOnNonnegSizeReasonable := by
  intro h
  have hEq := h 0 (by decide)
  have ⟨hActual, hSpec⟩ := lu_diagonal_empty_negative_alloc
  rw [hActual, hSpec] at hEq
  cases hEq

theorem luDiagonalTotalOnNonnegSize_refuted :
    ¬ LuDiagonalTotalOnNonnegSize :=
  fun h => luDiagonalTotalOnNonnegSize_reasonable_refuted
    (luDiagonalTotalOnNonnegSize_weaken h)

end LinearAlgebraDiagonalEmptyTridiagonalLu

/-!
## 8. `Statistics`: `cov(Float64[])` and `cov(zeros(0, 2))` return finite `-0.0` instead of `NaN` when `corrected=true`

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `stdlib/Statistics/src/Statistics.jl:550-558`:
  ```julia
  covzm(x::AbstractVector; corrected::Bool=true) = unscaled_covzm(x) / (length(x) - Int(corrected))
  function covzm(x::AbstractMatrix, vardim::Int=1; corrected::Bool=true)
      C = unscaled_covzm(x, vardim)
      T = promote_type(typeof(first(C) / 1), eltype(C))
      A = convert(AbstractMatrix{T}, C)
      b = 1//(size(x, vardim) - corrected)
      A .= A .* b
      return A
  end
  ```

For `n = 0` observations and the default `corrected = true`, `unscaled_covzm` is `+0.0` and
`n - Int(corrected) = 0 - 1 = -1`. In IEEE-754 arithmetic, `+0.0 / (-1)` and `+0.0 * (1 // -1)`
both evaluate to finite `-0.0`! Thus `cov(Float64[]) === -0.0` and
`cov(zeros(0, 2)) == [-0.0 -0.0; -0.0 -0.0]`, even though `var(Float64[]) === NaN`,
`var(zeros(0, 2); dims=1) == [NaN NaN]`, `cov([1.0]) === NaN`, `cov(zeros(1, 2)) == [NaN NaN; NaN NaN]`,
and `cov(zeros(0, 2); corrected=false) == [NaN NaN; NaN NaN]`.
-/
namespace StatisticsCovEmptyObservationsNegZero

/-- Exact IEEE-754 sign/NaN class for covariance of an all-zero (or empty) sample. -/
inductive ZeroSampleCov where
  | posZero
  | negZero
  | nan
  deriving DecidableEq, Repr

/-- Exact IEEE-754 evaluation of `+0.0 / denom` (and `+0.0 * (1 // denom)` in `Float64`):
`+0.0 / 0 = NaN`, `+0.0 / d = +0.0` for `d > 0`, and `+0.0 / d = -0.0` for `d < 0`. -/
def ieeePosZeroDivInt (denom : Int) : ZeroSampleCov :=
  if denom == 0 then .nan
  else if denom > 0 then .posZero
  else .negZero

-- Source: stdlib/Statistics/src/Statistics.jl:550, 555-556 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- covzm(x::AbstractVector; corrected::Bool=true) = unscaled_covzm(x) / (length(x) - Int(corrected))
-- b = 1//(size(x, vardim) - corrected); A .= A .* b
/-- Source-faithful model of `cov(zeros(n); corrected)` (and each entry of `cov(zeros(n, k); corrected)`
for `k ≥ 1`): divides `+0.0` directly by `n - Int(corrected)` without guarding `n == 0`. -/
def covZeroSampleActual (n : Int) (corrected : Bool) : ZeroSampleCov :=
  let dof := n - (if corrected then 1 else 0)
  ieeePosZeroDivInt dof

/-- Specification matching `var(zeros(n); corrected)` (`Statistics.jl:354`, returning `NaN`
whenever the effective degrees of freedom `n - Int(corrected) ≤ 0`, i.e., `n == 0` or
`n == 1 ∧ corrected`). -/
def covZeroSampleSpec (n : Int) (corrected : Bool) : ZeroSampleCov :=
  let dof := n - (if corrected then 1 else 0)
  if dof ≤ 0 then .nan else .posZero

/-- Public-API contract: for every sample count `n ≥ 0` and `corrected : Bool`,
`cov(zeros(n); corrected)` (and each diagonal entry of `cov(zeros(n, k); corrected)`) agrees
with `var(zeros(n); corrected)`—in particular returning `NaN` whenever `n = 0`. -/
def CovMatchesVarOnZeroSample : Prop :=
  ∀ (n : Int) (corrected : Bool),
    0 ≤ n →
    covZeroSampleActual n corrected = covZeroSampleSpec n corrected

/-- Reasonable-input tier of `CovMatchesVarOnZeroSample`. -/
def CovMatchesVarOnZeroSampleReasonable : Prop :=
  ∀ (n : Int) (corrected : Bool),
    ReasonableShape [n] →
    covZeroSampleActual n corrected = covZeroSampleSpec n corrected

theorem covMatchesVarOnZeroSample_weaken :
    CovMatchesVarOnZeroSample → CovMatchesVarOnZeroSampleReasonable := by
  intro h n c hshape
  exact h n c (hshape.2.1 n (by simp)).1

/-- Witness: `n = 0, corrected = true` (`cov(Float64[])` / `cov(zeros(0, 2))`):
actual returns finite `-0.0` instead of `NaN`. -/
theorem cov_empty_negzero :
    covZeroSampleActual 0 true = .negZero ∧
    covZeroSampleSpec 0 true = .nan ∧
    covZeroSampleActual 0 false = .nan ∧
    covZeroSampleActual 1 true = .nan := by
  decide

theorem covMatchesVarOnZeroSample_reasonable_refuted :
    ¬ CovMatchesVarOnZeroSampleReasonable := by
  intro h
  have hEq := h 0 true (by decide)
  have ⟨hActual, hSpec, _, _⟩ := cov_empty_negzero
  rw [hActual, hSpec] at hEq
  cases hEq

theorem covMatchesVarOnZeroSample_refuted :
    ¬ CovMatchesVarOnZeroSample :=
  fun h => covMatchesVarOnZeroSample_reasonable_refuted
    (covMatchesVarOnZeroSample_weaken h)

end StatisticsCovEmptyObservationsNegZero

/-!
## 9. `Statistics`: `cov(zeros(2, 0))` and `cov(zeros(2, 0), zeros(2, 0))` throw `BoundsError` on `first(C)`

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `stdlib/Statistics/src/Statistics.jl:551-568`:
  ```julia
  function covzm(x::AbstractMatrix, vardim::Int=1; corrected::Bool=true)
      C = unscaled_covzm(x, vardim)
      T = promote_type(typeof(first(C) / 1), eltype(C))
      A = convert(AbstractMatrix{T}, C)
      b = 1//(size(x, vardim) - corrected)
      A .= A .* b
      return A
  end
  function covzm(x::AbstractVecOrMat, y::AbstractVecOrMat, vardim::Int=1; corrected::Bool=true)
      C = unscaled_covzm(x, y, vardim)
      T = promote_type(typeof(first(C) / 1), eltype(C))
      A = convert(AbstractArray{T}, C)
      b = 1//(_getnobs(x, y, vardim) - corrected)
      A .= A .* b
      return A
  end
  ```

When `x` is an `nObs × 0` matrix (`zeros(2, 0)`, i.e. 0 variables), `C = unscaled_covzm(x, 1)`
is a `0 × 0` matrix. Lines 553 and 563 unconditionally evaluate `first(C)` solely to infer
the promoted element type `T`, throwing `BoundsError: attempt to access 0×0 Matrix{Float64}
at index [1]`. By contrast, `cor(zeros(2, 0))` returns `Matrix{Float64}(undef, 0, 0)` cleanly.
-/
namespace StatisticsCovZeroVariablesBoundsError

/-- Outcome of `cov(zeros(nObs, nVars))`. -/
inductive CovMatrixOutcome where
  | ok (rows cols : Int)
  | boundsError (msg : String)
  deriving DecidableEq, Repr

-- Source: stdlib/Statistics/src/Statistics.jl:551-558 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- C = unscaled_covzm(x, vardim)  # size (nVars, nVars)
-- T = promote_type(typeof(first(C) / 1), eltype(C))
/-- Source-faithful model of `cov(zeros(nObs, nVars); dims=1)`: computes `C` of size
`(nVars, nVars)` and unconditionally indexes `first(C)`, throwing `BoundsError` whenever
`nVars == 0`. -/
def covMatrixActual (_nObs nVars : Int) : CovMatrixOutcome :=
  if nVars ≤ 0 then
    .boundsError "BoundsError: attempt to access 0×0 Matrix{Float64} at index [1]"
  else
    .ok nVars nVars

/-- Specification matching `cor(zeros(nObs, nVars))`: for every `nObs ≥ 0, nVars ≥ 0`,
`cov(zeros(nObs, nVars); dims=1)` returns an `nVars × nVars` covariance matrix without
throwing `BoundsError`. -/
def covMatrixSpec (_nObs nVars : Int) : CovMatrixOutcome :=
  .ok nVars nVars

/-- Public-API contract: for every matrix shape `(nObs, nVars)` (`nObs ≥ 0, nVars ≥ 0`),
`cov(zeros(nObs, nVars))` returns an `nVars × nVars` matrix (matching `cor`). -/
def CovMatrixTotalOnZeroVars : Prop :=
  ∀ (nObs nVars : Int),
    0 ≤ nObs → 0 ≤ nVars →
    covMatrixActual nObs nVars = covMatrixSpec nObs nVars

/-- Reasonable-input tier of `CovMatrixTotalOnZeroVars`. -/
def CovMatrixTotalOnZeroVarsReasonable : Prop :=
  ∀ (nObs nVars : Int),
    ReasonableShape [nObs, nVars] →
    covMatrixActual nObs nVars = covMatrixSpec nObs nVars

theorem covMatrixTotalOnZeroVars_weaken :
    CovMatrixTotalOnZeroVars → CovMatrixTotalOnZeroVarsReasonable := by
  intro h nObs nVars hshape
  have h1 : 0 ≤ nObs := (hshape.2.1 nObs (by simp)).1
  have h2 : 0 ≤ nVars := (hshape.2.1 nVars (by simp)).1
  exact h nObs nVars h1 h2

/-- Witness: `zeros(2, 0)` (`nObs = 2, nVars = 0`) throws `BoundsError` on `first(C)`. -/
theorem cov_2x0_boundserror :
    covMatrixActual 2 0 =
      .boundsError "BoundsError: attempt to access 0×0 Matrix{Float64} at index [1]" ∧
    covMatrixSpec 2 0 = .ok 0 0 := by
  decide

theorem covMatrixTotalOnZeroVars_reasonable_refuted :
    ¬ CovMatrixTotalOnZeroVarsReasonable := by
  intro h
  have hEq := h 2 0 (by decide)
  have ⟨hActual, hSpec⟩ := cov_2x0_boundserror
  rw [hActual, hSpec] at hEq
  cases hEq

theorem covMatrixTotalOnZeroVars_refuted :
    ¬ CovMatrixTotalOnZeroVars :=
  fun h => covMatrixTotalOnZeroVars_reasonable_refuted
    (covMatrixTotalOnZeroVars_weaken h)

end StatisticsCovZeroVariablesBoundsError

end JuliaLean.Proofs.Bugs.SetsStatisticsLinalg
