import JuliaLean.base.bitarray
import JuliaLean.base.multidimensional
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.bitarray.ExtendedIndices

open JuliaLean JuliaLean.Reasonable JuliaLean.base.bitarray

private abbrev Heap := JuliaLean.base.array.MutableMemory U64
private abbrev Error := JuliaLean.base.array.Error

section Cartesian

private abbrev Input := Sum (Jl I64) (List I64)

private def fields : Input → List (Jl I64)
  | .inl i => [i]
  | .inr indices => indices.map Except.ok

private def flattenFields (xs : List Input) : List (Jl I64) := xs.flatMap fields

private def toIndex (i : Input) (more : List Input) : Jl BitIndex := do
  let values ← JuliaLean.base.multidimensional.cartesianVarargs
    (JuliaLean.base.multidimensional.cartesianTuple
      (JuliaLean.base.multidimensional.cartesianInner id)) (flattenFields (i :: more))
  return .cartesian values

private theorem fieldsCartesian (xs : List I64) :
    (fields (.inr xs)).mapM id = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change List.mapM id ((Except.ok x : Jl I64) :: fields (.inr xs)) = .ok (x :: xs)
    rw [List.mapM_cons, ih]
    rfl

private def coordinates : List Input → Jl (List I64)
  | [] => .ok []
  | .inl coord :: rest => do
    let coord ← coord
    return coord :: (← coordinates rest)
  | .inr coords :: rest => do
    return coords ++ (← coordinates rest)

private theorem convertFields (inputs : List Input) :
    (flattenFields inputs).mapM id = coordinates inputs := by
  induction inputs with
  | nil => rfl
  | cons input rest ih =>
    cases input with
    | inl coord =>
      rw [show flattenFields (.inl coord :: rest) = coord :: flattenFields rest from rfl]
      rw [List.mapM_cons, ih]
      rfl
    | inr coords =>
      rw [show flattenFields (.inr coords :: rest) = fields (.inr coords) ++ flattenFields rest from rfl]
      rw [List.mapM_append, fieldsCartesian, ih]
      rfl

def toIndexProp : Prop :=
  ∀ (i : Input) (more : List Input),
    toIndex i more = (coordinates (i :: more)).map BitIndex.cartesian

theorem toIndexProven : toIndexProp := by
  intro i more
  unfold toIndex JuliaLean.base.multidimensional.cartesianVarargs
    JuliaLean.base.multidimensional.cartesianTuple JuliaLean.base.multidimensional.cartesianInner
  rw [convertFields]
  cases coordinates (i :: more) <;> rfl

-- The splat and method lookup are separate runtime operations. A successful
-- built-in lookup supplies the Integer or CartesianIndex operands.
private def toIndexDispatch {V T R : Type}
    (splat : T → Jl (List V))
    (select : V → List V → Sum (Input × List Input) (Jl R))
    (represent : BitIndex → R) (head : V) (tail : T) : Jl R := do
  let rest ← splat tail
  match select head rest with
  | .inl (i, more) => return represent (← toIndex i more)
  | .inr result => result

def toIndexDispatchProp : Prop :=
  ∀ (V T R : Type) (splat : T → Jl (List V))
    (select : V → List V → Sum (Input × List Input) (Jl R))
    (represent : BitIndex → R) (head : V) (tail : T),
    let actual := toIndexDispatch splat select represent head tail
    match splat tail with
    | .error e => actual = .error e
    | .ok rest => match select head rest with
      | .inl (i, more) => actual = (coordinates (i :: more)).map (represent ∘ BitIndex.cartesian)
      | .inr result => actual = result

theorem toIndexDispatchProven : toIndexDispatchProp := by
  intro V T R splat select represent head tail
  unfold toIndexDispatch
  cases hs : splat tail with
  | error e => simp only [hs, Bind.bind, Except.bind]
  | ok rest =>
    cases hm : select head rest with
    | inr result => simp only [hs, hm, Bind.bind, Except.bind]
    | inl args =>
      obtain ⟨i, more⟩ := args
      simp only [Bind.bind, Except.bind, hs, hm]
      rw [toIndexProven i more]
      cases coordinates (i :: more) <;> rfl

end Cartesian

private def ExtremaEmpty (greatest reasonable : Bool) : Prop :=
  ∀ (N : Nat) (K : Type) (B : BitArray N) (heap : Heap)
    (keyAt : BitArray N → I64 → BitMutationM K),
    (reasonable = true →
      ReasonableArray ((bitArraySizeRanked B).map fun n => (1, n.val)) B.len.val.toNat) →
    B.len = int 0 →
    let find := if greatest then
      bitArrayFindMax JuliaLean.base.int.trailing_zeros keyAt B
    else bitArrayFindMin
      (JuliaLean.base.int.trailing_ones_Integer JuliaLean.base.int.trailing_zeros
        JuliaLean.base.int.not_int) keyAt B
    find.run heap = (.error (.argument "BitArray must be non-empty"), heap)

def findmaxProp : Prop := ExtremaEmpty true false
def findmaxRprop : Prop := ExtremaEmpty true true
def findminProp : Prop := ExtremaEmpty false false
def findminRprop : Prop := ExtremaEmpty false true

private theorem extremaEmpty (greatest reasonable : Bool) : ExtremaEmpty greatest reasonable := by
  intro N K B heap keyAt _ h
  cases greatest <;> simp only [if_false, if_true, bitArrayFindMax, bitArrayFindMin, h, BEq.refl] <;> rfl

theorem findmaxProven : findmaxProp := extremaEmpty true false
theorem findminProven : findminProp := extremaEmpty false false

private theorem extremaWeaken (greatest : Bool) : ExtremaEmpty greatest false → ExtremaEmpty greatest true :=
  fun h N K B heap keyAt _ hlen => h N K B heap keyAt (fun impossible => Bool.noConfusion impossible) hlen

theorem findmaxRweaken : findmaxProp → findmaxRprop := extremaWeaken true
theorem findminRweaken : findminProp → findminRprop := extremaWeaken false
theorem findmaxRproven : findmaxRprop := findmaxRweaken findmaxProven
theorem findminRproven : findminRprop := findminRweaken findminProven

private def vectorIndices (n : Nat) : List Nat :=
  (List.range n).map (· + 1)

private def VectorIndices (reasonable : Bool) : Prop :=
  ∀ (B : BitVector) (index : Nat),
    (reasonable = true →
      ReasonableArray [(1, B.len.val)] B.len.val.toNat) →
    (index ∈ vectorIndices B.len.val.toNat ↔ 1 ≤ index ∧ index ≤ B.len.val.toNat) ∧
    (vectorIndices B.len.val.toNat).Nodup

def vectorIndicesProp : Prop := VectorIndices false
def vectorIndicesRprop : Prop := VectorIndices true

theorem vectorIndicesProven : vectorIndicesProp := by
  intro B index _
  refine ⟨?_, ?_⟩
  · simp only [vectorIndices, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      omega
    · intro h
      exact ⟨index - 1, by omega, by omega⟩
  · rw [vectorIndices, List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact List.Pairwise.imp (fun h => by omega) List.nodup_range

theorem vectorIndicesRweaken : vectorIndicesProp → vectorIndicesRprop :=
  fun h B index _ => h B index (fun impossible => Bool.noConfusion impossible)

theorem vectorIndicesRproven : vectorIndicesRprop := vectorIndicesRweaken vectorIndicesProven

private def entry (line fn statement : String) (p h rp rw rh : Lean.Name) : Registry.Entry :=
  { id := "bitarray-extended-" ++ line, juliaFile := "base/bitarray.jl"
    juliaFns := [fn], statement, source := "base/bitarray.jl:" ++ line
    status := .proven, prop := p, thm := some h
    rstatus := .proven, rprop := some rp, rweaken := some rw, rthm := some rh }

def entries : List Registry.Entry := [
  { id := "bitarray-extended-1686", juliaFile := "base/bitarray.jl"
    juliaFns := ["_toind(i1, irest)"]
    statement := "Splatting errors prevent constructor dispatch. Built-in construction flattens every operand in order, stopping at the first failed integer conversion; a selected extension returns its own result."
    source := "base/bitarray.jl:1686; base/multidimensional.jl:76-92"
    status := .proven, prop := ``toIndexDispatchProp, thm := some ``toIndexDispatchProven },
  entry "1661-1663-values" "allindices!(I, B::BitVector)"
    "The singleton-axis broadcast supplies every one-based linear index exactly once."
    ``vectorIndicesProp ``vectorIndicesProven ``vectorIndicesRprop
    ``vectorIndicesRweaken ``vectorIndicesRproven,
  entry "1620-1631-empty" "findmax(a::BitArray)"
    "Empty BitArrays reject the maximum query before reading chunks or forming a key."
    ``findmaxProp ``findmaxProven ``findmaxRprop ``findmaxRweaken ``findmaxRproven,
  entry "1633-1648-empty" "findmin(a::BitArray)"
    "Empty BitArrays reject the minimum query before reading chunks or forming a key."
    ``findminProp ``findminProven ``findminRprop ``findminRweaken ``findminRproven]

end JuliaLean.Proofs.base.bitarray.ExtendedIndices
