import JuliaLean.base.bitarray
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.bitarray.ExtendedExtrema

open JuliaLean JuliaLean.Reasonable JuliaLean.base.bitarray
open JuliaLean.base.array (mutableLength mutableGet)

private abbrev Heap := JuliaLean.base.array.MutableMemory U64
private abbrev Error := JuliaLean.base.array.Error

private def coordinates : List I64 → I64 → Except Error (List I64)
  | [], _ => .ok []
  | [_], i => .ok [i + int 1]
  | n :: m :: rest, i => do
    let q ← match JInt.div i n with
      | .ok q => pure q
      | .error _ => throw .divide
    let r ← match JInt.remInt i n with
      | .ok r => pure r
      | .error _ => throw .divide
    return (r + int 1) :: (← coordinates (m :: rest) q)

private def keyAt (b : BitArray N) (i : I64) : BitMutationM BitIndex :=
  if N = 1 then pure (.scalar i)
  else match coordinates (bitArraySizeRanked b) (i - int 1) with
    | .ok key => pure (.cartesian key)
    | .error e => throw e

private def trailingOnes (x : U64) : I64 :=
  JuliaLean.base.int.trailing_ones_Integer JuliaLean.base.int.trailing_zeros JuliaLean.base.int.not_int x

private def extreme (maximum : Bool) (b : BitArray N) : BitMutationM (Bool × BitIndex) :=
  if maximum then bitArrayFindMax JuliaLean.base.int.trailing_zeros keyAt b
  else bitArrayFindMin trailingOnes keyAt b

private def Extrema (maximum reasonable : Bool) : Prop :=
  ∀ (N : Nat) (b : BitArray N) (s : Heap),
    (reasonable = true → ReasonableArray ((bitArraySizeRanked b).map fun d => (1, d.val)) b.len.val.toNat) →
    (b.len = int 0 → (extreme maximum b).run s = (.error (.argument "BitArray must be non-empty"), s)) ∧
    (N = 1 → ∀ i, (keyAt b i).run s = (.ok (.scalar i), s)) ∧
    (N ≠ 1 → ∀ i, (keyAt b i).run s =
      ((coordinates (bitArraySizeRanked b) (i - int 1)).map BitIndex.cartesian, s)) ∧
    (b.len ≠ int 0 → ∀ e after, (mutableLength b.chunks : BitMutationM I64).run s = (.error e, after) →
      (extreme maximum b).run s = (.error e, after))

private theorem runBind {A B : Type} (a : BitMutationM A) (k : A → BitMutationM B)
    (s : Heap) : ((a >>= k).run s) = match a.run s with
      | (.ok x, after) => (k x).run after
      | (.error e, after) => (.error e, after) := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases a s with
  | mk result after => cases result <;> rfl

private theorem notEqual (a b : I64) (h : a ≠ b) : (a == b) = false := by
  cases he : (a == b)
  · rfl
  · exact (h (eq_of_beq he)).elim

private theorem proveExtrema (maximum : Bool) : Extrema maximum false := by
  intro N b s _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    cases maximum <;> simp only [extreme, Bool.false_eq_true, ite_false, ite_true,
      bitArrayFindMin, bitArrayFindMax, h, BEq.refl] <;> rfl
  · intro h i
    simp only [keyAt, if_pos h]
    rfl
  · intro h i
    simp only [keyAt, if_neg h]
    cases coordinates (bitArraySizeRanked b) (i - int 1) <;> rfl
  · intro hn e after h
    cases maximum <;> simp only [extreme, Bool.false_eq_true, ite_false, ite_true,
      bitArrayFindMin, bitArrayFindMax, notEqual _ _ hn, runBind, h]

def findMaxProp : Prop := Extrema true false
def findMaxRprop : Prop := Extrema true true
def findMinProp : Prop := Extrema false false
def findMinRprop : Prop := Extrema false true

theorem findMaxProven : findMaxProp := proveExtrema true
theorem findMinProven : findMinProp := proveExtrema false

private theorem weaken (maximum : Bool) : Extrema maximum false → Extrema maximum true :=
  fun h N b s _ => h N b s (fun impossible => Bool.noConfusion impossible)

theorem findMaxRweaken : findMaxProp → findMaxRprop := weaken true
theorem findMinRweaken : findMinProp → findMinRprop := weaken false
theorem findMaxRproven : findMaxRprop := findMaxRweaken findMaxProven
theorem findMinRproven : findMinRprop := findMinRweaken findMinProven

private def entry (line fn statement : String) (p h rp rw rh : Lean.Name) : Registry.Entry :=
  { id := "bitarray-extended-" ++ line, juliaFile := "base/bitarray.jl", juliaFns := [fn]
    source := "base/bitarray.jl:" ++ line ++ "; base/abstractarray.jl:169-170,1403-1418,3217-3232"
    statement, status := .proven, prop := p, thm := some h
    rstatus := .proven, rprop := some rp, rweaken := some rw, rthm := some rh }

def entries : List Registry.Entry := [
  entry "1620-1631" "findmax(a::BitArray)"
    "The native packed scan rejects empty input and preserves chunk access errors. Unchecked keys are scalar for vectors and use column-major coordinates at other ranks."
    ``findMaxProp ``findMaxProven ``findMaxRprop ``findMaxRweaken ``findMaxRproven,
  entry "1633-1648" "findmin(a::BitArray)"
    "The trailing-ones scan uses native final-word masking and rejects empty input before accessing storage. Returned keys use rank-selected scalar or Cartesian indexing."
    ``findMinProp ``findMinProven ``findMinRprop ``findMinRweaken ``findMinRproven]

end JuliaLean.Proofs.base.bitarray.ExtendedExtrema
