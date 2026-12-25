import JuliaLean.base.bitarray
import JuliaLean.base.reducedim
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.bitarray.ExtendedSum

open JuliaLean JuliaLean.Reasonable JuliaLean.base.reducedim
open JuliaLean.base.bitarray (BitArray bitArraySizeRanked)

private def sumDims (ops : Operations) (add : ops.Operator)
    (input : BitArray N → ops.Input Bool) (b : BitArray N) (dims : ops.Region) :
    Result (ReducedResult ops.Array I64) :=
  reduce ops add (input b) dims .implicit

private def SumDims (reasonable : Bool) : Prop :=
  ∀ (N : Nat) (ops : Operations) (add : ops.Operator) (input : BitArray N → ops.Input Bool)
    (b : BitArray N) (dims : ops.Region),
    ops.isColon dims = false → ops.operatorKind add = "+" →
    ops.machineNumericType (ops.elementType (input b)) = false →
    (reasonable = true →
      ReasonableArray ((bitArraySizeRanked b).map fun d => (1, d.val)) b.len.val.toNat) →
    let actual := sumDims ops add input b dims
    let init := reducedim_init_add (β := I64) ops ops.identity add (input b) dims
    match init with
    | .error e => actual = .error e
    | .ok out => actual = (mapreducedim! (γ := Bool) ops ops.identity add out (input b)).map
        ReducedResult.array

def sumDimsProp : Prop := SumDims false
def sumDimsRprop : Prop := SumDims true

theorem sumDimsProven : sumDimsProp := by
  intro N ops add input b dims hcolon hadd hnumeric _
  simp only [sumDims, reduce, mapreduce, hcolon, Bool.false_eq_true, ite_false,
    _mapreduce_dim_dims_implicit, reducedim_init_dispatch, hadd, BEq.refl,
    Bool.or_true, hnumeric, ite_true]
  cases (reducedim_init_add (β := I64) ops ops.identity add (input b) dims) with
  | error e => rfl
  | ok out => cases mapreducedim! (γ := Bool) ops ops.identity add out (input b) <;> rfl

theorem sumDimsRweaken : sumDimsProp → sumDimsRprop :=
  fun h N ops add input b dims hc ha hn _ =>
    h N ops add input b dims hc ha hn (fun impossible => Bool.noConfusion impossible)

theorem sumDimsRproven : sumDimsRprop := sumDimsRweaken sumDimsProven

def entries : List Registry.Entry := [
  { id := "bitarray-extended-1721", juliaFile := "base/bitarray.jl"
    juliaFns := ["_sum(A::BitArray, dims)"]
    source := "base/bitarray.jl:1721; base/reducedim.jl:52-53,68-85,351-352,392"
    statement := "Non-colon dimensions use the generic addition initializer for Bool and the identity mapper. Any failure to initialize or allocate the reduced array prevents the mapping pass and returns the original error."
    status := .proven, prop := ``sumDimsProp, thm := some ``sumDimsProven
    rstatus := .proven, rprop := some ``sumDimsRprop, rweaken := some ``sumDimsRweaken
    rthm := some ``sumDimsRproven }]

end JuliaLean.Proofs.base.bitarray.ExtendedSum
