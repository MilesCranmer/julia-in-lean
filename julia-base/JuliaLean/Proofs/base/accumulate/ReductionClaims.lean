import JuliaLean.Core
import JuliaLean.Registry.Types
import JuliaLean.Proofs.base.accumulate.Contracts
import JuliaLean.Proofs.base.reduce.Refutations
import JuliaLean.Proofs.base.reduce.Generic
import JuliaLean.Proofs.base.reduce.Values
import JuliaLean.Proofs.base.accumulate.Values
import JuliaLean.Proofs.base.accumulate.Refutations
import JuliaLean.Proofs.base.reducedim.Refutations
import JuliaLean.Proofs.base.anyall.ReductionClaims
import JuliaLean.Proofs.base.abstractarray.ReductionClaims
import JuliaLean.Proofs.base.reduce.Findmax
import JuliaLean.Proofs.base.reducedim.IntegerSums
import JuliaLean.Proofs.base.reduce.Flatten
import JuliaLean.Proofs.base.reducedim.Matrix
import JuliaLean.Proofs.base.reduce.Validation
import JuliaLean.Reasonable.Array

namespace JuliaLean.Reduce

open JuliaLean.Registry
open JuliaLean.Reasonable

def CumsumAccumulateReasonable : Prop :=
  ∀ (v : List (JInt .i64)) (d : Int),
    ReasonableArray [(1, (v.length : Int))] v.length →
    (∀ x ∈ v, ReasonableJInt x) →
    ReasonableInt d →
    cumsumVecDims id (fun a b => a + b) id v d = accumulateVecDims (fun a b => a + b) id id none v d

theorem CumsumAccumulateReasonable_weaken : CumsumAccumulate → CumsumAccumulateReasonable :=
  fun h v d _ _ _ => h v d

theorem CumsumAccumulateReasonable_refuted : ¬ CumsumAccumulateReasonable := by
  intro h
  have h1 : ReasonableArray [(1, ([JInt.lit .i64 1].length : Int))] [JInt.lit .i64 1].length := by
    decide
  have h2 : ∀ x ∈ ([JInt.lit .i64 1] : List (JInt .i64)), ReasonableJInt x := by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    decide
  have := h [JInt.lit .i64 1] 0 h1 h2 (by decide)
  revert this
  decide

def entries : List Entry := [
  -- proven
  { id := "reduce-accumulate-dims-scan", juliaFile := "base/accumulate.jl"
    juliaFns := ["accumulate(op, A; dims, init)", "_accumulate!", "_accumulaten!"]
    statement := "accumulate(op, A; dims=1) scans each column and dims=2 each row like accumulate(op, slice; init); accumulate(op, v; dims=1) is accumulate(op, v)."
    source := "base/accumulate.jl:235-293 (accumulate docstring)"
    status := .proven, prop := ``AccumulateDimsScan, thm := some ``accumulateDimsScan_proven },
  { id := "reduce-cumprod-widened", juliaFile := "base/accumulate.jl"
    juliaFns := ["cumprod(v)", "mul_prod"]
    statement := "cumprod(v) of a small-integer vector holds the prefix products in Int/UInt, wrapping only there."
    source := "base/accumulate.jl:175-198 (cumprod docstring), base/reduce.jl:582-584"
    status := .proven, prop := ``CumprodWidened, thm := some ``cumprodWidened_proven },
  -- refuted
  { id := "reduce-accumulate-dims-init", juliaFile := "base/accumulate.jl"
    juliaFns := ["accumulate(op, A; dims, init)", "accumulate!(op, B, A; dims, init)"]
    statement := "accumulate(op, v; dims=d, init) with d beyond ndims(v) returns op(init, x) for every element x."
    source := "base/accumulate.jl:306-310 (accumulate! docstring: init is used to instantiate the accumulation)"
    status := .proven, prop := ``AccumulateDimsInit, thm := some ``accumulateDimsInit_proven
    issue := "none found (queries: accumulate dims init, accumulate init ignored, accumulate dims larger than ndims)"
    notes := "The target source applies init to each element when dims exceeds ndims(A); earlier versions copied A and ignored init." },
  { id := "reduce-cumsum-dims-nonpositive", juliaFile := "base/accumulate.jl"
    juliaFns := ["cumsum(v::AbstractVector; dims)", "cumsum!(out, v::AbstractVector; dims)", "_cumsum!"]
    statement := "cumsum(v; dims) equals accumulate(+, v; dims) for every dims, so dims <= 0 throws ArgumentError."
    source := "base/accumulate.jl:70-119 (cumsum docstring), 374-375 (dims must be a positive integer)"
    status := .refuted, prop := ``CumsumAccumulate, thm := some ``cumsumAccumulate_refuted
    rprop := some ``CumsumAccumulateReasonable, rweaken := some ``CumsumAccumulateReasonable_weaken,
    rstatus := .refuted, rthm := some ``CumsumAccumulateReasonable_refuted,
    issue := "none found (queries: cumsum dims=0, cumsum dims positive, cumsum dims negative, cumsum dims vector, _cumsum! dims)"
    notes := "_cumsum! does dim == 1 ? accumulate : copyto! without checking dims: cumsum([1,2,3]; dims=0) == [1,2,3] while accumulate, cumprod and cumsum of a matrix throw ArgumentError." }
]

end JuliaLean.Reduce
