import JuliaLean.Proofs.base.reshapedarray
import JuliaLean.Registry.Types
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.reshapedarray.LegacyRuntime
open JuliaLean JuliaLean.base.reshapedarray JuliaLean.Registry
open JuliaLean.Proofs.base.reshapedarray

def ReshapeBangUpdatesDimensionsReasonable : Prop :=
  ∀ {T Ref : Type} {N : Nat} (array : ArrayValue T N Ref) (dims : Vector I64 N) (n : I64),
    (∀ d ∈ array.dims.toList, JuliaLean.Reasonable.ReasonableJInt d) →
    (∀ d ∈ dims.toList, JuliaLean.Reasonable.ReasonableJInt d) →
    JuliaLean.Reasonable.ReasonableJInt n →
    Layer2.checkedArrayDimensions dims = .ok n → Layer2.arrayHeaderLength array = .ok n →
    reshapeBangArrayRun array dims = .ok (.ok array) dims

theorem ReshapeBangUpdatesDimensionsReasonable_weaken :
    ReshapeBangUpdatesDimensions → ReshapeBangUpdatesDimensionsReasonable := by
  intro h T Ref N array dims n _ _ _
  exact h array dims n

theorem ReshapeBangUpdatesDimensionsReasonable_refuted :
    ¬ ReshapeBangUpdatesDimensionsReasonable := by
  intro h
  let four := JInt.lit .i64 4
  let dims := Vector.replicate 1 four
  let a : ArrayValue I64 1 Unit := ⟨(), dims⟩
  have checked : Layer2.checkedArrayDimensions dims = .ok four := rfl
  have length : Layer2.arrayHeaderLength a = .ok four := rfl
  have reasonable : ∀ d ∈ dims.toList, JuliaLean.Reasonable.ReasonableJInt d := by
    intro d hd
    simp [dims] at hd
    subst d
    decide
  have bad := h a dims four reasonable reasonable (by decide) checked length
  rw [reshape_bang_matched_count_field_error a dims four checked length] at bad
  cases bad


def entries : List Entry := [
  { id := "multidimcov-reshape-bang-field", juliaFile := "base/reshapedarray.jl"
    juliaFns := ["reshape!(a::Array{T,N}, dims::NTuple{N,Int}) where {T,N}"]
    statement := "reshape!(a, dims) with the same rank and element count returns the identical array after updating its dimensions."
    source := "base/reshapedarray.jl:55-62; base/boot.jl:78-81; src/builtins.c: get_checked_fieldindex and jl_f_setfield @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .refuted, prop := ``JuliaLean.Proofs.base.reshapedarray.ReshapeBangUpdatesDimensions
    thm := some ``JuliaLean.Proofs.base.reshapedarray.reshape_bang_updates_dimensions_refuted
    rprop := some ``ReshapeBangUpdatesDimensionsReasonable
    rweaken := some ``ReshapeBangUpdatesDimensionsReasonable_weaken
    rstatus := .refuted
    rthm := some ``ReshapeBangUpdatesDimensionsReasonable_refuted
    issue := "none found"
    notes := "The four-element rank-one case passes both count checks, then throws FieldError on :dims. The Array header has :ref and :size, and the exception leaves its shape unchanged." }
]

end JuliaLean.Proofs.base.reshapedarray.LegacyRuntime
