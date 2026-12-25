import JuliaLean.base.array
import JuliaLean.Reasonable
import JuliaLean.src.genericmemory_c
import JuliaLean.Proofs.base.dict
import JuliaLean.base.operators
import JuliaLean.base.int
import JuliaLean.base.number
import JuliaLean.base.abstractarray
import JuliaLean.Registry.Types
import JuliaLean.Proofs.base.range
import JuliaLean.Proofs.base.int
import JuliaLean.base.float
import JuliaLean.base.cmem
import JuliaLean.Proofs.base.cmem
import JuliaLean.base.pointer
import JuliaLean.base.set
import JuliaLean.Proofs.base.set
import JuliaLean.base.multidimensional
import JuliaLean.base.indices
import JuliaLean.base.essentials
import JuliaLean.Proofs.base.array.common.convert
import JuliaLean.Proofs.base.array.common.copy

attribute [local instance] JuliaLean.Proofs.base.array.layoutAllocationProjection
attribute [local instance] JuliaLean.Proofs.base.array.nativeAllocationProjection
attribute [local instance] JuliaLean.Proofs.base.array.layoutFunctionAllocationProjection
attribute [local instance] JuliaLean.Proofs.base.array.nativeFunctionAllocationProjection

open JuliaLean.src.genericmemory_c (DictLayout unsetCell boxedDictLayout)
open JuliaLean.Proofs.base.array (unsetClears expectedUnset unsetCell_result int64RuntimeLayout)
namespace JuliaLean.Proofs.base.array.Completion
open JuliaLean JuliaLean.base.array
open JuliaLean.Registry

/-- Colon reversal discovers firstindex then lastindex, passing the original
array and those exact endpoints to the selected reversing method. -/
def ReverseColonArguments : Prop :=
  ∀ (A : Type) (a : A) (first last : I)
    (initial : List Nat × List (A × I × I)),
    (reverseColon (m := StateM (List Nat × List (A × I × I)))
      (fun _ => do modify (fun s => (s.1 ++ [0], s.2)); pure first)
      (fun _ => do modify (fun s => (s.1 ++ [1], s.2)); pure last)
      (fun a s n => do modify (fun w => (w.1 ++ [2], w.2 ++ [(a, s, n)])); pure a)
      a).run initial =
        (a, (initial.1 ++ [0, 1, 2], initial.2 ++ [(a, first, last)]))

/-- A singleton dimension tuple preserves its integer unchanged. -/
def ReverseTupleArguments : Prop :=
  ∀ (A Z : Type) (a : A) (dim : Z) (initial : List (A × Z)),
    (reverseTupleDim (m := StateM (List (A × Z)))
      (fun a n => do modify (· ++ [(a, n)]); pure a) a (dim, ())).run initial =
        (a, initial ++ [(a, dim)])
end JuliaLean.Proofs.base.array.Completion


open JuliaLean.src.genericmemory_c (DictLayout unsetCell boxedDictLayout)
open JuliaLean.Proofs.base.array (unsetClears expectedUnset unsetCell_result int64RuntimeLayout)
namespace JuliaLean.Proofs.base.array

open JuliaLean JuliaLean.base.array JuliaLean.Reasonable

private theorem openBatch_reverseColon_run
    (A : Type) (a : A) (first last : I)
    (initial : List Nat × List (A × I × I)) :
    (reverseColon (m := StateM (List Nat × List (A × I × I)))
      (fun _ => do modify (fun s => (s.1 ++ [0], s.2)); pure first)
      (fun _ => do modify (fun s => (s.1 ++ [1], s.2)); pure last)
      (fun a s n => do modify (fun w => (w.1 ++ [2], w.2 ++ [(a, s, n)])); pure a)
      a).run initial =
        (a, (initial.1 ++ [0, 1, 2], initial.2 ++ [(a, first, last)])) := by
  change (a, (((initial.1 ++ [0]) ++ [1]) ++ [2],
    initial.2 ++ [(a, first, last)])) = _
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem openBatch_reverseTuple_run
    (A Z : Type) (a : A) (dim : Z) (initial : List (A × Z)) :
    (reverseTupleDim (m := StateM (List (A × Z)))
      (fun a n => do modify (· ++ [(a, n)]); pure a) a (dim, ())).run initial =
        (a, initial ++ [(a, dim)]) := by
  rfl

end JuliaLean.Proofs.base.array

namespace JuliaLean.Proofs.base.array.Completion
open JuliaLean JuliaLean.base.array JuliaLean.Reasonable

/-- The concrete indices and trace counts are reasonable; opaque payloads are unchanged. -/
def ReverseColonArgumentsReasonable : Prop :=
  ∀ (A : Type) (a : A) (first last : I)
    (initial : List Nat × List (A × I × I)),
    ReasonableJInt first → ReasonableJInt last →
    ReasonableInt (initial.1.length : Int) → ReasonableInt (initial.2.length : Int) →
    (∀ n ∈ initial.1, ReasonableInt (n : Int)) →
    (∀ item ∈ initial.2, ReasonableJInt item.2.1 ∧ ReasonableJInt item.2.2) →
    (reverseColon (m := StateM (List Nat × List (A × I × I)))
      (fun _ => do modify (fun s => (s.1 ++ [0], s.2)); pure first)
      (fun _ => do modify (fun s => (s.1 ++ [1], s.2)); pure last)
      (fun a s n => do modify (fun w => (w.1 ++ [2], w.2 ++ [(a, s, n)])); pure a)
      a).run initial =
        (a, (initial.1 ++ [0, 1, 2], initial.2 ++ [(a, first, last)]))

theorem ReverseColonArgumentsReasonable_weaken :
    ReverseColonArguments → ReverseColonArgumentsReasonable := by
  intro h A a first last initial _ _ _ _ _ _
  apply h A a first last initial

theorem ReverseColonArgumentsReasonable_proven : ReverseColonArgumentsReasonable := by
  intro A a first last initial _ _ _ _ _ _
  apply openBatch_reverseColon_run A a first last initial

theorem ReverseColonArguments_proven : ReverseColonArguments := by
  intro A a first last initial
  apply openBatch_reverseColon_run A a first last initial

/-- `Z` has no numerical interpretation in the forwarding statement. -/
def ReverseTupleArgumentsReasonable : Prop :=
  ∀ (A Z : Type) (a : A) (dim : Z) (initial : List (A × Z)),
    ReasonableInt (initial.length : Int) →
    (reverseTupleDim (m := StateM (List (A × Z)))
      (fun a n => do modify (· ++ [(a, n)]); pure a) a (dim, ())).run initial =
        (a, initial ++ [(a, dim)])

theorem ReverseTupleArgumentsReasonable_weaken :
    ReverseTupleArguments → ReverseTupleArgumentsReasonable := by
  intro h A Z a dim initial _
  apply h A Z a dim initial

theorem ReverseTupleArgumentsReasonable_proven : ReverseTupleArgumentsReasonable := by
  intro A Z a dim initial _
  apply openBatch_reverseTuple_run A Z a dim initial

theorem ReverseTupleArguments_proven : ReverseTupleArguments := by
  intro A Z a dim initial
  apply openBatch_reverseTuple_run A Z a dim initial

end JuliaLean.Proofs.base.array.Completion

namespace JuliaLean.Proofs.base.array
def entriesArith1 : List JuliaLean.Registry.Entry := [
{ id := "array-reverse-colon-arguments", juliaFile := "base/array.jl",
  juliaFns := ["$_f(A::AbstractVector, ::Colon)"],
  statement := "Colon reversal discovers firstindex then lastindex, passing the original array and those exact endpoints to the selected reversing method.",
  source := "base/array.jl:2267-2267", status := .proven,
  prop := ``JuliaLean.Proofs.base.array.Completion.ReverseColonArguments, thm := some ``JuliaLean.Proofs.base.array.Completion.ReverseColonArguments_proven,
    rprop := some ``JuliaLean.Proofs.base.array.Completion.ReverseColonArgumentsReasonable, rweaken := some ``JuliaLean.Proofs.base.array.Completion.ReverseColonArgumentsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.array.Completion.ReverseColonArgumentsReasonable_proven,
  notes := "User-selected methods remain explicit operations at the original call sites. No callee correctness law is assumed." },
{ id := "array-reverse-tuple-arguments", juliaFile := "base/array.jl",
  juliaFns := ["$_f(A::AbstractVector, dim::Tuple{Integer})"],
  statement := "A singleton dimension tuple preserves its integer unchanged.",
  source := "base/array.jl:2268-2268", status := .proven,
  prop := ``JuliaLean.Proofs.base.array.Completion.ReverseTupleArguments, thm := some ``JuliaLean.Proofs.base.array.Completion.ReverseTupleArguments_proven,
    rprop := some ``JuliaLean.Proofs.base.array.Completion.ReverseTupleArgumentsReasonable, rweaken := some ``JuliaLean.Proofs.base.array.Completion.ReverseTupleArgumentsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.array.Completion.ReverseTupleArgumentsReasonable_proven,
  notes := "User-selected methods remain explicit operations at the original call sites. No callee correctness law is assumed." }
]
end JuliaLean.Proofs.base.array

