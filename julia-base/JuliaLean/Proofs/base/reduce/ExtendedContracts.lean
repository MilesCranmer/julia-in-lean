import JuliaLean.base.reduce
import JuliaLean.Registry.Types
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.reduce.ExtendedContracts

open JuliaLean.ReduceCov.ReduceRows JuliaLean.Registry
open JuliaLean.Reasonable (ReasonableInt)

private def ReverseAt {A : Type} (xs : List A) : Prop :=
  let ordered := m207 List.reverse (fun xs => xs.foldl (fun acc a => a :: acc) []) xs
  ordered.reverse = xs ∧ ordered.length = xs.length

def ReverseTuple : Prop := ∀ {A : Type} (xs : List A), ReverseAt xs
def ReverseTupleReasonable : Prop := ∀ {A : Type} (xs : List A), ReasonableInt xs.length → ReverseAt xs

private theorem foldl_reverse {A : Type} (xs acc : List A) :
    xs.foldl (fun acc a => a :: acc) acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons a xs ih => simp [ih, List.reverse_cons, List.append_assoc]

theorem reverseTuple_proven : ReverseTuple := by
  intro A xs
  unfold ReverseAt m207
  by_cases h : xs.length ≤ 32 <;> simp [h, foldl_reverse]

theorem reverseTuple_weaken : ReverseTuple → ReverseTupleReasonable := by
  intro h A xs _
  exact h xs

theorem reverseTuple_reasonable : ReverseTupleReasonable := reverseTuple_weaken reverseTuple_proven

def entries : List Entry := [
  { id := "reduce-reverse-tuple-iteration-order", juliaFile := "base/reduce.jl",
    juliaFns := ["_reverse_iter(::Union{Tuple,NamedTuple})"], source := "base/reduce.jl:207",
    statement := "The small tuple and reverse-iterator paths both preserve each value and traverse the tuple in reverse order.",
    status := .proven, prop := ``ReverseTuple, thm := some ``reverseTuple_proven,
    rprop := some ``ReverseTupleReasonable, rstatus := .proven,
    rweaken := some ``reverseTuple_weaken, rthm := some ``reverseTuple_reasonable }
]

end JuliaLean.Proofs.base.reduce.ExtendedContracts
