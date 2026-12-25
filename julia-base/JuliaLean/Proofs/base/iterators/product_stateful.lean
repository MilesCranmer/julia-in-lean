import JuliaLean.Reasonable
import JuliaLean.base.iterators
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.iterators.StatefulProduct

open JuliaLean JuliaLean.base.iterators

structure Heap where
  values : List Int
  pending : Option (Int × Nat)

private instance : MonadExceptOf JlError (Exec JlError Heap) where
  throw := fail
  tryCatch action handler := fun heap =>
    match action heap with
    | none => none
    | some (.ok value, next) => some (.ok value, next)
    | some (.error error, next) => handler error next

def ops : StatefulOps JlError Heap Unit (List Int) (Int × Nat) Unit where
  allocate values _ pending := fun _ => some (.ok (), ⟨values, pending⟩)
  iterator _ := fun heap => some (.ok heap.values, heap)
  pending _ := fun heap => some (.ok heap.pending, heap)
  declaredCacheType _ := pure ()
  setIterator _ values := fun heap => some (.ok (), { heap with values })
  writeCacheRaw _ pending := fun heap => some (.ok (), { heap with pending })
  assertCache value _ := pure value

def runList (xs : List Int) (state : Option Nat) : Exec JlError Heap (Option (Int × Nat)) :=
  fun heap => some ((listIterator xs).run state, heap)

private def calls : ProductCalls (Exec JlError Heap) (fun _ : Unit => Unit)
    (fun _ => Int) (fun _ => Int) (fun _ => Unit) where
  run _ handle _ := iterateStateful ops (fun xs state => runList xs (some state))
    .eofError handle
  done _ handle _ := do pure (some (← isdoneStateful ops handle))
  convertStart _ _ value := pure value
  convertState _ _ value := pure value

private def factors {S : Type} : ProductTuple (fun _ : Unit => Unit) (fun _ => Int)
    (fun _ => Int) (fun _ => S) [()] := .cons () .nil

private def collectProduct {m : Type → Type} [Monad m] [MonadExceptOf JlError m]
    {S : Type} (calls : ProductCalls m (fun _ : Unit => Unit) (fun _ => Int)
      (fun _ => Int) (fun _ => S)) :
    Nat → Option (ProductStates (fun _ : Unit => Int) (fun _ => S) [()]) →
      m (List (List Int))
  | 0, _ => pure []
  | n + 1, state => do
      match ← iterateProductTyped calls factors state with
      | none => pure []
      | some (.cons value .nil, next) =>
          pure ([value] :: (← collectProduct calls n (some next)))

private def vectorCalls (xs : List Int) : ProductCalls Jl (fun _ : Unit => Unit)
    (fun _ => Int) (fun _ => Int) (fun _ => Nat) where
  run _ _ state := (listIterator xs).run state
  done _ _ _ := pure none
  convertStart _ _ value := pure value
  convertState _ _ value := pure value

/-- A one-factor product over a vector or a freshly constructed Stateful must
emit the same finite values as the underlying vector, then terminate normally.
The observation runs one step beyond the expected values to include termination
errors.
Source: base/iterators.jl:1131-1133,1205-1212,1248-1253,1566-1568,1607,1611-1624.
-/
def ProductOneFactor : Prop :=
  (∀ xs : List Int,
    collectProduct (vectorCalls xs) (xs.length + 1) none =
      .ok (xs.map fun value => [value])) ∧
  (∀ xs : List Int,
    let result : Exec JlError Heap (List (List Int)) := do
      let _ ← statefulAny ops (fun values => runList values none) () xs
      collectProduct calls (xs.length + 1) none
    ∃ heap, result ⟨[], none⟩ = some (.ok (xs.map fun value => [value]), heap))

theorem productOneFactor_refuted : ¬ ProductOneFactor := by
  intro h
  obtain ⟨heap, impossible⟩ := h.2 [1]
  exact nomatch impossible

open JuliaLean.Reasonable

def ProductOneFactorReasonable : Prop :=
  (∀ xs : List Int, ReasonableInt xs.length → (∀ x ∈ xs, ReasonableInt x) →
    collectProduct (vectorCalls xs) (xs.length + 1) none =
      .ok (xs.map fun value => [value])) ∧
  (∀ xs : List Int, ReasonableInt xs.length → (∀ x ∈ xs, ReasonableInt x) →
    let result : Exec JlError Heap (List (List Int)) := do
      let _ ← statefulAny ops (fun values => runList values none) () xs
      collectProduct calls (xs.length + 1) none
    ∃ heap, result ⟨[], none⟩ = some (.ok (xs.map fun value => [value]), heap))

theorem ProductOneFactorReasonable_weaken :
    ProductOneFactor → ProductOneFactorReasonable := by
  intro h
  apply And.intro
  · intro xs _ _
    apply h.1 xs
  · intro xs _ _
    apply h.2 xs

theorem ProductOneFactorReasonable_refuted : ¬ ProductOneFactorReasonable := by
  intro h
  obtain ⟨heap, impossible⟩ := h.2 [1] (by decide) (by decide)
  exact nomatch impossible


def entries : List JuliaLean.Registry.Entry := [
  { id := "iterators-product-stateful-complete-emission"
    juliaFile := "base/iterators.jl"
    juliaFns := ["product", "iterate(::ProductIterator)", "_pisdone", "Stateful", "iterate(::Stateful)"]
    statement := "A one-factor product over a vector or a freshly constructed mutable Stateful emits every underlying vector value as a one-tuple and then terminates normally."
    source := "base/iterators.jl:1131-1133,1205-1212,1248-1253,1566-1568,1607,1611-1624"
    status := .refuted
    prop := ``ProductOneFactor
    thm := some ``productOneFactor_refuted
    rprop := some ``JuliaLean.Proofs.base.iterators.StatefulProduct.ProductOneFactorReasonable
    rweaken := some ``JuliaLean.Proofs.base.iterators.StatefulProduct.ProductOneFactorReasonable_weaken
    rstatus := .refuted
    rthm := some ``JuliaLean.Proofs.base.iterators.StatefulProduct.ProductOneFactorReasonable_refuted
    issue := "Duplicate JuliaLang/julia#64155 (closed); search: repo:JuliaLang/julia is:issue \"product\" \"Stateful\"."
    notes := "The public Stateful{<:Any,Any}([1]) constructor reaches the empty-factor _pisdone error after emitting its value. The vector dispatch uses the Base.isdone fallback; the mutable dispatch reads the live cache. Covered by bugs/iterators-product-stateful-done.yaml." }
]

end JuliaLean.Proofs.base.iterators.StatefulProduct
