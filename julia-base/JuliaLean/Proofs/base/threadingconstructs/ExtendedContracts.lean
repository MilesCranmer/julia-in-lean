import JuliaLean.base.threadingconstructs
import JuliaLean.Registry.Types
import JuliaLean.Reasonable.Array

namespace JuliaLean.Proofs.base.threadingconstructs.ExtendedContracts

open JuliaLean.ConcurrencyCov.Threads JuliaLean.ConcurrencyCov.FaithfulThreads JuliaLean.Registry
open JuliaLean.Reasonable (ReasonableArray ReasonableInt)

private def WorkerAt {A B : Type} (items : Items A) (body : A → B) (test : A → Bool)
    (emit : A → List B) (workers tid : Nat) (order : List Nat) : Prop :=
  let slots := (fastWorkerM items body workers).elems
  let assigned := (runTids workers).flatMap (taskRange items.elems.length workers)
  slots.length = items.elems.length ∧
  (∀ i : Nat, i < items.elems.length → i ∈ assigned →
    slots[i]? = some ((items.elems[i]?).map body)) ∧
  (greedyWorkerM items false (fun _ => true) (fun a => [body a]) true order).elems =
    (order.filterMap fun i => items.elems[i]?).map body ∧
  (greedyComprehensionWorkerM items false test emit false order).elems =
    ((order.filterMap fun i => items.elems[i]?).filter test).flatMap emit ∧
  defaultFuncWorkerM items (fun _ => true) (fun a => [body a]) workers tid =
    ((taskRange items.elems.length workers tid).filterMap fun i => items.elems[i]?).map body ∧
  defaultComprehensionWorkerM items test emit workers tid =
    (((taskRange items.elems.length workers tid).filterMap fun i => items.elems[i]?).filter test).flatMap emit

def WorkerResults : Prop := ∀ {A B : Type} (items : Items A) (body : A → B) test emit n tid order,
  WorkerAt items body test emit n tid order

def WorkerResultsReasonable : Prop := ∀ {A B : Type} (items : Items A) (body : A → B) test emit
    (n tid : Nat) order,
  ReasonableArray (items.shape.map fun d => (1, Int.ofNat d)) items.elems.length →
  ReasonableInt n → ReasonableInt tid → WorkerAt items body test emit n tid order

private theorem foldWorker {A B : Type} (read : Nat → Option A) (test : A → Bool) (emit : A → List B)
    (is : List Nat) (acc : List B) :
    is.foldl (fun buf i => match read i with
      | some x => if test x then addExpr buf (emit x) else buf
      | none => buf) acc = acc ++ ((is.filterMap read).filter test).flatMap emit := by
  induction is generalizing acc with
  | nil => simp
  | cons i is ih =>
    simp only [List.foldl_cons]
    cases hr : read i with
    | none => simp [hr, ih]
    | some a =>
      have hadd : addExpr acc (emit a) = acc ++ emit a := rfl
      cases ht : test a <;> simp [hr, ht, ih, hadd, List.append_assoc]

private theorem greedyWorker {A B : Type} (read : Nat → Option A) (test : A → Bool) (emit : A → List B)
    (is : List Nat) :
    is.flatMap (fun i => match read i with | some a => if test a then emit a else [] | none => []) =
      ((is.filterMap read).filter test).flatMap emit := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    cases hr : read i with
    | none => simp [hr, ih]
    | some a => cases ht : test a <;> simp [hr, ht, ih]

private theorem singleton_map {A B : Type} (xs : List A) (f : A → B) :
    xs.flatMap (fun x => [f x]) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

private theorem filterAll {A : Type} (xs : List A) : xs.filter (fun _ => true) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

private theorem slotAt {A B : Type} (xs : List A) (body : A → B) (written : List Nat)
    (i : Nat) (hi : i < xs.length) (ha : i ∈ written) :
    ((List.range xs.length).map fun j => if j ∈ written then xs[j]?.map body else none)[i]? =
      some (xs[i]?.map body) := by
  simp [hi, ha]

private theorem fastSlots {A B : Type} (items : Items A) (body : A → B) (n : Nat) :
    (fastWorkerM items body n).elems.length = items.elems.length := by
  simp only [fastWorkerM, fastRun, List.length_map, List.length_range]

private theorem fastSlot {A B : Type} (items : Items A) (body : A → B) (n i : Nat)
    (hi : i < items.elems.length) (ha : i ∈ (runTids n).flatMap (taskRange items.elems.length n)) :
    (fastWorkerM items body n).elems[i]? = some ((items.elems[i]?).map body) :=
  slotAt items.elems body ((runTids n).flatMap (taskRange items.elems.length n)) i hi ha

private theorem greedyAll {A B : Type} (items : Items A) (body : A → B) (order : List Nat) :
    (greedyWorkerM items false (fun _ => true) (fun a => [body a]) true order).elems =
      (order.filterMap fun i => items.elems[i]?).map body := by
  unfold greedyWorkerM greedyRun
  have h := greedyWorker (fun i => items.elems[i]?) (fun _ => true) (fun a => [body a]) order
  simp only [filterAll, singleton_map, ite_true] at h
  simp only [ite_true]
  refine Eq.trans ?_ h
  apply congrArg (fun f => order.flatMap f)
  funext i
  cases items.elems[i]? <;> rfl

private theorem defaultFiltered {A B : Type} (items : Items A) (test : A → Bool)
    (emit : A → List B) (n tid : Nat) :
    defaultComprehensionWorkerM items test emit n tid =
      (((taskRange items.elems.length n tid).filterMap fun i => items.elems[i]?).filter test).flatMap emit := by
  let indices := taskRange items.elems.length n tid
  let read : Nat → Option A := fun i => items.elems[i]?
  calc
    _ = indices.foldl (fun buf i => match read i with
        | some x => if test x then addExpr buf (emit x) else buf
        | none => buf) [] := rfl
    _ = [] ++ ((indices.filterMap read).filter test).flatMap emit :=
      foldWorker read test emit indices []
    _ = _ := List.nil_append _

private theorem allResults {A B : Type} (xs : List A) (body : A → B) :
    (xs.filter (fun _ => true)).flatMap (fun a => [body a]) = xs.map body := by
  rw [filterAll, singleton_map]

private theorem defaultAll {A B : Type} (items : Items A) (body : A → B) (n tid : Nat) :
    defaultFuncWorkerM items (fun _ => true) (fun a => [body a]) n tid =
      ((taskRange items.elems.length n tid).filterMap fun i => items.elems[i]?).map body :=
  (defaultFiltered items (fun _ => true) (fun a => [body a]) n tid).trans (allResults _ body)

theorem workerResults_proven : WorkerResults := by
  intro A B items body test emit n tid order
  exact ⟨fastSlots items body n, fastSlot items body n, greedyAll items body order,
    greedyWorker (fun i => items.elems[i]?) test emit order,
    defaultAll items body n tid, defaultFiltered items test emit n tid⟩

theorem workerResults_weaken : WorkerResults → WorkerResultsReasonable := by
  intro h A B a b p f n tid o _ _ _
  exact h a b p f n tid o

theorem workerResults_reasonable : WorkerResultsReasonable := workerResults_weaken workerResults_proven

def entries : List Entry := [
  { id := "threadingconstructs-worker-input-and-result-order", juliaFile := "base/threadingconstructs.jl",
    juliaFns := ["threadsfor_fun"], source := "base/threadingconstructs.jl:410-417,434-439,467-474,517-524,547-558",
    statement := "The indexed worker writes its assigned slots. Greedy and default workers act on items in take or assigned-index order, filter before evaluating the body, and keep flattened results in that order.",
    status := .proven, prop := ``WorkerResults, thm := some ``workerResults_proven,
    rprop := some ``WorkerResultsReasonable, rstatus := .proven,
    rweaken := some ``workerResults_weaken, rthm := some ``workerResults_reasonable }
]

end JuliaLean.Proofs.base.threadingconstructs.ExtendedContracts
