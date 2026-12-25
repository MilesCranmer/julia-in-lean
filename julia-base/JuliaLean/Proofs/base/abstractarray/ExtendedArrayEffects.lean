import JuliaLean.base.abstractarray
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.abstractarray.ExtendedArrayEffects

open JuliaLean JuliaLean.base.abstractarray JuliaLean.Reasonable

private def entry (line fn statement : String) (p h rp rw rh : Lean.Name) : Registry.Entry :=
  { id := "abstractarray-extended-" ++ line, juliaFile := "base/abstractarray.jl"
    juliaFns := [fn], statement, source := "base/abstractarray.jl:" ++ line
    status := .proven, prop := p, thm := some h
    rstatus := .proven, rprop := some rp, rweaken := some rw, rthm := some rh }

private abbrev Axis := Int × Int

private def flattened (axes : List Axis) : Axis :=
  match axes with
  | [ax] => ax
  | _ => (1, ((axes.map fun (first, last) => int (max 0 (last - first + 1))).foldl (· * ·) (int 1)).val)

private def Stack (reasonable : Bool) : Prop :=
  ∀ (X Ty A : Type) (a : X) (t s : Ty) (rank : Nat) (d : Int)
    (axes : X → List Axis)
    (stack : Ty → Ty → X → List Axis → Result A)
    (dimStack : Int → Ty → Ty → X → Result A),
    (reasonable = true → ReasonableAxes (axes a)) →
    let actual := typedStackShape (fun k n => .ok (decide (k = (n : Int))))
      (fun a => .ok (flattened (axes a))) stack dimStack rank d t s a
    (d = (rank : Int) + 1 → actual = stack t s a [flattened (axes a)]) ∧
    (d ≠ (rank : Int) + 1 → actual = dimStack d t s a)

def stackProp : Prop := Stack false
def stackRprop : Prop := Stack true

theorem stackProven : stackProp := by
  intro X Ty A a t s rank d axes stack dimStack _
  refine ⟨?_, ?_⟩ <;> intro h <;>
    simp [typedStackShape, h, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem stackRweaken : stackProp → stackRprop :=
  fun h X Ty A a t s rank d axes stack dimStack _ =>
    h X Ty A a t s rank d axes stack dimStack (fun impossible => Bool.noConfusion impossible)

theorem stackRproven : stackRprop := stackRweaken stackProven

private def writeCells {V E : Type} (write : V → I64 → E → Result Unit)
    (slice : V) (value : E) (cells : List I64) : Result Unit :=
  cells.foldlM (fun _ j => write slice j value) ()

private def assign {R E I V : Type} (view : R → I → Result V)
    (positions : V → Result (List I64)) (write : V → I64 → E → Result Unit)
    (r : R) (v : E) (i : I) : Result R :=
  concatenateSetScalar view (fun slice values => do
    let value ← tupleGet values (int 1)
    let cells ← positions slice
    writeCells write slice value cells) r v i

private def Assignment (reasonable : Bool) : Prop :=
  ∀ (R E I V : Type) (view : R → I → Result V)
    (positions : V → Result (List I64)) (write : V → I64 → E → Result Unit)
    (axes : R → List Axis) (r : R) (v : E) (i : I),
    (reasonable = true → ReasonableAxes (axes r)) →
    (∀ e, view r i = .error e → assign view positions write r v i = .error e) ∧
    (∀ slice e, view r i = .ok slice → positions slice = .error e →
      assign view positions write r v i = .error e) ∧
    (∀ result, assign view positions write r v i = .ok result → result = r)

def assignmentProp : Prop := Assignment false
def assignmentRprop : Prop := Assignment true

theorem assignmentProven : assignmentProp := by
  intro R E I V view positions write axes r v i _
  have hfirst : tupleGet [v] (int 1) = .ok v := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    simp [assign, concatenateSetScalar, he, Bind.bind, Except.bind]
  · intro slice e hv hp
    simp [assign, concatenateSetScalar, hfirst, hv, hp, Bind.bind, Except.bind]
  · intro result h
    unfold assign concatenateSetScalar at h
    cases hv : view r i with
    | error e => simp [hv, Bind.bind, Except.bind] at h
    | ok slice =>
      simp only [hv, hfirst, Bind.bind, Except.bind] at h
      cases hp : positions slice with
      | error e => simp [hp] at h
      | ok cells =>
        simp only [hp] at h
        cases hw : writeCells write slice v cells with
        | error e => simp [hw, Bind.bind, Except.bind] at h
        | ok x =>
          simp [hw, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
          exact h.symm

theorem assignmentRweaken : assignmentProp → assignmentRprop :=
  fun h R E I V view positions write axes r v i _ =>
    h R E I V view positions write axes r v i (fun impossible => Bool.noConfusion impossible)

theorem assignmentRproven : assignmentRprop := assignmentRweaken assignmentProven

private abbrev AssignM (S : Type) := ExceptT ArrayError (StateM S)

-- The destination view is evaluated before building the identity broadcast.
private def assignScalar {S R E I V Broadcast Output : Type}
    (dotview : R → I → AssignM S V)
    (broadcasted : (E → E) → (E × Unit) → AssignM S Broadcast)
    (materialize : V → Broadcast → AssignM S Output) (r : R) (v : E) (i : I) :
    AssignM S R := do
  let view ← dotview r i
  let plan ← broadcasted id (v, ())
  let _ ← materialize view plan
  return r

private theorem runAssignBind {S A B : Type} (act : AssignM S A)
    (next : A → AssignM S B) (s : S) :
    ((act >>= next).run s) = match act.run s with
      | (.ok a, after) => (next a).run after
      | (.error e, after) => (.error e, after) := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases act s with
  | mk result after => cases result <;> rfl

private def ScalarDispatch (reasonable : Bool) : Prop :=
  ∀ (S R E I V B O : Type) (dotview : R → I → AssignM S V)
    (broadcasted : (E → E) → (E × Unit) → AssignM S B)
    (materialize : V → B → AssignM S O) (axes : R → List Axis) (len : R → Nat)
    (r : R) (v : E) (i : I) (s : S),
    (reasonable = true → ReasonableArray (axes r) (len r)) →
    let actual := (assignScalar dotview broadcasted materialize r v i).run s
    match (dotview r i).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok view, after) =>
      match (broadcasted id (v, ())).run after with
      | (.error e, final) => actual = (.error e, final)
      | (.ok plan, ready) =>
        match (materialize view plan).run ready with
        | (.error e, final) => actual = (.error e, final)
        | (.ok _, final) => actual = (.ok r, final)

def scalarDispatchProp : Prop := ScalarDispatch false
def scalarDispatchRprop : Prop := ScalarDispatch true

theorem scalarDispatchProven : scalarDispatchProp := by
  intro S R E I V B O view broadcast materialize axes len r v i s _
  simp only [assignScalar, runAssignBind]
  split <;> simp_all only
  split <;> simp_all only
  split <;> simp_all only
  all_goals rfl

theorem scalarDispatchRweaken : scalarDispatchProp → scalarDispatchRprop :=
  fun h S R E I V B O view broadcast materialize axes len r v i s _ =>
    h S R E I V B O view broadcast materialize axes len r v i s
      (fun impossible => Bool.noConfusion impossible)

theorem scalarDispatchRproven : scalarDispatchRprop :=
  scalarDispatchRweaken scalarDispatchProven

private def convertElements {T E F : Type} (convert : T → E → Result F)
    (t : T) (input : List Axis × List E) : Result (List Axis × List F) := do
  return (input.1, ← input.2.mapM (convert t))

private def ConvertedShape (reasonable : Bool) : Prop :=
  ∀ (T E F : Type) (convert : T → E → Result F)
    (t : T) (axes : List Axis) (xs : List E),
    (reasonable = true → ReasonableArray axes xs.length) →
    (∀ ys, typedHvncatZeroArray (convertElements convert) t (axes, xs) = .ok ys →
      ys.1 = axes ∧ ys.2.length = xs.length) ∧
    (∀ x rest e, xs = x :: rest → convert t x = .error e →
      typedHvncatZeroArray (convertElements convert) t (axes, xs) = .error e)

def convertedShapeProp : Prop := ConvertedShape false
def convertedShapeRprop : Prop := ConvertedShape true

private theorem mapMLength {E F : Type} (f : E → Result F) (xs : List E) (ys : List F)
    (h : xs.mapM f = .ok ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    change (Except.ok [] : Result (List F)) = .ok ys at h
    cases h
    rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : f x with
    | error e => simp [hx, Bind.bind, Except.bind] at h
    | ok y =>
      cases hr : xs.mapM f with
      | error e => simp [hx, hr, Bind.bind, Except.bind] at h
      | ok tail =>
        simp [hx, hr, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
        subst ys
        simp [ih tail hr]

theorem convertedShapeProven : convertedShapeProp := by
  intro T E F convert t axes xs _
  refine ⟨?_, ?_⟩
  · intro ys h
    cases hmap : xs.mapM (convert t) with
    | error e => simp [typedHvncatZeroArray, convertElements, hmap, Bind.bind, Except.bind] at h
    | ok ys' =>
      simp [typedHvncatZeroArray, convertElements, hmap, Bind.bind, Except.bind,
        Pure.pure, Except.pure] at h
      subst ys
      exact ⟨rfl, mapMLength (convert t) xs ys' hmap⟩
  · intro x rest error hxs h
    subst xs
    simp [typedHvncatZeroArray, convertElements, List.mapM_cons, h, Bind.bind, Except.bind]

theorem convertedShapeRweaken : convertedShapeProp → convertedShapeRprop :=
  fun h T E F convert t axes xs _ => h T E F convert t axes xs
    (fun impossible => Bool.noConfusion impossible)

theorem convertedShapeRproven : convertedShapeRprop := convertedShapeRweaken convertedShapeProven

def entries : List Registry.Entry := [
  entry "2400-dense-conversion" "_typed_hvncat(T::Type, ::Val{0}, x::AbstractArray)"
    "Dense elementwise conversion retains input axes and cardinality and stops at the first failed conversion."
    ``convertedShapeProp ``convertedShapeProven ``convertedShapeRprop
    ``convertedShapeRweaken ``convertedShapeRproven,
  entry "3041-3047-routing" "_typed_stack(dims::Integer, ::Type{T}, ::Type{S}, ::HasShape{N}, A)"
    "When dims is one above the slice rank, stack uses a single vectorized iterator axis. Otherwise only the dimension-specific entry runs."
    ``stackProp ``stackProven ``stackRprop ``stackRweaken ``stackRproven,
  entry "3477" "concatenate_setindex!(R, v, I...)"
    "The destination view precedes broadcast setup for the singleton tuple. Materialization receives that view and plan. Failures retain their effects, and success returns the original destination."
    ``scalarDispatchProp ``scalarDispatchProven ``scalarDispatchRprop
    ``scalarDispatchRweaken ``scalarDispatchRproven,
  entry "3477-scalar-write" "concatenate_setindex!(R, v, I...)"
    "After obtaining a view, assigns the same singleton value to each selected cell, propagates view failures, and returns the original destination on success."
    ``assignmentProp ``assignmentProven ``assignmentRprop ``assignmentRweaken ``assignmentRproven]

end JuliaLean.Proofs.base.abstractarray.ExtendedArrayEffects
