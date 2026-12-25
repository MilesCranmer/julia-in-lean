import JuliaLean.base.abstractarray
import JuliaLean.base.broadcast
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.abstractarray.ExtendedBroadcast

open JuliaLean JuliaLean.base.abstractarray JuliaLean.Reasonable

private abbrev Run (H A : Type) := ExceptT ArrayError (StateM H) A
private abbrev Axis := Int × Int
private abbrev Key := List Int
private abbrev Axes := List Axis

private def keys : Axes → List Key
  | [] => [[]]
  | (lo, hi) :: rest =>
    (keys rest).flatMap fun tail =>
      (List.range (hi - lo + 1).toNat).map fun i => (lo + Int.ofNat i) :: tail

private theorem runBind {H A B : Type} (a : Run H A) (k : A → Run H B) (s : H) :
    ((a >>= k).run s) = match a.run s with
      | (.error e, after) => (.error e, after)
      | (.ok x, after) => (k x).run after := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases a s with
  | mk r after => cases r <;> rfl

private inductive Destination (D : Type) where
  | array (value : D)
  | scalar (typeName : String)

private inductive ViewMethod where
  | direct | getindex | view | masked

private structure AssignmentOps (H R D E I J Stored : Type) where
  select : R → I → ViewMethod
  direct : R → I → Run H (Destination D)
  toIndices : R → I → Run H J
  getindex : R → J → Run H (Destination D)
  view : R → J → Run H D
  masked : R → I → Run H D
  axes : D → Run H Axes
  convert : D → E → Run H Stored
  store : D → Key → Stored → Run H Unit
  combineStyles : D → Run H Unit
  extension : D → E → Axes → Option (Run H Unit)

private def dotview (rt : AssignmentOps H R D E I J S) (r : R) (i : I) :
    Run H (Destination D) := do
  match rt.select r i with
  | .direct => rt.direct r i
  | .getindex => rt.getindex r (← rt.toIndices r i)
  | .view => return .array (← rt.view r (← rt.toIndices r i))
  | .masked => return .array (← rt.masked r i)

private def writeValue (rt : AssignmentOps H R D E I J S) (dst : D) (value : E) : Key → Run H Unit :=
  fun key => do rt.store dst key (← rt.convert dst value)

private def copySingleton (rt : AssignmentOps H R D E I J S) (dst : D) (value : E)
    (axes : Axes) : Run H Unit :=
  match rt.extension dst value axes with
  | some call => call
  | none => do
    unless (← rt.axes dst) == axes do
      throw (.dimensionMismatch "destination axes do not match broadcast axes")
    (keys axes).forM (writeValue rt dst value)

private def assignTo (rt : AssignmentOps H R D E I J S) (value : E) : Destination D → Run H Unit
  | .scalar ty => throw (.julia (.argumentError s!"cannot broadcast-assign (`.=`) into a value of type {ty}"))
  | .array dest => do
    rt.combineStyles dest
    copySingleton rt dest value (← rt.axes dest)

private def assign (rt : AssignmentOps H R D E I J S) (r : R) (value : E) (i : I) : Run H R := do
  assignTo rt value (← dotview rt r i)
  return r

private def Assignment (reasonable : Bool) : Prop :=
  ∀ (H R D E I J S : Type) (rt : AssignmentOps H R D E I J S)
    (r : R) (v : E) (i : I) (s : H) (axes : Axes) (len : Nat),
    (reasonable = true → ReasonableArray axes len) →
    let actual := (assign rt r v i).run s
    match (dotview rt r i).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok dest, after) =>
      match (assignTo rt v dest).run after with
      | (.error e, final) => actual = (.error e, final)
      | (.ok (), final) => actual = (.ok r, final)

def assignmentProp : Prop := Assignment false
def assignmentRprop : Prop := Assignment true

theorem assignmentProven : assignmentProp := by
  intro H R D E I J S rt r v i s axes len _
  simp only [assign, runBind]
  cases (dotview rt r i).run s with
  | mk result after =>
    cases result with
    | error _ => rfl
    | ok dst =>
      dsimp only
      cases (assignTo rt v dst).run after with
      | mk result final => cases result <;> rfl

theorem assignmentRweaken : assignmentProp → assignmentRprop :=
  fun h H R D E I J S rt r v i s axes len _ =>
    h H R D E I J S rt r v i s axes len (fun impossible => Bool.noConfusion impossible)

theorem assignmentRproven : assignmentRprop := assignmentRweaken assignmentProven

private inductive ConvertStyle where
  | zeroDim | missing | regular

private structure ConvertOps (H T X E F D : Type) where
  style : T → X → Run H ConvertStyle
  axes : X → Run H Axes
  sample : X → Key → Run H E
  convert : T → E → Run H F
  infer : T → X → Run H T
  concrete : T → Bool
  allocate : T → Axes → Run H D
  write : D → Key → F → Run H Unit
  typeOf : F → T
  accepts : T → F → Bool
  join : T → T → Run H T
  copyPrefix : D → D → List Key → Run H Unit
  assertResult : T → D → Run H D

private def sampleConverted (rt : ConvertOps H T X E F D) (t : T) (x : X)
    (key : Key) : Run H F := do rt.convert t (← rt.sample x key)

private def copyNarrow (rt : ConvertOps H T X E F D) (t : T) (x : X) (axes : Axes)
    (dest : D) (outType : T) (done : List Key) : List Key → Run H D
  | [] => pure dest
  | k :: rest => do
    let value ← sampleConverted rt t x k
    if rt.accepts outType value then
      rt.write dest k value
      copyNarrow rt t x axes dest outType (k :: done) rest
    else
      let wider ← rt.join outType (rt.typeOf value)
      let out ← rt.allocate wider axes
      rt.copyPrefix dest out done.reverse
      rt.write out k value
      copyNarrow rt t x axes out wider (k :: done) rest

private def copyConverted (rt : ConvertOps H T X E F D) (t : T) (x : X) (axes : Axes) : Run H D := do
  let ty ← rt.infer t x
  if rt.concrete ty then
    let out ← rt.allocate ty axes
    JuliaLean.base.broadcast.Material.copyLoop (sampleConverted rt t) rt.write out x (keys axes)
  else
    match keys axes with
    | [] => rt.allocate ty axes
    | k :: rest =>
      let value ← sampleConverted rt t x k
      let first ← rt.allocate (rt.typeOf value) axes
      rt.write first k value
      rt.assertResult ty (← copyNarrow rt t x axes first (rt.typeOf value) [k] rest)

private def materialize (rt : ConvertOps H T X E F D) (t : T) (x : X)
    (style : ConvertStyle) : Run H (Sum F D) := do
  match style with
  | .zeroDim => return .inl (← sampleConverted rt t x [])
  | .missing =>
    let _ ← rt.axes x
    throw (.julia (.argumentError "broadcasting requires an assigned BroadcastStyle"))
  | .regular => return .inr (← copyConverted rt t x (← rt.axes x))

private def convertArray (rt : ConvertOps H T X E F D) (t : T) (x : X) : Run H (Sum F D) :=
  typedHvncatZeroArray (fun t x => do materialize rt t x (← rt.style t x)) t x

private def Conversion (reasonable : Bool) : Prop :=
  ∀ (H T X E F D : Type) (rt : ConvertOps H T X E F D) (t : T) (x : X) (s : H)
    (axes : Axes) (len : Nat),
    (reasonable = true → ReasonableArray axes len) →
    let actual := (convertArray rt t x).run s
    match (rt.style t x).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok .zeroDim, after) => actual = ((sampleConverted rt t x []).map Sum.inl).run after
    | (.ok .missing, after) => actual = (materialize rt t x .missing).run after
    | (.ok .regular, after) => actual = (do
        let axes ← rt.axes x
        return Sum.inr (← copyConverted rt t x axes)).run after

def conversionProp : Prop := Conversion false
def conversionRprop : Prop := Conversion true

theorem conversionProven : conversionProp := by
  intro H T X E F D rt t x s axes len _
  simp only [convertArray, typedHvncatZeroArray, runBind]
  cases (rt.style t x).run s with
  | mk result after =>
    cases result with
    | error _ => rfl
    | ok style =>
      cases style <;> (first | rfl | simp only [materialize, runBind])

theorem conversionRweaken : conversionProp → conversionRprop :=
  fun h H T X E F D rt t x s axes len _ =>
    h H T X E F D rt t x s axes len (fun impossible => Bool.noConfusion impossible)

theorem conversionRproven : conversionRprop := conversionRweaken conversionProven

def entries : List Registry.Entry := [
  { id := "abstractarray-extended-3477-broadcast", juliaFile := "base/abstractarray.jl"
    juliaFns := ["concatenate_setindex!(R, v, I...)"]
    statement := "Dispatches dotview through index normalization or the packed-mask specialization, then broadcasts the singleton tuple. Writes follow destination axes and a successful assignment returns the original destination."
    source := "base/abstractarray.jl:3477; base/broadcast.jl:928-939,1015-1031,1267,1297; base/views.jl:235-239"
    status := .proven, prop := ``assignmentProp, thm := some ``assignmentProven
    rstatus := .proven, rprop := some ``assignmentRprop, rweaken := some ``assignmentRweaken
    rthm := some ``assignmentRproven },
  { id := "abstractarray-extended-2400-broadcast", juliaFile := "base/abstractarray.jl"
    juliaFns := ["_typed_hvncat(T::Type, ::Val{0}, x::AbstractArray)"]
    statement := "The ordinary convert broadcast uses source axes, evaluates the zero-rank scalar directly, and otherwise allocates and walks column-major indices. Abstract inferred types begin at the first converted value and widen as later results require."
    source := "base/abstractarray.jl:2400; base/broadcast.jl:310-319,921,942-975,1015-1031"
    status := .proven, prop := ``conversionProp, thm := some ``conversionProven
    rstatus := .proven, rprop := some ``conversionRprop, rweaken := some ``conversionRweaken
    rthm := some ``conversionRproven }]

end JuliaLean.Proofs.base.abstractarray.ExtendedBroadcast
