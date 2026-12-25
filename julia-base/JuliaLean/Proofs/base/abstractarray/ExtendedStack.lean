import JuliaLean.base.abstractarray
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.abstractarray.ExtendedStack

open JuliaLean JuliaLean.Reasonable JuliaLean.base.abstractarray

private abbrev M (H A : Type) := ExceptT ArrayError (StateM H) A

private structure StackOps (H I X State Ty Ax Carrier Out View : Type) where
  start : I → Option State → M H (Option (X × State))
  axesOuter : I → M H (List Ax)
  axesInner : X → M H (List Ax)
  axisLength : Ax → M H I64
  oneTo : I64 → M H Ax
  axesEqual : List Ax → List Ax → Bool
  showAxes : List Ax → M H String
  ensureArray : X → M H Carrier
  similar : Carrier → Ty → List Ax → M H Out
  linearFirst : Out → M H I64
  size : X → M H I64
  copyLinear : Out → I64 → X → M H Out
  ndims : Out → M H I64
  first : Out → I64 → M H I64
  view : Out → List Unit → I64 → List Unit → M H View
  copy : View → X → M H Unit

private def repeatSteps (start : S) (step : S → M H (ForInStep S)) : M H S := do
  let mut state := start
  while true do
    match ← step state with
    | .done value => return value
    | .yield value => state := value
  return state

private def axesVectorized (rt : StackOps H I X S Ty Ax Carrier Out View) (i : I) : M H Ax := do
  let axes ← rt.axesOuter i
  match axes with
  | [a] => pure a
  | _ =>
    let n ← axes.foldlM (fun acc axis => return acc * (← rt.axisLength axis)) (int 1)
    rt.oneTo n

private def checkAxes (rt : StackOps H I X S Ty Ax Carrier Out View) (value : X) (axes : List Ax) : M H Unit := do
  unless rt.axesEqual (← rt.axesInner value) axes do
    let first ← rt.showAxes axes
    let later ← rt.showAxes (← rt.axesInner value)
    throw (.dimensionMismatch s!"stack expects uniform slices, got axes(x) == {later}, while first had {first}")

private def restForIn (start : I → Option S → M H (Option (X × S))) : ForIn (M H) (I × S) X where
  forIn it acc visit := do
    let mut acc := acc
    let mut next ← start it.1 (some it.2)
    while next.isSome do
      match next with
      | none => pure ()
      | some (x, state) =>
        match ← visit x acc with
        | .done value => return value
        | .yield value =>
          acc := value
          next ← start it.1 (some state)
    return acc

private def fillSlice (rt : StackOps H I X S Ty Ax Carrier Out View) (d : I64)
    (out : Out) (x : X) (rest : I × S) : M H Unit :=
  letI : ForIn (M H) (I × S) X := restForIn rt.start
  dimStackFill (fun n => if n < int 0 then throw (.julia (.argumentError "tuple length should be ≥ 0"))
    else pure (List.replicate n.val.toNat ())) rt.ndims rt.first rt.view rt.copy rt.axesInner
    (checkAxes rt) d out x rest

private def stackAlong (rt : StackOps H I X S Ty Ax Carrier Out View) (d : I64)
    (t s : Ty) (i : I) : M H Out :=
  dimStack
    (fun i => (rt.start i none).map (Option.map fun (x, st) => (x, (i, st))))
    (fun _ _ _ _ => emptyStack ()) rt.axesInner
    (fun d n => pure (decide (int 1 ≤ d ∧ d ≤ int n))) (fun d => toString d.val)
    (fun d n => d == int n) (fun n d => decide (int n > d)) (axesVectorized rt)
    (fun ax n => match ax[n - 1]? with
      | none => throw (.julia .boundsError)
      | some axis => pure axis)
    (fun f n => (List.range n).mapM fun k => f (k + 1)) rt.ensureArray rt.similar
    (fillSlice rt (int 1)) (fillSlice rt (int 2)) (fillSlice rt) d t s i

private def stackLast (rt : StackOps H I X S Ty Ax Carrier Out View)
    (t s : Ty) (i : I) (axes : List Ax) : M H Out :=
  typedStackColon () (fun i => rt.start i none) (fun i st => rt.start i (some st))
    (fun _ _ _ _ => emptyStack ()) rt.axesInner rt.ensureArray rt.similar rt.linearFirst rt.size
    (checkAxes rt) rt.copyLinear repeatSteps t s i axes

private def typedStack (rt : StackOps H I X S Ty Ax Carrier Out View)
    (rank : Nat) (d : I64) (t s : Ty) (i : I) : M H Out :=
  if d == int (Int.ofNat (rank + 1)) then do
    let axis ← axesVectorized rt i
    stackLast rt t s i [axis]
  else stackAlong rt d t s i

private theorem runBind {H A B : Type} (act : M H A) (next : A → M H B) (s : H) :
    ((act >>= next).run s) = match act.run s with
      | (.ok a, after) => (next a).run after
      | (.error e, after) => (.error e, after) := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases act s with
  | mk result after => cases result <;> rfl

private def Stack (reasonable : Bool) : Prop :=
  ∀ (H I X S Ty Ax Carrier Out View : Type) (rt : StackOps H I X S Ty Ax Carrier Out View)
    (rank : Nat) (d : I64) (t et : Ty) (i : I) (s : H) (observe : Ax → Int × Int),
    (reasonable = true → ∀ axes after, (rt.axesOuter i).run s = (.ok axes, after) →
      ReasonableAxes (axes.map observe)) →
    let actual := (typedStack rt rank d t et i).run s
    if d == int (Int.ofNat (rank + 1)) then
      match (axesVectorized rt i).run s with
      | (.error e, after) => actual = (.error e, after)
      | (.ok axis, ready) => actual = (stackLast rt t et i [axis]).run ready
    else actual = (stackAlong rt d t et i).run s

def stackProp : Prop := Stack false
def stackRprop : Prop := Stack true

theorem stackProven : stackProp := by
  intro H I X S Ty Ax C Out View rt rank d t et i s _ _
  by_cases h : (d == int (Int.ofNat (rank + 1))) = true
  · simp only [typedStack, if_pos h, runBind]
    cases (axesVectorized rt i).run s with
    | mk result after => cases result <;> rfl
  · simp only [typedStack, if_neg h]

theorem stackRweaken : stackProp → stackRprop :=
  fun h H I X S Ty Ax C Out View rt rank d t et i s obs _ =>
    h H I X S Ty Ax C Out View rt rank d t et i s obs
      (fun impossible => Bool.noConfusion impossible)

theorem stackRproven : stackRprop := stackRweaken stackProven

private structure IntegerOps (H D Count Out : Type) where
  equal : D → I64 → M H Bool
  greater : I64 → D → M H Bool
  inRange : D → I64 → I64 → M H Bool
  showDim : D → String
  minusOne : D → M H Count
  subtract : I64 → D → M H Count
  colons : Count → M H (List Unit)
  first : Out → D → M H I64
  val : D → M H D

private def fillInteger (rt : StackOps H I X S Ty Ax Carrier Out View)
    (ops : IntegerOps H D Count Out) (d : D) (out : Out) (x : X) (i : I) (st : S) :
    M H Unit :=
  letI : ForIn (M H) (I × S) X := restForIn rt.start
  do
    let before ← ops.colons (← ops.minusOne d)
    let after ← ops.colons (← ops.subtract (← rt.ndims out) d)
    let mut position ← ops.first out d
    rt.copy (← rt.view out before position after) x
    for y in (i, st) do
      checkAxes rt y (← rt.axesInner x)
      position := position + int 1
      rt.copy (← rt.view out before position after) y

private def stackIntegerAlong (rt : StackOps H I X S Ty Ax Carrier Out View)
    (ops : IntegerOps H D Count Out) (d : D) (t : Ty) (i : I) : M H Out := do
  let some (x, state) ← rt.start i none | emptyStack ()
  let axes ← rt.axesInner x
  let n := int (axes.length + 1)
  unless ← ops.inRange d (int 1) n do
    throw (.julia (.argumentError
      s!"cannot stack slices ndims(x) = {axes.length} along dims = {ops.showDim d}"))
  let axis ← axesVectorized rt i
  let outAxes ← (List.range axes.length.succ).mapM fun k => do
    let j := int (Int.ofNat (k + 1))
    if ← ops.equal d j then pure axis
    else
      let index := k - if ← ops.greater j d then 1 else 0
      match axes[index]? with
      | none => throw (.julia .boundsError)
      | some a => pure a
  let out ← rt.similar (← rt.ensureArray x) t outAxes
  if ← ops.equal d (int 1) then fillSlice rt (int 1) out x (i, state)
  else if ← ops.equal d (int 2) then fillSlice rt (int 2) out x (i, state)
  else fillInteger rt ops (← ops.val d) out x i state
  return out

private def chooseStack (rt : StackOps H I X S Ty Ax Carrier Out View)
    (ops : IntegerOps H D Count Out) (d : D) (t et : Ty) (i : I) (last : Bool) :
    M H Out :=
  if last then do
    let axis ← axesVectorized rt i
    stackLast rt t et i [axis]
  else stackIntegerAlong rt ops d t i

private def stackInteger (rt : StackOps H I X S Ty Ax Carrier Out View)
    (ops : IntegerOps H D Count Out) (rank : Nat) (d : D) (t et : Ty) (i : I) : M H Out :=
  typedStackShape (fun d n => ops.equal d (int (Int.ofNat n))) (axesVectorized rt) (stackLast rt)
    (fun d t _ i => stackIntegerAlong rt ops d t i) rank d t et i

private def IntegerStack (reasonable : Bool) : Prop :=
  ∀ (H I X S Ty Ax C Out View D Count : Type)
    (rt : StackOps H I X S Ty Ax C Out View) (ops : IntegerOps H D Count Out)
    (rank : Nat) (d : D) (t et : Ty) (i : I) (s : H) (observe : Ax → Int × Int),
    (reasonable = true → ∀ axes after, (rt.axesOuter i).run s = (.ok axes, after) →
      ReasonableAxes (axes.map observe)) →
    let actual := (stackInteger rt ops rank d t et i).run s
    match (ops.equal d (int (Int.ofNat (rank + 1)))).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok last, after) => actual = (chooseStack rt ops d t et i last).run after

def integerStackProp : Prop := IntegerStack false
def integerStackRprop : Prop := IntegerStack true

theorem integerStackProven : integerStackProp := by
  intro H I X S Ty Ax C Out View D Count rt ops rank d t et i s observe _
  simp only [stackInteger, typedStackShape, chooseStack, runBind]
  cases (ops.equal d (int (Int.ofNat (rank + 1)))).run s with
  | mk result after =>
    cases result with
    | error _ => rfl
    | ok last => cases last <;> rfl

theorem integerStackRweaken : integerStackProp → integerStackRprop :=
  fun h H I X S Ty Ax C Out View D Count rt ops rank d t et i s obs _ =>
    h H I X S Ty Ax C Out View D Count rt ops rank d t et i s obs
      (fun impossible => Bool.noConfusion impossible)

theorem integerStackRproven : integerStackRprop := integerStackRweaken integerStackProven

def entries : List Registry.Entry := [
  { id := "abstractarray-extended-3041-3047", juliaFile := "base/abstractarray.jl"
    juliaFns := ["_typed_stack(dims::Integer, ::Type{T}, ::Type{S}, ::HasShape{N}, A)"]
    source := "base/abstractarray.jl:3016-3036,3041-3101"
    statement := "Compares dims with the declared rank plus one before either stack path. Generic Integer membership, index comparisons, Val creation, and arithmetic retain their selected methods and effects while successful calls copy slices in iteration order."
    status := .proven, prop := ``integerStackProp, thm := some ``integerStackProven
    rstatus := .proven, rprop := some ``integerStackRprop, rweaken := some ``integerStackRweaken
    rthm := some ``integerStackRproven },
  { id := "abstractarray-extended-3041-3047-native", juliaFile := "base/abstractarray.jl"
    juliaFns := ["_typed_stack(dims::Integer, ::Type{T}, ::Type{S}, ::HasShape{N}, A)"]
    source := "base/abstractarray.jl:3016-3036,3041-3101"
    statement := "The last-dimension branch forms the vectorized axis before starting the outer iterator. Other dimensions peel the iterator first, validate the dimension, and copy its slices into successive views. Both branches retain the first failure and its effects."
    status := .proven, prop := ``stackProp, thm := some ``stackProven
    rstatus := .proven, rprop := some ``stackRprop, rweaken := some ``stackRweaken
    rthm := some ``stackRproven }]

end JuliaLean.Proofs.base.abstractarray.ExtendedStack
