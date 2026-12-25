import JuliaLean.base.abstractarray
import JuliaLean.base.array
import JuliaLean.base.checked
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.abstractarray.ExtendedRank

open JuliaLean JuliaLean.base.abstractarray JuliaLean.Reasonable

private def maxRank {X : Type} (rank : X → Result I64) (xs : List X) : Result I64 := do
  match ← xs.mapM rank with
  | [] => throw (.julia (.argumentError "reducing over an empty collection is not allowed; consider supplying `init` to the reducer"))
  | a :: as => return as.foldl (fun x y => if x.val < y.val then y else x) a

private def count (n : Nat) (rank : I64) : Nat :=
  (int (max rank.val (n : Int)) - int (n : Int)).val.toNat

private def result {A D : Type} (dims : List D) (pad : Result D)
    (r : Result I64) (next : List D → Result A) : Result A :=
  match r with
  | .error e => .error e
  | .ok n => match pad with
    | .error e => .error e
    | .ok d => next (dims ++ List.replicate (count dims.length n) d)

private def dimsCall {X A Ty : Type} (rank : X → Result I64)
    (typed : Ty → List I64 → Bool → List X → Result A)
    (t : Ty) (dims : List I64) (rowFirst : Bool) (xs : List X) : Result A :=
  typedHvncatMixedDims rank maxRank (fun n => pure (List.replicate n.val.toNat (int 1)))
    typed t dims rowFirst xs

private def last {D : Type} (ds : List D) : Result D :=
  match ds.getLast? with
  | none => .error (.julia .boundsError)
  | some x => .ok x

private def shapeCall {X A Ty : Type} (rank : X → Result I64)
    (typed : Ty → List (List I64) → Bool → List X → Result A)
    (t : Ty) (shape : List (List I64)) (rowFirst : Bool) (xs : List X) : Result A :=
  typedHvncatMixedShape rank maxRank last (fun d n => pure (List.replicate n.val.toNat d))
    typed t shape rowFirst xs

private def DimsPadding (reasonable : Bool) : Prop :=
  ∀ (X A Ty : Type) (rank : X → Result I64) (axes : X → List (Int × Int))
    (typed : Ty → List I64 → Bool → List X → Result A)
    (t : Ty) (dims : List I64) (rowFirst : Bool) (xs : List X),
    (reasonable = true → ∀ x ∈ xs, ReasonableAxes (axes x)) →
    dimsCall rank typed t dims rowFirst xs =
      result dims (.ok (int 1)) (maxRank rank xs) (fun ds => typed t ds rowFirst xs)

private def ShapePadding (reasonable : Bool) : Prop :=
  ∀ (X A Ty : Type) (rank : X → Result I64) (axes : X → List (Int × Int))
    (typed : Ty → List (List I64) → Bool → List X → Result A)
    (t : Ty) (shape : List (List I64)) (rowFirst : Bool) (xs : List X),
    (reasonable = true → ∀ x ∈ xs, ReasonableAxes (axes x)) →
    shapeCall rank typed t shape rowFirst xs =
      result shape (last shape) (maxRank rank xs) (fun ds => typed t ds rowFirst xs)

def dimsProp : Prop := DimsPadding false
def dimsRprop : Prop := DimsPadding true
def shapeProp : Prop := ShapePadding false
def shapeRprop : Prop := ShapePadding true

theorem dimsProven : dimsProp := by
  intro X A Ty rank axes typed t dims rowFirst xs _
  cases h : maxRank rank xs <;>
    simp [dimsCall, typedHvncatMixedDims, result, h, count, Bind.bind, Except.bind,
      Pure.pure, Except.pure]

theorem shapeProven : shapeProp := by
  intro X A Ty rank axes typed t shape rowFirst xs _
  cases h : maxRank rank xs <;> cases hend : last shape <;>
    simp [shapeCall, typedHvncatMixedShape, result, h, hend, count, Bind.bind, Except.bind,
      Pure.pure, Except.pure]

theorem dimsRweaken : dimsProp → dimsRprop := by
  intro h X A Ty rank axes typed t dims rowFirst xs _
  exact h X A Ty rank axes typed t dims rowFirst xs (fun impossible => Bool.noConfusion impossible)

theorem shapeRweaken : shapeProp → shapeRprop := by
  intro h X A Ty rank axes typed t shape rowFirst xs _
  exact h X A Ty rank axes typed t shape rowFirst xs (fun impossible => Bool.noConfusion impossible)

theorem dimsRproven : dimsRprop := dimsRweaken dimsProven
theorem shapeRproven : shapeRprop := shapeRweaken shapeProven

abbrev Run (H A : Type) := ExceptT ArrayError (StateM H) A

structure CatRuntime (H Ty A X E Scratch : Type) where
  isArray : X → Bool
  rank : X → Run H I64
  length : X → Run H I64
  size : X → I64 → Run H I64
  values : X → Run H (List E)
  alloc : X → Ty → List I64 → Run H A
  destSize : A → Run H (List I64)
  newScratch : I64 → I64 → Run H Scratch
  scratchLength : Scratch → Run H I64
  get : Scratch → I64 → Run H I64
  set : Scratch → I64 → I64 → Run H Unit
  collectShape : List (List I64) → Run H (List (List I64))
  writeBlock : A → List I64 → List I64 → X → Run H Unit
  writeElement : A → I64 → E → Run H Unit
  writeScalar : A → List I64 → X → Run H Unit

private def nativeRange (start stop : I64) : Run H (List I64) :=
  pure (JuliaLean.base.array.intRange start stop)

private def nativeTuple (f : I64 → Run H A) (n : Nat) : Run H (List A) :=
  (List.range n).mapM fun k => f (int (Int.ofNat k + 1))

private def lift (call : Result A) : Run H A :=
  match call with
  | .ok value => pure value
  | .error e => throw e

private def catRank (rt : CatRuntime H Ty A X E V) (x : X) : Run H I64 :=
  if rt.isArray x then rt.rank x else pure (int 0)

private def catLength (rt : CatRuntime H Ty A X E V) (x : X) : Run H I64 :=
  if rt.isArray x then rt.length x else pure (int 1)

private def catSize (rt : CatRuntime H Ty A X E V) (x : X) (d : I64) : Run H I64 :=
  if rt.isArray x then rt.size x d else pure (int 1)

private def maximumRank (f : X → Run H I64) (xs : List X) : Run H I64 := do
  match ← xs.mapM f with
  | [] => throw (.julia (.argumentError "reducing over an empty collection is not allowed; consider supplying `init` to the reducer"))
  | n :: ns => pure (ns.foldl (fun a b => if a.val < b.val then b else a) n)

private def dimensionProduct (ds : List I64) : Run H I64 :=
  match ds with
  | [] => pure (int 1)
  | [d] => pure d
  | _ =>
    let (n, invalid) := JuliaLean.base.array.checkedMulDims ds
    if invalid then throw (.julia (.argumentError "invalid Array dimensions"))
    else pure n

private def scratchZeros (rt : CatRuntime H Ty A X E V) (v : V) : Run H Unit := do
  for k in (← nativeRange (int 1) (← rt.scratchLength v)) do
    rt.set v k (int 0)

private def scratchAnyZero (rt : CatRuntime H Ty A X E V) (v : V) : Run H Bool := do
  for k in (← nativeRange (int 1) (← rt.scratchLength v)) do
    if (← rt.get v k) == int 0 then return true
  return false

private def fillMixed (rt : CatRuntime H Ty A X E V) (a : A)
    (v w : V) (d1 d2 : I64) (xs : List X) : Run H Unit := do
  let rank := (← rt.destSize a).length
  hvncatFillArrays rt.scratchLength rt.destSize
    (fun ds => pure ((ds.scanl (· * ·) (int 1)).drop 1))
    rt.get rt.set nativeRange nativeTuple pure rt.isArray
    (fun x => return (← catLength rt x) == int 0) (catLength rt) (catSize rt)
    (fun a d => return (← rt.destSize a).getD (d.val.toNat - 1) (int 1))
    (hvncatCalcIndex rt.get (fun ds d => lift (tupleGet ds d)) nativeRange)
    rt.values rt.writeBlock rt.writeElement rt.writeScalar rank a v w d1 d2 xs

private def checkedAdd (a b : I64) : Run H I64 :=
  lift ((JuliaLean.base.checked.checkedAddBits a b).mapError ArrayError.julia)

private def tupleIndices (xs : List X) : Run H (List I64) :=
  nativeRange (int 1) (int (Int.ofNat xs.length))

private def shapeKernel (rt : CatRuntime H Ty A X E V)
    (t : Ty) (shape : List (List I64)) (rowFirst : Bool) (xs : List X) : Run H A :=
  typedHvncatShape rt.collectShape (fun ds => lift (last ds))
    (fun ds d => lift (tupleGet ds d)) (fun ds d => lift (tupleGet ds d)) nativeRange
    tupleIndices (fun xs i => lift (tupleGet xs i)) (catRank rt) (catSize rt) (catLength rt)
    rt.newScratch (rt.newScratch (int 0)) (rt.newScratch (int 1))
    rt.get rt.set checkedAdd (fun n => pure (if n.val < 0 then -n else n))
    nativeTuple dimensionProduct (scratchAnyZero rt) rt.alloc (fillMixed rt) t shape rowFirst xs

private def dimsKernel (rt : CatRuntime H Ty A X E V)
    (t : Ty) (dims : List I64) (rowFirst : Bool) (xs : List X) : Run H A :=
  typedHvncatDims nativeRange
    (fun a b => lift ((JInt.div a b).mapError ArrayError.julia))
    (fun ds d => lift (tupleGet ds d))
    (fun ds => pure (((ds.zipIdx).find? fun (d, _) => d.val > 1).map
      (fun (_, i) => int (Int.ofNat i + 1))))
    (fun n => rt.newScratch (int 0) (int (Int.ofNat n))) rt.get rt.set
    tupleIndices (fun xs i => lift (tupleGet xs i)) (catSize rt) (catLength rt)
    checkedAdd nativeTuple dimensionProduct rt.alloc (scratchZeros rt) (fillMixed rt)
    t dims rowFirst xs

private def padding (value : D) (n : I64) : Run H (List D) :=
  if n.val < 0 then throw (.julia (.argumentError "tuple length should be ≥ 0"))
  else pure (List.replicate n.val.toNat value)

def linkedDims (rt : CatRuntime H Ty A X E V)
    (t : Ty) (dims : List I64) (rowFirst : Bool) (xs : List X) : Run H A :=
  typedHvncatMixedDims (catRank rt) maximumRank (padding (int 1)) (dimsKernel rt)
    t dims rowFirst xs

def linkedShape (rt : CatRuntime H Ty A X E V)
    (t : Ty) (shape : List (List I64)) (rowFirst : Bool) (xs : List X) : Run H A :=
  typedHvncatMixedShape (catRank rt) maximumRank (fun ds => lift (last ds))
    padding (shapeKernel rt) t shape rowFirst xs

private theorem runBind {H A B : Type} (act : Run H A) (k : A → Run H B) (s : H) :
    ((act >>= k).run s) = match act.run s with
      | (.error e, after) => (.error e, after)
      | (.ok x, after) => (k x).run after := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases act s with
  | mk result after => cases result <;> rfl

private def LinkedRanks (reasonable : Bool) : Prop :=
  ∀ (H Ty A X E V : Type) (rt : CatRuntime H Ty A X E V) (t : Ty)
    (dims : List I64) (shape : List (List I64)) (rowFirst : Bool) (xs : List X)
    (axes : X → List (Int × Int)) (len : X → Nat) (s : H),
    (reasonable = true → ∀ x ∈ xs, rt.isArray x = true →
      ReasonableArray (axes x) (len x)) →
    let d := (linkedDims rt t dims rowFirst xs).run s
    let sh := (linkedShape rt t shape rowFirst xs).run s
    match (maximumRank (catRank rt) xs).run s with
    | (.error e, after) => d = (.error e, after) ∧ sh = (.error e, after)
    | (.ok n, after) =>
      let pad (k : Nat) := int (max n.val (Int.ofNat k)) - int (Int.ofNat k)
      d = (do dimsKernel rt t (dims ++ (← padding (int 1) (pad dims.length))) rowFirst xs).run after ∧
      sh = (do
        let final ← lift (last shape)
        shapeKernel rt t (shape ++ (← padding final (pad shape.length))) rowFirst xs).run after

def linkedRanksProp : Prop := LinkedRanks false
def linkedRanksRprop : Prop := LinkedRanks true

theorem linkedRanksProven : linkedRanksProp := by
  intro H Ty A X E V rt t ds shape rf xs axes len s _
  simp only [linkedDims, typedHvncatMixedDims, linkedShape, typedHvncatMixedShape, runBind]
  cases (maximumRank (catRank rt) xs).run s with
  | mk ranked after => cases ranked <;> exact ⟨rfl, rfl⟩

theorem linkedRanksRweaken : linkedRanksProp → linkedRanksRprop :=
  fun h H Ty A X E V rt t ds shape rf xs axes len s _ =>
    h H Ty A X E V rt t ds shape rf xs axes len s (fun impossible => Bool.noConfusion impossible)

theorem linkedRanksRproven : linkedRanksRprop := linkedRanksRweaken linkedRanksProven

def entries : List Registry.Entry := [
  { id := "abstractarray-extended-2629-2738-linked", juliaFile := "base/abstractarray.jl"
    juliaFns := ["_typed_hvncat(T::Type, dims::NTuple{N,Int}, row_first::Bool, as...)",
      "_typed_hvncat(T::Type, shape::NTuple{N,Tuple}, row_first::Bool, as...)"]
    statement := "Both rank-padding overloads retain the first rank-query failure. On success they call the selected shape validation and assembly loops, including checked dimension arithmetic, scratch state, and ordered writes."
    source := "base/abstractarray.jl:2629-2727,2738-2863", status := .proven, prop := ``linkedRanksProp
    thm := some ``linkedRanksProven, rprop := some ``linkedRanksRprop, rweaken := some ``linkedRanksRweaken
    rstatus := .proven, rthm := some ``linkedRanksRproven },
  { id := "abstractarray-extended-2629-2633", juliaFile := "base/abstractarray.jl"
    juliaFns := ["_typed_hvncat(T::Type, dims::NTuple{N,Int}, row_first::Bool, as...)"]
    statement := "Orders rank queries before allocation, retains any rank-query failure, and pads dimensions with ones before dispatching with the original type, operands and order flag."
    source := "base/abstractarray.jl:2629-2633", status := .proven, prop := ``dimsProp
    thm := some ``dimsProven, rprop := some ``dimsRprop, rweaken := some ``dimsRweaken
    rstatus := .proven, rthm := some ``dimsRproven },
  { id := "abstractarray-extended-2738-2742", juliaFile := "base/abstractarray.jl"
    juliaFns := ["_typed_hvncat(T::Type, shape::NTuple{N,Tuple}, row_first::Bool, as...)"]
    statement := "Queries operand ranks before reading the final shape level. The padded shape replicates the final level without changing the requested type or traversal order."
    source := "base/abstractarray.jl:2738-2742", status := .proven, prop := ``shapeProp
    thm := some ``shapeProven, rprop := some ``shapeRprop, rweaken := some ``shapeRweaken
    rstatus := .proven, rthm := some ``shapeRproven }]

end JuliaLean.Proofs.base.abstractarray.ExtendedRank
