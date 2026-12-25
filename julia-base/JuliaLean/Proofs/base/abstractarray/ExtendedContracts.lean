import JuliaLean.base.abstractarray
import JuliaLean.base.boot
import JuliaLean.Proofs.base.abstractarray.ExtendedArrayEffects
import JuliaLean.Proofs.base.abstractarray.ExtendedArrayGet
import JuliaLean.Proofs.base.abstractarray.ExtendedBroadcast
import JuliaLean.Proofs.base.abstractarray.ExtendedRowDispatch
import JuliaLean.Proofs.base.abstractarray.ExtendedCollection
import JuliaLean.Proofs.base.abstractarray.ExtendedIndex
import JuliaLean.Proofs.base.abstractarray.ExtendedPromotion
import JuliaLean.Proofs.base.abstractarray.ExtendedRange
import JuliaLean.Proofs.base.abstractarray.ExtendedRank
import JuliaLean.Proofs.base.abstractarray.ExtendedStack
import JuliaLean.Proofs.base.abstractarray.ExtendedSubscriptRecursion
import JuliaLean.Proofs.base.abstractarray.ExtendedVcat
import JuliaLean.Proofs.base.tuple
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.abstractarray.ExtendedContracts

open JuliaLean JuliaLean.base.abstractarray JuliaLean.Reasonable

private def entry (line : String) (fn statement : String)
    (p h : Lean.Name) : Registry.Entry :=
  { id := "abstractarray-extended-" ++ line, juliaFile := "base/abstractarray.jl"
    juliaFns := [fn], statement, source := "base/abstractarray.jl:" ++ line
    status := .proven, prop := p, thm := some h }

private def arrayEntry (line fn statement : String)
    (p h rp rw rh : Lean.Name) : Registry.Entry :=
  { entry line fn statement p h with
    rprop := some rp, rweaken := some rw, rstatus := .proven, rthm := some rh }

section Similar

open JuliaLean.base.tuple (mapOneLong mapOneEmpty mapOneOne mapOneTwo mapOneThree mapOneGeneric mapOneRec)

private def tupleMap {A B : Type} (f : A → B) (xs : List A) : List B :=
  if 32 ≤ xs.length then mapOneLong f xs
  else match xs with
    | [] => mapOneEmpty f
    | [a] => mapOneOne f [a]
    | [a, b] => mapOneTwo f [a, b]
    | [a, b, c] => mapOneThree f [a, b, c]
    | _ => mapOneGeneric f xs.length xs

private theorem tupleMap_eq {A B : Type} (f : A → B) (xs : List A) :
    tupleMap f xs = xs.map f := by
  unfold tupleMap
  split
  · exact JuliaLean.Proofs.base.tuple.mapOneLoopFull f xs
  · have h := JuliaLean.Proofs.base.tuple.mapOneRecEq f (xs.length + 1) xs (by omega)
    simp only [mapOneRec] at h
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
    all_goals first | rfl | exact h

open JuliaLean.base.abstractarray.Models1Group1 (TypeAssertion assertType assertShapeTuple)

private inductive ShapeArgument (Shape Other : Type) where
  | native (n : Shape)
  | integer (convert : Result (TypeAssertion Shape Other))
  | axis (last : Result (Result (TypeAssertion Shape Other)))

private def shapeConversion {Shape Other : Type} :
    ShapeArgument Shape Other → Result (TypeAssertion Shape Other)
  | .native n => .ok (.accepted n)
  | .integer convert => convert
  | .axis last => last >>= id

private def shapeStage {Shape Other : Type} (allocate : I64 → Result Unit)
    (dims : List (ShapeArgument Shape Other)) : Result Unit :=
  if 32 ≤ dims.length ∧ (dims.all fun | .native _ => true | _ => false) = false
  then allocate (int dims.length) else pure ()

private def shapeKernel {Shape Other : Type} (allocate : I64 → Result Unit)
    (dims : List (ShapeArgument Shape Other)) : Result (List Shape) := do
  shapeStage allocate dims
  let values ← (tupleMap shapeConversion dims).mapM id
  assertShapeTuple values

private theorem resultMapLength {A B : Type} (f : A → Result B) (xs : List A) (ys : List B)
    (h : xs.mapM f = .ok ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil =>
    cases h
    rfl
  | cons x xs ih =>
    cases hx : f x with
    | error e => simp [List.mapM_cons, hx, Bind.bind, Except.bind] at h
    | ok y =>
      cases ht : xs.mapM f with
      | error e => simp [List.mapM_cons, hx, ht, Bind.bind, Except.bind] at h
      | ok tail =>
        simp [List.mapM_cons, hx, ht, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
        subst ys
        simp [ih tail ht]

private theorem assertion_is_map {Shape Other : Type} (xs : List (TypeAssertion Shape Other)) :
    assertShapeTuple xs = xs.mapM (fun value => (assertType value : Result Shape)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [assertShapeTuple, List.mapM_cons, ih]

private inductive SimilarRoute where
  | instanceMethod
  | abstractAxis
  | legacyAxis

private def routeSimilar {S X B : Type} (route : SimilarRoute)
    (toShape : X → Result (List S)) (finish : List S → Result B) (dims : X) : Result B :=
  match route with
  | .instanceMethod => similarLegacyOneTo toShape (fun (_ : Unit) _ => finish) () Unit dims
  | .abstractAxis => similarStorageOneTo toShape (fun _ => finish) Unit dims
  | .legacyAxis => similarStorageLegacyOneTo toShape (fun _ => finish) Unit dims

private theorem routeSimilar_eq {S X B : Type} (route : SimilarRoute)
    (toShape : X → Result (List S)) (finish : List S → Result B) (dims : X) :
    routeSimilar route toShape finish dims = (toShape dims >>= finish) := by
  cases route <;> rfl

private def DispatchShape (reasonable : Bool) : Prop :=
  ∀ (route : SimilarRoute) (Shape Other B : Type) (allocate : I64 → Result Unit)
    (finish : List Shape → Result B)
    (dims : List (ShapeArgument Shape Other)) (observe : ShapeArgument Shape Other → Int × Int),
    (reasonable = true → ReasonableAxes (dims.map observe)) →
    let actual := routeSimilar route (shapeKernel allocate) finish dims
    match shapeStage allocate dims with
    | .error e => actual = .error e
    | .ok _ =>
      match dims.mapM shapeConversion with
      | .error e => actual = .error e
      | .ok mapped =>
        match mapped.mapM (fun value => (assertType value : Result Shape)) with
        | .error e => actual = .error e
        | .ok values => values.length = dims.length ∧ actual = finish values

def shapeDispatchProp : Prop := DispatchShape false
def shapeDispatchRprop : Prop := DispatchShape true

theorem shapeDispatchProven : shapeDispatchProp := by
  intro route Shape Other B allocate finish dims observe _
  simp only [routeSimilar_eq, shapeKernel, tupleMap_eq, List.mapM_map, Function.comp_def, id,
    assertion_is_map]
  cases hs : shapeStage allocate dims with
  | error e => rfl
  | ok _ =>
    cases hm : dims.mapM shapeConversion with
    | error e => simp only [Bind.bind, Except.bind, hs, hm]
    | ok mapped =>
      cases hc : mapped.mapM (fun value => (assertType value : Result Shape)) with
      | error e => simp only [Bind.bind, Except.bind, hs, hm, hc]
      | ok values =>
        have hlen := (resultMapLength _ _ _ hm |>.trans (resultMapLength _ _ _ hc)).symm
        simpa only [Bind.bind, Except.bind, hs, hm, hc, eq_self, and_true] using hlen

theorem shapeDispatchRweaken : shapeDispatchProp → shapeDispatchRprop :=
  fun h route Shape Other B allocate finish dims observe _ =>
    h route Shape Other B allocate finish dims observe (fun impossible => Bool.noConfusion impossible)

theorem shapeDispatchRproven : shapeDispatchRprop := shapeDispatchRweaken shapeDispatchProven

end Similar

section EmptyVector

open JuliaLean.base.boot.Models2Group1

private def zeroDims : ArrayNativeDimensions :=
  ⟨[JInt.wrap .i64 0], by decide⟩

private def vector (dispatch : ArrayWrapperDispatch W L) (element : ArrayNativeElement L) :
    Result (ArrayNativeM W L (ArrayNativeAliasResult L)) :=
  .ok (arrayNativeEmptyVectorCtor dispatch element)

private def EmptyVector (which : Nat) : Prop :=
  ∀ (W L : Type) (dispatch : ArrayWrapperDispatch W L) (element : ArrayNativeElement L)
    (dim : I64),
    (match which with
    | 0 => catEmpty (vector dispatch) element dim
    | 1 => typedVcatEmpty (vector dispatch) element
    | _ => typedHcatEmpty (vector dispatch) element) =
      .ok (arrayNativeInvoke dispatch element zeroDims)

def catEmptyProp : Prop := EmptyVector 0
def typedVcatEmptyProp : Prop := EmptyVector 1
def typedHcatEmptyProp : Prop := EmptyVector 2

theorem catEmptyProven : catEmptyProp := fun _ _ _ _ _ => rfl
theorem typedVcatEmptyProven : typedVcatEmptyProp := fun _ _ _ _ _ => rfl
theorem typedHcatEmptyProven : typedHcatEmptyProp := fun _ _ _ _ _ => rfl

end EmptyVector

section Rows

private def RowOperands {X : Type} (rows : List (List X)) : List Nat × List X :=
  (rows.map List.length, rows.foldr (· ++ ·) [])

private theorem rowOperands_count {X : Type} (rows : List (List X)) :
    (RowOperands rows).1.sum = (RowOperands rows).2.length := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    change ((r :: rs).map List.length).sum = ((r :: rs).foldr (· ++ ·) []).length
    simp only [List.map_cons, List.sum_cons, List.foldr_cons, List.length_append]
    exact congrArg (r.length + ·) ih

private def rowStaging {X : Type} (reserve : I64 → Result Unit)
    (rows : List (List X)) : Result Unit :=
  if 32 ≤ rows.length then reserve (int rows.length) else pure ()

private def rowWidths {X : Type} (reserve : I64 → Result Unit)
    (rows : List (List X)) : Result (List Nat) := do
  rowStaging reserve rows
  pure (tupleMap List.length rows)

private def HvcatRows (typed reasonable : Bool) : Prop :=
  ∀ (X A Ty : Type) (t : Ty) (hvcat : Ty → List Nat → List X → Result A)
    (reserve : I64 → Result Unit) (rows : List (List X)),
    (reasonable = true → ∀ row ∈ rows, ReasonableArray [(1, row.length)] row.length) →
    let inputs := RowOperands rows
    inputs.1.sum = inputs.2.length ∧
      let actual := if typed then typedHvcatRows (rowWidths reserve)
          (fun rs => pure rs.flatten) hvcat t rows
        else hvcatRows (rowWidths reserve) (fun rs => pure rs.flatten) (hvcat t) rows
      match rowStaging reserve rows with
      | .error e => actual = .error e
      | .ok () => actual = hvcat t inputs.1 inputs.2

private theorem flatten_foldr {X : Type} (rows : List (List X)) :
    rows.flatten = rows.foldr (· ++ ·) [] := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp [List.flatten_cons, List.foldr_cons, ih]

private theorem hvcatRowsCore (typed reasonable : Bool) : HvcatRows typed reasonable := by
  intro X A Ty t hvcat reserve rows _
  refine ⟨rowOperands_count rows, ?_⟩
  have flat : rows.flatten = (RowOperands rows).2 := flatten_foldr rows
  cases typed <;> cases h : rowStaging reserve rows <;>
    simp [typedHvcatRows, hvcatRows, rowWidths, h, tupleMap_eq, Bind.bind, Except.bind,
      Pure.pure, Except.pure, flat, RowOperands]

def hvcatRowsProp : Prop := HvcatRows false false
def hvcatRowsRprop : Prop := HvcatRows false true
def typedHvcatRowsProp : Prop := HvcatRows true false
def typedHvcatRowsRprop : Prop := HvcatRows true true

theorem hvcatRowsProven : hvcatRowsProp := hvcatRowsCore false false
theorem typedHvcatRowsProven : typedHvcatRowsProp := hvcatRowsCore true false

private theorem hvcatRowsWeaken (typed : Bool) : HvcatRows typed false → HvcatRows typed true := by
  intro h X A Ty t cat reserve rows _
  exact h X A Ty t cat reserve rows (fun impossible => Bool.noConfusion impossible)

theorem hvcatRowsRweaken : hvcatRowsProp → hvcatRowsRprop := hvcatRowsWeaken false
theorem typedHvcatRowsRweaken : typedHvcatRowsProp → typedHvcatRowsRprop := hvcatRowsWeaken true
theorem hvcatRowsRproven : hvcatRowsRprop := hvcatRowsRweaken hvcatRowsProven
theorem typedHvcatRowsRproven : typedHvcatRowsRprop := typedHvcatRowsRweaken typedHvcatRowsProven

end Rows

def entries : List Registry.Entry :=
  ExtendedArrayEffects.entries ++ ExtendedArrayGet.entries ++ ExtendedBroadcast.entries ++
    ExtendedCollection.entries ++ (ExtendedIndex.entries.map fun e =>
      if e.id == "abstractarray-extended-3222-3227" then
        { e with id := "abstractarray-extended-3222-3227-native-int" }
      else e) ++
    ExtendedPromotion.entries ++ ExtendedRange.entries ++ ExtendedRank.entries ++
    ExtendedRowDispatch.entries ++ ExtendedStack.entries ++ ExtendedSubscriptRecursion.entries ++
    ExtendedVcat.entries ++ [
  arrayEntry "832" "similar(a::AbstractArray, ::Type{T}, dims::Tuple{Union{Integer, OneTo}, Vararg{Union{Integer, OneTo}}})"
    "Mixed dimension conversion retains rank. Staging, conversion and the tuple type assertion must succeed before similar receives the converted dimensions."
    ``shapeDispatchProp ``shapeDispatchProven ``shapeDispatchRprop ``shapeDispatchRweaken ``shapeDispatchRproven,
  arrayEntry "870" "similar(::Type{T}, shape::Tuple{Union{Integer, AbstractOneTo}, Vararg{Union{Integer, AbstractOneTo}}})"
    "AbstractOneTo endpoint dispatch can fail before native allocation. Successful tuple conversion retains every axis in order and preserves rank."
    ``shapeDispatchProp ``shapeDispatchProven ``shapeDispatchRprop ``shapeDispatchRweaken ``shapeDispatchRproven,
  arrayEntry "872" "similar(::Type{T}, shape::Tuple{Union{Integer, OneTo}, Vararg{Union{Integer, OneTo}}})"
    "The legacy OneTo method forwards a rank-preserving shape only after the dimension tuple passes its type assertion."
    ``shapeDispatchProp ``shapeDispatchProven ``shapeDispatchRprop ``shapeDispatchRweaken ``shapeDispatchRproven,
  entry "1697" "_cat(catdim::Int)"
    "The empty path chooses rank-one native zero-length allocation independently of catdim."
    ``catEmptyProp ``catEmptyProven,
  entry "1699" "typed_vcat(::Type{T})"
    "The empty path invokes the rank-one native allocation with zero length and the original element type."
    ``typedVcatEmptyProp ``typedVcatEmptyProven,
  entry "1700" "typed_hcat(::Type{T})"
    "The empty horizontal path selects the rank-one allocator, with zero length and the original element type."
    ``typedHcatEmptyProp ``typedHcatEmptyProven,
  arrayEntry "2194" "hvcat_rows(rows::Tuple...)"
    "Splatting preserves each row and every operand in order. If the width tuple requires staging and allocation fails, concatenation does not run."
    ``hvcatRowsProp ``hvcatRowsProven ``hvcatRowsRprop ``hvcatRowsRweaken ``hvcatRowsRproven,
  arrayEntry "2195" "typed_hvcat_rows(T::Type, rows::Tuple...)"
    "Typed splatting preserves the target type, ordered row widths and every element; a width-staging allocation failure prevents concatenation."
    ``typedHvcatRowsProp ``typedHvcatRowsProven ``typedHvcatRowsRprop ``typedHvcatRowsRweaken ``typedHvcatRowsRproven]

end JuliaLean.Proofs.base.abstractarray.ExtendedContracts
