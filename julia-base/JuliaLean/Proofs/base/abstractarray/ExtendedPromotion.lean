import JuliaLean.base.abstractarray
import JuliaLean.base.promotion
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.abstractarray.ExtendedPromotion

open JuliaLean JuliaLean.base.abstractarray JuliaLean.base.promotion JuliaLean.Reasonable

private def promote {K : Type} {V : K → Type}
    (typeOf : Sigma V → PType) (merge : PType → PType → Result PType) :
    List (Sigma V) → Result PType
  | [] => .error (.julia (.methodError "promote_typeof"))
  | [x] => .ok (promoteTypeofOne typeOf x)
  | x :: y :: rest => promoteTypeofRest typeOf merge x y rest

private theorem promote_fold {K : Type} {V : K → Type} (typeOf : Sigma V → PType)
    (merge : PType → PType → Result PType) (x : Sigma V) (xs : List (Sigma V)) :
    promote typeOf merge (x :: xs) = xs.foldlM (fun t value => merge t (typeOf value)) (typeOf x) := by
  rcases xs with _ | ⟨y, _ | ⟨z, _ | ⟨w, more⟩⟩⟩ <;>
    simp [promote, promoteTypeofOne, promoteTypeofRest, promoteTypeofTwo,
      promoteTypeofThree, promoteTypeThree, promoteTypeofMany, List.foldlM_cons,
      List.foldlM_nil, LawfulMonad.bind_assoc, bind_pure] <;> rfl

private def Promotion {Shape : Type} (reasonable : Bool)
    (call : {X A : Type} → (X → Result PType) → (PType → Shape → X → Result A) → Shape → X → Result A) : Prop :=
  ∀ (K A : Type) (V : K → Type) (typeOf : Sigma V → PType)
    (merge : PType → PType → Result PType)
    (typed : PType → Shape → List (Sigma V) → Result A)
    (shape : Shape) (axes : List (Int × Int)) (first : Sigma V) (xs : List (Sigma V)),
    (reasonable = true → ReasonableArray axes (first :: xs).length) →
    let ty := xs.foldlM (fun t value => merge t (typeOf value)) (typeOf first)
    let actual := call (promote typeOf merge) typed shape (first :: xs)
    match ty with
    | .error e => actual = .error e
    | .ok t => actual = typed t shape (first :: xs)

private def hvcatCall {X A : Type} := @hvcatNumbers Result _ PType (List I64) X A

private def hvncatCall {Shape X A : Type}
    (promotion : X → Result PType) (typed : PType → Shape × Bool → X → Result A)
    (args : Shape × Bool) (xs : X) : Result A :=
  hvncatNumbers promotion (fun t shape rowFirst => typed t (shape, rowFirst)) args.1 args.2 xs

def hvcatProp : Prop := Promotion false (fun {X A} => @hvcatCall X A)
def hvcatRprop : Prop := Promotion true (fun {X A} => @hvcatCall X A)
def hvncatProp : Prop := Promotion false (fun {X A} => @hvncatCall (Sum I64 (List I64)) X A)
def hvncatRprop : Prop := Promotion true (fun {X A} => @hvncatCall (Sum I64 (List I64)) X A)

theorem hvcatProven : hvcatProp := by
  intro K A V typeOf merge typed shape axes first xs _
  unfold hvcatCall hvcatNumbers
  dsimp only
  rw [promote_fold]
  cases xs.foldlM (fun t value => merge t (typeOf value)) (typeOf first) <;> rfl

theorem hvncatProven : hvncatProp := by
  intro K A V typeOf merge typed shape axes first xs _
  rcases shape with ⟨shape, rowFirst⟩
  unfold hvncatCall hvncatNumbers
  dsimp only
  rw [promote_fold]
  cases xs.foldlM (fun t value => merge t (typeOf value)) (typeOf first) <;> rfl

theorem hvcatRweaken : hvcatProp → hvcatRprop := by
  intro h K A V typeOf merge typed shape axes first xs _
  exact h K A V typeOf merge typed shape axes first xs (fun impossible => Bool.noConfusion impossible)

theorem hvncatRweaken : hvncatProp → hvncatRprop := by
  intro h K A V typeOf merge typed shape axes first xs _
  exact h K A V typeOf merge typed shape axes first xs (fun impossible => Bool.noConfusion impossible)

theorem hvcatRproven : hvcatRprop := hvcatRweaken hvcatProven
theorem hvncatRproven : hvncatRprop := hvncatRweaken hvncatProven

open JuliaLean.base.abstractarray.Models1Group3 (MachineTuple TypedHvcatArrayRuntime typedNumericHvcat NativeMatrix)

private def numericHvcat {K Ref : Type} {V : K → Type}
    (runtime : TypedHvcatArrayRuntime Result PType Ref (Sigma V)) (generated : Bool)
    (typeOf : Sigma V → PType) (merge : PType → PType → Result PType)
    (rows : MachineTuple I64) (xs : MachineTuple (Sigma V)) : Result (NativeMatrix PType Ref) :=
  hvcatNumbers (fun args => promote typeOf merge args.values)
    (typedNumericHvcat runtime generated) rows xs

private def NativePromotion (reasonable : Bool) : Prop :=
  ∀ (K Ref : Type) (V : K → Type)
    (runtime : TypedHvcatArrayRuntime Result PType Ref (Sigma V)) (generated : Bool)
    (typeOf : Sigma V → PType) (merge : PType → PType → Result PType)
    (rows : MachineTuple I64) (xs : MachineTuple (Sigma V)),
    (reasonable = true → ReasonableArray [(1, xs.count.val)] xs.values.length) →
    let actual := numericHvcat runtime generated typeOf merge rows xs
    match xs.values with
    | [] => actual = .error (.julia (.methodError "promote_typeof"))
    | x :: rest =>
      match rest.foldlM (fun t v => merge t (typeOf v)) (typeOf x) with
      | .error e => actual = .error e
      | .ok t => actual = typedNumericHvcat runtime generated t rows xs

def nativeHvcatProp : Prop := NativePromotion false
def nativeHvcatRprop : Prop := NativePromotion true

theorem nativeHvcatProven : nativeHvcatProp := by
  intro K Ref V rt generated typeOf merge rows xs _
  unfold numericHvcat hvcatNumbers
  dsimp only
  cases h : xs.values with
  | nil => rfl
  | cons x rest =>
    cases hf : rest.foldlM (fun t v => merge t (typeOf v)) (typeOf x) <;>
      simp only [h, promote_fold, hf, Bind.bind, Except.bind]

theorem nativeHvcatRweaken : nativeHvcatProp → nativeHvcatRprop :=
  fun h K Ref V rt generated typeOf merge rows xs _ =>
    h K Ref V rt generated typeOf merge rows xs (fun impossible => Bool.noConfusion impossible)

theorem nativeHvcatRproven : nativeHvcatRprop := nativeHvcatRweaken nativeHvcatProven

private def entry (line fn : String) (p h rp rw rh : Lean.Name) : Registry.Entry :=
  { id := "abstractarray-extended-" ++ line, juliaFile := "base/abstractarray.jl"
    juliaFns := [fn], source := "base/abstractarray.jl:" ++ line ++ "; base/promotion.jl:402-405"
    statement := "For a nonempty numeric argument tuple, the selected type is the ordered promotion of its argument types. Failed promotion prevents typed concatenation, and success preserves every value and the supplied shape."
    status := .proven, prop := p, thm := some h
    rstatus := .proven, rprop := some rp, rweaken := some rw, rthm := some rh }

def entries : List Registry.Entry := [
  entry "2274" "hvcat(rows::Tuple{Vararg{Int}}, xs::Number...)"
    ``nativeHvcatProp ``nativeHvcatProven ``nativeHvcatRprop ``nativeHvcatRweaken ``nativeHvcatRproven,
  entry "2387" "_hvncat(dimsshape::Union{Tuple, Int}, row_first::Bool, xs::Number...)"
    ``hvncatProp ``hvncatProven ``hvncatRprop ``hvncatRweaken ``hvncatRproven]

end JuliaLean.Proofs.base.abstractarray.ExtendedPromotion
