import JuliaLean.base.abstractarray
import JuliaLean.base.array
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.abstractarray.ExtendedVcat

open JuliaLean JuliaLean.Reasonable JuliaLean.base.abstractarray

private def nativeLengths (len : A → Result I64) (vectors : List A) : Result (List I64) :=
  vectors.mapM len

private def nativeSum (values : List I64) : Result I64 :=
  .ok (values.foldl (· + ·) (int 0))

private def firstSimilar (similar : A → Ty → I64 → Result B)
    (vectors : List A) (t : Ty) (size : I64) : Result B := do
  let first ← tupleGet vectors (int 1)
  similar first t size

private def fill {A B : Type} (len : A → Result I64)
    (set : B → I64 × I64 → A → Result Unit) (dest : B) (vectors : List A) : Result B :=
  typedVcatFill (fun vs => .ok (int vs.length))
    (fun first last => .ok (JuliaLean.base.array.intRange first last))
    tupleGet len (fun first last => .ok (first, last)) set dest vectors

private def cat {A B Ty : Type} (len : A → Result I64)
    (similar : A → Ty → I64 → Result B) (set : B → I64 × I64 → A → Result Unit)
    (t : Ty) (vectors : List A) : Result B :=
  typedVcatVectors len nativeLengths nativeSum (firstSimilar similar) (fill len set) t vectors

private def TypedVcat (reasonable : Bool) : Prop :=
  ∀ (A B Ty : Type) (len : A → Result I64) (axes : A → List (Int × Int))
    (similar : A → Ty → I64 → Result B) (set : B → I64 × I64 → A → Result Unit)
    (t : Ty) (vectors : List A),
    (reasonable = true → ∀ a ∈ vectors, ReasonableAxes (axes a)) →
    (vectors = [] → cat len similar set t vectors = .error (.julia .boundsError)) ∧
    (∀ lengths, nativeLengths len vectors = .ok lengths →
      ∀ first rest, vectors = first :: rest →
      cat len similar set t vectors =
        similar first t (lengths.foldl (· + ·) (int 0)) >>= fun dest =>
          fill len set dest vectors)

def typedVcatProp : Prop := TypedVcat false
def typedVcatRprop : Prop := TypedVcat true

theorem typedVcatProven : typedVcatProp := by
  intro A B Ty len axes similar set t vectors _
  refine ⟨?_, ?_⟩
  · intro h
    subst vectors
    rfl
  · intro lengths hlen first rest hvec
    subst vectors
    have hfirst : tupleGet (first :: rest) (int 1) = .ok first := rfl
    simp [cat, typedVcatVectors, hlen, nativeSum, firstSimilar, hfirst,
      Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem typedVcatRweaken : typedVcatProp → typedVcatRprop :=
  fun h A B Ty len axes similar set t vs _ => h A B Ty len axes similar set t vs
    (fun impossible => Bool.noConfusion impossible)

theorem typedVcatRproven : typedVcatRprop := typedVcatRweaken typedVcatProven

open JuliaLean.base.abstractarray.Models2Group6
  (VcatFillOps VcatFillInput VcatFillItem RuntimeValue typedVcatFillConverted)

private abbrev Run (H A : Type) := ExceptT ArrayError (StateM H) A

private structure VcatRuntime (H C E Other L NotInt B S Ty Mapped : Type) where
  fill : VcatFillOps (Run H) C E Other L NotInt B S
  reserve : I64 → Run H Unit
  mapVector : (VcatFillItem E Other → Run H (RuntimeValue L)) → C → Run H Mapped
  sumVector : Mapped → Run H (RuntimeValue L)
  reduceFirst : RuntimeValue L → Run H (RuntimeValue L)
  reduceAdd : RuntimeValue L → RuntimeValue L → Run H (RuntimeValue L)
  similar : VcatFillItem E Other → Ty → RuntimeValue L → Run H B

private def getVcat (rt : VcatRuntime H C E O L N B S Ty V)
    (vs : VcatFillInput C E) (i : I64) : Run H (VcatFillItem E O) :=
  match vs with
  | .tuple values => match tupleGet values.values i with
    | .ok value => pure (.inl value)
    | .error err => throw err
  | .vector value => rt.fill.getVector value i

private def addLength (rt : VcatRuntime H C E O L N B S Ty V)
    (a b : RuntimeValue L) : Run H (RuntimeValue L) :=
  match a, b with
  | .inl a, .inl b => pure (.inl (a + b))
  | _, _ => rt.reduceAdd a b

private def vcatCount (rt : VcatRuntime H C E O L N B S Ty V)
    (vs : VcatFillInput C E) : Run H (RuntimeValue L) := do
  match vs with
  | .tuple values =>
    if 32 ≤ values.values.length then rt.reserve (int values.values.length)
    let lengths ← values.values.mapM (fun x => rt.fill.lengthItem (.inl x))
    match lengths with
    | [] => throw (.julia (.argumentError
        "reducing over an empty collection is not allowed; consider supplying `init` to the reducer"))
    | a :: as =>
      let first ← match a with
        | .inl _ => pure a
        | .inr _ => rt.reduceFirst a
      as.foldlM (addLength rt) first
  | .vector v => rt.sumVector (← rt.mapVector rt.fill.lengthItem v)

private def vcatLinked (rt : VcatRuntime H C E O L N B S Ty V)
    (t : Ty) (vs : VcatFillInput C E) : Run H B := do
  let n ← vcatCount rt vs
  let dest ← typedVcatSimilar (getVcat rt) rt.similar vs t n
  typedVcatFillConverted rt.fill dest vs

private theorem runBind {H A B : Type} (act : Run H A) (next : A → Run H B) (s : H) :
    ((act >>= next).run s) = match act.run s with
      | (.error e, after) => (.error e, after)
      | (.ok v, after) => (next v).run after := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases act s with
  | mk r after => cases r <;> rfl

private def LinkedVcat (reasonable : Bool) : Prop :=
  ∀ (H C E O L N B S Ty V : Type) (rt : VcatRuntime H C E O L N B S Ty V)
    (t : Ty) (vs : VcatFillInput C E) (s : H)
    (observe : VcatFillInput C E → List (Int × Int)) (len : VcatFillInput C E → Nat),
    (reasonable = true → ReasonableArray (observe vs) (len vs)) →
    let actual := (vcatLinked rt t vs).run s
    match (vcatCount rt vs).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok n, after) =>
      match (getVcat rt vs (int 1)).run after with
      | (.error e, final) => actual = (.error e, final)
      | (.ok first, ready) =>
        match (rt.similar first t n).run ready with
        | (.error e, final) => actual = (.error e, final)
        | (.ok dest, final) => actual = (typedVcatFillConverted rt.fill dest vs).run final

def linkedVcatProp : Prop := LinkedVcat false
def linkedVcatRprop : Prop := LinkedVcat true

theorem linkedVcatProven : linkedVcatProp := by
  intro H C E O L N B S Ty V rt t vs s obs len _
  simp only [vcatLinked, typedVcatSimilar, bind_assoc, runBind]
  split <;> simp_all only
  split <;> simp_all only
  split <;> simp_all only <;> rfl

theorem linkedVcatRweaken : linkedVcatProp → linkedVcatRprop :=
  fun h H C E O L N B S Ty V rt t vs s obs len _ =>
    h H C E O L N B S Ty V rt t vs s obs len (fun impossible => Bool.noConfusion impossible)

theorem linkedVcatRproven : linkedVcatRprop := linkedVcatRweaken linkedVcatProven

def entries : List Registry.Entry := [
  { id := "abstractarray-extended-1741-1742-linked", juliaFile := "base/abstractarray.jl"
    juliaFns := ["_typed_vcat(::Type{T}, V::AbstractVecOrTuple{AbstractVector})"]
    statement := "Maps tuple lengths in order, reserving staging storage for large tuples, and reduces the mapped lengths before fetching the first input for similar. Vector map and sum retain selected dispatch. After allocation the existing converted fill loop copies slices in input order."
    source := "base/abstractarray.jl:1740-1753; base/tuple.jl:358-402; base/reduce.jl:306"
    status := .proven, prop := ``linkedVcatProp, thm := some ``linkedVcatProven
    rprop := some ``linkedVcatRprop, rweaken := some ``linkedVcatRweaken
    rstatus := .proven, rthm := some ``linkedVcatRproven },
  { id := "abstractarray-extended-1741-1742-native", juliaFile := "base/abstractarray.jl"
    juliaFns := ["_typed_vcat(::Type{T}, V::AbstractVecOrTuple{AbstractVector})"]
    statement := "With native lengths and a tuple container, allocation takes the first vector's style and the native sum of the input lengths, then fills successive one-based slices. The empty tuple fails before allocation."
    source := "base/abstractarray.jl:1740-1753", status := .proven
    prop := ``typedVcatProp, thm := some ``typedVcatProven
    rprop := some ``typedVcatRprop, rweaken := some ``typedVcatRweaken
    rstatus := .proven, rthm := some ``typedVcatRproven }]

end JuliaLean.Proofs.base.abstractarray.ExtendedVcat
