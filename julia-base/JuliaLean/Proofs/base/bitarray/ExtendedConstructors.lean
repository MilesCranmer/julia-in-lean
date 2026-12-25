import JuliaLean.Proofs.base.bitarray.bitarray
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.bitarray.ExtendedConstructors

open JuliaLean JuliaLean.base.bitarray JuliaLean.base.bitarray.Models1Group15
open JuliaLean.Proofs.base.bitarray.Models1Group15 JuliaLean.Reasonable

private abbrev Heap := JuliaLean.base.array.MutableMemory U64
private abbrev Error := JuliaLean.base.array.Error

/-- Integer-tuple conversion before allocation at base/bitarray.jl:68-71.
The selected `Int` conversion may throw or change state. The tuple traversal
preserves its arity and stops at the first failed conversion. -/
def convertDimensions {A : Type} (toInt : A → BitMutationM I64) :
    (xs : List A) → BitMutationM {ds : List I64 // ds.length = xs.length}
  | [] => pure ⟨[], rfl⟩
  | x :: xs => do
    let d ← toInt x
    let ds ← convertDimensions toInt xs
    return ⟨d :: ds.val, congrArg (· + 1) ds.property⟩

/-- Tuple forms splat into the native vararg constructor. Outer vararg
construction already converted its arguments, so the second `map(Int, ...)`
has native Int identity dispatch. Parameterized varargs with the wrong arity
reach method dispatch only after conversion. Source: base/bitarray.jl:68-71. -/
def convertedUndef {A : Type} (runtime : AllocationData) (toInt : A → BitMutationM I64)
    (tupleDispatch : Bool) (xs : List A) (rank : Nat) : BitMutationM (BitArray rank) := do
  let ds ← convertDimensions toInt xs
  if h : xs.length = rank then
    let dims : Dims rank := ⟨ds.val, ds.property.trans h⟩
    if tupleDispatch then nativeTupleUndef runtime dims else undef runtime dims
  else
    throw (.method "BitArray{N}(undef, dims)")

/-- The native fill is called after selecting the constructor. For mixed
OneTo/integer tuples, `to_dim` reads the endpoint before the `Int` conversions
begin. `toDim` includes the identity case for integer arguments.
Source: base/bitarray.jl:395-396,414-415; base/array.jl:482-483. -/
def convertedFill {A D : Type} (runtime : AllocationData)
    (toDim : A → BitMutationM D) (toInt : D → BitMutationM I64)
    (value : Bool) (xs : List A) (rank : Nat) : BitMutationM (BitArray rank) := do
  let dims ← xs.mapM toDim
  let B ← convertedUndef runtime toInt false dims rank
  fillBool B value

private theorem runBind {α β : Type} (f : BitMutationM α) (g : α → BitMutationM β)
    (s : Heap) : ((f >>= g).run s) =
      (match f.run s with
       | (.ok x, s') => (g x).run s'
       | (.error e, s') => (.error e, s')) := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases f s with
  | mk outcome after => cases outcome <;> rfl

private theorem mapNativeDims {N : Nat} (dims : Dims N) : nativeMapDims dims = dims := by
  apply Subtype.ext
  unfold nativeMapDims
  dsimp only
  split
  · apply Except.ok.inj
    assumption
  · contradiction

private theorem nativeDispatch {N : Nat} (rt : AllocationData) (dims : Dims N)
    (b : Bool) : (if b then nativeTupleUndef rt dims else undef rt dims) = undef rt dims := by
  cases b <;> simp [nativeTupleUndef, mapNativeDims]

private def dimensionsAsAxes {A : Type} (endpoint : A → Int) (xs : List A) : List (Int × Int) :=
  xs.map fun d => (1, endpoint d)

private def UndefResult {A : Type} (rt : AllocationData) (toInt : A → BitMutationM I64)
    (xs : List A) (rank : Nat) (s : Heap)
    (actual : Except Error (BitArray rank) × Heap) : Prop :=
  match (convertDimensions toInt xs).run s with
  | (.error e, s') => actual = (.error e, s')
  | (.ok dims, s') =>
    if h : xs.length = rank then
      let shape : Dims rank := ⟨dims.val, dims.property.trans h⟩
      actual = (undef rt shape).run s' ∧
      (TupleCountFits rank → AllocationInput rt s' →
        match actual.1 with
        | .ok B => AcceptedNativeDimensions shape ∧ ConstructorPost rt shape s' actual.2 B
        | .error _ => ¬ AcceptedNativeDimensions shape ∧ actual.2 = s')
    else actual = (.error (.method "BitArray{N}(undef, dims)"), s')

private theorem undefResult {A : Type} (rt : AllocationData) (toInt : A → BitMutationM I64)
    (xs : List A) (rank : Nat) (s : Heap) (viaTuple : Bool) :
    UndefResult rt toInt xs rank s ((convertedUndef rt toInt viaTuple xs rank).run s) := by
  unfold UndefResult convertedUndef
  rw [runBind]
  rcases hc : (convertDimensions toInt xs).run s with ⟨r, s'⟩
  cases r with
  | error e => rfl
  | ok dims =>
    by_cases h : xs.length = rank
    · simp only [h, dite_true, nativeDispatch]
      refine ⟨True.intro, ?_⟩
      intro hcount hinput
      have hv := UndefShapeStorageAndErrors_proven rank rt ⟨dims.val, dims.property.trans h⟩
        s' hcount hinput
      cases hr : ((undef rt ⟨dims.val, dims.property.trans h⟩).run s').1 with
      | ok B => simpa only [hr] using hv
      | error e =>
        simp only [hr] at hv
        exact ⟨hv.1, hv.2.1⟩
    · simp [h]

private def Constructor (which : Nat) (reasonable : Bool) : Prop :=
  ∀ (A : Type) (rt : AllocationData) (toInt : A → BitMutationM I64)
    (endpoint : A → Int) (xs : List A) (claimedRank : Nat) (s : Heap),
    (reasonable = true → ReasonableAxes (dimensionsAsAxes endpoint xs)) →
    let rank := if which = 1 then claimedRank else xs.length
    UndefResult rt toInt xs rank s ((convertedUndef rt toInt (which < 2) xs rank).run s)

def outerVarargsProp : Prop := Constructor 0 false
def outerVarargsRprop : Prop := Constructor 0 true
def innerVarargsProp : Prop := Constructor 1 false
def innerVarargsRprop : Prop := Constructor 1 true
def outerTupleProp : Prop := Constructor 2 false
def outerTupleRprop : Prop := Constructor 2 true
def innerTupleProp : Prop := Constructor 3 false
def innerTupleRprop : Prop := Constructor 3 true

private theorem constructorProven (which : Nat) : Constructor which false :=
  fun _ rt toInt _ xs _ s _ => undefResult rt toInt xs _ s _

private theorem constructorWeaken (which : Nat) : Constructor which false → Constructor which true :=
  fun h A rt toInt endpoint xs rank s _ => h A rt toInt endpoint xs rank s
    (fun impossible => Bool.noConfusion impossible)

theorem outerVarargsProven : outerVarargsProp := constructorProven 0
theorem innerVarargsProven : innerVarargsProp := constructorProven 1
theorem outerTupleProven : outerTupleProp := constructorProven 2
theorem innerTupleProven : innerTupleProp := constructorProven 3

theorem outerVarargsRweaken : outerVarargsProp → outerVarargsRprop := constructorWeaken 0
theorem innerVarargsRweaken : innerVarargsProp → innerVarargsRprop := constructorWeaken 1
theorem outerTupleRweaken : outerTupleProp → outerTupleRprop := constructorWeaken 2
theorem innerTupleRweaken : innerTupleProp → innerTupleRprop := constructorWeaken 3

theorem outerVarargsRproven : outerVarargsRprop := outerVarargsRweaken outerVarargsProven
theorem innerVarargsRproven : innerVarargsRprop := innerVarargsRweaken innerVarargsProven
theorem outerTupleRproven : outerTupleRprop := outerTupleRweaken outerTupleProven
theorem innerTupleRproven : innerTupleRprop := innerTupleRweaken innerTupleProven
private theorem mappedLength {A D : Type} (f : A → BitMutationM D)
    (xs : List A) (s : Heap) (ds : List D) (s' : Heap)
    (h : (xs.mapM f).run s = (.ok ds, s')) : ds.length = xs.length := by
  induction xs generalizing s ds s' with
  | nil =>
    change (Except.ok [], s) = (.ok ds, s') at h
    cases h
    rfl
  | cons x xs ih =>
    rw [List.mapM_cons, runBind] at h
    cases hx : (f x).run s with
    | mk result mid =>
      cases result with
      | error e => simp only [hx] at h; cases h
      | ok d =>
        simp only [hx] at h
        rw [runBind] at h
        cases ht : (xs.mapM f).run mid with
        | mk outcome after =>
          cases outcome with
          | error e => simp only [ht] at h; cases h
          | ok tail =>
            simp only [ht] at h
            change (Except.ok (d :: tail), after) = (.ok ds, s') at h
            cases h
            exact congrArg (· + 1) (ih mid tail _ ht)


private def FillResult {A D : Type} (rt : AllocationData)
    (toDim : A → BitMutationM D) (toInt : D → BitMutationM I64)
    (x : Bool) (xs : List A) (s : Heap)
    (actual : Except Error (BitArray xs.length) × Heap) : Prop :=
  match (xs.mapM toDim).run s with
  | (.error e, s') => actual = (.error e, s')
  | (.ok ds, s') =>
    match (convertDimensions toInt ds).run s' with
    | (.error e, s'') => actual = (.error e, s'')
    | (.ok native, s'') =>
      ∃ h : ds.length = xs.length,
        TupleCountFits xs.length → AllocationInput rt s'' →
        BooleanAllocationOutcome rt ⟨native.val, native.property.trans h⟩ s'' x actual

private theorem convertedFillCorrect {A D : Type} (rt : AllocationData)
    (toDim : A → BitMutationM D) (toInt : D → BitMutationM I64)
    (x : Bool) (xs : List A) (s : Heap) :
    FillResult rt toDim toInt x xs s ((convertedFill rt toDim toInt x xs xs.length).run s) := by
  unfold FillResult convertedFill
  rw [runBind]
  rcases hd : (xs.mapM toDim).run s with ⟨r, s'⟩
  cases r with
  | error e => rfl
  | ok ds =>
    dsimp only
    simp only [convertedUndef, runBind]
    rcases hn : (convertDimensions toInt ds).run s' with ⟨o, s''⟩
    cases o with
    | error e => rfl
    | ok native =>
      have h := mappedLength toDim xs s ds s' hd
      refine ⟨h, ?_⟩
      intro hcount hinput
      simp only [h, dite_true, Bool.false_eq_true, if_false]
      let dims : Dims xs.length := ⟨native.val, native.property.trans h⟩
      have hdispatch : nativeTupleUndef rt dims = undef rt dims := by
        simp only [nativeTupleUndef, mapNativeDims]
      obtain ⟨hf, ht⟩ := FalsesTruesNativeValues_proven xs.length rt dims s'' hcount hinput
      cases x
      · simpa only [falsesNative, hdispatch, runBind] using hf
      · simpa only [truesNative, hdispatch, runBind] using ht

private def FillInput (A : Type) (mixed : Bool) : Type :=
  if mixed then Sum A A else A

private def normalizeDimension {A : Type} : (mixed : Bool) → FillInput A mixed → A
  | false, value => value
  | true, .inl value => value
  | true, .inr stop => stop

private def Fill (mixed x reasonable : Bool) : Prop :=
  ∀ (A : Type) (rt : AllocationData) (toInt : A → BitMutationM I64)
    (endpoint : A → Int) (xs : List (FillInput A mixed)) (s : Heap),
    (reasonable = true → ReasonableAxes (dimensionsAsAxes (endpoint ∘ normalizeDimension mixed) xs)) →
    let normalize := fun d => (pure (normalizeDimension mixed d) : BitMutationM A)
    FillResult rt normalize toInt x xs s ((convertedFill rt normalize toInt x xs xs.length).run s)

def falsesOnesProp : Prop := Fill true false false
def falsesOnesRprop : Prop := Fill true false true
def falsesIntProp : Prop := Fill false false false
def falsesIntRprop : Prop := Fill false false true
def truesOnesProp : Prop := Fill true true false
def truesOnesRprop : Prop := Fill true true true
def truesIntProp : Prop := Fill false true false
def truesIntRprop : Prop := Fill false true true

private theorem fillProven (mixed x : Bool) : Fill mixed x false :=
  fun _ rt toInt _ xs s _ =>
    convertedFillCorrect rt (fun d => pure (normalizeDimension mixed d)) toInt x xs s

private theorem fillWeaken (mixed x : Bool) : Fill mixed x false → Fill mixed x true :=
  fun h A rt toInt endpoint xs s _ =>
    h A rt toInt endpoint xs s (fun impossible => Bool.noConfusion impossible)

theorem falsesOnesProven : falsesOnesProp := fillProven true false
theorem falsesIntProven : falsesIntProp := fillProven false false
theorem truesOnesProven : truesOnesProp := fillProven true true
theorem truesIntProven : truesIntProp := fillProven false true

theorem falsesOnesRweaken : falsesOnesProp → falsesOnesRprop := fillWeaken true false
theorem falsesIntRweaken : falsesIntProp → falsesIntRprop := fillWeaken false false
theorem truesOnesRweaken : truesOnesProp → truesOnesRprop := fillWeaken true true
theorem truesIntRweaken : truesIntProp → truesIntRprop := fillWeaken false true
theorem falsesOnesRproven : falsesOnesRprop := falsesOnesRweaken falsesOnesProven
theorem falsesIntRproven : falsesIntRprop := falsesIntRweaken falsesIntProven
theorem truesOnesRproven : truesOnesRprop := truesOnesRweaken truesOnesProven
theorem truesIntRproven : truesIntRprop := truesIntRweaken truesIntProven

private def entry (line fn statement : String) (p h rp rw rh : Lean.Name) : Registry.Entry :=
  { id := "bitarray-extended-" ++ line, juliaFile := "base/bitarray.jl"
    juliaFns := [fn], statement, source := "base/bitarray.jl:" ++ line
    status := .proven, prop := p, thm := some h
    rstatus := .proven, rprop := some rp, rweaken := some rw, rthm := some rh }

def entries : List Registry.Entry := [
  entry "68" "BitArray(::UndefInitializer, dims::Integer...)"
    "Conversion failures preserve preceding effects. Successful conversion allocates the inferred rank with the converted shape, fresh packed storage, and zero padding."
    ``outerVarargsProp ``outerVarargsProven ``outerVarargsRprop ``outerVarargsRweaken ``outerVarargsRproven,
  entry "69" "BitArray{N}(::UndefInitializer, dims::Integer...)"
    "Successful conversions with a wrong arity fail before allocation. A matching arity goes to native allocation at the requested rank."
    ``innerVarargsProp ``innerVarargsProven ``innerVarargsRprop ``innerVarargsRweaken ``innerVarargsRproven,
  entry "70" "BitArray(::UndefInitializer, dims::NTuple{N,Integer})"
    "A tuple is converted before allocation, with its original arity. Native shape, packed storage and padding match the converted dimensions."
    ``outerTupleProp ``outerTupleProven ``outerTupleRprop ``outerTupleRweaken ``outerTupleRproven,
  entry "71" "BitArray{N}(::UndefInitializer, dims::NTuple{N,Integer})"
    "Conversion failures precede allocation; successful conversion passes ordered native dimensions to the rank-N constructor."
    ``innerTupleProp ``innerTupleProven ``innerTupleRprop ``innerTupleRweaken ``innerTupleRproven,
  entry "395" "falses(dims::NTuple{N, Union{Integer, OneTo}})"
    "After endpoint and dimension conversion, allocation has the original rank and valid dimensions, with every logical bit false."
    ``falsesOnesProp ``falsesOnesProven ``falsesOnesRprop ``falsesOnesRweaken ``falsesOnesRproven,
  entry "396" "falses(dims::NTuple{N, Integer})"
    "Constructs a fresh packed array of the converted shape whose logical bits are false and whose padding is zero."
    ``falsesIntProp ``falsesIntProven ``falsesIntRprop ``falsesIntRweaken ``falsesIntRproven,
  entry "414" "trues(dims::NTuple{N, Union{Integer, OneTo}})"
    "After endpoint and dimension conversion, the result has the requested shape, true logical bits, and zero padding."
    ``truesOnesProp ``truesOnesProven ``truesOnesRprop ``truesOnesRweaken ``truesOnesRproven,
  entry "415" "trues(dims::NTuple{N, Integer})"
    "Constructs a fresh packed array of the converted shape whose logical bits are true and whose padding is zero."
    ``truesIntProp ``truesIntProven ``truesIntRprop ``truesIntRweaken ``truesIntRproven]

end JuliaLean.Proofs.base.bitarray.ExtendedConstructors
