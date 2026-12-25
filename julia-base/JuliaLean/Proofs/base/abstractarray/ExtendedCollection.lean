import JuliaLean.base.abstractarray
import JuliaLean.base.array
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.abstractarray.ExtendedCollection

open JuliaLean JuliaLean.base.abstractarray JuliaLean.Reasonable

private abbrev Gen (X E : Type) := JuliaLean.base.generator.Generator (List X) (X → Result E)

private def collectList {X E : Type} (g : Gen X E) : Result (List E) :=
  g.iter.mapM g.f

private def mapAnyList {X E : Type} (f : X → Result E) (xs : List X) : Result (List E) :=
  mapAnyIterator (fun f xs => .ok ⟨f, xs⟩) collectList f xs

private inductive MappedInOrder (f : X → Result E) : List X → List E → Prop where
  | nil : MappedInOrder f [] []
  | cons : f x = .ok y → MappedInOrder f xs ys → MappedInOrder f (x :: xs) (y :: ys)

private theorem successfulMap {X E : Type} (f : X → Result E) (xs : List X) (ys : List E)
    (h : collectList (⟨f, xs⟩ : Gen X E) = .ok ys) :
    xs.length = ys.length ∧ MappedInOrder f xs ys := by
  induction xs generalizing ys with
  | nil =>
    change (Except.ok [] : Result (List E)) = .ok ys at h
    cases h
    exact ⟨rfl, .nil⟩
  | cons x xs ih =>
    simp only [collectList, List.mapM_cons] at h
    cases hx : f x with
    | error e => simp [hx, Bind.bind, Except.bind] at h
    | ok y =>
      cases hr : xs.mapM f with
      | error e => simp [hx, hr, Bind.bind, Except.bind] at h
      | ok tail =>
        simp [hx, hr, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
        subst ys
        obtain ⟨length, rel⟩ := ih tail hr
        exact ⟨congrArg (· + 1) length, .cons hx rel⟩

private def MapAnyList (reasonable : Bool) : Prop :=
  ∀ (X E : Type) (f : X → Result E) (xs : List X),
    (reasonable = true → ReasonableArray [(1, xs.length)] xs.length) →
    (∀ ys, mapAnyList f xs = .ok ys →
      xs.length = ys.length ∧ MappedInOrder f xs ys) ∧
    (∀ x rest error, xs = x :: rest → f x = .error error → mapAnyList f xs = .error error)

def mapAnyProp : Prop := MapAnyList false
def mapAnyRprop : Prop := MapAnyList true

theorem mapAnyProven : mapAnyProp := by
  intro X E f xs _
  refine ⟨successfulMap f xs, ?_⟩
  intro x rest error hxs herror
  subst xs
  simp [mapAnyList, mapAnyIterator, collectList, List.mapM_cons, herror,
    Bind.bind, Except.bind]

theorem mapAnyRweaken : mapAnyProp → mapAnyRprop := by
  intro h X E f xs _
  exact h X E f xs (fun impossible => Bool.noConfusion impossible)

theorem mapAnyRproven : mapAnyRprop := mapAnyRweaken mapAnyProven

private def mapTwoLists {X Y E : Type} (f : X × Y → Result E)
    (xs : List X) (ys : List Y) : Result (List E) :=
  mapMany (fun f xs ys => .ok (JuliaLean.base.generator.generatorMany id
      (fun left right (_ : Unit) => left.zip right) f xs ys ()))
    collectList f xs ys

private def MapTwo (reasonable : Bool) : Prop :=
  ∀ (X Y E : Type) (f : X × Y → Result E) (xs : List X) (ys : List Y),
    (reasonable = true → ReasonableArray [(1, xs.length)] xs.length ∧
      ReasonableArray [(1, ys.length)] ys.length) →
    (∀ out, mapTwoLists f xs ys = .ok out →
      out.length = min xs.length ys.length ∧
      MappedInOrder f (xs.zip ys) out) ∧
    (xs = [] ∨ ys = [] → mapTwoLists f xs ys = .ok [])

def mapTwoProp : Prop := MapTwo false
def mapTwoRprop : Prop := MapTwo true

theorem mapTwoProven : mapTwoProp := by
  intro X Y E f xs ys _
  refine ⟨?_, ?_⟩
  · intro out h
    obtain ⟨len, values⟩ := successfulMap f (xs.zip ys) out h
    exact ⟨by simpa using len.symm, values⟩
  · intro h
    rcases h with rfl | rfl
    · rfl
    · cases xs <;> rfl

theorem mapTwoRweaken : mapTwoProp → mapTwoRprop := by
  intro h X Y E f xs ys _
  exact h X Y E f xs ys (fun impossible => Bool.noConfusion impossible)

theorem mapTwoRproven : mapTwoRprop := mapTwoRweaken mapTwoProven

private abbrev CollectionM (Heap A : Type) := ExceptT JuliaLean.base.array.Error (StateM Heap) A

private inductive Size where
  | length
  | shape (rank : Nat)
  | unknown
  | infinite

private abbrev IteratorGen (Heap I X Y : Type) :=
  JuliaLean.base.generator.Generator I (X → CollectionM Heap Y)

private def collectAny {Heap I X Y Shape Out : Type}
    [ForIn (CollectionM Heap) (IteratorGen Heap I X Y) Y]
    (ops : JuliaLean.base.array.TypedCollectOps (CollectionM Heap)
      (IteratorGen Heap I X Y) Y Unit Size Shape Out)
    (f : X → CollectionM Heap Y) (itr : I) : CollectionM Heap Out :=
  mapAnyIterator (fun f i => pure ⟨f, i⟩)
    (fun g => JuliaLean.base.array.typedComprehension ops () g) f itr

private def sizeKnown : Size → Bool
  | .length | .shape _ => true
  | .unknown | .infinite => false

private def sizeUnknown : Size → Bool
  | .unknown => true
  | _ => false

private theorem collectionBind {H A B : Type} (a : CollectionM H A)
    (k : A → CollectionM H B) (s : H) :
    ((a >>= k).run s) = match a.run s with
      | (.ok x, after) => (k x).run after
      | (.error e, after) => (.error e, after) := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases a s with
  | mk result after => cases result <;> rfl

private def CollectAny (reasonable : Bool) : Prop :=
  ∀ (H I X Y Shape Out : Type) [ForIn (CollectionM H) (IteratorGen H I X Y) Y]
    (sz : I → Size) (shape : IteratorGen H I X Y → Size → CollectionM H Shape)
    (allocate : Size → Shape → CollectionM H Out)
    (copy : Out → IteratorGen H I X Y → CollectionM H Out)
    (empty : CollectionM H Out) (push : Out → Y → CollectionM H Unit)
    (f : X → CollectionM H Y) (itr : I) (s : H)
    (axes : List (Int × Int)) (length : Nat),
    (reasonable = true → ReasonableArray axes length) →
    let g : IteratorGen H I X Y := ⟨f, itr⟩
    let ops : JuliaLean.base.array.TypedCollectOps _ _ _ Unit Size Shape Out :=
      ⟨fun g => sz g.iter, sizeKnown, sizeUnknown, shape, fun () => allocate, copy, fun () => empty, push⟩
    let actual := (collectAny ops f itr).run s
    (sizeKnown (sz itr) = true →
      match (shape g (sz itr)).run s with
      | (.error e, after) => actual = (.error e, after)
      | (.ok dims, after) =>
        match (allocate (sz itr) dims).run after with
        | (.error e, final) => actual = (.error e, final)
        | (.ok out, ready) => actual = (copy out g).run ready) ∧
    (sz itr = .unknown →
      match empty.run s with
      | (.error e, after) => actual = (.error e, after)
      | (.ok out, ready) =>
        actual = (show CollectionM H Out from do
          for x in g do push out x
          pure out).run ready) ∧
    (sz itr = .infinite → actual = (.error (.method "_collect"), s))

def collectAnyProp : Prop := CollectAny false
def collectAnyRprop : Prop := CollectAny true

theorem collectAnyProven : collectAnyProp := by
  intro H I X Y Shape Out _ sz shape allocate copy empty push f itr s _ _ _
  dsimp only
  simp only [collectAny, mapAnyIterator, JuliaLean.base.array.typedComprehension,
    JuliaLean.base.array.collectTyped, JuliaLean.base.array.typedCollectDispatch, pure_bind]
  refine ⟨?_, ?_, ?_⟩
  · intro known
    simp only [known, if_true, JuliaLean.base.array.collectSized, collectionBind]
    split <;> simp_all only
    split <;> simp_all only
  · intro unknown
    simp only [unknown, sizeKnown, sizeUnknown, if_true, if_false,
      Bool.false_eq_true, JuliaLean.base.array.collectUnknown, collectionBind]
    split <;> first | rfl | simp_all only
  · intro infinite
    simp only [infinite, sizeKnown, sizeUnknown, Bool.false_eq_true, if_false]
    rfl

theorem collectAnyRweaken : collectAnyProp → collectAnyRprop :=
  fun h H I X Y Shape Out loop sz shape allocate copy empty push f itr s axes n _ =>
    @h H I X Y Shape Out loop sz shape allocate copy empty push f itr s axes n
      (fun impossible => Bool.noConfusion impossible)

theorem collectAnyRproven : collectAnyRprop := collectAnyRweaken collectAnyProven

private def generatorForIn {H I X Y Raw S : Type}
    (step : I → Option S → CollectionM H (Option Raw))
    (pair : Raw → CollectionM H (X × S)) :
    ForIn (CollectionM H) (IteratorGen H I X Y) Y where
  forIn g z visit := do
    let advance := JuliaLean.base.generator.iterateGenerator (fun f x => f x) step pair g
    let mut acc := z
    let mut next ← advance none
    while next.isSome do
      match next with
      | none => pure ()
      | some (x, state) =>
        match ← visit x acc with
        | .done out => return out
        | .yield out =>
          acc := out
          next ← advance (some state)
    return acc

private structure AnyRuntime (H I X Y Raw S Shape Out Indices Key State : Type) where
  trait : I → Size
  shape : I → Size → CollectionM H Shape
  allocate : Size → Shape → CollectionM H Out
  empty : CollectionM H Out
  push : Out → Y → CollectionM H Unit
  step : I → Option S → CollectionM H (Option Raw)
  pair : Raw → CollectionM H (X × S)
  indices : Out → CollectionM H Indices
  indexStep : Indices → Option State → CollectionM H (Option (Key × State))
  write : Out → Key → Y → CollectionM H Unit

private def copyMapped {H I X Y Raw S Shape Out Indices Key State : Type}
    (rt : AnyRuntime H I X Y Raw S Shape Out Indices Key State)
    (out : Out) (g : IteratorGen H I X Y) : CollectionM H Out :=
  letI : ForIn (CollectionM H) (IteratorGen H I X Y) Y := generatorForIn rt.step rt.pair
  do
    let indices ← rt.indices out
    let mut index ← rt.indexStep indices none
    for value in g do
      match index with
      | none => throw (.argument "destination has fewer elements than required")
      | some (key, state) =>
        rt.write out key value
        index ← rt.indexStep indices (some state)
    return out

private def anyOps {H I X Y Raw S Shape Out Indices Key State : Type}
    (rt : AnyRuntime H I X Y Raw S Shape Out Indices Key State) :
    JuliaLean.base.array.TypedCollectOps (CollectionM H) (IteratorGen H I X Y) Y Unit Size Shape Out :=
  ⟨fun g => rt.trait g.iter, sizeKnown, sizeUnknown, fun g => rt.shape g.iter,
    fun () => rt.allocate, copyMapped rt, fun () => rt.empty, rt.push⟩

private def mapAnyRuntime {H I X Y Raw S Shape Out Indices Key State : Type}
    (rt : AnyRuntime H I X Y Raw S Shape Out Indices Key State)
    (f : X → CollectionM H Y) (itr : I) : CollectionM H Out :=
  @collectAny H I X Y Shape Out (generatorForIn rt.step rt.pair) (anyOps rt) f itr

private def MapAnyRuntime (reasonable : Bool) : Prop :=
  ∀ (H I X Y Raw S Shape Out Indices Key State : Type)
    (rt : AnyRuntime H I X Y Raw S Shape Out Indices Key State)
    (f : X → CollectionM H Y) (itr : I) (s : H)
    (axes : List (Int × Int)) (length : Nat),
    (reasonable = true → ReasonableArray axes length) →
    let actual := (mapAnyRuntime rt f itr).run s
    let g : IteratorGen H I X Y := ⟨f, itr⟩
    (sizeKnown (rt.trait itr) = true →
      match (rt.shape itr (rt.trait itr)).run s with
      | (.error e, after) => actual = (.error e, after)
      | (.ok dims, after) =>
        match (rt.allocate (rt.trait itr) dims).run after with
        | (.error e, final) => actual = (.error e, final)
        | (.ok out, ready) => actual = (copyMapped rt out g).run ready) ∧
    (rt.trait itr = .unknown →
      match rt.empty.run s with
      | (.error e, after) => actual = (.error e, after)
      | (.ok out, ready) =>
        letI : ForIn (CollectionM H) (IteratorGen H I X Y) Y := generatorForIn rt.step rt.pair
        actual = (show CollectionM H Out from do
          for x in g do rt.push out x
          pure out).run ready) ∧
    (rt.trait itr = .infinite → actual = (.error (.method "_collect"), s))

def mapAnyRuntimeProp : Prop := MapAnyRuntime false
def mapAnyRuntimeRprop : Prop := MapAnyRuntime true

theorem mapAnyRuntimeProven : mapAnyRuntimeProp := by
  intro H I X Y Raw S Shape Out Indices Key State rt f itr s axes length _
  exact @collectAnyProven H I X Y Shape Out (generatorForIn rt.step rt.pair)
    rt.trait (fun g => rt.shape g.iter) rt.allocate (copyMapped rt) rt.empty rt.push
    f itr s axes length (fun impossible => Bool.noConfusion impossible)

theorem mapAnyRuntimeRweaken : mapAnyRuntimeProp → mapAnyRuntimeRprop :=
  fun h H I X Y Raw S Shape Out Indices Key State rt f itr s axes length _ =>
    h H I X Y Raw S Shape Out Indices Key State rt f itr s axes length
      (fun impossible => Bool.noConfusion impossible)

theorem mapAnyRuntimeRproven : mapAnyRuntimeRprop := mapAnyRuntimeRweaken mapAnyRuntimeProven

open JuliaLean.base.iterators (IteratorSizeTag TupleVals Zip ZipCalls zipStart zipState
  zipIteratorSizeFold)
open JuliaLean.base.array.Models1Group14 (FindallVectorRuntime findallAllocate findallEmpty findallPush)
open JuliaLean.base.promotion (PType)

private abbrev ZipGen (H : Type) (I V : K → Type) (ks : List K) (E : Type) :=
  IteratorGen H (Zip (TupleVals I ks)) (TupleVals V ks) E

private def zippedValue {K H E : Type} {I V S : K → Type} {ks : List K}
    (zip : ZipCalls (CollectionM H) I V S) (g : ZipGen H I V ks E)
    (state : Option (TupleVals S ks)) : CollectionM H (Option (E × TupleVals S ks)) := do
  let next ← match state with
    | none => zipStart zip g.iter
    | some st => zipState zip g.iter st
  match next with
  | none => pure none
  | some (values, st) => return some (← g.f values, st)

private structure ZipCollectOps (H : Type) (I V S : K → Type) (ks : List K)
    (E Shape Out : Type) where
  infer : ZipGen H I V ks E → CollectionM H PType
  shape : ZipGen H I V ks E → IteratorSizeTag → CollectionM H Shape
  typeOf : E → PType
  arrayFor : PType → IteratorSizeTag → Shape → CollectionM H Out
  growRest : Out → ZipGen H I V ks E → TupleVals S ks → CollectionM H Out
  collectFirst : Out → E → ZipGen H I V ks E → TupleVals S ks → CollectionM H Out
  resultType : PType → Out → CollectionM H PType
  assertResult : Out → PType → CollectionM H Out

private def collectZip {K H E Shape Out Mem Ref : Type} {I V S : K → Type} {ks : List K}
    (zip : ZipCalls (CollectionM H) I V S) (traits : K → IteratorSizeTag)
    (native : FindallVectorRuntime (CollectionM H) E PType Out Mem Ref)
    (ops : ZipCollectOps H I V S ks E Shape Out) (g : ZipGen H I V ks E) :
    CollectionM H Out := do
  let size := zipIteratorSizeFold (ks.map traits)
  let et ← ops.infer g
  if size == .sizeUnknown then
    JuliaLean.base.array.Completion2.growFirst (fun g => zippedValue zip g none)
      ops.typeOf (findallEmpty native) (findallPush native) ops.growRest
      (← findallAllocate native et (int 0)) g
  else
    let shape ← ops.shape g size
    match ← zippedValue zip g none with
    | none => ops.arrayFor et size shape
    | some (value, st) =>
      let dest ← ops.arrayFor (ops.typeOf value) size shape
      let target ← ops.resultType et dest
      ops.assertResult (← ops.collectFirst dest value g st) target

private def mapZip {K H E Shape Out Mem Ref : Type} {I V S : K → Type}
    {k l : K} {ks : List K}
    (zip : ZipCalls (CollectionM H) I V S) (traits : K → IteratorSizeTag)
    (native : FindallVectorRuntime (CollectionM H) E PType Out Mem Ref)
    (ops : ZipCollectOps H I V S (k :: l :: ks) E Shape Out)
    (f : TupleVals V (k :: l :: ks) → CollectionM H E)
    (a : I k) (b : I l) (rest : TupleVals I ks) : CollectionM H Out :=
  mapMany (fun f a (b, rest) =>
    pure (JuliaLean.base.generator.generatorMany id
      (fun a b rest => (⟨.cons a (.cons b rest)⟩ : Zip (TupleVals I (k :: l :: ks))))
      f a b rest)) (collectZip zip traits native ops) f a (b, rest)

private def ZipMap (reasonable : Bool) : Prop :=
  ∀ (K H E Shape Out Mem Ref : Type) (I V S : K → Type)
    (k l : K) (ks : List K) (zip : ZipCalls (CollectionM H) I V S)
    (traits : K → IteratorSizeTag) (native : FindallVectorRuntime (CollectionM H) E PType Out Mem Ref)
    (ops : ZipCollectOps H I V S (k :: l :: ks) E Shape Out)
    (f : TupleVals V (k :: l :: ks) → CollectionM H E)
    (a : I k) (b : I l) (rest : TupleVals I ks) (s : H)
    (axes : ∀ t, I t → List (Int × Int)) (len : ∀ t, I t → Nat),
    (reasonable = true →
      ReasonableArray (axes k a) (len k a) ∧ ReasonableArray (axes l b) (len l b) ∧
      ∀ t (x : I t), t ∈ ks → ReasonableArray (axes t x) (len t x)) →
    let g : ZipGen H I V (k :: l :: ks) E := ⟨f, ⟨.cons a (.cons b rest)⟩⟩
    let size := zipIteratorSizeFold ((k :: l :: ks).map traits)
    let result := (mapZip zip traits native ops f a b rest).run s
    match (ops.infer g).run s with
    | (.error e, after) => result = (.error e, after)
    | (.ok ty, after) =>
      if size == .sizeUnknown then
        match (findallAllocate native ty (int 0)).run after with
        | (.error e, final) => result = (.error e, final)
        | (.ok dest, ready) =>
          match (zippedValue zip g none).run ready with
          | (.error e, final) => result = (.error e, final)
          | (.ok none, final) => result = (.ok dest, final)
          | (.ok (some (value, st)), first) =>
            result = (do
              let out ← findallEmpty native dest (ops.typeOf value)
              findallPush native out value
              ops.growRest out g st).run first
      else
        match (ops.shape g size).run after with
        | (.error e, final) => result = (.error e, final)
        | (.ok shape, ready) =>
          match (zippedValue zip g none).run ready with
          | (.error e, final) => result = (.error e, final)
          | (.ok none, final) => result = (ops.arrayFor ty size shape).run final
          | (.ok (some (value, st)), first) =>
            result = (do
              let out ← ops.arrayFor (ops.typeOf value) size shape
              let target ← ops.resultType ty out
              ops.assertResult (← ops.collectFirst out value g st) target).run first

def zipMapProp : Prop := ZipMap false
def zipMapRprop : Prop := ZipMap true

theorem zipMapProven : zipMapProp := by
  intro K H E Shape Out Mem Ref I V S k l ks zip traits native ops f a b rest s axes len _
  simp only [mapZip, mapMany, JuliaLean.base.generator.generatorMany, id_eq, pure_bind,
    collectZip, collectionBind]
  let g : ZipGen H I V (k :: l :: ks) E := ⟨f, ⟨.cons a (.cons b rest)⟩⟩
  generalize hi : (ops.infer g).run s = inferred
  rcases inferred with ⟨inferred, after⟩
  cases inferred with
  | error _ => rfl
  | ok ty =>
    generalize ht : zipIteratorSizeFold ((k :: l :: ks).map traits) = size
    by_cases h : (size == .sizeUnknown) = true
    · simp only [if_pos h, JuliaLean.base.array.Completion2.growFirst, collectionBind]
      generalize ha : (findallAllocate native ty (int 0)).run after = allocated
      rcases allocated with ⟨allocated, ready⟩
      cases allocated with
      | error _ => rfl
      | ok dest =>
        simp only [collectionBind]
        generalize hz : (zippedValue zip g none).run ready = stepped
        rcases stepped with ⟨stepped, first⟩
        cases stepped with
        | error _ => rfl
        | ok value => cases value with
          | none => rfl
          | some pair =>
            cases pair
            dsimp only
            simp only [collectionBind]
    · simp only [if_neg h, collectionBind]
      generalize hs : (ops.shape g size).run after = shaped
      rcases shaped with ⟨shaped, ready⟩
      cases shaped with
      | error _ => rfl
      | ok shape =>
        simp only [collectionBind]
        generalize hz : (zippedValue zip g none).run ready = stepped
        rcases stepped with ⟨stepped, first⟩
        cases stepped with
        | error _ => rfl
        | ok value => cases value with
          | none => rfl
          | some pair =>
            cases pair
            dsimp only
            simp only [collectionBind]

theorem zipMapRweaken : zipMapProp → zipMapRprop :=
  fun h K H E Shape Out Mem Ref I V S k l ks zip traits native ops f a b rest s axes len _ =>
    h K H E Shape Out Mem Ref I V S k l ks zip traits native ops f a b rest s axes len
      (fun impossible => Bool.noConfusion impossible)

theorem zipMapRproven : zipMapRprop := zipMapRweaken zipMapProven

def entries : List Registry.Entry := [
  { id := "abstractarray-extended-3645-zip-collect", juliaFile := "base/abstractarray.jl"
    juliaFns := ["map(f, it, iters...)"]
    statement := "Builds a heterogeneous Zip and applies the mapper to its yielded tuple. The Zip iterator-size trait selects native empty-vector growth or shaped collection. Both branches preserve the first iterator, mapper or allocation failure."
    source := "base/abstractarray.jl:3645; base/generator.jl:37,44-49; base/iterators.jl:440-513; base/array.jl:833-853,914-920"
    status := .proven, prop := ``zipMapProp, thm := some ``zipMapProven
    rprop := some ``zipMapRprop, rweaken := some ``zipMapRweaken
    rstatus := .proven, rthm := some ``zipMapRproven },
  { id := "abstractarray-extended-3494", juliaFile := "base/abstractarray.jl"
    juliaFns := ["mapany(f, itr)"]
    statement := "The typed Any collector selects sized copy or unsized growth from the input trait. Each iterator step validates its pair and maps its value before writing. A sized copy checks the destination iterator before storing the mapped value."
    source := "base/abstractarray.jl:941-951,3494; base/generator.jl:44-49; base/array.jl:684-694", status := .proven
    prop := ``mapAnyRuntimeProp, thm := some ``mapAnyRuntimeProven
    rprop := some ``mapAnyRuntimeRprop, rweaken := some ``mapAnyRuntimeRweaken
    rstatus := .proven, rthm := some ``mapAnyRuntimeRproven },
  { id := "abstractarray-extended-3494-collect", juliaFile := "base/abstractarray.jl"
    juliaFns := ["mapany(f, itr)"]
    statement := "The sized typed collector calculates shape and allocates before copying the mapped generator. The unknown-size collector allocates once and pushes each generated value before advancing. The infinite trait has no typed collector."
    source := "base/abstractarray.jl:3494; base/array.jl:684-694", status := .proven
    prop := ``collectAnyProp, thm := some ``collectAnyProven
    rprop := some ``collectAnyRprop, rweaken := some ``collectAnyRweaken
    rstatus := .proven, rthm := some ``collectAnyRproven },
  { id := "abstractarray-extended-3494-list", juliaFile := "base/abstractarray.jl"
    juliaFns := ["mapany(f, itr)"]
    statement := "On a finite list iterator, the typed comprehension preserves every mapped value in input order and retains the first element failure."
    source := "base/abstractarray.jl:3494", status := .proven, prop := ``mapAnyProp
    thm := some ``mapAnyProven, rprop := some ``mapAnyRprop, rweaken := some ``mapAnyRweaken
    rstatus := .proven, rthm := some ``mapAnyRproven },
  { id := "abstractarray-extended-3645-list-pair", juliaFile := "base/abstractarray.jl"
    juliaFns := ["map(f, it, iters...)"]
    statement := "Mapping two finite list iterators stops at the shorter input and visits corresponding pairs in order."
    source := "base/abstractarray.jl:3645; base/generator.jl:37", status := .proven
    prop := ``mapTwoProp, thm := some ``mapTwoProven
    rprop := some ``mapTwoRprop, rweaken := some ``mapTwoRweaken
    rstatus := .proven, rthm := some ``mapTwoRproven }]

end JuliaLean.Proofs.base.abstractarray.ExtendedCollection
