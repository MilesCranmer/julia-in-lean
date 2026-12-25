import JuliaLean.base.bitarray
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types
import JuliaLean.base.multidimensional

namespace JuliaLean.Proofs.base.bitarray.ExtendedIteratorConstructors

open JuliaLean JuliaLean.Reasonable JuliaLean.base.bitarray
open JuliaLean.base.array (mutableLength)
open JuliaLean.base.bitarray.Models1Group15 (AllocationData Dims nativeTupleUndef)

private abbrev Heap := JuliaLean.base.array.MutableMemory U64

private structure CacheOps (I S C P X : Type) where
  allocate : Nat → BitMutationM C
  step : I → Option S → BitMutationM (Option (X × S))
  set : C → X → I64 → BitMutationM Unit
  pad : C → I64 → I64 → BitMutationM Unit
  get : C → I64 → BitMutationM Bool
  pointer : C → I64 → P
  load : P → I64 → BitMutationM U64

private def streamCache {I S C P X B : Type} (cache : CacheOps I S C P X) (c : C)
    (flush : B → C → I64 → I64 → BitMutationM B) (initial : B) (iter : I) : BitMutationM B := do
  let mut b := initial
  let mut i := int 1
  let mut word := int 1
  let mut next ← cache.step iter none
  while next.isSome do
    match next with
    | none => pure ()
    | some (item, state) =>
      cache.set c item i
      i := i + int 1
      if i > bitCacheSize then
        b ← flush b c word bitCacheSize
        word := word + bitCacheChunks
        i := int 1
      next ← cache.step iter (some state)
  if i > int 1 then
    cache.pad c i bitCacheSize
    b ← flush b c word (i - int 1)
  return b

private def fillAllocated {I S C P X : Type} (cache : CacheOps I S C P X)
    (c : C) (b : BitArray N) (iter : I) : BitMutationM (BitArray N) :=
  streamCache cache c (fun b c word _ => do
    dumpBitCache b.chunks word c cache.get cache.pointer cache.load mutableLength
    pure b) b iter

private def fillCache {I S C P X : Type} (cache : CacheOps I S C P X)
    (b : BitArray N) (iter : I) : BitMutationM (BitArray N) := do
  fillAllocated cache (← cache.allocate (64 * 64)) b iter

private def fromShape {I S C P X : Type} (rt : AllocationData)
    (dims : I → BitMutationM (Dims N)) (cache : CacheOps I S C P X) (iter : I) :
    BitMutationM (BitArray N) := do
  let ds ← dims iter
  let b ← nativeTupleUndef rt ds
  fillCache cache b iter

private def vectorDims {I : Type} (length : I → BitMutationM I64) (iter : I) :
    BitMutationM (Dims 1) := do
  return ⟨[← length iter], rfl⟩

private theorem runBind {A B : Type} (act : BitMutationM A) (next : A → BitMutationM B)
    (s : Heap) : ((act >>= next).run s) = match act.run s with
      | (.ok a, after) => (next a).run after
      | (.error e, after) => (.error e, after) := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases act s with
  | mk result after => cases result <;> rfl

private def Shape (reasonable : Bool) : Prop :=
  ∀ (I S C P X : Type) (N : Nat) (rt : AllocationData) (dims : I → BitMutationM (Dims N))
    (cache : CacheOps I S C P X) (iter : I) (s : Heap),
    (reasonable = true → ∀ ds after, (dims iter).run s = (.ok ds, after) →
      ReasonableShape (ds.val.map (·.val))) →
    let actual := (fromShape rt dims cache iter).run s
    match (dims iter).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok ds, after) =>
      match (nativeTupleUndef rt ds).run after with
      | (.error e, final) => actual = (.error e, final)
      | (.ok b, ready) => actual = (fillCache cache b iter).run ready

def shapeProp : Prop := Shape false
def shapeRprop : Prop := Shape true

theorem shapeProven : shapeProp := by
  intro I S C P X N rt dims cache iter s _
  simp only [fromShape, runBind]
  split <;> simp_all only
  split <;> simp_all only

theorem shapeRweaken : shapeProp → shapeRprop :=
  fun h I S C P X N rt dims cache iter s _ => h I S C P X N rt dims cache iter s
    (fun impossible => Bool.noConfusion impossible)

theorem shapeRproven : shapeRprop := shapeRweaken shapeProven

private def Length (reasonable : Bool) : Prop :=
  ∀ (I S C P X : Type) (rt : AllocationData) (length : I → BitMutationM I64)
    (cache : CacheOps I S C P X) (iter : I) (s : Heap),
    (reasonable = true → ∀ n after, (length iter).run s = (.ok n, after) →
      ReasonableArray [(1, n.val)] n.val.toNat) →
    let actual := (fromShape rt (vectorDims length) cache iter).run s
    match (length iter).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok n, after) =>
      match (nativeTupleUndef rt (N := 1) ⟨[n], rfl⟩).run after with
      | (.error e, final) => actual = (.error e, final)
      | (.ok b, ready) => actual = (fillCache cache b iter).run ready

def lengthProp : Prop := Length false
def lengthRprop : Prop := Length true

theorem lengthProven : lengthProp := by
  intro I S C P X rt length cache iter s _
  simp only [fromShape, vectorDims, bind_assoc, pure_bind, runBind]
  split <;> simp_all only
  split <;> simp_all only

theorem lengthRweaken : lengthProp → lengthRprop :=
  fun h I S C P X rt length cache iter s _ => h I S C P X rt length cache iter s
    (fun impossible => Bool.noConfusion impossible)

theorem lengthRproven : lengthRprop := lengthRweaken lengthProven

private def Fill (reasonable : Bool) : Prop :=
  ∀ (I S C P X : Type) (N : Nat) (cache : CacheOps I S C P X) (b : BitArray N)
    (iter : I) (s : Heap),
    (reasonable = true →
      ReasonableArray ((bitArraySizeRanked b).map fun d => (1, d.val)) b.len.val.toNat) →
    let actual := (fillCache cache b iter).run s
    match (cache.allocate 4096).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok c, after) => actual = (fillAllocated cache c b iter).run after

def fillProp : Prop := Fill false
def fillRprop : Prop := Fill true

theorem fillProven : fillProp := by
  intro I S C P X N cache b iter s _
  simp only [fillCache, runBind]
  split <;> simp_all only

theorem fillRweaken : fillProp → fillRprop :=
  fun h I S C P X N cache b iter s _ => h I S C P X N cache b iter s
    (fun impossible => Bool.noConfusion impossible)

theorem fillRproven : fillRprop := fillRweaken fillProven

private def initialUnknown (rt : AllocationData) : BitMutationM BitVector := do
  let b ← nativeTupleUndef rt ⟨[bitCacheSize], rfl⟩
  bitVectorEmptyBang deleteChunkEnd b

private def flushUnknown {I S C P X : Type} (cache : CacheOps I S C P X)
    (b : BitVector) (c : C) (word used : I64) : BitMutationM BitVector := do
  let b ← Models1Group16.resizeLast b (b.len + used)
  dumpBitCache b.chunks word c cache.get cache.pointer cache.load mutableLength
  return b

private def unknownIterator {I S C P X : Type} (rt : AllocationData)
    (cache : CacheOps I S C P X) (iter : I) : BitMutationM BitVector := do
  let b ← initialUnknown rt
  let c ← cache.allocate 4096
  streamCache cache c (flushUnknown cache) b iter

private def Unknown (reasonable : Bool) : Prop :=
  ∀ (I S C P X : Type) (rt : AllocationData) (cache : CacheOps I S C P X)
    (iter : I) (axes : I → List (Int × Int)) (len : I → Nat) (s : Heap),
    (reasonable = true → ReasonableArray (axes iter) (len iter)) →
    let actual := (unknownIterator rt cache iter).run s
    match (initialUnknown rt).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok b, after) =>
      match (cache.allocate 4096).run after with
      | (.error e, final) => actual = (.error e, final)
      | (.ok c, ready) => actual = (streamCache cache c (flushUnknown cache) b iter).run ready

def unknownProp : Prop := Unknown false
def unknownRprop : Prop := Unknown true

theorem unknownProven : unknownProp := by
  intro I S C P X rt cache iter axes n s _
  simp only [unknownIterator, runBind]
  split <;> simp_all only
  split <;> simp_all only

theorem unknownRweaken : unknownProp → unknownRprop :=
  fun h I S C P X rt cache iter axes n s _ =>
    h I S C P X rt cache iter axes n s (fun impossible => Bool.noConfusion impossible)

theorem unknownRproven : unknownRprop := unknownRweaken unknownProven

open JuliaLean.base.iterators (TupleVals ZipCalls zipIterateAll)
open JuliaLean.base.multidimensional (CI CIs cartesianIterateFirst cartesianIterateNext
  incEmpty incSingle)

private def advanceCartesian : CI → CIs → Bool × CI
  | [], _ => incEmpty
  | _, [] => incEmpty
  | [i], [r] => incSingle i r
  | i :: is, r :: rs =>
    if i != r.last then (true, (i + r.step) :: is)
    else
      let (valid, tail) := advanceCartesian is rs
      (valid, r.start :: tail)

private def zipShaped {I X S : Type}
    (step : I → Option S → BitMutationM (Option (X × S)))
    (done : I → Option S → BitMutationM (Option Bool)) :
    ZipCalls BitMutationM (fun b : Bool => if b then CIs else I)
      (fun b => if b then CI else X) (fun b => if b then CI else S) where
  run b := match b with
    | true => fun region next => pure (match next with
        | none => cartesianIterateFirst region
        | some index => cartesianIterateNext advanceCartesian region index)
    | false => step
  done b := match b with
    | true => fun _ _ => pure none
    | false => done

private def fillShaped {I X S : Type} (N : Nat)
    (step : I → Option S → BitMutationM (Option (X × S)))
    (done : I → Option S → BitMutationM (Option Bool))
    (set : BitArray N → CI → X → BitMutationM Unit)
    (b : BitArray N) (region : CIs) (iter : I) : BitMutationM (BitArray N) := do
  let zip := zipShaped step done
  let operands := (TupleVals.cons region (.cons iter .nil) :
    TupleVals (fun b : Bool => if b then CIs else I) [true, false])
  let mut x ← zipIterateAll zip operands (.cons none (.cons none .nil))
  while x.isSome do
    match x with
    | none => pure ()
    | some (.cons key (.cons item .nil), .cons pos (.cons state .nil)) =>
      set b key item
      x ← zipIterateAll zip operands (.cons (some pos) (.cons (some state) .nil))
  return b

open JuliaLean.base.multidimensional.Models1Group6 (NativeBounds.checkCartesian
  NativeBounds.Axis.oneTo NativeBitAssigned.sub2ind)
open JuliaLean.base.bitarray.Models1Group16 (checkBounds resizeLiftRange)

private def setCartesian {X : Type} (convert : X → BitMutationM Bool)
    (b : BitArray N) (key : CI) (value : X) : BitMutationM Unit := do
  match key with
  | [i] =>
    let _ ← bitArraySetIndex checkBounds convert b value i
  | _ =>
    let axes := (bitArraySizeRanked b).map JuliaLean.base.range.unchecked_oneto
    unless ← resizeLiftRange (NativeBounds.checkCartesian (axes.map NativeBounds.Axis.oneTo) key) do
      throw .bounds
    let i ← match NativeBitAssigned.sub2ind axes key with
      | .ok i => pure i
      | .error (.dimensionMismatch msg) => throw (.dimensionMismatch msg)
      | .error (.canonicalIndex fn _) => throw (.method fn)
      | .error (.errorException msg) => throw (.argument msg)
      | .error (.assertionError msg) => throw (.assertion msg)
      | .error (.showError e) => throw (.showError e)
      | .error (.julia e) => resizeLiftRange (.error (.jl e))
    unsafeBitSetIndex b.chunks (← convert value) i

private def shapedIterable {I X S : Type} {N : Nat} (rt : AllocationData)
    (size : I → BitMutationM (Dims N)) (region : I → BitMutationM CIs)
    (step : I → Option S → BitMutationM (Option (X × S)))
    (done : I → Option S → BitMutationM (Option Bool))
    (convert : X → BitMutationM Bool)
    (iter : I) : BitMutationM (BitArray N) := do
  let ds ← size iter
  let b ← nativeTupleUndef rt ds
  let indices ← region iter
  fillShaped N step done (setCartesian convert) b indices iter

private def ShapedIterable (reasonable : Bool) : Prop :=
  ∀ (I X S : Type) (N : Nat) (rt : AllocationData) (size : I → BitMutationM (Dims N))
    (region : I → BitMutationM CIs)
    (step : I → Option S → BitMutationM (Option (X × S)))
    (done : I → Option S → BitMutationM (Option Bool))
    (convert : X → BitMutationM Bool)
    (iter : I) (s : Heap),
    (reasonable = true →
      (∀ ds after, (size iter).run s = (.ok ds, after) → ReasonableShape (ds.val.map (·.val))) ∧
      (∀ before rs after, (region iter).run before = (.ok rs, after) →
        ReasonableAxes (rs.map fun r => (r.start.val, r.last.val)))) →
    let actual := (shapedIterable rt size region step done convert iter).run s
    match (size iter).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok ds, after) =>
      match (nativeTupleUndef rt ds).run after with
      | (.error e, final) => actual = (.error e, final)
      | (.ok b, ready) =>
        match (region iter).run ready with
        | (.error e, final) => actual = (.error e, final)
        | (.ok indices, start) =>
          actual = (fillShaped N step done (setCartesian convert) b indices iter).run start

def shapedIterableProp : Prop := ShapedIterable false
def shapedIterableRprop : Prop := ShapedIterable true

theorem shapedIterableProven : shapedIterableProp := by
  intro I X S N rt size region step done convert iter s _
  simp only [shapedIterable, runBind]
  split <;> simp_all only
  split <;> simp_all only
  split <;> simp_all only

theorem shapedIterableRweaken : shapedIterableProp → shapedIterableRprop :=
  fun h I X S N rt size region step done convert iter s _ =>
    h I X S N rt size region step done convert iter s (fun impossible => Bool.noConfusion impossible)

theorem shapedIterableRproven : shapedIterableRprop := shapedIterableRweaken shapedIterableProven

def entries : List Registry.Entry := [
  { id := "bitarray-extended-576-582", juliaFile := "base/bitarray.jl"
    juliaFns := ["gen_bitarray(::HasShape, itr)"]
    source := "base/bitarray.jl:576-582; base/iterators.jl:440-460; base/multidimensional.jl:445-486"
    statement := "Allocates the packed array before obtaining the Cartesian iteration region. Lazy zip controls iterator advancement, and each assignment checks the Cartesian bounds before conversion and packed storage."
    status := .proven, prop := ``shapedIterableProp, thm := some ``shapedIterableProven,
    rprop := some ``shapedIterableRprop, rweaken := some ``shapedIterableRweaken, rstatus := .proven,
    rthm := some ``shapedIterableRproven },
  { id := "bitarray-extended-607-632", juliaFile := "base/bitarray.jl"
    juliaFns := ["gen_bitarray_from_itr(itr)"]
    source := "base/bitarray.jl:607-632,804-825"
    statement := "Allocates and empties the initial packed vector before allocating its Bool cache. Each cache flush grows by the number of values being committed, then packs the block; failure preserves earlier effects."
    status := .proven, prop := ``unknownProp, thm := some ``unknownProven,
    rprop := some ``unknownRprop, rweaken := some ``unknownRweaken, rstatus := .proven,
    rthm := some ``unknownRproven },
  { id := "bitarray-extended-634-656", juliaFile := "base/bitarray.jl"
    juliaFns := ["fill_bitarray_from_itr!(B::BitArray, itr)"]
    source := "base/bitarray.jl:634-656"
    statement := "Allocates the Bool cache before requesting the first iterator element. The cache loop stores each value in source order, dumps full blocks, and pads and dumps the final partial block."
    status := .proven, prop := ``fillProp, thm := some ``fillProven,
    rprop := some ``fillRprop, rweaken := some ``fillRweaken, rstatus := .proven,
    rthm := some ``fillRproven },
  { id := "bitarray-extended-585-588", juliaFile := "base/bitarray.jl"
    juliaFns := ["gen_bitarray(::HasShape, itr::Generator)"]
    source := "base/bitarray.jl:585-588,634-656"
    statement := "The effectful shape query and native ranked allocation precede the packed cache fill. Either failure prevents advancing the generator."
    status := .proven, prop := ``shapeProp, thm := some ``shapeProven,
    rprop := some ``shapeRprop, rweaken := some ``shapeRweaken, rstatus := .proven,
    rthm := some ``shapeRproven },
  { id := "bitarray-extended-589-592", juliaFile := "base/bitarray.jl"
    juliaFns := ["gen_bitarray(::HasLength, itr)"]
    source := "base/bitarray.jl:589-592,634-656"
    statement := "The length query precedes one-dimensional allocation and effects of the packed cache fill. Length and allocation failures stop before iteration."
    status := .proven, prop := ``lengthProp, thm := some ``lengthProven,
    rprop := some ``lengthRprop, rweaken := some ``lengthRweaken, rstatus := .proven,
    rthm := some ``lengthRproven }]

end JuliaLean.Proofs.base.bitarray.ExtendedIteratorConstructors
