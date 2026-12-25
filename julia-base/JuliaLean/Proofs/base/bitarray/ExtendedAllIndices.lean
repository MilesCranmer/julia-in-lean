import JuliaLean.base.bitarray
import JuliaLean.base.multidimensional
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.bitarray.ExtendedAllIndices

open JuliaLean JuliaLean.Reasonable JuliaLean.base.bitarray

private abbrev Heap := JuliaLean.base.array.MutableMemory U64
private abbrev Store (A : Type) := A → I64 → BitIndex → BitMutationM Unit
private abbrev indices := JuliaLean.base.array.intRange (int 1)

-- base/bitarray.jl:1666-1672: the caller supplies I, and c is the outer loop.
private def allMatrixIndices {A : Type} (store : Store A) (out : A) (b : BitMatrix) :
    BitMutationM Unit := do
  let mut k := int 1
  for c in indices (b.dims.getD 1 (int 0)) do
    for r in indices (b.dims.getD 0 (int 0)) do
      store out k (.cartesian [r, c])
      k := k + int 1

private def keys (b : BitMatrix) : List BitIndex :=
  (indices (b.dims.getD 1 (int 0))).flatMap fun c =>
    (indices (b.dims.getD 0 (int 0))).map fun r => .cartesian [r, c]

private def IndexedWrites (reasonable : Bool) : Prop :=
  ∀ (A : Type) (store : Store A) (out : A) (b : BitMatrix) (before : Heap),
    (reasonable = true → ReasonableArray (b.dims.map fun n => (1, n.val)) b.len.val.toNat) →
    (allMatrixIndices store out b).run before =
      ((keys b).foldlM (fun k key => do
        store out k key
        pure (k + int 1)) (int 1) >>= fun _ => pure ()).run before

def matrixIndicesProp : Prop := IndexedWrites false
def matrixIndicesRprop : Prop := IndexedWrites true

private theorem orderedWrites {A : Type} (store : Store A) (out : A) (rows cols : List I64) (k : I64) :
    (forIn cols k fun c k => do
        let k ← forIn rows k fun r k => do
          store out k (.cartesian [r, c])
          pure (.yield (k + int 1))
        pure (.yield k)) =
      (cols.flatMap (fun c => rows.map (fun r => BitIndex.cartesian [r, c]))).foldlM
        (fun k key => do store out k key; pure (k + int 1)) k := by
  have inner (c : I64) (n : I64) :
      (forIn rows n fun r k => do
          store out k (.cartesian [r, c])
          pure (.yield (k + int 1))) =
        (rows.map (fun r => BitIndex.cartesian [r, c])).foldlM
          (fun k key => do store out k key; pure (k + int 1)) n := by
    induction rows generalizing n with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.forIn_cons, List.map_cons, List.foldlM_cons, bind_assoc, pure_bind, ih]
  induction cols generalizing k with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.forIn_cons, List.flatMap_cons, List.foldlM_append, bind_assoc, pure_bind]
    rw [inner c k]
    exact congrArg _ (funext ih)

theorem matrixIndicesProven : matrixIndicesProp := by
  intro A store out b before _
  exact congrArg (fun loop : BitMutationM I64 => (loop >>= fun _ => pure ()).run before)
    (orderedWrites store out (indices (b.dims.getD 0 (int 0)))
      (indices (b.dims.getD 1 (int 0))) (int 1))

theorem matrixIndicesRweaken : matrixIndicesProp → matrixIndicesRprop :=
  fun h A store out b before _ => h A store out b before (fun impossible => Bool.noConfusion impossible)

theorem matrixIndicesRproven : matrixIndicesRprop := matrixIndicesRweaken matrixIndicesProven

section Generic

open JuliaLean.base.multidimensional (Rng CIs cartesianIndicesFirst nextindCartesian cartesianInc increment)

private def keyRanges {N : Nat} (b : BitArray N) : CIs :=
  (bitArraySizeRanked b).map fun n => (⟨int 1, int 1, n.val.toNat⟩ : Rng)

private def firstKey {N : Nat} (b : BitArray N) : BitIndex :=
  if N = 1 then .scalar (int 1) else .cartesian (cartesianIndicesFirst (keyRanges b))

private def nextKey {N : Nat} (b : BitArray N) : BitIndex → BitIndex
  | .scalar i => .scalar (i + int 1)
  | .cartesian i => .cartesian (nextindCartesian keyRanges (cartesianInc increment) b i)

-- base/bitarray.jl:1652-1658, with BitArray's native keys and nextind.
private def allGenericIndices {N : Nat} {A : Type} (store : Store A) (out : A)
    (b : BitArray N) : BitMutationM Unit := do
  let mut key := firstKey b
  for k in indices b.len do
    store out k key
    key := nextKey b key

private def writeKeys {A : Type} (store : Store A) (out : A) (next : BitIndex → BitIndex)
    (key : BitIndex) : List I64 → BitMutationM Unit
  | [] => pure ()
  | k :: ks => do
    store out k key
    writeKeys store out next (next key) ks

private theorem walkKeys {A : Type} (store : Store A) (out : A) (next : BitIndex → BitIndex)
    (key : BitIndex) (ks : List I64) :
    ((forIn ks key fun k key => do
      store out k key
      pure (.yield (next key))) >>= fun _ => pure ()) = writeKeys store out next key ks := by
  induction ks generalizing key with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.forIn_cons, writeKeys, bind_assoc, pure_bind]
    exact congrArg _ (funext fun () => ih (next key))

private def GenericWrites (reasonable : Bool) : Prop :=
  ∀ (N : Nat) (A : Type) (store : Store A) (out : A) (b : BitArray N) (before : Heap),
    (reasonable = true →
      ReasonableArray ((bitArraySizeRanked b).map fun n => (1, n.val)) b.len.val.toNat) →
    (allGenericIndices store out b).run before =
      (writeKeys store out (nextKey b) (firstKey b) (indices b.len)).run before

def genericIndicesProp : Prop := GenericWrites false
def genericIndicesRprop : Prop := GenericWrites true

theorem genericIndicesProven : genericIndicesProp := by
  intro N A store out b before _
  exact congrArg (fun loop : BitMutationM Unit => loop.run before)
    (walkKeys store out (nextKey b) (firstKey b) (indices b.len))

theorem genericIndicesRweaken : genericIndicesProp → genericIndicesRprop :=
  fun h N A store out b before _ => h N A store out b before (fun impossible => Bool.noConfusion impossible)

theorem genericIndicesRproven : genericIndicesRprop := genericIndicesRweaken genericIndicesProven

end Generic

open JuliaLean.base.array (mutableGet mutableLength)

private def writeAll {A : Type} (store : Store A) (out : A) (b : BitArray N) :
    BitMutationM Unit :=
  if N = 1 then
    for i in indices b.len do store out i (.scalar i)
  else if h : N = 2 then allMatrixIndices store out (show BitArray 2 from h ▸ b)
  else allGenericIndices store out b

private def scan {A : Type} (store : Store A) (out : A) (b : BitArray N) :
    BitMutationM A := do
  let bc := b.chunks
  let sizes := bitArraySizeRanked b
  let mut word := int 1
  let mut coord := int 1
  let mut index := int 1
  let mut remaining := List.replicate (N - 1) (int 1)
  let mut bits ← mutableGet bc word
  while true do
    while bits == u64 0 do
      if word == (← mutableLength bc) then return out
      coord := coord + int 64
      word := word + int 1
      bits ← mutableGet bc word
    let tz := JuliaLean.base.int.trailing_zeros bits
    bits := blsr bits
    let (first, rest) := overflowInd (coord + tz) remaining sizes
    store out index (if rest.isEmpty then toIndEmpty first rest else toInd first rest)
    index := index + int 1
    coord := first - tz
    remaining := rest
  return out

private def countBits (b : BitArray N) : BitMutationM I64 :=
  Models1Group16.countMachine b (int 0)

private def fillFound {A : Type} (store : Store A) (out : A) (b : BitArray N) (count : I64) :
    BitMutationM A := do
  if count = int 0 then return out
  if count = b.len then
    writeAll store out b
    return out
  scan store out b

private def findAll {A : Type} (allocate : Nat → I64 → BitMutationM A) (store : Store A)
    (b : BitArray N) : BitMutationM A := do
  let count ← countBits b
  let out ← allocate N count
  fillFound store out b count

private theorem runBind {A B : Type} (a : BitMutationM A) (k : A → BitMutationM B)
    (s : Heap) : ((a >>= k).run s) = match a.run s with
      | (.ok x, after) => (k x).run after
      | (.error e, after) => (.error e, after) := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases a s with
  | mk result after => cases result <;> rfl

private def FindAll (predicate reasonable : Bool) : Prop :=
  ∀ (N : Nat) (A : Type) (allocate : Nat → I64 → BitMutationM A)
    (store : Store A) (b : BitArray N) (s : Heap),
    (reasonable = true →
      ReasonableArray ((bitArraySizeRanked b).map fun d => (1, d.val)) b.len.val.toNat) →
    let actual := (if predicate then bitArrayFindAllNotZero (findAll allocate store) b
      else findAll allocate store b).run s
    match (countBits b).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok count, after) =>
      match (allocate N count).run after with
      | (.error e, final) => actual = (.error e, final)
      | (.ok out, ready) =>
        if count = int 0 then actual = (.ok out, ready)
        else if count = b.len then actual = (show BitMutationM A from do
          writeAll store out b
          pure out).run ready
        else actual = (scan store out b).run ready

def findAllProp : Prop := FindAll false false
def findAllRprop : Prop := FindAll false true
def findAllNotZeroProp : Prop := FindAll true false
def findAllNotZeroRprop : Prop := FindAll true true

private theorem findProof (predicate : Bool) : FindAll predicate false := by
  intro N A allocate store b s _
  cases predicate <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, bitArrayFindAllNotZero, findAll, runBind]
  all_goals
    rcases (countBits b).run s with ⟨result, after⟩
    cases result with
    | error e => rfl
    | ok count =>
      dsimp only
      rcases (allocate N count).run after with ⟨result, ready⟩
      cases result with
      | error e => rfl
      | ok out =>
        by_cases hz : count = int 0
        · simp only [fillFound, if_pos hz] <;> rfl
        · by_cases hf : count = b.len
          · simp only [fillFound, if_neg hz, if_pos hf, runBind]
          · simp only [fillFound, if_neg hz, if_neg hf] <;> rfl

theorem findAllProven : findAllProp := findProof false
theorem findAllNotZeroProven : findAllNotZeroProp := findProof true

theorem findAllRweaken : findAllProp → findAllRprop :=
  fun h N A alloc store b s _ => h N A alloc store b s (fun impossible => Bool.noConfusion impossible)

theorem findAllNotZeroRweaken : findAllNotZeroProp → findAllNotZeroRprop :=
  fun h N A alloc store b s _ => h N A alloc store b s (fun impossible => Bool.noConfusion impossible)

theorem findAllRproven : findAllRprop := findAllRweaken findAllProven
theorem findAllNotZeroRproven : findAllNotZeroRprop := findAllNotZeroRweaken findAllNotZeroProven

private abbrev NativeRange := JuliaLean.base.range.UnitRange I64

private def vectorRange (b : BitArray 1) : BitMutationM NativeRange :=
  Models1Group16.resizeLiftRange (JuliaLean.base.range.colon_T_T_Real (int 1) b.len)

private def broadcastIndices {D V Plan R : Type}
    (dotview : D → BitMutationM V)
    (broadcasted : (I64 → I64) → NativeRange → BitMutationM Plan)
    (materialize : V → Plan → BitMutationM R) (dest : D) (b : BitArray 1) :
    BitMutationM R := do
  let slice ← dotview dest
  let range ← vectorRange b
  let plan ← broadcasted id range
  materialize slice plan

private def VectorBroadcast (reasonable : Bool) : Prop :=
  ∀ (D V Plan R : Type) (dotview : D → BitMutationM V)
    (broadcasted : (I64 → I64) → NativeRange → BitMutationM Plan)
    (materialize : V → Plan → BitMutationM R) (dest : D) (b : BitArray 1) (s : Heap),
    (reasonable = true → ReasonableArray [(1, b.len.val)] b.len.val.toNat) →
    let actual := (broadcastIndices dotview broadcasted materialize dest b).run s
    match (dotview dest).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok slice, after) =>
      match (vectorRange b).run after with
      | (.error e, final) => actual = (.error e, final)
      | (.ok range, ready) =>
        match (broadcasted id range).run ready with
        | (.error e, final) => actual = (.error e, final)
        | (.ok plan, start) => actual = (materialize slice plan).run start

def vectorBroadcastProp : Prop := VectorBroadcast false
def vectorBroadcastRprop : Prop := VectorBroadcast true

theorem vectorBroadcastProven : vectorBroadcastProp := by
  intro D V Plan R dotview broadcasted materialize dest b s _
  simp only [broadcastIndices, runBind]
  split <;> simp_all only
  split <;> simp_all only
  split <;> simp_all only

theorem vectorBroadcastRweaken : vectorBroadcastProp → vectorBroadcastRprop :=
  fun h D V P R view bc mat dest b s _ =>
    h D V P R view bc mat dest b s (fun impossible => Bool.noConfusion impossible)

theorem vectorBroadcastRproven : vectorBroadcastRprop :=
  vectorBroadcastRweaken vectorBroadcastProven

def entries : List Registry.Entry := [
  { id := "bitarray-extended-1661-1663", juliaFile := "base/bitarray.jl"
    juliaFns := ["allindices!(I, B::BitVector)"]
    source := "base/bitarray.jl:1661-1663; src/julia-syntax.scm:2248-2255"
    statement := "Builds the colon view before evaluating the native index range, then materializes an identity broadcast into the view. Returns the selected materializer's result and preserves earlier effects if a call fails."
    status := .proven, prop := ``vectorBroadcastProp, thm := some ``vectorBroadcastProven
    rstatus := .proven, rprop := some ``vectorBroadcastRprop, rweaken := some ``vectorBroadcastRweaken
    rthm := some ``vectorBroadcastRproven },
  { id := "bitarray-extended-1688-1714", juliaFile := "base/bitarray.jl"
    juliaFns := ["findall(B::BitArray)"], source := "base/bitarray.jl:1688-1714"
    statement := "Counts set bits before allocating the result. A zero count skips writes, a full count enumerates the ranked keys, and a mixed count scans set bits and carries the normalized coordinate between words."
    status := .proven, prop := ``findAllProp, thm := some ``findAllProven
    rstatus := .proven, rprop := some ``findAllRprop, rweaken := some ``findAllRweaken
    rthm := some ``findAllRproven },
  { id := "bitarray-extended-1717", juliaFile := "base/bitarray.jl"
    juliaFns := ["findall(::typeof(!iszero), B::BitArray)"], source := "base/bitarray.jl:1688-1717"
    statement := "The specialized predicate uses the same ranked packed scan, including allocation, zero and full count branches, and storage effects."
    status := .proven, prop := ``findAllNotZeroProp, thm := some ``findAllNotZeroProven
    rstatus := .proven, rprop := some ``findAllNotZeroRprop, rweaken := some ``findAllNotZeroRweaken
    rthm := some ``findAllNotZeroRproven },
  { id := "bitarray-extended-1652-1658", juliaFile := "base/bitarray.jl"
    juliaFns := ["allindices!(I, B::BitArray)"], source := "base/bitarray.jl:1652-1658"
    statement := "The first key comes from the native BitArray axes. Each successful store advances the native key and the linear destination position; the first failed store preserves the preceding effects."
    status := .proven, prop := ``genericIndicesProp, thm := some ``genericIndicesProven
    rprop := some ``genericIndicesRprop, rweaken := some ``genericIndicesRweaken
    rstatus := .proven, rthm := some ``genericIndicesRproven },
  { id := "bitarray-extended-1666-1672", juliaFile := "base/bitarray.jl"
    juliaFns := ["allindices!(I, B::BitMatrix)"], source := "base/bitarray.jl:1666-1672"
    statement := "Matrix index enumeration writes into the supplied destination in column-major order, using successive one-based positions and retaining the first failed store and its effects."
    status := .proven, prop := ``matrixIndicesProp, thm := some ``matrixIndicesProven
    rprop := some ``matrixIndicesRprop, rweaken := some ``matrixIndicesRweaken
    rstatus := .proven, rthm := some ``matrixIndicesRproven }]

end JuliaLean.Proofs.base.bitarray.ExtendedAllIndices
