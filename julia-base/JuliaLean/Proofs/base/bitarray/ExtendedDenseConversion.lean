import JuliaLean.base.bitarray
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.bitarray.ExtendedDenseConversion

open JuliaLean JuliaLean.base.bitarray JuliaLean.Reasonable

private abbrev Heap := JuliaLean.base.array.MutableMemory U64
private abbrev Error := JuliaLean.base.array.Error
private abbrev Store (A : Type) := A → Bool → I64 → BitMutationM Unit
private abbrev indices := JuliaLean.base.array.intRange (int 1)

private theorem runBind {A B : Type} (action : BitMutationM A) (next : A → BitMutationM B)
    (s : Heap) : ((action >>= next).run s) =
      match action.run s with
      | (.ok x, after) => (next x).run after
      | (.error e, after) => (.error e, after) := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases action s with
  | mk result after => cases result <;> rfl

private def storeBits {A : Type} (store : Store A) (dest : A) (chunks : Nat) :
    List I64 → BitMutationM A
  | [] => pure dest
  | k :: ks => do
    let x ← unsafeBitGetIndex chunks k
    store dest x k
    storeBits store dest chunks ks

private theorem storeBits_eq {A : Type} (store : Store A) (dest : A) (chunks : Nat)
    (ks : List I64) :
    (do
      for k in ks do
        let x ← unsafeBitGetIndex chunks k
        let _ ← (store dest x k >>= fun _ => pure dest)
        pure ()
      return dest : BitMutationM A) = storeBits store dest chunks ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.forIn_cons, storeBits, bind_assoc, pure_bind]
    exact congrArg _ (funext fun x => congrArg _ (funext fun () => by
      simpa only [bind_assoc, pure_bind] using ih))

-- size(B) is [B.len] for a BitVector; only higher ranks store a dims field.
private def convertPacked {A : Type} {N : Nat} (allocate : List I64 → BitMutationM A)
    (length : A → I64) (store : Store A) (b : BitArray N) : BitMutationM A :=
  arrayFromBitArray (N := N) allocate length (fun out value i => do store out value i; pure out)
    { b with dims := bitArraySizeRanked b }

private def Conversion (reasonable : Bool) : Prop :=
  ∀ (N : Nat) (A : Type) (allocate : List I64 → BitMutationM A)
    (length : A → I64) (store : Store A) (b : BitArray N) (before : Heap),
    (reasonable = true →
      ReasonableArray ((bitArraySizeRanked b).map fun n => (1, n.val)) b.len.val.toNat) →
    let actual := (convertPacked allocate length store b).run before
    match (allocate (bitArraySizeRanked b)).run before with
    | (.error e, after) => actual = (.error e, after)
    | (.ok out, after) => actual = (storeBits store out b.chunks (indices (length out))).run after

def conversionProp : Prop := Conversion false
def conversionRprop : Prop := Conversion true

theorem conversionProven : conversionProp := by
  intro N A allocate length store b before _
  unfold convertPacked arrayFromBitArray
  rw [runBind]
  cases h : (allocate (bitArraySizeRanked b)).run before with
  | mk result after =>
    cases result with
    | error e => rfl
    | ok dest =>
      exact congrArg (fun action : BitMutationM A => action.run after)
        (storeBits_eq store dest b.chunks (indices (length dest)))

theorem conversionRweaken : conversionProp → conversionRprop :=
  fun h N A alloc length store b s _ => h N A alloc length store b s
    (fun impossible => Bool.noConfusion impossible)

theorem conversionRproven : conversionRprop := conversionRweaken conversionProven

private def arrayInput {N : Nat} (b : BitArray N) : Prop :=
  ReasonableArray ((bitArraySizeRanked b).map fun n => (1, n.val)) b.len.val.toNat

private def scalarDivide {N : Nat} {A X R : Type} (left : Bool)
    (allocate : List I64 → BitMutationM A) (length : A → I64) (store : Store A)
    (rightOp : A → X → BitMutationM R) (leftOp : X → A → BitMutationM R)
    (b : BitArray N) (x : X) : BitMutationM R :=
  if left then bitArrayDivideLeft (convertPacked allocate length store) leftOp x b
  else bitArrayDivideRight (convertPacked allocate length store) rightOp b x

private def ScalarDivision (left reasonable : Bool) : Prop :=
  ∀ (N : Nat) (A X R : Type) (allocate : List I64 → BitMutationM A) (length : A → I64)
    (store : Store A) (rightOp : A → X → BitMutationM R) (leftOp : X → A → BitMutationM R)
    (b : BitArray N) (x : X) (s : Heap), (reasonable = true → arrayInput b) →
    let actual := (scalarDivide left allocate length store rightOp leftOp b x).run s
    match (convertPacked allocate length store b).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok a, after) => actual = (if left then leftOp x a else rightOp a x).run after

private theorem scalarDivision (left reasonable : Bool) : ScalarDivision left reasonable := by
  intro N A X R allocate length store rightOp leftOp b x s _
  cases left <;> simp only [scalarDivide, Bool.false_eq_true, if_false, if_pos rfl,
    if_pos True.intro, bitArrayDivideLeft, bitArrayDivideRight, runBind]
  all_goals
    generalize (convertPacked allocate length store b).run s = result
    rcases result with ⟨outcome, after⟩
    cases outcome <;> rfl

private theorem weakenScalarDivision (left : Bool) :
    ScalarDivision left false → ScalarDivision left true :=
  fun h N A X R alloc length store rightOp leftOp b x s _ =>
    h N A X R alloc length store rightOp leftOp b x s (fun impossible => Bool.noConfusion impossible)

def divideRightProp : Prop := ScalarDivision false false
def divideRightRprop : Prop := ScalarDivision false true
theorem divideRightProven : divideRightProp := scalarDivision false false
theorem divideRightRweaken : divideRightProp → divideRightRprop := weakenScalarDivision false
theorem divideRightRproven : divideRightRprop := divideRightRweaken divideRightProven

def divideLeftProp : Prop := ScalarDivision true false
def divideLeftRprop : Prop := ScalarDivision true true
theorem divideLeftProven : divideLeftProp := scalarDivision true false
theorem divideLeftRweaken : divideLeftProp → divideLeftRprop := weakenScalarDivision true
theorem divideLeftRproven : divideLeftRprop := divideLeftRweaken divideLeftProven

-- The generated / and \ methods share the same conversion order, including mixed ranks.
private def binaryDivide {N M : Nat} {A R : Type} (allocate : List I64 → BitMutationM A)
    (length : A → I64) (store : Store A) (op : A → A → BitMutationM R)
    (a : BitArray N) (b : BitArray M) : BitMutationM R := do
  op (← convertPacked allocate length store a) (← convertPacked allocate length store b)

private def BinaryDivision (reasonable : Bool) : Prop :=
  ∀ (N M : Nat) (A R : Type) (allocate : List I64 → BitMutationM A) (length : A → I64)
    (store : Store A) (op : A → A → BitMutationM R)
    (a : BitArray N) (b : BitArray M) (s : Heap),
    (reasonable = true → arrayInput a ∧ arrayInput b) →
    let actual := (binaryDivide allocate length store op a b).run s
    match (convertPacked allocate length store a).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok left, afterLeft) =>
      match (convertPacked allocate length store b).run afterLeft with
      | (.error e, after) => actual = (.error e, after)
      | (.ok right, after) => actual = (op left right).run after

def divideArraysProp : Prop := BinaryDivision false
def divideArraysRprop : Prop := BinaryDivision true

theorem divideArraysProven : divideArraysProp := by
  intro N M A R allocate length store op a b s _
  simp only [binaryDivide, runBind]
  split <;> simp_all only
  all_goals split <;> simp_all only

theorem divideArraysRweaken : divideArraysProp → divideArraysRprop :=
  fun h N M A R alloc length store op a b s _ =>
    h N M A R alloc length store op a b s (fun impossible => Bool.noConfusion impossible)

theorem divideArraysRproven : divideArraysRprop := divideArraysRweaken divideArraysProven

private structure DenseOps (A : Type) where
  allocate : List I64 → BitMutationM A
  size : A → I64
  store : Store A
  readLength : A → BitMutationM I64
  growBack : A → I64 → BitMutationM Unit
  growFront : A → I64 → BitMutationM Unit
  copy : A → I64 → A → I64 → I64 → BitMutationM Unit

private def insertDense {A : Type} (front : Bool) (ops : DenseOps A) (a items : A) :
    BitMutationM A :=
  if front then
    JuliaLean.base.array.prependVector (fun _ => false) pure (fun _ _ => false)
      (fun _ items => pure items) ops.readLength ops.growFront ops.readLength ops.copy a items
  else
    JuliaLean.base.array.appendVector (fun _ => false) pure ops.readLength pure
      ops.growBack ops.readLength (fun _ => pure (int 1)) ops.copy a items

private def insertPacked {A : Type} (front : Bool) (ops : DenseOps A) (a : A) (b : BitVector) :
    BitMutationM A := do
  let items ← convertPacked ops.allocate ops.size ops.store b
  insertDense front ops a items

private def DenseInsertion (front reasonable : Bool) : Prop :=
  ∀ (A : Type) (ops : DenseOps A) (a : A) (b : BitVector) (s : Heap),
    (reasonable = true →
      ReasonableArray [(1, (ops.size a).val)] (ops.size a).val.toNat ∧ arrayInput b) →
    let actual := (insertPacked front ops a b).run s
    match (ops.allocate [b.len]).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok items, after) =>
      match (storeBits ops.store items b.chunks (indices (ops.size items))).run after with
      | (.error e, final) => actual = (.error e, final)
      | (.ok items, ready) => actual = (insertDense front ops a items).run ready

private theorem denseInsertion (front : Bool) : DenseInsertion front false := by
  intro A ops a b s _
  have conv := conversionProven 1 A ops.allocate ops.size ops.store b s
    (fun impossible => Bool.noConfusion impossible)
  change (match (ops.allocate [b.len]).run s with
    | (.error e, after) =>
      (convertPacked ops.allocate ops.size ops.store b).run s = (.error e, after)
    | (.ok items, after) =>
      (convertPacked ops.allocate ops.size ops.store b).run s =
        (storeBits ops.store items b.chunks (indices (ops.size items))).run after) at conv
  simp only [insertPacked, runBind]
  split <;> simp_all only
  split <;> simp_all only

private theorem denseInsertionWeaken (front : Bool) :
    DenseInsertion front false → DenseInsertion front true :=
  fun h A ops a b s _ => h A ops a b s (fun impossible => Bool.noConfusion impossible)

def denseAppendProp : Prop := DenseInsertion false false
def denseAppendRprop : Prop := DenseInsertion false true
theorem denseAppendProven : denseAppendProp := denseInsertion false
theorem denseAppendRweaken : denseAppendProp → denseAppendRprop := denseInsertionWeaken false
theorem denseAppendRproven : denseAppendRprop := denseAppendRweaken denseAppendProven

def densePrependProp : Prop := DenseInsertion true false
def densePrependRprop : Prop := DenseInsertion true true
theorem densePrependProven : densePrependProp := denseInsertion true
theorem densePrependRweaken : densePrependProp → densePrependRprop := denseInsertionWeaken true
theorem densePrependRproven : densePrependRprop := densePrependRweaken densePrependProven

def entries : List Registry.Entry := [
  { id := "bitarray-extended-775", juliaFile := "base/bitarray.jl"
    juliaFns := ["append!(A::Vector{Bool}, items::BitVector)"]
    source := "base/bitarray.jl:775,489-496; base/array.jl:1422-1428"
    statement := "Fully allocates and unpacks the dense source in linear order before growing the destination or copying its new suffix."
    status := .proven, prop := ``denseAppendProp, thm := some ``denseAppendProven
    rprop := some ``denseAppendRprop, rweaken := some ``denseAppendRweaken
    rstatus := .proven, rthm := some ``denseAppendRproven },
  { id := "bitarray-extended-796", juliaFile := "base/bitarray.jl"
    juliaFns := ["prepend!(A::Vector{Bool}, items::BitVector)"]
    source := "base/bitarray.jl:796,489-496; base/array.jl:1480-1493"
    statement := "Finishes converting the packed source to an independent dense vector before growing the destination at the front and copying the prefix."
    status := .proven, prop := ``densePrependProp, thm := some ``densePrependProven
    rprop := some ``densePrependRprop, rweaken := some ``densePrependRweaken
    rstatus := .proven, rthm := some ``densePrependRproven },
  { id := "bitarray-extended-1194", juliaFile := "base/bitarray.jl"
    juliaFns := ["(/)(::Union{BitMatrix,BitVector}, ::Union{BitMatrix,BitVector})",
      "(\\)(::Union{BitMatrix,BitVector}, ::Union{BitMatrix,BitVector})"]
    source := "base/bitarray.jl:1192-1195; base/boot.jl:851"
    statement := "Converts the left operand before the right, even for mixed ranks. Either conversion failure returns before dense division; success preserves operand order."
    status := .proven, prop := ``divideArraysProp, thm := some ``divideArraysProven
    rprop := some ``divideArraysRprop, rweaken := some ``divideArraysRweaken
    rstatus := .proven, rthm := some ``divideArraysRproven },
  { id := "bitarray-extended-1197", juliaFile := "base/bitarray.jl"
    juliaFns := ["(/)(::BitArray, ::Number)"], source := "base/bitarray.jl:1197; base/boot.jl:851"
    statement := "Converts only the packed left operand. A conversion failure stops before division, and success passes the original scalar as divisor."
    status := .proven, prop := ``divideRightProp, thm := some ``divideRightProven
    rprop := some ``divideRightRprop, rweaken := some ``divideRightRweaken
    rstatus := .proven, rthm := some ``divideRightRproven },
  { id := "bitarray-extended-1198", juliaFile := "base/bitarray.jl"
    juliaFns := ["(/)(::Number, ::BitArray)"], source := "base/bitarray.jl:1198; base/boot.jl:851"
    statement := "Converts only the packed right operand. A conversion failure stops before division, and success passes the original scalar as dividend."
    status := .proven, prop := ``divideLeftProp, thm := some ``divideLeftProven
    rprop := some ``divideLeftRprop, rweaken := some ``divideLeftRweaken
    rstatus := .proven, rthm := some ``divideLeftRproven },
  { id := "bitarray-extended-489-496", juliaFile := "base/bitarray.jl"
    juliaFns := ["Array{T,N}(B::BitArray{N}) where {T,N}"], source := "base/bitarray.jl:489-496"
    statement := "Dense conversion allocates the native ranked shape before reading packed storage. It reads and stores bits in one-based linear order, retains the first error and its effects, and returns the allocated destination on success."
    status := .proven, prop := ``conversionProp, thm := some ``conversionProven
    rprop := some ``conversionRprop, rweaken := some ``conversionRweaken
    rstatus := .proven, rthm := some ``conversionRproven }]

end JuliaLean.Proofs.base.bitarray.ExtendedDenseConversion
