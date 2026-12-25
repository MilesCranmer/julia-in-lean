import JuliaLean.Proofs.base.loading.ByteWrites
import JuliaLean.Proofs.base.int
import JuliaLean.Reasonable
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.loading.Models1Group9.CoverageOptions

open JuliaLean
open JuliaLean.base.loading
open JuliaLean.base.loading.Models1Group9
open JuliaLean.base.loading.Models1Group9.CoverageOptions
open JuliaLean.base.pointer (Byte)

/-- Independent source allocation schedule. Sizes are mathematical byte/cell
counts derived from the literal widths and input path, rather than calls to
the builder, array allocator or target method. Source: base/loading.jl:2036-2041. -/
def RequiredAllocations (input : CacheFlagOptions.Input) : List AllocationEvent :=
  if input.flags.coverage.val = 0 then
    [⟨.vectorMemory, 1⟩, ⟨.vectorHeader, 0⟩]
  else
    (match input.flags.coverage_path with
      | none => []
      | some path => [⟨.scope, path.length + 1⟩]) ++
    [⟨.coverageArgument, 16 +
        (match input.flags.coverage_path with | none => 4 | some path => path.length + 1)⟩,
     ⟨.modeArgument, if input.flags.coverage.val = 2 then 26 else 24⟩,
     ⟨.vectorMemory, 2⟩, ⟨.vectorHeader, 0⟩]

/-- A positional byte segment. This mathematical relation invokes no String
builder, copying primitive, array operation or coverage method.
Source: the command-line byte promise of base/loading.jl:2036-2041. -/
def BytesAt (bytes : Bytes) (offset : Nat) (expected : Bytes) : Prop :=
  ∀ i, i < expected.length → bytes[offset + i]? = expected[i]?

/-- Independent positional command-line specification. It fixes the number
of assigned arguments, their lengths, literal prefixes and each path byte's
position, without invoking either the old or new coverage_cache_options body.
Source: base/loading.jl:2036-2041. -/
def CommandBytes (input : CacheFlagOptions.Input) (cells : List (Option Bytes)) : Prop :=
  if input.flags.coverage.val = 0 then
    ∃ argument, cells = [some argument] ∧ argument.length = 20 ∧
      BytesAt argument 0 (lit "--code-coverage=none")
  else
    ∃ first second, cells = [some first, some second] ∧
      BytesAt first 0 (lit "--code-coverage=") ∧
      (match input.flags.coverage_path with
        | none => first.length = 20 ∧ BytesAt first 16 (lit "user")
        | some path => first.length = 17 + path.length ∧
            first[16]? = some 64 ∧ BytesAt first 17 path) ∧
      BytesAt second 0 (lit "--code-coverage-mode=") ∧
      (if input.flags.coverage.val = 2 then
        second.length = 26 ∧ BytesAt second 21 (lit "count")
       else second.length = 24 ∧ BytesAt second 21 (lit "hit"))

/-- Every successful call returns a fresh mutable String vector with the
independently specified command-line byte positions, while preserving all old
memories/headers. All native CacheFlags fields, all path bytes, all raw outcomes
and arbitrary fresh storage are quantified.
Source: base/loading.jl:2036-2041; base/array.jl:159-166. -/
def FreshCommandVector : Prop :=
  ∀ (allocation : Allocation) (initial : AllocationSite → Nat → Byte)
      (input : CacheFlagOptions.Input) (before : State),
    match coverageCacheOptions allocation initial input before with
    | .error _ after =>
        after.vectors.arrays = before.vectors.arrays ∧
        (∀ i, i < before.vectors.memories.length →
          after.vectors.memories[i]? = before.vectors.memories[i]?)
    | .ok vector after =>
        vector = before.vectors.arrays.length ∧
        after.vectors.arrays.length = before.vectors.arrays.length + 1 ∧
        after.vectors.memories.length = before.vectors.memories.length + 1 ∧
        after.vectors.validVector vector ∧
        (∀ i, i < before.vectors.arrays.length →
          after.vectors.arrays[i]? = before.vectors.arrays[i]?) ∧
        (∀ i, i < before.vectors.memories.length →
          after.vectors.memories[i]? = before.vectors.memories[i]?) ∧
        CommandBytes input (after.vectors.contents vector)

/-- Full-domain allocation and exception precedence, including disabled
coverage and absent paths. Success reaches exactly the source's required raw
sites and has every required outcome allocated. Failure is OutOfMemoryError
at the first refused site; neither later outcomes nor a later vector header
are reached. An earlier Memory remains present when only its subsequent Array
header fails. No allocator-correctness or success premise is assumed.
Source: base/loading.jl:2036-2041; base/boot.jl:821-824;
base/strings/substring.jl:256-283. -/
def AllocationOrderAndErrors : Prop :=
  ∀ (allocation : Allocation) (initial : AllocationSite → Nat → Byte)
      (input : CacheFlagOptions.Input) (before : State),
    match coverageCacheOptions allocation initial input before with
    | .ok _ after =>
        after.allocations = before.allocations ++ RequiredAllocations input ∧
        ∀ event ∈ RequiredAllocations input,
          allocation event.site event.size = .allocated
    | .error error after =>
        error = .string .outOfMemory ∧
        ∃ prior refused later,
          RequiredAllocations input = prior ++ refused :: later ∧
          (∀ event ∈ prior, allocation event.site event.size = .allocated) ∧
          allocation refused.site refused.size = .outOfMemory ∧
          after.allocations = before.allocations ++ prior ++ [refused] ∧
          after.vectors.arrays = before.vectors.arrays ∧
          (if refused.site = .vectorHeader then
            after.vectors.memories = before.vectors.memories ++
              [List.replicate (if input.flags.coverage.val = 0 then 1 else 2) none]
           else after.vectors.memories = before.vectors.memories)

/-- Mutable result identity is independent of equal command-line contents.
Two successful calls return different vector objects, and constructing the
second leaves the first object's live cells intact. All intervening primitive
allocation failures are included by quantifying both runs and case-splitting
their outcomes; they are not assumptions on the input domain.
Source: base/loading.jl:2036-2041; base/array.jl:159-166. -/
def SeparateResultIdentities : Prop :=
  ∀ (firstAllocation secondAllocation : Allocation)
      (firstInitial secondInitial : AllocationSite → Nat → Byte)
      (firstInput secondInput : CacheFlagOptions.Input) (before : State),
    match coverageCacheOptions firstAllocation firstInitial firstInput before with
    | .error _ _ => True
    | .ok first middle =>
        match coverageCacheOptions secondAllocation secondInitial secondInput middle with
        | .error _ _ => True
        | .ok second after =>
            first ≠ second ∧ after.vectors.contents first = middle.vectors.contents first

open JuliaLean.Registry


end JuliaLean.Proofs.base.loading.Models1Group9.CoverageOptions

namespace JuliaLean.Proofs.base.loading.Models1Group9.CoverageOptions
open JuliaLean
open JuliaLean.base.loading
open JuliaLean.base.loading.Models1Group9
open JuliaLean.base.loading.Models1Group9.CoverageOptions
open JuliaLean.base.pointer (Byte)

private def covInputReasonable (input : CacheFlagOptions.Input) : Prop :=
  JuliaLean.Reasonable.ReasonableJInt input.flags.debug_level ∧
  JuliaLean.Reasonable.ReasonableJInt input.flags.check_bounds ∧
  JuliaLean.Reasonable.ReasonableJInt input.flags.opt_level ∧
  JuliaLean.Reasonable.ReasonableJInt input.flags.coverage ∧
  ∀ path, input.flags.coverage_path = some path →
    JuliaLean.Reasonable.ReasonableInt path.length ∧
      ∀ byte ∈ path, JuliaLean.Reasonable.ReasonableInt byte.toNat

private def covStateReasonable (before : State) : Prop :=
  JuliaLean.Reasonable.ReasonableInt before.vectors.arrays.length ∧
  JuliaLean.Reasonable.ReasonableInt before.vectors.memories.length ∧
  JuliaLean.Reasonable.ReasonableInt before.allocations.length ∧
  (∀ memory ∈ before.vectors.memories, JuliaLean.Reasonable.ReasonableInt memory.length ∧
    ∀ cell ∈ memory, ∀ bytes, cell = some bytes →
      JuliaLean.Reasonable.ReasonableInt bytes.length ∧
        ∀ byte ∈ bytes, JuliaLean.Reasonable.ReasonableInt byte.toNat) ∧
  (∀ header ∈ before.vectors.arrays,
    JuliaLean.Reasonable.ReasonableInt header.reference.1 ∧
    JuliaLean.Reasonable.ReasonableJInt header.reference.2 ∧
    JuliaLean.Reasonable.ReasonableJInt header.size) ∧
  ∀ event ∈ before.allocations, JuliaLean.Reasonable.ReasonableInt event.size

def FreshCommandVectorReasonable : Prop :=
  ∀ (allocation : Allocation) (initial : AllocationSite → Nat → Byte)
      (input : CacheFlagOptions.Input) (before : State),
    covInputReasonable input → covStateReasonable before →
    match coverageCacheOptions allocation initial input before with
    | .error _ after =>
        after.vectors.arrays = before.vectors.arrays ∧
        (∀ i, i < before.vectors.memories.length →
          after.vectors.memories[i]? = before.vectors.memories[i]?)
    | .ok vector after =>
        vector = before.vectors.arrays.length ∧
        after.vectors.arrays.length = before.vectors.arrays.length + 1 ∧
        after.vectors.memories.length = before.vectors.memories.length + 1 ∧
        after.vectors.validVector vector ∧
        (∀ i, i < before.vectors.arrays.length →
          after.vectors.arrays[i]? = before.vectors.arrays[i]?) ∧
        (∀ i, i < before.vectors.memories.length →
          after.vectors.memories[i]? = before.vectors.memories[i]?) ∧
        CommandBytes input (after.vectors.contents vector)

theorem FreshCommandVectorReasonable_weaken (h : FreshCommandVector) :
    FreshCommandVectorReasonable := by
  intro allocation initial input before _ _
  apply h allocation initial input before

def AllocationOrderAndErrorsReasonable : Prop :=
  ∀ (allocation : Allocation) (initial : AllocationSite → Nat → Byte)
      (input : CacheFlagOptions.Input) (before : State),
    covInputReasonable input → covStateReasonable before →
    match coverageCacheOptions allocation initial input before with
    | .ok _ after =>
        after.allocations = before.allocations ++ RequiredAllocations input ∧
        ∀ event ∈ RequiredAllocations input,
          allocation event.site event.size = .allocated
    | .error error after =>
        error = .string .outOfMemory ∧
        ∃ prior refused later,
          RequiredAllocations input = prior ++ refused :: later ∧
          (∀ event ∈ prior, allocation event.site event.size = .allocated) ∧
          allocation refused.site refused.size = .outOfMemory ∧
          after.allocations = before.allocations ++ prior ++ [refused] ∧
          after.vectors.arrays = before.vectors.arrays ∧
          (if refused.site = .vectorHeader then
            after.vectors.memories = before.vectors.memories ++
              [List.replicate (if input.flags.coverage.val = 0 then 1 else 2) none]
           else after.vectors.memories = before.vectors.memories)

theorem AllocationOrderAndErrorsReasonable_weaken (h : AllocationOrderAndErrors) :
    AllocationOrderAndErrorsReasonable := by
  intro allocation initial input before _ _
  apply h allocation initial input before

def SeparateResultIdentitiesReasonable : Prop :=
  ∀ (firstAllocation secondAllocation : Allocation)
      (firstInitial secondInitial : AllocationSite → Nat → Byte)
      (firstInput secondInput : CacheFlagOptions.Input) (before : State),
    covInputReasonable firstInput → covInputReasonable secondInput → covStateReasonable before →
    match coverageCacheOptions firstAllocation firstInitial firstInput before with
    | .error _ _ => True
    | .ok first middle =>
        match coverageCacheOptions secondAllocation secondInitial secondInput middle with
        | .error _ _ => True
        | .ok second after =>
            first ≠ second ∧ after.vectors.contents first = middle.vectors.contents first

theorem SeparateResultIdentitiesReasonable_weaken (h : SeparateResultIdentities) :
    SeparateResultIdentitiesReasonable := by
  intro firstAllocation secondAllocation firstInitial secondInitial
    firstInput secondInput before _ _ _
  apply h firstAllocation secondAllocation firstInitial secondInitial firstInput secondInput before

end JuliaLean.Proofs.base.loading.Models1Group9.CoverageOptions

namespace JuliaLean.Proofs.base.loading.Models1Group9.CoverageOptions
open JuliaLean
open JuliaLean.base.loading
open JuliaLean.base.loading.Models1Group9
open JuliaLean.base.loading.Models1Group9.CoverageOptions
open JuliaLean.base.pointer (Byte ByteHeap Ptr)
open JuliaLean.base.strings.string (StringAllocationOutcome)
open JuliaLean.Reasonable

/-! Pointwise run equations for the lifted mutable-array operations. -/

private theorem covSEPure {σ β : Type} (x : β) (old : σ) :
    (pure x : ExceptT JuliaLean.base.array.Error (StateM σ) β).run old = (.ok x, old) := rfl

private theorem covSEBind {σ β γ : Type}
    (action : ExceptT JuliaLean.base.array.Error (StateM σ) β)
    (next : β → ExceptT JuliaLean.base.array.Error (StateM σ) γ) (old : σ) :
    (action >>= next).run old =
      match action.run old with
      | (.error e, state) => (.error e, state)
      | (.ok x, state) => (next x).run state := by
  simp only [ExceptT.run, ExceptT.bind, ExceptT.mk, StateT.bind, Bind.bind]
  cases h : action old with
  | mk r state =>
    cases r <;> rfl

private theorem covMutationGet {α : Type} (s : JuliaLean.base.array.MutableMemory α) :
    (get : JuliaLean.base.array.MutationM α (JuliaLean.base.array.MutableMemory α)).run s =
      (.ok s, s) := rfl

private theorem covMutationModify {α : Type}
    (f : JuliaLean.base.array.MutableMemory α → JuliaLean.base.array.MutableMemory α)
    (s : JuliaLean.base.array.MutableMemory α) :
    (modify f : JuliaLean.base.array.MutationM α Unit).run s = (.ok (), f s) := rfl

private theorem covVectorRun {α : Type} (s : JuliaLean.base.array.MutableMemory α)
    (handle : Nat) :
    (JuliaLean.base.array.mutableVector handle).run s =
      match s.arrays[handle]? with
      | none => (.error .bounds, s)
      | some a => (.ok a, s) := by
  simp only [JuliaLean.base.array.mutableVector, covSEBind, covMutationGet]
  cases s.arrays[handle]? <;> rfl

private theorem covLengthRun {α : Type} (s : JuliaLean.base.array.MutableMemory α)
    (handle : Nat) (a : JuliaLean.base.array.MutableVector)
    (ha : s.arrays[handle]? = some a) :
    (JuliaLean.base.array.mutableLength handle).run s = (.ok a.size, s) := by
  simp only [JuliaLean.base.array.mutableLength, covSEBind, covVectorRun, ha, covSEPure]

private theorem covRefRun {α : Type} (s : JuliaLean.base.array.MutableMemory α)
    (handle : Nat) (a : JuliaLean.base.array.MutableVector)
    (ha : s.arrays[handle]? = some a) :
    (JuliaLean.base.array.mutableRef handle).run s = (.ok a.reference, s) := by
  simp only [JuliaLean.base.array.mutableRef, covSEBind, covVectorRun, ha, covSEPure]

private theorem covReadRun {α : Type} (s : JuliaLean.base.array.MutableMemory α) (mem : Nat)
    (slots : List (Option α)) (hm : s.memories[mem]? = some slots) :
    (JuliaLean.base.array.memoryRead mem).run s = (.ok slots, s) := by
  simp only [JuliaLean.base.array.memoryRead, covSEBind, covMutationGet, hm, covSEPure]

private theorem covWriteRun {α : Type} (s : JuliaLean.base.array.MutableMemory α) (mem : Nat)
    (slots : List (Option α)) (hm : s.memories[mem]? = some slots)
    (i : JuliaLean.base.array.I) (hi : 1 ≤ i.val ∧ i.val ≤ (slots.length : Int))
    (x : Option α) :
    (JuliaLean.base.array.memoryWrite mem i x).run s =
      (.ok (), { s with memories := s.memories.set mem (slots.set (i.val - 1).toNat x) }) := by
  simp only [JuliaLean.base.array.memoryWrite, covSEBind, covReadRun s mem slots hm, hi,
    and_self, decide_true, Bool.not_true, Bool.false_eq_true, ite_false,
    covMutationModify]

private theorem covSetRun {α : Type} (s : JuliaLean.base.array.MutableMemory α) (handle : Nat)
    (a : JuliaLean.base.array.MutableVector) (ha : s.arrays[handle]? = some a)
    (slots : List (Option α)) (hm : s.memories[a.reference.1]? = some slots)
    (i : JuliaLean.base.array.I) (x : α)
    (hb : JuliaLean.base.array.one ≤ i ∧ i ≤ a.size)
    (hr : 1 ≤ (a.reference.2 + i - JuliaLean.base.array.one).val ∧
      (a.reference.2 + i - JuliaLean.base.array.one).val ≤ (slots.length : Int)) :
    (JuliaLean.base.array.mutableSet handle x i).run s =
      (.ok (), { s with memories := (s.memories.set a.reference.1
        (slots.set ((a.reference.2 + i - JuliaLean.base.array.one).val - 1).toNat
          (some x))) }) := by
  simp only [JuliaLean.base.array.mutableSet, JuliaLean.base.array.setindexTyped,
    JuliaLean.base.array.mutableBounds, JuliaLean.base.array.mutableInBounds, covSEBind,
    covLengthRun s handle a ha, covSEPure, hb, and_self, decide_true,
    Bool.not_true, Bool.false_eq_true, ite_false, JuliaLean.base.array.mutableMemoryref,
    covRefRun s handle a ha, covWriteRun s a.reference.1 slots hm _ hr]

private theorem covOneAddOne : JInt.wrap .i64 1 + JInt.wrap .i64 1 = JInt.wrap .i64 2 := rfl

private theorem covAppendLookup {A : Type} (old : List A) (value : A) :
    (old ++ [value])[old.length]? = some value := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] <;> rfl

private theorem covAppendSet {A : Type} (old : List A) (value replacement : A) :
    (old ++ [value]).set old.length replacement = old ++ [replacement] := by
  induction old with
  | nil => rfl
  | cons first rest ih =>
    change first :: ((rest ++ [value]).set rest.length replacement) =
      first :: (rest ++ [replacement])
    rw [ih]

private def covHeap (old : JuliaLean.base.array.MutableMemory Bytes) (size : Nat)
    (cells : List (Option Bytes)) : JuliaLean.base.array.MutableMemory Bytes :=
  { memories := old.memories ++ [cells]
    arrays := old.arrays ++
      [⟨(old.memories.length, JInt.wrap .i64 1), JInt.wrap .i64 (Int.ofNat size)⟩] }

private theorem covBoundOneOfOne : JuliaLean.base.array.one ≤ JInt.wrap .i64 1 ∧
    JInt.wrap .i64 1 ≤ JInt.wrap .i64 (Int.ofNat 1) := by decide

private theorem covBoundOneOfTwo : JuliaLean.base.array.one ≤ JInt.wrap .i64 1 ∧
    JInt.wrap .i64 1 ≤ JInt.wrap .i64 (Int.ofNat 2) := by decide

private theorem covBoundTwoOfTwo : JuliaLean.base.array.one ≤ JInt.wrap .i64 2 ∧
    JInt.wrap .i64 2 ≤ JInt.wrap .i64 (Int.ofNat 2) := by decide

private theorem covCellOneOfOne :
    1 ≤ (JInt.wrap .i64 1 + JInt.wrap .i64 1 - JuliaLean.base.array.one).val ∧
      (JInt.wrap .i64 1 + JInt.wrap .i64 1 - JuliaLean.base.array.one).val ≤ ((1 : Nat) : Int) := by
  decide

private theorem covCellOneOfTwo :
    1 ≤ (JInt.wrap .i64 1 + JInt.wrap .i64 1 - JuliaLean.base.array.one).val ∧
      (JInt.wrap .i64 1 + JInt.wrap .i64 1 - JuliaLean.base.array.one).val ≤ ((2 : Nat) : Int) := by
  decide

private theorem covCellTwoOfTwo :
    1 ≤ (JInt.wrap .i64 1 + JInt.wrap .i64 2 - JuliaLean.base.array.one).val ∧
      (JInt.wrap .i64 1 + JInt.wrap .i64 2 - JuliaLean.base.array.one).val ≤ ((2 : Nat) : Int) := by
  decide

private theorem covStoreOne (old : JuliaLean.base.array.MutableMemory Bytes)
    (previous : Option Bytes) (value : Bytes) :
    (JuliaLean.base.array.mutableSet old.arrays.length value (JInt.wrap .i64 1)).run
        (covHeap old 1 [previous]) =
      (.ok (), covHeap old 1 [some value]) := by
  rw [covSetRun (covHeap old 1 [previous]) old.arrays.length
    ⟨(old.memories.length, JInt.wrap .i64 1), JInt.wrap .i64 (Int.ofNat 1)⟩
    (covAppendLookup old.arrays
      ⟨(old.memories.length, JInt.wrap .i64 1), JInt.wrap .i64 (Int.ofNat 1)⟩)
    [previous] (covAppendLookup old.memories [previous])
    (JInt.wrap .i64 1) value covBoundOneOfOne covCellOneOfOne]
  simp only [covHeap, covAppendSet] <;> rfl

private theorem covStoreTwoFirst (old : JuliaLean.base.array.MutableMemory Bytes)
    (previous last : Option Bytes) (value : Bytes) :
    (JuliaLean.base.array.mutableSet old.arrays.length value (JInt.wrap .i64 1)).run
        (covHeap old 2 [previous, last]) =
      (.ok (), covHeap old 2 [some value, last]) := by
  rw [covSetRun (covHeap old 2 [previous, last]) old.arrays.length
    ⟨(old.memories.length, JInt.wrap .i64 1), JInt.wrap .i64 (Int.ofNat 2)⟩
    (covAppendLookup old.arrays
      ⟨(old.memories.length, JInt.wrap .i64 1), JInt.wrap .i64 (Int.ofNat 2)⟩)
    [previous, last] (covAppendLookup old.memories [previous, last])
    (JInt.wrap .i64 1) value covBoundOneOfTwo covCellOneOfTwo]
  simp only [covHeap, covAppendSet] <;> rfl

private theorem covStoreTwoLast (old : JuliaLean.base.array.MutableMemory Bytes)
    (first previous : Option Bytes) (value : Bytes) :
    (JuliaLean.base.array.mutableSet old.arrays.length value (JInt.wrap .i64 2)).run
        (covHeap old 2 [first, previous]) =
      (.ok (), covHeap old 2 [first, some value]) := by
  rw [covSetRun (covHeap old 2 [first, previous]) old.arrays.length
    ⟨(old.memories.length, JInt.wrap .i64 1), JInt.wrap .i64 (Int.ofNat 2)⟩
    (covAppendLookup old.arrays
      ⟨(old.memories.length, JInt.wrap .i64 1), JInt.wrap .i64 (Int.ofNat 2)⟩)
    [first, previous] (covAppendLookup old.memories [first, previous])
    (JInt.wrap .i64 2) value covBoundTwoOfTwo covCellTwoOfTwo]
  simp only [covHeap, covAppendSet] <;> rfl

/-! Pointwise equations for the state monad of the coverage method. -/

private theorem covBind {ε σ A B : Type} (action : EStateM ε σ A) (next : A → EStateM ε σ B)
    (before : σ) :
    (action >>= next) before =
      match action before with
      | .ok value after => next value after
      | .error error after => .error error after := rfl

private theorem covMap {ε σ A B : Type} (f : A → B) (action : EStateM ε σ A) (before : σ) :
    (f <$> action) before =
      match action before with
      | .ok value after => .ok (f value) after
      | .error error after => .error error after := rfl

private theorem covPure {ε σ A : Type} (value : A) (before : σ) :
    (pure value : EStateM ε σ A) before = .ok value before := rfl

private theorem covGet {ε σ : Type} (before : σ) :
    (get : EStateM ε σ σ) before = .ok before before := rfl

private theorem covLiftRun {A : Type} (action : JuliaLean.base.array.MutationM Bytes A)
    (before : State) :
    liftArray action before =
      match action.run before.vectors with
      | (.ok value, vectors) => .ok value { before with vectors := vectors }
      | (.error error, vectors) => .error (.array error) { before with vectors := vectors } := by
  first
  | (unfold liftArray
     simp only [covBind, covGet]
     generalize action.run before.vectors = result
     rcases result with ⟨result, vectors⟩
     cases result <;> rfl)
  | (cases h : action.run before.vectors with
     | mk result vectors =>
       cases result <;> simp only [liftArray, covBind, covGet, h] <;> rfl)

private theorem covArrayOne {m : Type → Type} [Monad m]
    [MonadExceptOf JuliaLean.base.array.Error m] {Memory A : Type}
    (empty : m Memory) (allocate : Nat → m Memory)
    (header : Memory → List JInt64 → m A) :
    JuliaLean.base.array.arrayUndef1 (some ⟨8, true, false⟩)
        empty allocate header (JInt.wrap .i64 (Int.ofNat 1)) =
      (do let memory ← allocate 1; header memory [JInt.wrap .i64 (Int.ofNat 1)]) := rfl

private theorem covArrayTwo {m : Type → Type} [Monad m]
    [MonadExceptOf JuliaLean.base.array.Error m] {Memory A : Type}
    (empty : m Memory) (allocate : Nat → m Memory)
    (header : Memory → List JInt64 → m A) :
    JuliaLean.base.array.arrayUndef1 (some ⟨8, true, false⟩)
        empty allocate header (JInt.wrap .i64 (Int.ofNat 2)) =
      (do let memory ← allocate 2; header memory [JInt.wrap .i64 (Int.ofNat 2)]) := rfl

private def covAllocateResult (allocation : Allocation) (size : Nat) (before : State) :
    EStateM.Result Error State Nat :=
  match allocation .vectorMemory size with
  | .outOfMemory => .error (.string .outOfMemory)
      { before with allocations := before.allocations ++ [⟨.vectorMemory, size⟩] }
  | .allocated =>
    match allocation .vectorHeader 0 with
    | .outOfMemory => .error (.string .outOfMemory)
        { vectors := { before.vectors with
            memories := before.vectors.memories ++ [List.replicate size none] }
          allocations := (before.allocations ++ [⟨.vectorMemory, size⟩]) ++ [⟨.vectorHeader, 0⟩] }
    | .allocated => .ok before.vectors.arrays.length
        { vectors := covHeap before.vectors size (List.replicate size none)
          allocations := (before.allocations ++ [⟨.vectorMemory, size⟩]) ++ [⟨.vectorHeader, 0⟩] }

private theorem covAllocateRun (allocation : Allocation) (size : Nat)
    (small : size = 1 ∨ size = 2) (before : State) :
    allocateVector allocation (JInt.wrap .i64 (Int.ofNat size)) before =
      covAllocateResult allocation size before := by
  rcases small with rfl | rfl
  · unfold allocateVector
    rw [covArrayOne]
    cases hmemory : allocation .vectorMemory 1 <;> cases hheader : allocation .vectorHeader 0 <;>
      simp only [covAllocateResult, rawVectorAllocation, hmemory, hheader] <;> rfl
  · unfold allocateVector
    rw [covArrayTwo]
    cases hmemory : allocation .vectorMemory 2 <;> cases hheader : allocation .vectorHeader 0 <;>
      simp only [covAllocateResult, rawVectorAllocation, hmemory, hheader] <;> rfl

private theorem covLiteralExpand (allocation : Allocation) (values : List Bytes) :
    vectorLiteral allocation values = (do
      let vector ← allocateVector allocation (JInt.wrap .i64 (Int.ofNat values.length))
      let (_, result) ← values.foldlM (fun (index, vector) value => do
        let vector ← (do
          liftArray (JuliaLean.base.array.mutableSet vector value index)
          pure vector)
        pure (index + JInt.wrap .i64 1, vector)) (JInt.wrap .i64 1, vector)
      pure result) := rfl

private def covLiteralResult (allocation : Allocation) (values : List Bytes) (before : State) :
    EStateM.Result Error State Nat :=
  match allocation .vectorMemory values.length with
  | .outOfMemory => .error (.string .outOfMemory)
      { before with allocations := before.allocations ++ [⟨.vectorMemory, values.length⟩] }
  | .allocated =>
    match allocation .vectorHeader 0 with
    | .outOfMemory => .error (.string .outOfMemory)
        { vectors := { before.vectors with
            memories := before.vectors.memories ++ [List.replicate values.length none] }
          allocations := (before.allocations ++ [⟨.vectorMemory, values.length⟩]) ++ [⟨.vectorHeader, 0⟩] }
    | .allocated => .ok before.vectors.arrays.length
        { vectors := covHeap before.vectors values.length (values.map some)
          allocations := (before.allocations ++ [⟨.vectorMemory, values.length⟩]) ++ [⟨.vectorHeader, 0⟩] }

private theorem covLiteralOne (allocation : Allocation) (value : Bytes) (before : State) :
    vectorLiteral allocation [value] before = covLiteralResult allocation [value] before := by
  rw [covLiteralExpand]
  simp only [List.length_cons, List.length_nil, Nat.zero_add, covBind,
    covAllocateRun allocation 1 (Or.inl rfl)]
  cases hmemory : allocation .vectorMemory 1 <;>
    cases hheader : allocation .vectorHeader 0 <;>
    simp [covAllocateResult, covLiteralResult, hmemory, hheader, List.foldlM,
      covBind, covPure, covMap, covLiftRun, covStoreOne]

private theorem covLiteralTwo (allocation : Allocation) (first second : Bytes) (before : State) :
    vectorLiteral allocation [first, second] before =
      covLiteralResult allocation [first, second] before := by
  rw [covLiteralExpand]
  simp only [List.length_cons, List.length_nil, Nat.zero_add, covBind,
    covAllocateRun allocation 2 (Or.inr rfl)]
  cases hmemory : allocation .vectorMemory 2 <;>
    cases hheader : allocation .vectorHeader 0 <;>
    simp [covAllocateResult, covLiteralResult, hmemory, hheader, List.foldlM,
      covBind, covPure, covMap, covLiftRun, covStoreTwoFirst, covStoreTwoLast, covOneAddOne]

private theorem covEqZero (coverage : JInt64) :
    JuliaLean.base.int.eqSame coverage (JInt.wrap .i64 0) = decide (coverage.val = 0) := by
  rw [JuliaLean.base.int.eqSame, JuliaLean.Proofs.base.int.eq_int_eq] <;> rfl

private theorem covEqTwo (coverage : JInt64) :
    JuliaLean.base.int.eqSame coverage (JInt.wrap .i64 2) = decide (coverage.val = 2) := by
  rw [JuliaLean.base.int.eqSame, JuliaLean.Proofs.base.int.eq_int_eq] <;> rfl

private def covModeBytes (input : CacheFlagOptions.Input) : Bytes :=
  if input.flags.coverage.val = 2 then lit "count" else lit "hit"

private def covEnabledAction (allocation : Allocation)
    (cat : AllocationSite → Bytes → Bytes → M Bytes)
    (path : Option Bytes) (mode : Bytes) : M Nat := do
  let scope ← match path with
    | none => pure (lit "user")
    | some path => cat .scope (lit "@") path
  let first ← cat .coverageArgument (lit "--code-coverage=") scope
  let second ← cat .modeArgument (lit "--code-coverage-mode=") mode
  vectorLiteral allocation [first, second]

private theorem covCoverageBranches (allocation : Allocation)
    (initial : AllocationSite → Nat → Byte) (input : CacheFlagOptions.Input) :
    coverageCacheOptions allocation initial input =
      if JuliaLean.base.int.eqSame input.flags.coverage (JInt.wrap .i64 0) then
        vectorLiteral allocation [lit "--code-coverage=none"]
      else covEnabledAction allocation (concatenateM allocation initial) input.flags.coverage_path
        (if JuliaLean.base.int.eqSame input.flags.coverage (JInt.wrap .i64 2) then
          lit "count" else lit "hit") := rfl

private theorem covEnabledRun (allocation : Allocation)
    (initial : AllocationSite → Nat → Byte) (input : CacheFlagOptions.Input)
    (enabled : input.flags.coverage.val ≠ 0) :
    coverageCacheOptions allocation initial input =
      covEnabledAction allocation (concatenateM allocation initial) input.flags.coverage_path
        (covModeBytes input) := by
  rw [covCoverageBranches]
  simp only [covEqZero, covEqTwo, decide_eq_true_eq, enabled, if_false, covModeBytes]

private theorem covDisabledRun (allocation : Allocation)
    (initial : AllocationSite → Nat → Byte) (input : CacheFlagOptions.Input)
    (zero : input.flags.coverage.val = 0) (before : State) :
    coverageCacheOptions allocation initial input before =
      vectorLiteral allocation [lit "--code-coverage=none"] before := by
  have guard : JuliaLean.base.int.eqSame input.flags.coverage (JInt.wrap .i64 0) = true := by
    rw [JuliaLean.base.int.eqSame, JuliaLean.Proofs.base.int.eq_int_eq]
    change decide (input.flags.coverage.val = 0) = true
    simp only [zero, decide_true]
  simp only [coverageCacheOptions, guard, ite_true]

private theorem covContentsSmall (old : JuliaLean.base.array.MutableMemory Bytes)
    (size : Nat) (small : size = 1 ∨ size = 2) (cells : List (Option Bytes)) :
    (covHeap old size cells).contents old.arrays.length = cells.take size := by
  unfold JuliaLean.base.array.MutableMemory.contents
  simp only [covHeap, covAppendLookup, Option.getD_some]
  rcases small with rfl | rfl <;> rfl

private theorem covValidSmall (old : JuliaLean.base.array.MutableMemory Bytes)
    (size : Nat) (small : size = 1 ∨ size = 2) (cells : List (Option Bytes))
    (length : cells.length = size) :
    (covHeap old size cells).validVector old.arrays.length := by
  unfold JuliaLean.base.array.MutableMemory.validVector
  simp only [covHeap, covAppendLookup, length]
  rcases small with rfl | rfl <;> decide

private def covCommandOutcome (input : CacheFlagOptions.Input) (before : State) :
    EStateM.Result Error State Nat → Prop
  | .error _ after =>
      after.vectors.arrays = before.vectors.arrays ∧
      ∀ i, i < before.vectors.memories.length →
        after.vectors.memories[i]? = before.vectors.memories[i]?
  | .ok vector after =>
      vector = before.vectors.arrays.length ∧
      after.vectors.arrays.length = before.vectors.arrays.length + 1 ∧
      after.vectors.memories.length = before.vectors.memories.length + 1 ∧
      after.vectors.validVector vector ∧
      (∀ i, i < before.vectors.arrays.length →
        after.vectors.arrays[i]? = before.vectors.arrays[i]?) ∧
      (∀ i, i < before.vectors.memories.length →
        after.vectors.memories[i]? = before.vectors.memories[i]?) ∧
      CommandBytes input (after.vectors.contents vector)

private theorem coverageByteList (bytes : ByteArray) : bytes.toList = bytes.data.toList := by
  have loop : ∀ (index : Nat) (acc : List UInt8),
      ByteArray.toList.loop bytes index acc = acc.reverse ++ bytes.data.toList.drop index := by
    intro index acc
    fun_induction ByteArray.toList.loop bytes index acc with
    | case1 index acc h ih =>
        rw [ih, List.reverse_cons, List.append_assoc]
        have hsize : index < bytes.data.toList.length := h
        rw [List.drop_eq_getElem_cons hsize]
        simp only [List.singleton_append, Array.getElem_toList]
        congr 2
        cases bytes with
        | mk data => exact getElem!_pos data index h
    | case2 index acc h =>
        have hsize : bytes.data.toList.length ≤ index := Nat.le_of_not_gt h
        rw [List.drop_eq_nil_of_le hsize, List.append_nil]
  unfold ByteArray.toList
  rw [loop] <;> rfl

private theorem covDisabledFresh (allocation : Allocation)
    (initial : AllocationSite → Nat → Byte) (input : CacheFlagOptions.Input)
    (zero : input.flags.coverage.val = 0) (before : State) :
    covCommandOutcome input before (coverageCacheOptions allocation initial input before) := by
  rw [covDisabledRun allocation initial input zero, covLiteralOne]
  simp only [covLiteralResult, List.length_cons, List.length_nil]
  cases allocation .vectorMemory 1 with
  | outOfMemory => exact ⟨rfl, fun _ _ => rfl⟩
  | allocated =>
    cases allocation .vectorHeader 0 with
    | outOfMemory =>
      refine ⟨rfl, ?_⟩
      intro index beforeEnd
      exact List.getElem?_append_left beforeEnd
    | allocated =>
      refine ⟨rfl, ?_, ?_, covValidSmall before.vectors 1 (Or.inl rfl) _ rfl, ?_, ?_, ?_⟩
      · simp only [covHeap, List.length_append, List.length_singleton]
      · simp only [covHeap, List.length_append, List.length_singleton]
      · intro index beforeEnd
        exact List.getElem?_append_left beforeEnd
      · intro index beforeEnd
        exact List.getElem?_append_left beforeEnd
      · change CommandBytes input
          ((covHeap before.vectors 1 [some (lit "--code-coverage=none")]).contents
            before.vectors.arrays.length)
        rw [covContentsSmall _ 1 (Or.inl rfl)]
        change CommandBytes input [some (lit "--code-coverage=none")]
        simp only [CommandBytes, zero, ite_true]
        refine ⟨lit "--code-coverage=none", rfl, ?_, ?_⟩
        · simp only [lit, String.toUTF8_eq_toByteArray, coverageByteList] <;> rfl
        · intro index _
          simp only [Nat.zero_add]

private theorem covDisabledAllocations (allocation : Allocation)
    (initial : AllocationSite → Nat → Byte) (input : CacheFlagOptions.Input)
    (zero : input.flags.coverage.val = 0) (before : State) :
    match coverageCacheOptions allocation initial input before with
    | .ok _ after =>
        after.allocations = before.allocations ++ RequiredAllocations input ∧
        ∀ event ∈ RequiredAllocations input,
          allocation event.site event.size = .allocated
    | .error error after =>
        error = .string .outOfMemory ∧
        ∃ prior refused later,
          RequiredAllocations input = prior ++ refused :: later ∧
          (∀ event ∈ prior, allocation event.site event.size = .allocated) ∧
          allocation refused.site refused.size = .outOfMemory ∧
          after.allocations = before.allocations ++ prior ++ [refused] ∧
          after.vectors.arrays = before.vectors.arrays ∧
          (if refused.site = .vectorHeader then
            after.vectors.memories = before.vectors.memories ++
              [List.replicate (if input.flags.coverage.val = 0 then 1 else 2) none]
           else after.vectors.memories = before.vectors.memories) := by
  rw [covDisabledRun allocation initial input zero, covLiteralOne]
  simp only [covLiteralResult, List.length_cons, List.length_nil]
  cases memory : allocation .vectorMemory 1 with
  | outOfMemory =>
    refine ⟨rfl, [], ⟨.vectorMemory, 1⟩, [⟨.vectorHeader, 0⟩], ?_, ?_, memory, ?_, rfl, ?_⟩
    · simp only [RequiredAllocations, zero, ite_true, List.nil_append]
    · intro event impossible
      cases impossible
    · simp only [List.append_nil]
    · rfl
  | allocated =>
    cases header : allocation .vectorHeader 0 with
    | outOfMemory =>
      refine ⟨rfl, [⟨.vectorMemory, 1⟩], ⟨.vectorHeader, 0⟩, [], ?_, ?_, header, rfl, rfl, ?_⟩
      · simp only [RequiredAllocations, zero, ite_true, List.cons_append, List.nil_append]
      · intro event member
        have same : event = ⟨.vectorMemory, 1⟩ := by simpa only [List.mem_singleton] using member
        rw [same]
        exact memory
      · simp only [zero, ite_true]
    | allocated =>
      constructor
      · simp only [RequiredAllocations, zero, ite_true, List.append_assoc, List.singleton_append]
      · intro event member
        simp only [RequiredAllocations, zero, ite_true, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with same | same
        · rw [same]
          exact memory
        · rw [same]
          exact header

/-! Pointwise equations for the native String builder. -/

private theorem covReadLength (heap : ByteHeap) (address count : Nat) :
    (heap.readBytes address count).length = count := by
  induction count generalizing address with
  | zero => rfl
  | succ count ih =>
      change (heap.readByte address :: heap.readBytes (address + 1) count).length = count + 1
      simp only [List.length_cons, ih]

private theorem covReadGet (heap : ByteHeap) (address count index : Nat)
    (hi : index < count) :
    (heap.readBytes address count)[index]? = some (heap.readByte (address + index)) := by
  induction count generalizing address index with
  | zero => omega
  | succ count ih =>
      cases index with
      | zero => rfl
      | succ index =>
          change (heap.readBytes (address + 1) count)[index]? =
            some (heap.readByte (address + (index + 1)))
          simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
            ih (address + 1) index (by omega)

private theorem covCopyRegionRun (storage : StringStorage) (source : Bytes)
    (sourceOffset offset count : JInt64) :
    copyRegion storage source sourceOffset offset count =
      match JuliaLean.base.int.convert .u64
          (JuliaLean.base.int.mul_int count (JInt.wrap .i64 1)) with
      | .error error => .error ⟨.jl error, storage.allocations⟩
      | .ok size => .ok { storage with
          heap := JuliaLean.base.cmem.StandardC.copyBytes
            (JuliaLean.base.pointer.convertPtrType (destinationPointer offset))
            (JuliaLean.base.pointer.convertPtrType
              (JuliaLean.base.pointer.addPtrBytes (⟨JInt.wrap .u64 (2 ^ 63)⟩ : Ptr Byte)
                (JInt.wrap .u64 sourceOffset.val)))
            size (withSource storage source) } := by
  cases converted : JuliaLean.base.int.convert .u64
      (JuliaLean.base.int.mul_int count (JInt.wrap .i64 1)) <;>
    simp [copyRegion, JuliaLean.base.array.unsafeCopyPtr,
      JuliaLean.base.cmem.memmove, JuliaLean.base.cmem.StandardC.standardCMemoryOps,
      converted, Bind.bind, StateT.bind, StateT.pure, StateT.lift,
      Pure.pure, Except.bind, Except.pure,
      get, getThe, MonadStateOf.get, StateT.get,
      set, MonadStateOf.set, StateT.set,
      throw, throwThe, MonadExceptOf.throw] <;> rfl

private theorem covNatInt (n : Nat) (hn : n < 2 ^ 63) :
    (JInt.wrap .i64 (Int.ofNat n)).val = Int.ofNat n := by
  have hb : (-9223372036854775808 : Int) ≤ (n : Int) ∧ (n : Int) ≤ 9223372036854775807 := by omega
  exact JuliaLean.wrapInt_of_inRange .i64 (n : Int) hb

private theorem covNatWord (n : Nat) (hn : n < 2 ^ 64) :
    (JInt.wrap .u64 (Int.ofNat n)).val = Int.ofNat n := by
  have hb : (0 : Int) ≤ (n : Int) ∧ (n : Int) ≤ 18446744073709551615 := by omega
  exact JuliaLean.wrapInt_of_inRange .u64 (n : Int) hb

private theorem covWrapNat (n : Nat) (hn : n < 2 ^ 63) :
    wrapInt .i64 (Int.ofNat n) = Int.ofNat n :=
  covNatInt n hn

private theorem covNatIntToNat (n : Nat) (hn : n < 2 ^ 63) :
    (JInt.wrap .i64 (Int.ofNat n)).val.toNat = n := by
  rw [covNatInt n hn] <;> rfl

private theorem covNatWordToNat (n : Nat) (hn : n < 2 ^ 64) :
    (JInt.wrap .u64 (Int.ofNat n)).val.toNat = n := by
  rw [covNatWord n hn] <;> rfl

private theorem covConvertCount (n : Nat) (hn : n < 2 ^ 63) :
    JuliaLean.base.int.convert .u64 (JInt.wrap .i64 (Int.ofNat n)) =
      .ok (JInt.wrap .u64 (Int.ofNat n)) := by
  have hv := covNatInt n hn
  have fits : IntTy.u64.min ≤ (JInt.wrap .i64 (Int.ofNat n)).val ∧
      (JInt.wrap .i64 (Int.ofNat n)).val ≤ IntTy.u64.max := by
    rw [hv]
    change 0 ≤ (n : Int) ∧ (n : Int) ≤ 18446744073709551615
    omega
  unfold JuliaLean.base.int.convert JInt.convert
  rw [dite_eq_left fits]
  apply congrArg Except.ok
  apply Subtype.ext
  exact hv.trans (covNatWord n (by omega)).symm

private theorem covCountTimesOne (count : JInt64) :
    JuliaLean.base.int.mul_int count (JInt.wrap .i64 1) = count := by
  apply Subtype.ext
  rw [JuliaLean.Proofs.base.int.mul_int_val]
  change wrapInt .i64 (count.val * 1) = count.val
  rw [Int.mul_one]
  exact wrapInt_of_inRange .i64 _ count.property

private theorem covDestinationNat (offset : Nat) (ho : offset + 1 < 2 ^ 63) :
    (destinationPointer (JInt.wrap .i64 (Int.ofNat offset))).address.val.toNat = offset := by
  change (wrapInt .u64 (wrapInt .u64 (1 + wrapInt .u64
    (wrapInt .i64 (offset : Int))) - 1)).toNat = offset
  have hi := covNatInt offset (by omega)
  change wrapInt .i64 (offset : Int) = (offset : Int) at hi
  have hw := covNatWord offset (by omega)
  change wrapInt .u64 (offset : Int) = (offset : Int) at hw
  have hw1 : wrapInt .u64 (1 + (offset : Int)) = 1 + (offset : Int) :=
    JuliaLean.wrapInt_of_inRange .u64 _ (by
      change 0 ≤ 1 + (offset : Int) ∧ 1 + (offset : Int) ≤ 18446744073709551615
      omega)
  rw [hi, hw, hw1, show 1 + (offset : Int) - 1 = (offset : Int) by omega, hw]
  rfl

private theorem covSourceZero :
    (JuliaLean.base.pointer.addPtrBytes
      (⟨JInt.wrap .u64 (2 ^ 63)⟩ : Ptr Byte)
      (JInt.wrap .u64 (JInt.wrap .i64 0).val)).address.val.toNat = 2 ^ 63 := by
  decide

private theorem covReadSourceAt (storage : StringStorage) (source : Bytes)
    (index : Nat) (byte : UInt8) (hs : source.length < 2 ^ 63)
    (hi : source[index]? = some byte) :
    (withSource storage source).readByte (2 ^ 63 + index) =
      JInt.wrap .u8 (Int.ofNat byte.toNat) := by
  have hindex : index < source.length := by
    by_cases hn : index < source.length
    · exact hn
    · rw [List.getElem?_eq_none (by omega)] at hi
      cases hi
  change (if 2 ^ 63 ≤ (2 ^ 63 + index) % 2 ^ 64 ∧
      (2 ^ 63 + index) % 2 ^ 64 < 2 ^ 63 + source.length then
        JInt.wrap .u8
          (Int.ofNat (source[(2 ^ 63 + index) % 2 ^ 64 - 2 ^ 63]?.getD 0).toNat)
      else if (2 ^ 63 + index) % 2 ^ 64 == 2 ^ 63 + source.length then
        JInt.wrap .u8 0 else storage.heap.byteAt ((2 ^ 63 + index) % 2 ^ 64)) = _
  rw [Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  have offset : 2 ^ 63 + index - 2 ^ 63 = index := by omega
  rw [offset, hi] <;> rfl

private theorem covSourceBelow (storage : StringStorage) (source : Bytes) (address : Nat)
    (h : address < 2 ^ 63) :
    (withSource storage source).readByte address = storage.heap.readByte address := by
  change (if 2 ^ 63 ≤ address % 2 ^ 64 ∧
      address % 2 ^ 64 < 2 ^ 63 + source.length then _
      else if address % 2 ^ 64 == 2 ^ 63 + source.length then _
      else storage.heap.byteAt (address % 2 ^ 64)) = _
  have hm : address % 2 ^ 64 = address := Nat.mod_eq_of_lt (by omega)
  simp only [JuliaLean.base.pointer.addressMod, hm, if_neg (show
    ¬ (2 ^ 63 ≤ address ∧ address < 2 ^ 63 + source.length) by omega)]
  have hn : address ≠ 2 ^ 63 + source.length := by omega
  rw [beq_eq_false_iff_ne.mpr hn]
  change storage.heap.byteAt address = storage.heap.byteAt (address % 2 ^ 64)
  rw [Nat.mod_eq_of_lt (by omega)]

/-- The private String after one installed region copy of `source` at `offset`. -/
private def covCopied (storage : StringStorage) (source : Bytes) (offset : Nat) :
    StringStorage :=
  { storage with
    heap := JuliaLean.base.cmem.StandardC.copyBytes
      (JuliaLean.base.pointer.convertPtrType (destinationPointer (JInt.wrap .i64 (Int.ofNat offset))))
      (JuliaLean.base.pointer.convertPtrType
        (JuliaLean.base.pointer.addPtrBytes (⟨JInt.wrap .u64 (2 ^ 63)⟩ : Ptr Byte)
          (JInt.wrap .u64 (JInt.wrap .i64 0).val)))
      (JInt.wrap .u64 (Int.ofNat source.length)) (withSource storage source) }

private theorem covCopyNat (storage : StringStorage) (source : Bytes) (offset : Nat)
    (hs : source.length < 2 ^ 63) :
    copyRegion storage source (JInt.wrap .i64 0) (JInt.wrap .i64 (Int.ofNat offset))
        (JInt.wrap .i64 (Int.ofNat source.length)) =
      .ok (covCopied storage source offset) := by
  rw [covCopyRegionRun, covCountTimesOne, covConvertCount source.length hs] <;> rfl

private theorem covCopiedAt (storage : StringStorage) (source : Bytes) (offset index : Nat)
    (byte : UInt8) (hs : source.length < 2 ^ 63) (ho : offset + 1 < 2 ^ 63)
    (hi : source[index]? = some byte) :
    (covCopied storage source offset).heap.readByte (offset + index) =
      JInt.wrap .u8 (Int.ofNat byte.toNat) := by
  have hindex : index < source.length := by
    by_cases hn : index < source.length
    · exact hn
    · rw [List.getElem?_eq_none (by omega)] at hi
      cases hi
  have hcount : (JInt.wrap .u64 (Int.ofNat source.length)).val.toNat = source.length :=
    covNatWordToNat source.length (by omega)
  have hd : JuliaLean.base.cmem.pointerAddress
      (JuliaLean.base.pointer.convertPtrType (S := Unit)
        (destinationPointer (JInt.wrap .i64 (Int.ofNat offset)))) = offset :=
    covDestinationNat offset ho
  have hsrc : JuliaLean.base.cmem.pointerAddress
      (JuliaLean.base.pointer.convertPtrType (S := Unit)
        (JuliaLean.base.pointer.addPtrBytes (⟨JInt.wrap .u64 (2 ^ 63)⟩ : Ptr Byte)
          (JInt.wrap .u64 (JInt.wrap .i64 0).val))) = 2 ^ 63 :=
    covSourceZero
  have step := JuliaLean.base.cmem.StandardC.copyBytes_fold_at
    (JuliaLean.base.pointer.convertPtrType (destinationPointer (JInt.wrap .i64 (Int.ofNat offset))))
    (JuliaLean.base.pointer.convertPtrType
      (JuliaLean.base.pointer.addPtrBytes (⟨JInt.wrap .u64 (2 ^ 63)⟩ : Ptr Byte)
        (JInt.wrap .u64 (JInt.wrap .i64 0).val)))
    (withSource storage source) (2 ^ 64) (JInt.wrap .u64 (Int.ofNat source.length)).val.toNat
    index (JuliaLean.base.cmem.StandardC.csize_toNat_le _) (Nat.le_refl _)
    (by rw [hcount]; exact hindex)
  rw [hd, hsrc, covReadSourceAt storage source index byte hs hi] at step
  exact step

private theorem covCopiedOutside (storage : StringStorage) (source : Bytes)
    (offset address : Nat) (hs : source.length < 2 ^ 63)
    (ho : offset + source.length + 1 < 2 ^ 63) (ha : address < 2 ^ 63)
    (hout : address < offset ∨ offset + source.length ≤ address) :
    (covCopied storage source offset).heap.readByte address =
      storage.heap.readByte address := by
  have hcount : (JInt.wrap .u64 (Int.ofNat source.length)).val.toNat = source.length :=
    covNatWordToNat source.length (by omega)
  have hd : JuliaLean.base.cmem.pointerAddress
      (JuliaLean.base.pointer.convertPtrType (S := Unit)
        (destinationPointer (JInt.wrap .i64 (Int.ofNat offset)))) = offset :=
    covDestinationNat offset (by omega)
  have step := JuliaLean.base.cmem.StandardC.copyBytes_fold_other
    (JuliaLean.base.pointer.convertPtrType (destinationPointer (JInt.wrap .i64 (Int.ofNat offset))))
    (JuliaLean.base.pointer.convertPtrType
      (JuliaLean.base.pointer.addPtrBytes (⟨JInt.wrap .u64 (2 ^ 63)⟩ : Ptr Byte)
        (JInt.wrap .u64 (JInt.wrap .i64 0).val)))
    (withSource storage source) (JInt.wrap .u64 (Int.ofNat source.length)).val.toNat address
    (by
      intro k hk
      rw [hcount] at hk
      unfold JuliaLean.base.pointer.addressMod
      rw [hd]
      have h1 : address % 2 ^ 64 = address := Nat.mod_eq_of_lt (by omega)
      have h2 : (offset + k) % 2 ^ 64 = offset + k := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]
      omega)
  rw [covSourceBelow storage source address ha] at step
  exact step

private def covFreshString (initial : AllocationSite → Nat → Byte)
    (site : AllocationSite) (size : Nat) : StringStorage :=
  { size := JInt.wrap .i64 (Int.ofNat size)
    heap :=
      { byteAt := fun address => if address == size + 1 then JInt.wrap .u8 0
          else initial site address
        validByte := fun address => decide (1 ≤ address ∧ address ≤ size + 1) }
    allocations := [⟨site, size⟩] }

private def covRawString (allocation : Allocation)
    (initial : AllocationSite → Nat → Byte) (site : AllocationSite)
    (word : JInt64) (size : Nat) (fits : size < 2 ^ 64) : Except StringFailure StringStorage :=
  let reached : List AllocationEvent :=
    if size == 0 || decide (2 ^ 64 - 10 < size) then [] else [⟨site, size⟩]
  match JuliaLean.base.strings.string.jlAllocString (allocation site) size fits with
  | .error error => .error ⟨error, reached⟩
  | .ok _ => .ok { size := word, heap := (covFreshString initial site size).heap, allocations := reached }

private theorem covRawStringAllocation (allocation : Allocation)
    (initial : AllocationSite → Nat → Byte) (site : AllocationSite)
    (word : JInt64) (size : Nat) (fits : size < 2 ^ 64)
    (hpos : 0 < size) (hsize : size < 2 ^ 63) :
    covRawString allocation initial site word size fits =
      match allocation site size with
      | .outOfMemory => .error ⟨.outOfMemory, [⟨site, size⟩]⟩
      | .allocated => .ok { (covFreshString initial site size) with size := word } := by
  have hn : size ≠ 0 := by omega
  have hb : ¬ 2 ^ 64 - 10 < size := by omega
  simp only [covRawString, JuliaLean.base.strings.string.jlAllocString, beq_eq_false_iff_ne.mpr hn,
    hb, decide_false, Bool.false_or, Bool.false_eq_true, if_false]
  cases allocation site size <;> rfl

private theorem covStringN (allocation : Allocation)
    (initial : AllocationSite → Nat → Byte) (site : AllocationSite) (word : JInt64) :
    allocateString allocation initial site word =
      (JuliaLean.base.int.convert .u64 word).mapError (fun e => (⟨.jl e, []⟩ : StringFailure)) >>=
        fun size => covRawString allocation initial site word size.val.toNat
          (by
            have hi := size.property.2
            change size.val ≤ 18446744073709551615 at hi
            omega) := by
  unfold allocateString JuliaLean.base.strings.string.stringN covRawString covFreshString <;> rfl

private theorem covStringConverted (allocation : Allocation)
    (initial : AllocationSite → Nat → Byte) (site : AllocationSite)
    (word : JInt64) (size : JInt .u64) (converted : JuliaLean.base.int.convert .u64 word = .ok size)
    (fits : size.val.toNat < 2 ^ 64) :
    allocateString allocation initial site word =
      covRawString allocation initial site word size.val.toNat fits := by
  rw [covStringN, converted]
  rfl

private theorem covRawStringCount (allocation : Allocation)
    (initial : AllocationSite → Nat → Byte) (site : AllocationSite) (word : JInt64)
    (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (eq : a = b) :
    covRawString allocation initial site word a ha = covRawString allocation initial site word b hb := by
  subst b
  rfl

private theorem covStringAllocation (allocation : Allocation)
    (initial : AllocationSite → Nat → Byte) (site : AllocationSite) (size : Nat)
    (hpos : 0 < size) (hsize : size < 2 ^ 63) :
    allocateString allocation initial site (JInt.wrap .i64 (Int.ofNat size)) =
      match allocation site size with
      | .outOfMemory => .error ⟨.outOfMemory, [⟨site, size⟩]⟩
      | .allocated => .ok (covFreshString initial site size) := by
  have hw := covNatWordToNat size (by omega)
  have fits : (JInt.wrap .u64 (Int.ofNat size)).val.toNat < 2 ^ 64 := by rw [hw]; omega
  calc
    _ = covRawString allocation initial site (JInt.wrap .i64 (Int.ofNat size))
        (JInt.wrap .u64 (Int.ofNat size)).val.toNat fits :=
      covStringConverted allocation initial site _ _ (covConvertCount size hsize) fits
    _ = covRawString allocation initial site (JInt.wrap .i64 (Int.ofNat size)) size (by omega) :=
      covRawStringCount allocation initial site _ _ _ fits (by omega) hw
    _ = _ := covRawStringAllocation allocation initial site _ size (by omega) hpos hsize

private theorem covSizeSum (a b : Nat) (h : a + b < 2 ^ 63) :
    JuliaLean.base.strings.substring.int 0 + JInt.wrap .i64 (Int.ofNat a) +
        JInt.wrap .i64 (Int.ofNat b) = JInt.wrap .i64 (Int.ofNat (a + b)) := by
  apply Subtype.ext
  show wrapInt .i64 (wrapInt .i64 (wrapInt .i64 0 + wrapInt .i64 (Int.ofNat a)) +
      wrapInt .i64 (Int.ofNat b)) = wrapInt .i64 (Int.ofNat (a + b))
  simp only [show wrapInt .i64 0 = 0 from rfl, Int.zero_add,
    JuliaLean.Proofs.base.int.wrapInt_add_left, JuliaLean.Proofs.base.int.wrapInt_add_right,
    Int.natCast_add] <;> rfl

private theorem covOffsetNext (a : Nat) (h : 1 + a < 2 ^ 63) :
    JuliaLean.base.strings.substring.int 1 + JInt.wrap .i64 (Int.ofNat a) =
      JInt.wrap .i64 (Int.ofNat (1 + a)) := by
  apply Subtype.ext
  show wrapInt .i64 (wrapInt .i64 1 + wrapInt .i64 (Int.ofNat a)) =
    wrapInt .i64 (Int.ofNat (1 + a))
  rw [show wrapInt .i64 1 = Int.ofNat 1 from rfl, covWrapNat a (by omega)] <;> rfl

private theorem covOneOffset :
    JuliaLean.base.strings.substring.int 1 = JInt.wrap .i64 (Int.ofNat 1) := rfl

private theorem covExceptOkBind {ε α β : Type} (x : α) (f : α → Except ε β) :
    ((Except.ok x : Except ε α) >>= f) = f x := rfl

private theorem covConcatExpanded (allocation : Allocation)
    (initial : AllocationSite → Nat → Byte) (site : AllocationSite) (left right : Bytes) :
    concatenate allocation initial site left right =
      (do
        let out ← allocateString allocation initial site
          (JuliaLean.base.strings.substring.int 0 + JInt.wrap .i64 (Int.ofNat left.length) +
            JInt.wrap .i64 (Int.ofNat right.length))
        let first ← copyRegion out left (JInt.wrap .i64 0)
          (JuliaLean.base.strings.substring.int 1) (JInt.wrap .i64 (Int.ofNat left.length))
        copyRegion first right (JInt.wrap .i64 0)
          (JuliaLean.base.strings.substring.int 1 + JInt.wrap .i64 (Int.ofNat left.length))
          (JInt.wrap .i64 (Int.ofNat right.length))) := by
  simp! [concatenate, builderOps, JuliaLean.base.strings.basic.concat,
    JuliaLean.base.strings.substring.stringRestricted, JuliaLean.base.strings.substring.buildString,
    JuliaLean.base.strings.substring.writeStringArgs, JuliaLean.base.strings.substring.stringArgSize,
    JuliaLean.base.strings.substring.writeStringArg, JuliaLean.base.strings.substring.unsafeStringString,
    JuliaLean.base.strings.substring.zero, JuliaLean.base.strings.substring.one,
    bind_assoc] <;> rfl

/-- The private String produced by one successful native concatenation. -/
private def covConcatResult (initial : AllocationSite → Nat → Byte) (site : AllocationSite)
    (left right : Bytes) : StringStorage :=
  covCopied (covCopied (covFreshString initial site (left.length + right.length)) left 1)
    right (1 + left.length)

private theorem covConcatOutcome (allocation : Allocation)
    (initial : AllocationSite → Nat → Byte) (site : AllocationSite) (left right : Bytes)
    (hpos : 0 < left.length + right.length)
    (hsize : left.length + right.length + 2 < 2 ^ 63) :
    concatenate allocation initial site left right =
      match allocation site (left.length + right.length) with
      | .outOfMemory => .error ⟨.outOfMemory, [⟨site, left.length + right.length⟩]⟩
      | .allocated => .ok (covConcatResult initial site left right) := by
  have hl : left.length < 2 ^ 63 := by omega
  have hr : right.length < 2 ^ 63 := by omega
  rw [covConcatExpanded, covSizeSum left.length right.length (by omega),
    covOffsetNext left.length (by omega), covOneOffset,
    covStringAllocation allocation initial site _ hpos (by omega)]
  cases allocation site (left.length + right.length) with
  | outOfMemory => rfl
  | allocated =>
      simp only [covExceptOkBind, covCopyNat _ left 1 hl,
        covCopyNat _ right (1 + left.length) hr] <;> rfl

private theorem covConcatenatedAt (initial : AllocationSite → Nat → Byte)
    (site : AllocationSite) (left right : Bytes) (index : Nat) (byte : UInt8)
    (hsize : left.length + right.length + 2 < 2 ^ 63)
    (hbyte : (left ++ right)[index]? = some byte) :
    (covConcatResult initial site left right).heap.readByte (1 + index) =
      JInt.wrap .u8 (Int.ofNat byte.toNat) := by
  unfold covConcatResult
  by_cases hi : index < left.length
  · rw [List.getElem?_append_left hi] at hbyte
    rw [covCopiedOutside _ right (1 + left.length) (1 + index) (by omega) (by omega)
      (by omega) (Or.inl (by omega))]
    exact covCopiedAt _ left 1 index byte (by omega) (by omega) hbyte
  · rw [List.getElem?_append_right (by omega)] at hbyte
    have loc : 1 + index = 1 + left.length + (index - left.length) := by omega
    rw [loc]
    exact covCopiedAt _ right (1 + left.length) (index - left.length) byte
      (by omega) (by omega) hbyte

private theorem covConcatenatedBytes (initial : AllocationSite → Nat → Byte)
    (site : AllocationSite) (left right : Bytes)
    (hsize : left.length + right.length + 2 < 2 ^ 63) :
    stringBytes (covConcatResult initial site left right) = left ++ right := by
  have hcount : (covConcatResult initial site left right).size.val.toNat =
      left.length + right.length :=
    covNatIntToNat (left.length + right.length) (by omega)
  have hlength : (stringBytes (covConcatResult initial site left right)).length =
      left.length + right.length := by
    unfold stringBytes
    rw [List.length_map, covReadLength, hcount]
  apply List.ext_getElem?
  intro index
  by_cases hi : index < (left ++ right).length
  · have hbyte : (left ++ right)[index]? = some ((left ++ right)[index]'hi) :=
      List.getElem?_eq_getElem hi
    have hc : index < (covConcatResult initial site left right).size.val.toNat := by
      rw [hcount]
      simpa only [List.length_append] using hi
    simp only [stringBytes, List.getElem?_map, covReadGet _ _ _ _ hc, Option.map_some]
    rw [covConcatenatedAt initial site left right index ((left ++ right)[index]'hi) hsize hbyte,
      JuliaLean.Proofs.base.loading.Models1Group9.SHAString.shaCopiedByte]
    exact hbyte.symm
  · have h1 : (stringBytes (covConcatResult initial site left right)).length ≤ index := by
      rw [hlength]
      simp only [List.length_append] at hi
      omega
    have h2 : (left ++ right).length ≤ index := by omega
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

private def covFinishString (before : State) : Except StringFailure StringStorage →
    EStateM.Result Error State Bytes
  | .error failure => .error (.string failure.error)
      { before with allocations := before.allocations ++ failure.allocations }
  | .ok storage => .ok (stringBytes storage)
      { before with allocations := before.allocations ++ storage.allocations }

private theorem covFinishRun (before : State) (result : Except StringFailure StringStorage) :
    (concatenateM.match_1 (fun _ => M Bytes) result
      (fun failure => do
        modify fun state : State => { state with allocations := state.allocations ++ failure.allocations }
        throw (.string failure.error))
      (fun storage => do
        modify fun state : State => { state with allocations := state.allocations ++ storage.allocations }
        pure (stringBytes storage)) before) = covFinishString before result := by
  delta concatenateM.match_1
  cases result <;> rfl

attribute [local irreducible] concatenate in
private theorem covFinishAction_eq :
    concatenateM = fun allocation initial site left right =>
      concatenateM.match_1 (fun _ => M Bytes) (concatenate allocation initial site left right)
        (fun failure => do
          modify fun state : State => { state with allocations := state.allocations ++ failure.allocations }
          throw (.string failure.error))
        (fun storage => do
          modify fun state : State => { state with allocations := state.allocations ++ storage.allocations }
          pure (stringBytes storage)) := by
  exact Eq.refl concatenateM

private theorem covFinishOutcome (before : State) (outcome : StringAllocationOutcome)
    (event : AllocationEvent) (storage : StringStorage) (bytes : Bytes)
    (contents : stringBytes storage = bytes) (events : storage.allocations = [event]) :
    covFinishString before
      (match outcome with
      | .outOfMemory => .error ⟨.outOfMemory, [event]⟩
      | .allocated => .ok storage) =
      match outcome with
      | .outOfMemory => .error (.string .outOfMemory)
          { before with allocations := before.allocations ++ [event] }
      | .allocated => .ok bytes
          { before with allocations := before.allocations ++ [event] } := by
  cases outcome <;> simp only [covFinishString, contents, events]

attribute [local irreducible] concatenate in
private theorem covFinishModel (allocation : Allocation)
    (initial : AllocationSite → Nat → Byte) (site : AllocationSite)
    (left right : Bytes) (before : State) :
    concatenateM allocation initial site left right before =
      covFinishString before (concatenate allocation initial site left right) := by
  rw [covFinishAction_eq]
  exact covFinishRun before (concatenate allocation initial site left right)

attribute [local irreducible] concatenate in
private theorem covConcatMExact (allocation : Allocation)
    (initial : AllocationSite → Nat → Byte) (site : AllocationSite) (left right : Bytes)
    (hpos : 0 < left.length + right.length)
    (hsize : left.length + right.length + 2 < 2 ^ 63) (before : State) :
    concatenateM allocation initial site left right before =
      match allocation site (left.length + right.length) with
      | .outOfMemory => .error (.string .outOfMemory)
          { before with allocations := before.allocations ++ [⟨site, left.length + right.length⟩] }
      | .allocated => .ok (left ++ right)
          { before with allocations := before.allocations ++ [⟨site, left.length + right.length⟩] } := by
  calc
    _ = covFinishString before (concatenate allocation initial site left right) :=
      covFinishModel allocation initial site left right before
    _ = _ := (congrArg (covFinishString before)
      (covConcatOutcome allocation initial site left right hpos hsize)).trans
        (covFinishOutcome before _ _ _ _ (covConcatenatedBytes initial site left right hsize) rfl)

/-! Command bytes and allocation order. -/

private theorem covAtBytes : lit "@" = ([64] : Bytes) := by
  simp only [lit, String.toUTF8_eq_toByteArray,
    coverageByteList] <;> rfl

private theorem covAtLength : (lit "@").length = 1 := by
  rw [covAtBytes] <;> rfl

private theorem covCoveragePrefixLength : (lit "--code-coverage=").length = 16 := by
  simp only [lit, String.toUTF8_eq_toByteArray,
    coverageByteList] <;> rfl

private theorem covModePrefixLength : (lit "--code-coverage-mode=").length = 21 := by
  simp only [lit, String.toUTF8_eq_toByteArray,
    coverageByteList] <;> rfl

private theorem covUserLength : (lit "user").length = 4 := by
  simp only [lit, String.toUTF8_eq_toByteArray,
    coverageByteList] <;> rfl

private theorem covCountLength : (lit "count").length = 5 := by
  simp only [lit, String.toUTF8_eq_toByteArray,
    coverageByteList] <;> rfl

private theorem covHitLength : (lit "hit").length = 3 := by
  simp only [lit, String.toUTF8_eq_toByteArray,
    coverageByteList] <;> rfl

private def covScopeBytes (input : CacheFlagOptions.Input) : Bytes :=
  match input.flags.coverage_path with
  | none => lit "user"
  | some path => lit "@" ++ path

private def covFirstBytes (input : CacheFlagOptions.Input) : Bytes :=
  lit "--code-coverage=" ++ covScopeBytes input

private def covSecondBytes (input : CacheFlagOptions.Input) : Bytes :=
  lit "--code-coverage-mode=" ++ covModeBytes input

private theorem covScopeLength (input : CacheFlagOptions.Input) :
    (covScopeBytes input).length =
      match input.flags.coverage_path with
      | none => 4
      | some path => path.length + 1 := by
  unfold covScopeBytes
  cases input.flags.coverage_path with
  | none => exact covUserLength
  | some path => simp only [List.length_append, covAtBytes, List.length_singleton, Nat.add_comm]

private theorem covSecondLength (input : CacheFlagOptions.Input) :
    (covSecondBytes input).length = if input.flags.coverage.val = 2 then 26 else 24 := by
  by_cases h : input.flags.coverage.val = 2 <;>
    simp [covSecondBytes, covModeBytes, h, covModePrefixLength, covCountLength, covHitLength]

private theorem covScopeFits (input : CacheFlagOptions.Input) :
    (covScopeBytes input).length + 18 < 2 ^ 63 := by
  unfold covScopeBytes
  cases hp : input.flags.coverage_path with
  | none =>
      show (lit "user").length + 18 < 2 ^ 63
      rw [covUserLength]
      omega
  | some path =>
      have hs := input.pathSmall path hp
      show (lit "@" ++ path).length + 18 < 2 ^ 63
      rw [List.length_append, covAtLength]
      omega

private theorem covModeFits (input : CacheFlagOptions.Input) :
    (covModeBytes input).length = 5 ∨ (covModeBytes input).length = 3 := by
  by_cases h : input.flags.coverage.val = 2 <;>
    simp [covModeBytes, h, covCountLength, covHitLength]

private theorem covPrefixAt (left right : Bytes) : BytesAt (left ++ right) 0 left := by
  intro index hi
  simp only [Nat.zero_add]
  exact List.getElem?_append_left hi

private theorem covSuffixAt (left right : Bytes) :
    BytesAt (left ++ right) left.length right := by
  intro index hi
  rw [List.getElem?_append_right (by omega)]
  congr 1
  omega

private theorem covCommandTwo (input : CacheFlagOptions.Input)
    (enabled : input.flags.coverage.val ≠ 0) :
    CommandBytes input [some (covFirstBytes input), some (covSecondBytes input)] := by
  simp only [CommandBytes, enabled, if_false]
  refine ⟨covFirstBytes input, covSecondBytes input, rfl,
    covPrefixAt _ _, ?_, covPrefixAt _ _, ?_⟩
  · cases hp : input.flags.coverage_path with
    | none =>
        unfold covFirstBytes covScopeBytes
        rw [hp]
        constructor
        · simp only [List.length_append, covCoveragePrefixLength, covUserLength]
        · simpa only [covCoveragePrefixLength] using
            covSuffixAt (lit "--code-coverage=") (lit "user")
    | some path =>
        unfold covFirstBytes covScopeBytes
        rw [hp, covAtBytes]
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_singleton, covCoveragePrefixLength]
          omega
        · have h := (covSuffixAt (lit "--code-coverage=") (64 :: path)) 0 (by simp)
          first
          | simpa only [covCoveragePrefixLength, Nat.add_zero, List.singleton_append,
              List.getElem?_cons_zero] using h
          | (rw [List.getElem?_append_right (by rw [covCoveragePrefixLength]; omega),
              covCoveragePrefixLength] <;> rfl)
        · have h := covSuffixAt (lit "--code-coverage=" ++ [64]) path
          simpa only [List.length_append, covCoveragePrefixLength, List.length_singleton,
            List.append_assoc, List.singleton_append] using h
  · by_cases hc : input.flags.coverage.val = 2
    · rw [if_pos hc]
      constructor
      · simp only [covSecondBytes, covModeBytes, hc, if_true,
          List.length_append, covModePrefixLength, covCountLength]
      · simpa only [covSecondBytes, covModeBytes, hc, if_true, covModePrefixLength] using
          covSuffixAt (lit "--code-coverage-mode=") (lit "count")
    · rw [if_neg hc]
      constructor
      · simp only [covSecondBytes, covModeBytes, hc, if_false,
          List.length_append, covModePrefixLength, covHitLength]
      · simpa only [covSecondBytes, covModeBytes, hc, if_false, covModePrefixLength] using
          covSuffixAt (lit "--code-coverage-mode=") (lit "hit")

private theorem covLiteralCommand (allocation : Allocation) (input : CacheFlagOptions.Input)
    (enabled : input.flags.coverage.val ≠ 0) (before : State) :
    covCommandOutcome input before
      (covLiteralResult allocation [covFirstBytes input, covSecondBytes input] before) := by
  simp only [covLiteralResult, List.length_cons, List.length_nil]
  cases allocation .vectorMemory 2 with
  | outOfMemory => exact ⟨rfl, fun _ _ => rfl⟩
  | allocated =>
    cases allocation .vectorHeader 0 with
    | outOfMemory =>
      refine ⟨rfl, ?_⟩
      intro index beforeEnd
      exact List.getElem?_append_left beforeEnd
    | allocated =>
      refine ⟨rfl, ?_, ?_, covValidSmall before.vectors 2 (Or.inr rfl) _ rfl, ?_, ?_, ?_⟩
      · simp only [covHeap, List.length_append, List.length_singleton]
      · simp only [covHeap, List.length_append, List.length_singleton]
      · intro index beforeEnd
        exact List.getElem?_append_left beforeEnd
      · intro index beforeEnd
        exact List.getElem?_append_left beforeEnd
      · change CommandBytes input
          ((covHeap before.vectors 2
            [some (covFirstBytes input), some (covSecondBytes input)]).contents
              before.vectors.arrays.length)
        rw [covContentsSmall _ 2 (Or.inr rfl)]
        exact covCommandTwo input enabled

/-- A concatenation with a fixed raw site, size and output, observed only
through its pointwise equation. -/
private theorem covCatThenCommand (input : CacheFlagOptions.Input) (allocation : Allocation)
    (site : AllocationSite) (n : Nat) (output : Bytes) (act : M Bytes)
    (spec : ∀ state : State, act state =
      match allocation site n with
      | .outOfMemory => .error (.string .outOfMemory)
          { state with allocations := state.allocations ++ [⟨site, n⟩] }
      | .allocated => .ok output
          { state with allocations := state.allocations ++ [⟨site, n⟩] })
    (next : Bytes → M Nat)
    (hn : ∀ state, covCommandOutcome input state (next output state)) (before : State) :
    covCommandOutcome input before ((act >>= next) before) := by
  rw [covBind, spec before]
  cases allocation site n with
  | outOfMemory => exact ⟨rfl, fun _ _ => rfl⟩
  | allocated => exact hn { before with allocations := before.allocations ++ [⟨site, n⟩] }

set_option maxRecDepth 4096 in
private theorem covTailCommand (allocation : Allocation) (input : CacheFlagOptions.Input)
    (enabled : input.flags.coverage.val ≠ 0)
    (cat : AllocationSite → Bytes → Bytes → M Bytes)
    (catSpec : ∀ (site : AllocationSite) (left right : Bytes),
      0 < left.length + right.length → left.length + right.length + 2 < 2 ^ 63 →
      ∀ state : State, cat site left right state =
        match allocation site (left.length + right.length) with
        | .outOfMemory => .error (.string .outOfMemory)
            { state with allocations := state.allocations ++ [⟨site, left.length + right.length⟩] }
        | .allocated => .ok (left ++ right)
            { state with allocations := state.allocations ++ [⟨site, left.length + right.length⟩] })
    (scope : Bytes) (hscope : scope = covScopeBytes input) (state : State) :
    covCommandOutcome input state
      ((cat .coverageArgument (lit "--code-coverage=") scope >>= fun first =>
        cat .modeArgument (lit "--code-coverage-mode=") (covModeBytes input) >>= fun second =>
          vectorLiteral allocation [first, second]) state) := by
  subst scope
  have scopeSmall := covScopeFits input
  have modeSmall := covModeFits input
  have first := catSpec .coverageArgument (lit "--code-coverage=") (covScopeBytes input)
    (by rw [covCoveragePrefixLength]; omega) (by rw [covCoveragePrefixLength]; omega)
  have second := catSpec .modeArgument (lit "--code-coverage-mode=") (covModeBytes input)
    (by rw [covModePrefixLength]; omega)
    (by rw [covModePrefixLength]; rcases modeSmall with h | h <;> omega)
  change (∀ final : State, cat .coverageArgument (lit "--code-coverage=") (covScopeBytes input) final =
    match allocation .coverageArgument ((lit "--code-coverage=").length + (covScopeBytes input).length) with
    | .outOfMemory => .error (.string .outOfMemory)
        { final with allocations := final.allocations ++
            [⟨.coverageArgument, (lit "--code-coverage=").length + (covScopeBytes input).length⟩] }
    | .allocated => .ok (covFirstBytes input)
        { final with allocations := final.allocations ++
            [⟨.coverageArgument, (lit "--code-coverage=").length + (covScopeBytes input).length⟩] }) at first
  change (∀ final : State, cat .modeArgument (lit "--code-coverage-mode=") (covModeBytes input) final =
    match allocation .modeArgument ((lit "--code-coverage-mode=").length + (covModeBytes input).length) with
    | .outOfMemory => .error (.string .outOfMemory)
        { final with allocations := final.allocations ++
            [⟨.modeArgument, (lit "--code-coverage-mode=").length + (covModeBytes input).length⟩] }
    | .allocated => .ok (covSecondBytes input)
        { final with allocations := final.allocations ++
            [⟨.modeArgument, (lit "--code-coverage-mode=").length + (covModeBytes input).length⟩] }) at second
  apply covCatThenCommand input allocation .coverageArgument _ (covFirstBytes input) _ first
  intro middle
  apply covCatThenCommand input allocation .modeArgument _ (covSecondBytes input) _ second
  intro final
  rw [covLiteralTwo]
  apply covLiteralCommand
  exact enabled

set_option maxRecDepth 4096 in
private theorem covEnabledCommand (allocation : Allocation) (input : CacheFlagOptions.Input)
    (enabled : input.flags.coverage.val ≠ 0)
    (cat : AllocationSite → Bytes → Bytes → M Bytes)
    (spec : ∀ (site : AllocationSite) (left right : Bytes),
      0 < left.length + right.length → left.length + right.length + 2 < 2 ^ 63 →
      ∀ state : State, cat site left right state =
        match allocation site (left.length + right.length) with
        | .outOfMemory => .error (.string .outOfMemory)
            { state with allocations := state.allocations ++ [⟨site, left.length + right.length⟩] }
        | .allocated => .ok (left ++ right)
            { state with allocations := state.allocations ++ [⟨site, left.length + right.length⟩] })
    (before : State) :
    covCommandOutcome input before
      (covEnabledAction allocation cat input.flags.coverage_path (covModeBytes input) before) := by
    unfold covEnabledAction
    cases hp : input.flags.coverage_path with
    | none =>
        exact covTailCommand allocation input enabled cat spec (lit "user")
          (by simp only [covScopeBytes, hp]) before
    | some path =>
        have pathSmall := input.pathSmall path hp
        exact covCatThenCommand input allocation .scope _ _ _
          (spec .scope (lit "@") path (by rw [covAtLength]; omega)
            (by rw [covAtLength]; omega))
          (fun scope =>
            cat .coverageArgument (lit "--code-coverage=") scope >>= fun first =>
              cat .modeArgument (lit "--code-coverage-mode=") (covModeBytes input) >>= fun second =>
                vectorLiteral allocation [first, second])
          (fun state => covTailCommand allocation input enabled cat spec (lit "@" ++ path)
            (by simp only [covScopeBytes, hp]) state) before

private theorem covCoverageCommand (allocation : Allocation)
    (initial : AllocationSite → Nat → Byte) (input : CacheFlagOptions.Input)
    (before : State) :
    covCommandOutcome input before (coverageCacheOptions allocation initial input before) := by
  by_cases enabled : input.flags.coverage.val = 0
  · exact covDisabledFresh allocation initial input enabled before
  · rw [covEnabledRun allocation initial input enabled]
    exact covEnabledCommand allocation input enabled _ (covConcatMExact allocation initial) before

private def covAllocationOutcome (allocation : Allocation) (before : State)
    (required : List AllocationEvent) (memorySize : Nat) :
    EStateM.Result Error State Nat → Prop
  | .ok _ after =>
      after.allocations = before.allocations ++ required ∧
      ∀ event ∈ required, allocation event.site event.size = .allocated
  | .error error after =>
      error = .string .outOfMemory ∧
      ∃ prior refused later,
        required = prior ++ refused :: later ∧
        (∀ event ∈ prior, allocation event.site event.size = .allocated) ∧
        allocation refused.site refused.size = .outOfMemory ∧
        after.allocations = before.allocations ++ prior ++ [refused] ∧
        after.vectors.arrays = before.vectors.arrays ∧
        (if refused.site = .vectorHeader then
          after.vectors.memories = before.vectors.memories ++ [List.replicate memorySize none]
         else after.vectors.memories = before.vectors.memories)

private theorem covLiteralAllocation (allocation : Allocation) (first second : Bytes)
    (before : State) :
    covAllocationOutcome allocation before [⟨.vectorMemory, 2⟩, ⟨.vectorHeader, 0⟩] 2
      (covLiteralResult allocation [first, second] before) := by
  simp only [covLiteralResult, List.length_cons, List.length_nil]
  cases memory : allocation .vectorMemory 2 with
  | outOfMemory =>
      refine ⟨rfl, [], ⟨.vectorMemory, 2⟩, [⟨.vectorHeader, 0⟩], rfl,
        ?_, memory, ?_, rfl, rfl⟩
      · intro event impossible
        cases impossible
      · simp only [List.append_nil]
  | allocated =>
      cases header : allocation .vectorHeader 0 with
      | outOfMemory =>
          refine ⟨rfl, [⟨.vectorMemory, 2⟩], ⟨.vectorHeader, 0⟩, [], rfl,
            ?_, header, rfl, rfl, rfl⟩
          intro event member
          have same : event = ⟨.vectorMemory, 2⟩ := by simpa using member
          rw [same]
          exact memory
      | allocated =>
          constructor
          · exact List.append_assoc _ _ _
          · intro event member
            simp only [List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl
            · exact memory
            · exact header

private theorem covCatThenAllocation (allocation : Allocation) (site : AllocationSite) (n : Nat)
    (output : Bytes) (act : M Bytes)
    (spec : ∀ state : State, act state =
      match allocation site n with
      | .outOfMemory => .error (.string .outOfMemory)
          { state with allocations := state.allocations ++ [⟨site, n⟩] }
      | .allocated => .ok output
          { state with allocations := state.allocations ++ [⟨site, n⟩] })
    (notHeader : site ≠ .vectorHeader) (required : List AllocationEvent) (memorySize : Nat)
    (next : Bytes → M Nat)
    (hn : ∀ state, covAllocationOutcome allocation state required memorySize (next output state))
    (before : State) :
    covAllocationOutcome allocation before (⟨site, n⟩ :: required) memorySize
      ((act >>= next) before) := by
  rw [covBind, spec before]
  cases allocated : allocation site n with
  | outOfMemory =>
      refine ⟨rfl, [], ⟨site, n⟩, required, rfl, ?_, allocated, ?_, rfl, ?_⟩
      · intro event impossible
        cases impossible
      · simp only [List.append_nil]
      · simp only [notHeader, if_false]
  | allocated =>
      have hnext := hn { before with allocations := before.allocations ++ [⟨site, n⟩] }
      show covAllocationOutcome allocation before (⟨site, n⟩ :: required) memorySize
        (next output { before with allocations := before.allocations ++ [⟨site, n⟩] })
      revert hnext
      generalize next output { before with allocations := before.allocations ++ [⟨site, n⟩] } =
        result
      intro hnext
      cases result with
      | ok value after =>
          obtain ⟨hlog, hall⟩ := hnext
          refine ⟨hlog.trans (List.append_assoc _ _ _), ?_⟩
          intro event member
          rcases List.mem_cons.mp member with same | rest
          · rw [same]
            exact allocated
          · exact hall event rest
      | error error after =>
          obtain ⟨isError, prior, refused, later, events, priorOK, refusal, log, arrays,
            memories⟩ := hnext
          refine ⟨isError, ⟨site, n⟩ :: prior, refused, later, ?_, ?_, refusal, ?_,
            arrays, memories⟩
          · rw [events, List.cons_append]
          · intro event member
            rcases List.mem_cons.mp member with same | rest
            · rw [same]
              exact allocated
            · exact priorOK event rest
          · rw [log]
            simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]

private def covEnabledEvents (input : CacheFlagOptions.Input) : List AllocationEvent :=
  [⟨.coverageArgument, (lit "--code-coverage=").length + (covScopeBytes input).length⟩,
   ⟨.modeArgument, (lit "--code-coverage-mode=").length + (covModeBytes input).length⟩,
   ⟨.vectorMemory, 2⟩, ⟨.vectorHeader, 0⟩]

private theorem covRequiredEnabled (input : CacheFlagOptions.Input)
    (enabled : input.flags.coverage.val ≠ 0) :
    RequiredAllocations input =
      (match input.flags.coverage_path with
      | none => []
      | some path => [⟨.scope, path.length + 1⟩]) ++ covEnabledEvents input := by
  have hm : (lit "--code-coverage-mode=").length + (covModeBytes input).length =
      if input.flags.coverage.val = 2 then 26 else 24 := by
    simpa only [covSecondBytes, List.length_append] using covSecondLength input
  simp only [RequiredAllocations, enabled, if_false, covEnabledEvents,
    covCoveragePrefixLength, covScopeLength, hm]

set_option maxRecDepth 4096 in
private theorem covTailAllocation (allocation : Allocation) (input : CacheFlagOptions.Input)
    (cat : AllocationSite → Bytes → Bytes → M Bytes)
    (catSpec : ∀ (site : AllocationSite) (left right : Bytes),
      0 < left.length + right.length → left.length + right.length + 2 < 2 ^ 63 →
      ∀ state : State, cat site left right state =
        match allocation site (left.length + right.length) with
        | .outOfMemory => .error (.string .outOfMemory)
            { state with allocations := state.allocations ++ [⟨site, left.length + right.length⟩] }
        | .allocated => .ok (left ++ right)
            { state with allocations := state.allocations ++ [⟨site, left.length + right.length⟩] })
    (scope : Bytes) (hscope : scope = covScopeBytes input) (state : State) :
    covAllocationOutcome allocation state (covEnabledEvents input) 2
      ((cat .coverageArgument (lit "--code-coverage=") scope >>= fun first =>
        cat .modeArgument (lit "--code-coverage-mode=") (covModeBytes input) >>= fun second =>
          vectorLiteral allocation [first, second]) state) := by
  subst scope
  have scopeSmall := covScopeFits input
  have modeSmall := covModeFits input
  have first := catSpec .coverageArgument (lit "--code-coverage=") (covScopeBytes input)
    (by rw [covCoveragePrefixLength]; omega) (by rw [covCoveragePrefixLength]; omega)
  have second := catSpec .modeArgument (lit "--code-coverage-mode=") (covModeBytes input)
    (by rw [covModePrefixLength]; omega)
    (by rw [covModePrefixLength]; rcases modeSmall with h | h <;> omega)
  unfold covEnabledEvents
  apply covCatThenAllocation allocation .coverageArgument _ _ _ first (by decide)
  intro middle
  apply covCatThenAllocation allocation .modeArgument _ _ _ second (by decide)
  intro final
  rw [covLiteralTwo]
  apply covLiteralAllocation

set_option maxRecDepth 4096 in
private theorem covEnabledAllocation (allocation : Allocation) (input : CacheFlagOptions.Input)
    (cat : AllocationSite → Bytes → Bytes → M Bytes)
    (spec : ∀ (site : AllocationSite) (left right : Bytes),
      0 < left.length + right.length → left.length + right.length + 2 < 2 ^ 63 →
      ∀ state : State, cat site left right state =
        match allocation site (left.length + right.length) with
        | .outOfMemory => .error (.string .outOfMemory)
            { state with allocations := state.allocations ++ [⟨site, left.length + right.length⟩] }
        | .allocated => .ok (left ++ right)
            { state with allocations := state.allocations ++ [⟨site, left.length + right.length⟩] })
    (before : State) :
    covAllocationOutcome allocation before
      ((match input.flags.coverage_path with
        | none => []
        | some path => [⟨AllocationSite.scope, path.length + 1⟩]) ++ covEnabledEvents input) 2
      (covEnabledAction allocation cat input.flags.coverage_path (covModeBytes input) before) := by
    unfold covEnabledAction
    cases hp : input.flags.coverage_path with
    | none =>
        exact covTailAllocation allocation input cat spec (lit "user")
          (by simp only [covScopeBytes, hp]) before
    | some path =>
        have pathSmall := input.pathSmall path hp
        have scopeSpec : ∀ state : State, cat .scope (lit "@") path state =
            match allocation .scope (path.length + 1) with
            | .outOfMemory => .error (.string .outOfMemory)
                { state with allocations := state.allocations ++ [⟨.scope, path.length + 1⟩] }
            | .allocated => .ok (lit "@" ++ path)
                { state with allocations := state.allocations ++ [⟨.scope, path.length + 1⟩] } := by
          intro state
          rw [spec .scope (lit "@") path (by rw [covAtLength]; omega)
            (by rw [covAtLength]; omega) state, covAtLength, Nat.add_comm 1 path.length]
        exact covCatThenAllocation allocation .scope (path.length + 1) (lit "@" ++ path) _
          scopeSpec (by decide) (covEnabledEvents input) 2
          (fun scope =>
            cat .coverageArgument (lit "--code-coverage=") scope >>= fun first =>
              cat .modeArgument (lit "--code-coverage-mode=") (covModeBytes input) >>= fun second =>
                vectorLiteral allocation [first, second])
          (fun state => covTailAllocation allocation input cat spec (lit "@" ++ path)
            (by simp only [covScopeBytes, hp]) state) before

private theorem covCoverageAllocation (allocation : Allocation)
    (initial : AllocationSite → Nat → Byte) (input : CacheFlagOptions.Input)
    (before : State) :
    covAllocationOutcome allocation before (RequiredAllocations input)
      (if input.flags.coverage.val = 0 then 1 else 2)
      (coverageCacheOptions allocation initial input before) := by
  by_cases enabled : input.flags.coverage.val = 0
  · exact covDisabledAllocations allocation initial input enabled before
  · rw [if_neg enabled, covRequiredEnabled input enabled, covEnabledRun allocation initial input enabled]
    exact covEnabledAllocation allocation input _ (covConcatMExact allocation initial) before

end JuliaLean.Proofs.base.loading.Models1Group9.CoverageOptions

namespace JuliaLean.Proofs.base.loading.Models1Group9.CoverageOptions
open JuliaLean
open JuliaLean.base.loading
open JuliaLean.base.loading.Models1Group9
open JuliaLean.base.loading.Models1Group9.CoverageOptions
open JuliaLean.base.pointer (Byte)
open JuliaLean.Reasonable

theorem SeparateResultIdentities_proven : SeparateResultIdentities := by
  intro firstAllocation secondAllocation firstInitial secondInitial firstInput secondInput before
  have one := covCoverageCommand firstAllocation firstInitial firstInput before
  cases firstRun : coverageCacheOptions firstAllocation firstInitial firstInput before with
  | error error middle => trivial
  | ok first middle =>
    dsimp only
    rw [firstRun] at one
    have two := covCoverageCommand secondAllocation secondInitial secondInput middle
    cases secondRun : coverageCacheOptions secondAllocation secondInitial secondInput middle with
    | error error after => trivial
    | ok second after =>
      rw [secondRun] at two
      rcases one with ⟨firstHandle, growth, _, valid, _, _, _⟩
      rcases two with ⟨secondHandle, _, _, _, arrays, memories, _⟩
      have firstIndex : first < middle.vectors.arrays.length := by omega
      refine ⟨by omega, ?_⟩
      unfold JuliaLean.base.array.MutableMemory.validVector at valid
      unfold JuliaLean.base.array.MutableMemory.contents
      rw [arrays first firstIndex]
      cases header : middle.vectors.arrays[first]? with
      | none => rfl
      | some a =>
        rw [header] at valid
        dsimp only at valid ⊢
        cases cells : middle.vectors.memories[a.reference.1]? with
        | none => rw [cells] at valid; exact False.elim valid
        | some slots =>
          have memIndex := (List.getElem?_eq_some_iff.mp cells).choose
          rw [memories a.reference.1 memIndex, cells]

theorem FreshCommandVector_proven : FreshCommandVector := by
  intro allocation initial input before
  exact covCoverageCommand allocation initial input before

theorem AllocationOrderAndErrors_proven : AllocationOrderAndErrors := by
  intro allocation initial input before
  exact covCoverageAllocation allocation initial input before

theorem SeparateResultIdentitiesReasonable_proven : SeparateResultIdentitiesReasonable :=
  SeparateResultIdentitiesReasonable_weaken SeparateResultIdentities_proven

theorem FreshCommandVectorReasonable_proven : FreshCommandVectorReasonable :=
  FreshCommandVectorReasonable_weaken FreshCommandVector_proven

theorem AllocationOrderAndErrorsReasonable_proven : AllocationOrderAndErrorsReasonable :=
  AllocationOrderAndErrorsReasonable_weaken AllocationOrderAndErrors_proven

end JuliaLean.Proofs.base.loading.Models1Group9.CoverageOptions
