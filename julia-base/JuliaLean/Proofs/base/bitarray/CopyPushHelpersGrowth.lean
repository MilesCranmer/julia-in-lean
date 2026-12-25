import JuliaLean.Proofs.base.bitarray.CopyPushHelpers

namespace JuliaLean.Proofs.base.bitarray.CopyPushHelpers

open JuliaLean JuliaLean.base.array JuliaLean.base.bitarray JuliaLean.base.int
open JuliaLean.base.bitarray.Models1Group15
open JuliaLean.Proofs.base.array JuliaLean.Derived.Topic9.Group5
open JuliaLean.Proofs.base.bitarray.Models1Group15

set_option maxRecDepth 4096

private abbrev Heap := MutableMemory U64

private def Stays {α : Type} (P : Heap → Prop) (action : BitMutationM α) : Prop :=
  ∀ s, P s → P (action.run s).2

private theorem staysBind {P : Heap → Prop} {α β : Type} {a : BitMutationM α}
    {f : α → BitMutationM β} (first : Stays P a) (next : ∀ x, Stays P (f x)) :
    Stays P (a >>= f) := by
  intro s hs
  have h := first s hs
  rw [rc_run_bind]
  cases hr : a.run s with
  | mk e t =>
    rw [hr] at h
    cases e with
    | error _ => exact h
    | ok x => exact next x t h

private theorem staysLoop {P : Heap → Prop} {α β : Type} (is : List α) (init : β)
    (f : α → β → BitMutationM (ForInStep β)) (step : ∀ x b, Stays P (f x b)) :
    Stays P (forIn is init f) := by
  induction is generalizing init with
  | nil => exact fun _ h => h
  | cons i rest ih =>
    rw [List.forIn_cons]
    apply staysBind (step i init)
    intro tag
    cases tag with
    | done value => exact fun _ h => h
    | yield value => exact ih value

private def Writes (m : Nat) (s t : Heap) : Prop :=
  FixedHeapShape s t ∧ ∀ j, j ≠ m → t.memories[j]? = s.memories[j]?

private theorem writesSet (s : Heap) (m j : Nat) (slots : List (Option U64)) (word : Option U64)
    (hm : s.memories[m]? = some slots) :
    Writes m s { s with memories := s.memories.set m (slots.set j word) } :=
  ⟨sp_memory_update_shape s m j slots word hm, fun _ h => List.getElem?_set_ne (Ne.symm h)⟩

private theorem writesAction (m : Nat) {α : Type} {a : BitMutationM α}
    (h : ∀ s, Writes m s (a.run s).2) (before : Heap) : Stays (Writes m before) a := by
  intro s hs
  have hw := h s
  exact ⟨bh_shape_trans hs.1 hw.1, fun j hj => (hw.2 j hj).trans (hs.2 j hj)⟩

private theorem memoryReadStays (P : Heap → Prop) (m : Nat) : Stays P (memoryRead m) := by
  intro s hs
  simp only [memoryRead, rc_run_bind, rc_run_get]
  split <;> exact hs

private theorem memoryWriteFrame (m : Nat) (i : I64) (word : Option U64) (s : Heap) :
    Writes m s ((memoryWrite m i word).run s).2 := by
  have same : Writes m s s := ⟨(sp_frame_refl s 0).1, fun _ _ => rfl⟩
  cases hm : s.memories[m]? with
  | none =>
    simp only [memoryWrite, memoryRead, rc_run_bind, rc_run_get, hm, rc_run_throw]
    exact same
  | some slots =>
    by_cases fits : 1 ≤ i.val ∧ i.val ≤ (slots.length : Int)
    · rw [memoryWrite_run s m slots hm i fits word]
      exact writesSet s m _ slots word hm
    · simp only [memoryWrite, rc_run_bind, memoryRead_run s m slots hm, fits,
        decide_false, Bool.not_false, ite_true, rc_run_throw]
      exact same

private theorem moveFrame (m source : Nat) (d p n : I64) (s : Heap) :
    Writes m s ((memoryMove m d source p n).run s).2 := by
  have preserve : Stays (Writes m s) (memoryMove m d source p n) := by
    unfold memoryMove
    refine staysBind (memoryReadStays (Writes m s) source) ?_
    intro src
    refine staysBind (memoryReadStays (Writes m s) m) ?_
    intro dst
    split
    · exact fun _ h => h
    · apply staysBind
      · apply staysLoop
        rintro ⟨word, i⟩ _
        exact staysBind (writesAction m (memoryWriteFrame m _ word) s) (fun _ _ h => h)
      · exact fun _ _ h => h
  exact preserve s ⟨(sp_frame_refl s 0).1, fun _ _ => rfl⟩

private theorem unsetFrame (m : Nat) (i : I64) (s : Heap) :
    Writes m s ((mutableMemoryUnset uint64Layout m i).run s).2 := by
  have preserve : Stays (Writes m s) (mutableMemoryUnset uint64Layout m i) := by
    unfold mutableMemoryUnset
    refine staysBind (memoryReadStays (Writes m s) m) ?_
    intro slots
    split
    · refine staysBind (P := Writes m s) (first := fun _ h => h) ?_
      intro word
      exact writesAction m (memoryWriteFrame m _ _) s
    · exact fun _ h => h
  exact preserve s ⟨(sp_frame_refl s 0).1, fun _ _ => rfl⟩

private theorem chunkWriteFrame (s : Heap) (a : Nat) (head : MutableVector)
    (ha : s.arrays[a]? = some head) (word : U64) (i : I64) :
    Writes head.reference.1 s ((mutableSet a word i).run s).2 := by
  refine ⟨(sp_mutableSet_frame s a word i).1, ?_⟩
  intro m hm
  rw [sp_mutableSet_run]
  simp only [ha]
  split
  · split
    · rfl
    · split
      · exact List.getElem?_set_ne (Ne.symm hm)
      · rfl
  · rfl

private structure GrowthFrame (s t : Heap) (a : Nat) : Prop where
  arrayCount : t.arrays.length = s.arrays.length
  otherArrays : ∀ j, j ≠ a → t.arrays[j]? = s.arrays[j]?
  memoryCount : s.memories.length ≤ t.memories.length ∧ t.memories.length ≤ s.memories.length + 1
  sizes : ∀ j, j < s.memories.length → (t.memories[j]?).map List.length = (s.memories[j]?).map List.length
  otherMemories : ∀ header, s.arrays[a]? = some header →
    ∀ j, j < s.memories.length → j ≠ header.reference.1 → t.memories[j]? = s.memories[j]?
  backing : ∀ old current, s.arrays[a]? = some old → t.arrays[a]? = some current →
    current.reference.1 = old.reference.1 ∨ s.memories.length ≤ current.reference.1

private theorem GrowthFrame.refl (s : Heap) (a : Nat) : GrowthFrame s s a :=
  ⟨rfl, fun _ _ => rfl, ⟨Nat.le_refl _, Nat.le_succ _⟩, fun _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ h k => Or.inl
      (congrArg (fun v : MutableVector => v.reference.1) (Option.some.inj (k.symm.trans h)))⟩

private theorem GrowthFrame.writeAt {s t u : Heap} {a m : Nat} (frame : GrowthFrame s t a)
    (write : Writes m t u) (allowed : ∀ old, s.arrays[a]? = some old →
      m = old.reference.1 ∨ s.memories.length ≤ m) : GrowthFrame s u a := by
  have h := write.1
  refine ⟨(congrArg List.length h.1).trans frame.arrayCount, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [h.1]
    exact frame.otherArrays j hj
  · rw [h.2.1]
    exact frame.memoryCount
  · intro j hj
    exact (h.2.2 j).trans (frame.sizes j hj)
  · intro old ho j hj apart
    have hm : j ≠ m := by
      rcases allowed old ho with eq | fresh
      · rwa [eq]
      · omega
    exact (write.2 j hm).trans (frame.otherMemories old ho j hj apart)
  · intro old current ho hc
    rw [h.1] at hc
    exact frame.backing old current ho hc

private theorem GrowthFrame.setHeader {s t : Heap} {a : Nat} (frame : GrowthFrame s t a)
    (v : MutableVector) (allowed : ∀ old, s.arrays[a]? = some old →
      v.reference.1 = old.reference.1 ∨ s.memories.length ≤ v.reference.1) :
    GrowthFrame s {t with arrays := t.arrays.set a v} a := by
  refine ⟨List.length_set.trans frame.arrayCount, ?_, frame.memoryCount,
    frame.sizes, frame.otherMemories, ?_⟩
  · intro j hj
    exact (List.getElem?_set_ne (Ne.symm hj)).trans (frame.otherArrays j hj)
  · intro old current ho hc
    have ha : a < t.arrays.length := by
      rw [frame.arrayCount]
      exact (List.getElem?_eq_some_iff.mp ho).choose
    change (t.arrays.set a v)[a]? = some current at hc
    rw [List.getElem?_set_self ha] at hc
    cases hc
    exact allowed old ho

private theorem GrowthFrame.fresh (s : Heap) (a : Nat) (slots : List (Option U64)) :
    GrowthFrame s {s with memories := s.memories ++ [slots]} a := by
  refine ⟨rfl, fun _ _ => rfl, by simp, ?_, ?_, (GrowthFrame.refl s a).backing⟩
  · intro j hj
    rw [show ({s with memories := s.memories ++ [slots]} : Heap).memories =
      s.memories ++ [slots] from rfl, List.getElem?_append_left hj]
  · intro _ _ j hj _
    exact List.getElem?_append_left hj

private abbrev chunkLayout := MemoryLayoutMetadata.ofRuntime uint64Layout

private theorem growSetRef (runtime : AllocationData) (s t : Heap) (a : Nat) (ref : Nat × I64)
    (h : GrowthFrame s t a) (allowed : ∀ old, s.arrays[a]? = some old →
      ref.1 = old.reference.1 ∨ s.memories.length ≤ ref.1) :
    GrowthFrame s (((rawChunkStorage runtime).setRef a ref).run t).2 a := by
  change GrowthFrame s (((mutableStorage chunkLayout).setRef a ref).run t).2 a
  cases ha : t.arrays[a]? with
  | none =>
    simp only [mutableStorage, rc_run_bind, mutableVector_run, ha]
    exact h
  | some v =>
    rw [ms_setRef_run t a v ha ref]
    exact h.setHeader _ allowed

private theorem growSetSize (runtime : AllocationData) (s t : Heap) (a : Nat) (size : I64)
    (h : GrowthFrame s t a) : GrowthFrame s (((rawChunkStorage runtime).setSize a size).run t).2 a := by
  change GrowthFrame s (((mutableStorage chunkLayout).setSize a size).run t).2 a
  cases ha : t.arrays[a]? with
  | none =>
    simp only [mutableStorage, rc_run_bind, mutableVector_run, ha]
    exact h
  | some v =>
    rw [ms_setSize_run t a v ha size]
    exact h.setHeader _ (fun _ ho => h.backing _ v ho ha)

private def growCopy (old next : Nat × I64) (size : I64) : BitMutationM Unit := do
  memoryMove next.1 next.2 old.1 old.2 size
  if next.1 == old.1 then
    for j in intRange (max old.2 (next.2 + size)) (old.2 + size - one) do
      mutableMemoryUnset uint64Layout old.1 j

private theorem growCopyFrame (old next : Nat × I64) (size : I64) (s : Heap) :
    Writes next.1 s ((growCopy old next size).run s).2 := by
  have post : Stays (Writes next.1 s) (growCopy old next size) := by
    unfold growCopy
    apply staysBind (writesAction _ (moveFrame _ _ _ _ _) s)
    intro _
    by_cases eq : next.1 = old.1
    · rw [if_pos (beq_iff_eq.mpr eq)]
      apply staysBind
      · apply staysLoop
        intro i _
        apply staysBind
        · rw [eq]
          exact writesAction _ (unsetFrame _ i) s
        · exact fun _ _ h => h
      · exact fun _ _ h => h
    · rw [if_neg (fun h => eq (beq_iff_eq.mp h))]
      exact fun _ h => h
  exact post s ⟨(sp_frame_refl s 0).1, fun _ _ => rfl⟩

private def growFinish (runtime : AllocationData) (a : Nat) (old next : Nat × I64)
    (size : I64) : BitMutationM Unit := do
  growCopy old next size
  if !(old == (← mutableRef a)) then
    throw (.concurrency "Vector can not be resized concurrently")
  else
    (rawChunkStorage runtime).setRef a next

private theorem growFinishFrame (runtime : AllocationData) (a : Nat) (old next : Nat × I64)
    (size : I64) (s t : Heap) (frame : GrowthFrame s t a)
    (allowed : ∀ h, s.arrays[a]? = some h →
      next.1 = h.reference.1 ∨ s.memories.length ≤ next.1) :
    GrowthFrame s ((growFinish runtime a old next size).run t).2 a := by
  have h := frame.writeAt (growCopyFrame old next size t) allowed
  simp only [growFinish, rc_run_bind]
  cases hr : (growCopy old next size).run t with
  | mk result after =>
    rw [hr] at h
    cases result with
    | error _ => exact h
    | ok _ =>
      cases ha : after.arrays[a]? with
      | none =>
        simp only [mutableRef, rc_run_bind, mutableVector_run, ha]
        exact h
      | some v =>
        simp only [mutableRef_run after a v ha]
        split
        · exact h
        · exact growSetRef runtime s after a next h allowed

theorem rawAllocationTooLarge (runtime : AllocationData) (s : Heap) (mem : Nat) (size : I64)
    (limit : 2 ^ 63 - 2 ≤ 8 * size.val.toNat) (positive : 0 < size.val) :
    ((rawChunkStorage runtime).allocate mem size).run s =
      (.error (.argument genericMemorySizeMessage), s) := by
  have bounds := ival_bounds size
  have modulo : size.val % (2 : Int) ^ 64 = size.val := Int.emod_eq_of_lt (by omega) (by omega)
  have nonzero : size.val.toNat ≠ 0 := by omega
  have tooLarge : maxIntVal - 1 ≤ size.val.toNat * 8 % 2 ^ 64 ∨
      2 ^ 64 ≤ size.val.toNat * 8 := by
    by_cases fits : size.val.toNat * 8 < 2 ^ 64
    · left
      rw [Nat.mod_eq_of_lt fits]
      unfold maxIntVal
      omega
    · exact Or.inr (Nat.le_of_not_gt fits)
  change (memoryUndef (some ⟨8, false, false⟩) (pure runtime.emptyMemory)
    (allocateRawWords runtime) size).run s = _
  rcases tooLarge with h | h <;>
    simp only [memoryUndef, memorynew, modulo, allocGenericMemory, nonzero, ite_false,
      newGenericMemory, Bool.false_eq_true, sizeMulOverflow, h, decide_true, Bool.or_true,
      Bool.true_or, ite_true, stateExcept_bind, stateExcept_throw]

private theorem rawAllocationFits (runtime : AllocationData) (s : Heap) (mem : Nat) (size : I64)
    (positive : 0 < size.val) (fits : 8 * size.val.toNat < 2 ^ 63 - 2) :
    ((rawChunkStorage runtime).allocate mem size).run s =
      (.ok s.memories.length, {s with memories := s.memories ++
        [(List.range size.val.toNat).map fun j => some (runtime.rawWord s.memories.length j)]}) := by
  have bound := ival_bounds size
  have modulo : size.val % (2 : Int) ^ 64 = size.val := Int.emod_eq_of_lt (by omega) (by omega)
  have nonzero : size.val.toNat ≠ 0 := by omega
  have slots : ¬ size.val.toNat ≥ maxIntVal - 1 := by unfold maxIntVal; omega
  have bytes : ¬ size.val.toNat * 8 ≥ maxIntVal - 1 := by unfold maxIntVal; omega
  have mul : size.val.toNat * 8 < 2 ^ 64 := by omega
  change (memoryUndef (some ⟨8, false, false⟩) (pure runtime.emptyMemory)
    (allocateRawWords runtime) size).run s = _
  simp only [memoryUndef, memorynew, modulo, allocGenericMemory, nonzero, ite_false, newGenericMemory,
    Bool.false_eq_true, sizeMulOverflow, Nat.mod_eq_of_lt mul, Nat.not_le_of_gt mul, slots, bytes,
    decide_false, Bool.false_or, allocateRawWords, stateExcept_bind, rc_run_get, rc_run_set, stateExcept_pure]

private theorem growAllocatedFrame (runtime : AllocationData) (s : Heap) (a : Nat)
    (old : Nat × I64) (size wanted : I64) (positive : 0 < wanted.val) :
    GrowthFrame s (((rawChunkStorage runtime).allocate old.1 wanted >>= fun fresh =>
      growFinish runtime a old (fresh, old.2) size).run s).2 a := by
  have hb := ival_bounds wanted
  have hm : wanted.val % (2 : Int)^64 = wanted.val := Int.emod_eq_of_lt (by omega) (by omega)
  have hz : wanted.val.toNat ≠ 0 := by omega
  change GrowthFrame s ((memoryUndef (some ⟨8, false, false⟩) (pure runtime.emptyMemory)
    (allocateRawWords runtime) wanted >>= fun fresh => growFinish runtime a old (fresh, old.2) size).run s).2 a
  simp only [memoryUndef, memorynew, hm, allocGenericMemory, hz, ite_false, newGenericMemory,
    Bool.false_eq_true, pure_bind]
  split
  · exact GrowthFrame.refl s a
  · simp only [allocateRawWords, rc_run_bind, rc_run_get, rc_run_set, rc_run_pure]
    exact growFinishFrame runtime a old (s.memories.length, old.2) size s _
      (GrowthFrame.fresh s a _) (fun _ _ => Or.inr (Nat.le_refl _))

private theorem allocationPositive (capacity : Nat) : 0 < overallocationNat capacity := by
  let p := 2 ^ (((if capacity = 0 then 0 else capacity.log2 + 1) * 7) / 8)
  change 0 < if typemaxNat - (p * 3 + capacity / 8) < capacity then typemaxNat
    else capacity + (p * 3 + capacity / 8)
  split
  · decide
  · have hp : 0 < p := Nat.pow_pos (by decide)
    omega

theorem overallocationNat_eq_nativeCapacity (capacity : Nat) :
    overallocationNat capacity = NativeGrowthCapacity capacity := by
  by_cases empty : capacity = 0
  · subst capacity
    decide
  · unfold overallocationNat NativeGrowthCapacity typemaxNat
    simp only [empty, ite_false]
    rw [Nat.mul_comm 3, Nat.add_assoc, Nat.min_def]
    split <;> split <;> omega

theorem rawGrowthPlan_sizeError (capacity offset current desired : Nat)
    (valid : offset - 1 + current ≤ capacity) (growth : current ≤ desired)
    (fit : offset - 1 + desired ≤ typemaxNat) :
    growendPlan ⟨8, false, false⟩ ⟨capacity, offset, current⟩ (desired - current) =
      .error (.argument genericMemorySizeMessage) ↔
    capacity - (offset - 1) < desired ∧
      ¬ (desired < offset - 1 ∧ desired / 4 < offset - 1 - desired) ∧
      2 ^ 63 - 2 ≤ 8 * max (NativeGrowthCapacity capacity) (offset - 1 + desired) := by
  have size : current + (desired - current) = desired := Nat.add_sub_of_le growth
  have room : desired - current ≤ capacity - (offset - 1) - current ↔
      desired ≤ capacity - (offset - 1) := by omega
  have fits (k : Nat) : memoryFits ⟨8, false, false⟩ k ↔ 8 * k < 2 ^ 63 - 2 := by
    change (k < 9223372036854775806 ∧ k * 8 + 0 < 9223372036854775806) ↔
      8 * k < 9223372036854775806
    omega
  unfold growendPlan
  dsimp only
  by_cases spare : desired ≤ capacity - (offset - 1)
  · rw [if_pos (room.mpr spare)]
    simp [Nat.not_lt.mpr spare]
  · have noSpare := Nat.lt_of_not_ge spare
    rw [if_neg (fun h => spare (room.mp h))]
    unfold growendInternalPlan
    dsimp only
    simp only [size, if_neg (Nat.not_lt.mpr fit)]
    by_cases slide : desired < offset - 1 ∧ desired / 4 < offset - 1 - desired
    · simp [slide, Except.map]
    · simp only [slide, ite_false, allocationPlan, overallocationNat_eq_nativeCapacity, fits,
        noSpare, true_and, not_false_eq_true]
      split <;> simp_all [Except.map] <;> omega

theorem growthExceedsNativeByteLimit_of_geometry (s : Heap) (chunks desired : Nat)
    (header : MutableVector) (slots : List (Option U64))
    (ha : s.arrays[chunks]? = some header) (hm : s.memories[header.reference.1]? = some slots)
    (nonnegative : 1 ≤ header.reference.2.val)
    (valid : header.reference.2.val.toNat - 1 + header.size.val.toNat ≤ slots.length)
    (growth : header.size.val.toNat ≤ desired)
    (fit : header.reference.2.val.toNat - 1 + desired ≤ typemaxNat) :
    GrowthExceedsNativeByteLimit s chunks desired = true ↔
      growendPlan ⟨8, false, false⟩ ⟨slots.length, header.reference.2.val.toNat, header.size.val.toNat⟩
        (desired - header.size.val.toNat) = .error (.argument genericMemorySizeMessage) := by
  rw [rawGrowthPlan_sizeError _ _ _ _ valid growth fit]
  have offset : (header.reference.2.val - 1).toNat = header.reference.2.val.toNat - 1 := by omega
  unfold GrowthExceedsNativeByteLimit
  simp only [ha, hm, offset, gt_iff_lt]
  by_cases current : desired ≤ header.size.val.toNat
  · have spare : ¬ slots.length - (header.reference.2.val.toNat - 1) < desired := by omega
    simp only [current, if_pos, Bool.false_eq_true, spare, false_and]
  · rw [if_neg current]
    by_cases spare : desired ≤ slots.length - (header.reference.2.val.toNat - 1)
    · simp [spare, Nat.not_lt.mpr spare]
    · have noSpare := Nat.lt_of_not_ge spare
      rw [if_neg spare]
      split <;> simp_all

open JuliaLean.Proofs.base.array.opusGrowth in
set_option backward.isDefEq.respectTransparency false in
private theorem growInternalFrame (runtime : AllocationData) (s : Heap) (a : Nat)
    (delta : I64) (header : MutableVector) (slots : List (Option U64))
    (ha : s.arrays[a]? = some header) (hm : s.memories[header.reference.1]? = some slots) :
    GrowthFrame s ((growendInternal (rawChunkStorage runtime) a delta header.size).run s).2 a := by
  let old := header.reference
  let off := old.2
  let size := header.size
  let cap : I64 := JInt.wrap .i64 slots.length
  let newSize := size + delta
  let used := off - one + newSize
  have hread := mutableRef_run s a header ha
  have hcap : ((rawChunkStorage runtime).memLength old.1).run s = (.ok cap, s) :=
    mutableMemLength_run (layout := chunkLayout) s old.1 slots hm
  have same := GrowthFrame.refl s a
  unfold growendInternal
  simp only [rawChunkStorage, ms_ref, ms_memory, ms_offset, hread, stateExcept_bind, gt_iff_lt]
  change ((mutableStorage chunkLayout).memLength old.1).run s = (.ok cap, s) at hcap
  rw [hcap]
  dsimp only
  by_cases fit : -9223372036854775808 ≤ size.val + delta.val ∧
      size.val + delta.val ≤ 9223372036854775807
  · have add := ms_checkedAdd_run (layout := chunkLayout) s size delta fit
    dsimp only [size] at add
    rw [add]
    dsimp only
    by_cases bad : off < one ∨ cap < off - one ∨ cap - (off - one) < size
    · have test : (decide (off < one) || decide (cap < off - one) ||
          decide (cap - (off - one) < size)) = true := by
        simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using bad
      dsimp only [off, old, size] at test
      simp only [test, ite_true, stateExcept_throw]
      exact same
    · have test : (decide (off < one) || decide (cap < off - one) ||
          decide (cap - (off - one) < size)) = false := by
        have ha : ¬ off < one := fun h => bad (.inl h)
        have hb : ¬ cap < off - one := fun h => bad (.inr (.inl h))
        have hc : ¬ cap - (off - one) < size := fun h => bad (.inr (.inr h))
        simp only [ha, hb, hc, decide_false, Bool.false_or]
      dsimp only [off, old, size] at test
      simp only [test, Bool.false_eq_true, ite_false]
      by_cases checked : -9223372036854775808 ≤ (off - one).val + newSize.val ∧
          (off - one).val + newSize.val ≤ 9223372036854775807
      · have add' := ms_checkedAdd_run (layout := chunkLayout) s (off - one) newSize checked
        have quarter := ms_divide_run (layout := chunkLayout) s newSize (JInt.wrap .i64 4) (by decide)
        have eighth := ms_divide_run (layout := chunkLayout) s newSize (JInt.wrap .i64 8) (by decide)
        dsimp only [off, old, newSize, size] at add' quarter eighth
        simp only [stateExcept_bind, add', quarter]
        split
        · simp only [eighth, stateExcept_pure, ms_memoryref, stateExcept_bind]
          have frame := growFinishFrame runtime a old
            (old.1, JInt.wrap .i64 (newSize.val.tdiv (JInt.wrap .i64 8).val) + one) size s s same
            (fun v hv => Or.inl (congrArg (fun v : MutableVector => v.reference.1)
              (Option.some.inj (ha.symm.trans hv))))
          simpa only [old, newSize, size, growFinish, growCopy, rawChunkStorage,
            bind_assoc, bind_pure, stateExcept_bind, stateExcept_pure, ms_copyRef, ms_unsetMemory,
            ms_sameRef, ms_sameMem, MemoryLayoutMetadata.ofRuntime, beq_self_eq_true, ite_true] using frame
        · have hoff : 1 ≤ off.val := by
            have hn : ¬ off < one := fun h => bad (.inl h)
            rw [jlt_iff, ival_one] at hn
            omega
          have nonneg : 0 ≤ cap.val := by
            have hn : ¬ cap < off - one := fun h => bad (.inr (.inl h))
            rw [jlt_iff, ival_sub_one off (by omega)] at hn
            omega
          obtain ⟨wanted, hw, val⟩ := ms_overallocation_val (layout := chunkLayout) s cap nonneg
          have positive : 0 < (max wanted used).val := by
            rw [imax_val, val]
            exact Int.lt_of_lt_of_le (Int.ofNat_lt.mpr (allocationPositive _)) (Int.le_max_left _ _)
          simp only [hw, stateExcept_bind, stateExcept_pure, ms_memoryref]
          have frame := growAllocatedFrame runtime s a old size (max wanted used) positive
          simpa only [used, off, old, newSize, size, growFinish, growCopy, rawChunkStorage,
            _root_.JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group1.frontCopyBindIte,
            bind_assoc, bind_pure, pure_bind, stateExcept_bind, stateExcept_pure,
            ms_copyRef, ms_unsetMemory, ms_sameRef, ms_sameMem, MemoryLayoutMetadata.ofRuntime] using frame
      · have add' := ms_checkedAdd_overflow (layout := chunkLayout) s (off - one) newSize checked
        dsimp only [off, old, newSize, size] at add'
        simp only [stateExcept_bind, add']
        exact same
  · have add := ms_checkedAdd_overflow (layout := chunkLayout) s size delta fit
    dsimp only [size] at add
    rw [add]
    exact same

open JuliaLean.Proofs.base.array.opusGrowth in
set_option backward.isDefEq.respectTransparency false in
private theorem rawGrowthInternal_run (runtime : AllocationData) (s : Heap) (a mem : Nat)
    (off size delta : I64) (slots : List (Option U64))
    (vec : VecAt s a mem off size slots) (growth : 0 < delta.val)
    (fit : off.val - 1 + size.val + delta.val ≤ 9223372036854775807) :
    ∃ request : I64, 0 < request.val ∧
      request.val.toNat = max (NativeGrowthCapacity slots.length)
        (off.val - 1 + size.val + delta.val).toNat ∧
      (growendInternal (rawChunkStorage runtime) a delta size).run s =
        (if size.val + delta.val < off.val - 1 ∧
            (size.val + delta.val) / 4 < off.val - 1 - (size.val + delta.val) then
          (growFinish runtime a (mem, off)
            (mem, JInt.wrap .i64 ((size.val + delta.val) / 8) + one) size).run s
        else
          ((rawChunkStorage runtime).allocate mem request >>= fun fresh =>
            growFinish runtime a (mem, off) (fresh, off) size).run s) := by
  have ho := vec.2.2.1
  have hs := vec.2.2.2.1
  have offBound := ival_bounds off
  have capacityBound := vec.2.2.2.2.2
  let n := size + delta
  let capacity : I64 := JInt.wrap .i64 slots.length
  let used := off - one + n
  have capVal : capacity.val = slots.length := ival_wrap _ (by omega)
  have offVal : (off - one).val = off.val - 1 := ival_sub_one _ (by omega)
  have sumFit : -9223372036854775808 ≤ size.val + delta.val ∧
      size.val + delta.val ≤ 9223372036854775807 := by omega
  have nVal : n.val = size.val + delta.val := ival_add _ _ sumFit
  have usedFit : -9223372036854775808 ≤ (off - one).val + n.val ∧
      (off - one).val + n.val ≤ 9223372036854775807 := by rw [offVal, nVal]; omega
  have usedVal : used.val = off.val - 1 + size.val + delta.val := by
    change (off - one + n).val = _
    rw [ival_add _ _ usedFit, offVal, nVal]
    omega
  have subVal : (off - one - n).val = off.val - 1 - (size.val + delta.val) := by
    rw [ival_sub _ _ (by rw [offVal, nVal]; omega), offVal, nVal]
  have q4 := ms_divide_run (layout := chunkLayout) s n (JInt.wrap .i64 4) (by decide)
  have q8 := ms_divide_run (layout := chunkLayout) s n (JInt.wrap .i64 8) (by decide)
  have quarter : (JInt.wrap .i64 (n.val.tdiv (JInt.wrap .i64 4).val)).val =
      (size.val + delta.val) / 4 := by
    rw [wval4, tdiv_nonneg_val n 4 (by omega) (by decide) (by decide), nVal]
  have eighth : JInt.wrap .i64 (n.val.tdiv (JInt.wrap .i64 8).val) =
      JInt.wrap .i64 ((size.val + delta.val) / 8) := by
    rw [wval8, Int.tdiv_eq_ediv_of_nonneg (by omega), nVal]
  have branch : (decide (n < off - one) &&
      decide (JInt.wrap .i64 (n.val.tdiv (JInt.wrap .i64 4).val) < off - one - n)) = true ↔
      size.val + delta.val < off.val - 1 ∧ (size.val + delta.val) / 4 < off.val - 1 - (size.val + delta.val) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, jlt_iff, offVal, quarter, subVal]
    rw [nVal]
  obtain ⟨cap, capRun, capSize⟩ :=
    ms_overallocation_val (layout := chunkLayout) s capacity (by omega)
  let request := max cap used
  have requestVal : request.val = max (NativeGrowthCapacity slots.length : Int)
      (off.val - 1 + size.val + delta.val) := by
    change (max cap used).val = _
    rw [imax_val, capSize, capVal, Int.toNat_natCast, overallocationNat_eq_nativeCapacity, usedVal]
  have positive : 0 < request.val := by
    rw [requestVal]
    exact Int.lt_of_lt_of_le (by omega) (Int.le_max_right _ _)
  refine ⟨request, positive, ?_, ?_⟩
  · rw [requestVal]
    let k := off.val - 1 + size.val + delta.val
    change (max (NativeGrowthCapacity slots.length : Int) k).toNat =
      max (NativeGrowthCapacity slots.length) k.toNat
    have hk : 0 ≤ k := by dsimp only [k]; omega
    have cast := Int.toNat_of_nonneg hk
    rcases Nat.le_total (NativeGrowthCapacity slots.length) k.toNat with h | h
    · have h' : (NativeGrowthCapacity slots.length : Int) ≤ k := by omega
      rw [Int.max_eq_right h', Nat.max_eq_right h]
    · have h' : k ≤ (NativeGrowthCapacity slots.length : Int) := by omega
      rw [Int.max_eq_left h', Int.toNat_natCast, Nat.max_eq_left h]
  · obtain ⟨checkOff, checkCap, checkLen⟩ := growendInternal_checks vec
    have add := ms_checkedAdd_run (layout := chunkLayout) s size delta sumFit
    have addOff := ms_checkedAdd_run (layout := chunkLayout) s (off - one) n usedFit
    dsimp only [chunkLayout, n, capacity] at addOff q4 q8 capRun branch eighth
    simp only [growendInternal, rawChunkStorage, ms_ref, ms_memory, ms_offset,
      mutableRef_run s a _ vec.1, mutableMemLength_run (layout := chunkLayout) s mem slots vec.2.1,
      stateExcept_bind, stateExcept_pure, gt_iff_lt, add, checkOff, checkCap, checkLen,
      decide_false, Bool.or_false, Bool.false_eq_true, ite_false, addOff, q4, branch]
    by_cases slide : size.val + delta.val < off.val - 1 ∧
        (size.val + delta.val) / 4 < off.val - 1 - (size.val + delta.val)
    all_goals
      have layoutRuntime : (MemoryLayoutMetadata.ofRuntime uint64Layout).runtime = uint64Layout := rfl
    · simp only [if_pos slide, q8, eighth, stateExcept_bind, stateExcept_pure,
        growFinish, growCopy, rawChunkStorage, bind_assoc, pure_bind, ms_memoryref,
        ms_copyRef, ms_sameMem, ms_sameRef, ms_unsetMemory, layoutRuntime, beq_self_eq_true, ite_true]
    · simp only [if_neg slide, capRun, stateExcept_bind, stateExcept_pure,
        request, used, n, growFinish, growCopy, rawChunkStorage,
        _root_.JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group1.frontCopyBindIte,
        bind_assoc, pure_bind, ms_memoryref, ms_copyRef, ms_sameMem, ms_sameRef, ms_unsetMemory, layoutRuntime]

open JuliaLean.Proofs.base.array.opusGrowth in
private theorem rawClearCells (slots : List (Option U64)) (js : List I64) :
    vwClear (unsetRuntime := uint64Layout) slots js = slots := by
  induction js generalizing slots with
  | nil => rfl
  | cons j js ih =>
    let k := (j.val - 1).toNat
    change vwClear (unsetRuntime := uint64Layout)
      (slots.set k (expectedUnset uint64Layout (slots[k]?).join)) js = slots
    rw [ih]
    have keep : unsetClears uint64Layout = false := rfl
    simp only [expectedUnset, keep, Bool.false_eq_true, ite_false]
    by_cases inside : k < slots.length
    · rw [List.getElem?_eq_getElem inside, Option.join_some, List.set_getElem_self inside]
    · exact List.set_eq_of_length_le (Nat.le_of_not_gt inside)

open JuliaLean.Proofs.base.array.opusGrowth in
set_option backward.isDefEq.respectTransparency false in
private theorem rawGrowthFinish_run (runtime : AllocationData) (s : Heap) (a src dst : Nat)
    (old next size : I64) (input output : List (Option U64))
    (vec : VecAt s a src old size input)
    (cells : s.memories[dst]? = some output)
    (positive : 1 ≤ next.val) (endFits : next.val - 1 + size.val ≤ (output.length : Int))
    (native : output.length < 2 ^ 63) :
    let newSlots := output.take (next.val - 1).toNat ++ vwWindow input old size ++
      output.drop (next.val - 1 + size.val).toNat
    (growFinish runtime a (src, old) (dst, next) size).run s =
      (.ok (), { s with
        memories := s.memories.set dst newSlots
        arrays := s.arrays.set a ⟨(dst, next), size⟩ }) := by
  dsimp only
  let update := output.take (next.val - 1).toNat ++ vwWindow input old size ++
    output.drop (next.val - 1 + size.val).toNat
  let moved : Heap := {s with memories := s.memories.set dst update}
  have move : (memoryMove dst next src old size).run s = (.ok (), moved) :=
    vwMemoryMove_run s dst src next old size output input cells vec.2.1
      vec.2.2.2.1 positive endFits vec.2.2.1 vec.2.2.2.2.1 native
  have ref := mutableRef_run moved a _ vec.1
  have set := ms_setRef_run (layout := chunkLayout) moved a ⟨(src, old), size⟩ vec.1 (dst, next)
  change ((do
    growCopy (src, old) (dst, next) size
    if !((src, old) == (← mutableRef a)) then
      throw (Error.concurrency "Vector can not be resized concurrently")
    else (mutableStorage chunkLayout).setRef a (dst, next) : BitMutationM Unit)).run s = _
  have copied : (growCopy (src, old) (dst, next) size).run s = (.ok (), moved) := by
    by_cases same : dst = src
    · subst dst
      let indices := intRange (max old (next + size)) (old + size - one)
      have size0 := vec.2.2.2.1
      have start := vec.2.2.1
      have finish := vec.2.2.2.2.1
      have len : update.length = output.length := by
        simp only [update, List.length_append, List.length_take, vwWindow_length vec,
          List.length_drop]
        omega
      have sameLen : input.length = output.length :=
        congrArg List.length (Option.some.inj (vec.2.1.symm.trans cells))
      have indexBounds (j) (member : j ∈ indices) :
          1 ≤ j.val ∧ j.val ≤ (update.length : Int) := by
        have range := intRange_mem _ _ j member
        rw [imax_val, ival_add_sub_one _ _ (by rw [sameLen] at finish; omega)] at range
        rw [len]
        omega
      have slot := List.getElem?_set_self (List.getElem?_eq_some_iff.mp cells).choose
        (a := update)
      have clear := vwClearLoop_run (unsetRuntime := uint64Layout) src indices moved update slot indexBounds
      simp only [rawClearCells] at clear
      have unchanged : ({moved with memories := moved.memories.set src update} : Heap) = moved := by
        simp only [moved, List.set_set]
      simp only [unchanged, indices] at clear
      simp only [growCopy, stateExcept_bind, stateExcept_pure, Prod.fst, Prod.snd, move,
        beq_self_eq_true, ite_true, clear]
    · simp only [growCopy, stateExcept_bind, Prod.fst, Prod.snd, move,
        beq_eq_false_iff_ne.mpr same, Bool.false_eq_true, ite_false, stateExcept_pure]
  simp only [stateExcept_bind, copied, ref, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ite_false, set, moved, update]

private theorem growRawFrame (runtime : AllocationData) (s : Heap) (a : Nat) (delta : I64) :
    GrowthFrame s ((growRawChunks runtime a delta).run s).2 a := by
  let raw := rawChunkStorage runtime
  have same := GrowthFrame.refl s a
  unfold growRawChunks growend
  simp only [pure_bind]
  by_cases nonneg : delta ≥ (zero : I64)
  · simp only [stateExcept_bind, stateExcept_pure, nonneg, decide_true, Bool.not_true,
      Bool.false_eq_true, ite_false, show raw.ref = mutableRef from rfl]
    cases ha : s.arrays[a]? with
    | none =>
      simp only [show (rawChunkStorage runtime).ref = mutableRef from rfl,
        mutableRef, stateExcept_bind, mutableVector_run, ha]
      exact same
    | some header =>
      have hread := mutableRef_run s a header ha
      have hsize := mutableLength_run s a header ha
      simp only [show (rawChunkStorage runtime).ref = mutableRef from rfl, hread,
        show (rawChunkStorage runtime).length = mutableLength from rfl, hsize,
        show (rawChunkStorage runtime).memory header.reference = header.reference.1 from rfl,
        show (rawChunkStorage runtime).offset header.reference = header.reference.2 from rfl]
      cases hm : s.memories[header.reference.1]? with
      | none =>
        simp only [rawChunkStorage, mutableStorage, memoryRead, rc_run_bind, rc_run_get, hm, rc_run_throw]
        exact same
      | some slots =>
        have hcap : ((rawChunkStorage runtime).memLength header.reference.1).run s =
            (.ok (JInt.wrap .i64 slots.length), s) :=
          mutableMemLength_run (layout := chunkLayout) s header.reference.1 slots hm
        simp only [hcap, stateExcept_bind]
        split
        · rw [stateExcept_bind]
          have frame := growInternalFrame runtime s a delta header slots ha hm
          cases hr : (growendInternal raw a delta header.size).run s with
          | mk result after =>
            change GrowthFrame s ((growendInternal raw a delta header.size).run s).2 a at frame
            rw [hr] at frame
            cases result with
            | error _ => exact frame
            | ok _ => exact growSetSize runtime s after a _ frame
        · exact growSetSize runtime s s a _ same
  · simp only [nonneg, decide_false, Bool.not_false, ite_true, stateExcept_bind, stateExcept_throw]
    exact same

set_option backward.isDefEq.respectTransparency false in
private theorem rawGrowth_run (runtime : AllocationData) (s : Heap) (a mem : Nat)
    (off size delta : I64) (slots : List (Option U64)) (vec : VecAt s a mem off size slots)
    (growth : 0 ≤ delta.val) :
    (growRawChunks runtime a delta).run s =
      let moved := if (slots.length : Int) - (off.val - 1) - size.val < delta.val then
        (growendInternal (rawChunkStorage runtime) a delta size).run s
      else (.ok (), s)
      match moved with
      | (.error e, t) => (.error e, t)
      | (.ok _, t) => ((rawChunkStorage runtime).setSize a (size + delta)).run t := by
  let cap : I64 := JInt.wrap .i64 slots.length
  have capVal : cap.val = (slots.length : Int) := ival_wrap _ (by have := vec.2.2.2.2.2; omega)
  have start := vec.2.2.1
  have size0 := vec.2.2.2.1
  have finish := vec.2.2.2.2.1
  have capBound := vec.2.2.2.2.2
  have oldVal : (off - one).val = off.val - 1 := ival_sub_one _ (by omega)
  have roomVal : (cap - (off - one)).val = (slots.length : Int) - (off.val - 1) := by
    rw [ival_sub _ _ (by rw [capVal, oldVal]; omega), capVal, oldVal]
  have remaining : (cap - (off - one) - size).val =
      (slots.length : Int) - (off.val - 1) - size.val := by
    rw [ival_sub _ _ (by rw [roomVal]; omega), roomVal]
  have nonneg : delta ≥ (zero : I64) := by rw [ge_iff_le, jle_iff, ival_zero]; exact growth
  have read := mutableRef_run s a _ vec.1
  have sizeRun := mutableLength_run s a _ vec.1
  have capRun : ((rawChunkStorage runtime).memLength mem).run s = (.ok cap, s) :=
    mutableMemLength_run (layout := chunkLayout) s mem slots vec.2.1
  unfold growRawChunks growend
  simp only [pure_bind, nonneg, decide_true, Bool.not_true, Bool.false_eq_true, ite_false,
    show (rawChunkStorage runtime).ref = mutableRef from rfl,
    show (rawChunkStorage runtime).length = mutableLength from rfl,
    stateExcept_bind, stateExcept_pure, read, sizeRun,
    show (rawChunkStorage runtime).memory (mem, off) = mem from rfl,
    show (rawChunkStorage runtime).offset (mem, off) = off from rfl,
    MutableVector.size, MutableVector.reference, capRun, jlt_iff, remaining]
  by_cases need : (slots.length : Int) - (off.val - 1) - size.val < delta.val
  · simp only [if_pos need, stateExcept_bind]
    rcases (growendInternal (rawChunkStorage runtime) a delta size).run s with ⟨r, t⟩
    cases r <;> rfl
  · simp only [if_neg need, stateExcept_bind, stateExcept_pure]

open JuliaLean.Proofs.base.array.opusGrowth in
set_option backward.isDefEq.respectTransparency false in
private theorem rawGrowth_resize (runtime : AllocationData) (s : Heap) (a mem : Nat)
    (off size n : I64) (cells : List (Option U64)) (vec : VecAt s a mem off size cells)
    (larger : size.val ≤ n.val) (room : off.val - 1 + n.val ≤ (cells.length : Int)) :
    ∃ t, ((rawChunkStorage runtime).setSize a n).run s = (.ok (), t) ∧
      VecAt t a mem off n cells ∧ (t.contents a).take size.val.toNat = s.contents a := by
  let t : Heap := {s with arrays := s.arrays.set a ⟨(mem, off), n⟩}
  have run : ((rawChunkStorage runtime).setSize a n).run s = (.ok (), t) :=
    ms_setSize_run (layout := chunkLayout) s a ⟨(mem, off), size⟩ vec.1 n
  have header : t.arrays[a]? = some ⟨(mem, off), n⟩ :=
    List.getElem?_set_self (List.getElem?_eq_some_iff.mp vec.1).choose
  have hn := vec.2.2.2.1
  have resized : VecAt t a mem off n cells :=
    ⟨header, vec.2.1, vec.2.2.1, by omega, room, vec.2.2.2.2.2⟩
  refine ⟨t, run, resized, ?_⟩
  rw [resized.contents, vec.contents]
  unfold vwWindow
  rw [List.take_take, Nat.min_eq_left (by omega)]

open JuliaLean.Proofs.base.array.opusGrowth in
set_option backward.isDefEq.respectTransparency false in
private theorem rawGrowth_relocate (runtime : AllocationData) (s : Heap) (a src dst : Nat)
    (old next size n : I64) (input output : List (Option U64))
    (vec : VecAt s a src old size input) (cells : s.memories[dst]? = some output)
    (positive : 1 ≤ next.val) (larger : size.val ≤ n.val)
    (room : next.val - 1 + n.val ≤ (output.length : Int)) (native : output.length < 2 ^ 63)
    (readInput : ∀ cell ∈ input, ∃ word : U64, cell = some word)
    (readOutput : ∀ cell ∈ output, ∃ word : U64, cell = some word) :
    ∃ moved t updated, (growFinish runtime a (src, old) (dst, next) size).run s = (.ok (), moved) ∧
      ((rawChunkStorage runtime).setSize a n).run moved = (.ok (), t) ∧
      VecAt t a dst next n updated ∧
      (∀ cell ∈ updated, ∃ word : U64, cell = some word) ∧
      (t.contents a).take size.val.toNat = s.contents a := by
  let start := (next.val - 1).toNat
  let used := (next.val - 1 + size.val).toNat
  let updated := output.take start ++ vwWindow input old size ++ output.drop used
  let moved : Heap := { s with
    memories := s.memories.set dst updated
    arrays := s.arrays.set a ⟨(dst, next), size⟩ }
  have move : (growFinish runtime a (src, old) (dst, next) size).run s = (.ok (), moved) :=
    rawGrowthFinish_run runtime s a src dst old next size input output vec cells positive (by omega) native
  have hs := vec.2.2.2.1
  have preLen : (output.take start).length = start := List.length_take_of_le (by dsimp [start]; omega)
  have len : updated.length = output.length := by
    simp only [updated, List.length_append, preLen, vwWindow_length vec, List.length_drop]
    dsimp only [start, used]
    omega
  have movedVec : VecAt moved a dst next size updated := by
    refine ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.mp vec.1).choose,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp cells).choose, positive, hs, ?_, ?_⟩
    · rw [len]; omega
    · rwa [len]
  obtain ⟨t, resize, final, snapshot⟩ :=
    rawGrowth_resize runtime moved a dst next size n updated movedVec larger (by rwa [len])
  refine ⟨moved, t, updated, move, resize, final, ?_, ?_⟩
  · intro cell member
    rcases List.mem_append.mp member with left | right
    · rcases List.mem_append.mp left with pre | old
      · exact readOutput cell (List.mem_of_mem_take pre)
      · exact readInput cell (List.mem_of_mem_drop (List.mem_of_mem_take old))
    · exact readOutput cell (List.mem_of_mem_drop right)
  · rw [snapshot, movedVec.contents, vec.contents]
    exact take_three preLen (vwWindow_length vec)

private theorem writeAfterGrowth {s t u : Heap} {a : Nat} (frame : GrowthFrame s t a)
    (shape : FixedHeapShape t u)
    (other : ∀ header, t.arrays[a]? = some header →
      ∀ m, m ≠ header.reference.1 → u.memories[m]? = t.memories[m]?) :
    GrowthFrame s u a := by
  refine ⟨(congrArg List.length shape.1).trans frame.arrayCount,
    fun j h => (congrArg (fun xs : List MutableVector => xs[j]?) shape.1).trans (frame.otherArrays j h),
    by rw [shape.2.1]; exact frame.memoryCount,
    fun j h => (shape.2.2 j).trans (frame.sizes j h), ?_, ?_⟩
  · intro old ho j hj apart
    have ha : a < t.arrays.length := by
      rw [frame.arrayCount]
      exact (List.getElem?_eq_some_iff.mp ho).choose
    let current := t.arrays[a]
    have hc : t.arrays[a]? = some current := List.getElem?_eq_getElem ha
    have hn : j ≠ current.reference.1 := by
      rcases frame.backing old current ho hc with same | fresh
      · rwa [same]
      · omega
    exact (other current hc j hn).trans (frame.otherMemories old ho j hj apart)
  · intro old current ho hc
    rw [shape.1] at hc
    exact frame.backing old current ho hc

private theorem clearLastFrame (s t : Heap) (a : Nat) (frame : GrowthFrame s t a) :
    GrowthFrame s (((do let i ← mutableLength a; mutableSet a (u64 0) i :
      BitMutationM Unit)).run t).2 a := by
  cases ha : t.arrays[a]? with
  | none =>
    simp only [mutableLength, rc_run_bind, mutableVector_run, ha]
    exact frame
  | some v =>
    simp only [rc_run_bind, mutableLength_run t a v ha]
    have step := chunkWriteFrame t a v ha (u64 0) v.size
    exact writeAfterGrowth frame step.1 (fun _ h m apart => by
      cases Option.some.inj (h.symm.trans ha)
      exact step.2 m apart)

private theorem growAndClearFrame (runtime : AllocationData) (s : Heap) (a : Nat) (delta : I64) :
    GrowthFrame s (((do
      growRawChunks runtime a delta
      let i ← mutableLength a
      mutableSet a (u64 0) i : BitMutationM Unit)).run s).2 a := by
  have h := growRawFrame runtime s a delta
  rw [rc_run_bind]
  cases hr : (growRawChunks runtime a delta).run s with
  | mk result t =>
    rw [hr] at h
    cases result with
    | error _ => exact h
    | ok _ => exact clearLastFrame s t a h

private theorem growFrameCopy (s : Heap) (a src : Nat) (d p n : I64) :
    Stays (fun t => GrowthFrame s t a)
      (JuliaLean.base.bitarray.Models1Group15.copyChunks a d src p n) := by
  let P := fun t => GrowthFrame s t a
  have setPost word i : rc_actionPost P (fun _ => True) (mutableSet a word i) := by
    intro t h
    refine ⟨writeAfterGrowth h (sp_mutableSet_frame t a word i).1 ?_, ?_⟩
    · intro v hv
      exact (chunkWriteFrame t a v hv word i).2
    · exact (bh_ap_frame_set t a word i t (sp_frame_refl t a)).2
  intro t h
  exact (bh_copy_chunks_post P a src d p n setPost t h).1

private theorem concatAfterGrow (s t : Heap) (front : Bool) (B I : BitVector)
    (frame : GrowthFrame s t B.chunks) :
    GrowthFrame s ((concatCopy front B I).run t).2 B.chunks := by
  have post : Stays (fun t => GrowthFrame s t B.chunks) (concatCopy front B I) := by
    cases front
    · simpa only [concatCopy, Bool.false_eq_true, ite_false, pure_bind] using
        growFrameCopy s B.chunks I.chunks (B.len + int 1) (int 1) I.len
    · simp only [concatCopy, ite_true]
      exact staysBind (growFrameCopy s B.chunks B.chunks (int 1 + I.len) (int 1) B.len)
        (fun _ => growFrameCopy s B.chunks I.chunks (int 1) (int 1) I.len)
  exact post t frame

private def concatGrowth (runtime : AllocationData) (a : Nat) (k n : I64) : BitMutationM Unit := do
  if n > k then
    growRawChunks runtime a (n - k)
    let i ← mutableLength a
    mutableSet a (u64 0) i

open JuliaLean.Proofs.base.array.opusGrowth in
private theorem concatGrowth_clear (runtime : AllocationData) (s grown : Heap) (a mem : Nat)
    (off k n : I64) (cells : List (Option U64))
    (vec : VecAt grown a mem off n cells) (larger : k < n)
    (oldSize : 0 ≤ k.val)
    (raw : ∀ cell ∈ cells, ∃ word : U64, cell = some word)
    (grow : (growRawChunks runtime a (n - k)).run s = (.ok (), grown)) :
    ∃ t, (concatGrowth runtime a k n).run s = (.ok (), t) ∧ t.validVector a ∧
      ReadableChunks t a ∧ (t.contents a).length = n.val.toNat ∧
      (t.contents a).take k.val.toNat = (grown.contents a).take k.val.toNat := by
  have largerVal : k.val < n.val := (jlt_iff k n).mp larger
  have nNative := (ival_bounds n).2
  have originalLen : (grown.contents a).length = n.val.toNat := by
    rw [vec.contents, vwWindow_length vec]
  have readable : ReadableChunks grown a := by
    intro cell member
    rw [vec.contents] at member
    exact raw cell (List.mem_of_mem_drop (List.mem_of_mem_take member))
  have index : int (n.val.toNat - 1 + 1 : Nat) = n := by
    have eq : n.val.toNat - 1 + 1 = n.val.toNat := by omega
    rw [eq]
    apply Subtype.ext
    have cast : (n.val.toNat : Int) = n.val := Int.toNat_of_nonneg (by omega)
    change wrapInt .i64 (n.val.toNat : Int) = n.val
    rw [cast, wrapInt_of_inRange _ _ n.property]
  have inRange : n.val.toNat - 1 < (grown.contents a).length := by rw [originalLen]; omega
  obtain ⟨t, clear, changeCells, valid, _⟩ :=
    write_window grown a (n.val.toNat - 1) (u64 0) vec.valid inRange
  have readable' : ReadableChunks t a := by
    intro cell member
    rw [changeCells] at member
    rcases List.mem_or_eq_of_mem_set member with old | new
    · exact readable cell old
    · exact ⟨u64 0, new⟩
  have size := mutableLength_run grown a _ vec.1
  refine ⟨t, ?_, valid, readable', by rw [changeCells, List.length_set, originalLen], ?_⟩
  · rw [index] at clear
    simp only [concatGrowth, gt_iff_lt, larger, ite_true, rc_run_bind, grow,
      size, MutableVector.size, clear]
  · rw [changeCells, List.take_set_of_le (by omega : k.val.toNat ≤ n.val.toNat - 1)]

private theorem concatGrowthFrame (runtime : AllocationData) (s : Heap) (a : Nat) (k n : I64) :
    GrowthFrame s ((concatGrowth runtime a k n).run s).2 a := by
  unfold concatGrowth
  split
  · exact growAndClearFrame runtime s a (n - k)
  · exact GrowthFrame.refl s a

open JuliaLean.Proofs.base.array.opusGrowth in
set_option backward.isDefEq.respectTransparency false in
private theorem concatGrowth_values (runtime : AllocationData) (s : Heap) (a mem : Nat)
    (off k n : I64) (cells : List (Option U64)) (vec : VecAt s a mem off k cells)
    (raw : NativeRawChunkMemory s) (nBound : n.val ≤ 144115188075855872) :
    if GrowthExceedsNativeByteLimit s a n.val.toNat then
      (concatGrowth runtime a k n).run s = (.error (.argument genericMemorySizeMessage), s)
    else ∃ t, (concatGrowth runtime a k n).run s = (.ok (), t) ∧
      t.validVector a ∧ ReadableChunks t a ∧ n.val.toNat ≤ (t.contents a).length ∧
      (t.contents a).take k.val.toNat = s.contents a := by
  obtain ⟨limit, readable⟩ := raw mem cells vec.2.1
  have oldPos := vec.2.2.1
  have size0 := vec.2.2.2.1
  have oldFit := vec.2.2.2.2.1
  have native := vec.2.2.2.2.2
  have oldLen : (s.contents a).length = k.val.toNat := by rw [vec.contents, vwWindow_length vec]
  have oldRead : ReadableChunks s a := by
    intro cell member
    rw [vec.contents] at member
    exact readable cell (List.mem_of_mem_drop (List.mem_of_mem_take member))
  unfold GrowthExceedsNativeByteLimit
  simp only [vec.1, vec.2.1, MutableVector.reference, MutableVector.size, gt_iff_lt]
  by_cases grow : k.val < n.val
  · have larger := (jlt_iff k n).mpr grow
    have diff : (n - k).val = n.val - k.val := ival_sub _ _ (by omega)
    have add : k + (n - k) = n := by
      apply Subtype.ext
      rw [ival_add _ _ (by rw [diff]; omega), diff]
      omega
    have positive : 0 < (n - k).val := by rw [diff]; omega
    have run := rawGrowth_run runtime s a mem off k (n - k) cells vec (by omega)
    rw [add, diff] at run
    simp only [if_neg (show ¬ n.val.toNat ≤ k.val.toNat by omega)]
    have finish (grown : Heap) (newMem : Nat) (newOff : I64) (updated : List (Option U64))
        (v : VecAt grown a newMem newOff n updated)
        (read : ∀ cell ∈ updated, ∃ word : U64, cell = some word)
        (oldWindow : (grown.contents a).take k.val.toNat = s.contents a)
        (grownRun : (growRawChunks runtime a (n - k)).run s = (.ok (), grown)) :
        ∃ t, (concatGrowth runtime a k n).run s = (.ok (), t) ∧
          t.validVector a ∧ ReadableChunks t a ∧ n.val.toNat ≤ (t.contents a).length ∧
          (t.contents a).take k.val.toNat = s.contents a := by
      obtain ⟨t, clear, valid, readT, len, snapshot⟩ :=
        concatGrowth_clear runtime s grown a newMem newOff k n updated v larger size0 read grownRun
      exact ⟨t, clear, valid, readT, by rw [len]; exact Nat.le_refl _, snapshot.trans oldWindow⟩
    by_cases spare : off.val - 1 + n.val ≤ (cells.length : Int)
    · have hs : n.val.toNat ≤ cells.length - (off.val - 1).toNat := by omega
      have hn : ¬ (cells.length : Int) - (off.val - 1) - k.val < n.val - k.val := by omega
      rw [if_pos hs]
      rw [if_neg hn] at run
      obtain ⟨t, resize, v, snapshot⟩ :=
        rawGrowth_resize runtime s a mem off k n cells vec (by omega) spare
      exact finish t mem off cells v readable snapshot (run.trans resize)
    · have hs : ¬ n.val.toNat ≤ cells.length - (off.val - 1).toNat := by omega
      have hn : (cells.length : Int) - (off.val - 1) - k.val < n.val - k.val := by omega
      rw [if_neg hs]
      rw [if_pos hn] at run
      obtain ⟨request, requestPos, requestLen, dispatch⟩ :=
        rawGrowthInternal_run runtime s a mem off k (n - k) cells vec positive (by rw [diff]; omega)
      have sum : k.val + (n - k).val = n.val := by rw [diff]; omega
      have used : (off.val - 1 + k.val + (n - k).val).toNat =
          (off.val - 1).toNat + n.val.toNat := by rw [diff]; omega
      rw [sum] at dispatch
      rw [used] at requestLen
      rw [dispatch] at run
      by_cases slide : n.val < off.val - 1 ∧ n.val / 4 < off.val - 1 - n.val
      · have test : n.val.toNat < (off.val - 1).toNat ∧
            n.val.toNat / 4 < (off.val - 1).toNat - n.val.toNat := by omega
        simp only [if_pos test, if_pos slide] at run ⊢
        let next := JInt.wrap .i64 (n.val / 8) + one
        have nextVal : next.val = n.val / 8 + 1 := by
          have eighth : (JInt.wrap .i64 (n.val / 8)).val = n.val / 8 := ival_wrap _ (by omega)
          exact (ival_add_one _ (by rw [eighth]; omega)).trans (by rw [eighth])
        obtain ⟨moved, t, updated, move, resize, v, read, snapshot⟩ :=
          rawGrowth_relocate runtime s a mem mem off next k n cells cells vec vec.2.1
            (by rw [nextVal]; omega) (by omega) (by rw [nextVal]; omega) native readable readable
        exact finish t mem next updated v read snapshot (by rw [run, move]; exact resize)
      · have test : ¬ (n.val.toNat < (off.val - 1).toNat ∧
            n.val.toNat / 4 < (off.val - 1).toNat - n.val.toNat) := by omega
        simp only [if_neg test, if_neg slide] at run ⊢
        by_cases large : 2 ^ 63 - 2 ≤ 8 * request.val.toNat
        · rw [← requestLen, if_pos (decide_eq_true large)]
          have error := rawAllocationTooLarge runtime s mem request large requestPos
          simp only [concatGrowth, gt_iff_lt, larger, ite_true, rc_run_bind, run,
            stateExcept_bind, error]
        · have bytes := Nat.lt_of_not_ge large
          rw [← requestLen, if_neg (show ¬ decide (2 ^ 63 - 2 ≤ 8 * request.val.toNat) = true
            from fun h => large (of_decide_eq_true h))]
          let newCells := (List.range request.val.toNat).map
            fun j => some (runtime.rawWord s.memories.length j)
          let allocated : Heap := {s with memories := s.memories ++ [newCells]}
          have alloc := rawAllocationFits runtime s mem request requestPos bytes
          change ((rawChunkStorage runtime).allocate mem request).run s =
            (.ok s.memories.length, allocated) at alloc
          have oldCells : allocated.memories[mem]? = some cells := by
            rw [show allocated.memories = s.memories ++ [newCells] from rfl,
              List.getElem?_append_left (List.getElem?_eq_some_iff.mp vec.2.1).choose]
            exact vec.2.1
          have freshCells : allocated.memories[s.memories.length]? = some newCells := by
            simp only [allocated, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero]
          have vec' : VecAt allocated a mem off k cells :=
            ⟨vec.1, oldCells, oldPos, size0, oldFit, native⟩
          have newLen : newCells.length = request.val.toNat := by
            simp only [newCells, List.length_map, List.length_range]
          have newRoom : off.val - 1 + n.val ≤ (newCells.length : Int) := by
            rw [newLen, requestLen]
            have := Nat.le_max_right (NativeGrowthCapacity cells.length) ((off.val - 1).toNat + n.val.toNat)
            omega
          have newRead : ∀ cell ∈ newCells, ∃ word : U64, cell = some word := by
            intro cell member
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
            exact ⟨_, rfl⟩
          obtain ⟨moved, t, updated, move, resize, v, read, snapshot⟩ :=
            rawGrowth_relocate runtime allocated a mem s.memories.length off off k n cells
              newCells vec' freshCells oldPos (by omega) newRoom (by rw [newLen]; omega) readable newRead
          have oldWindow : allocated.contents a = s.contents a := vec'.contents.trans vec.contents.symm
          refine finish t s.memories.length off updated v read (snapshot.trans oldWindow) ?_
          rw [run]
          simp only [stateExcept_bind, alloc, move]
          exact resize
  · have small : n.val.toNat ≤ k.val.toNat := by omega
    have branch : ¬ n > k := fun h => grow ((jlt_iff k n).mp h)
    simp only [if_pos small, Bool.false_eq_true, ite_false]
    refine ⟨s, ?_, vec.valid, oldRead, by rwa [oldLen], ?_⟩
    · simp only [concatGrowth, if_neg branch, stateExcept_pure]
    · rw [← oldLen, List.take_length]

private theorem packedBitValue_of_prefix {N : Nat} (s t : Heap) (B : BitArray N)
    (k j : Nat) (snapshot : (t.contents B.chunks).take k = s.contents B.chunks)
    (inside : j < 64 * k) : PackedBitValue t B j = PackedBitValue s B j := by
  have index : j / 64 < k := by omega
  unfold PackedBitValue
  rw [← snapshot, List.getElem?_take, if_pos index]

private theorem source_after_growth (s t : Heap) (B I : BitVector)
    (frame : GrowthFrame s t B.chunks)
    (before : ReadablePackedExtent s I) (after : t.validVector B.chunks)
    (readable : ReadableChunks t B.chunks)
    (snapshot : (t.contents B.chunks).take (s.contents B.chunks).length = s.contents B.chunks)
    (alias : ConcatStorageIndependent s B I) :
    ReadablePackedExtent t I ∧ (B.chunks = I.chunks ∨ DisjointChunkWindows t B.chunks I.chunks) ∧
      ∀ j, j < I.len.val.toNat → PackedBitValue t I j = PackedBitValue s I j := by
  rcases alias with same | ⟨oldHead, srcHead, oldLookup, srcLookup, distinct⟩
  · have length : (s.contents B.chunks).length ≤ (t.contents B.chunks).length := by
      have lens := congrArg List.length snapshot
      rw [List.length_take] at lens
      omega
    have extent := before.2.2.1
    rw [← same] at extent
    refine ⟨⟨before.1, same ▸ after, ?_, same ▸ readable⟩, Or.inl same, ?_⟩
    · rw [← same]
      omega
    · intro j inside
      have h := packedBitValue_of_prefix s t B _ j snapshot (by omega)
      simpa only [PackedBitValue, same] using h
  · have separate : I.chunks ≠ B.chunks := by
      intro same
      rw [same, oldLookup] at srcLookup
      exact distinct (congrArg (fun v : MutableVector => v.reference.1) (Option.some.inj srcLookup))
    obtain ⟨mem, off, size, slots, srcVec⟩ := validVector_vecAt before.2.1
    have header : srcHead = ⟨(mem, off), size⟩ := Option.some.inj (srcLookup.symm.trans srcVec.1)
    have memIndex := (List.getElem?_eq_some_iff.mp srcVec.2.1).choose
    have memDiff : mem ≠ oldHead.reference.1 := by
      rw [header] at distinct
      exact Ne.symm distinct
    have nextVec : VecAt t I.chunks mem off size slots :=
      ⟨(frame.otherArrays _ separate).trans srcVec.1,
        (frame.otherMemories oldHead oldLookup mem memIndex memDiff).trans srcVec.2.1,
        srcVec.2.2⟩
    have window : t.contents I.chunks = s.contents I.chunks :=
      nextVec.contents.trans srcVec.contents.symm
    refine ⟨⟨before.1, nextVec.valid, by rw [window]; exact before.2.2.1,
      by unfold ReadableChunks; rw [window]; exact before.2.2.2⟩, Or.inr ?_, ?_⟩
    · intro target source ht hs
      have eq : source = ⟨(mem, off), size⟩ := Option.some.inj (hs.symm.trans nextVec.1)
      rw [eq]
      left
      rcases frame.backing _ _ oldLookup ht with backing | fresh
      · exact fun h => memDiff (h.symm.trans backing)
      · intro h
        change target.reference.1 = mem at h
        rw [h] at fresh
        exact (Nat.not_le_of_gt memIndex) fresh
    · intro j _
      unfold PackedBitValue
      rw [window]

open JuliaLean.Derived.Topic9.Group5 in
private theorem appendPrependRun (runtime : AllocationData) (target items : Ref 1)
    (B I : BitVector) (state : ObjectState) (hb : ObjectContains state target B)
    (hi : ObjectContains state items I) (hn : I.len.val ≠ 0)
    (fit : -9223372036854775808 ≤ B.len.val + I.len.val ∧
      B.len.val + I.len.val ≤ 9223372036854775807) (front : Bool) :
    (if front then prepend runtime target items else append runtime target items).run state =
    match (mutableLength B.chunks).run state.memory with
    | (.error error, mem) => (.error error, ⟨mem, state.objects⟩)
    | (.ok k, mem) =>
      match (concatGrowth runtime B.chunks k (numBitChunks (B.len + I.len))).run mem with
      | (.error error, grown) => (.error error, ⟨grown, state.objects⟩)
      | (.ok _, grown) =>
        let copied := (concatCopy front B I).run grown
        (copied.1.map (fun _ => target), ⟨copied.2, committedObjects state target B (B.len + I.len)⟩) := by
  have hn' : (I.len == int 0) = false :=
    beq_eq_false_iff_ne.mpr (fun h => hn (congrArg Subtype.val h))
  have add : ((rawChunkStorage runtime).checkedAdd B.len I.len).run state.memory =
      (.ok (B.len + I.len), state.memory) := ms_checkedAdd_run (layout := chunkLayout) _ _ _ fit
  obtain ⟨current, chunks, hc⟩ :=
    concat_read_committed state target items B I (B.len + I.len) hb hi
  have read (mem : Heap) :=
    rc_readObject ⟨mem, committedObjects state target B (B.len + I.len)⟩ items current (hc mem)
  have header (mem : Heap) : ObjectContains ⟨mem, state.objects⟩ target B := hb
  have commit (mem : Heap) :=
    sp_setObjectLength_run ⟨mem, state.objects⟩ target B (B.len + I.len) (header mem)
  have finish (mem : Heap) (front : Bool) :
      ((do
        setObjectLength target (B.len + I.len)
        if front then
          liftBit (JuliaLean.base.bitarray.Models1Group15.copyChunks B.chunks
            (int 1 + I.len) B.chunks (int 1) B.len)
        let source ← readObject items
        liftBit (JuliaLean.base.bitarray.Models1Group15.copyChunks B.chunks
          (if front then int 1 else B.len + int 1) source.chunks (int 1) I.len)
        pure target : ObjectM (Ref 1))).run ⟨mem, state.objects⟩ =
      let copied := (concatCopy front B I).run mem
      (copied.1.map (fun _ => target), ⟨copied.2, committedObjects state target B (B.len + I.len)⟩) := by
    cases front <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, pure_bind, rc_run_bind,
        commit, concatCopy, rc_liftBit,
        show state.objects.set target.identity ⟨1, { B with len := B.len + I.len }⟩ =
          committedObjects state target B (B.len + I.len) from rfl, read, chunks]
    · cases (JuliaLean.base.bitarray.Models1Group15.copyChunks B.chunks
        (B.len + int 1) I.chunks (int 1) I.len).run mem with
      | mk result after => cases result <;> rfl
    · cases (JuliaLean.base.bitarray.Models1Group15.copyChunks B.chunks
        (int 1 + I.len) B.chunks (int 1) B.len).run mem with
      | mk result after =>
        cases result with
        | error _ => rfl
        | ok _ =>
          simp only [read, chunks, rc_liftBit]
          cases (JuliaLean.base.bitarray.Models1Group15.copyChunks B.chunks
            (int 1) I.chunks (int 1) I.len).run after with
          | mk result out => cases result <;> rfl
  have same : ({state with memory := state.memory} : ObjectState) = state := by cases state; rfl
  cases front <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, append, prepend, rc_run_bind,
      rc_readObject state target B hb, rc_readObject state items I hi, rc_liftBit, bitArrayLength,
      hn', add, same, concatGrowth]
  all_goals
    cases hl : (mutableLength B.chunks).run state.memory with
    | mk result mem =>
      cases result with
      | error _ => rfl
      | ok k =>
        by_cases g : numBitChunks (B.len + I.len) > k
        · simp only [g, ite_true, rc_run_bind, rc_liftBit]
          cases hg : (growRawChunks runtime B.chunks (numBitChunks (B.len + I.len) - k)).run mem with
          | mk gr grown =>
            cases gr with
            | error _ => rfl
            | ok _ =>
              cases hclear : ((do let i ← mutableLength B.chunks; mutableSet B.chunks (u64 0) i :
                  BitMutationM Unit)).run grown with
              | mk cr cleared =>
                simp only [rc_run_bind] at hclear
                simp only [Prod.fst, Prod.snd, hclear]
                cases cr with
                | error _ => rfl
                | ok _ =>
                  first
                  | simpa only [Bool.false_eq_true, ite_false, pure_bind, rc_run_bind, rc_liftBit]
                      using finish cleared false
                  | simpa only [ite_true, rc_run_bind, rc_liftBit] using finish cleared true
        · simp only [g, ite_false, rc_run_pure]
          first
          | simpa only [Bool.false_eq_true, ite_false, pure_bind] using finish mem false
          | simpa only [ite_true] using finish mem true

private theorem liftedGrowthFrame (state : ObjectState) (target : Ref 1) (B : BitVector)
    (n : I64) (mem : Heap) (frame : GrowthFrame state.memory mem B.chunks)
    (hb : ObjectContains state target B) :
    VectorMutationFrame state ⟨mem, state.objects⟩ target B n :=
  ⟨rfl, fun _ _ => rfl, ⟨B, hb, rfl, rfl, Or.inl rfl⟩, frame.arrayCount, frame.otherArrays,
    frame.memoryCount.1, frame.memoryCount.2, frame.sizes, frame.otherMemories⟩

private theorem appendPrependFit (runtime : AllocationData) (target items : Ref 1)
    (B I : BitVector) (state : ObjectState) (hb : ObjectContains state target B)
    (hi : ObjectContains state items I) (hn : I.len.val ≠ 0)
    (fit : -9223372036854775808 ≤ B.len.val + I.len.val ∧
      B.len.val + I.len.val ≤ 9223372036854775807) (front : Bool) :
    let result := (if front then prepend runtime target items else append runtime target items).run state
    VectorMutationFrame state result.2 target B (int (B.len.val + I.len.val)) ∧
      (match result.1 with
      | .ok returned => returned = target ∧
          ∃ updated : BitVector, ObjectContains result.2 target updated ∧
            updated.len.val = B.len.val + I.len.val
      | .error _ => True) := by
  dsimp only
  rw [appendPrependRun runtime target items B I state hb hi hn fit front]
  let n := B.len + I.len
  let out : BitVector := {B with len := n}
  have val : n.val = B.len.val + I.len.val := ival_add _ _ fit
  have hn' : n = int (B.len.val + I.len.val) := by
    apply Subtype.ext
    exact val.trans (ival_wrap _ fit).symm
  cases h : state.memory.arrays[B.chunks]? with
  | none =>
    simp only [mutableLength, rc_run_bind, mutableVector_run, h]
    exact ⟨liftedGrowthFrame state target B _ _ (GrowthFrame.refl _ _) hb, trivial⟩
  | some v =>
    rw [mutableLength_run state.memory B.chunks v h]
    dsimp only
    have frame := concatGrowthFrame runtime state.memory B.chunks v.size (numBitChunks n)
    cases hg : (concatGrowth runtime B.chunks v.size (numBitChunks n)).run state.memory with
    | mk result grown =>
      rw [hg] at frame
      cases result with
      | error _ => exact ⟨liftedGrowthFrame state target B _ _ frame hb, trivial⟩
      | ok _ =>
        dsimp only
        have hf := concatAfterGrow state.memory grown front B I frame
        cases hc : (concatCopy front B I).run grown with
        | mk copied mem =>
          rw [hc] at hf
          have ho : ObjectContains ⟨mem, committedObjects state target B n⟩ target out :=
            sp_object_set_contains state target B out hb
          refine ⟨⟨List.length_set, fun _ hj => List.getElem?_set_ne (Ne.symm hj),
            ⟨out, ho, rfl, rfl, Or.inr hn'⟩, hf.arrayCount, hf.otherArrays,
            hf.memoryCount.1, hf.memoryCount.2, hf.sizes, hf.otherMemories⟩, ?_⟩
          cases copied with
          | error _ => trivial
          | ok _ => exact ⟨rfl, out, ho, val⟩

theorem append_prepend_early_errors_and_frame : AppendPrependEarlyErrorsAndFrame := by
  intro runtime target items B I state hb hi result member
  have one (front : Bool) :
      let result := (if front then prepend runtime target items else append runtime target items).run state
      let sum := B.len.val + I.len.val
      VectorMutationFrame state result.2 target B (int sum) ∧
        (if I.len.val = 0 then result.1 = .ok target ∧ result.2 = state
        else if sum < IntTy.min .i64 ∨ IntTy.max .i64 < sum then
          result.1 = .error .overflow ∧ result.2 = state
        else match result.1 with
          | .ok returned => returned = target ∧
              ∃ updated : BitVector, ObjectContains result.2 target updated ∧ updated.len.val = sum
          | .error _ => True) := by
    dsimp only
    have same (n : I64) : VectorMutationFrame state state target B n :=
      liftedGrowthFrame state target B n state.memory (GrowthFrame.refl _ _) hb
    by_cases hz : I.len.val = 0
    · have run := append_prepend_zero runtime target items B I state hb hi hz
      cases front
      · simp only [Bool.false_eq_true, ite_false, run.1, if_pos hz]
        exact ⟨same _, trivial, trivial⟩
      · simp only [ite_true, run.2, if_pos hz]
        exact ⟨same _, trivial, trivial⟩
    · by_cases overflow : B.len.val + I.len.val < IntTy.min .i64 ∨
          IntTy.max .i64 < B.len.val + I.len.val
      · have run := append_prepend_overflow runtime target items B I state hb hi hz overflow
        cases front
        · simp only [Bool.false_eq_true, ite_false, run.1, hz, overflow, ite_true]
          exact ⟨same _, trivial, trivial⟩
        · simp only [ite_true, run.2, hz, overflow, ite_false]
          exact ⟨same _, trivial, trivial⟩
      · have fit : -9223372036854775808 ≤ B.len.val + I.len.val ∧
            B.len.val + I.len.val ≤ 9223372036854775807 := by
          change ¬ (B.len.val + I.len.val < -9223372036854775808 ∨
            9223372036854775807 < B.len.val + I.len.val) at overflow
          omega
        simpa only [hz, overflow, ite_false] using
          appendPrependFit runtime target items B I state hb hi hz fit front
  rcases List.mem_cons.mp member with eq | tail
  · subst result
    exact one false
  · have eq := List.mem_singleton.mp tail
    subst result
    exact one true

theorem concatValueOutcome_zero (front : Bool) (runtime : AllocationData)
    (target : Ref 1) (B I : BitVector) (state : ObjectState)
    (hb : ObjectContains state target B) (readable : ReadablePackedExtent state.memory B)
    (zero : I.len.val = 0) :
    ConcatValueOutcome front runtime target B I state (.ok target, state) := by
  obtain ⟨mem, offset, size, slots, valid⟩ := validVector_vecAt readable.2.1
  have length : (state.memory.contents B.chunks).length = size.val.toNat := by
    rw [valid.contents, vwWindow_length valid]
  have enough : (B.len.val.toNat + 63) / 64 ≤ size.val.toNat := by
    have supports := readable.2.2.1
    rw [length] at supports
    omega
  have noGrowth : GrowthExceedsNativeByteLimit state.memory B.chunks
      ((B.len.val.toNat + 63) / 64) = false := by
    unfold GrowthExceedsNativeByteLimit
    simp only [valid.1, valid.2.1, MutableVector.reference, MutableVector.size, if_pos enough]
  have noOverflow : ¬ IntTy.max .i64 < B.len.val := Int.not_lt.mpr B.len.property.2
  unfold ConcatValueOutcome
  simp only [zero, Int.add_zero, if_neg noOverflow, noGrowth, Bool.false_eq_true, ite_false]
  refine ⟨trivial, B, hb, rfl, rfl, readable, ?_⟩
  refine ⟨by rw [zero, Int.add_zero], ?_⟩
  intro i inside
  cases front <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, zero, Int.toNat_zero, Nat.not_lt_zero,
      Nat.sub_zero, if_pos inside]

theorem append_prepend_value_preflight (runtime : AllocationData) (target items : Ref 1)
    (B I : BitVector) (state : ObjectState) (hb : ObjectContains state target B)
    (hi : ObjectContains state items I) (readable : ReadablePackedExtent state.memory B)
    (early : I.len.val = 0 ∨ IntTy.max .i64 < B.len.val + I.len.val) :
    ConcatValueOutcome false runtime target B I state ((append runtime target items).run state) ∧
    ConcatValueOutcome true runtime target B I state ((prepend runtime target items).run state) := by
  by_cases zero : I.len.val = 0
  · obtain ⟨ha, hp⟩ := append_prepend_zero runtime target items B I state hb hi zero
    rw [ha, hp]
    exact ⟨concatValueOutcome_zero false runtime target B I state hb readable zero,
      concatValueOutcome_zero true runtime target B I state hb readable zero⟩
  · have overflow := early.resolve_left zero
    obtain ⟨ha, hp⟩ := append_prepend_overflow runtime target items B I state hb hi zero (.inr overflow)
    simp only [ConcatValueOutcome, ha, hp, if_pos overflow, Prod.fst, Prod.snd, and_self]

private theorem concatCopy_prepend_run (B I : BitVector) (s mid t : Heap)
    (shift : (JuliaLean.base.bitarray.Models1Group15.copyChunks B.chunks
        (int 1 + I.len) B.chunks (int 1) B.len).run s = (.ok (), mid))
    (copy : (JuliaLean.base.bitarray.Models1Group15.copyChunks B.chunks
        (int 1) I.chunks (int 1) I.len).run mid = (.ok (), t)) :
    (concatCopy true B I).run s = (.ok (), t) := by
  unfold concatCopy
  simp only [ite_true]
  rw [rc_run_bind, shift]
  exact copy

open _root_.JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic2.Group4 (packedInt_val packedInt_add) in
set_option maxRecDepth 32768 in
theorem concatCopy_readable_values (front : Bool) (B I : BitVector) (s : Heap)
    (hb : ReadablePackedExtent s B) (hi : ReadablePackedExtent s I)
    (room : B.len.val.toNat + I.len.val.toNat ≤ 64 * (s.contents B.chunks).length)
    (native : B.len.val + I.len.val ≤ IntTy.max .i64)
    (alias : B.chunks = I.chunks ∨ DisjointChunkWindows s B.chunks I.chunks) :
    ∃ t, (concatCopy front B I).run s = (.ok (), t) ∧
      t.validVector B.chunks ∧ ReadableChunks t B.chunks ∧
      (t.contents B.chunks).length = (s.contents B.chunks).length ∧
      ∀ j, j < B.len.val.toNat + I.len.val.toNat →
        PackedBitValue t B j =
          if front then
            if j < I.len.val.toNat then PackedBitValue s I j
            else PackedBitValue s B (j - I.len.val.toNat)
          else
            if j < B.len.val.toNat then PackedBitValue s B j
            else PackedBitValue s I (j - B.len.val.toNat) := by
  let b := B.len.val.toNat
  let n := I.len.val.toNat
  have bNonneg := hb.1
  have nNonneg := hi.1
  change B.len.val + I.len.val ≤ 9223372036854775807 at native
  have cap : b + n ≤ 9223372036854775807 := by dsimp only [b, n]; omega
  have bLen : B.len = int b := by
    as_aux_lemma =>
      have value : (int b).val = (b : Int) := packedInt_val b (by omega)
      apply Subtype.ext
      change B.len.val = (int b).val
      rw [value]
      exact (Int.toNat_of_nonneg bNonneg).symm
  have nLen : I.len = int n := by
    as_aux_lemma =>
      have value : (int n).val = (n : Int) := packedInt_val n (by omega)
      apply Subtype.ext
      change I.len.val = (int n).val
      rw [value]
      exact (Int.toNat_of_nonneg nNonneg).symm
  have bAdvance : B.len + int 1 = int (b + 1 : Nat) := by
    rw [bLen, packedInt_add, Int.natCast_add, Int.natCast_one]
  have nAdvance : int 1 + I.len = int (n + 1 : Nat) := by
    rw [nLen, packedInt_add, Int.natCast_add, Int.natCast_one, Int.add_comm]
  cases front
  · obtain ⟨t, run, frame, readable, bits⟩ := packed_chunk_transfer B I b 0 n s
      hb.2.1 hb.2.2.2 hi.2.1 hi.2.2.2 alias cap (by omega) room
      (by simpa only [Nat.zero_add] using hi.2.2.1)
    have executed : (concatCopy false B I).run s = (.ok (), t) := by
      as_aux_lemma =>
        simpa only [concatCopy, Bool.false_eq_true, ite_false, pure_bind, bAdvance, nLen,
          copyChunks_native_eq, Nat.zero_add, Int.natCast_one] using run
    refine ⟨t, executed, bh_shape_preserves_valid frame.1 _ hb.2.1, readable,
      frame_window_length frame hb.2.1, ?_⟩
    intro j hj
    change j < b + n at hj
    change PackedBitValue t B j =
      (if j < b then PackedBitValue s B j else PackedBitValue s I (j - b))
    rw [bits j (by omega)]
    by_cases left : j < b
    · simp only [Bool.false_eq_true, ite_false, if_pos left, if_neg (show ¬ (b ≤ j ∧ j < b + n) by omega)]
    · have right : b ≤ j ∧ j < b + n := ⟨by omega, hj⟩
      simp only [Bool.false_eq_true, ite_false, if_neg left, if_pos right, Nat.zero_add]
  · obtain ⟨mid, shift, frame, readable, shifted⟩ := packed_chunk_transfer B B n 0 b s
      hb.2.1 hb.2.2.2 hb.2.1 hb.2.2.2 (.inl rfl) (by omega) (by omega) (by omega)
      (by simpa only [Nat.zero_add] using hb.2.2.1)
    have length := frame_window_length frame hb.2.1
    have targetValid := bh_shape_preserves_valid frame.1 B.chunks hb.2.1
    have sourceValid := bh_shape_preserves_valid frame.1 I.chunks hi.2.1
    have sourceLen := frame_window_length frame hi.2.1
    have nextAlias : B.chunks = I.chunks ∨ DisjointChunkWindows mid B.chunks I.chunks := by
      rcases alias with equal | apart
      · exact Or.inl equal
      · right
        unfold DisjointChunkWindows at apart ⊢
        rw [frame.1.1]
        exact apart
    have roomMid : n ≤ 64 * (mid.contents B.chunks).length := by rw [length]; omega
    have sourceRoom : n ≤ 64 * (mid.contents I.chunks).length := by rw [sourceLen]; exact hi.2.2.1
    have sourceRead : ReadableChunks mid I.chunks := by
      rcases alias with equal | apart
      · rw [← equal]
        exact readable
      · unfold ReadableChunks
        rw [frame_source frame hb.2.1 hi.2.1 apart]
        exact hi.2.2.2
    obtain ⟨t, copy, nextFrame, nextRead, copied⟩ := packed_chunk_transfer B I 0 0 n mid
      targetValid readable sourceValid sourceRead nextAlias (by omega) (by omega)
      (by simpa only [Nat.zero_add] using roomMid) (by simpa only [Nat.zero_add] using sourceRoom)
    have shiftRun : (JuliaLean.base.bitarray.Models1Group15.copyChunks B.chunks
        (int (n + 1 : Nat)) B.chunks (int 1) (int b)).run s = (.ok (), mid) := by
      rw [copyChunks_native_eq]
      simpa only [Nat.zero_add, Int.natCast_one] using shift
    have copyRun : (JuliaLean.base.bitarray.Models1Group15.copyChunks B.chunks
        (int 1) I.chunks (int 1) (int n)).run mid = (.ok (), t) := by
      rw [copyChunks_native_eq]
      simpa only [Nat.zero_add, Int.natCast_one] using copy
    have executed := concatCopy_prepend_run B I s mid t
      (by rw [nAdvance, bLen]; exact shiftRun) (by rw [nLen]; exact copyRun)
    refine ⟨t, executed, bh_shape_preserves_valid nextFrame.1 _ targetValid, nextRead,
      (frame_window_length nextFrame targetValid).trans length, ?_⟩
    intro j hj
    change j < b + n at hj
    change PackedBitValue t B j =
      (if j < n then PackedBitValue s I j else PackedBitValue s B (j - n))
    rw [copied j (by rw [length]; omega)]
    by_cases left : j < n
    · simp only [ite_true, if_pos left, Nat.zero_le, true_and, Nat.sub_zero, Nat.zero_add]
      rcases alias with equal | apart
      · have beforeValue := shifted j (by omega)
        rw [if_neg (show ¬ (n ≤ j ∧ j < n + b) by omega)] at beforeValue
        simpa only [PackedBitValue, equal] using beforeValue
      · unfold PackedBitValue
        rw [frame_source frame hb.2.1 hi.2.1 apart]
    · simp only [ite_true, Nat.zero_le, true_and, Nat.zero_add, if_neg left]
      have hj' : n ≤ j ∧ j < n + b := by omega
      rw [shifted j (by omega), if_pos hj', Nat.zero_add]

open _root_.JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic2.Group4 (packedInt_val) in
open _root_.JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group1 (scalar_num_chunks) in
theorem append_prepend_values (runtime : AllocationData) (target items : Ref 1)
    (B I : BitVector) (state : ObjectState) (hb : ObjectContains state target B)
    (hi : ObjectContains state items I) (b : ReadablePackedExtent state.memory B)
    (i : ReadablePackedExtent state.memory I) (alias : ConcatStorageIndependent state.memory B I)
    (native : B.len.val + I.len.val ≤ IntTy.max .i64)
    (raw : NativeRawChunkMemory state.memory)
    (front : Bool) :
    ConcatValueOutcome front runtime target B I state
      ((if front then prepend runtime target items else append runtime target items).run state) := by
  by_cases zero : I.len.val = 0
  · obtain ⟨ha, hp⟩ := append_prepend_zero runtime target items B I state hb hi zero
    cases front
    · rw [if_neg (by decide : ¬ (false : Bool) = true), ha]
      exact concatValueOutcome_zero false runtime target B I state hb b zero
    · rw [if_pos rfl, hp]
      exact concatValueOutcome_zero true runtime target B I state hb b zero
  · have bNonneg := b.1
    have iNonneg := i.1
    change B.len.val + I.len.val ≤ 9223372036854775807 at native
    have fit : -9223372036854775808 ≤ B.len.val + I.len.val ∧
        B.len.val + I.len.val ≤ 9223372036854775807 := ⟨by omega, native⟩
    have sumVal := ival_add B.len I.len fit
    have sumNat : (B.len.val + I.len.val).toNat = B.len.val.toNat + I.len.val.toNat := by omega
    let need := numBitChunks (B.len + I.len)
    have needVal : need.val = (B.len.val + I.len.val + 63) / 64 := by
      change (numBitChunks (B.len + I.len)).val = _
      rw [scalar_num_chunks _ (by rw [sumVal]; omega), sumVal]
    have needNat : need.val.toNat = ((B.len.val + I.len.val).toNat + 63) / 64 := by omega
    obtain ⟨mem, off, size, slots, vec⟩ := validVector_vecAt b.2.1
    have sizeRun := mutableLength_run state.memory B.chunks _ vec.1
    rw [appendPrependRun runtime target items B I state hb hi zero fit front]
    simp only [sizeRun, MutableVector.size]
    change ConcatValueOutcome front runtime target B I state
      (match (concatGrowth runtime B.chunks size need).run state.memory with
       | (.error error, grown) => (.error error, ⟨grown, state.objects⟩)
       | (.ok _, grown) =>
         let copied := (concatCopy front B I).run grown
         (copied.1.map (fun _ => target), ⟨copied.2, committedObjects state target B (B.len + I.len)⟩))
    have grown := concatGrowth_values runtime state.memory B.chunks mem off size need slots vec raw (by omega)
    have noOverflow : ¬ IntTy.max .i64 < B.len.val + I.len.val := Int.not_lt.mpr native
    unfold ConcatValueOutcome
    simp only [if_neg noOverflow, ← needNat]
    by_cases tooLarge : GrowthExceedsNativeByteLimit state.memory B.chunks need.val.toNat = true
    · rw [if_pos tooLarge] at grown ⊢
      rw [grown]
      exact ⟨rfl, by cases state; rfl⟩
    · rw [if_neg tooLarge] at grown ⊢
      obtain ⟨mid, midRun, midValid, midRead, capacity, snapshot⟩ := grown
      have oldLength : (state.memory.contents B.chunks).length = size.val.toNat := by
        rw [vec.contents, vwWindow_length vec]
      rw [← oldLength] at snapshot
      have frame := concatGrowthFrame runtime state.memory B.chunks size need
      rw [midRun] at frame
      obtain ⟨source, separation, sourceBits⟩ :=
        source_after_growth state.memory mid B I frame i midValid midRead snapshot alias
      have room : B.len.val.toNat + I.len.val.toNat ≤ 64 * (mid.contents B.chunks).length := by
        rw [needNat, sumNat] at capacity
        omega
      have targetExtent : ReadablePackedExtent mid B :=
        ⟨bNonneg, midValid, by omega, midRead⟩
      obtain ⟨t, run, valid, readable, length, bits⟩ :=
        concatCopy_readable_values front B I mid targetExtent source room native separation
      simp only [midRun, run, Except.map, Prod.fst, Prod.snd]
      let updated : BitVector := {B with len := B.len + I.len}
      have contains : ObjectContains ⟨t, committedObjects state target B (B.len + I.len)⟩ target updated :=
        sp_object_set_contains state target B updated hb
      refine ⟨True.intro, updated, contains, rfl, rfl, ⟨?_, valid, ?_, readable⟩, sumVal, ?_⟩
      · change 0 ≤ (B.len + I.len).val
        rw [sumVal]
        omega
      · change (B.len + I.len).val.toNat ≤ 64 * (t.contents B.chunks).length
        rw [sumVal, sumNat, length]
        exact room
      · intro j inside
        change j < (B.len + I.len).val.toNat at inside
        rw [sumVal, sumNat] at inside
        have targetBits (p : Nat) (hp : p < B.len.val.toNat) :
            PackedBitValue mid B p = PackedBitValue state.memory B p := by
          have oldRoom := b.2.2.1
          exact packedBitValue_of_prefix state.memory mid B _ p snapshot (by omega)
        change PackedBitValue t B j = _
        rw [bits j inside]
        cases front
        · simp only [Bool.false_eq_true, ite_false]
          split
          · exact targetBits j (by assumption)
          · exact sourceBits _ (by omega)
        · simp only [ite_true]
          split
          · exact sourceBits j (by assumption)
          · exact targetBits _ (by omega)

theorem append_prepend_concatenation_and_native_limits : AppendPrependConcatenationAndNativeLimits := by
  intro runtime target items B I state hb hi _ raw b i alias
  by_cases overflow : IntTy.max .i64 < B.len.val + I.len.val
  · exact append_prepend_value_preflight runtime target items B I state hb hi b (Or.inr overflow)
  · have native := Int.le_of_not_gt overflow
    exact ⟨append_prepend_values runtime target items B I state hb hi b i alias native raw false,
      append_prepend_values runtime target items B I state hb hi b i alias native raw true⟩

end JuliaLean.Proofs.base.bitarray.CopyPushHelpers
