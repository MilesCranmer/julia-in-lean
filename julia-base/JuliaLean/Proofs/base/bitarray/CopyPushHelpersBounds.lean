import JuliaLean.Proofs.base.bitarray.CopyPushHelpers

namespace JuliaLean.Proofs.base.bitarray.CopyPushHelpers

open JuliaLean JuliaLean.base.array JuliaLean.base.bitarray JuliaLean.base.int
open JuliaLean.Proofs.base.array JuliaLean.Derived.Topic9.Group5
open JuliaLean.Proofs.base.bitarray.Models1Group15
open _root_.JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group1
  (scalar_chunks_id scalar_num_chunks frontCopyBindIte resizeFrontLoopUnfold frontCopyRegisters)
open JuliaLean.base.bitarray.Models1Group15 (Ref ObjectState)

private abbrev ChunkHeap := MutableMemory U64

private def CopyPost {α : Type} (original : ChunkHeap) (success : Prop)
    (action : BitMutationM α) : Prop :=
  ∀ state, state.arrays = original.arrays → NativeRawChunkMemory state →
    let result := action.run state
    result.2.arrays = original.arrays ∧ NativeRawChunkMemory result.2 ∧
      match result.1 with
      | .ok _ => success
      | .error err => err = .bounds

private theorem copyPure (original : ChunkHeap) {α : Type} (value : α) :
    CopyPost original True (pure value : BitMutationM α) :=
  fun _ arrays raw => ⟨arrays, raw, trivial⟩

private theorem copyBind {original : ChunkHeap} {p q : Prop} {α β : Type}
    {first : BitMutationM α} {next : α → BitMutationM β}
    (hfirst : CopyPost original p first)
    (hnext : ∀ x, p → CopyPost original q (next x)) :
    CopyPost original q (first >>= next) := by
  intro state arrays raw
  have before := hfirst state arrays raw
  rw [rc_run_bind]
  rcases hr : first.run state with ⟨result, middle⟩
  rw [hr] at before
  cases result with
  | error error => exact before
  | ok value => exact hnext value before.2.2 middle before.1 before.2.1

private theorem copyIgnore {original : ChunkHeap} {p : Prop} {α : Type}
    {action : BitMutationM α} (h : CopyPost original p action) : CopyPost original True action := by
  intro state arrays raw
  have result := h state arrays raw
  refine ⟨result.1, result.2.1, ?_⟩
  cases run : (action.run state).1 with
  | ok _ => exact trivial
  | error _ => simpa only [run] using result.2.2

private theorem copyRead (original : ChunkHeap) (a : Nat) (i : I64) :
    CopyPost original (∃ header, original.arrays[a]? = some header ∧ 1 ≤ i.val ∧ i.val ≤ header.size.val)
      (mutableGet a i) := by
  intro state arrays raw
  dsimp only
  rw [sp_mutableGet_run]
  refine ⟨arrays, raw, ?_⟩
  cases ha : state.arrays[a]? with
  | none => rfl
  | some header =>
    by_cases fits : 1 ≤ i.val ∧ i.val ≤ header.size.val
    · simp only [if_pos fits]
      cases hm : state.memories[header.reference.1]? with
      | none => rfl
      | some slots =>
        cases cell : slots[(header.reference.2.val + i.val - 2).toNat]? with
        | none => simp only [cell]
        | some value =>
          obtain ⟨word, rfl⟩ := (raw _ slots hm).2 value (List.mem_of_getElem? cell)
          simp only [cell]
          exact ⟨header, arrays ▸ ha, fits⟩
    · simp only [if_neg fits]

private theorem copyWrite (original : ChunkHeap) (a : Nat) (i : I64) (word : U64) :
    CopyPost original True (mutableSet a word i) := by
  intro state arrays raw
  dsimp only
  rw [sp_mutableSet_run]
  cases ha : state.arrays[a]? with
  | none => exact ⟨arrays, raw, rfl⟩
  | some header =>
    by_cases fits : 1 ≤ i.val ∧ i.val ≤ header.size.val
    · simp only [if_pos fits]
      cases hm : state.memories[header.reference.1]? with
      | none => exact ⟨arrays, raw, rfl⟩
      | some slots =>
        by_cases physical : 1 ≤ (header.reference.2 + i - one).val ∧
            (header.reference.2 + i - one).val ≤ (slots.length : Int)
        · simp only [if_pos physical]
          refine ⟨arrays, ?_, trivial⟩
          intro m cells read
          by_cases eq : header.reference.1 = m
          · subst m
            rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hm).choose] at read
            have cellsEq := Option.some.inj read
            subst cells
            refine ⟨by rw [List.length_set]; exact (raw _ _ hm).1, ?_⟩
            intro cell member
            rcases List.mem_or_eq_of_mem_set member with old | rfl
            · exact (raw _ _ hm).2 cell old
            · exact ⟨word, rfl⟩
          · rw [List.getElem?_set_ne eq] at read
            exact raw m cells read
        · simp only [if_neg physical]
          exact ⟨arrays, raw, trivial⟩
    · simp only [if_neg fits]
      exact ⟨arrays, raw, trivial⟩

private theorem copyReadOutOfBounds (original : ChunkHeap) (source : Nat)
    (header : MutableVector) (hs : original.arrays[source]? = some header)
    (index : I64) (outside : header.size.val < index.val) :
    CopyPost original False (mutableGet source index) := by
  intro state arrays raw
  dsimp only
  have ha : state.arrays[source]? = some header := arrays.symm ▸ hs
  have bad : ¬ (1 ≤ index.val ∧ index.val ≤ header.size.val) :=
    fun h => (Int.not_le_of_gt outside) h.2
  simp only [sp_mutableGet_run, ha, if_neg bad]
  exact ⟨arrays, raw, trivial⟩

private theorem copyGlue {original : ChunkHeap} {p : Prop} (source : Nat) (index last : I64)
    (mask : U64) (offset : I64) (read : CopyPost original p (mutableGet source index)) :
    CopyPost original p
      (JuliaLean.base.bitarray.Models1Group15.glueSrcBitChunks source index last mask offset) := by
  simp only [JuliaLean.base.bitarray.Models1Group15.glueSrcBitChunks,
    bind_assoc, pure_bind, bind_pure]
  apply copyBind read
  intro first hp
  have ret (word : U64) : CopyPost original p (pure word : BitMutationM U64) :=
    fun _ arrays raw => ⟨arrays, raw, hp⟩
  split
  · apply copyBind (copyIgnore (copyRead original source (index + int 1)))
    exact fun _ _ => ret _
  · exact ret _

private theorem copyForIn {A β : Type} (original : ChunkHeap)
    (xs : List A) (initial : β) (step : A → β → BitMutationM β)
    (steps : ∀ i ∈ xs, ∀ acc, CopyPost original True (step i acc)) :
    CopyPost original True
      (forIn xs initial (fun i acc => step i acc >>= fun next => pure (.yield next))) := by
  induction xs generalizing initial with
  | nil => exact copyPure original _
  | cons i rest ih =>
    simp only [List.forIn_cons, bind_assoc, pure_bind]
    apply copyBind (steps i List.mem_cons_self initial)
    intro next _
    exact ih next (fun k hk => steps k (List.mem_cons_of_mem i hk))

private theorem copyForInMissing {A β : Type} (original : ChunkHeap)
    (xs : List A) (initial : β) (step : A → β → BitMutationM β) (key : A)
    (member : key ∈ xs) (missing : ∀ acc, CopyPost original False (step key acc))
    (steps : ∀ i ∈ xs, ∀ acc, CopyPost original True (step i acc)) :
    CopyPost original False
      (forIn xs initial (fun i acc => step i acc >>= fun next => pure (.yield next))) := by
  induction xs generalizing initial with
  | nil => simp at member
  | cons i rest ih =>
    simp only [List.forIn_cons, bind_assoc, pure_bind]
    rcases List.mem_cons.mp member with rfl | later
    · exact copyBind (missing initial) (fun _ h => h.elim)
    · apply copyBind (steps i List.mem_cons_self initial)
      intro next _
      exact ih next later (fun k hk => steps k (List.mem_cons_of_mem i hk))

private def forwardStep (dest src : Nat) (kd0 ks0 ks1 ld0 ls0 : I64)
    (mask : U64) (i : I64) (word : U64) : BitMutationM U64 := do
  let next ← JuliaLean.base.bitarray.Models1Group15.glueSrcBitChunks src (ks0 + i) ks1 mask ls0
  mutableSet dest (or_int (lshr_Int word (int 64 - ld0)) (shl_Int next ld0)) (kd0 + i)
  pure next

private theorem forwardStepPost {original : ChunkHeap} {p : Prop} (dest src : Nat)
    (kd0 ks0 ks1 ld0 ls0 : I64) (mask : U64) (i : I64) (word : U64)
    (read : CopyPost original p (mutableGet src (ks0 + i))) :
    CopyPost original p (forwardStep dest src kd0 ks0 ks1 ld0 ls0 mask i word) := by
  unfold forwardStep
  apply copyBind (copyGlue _ _ _ _ _ read)
  intro next hp
  apply copyBind (copyWrite original dest _ _)
  exact fun _ _ _ arrays raw => ⟨arrays, raw, hp⟩

private def forwardTail (dest src : Nat) (kd0 kd1 ks0 ks1 ld0 ls0 : I64)
    (destMask sourceMask previous : U64) : BitMutationM Unit :=
  (if ks1 ≥ ks0 + (kd1 - kd0) then
    JuliaLean.base.bitarray.Models1Group15.glueSrcBitChunks src (ks0 + (kd1 - kd0)) ks1 sourceMask ls0
  else pure (u64 0)) >>= fun next => do
    let old ← mutableGet dest kd1
    let word := or_int (lshr_Int previous (int 64 - ld0)) (shl_Int next ld0)
    mutableSet dest (or_int (and_int old destMask) (and_int word (not_int destMask))) kd1
    pure ()

private theorem forwardTailPost {original : ChunkHeap} {p : Prop}
    (dest src : Nat) (kd0 kd1 ks0 ks1 ld0 ls0 : I64)
    (destMask sourceMask previous : U64)
    (read : CopyPost original p (mutableGet src (ks0 + (kd1 - kd0))))
    (skipRead : ¬ ks1 ≥ ks0 + (kd1 - kd0) → p) :
    CopyPost original p (forwardTail dest src kd0 kd1 ks0 ks1 ld0 ls0 destMask sourceMask previous) := by
  unfold forwardTail
  apply copyBind (p := p)
  · split
    · exact copyGlue _ _ _ _ _ read
    · rename_i h
      exact fun _ arrays raw => ⟨arrays, raw, skipRead h⟩
  · intro next hp
    apply copyBind (copyIgnore (copyRead original dest kd1))
    intro old _
    have write := copyWrite original dest kd1
      (or_int (and_int old destMask)
        (and_int (or_int (lshr_Int previous (int 64 - ld0)) (shl_Int next ld0)) (not_int destMask)))
    apply copyBind write
    exact fun _ _ _ arrays raw => ⟨arrays, raw, hp⟩

private theorem forwardBodyPost (original : ChunkHeap) (dest src : Nat)
    (kd0 kd1 ks0 ks1 ld0 ls0 : I64) (firstMask lastMask sourceMask : U64)
    (header : MutableVector) (source : original.arrays[src]? = some header)
    (missing :
      header.size.val < ks0.val ∨
        ((kd1 - kd0 == int 0) = false ∧
          ((∃ i ∈ intRange (int 1) (kd1 - kd0 - int 1), header.size.val < (ks0 + i).val) ∨
            (ks1 ≥ ks0 + (kd1 - kd0) ∧ header.size.val < (ks0 + (kd1 - kd0)).val)))) :
    CopyPost original False (bh_forward_body dest src kd0 kd1 ks0 ks1 ld0 ls0 firstMask lastMask sourceMask) := by
  have stepEq (i : I64) (word : U64) :
      (do
        let next ← JuliaLean.base.bitarray.Models1Group15.glueSrcBitChunks src (ks0 + i) ks1 sourceMask ls0
        mutableSet dest (or_int (lshr_Int word (int 64 - ld0)) (shl_Int next ld0)) (kd0 + i)
        pure (.yield next) : BitMutationM (ForInStep U64)) =
      (forwardStep dest src kd0 ks0 ks1 ld0 ls0 sourceMask i word >>= fun next => pure (.yield next)) := by
    simp only [forwardStep, bind_assoc, pure_bind]
  unfold bh_forward_body
  rcases missing with head | ⟨different, inner | tail⟩
  · exact copyBind (copyGlue _ _ _ _ _ (copyReadOutOfBounds original src header source _ head))
      (fun _ h => h.elim)
  · simp only [different, Bool.false_eq_true, ite_false, pure_bind]
    apply copyBind (copyIgnore (copyGlue _ _ _ _ _ (copyRead original src ks0)))
    intro first _
    apply copyBind (copyIgnore (copyRead original dest kd0))
    intro old _
    apply copyBind (copyWrite original dest _ _)
    intro _ _
    simp only [stepEq]
    obtain ⟨i, hi, outside⟩ := inner
    have steps j (_ : j ∈ intRange (int 1) (kd1 - kd0 - int 1)) previous :=
      forwardStepPost dest src kd0 ks0 ks1 ld0 ls0 sourceMask j previous
        (copyIgnore (copyRead original src (ks0 + j)))
    apply copyBind (copyForInMissing original _ first (forwardStep dest src kd0 ks0 ks1 ld0 ls0 sourceMask)
      i hi (fun previous => forwardStepPost dest src kd0 ks0 ks1 ld0 ls0 sourceMask i previous
        (copyReadOutOfBounds original src header source _ outside)) steps)
    exact fun _ h => h.elim
  · simp only [different, Bool.false_eq_true, ite_false, pure_bind]
    apply copyBind (copyIgnore (copyGlue _ _ _ _ _ (copyRead original src ks0)))
    intro first _
    apply copyBind (copyIgnore (copyRead original dest kd0))
    intro old _
    apply copyBind (copyWrite original dest _ _)
    intro _ _
    simp only [stepEq]
    apply copyBind (copyForIn original _ first (forwardStep dest src kd0 ks0 ks1 ld0 ls0 sourceMask)
      (fun j _ previous => forwardStepPost dest src kd0 ks0 ks1 ld0 ls0 sourceMask j previous
        (copyIgnore (copyRead original src (ks0 + j)))))
    intro previous _
    simpa only [forwardTail, frontCopyBindIte, bind_assoc, pure_bind, bind_pure] using
      forwardTailPost dest src kd0 kd1 ks0 ks1 ld0 ls0 lastMask sourceMask previous
        (copyReadOutOfBounds original src header source _ tail.2) (fun h => h tail.1)

private theorem rangeHas (lo hi x : I64) (hlo : lo.val ≤ x.val) (hhi : x.val ≤ hi.val) :
    x ∈ intRange lo hi := by
  refine List.mem_map.mpr ⟨(x.val - lo.val).toNat, List.mem_range.mpr (by omega), ?_⟩
  apply Subtype.ext
  rw [ival_wrap _ (by have := ival_bounds x; omega)]
  omega

private theorem missingForwardRead (kd0 kd1 ks0 ks1 : I64) (size : Int)
    (h0 : 1 ≤ kd0.val) (h1 : kd0.val ≤ kd1.val) (hs : ks0.val = 1)
    (he : ks0.val ≤ ks1.val) (hd : ks1.val - ks0.val ≤ kd1.val - kd0.val)
    (missing : size < ks1.val) :
    size < ks0.val ∨
      ((kd1 - kd0 == int 0) = false ∧
        ((∃ i ∈ intRange (int 1) (kd1 - kd0 - int 1), size < (ks0 + i).val) ∨
          (ks1 ≥ ks0 + (kd1 - kd0) ∧ size < (ks0 + (kd1 - kd0)).val))) := by
  by_cases head : size < ks0.val
  · exact Or.inl head
  have hk := ival_bounds kd1
  have hks := ival_bounds ks1
  have delta : (kd1 - kd0).val = kd1.val - kd0.val := ival_sub _ _ (by omega)
  have upper : (kd1 - kd0 - int 1).val = kd1.val - kd0.val - 1 := by
    rw [ival_sub _ _ (by rw [delta]; change -9223372036854775808 ≤ _ - 1 ∧ _ - 1 ≤ _; omega), delta]
    rfl
  have different : (kd1 - kd0 == int 0) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro eq
    have hz := congrArg Subtype.val eq
    rw [delta] at hz
    change kd1.val - kd0.val = 0 at hz
    omega
  refine Or.inr ⟨different, ?_⟩
  by_cases inside : ks1.val - ks0.val < kd1.val - kd0.val
  · let i := int (ks1.val - ks0.val)
    have iv : i.val = ks1.val - ks0.val := ival_wrap _ (by omega)
    have reached : (ks0 + i).val = ks1.val := by
      rw [ival_add _ _ (by rw [iv]; omega), iv]
      omega
    exact Or.inl ⟨i, rangeHas _ _ _ (by change 1 ≤ i.val; rw [iv]; omega)
      (by rw [upper, iv]; omega), by rwa [reached]⟩
  · have reached : (ks0 + (kd1 - kd0)).val = ks1.val := by
      rw [ival_add _ _ (by rw [delta]; omega), delta]
      omega
    refine Or.inr ⟨?_, by rwa [reached]⟩
    change (ks0 + (kd1 - kd0)).val ≤ ks1.val
    rw [reached]
    exact Int.le_refl _

private theorem copyForwardUnderbacked (original : ChunkHeap) (dest src : Nat)
    (pos count : I64) (distinct : dest ≠ src) (positive : 1 ≤ pos.val)
    (nonempty : 0 < count.val) (fit : pos.val + count.val - 1 ≤ 9223372036854775807)
    (header : MutableVector) (source : original.arrays[src]? = some header)
    (short : 64 * header.size.val < count.val) :
    CopyPost original False
      (JuliaLean.base.bitarray.Models1Group15.copyChunks dest pos src (int 1) count) := by
  have nc : (count == int 0) = false :=
    beq_eq_false_iff_ne.mpr (fun h => by
      have eq := congrArg Subtype.val h
      change count.val = 0 at eq
      omega)
  have noReverse : ¬ (dest = src ∧ pos > int 1) := fun h => distinct h.1
  have hend : (pos + count - int 1).val = pos.val + count.val - 1 :=
    ival_add_sub _ _ _ (by change -9223372036854775808 ≤ _ - 1 ∧ _ - 1 ≤ _; omega)
  have srcEnd : int 1 + count - int 1 = count := by
    apply Subtype.ext
    rw [ival_add_sub _ _ _ (by have := ival_bounds count; change
      -9223372036854775808 ≤ 1 + count.val - 1 ∧ 1 + count.val - 1 ≤ 9223372036854775807; omega)]
    change 1 + count.val - 1 = count.val
    omega
  have d0 := (scalar_chunks_id pos positive).1
  have d1 := (scalar_chunks_id (pos + count - int 1) (by
    change (1 : Int) ≤ (pos + count - int 1).val
    rw [hend]
    omega)).1
  have s1 := (scalar_chunks_id count (by change 1 ≤ count.val; omega)).1
  rw [hend] at d1
  have geometry : (getChunksId pos).1.val ≤ (getChunksId (pos + count - int 1)).1.val ∧
      (getChunksId count).1.val - 1 ≤
        (getChunksId (pos + count - int 1)).1.val - (getChunksId pos).1.val ∧
      header.size.val < (getChunksId count).1.val := by
    rw [d0, d1, s1]
    omega
  simp only [JuliaLean.base.bitarray.Models1Group15.copyChunks, nc,
    Bool.false_eq_true, ite_false, dif_neg noReverse, srcEnd]
  cases dh : getChunksId pos with
  | mk kd0 ld0 =>
    cases df : getChunksId (pos + count - int 1) with
    | mk kd1 ld1 =>
      cases sh : getChunksId (int 1) with
      | mk ks0 ls0 =>
        cases sf : getChunksId count with
        | mk ks1 ls1 =>
          have init : ks0.val = 1 := by
            have eq : (getChunksId (int 1)).1.val = 1 := by decide
            simpa only [sh] using eq
          have dpos : 1 ≤ kd0.val := by simp only [dh] at d0; omega
          have spos : ks0.val ≤ ks1.val := by simp only [sf] at s1; omega
          simp only [dh, df, sf, Prod.fst] at geometry
          have miss := missingForwardRead kd0 kd1 ks0 ks1 header.size.val dpos geometry.1 init
            spos (by rw [init]; exact geometry.2.1) geometry.2.2
          dsimp only
          split
          · rename_i hd
            split
            · simpa only [bh_forward_body, hd, ite_true, pure_bind] using
                forwardBodyPost original dest src kd0 kd1 ks0 ks1 ld0 ls0
                (or_int (not_int (shl_Int u64Max ld0)) (shl_Int u64Max (ld1 + int 1)))
                (shl_Int u64Max (ld1 + int 1))
                (and_int (shl_Int u64Max ls0) (not_int (shl_Int u64Max (ls1 + int 1)))) header source miss
            · simpa only [bh_forward_body, hd, ite_true, pure_bind] using
                forwardBodyPost original dest src kd0 kd1 ks0 ks1 ld0 ls0
                (or_int (not_int (shl_Int u64Max ld0)) (shl_Int u64Max (ld1 + int 1)))
                (shl_Int u64Max (ld1 + int 1)) (shl_Int u64Max ls0) header source miss
          · rename_i hd
            split
            · simpa only [bh_forward_body, hd, Bool.false_eq_true, ite_false, pure_bind] using
                forwardBodyPost original dest src kd0 kd1 ks0 ks1 ld0 ls0
                (not_int (shl_Int u64Max ld0)) (shl_Int u64Max (ld1 + int 1))
                (and_int (shl_Int u64Max ls0) (not_int (shl_Int u64Max (ls1 + int 1)))) header source miss
            · simpa only [bh_forward_body, hd, Bool.false_eq_true, ite_false, pure_bind] using
                forwardBodyPost original dest src kd0 kd1 ks0 ks1 ld0 ls0
                (not_int (shl_Int u64Max ld0)) (shl_Int u64Max (ld1 + int 1))
                (shl_Int u64Max ls0) header source miss

private theorem reverseBlockPost (original : ChunkHeap) (chunks : Nat) (pd ps count : I64) :
    CopyPost original True (bh_copy_block chunks pd ps count) := by
  unfold bh_copy_block
  cases getChunksId pd with
  | mk kd0 ld0 =>
    cases getChunksId (pd + count - int 1) with
    | mk kd1 ld1 =>
      cases getChunksId ps with
      | mk ks0 ls0 =>
        cases getChunksId (ps + count - int 1) with
        | mk ks1 ls1 =>
          dsimp only
          split <;> split
          all_goals
            apply copyBind (copyGlue _ _ _ _ _ (copyIgnore (copyRead original chunks ks0)))
            intro chunk0 _
            apply copyBind (copyIgnore (copyRead original chunks kd0))
            intro dest0 _
            apply copyBind (copyWrite original chunks _ _)
            intro ignored _
            split
            · apply copyBind (copyIgnore (copyRead original chunks kd1))
              intro dest1 _
              exact copyWrite original chunks _ _
            · exact copyPure original ()

private theorem reverseLoopPost (original : ChunkHeap) (chunks : Nat)
    (posD posS count : I64) :
    CopyPost original True (bh_copy_loop chunks posD posS (frontCopyRegisters posD posS count)) := by
  have all : ∀ fuel : Nat, ∀ left : I64, left.val.toNat = fuel →
      CopyPost original True (bh_copy_loop chunks posD posS (frontCopyRegisters posD posS left)) := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro left hleft
      unfold bh_copy_loop
      rw [resizeFrontLoopUnfold]
      by_cases hp : left > int 0
      · let amount := if left < int 64 then left else int 64
        have hamount : 0 < amount.val ∧ amount.val ≤ left.val := by
          dsimp only [amount]
          split
          · exact ⟨hp, Int.le_refl _⟩
          · rename_i h
            change ¬ left.val < 64 at h
            change 0 < (64 : Int) ∧ 64 ≤ left.val
            omega
        have hb := ival_bounds left
        have hsub : (left - amount).val = left.val - amount.val := ival_sub _ _ (by omega)
        have hdec : (left - amount).val.toNat < fuel := by rw [hsub]; omega
        have hnext := ih _ hdec (left - amount) rfl
        simp only [bh_copy_step, frontCopyRegisters, hp, ite_true, bind_assoc, pure_bind]
        apply copyBind (reverseBlockPost original chunks _ _ _)
        intro ignored _
        exact hnext
      · simp only [bh_copy_step, frontCopyRegisters, hp, ite_false, pure_bind]
        exact copyPure original _
  exact all count.val.toNat count rfl

private theorem reversePost (original : ChunkHeap) (chunks : Nat) (posD posS count : I64)
    (order : posS < posD) :
    CopyPost original True
      (JuliaLean.base.bitarray.Models1Group15.copyChunks chunks posD chunks posS count) := by
  by_cases zero : count == int 0
  · simp only [JuliaLean.base.bitarray.Models1Group15.copyChunks, zero, ite_true]
    exact copyPure original ()
  · have ne : (posD == posS) = false :=
      beq_eq_false_iff_ne.mpr (fun eq => (Int.lt_irrefl posS.val) (eq ▸ order))
    have notLt : ¬ posD < posS := fun h => Int.lt_asymm order h
    have branch : True ∧ posD > posS := ⟨trivial, order⟩
    simp only [JuliaLean.base.bitarray.Models1Group15.copyChunks, if_neg zero,
      dif_pos branch, bh_copy_factor chunks posD posS count ne notLt]
    apply copyBind (reverseLoopPost original chunks posD posS count)
    exact fun _ _ => copyPure original ()

theorem append_prepend_underbacked_source_keeps_length : AppendPrependUnderbackedSourceKeepsLength := by
  intro runtime target items B I state hb hi bnonneg ipos sumBound raw bvalid ival capacity short
  have smax : B.len.val + I.len.val ≤ 9223372036854775807 := sumBound
  have fit : -9223372036854775808 ≤ B.len.val + I.len.val ∧
      B.len.val + I.len.val ≤ 9223372036854775807 := by omega
  have sumVal := ival_add B.len I.len fit
  have chunkVal := scalar_num_chunks (B.len + I.len) (by rw [sumVal]; omega)
  have capacityNonwrap : ¬ numBitChunks (B.len + I.len) > int (state.memory.contents B.chunks).length := by
    change ¬ (int (state.memory.contents B.chunks).length).val < (numBitChunks (B.len + I.len)).val
    rw [_root_.JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic2.Group4.packedInt_val _
      (window_length_bound _ _ bvalid), chunkVal, sumVal]
    omega
  obtain ⟨mem, off, size, slots, vs⟩ := validVector_vecAt ival
  have slen : (state.memory.contents I.chunks).length = size.val.toNat := by
    rw [vs.contents, vwWindow_length vs]
  have short' : 64 * size.val < I.len.val := by rw [slen] at short; omega
  have distinct : B.chunks ≠ I.chunks := by
    intro eq
    rw [eq] at capacity
    omega
  have addOne : (B.len + int 1).val = B.len.val + 1 := by
    apply ival_add
    change -9223372036854775808 ≤ B.len.val + 1 ∧ B.len.val + 1 ≤ 9223372036854775807
    omega
  have appendCopy := copyForwardUnderbacked state.memory B.chunks I.chunks (B.len + int 1) I.len
    distinct (by rw [addOne]; omega) ipos (by rw [addOne]; omega) _ vs.1 short'
  have prependCopy := copyForwardUnderbacked state.memory B.chunks I.chunks (int 1) I.len
    distinct (by decide) ipos (by change 1 + I.len.val - 1 ≤ _; omega) _ vs.1 short'
  have copyPost (front : Bool) : CopyPost state.memory False (concatCopy front B I) := by
    cases front
    · simpa only [concatCopy, Bool.false_eq_true, ite_false, pure_bind] using appendCopy
    · simp only [concatCopy, ite_true]
      apply copyBind (p := True)
      · by_cases empty : B.len.val = 0
        · have zero : (B.len == int 0) = true := beq_iff_eq.mpr (Subtype.ext empty)
          simp only [JuliaLean.base.bitarray.Models1Group15.copyChunks, zero, ite_true]
          exact copyPure state.memory ()
        · have shiftOrder : int 1 < int 1 + I.len := by
            have sum : (int 1 + I.len).val = 1 + I.len.val := by
              apply JuliaLean.Proofs.base.array.ival_add
              change -9223372036854775808 ≤ 1 + I.len.val ∧ 1 + I.len.val ≤ 9223372036854775807
              omega
            change 1 < (int 1 + I.len).val
            rw [sum]
            omega
          exact reversePost state.memory B.chunks (int 1 + I.len) (int 1) B.len shiftOrder
      · exact fun _ _ => prependCopy
  have fails (front : Bool) :
      ((concatCopy front B I).run state.memory).1 = .error .bounds := by
    have cert := (copyPost front state.memory rfl raw).2.2
    cases result : ((concatCopy front B I).run state.memory).1 with
    | ok _ => exact False.elim (by simpa only [result] using cert)
    | error error =>
      have h : error = .bounds := by simpa only [result] using cert
      rw [h]
  have one (front : Bool) :
      let result := (if front then JuliaLean.base.bitarray.Models1Group15.prepend runtime target items
        else JuliaLean.base.bitarray.Models1Group15.append runtime target items).run state
      result.1 = .error .bounds ∧
        ∃ updated : BitVector, ObjectContains result.2 target updated ∧
          updated.len.val = B.len.val + I.len.val ∧ updated.chunks = B.chunks ∧
          updated.dims = B.dims ∧ VectorMutationFrame state result.2 target B (int updated.len.val) := by
    dsimp only
    obtain ⟨frame, updated, hu, len, chunks, dims⟩ :=
      append_prepend_no_growth_frame runtime target items B I state hb hi
        (by omega) fit bvalid capacityNonwrap front
    refine ⟨?_, updated, hu, by rw [len, sumVal], chunks, dims, ?_⟩
    · rw [append_prepend_no_growth_run runtime target items B I state hb hi
        (by omega) fit bvalid capacityNonwrap front]
      simp only [fails, Except.map]
    · simpa only [len, rc_int_val] using frame
  intro result membership
  rcases List.mem_cons.mp membership with eq | tail
  · subst result
    exact one false
  · have eq := List.mem_singleton.mp tail
    subst result
    exact one true

end JuliaLean.Proofs.base.bitarray.CopyPushHelpers
