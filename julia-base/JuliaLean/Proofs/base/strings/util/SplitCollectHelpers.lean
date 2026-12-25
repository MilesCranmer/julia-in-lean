import JuliaLean.base.strings.util
import JuliaLean.base.array
import JuliaLean.base.abstractarray
import JuliaLean.base.strings.basic
import JuliaLean.base.strings.substring
import JuliaLean.Proofs.base.int

/-!
# Standalone mutable-array and `reverse!` proof helpers for `stringutil-split-collect`
-/

namespace JuliaLean.Proofs.base.strings.util.SplitCollectHelpers

set_option maxHeartbeats 400000
set_option maxRecDepth 1024

open JuliaLean
open JuliaLean.base.strings.basic (Index)
open JuliaLean.base.strings.util
open JuliaLean.base.array (MutationM MutableMemory MutableVector MemoryLayout MemoryLayoutMetadata
  collectKnownUnknown similarForUnknown mutableAllocate push1361 growend growendInternal
  mutableStorage mutableLength mutableSet mutableGet reverseDims reverseColon reverseBang midpoint
  memoryRead memoryWrite memoryMove mutableVector mutableRef mutableInBounds mutableBounds
  mutableMemoryref mutableFreshMemory memoryUndef arrayUndef1 memorynew allocGenericMemory
  newGenericMemory maxIntVal sizeMulOverflow sizeAddOverflow genericMemorySizeMessage intRange)
open JuliaLean.base.abstractarray (similarTypeVarargs similarFallback)

theorem wrap_i64_val (x : Int) (hlo : -(2 ^ 63) ≤ x) (hhi : x < 2 ^ 63) :
    (JInt.wrap .i64 x).val = x := by
  change wrapInt .i64 x = x
  exact wrapInt_of_inRange .i64 x (by
    simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)

theorem i_zero_val : (JuliaLean.base.array.zero).val = 0 := by decide
theorem i_one_val : (JuliaLean.base.array.one).val = 1 := by decide

theorem i_add_val (a b : Index) (hlo : -(2 ^ 63) ≤ a.val + b.val)
    (hhi : a.val + b.val < 2 ^ 63) : (a + b).val = a.val + b.val :=
  wrap_i64_val (a.val + b.val) hlo hhi

theorem i_sub_val (a b : Index) (hlo : -(2 ^ 63) ≤ a.val - b.val)
    (hhi : a.val - b.val < 2 ^ 63) : (a - b).val = a.val - b.val :=
  wrap_i64_val (a.val - b.val) hlo hhi

theorem one_add_sub_one (i : Index) :
    (JuliaLean.base.array.one + i - JuliaLean.base.array.one).val = i.val := by
  change wrapInt .i64 (wrapInt .i64 (JuliaLean.base.array.one.val + i.val) - JuliaLean.base.array.one.val) = i.val
  rw [JuliaLean.Proofs.base.int.wrapInt_sub_left]
  have heq : JuliaLean.base.array.one.val + i.val - JuliaLean.base.array.one.val = i.val := by omega
  rw [heq, JuliaLean.Proofs.base.int.wrapInt_val]

theorem jint_le_max_right (a b : Index) : b.val ≤ (max a b).val := by
  dsimp only [max, maxOfLe]
  split <;> omega

/-! ### Pure `Index` arithmetic lemmas (isolated from large record contexts) -/

private theorem push_one_sub_one : (JuliaLean.base.array.one - JuliaLean.base.array.one).val = 0 := by
  decide

private theorem push_one_ge_zero : JuliaLean.base.array.one ≥ JuliaLean.base.array.zero := by
  decide

private theorem push_rem_val (slotsLen xsLen : Nat) (len : Index)
    (hlen : len.val = (xsLen : Int)) (hle : xsLen ≤ slotsLen) (hmax : slotsLen < 2 ^ 63) :
    (JInt.wrap .i64 (slotsLen : Int) -
      (JuliaLean.base.array.one - JuliaLean.base.array.one) - len).val =
      (slotsLen : Int) - (xsLen : Int) := by
  have hm : (JInt.wrap .i64 (slotsLen : Int)).val = (slotsLen : Int) :=
    wrap_i64_val _ (by omega) (by omega)
  have h1 : (JInt.wrap .i64 (slotsLen : Int) -
      (JuliaLean.base.array.one - JuliaLean.base.array.one)).val = (slotsLen : Int) := by
    rw [i_sub_val _ _ (by rw [hm, push_one_sub_one]; omega) (by rw [hm, push_one_sub_one]; omega),
      hm, push_one_sub_one]
    exact Int.sub_zero _
  rw [i_sub_val _ _ (by rw [h1, hlen]; omega) (by rw [h1, hlen]; omega), h1, hlen]

private theorem push_not_lt_one (slotsLen xsLen : Nat) (len : Index)
    (hlen : len.val = (xsLen : Int)) (hroom : xsLen < slotsLen) (hmax : slotsLen < 2 ^ 63) :
    ¬ (JInt.wrap .i64 (slotsLen : Int) -
      (JuliaLean.base.array.one - JuliaLean.base.array.one) - len < JuliaLean.base.array.one) := by
  change ¬ ((JInt.wrap .i64 (slotsLen : Int) -
    (JuliaLean.base.array.one - JuliaLean.base.array.one) - len).val < JuliaLean.base.array.one.val)
  rw [push_rem_val slotsLen xsLen len hlen (Nat.le_of_lt hroom) hmax, i_one_val]
  omega

private theorem push_lt_one (slotsLen xsLen : Nat) (len : Index)
    (hlen : len.val = (xsLen : Int)) (hle : xsLen ≤ slotsLen) (hroom : ¬ xsLen < slotsLen)
    (hmax : slotsLen < 2 ^ 63) :
    JInt.wrap .i64 (slotsLen : Int) -
      (JuliaLean.base.array.one - JuliaLean.base.array.one) - len < JuliaLean.base.array.one := by
  change (JInt.wrap .i64 (slotsLen : Int) -
    (JuliaLean.base.array.one - JuliaLean.base.array.one) - len).val < JuliaLean.base.array.one.val
  rw [push_rem_val slotsLen xsLen len hlen hle hmax, i_one_val]
  omega

private theorem push_len_add_one (xsLen : Nat) (len : Index)
    (hlen : len.val = (xsLen : Int)) (hhi : (xsLen : Int) + 1 < 2 ^ 63) :
    (len + JuliaLean.base.array.one).val = (xsLen : Int) + 1 := by
  rw [i_add_val _ _ (by rw [hlen, i_one_val]; omega) (by rw [hlen, i_one_val]; omega),
    hlen, i_one_val]

private theorem push_bad2 (slotsLen : Nat) (hmax : slotsLen < 2 ^ 63) :
    ¬ (JuliaLean.base.array.one - JuliaLean.base.array.one > JInt.wrap .i64 (slotsLen : Int)) := by
  change ¬ ((JInt.wrap .i64 (slotsLen : Int)).val < (JuliaLean.base.array.one - JuliaLean.base.array.one).val)
  rw [wrap_i64_val _ (by omega) (by omega), push_one_sub_one]
  omega

private theorem push_bad3 (slotsLen xsLen : Nat) (len : Index)
    (hlen : len.val = (xsLen : Int)) (hle : xsLen ≤ slotsLen) (hmax : slotsLen < 2 ^ 63) :
    ¬ (len > JInt.wrap .i64 (slotsLen : Int) - (JuliaLean.base.array.one - JuliaLean.base.array.one)) := by
  change ¬ ((JInt.wrap .i64 (slotsLen : Int) - (JuliaLean.base.array.one - JuliaLean.base.array.one)).val < len.val)
  have hm : (JInt.wrap .i64 (slotsLen : Int)).val = (slotsLen : Int) :=
    wrap_i64_val _ (by omega) (by omega)
  have h1 : (JInt.wrap .i64 (slotsLen : Int) -
      (JuliaLean.base.array.one - JuliaLean.base.array.one)).val = (slotsLen : Int) := by
    rw [i_sub_val _ _ (by rw [hm, push_one_sub_one]; omega) (by rw [hm, push_one_sub_one]; omega),
      hm, push_one_sub_one]
    exact Int.sub_zero _
  rw [h1, hlen]
  omega

private theorem push_realloc_arith (xsLen : Nat) (len : Index)
    (hlen : len.val = (xsLen : Int))
    (hof : IntTy.i64.min ≤ len.val + JuliaLean.base.array.one.val ∧
      len.val + JuliaLean.base.array.one.val ≤ IntTy.i64.max) :
    (len + JuliaLean.base.array.one).val = (xsLen : Int) + 1 ∧
    (IntTy.i64.min ≤ (JuliaLean.base.array.one - JuliaLean.base.array.one).val +
        (len + JuliaLean.base.array.one).val ∧
      (JuliaLean.base.array.one - JuliaLean.base.array.one).val +
        (len + JuliaLean.base.array.one).val ≤ IntTy.i64.max) ∧
    ((JuliaLean.base.array.one - JuliaLean.base.array.one) +
      (len + JuliaLean.base.array.one)).val = (xsLen : Int) + 1 ∧
    ¬ (JuliaLean.base.array.one - JuliaLean.base.array.one > len + JuliaLean.base.array.one) := by
  have hhi1 : len.val + JuliaLean.base.array.one.val ≤ 2 ^ 63 - 1 := hof.2
  have hhi : (xsLen : Int) + 1 < 2 ^ 63 := by
    rw [hlen, i_one_val] at hhi1; omega
  have hlen1 : (len + JuliaLean.base.array.one).val = (xsLen : Int) + 1 :=
    push_len_add_one xsLen len hlen hhi
  have hadd2 : IntTy.i64.min ≤ (JuliaLean.base.array.one - JuliaLean.base.array.one).val +
      (len + JuliaLean.base.array.one).val ∧
      (JuliaLean.base.array.one - JuliaLean.base.array.one).val +
        (len + JuliaLean.base.array.one).val ≤ IntTy.i64.max := by
    rw [push_one_sub_one, hlen1]
    exact ⟨by change -(2 ^ 63) ≤ 0 + ((xsLen : Int) + 1); omega,
      by change 0 + ((xsLen : Int) + 1) ≤ 2 ^ 63 - 1; omega⟩
  have hnew : ((JuliaLean.base.array.one - JuliaLean.base.array.one) +
      (len + JuliaLean.base.array.one)).val = (xsLen : Int) + 1 := by
    rw [i_add_val _ _ (by rw [push_one_sub_one, hlen1]; omega) (by rw [push_one_sub_one, hlen1]; omega),
      push_one_sub_one, hlen1, Int.zero_add]
  have hshift : ¬ (JuliaLean.base.array.one - JuliaLean.base.array.one > len + JuliaLean.base.array.one) := by
    change ¬ ((len + JuliaLean.base.array.one).val < (JuliaLean.base.array.one - JuliaLean.base.array.one).val)
    rw [push_one_sub_one, hlen1]; omega
  exact ⟨hlen1, hadd2, hnew, hshift⟩

private theorem push_cap_bounds (xsLen : Nat) (ov newmemlen : Index)
    (hnew : newmemlen.val = (xsLen : Int) + 1) :
    ((max ov newmemlen).val % (2 ^ 64 : Int)).toNat = (max ov newmemlen).val.toNat ∧
    (max ov newmemlen).val.toNat ≠ 0 ∧
    xsLen + 1 ≤ (max ov newmemlen).val.toNat ∧
    (max ov newmemlen).val.toNat < 2 ^ 63 := by
  have hge : newmemlen.val ≤ (max ov newmemlen).val := jint_le_max_right ov newmemlen
  have hpos : 1 ≤ (max ov newmemlen).val := by rw [hnew] at hge; omega
  have hmax : (max ov newmemlen).val < 2 ^ 63 := by
    have h : (max ov newmemlen).val ≤ 2 ^ 63 - 1 := (max ov newmemlen).property.2
    omega
  have hmod : ((max ov newmemlen).val % (2 ^ 64 : Int)).toNat = (max ov newmemlen).val.toNat := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have hxsLe : xsLen + 1 ≤ (max ov newmemlen).val.toNat := by rw [hnew] at hge; omega
  exact ⟨hmod, by omega, hxsLe, by omega⟩

/-! ### Monad run lemmas -/

theorem mutation_pure_run {α β : Type} (a : β) (s : MutableMemory α) :
    (pure a : MutationM α β).run.run s = (Except.ok a, s) := rfl

theorem mutation_throw_run {α β : Type} (e : JuliaLean.base.array.Error)
    (s : MutableMemory α) :
    (throw e : MutationM α β).run.run s = (Except.error e, s) := rfl

theorem mutation_get_run {α : Type} (s : MutableMemory α) :
    (get : MutationM α (MutableMemory α)).run.run s = (Except.ok s, s) := rfl

theorem mutation_bind_run {α β γ : Type} (m : MutationM α β) (f : β → MutationM α γ)
    (s : MutableMemory α) :
    (m >>= f).run.run s =
      match m.run.run s with
      | (Except.error e, s') => (Except.error e, s')
      | (Except.ok a, s') => (f a).run.run s' := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind, StateT.run, ExceptT.run]
  cases m s with
  | mk r s' =>
    cases r <;> rfl

theorem splitM_pure_run {S E β : Type} (a : β)
    (s : MutableMemory (JuliaLean.base.strings.substring.SubString S)) :
    (pure a : SplitM S E β).run.run s = some (Except.ok a, s) := rfl

theorem splitM_bind_run {S E β γ : Type} (m : SplitM S E β) (f : β → SplitM S E γ)
    (s : MutableMemory (JuliaLean.base.strings.substring.SubString S)) :
    (m >>= f).run.run s =
      match m.run.run s with
      | none => none
      | some (Except.error e, s') => some (Except.error e, s')
      | some (Except.ok a, s') => (f a).run.run s' := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind, StateT.run,
    ExceptT.run, Option.bind]
  cases m s with
  | none => rfl
  | some p =>
    rcases p with ⟨r, s'⟩
    cases r <;> rfl

theorem liftPartial_run {S E β : Type} (r : Option (Except E β))
    (s : MutableMemory (JuliaLean.base.strings.substring.SubString S)) :
    (liftPartial r : SplitM S E β).run.run s = r.map (·, s) := rfl

theorem liftMutation_run {S E β : Type} (liftA : JuliaLean.base.array.Error → E)
    (act : MutationM (JuliaLean.base.strings.substring.SubString S) β)
    (s : MutableMemory (JuliaLean.base.strings.substring.SubString S)) :
    (liftMutation liftA act : SplitM S E β).run.run s =
      some ((act.run.run s).1.mapError liftA, (act.run.run s).2) := rfl

theorem memoryRead_run {α : Type} (s : MutableMemory α) (mem : Nat) (slots : List (Option α))
    (hm : s.memories[mem]? = some slots) :
    (memoryRead mem).run.run s = (Except.ok slots, s) := by
  unfold memoryRead
  simp only [mutation_bind_run, mutation_get_run, hm, mutation_pure_run]

theorem mutableVector_run {α : Type} (s : MutableMemory α) (handle : Nat) (v : MutableVector)
    (ha : s.arrays[handle]? = some v) :
    (mutableVector handle).run.run s = (Except.ok v, s) := by
  unfold mutableVector
  simp only [mutation_bind_run, mutation_get_run, ha, mutation_pure_run]

theorem mutableLength_run {α : Type} (s : MutableMemory α) (handle : Nat) (v : MutableVector)
    (ha : s.arrays[handle]? = some v) :
    (mutableLength handle).run.run s = (Except.ok v.size, s) := by
  unfold mutableLength
  simp only [mutation_bind_run, mutableVector_run s handle v ha, mutation_pure_run]

theorem mutableRef_run {α : Type} (s : MutableMemory α) (handle : Nat) (v : MutableVector)
    (ha : s.arrays[handle]? = some v) :
    (mutableRef handle).run.run s = (Except.ok v.reference, s) := by
  unfold mutableRef
  simp only [mutation_bind_run, mutableVector_run s handle v ha, mutation_pure_run]

theorem mutableStorage_ref_run {α : Type} (layout : MemoryLayoutMetadata)
    (s : MutableMemory α) (handle : Nat) (v : MutableVector)
    (ha : s.arrays[handle]? = some v) :
    ((mutableStorage (α := α) layout).ref handle).run.run s = (Except.ok v.reference, s) :=
  mutableRef_run s handle v ha

theorem mutableStorage_length_run {α : Type} (layout : MemoryLayoutMetadata)
    (s : MutableMemory α) (handle : Nat) (v : MutableVector)
    (ha : s.arrays[handle]? = some v) :
    ((mutableStorage (α := α) layout).length handle).run.run s = (Except.ok v.size, s) :=
  mutableLength_run s handle v ha

theorem mutableStorage_memLength_run {α : Type} (layout : MemoryLayoutMetadata)
    (s : MutableMemory α) (mem : Nat) (slots : List (Option α))
    (hm : s.memories[mem]? = some slots) :
    ((mutableStorage (α := α) layout).memLength mem).run.run s =
      (Except.ok (JInt.wrap .i64 (slots.length : Int)), s) := by
  dsimp only [mutableStorage]
  simp only [mutation_bind_run, memoryRead_run s mem slots hm, mutation_pure_run]

theorem mutableStorage_setSize_run {α : Type} (layout : MemoryLayoutMetadata)
    (s : MutableMemory α) (handle : Nat) (v : MutableVector) (n : Index)
    (ha : s.arrays[handle]? = some v) :
    ((mutableStorage (α := α) layout).setSize handle n).run.run s =
      (Except.ok (), { s with arrays := s.arrays.set handle { v with size := n } }) := by
  dsimp only [mutableStorage]
  simp only [mutation_bind_run, mutableVector_run s handle v ha]
  rfl

theorem mutableStorage_setRef_run {α : Type} (layout : MemoryLayoutMetadata)
    (s : MutableMemory α) (handle : Nat) (v : MutableVector) (ref : Nat × Index)
    (ha : s.arrays[handle]? = some v) :
    ((mutableStorage (α := α) layout).setRef handle ref).run.run s =
      (Except.ok (), { s with arrays := s.arrays.set handle { v with reference := ref } }) := by
  dsimp only [mutableStorage]
  simp only [mutation_bind_run, mutableVector_run s handle v ha]
  rfl

def FreshVec {α : Type} (s : MutableMemory α) (handle : Nat) (xs : List α) : Prop :=
  ∃ (m : Nat) (len : Index) (slots : List (Option α)),
    s.arrays[handle]? = some ⟨(m, JuliaLean.base.array.one), len⟩ ∧
    s.memories[m]? = some slots ∧
    len.val = (xs.length : Int) ∧
    xs.length ≤ slots.length ∧
    slots.length < 2 ^ 63 ∧
    slots.take xs.length = xs.map some

theorem freshVec_contents {α : Type} {s : MutableMemory α} {handle : Nat} {xs : List α}
    (hv : FreshVec s handle xs) : s.contents handle = xs.map some := by
  obtain ⟨m, len, slots, ha, hm, hlen, _, _, htake⟩ := hv
  unfold MutableMemory.contents
  rw [ha]
  dsimp only
  rw [hm]
  simp only [Option.getD_some, i_one_val, Int.sub_self, Int.toNat_zero, List.drop_zero,
    hlen, Int.toNat_natCast, htake]

theorem mutableAllocate_zero_fresh {α : Type} (l : MemoryLayout) (s : MutableMemory α) :
    ∃ handle s',
      (mutableAllocate (some l) 0 JuliaLean.base.array.zero).run.run s = (Except.ok handle, s') ∧
      FreshVec s' handle [] := by
  have hz : ((JuliaLean.base.array.zero).val % (2 ^ 64 : Int)).toNat = 0 := by decide
  refine ⟨s.arrays.length,
    { memories := s.memories ++ [[]],
      arrays := s.arrays ++ [⟨(s.memories.length, JuliaLean.base.array.one), JuliaLean.base.array.zero⟩] },
    ?_, ?_⟩
  · unfold mutableAllocate arrayUndef1 memoryUndef memorynew allocGenericMemory mutableFreshMemory
    simp only [hz, ite_true, List.replicate_zero, mutation_bind_run, mutation_pure_run]
    rfl
  · refine ⟨s.memories.length, JuliaLean.base.array.zero, [], ?_, ?_,
        by simp [i_zero_val], Nat.le_refl 0, by simp, by simp⟩
    · simp [List.getElem?_append_right]
    · simp [List.getElem?_append_right]

theorem memoryWrite_run {α : Type} (s : MutableMemory α) (mem : Nat) (slots : List (Option α))
    (i : Index) (x : Option α) (hm : s.memories[mem]? = some slots)
    (hi1 : 1 ≤ i.val) (hi2 : i.val ≤ (slots.length : Int)) :
    (memoryWrite mem i x).run.run s =
      (Except.ok (), { s with memories := s.memories.set mem (slots.set (i.val - 1).toNat x) }) := by
  unfold memoryWrite
  have hdec : decide (1 ≤ i.val ∧ i.val ≤ (slots.length : Int)) = true :=
    decide_eq_true ⟨hi1, hi2⟩
  simp only [mutation_bind_run, memoryRead_run s mem slots hm, hdec,
    Bool.not_true, Bool.false_eq_true, ite_false, mutation_pure_run]
  rfl

private theorem list_set_take_drop_step {α : Type} (buf : List α) (v : α) (vs : List α) (start : Nat)
    (hlen : start + (v :: vs).length ≤ buf.length) :
    (buf.set start v).take (start + 1) ++ vs ++ (buf.set start v).drop (start + 1 + vs.length) =
      buf.take start ++ (v :: vs) ++ buf.drop (start + (v :: vs).length) := by
  have hstartLt : start < buf.length := by simp at hlen; omega
  have htake' : (buf.set start v).take (start + 1) = buf.take start ++ [v] := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < start + 1
    · by_cases hjs : j < start
      · rw [List.getElem?_take_of_lt hj, List.getElem?_set_ne (by omega),
          List.getElem?_append_left (by simp [List.length_take]; omega),
          List.getElem?_take_of_lt hjs]
      · have hjeq : j = start := by omega
        rw [List.getElem?_take_of_lt hj, hjeq, List.getElem?_set_self hstartLt,
          List.getElem?_append_right (by simp [List.length_take]; omega)]
        simp [List.length_take, Nat.min_eq_left (by omega : start ≤ buf.length)]
    · rw [List.getElem?_eq_none (by simp [List.length_take]; omega),
        List.getElem?_eq_none (by simp [List.length_take]; omega)]
  have hdrop' : (buf.set start v).drop (start + 1 + vs.length) = buf.drop (start + (v :: vs).length) := by
    have heq : start + 1 + vs.length = start + (v :: vs).length := by simp; omega
    rw [heq]
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_drop, List.getElem?_drop, List.getElem?_set_ne (by simp; omega)]
  rw [htake', hdrop']
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem memoryMove_zipIdx_run {α : Type} (dest : Nat) :
    ∀ (vs : List (Option α)) (start : Nat) (buf : List (Option α)) (s : MutableMemory α),
      s.memories[dest]? = some buf →
      start + vs.length ≤ buf.length →
      buf.length < 2 ^ 63 →
      (forIn (vs.zipIdx start) PUnit.unit
        (fun (p : Option α × Nat) (_ : PUnit) =>
          (match p with
          | (x, k) => do
              memoryWrite dest (JuliaLean.base.array.one + JInt.wrap .i64 (k : Int)) x
              pure (ForInStep.yield PUnit.unit) : MutationM α (ForInStep PUnit)))).run.run s =
        (Except.ok PUnit.unit,
          { s with memories := s.memories.set dest (buf.take start ++ vs ++ buf.drop (start + vs.length)) })
  | [], start, buf, s, hm, hlen, hmax => by
    simp only [List.zipIdx_nil, List.forIn_nil, List.length_nil, Nat.add_zero, List.append_nil,
      List.take_append_drop]
    have hset : s.memories.set dest buf = s.memories := by
      apply List.ext_getElem?
      intro j
      by_cases hj : j = dest
      · have hlt : dest < s.memories.length := (List.getElem?_eq_some_iff.mp hm).1
        rw [hj, List.getElem?_set_self hlt, hm]
      · rw [List.getElem?_set_ne (Ne.symm hj)]
    rw [hset]
    rfl
  | v :: vs, start, buf, s, hm, hlen, hmax => by
    simp only [List.zipIdx_cons, List.forIn_cons, mutation_bind_run]
    have hkVal : (JInt.wrap .i64 (start : Int)).val = (start : Int) :=
      wrap_i64_val (start : Int) (by omega) (by simp at hlen; omega)
    have hiVal : (JuliaLean.base.array.one + JInt.wrap .i64 (start : Int)).val = 1 + (start : Int) := by
      rw [i_add_val _ _ (by rw [i_one_val, hkVal]; omega) (by rw [i_one_val, hkVal]; simp at hlen; omega),
        i_one_val, hkVal]
    have hmw := memoryWrite_run s dest buf (JuliaLean.base.array.one + JInt.wrap .i64 (start : Int)) v
      hm (by rw [hiVal]; omega) (by rw [hiVal]; simp at hlen; omega)
    have hidx : ((JuliaLean.base.array.one + JInt.wrap .i64 (start : Int)).val - 1).toNat = start := by
      rw [hiVal]; omega
    rw [hidx] at hmw
    rw [hmw]
    simp only [mutation_pure_run]
    have hdestLt : dest < s.memories.length := (List.getElem?_eq_some_iff.mp hm).1
    let buf' := buf.set start v
    have hm' : ({ s with memories := s.memories.set dest buf' }).memories[dest]? = some buf' := by
      simp [List.getElem?_set_self hdestLt]
    have hbuf'Len : buf'.length = buf.length := List.length_set
    have hrec := memoryMove_zipIdx_run dest vs (start + 1) buf'
      { s with memories := s.memories.set dest buf' } hm'
      (by rw [hbuf'Len]; simp at hlen; omega) (by rw [hbuf'Len]; exact hmax)
    rw [hrec]
    simp only [List.set_set, buf', list_set_take_drop_step buf v vs start hlen]

theorem memoryMove_fresh {α : Type} (s : MutableMemory α) (m m' : Nat)
    (slots : List (Option α)) (xs : List α) (cap : Nat) (len : Index)
    (hm : s.memories[m]? = some slots)
    (hm' : s.memories[m']? = some (List.replicate cap none))
    (hlen : len.val = (xs.length : Int))
    (hxs : xs.length ≤ slots.length) (hcap : xs.length ≤ cap) (hcapMax : cap < 2 ^ 63)
    (htake : slots.take xs.length = xs.map some) :
    (memoryMove m' JuliaLean.base.array.one m JuliaLean.base.array.one len).run.run s =
      (Except.ok (),
        { s with memories := s.memories.set m' (xs.map some ++ (List.replicate cap none).drop xs.length) }) := by
  unfold memoryMove
  have hcond : 0 ≤ len.val ∧ 1 ≤ JuliaLean.base.array.one.val ∧
      JuliaLean.base.array.one.val - 1 + len.val ≤ ((List.replicate cap none : List (Option α)).length : Int) ∧
      1 ≤ JuliaLean.base.array.one.val ∧
      JuliaLean.base.array.one.val - 1 + len.val ≤ (slots.length : Int) := by
    simp only [List.length_replicate, i_one_val, hlen]; omega
  have hdec := decide_eq_true hcond
  simp only [mutation_bind_run, memoryRead_run s m slots hm,
    memoryRead_run s m' (List.replicate cap none) hm',
    hdec, Bool.not_true, Bool.false_eq_true, ite_false, mutation_pure_run]
  simp only [i_one_val, Int.sub_self, Int.toNat_zero, List.drop_zero, hlen, Int.toNat_natCast, htake]
  have hrun := memoryMove_zipIdx_run m' (xs.map some) 0 (List.replicate cap none) s hm'
    (by simp [hcap]) (by simp [hcapMax])
  simp only [List.take_zero, List.nil_append, Nat.zero_add, List.length_map] at hrun
  simp only [hrun]

theorem mutableSet_fresh {α : Type} (s : MutableMemory α) (handle m : Nat)
    (len : Index) (slots : List (Option α)) (x : α) (i : Index)
    (ha : s.arrays[handle]? = some ⟨(m, JuliaLean.base.array.one), len⟩)
    (hm : s.memories[m]? = some slots)
    (hi1 : 1 ≤ i.val) (hi2 : i.val ≤ len.val) (hlen : len.val ≤ (slots.length : Int)) :
    (mutableSet handle x i).run.run s =
      (Except.ok (), { s with memories := s.memories.set m (slots.set (i.val - 1).toNat (some x)) }) := by
  have hiIn : JuliaLean.base.array.one ≤ i ∧ i ≤ len := by
    change JuliaLean.base.array.one.val ≤ i.val ∧ i.val ≤ len.val
    rw [i_one_val]; exact ⟨hi1, hi2⟩
  have hdec : decide (JuliaLean.base.array.one ≤ i ∧ i ≤ len) = true := decide_eq_true hiIn
  have hshift : (JuliaLean.base.array.one + i - JuliaLean.base.array.one).val = i.val :=
    one_add_sub_one i
  have hmw := memoryWrite_run s m slots (JuliaLean.base.array.one + i - JuliaLean.base.array.one)
    (some x) hm (by rw [hshift]; exact hi1) (by rw [hshift]; exact Int.le_trans hi2 hlen)
  rw [hshift] at hmw
  unfold mutableSet JuliaLean.base.array.setindexTyped mutableBounds mutableInBounds mutableMemoryref
  simp only [mutation_bind_run, mutation_pure_run, mutableLength_run s handle _ ha,
    hdec, Bool.not_true, Bool.false_eq_true, ite_false,
    mutableRef_run s handle _ ha, hmw]

theorem mutableGet_fresh {α : Type} (s : MutableMemory α) (handle m : Nat)
    (len : Index) (slots : List (Option α)) (i : Index) (v : α)
    (ha : s.arrays[handle]? = some ⟨(m, JuliaLean.base.array.one), len⟩)
    (hm : s.memories[m]? = some slots)
    (hi1 : 1 ≤ i.val) (hi2 : i.val ≤ len.val)
    (hslot : slots[(i.val - 1).toNat]? = some (some v)) :
    (mutableGet handle i).run.run s = (Except.ok v, s) := by
  unfold mutableGet
  have hdec : decide (1 ≤ i.val ∧ i ≤ len) = true := decide_eq_true ⟨hi1, hi2⟩
  have hidx : (JuliaLean.base.array.one.val + i.val - 2).toNat = (i.val - 1).toNat := by
    rw [i_one_val]; omega
  simp only [mutation_bind_run, mutableVector_run s handle _ ha,
    hdec, Bool.not_true, Bool.false_eq_true, ite_false, mutation_pure_run,
    memoryRead_run s m slots hm, hidx, hslot]

private theorem take_set_append {α : Type} (slots : List (Option α)) (xs : List α) (x : α)
    (hroom : xs.length < slots.length) (htake : slots.take xs.length = xs.map some) :
    (slots.set xs.length (some x)).take (xs ++ [x]).length = (xs ++ [x]).map some := by
  simp only [List.length_append, List.length_singleton]
  apply List.ext_getElem?
  intro j
  by_cases hj : j < xs.length + 1
  · by_cases hjx : j < xs.length
    · rw [List.getElem?_take_of_lt hj, List.getElem?_set_ne (by omega)]
      have hprev := congrArg (fun l => l[j]?) htake
      rw [List.getElem?_take_of_lt hjx] at hprev
      rw [hprev, List.map_append, List.getElem?_append_left (by simp; omega)]
    · have hjeq : j = xs.length := by omega
      rw [List.getElem?_take_of_lt hj, hjeq, List.getElem?_set_self hroom,
        List.map_append, List.getElem?_append_right (by simp)]
      simp
  · rw [List.getElem?_eq_none (by simp [List.length_take]; omega),
      List.getElem?_eq_none (by simp; omega)]

private theorem mutablePush_inPlace {α : Type} (layout : MemoryLayoutMetadata)
    (s : MutableMemory α) (handle m : Nat) (len : Index) (slots : List (Option α))
    (xs : List α) (x : α)
    (ha : s.arrays[handle]? = some ⟨(m, JuliaLean.base.array.one), len⟩)
    (hm : s.memories[m]? = some slots)
    (hlen : len.val = (xs.length : Int))
    (hroom : xs.length < slots.length) (hmax : slots.length < 2 ^ 63)
    (htake : slots.take xs.length = xs.map some) :
    ∃ s',
      (JuliaLean.base.array.push (fun _ => true) id pure
        (push1361 (growend (mutableStorage layout) pure (growendInternal (mutableStorage layout)))
          mutableLength mutableSet) handle x).run.run s = (Except.ok handle, s') ∧
      FreshVec s' handle (xs ++ [x]) := by
  have hhandleLt : handle < s.arrays.length := (List.getElem?_eq_some_iff.mp ha).1
  have hmLt : m < s.memories.length := (List.getElem?_eq_some_iff.mp hm).1
  have hnotlt := push_not_lt_one slots.length xs.length len hlen hroom hmax
  have hlen1 := push_len_add_one xs.length len hlen (Int.ofNat_lt.mpr (Nat.lt_of_le_of_lt hroom hmax))
  let s1 : MutableMemory α :=
    { s with arrays := s.arrays.set handle ⟨(m, JuliaLean.base.array.one), len + JuliaLean.base.array.one⟩ }
  have hmemProj : (mutableStorage (α := α) layout).memory (m, JuliaLean.base.array.one) = m := rfl
  have hoffProj : (mutableStorage (α := α) layout).offset (m, JuliaLean.base.array.one) = JuliaLean.base.array.one := rfl
  have hgrow : (growend (mutableStorage layout) pure (growendInternal (mutableStorage layout))
      handle JuliaLean.base.array.one).run.run s = (Except.ok (), s1) := by
    unfold growend
    simp only [mutation_bind_run, mutation_pure_run, push_one_ge_zero, decide_true, Bool.not_true,
      Bool.false_eq_true, ite_false, mutableStorage_ref_run layout s handle _ ha,
      mutableStorage_length_run layout s handle _ ha, hmemProj, hoffProj,
      mutableStorage_memLength_run layout s m slots hm, hnotlt]
    exact mutableStorage_setSize_run layout s handle _ (len + JuliaLean.base.array.one) ha
  have ha1 : s1.arrays[handle]? = some ⟨(m, JuliaLean.base.array.one), len + JuliaLean.base.array.one⟩ := by
    simp [s1, List.getElem?_set_self hhandleLt]
  have hm1 : s1.memories[m]? = some slots := hm
  have hlen1Pos : 1 ≤ (len + JuliaLean.base.array.one).val := by
    rw [hlen1]; exact Int.le_add_of_nonneg_left (Int.natCast_nonneg _)
  have hlen1Le : (len + JuliaLean.base.array.one).val ≤ (slots.length : Int) := by
    rw [hlen1]; exact Int.ofNat_le.mpr hroom
  have hset1 := mutableSet_fresh s1 handle m (len + JuliaLean.base.array.one) slots x
    (len + JuliaLean.base.array.one) ha1 hm1 hlen1Pos (Int.le_refl _) hlen1Le
  have hidx : ((len + JuliaLean.base.array.one).val - 1).toNat = xs.length := by
    rw [hlen1, Int.add_sub_cancel, Int.toNat_natCast]
  rw [hidx] at hset1
  let s2 : MutableMemory α := { s1 with memories := s1.memories.set m (slots.set xs.length (some x)) }
  refine ⟨s2, ?_, ?_⟩
  · unfold JuliaLean.base.array.push push1361
    simp only [ite_true, id_eq, mutation_bind_run, mutation_pure_run, hgrow,
      mutableLength_run s1 handle _ ha1, hset1]
    rfl
  · refine ⟨m, len + JuliaLean.base.array.one, slots.set xs.length (some x), ha1, ?_,
      by simp only [List.length_append, List.length_singleton, Int.natCast_add, Int.natCast_one, hlen1],
      by simp only [List.length_append, List.length_singleton, List.length_set]; exact hroom,
      by simp only [List.length_set]; exact hmax,
      take_set_append slots xs x hroom htake⟩
    simp [s2, s1, List.getElem?_set_self hmLt]

private theorem mutablePush_realloc {α : Type} (layout : MemoryLayoutMetadata) (l : MemoryLayout)
    (halloc : layout.allocation = some l)
    (s : MutableMemory α) (handle m : Nat) (len : Index) (slots : List (Option α))
    (xs : List α) (x : α)
    (ha : s.arrays[handle]? = some ⟨(m, JuliaLean.base.array.one), len⟩)
    (hm : s.memories[m]? = some slots)
    (hlen : len.val = (xs.length : Int))
    (hle : xs.length ≤ slots.length) (hroom : ¬ xs.length < slots.length)
    (hmax : slots.length < 2 ^ 63)
    (htake : slots.take xs.length = xs.map some) :
    (∃ s',
      (JuliaLean.base.array.push (fun _ => true) id pure
        (push1361 (growend (mutableStorage layout) pure (growendInternal (mutableStorage layout)))
          mutableLength mutableSet) handle x).run.run s = (Except.ok handle, s') ∧
      FreshVec s' handle (xs ++ [x])) ∨
    (∃ e s',
      (e = JuliaLean.base.array.Error.argument genericMemorySizeMessage ∨
        e = JuliaLean.base.array.Error.overflow) ∧
      (JuliaLean.base.array.push (fun _ => true) id pure
        (push1361 (growend (mutableStorage layout) pure (growendInternal (mutableStorage layout)))
          mutableLength mutableSet) handle x).run.run s = (Except.error e, s')) := by
  have hhandleLt : handle < s.arrays.length := (List.getElem?_eq_some_iff.mp ha).1
  have hmLt : m < s.memories.length := (List.getElem?_eq_some_iff.mp hm).1
  have hneed := push_lt_one slots.length xs.length len hlen hle hroom hmax
  have hmemProj : (mutableStorage (α := α) layout).memory (m, JuliaLean.base.array.one) = m := rfl
  have hoffProj : (mutableStorage (α := α) layout).offset (m, JuliaLean.base.array.one) = JuliaLean.base.array.one := rfl
  by_cases hof : IntTy.i64.min ≤ len.val + JuliaLean.base.array.one.val ∧
      len.val + JuliaLean.base.array.one.val ≤ IntTy.i64.max
  · obtain ⟨hlen1, hadd2Ok, hnewmemlenVal, hshiftFalse⟩ := push_realloc_arith xs.length len hlen hof
    have hbad1 : ¬ (JuliaLean.base.array.one < JuliaLean.base.array.one) := by decide
    have hbad2 := push_bad2 slots.length hmax
    have hbad3 := push_bad3 slots.length xs.length len hlen hle hmax
    let newmemlen := (JuliaLean.base.array.one - JuliaLean.base.array.one) +
      (len + JuliaLean.base.array.one)
    obtain ⟨ov, hov⟩ : ∃ ov : Index,
        ((mutableStorage (α := α) layout).overallocation
          (JInt.wrap .i64 (slots.length : Int))).run.run s = (Except.ok ov, s) := ⟨_, rfl⟩
    obtain ⟨hnelMod, hnelNe0, hxsCap, hcapMaxNat⟩ :=
      push_cap_bounds xs.length ov newmemlen hnewmemlenVal
    let cap := (max ov newmemlen).val.toNat
    let elsz := if l.isboxed then 8 else l.size
    let r1 := sizeMulOverflow cap elsz
    let r2 := if l.isunion then
        let r := sizeAddOverflow cap r1.1
        (r.1, r1.2 || r.2)
      else r1
    have hca1 : ((mutableStorage (α := α) layout).checkedAdd len JuliaLean.base.array.one).run.run s =
        (Except.ok (len + JuliaLean.base.array.one), s) := by
      dsimp only [mutableStorage]; simp only [hof, ite_true]; rfl
    have hca2 : ((mutableStorage (α := α) layout).checkedAdd
        (JuliaLean.base.array.one - JuliaLean.base.array.one) (len + JuliaLean.base.array.one)).run.run s =
        (Except.ok newmemlen, s) := by
      dsimp only [mutableStorage]; simp only [hadd2Ok, ite_true]; rfl
    have hdiv4 : ((mutableStorage (α := α) layout).divide (len + JuliaLean.base.array.one)
        (JInt.wrap .i64 4)).run.run s =
        (Except.ok (JInt.wrap .i64 ((len + JuliaLean.base.array.one).val.tdiv 4)), s) := by
      dsimp only [mutableStorage]
      have h4ne : ¬ ((JInt.wrap .i64 4).val = 0) := by decide
      simp only [h4ne, ite_false]; rfl
    by_cases hszFail : (decide (cap ≥ maxIntVal - 1) ||
        decide (r2.1 ≥ maxIntVal - 1) || r2.2) = true
    · right
      refine ⟨JuliaLean.base.array.Error.argument genericMemorySizeMessage, s, Or.inl rfl, ?_⟩
      have hallocErr : ((mutableStorage (α := α) layout).allocate m (max ov newmemlen)).run.run s =
          (Except.error (JuliaLean.base.array.Error.argument genericMemorySizeMessage), s) := by
        dsimp only [mutableStorage]
        unfold memoryUndef memorynew allocGenericMemory newGenericMemory
        simp only [halloc, hnelMod, hnelNe0, ite_false]
        change (if (decide (cap ≥ maxIntVal - 1) ||
            decide (r2.1 ≥ maxIntVal - 1) || r2.2) = true
          then throw (JuliaLean.base.array.Error.argument genericMemorySizeMessage)
          else mutableFreshMemory cap).run.run s = _
        simp only [hszFail, ite_true]
        rfl
      have hgiErr : (growendInternal (mutableStorage layout) handle JuliaLean.base.array.one len).run.run s =
          (Except.error (JuliaLean.base.array.Error.argument genericMemorySizeMessage), s) := by
        unfold growendInternal
        simp only [mutation_bind_run, mutation_pure_run,
          mutableStorage_ref_run layout s handle _ ha, hmemProj, hoffProj,
          mutableStorage_memLength_run layout s m slots hm, hca1,
          hbad1, hbad2, hbad3, hshiftFalse, decide_false, Bool.or_self,
          Bool.false_and, Bool.false_eq_true, ite_false, hca2, hdiv4, hov, hallocErr]
      unfold JuliaLean.base.array.push push1361 growend
      simp only [ite_true, id_eq, mutation_bind_run, mutation_pure_run, push_one_ge_zero, decide_true,
        Bool.not_true, Bool.false_eq_true, ite_false,
        mutableStorage_ref_run layout s handle _ ha,
        mutableStorage_length_run layout s handle _ ha, hmemProj, hoffProj,
        mutableStorage_memLength_run layout s m slots hm, hneed, hgiErr]
    · left
      let m' := s.memories.length
      let sAlloc : MutableMemory α := { s with memories := s.memories ++ [List.replicate cap none] }
      have hallocOk : ((mutableStorage (α := α) layout).allocate m (max ov newmemlen)).run.run s =
          (Except.ok m', sAlloc) := by
        dsimp only [mutableStorage]
        unfold memoryUndef memorynew allocGenericMemory newGenericMemory
        simp only [halloc, hnelMod, hnelNe0, ite_false]
        change (if (decide (cap ≥ maxIntVal - 1) ||
            decide (r2.1 ≥ maxIntVal - 1) || r2.2) = true
          then throw (JuliaLean.base.array.Error.argument genericMemorySizeMessage)
          else mutableFreshMemory cap).run.run s = _
        simp only [hszFail, ite_false]
        rfl
      have hmAlloc : sAlloc.memories[m]? = some slots := by
        simp [sAlloc, List.getElem?_append_left hmLt, hm]
      have hm'Alloc : sAlloc.memories[m']? = some (List.replicate cap none) := by
        simp [sAlloc, m', List.getElem?_append_right]
      let copiedSlots := xs.map some ++ (List.replicate cap none).drop xs.length
      let sCopied : MutableMemory α := { sAlloc with memories := sAlloc.memories.set m' copiedSlots }
      have hmove := memoryMove_fresh sAlloc m m' slots xs cap len hmAlloc hm'Alloc hlen hle
        (Nat.le_of_succ_le hxsCap) hcapMaxNat htake
      have hneqMem : (m' == m) = false :=
        beq_false_of_ne (Nat.ne_of_gt hmLt)
      let sRef : MutableMemory α :=
        { sCopied with arrays := sCopied.arrays.set handle ⟨(m', JuliaLean.base.array.one), len⟩ }
      have hmemrefProj : ((mutableStorage (α := α) layout).memoryref m' JuliaLean.base.array.one).run.run sAlloc =
          (Except.ok (m', JuliaLean.base.array.one), sAlloc) := rfl
      have hcopyProj : ((mutableStorage (α := α) layout).copyRef (m', JuliaLean.base.array.one)
          (m, JuliaLean.base.array.one) len).run.run sAlloc = (Except.ok (), sCopied) := hmove
      have hsameMemProj : (mutableStorage (α := α) layout).sameMem m' m = false := hneqMem
      have hsameRefProj : (mutableStorage (α := α) layout).sameRef (m, JuliaLean.base.array.one)
          (m, JuliaLean.base.array.one) = true := beq_self_eq_true _
      have haCopied : sCopied.arrays[handle]? = some ⟨(m, JuliaLean.base.array.one), len⟩ := ha
      have hgiOk : (growendInternal (mutableStorage layout) handle JuliaLean.base.array.one len).run.run s =
          (Except.ok (), sRef) := by
        unfold growendInternal
        simp only [mutation_bind_run, mutation_pure_run,
          mutableStorage_ref_run layout s handle _ ha, hmemProj, hoffProj,
          mutableStorage_memLength_run layout s m slots hm, hca1,
          hbad1, hbad2, hbad3, hshiftFalse, decide_false, Bool.or_self,
          Bool.false_and, Bool.false_eq_true, ite_false, hca2, hdiv4, hov, hallocOk,
          hmemrefProj, hcopyProj, hsameMemProj,
          mutableStorage_ref_run layout sCopied handle _ haCopied,
          hsameRefProj, Bool.not_true]
        exact mutableStorage_setRef_run layout sCopied handle _ (m', JuliaLean.base.array.one) haCopied
      let sSized : MutableMemory α :=
        { sRef with arrays := sRef.arrays.set handle ⟨(m', JuliaLean.base.array.one), len + JuliaLean.base.array.one⟩ }
      have haRef : sRef.arrays[handle]? = some ⟨(m', JuliaLean.base.array.one), len⟩ := by
        simp [sRef, sCopied, sAlloc, List.getElem?_set_self hhandleLt]
      have hgrowOk : (growend (mutableStorage layout) pure (growendInternal (mutableStorage layout))
          handle JuliaLean.base.array.one).run.run s = (Except.ok (), sSized) := by
        unfold growend
        simp only [mutation_bind_run, mutation_pure_run, push_one_ge_zero, decide_true, Bool.not_true,
          Bool.false_eq_true, ite_false,
          mutableStorage_ref_run layout s handle _ ha,
          mutableStorage_length_run layout s handle _ ha, hmemProj, hoffProj,
          mutableStorage_memLength_run layout s m slots hm, hneed, ite_true, hgiOk]
        exact mutableStorage_setSize_run layout sRef handle _ (len + JuliaLean.base.array.one) haRef
      have haSized : sSized.arrays[handle]? =
          some ⟨(m', JuliaLean.base.array.one), len + JuliaLean.base.array.one⟩ := by
        simp [sSized, sRef, sCopied, sAlloc, List.getElem?_set_self hhandleLt]
      have hm'Lt : m' < sAlloc.memories.length := by simp [sAlloc, m']
      have hmSized : sSized.memories[m']? = some copiedSlots := by
        simp [sSized, sRef, sCopied, List.getElem?_set_self hm'Lt]
      have hcopiedLen : copiedSlots.length = cap := by
        simp only [copiedSlots, List.length_append, List.length_map, List.length_drop, List.length_replicate]
        exact Nat.add_sub_cancel' (Nat.le_of_succ_le hxsCap)
      have hcopiedTake : copiedSlots.take xs.length = xs.map some := by
        simp [copiedSlots, List.take_append_of_le_length]
      have hlen1Pos : 1 ≤ (len + JuliaLean.base.array.one).val := by
        rw [hlen1]; exact Int.le_add_of_nonneg_left (Int.natCast_nonneg _)
      have hlen1Le : (len + JuliaLean.base.array.one).val ≤ (copiedSlots.length : Int) := by
        rw [hlen1, hcopiedLen]; exact Int.ofNat_le.mpr hxsCap
      have hsetFin := mutableSet_fresh sSized handle m' (len + JuliaLean.base.array.one) copiedSlots x
        (len + JuliaLean.base.array.one) haSized hmSized hlen1Pos (Int.le_refl _) hlen1Le
      have hidx : ((len + JuliaLean.base.array.one).val - 1).toNat = xs.length := by
        rw [hlen1, Int.add_sub_cancel, Int.toNat_natCast]
      rw [hidx] at hsetFin
      let sFinal : MutableMemory α :=
        { sSized with memories := sSized.memories.set m' (copiedSlots.set xs.length (some x)) }
      refine ⟨sFinal, ?_, ?_⟩
      · unfold JuliaLean.base.array.push push1361
        simp only [ite_true, id_eq, mutation_bind_run, mutation_pure_run, hgrowOk,
          mutableLength_run sSized handle _ haSized, hsetFin]
        rfl
      · refine ⟨m', len + JuliaLean.base.array.one, copiedSlots.set xs.length (some x), haSized, ?_,
          by simp only [List.length_append, List.length_singleton, Int.natCast_add, Int.natCast_one, hlen1],
          by simp only [List.length_append, List.length_singleton, List.length_set, hcopiedLen]; exact hxsCap,
          by simp only [List.length_set, hcopiedLen]; exact hcapMaxNat,
          take_set_append copiedSlots xs x (by rw [hcopiedLen]; exact hxsCap) hcopiedTake⟩
        simp [sFinal, sSized, sRef, sCopied, List.getElem?_set_self hm'Lt]
  · right
    refine ⟨JuliaLean.base.array.Error.overflow, s, Or.inr rfl, ?_⟩
    have hcaErr : ((mutableStorage (α := α) layout).checkedAdd len JuliaLean.base.array.one).run.run s =
        (Except.error JuliaLean.base.array.Error.overflow, s) := by
      dsimp only [mutableStorage]; simp only [hof, ite_false]; rfl
    have hgiErr : (growendInternal (mutableStorage layout) handle JuliaLean.base.array.one len).run.run s =
        (Except.error JuliaLean.base.array.Error.overflow, s) := by
      unfold growendInternal
      simp only [mutation_bind_run, mutation_pure_run,
        mutableStorage_ref_run layout s handle _ ha, hmemProj, hoffProj,
        mutableStorage_memLength_run layout s m slots hm, hcaErr]
    unfold JuliaLean.base.array.push push1361 growend
    simp only [ite_true, id_eq, mutation_bind_run, mutation_pure_run, push_one_ge_zero, decide_true,
      Bool.not_true, Bool.false_eq_true, ite_false,
      mutableStorage_ref_run layout s handle _ ha,
      mutableStorage_length_run layout s handle _ ha, hmemProj, hoffProj,
      mutableStorage_memLength_run layout s m slots hm, hneed, ite_true, hgiErr]

theorem mutablePush_step {α : Type} (layout : MemoryLayoutMetadata) (l : MemoryLayout)
    (halloc : layout.allocation = some l) (s : MutableMemory α) (handle : Nat) (xs : List α)
    (x : α) (hv : FreshVec s handle xs) :
    (∃ s',
      (JuliaLean.base.array.push (fun _ => true) id pure
        (push1361 (growend (mutableStorage layout) pure (growendInternal (mutableStorage layout)))
          mutableLength mutableSet) handle x).run.run s = (Except.ok handle, s') ∧
      FreshVec s' handle (xs ++ [x])) ∨
    (∃ e s',
      (e = JuliaLean.base.array.Error.argument genericMemorySizeMessage ∨
        e = JuliaLean.base.array.Error.overflow) ∧
      (JuliaLean.base.array.push (fun _ => true) id pure
        (push1361 (growend (mutableStorage layout) pure (growendInternal (mutableStorage layout)))
          mutableLength mutableSet) handle x).run.run s = (Except.error e, s')) := by
  obtain ⟨m, len, slots, ha, hm, hlen, hle, hmax, htake⟩ := hv
  by_cases hroom : xs.length < slots.length
  · exact Or.inl (mutablePush_inPlace layout s handle m len slots xs x ha hm hlen hroom hmax htake)
  · exact mutablePush_realloc layout l halloc s handle m len slots xs x ha hm hlen hle hroom hmax htake

/-! ### Pure arithmetic & invariant helpers for `reverseSwapLoop` -/

private theorem rev_step_arith (n slotsLen steps k : Nat) (len r : Index)
    (hlen : len.val = (n : Int)) (hle : n ≤ slotsLen) (hmax : n < 2 ^ 63)
    (hks : k + (steps + 1) ≤ n / 2) (hr : r.val = (n : Int) - (k : Int)) :
    k < n ∧ n - 1 - k < n ∧
    ¬ (n - 1 - k < k ∨ n - k ≤ n - 1 - k) ∧
    ¬ (k < k ∨ n - k ≤ k) ∧
    (r.val - 1).toNat = n - 1 - k ∧
    1 ≤ r.val ∧ r.val ≤ len.val ∧
    ((JInt.wrap .i64 (1 + (k : Int))).val - 1).toNat = k ∧
    1 ≤ (JInt.wrap .i64 (1 + (k : Int))).val ∧
    (JInt.wrap .i64 (1 + (k : Int))).val ≤ len.val ∧
    len.val ≤ (slotsLen : Int) ∧
    (r - JuliaLean.base.array.one).val = (n : Int) - ((k + 1 : Nat) : Int) ∧
    (k + 1) + steps ≤ n / 2 := by
  have hiVal : (JInt.wrap .i64 (1 + (k : Int))).val = 1 + (k : Int) :=
    wrap_i64_val _ (by omega) (by omega)
  have hrNext : (r - JuliaLean.base.array.one).val = (n : Int) - ((k + 1 : Nat) : Int) := by
    rw [i_sub_val _ _ (by rw [hr, i_one_val]; omega) (by rw [hr, i_one_val]; omega), hr, i_one_val]
    omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by rw [hiVal]; omega, by rw [hiVal]; omega, by rw [hiVal]; omega, by omega, hrNext, by omega⟩

private theorem rev_inv_step {α : Type} (pieces : List α) (slots : List (Option α)) (k : Nat)
    (hle : pieces.length ≤ slots.length) (hk : k + 1 ≤ pieces.length / 2)
    (hkLt : k < pieces.length) (hrPos : pieces.length - 1 - k < pieces.length)
    (hinv : ∀ j : Nat, j < pieces.length →
      slots[j]? = some (if j < k ∨ pieces.length - k ≤ j then pieces[pieces.length - 1 - j]? else pieces[j]?)) :
    let slots1 := slots.set k (some (pieces[pieces.length - 1 - k]'hrPos))
    let slots2 := slots1.set (pieces.length - 1 - k) (some (pieces[k]'hkLt))
    ∀ j : Nat, j < pieces.length →
      slots2[j]? = some (if j < k + 1 ∨ pieces.length - (k + 1) ≤ j
        then pieces[pieces.length - 1 - j]? else pieces[j]?) := by
  intro slots1 slots2 j hj
  by_cases hjeqR : j = pieces.length - 1 - k
  · have hltR : pieces.length - 1 - k < slots1.length := by simp only [slots1, List.length_set]; omega
    simp only [slots2, hjeqR]
    rw [List.getElem?_set_self hltR]
    have hcondR' : pieces.length - 1 - k < k + 1 ∨ pieces.length - (k + 1) ≤ pieces.length - 1 - k := by omega
    have hback' : pieces.length - 1 - (pieces.length - 1 - k) = k := by omega
    simp only [hcondR', ite_true, hback', List.getElem?_eq_getElem hkLt]
  · simp only [slots2]
    rw [List.getElem?_set_ne (Ne.symm hjeqR)]
    by_cases hjeqL : j = k
    · simp only [slots1, hjeqL, List.getElem?_set_self (by omega : k < slots.length)]
      have hcondL : k < k + 1 ∨ pieces.length - (k + 1) ≤ k := by omega
      simp only [hcondL, ite_true, List.getElem?_eq_getElem hrPos]
    · simp only [slots1]
      rw [List.getElem?_set_ne (Ne.symm hjeqL), hinv j hj]
      have hiff : (j < k ∨ pieces.length - k ≤ j) ↔ (j < k + 1 ∨ pieces.length - (k + 1) ≤ j) := by
        omega
      simp only [hiff]

theorem reverseSwapLoop {α : Type} (handle m : Nat) (len : Index) (pieces : List α)
    (hlen : len.val = (pieces.length : Int)) (hmaxLen : pieces.length < 2 ^ 63) :
    ∀ (steps k : Nat) (r : Index) (s : MutableMemory α) (slots : List (Option α)),
      k + steps ≤ pieces.length / 2 →
      r.val = (pieces.length : Int) - (k : Int) →
      s.arrays[handle]? = some ⟨(m, JuliaLean.base.array.one), len⟩ →
      s.memories[m]? = some slots →
      pieces.length ≤ slots.length →
      slots.length < 2 ^ 63 →
      (∀ j : Nat, j < pieces.length →
        slots[j]? = some (if j < k ∨ pieces.length - k ≤ j then pieces[pieces.length - 1 - j]? else pieces[j]?)) →
      ∃ r' s' slots',
        (forIn ((List.range steps).map (fun d : Nat => JInt.wrap .i64 (1 + ((k + d : Nat) : Int)))) r
          (fun i r => do
            let right ← mutableGet handle r
            let left ← mutableGet handle i
            mutableSet handle right i
            mutableSet handle left r
            let r := r - JuliaLean.base.array.one
            pure (ForInStep.yield r))).run.run s = (Except.ok r', s') ∧
        s'.arrays = s.arrays ∧
        s'.memories[m]? = some slots' ∧
        slots'.length = slots.length ∧
        (∀ j : Nat, j < pieces.length →
          slots'[j]? = some (if j < k + steps ∨ pieces.length - (k + steps) ≤ j
            then pieces[pieces.length - 1 - j]? else pieces[j]?)) := by
  intro steps
  induction steps with
  | zero =>
    intro k r s slots _ _ _ hm _ _ hinv
    exact ⟨r, s, slots, by simp [List.forIn_nil]; rfl, rfl, hm, rfl, by simpa using hinv⟩
  | succ steps ih =>
    intro k r s slots hks hr ha hm hle hmax hinv
    have hmapSucc : (List.range (steps + 1)).map (fun d : Nat => JInt.wrap .i64 (1 + ((k + d : Nat) : Int))) =
        JInt.wrap .i64 (1 + (k : Int)) ::
          (List.range steps).map (fun d : Nat => JInt.wrap .i64 (1 + (((k + 1) + d : Nat) : Int))) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      have hhead : JInt.wrap .i64 (1 + ((k + 0 : Nat) : Int)) = JInt.wrap .i64 (1 + (k : Int)) :=
        congrArg (JInt.wrap .i64) (by omega)
      have htail : (List.range steps).map ((fun d : Nat => JInt.wrap .i64 (1 + ((k + d : Nat) : Int))) ∘ Nat.succ) =
          (List.range steps).map (fun d : Nat => JInt.wrap .i64 (1 + (((k + 1) + d : Nat) : Int))) := by
        apply List.map_congr_left
        intro d _
        dsimp only [Function.comp_def]
        exact congrArg (JInt.wrap .i64) (by omega)
      rw [hhead, htail]
    rw [hmapSucc, List.forIn_cons, mutation_bind_run]
    obtain ⟨hkLt, hrPos, hnotR, hnotL, hidxR, hr1, hrLen, hidxL, hi1, hiLen, hlenSlots, hrNext, hksNext⟩ :=
      rev_step_arith pieces.length slots.length steps k len r hlen hle hmaxLen hks hr
    have hslotR : slots[(r.val - 1).toNat]? = some (some (pieces[pieces.length - 1 - k]'hrPos)) := by
      rw [hidxR, hinv (pieces.length - 1 - k) hrPos]
      simp only [hnotR, ite_false, List.getElem?_eq_getElem hrPos]
    have hslotL : slots[((JInt.wrap .i64 (1 + (k : Int))).val - 1).toNat]? = some (some (pieces[k]'hkLt)) := by
      rw [hidxL, hinv k hkLt]
      simp only [hnotL, ite_false, List.getElem?_eq_getElem hkLt]
    have hgetR := mutableGet_fresh s handle m len slots r (pieces[pieces.length - 1 - k]'hrPos)
      ha hm hr1 hrLen hslotR
    have hgetL := mutableGet_fresh s handle m len slots (JInt.wrap .i64 (1 + (k : Int))) (pieces[k]'hkLt)
      ha hm hi1 hiLen hslotL
    have hmLt : m < s.memories.length := (List.getElem?_eq_some_iff.mp hm).1
    have hset1 := mutableSet_fresh s handle m len slots (pieces[pieces.length - 1 - k]'hrPos)
      (JInt.wrap .i64 (1 + (k : Int))) ha hm hi1 hiLen hlenSlots
    rw [hidxL] at hset1
    let slots1 := slots.set k (some (pieces[pieces.length - 1 - k]'hrPos))
    let s1 : MutableMemory α := { s with memories := s.memories.set m slots1 }
    have hm1 : s1.memories[m]? = some slots1 := by simp [s1, List.getElem?_set_self hmLt]
    have hlenSlots1 : len.val ≤ (slots1.length : Int) := by
      simp only [slots1, List.length_set]; exact hlenSlots
    have hset2 := mutableSet_fresh s1 handle m len slots1 (pieces[k]'hkLt) r
      ha hm1 hr1 hrLen hlenSlots1
    rw [hidxR] at hset2
    let slots2 := slots1.set (pieces.length - 1 - k) (some (pieces[k]'hkLt))
    let s2 : MutableMemory α := { s1 with memories := s1.memories.set m slots2 }
    have hm2 : s2.memories[m]? = some slots2 := by
      simp [s2, s1, List.getElem?_set_self hmLt]
    have hinv2 := rev_inv_step pieces slots k hle (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le steps)) k) hks)
      hkLt hrPos hinv
    obtain ⟨r', s', slots', hrec, harr', hm', hlen', hinv'⟩ :=
      ih (k + 1) (r - JuliaLean.base.array.one) s2 slots2 hksNext hrNext ha hm2
        (by simp only [slots2, slots1, List.length_set]; exact hle)
        (by simp only [slots2, slots1, List.length_set]; exact hmax) hinv2
    refine ⟨r', s', slots', ?_, harr', hm', by simp only [slots2, slots1, List.length_set] at hlen'; exact hlen', ?_⟩
    · dsimp only [s1, slots1, s2, slots2] at hset2 hrec
      simp only [hgetR, hgetL, hset1, hset2, mutation_bind_run, mutation_pure_run]
      exact hrec
    · intro j hj
      have h := hinv' j hj
      have heq : k + 1 + steps = k + (steps + 1) := by omega
      rwa [heq] at h

theorem reverseVector_fresh {α : Type} (s : MutableMemory α) (handle : Nat)
    (pieces : List α) (hv : FreshVec s handle pieces) :
    ∃ s', (reverseVector handle).run.run s = (Except.ok handle, s') ∧ FreshVec s' handle pieces.reverse := by
  obtain ⟨m, len, slots, ha, hm, hlen, hle, hmax, htake⟩ := hv
  have hmlen : (mutableLength handle : MutationM α Index).run.run s = (Except.ok len, s) :=
    mutableLength_run s handle _ ha
  by_cases hgt : len > JuliaLean.base.array.one
  · have hlenGt1 : 1 < pieces.length := by
      change JuliaLean.base.array.one.val < len.val at hgt
      rw [i_one_val, hlen] at hgt; omega
    have hmid : (midpoint (· + ·) (· - ·)
        (fun x k => JInt.wrap .i64 ((x.val % (2 ^ 64 : Int)) / (2 ^ k.val.toNat : Int)))
        JuliaLean.base.array.one (len - JuliaLean.base.array.one)).val = (pieces.length / 2 : Nat) := by
      unfold midpoint
      have hu8 : (JInt.wrap .u8 1).val.toNat = 1 := by decide
      have h1 : (len - JuliaLean.base.array.one).val = (pieces.length : Int) - 1 := by
        rw [i_sub_val _ _ (by rw [hlen, i_one_val]; omega) (by rw [hlen, i_one_val]; omega),
          hlen, i_one_val]
      have h2 : ((len - JuliaLean.base.array.one) - JuliaLean.base.array.one).val = (pieces.length : Int) - 2 := by
        rw [i_sub_val _ _ (by rw [h1, i_one_val]; omega) (by rw [h1, i_one_val]; omega),
          h1, i_one_val]; omega
      have hmod : (((pieces.length : Int) - 2) % (2 ^ 64 : Int)) = (pieces.length : Int) - 2 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      have hsh : (JInt.wrap .i64 ((((len - JuliaLean.base.array.one) - JuliaLean.base.array.one).val % (2 ^ 64 : Int)) /
          (2 ^ (JInt.wrap .u8 1).val.toNat : Int))).val = ((pieces.length : Int) - 2) / 2 := by
        rw [h2, hmod, hu8]
        exact wrap_i64_val _ (by omega) (by omega)
      rw [i_add_val _ _ (by rw [i_one_val, hsh]; omega) (by rw [i_one_val, hsh]; omega),
        i_one_val, hsh]
      omega
    have hrange : intRange JuliaLean.base.array.one
        (midpoint (· + ·) (· - ·)
          (fun x k => JInt.wrap .i64 ((x.val % (2 ^ 64 : Int)) / (2 ^ k.val.toNat : Int)))
          JuliaLean.base.array.one (len - JuliaLean.base.array.one)) =
        (List.range (pieces.length / 2)).map (fun d : Nat => JInt.wrap .i64 (1 + ((0 + d : Nat) : Int))) := by
      unfold intRange
      rw [hmid, i_one_val]
      have hcnt : (((pieces.length / 2 : Nat) : Int) - 1 + 1).toNat = pieces.length / 2 := by omega
      rw [hcnt]
      apply List.map_congr_left
      intro d _
      exact congrArg (JInt.wrap .i64) (by omega)
    have hinv0 : ∀ j : Nat, j < pieces.length →
        slots[j]? = some (if j < 0 ∨ pieces.length - 0 ≤ j then pieces[pieces.length - 1 - j]? else pieces[j]?) := by
      intro j hj
      have hnot : ¬ (j < 0 ∨ pieces.length - 0 ≤ j) := by omega
      simp only [hnot, ite_false]
      have h := congrArg (fun l => l[j]?) htake
      rw [List.getElem?_take_of_lt hj, List.getElem?_map, List.getElem?_eq_getElem hj] at h
      simpa [List.getElem?_eq_getElem hj] using h
    obtain ⟨r', s', slots', hloop, harr', hm', hlen', hinv'⟩ :=
      reverseSwapLoop handle m len pieces hlen (by omega) (pieces.length / 2) 0 len s slots
        (by omega) (by omega) ha hm hle hmax hinv0
    refine ⟨s', ?_, ?_⟩
    · unfold reverseVector reverseDims reverseColon reverseBang
      have h1le1 : JuliaLean.base.array.one ≤ JuliaLean.base.array.one := by
        change JuliaLean.base.array.one.val ≤ JuliaLean.base.array.one.val; omega
      have h1leL : JuliaLean.base.array.one ≤ len := by
        change JuliaLean.base.array.one.val ≤ len.val; rw [i_one_val, hlen]; omega
      have hLleL : len ≤ len := by change len.val ≤ len.val; omega
      simp only [mutation_bind_run, mutation_pure_run, hmlen, hgt, ite_true, h1le1, h1leL, hLleL,
        decide_true, not_true_eq_false, Bool.not_true, Bool.false_eq_true, ite_false, hrange]
      rw [hloop]
    · refine ⟨m, len, slots', by rw [harr']; exact ha, hm', by simp [hlen],
        by simp [hlen']; exact hle, by rw [hlen']; exact hmax, ?_⟩
      apply List.ext_getElem?
      intro j
      by_cases hj : j < pieces.length
      · rw [List.getElem?_take_of_lt (by simpa using hj), hinv' j hj]
        have hrev : (pieces.reverse.map some)[j]? = some (pieces[pieces.length - 1 - j]?) := by
          rw [List.getElem?_map, List.getElem?_reverse hj,
            List.getElem?_eq_getElem (by omega : pieces.length - 1 - j < pieces.length)]
          rfl
        rw [hrev]
        split
        · rfl
        · rename_i hmidCase
          have hmidEq : pieces.length - 1 - j = j := by omega
          rw [hmidEq]
      · rw [List.getElem?_eq_none (by simp [List.length_take]; omega),
          List.getElem?_eq_none (by simp; omega)]
  · have hle1 : pieces.length ≤ 1 := by
      change ¬ (JuliaLean.base.array.one.val < len.val) at hgt
      rw [i_one_val, hlen] at hgt; omega
    have hrevEq : pieces.reverse = pieces := by
      cases pieces with
      | nil => rfl
      | cons a tail =>
        cases tail with
        | nil => rfl
        | cons b _ => simp at hle1
    refine ⟨s, ?_, ?_⟩
    · unfold reverseVector reverseDims reverseColon reverseBang
      simp only [mutation_bind_run, mutation_pure_run, hmlen, hgt, ite_false]
    · rw [hrevEq]
      exact ⟨m, len, slots, ha, hm, hlen, hle, hmax, htake⟩

end JuliaLean.Proofs.base.strings.util.SplitCollectHelpers
