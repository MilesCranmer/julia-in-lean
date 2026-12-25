import JuliaLean.Proofs.base.bitarray.copyto_append
import JuliaLean.Proofs.base.bitarray.copyto_vcat
import JuliaLean.Proofs.base.bitarray.arith
import JuliaLean.Proofs.base.bitarray.PushProofHelpersCopy
import JuliaLean.Proofs.base.bitarray.CopyPushHelpersReverse

namespace JuliaLean.Proofs.base.bitarray.CopyPushHelpers

open JuliaLean JuliaLean.base.array JuliaLean.base.bitarray
open JuliaLean.Proofs.base.array JuliaLean.Derived.Topic9.Group5
open JuliaLean.Proofs.base.bitarray.Models1Group15

set_option maxRecDepth 4096

private theorem contents_length_of_vec {s : MutableMemory U64} {a mem : Nat}
    {off n : I64} {slots : List (Option U64)} (h : VecAt s a mem off n slots) :
    (s.contents a).length = n.val.toNat := by
  rw [h.contents, vwWindow_length h]

theorem contents_length_run (s : MutableMemory U64) (a : Nat) (valid : s.validVector a) :
    (mutableLength a).run s = (.ok (int (s.contents a).length), s) := by
  obtain ⟨mem, off, n, slots, vec⟩ := validVector_vecAt valid
  rw [mutableLength_run s a _ vec.1, contents_length_of_vec vec]
  have eq : n = int n.val.toNat := by
    apply Subtype.ext
    change n.val = wrapInt .i64 ((n.val.toNat : Nat) : Int)
    rw [Int.toNat_of_nonneg vec.2.2.2.1, wrapInt_of_inRange .i64 n.val n.property]
  rw [← eq]

theorem contents_read (s : MutableMemory U64) (a j : Nat) (word : U64)
    (valid : s.validVector a) (cell : (s.contents a)[j]? = some (some word)) :
    (mutableGet a (int (j + 1 : Nat))).run s = (.ok word, s) := by
  obtain ⟨mem, off, n, slots, vec⟩ := validVector_vecAt valid
  have inside := (List.getElem?_eq_some_iff.mp cell).1
  rw [contents_length_of_vec vec] at inside
  have bound := ival_bounds n
  have idx : (int (j + 1 : Nat)).val = (j : Int) + 1 := by
    change wrapInt .i64 ((j + 1 : Nat) : Int) = _
    rw [Int.natCast_add, Int.natCast_one]
    apply wrapInt_of_inRange
    change -9223372036854775808 ≤ (j : Int) + 1 ∧ (j : Int) + 1 ≤ 9223372036854775807
    constructor <;> omega
  rw [sp_mutableGet_valid s a _ valid, idx, if_neg (by omega), Int.add_sub_cancel,
    Int.toNat_natCast, cell]

theorem frame_source {s t : MutableMemory U64} {dest src : Nat}
    (frame : DestinationFrame s t dest) (hd : s.validVector dest) (hs : s.validVector src)
    (disjoint : DisjointChunkWindows s dest src) : t.contents src = s.contents src := by
  obtain ⟨dm, doff, dn, ds, dv⟩ := validVector_vecAt hd
  obtain ⟨sm, soff, sn, ss, sv⟩ := validVector_vecAt hs
  have tv := bh_shape_preserves_valid frame.1 src hs
  obtain ⟨tm, toff, tn, ts, tv⟩ := validVector_vecAt tv
  have header := tv.1
  rw [frame.1.1, sv.1] at header
  have eq : (⟨(sm, soff), sn⟩ : MutableVector) = ⟨(tm, toff), tn⟩ := Option.some.inj header
  cases eq
  have separate := disjoint _ _ dv.1 sv.1
  apply List.ext_getElem?
  intro j
  rw [sv.contents, tv.contents, vwWindow, vwWindow, List.getElem?_take, List.getElem?_take]
  by_cases jIn : j < sn.val.toNat
  · simp only [jIn, ite_true, List.getElem?_drop]
    let p := (soff.val - 1).toNat + j
    have outside : sm ≠ dm ∨ (p : Int) + 1 < doff.val ∨
        doff.val + dn.val ≤ (p : Int) + 1 := by
      simp only [MutableVector.reference, MutableVector.size] at separate
      have hOff := sv.2.2.1
      have hLen := sv.2.2.2.1
      rcases separate with h | h | h
      · exact .inl (Ne.symm h)
      · exact .inr (.inr (by dsimp only [p]; omega))
      · exact .inr (.inl (by dsimp only [p]; omega))
    have same := frame.2 _ dv.1 hd sm p outside
    change StoredCell t sm p = StoredCell s sm p at same
    simpa only [StoredCell, tv.2.1, sv.2.1, Option.bind_some, p] using same
  · simp only [jIn, ite_false]

theorem write_window (s : MutableMemory U64) (dest j : Nat) (word : U64)
    (valid : s.validVector dest) (inside : j < (s.contents dest).length) :
    ∃ t, (mutableSet dest word (int (j + 1 : Nat))).run s = (.ok (), t) ∧
      t.contents dest = (s.contents dest).set j (some word) ∧ t.validVector dest ∧
      DestinationFrame s t dest := by
  obtain ⟨mem, off, n, slots, vec⟩ := validVector_vecAt valid
  rw [contents_length_of_vec vec] at inside
  have bound := ival_bounds n
  let i := int (j + 1 : Nat)
  have idx : i.val = (j : Int) + 1 := by
    change wrapInt .i64 ((j + 1 : Nat) : Int) = _
    rw [Int.natCast_add, Int.natCast_one]
    apply wrapInt_of_inRange
    change -9223372036854775808 ≤ (j : Int) + 1 ∧ (j : Int) + 1 ≤ 9223372036854775807
    constructor <;> omega
  let p := (off.val - 1 + i.val - 1).toNat
  let t := {s with memories := s.memories.set mem (slots.set p (some word))}
  have run : (mutableSet dest word i).run s = (.ok (), t) :=
    vwSet_run s dest mem off n slots vec i (by rw [idx]; omega) word
  have after := vec.set p (some word)
  refine ⟨t, run, ?_, after.valid, ?_⟩
  · rw [after.contents, vec.contents, vwWindow_set slots off n i _ vec.2.2.1 (by rw [idx]; omega),
      idx, Int.add_sub_cancel, Int.toNat_natCast]
  · have h := sp_mutableSet_frame s dest word i
    rw [run] at h
    exact h

end JuliaLean.Proofs.base.bitarray.CopyPushHelpers

namespace JuliaLean.Proofs.base.bitarray.CopyPushHelpers

open JuliaLean JuliaLean.base.array JuliaLean.base.bitarray
open JuliaLean.Proofs.base.array JuliaLean.Derived.Topic9.Group5
open JuliaLean.Derived.Topic2.Group4 (shape_run_bind shape_run_pure)
open JuliaLean.Proofs.base.bitarray.Models1Group15

private def copyWord (dest src : Nat) (i : I64) : BitMutationM (ForInStep PUnit) := do
  mutableSet dest (← mutableGet src i) i
  pure (.yield ())

theorem copy_words (initial : MutableMemory U64) (dest src : Nat)
    (hd : initial.validVector dest) (hs : initial.validVector src)
    (apart : DisjointChunkWindows initial dest src) (readable : ReadableChunks initial src)
    (indices : List Nat) (t : MutableMemory U64) (frame : DestinationFrame initial t dest)
    (inside : ∀ j ∈ indices, j < (t.contents dest).length ∧ j < (initial.contents src).length) :
    ∃ out, (forIn (indices.map (fun j => int (j + 1 : Nat))) PUnit.unit
      (fun i _ => copyWord dest src i)).run t = (.ok (), out) ∧
      DestinationFrame initial out dest ∧ ∀ j,
        (out.contents dest)[j]? =
          if j ∈ indices then (initial.contents src)[j]? else (t.contents dest)[j]? := by
  induction indices generalizing t with
  | nil => exact ⟨t, rfl, frame, fun _ => rfl⟩
  | cons j rest ih =>
      have hj := inside j List.mem_cons_self
      have hsource := frame_source frame hd hs apart
      obtain ⟨word, cell⟩ := readable (initial.contents src)[j] (List.getElem_mem hj.2)
      have observed : (initial.contents src)[j]? = some (some word) := by
        rw [List.getElem?_eq_getElem hj.2, cell]
      have get := contents_read t src j word (bh_shape_preserves_valid frame.1 src hs)
        (by rw [hsource]; exact observed)
      obtain ⟨mid, set, contents, _, nextFrame⟩ :=
        write_window t dest j word (bh_shape_preserves_valid frame.1 dest hd) hj.1
      obtain ⟨out, run, finalFrame, cells⟩ := ih mid (bh_frame_trans frame nextFrame) (by
        intro k hk
        rw [contents, List.length_set]
        exact inside k (List.mem_cons_of_mem _ hk))
      refine ⟨out, ?_, finalFrame, ?_⟩
      · simp only [List.map_cons, List.forIn_cons, copyWord, shape_run_bind, get, set, shape_run_pure]
        exact run
      · intro k
        rw [cells, contents]
        by_cases mem : k ∈ rest
        · rw [if_pos mem, if_pos (List.mem_cons_of_mem _ mem)]
        · rw [if_neg mem]
          by_cases eq : j = k
          · subst k
            rw [List.getElem?_set_self hj.1, if_pos List.mem_cons_self, observed]
          · rw [List.getElem?_set_ne eq, if_neg (fun h =>
              (List.mem_cons.mp h).elim (fun e => eq e.symm) mem)]

end JuliaLean.Proofs.base.bitarray.CopyPushHelpers

namespace JuliaLean.Proofs.base.bitarray.CopyPushHelpers

open JuliaLean JuliaLean.base.array JuliaLean.base.bitarray JuliaLean.base.int
open JuliaLean.Proofs.base.array JuliaLean.Derived.Topic9.Group5
open JuliaLean.Proofs.base.bitarray.Models1Group15
open JuliaLean.Derived.Topic2.Group4 (packedInt_val packedObserve_intRange)
open JuliaLean.Derived.Topic5.Group2 (copy_from_runs)

theorem window_length_bound (s : MutableMemory U64) (a : Nat) (h : s.validVector a) :
    (s.contents a).length ≤ 9223372036854775807 := by
  obtain ⟨mem, off, n, slots, v⟩ := validVector_vecAt h
  rw [contents_length_of_vec v]
  have bound := ival_bounds n
  omega

theorem frame_window_length {s t : MutableMemory U64} {a d : Nat}
    (frame : DestinationFrame s t d) (h : s.validVector a) :
    (t.contents a).length = (s.contents a).length := by
  obtain ⟨m, p, n, slots, hv⟩ := validVector_vecAt h
  obtain ⟨m', p', n', slots', hv'⟩ :=
    validVector_vecAt (bh_shape_preserves_valid frame.1 a h)
  have ha := hv'.1
  rw [frame.1.1, hv.1] at ha
  have eq := Option.some.inj ha
  cases eq
  rw [contents_length_of_vec hv, contents_length_of_vec hv']

theorem readable_cell (s : MutableMemory U64) (a j : Nat)
    (readable : ReadableChunks s a) (within : j < (s.contents a).length) :
    ∃ w, (s.contents a)[j]? = some (some w) := by
  obtain ⟨w, h⟩ := readable (s.contents a)[j] (List.getElem_mem within)
  exact ⟨w, by rw [List.getElem?_eq_getElem within, h]⟩

private theorem offsetAvailable (length offset : I64)
    (nonnegative : 0 ≤ length.val) (positive : 1 ≤ offset.val) :
    (length - offset + int 1).val = length.val - offset.val + 1 := by
  have sub := ival_sub length offset (by
    have hb := ival_bounds length
    have hi := ival_bounds offset
    omega)
  rw [ival_add (length - offset) (int 1) (by
    rw [sub]
    change -9223372036854775808 ≤ length.val - offset.val + 1 ∧
      length.val - offset.val + 1 ≤ 9223372036854775807
    have hb := ival_bounds length
    have hi := ival_bounds offset
    omega), sub]
  rfl

private instance {N M : Nat} (dest : BitArray N) (doffs : I64)
    (src : BitArray M) (soffs count : I64) : Decidable (PackedCopyInterval dest doffs src soffs count) := by
  unfold PackedCopyInterval
  infer_instance

theorem copy_packed_checked_run {N M : Nat} (dest : BitArray N) (doffs : I64)
    (src : BitArray M) (soffs count : I64) (before : MutableMemory U64)
    (hd : 0 ≤ dest.len.val) (hs : 0 ≤ src.len.val) :
    (JuliaLean.base.bitarray.Models1Group15.copytoPackedInt dest doffs src soffs count).run before =
      if count.val = 0 then (.ok dest, before)
      else if count.val < 0 then
        (.error (.argument "Number of elements to copy must be non-negative."), before)
      else if PackedCopyInterval dest doffs src soffs count then
        (JuliaLean.base.bitarray.Models1Group15.unsafeCopytoPacked dest doffs src soffs count).run before
      else (.error .bounds, before) := by
  unfold JuliaLean.base.bitarray.Models1Group15.copytoPackedInt
  by_cases zero : count.val = 0
  · have eq := beq_iff_eq.mpr (Subtype.ext zero : count = int 0)
    simp only [eq, ite_true, rc_run_pure, if_pos zero]
  · have ne : (count == int 0) = false :=
      beq_eq_false_iff_ne.mpr (fun h => zero (congrArg Subtype.val h))
    simp only [ne, Bool.false_eq_true, ite_false, if_neg zero]
    by_cases negative : count.val < 0
    · have h : count < int 0 := negative
      simp only [h, negative, ite_true, rc_run_bind, rc_run_throw]
    · have h : ¬ count < int 0 := negative
      simp only [h, negative, ite_false, pure_bind]
      by_cases sourceOffset : 1 ≤ soffs.val
      · have sourceCheck : ¬ soffs < int 1 := fun h => Int.not_lt.mpr sourceOffset h
        by_cases destOffset : 1 ≤ doffs.val
        · have destCheck : ¬ doffs < int 1 := fun h => Int.not_lt.mpr destOffset h
          have sourceAvailable := offsetAvailable src.len soffs hs sourceOffset
          have destAvailable := offsetAvailable dest.len doffs hd destOffset
          simp only [sourceCheck, destCheck, ite_false, pure_bind, bitArrayLength, jlt_iff,
            sourceAvailable, destAvailable]
          by_cases a : src.len.val - soffs.val + 1 < count.val <;>
            by_cases b : dest.len.val - doffs.val + 1 < count.val <;>
            simp only [a, b, ite_true, ite_false, pure_bind, rc_run_bind, rc_run_throw] <;>
            first
            | rw [if_neg (by unfold PackedCopyInterval; omega)]
            | rw [if_pos (by unfold PackedCopyInterval; omega)]
        · have check : doffs < int 1 := by change doffs.val < 1; omega
          simp only [sourceCheck, check, ite_false, ite_true, pure_bind, rc_run_bind, rc_run_throw,
            if_neg (by unfold PackedCopyInterval; omega : ¬ PackedCopyInterval dest doffs src soffs count)]
      · have check : soffs < int 1 := by change soffs.val < 1; omega
        simp only [check, ite_true, rc_run_bind, rc_run_throw,
          if_neg (by unfold PackedCopyInterval; omega : ¬ PackedCopyInterval dest doffs src soffs count)]

private theorem packed_zero_outcome {N M : Nat} (dest : BitArray N) (doffs : I64)
    (src : BitArray M) (soffs count : I64) (before : MutableMemory U64)
    (hd : ConsistentPackedArray before dest) (zero : count.val = 0) :
    PackedCopyOutcome dest doffs src soffs count before (.ok dest, before) := by
  refine ⟨fun _ => ⟨rfl, sp_frame_refl before _, hd, fun _ => rfl, ?_⟩,
    fun invalid => False.elim (invalid (.inl zero))⟩
  intro i _
  rw [if_neg (by omega)]

theorem unsafe_packed_zero_outcome {N M : Nat} (dest : BitArray N) (doffs : I64)
    (src : BitArray M) (soffs count : I64) (before : MutableMemory U64)
    (hd : ConsistentPackedArray before dest) (zero : count.val = 0) :
    PackedCopyOutcome dest doffs src soffs count before
      ((JuliaLean.base.bitarray.Models1Group15.unsafeCopytoPacked dest doffs src soffs count).run before) := by
  have eq : count = int 0 := Subtype.ext zero
  have run : (JuliaLean.base.bitarray.Models1Group15.copyChunks
      dest.chunks doffs src.chunks soffs (int 0)).run before = (.ok (), before) := by
    simp only [JuliaLean.base.bitarray.Models1Group15.copyChunks, beq_self_eq_true, ite_true, rc_run_pure]
  have executed : (JuliaLean.base.bitarray.Models1Group15.unsafeCopytoPacked dest doffs src soffs count).run before =
      (.ok dest, before) := by
    simp only [JuliaLean.base.bitarray.Models1Group15.unsafeCopytoPacked, JuliaLean.base.number.convertSame,
      JuliaLean.base.bitarray.Models1Group15.copyToBitArrayChunks, eq, rc_run_bind, run, rc_run_pure]
  rw [executed]
  exact packed_zero_outcome dest doffs src soffs count before hd zero

theorem copy_packed_checked_outcome {N M : Nat} (dest : BitArray N) (doffs : I64)
    (src : BitArray M) (soffs count : I64) (before : MutableMemory U64)
    (hd : ConsistentPackedArray before dest) (hs : ConsistentPackedArray before src)
    (copied : 0 < count.val → PackedCopyInterval dest doffs src soffs count →
      PackedCopyOutcome dest doffs src soffs count before
        ((JuliaLean.base.bitarray.Models1Group15.unsafeCopytoPacked dest doffs src soffs count).run before)) :
    PackedCopyOutcome dest doffs src soffs count before
      ((JuliaLean.base.bitarray.Models1Group15.copytoPackedInt dest doffs src soffs count).run before) := by
  rw [copy_packed_checked_run dest doffs src soffs count before hd.1 hs.1]
  by_cases zero : count.val = 0
  · rw [if_pos zero]
    exact packed_zero_outcome dest doffs src soffs count before hd zero
  · rw [if_neg zero]
    by_cases neg : count.val < 0
    · rw [if_pos neg]
      exact ⟨fun ok => False.elim (ok.elim zero (fun h => by omega)),
        fun _ => ⟨rfl, by simp only [neg, ite_true]⟩⟩
    · rw [if_neg neg]
      by_cases interval : PackedCopyInterval dest doffs src soffs count
      · rw [if_pos interval]
        exact copied (by omega) interval
      · rw [if_neg interval]
        exact ⟨fun ok => False.elim (interval ok), fun _ => ⟨rfl, by simp only [neg, ite_false]⟩⟩

theorem packed_offset_outcome_of_run {N M : Nat} (dest : BitArray N) (doffs : I64)
    (src : BitArray M) (soffs count : I64) (before after : MutableMemory U64)
    (initial : ConsistentPackedArray before dest)
    (interval : PackedCopyInterval dest doffs src soffs count)
    (positive : 0 < count.val)
    (run : (JuliaLean.base.bitarray.Models1Group15.unsafeCopytoPacked dest doffs src soffs count).run before =
      (.ok dest, after))
    (frame : DestinationFrame before after dest.chunks)
    (readable : ReadableChunks after dest.chunks)
    (bits : ∀ i : Nat, i < 64 * (before.contents dest.chunks).length →
      PackedBitValue after dest i =
        if doffs.val - 1 ≤ (i : Int) ∧ (i : Int) < doffs.val - 1 + count.val then
          PackedBitValue before src ((i : Int) - doffs.val + soffs.val).toNat
        else PackedBitValue before dest i) :
    PackedCopyOutcome dest doffs src soffs count before
      ((JuliaLean.base.bitarray.Models1Group15.unsafeCopytoPacked dest doffs src soffs count).run before) := by
  rw [run]
  have valid := bh_shape_preserves_valid frame.1 dest.chunks initial.2.1
  have size := frame_window_length frame initial.2.1
  have preserve (i : Nat) (outside : dest.len.val.toNat ≤ i)
      (inside : i < 64 * (after.contents dest.chunks).length) : PackedBitValue after dest i = some 0 := by
    rw [size] at inside
    have stop := (interval.resolve_left (by omega)).2.2.2.1
    rw [bits i inside, if_neg (by omega)]
    exact initial.2.2.2.2 i outside inside
  have complete : ConsistentPackedArray after dest :=
    ⟨initial.1, valid, size.trans initial.2.2.1, readable, preserve⟩
  refine ⟨fun _ => ⟨rfl, frame, complete, fun h => False.elim (by omega), ?_⟩,
    fun h => False.elim (h interval)⟩
  intro i inside
  apply bits
  rw [initial.2.2.1]
  omega

theorem packed_offset_values_of_positive_transfer
    (transfer : ∀ (N M : Nat) (dest : BitArray N) (doffs : I64) (src : BitArray M)
      (soffs count : I64) (before : MutableMemory U64),
      ConsistentPackedArray before dest → ConsistentPackedArray before src →
      (dest.chunks = src.chunks ∨ DisjointChunkWindows before dest.chunks src.chunks) →
      0 < count.val → PackedCopyInterval dest doffs src soffs count →
      ∃ after, (JuliaLean.base.bitarray.Models1Group15.unsafeCopytoPacked dest doffs src soffs count).run before =
        (.ok dest, after) ∧ DestinationFrame before after dest.chunks ∧ ReadableChunks after dest.chunks ∧
        ∀ i : Nat, i < 64 * (before.contents dest.chunks).length →
          PackedBitValue after dest i =
            if doffs.val - 1 ≤ (i : Int) ∧ (i : Int) < doffs.val - 1 + count.val then
              PackedBitValue before src ((i : Int) - doffs.val + soffs.val).toNat
            else PackedBitValue before dest i) :
    PackedOffsetsValues := by
  intro N M dest doffs src soffs count before hd hs alias
  have outcome (hp : 0 < count.val) (hi : PackedCopyInterval dest doffs src soffs count) :
      PackedCopyOutcome dest doffs src soffs count before
        ((JuliaLean.base.bitarray.Models1Group15.unsafeCopytoPacked dest doffs src soffs count).run before) := by
    obtain ⟨after, run, frame, readable, bits⟩ :=
      transfer N M dest doffs src soffs count before hd hs alias hp hi
    exact packed_offset_outcome_of_run dest doffs src soffs count before after hd hi hp run frame readable bits
  have checked := copy_packed_checked_outcome dest doffs src soffs count before hd hs outcome
  refine ⟨checked, checked, ?_⟩
  intro hi
  rcases hi with zero | inside
  · exact unsafe_packed_zero_outcome dest doffs src soffs count before hd zero
  · exact outcome inside.1 (.inr inside)

open JuliaLean.Proofs.base.int (val_eq_wrap_pattern pattern_of_nonneg pattern_shl_Int
  pattern_shl_int pattern_lshr_Int pattern_lshr_int)

private theorem signedShl_eq (w : U64) (c : I64) (h : 0 ≤ c.val) :
    shl_Int w c = shl_int w c := by
  apply Subtype.ext
  rw [val_eq_wrap_pattern (shl_Int w c), val_eq_wrap_pattern (shl_int w c),
    pattern_shl_Int w c h, pattern_shl_int, pattern_of_nonneg c h]

private theorem signedLshr_eq (w : U64) (c : I64) (h : 0 ≤ c.val) :
    lshr_Int w c = lshr_int w c := by
  apply Subtype.ext
  rw [val_eq_wrap_pattern (lshr_Int w c), val_eq_wrap_pattern (lshr_int w c),
    pattern_lshr_Int w c h, pattern_lshr_int, pattern_of_nonneg c h]

private theorem copyLaneBounds (pos : I64) :
    0 ≤ (getChunksId pos).2.val ∧ (getChunksId pos).2.val < 64 := by
  change 0 ≤ (mod64 (pos - int 1)).val ∧ (mod64 (pos - int 1)).val < 64
  rw [_root_.JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group1.scalar_mod64_val]
  exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩

private theorem succLaneNonneg (lane : I64) (h : 0 ≤ lane.val ∧ lane.val < 64) :
    0 ≤ (lane + int 1).val := by
  have one : (int 1).val = 1 := rfl
  rw [ival_add _ _ (by rw [one]; omega), one]
  omega

private theorem complementaryLaneNonneg (lane : I64) (h : 0 ≤ lane.val ∧ lane.val < 64) :
    0 ≤ (int 64 - lane).val := by
  have sixtyFour : (int 64).val = 64 := rfl
  rw [ival_sub _ _ (by rw [sixtyFour]; omega), sixtyFour]
  omega

private theorem signedGlue_eq (src : Nat) (k finish : I64) (mask : U64)
    (lane : I64) (h : 0 ≤ lane.val ∧ lane.val < 64) :
    JuliaLean.base.bitarray.Models1Group15.glueSrcBitChunks src k finish mask lane =
      JuliaLean.base.bitarray.glueSrcBitChunks src k finish mask lane := by
  simp only [JuliaLean.base.bitarray.Models1Group15.glueSrcBitChunks,
    JuliaLean.base.bitarray.glueSrcBitChunks, fun w : U64 => signedLshr_eq w lane h.1,
    fun w : U64 => signedShl_eq w _ (complementaryLaneNonneg lane h)]

set_option maxRecDepth 8192 in
/-- The forward loop only shifts by nonnegative chunk-lane counts. -/
theorem copyChunks_forward_eq (dest src : Nat) (posD posS count : I64)
    (forward : ¬ (dest = src ∧ posD > posS)) :
    JuliaLean.base.bitarray.Models1Group15.copyChunks dest posD src posS count =
      JuliaLean.base.bitarray.copyChunks dest posD src posS count := by
  by_cases zero : count == int 0
  · simp only [JuliaLean.base.bitarray.Models1Group15.copyChunks,
      JuliaLean.base.bitarray.copyChunks, zero, ite_true]
  · rcases d : getChunksId posD with ⟨d0, ld⟩
    rcases de : getChunksId (posD + count - int 1) with ⟨d1, lde⟩
    rcases s : getChunksId posS with ⟨s0, ls⟩
    rcases se : getChunksId (posS + count - int 1) with ⟨s1, lse⟩
    have hd : 0 ≤ ld.val ∧ ld.val < 64 := by simpa only [d, Prod.snd] using copyLaneBounds posD
    have hde : 0 ≤ lde.val ∧ lde.val < 64 := by
      simpa only [de, Prod.snd] using copyLaneBounds (posD + count - int 1)
    have hs : 0 ≤ ls.val ∧ ls.val < 64 := by simpa only [s, Prod.snd] using copyLaneBounds posS
    have hse : 0 ≤ lse.val ∧ lse.val < 64 := by
      simpa only [se, Prod.snd] using copyLaneBounds (posS + count - int 1)
    simp only [JuliaLean.base.bitarray.Models1Group15.copyChunks,
      JuliaLean.base.bitarray.copyChunks, zero, Bool.false_eq_true, ite_false, dif_neg forward,
      d, de, s, se, fun w : U64 => signedShl_eq w ld hd.1,
      fun w : U64 => signedShl_eq w _ (succLaneNonneg lde hde),
      fun w : U64 => signedShl_eq w ls hs.1,
      fun w : U64 => signedShl_eq w _ (succLaneNonneg lse hse),
      fun w : U64 => signedLshr_eq w _ (complementaryLaneNonneg ld hd),
      fun k finish w => signedGlue_eq src k finish w ls hs]

open _root_.JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group1
  (frontCopyBlock frontCopyStep frontCopyLoop frontCopyRegisters frontCopyFactor resizeFrontLoopUnfold)

set_option maxRecDepth 8192 in
private theorem reverseCopyBlock_eq (chunks : Nat) (pd ps count : I64) (hc : 0 ≤ count.val) :
    bh_copy_block chunks pd ps count = frontCopyBlock chunks pd ps count := by
  rcases d : getChunksId pd with ⟨d0, ld⟩
  rcases de : getChunksId (pd + count - int 1) with ⟨d1, lde⟩
  rcases s : getChunksId ps with ⟨s0, ls⟩
  rcases se : getChunksId (ps + count - int 1) with ⟨s1, lse⟩
  have hd : 0 ≤ ld.val ∧ ld.val < 64 := by simpa only [d, Prod.snd] using copyLaneBounds pd
  have hde : 0 ≤ lde.val ∧ lde.val < 64 := by
    simpa only [de, Prod.snd] using copyLaneBounds (pd + count - int 1)
  have hs : 0 ≤ ls.val ∧ ls.val < 64 := by simpa only [s, Prod.snd] using copyLaneBounds ps
  have hse : 0 ≤ lse.val ∧ lse.val < 64 := by
    simpa only [se, Prod.snd] using copyLaneBounds (ps + count - int 1)
  simp only [bh_copy_block, frontCopyBlock, d, de, s, se, fun w : U64 => signedShl_eq w ld hd.1,
    fun w : U64 => signedShl_eq w _ (succLaneNonneg lde hde),
    fun w : U64 => signedShl_eq w ls hs.1,
    fun w : U64 => signedShl_eq w _ (succLaneNonneg lse hse),
    fun w : U64 => signedLshr_eq w _ (complementaryLaneNonneg ld hd),
    fun w : U64 => signedShl_eq w count hc, fun k finish w => signedGlue_eq chunks k finish w ls hs]

private theorem reverseCopyLoop_eq (chunks : Nat) (pd ps left : I64) :
    bh_copy_loop chunks pd ps (frontCopyRegisters pd ps left) =
      frontCopyLoop chunks pd ps (frontCopyRegisters pd ps left) := by
  have all : ∀ fuel (left : I64), left.val.toNat = fuel →
      bh_copy_loop chunks pd ps (frontCopyRegisters pd ps left) =
        frontCopyLoop chunks pd ps (frontCopyRegisters pd ps left) := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro left size
      unfold bh_copy_loop frontCopyLoop
      conv => lhs; rw [resizeFrontLoopUnfold]
      conv => rhs; rw [resizeFrontLoopUnfold]
      by_cases positive : left > int 0
      · let amount := if left < int 64 then left else int 64
        have amountRange : 0 < amount.val ∧ amount.val ≤ left.val := by
          dsimp only [amount]
          split
          · exact ⟨positive, Int.le_refl _⟩
          · rename_i notSmall
            change ¬ left.val < 64 at notSmall
            exact ⟨by decide, Int.le_of_not_gt notSmall⟩
        have bound := ival_bounds left
        have restValue : (left - amount).val = left.val - amount.val :=
          ival_sub _ _ (by omega)
        have smaller : (left - amount).val.toNat < fuel := by rw [restValue]; omega
        have next := ih _ smaller (left - amount) rfl
        have block := reverseCopyBlock_eq chunks (pd + (left - amount)) (ps + (left - amount))
          amount (Int.le_of_lt amountRange.1)
        simp only [bh_copy_step, frontCopyStep, frontCopyRegisters, positive, ite_true,
          bind_assoc, pure_bind]
        change (_ >>= fun _ => bh_copy_loop chunks pd ps (frontCopyRegisters pd ps (left - amount))) =
          (_ >>= fun _ => frontCopyLoop chunks pd ps (frontCopyRegisters pd ps (left - amount)))
        rw [block, next]
      · simp only [bh_copy_step, frontCopyStep, frontCopyRegisters, positive, ite_false, pure_bind]
  exact all _ left rfl

theorem copyChunksRtol_eq (chunks : Nat) (pd ps count : I64) (order : pd > ps) :
    JuliaLean.base.bitarray.Models1Group15.copyChunksRtol chunks pd ps count =
      JuliaLean.base.bitarray.copyChunksRtol chunks pd ps count := by
  have ne : (pd == ps) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro eq
    subst pd
    exact Int.lt_irrefl _ order
  have notLess : ¬ pd < ps := by
    change ps.val < pd.val at order
    exact Int.not_lt.mpr (Int.le_of_lt order)
  rw [bh_copy_factor chunks pd ps count ne notLess, frontCopyFactor chunks pd ps count ne notLess,
    reverseCopyLoop_eq]

/-- Both copy directions agree with the word model on the shift counts used by the loop. -/
theorem copyChunks_native_eq (dest src : Nat) (pd ps count : I64) :
    JuliaLean.base.bitarray.Models1Group15.copyChunks dest pd src ps count =
      JuliaLean.base.bitarray.copyChunks dest pd src ps count := by
  by_cases reverse : dest = src ∧ pd > ps
  · rw [reverse.1]
    by_cases zero : count == int 0
    · simp only [JuliaLean.base.bitarray.Models1Group15.copyChunks,
        JuliaLean.base.bitarray.copyChunks, zero, ite_true]
    · have direction : True ∧ pd > ps := ⟨trivial, reverse.2⟩
      simp only [JuliaLean.base.bitarray.Models1Group15.copyChunks,
        JuliaLean.base.bitarray.copyChunks, zero, Bool.false_eq_true, ite_false, dif_pos direction,
        copyChunksRtol_eq src pd ps count reverse.2]
  · exact copyChunks_forward_eq dest src pd ps count reverse

theorem unsafePackedCopy_word_run {N M : Nat} (dest : BitArray N) (src : BitArray M)
    (pd ps count : I64) (before after : MutableMemory U64)
    (run : (JuliaLean.base.bitarray.copyChunks dest.chunks pd src.chunks ps count).run before =
      (.ok (), after)) :
    (JuliaLean.base.bitarray.Models1Group15.unsafeCopytoPacked dest pd src ps count).run before =
      (.ok dest, after) := by
  simp only [JuliaLean.base.bitarray.Models1Group15.unsafeCopytoPacked,
    JuliaLean.base.number.convertSame, JuliaLean.base.bitarray.Models1Group15.copyToBitArrayChunks,
    copyChunks_native_eq, rc_run_bind, run, rc_run_pure]

theorem packed_offset_coordinates {N M : Nat} (dest : BitArray N) (src : BitArray M)
    (pd ps count : I64) (heap : MutableMemory U64)
    (hd : ConsistentPackedArray heap dest) (hs : ConsistentPackedArray heap src)
    (positive : 0 < count.val) (fits : PackedCopyInterval dest pd src ps count) :
    let d := (pd.val - 1).toNat
    let s := (ps.val - 1).toNat
    let n := count.val.toNat
    0 < n ∧ pd = int (d + 1 : Nat) ∧ ps = int (s + 1 : Nat) ∧ count = int n ∧
      d + n ≤ 9223372036854775807 ∧ s + n ≤ 9223372036854775807 ∧
      d + n ≤ 64 * (heap.contents dest.chunks).length ∧
      s + n ≤ 64 * (heap.contents src.chunks).length := by
  obtain ⟨_, pdPos, psPos, hdEnd, hsEnd⟩ := fits.resolve_left (by omega)
  have hdMax := (ival_bounds dest.len).2
  have hsMax := (ival_bounds src.len).2
  have hdCount := hd.2.2.1
  have hsCount := hs.2.2.1
  dsimp only
  refine ⟨by omega, ?_, ?_, ?_, by omega, by omega, by omega, by omega⟩
  · apply Subtype.ext
    rw [packedInt_val _ (by omega)]
    omega
  · apply Subtype.ext
    rw [packedInt_val _ (by omega)]
    omega
  · have bound := (ival_bounds count).2
    apply Subtype.ext
    rw [packedInt_val _ (by omega)]
    omega

private theorem readableWords (heap : MutableMemory U64) (handle : Nat)
    (readable : ReadableChunks heap handle) :
    ∃ words : List U64, words.map some = heap.contents handle := by
  let cells := heap.contents handle
  refine ⟨cells.map (fun c => c.getD (u64 0)), ?_⟩
  calc
    _ = cells.map id := by
      rw [List.map_map]
      apply List.map_congr_left
      intro cell member
      obtain ⟨w, rfl⟩ := readable cell member
      rfl
    _ = cells := List.map_id _

private structure WordWindow (original : MutableMemory U64) (a : Nat) where
  old : List U64
  heap : List U64 → MutableMemory U64
  initial : heap old = original
  contents : ∀ ws, ws.length = old.length → (heap ws).contents a = ws.map some
  frame : ∀ ws, ws.length = old.length → DestinationFrame original (heap ws) a
  read : ∀ ws j, ws.length = old.length → j < old.length →
    (mutableGet a (int (j + 1 : Nat))).run (heap ws) = (.ok (ws.getD j (u64 0)), heap ws)
  write : ∀ ws j w, ws.length = old.length → j < old.length →
    (mutableSet a w (int (j + 1 : Nat))).run (heap ws) = (.ok (), heap (ws.set j w))

private theorem wordWindow_address (off i : I64) (j : Nat) (ho : 1 ≤ off.val)
    (index : i.val = (j : Int) + 1) :
    (off.val - 1 + i.val - 1).toNat = (off.val - 1).toNat + j := by
  rw [index]
  omega

private theorem wordWindow_index (n i : I64) (j : Nat) (inside : j < n.val.toNat)
    (index : i.val = (j : Int) + 1) : 1 ≤ i.val ∧ i.val ≤ n.val := by
  rw [index]
  omega

private noncomputable def wordWindow (original : MutableMemory U64) (a : Nat)
    (valid : original.validVector a) (readable : ReadableChunks original a) : WordWindow original a := by
  classical
  let mem := (validVector_vecAt valid).choose
  let hoff := (validVector_vecAt valid).choose_spec
  let off := hoff.choose
  let hn := hoff.choose_spec
  let n := hn.choose
  let hslots := hn.choose_spec
  let slots := hslots.choose
  have vec : VecAt original a mem off n slots := hslots.choose_spec
  let old := (readableWords original a readable).choose
  have image : old.map some = original.contents a := (readableWords original a readable).choose_spec
  let start := (off.val - 1).toNat
  let pre := slots.take start
  let post := (slots.drop start).drop n.val.toNat
  let fill (ws : List U64) := pre ++ (ws.map some ++ post)
  let heap (ws : List U64) := {original with memories := original.memories.set mem (fill ws)}
  have ho := vec.2.2.1
  have hn := vec.2.2.2.1
  have hf := vec.2.2.2.2.1
  have lookup := List.getElem?_eq_some_iff.mp vec.2.1
  let hm := lookup.choose
  have oldMemory := lookup.choose_spec
  have preLen : pre.length = start := by
    simp only [pre, List.length_take]
    apply Nat.min_eq_left
    change (off.val - 1).toNat ≤ slots.length
    omega
  have oldLen : old.length = n.val.toNat := by
    rw [← List.length_map some, image, contents_length_of_vec vec]
  have oldFill : fill old = slots := by
    unfold fill
    rw [image, vec.contents]
    change slots.take start ++ ((slots.drop start).take n.val.toNat ++
      (slots.drop start).drop n.val.toNat) = slots
    rw [List.take_append_drop, List.take_append_drop]
  have initial : heap old = original := by
    have restore : original.memories.set mem slots = original.memories := by
      rw [← oldMemory, List.set_getElem_self hm]
    simp only [heap, oldFill, restore]
  have capacity (ws : List U64) (length : ws.length = old.length) : (fill ws).length = slots.length := by
    rw [← oldFill]
    simp only [fill, List.length_append, List.length_map, length]
  have memory (ws : List U64) : (heap ws).memories[mem]? = some (fill ws) :=
    List.getElem?_set_self hm
  have vecAt (ws : List U64) (length : ws.length = old.length) :
      VecAt (heap ws) a mem off n (fill ws) := by
    exact ⟨vec.1, memory ws, ho, hn, by rw [capacity ws length]; exact hf,
      by rw [capacity ws length]; exact vec.2.2.2.2.2⟩
  have contents (ws : List U64) (length : ws.length = old.length) :
      (heap ws).contents a = ws.map some := by
    rw [(vecAt ws length).contents, vwWindow, ← show pre.length = (off.val - 1).toNat from preLen]
    change ((pre ++ (ws.map some ++ post)).drop pre.length).take n.val.toNat = _
    rw [List.drop_left]
    exact List.take_left' (by rw [List.length_map, length, oldLen])
  refine ⟨old, heap, initial, contents, ?_, ?_, ?_⟩
  · intro ws length
    have elsewhere (m : Nat) (h : mem ≠ m) : (heap ws).memories[m]? = original.memories[m]? :=
      List.getElem?_set_ne h
    refine ⟨⟨rfl, List.length_set, ?_⟩, ?_⟩
    · intro m
      by_cases h : mem = m
      · subst m
        rw [memory ws, vec.2.1, Option.map_some, Option.map_some, capacity ws length]
      · rw [elsewhere m h]
    · intro header eq _ m pos outside
      have he : header = ⟨(mem, off), n⟩ := Option.some.inj (eq.symm.trans vec.1)
      subst header
      by_cases h : mem = m
      · subst m
        change mem ≠ mem ∨ (pos : Int) + 1 < off.val ∨ off.val + n.val ≤ (pos : Int) + 1 at outside
        rw [StoredCell, StoredCell, memory ws, vec.2.1, Option.bind_some, Option.bind_some, ← oldFill]
        rcases outside.resolve_left (fun h => h rfl) with before | after
        · have hp : pos < pre.length := by rw [preLen]; dsimp only [start]; omega
          simp only [fill, List.getElem?_append_left hp]
        · have hp : pre.length + ws.length ≤ pos := by
            rw [preLen, length, oldLen]; dsimp only [start]; omega
          have newPos : (pre ++ ws.map some).length ≤ pos := by simpa only [List.length_append, List.length_map] using hp
          have oldPos : (pre ++ old.map some).length ≤ pos := by
            simpa only [List.length_append, List.length_map, ← length] using hp
          simp only [fill, ← List.append_assoc, List.getElem?_append_right newPos,
            List.getElem?_append_right oldPos, List.length_append, List.length_map, length]
      · simp only [StoredCell, elsewhere m h]
  · intro ws j length inside
    apply contents_read _ _ _ _ (vecAt ws length).valid
    have hj : j < ws.length := by omega
    simp only [contents ws length, List.getElem?_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
  · intro ws j w length inside
    have nj : j < n.val.toNat := by omega
    have bound := (ival_bounds n).2
    have index : (int (j + 1 : Nat)).val = (j : Int) + 1 := by
      simpa only [Int.natCast_add, Int.natCast_one] using packedInt_val (j + 1) (by omega)
    have addr : (off.val - 1 + (int (j + 1 : Nat)).val - 1).toNat = pre.length + j := by
      rw [preLen]
      exact wordWindow_address off _ j ho index
    have inRange := wordWindow_index n _ j nj index
    have write := vwSet_run _ _ _ _ _ _ (vecAt ws length) _ inRange w
    rw [write, addr]
    have hj : j < (ws.map some).length := by rw [List.length_map, length]; exact inside
    simp only [heap, fill, List.set_set, List.set_append_right _ _ (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.set_append_left _ _ hj, List.map_set]

open _root_.JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic2.Group4 (packedBit)

private theorem packedValue_words {N : Nat} (heap : MutableMemory U64) (dest : BitArray N)
    (words : List U64) (contents : heap.contents dest.chunks = words.map some)
    (i : Nat) (inside : i / 64 < words.length) :
    PackedBitValue heap dest i =
      some (if packedBit (words.getD (i / 64) (u64 0)) (i % 64) then 1 else 0) := by
  unfold PackedBitValue
  simp only [contents, List.getElem?_map, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem inside, Option.map_some, Option.getD_some, sp_bit_value]

/-- Both copy directions retain their source snapshot on supported aliases. -/
theorem packed_chunk_transfer {N M : Nat} (dest : BitArray N) (src : BitArray M)
    (d s n : Nat) (before : MutableMemory U64)
    (dv : before.validVector dest.chunks) (dr : ReadableChunks before dest.chunks)
    (sv : before.validVector src.chunks) (sr : ReadableChunks before src.chunks)
    (alias : dest.chunks = src.chunks ∨ DisjointChunkWindows before dest.chunks src.chunks)
    (limD : d + n ≤ 9223372036854775807) (limS : s + n ≤ 9223372036854775807)
    (boundD : d + n ≤ 64 * (before.contents dest.chunks).length)
    (boundS : s + n ≤ 64 * (before.contents src.chunks).length) :
    ∃ after, (JuliaLean.base.bitarray.copyChunks dest.chunks (int (d + 1 : Nat))
      src.chunks (int (s + 1 : Nat)) (int n)).run before = (.ok (), after) ∧
      DestinationFrame before after dest.chunks ∧ ReadableChunks after dest.chunks ∧
      ∀ i : Nat, i < 64 * (before.contents dest.chunks).length →
        PackedBitValue after dest i =
          if d ≤ i ∧ i < d + n then PackedBitValue before src (s + (i - d))
          else PackedBitValue before dest i := by
  by_cases zero : n = 0
  · subst n
    refine ⟨before, ?_, sp_frame_refl before _, dr, ?_⟩
    · exact _root_.JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group2.concat_copy_zero
        dest.chunks src.chunks _ _ before
    · intro i _
      rw [if_neg (by omega)]
  have hn := Nat.pos_of_ne_zero zero
  let dst := wordWindow before dest.chunks dv dr
  let srcWords := (readableWords before src.chunks sr).choose
  have oldD : before.contents dest.chunks = dst.old.map some :=
    (congrArg (fun h : MutableMemory U64 => h.contents dest.chunks) dst.initial).symm.trans
      (dst.contents _ rfl)
  have oldS : before.contents src.chunks = srcWords.map some :=
    (readableWords before src.chunks sr).choose_spec.symm
  rw [oldD, List.length_map] at boundD
  rw [oldS, List.length_map] at boundS
  have packedRun :
    ∃ out, out.length = dst.old.length ∧
      (JuliaLean.base.bitarray.copyChunks dest.chunks (int (d + 1 : Nat))
        src.chunks (int (s + 1 : Nat)) (int n)).run (dst.heap dst.old) = (.ok (), dst.heap out) ∧
      ∀ i, i / 64 < dst.old.length →
        packedBit (out.getD (i / 64) (u64 0)) (i % 64) =
          if d ≤ i ∧ i < d + n then
            packedBit (srcWords.getD ((s + (i - d)) / 64) (u64 0)) ((s + (i - d)) % 64)
          else packedBit (dst.old.getD (i / 64) (u64 0)) (i % 64) := by
    by_cases same : dest.chunks = src.chunks
    · have eq : srcWords = dst.old := by
        apply (List.map_inj_right (f := some) (fun _ _ h => Option.some.inj h)).mp
        rw [← oldS, ← oldD, same]
      by_cases left : d ≤ s
      · apply PushProofHelpersCopy.copyChunks_forward_words dst.heap dest.chunks src.chunks dst.old
          (fun k => srcWords.getD k (u64 0)) d s n limD limS boundD (Or.inr left)
          (fun j ws h hj => dst.read ws j h hj) (fun j ws w h hj => dst.write ws j w h hj)
        intro _ ws j length unwritten k start finish
        have hk : k < dst.old.length := by rw [eq] at boundS; omega
        have orig := dst.read ws k length hk
        rw [unwritten k (by omega) hk] at orig
        rw [← same, eq]
        exact orig
      · obtain ⟨out, len, run, bits⟩ := CopyPushHelpersReverse.copyChunks_rightward_packed
          dst.heap dest.chunks dst.old d s n (by omega) hn limD boundD dst.read dst.write
        rw [← same, eq]
        exact ⟨out, len, run, fun i _ => bits i⟩
    · have apart := alias.resolve_left same
      apply PushProofHelpersCopy.copyChunks_forward_words dst.heap dest.chunks src.chunks dst.old
        (fun k => srcWords.getD k (u64 0)) d s n limD limS boundD (Or.inl same)
        (fun j ws h hj => dst.read ws j h hj) (fun j ws w h hj => dst.write ws j w h hj)
      intro _ ws _ length _ k _ finish
      have inside : k < srcWords.length := by omega
      have frame := dst.frame ws length
      apply contents_read _ _ _ _ (bh_shape_preserves_valid frame.1 _ sv)
      rw [frame_source frame dv sv apart, oldS]
      simp only [List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside,
        Option.map_some, Option.getD_some]
  obtain ⟨out, length, run, bits⟩ := packedRun
  have run' := (congrArg (fun h =>
    (JuliaLean.base.bitarray.copyChunks dest.chunks (int (d + 1 : Nat))
      src.chunks (int (s + 1 : Nat)) (int n)).run h) dst.initial).symm.trans run
  have contents := dst.contents out length
  refine ⟨_, run', dst.frame out length, ?_, ?_⟩
  · intro cell member
    rw [contents] at member
    obtain ⟨w, _, eq⟩ := List.mem_map.mp member
    exact ⟨w, eq.symm⟩
  · intro i inside
    rw [oldD, List.length_map] at inside
    rw [packedValue_words _ _ out contents i (by omega), bits i (by omega)]
    by_cases copy : d ≤ i ∧ i < d + n
    · simp only [if_pos copy]
      rw [packedValue_words _ _ _ oldS _ (by omega)]
    · simp only [if_neg copy]
      exact (packedValue_words _ _ _ oldD _ (by omega)).symm

theorem packed_offset_positive_transfer {N M : Nat} (dest : BitArray N) (src : BitArray M)
    (pd ps count : I64) (before : MutableMemory U64)
    (hd : ConsistentPackedArray before dest) (hs : ConsistentPackedArray before src)
    (alias : dest.chunks = src.chunks ∨ DisjointChunkWindows before dest.chunks src.chunks)
    (positive : 0 < count.val) (fits : PackedCopyInterval dest pd src ps count) :
    ∃ after, (JuliaLean.base.bitarray.Models1Group15.unsafeCopytoPacked dest pd src ps count).run before =
      (.ok dest, after) ∧ DestinationFrame before after dest.chunks ∧ ReadableChunks after dest.chunks ∧
      ∀ i : Nat, i < 64 * (before.contents dest.chunks).length →
        PackedBitValue after dest i =
          if pd.val - 1 ≤ (i : Int) ∧ (i : Int) < pd.val - 1 + count.val then
            PackedBitValue before src ((i : Int) - pd.val + ps.val).toNat
          else PackedBitValue before dest i := by
  let d := (pd.val - 1).toNat
  let s := (ps.val - 1).toNat
  let n := count.val.toNat
  have coordinates := packed_offset_coordinates dest src pd ps count before hd hs positive fits
  change 0 < n ∧ pd = int (d + 1 : Nat) ∧ ps = int (s + 1 : Nat) ∧ count = int n ∧
    d + n ≤ 9223372036854775807 ∧ s + n ≤ 9223372036854775807 ∧
    d + n ≤ 64 * (before.contents dest.chunks).length ∧
    s + n ≤ 64 * (before.contents src.chunks).length at coordinates
  obtain ⟨_, heD, heS, heN, limD, limS, boundD, boundS⟩ := coordinates
  obtain ⟨_, pdPos, psPos, _, _⟩ := fits.resolve_left (by omega)
  obtain ⟨after, run, frame, readable, bits⟩ :=
    packed_chunk_transfer dest src d s n before hd.2.1 hd.2.2.2.1 hs.2.1 hs.2.2.2.1
      alias limD limS boundD boundS
  refine ⟨after, unsafePackedCopy_word_run dest src pd ps count before after
    (by rw [heD, heS, heN]; exact run), frame, readable, ?_⟩
  intro i inside
  have sameInterval : (pd.val - 1 ≤ (i : Int) ∧ (i : Int) < pd.val - 1 + count.val) ↔
      d ≤ i ∧ i < d + n := by dsimp only [d, n]; omega
  rw [bits i inside]
  simp only [sameInterval]
  by_cases copy : d ≤ i ∧ i < d + n
  · have here := copy.1
    have shift : ((i : Int) - pd.val + ps.val).toNat = s + (i - d) := by
      dsimp only [d] at here
      dsimp only [s, d]
      omega
    simp only [if_pos copy, shift]
  · simp only [if_neg copy]

theorem copy_boundary_run {N M : Nat} (s : MutableMemory U64) (dest : BitArray N)
    (src : BitArray M) (hd : s.validVector dest.chunks) (hs : s.validVector src.chunks)
    (rd : ReadableChunks s dest.chunks) (rs : ReadableChunks s src.chunks)
    (apart : DisjointChunkWindows s dest.chunks src.chunks)
    (fits : src.len.val ≤ dest.len.val)
    (fitsChunks : (s.contents src.chunks).length ≤ (s.contents dest.chunks).length)
    (nonempty : 0 < (s.contents src.chunks).length) :
    let j := (s.contents src.chunks).length - 1
    ∃ t wordD wordS,
      (JuliaLean.base.bitarray.Models1Group15.copyto dest src).run s = (.ok dest, t) ∧
      DestinationFrame s t dest.chunks ∧
      (s.contents dest.chunks)[j]? = some (some wordD) ∧
      (s.contents src.chunks)[j]? = some (some wordS) ∧
      ∀ k, (t.contents dest.chunks)[k]? =
        if k < j then (s.contents src.chunks)[k]?
        else if k = j then some (some (if src.len == dest.len then wordS else
          or_int (and_int (not_int (maskEndArray src)) wordD) (and_int (maskEndArray src) wordS)))
        else (s.contents dest.chunks)[k]? := by
  let sn := (s.contents src.chunks).length
  let dn := (s.contents dest.chunks).length
  let j := sn - 1
  have hb := window_length_bound s dest.chunks hd
  have hb' := window_length_bound s src.chunks hs
  have hj : j < sn := by dsimp only [j, sn]; omega
  have hjd : j < dn := by omega
  have hdn := contents_length_run s dest.chunks hd
  have hsn := contents_length_run s src.chunks hs
  have index : int (j + 1 : Nat) = int sn := by
    rw [show j + 1 = sn by omega]
  have count : ¬ int dn < int sn := by
    change ¬ (int (dn : Int)).val < (int (sn : Int)).val
    rw [packedInt_val dn hb, packedInt_val sn hb']
    omega
  have snPos : (int sn == int 0) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro h
    have val := congrArg Subtype.val h
    rw [packedInt_val sn hb'] at val
    change (sn : Int) = 0 at val
    omega
  obtain ⟨mid, loop, frame, bulk⟩ := copy_words s dest.chunks src.chunks hd hs apart rs
    (List.range j) s (sp_frame_refl s _) (by
      intro k hk
      have := List.mem_range.mp hk
      exact ⟨by omega, by omega⟩)
  obtain ⟨wordD, readD⟩ := readable_cell s dest.chunks j rd hjd
  obtain ⟨wordS, readS⟩ := readable_cell s src.chunks j rs hj
  have remainingD : (mid.contents dest.chunks)[j]? = some (some wordD) := by
    rw [bulk, if_neg (by simpa only [List.mem_range] using Nat.lt_irrefl j), readD]
  have remainingS := frame_source frame hd hs apart
  have getD := contents_read mid dest.chunks j wordD
    (bh_shape_preserves_valid frame.1 _ hd) remainingD
  have getS := contents_read mid src.chunks j wordS
    (bh_shape_preserves_valid frame.1 _ hs) (by rw [remainingS]; exact readS)
  let w := if src.len == dest.len then wordS else or_int
    (and_int (not_int (maskEndArray src)) wordD) (and_int (maskEndArray src) wordS)
  have len := frame_window_length frame hd
  obtain ⟨out, set, cells, _, frameOut⟩ :=
    write_window mid dest.chunks j w (bh_shape_preserves_valid frame.1 _ hd) (by rwa [len])
  have sub : int sn - int 1 = int j := by
    apply Subtype.ext
    change wrapInt .i64 ((int (sn : Int)).val - 1) = wrapInt .i64 (j : Int)
    rw [packedInt_val sn hb']
    exact congrArg (wrapInt .i64) (by omega)
  have runs : (forIn (intRange (int 1) (int sn - int 1)) PUnit.unit (fun i _ => do
      mutableSet dest.chunks (← mutableGet src.chunks i) i
      pure (ForInStep.yield PUnit.unit))).run s = (.ok PUnit.unit, mid) := by
    rw [sub, packedObserve_intRange j (by omega)]
    change (forIn ((List.range j).map (fun k => int (k + 1 : Nat))) PUnit.unit
      (fun i _ => copyWord dest.chunks src.chunks i)).run s = _
    exact loop
  rw [index] at getD getS set
  let source : BitArray N := ⟨src.chunks, src.len, src.dims⟩
  have hrun : (bitArrayCopyto dest source).run s = (.ok dest, out) :=
    copy_from_runs dest source (int dn) (int sn) wordD wordS s mid out
      (Int.not_lt.mpr fits) count snPos hdn hsn runs getD getS set
  refine ⟨out, wordD, wordS, hrun, bh_frame_trans frame frameOut, readD, readS, ?_⟩
  intro k
  rw [cells]
  by_cases eq : k = j
  · subst k
    rw [List.getElem?_set_self (show j < (mid.contents dest.chunks).length by rwa [len]),
      if_neg (Nat.lt_irrefl j), if_pos rfl]
  · rw [List.getElem?_set_ne (Ne.symm eq), bulk]
    simp only [List.mem_range]
    by_cases earlier : k < j
    · rw [if_pos earlier, if_pos earlier]
    · rw [if_neg earlier, if_neg earlier, if_neg eq]

open JuliaLean.Derived.Topic2.Group4 (packedMask_last_bit packedBit_or shape_run_bind shape_run_pure)
open JuliaLean.Derived.Topic3.Group1 (scalar_packedBit_and scalar_packedBit_not)

private theorem read_bit_copy {N M : Nat} (s t : MutableMemory U64)
    (d : BitArray N) (a : BitArray M) (sz : 0 < a.len.val.toNat)
    (count : (s.contents a.chunks).length = wordCount a.len.val.toNat)
    (j : Nat) (hj : j = (s.contents a.chunks).length - 1)
    (wD wS : U64) (oldD : (s.contents d.chunks)[j]? = some (some wD))
    (oldS : (s.contents a.chunks)[j]? = some (some wS))
    (cells : ∀ k, (t.contents d.chunks)[k]? =
      if k < j then (s.contents a.chunks)[k]?
      else if k = j then some (some (if a.len == d.len then wS else
        or_int (and_int (not_int (maskEndArray a)) wD) (and_int (maskEndArray a) wS)))
      else (s.contents d.chunks)[k]?)
    (i : Nat) :
    PackedBitValue t d i =
      if i < a.len.val.toNat ∨ a.len = d.len ∧ i / 64 = j then PackedBitValue s a i
      else PackedBitValue s d i := by
  have hj' : j = wordCount a.len.val.toNat - 1 := hj.trans (congrArg (· - 1) count)
  have below (h : i / 64 < j) : i < a.len.val.toNat := by
    unfold wordCount at hj'
    omega
  have above (h : j < i / 64) : ¬ i < a.len.val.toNat := by
    unfold wordCount at hj'
    omega
  unfold PackedBitValue
  rw [cells]
  by_cases early : i / 64 < j
  · simp only [early, below early, true_or, ite_true]
  · rw [if_neg early]
    by_cases boundary : i / 64 = j
    · rw [if_pos boundary, boundary, oldD, oldS]
      by_cases equal : a.len = d.len
      · simp only [equal, beq_self_eq_true, ite_true, eq_self, and_self, or_true]
      · have beq : (a.len == d.len) = false := beq_eq_false_iff_ne.mpr equal
        have nativeEq : int a.len.val.toNat = a.len := by
          apply Subtype.ext
          change wrapInt .i64 ((a.len.val.toNat : Nat) : Int) = a.len.val
          rw [Int.toNat_of_nonneg (by omega : 0 ≤ a.len.val), wrapInt_of_inRange .i64 _ a.len.property]
        have hmax := ival_bounds a.len
        have mask := packedMask_last_bit a.len.val.toNat (i % 64) sz (by omega)
        rw [nativeEq, ← hj'] at mask
        have key : j * 64 + i % 64 = i := by omega
        rw [key] at mask
        simp only [equal, false_and, or_false, beq, Bool.false_eq_true, ite_false]
        rw [sp_bit_value, packedBit_or, scalar_packedBit_and, scalar_packedBit_and,
          scalar_packedBit_not _ _ (by omega), show maskEndArray a = maskEnd a.len by rfl, mask]
        by_cases inside : i < a.len.val.toNat
        · simp only [inside, decide_true, Bool.not_true, Bool.false_and, Bool.true_and,
            Bool.false_or, ite_true, ← sp_bit_value]
        · simp only [inside, decide_false, Bool.not_false, Bool.true_and, Bool.false_and,
            Bool.or_false, ite_false, ← sp_bit_value]
    · have late : j < i / 64 := by omega
      rw [if_neg boundary, if_neg (fun h => h.elim (above late) (fun h => boundary h.2))]

theorem copyto_nonoverlapping_values : CopytoNonoverlappingValues := by
  intro N M dest src state hd hs apart
  dsimp only
  by_cases long : src.len.val > dest.len.val
  · rw [if_pos long]
    exact (Models1G15CopytoFrame_proven N M dest src state).1 long
  · rw [if_neg long]
    obtain ⟨nd, vd, lenD, readD, padD⟩ := hd
    obtain ⟨ns, vs, lenS, readS, padS⟩ := hs
    have size : src.len.val.toNat ≤ dest.len.val.toNat := by omega
    by_cases zero : (state.contents src.chunks).length = 0
    · have zeroVal : src.len.val.toNat = 0 := by omega
      have source := contents_length_run state src.chunks vs
      have destLen := contents_length_run state dest.chunks vd
      rw [zero] at source
      change (mutableLength src.chunks).run state = (.ok (int 0), state) at source
      have positiveDest : ¬ int (state.contents dest.chunks).length < int 0 := by
        change ¬ (int ((state.contents dest.chunks).length : Int)).val < (int 0).val
        rw [packedInt_val _ (window_length_bound state _ vd)]
        change ¬ (Int.ofNat _) < 0
        exact Int.not_lt.mpr (Int.natCast_nonneg _)
      have run : (JuliaLean.base.bitarray.Models1Group15.copyto dest src).run state = (.ok dest, state) := by
        have no : ¬ src.len > dest.len := long
        simp only [JuliaLean.base.bitarray.Models1Group15.copyto, bitArrayCopyto, no, ite_false,
          shape_run_bind, shape_run_pure, destLen, source, positiveDest, beq_self_eq_true, ite_true]
      rw [run]
      refine ⟨rfl, sp_frame_refl state _, ⟨nd, vd, lenD, readD, padD⟩, rfl, ?_⟩
      intro i _
      simp only [zeroVal, Nat.not_lt_zero, ite_false]
    · have sourcePos : 0 < src.len.val.toNat := by omega
      have chunks : (state.contents src.chunks).length ≤ (state.contents dest.chunks).length := by omega
      obtain ⟨out, wD, wS, run, frame, oldD, oldS, cells⟩ :=
        copy_boundary_run state dest src vd vs readD readS apart (by omega) chunks (by omega)
      rw [run]
      have dstlen := frame_window_length frame vd
      have semantic := read_bit_copy state out dest src sourcePos lenS _ rfl wD wS oldD oldS cells
      have valid := bh_shape_preserves_valid frame.1 _ vd
      refine ⟨rfl, frame, ⟨nd, valid, dstlen.trans lenD, ?_, ?_⟩,
        frame_source frame vd vs apart, ?_⟩
      · intro cell mem
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp mem
        rw [cells] at hk
        split at hk
        · rename_i h
          have existsWord := readable_cell state src.chunks k readS (by omega)
          obtain ⟨word, known⟩ := existsWord
          rw [known] at hk
          exact ⟨word, (Option.some.inj hk).symm⟩
        · split at hk
          · exact ⟨_, (Option.some.inj hk).symm⟩
          · exact readD cell (List.mem_iff_getElem?.mpr ⟨k, hk⟩)
      · intro i low high
        rw [dstlen] at high
        rw [semantic]
        by_cases equal : src.len = dest.len
        · by_cases edge : i / 64 = (state.contents src.chunks).length - 1
          · rw [if_pos (.inr ⟨equal, edge⟩)]
            apply padS
            · simpa only [equal] using low
            · rw [lenS, equal, ← lenD]
              exact high
          · rw [if_neg (by rw [equal]; simp only [edge, and_false, or_false]; omega)]
            exact padD i low high
        · rw [if_neg (by simp only [equal, false_and, or_false]; omega)]
          exact padD i low high
      · intro i hi
        rw [semantic]
        by_cases inside : i < src.len.val.toNat
        · rw [if_pos inside, if_pos (.inl inside)]
        · rw [if_neg inside, if_neg (fun h => h.elim inside (fun eq =>
            inside (by simpa only [eq.1] using hi)))]

section ListModelDiagnostics

open JuliaLean.Proofs.base.bitarray

private theorem observation_length {N : Nat} (state : State) (out : BitArray N) :
    (bitValues state out).length = out.len.val.toNat := by
  simp only [bitValues, List.length_map, List.length_range]

private theorem packedCopyObservedLength (dest src : List Bool) (fits : src.length ≤ dest.length)
    (accepted : BitArrayCopytoAgreesAt dest src) :
    dest.length ≤ 9223372036854775807 := by
  unfold BitArrayCopytoAgreesAt at accepted
  dsimp only at accepted
  rw [if_pos fits] at accepted
  split at accepted
  · rename_i output _
    have lengths := congrArg List.length accepted
    rw [observation_length, List.length_append, List.length_drop, Nat.add_sub_of_le fits] at lengths
    have limit := ival_bounds output.len
    omega
  · exact False.elim accepted

/-- The list harness admits destination lengths larger than a native result can represent. -/
theorem packed_copy_unrepresentable_destination : ¬ BitArrayCopytoAgrees := by
  intro h
  have impossible (dest : List Bool) (len : dest.length = 9223372036854775808) : False := by
    have bound := packedCopyObservedLength dest [] (Nat.zero_le _) (h dest [])
    omega
  exact impossible (List.replicate _ false) List.length_replicate

/-- The zero-length fast path retains a destination whose list length wrapped to zero. -/
theorem abstract_copy_unrepresentable_destination : ¬ AbstractArrayCopyAgrees := by
  intro h
  let dest := List.replicate 18446744073709551616 false
  have len : dest.length = 18446744073709551616 := List.length_replicate
  have accepted := h [] dest (Nat.zero_le _)
  unfold AbstractArrayCopyAgreesAt abstractArrayCopyProgram at accepted
  simp only [List.length_nil, copytoBitArrayFromAbstract, beq_self_eq_true, ite_true,
    shape_run_pure, abstractArrayCopyResult, List.nil_append, List.drop_zero] at accepted
  have lengths := congrArg List.length accepted
  rw [observation_length] at lengths
  change (int (dest.length : Int)).val.toNat = dest.length at lengths
  rw [len] at lengths
  change (0 : Nat) = 18446744073709551616 at lengths
  cases lengths

/-- No native packed result can have the full mathematical list length. -/
theorem conversions_unrepresentable_length : ¬ ArrayConversionsKeepBits := by
  intro h
  have impossible (xs : List Bool) (len : xs.length = 9223372036854775808)
      (forward : Except Error Nat × State) (reverse : Except Error BitVector × State) :
      ¬ arrayConversionsResult xs forward reverse := by
    intro accepted
    cases hf : forward.1 <;> cases hr : reverse.1 <;>
      simp only [arrayConversionsResult, hf, hr] at accepted
    rename_i _ out
    have lengths := congrArg List.length accepted.2
    simp only [bitValues, List.length_map, List.length_range, len] at lengths
    have bound := ival_bounds out.len
    omega
  have bad (xs : List Bool) (len : xs.length = 9223372036854775808) : False := by
    have accepted := h xs
    unfold ArrayConversionsKeepBitsAt at accepted
    exact impossible xs len _ _ accepted
  exact bad (List.replicate _ false) List.length_replicate

section AppendPreflight

open JuliaLean.base.bitarray.Models1Group15

theorem append_prepend_zero (runtime : AllocationData) (target items : Ref 1) (B I : BitVector)
    (state : ObjectState) (hb : ObjectContains state target B)
    (hi : ObjectContains state items I) (hz : I.len.val = 0) :
    (append runtime target items).run state = (.ok target, state) ∧
    (prepend runtime target items).run state = (.ok target, state) := by
  have he : (I.len == int 0) = true := beq_iff_eq.mpr (Subtype.ext hz)
  constructor <;>
    simp only [append, prepend, rc_run_bind, rc_readObject state target B hb,
      rc_readObject state items I hi, bitArrayLength, he, ite_true, rc_run_pure]

theorem append_prepend_overflow (runtime : AllocationData) (target items : Ref 1) (B I : BitVector)
    (state : ObjectState) (hb : ObjectContains state target B)
    (hi : ObjectContains state items I) (hn : I.len.val ≠ 0)
    (ho : B.len.val + I.len.val < IntTy.min .i64 ∨
      IntTy.max .i64 < B.len.val + I.len.val) :
    (append runtime target items).run state = (.error .overflow, state) ∧
    (prepend runtime target items).run state = (.error .overflow, state) := by
  have hn' : (I.len == int 0) = false :=
    beq_eq_false_iff_ne.mpr (fun h => hn (congrArg Subtype.val h))
  have bounds : ¬ (-9223372036854775808 ≤ B.len.val + I.len.val ∧
      B.len.val + I.len.val ≤ 9223372036854775807) := by
    change B.len.val + I.len.val < -9223372036854775808 ∨
      9223372036854775807 < B.len.val + I.len.val at ho
    omega
  have hAdd : ((rawChunkStorage runtime).checkedAdd B.len I.len).run state.memory =
      (.error .overflow, state.memory) :=
    opusGrowth.ms_checkedAdd_overflow (layout := .ofRuntime uint64Layout) state.memory B.len I.len bounds
  have hlift : (liftBit ((rawChunkStorage runtime).checkedAdd B.len I.len)).run state =
      (.error .overflow, state) := by
    rw [rc_liftBit, hAdd]
  constructor <;>
    simp only [append, prepend, rc_run_bind, rc_readObject state target B hb,
      rc_readObject state items I hi, bitArrayLength, hn', Bool.false_eq_true, ite_false, hlift]

def committedObjects (state : ObjectState) (target : Ref 1) (B : BitVector)
    (n : I64) : List (Sigma BitArray) :=
  state.objects.set target.identity ⟨1, { B with len := n }⟩

theorem concat_read_committed (state : ObjectState) (target items : Ref 1)
    (B I : BitVector) (n : I64) (hb : ObjectContains state target B)
    (hi : ObjectContains state items I) :
    ∃ current : BitVector, current.chunks = I.chunks ∧ ∀ mem : MutableMemory U64,
      ObjectContains ⟨mem, committedObjects state target B n⟩ items current := by
  by_cases same : target = items
  · subst items
    have eq : B = I := by
      have run := rc_readObject state target I hi
      rw [rc_readObject state target B hb] at run
      exact Except.ok.inj (congrArg Prod.fst run)
    subst I
    exact ⟨{ B with len := n }, rfl, fun _ => sp_object_set_contains state target B _ hb⟩
  · have different : target.identity ≠ items.identity := by
      intro eq
      cases target
      cases items
      cases eq
      exact same rfl
    refine ⟨I, rfl, fun _ => ?_⟩
    unfold ObjectContains at hi
    unfold ObjectContains committedObjects
    simpa only [List.getElem?_set_ne different] using hi

def concatCopy (front : Bool) (B I : BitVector) : BitMutationM Unit := do
  if front then
    JuliaLean.base.bitarray.Models1Group15.copyChunks B.chunks
      (int 1 + I.len) B.chunks (int 1) B.len
  JuliaLean.base.bitarray.Models1Group15.copyChunks B.chunks
    (if front then int 1 else B.len + int 1) I.chunks (int 1) I.len

/-- If no chunk growth is required, both operations commit the same header before copying. -/
theorem append_prepend_no_growth_run (runtime : AllocationData) (target items : Ref 1)
    (B I : BitVector) (state : ObjectState) (hb : ObjectContains state target B)
    (hi : ObjectContains state items I) (hn : I.len.val ≠ 0)
    (fit : -9223372036854775808 ≤ B.len.val + I.len.val ∧
      B.len.val + I.len.val ≤ 9223372036854775807)
    (valid : state.memory.validVector B.chunks)
    (cap : ¬ numBitChunks (B.len + I.len) > int (state.memory.contents B.chunks).length)
    (front : Bool) :
    ((if front then prepend runtime target items else append runtime target items).run state) =
      let result := (concatCopy front B I).run state.memory
      (result.1.map (fun _ => target),
        ⟨result.2, committedObjects state target B (B.len + I.len)⟩) := by
  have hn' : (I.len == int 0) = false :=
    beq_eq_false_iff_ne.mpr (fun h => hn (congrArg Subtype.val h))
  have add : ((rawChunkStorage runtime).checkedAdd B.len I.len).run state.memory =
      (.ok (B.len + I.len), state.memory) :=
    ms_checkedAdd_run (layout := .ofRuntime uint64Layout) state.memory B.len I.len fit
  have len := contents_length_run state.memory B.chunks valid
  obtain ⟨current, chunks, hc⟩ :=
    concat_read_committed state target items B I (B.len + I.len) hb hi
  have read (mem : MutableMemory U64) :=
    rc_readObject ⟨mem, committedObjects state target B (B.len + I.len)⟩ items current (hc mem)
  have same : ({ state with memory := state.memory } : ObjectState) = state := by
    cases state
    rfl
  cases front <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, append, prepend, rc_run_bind,
      rc_readObject state target B hb, rc_readObject state items I hi, rc_liftBit, bitArrayLength,
      hn', Bool.false_eq_true, add, len, same, cap, rc_run_pure, sp_setObjectLength_run state target B _ hb,
      show state.objects.set target.identity ⟨1, { B with len := B.len + I.len }⟩ =
        committedObjects state target B (B.len + I.len) from rfl,
      concatCopy, pure_bind]
  · simp only [read, chunks, rc_liftBit]
    cases hr : (JuliaLean.base.bitarray.Models1Group15.copyChunks
      B.chunks (B.len + int 1) I.chunks (int 1) I.len).run state.memory with
    | mk result mem => cases result <;> rfl
  · cases hs : (JuliaLean.base.bitarray.Models1Group15.copyChunks
      B.chunks (int 1 + I.len) B.chunks (int 1) B.len).run state.memory with
    | mk result mem =>
      cases result with
      | error _ => rfl
      | ok _ =>
        simp only [read, chunks, rc_liftBit]
        cases hr : (JuliaLean.base.bitarray.Models1Group15.copyChunks
          B.chunks (int 1) I.chunks (int 1) I.len).run mem with
        | mk result out => cases result <;> rfl

private theorem concat_copy_frame (front : Bool) (B I : BitVector) (s : MutableMemory U64) :
    DestinationFrame s ((concatCopy front B I).run s).2 B.chunks := by
  let P := fun after => DestinationFrame s after B.chunks
  have post dest off source start count (same : dest = B.chunks) :
      rc_actionPost P (fun _ => True)
        (JuliaLean.base.bitarray.Models1Group15.copyChunks dest off source start count) := by
    subst dest
    exact bh_copy_chunks_post P _ _ _ _ _ (bh_ap_frame_set s B.chunks)
  have frame : rc_actionPost P (fun _ => True) (concatCopy front B I) := by
    cases front
    · simpa only [concatCopy, Bool.false_eq_true, ite_false, pure_bind] using
        post B.chunks (B.len + int 1) I.chunks (int 1) I.len rfl
    · simp only [concatCopy, ite_true]
      exact rc_ap_bind P _ _ _ (post B.chunks (int 1 + I.len) B.chunks (int 1) B.len rfl)
        (fun _ => post B.chunks (int 1) I.chunks (int 1) I.len rfl)
  exact (frame s (sp_frame_refl s B.chunks)).1

private theorem concat_memories_other {s after : MutableMemory U64} {a : Nat}
    (frame : DestinationFrame s after a) (valid : s.validVector a)
    (head : MutableVector) (header : s.arrays[a]? = some head)
    (m : Nat) (apart : m ≠ head.reference.1) :
    after.memories[m]? = s.memories[m]? := by
  have sizes := frame.1.2.2 m
  cases hs : s.memories[m]? <;> cases ht : after.memories[m]? <;>
    simp only [hs, ht, Option.map_none, Option.map_some, Option.some.injEq,
      reduceCtorEq] at sizes ⊢
  rename_i beforeSlots afterSlots
  apply List.ext_getElem?
  intro i
  simpa only [StoredCell, hs, ht, Option.bind_some] using
    frame.2 head header valid m i (Or.inl apart)

theorem append_prepend_no_growth_frame (runtime : AllocationData) (target items : Ref 1)
    (B I : BitVector) (state : ObjectState) (hb : ObjectContains state target B)
    (hi : ObjectContains state items I) (hn : I.len.val ≠ 0)
    (fit : -9223372036854775808 ≤ B.len.val + I.len.val ∧
      B.len.val + I.len.val ≤ 9223372036854775807)
    (valid : state.memory.validVector B.chunks)
    (cap : ¬ numBitChunks (B.len + I.len) > int (state.memory.contents B.chunks).length)
    (front : Bool) :
    let result := (if front then prepend runtime target items else append runtime target items).run state
    VectorMutationFrame state result.2 target B (B.len + I.len) ∧
      ∃ updated : BitVector, ObjectContains result.2 target updated ∧
        updated.len = B.len + I.len ∧ updated.chunks = B.chunks ∧ updated.dims = B.dims := by
  dsimp only
  rw [append_prepend_no_growth_run runtime target items B I state hb hi hn fit valid cap front]
  let after := ((concatCopy front B I).run state.memory).2
  let updated : BitVector := { B with len := B.len + I.len }
  have hc : ObjectContains ⟨after, committedObjects state target B (B.len + I.len)⟩
      target updated := sp_object_set_contains state target B updated hb
  have frame := concat_copy_frame front B I state.memory
  refine ⟨⟨List.length_set, ?_, ⟨updated, hc, rfl, rfl, Or.inr rfl⟩,
    congrArg List.length frame.1.1, ?_, ?_, ?_, ?_, ?_⟩, updated, hc, rfl, rfl, rfl⟩
  · intro j hj
    exact List.getElem?_set_ne (Ne.symm hj)
  · intro j _
    exact congrArg (fun xs : List MutableVector => xs[j]?) frame.1.1
  · exact Nat.le_of_eq frame.1.2.1.symm
  · exact Nat.le_trans (Nat.le_of_eq frame.1.2.1) (Nat.le_succ _)
  · intro m _
    exact frame.1.2.2 m
  · intro head header m _ apart
    exact concat_memories_other frame valid head header m apart

end AppendPreflight

/-- The canonical 65-bit input encounters an unassigned model word on growth. -/
theorem append_prepend_model_unassigned : ¬ AppendPrependAgreesAt [] (List.replicate 65 false) := by
  have witness := _root_.JuliaLean.Derived.Topic5.Group1.copyAudit_append_prepend_canonical65
  dsimp only [vectorBits] at witness
  intro accepted
  unfold AppendPrependAgreesAt at accepted
  dsimp only at accepted
  rw [witness.1, witness.2] at accepted
  exact accepted

end ListModelDiagnostics

end JuliaLean.Proofs.base.bitarray.CopyPushHelpers
