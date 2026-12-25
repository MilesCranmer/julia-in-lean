import JuliaLean.base.operators
import JuliaLean.Proofs.base.bitarray.ReasonableInput
import JuliaLean.base.number
import JuliaLean.base.tuple
import JuliaLean.Core
import JuliaLean.Registry.Types
import JuliaLean.base.array
import JuliaLean.base.int
import JuliaLean.base.bitarray
import JuliaLean.base.checked
import JuliaLean.base.abstractarray
import JuliaLean.base.range
import JuliaLean.Proofs.base.range
import JuliaLean.base.indices
import JuliaLean.Proofs.base.array
import JuliaLean.Proofs.base.bitarray.common.count
import JuliaLean.Proofs.base.bitarray.common.reshape
import JuliaLean.Proofs.base.bitarray.common.shift

namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
namespace JuliaLean.Derived.Topic3.Group1

set_option maxRecDepth 4096

open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray
open JuliaLean.Derived.Topic2.Group4

theorem equalityPublicShape{N : Nat} (xs : List Bool) (dims : List I64)
    (hrank : dims.length = N) (hnonneg : ∀ d ∈ dims, int 0 ≤ d)
    (hnat : dims.foldl (fun total d => total * d.val.toNat) 1 = xs.length)
    (hbound : xs.length ≤ 9223372036854775807) :
    bitArraySizeRanked (⟨0, int xs.length, dims⟩ : BitArray N) = dims := by
  unfold bitArraySizeRanked
  split
  · rename_i hone
    have hrankOne : dims.length = 1 := hrank.trans hone
    cases dims with
    | nil => simp at hrankOne
    | cons d tail =>
      cases tail with
      | cons e rest => simp at hrankOne
      | nil =>
        have hd : 0 ≤ d.val := hnonneg d (by simp)
        have hlen : d.val.toNat = xs.length := by simpa using hnat
        have hval : d.val = (xs.length : Int) := by omega
        have heq : d = int xs.length := by
          apply Subtype.ext
          rw [packedInt_val xs.length hbound]
          exact hval
        simp [heq]
  · rfl

/-- Public shapes decide the unequal-shape branch without inspecting memory. -/
theorem equalityDifferentDims {N M : Nat} (a : BitArray N) (b : BitArray M)
    (chunkEqual : Nat → Nat → BitMutationM Bool) (s : State)
    (h : bitArraySizeRanked a ≠ bitArraySizeRanked b) :
    (bitArrayEqual chunkEqual a b).run s = (.ok false, s) := by
  have hb : (bitArraySizeRanked a != bitArraySizeRanked b) = true := bne_iff_ne.mpr h
  simp only [bitArrayEqual, bitArrayEqualWith, hb, ite_true]
  rfl

/-- Equal-length logical bit sequences are determined by their packed words. -/
theorem packedEncodingInjectiveOfLength (xs ys : List Bool)
    (hlen : xs.length = ys.length) (henc : encodeBits xs = encodeBits ys) : xs = ys := by
  apply List.ext_getElem
  · exact hlen
  · intro i hi hj
    have hc : i / 64 < wordCount xs.length := by
      unfold wordCount
      omega
    have hcy : i / 64 < wordCount ys.length := by
      rw [← hlen]
      exact hc
    have he := congrArg (fun words : List U64 => words[i / 64]?) henc
    simp only [packedPrefix_eq_encode, List.getElem?_map, List.getElem?_range,
      hc, hcy, ite_true, Option.map_some] at he
    have hp : packedPrefix xs (i / 64) 64 = packedPrefix ys (i / 64) 64 :=
      Option.some.inj he
    have hb := congrArg (fun word => packedBit word (i % 64)) hp
    rw [packedWord_bit xs (i / 64) (i % 64) (Nat.mod_lt _ (by decide)),
      packedWord_bit ys (i / 64) (i % 64) (Nat.mod_lt _ (by decide))] at hb
    have hindex : i / 64 * 64 + i % 64 = i := by omega
    rw [hindex, ← List.getElem_eq_getD (h := hi),
      ← List.getElem_eq_getD (h := hj)] at hb
    exact hb
end JuliaLean.Derived.Topic3.Group1
end JuliaLean.Proofs.base.bitarray

namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
namespace JuliaLean.Derived.Topic3.Group1

open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray
open JuliaLean.Derived.Topic2.Group4

/-- The specialized equality loop never creates a missing-value result. -/
def equalityStep (pair : Option U64 × Option U64)
    (acc : Option (Option Bool) × Bool) :
    BitMutationM (ForInStep (Option (Option Bool) × Bool)) := do
  let eq ← (pure (pair.1 == pair.2) : BitMutationM Bool)
  let ne ← (pure (!eq) : BitMutationM Bool)
  if ne then pure (.done (some (some false), acc.2))
  else pure (.yield (none, acc.2))

/-- Executing the list loop records failure precisely when a pair differs. -/
theorem equalityLoopRun (pairs : List (Option U64 × Option U64)) (s : State) :
    (forIn pairs (none, false) equalityStep).run s =
      (.ok ((if pairs.all (fun pair => pair.1 == pair.2) then none
        else some (some false)), false), s) := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih =>
      rcases pair with ⟨a, b⟩
      by_cases hab : a = b
      · subst b
        simp only [List.forIn_cons, equalityStep, beq_self_eq_true,
          Bool.false_eq_true, ite_false, shape_run_bind, shape_run_pure,
          Bool.not_true, ih, List.all_cons, Bool.true_and]
      · have hb : (a == b) = false := beq_eq_false_iff_ne.mpr hab
        simp only [List.forIn_cons, equalityStep, hb,
          Bool.false_eq_true, ite_false, shape_run_bind, shape_run_pure,
          Bool.not_false, ite_true, List.all_cons, Bool.false_and]

/-- For lists of equal length, pairwise equality is equivalent to list equality. -/
theorem equalityZipAll (xs ys : List (Option U64)) (hlen : xs.length = ys.length) :
    (xs.zip ys).all (fun pair => pair.1 == pair.2) = (xs == ys) := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys => simp only [List.length_nil, List.length_cons] at hlen; omega
  | cons x xs ih =>
      cases ys with
      | nil => simp only [List.length_nil, List.length_cons] at hlen; omega
      | cons y ys =>
          have hl : xs.length = ys.length := Nat.succ.inj hlen
          simp only [List.zip_cons_cons, List.all_cons, ih ys hl]
          rfl

/-- The imported public array-equality model computes ordinary list equality. -/
theorem equalityArrayRun (xs ys : List (Option U64)) (s : State) :
    (JuliaLean.base.abstractarray.arrayEqual
      (fun chunks : List (Option U64) => (pure chunks.length : BitMutationM Nat))
      (fun chunks : List (Option U64) => (pure chunks.length : BitMutationM Nat))
      (fun a b => pure (List.zip a b))
      (fun a b => pure (a == b))
      (fun _ => false) (fun equal => pure (!equal)) xs ys).run s =
      (.ok (some (xs == ys)), s) := by
  by_cases hlen : xs.length = ys.length
  · have hlenb : (xs.length != ys.length) = false := by
      simp only [hlen, bne_self_eq_false]
    simp only [JuliaLean.base.abstractarray.arrayEqual, shape_run_bind,
      shape_run_pure, hlenb, Bool.false_eq_true, ite_false]
    have hloop := equalityLoopRun (xs.zip ys) s
    unfold equalityStep at hloop
    rw [hloop, equalityZipAll xs ys hlen]
    cases h : xs == ys <;> rfl
  · have hlenb : (xs.length != ys.length) = true := bne_iff_ne.mpr hlen
    have hxy : xs ≠ ys := fun he => hlen (congrArg List.length he)
    have hxyb : (xs == ys) = false := beq_eq_false_iff_ne.mpr hxy
    simp only [JuliaLean.base.abstractarray.arrayEqual, shape_run_bind,
      shape_run_pure, hlenb, ite_true, hxyb]

/-- The chunk comparison wrapper observes exactly the two logical chunk lists. -/
theorem equalityChunksRun (s : State) (left right : Nat) (t : State) :
    (Layer5.Layer2.bitArrayChunkEqualPublic s left right).run t =
      (.ok (s.contents left == s.contents right), t) := by
  simp only [Layer5.Layer2.bitArrayChunkEqualPublic, shape_run_bind,
    equalityArrayRun, Option.getD_some, shape_run_pure]

/-- The second vector of a two-vector store exposes exactly its initialized words. -/
theorem equalityInitialRight (xs ys : List U64)
    (hy : ys.length ≤ 9223372036854775807) :
    (MutableMemory.initialMany [xs.map some, ys.map some]).contents 1 = ys.map some := by
  have hv : (JInt.wrap .i64 (ys.map some).length).val.toNat = ys.length := by
    rw [List.length_map]
    change (int (ys.length : Int)).val.toNat = ys.length
    rw [packedInt_val ys.length hy, Int.toNat_natCast]
  change ((ys.map some ++ List.replicate 32 none).drop 0).take
    (JInt.wrap .i64 (ys.map some).length).val.toNat = ys.map some
  rw [List.drop_zero, hv]
  have hn : ys.length = (ys.map some).length := (List.length_map _).symm
  rw [hn, List.take_left]

/-- Wrapping initialized words in `some` preserves equality of their sequences. -/
theorem equalitySomeMap (xs ys : List U64) :
    xs.map some = ys.map some ↔ xs = ys := by
  constructor
  · intro h
    have h' := congrArg (List.map (fun value : Option U64 => value.getD (u64 0))) h
    simp only [List.map_map, Function.comp_def, Option.getD_some] at h'
    change xs.map id = ys.map id at h'
    simpa only [List.map_id] using h'
  · intro h
    rw [h]

/-- Exact equality target: dimensions and packed logical contents agree. -/
theorem BitarrayBitArrayEqualityAgrees_proven :
    JuliaLean.Proofs.base.bitarray.Layer5.BitArrayEqualityAgrees := by
  intro N M xs ys dimsA dimsB hRankA hRankB hDimsA hDimsB hSizeA hSizeB hNatA hNatB hx hy
  have hbx : xs.length ≤ 9223372036854775807 := by
    change xs.length < 4611686018427387903 at hx
    omega
  have hby : ys.length ≤ 9223372036854775807 := by
    change ys.length < 4611686018427387903 at hy
    omega
  have hwx : (encodeBits xs).length ≤ 9223372036854775807 :=
    packedEncoded_lengthBound xs hbx
  have hwy : (encodeBits ys).length ≤ 9223372036854775807 :=
    packedEncoded_lengthBound ys hby
  have hshapeA : bitArraySizeRanked (⟨0, int xs.length, dimsA⟩ : BitArray N) = dimsA :=
    equalityPublicShape xs dimsA hRankA hDimsA hNatA hbx
  have hshapeB : bitArraySizeRanked (⟨1, int ys.length, dimsB⟩ : BitArray M) = dimsB :=
    equalityPublicShape ys dimsB hRankB hDimsB hNatB hby
  unfold Layer5.Layer2.BitArrayEqualityAgrees
  dsimp only
  by_cases hd : dimsA = dimsB
  · subst dimsB
    have hlen : xs.length = ys.length := hNatA.symm.trans hNatB
    have he : ((encodeBits xs).map some == (encodeBits ys).map some) = decide (xs = ys) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq, equalitySomeMap]
      constructor
      · intro hp
        exact packedEncodingInjectiveOfLength xs ys hlen hp
      · intro hp
        rw [hp]
    have hr := equalityChunksRun
      (MutableMemory.initialMany [(encodeBits xs).map some, (encodeBits ys).map some]) 0 1
      (MutableMemory.initialMany [(encodeBits xs).map some, (encodeBits ys).map some])
    rw [equalityInitialLeft (encodeBits xs) (encodeBits ys) hwx,
      equalityInitialRight (encodeBits xs) (encodeBits ys) hwy, he] at hr
    simp only [bitArrayEqual, bitArrayEqualWith, hshapeA, hshapeB, bne_self_eq_false, Bool.false_eq_true, ite_false,
      hr, true_and]
  · have hdb : (dimsA != dimsB) = true := bne_iff_ne.mpr hd
    simp only [bitArrayEqual, bitArrayEqualWith, hshapeA, hshapeB, hdb, ite_true, shape_run_pure, hd, false_and, decide_false]
end JuliaLean.Derived.Topic3.Group1
end JuliaLean.Proofs.base.bitarray

section
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace JuliaLean.Derived.Topic4.Group8
open JuliaLean JuliaLean.base.array JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray

/-- Exact ceiling division for every nonnegative native logical length. -/
theorem BitarrayBitArrayChunkCount_proven : JuliaLean.Proofs.base.bitarray.BitArrayChunkCount := by
  intro n hn
  rw [JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group1.scalar_num_chunks n hn]
  change (n.val + 63) / 64 = (((n.val.toNat + 63) / 64 : Nat) : Int)
  omega
end JuliaLean.Derived.Topic4.Group8
end

section
namespace JuliaLean.Derived.Topic5.Group2

open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.int
open JuliaLean.base.bitarray JuliaLean.Proofs.base.bitarray
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic2.Group4
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group1
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group2

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def unary_word (bit : Bool) : U64 := if bit then u64Max else u64 0

def unary_cell (bit : Bool) : Option U64 := some (unary_word bit)

def unary_slots (xs : List Bool) (done : Nat) : List (Option U64) :=
  (xs.take done).map unary_cell ++ List.replicate (xs.length - done) none

def unary_state (xs : List Bool) (done : Nat) : State :=
  shiftFreshHeap (initWords (encodeBits xs)) (unary_slots xs done)

theorem unary_slots_length (xs : List Bool) (done : Nat) (hd : done ≤ xs.length) :
    (unary_slots xs done).length = xs.length := by
  simp only [unary_slots, List.length_append, List.length_map, List.length_take,
    Nat.min_eq_left hd, List.length_replicate]
  omega

theorem unary_slots_next (xs : List Bool) (done : Nat) (hd : done < xs.length) :
    (unary_slots xs done).set done (unary_cell (xs.getD done false)) =
      unary_slots xs (done + 1) := by
  have hp : ((xs.take done).map unary_cell).length = done := by
    simp only [List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt hd)]
  have hn : xs.length - done = (xs.length - (done + 1)) + 1 := by omega
  unfold unary_slots
  rw [List.set_append_right _ _ (by omega), hp, Nat.sub_self, hn,
    List.replicate_succ, List.set_cons_zero, List.take_succ_eq_append_getElem hd,
    List.map_append, List.map_cons, List.map_nil, List.append_assoc]
  rw [List.getElem_eq_getD]
  rfl

/-- A unary output store changes only its next destination element. -/
theorem unary_store_run (xs : List Bool) (done : Nat)
    (hn : xs.length ≤ 9223372036854775807) (hd : done < xs.length) :
    (mutableSet 1 (unary_word (xs.getD done false)) (int ((done + 1 : Nat) : Int))).run
      (unary_state xs done) = (.ok (), unary_state xs (done + 1)) := by
  have hw := shiftFreshSet (initWords (encodeBits xs)) (unary_slots xs done) done
    (unary_word (xs.getD done false))
    (by rw [unary_slots_length xs done (by omega)]; exact hn)
    (by rw [unary_slots_length xs done (by omega)]; exact hd)
  have hs : (unary_slots xs done).set done (some (unary_word (xs.getD done false))) =
      unary_slots xs (done + 1) := unary_slots_next xs done hd
  rw [hs] at hw
  exact hw

/-- Appended output cells never alter the source chunk being scanned. -/
theorem unary_source_chunk (xs : List Bool) (done chunk : Nat)
    (hn : xs.length ≤ 9223372036854775807) (hc : chunk < wordCount xs.length) :
    (mutableGet 0 (int ((chunk + 1 : Nat) : Int))).run (unary_state xs done) =
      (.ok (packedPrefix xs chunk 64), unary_state xs done) := by
  have hchunk : chunk < (encodeBits xs).length := by rw [packedEncoded_length]; exact hc
  have hr := shiftFreshSource (encodeBits xs) (unary_slots xs done) chunk
    (packedEncoded_lengthBound xs hn) hchunk
  have hword : (encodeBits xs).getD chunk (u64 0) = packedPrefix xs chunk 64 := by
    rw [← List.getElem_eq_getD (h := hchunk)]
    simp only [packedPrefix_eq_encode, List.getElem_map, List.getElem_range]
  rw [hword] at hr
  exact hr

def unary_mask (bit : Nat) : U64 := shl_int (u64 1) (int bit)

/-- The 64 mask transitions include the final shift to zero. -/
theorem unary_mask_next (bit : Nat) (hb : bit < 64) :
    shl_int (unary_mask bit) (u64 1) = unary_mask (bit + 1) := by
  have h : ∀ bit : Fin 64,
      shl_int (unary_mask bit.val) (u64 1) = unary_mask (bit.val + 1) := by decide
  exact h ⟨bit, hb⟩

theorem unary_mask_start : unary_mask 0 = u64 1 := by decide

/-- One iteration of the packed unary-minus bit loop. -/
def unary_step (word : U64) (current : I64 × U64) : BitMutationM (ForInStep (I64 × U64)) := do
  if and_int word current.2 != u64 0 then
    mutableSet 1 (u64 (int (-1)).val) current.1
  else mutableSet 1 (u64 (int 0).val) current.1
  pure (.yield (current.1 + int 1, shl_int current.2 (u64 1)))

theorem unary_step_from (word mask : U64) (index : I64) (bit : Bool) (s out : State)
    (ht : (and_int word mask != u64 0) = bit)
    (hw : (mutableSet 1 (unary_word bit) index).run s = (.ok (), out)) :
    (unary_step word (index, mask)).run s =
      (.ok (.yield (index + int 1, shl_int mask (u64 1))), out) := by
  unfold unary_step
  rw [ht]
  cases bit with
  | false =>
      simp only [Bool.false_eq_true, ite_false]
      change ((do mutableSet 1 (unary_word false) index
                  pure (.yield (index + int 1, shl_int mask (u64 1)))) :
        BitMutationM (ForInStep (I64 × U64))).run s = _
      rw [shape_run_bind, hw]
      rfl
  | true =>
      simp only [ite_true]
      change ((do mutableSet 1 (unary_word true) index
                  pure (.yield (index + int 1, shl_int mask (u64 1)))) :
        BitMutationM (ForInStep (I64 × U64))).run s = _
      rw [shape_run_bind, hw]
      rfl

/-- Each packed bit produces exactly zero or negative one in the fresh array. -/
theorem unary_step_run (xs : List Bool) (chunk bit : Nat)
    (hn : xs.length ≤ 9223372036854775807) (hb : bit < 64)
    (hi : chunk * 64 + bit < xs.length) :
    (unary_step (packedPrefix xs chunk 64)
      (int ((chunk * 64 + bit + 1 : Nat) : Int), unary_mask bit)).run
      (unary_state xs (chunk * 64 + bit)) =
      (.ok (.yield (int ((chunk * 64 + (bit + 1) + 1 : Nat) : Int), unary_mask (bit + 1))),
        unary_state xs (chunk * 64 + (bit + 1))) := by
  have ht : (and_int (packedPrefix xs chunk 64) (unary_mask bit) != u64 0) =
      xs.getD (chunk * 64 + bit) false := by
    rw [unary_mask, scalar_mask_test _ bit hb, packedWord_bit xs chunk bit hb]
  have hw := unary_store_run xs (chunk * 64 + bit) hn hi
  have hr := unary_step_from (packedPrefix xs chunk 64) (unary_mask bit)
    (int ((chunk * 64 + bit + 1 : Nat) : Int)) (xs.getD (chunk * 64 + bit) false)
    (unary_state xs (chunk * 64 + bit)) (unary_state xs (chunk * 64 + bit + 1)) ht hw
  have hc : int ((chunk * 64 + bit + 1 : Nat) : Int) + int 1 =
      int ((chunk * 64 + (bit + 1) + 1 : Nat) : Int) := by
    rw [packedInt_add]
    congr 1
  rw [hc, unary_mask_next bit hb] at hr
  simpa only [Nat.add_assoc] using hr

/-- The bit loop depends only on the number of indices it visits. -/
theorem unary_forIn_count (indices : List I64) (count : Nat) (hlen : indices.length = count)
    (initial : I64 × U64) (word : U64) :
    forIn indices initial (fun _ current => unary_step word current) =
      forIn (List.range count) initial (fun _ current => unary_step word current) := by
  have hleft :
      forIn (indices.map (fun _ => ())) initial (fun (_ : Unit) current => unary_step word current) =
        forIn indices initial (fun _ current => unary_step word current) := List.forIn_map
  have hright :
      forIn ((List.range count).map (fun _ => ())) initial
        (fun (_ : Unit) current => unary_step word current) =
        forIn (List.range count) initial (fun _ current => unary_step word current) := List.forIn_map
  simp only [List.map_const', hlen, List.length_range] at hleft hright
  exact hleft.symm.trans hright

/-- A complete or partial source word produces precisely its corresponding output cells. -/
theorem unary_inner_count_run (xs : List Bool) (chunk count : Nat)
    (hn : xs.length ≤ 9223372036854775807) (hc : count ≤ 64)
    (hi : chunk * 64 + count ≤ xs.length) :
    (forIn (List.range count)
      (int ((chunk * 64 + 1 : Nat) : Int), u64 1)
      (fun _ current => unary_step (packedPrefix xs chunk 64) current)).run
        (unary_state xs (chunk * 64)) =
      (.ok (int ((chunk * 64 + count + 1 : Nat) : Int), unary_mask count),
        unary_state xs (chunk * 64 + count)) := by
  have h := concat_range_loop 0 count count
    (fun bit => (int ((chunk * 64 + bit + 1 : Nat) : Int), unary_mask bit))
    (fun bit => unary_state xs (chunk * 64 + bit))
    (fun _ current => unary_step (packedPrefix xs chunk 64) current)
    (by intro bit hb; exact unary_step_run xs chunk bit hn (by omega) (by omega)) (by omega)
  simpa only [← List.range_eq_range', Nat.zero_add, Nat.add_zero, unary_mask_start] using h

theorem unary_inner_run (xs : List Bool) (chunk count : Nat) (indices : List I64)
    (hlen : indices.length = count) (hn : xs.length ≤ 9223372036854775807)
    (hc : count ≤ 64) (hi : chunk * 64 + count ≤ xs.length) :
    (forIn indices (int ((chunk * 64 + 1 : Nat) : Int), u64 1)
      (fun _ current => unary_step (packedPrefix xs chunk 64) current)).run
        (unary_state xs (chunk * 64)) =
      (.ok (int ((chunk * 64 + count + 1 : Nat) : Int), unary_mask count),
        unary_state xs (chunk * 64 + count)) := by
  have he := unary_forIn_count indices count hlen
    (int ((chunk * 64 + 1 : Nat) : Int), u64 1) (packedPrefix xs chunk 64)
  exact (congrArg (fun action : BitMutationM (I64 × U64) => action.run
    (unary_state xs (chunk * 64))) he).trans (unary_inner_count_run xs chunk count hn hc hi)

def unary_full_step_with (indices : List I64) (index cursor : I64) :
    BitMutationM (ForInStep I64) := do
  let word ← mutableGet 0 index
  let result ← forIn indices (cursor, u64 1) (fun _ current => unary_step word current)
  pure (.yield result.1)

def unary_full_step (index cursor : I64) : BitMutationM (ForInStep I64) :=
  unary_full_step_with (intRange (int 1) (int 64)) index cursor

theorem unary_full_from_runs (indices : List I64) (index cursor next : I64)
    (word mask : U64) (s out : State)
    (hr : (mutableGet 0 index).run s = (.ok word, s))
    (hi : (forIn indices (cursor, u64 1) (fun _ current => unary_step word current)).run s =
      (.ok (next, mask), out)) :
    (unary_full_step_with indices index cursor).run s = (.ok (.yield next), out) := by
  simp only [unary_full_step_with, shape_run_bind, hr, hi, shape_run_pure]

theorem unary_full_step_run (xs : List Bool) (chunk : Nat)
    (hn : xs.length ≤ 9223372036854775807) (hi : chunk * 64 + 64 ≤ xs.length) :
    (unary_full_step (int ((chunk + 1 : Nat) : Int))
      (int ((chunk * 64 + 1 : Nat) : Int))).run (unary_state xs (chunk * 64)) =
      (.ok (.yield (int (((chunk + 1) * 64 + 1 : Nat) : Int))),
        unary_state xs ((chunk + 1) * 64)) := by
  have hchunk : chunk < wordCount xs.length := by unfold wordCount; omega
  have hr := unary_source_chunk xs (chunk * 64) chunk hn hchunk
  have hlen : (intRange (int 1) (int 64)).length = 64 := by decide
  have hb := unary_inner_run xs chunk 64 (intRange (int 1) (int 64)) hlen hn (by omega) hi
  have h := unary_full_from_runs (intRange (int 1) (int 64))
    (int ((chunk + 1 : Nat) : Int)) (int ((chunk * 64 + 1 : Nat) : Int))
    (int ((chunk * 64 + 64 + 1 : Nat) : Int))
    (packedPrefix xs chunk 64) (unary_mask 64) _ _ hr hb
  have he : chunk * 64 + 64 = (chunk + 1) * 64 := by omega
  rw [he] at h
  exact h

/-- The outer loop scans each complete source chunk once. -/
theorem unary_full_loop_run (xs : List Bool) (hp : 0 < xs.length)
    (hn : xs.length ≤ 9223372036854775807) :
    (forIn (intRange (int 1) (int (wordCount xs.length) - int 1)) (int 1)
      unary_full_step).run (unary_state xs 0) =
      (.ok (int (((wordCount xs.length - 1) * 64 + 1 : Nat) : Int)),
        unary_state xs ((wordCount xs.length - 1) * 64)) := by
  have hpos : 0 < wordCount xs.length := by unfold wordCount; omega
  have hsub : int (wordCount xs.length) - int 1 =
      int ((wordCount xs.length - 1 : Nat) : Int) := by
    rw [concat_int_sub]
    apply congrArg int
    omega
  have hbound : wordCount xs.length - 1 ≤ 9223372036854775807 := by unfold wordCount; omega
  rw [hsub, packedObserve_intRange _ hbound, List.forIn_map]
  have h := concat_range_loop 0 (wordCount xs.length - 1) (wordCount xs.length - 1)
    (fun chunk => int ((chunk * 64 + 1 : Nat) : Int))
    (fun chunk => unary_state xs (chunk * 64))
    (fun chunk cursor => unary_full_step (int ((chunk + 1 : Nat) : Int)) cursor)
    (by
      intro chunk hc
      exact unary_full_step_run xs chunk hn (by unfold wordCount at hc; omega)) (by omega)
  simpa only [← List.range_eq_range', Nat.zero_add, Nat.zero_mul, Int.natCast_one] using h

/-- The final native range visits exactly the logical bits in the last chunk. -/
theorem unary_tail_range_length (n : Nat) (hp : 0 < n) (hn : n ≤ 9223372036854775807) :
    (intRange (int 0) (mod64 (int n - int 1))).length = abs_tail_count n := by
  have hs : int n - int 1 = int ((n - 1 : Nat) : Int) := by
    rw [concat_int_sub]
    apply congrArg int
    omega
  rw [hs]
  simp only [intRange, List.length_map, List.length_range, scalar_mod64_val,
    packedInt_val (n - 1) (by omega)]
  change (((((n - 1 : Nat) : Int) % 64) - 0 + 1).toNat) = abs_tail_count n
  unfold abs_tail_count
  omega

def unary_tail_with (indices : List I64) (index cursor : I64) : BitMutationM Nat := do
  let word ← mutableGet 0 index
  let _ ← forIn indices (cursor, u64 1) (fun _ current => unary_step word current)
  pure 1

theorem unary_tail_from_runs (indices : List I64) (index cursor next : I64)
    (word mask : U64) (s out : State)
    (hr : (mutableGet 0 index).run s = (.ok word, s))
    (hi : (forIn indices (cursor, u64 1) (fun _ current => unary_step word current)).run s =
      (.ok (next, mask), out)) :
    (unary_tail_with indices index cursor).run s = (.ok 1, out) := by
  simp only [unary_tail_with, shape_run_bind, hr, hi, shape_run_pure]

theorem unary_tail_run (xs : List Bool) (hp : 0 < xs.length)
    (hn : xs.length ≤ 9223372036854775807) :
    (unary_tail_with (intRange (int 0) (mod64 (int xs.length - int 1)))
      (int (wordCount xs.length)) (int (((wordCount xs.length - 1) * 64 + 1 : Nat) : Int))).run
      (unary_state xs ((wordCount xs.length - 1) * 64)) =
      (.ok 1, unary_state xs xs.length) := by
  have hc := abs_tail_counts xs.length hp
  have hlast : wordCount xs.length - 1 < wordCount xs.length := by unfold wordCount; omega
  have hidx : wordCount xs.length - 1 + 1 = wordCount xs.length := by omega
  have hr := unary_source_chunk xs ((wordCount xs.length - 1) * 64)
    (wordCount xs.length - 1) hn hlast
  rw [hidx] at hr
  have hi := unary_inner_run xs (wordCount xs.length - 1) (abs_tail_count xs.length)
    (intRange (int 0) (mod64 (int xs.length - int 1)))
    (unary_tail_range_length xs.length hp hn) hn hc.2.1 (by omega)
  rw [hc.2.2] at hi
  exact unary_tail_from_runs _ _ _ _ (packedPrefix xs (wordCount xs.length - 1) 64)
    (unary_mask (abs_tail_count xs.length)) _ _ hr hi

def unary_scan_body (nc : I64) (tailIndices : List I64) : BitMutationM Nat := do
  let cursor ← forIn (intRange (int 1) (nc - int 1)) (int 1) unary_full_step
  unary_tail_with tailIndices nc cursor

theorem unary_scan_from_runs (nc cursor : I64) (tailIndices : List I64) (s middle out : State)
    (hfull : (forIn (intRange (int 1) (nc - int 1)) (int 1) unary_full_step).run s =
      (.ok cursor, middle))
    (htail : (unary_tail_with tailIndices nc cursor).run middle = (.ok 1, out)) :
    (unary_scan_body nc tailIndices).run s = (.ok 1, out) := by
  simp only [unary_scan_body, shape_run_bind, hfull]
  exact htail

theorem unary_scan_run (xs : List Bool) (hp : 0 < xs.length)
    (hn : xs.length ≤ 9223372036854775807) :
    (unary_scan_body (int (wordCount xs.length))
      (intRange (int 0) (mod64 (int xs.length - int 1)))).run (unary_state xs 0) =
      (.ok 1, unary_state xs xs.length) :=
  unary_scan_from_runs _ _ _ _ _ _ (unary_full_loop_run xs hp hn) (unary_tail_run xs hp hn)

def unary_allocate (dims : List I64) : BitMutationM Nat :=
  mutableAllocate (some ⟨8, false, false⟩) 0 (dims.foldl (· * ·) (int 1))

@[irreducible] def unary_program (xs : List Bool) : BitMutationM Nat :=
  bitArrayUnaryMinus unary_allocate (fun _ => int xs.length)
    (fun handle i value => mutableSet handle (u64 value.val) i) (vectorBits xs)

theorem bitVectorUnaryMinusProgram_eq_unary_program (xs : List Bool) :
    bitVectorUnaryMinusProgram xs = unary_program xs := by
  unfold bitVectorUnaryMinusProgram unary_program unary_allocate
  simp only [Int.ofNat_eq_natCast]

theorem unary_allocate_run (xs : List Bool) (hn : xs.length ≤ 576460752303423488) :
    (unary_allocate [int xs.length]).run (initWords (encodeBits xs)) =
      (.ok 1, unary_state xs 0) := by
  have hmul : int 1 * int xs.length = int xs.length := by
    apply Subtype.ext
    change wrapInt .i64 (1 * (int xs.length).val) = (int xs.length).val
    rw [Int.one_mul]
    exact JuliaLean.Proofs.base.int.wrapInt_val _
  have ha := shiftFreshAllocate (initWords (encodeBits xs)) xs.length hn
  simp only [unary_allocate, List.foldl_cons, List.foldl_nil, hmul]
  simpa only [allocateChunkVectorModel, Int.ofNat_eq_natCast, unary_state, unary_slots,
    List.take_zero, List.map_nil, Nat.sub_zero, List.nil_append,
    show (initWords (encodeBits xs)).arrays.length = 1 from rfl] using ha

theorem unary_source_length (xs : List Bool) :
    (mutableLength 0).run (unary_state xs 0) =
      (.ok (int (wordCount xs.length)), unary_state xs 0) := by
  have h := shiftFreshSourceLength (encodeBits xs) (unary_slots xs 0)
  rw [packedEncoded_length] at h
  exact h

/-- Allocation and the native source scan compose without unfolding concrete storage. -/
theorem unary_model_from_runs (allocate : List I64 → BitMutationM Nat)
    (len nc : I64) (dims : List I64) (s allocated out : State)
    (ha : (allocate dims).run s = (.ok 1, allocated))
    (hz : (len == int 0) = false)
    (hc : (mutableLength 0).run allocated = (.ok nc, allocated))
    (hb : (unary_scan_body nc (intRange (int 0) (mod64 (len - int 1)))).run allocated =
      (.ok 1, out)) :
    (bitArrayUnaryMinus allocate (fun _ => len)
      (fun handle i value => mutableSet handle (u64 value.val) i)
      (⟨0, len, dims⟩ : BitVector)).run s = (.ok 1, out) := by
  simp only [bitArrayUnaryMinus, shape_run_bind, ha, hz, Bool.false_eq_true, ite_false, hc]
  unfold unary_scan_body unary_full_step unary_full_step_with unary_tail_with unary_step at hb
  simpa only [shape_run_bind] using hb

theorem unary_model_empty (allocate : List I64 → BitMutationM Nat)
    (dims : List I64) (s out : State)
    (ha : (allocate dims).run s = (.ok 1, out)) :
    (bitArrayUnaryMinus allocate (fun _ => int 0)
      (fun handle i value => mutableSet handle (u64 value.val) i)
      (⟨0, int 0, dims⟩ : BitVector)).run s = (.ok 1, out) := by
  simp only [bitArrayUnaryMinus, shape_run_bind, ha, beq_self_eq_true, ite_true, shape_run_pure]

/-- Unary minus completely initializes its result with the integer encoding of each bit. -/
theorem unary_program_run (xs : List Bool) (hn : xs.length ≤ 576460752303423488) :
    (unary_program xs).run (initWords (encodeBits xs)) =
      (.ok 1, unary_state xs xs.length) := by
  unfold unary_program
  have hnative : xs.length ≤ 9223372036854775807 := by omega
  have ha := unary_allocate_run xs hn
  by_cases hp : 0 < xs.length
  · have hz : (int xs.length == int 0) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro he
      have hv := congrArg Subtype.val he
      rw [packedInt_val xs.length hnative] at hv
      change (xs.length : Int) = 0 at hv
      omega
    exact unary_model_from_runs unary_allocate (int xs.length) (int (wordCount xs.length))
      [int xs.length] _ _ _ ha hz (unary_source_length xs) (unary_scan_run xs hp hnative)
  · have he : xs = [] := by
      cases xs with
      | nil => rfl
      | cons x xs => simp only [List.length_cons] at hp; omega
    subst xs
    exact unary_model_empty unary_allocate [int 0] _ _ ha

theorem unary_contents_complete (xs : List Bool) (hn : xs.length ≤ 9223372036854775807) :
    (unary_state xs xs.length).contents 1 = xs.map unary_cell := by
  have h := shiftFreshContents (initWords (encodeBits xs)) (unary_slots xs xs.length)
    (by rw [unary_slots_length xs xs.length (Nat.le_refl _)]; exact hn)
  simpa only [unary_state, unary_slots, List.take_length, Nat.sub_self,
    List.replicate_zero, List.append_nil,
    show (initWords (encodeBits xs)).arrays.length = 1 from rfl] using h

/-- Observation of a completed output follows from its contents and successful run. -/
theorem unary_observation_of_run (xs : List Bool) (program : BitMutationM Nat)
    (s out : State) (hr : program.run s = (.ok 1, out))
    (hc : out.contents 1 = xs.map unary_cell) :
    bitVectorUnaryMinusResult xs (program.run s) := by
  rw [hr]
  change ((List.range xs.length).all fun i =>
    (out.contents 1)[i]? =
      some (some (if xs.getD i false then u64Max else u64 0))) = true
  rw [hc]
  apply List.all_eq_true.mpr
  intro i hi
  have hindex : i < xs.length := List.mem_range.mp hi
  apply decide_eq_true
  rw [List.getElem?_map, List.getElem?_eq_getElem hindex]
  simp only [Option.map_some, unary_cell, unary_word]
  rw [List.getElem_eq_getD]

/-- The unary-minus observation holds under an explicit successful-allocation bound. -/
theorem unary_bounded (xs : List Bool) (hn : xs.length ≤ 576460752303423488) :
    bitVectorUnaryMinusResult xs ((unary_program xs).run (initWords (encodeBits xs))) :=
  unary_observation_of_run xs (unary_program xs) (initWords (encodeBits xs))
    (unary_state xs xs.length) (unary_program_run xs hn)
    (unary_contents_complete xs (by omega))
theorem BitVectorUnaryMinusAgreesReasonable_proven :
    BitVectorUnaryMinusAgreesReasonable := by
  unfold BitVectorUnaryMinusAgreesReasonable
  intro xs hn
  unfold BitVectorUnaryMinusAgreesAt bitVectorUnaryMinusOutcome
  rw [bitVectorUnaryMinusProgram_eq_unary_program]
  have hlength : xs.length ≤ 576460752303423488 := by
    simp [JuliaLean.Reasonable.ReasonableInt] at hn
    omega
  exact unary_bounded xs hlength


/-- Allocation of the zero-filled matrix initializes its only word. -/
theorem mhcat_allocate_single_from (rows columns length : I64) (handle : Nat)
    (s allocated finished : State) (hmul : rows * columns = length)
    (hc : numBitChunks length = int 1)
    (ha : (mutableAllocate (some ⟨8, false, false⟩) 0 (int 1)).run s = (.ok handle, allocated))
    (hl : (mutableLength handle).run allocated = (.ok (int 1), allocated))
    (hw : (mutableSet handle (u64 0) (int 1)).run allocated = (.ok (), finished)) :
    (allocateMatrix rows columns).run s =
      (.ok (⟨handle, length, [rows, columns]⟩ : BitMatrix), finished) := by
  have hrange : intRange (int 1) (int 1) = [int 1] := by decide
  simp only [allocateMatrix, hmul, hc, shape_run_bind, ha, hl, hrange,
    List.forIn_cons, List.forIn_nil, hw, shape_run_pure]

theorem mhcat_allocate_single (rows columns : I64) (n : Nat) (s : State)
    (hmul : rows * columns = int n) (hp : 0 < n) (hn : n ≤ 64) :
    (allocateMatrix rows columns).run s =
      (.ok (⟨s.arrays.length, int n, [rows, columns]⟩ : BitMatrix), concat_extend s (u64 0)) := by
  have ha := concat_allocate_chunk s
  have hl := shiftSingleLengthFrom (shiftFreshHeap s [none]) s.arrays.length s.memories.length
    (int 1) (shiftFreshHeader s [none])
  have hw := shiftFreshSet s [none] 0 (u64 0) (by decide) (by decide)
  exact mhcat_allocate_single_from rows columns (int n) s.arrays.length s _ _ hmul
    (concat_num_chunks n hp hn) ha hl hw

theorem mhcat_packed_empty : packedPrefix [] 0 64 = u64 0 := by
  apply (packedWord_zero_iff [] 0).mpr
  intro bit _
  rfl

/-- Matrix hcat joins both inputs correctly whenever the declared product is their one-word total. -/
theorem mhcat_pair_single_run (rows columnsLeft columnsRight : I64) (left right : List Bool)
    (hp : 0 < left.length + right.length) (hn : left.length + right.length ≤ 64)
    (hshape : rows * (columnsLeft + columnsRight) = int ((left.length + right.length : Nat) : Int)) :
    (mhcat_pair rows columnsLeft columnsRight (int left.length) (int right.length) allocateMatrix).run
      (concat_initial [left, right]) =
      (.ok (⟨2, int ((left.length + right.length : Nat) : Int),
        [rows, columnsLeft + columnsRight]⟩ : BitMatrix),
        concat_extend (concat_initial [left, right]) (packedPrefix (left ++ right) 0 64)) := by
  have hlready := concat_initial_ready [left, right] (left, 0)
    (by change (left, 0) ∈ [(left, 0), (right, 1)]; exact List.mem_cons_self)
    (by change left.length ≤ 64; omega)
  have hrready := concat_initial_ready [left, right] (right, 1)
    (by change (right, 1) ∈ [(left, 0), (right, 1)]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (by change right.length ≤ 64; omega)
  have ha := mhcat_allocate_single rows (columnsLeft + columnsRight)
    (left.length + right.length) (concat_initial [left, right]) hshape hp hn
  have hl := concat_copy_append_ready (left, 0) [] (concat_initial [left, right]) hlready
    (by simpa only [List.length_nil, Nat.zero_add] using (show left.length ≤ 64 by omega))
  simp only [List.length_nil, Nat.zero_add, Int.natCast_one, List.nil_append, mhcat_packed_empty] at hl
  have hr := concat_copy_append_ready (right, 1) left (concat_initial [left, right]) hrready hn
  have hi : int 1 + int left.length = int ((left.length + 1 : Nat) : Int) := by
    rw [packedInt_add]
    apply congrArg int
    omega
  rw [← hi] at hr
  exact mhcat_pair_from_runs rows columnsLeft columnsRight (int left.length) (int right.length)
    allocateMatrix _ _ _ _ _ ha hl hr

/-- Native multiplication agrees with the natural product before the final wrap. -/
theorem mhcat_native_mul (rows columns : Nat)
    (hr : rows ≤ 9223372036854775807) (hc : columns ≤ 9223372036854775807) :
    int rows * int columns = int ((rows * columns : Nat) : Int) := by
  apply Subtype.ext
  change wrapInt .i64 ((int rows).val * (int columns).val) =
    wrapInt .i64 ((rows * columns : Nat) : Int)
  rw [packedInt_val rows hr, packedInt_val columns hc, Int.natCast_mul]

/-- Valid nonempty matrices satisfy the exact hcat observation when the combined bits fit one word. -/
theorem mhcat_matrix_hcat_single_chunk (rows : Nat) (left right : List Bool)
    (hr : 0 < rows) (he : left.length = right.length) (hd : rows ∣ left.length)
    (hp : 0 < left.length) (hn : left.length + right.length ≤ 64) :
    mhcat_observation rows left right
      ((mhcat_pair (int rows) (int (left.length / rows)) (int (right.length / rows))
        (int left.length) (int right.length) allocateMatrix).run (concat_initial [left, right])) := by
  have hleft : rows * (left.length / rows) = left.length := Nat.mul_div_cancel_left' hd
  have hright : rows * (right.length / rows) = right.length := by rw [← he]; exact hleft
  have hproduct : rows * (left.length / rows + right.length / rows) =
      left.length + right.length := by rw [Nat.mul_add, hleft, hright]
  have hquotient : left.length / rows + right.length / rows =
      (left.length + right.length) / rows := by
    have h := Nat.mul_div_cancel_left (left.length / rows + right.length / rows) hr
    rw [hproduct] at h
    exact h.symm
  have hcolumns : int (left.length / rows) + int (right.length / rows) =
      int ((left.length / rows + right.length / rows : Nat) : Int) := by
    rw [packedInt_add, Int.natCast_add, Int.natCast_ediv, Int.natCast_ediv]
  have hrowbound : rows ≤ 64 := by
    have hq : 0 < left.length / rows := by
      by_cases hz : left.length / rows = 0
      · rw [hz, Nat.mul_zero] at hleft
        omega
      · exact Nat.pos_of_ne_zero hz
    have hb := Nat.mul_le_mul_left rows (show 1 ≤ left.length / rows by omega)
    rw [Nat.mul_one, hleft] at hb
    omega
  have hcolbound : left.length / rows + right.length / rows ≤ 64 := by
    have hl := Nat.div_le_self left.length rows
    have hr' := Nat.div_le_self right.length rows
    omega
  have hshape : int rows * (int (left.length / rows) + int (right.length / rows)) =
      int ((left.length + right.length : Nat) : Int) := by
    rw [hcolumns, mhcat_native_mul rows _ (by omega) (by omega), hproduct]
  have hrun := mhcat_pair_single_run (int rows) (int (left.length / rows))
    (int (right.length / rows)) left right (by omega) hn hshape
  have hbits := concat_word_bitValues (N := 2) (concat_initial [left, right]) (left ++ right)
    [int rows, int (left.length / rows) + int (right.length / rows)]
    (by simpa only [List.length_append] using hn)
  simp only [List.length_append] at hbits
  apply mhcat_observe_from rows left right _ _ _ _ hrun
  · change [int rows, int (left.length / rows) + int (right.length / rows)] = _
    rw [hcolumns, hquotient]
    rw [Int.natCast_ediv, Int.natCast_add]
  · exact hbits
end JuliaLean.Derived.Topic5.Group2
end

section
namespace JuliaLean.Derived.Topic5.Group2

open JuliaLean JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic2.Group4

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Every selected position removes exactly one element from the remaining logical suffix. -/
theorem ctor_mask_blocks_length (xs : List Bool) (selected : List Nat) (start : Nat)
    (hordered : selected.Pairwise (· < ·)) (hstart : start ≤ xs.length)
    (hvalid : ∀ i ∈ selected, start ≤ i ∧ i < xs.length) :
    (scan_maskDelete_blocks xs selected start).length + selected.length = xs.length - start := by
  induction selected generalizing start with
  | nil => simp only [scan_maskDelete_blocks, List.length_drop, List.length_nil, Nat.add_zero]
  | cons i rest ih =>
    have hi := hvalid i List.mem_cons_self
    have hp := List.pairwise_cons.mp hordered
    have hrest : ∀ j ∈ rest, i + 1 ≤ j ∧ j < xs.length := by
      intro j hj
      have ho := hp.1 j hj
      have hv := hvalid j (List.mem_cons_of_mem i hj)
      omega
    have ht := ih (i + 1) hp.2 (by omega) hrest
    have hslice : ((xs.drop start).take (i - start)).length = i - start := by
      rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
    rw [scan_maskDelete_blocks, List.length_append, hslice, List.length_cons]
    omega

/-- The retained block count is the original suffix length minus the number of selections. -/
theorem ctor_mask_blocks_length_eq (xs : List Bool) (selected : List Nat) (start : Nat)
    (hordered : selected.Pairwise (· < ·)) (hstart : start ≤ xs.length)
    (hvalid : ∀ i ∈ selected, start ≤ i ∧ i < xs.length) :
    (scan_maskDelete_blocks xs selected start).length = xs.length - start - selected.length := by
  have h := ctor_mask_blocks_length xs selected start hordered hstart hvalid
  omega

/-- A strictly ascending valid selection has at most one entry per source position. -/
theorem ctor_mask_positions_length (xs : List Bool) (selected : List Nat)
    (hordered : selected.Pairwise (· < ·)) (hvalid : ∀ i ∈ selected, i < xs.length) :
    selected.length ≤ xs.length := by
  have h := ctor_mask_blocks_length xs selected 0 hordered (Nat.zero_le _)
    (by intro i hi; exact ⟨Nat.zero_le _, hvalid i hi⟩)
  omega
end JuliaLean.Derived.Topic5.Group2
end

section

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace JuliaLean.Derived.Topic5.Group1

open JuliaLean JuliaLean.base.array JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic2.Group4
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group1

open JuliaLean.C JuliaLean.base.int

/-- The scalar chunk-read target holds at every constructible native list length. -/
theorem b5ChunkReadNative (xs : List Bool) (i : I64)
    (hn : xs.length ≤ 9223372036854775807)
    (hi : int 1 ≤ i) (hl : i ≤ int xs.length) :
    ((unsafeBitGetIndex (vectorBits xs).chunks i).run (initWords (encodeBits xs))).1 =
      .ok (bitAt (initWords (encodeBits xs)) (vectorBits xs) (i.val.toNat - 1)) := by
  obtain ⟨hj, hei⟩ := scalar_valid_index_coordinates xs i hn ⟨hi, hl⟩
  have hr := scalar_read_initial xs (i.val.toNat - 1) hn hj
  have hb := scalar_bitAt_initial (N := 1) xs [int xs.length]
    (i.val.toNat - 1) hn hj
  change ((unsafeBitGetIndex 0 i).run (initWords (encodeBits xs))).1 = _
  have hr' := (congrArg (fun k : I64 =>
    (unsafeBitGetIndex 0 k).run (initWords (encodeBits xs))) hei).trans hr
  rw [hr']
  exact congrArg (fun b : Bool => (Except.ok b : Except Error Bool)) hb.symm
end JuliaLean.Derived.Topic5.Group1
end

section

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace JuliaLean.Derived.Topic5.Group1
open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic2.Group4
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group1
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group2

/-- The three independent initialized allocations in the map proposition. -/
def b5MapStore (dest left right : List U64) : State :=
  ⟨[dest.map some ++ List.replicate 32 none,
    left.map some ++ List.replicate 32 none,
    right.map some ++ List.replicate 32 none],
   [⟨(0, one), int dest.length⟩, ⟨(1, one), int left.length⟩,
    ⟨(2, one), int right.length⟩]⟩

theorem b5MapStoreInitial (dest left right : List U64) :
    MutableMemory.initialMany [dest.map some, left.map some, right.map some] =
      b5MapStore dest left right := by
  change MutableMemory.mk _
    [⟨(0, one), int (dest.map some).length⟩,
      ⟨(1, one), int (left.map some).length⟩,
      ⟨(2, one), int (right.map some).length⟩] = _
  simp only [List.length_map]
  rfl

theorem b5MapLengthLeft (dest left right : List U64) :
    (mutableLength 1).run (b5MapStore dest left right) =
      (.ok (int left.length), b5MapStore dest left right) := rfl

theorem b5MapLengthRight (dest left right : List U64) :
    (mutableLength 2).run (b5MapStore dest left right) =
      (.ok (int right.length), b5MapStore dest left right) := rfl

theorem b5MapReadDest (dest left right : List U64) (j : Nat)
    (hn : dest.length ≤ 9223372036854775807) (hj : j < dest.length) :
    (mutableGet 0 (int ((j + 1 : Nat) : Int))).run (b5MapStore dest left right) =
      (.ok (dest.getD j (u64 0)), b5MapStore dest left right) := by
  have h := cmp_read_initialized (b5MapStore dest left right) 0 0 dest hn rfl rfl j hj
  rw [List.getElem_eq_getD] at h
  exact h

theorem b5MapReadLeft (dest left right : List U64) (j : Nat)
    (hn : left.length ≤ 9223372036854775807) (hj : j < left.length) :
    (mutableGet 1 (int ((j + 1 : Nat) : Int))).run (b5MapStore dest left right) =
      (.ok (left.getD j (u64 0)), b5MapStore dest left right) := by
  have h := cmp_read_initialized (b5MapStore dest left right) 1 1 left hn rfl rfl j hj
  rw [List.getElem_eq_getD] at h
  exact h

theorem b5MapReadRight (dest left right : List U64) (j : Nat)
    (hn : right.length ≤ 9223372036854775807) (hj : j < right.length) :
    (mutableGet 2 (int ((j + 1 : Nat) : Int))).run (b5MapStore dest left right) =
      (.ok (right.getD j (u64 0)), b5MapStore dest left right) := by
  have h := cmp_read_initialized (b5MapStore dest left right) 2 2 right hn rfl rfl j hj
  rw [List.getElem_eq_getD] at h
  exact h

/-- A destination update retains both source allocations and every header. -/
theorem b5MapWriteDest (dest left right : List U64) (j : Nat) (value : U64)
    (hn : dest.length ≤ 9223372036854775807) (hj : j < dest.length) :
    (mutableSet 0 value (int ((j + 1 : Nat) : Int))).run (b5MapStore dest left right) =
      (.ok (), b5MapStore (dest.set j value) left right) := by
  have hsize := packedInt_val dest.length hn
  have hindex := packedInt_val (j + 1) (by omega)
  have haddress : ((int ((j + 1 : Nat) : Int)).val - 1).toNat = j := by
    rw [hindex]
    omega
  have hraw := metadataSetRaw (b5MapStore dest left right)
    (dest.map some ++ List.replicate 32 none) (int dest.length)
    (int ((j + 1 : Nat) : Int)) value rfl rfl
    (by rw [hsize]; simp only [List.length_append, List.length_map, List.length_replicate]; omega)
    (by rw [hindex, hsize]; omega)
  have hslots : (dest.map some ++ List.replicate 32 none).set j (some value) =
      (dest.set j value).map some ++ List.replicate 32 none := by
    rw [List.set_append_left _ _ (by simpa only [List.length_map] using hj),
      ← List.map_set]
  rw [hraw, haddress]
  simp only [b5MapStore, List.set_cons_zero, hslots, List.length_set]

theorem b5MapContents (dest left right : List U64)
    (hn : dest.length ≤ 9223372036854775807) :
    (b5MapStore dest left right).contents 0 = dest.map some := by
  rw [resizeContentsRaw (b5MapStore dest left right)
    (dest.map some ++ List.replicate 32 none) 0 dest.length rfl rfl hn]
  exact List.take_left' (List.length_map ..)

/-- A logical negation changes the default only outside the list's valid indices. -/
theorem b5MapNotGet (xs : List Bool) (i : Nat) (hi : i < xs.length) :
    (xs.map (!·)).getD i false = !(xs.getD i false) := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      exact ih i (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi)

/-- The false default distributes through Boolean conjunction even beyond either input. -/
theorem b5MapAndGet (xs ys : List Bool) (i : Nat) :
    (List.zipWith (· && ·) xs ys).getD i false =
      (xs.getD i false && ys.getD i false) := by
  induction xs generalizing ys i with
  | nil => simp only [List.zipWith_nil_left, List.getD_nil, Bool.false_and]
  | cons x xs ih =>
    cases ys with
    | nil => simp only [List.zipWith_nil_right, List.getD_nil, Bool.and_false]
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i => exact ih ys i

/-- Every complete source word may be negated without a padding adjustment. -/
theorem b5MapNotBefore (xs : List Bool) (chunk : Nat)
    (hc : chunk + 1 < wordCount xs.length) :
    not_int (packedPrefix xs chunk 64) = packedPrefix (xs.map (!·)) chunk 64 := by
  apply packedBit_ext
  intro k hk
  rw [scalar_packedBit_not _ k hk, packedWord_bit xs chunk k hk,
    packedWord_bit (xs.map (!·)) chunk k hk,
    b5MapNotGet xs (chunk * 64 + k) (by unfold wordCount at hc; omega)]

/-- Masked negation of the final word is the exact zero-padded logical encoding. -/
theorem b5MapNotLast (xs : List Bool)
    (hp : 0 < xs.length) (hn : xs.length ≤ 9223372036854775807) :
    and_int (not_int (packedPrefix xs (wordCount xs.length - 1) 64))
      (maskEnd (int xs.length)) =
      packedPrefix (xs.map (!·)) (wordCount xs.length - 1) 64 := by
  apply packedBit_ext
  intro k hk
  rw [scalar_packedBit_and, scalar_packedBit_not _ k hk,
    packedWord_bit xs _ k hk, packedWord_bit (xs.map (!·)) _ k hk,
    packedMask_last_bit xs.length k hp hn]
  by_cases hi : (wordCount xs.length - 1) * 64 + k < xs.length
  · rw [b5MapNotGet xs _ hi, decide_eq_true hi, Bool.and_true]
  · rw [decide_eq_false hi, Bool.and_false,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
        simp only [List.length_map]
        omega), Option.getD_none]

/-- Conjunction of packed words is the packed logical conjunction. -/
theorem b5MapAndWord (xs ys : List Bool) (chunk : Nat) :
    and_int (packedPrefix xs chunk 64) (packedPrefix ys chunk 64) =
      packedPrefix (List.zipWith (· && ·) xs ys) chunk 64 := by
  apply packedBit_ext
  intro k hk
  rw [scalar_packedBit_and, packedWord_bit xs chunk k hk,
    packedWord_bit ys chunk k hk,
    packedWord_bit (List.zipWith (· && ·) xs ys) chunk k hk, b5MapAndGet]

/-- The final mask preserves any correctly encoded word at that logical length. -/
theorem b5MapMaskLast (xs : List Bool)
    (hp : 0 < xs.length) (hn : xs.length ≤ 9223372036854775807) :
    and_int (packedPrefix xs (wordCount xs.length - 1) 64) (maskEnd (int xs.length)) =
      packedPrefix xs (wordCount xs.length - 1) 64 := by
  have h := resizeTakeWordLast xs xs.length hp hn
  rw [List.take_length] at h
  exact h

/-- Indexed word writes preserve the visible destination length. -/
theorem b5MapFoldLength (indices : List Nat) (dest : List U64) (value : Nat → U64) :
    (indices.foldl (fun ws j => ws.set j (value j)) dest).length = dest.length := by
  induction indices generalizing dest with
  | nil => rfl
  | cons i indices ih => rw [List.foldl_cons, ih, List.length_set]

/-- An indexed-write fold changes exactly the visited destination words. -/
theorem b5MapFoldGet (indices : List Nat) (value : Nat → U64) :
    ∀ (dest : List U64), (∀ i ∈ indices, i < dest.length) → ∀ j : Nat,
    (indices.foldl (fun ws i => ws.set i (value i)) dest).getD j (u64 0) =
      if j ∈ indices then value j else dest.getD j (u64 0) := by
  induction indices with
  | nil =>
    intro dest _ j
    simp only [List.foldl_nil, List.not_mem_nil, ite_false]
  | cons i indices ih =>
    intro dest hi j
    have hib := hi i List.mem_cons_self
    have hr := ih (dest.set i (value i))
      (by intro k hk; rw [List.length_set]; exact hi k (List.mem_cons_of_mem i hk)) j
    rw [List.foldl_cons, hr]
    by_cases hj : j ∈ indices
    · rw [if_pos hj, if_pos (List.mem_cons_of_mem i hj)]
    · rw [if_neg hj, dequeWordGetSet dest i j (value i) hib]
      by_cases he : i = j
      · subst j
        rw [if_pos rfl, if_pos List.mem_cons_self]
      · have hnot : ¬ j ∈ i :: indices := by
          intro hmem
          rcases List.mem_cons.mp hmem with hmem | hmem
          · exact he hmem.symm
          · exact hj hmem
        rw [if_neg he, if_neg hnot]

/-- Completing a prefix-write loop with the final word constructs the requested full list. -/
theorem b5MapFoldFinish (dest wanted : List U64) (value : Nat → U64)
    (hp : 0 < dest.length) (hlen : dest.length = wanted.length)
    (hbefore : ∀ j, j + 1 < dest.length → value j = wanted.getD j (u64 0)) :
    ((List.range (dest.length - 1)).foldl (fun ws j => ws.set j (value j)) dest).set
      (dest.length - 1) (wanted.getD (dest.length - 1) (u64 0)) = wanted := by
  let stage := (List.range (dest.length - 1)).foldl (fun ws j => ws.set j (value j)) dest
  have hstage : stage.length = dest.length := b5MapFoldLength _ _ _
  apply List.ext_getElem
  · rw [List.length_set, b5MapFoldLength, hlen]
  · intro j hj hj'
    have hb : j < dest.length := by simpa only [List.length_set, b5MapFoldLength] using hj
    rw [List.getElem_eq_getD (fallback := u64 0), List.getElem_eq_getD (fallback := u64 0)]
    change (stage.set (dest.length - 1) _).getD j (u64 0) = _
    rw [dequeWordGetSet stage (dest.length - 1) j _ (by rw [hstage]; omega)]
    by_cases he : dest.length - 1 = j
    · rw [if_pos he, he]
    · rw [if_neg he]
      dsimp only [stage]
      rw [b5MapFoldGet _ value dest (by intro i hi; have := List.mem_range.mp hi; omega),
        if_pos (List.mem_range.mpr (by omega))]
      exact hbefore j (by omega)
end JuliaLean.Derived.Topic5.Group1
end



set_option Elab.async false
namespace JuliaLean.Derived.Topic5.Group4

open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.int
open JuliaLean.base.bitarray JuliaLean.Proofs.base.bitarray
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic2.Group4
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group1
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group2
open JuliaLean.Proofs.base.bitarray.ArchiveSectionBLayer6

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- Native square identity execution composes size, construction and assignment. -/
theorem mtx_one_from_runs (s initialized out : State) (B A : BitMatrix) (n : I64)
    (hd : B.dims = [n, n])
    (hfalses : (matrixFalses [n, n]).run s = (.ok A, initialized))
    (hloop : (forIn (intRange (int 1) n) PUnit.unit (fun i _ => do
      let _ ← matrixSet A true [i, i]
      pure (ForInStep.yield PUnit.unit))).run initialized = (.ok PUnit.unit, out)) :
    (oneMatrix B).run s = (.ok A, out) := by
  unfold oneMatrix bitMatrixOne
  rw [shape_run_bind, mtx_read_dimensions s B n n hd]
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
  erw [mtx_run_bind_ok hfalses]
  erw [mtx_run_bind_ok hloop]
  rfl
end JuliaLean.Derived.Topic5.Group4



set_option Elab.async false



set_option Elab.async false
namespace JuliaLean.Proofs.base.bitarray.Models1Group15

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int
open JuliaLean.base.bitarray JuliaLean.base.bitarray.Models1Group15

/-- Bool push retains the original object identity and the global frame, with
native wrapping in the length field. If no chunk growth is needed, the wrapped
length is committed before any possible final scalar-write error. Arbitrary
source chunk states and aliases are included in this mutation-order contract.
Julia source: base/bitarray.jl:739-755 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
Julia documentation: base/array.jl:1326-1349; native wrapping/error-order invariant.
Useful partial result: Bool item specialization only. -/
def PushBoolFrameAndCommittedLength : Prop :=
  ∀ (runtime : AllocationData) (target : Ref 1) (B : BitVector) (item : Bool)
    (state : ObjectState), ObjectContains state target B →
    let result := (JuliaLean.base.bitarray.Models1Group15.pushBool runtime target item).run state
    let newLength := int (B.len.val + 1)
    VectorMutationFrame state result.2 target B newLength ∧
    (match result.1 with
     | .ok returned => returned = target ∧
         ∃ updated : BitVector, ObjectContains result.2 target updated ∧ updated.len = newLength
     | .error _ => True) ∧
    (B.len.val % 64 ≠ 0 →
      ∃ updated : BitVector, ObjectContains result.2 target updated ∧ updated.len = newLength)

/-- On ordinary native packed input, Bool push appends exactly the supplied
Boolean, preserves preceding bits and zero padding, and returns the same object.
Every native capacity and offset is included; too-large runtime growth is a
specified no-mutation ArgumentError, not an excluded small-bound case.
Julia source: base/bitarray.jl:739-755 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
Julia documentation: base/array.jl:1326-1349; base/bitarray.jl:1-23 (padding).
Useful partial result: Bool item specialization; typemax length is covered by
PushBoolNativeLengthWrap below rather than hidden by this nonoverflow branch. -/
def PushBoolAppendOneAndNativeLimits : Prop :=
  ∀ (runtime : AllocationData) (target : Ref 1) (B : BitVector) (item : Bool)
    (state : ObjectState), ObjectContains state target B →
    AllocationInput runtime state.memory → NativeRawChunkMemory state.memory →
    ConsistentPackedArray state.memory B → B.len.val < IntTy.max .i64 →
    let result := (JuliaLean.base.bitarray.Models1Group15.pushBool runtime target item).run state
    if GrowthExceedsNativeByteLimit state.memory B.chunks ((B.len.val.toNat + 1 + 63) / 64) then
      result.1 = .error (.argument JuliaLean.base.array.genericMemorySizeMessage) ∧ result.2 = state
    else result.1 = .ok target ∧
      ∃ updated : BitVector, ObjectContains result.2 target updated ∧
        updated.len.val = B.len.val + 1 ∧ updated.chunks = B.chunks ∧ updated.dims = B.dims ∧
        ConsistentPackedArray result.2.memory updated ∧
        PackedBitValue result.2.memory updated B.len.val.toNat = some (if item then 1 else 0) ∧
        (∀ position : Nat, position < B.len.val.toNat →
          PackedBitValue result.2.memory updated position = PackedBitValue state.memory B position)

/-- Independent physical outcome of the write reached after native length wrap.
The wrapped predecessor is typemax(Int), so the addressed one-based chunk is
2^57 and the bit is 63. Missing headers, short windows and absent cells are
bounds failures; an explicit unassigned raw cell is undefinedReference. A
readable cell permits the write exactly when its one-based backing position
is positive and representable. The extra checks retain the installed raw
boundary's behavior on malformed headers as well as all native valid windows.
No allocation, setter model or correctness premise defines the expected result. -/
def WrappedPushStorageOutcome (before after : MutableMemory U64) (chunks : Nat)
    (target : Ref 1) (returned : Except JuliaLean.base.array.Error (Ref 1)) : Prop :=
  let chunk : Int := (2 : Int) ^ 57
  let boundsFailure := returned = .error .bounds ∧ after = before
  match before.arrays[chunks]? with
  | none => boundsFailure
  | some header =>
      if header.size.val < chunk then boundsFailure
      else match before.memories[header.reference.1]? with
        | none => boundsFailure
        | some slots =>
            let position := header.reference.2.val + chunk - 1
            match slots[(position - 1).toNat]? with
            | none => boundsFailure
            | some none => returned = .error .undefinedReference ∧ after = before
            | some (some _) =>
                if 1 ≤ position ∧ position ≤ IntTy.max .i64 ∧
                    position ≤ (slots.length : Int) then
                  returned = .ok target ∧
                  ∃ word : U64, SingleStoredBitWrite before after header.reference.1
                    (position - 1).toNat 63 true word
                else boundsFailure

/-- The source's unchecked increment at native maximum length wraps the stored
length to typemin before any subsequent error. False returns without accessing
chunks. For true, the specialized rank-one unchecked OneTo axis uses unsigned
bounds comparison and accepts the wrapped typemin index; the packed setter then
addresses chunk 2^57, bit 63. Sufficient readable physical backing therefore
succeeds and changes exactly that bit. Short or missing storage raises the
installed boundary's BoundsError, while explicit raw unassigned markers give
undefinedReference. Every case preserves other object headers and commits the
wrapped target length; failures leave the backing heap unchanged.
All capacities are included, with no small-size restriction. In particular,
2^57 UInt64 words occupy 2^60 bytes, below the native raw-memory size bound.
This is an extreme source-behavior invariant, not an asserted documented
correctness promise or a runtime-confirmed Julia bug.
Julia source: base/bitarray.jl:122,675-692,745-754;
base/abstractarray.jl:100-103,141,396,753 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
Useful partial result: Bool-valued push only. -/
def PushBoolNativeLengthWrap : Prop :=
  ∀ (runtime : AllocationData) (target : Ref 1) (B : BitVector) (item : Bool)
    (state : ObjectState), ObjectContains state target B → B.len.val = IntTy.max .i64 →
    let result := (JuliaLean.base.bitarray.Models1Group15.pushBool runtime target item).run state
    (if item then WrappedPushStorageOutcome state.memory result.2.memory B.chunks target result.1
     else result.1 = .ok target ∧ result.2.memory = state.memory) ∧
    result.2.objects.length = state.objects.length ∧
    (∀ identity : Nat, identity ≠ target.identity → result.2.objects[identity]? = state.objects[identity]?) ∧
    ∃ updated : BitVector, ObjectContains result.2 target updated ∧
      updated.len.val = IntTy.min .i64 ∧ updated.chunks = B.chunks ∧ updated.dims = B.dims
end JuliaLean.Proofs.base.bitarray.Models1Group15



set_option Elab.async false



set_option Elab.async false
namespace JuliaLean.Derived.Topic9.Group5

open JuliaLean JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray
open JuliaLean.Derived.Topic2.Group4
open JuliaLean.Derived.Topic3.Group1

theorem bh_mask_quotient (r : Int) (hr0 : 0 ≤ r) (hr64 : r < 64) :
    wrapInt .u64 ((18446744073709551615 : Int) / (2 : Int) ^ ((-r) % 64).toNat) =
      (2 : Int) ^ (if r = 0 then 64 else r.toNat) - 1 := by
  have hc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29 ∨ r = 30 ∨ r = 31 ∨ r = 32 ∨ r = 33 ∨ r = 34 ∨ r = 35 ∨ r = 36 ∨ r = 37 ∨ r = 38 ∨ r = 39 ∨ r = 40 ∨ r = 41 ∨ r = 42 ∨ r = 43 ∨ r = 44 ∨ r = 45 ∨ r = 46 ∨ r = 47 ∨ r = 48 ∨ r = 49 ∨ r = 50 ∨ r = 51 ∨ r = 52 ∨ r = 53 ∨ r = 54 ∨ r = 55 ∨ r = 56 ∨ r = 57 ∨ r = 58 ∨ r = 59 ∨ r = 60 ∨ r = 61 ∨ r = 62 ∨ r = 63 := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst r <;> decide

theorem bh_mask_val (length : I64) :
    (maskEnd length).val =
      (2 : Int) ^ (if length.val % 64 = 0 then 64 else (length.val % 64).toNat) - 1 := by
  have hneg : (-length).val % 64 = (-length.val) % 64 := by
    change (((-length.val + 9223372036854775808) % 18446744073709551616 -
      9223372036854775808) % 64) = (-length.val) % 64
    omega
  have hmod0 : 0 ≤ (mod64 (-length)).val := by
    rw [scalar_mod64_val]
    exact Int.emod_nonneg _ (by decide)
  rw [maskEnd, JuliaLean.Proofs.base.int.lshr_int_val,
    JuliaLean.Proofs.base.int.pattern_of_nonneg _ hmod0, scalar_mod64_val, hneg]
  change wrapInt .u64 ((18446744073709551615 : Int) / (2 : Int) ^ ((-length.val) % 64).toNat) = _
  have hrem : (-length.val) % 64 = (-(length.val % 64)) % 64 := by omega
  rw [hrem]
  exact bh_mask_quotient _ (Int.emod_nonneg _ (by decide))
    (Int.emod_lt_of_pos _ (by decide))
end JuliaLean.Derived.Topic9.Group5



set_option Elab.async false



set_option Elab.async false
namespace JuliaLean.Derived.Topic9.Group5

open JuliaLean JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.base.bitarray.Models1Group15
open JuliaLean.Proofs.base.bitarray.Models1Group15
open JuliaLean.Proofs.base.bitarray
open JuliaLean.Proofs.base.array

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem sp_object_set_contains {N : Nat} (state : ObjectState) (reference : Ref N)
    (old header : BitArray N) (h : ObjectContains state reference old) :
    ObjectContains {state with objects := state.objects.set reference.identity ⟨N, header⟩}
      reference header := by
  have hlt : reference.identity < state.objects.length :=
    (List.getElem?_eq_some_iff.mp h).choose
  exact List.getElem?_set_self hlt

theorem sp_setObjectLength_run {N : Nat} (state : ObjectState) (reference : Ref N)
    (old : BitArray N) (length : I64) (h : ObjectContains state reference old) :
    (setObjectLength reference length).run state =
      (.ok (), {state with objects := (state.objects.set reference.identity
        ⟨N, {old with len := length}⟩)}) := by
  simp only [setObjectLength, rc_run_bind, rc_readObject state reference old h,
    rc_writeObject state reference old _ h]

theorem sp_push_noGrowth_run (runtime : AllocationData) (target : Ref 1)
    (B : BitVector) (item : Bool) (state : ObjectState)
    (hobj : ObjectContains state target B) (hmod : B.len.val % 64 ≠ 0) :
    let updated : BitVector := {B with len := B.len + int 1}
    let committed : ObjectState :=
      {state with objects := state.objects.set target.identity ⟨1, updated⟩}
    (pushBool runtime target item).run state =
      if item then
        let result := (setIndexBool updated true updated.len).run state.memory
        (result.1.map (fun _ => target), {committed with memory := result.2})
      else (.ok target, committed) := by
  dsimp only
  have hne : (mod64 (bitArrayLength B) == int 0) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro he
    have hv := congrArg Subtype.val he
    rw [JuliaLean.Derived.Topic3.Group1.scalar_mod64_val] at hv
    exact hmod hv
  have hnew := sp_object_set_contains state target B {B with len := B.len + int 1} hobj
  simp only [pushBool, JuliaLean.base.number.convertSame, rc_run_bind,
    rc_readObject state target B hobj, hne, Bool.false_eq_true, ite_false, rc_run_pure,
    sp_setObjectLength_run state target B (B.len + int 1) hobj]
  cases item
  · rfl
  · simp only [ite_true, rc_run_bind, rc_readObject _ target _ hnew, rc_liftBit,
      bitArrayLength]
    cases hr : (setIndexBool {B with len := B.len + int 1} true (B.len + int 1)).run state.memory with
    | mk result memory => cases result <;> rfl

theorem sp_push_growth_run (runtime : AllocationData) (target : Ref 1)
    (B : BitVector) (item : Bool) (state : ObjectState)
    (hobj : ObjectContains state target B) (hmod : B.len.val % 64 = 0) :
    let grow : BitMutationM Unit := do
      growRawChunks runtime B.chunks (int 1)
      let last ← mutableLength B.chunks
      mutableSet B.chunks (u64 0) last
    let updated : BitVector := { B with len := B.len + int 1 }
    let committed := state.objects.set target.identity ⟨1, updated⟩
    (pushBool runtime target item).run state =
      match grow.run state.memory with
      | (.error e, after) => (.error e, ⟨after, state.objects⟩)
      | (.ok _, after) =>
        if item then
          let result := (setIndexBool updated true updated.len).run after
          (result.1.map (fun _ => target), ⟨result.2, committed⟩)
        else (.ok target, ⟨after, committed⟩) := by
  dsimp only
  have hm : mod64 (bitArrayLength B) = int 0 := by
    apply Subtype.ext
    rw [JuliaLean.Derived.Topic3.Group1.scalar_mod64_val]
    exact hmod
  have hprefix : (do
      liftBit (growRawChunks runtime B.chunks (int 1))
      liftBit (do
        let last ← mutableLength B.chunks
        mutableSet B.chunks (u64 0) last) : ObjectM Unit) =
      liftBit (do
        growRawChunks runtime B.chunks (int 1)
        let last ← mutableLength B.chunks
        mutableSet B.chunks (u64 0) last) := by
    funext s
    let grow := growRawChunks runtime B.chunks (int 1)
    let clear : BitMutationM Unit := do
      let last ← mutableLength B.chunks
      mutableSet B.chunks (u64 0) last
    change (((liftBit grow >>= fun _ => liftBit clear).run s) =
      ((liftBit (grow >>= fun _ => clear)).run s))
    simp only [rc_run_bind, rc_liftBit, stateExcept_bind]
    rcases (growRawChunks runtime B.chunks (int 1)).run s.memory with ⟨r, after⟩
    cases r <;> rfl
  simp only [pushBool, JuliaLean.base.number.convertSame, rc_run_bind,
    rc_readObject state target B hobj, hm, beq_self_eq_true, ite_true, hprefix, rc_liftBit]
  rcases hg : (growRawChunks runtime B.chunks (int 1)).run state.memory with ⟨g, after⟩
  cases g with
  | error e => simp only [stateExcept_bind, hg]
  | ok _ =>
    simp only [stateExcept_bind, hg]
    rcases hl : (mutableLength B.chunks).run after with ⟨l, sized⟩
    cases l with
    | error e => rfl
    | ok last =>
      dsimp only
      rcases hz : (mutableSet B.chunks (u64 0) last).run sized with ⟨z, cleared⟩
      cases z with
      | error e => rfl
      | ok _ =>
        have hkeep : ObjectContains ⟨cleared, state.objects⟩ target B := hobj
        have hnew := sp_object_set_contains ⟨cleared, state.objects⟩ target B
          { B with len := B.len + int 1 } hkeep
        simp only [hz, rc_run_bind, rc_readObject _ target B hkeep,
          sp_setObjectLength_run _ target B (B.len + int 1) hkeep]
        cases item
        · rfl
        · simp only [ite_true, rc_run_bind, rc_readObject _ target _ hnew, rc_liftBit, bitArrayLength]
          rcases (setIndexBool {B with len := B.len + int 1} true (B.len + int 1)).run cleared with
            ⟨r, memory⟩
          cases r <;> rfl

private theorem sp_push_set_frame (s : MutableMemory U64) (B : BitVector) (i : I64) :
    let after := ((setIndexBool B true i).run s).2
    FixedHeapShape s after ∧
    ∀ header, s.arrays[B.chunks]? = some header →
      ∀ m, m ≠ header.reference.1 → after.memories[m]? = s.memories[m]? := by
  dsimp only
  have hrun := sp_publicWrite_run s B true i
  cases hb : ScalarIndexAccepted B i
  · rw [hrun]
    simp only [hb, Bool.false_eq_true, ite_false]
    exact ⟨(sp_frame_refl s B.chunks).1, fun _ _ _ _ => True.intro⟩
  · have hg := sp_mutableGet_readonly s B.chunks (getChunksId i).1
    rcases hr : (mutableGet B.chunks (getChunksId i).1).run s with ⟨result, mid⟩
    rw [hr] at hg
    change mid = s at hg
    subst mid
    cases result with
    | error e =>
      rw [hrun]
      simp only [hb, ite_true, unsafeBitSetIndex, unsafeBitSetIndexAt, stateExcept_bind, hr]
      exact ⟨(sp_frame_refl s B.chunks).1, fun _ _ _ _ => True.intro⟩
    | ok w =>
      let v := or_int w (shl_int (u64 1) (getChunksId i).2)
      have hsnd : ((setIndexBool B true i).run s).2 =
          ((mutableSet B.chunks v (getChunksId i).1).run s).2 := by
        rw [hrun]
        simp only [hb, ite_true, unsafeBitSetIndex, unsafeBitSetIndexAt, stateExcept_bind, hr]
        rcases (mutableSet B.chunks v (getChunksId i).1).run s with ⟨result, after⟩
        cases result <;> rfl
      rw [hsnd]
      refine ⟨(sp_mutableSet_frame s B.chunks v (getChunksId i).1).1, ?_⟩
      intro header ha m hne
      simp only [sp_mutableSet_run, ha]
      split
      · split
        · rfl
        · split
          · exact List.getElem?_set_ne (Ne.symm hne)
          · rfl
      · rfl

/-- When the logical length is inside a chunk, push commits the length even if
the final scalar write fails on an alias with insufficient storage. -/
theorem sp_push_noGrowth_frame (runtime : AllocationData) (target : Ref 1)
    (B : BitVector) (item : Bool) (state : ObjectState)
    (hobj : ObjectContains state target B) (hmod : B.len.val % 64 ≠ 0) :
    let result := (pushBool runtime target item).run state
    let newLength := int (B.len.val + 1)
    VectorMutationFrame state result.2 target B newLength ∧
    (match result.1 with
     | .ok returned => returned = target ∧
         ∃ updated : BitVector, ObjectContains result.2 target updated ∧ updated.len = newLength
     | .error _ => True) ∧
    (∃ updated : BitVector, ObjectContains result.2 target updated ∧ updated.len = newLength) := by
  let updated : BitVector := {B with len := B.len + int 1}
  let committed := state.objects.set target.identity ⟨1, updated⟩
  have hc : ∀ mem, ObjectContains ⟨mem, committed⟩ target updated :=
    fun _ => sp_object_set_contains state target B updated hobj
  have frame (mem : MutableMemory U64) (hs : FixedHeapShape state.memory mem)
      (hm : ∀ header, state.memory.arrays[B.chunks]? = some header →
        ∀ m, m ≠ header.reference.1 → mem.memories[m]? = state.memory.memories[m]?) :
      VectorMutationFrame state ⟨mem, committed⟩ target B (int (B.len.val + 1)) := by
    refine ⟨List.length_set, ?_, ⟨updated, hc mem, rfl, rfl, Or.inr rfl⟩,
      congrArg List.length hs.1, ?_, ?_, ?_, fun m _ => hs.2.2 m, ?_⟩
    · intro j hj
      exact List.getElem?_set_ne (Ne.symm hj)
    · intro j _
      rw [hs.1]
    · change state.memory.memories.length ≤ mem.memories.length
      exact Nat.le_of_eq hs.2.1.symm
    · change mem.memories.length ≤ state.memory.memories.length + 1
      rw [hs.2.1]
      omega
    · intro header hh m _ hne
      exact hm header hh m hne
  dsimp only
  rw [sp_push_noGrowth_run runtime target B item state hobj hmod]
  cases item
  · exact ⟨frame state.memory (sp_frame_refl state.memory B.chunks).1 (fun _ _ _ _ => rfl),
      ⟨rfl, updated, hc _, rfl⟩, updated, hc _, rfl⟩
  · have hframe := sp_push_set_frame state.memory updated updated.len
    rcases hw : (setIndexBool updated true updated.len).run state.memory with ⟨r, mem⟩
    rw [hw] at hframe
    cases r with
    | error e => exact ⟨frame mem hframe.1 hframe.2, trivial, updated, hc mem, rfl⟩
    | ok _ => exact ⟨frame mem hframe.1 hframe.2, ⟨rfl, updated, hc mem, rfl⟩,
        updated, hc mem, rfl⟩

theorem sp_push_false_noGrowth_values (runtime : AllocationData) (target : Ref 1)
    (B : BitVector) (state : ObjectState) (hobj : ObjectContains state target B)
    (hpacked : ConsistentPackedArray state.memory B)
    (hmax : B.len.val < IntTy.max .i64) (hmod : B.len.val % 64 ≠ 0) :
    let result := (pushBool runtime target false).run state
    GrowthExceedsNativeByteLimit state.memory B.chunks ((B.len.val.toNat + 1 + 63) / 64) = false ∧
    result.1 = .ok target ∧
    ∃ updated : BitVector, ObjectContains result.2 target updated ∧
      updated.len.val = B.len.val + 1 ∧ updated.chunks = B.chunks ∧ updated.dims = B.dims ∧
      ConsistentPackedArray result.2.memory updated ∧
      PackedBitValue result.2.memory updated B.len.val.toNat = some 0 ∧
      ∀ position : Nat, position < B.len.val.toNat →
        PackedBitValue result.2.memory updated position = PackedBitValue state.memory B position := by
  dsimp only
  rw [sp_push_noGrowth_run runtime target B false state hobj hmod]
  let updated : BitVector := {B with len := B.len + int 1}
  obtain ⟨hn, hv, hcount, hread, hpad⟩ := hpacked
  have hi : updated.len.val = B.len.val + 1 := by
    change (B.len + int 1).val = _
    exact ival_add_one _ (by change B.len.val < 9223372036854775807 at hmax; omega)
  have hj : updated.len.val.toNat = B.len.val.toNat + 1 := by omega
  have hrem : B.len.val.toNat % 64 ≠ 0 := by
    intro hz
    apply hmod
    omega
  have hwords : (B.len.val.toNat + 1 + 63) / 64 = (state.memory.contents B.chunks).length := by
    rw [hcount]
    omega
  have hg : GrowthExceedsNativeByteLimit state.memory B.chunks ((B.len.val.toNat + 1 + 63) / 64) = false := by
    obtain ⟨mem, off, size, slots, h⟩ := validVector_vecAt hv
    have hc : (state.memory.contents B.chunks).length = size.val.toNat := by
      rw [h.contents, vwWindow_length h]
    rw [hwords, hc]
    simp only [GrowthExceedsNativeByteLimit, h.1, h.2.1, Nat.le_refl, ite_true]
  have hnew := sp_object_set_contains state target B updated hobj
  have hup : ConsistentPackedArray state.memory updated := by
    refine ⟨by omega, hv, ?_, hread, ?_⟩
    · change (state.memory.contents B.chunks).length = (updated.len.val.toNat + 63) / 64
      rw [hj, hwords]
    · intro i hlow hhigh
      have hbit : B.len.val.toNat ≤ i := by omega
      exact hpad i hbit hhigh
  have hlast : PackedBitValue state.memory updated B.len.val.toNat = some 0 :=
    hpad _ (Nat.le_refl _) (by rw [hcount]; omega)
  exact ⟨hg, rfl, updated, hnew, hi, rfl, rfl, hup, hlast, fun _ _ => rfl⟩

private theorem sp_same_chunk_different_bit {i j : Nat} (hc : i / 64 = j / 64)
    (hne : i ≠ j) : i % 64 ≠ j % 64 := by omega

private theorem sp_push_word_observe (old : U64) (p j : Nat) (hc : j / 64 = p / 64) :
    let word := or_int old (shl_int (u64 1) (int ((p % 64 : Nat) : Int)))
    ((word.val / (2 : Int) ^ (j % 64)) % 2) =
      if j = p then 1 else (old.val / (2 : Int) ^ (j % 64)) % 2 := by
  have hbits := JuliaLean.Derived.Topic3.Group1.scalar_set_word_bits old
    (p % 64) (j % 64) true (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  simp only [ite_true] at hbits
  dsimp only
  rw [sp_bit_value, hbits, sp_bit_value]
  by_cases he : j = p
  · simp only [he, ite_true]
  · rw [if_neg (sp_same_chunk_different_bit hc he), if_neg he]

open JuliaLean.Proofs.base.array (vwGet_run vwSet_run vwWindow_length vwWindow_set) in
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic2.Group4 (packedInt_val) in
private theorem sp_push_writeLast (s : MutableMemory U64) (B : BitArray 1) (p : Nat)
    (hn : B.len.val = (p : Int) + 1) (hv : s.validVector B.chunks)
    (hi : p / 64 < (s.contents B.chunks).length) (hr : ReadableChunks s B.chunks) :
    ∃ out, (setIndexBool B true B.len).run s = (.ok B, out) ∧
      out.validVector B.chunks ∧
      (out.contents B.chunks).length = (s.contents B.chunks).length ∧
      ReadableChunks out B.chunks ∧
      ∀ j, PackedBitValue out B j = if j = p then some 1 else PackedBitValue s B j := by
  obtain ⟨mem, off, size, slots, h⟩ := validVector_vecAt hv
  have hp : p + 1 ≤ 9223372036854775807 := by
    have hb := JuliaLean.Proofs.base.array.ival_bounds B.len
    omega
  let i := int ((p / 64 + 1 : Nat) : Int)
  have hiv : i.val = (p / 64 : Nat) + (1 : Int) := by
    dsimp only [i]
    rw [packedInt_val _ (by omega), Int.natCast_add, Int.natCast_one]
  have hlen : B.len = int ((p + 1 : Nat) : Int) := by
    apply Subtype.ext
    rw [hn, packedInt_val _ hp, Int.natCast_add, Int.natCast_one]
  have haddr : getChunksId B.len = (i, int ((p % 64 : Nat) : Int)) := by
    rw [hlen, JuliaLean.Derived.Topic3.Group1.scalar_chunks_nat p hp]
  have hwin : (s.contents B.chunks).length = size.val.toNat := by
    rw [h.contents, vwWindow_length h]
  have hgood : 1 ≤ i.val ∧ i.val ≤ size.val := by omega
  obtain ⟨old, hold⟩ := hr _ (List.getElem_mem hi)
  have hc : (s.contents B.chunks)[p / 64]? = some (some old) := by
    rw [List.getElem?_eq_getElem hi, hold]
  have hind : (i.val - 1).toNat = p / 64 := by
    rw [hiv, Int.add_sub_cancel, Int.toNat_natCast]
  let word := or_int old (shl_int (u64 1) (int ((p % 64 : Nat) : Int)))
  let physical := (off.val - 1 + i.val - 1).toNat
  let out := {s with memories := s.memories.set mem (slots.set physical (some word))}
  have hg := vwGet_run s B.chunks mem off size slots h i hgood
  rw [hind, ← h.contents, hc] at hg
  have hw := vwSet_run s B.chunks mem off size slots h i hgood word
  have hout : VecAt out B.chunks mem off size (slots.set physical (some word)) := h.set _ _
  have hcontent : out.contents B.chunks = (s.contents B.chunks).set (p / 64) (some word) := by
    rw [hout.contents, vwWindow_set slots off size i _ h.2.2.1 hgood.1, ← h.contents, hind]
  have ha : ScalarIndexAccepted B B.len = true := by
    have hp' : 0 ≤ (p : Int) ∧ (p : Int) + 1 < (2 : Int)^64 := by omega
    simp only [ScalarIndexAccepted, if_pos rfl, decide_eq_true_eq, hn]
    rw [show (p : Int) + 1 - 1 = p by omega,
      Int.emod_eq_of_lt hp'.1 (by omega), Int.emod_eq_of_lt (by omega) hp'.2]
    omega
  refine ⟨out, ?_, hout.valid, by rw [hcontent, List.length_set], ?_, ?_⟩
  · rw [sp_publicWrite_run, ha]
    simp only [ite_true, unsafeBitSetIndex, haddr, unsafeBitSetIndexAt,
      stateExcept_bind, hg, hw, word, stateExcept_pure]
    rfl
  · intro cell hcell
    rw [hcontent] at hcell
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hcell
    by_cases he : j = p / 64
    · subst j
      rw [List.getElem_set_self] at hget
      exact ⟨word, hget.symm⟩
    · rw [List.getElem_set_ne (Ne.symm he)] at hget
      exact hr _ (hget ▸ List.getElem_mem _)
  · intro j
    unfold PackedBitValue
    rw [hcontent]
    by_cases hchunk : j / 64 = p / 64
    · have hvalue := congrArg some (sp_push_word_observe old p j hchunk)
      rw [hchunk, List.getElem?_set_self hi, hc]
      by_cases he : j = p
      · simpa only [if_pos he] using hvalue
      · simpa only [if_neg he] using hvalue
    · have hne : j ≠ p := fun he => hchunk (congrArg (fun n : Nat => n / 64) he)
      rw [List.getElem?_set_ne (Ne.symm hchunk), if_neg hne]

theorem sp_push_true_noGrowth_values (runtime : AllocationData) (target : Ref 1)
    (B : BitVector) (state : ObjectState) (hobj : ObjectContains state target B)
    (hpacked : ConsistentPackedArray state.memory B)
    (hmax : B.len.val < IntTy.max .i64) (hmod : B.len.val % 64 ≠ 0) :
    let result := (pushBool runtime target true).run state
    GrowthExceedsNativeByteLimit state.memory B.chunks ((B.len.val.toNat + 1 + 63) / 64) = false ∧
    result.1 = .ok target ∧
    ∃ updated : BitVector, ObjectContains result.2 target updated ∧
      updated.len.val = B.len.val + 1 ∧ updated.chunks = B.chunks ∧ updated.dims = B.dims ∧
      ConsistentPackedArray result.2.memory updated ∧
      PackedBitValue result.2.memory updated B.len.val.toNat = some 1 ∧
      ∀ position : Nat, position < B.len.val.toNat →
        PackedBitValue result.2.memory updated position = PackedBitValue state.memory B position := by
  have hfalse := sp_push_false_noGrowth_values runtime target B state hobj hpacked hmax hmod
  let p := B.len.val.toNat
  let updated : BitVector := {B with len := B.len + int 1}
  obtain ⟨hn, hv, hcount, hread, hpad⟩ := hpacked
  have hlen : updated.len.val = B.len.val + 1 :=
    ival_add_one _ (by change B.len.val < 9223372036854775807 at hmax; omega)
  have hnew : updated.len.val.toNat = p + 1 := by dsimp only [p]; omega
  have hn' : updated.len.val = (p : Int) + 1 := by dsimp only [p]; omega
  have hrem : p % 64 ≠ 0 := by dsimp only [p]; omega
  have hi : p / 64 < (state.memory.contents B.chunks).length := by
    rw [hcount]
    change p / 64 < (p + 63) / 64
    omega
  obtain ⟨out, hw, hout, hlenout, hreadout, hbits⟩ :=
    sp_push_writeLast state.memory updated p hn' hv hi hread
  have hrun : (pushBool runtime target true).run state =
      (.ok target, ⟨out, state.objects.set target.identity ⟨1, updated⟩⟩) := by
    rw [sp_push_noGrowth_run runtime target B true state hobj hmod]
    change ((((setIndexBool updated true updated.len).run state.memory).1.map (fun _ => target),
      ⟨((setIndexBool updated true updated.len).run state.memory).2,
        state.objects.set target.identity ⟨1, updated⟩⟩) : Except Error (Ref 1) × ObjectState) = _
    rw [hw]
    rfl
  dsimp only
  rw [hrun]
  refine ⟨hfalse.1, rfl, updated, sp_object_set_contains state target B updated hobj,
    hlen, rfl, rfl, ⟨by omega, hout, ?_, hreadout, ?_⟩, ?_, ?_⟩
  · change (out.contents updated.chunks).length = (updated.len.val.toNat + 63) / 64
    rw [hlenout, hnew]
    change (state.memory.contents B.chunks).length = (p + 1 + 63) / 64
    rw [hcount]
    change (p + 63) / 64 = (p + 1 + 63) / 64
    omega
  · intro j hj hk
    rw [hbits, if_neg (by omega)]
    change PackedBitValue state.memory B j = some 0
    exact hpad j (by omega) (by
      change j < 64 * (out.contents updated.chunks).length at hk
      rwa [hlenout] at hk)
  · rw [hbits, if_pos rfl]
  · intro j hj
    rw [hbits, if_neg (by omega)]
    rfl

private theorem sp_push_grow_dispatch (runtime : AllocationData) (s : MutableMemory U64)
    (a mem : Nat) (off size : I64) (slots : List (Option U64))
    (h : VecAt s a mem off size slots) :
    (growRawChunks runtime a (int 1)).run s =
      if (slots.length : Int) - (off.val - 1) - size.val < 1 then
        match (growendInternal (rawChunkStorage runtime) a (int 1) size).run s with
        | (.error e, after) => (.error e, after)
        | (.ok _, after) =>
            ((mutableStorage (MemoryLayoutMetadata.ofRuntime uint64Layout)).setSize
              a (size + int 1)).run after
      else (.ok (), {s with arrays := s.arrays.set a ⟨(mem, off), size + int 1⟩}) := by
  obtain ⟨ha, hm, ho, hn, he, hc⟩ := h
  let layout := MemoryLayoutMetadata.ofRuntime uint64Layout
  have hcap : (JInt.wrap .i64 (slots.length : Int)).val = slots.length :=
    ival_wrap _ (by omega)
  have hOff : (off - one).val = off.val - 1 := ival_sub_one off (by omega)
  have hrem : (JInt.wrap .i64 (slots.length : Int) - (off - one)).val =
      slots.length - (off.val - 1) := by
    rw [ival_sub _ _ (by rw [hcap, hOff]; omega), hcap, hOff]
  have hfree : (JInt.wrap .i64 (slots.length : Int) - (off - one) - size).val =
      slots.length - (off.val - 1) - size.val := by
    rw [ival_sub _ _ (by rw [hrem]; omega), hrem]
  have hcmp : (JInt.wrap .i64 (slots.length : Int) - (off - one) - size < int 1) ↔
      (slots.length : Int) - (off.val - 1) - size.val < 1 := by
    rw [jlt_iff, hfree]
    rfl
  have hsize := ms_setSize_run (layout := layout) s a ⟨(mem, off), size⟩ ha (size + int 1)
  have href := mutableRef_run s a _ ha
  have hlength := mutableLength_run s a _ ha
  have hmem := mutableMemLength_run (layout := layout) s mem slots hm
  change ((rawChunkStorage runtime).memLength mem).run s = _ at hmem
  change ((rawChunkStorage runtime).setSize a (size + int 1)).run s = _ at hsize
  unfold growRawChunks growend
  simp only [show int 1 ≥ (zero : I64) from by decide, decide_true, Bool.not_true,
    Bool.false_eq_true, ite_false, stateExcept_bind, stateExcept_pure,
    show (rawChunkStorage runtime).ref = mutableRef from rfl, href,
    show (rawChunkStorage runtime).length = mutableLength from rfl, hlength,
    show (rawChunkStorage runtime).memory (mem, off) = mem from rfl,
    show (rawChunkStorage runtime).offset (mem, off) = off from rfl, hmem, hcmp]
  split
  · rw [stateExcept_bind]
    rcases (growendInternal (rawChunkStorage runtime) a (int 1) size).run s with ⟨r, after⟩
    cases r <;> rfl
  · exact hsize

private theorem sp_push_clearLast (s : MutableMemory U64) (a mem : Nat)
    (off size : I64) (slots old : List (Option U64)) (h : VecAt s a mem off size slots)
    (hsize : size.val = (old.length : Int) + 1)
    (hprefix : (s.contents a).take old.length = old) :
    ∃ after, ((do
        let last ← mutableLength a
        mutableSet a (u64 0) last : BitMutationM Unit)).run s = (.ok (), after) ∧
      after.validVector a ∧ after.contents a = old ++ [some (u64 0)] := by
  let position := (off.val - 1 + size.val - 1).toNat
  let after : MutableMemory U64 :=
    {s with memories := s.memories.set mem (slots.set position (some (u64 0)))}
  have hs : 1 ≤ size.val ∧ size.val ≤ size.val := by omega
  have wr := vwSet_run s a mem off size slots h size hs (u64 0)
  have hl := mutableLength_run s a _ h.1
  have ha : VecAt after a mem off size (slots.set position (some (u64 0))) := h.set _ _
  have hi : (size.val - 1).toNat = old.length := by
    rw [hsize, Int.add_sub_cancel, Int.toNat_natCast]
  have hlen : (s.contents a).length = old.length + 1 := by
    rw [h.contents, vwWindow_length h, hsize, ← Int.natCast_one, ← Int.natCast_add,
      Int.toNat_natCast]
  refine ⟨after, ?_, ha.valid, ?_⟩
  · simp only [stateExcept_bind, hl, wr]
    rfl
  · rw [ha.contents, vwWindow_set slots off size size _ h.2.2.1 hs.1, ← h.contents, hi]
    exact list_set_last _ old _ _ hlen hprefix

private theorem sp_push_grow_inPlace (runtime : AllocationData) (s : MutableMemory U64)
    (a mem : Nat) (off size : I64) (slots : List (Option U64))
    (h : VecAt s a mem off size slots)
    (hroom : off.val + size.val ≤ slots.length) :
    let clear : BitMutationM Unit := do
      growRawChunks runtime a (int 1)
      let last ← mutableLength a
      mutableSet a (u64 0) last
    ∃ after, clear.run s = (.ok (), after) ∧
      after.validVector a ∧ after.contents a = s.contents a ++ [some (u64 0)] := by
  dsimp only
  let after : MutableMemory U64 :=
    {s with arrays := s.arrays.set a ⟨(mem, off), size + int 1⟩}
  have hoff := h.2.2.1
  have hsize := h.2.2.2.1
  have hcap := h.2.2.2.2.2
  have hnext : (size + int 1).val = size.val + 1 :=
    ival_add_one _ (by omega)
  have ha : VecAt after a mem off (size + int 1) slots :=
    ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.mp h.1).choose,
      h.2.1, hoff, by omega, by omega, hcap⟩
  have hlen : (s.contents a).length = size.val.toNat := by
    rw [h.contents, vwWindow_length h]
  have hprefix : (after.contents a).take (s.contents a).length = s.contents a := by
    rw [hlen, ha.contents, h.contents]
    simp only [vwWindow, List.take_take,
      Nat.min_eq_left (show size.val.toNat ≤ (size + int 1).val.toNat by omega)]
  obtain ⟨out, hclear, hv, hc⟩ := sp_push_clearLast after a mem off (size + int 1)
    slots (s.contents a) ha (by omega) hprefix
  have hg := sp_push_grow_dispatch runtime s a mem off size slots h
  rw [if_neg (show ¬ (slots.length : Int) - (off.val - 1) - size.val < 1 by omega)] at hg
  refine ⟨out, ?_, hv, hc⟩
  rw [stateExcept_bind, hg]
  exact hclear

open JuliaLean.Proofs.base.array.opusGrowth in
private theorem sp_push_slide (runtime : AllocationData) (s : MutableMemory U64)
    (a mem : Nat) (off size : I64) (slots : List (Option U64))
    (h : VecAt s a mem off size slots)
    (hfit : off.val + size.val ≤ 9223372036854775807)
    (hleft : size.val + 1 < off.val - 1)
    (hshift : (size.val + 1) / 4 < off.val - 1 - (size.val + 1)) :
    (growendInternal (rawChunkStorage runtime) a (int 1) size).run s =
      (growendInternal (mutableStorage (MemoryLayoutMetadata.ofRuntime uint64Layout))
        a (int 1) size).run s := by
  let layout := MemoryLayoutMetadata.ofRuntime uint64Layout
  let raw := rawChunkStorage runtime
  have hn := h.2.2.2.1
  have ho := h.2.2.1
  have hv : (size + int 1).val = size.val + 1 := ival_add_one _ (by omega)
  have hf : (off - one).val = off.val - 1 := ival_sub_one _ (by omega)
  have ha1 := ms_checkedAdd_run (layout := layout) s size (int 1) (by
    change -9223372036854775808 ≤ size.val + 1 ∧ size.val + 1 ≤ 9223372036854775807
    omega)
  have ha2 := ms_checkedAdd_run (layout := layout) s (off - one) (size + int 1)
    (by rw [hf, hv]; omega)
  have hd := ms_divide_run (layout := layout) s (size + int 1) (JInt.wrap .i64 4) (by decide)
  have hdiv : (JInt.wrap .i64 ((size + int 1).val.tdiv (JInt.wrap .i64 4).val)).val =
      (size.val + 1) / 4 := by
    rw [wval4, tdiv_nonneg_val _ 4 (by omega) (by decide) (by decide), hv]
  have hdiff : (off - one - (size + int 1)).val = off.val - 1 - (size.val + 1) := by
    rw [ival_sub _ _ (by rw [hf, hv]; omega), hf, hv]
  have hc1 : size + int 1 < off - one := by rw [jlt_iff, hv, hf]; exact hleft
  have hc2 : JInt.wrap .i64 ((size + int 1).val.tdiv (JInt.wrap .i64 4).val) <
      off - one - (size + int 1) := by rw [jlt_iff, hdiv, hdiff]; exact hshift
  obtain ⟨hc3, hc4, hc5⟩ := growendInternal_checks h
  have href := mutableRef_run s a _ h.1
  have hmem := mutableMemLength_run (layout := layout) s mem slots h.2.1
  have hd8 := ms_divide_run (layout := layout) s (size + int 1) (JInt.wrap .i64 8) (by decide)
  dsimp only [layout] at hmem ha1 ha2 hd hd8
  change (growendInternal (rawChunkStorage runtime) a (int 1) size).run s =
    (growendInternal (mutableStorage (MemoryLayoutMetadata.ofRuntime uint64Layout))
      a (int 1) size).run s
  simp only [growendInternal, rawChunkStorage, ms_ref, ms_memory, ms_offset,
    ms_memoryref, ms_copyRef, ms_sameMem, ms_sameRef, ms_unsetMemory, stateExcept_bind,
    stateExcept_pure, href, hmem, ha1, ha2, gt_iff_lt, hc1, hc2, hc3, hc4, hc5,
    hd, decide_false, decide_true, Bool.false_or, Bool.or_false, Bool.false_eq_true,
    ite_false, Bool.and_self, ite_true, hd8, beq_self_eq_true]
  rfl

open JuliaLean.Proofs.base.array.opusGrowth in
private theorem sp_push_grow_slide (runtime : AllocationData) (s : MutableMemory U64)
    (a mem : Nat) (off size : I64) (slots : List (Option U64))
    (h : VecAt s a mem off size slots) (hslow : (slots.length : Int) < off.val + size.val)
    (hfit : off.val + size.val ≤ 9223372036854775807)
    (hleft : size.val + 1 < off.val - 1)
    (hshift : (size.val + 1) / 4 < off.val - 1 - (size.val + 1)) :
    let clear : BitMutationM Unit := do
      growRawChunks runtime a (int 1)
      let last ← mutableLength a
      mutableSet a (u64 0) last
    ∃ after, clear.run s = (.ok (), after) ∧
      after.validVector a ∧ after.contents a = s.contents a ++ [some (u64 0)] := by
  dsimp only
  let layout := MemoryLayoutMetadata.ofRuntime uint64Layout
  have hv : (size + int 1).val = size.val + 1 := ival_add_one _ (by omega)
  obtain ⟨offset, words, hrun, hoff, hwords, hpre⟩ :=
    growendInternal_slide (layout := layout) h (int 1) (by decide)
      (by change off.val - 1 + size.val + 1 ≤ _; omega) hleft hshift
  let backing := s.memories.set mem words
  let mid : MutableMemory U64 := ⟨backing, s.arrays.set a ⟨(mem, offset), size + int 1⟩⟩
  have ha := (List.getElem?_eq_some_iff.mp h.1).choose
  have hm := (List.getElem?_eq_some_iff.mp h.2.1).choose
  have hwindow := h.2.2.2.2.1
  have hcap := h.2.2.2.2.2
  have hn := h.2.2.2.1
  change offset.val = (size.val + 1) / 8 + 1 at hoff
  have hmid : VecAt mid a mem offset (size + int 1) words :=
    ⟨List.getElem?_set_self ha, List.getElem?_set_self hm,
      by omega, by omega, by rw [hwords, hv]; omega, by rw [hwords]; exact hcap⟩
  have hlen : (s.contents a).length = size.val.toNat := by
    rw [h.contents, vwWindow_length h]
  have hprefix : (mid.contents a).take (s.contents a).length = s.contents a := by
    rw [hlen, hmid.contents, h.contents]
    simpa only [vwWindow, List.take_take, Nat.min_eq_left
      (show size.val.toNat ≤ (size + int 1).val.toNat by omega)] using hpre
  obtain ⟨out, hclear, hok, hc⟩ := sp_push_clearLast mid a mem offset (size + int 1)
    words (s.contents a) hmid (by omega) hprefix
  have hbranch := sp_push_grow_dispatch runtime s a mem off size slots h
  rw [if_pos (show (slots.length : Int) - (off.val - 1) - size.val < 1 by omega),
    sp_push_slide runtime s a mem off size slots h hfit hleft hshift, hrun] at hbranch
  have hg : (growRawChunks runtime a (int 1)).run s = (.ok (), mid) := by
    rw [hbranch]
    exact setSize_after (layout := layout) s backing a ⟨(mem, offset), size⟩ ha (size + int 1)
  exact ⟨out, by rw [stateExcept_bind, hg]; exact hclear, hok, hc⟩

private theorem sp_push_raw_alloc (runtime : AllocationData) (s : MutableMemory U64)
    (mem : Nat) (n : I64) (hn : 0 < n.val) :
    ((rawChunkStorage runtime).allocate mem n).run s =
      if 8 * n.val.toNat < 2 ^ 63 - 2 then
        (.ok s.memories.length, {s with memories := s.memories ++
          [(List.range n.val.toNat).map (fun j => some (runtime.rawWord s.memories.length j))]})
      else (.error (.argument genericMemorySizeMessage), s) := by
  let k := n.val.toNat
  have hv : n.val = (k : Int) := by omega
  have hb := ival_bounds n
  have hmod : n.val % (2 : Int)^64 = n.val := Int.emod_eq_of_lt (by omega) (by omega)
  have hk : k ≠ 0 := by omega
  change (memoryUndef (some ⟨8, false, false⟩) (pure runtime.emptyMemory)
    (allocateRawWords runtime) n).run s = _
  simp only [memoryUndef, memorynew, hmod, allocGenericMemory, show n.val.toNat = k from rfl,
    hk, ite_false, newGenericMemory, Bool.false_eq_true]
  by_cases h : 8 * k < 2 ^ 63 - 2
  · have h1 : ¬ k ≥ maxIntVal - 1 := by unfold maxIntVal; omega
    have h2 : ¬ k * 8 ≥ maxIntVal - 1 := by unfold maxIntVal; omega
    have hm : k * 8 < 2 ^ 64 := by omega
    simp only [h, ite_true, sizeMulOverflow, Nat.mod_eq_of_lt hm, Nat.not_le_of_gt hm,
      h1, h2, decide_false, Bool.false_or, Bool.false_eq_true, ite_false,
      allocateRawWords, stateExcept_bind, rc_run_get, rc_run_set, stateExcept_pure]
  · have hfail : maxIntVal - 1 ≤ k * 8 % 2 ^ 64 ∨ 2 ^ 64 ≤ k * 8 := by
      by_cases hm : k * 8 < 2 ^ 64
      · left
        rw [Nat.mod_eq_of_lt hm]
        unfold maxIntVal
        omega
      · exact Or.inr (Nat.le_of_not_gt hm)
    rcases hfail with hm | hm
    · simp only [h, ite_false, sizeMulOverflow, hm, decide_true, Bool.or_true, ite_true,
        Bool.true_or, stateExcept_bind, stateExcept_throw]
    · simp only [h, ite_false, sizeMulOverflow, hm, decide_true, Bool.or_true, ite_true,
        stateExcept_bind, stateExcept_throw]

open JuliaLean.Proofs.base.array.opusGrowth in
private theorem sp_push_fresh_dispatch (runtime : AllocationData) (s : MutableMemory U64)
    (a mem : Nat) (off size : I64) (slots : List (Option U64))
    (h : VecAt s a mem off size slots) (hfit : off.val + size.val ≤ 9223372036854775807)
    (hslide : ¬ (size.val + 1 < off.val - 1 ∧ (size.val + 1) / 4 < off.val - 1 - (size.val + 1))) :
    ∃ requested : I64,
      requested.val.toNat = max (overallocationNat slots.length) (off.val + size.val).toNat ∧
      0 < requested.val ∧
      (growendInternal (rawChunkStorage runtime) a (int 1) size).run s =
        ((do
          let dest ← (rawChunkStorage runtime).allocate mem requested
          memoryMove dest off mem off size
          let ref ← mutableRef a
          if !((mem, off) == ref) then
            throw (.concurrency "Vector can not be resized concurrently")
          else (rawChunkStorage runtime).setRef a (dest, off) : BitMutationM Unit)).run s := by
  let layout := MemoryLayoutMetadata.ofRuntime uint64Layout
  have hn := h.2.2.2.1
  have ho := h.2.2.1
  have hcapacity := h.2.2.2.2.2
  have hv : (size + int 1).val = size.val + 1 := ival_add_one _ (by omega)
  have hf : (off - one).val = off.val - 1 := ival_sub_one _ (by omega)
  have htarget : (off - one + (size + int 1)).val = off.val + size.val := by
    rw [ival_add _ _ (by rw [hf, hv]; omega), hf, hv]
    omega
  have ha1 := ms_checkedAdd_run (layout := layout) s size (int 1) (by
    change -9223372036854775808 ≤ size.val + 1 ∧ size.val + 1 ≤ 9223372036854775807
    omega)
  have ha2 := ms_checkedAdd_run (layout := layout) s (off - one) (size + int 1)
    (by rw [hf, hv]; omega)
  have hd := ms_divide_run (layout := layout) s (size + int 1) (JInt.wrap .i64 4) (by decide)
  have hdiv : (JInt.wrap .i64 ((size + int 1).val.tdiv (JInt.wrap .i64 4).val)).val =
      (size.val + 1) / 4 := by
    rw [wval4, tdiv_nonneg_val _ 4 (by omega) (by decide) (by decide), hv]
  have hdiff : (off - one - (size + int 1)).val = off.val - 1 - (size.val + 1) := by
    rw [ival_sub _ _ (by rw [hf, hv]; omega), hf, hv]
  have hcond : (decide (size + int 1 < off - one) &&
      decide (JInt.wrap .i64 ((size + int 1).val.tdiv (JInt.wrap .i64 4).val) <
        off - one - (size + int 1))) = false := by
    rw [Bool.and_eq_false_iff]
    by_cases hleft : size.val + 1 < off.val - 1
    · right
      rw [decide_eq_false_iff_not, jlt_iff, hdiv, hdiff]
      exact fun hright => hslide ⟨hleft, hright⟩
    · left
      rw [decide_eq_false_iff_not, jlt_iff, hv, hf]
      exact hleft
  have hc : (JInt.wrap .i64 (slots.length : Int)).val = slots.length := ival_wrap _ (by omega)
  have hnonneg : 0 ≤ (JInt.wrap .i64 (slots.length : Int)).val := by
    rw [hc]
    exact Int.natCast_nonneg _
  obtain ⟨cap, hrun, hcap⟩ := ms_overallocation_val (layout := layout) s
    (JInt.wrap .i64 (slots.length : Int)) hnonneg
  rw [hc, Int.toNat_natCast] at hcap
  let requested := max cap (off - one + (size + int 1))
  have hreq : requested.val = max (overallocationNat slots.length : Int) (off.val + size.val) := by
    change (max cap (off - one + (size + int 1))).val = _
    rw [imax_val, htarget, hcap]
  have hpos : 0 < requested.val := by
    rw [hreq]
    have hle := Int.le_max_right (↑(overallocationNat slots.length)) (off.val + size.val)
    omega
  refine ⟨requested, ?_, hpos, ?_⟩
  · rw [hreq]
    rcases Int.le_total (overallocationNat slots.length : Int) (off.val + size.val) with hh | hh
    · rw [Int.max_eq_right hh, Nat.max_eq_right (by omega)]
    · rw [Int.max_eq_left hh, Int.toNat_natCast, Nat.max_eq_left (by omega)]
  · obtain ⟨hv1, hv2, hv3⟩ := growendInternal_checks h
    have hlen := mutableMemLength_run (layout := layout) s mem slots h.2.1
    dsimp only [layout] at hlen ha1 ha2 hd hrun
    unfold growendInternal
    simp only [rawChunkStorage, stateExcept_bind, stateExcept_pure, ms_ref, ms_memory,
      ms_offset, mutableRef_run s a _ h.1, hlen, ha1, ha2, gt_iff_lt, hv1, hv2, hv3,
      decide_false, Bool.false_or, Bool.or_false, Bool.false_eq_true, ite_false, hd, hcond, hrun]
    have halloc := sp_push_raw_alloc runtime s mem requested hpos
    change (memoryUndef (MemoryLayoutMetadata.ofRuntime uint64Layout).allocation
      (pure runtime.emptyMemory) (allocateRawWords runtime) requested).run s = _ at halloc
    rw [halloc]
    by_cases hfit : 8 * requested.val.toNat < 2 ^ 63 - 2
    · have hdifferent : (s.memories.length == mem) = false := by
        apply beq_eq_false_iff_ne.mpr
        have hm := (List.getElem?_eq_some_iff.mp h.2.1).choose
        omega
      simp only [hfit, ite_true, ms_memoryref, ms_copyRef, ms_sameMem, ms_sameRef,
        hdifferent, Bool.false_eq_true, ite_false, stateExcept_bind, stateExcept_pure]
      rfl
    · simp only [hfit, ite_false]

open JuliaLean.Proofs.base.array.opusGrowth in
private theorem sp_push_grow_fresh (runtime : AllocationData) (s : MutableMemory U64)
    (a mem : Nat) (off size : I64) (slots : List (Option U64))
    (h : VecAt s a mem off size slots) (hslow : (slots.length : Int) < off.val + size.val)
    (hfit : off.val + size.val ≤ 9223372036854775807)
    (hslide : ¬ (size.val + 1 < off.val - 1 ∧ (size.val + 1) / 4 < off.val - 1 - (size.val + 1))) :
    let k := max (overallocationNat slots.length) (off.val + size.val).toNat
    let clear : BitMutationM Unit := do
      growRawChunks runtime a (int 1)
      let last ← mutableLength a
      mutableSet a (u64 0) last
    if 8 * k < 2 ^ 63 - 2 then
      ∃ after, clear.run s = (.ok (), after) ∧
        after.validVector a ∧ after.contents a = s.contents a ++ [some (u64 0)]
    else clear.run s = (.error (.argument genericMemorySizeMessage), s) := by
  dsimp only
  let k := max (overallocationNat slots.length) (off.val + size.val).toNat
  let layout := MemoryLayoutMetadata.ofRuntime uint64Layout
  have hn := h.2.2.2.1
  have ho := h.2.2.1
  have hwindow := h.2.2.2.2.1
  have hnext : (size + int 1).val = size.val + 1 := ival_add_one _ (by omega)
  have hkle : (off.val + size.val).toNat ≤ k := Nat.le_max_right _ _
  obtain ⟨requested, hr, hrpos, hdispatch⟩ :=
    sp_push_fresh_dispatch runtime s a mem off size slots h hfit hslide
  change requested.val.toNat = k at hr
  have halloc := sp_push_raw_alloc runtime s mem requested hrpos
  rw [hr] at halloc
  have hg := sp_push_grow_dispatch runtime s a mem off size slots h
  rw [if_pos (show (slots.length : Int) - (off.val - 1) - size.val < 1 by omega)] at hg
  by_cases hbytes : 8 * k < 2 ^ 63 - 2
  · rw [if_pos hbytes] at halloc ⊢
    let fresh := s.memories.length
    let raw := (List.range k).map (fun j => some (runtime.rawWord fresh j))
    let allocated : MutableMemory U64 := { s with memories := s.memories ++ [raw] }
    have hnraw : raw.length = k := by simp only [raw, List.length_map, List.length_range]
    have haf : allocated.memories[fresh]? = some raw := by
      simp only [allocated, fresh, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]
    have hm := (List.getElem?_eq_some_iff.mp h.2.1).choose
    have ham : allocated.memories[mem]? = some slots := by
      rw [show allocated.memories = s.memories ++ [raw] from rfl, List.getElem?_append_left hm]
      exact h.2.1
    have hncap : raw.length < 2 ^ 63 := by rw [hnraw]; omega
    let copied := raw.take (off.val - 1).toNat ++ vwWindow slots off size ++
      raw.drop (off.val - 1 + size.val).toNat
    let backing := allocated.memories.set fresh copied
    let moved : MutableMemory U64 := ⟨backing, s.arrays⟩
    have hmove : (memoryMove fresh off mem off size).run allocated = (.ok (), moved) :=
      vwMemoryMove_run allocated fresh mem off off size raw slots haf ham hn ho
        (by rw [hnraw]; omega) ho hwindow hncap
    have href := mutableRef_run moved a _ h.1
    have hset := ms_setRef_run (layout := layout) moved a _ h.1 (fresh, off)
    have hsize := setSize_after (layout := layout) s backing a ⟨(fresh, off), size⟩
      (List.getElem?_eq_some_iff.mp h.1).choose (size + int 1)
    let mid : MutableMemory U64 := ⟨backing, s.arrays.set a ⟨(fresh, off), size + int 1⟩⟩
    have hinternal : (growendInternal (rawChunkStorage runtime) a (int 1) size).run s =
        (.ok (), ⟨backing, s.arrays.set a ⟨(fresh, off), size⟩⟩) := by
      rw [hdispatch]
      change ((rawChunkStorage runtime).allocate mem requested).run s = (.ok fresh, allocated) at halloc
      change ((rawChunkStorage runtime).setRef a (fresh, off)).run moved = _ at hset
      simp only [stateExcept_bind, halloc, hmove, href, beq_self_eq_true,
        Bool.not_true, Bool.false_eq_true, ite_false, hset]
      rfl
    have hgrown : (growRawChunks runtime a (int 1)).run s = (.ok (), mid) := by
      rw [hg, hinternal]
      exact hsize
    have hcopylen : copied.length = k := by
      simp only [copied, List.length_append, List.length_take, List.length_drop,
        vwWindow_length h, hnraw]
      omega
    have hmid : VecAt mid a fresh off (size + int 1) copied := by
      refine ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.mp h.1).choose,
        List.getElem?_set_self (List.getElem?_eq_some_iff.mp haf).choose,
        ho, by omega, ?_, ?_⟩
      · rw [hcopylen, hnext]; omega
      · rw [hcopylen]; omega
    have hlen : (s.contents a).length = size.val.toNat := by
      rw [h.contents, vwWindow_length h]
    have hprefix : (mid.contents a).take (s.contents a).length = s.contents a := by
      rw [hlen, hmid.contents, h.contents]
      simp only [vwWindow, List.take_take, Nat.min_eq_left (show
        size.val.toNat ≤ (size + int 1).val.toNat by omega)]
      change (copied.drop (off.val - 1).toNat).take size.val.toNat = vwWindow slots off size
      exact take_three (by rw [List.length_take, hnraw]; omega) (vwWindow_length h)
    obtain ⟨out, hclear, hok, hc⟩ := sp_push_clearLast mid a fresh off (size + int 1)
      copied (s.contents a) hmid (by omega) hprefix
    exact ⟨out, by rw [stateExcept_bind, hgrown]; exact hclear, hok, hc⟩
  · rw [if_neg hbytes] at halloc ⊢
    have hinternal : (growendInternal (rawChunkStorage runtime) a (int 1) size).run s =
        (.error (.argument genericMemorySizeMessage), s) := by
      rw [hdispatch, stateExcept_bind, halloc]
    rw [stateExcept_bind, hg, hinternal]

open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic2.Group4 (packedBit_zero) in
private theorem sp_push_cleared_bits (s after : MutableMemory U64) (B : BitArray 1)
    (hmod : B.len.val % 64 = 0) (hpacked : ConsistentPackedArray s B)
    (hcontents : after.contents B.chunks = s.contents B.chunks ++ [some (u64 0)]) :
    ∀ j, PackedBitValue after B j =
      if j < B.len.val.toNat then PackedBitValue s B j
      else if j < B.len.val.toNat + 64 then some 0 else none := by
  have hn := hpacked.1
  have hcount := hpacked.2.2.1
  have hrem : B.len.val.toNat % 64 = 0 := by omega
  have hsize : B.len.val.toNat = 64 * (s.contents B.chunks).length := by omega
  intro j
  unfold PackedBitValue
  rw [hcontents]
  by_cases hj : j < B.len.val.toNat
  · rw [if_pos hj, List.getElem?_append_left (by omega)]
  · rw [if_neg hj, List.getElem?_append_right (by omega)]
    by_cases hj' : j < B.len.val.toNat + 64
    · rw [if_pos hj', show j / 64 - (s.contents B.chunks).length = 0 by omega]
      simp only [List.getElem?_cons_zero, sp_bit_value, packedBit_zero,
        Bool.false_eq_true, ite_false]
    · rw [if_neg hj']
      have hh : 1 ≤ j / 64 - (s.contents B.chunks).length := by omega
      rw [List.getElem?_eq_none (by simpa only [List.length_cons, List.length_nil, Nat.zero_add] using hh)]

private theorem sp_push_growthValuesOfClear (runtime : AllocationData) (target : Ref 1)
    (state : ObjectState) (B : BitVector) (item : Bool) (s : MutableMemory U64)
    (hobj : ObjectContains state target B) (hmod : B.len.val % 64 = 0)
    (hmax : B.len.val < IntTy.max .i64) (hp : ConsistentPackedArray state.memory B)
    (hv : s.validVector B.chunks)
    (hslots : s.contents B.chunks = state.memory.contents B.chunks ++ [some (u64 0)])
    (hclear : ((do
      growRawChunks runtime B.chunks (int 1)
      let last ← mutableLength B.chunks
      mutableSet B.chunks (u64 0) last : BitMutationM Unit)).run state.memory = (.ok (), s)) :
    let result := (pushBool runtime target item).run state
    result.1 = .ok target ∧
      ∃ updated : BitVector, ObjectContains result.2 target updated ∧
        updated.len.val = B.len.val + 1 ∧ updated.chunks = B.chunks ∧ updated.dims = B.dims ∧
        ConsistentPackedArray result.2.memory updated ∧
        PackedBitValue result.2.memory updated B.len.val.toNat = some (if item then 1 else 0) ∧
        ∀ j, j < B.len.val.toNat →
          PackedBitValue result.2.memory updated j = PackedBitValue state.memory B j := by
  let updated : BitVector := {B with len := B.len + int 1}
  let committed := state.objects.set target.identity ⟨1, updated⟩
  let p := B.len.val.toNat
  have hn := hp.1
  have hcount := hp.2.2.1
  have hrem : p % 64 = 0 := by dsimp only [p]; omega
  have hlen : updated.len.val = B.len.val + 1 :=
    ival_add_one _ (by change B.len.val < 9223372036854775807 at hmax; omega)
  have hnew : updated.len.val.toNat = p + 1 := by dsimp only [p]; omega
  have hcast : updated.len.val = (p : Int) + 1 := by dsimp only [p]; omega
  have hslen : (s.contents B.chunks).length = p / 64 + 1 := by
    rw [hslots, List.length_append, hcount]
    change (p + 63) / 64 + 1 = p / 64 + 1
    omega
  have hread : ReadableChunks s B.chunks := by
    intro cell hc
    rw [hslots, List.mem_append, List.mem_singleton] at hc
    exact hc.elim (hp.2.2.2.1 cell) (fun h => ⟨u64 0, h⟩)
  have hobs := sp_push_cleared_bits state.memory s B hmod hp hslots
  have hbit (j : Nat) : PackedBitValue s updated j =
      if j < p then PackedBitValue state.memory B j
      else if j < p + 64 then some 0 else none := hobs j
  have assemble (out : MutableMemory U64) (hvalid : out.validVector B.chunks)
      (hword : (out.contents B.chunks).length = p / 64 + 1)
      (hread' : ReadableChunks out B.chunks)
      (hbits : ∀ j, PackedBitValue out updated j =
        if j = p then some (if item then 1 else 0) else PackedBitValue s updated j) :
      ObjectContains ⟨out, committed⟩ target updated ∧ updated.len.val = B.len.val + 1 ∧
      updated.chunks = B.chunks ∧ updated.dims = B.dims ∧
      ConsistentPackedArray out updated ∧
      PackedBitValue out updated p = some (if item then 1 else 0) ∧
      ∀ j, j < p → PackedBitValue out updated j = PackedBitValue state.memory B j := by
    refine ⟨sp_object_set_contains state target B updated hobj, hlen, rfl, rfl,
      ⟨by omega, hvalid, ?_, hread', ?_⟩, ?_, ?_⟩
    · change (out.contents B.chunks).length = (updated.len.val.toNat + 63) / 64
      rw [hword, hnew]
      omega
    · intro j hj hk
      change j < 64 * (out.contents B.chunks).length at hk
      rw [hword] at hk
      rw [hbits, if_neg (by omega), hbit, if_neg (by omega), if_pos (by omega)]
    · exact (hbits p).trans (if_pos rfl)
    · intro j hj
      rw [hbits, if_neg (by omega), hbit, if_pos hj]
  dsimp only
  rw [sp_push_growth_run runtime target B item state hobj hmod, hclear]
  cases item with
  | false =>
    refine ⟨rfl, updated, assemble s hv hslen hread ?_⟩
    intro j
    by_cases h : j = p
    · subst j
      rw [if_pos rfl, hbit, if_neg (Nat.lt_irrefl p), if_pos (by omega)]
      rfl
    · exact (if_neg h).symm
  | true =>
    obtain ⟨out, hrun, hvalid, hword, hread', hbits⟩ :=
      sp_push_writeLast s updated p hcast hv (by rw [hslen]; omega) hread
    have hw : (setIndexBool {B with len := B.len + int 1} true (B.len + int 1)).run s =
        (.ok updated, out) := hrun
    simp only [ite_true, hw, Except.map]
    exact ⟨True.intro, updated, assemble out hvalid (hword.trans hslen) hread' hbits⟩

private theorem sp_push_allocation_capacity (n : Nat) :
    NativeGrowthCapacity n = overallocationNat n := by
  by_cases hz : n = 0
  · subst n
    decide
  · let width := if n = 0 then 0 else n.log2 + 1
    let extra := (2 : Nat) ^ (width * 7 / 8) * 3 + n / 8
    change min 9223372036854775807 (n + 3 * 2 ^ (width * 7 / 8) + n / 8) =
      if 9223372036854775807 - extra < n then 9223372036854775807 else n + extra
    rw [show n + 3 * 2 ^ (width * 7 / 8) + n / 8 = n + extra by
      dsimp only [extra]
      omega]
    by_cases h : 9223372036854775807 - extra < n
    · rw [if_pos h, Nat.min_eq_left (by omega)]
    · rw [if_neg h, Nat.min_eq_right (by omega)]

theorem PushBoolAppendOneAndNativeLimits_proven : PushBoolAppendOneAndNativeLimits := by
  intro runtime target B item state hobj _ hraw hp hmax
  dsimp only
  by_cases hmod : B.len.val % 64 = 0
  · obtain ⟨mem, off, size, slots, h⟩ := validVector_vecAt hp.2.1
    let s := state.memory
    let p := B.len.val.toNat
    have hn := hp.1
    have hcount := hp.2.2.1
    have hrem : p % 64 = 0 := by dsimp only [p]; omega
    have hlen : (s.contents B.chunks).length = size.val.toNat := by
      rw [h.contents, vwWindow_length h]
    have hm : (p + 1 + 63) / 64 = size.val.toNat + 1 := by
      change (s.contents B.chunks).length = (p + 63) / 64 at hcount
      omega
    have hcap : 8 * slots.length < 2 ^ 63 - 2 := (hraw mem slots h.2.1).1
    have ho := h.2.2.1
    have hs := h.2.2.2.1
    have hw := h.2.2.2.2.1
    have hnfit : off.val + size.val ≤ 9223372036854775807 := by omega
    have hg :
        GrowthExceedsNativeByteLimit s B.chunks ((p + 1 + 63) / 64) =
          if off.val + size.val ≤ (slots.length : Int) then false
          else if size.val + 1 < off.val - 1 ∧
              (size.val + 1) / 4 < off.val - 1 - (size.val + 1) then false
          else decide (2 ^ 63 - 2 ≤
            8 * max (overallocationNat slots.length) (off.val + size.val).toNat) := by
      have hoff : (off.val - 1).toNat + (size.val.toNat + 1) =
          (off.val + size.val).toNat := by omega
      have hr : (size.val.toNat + 1 ≤ slots.length - (off.val - 1).toNat) ↔
          off.val + size.val ≤ (slots.length : Int) := by omega
      have hl : ((off.val - 1).toNat > size.val.toNat + 1 ∧
            (off.val - 1).toNat - (size.val.toNat + 1) > (size.val.toNat + 1) / 4) ↔
          (size.val + 1 < off.val - 1 ∧
            (size.val + 1) / 4 < off.val - 1 - (size.val + 1)) := by omega
      have ha : s.arrays[B.chunks]? = some ⟨(mem, off), size⟩ := h.1
      have hs : s.memories[mem]? = some slots := h.2.1
      simp only [GrowthExceedsNativeByteLimit, ha, hs, hm, Nat.not_succ_le_self,
        ite_false, hr, hl, hoff, sp_push_allocation_capacity]
    change (if GrowthExceedsNativeByteLimit s B.chunks ((p + 1 + 63) / 64) then _ else _)
    rw [hg]
    by_cases hroom : off.val + size.val ≤ (slots.length : Int)
    · rw [if_pos hroom]
      obtain ⟨after, hrun, ha, hc⟩ := sp_push_grow_inPlace runtime s B.chunks mem off size slots h hroom
      exact sp_push_growthValuesOfClear runtime target state B item after hobj hmod hmax hp ha hc hrun
    · rw [if_neg hroom]
      by_cases hslide : size.val + 1 < off.val - 1 ∧
          (size.val + 1) / 4 < off.val - 1 - (size.val + 1)
      · rw [if_pos hslide]
        obtain ⟨after, hrun, ha, hc⟩ := sp_push_grow_slide runtime s B.chunks mem off size slots h
          (Int.lt_of_not_ge hroom) hnfit hslide.1 hslide.2
        exact sp_push_growthValuesOfClear runtime target state B item after hobj hmod hmax hp ha hc hrun
      · rw [if_neg hslide]
        have hfinal := sp_push_grow_fresh runtime s B.chunks mem off size slots h
          (Int.lt_of_not_ge hroom) hnfit hslide
        dsimp only at hfinal
        by_cases hfit : 8 * max (overallocationNat slots.length) (off.val + size.val).toNat < 2 ^ 63 - 2
        · rw [if_pos hfit] at hfinal
          simp only [Nat.not_le_of_gt hfit, decide_false, Bool.false_eq_true, ite_false]
          obtain ⟨after, hrun, ha, hc⟩ := hfinal
          exact sp_push_growthValuesOfClear runtime target state B item after hobj hmod hmax hp ha hc hrun
        · rw [if_neg hfit] at hfinal
          simp only [Nat.le_of_not_gt hfit, decide_true, ite_true]
          rw [sp_push_growth_run runtime target B item state hobj hmod, hfinal]
          exact ⟨rfl, by cases state; rfl⟩
  · cases item with
    | false =>
      obtain ⟨hg, h⟩ := sp_push_false_noGrowth_values runtime target B state hobj hp hmax hmod
      rw [hg]
      exact h
    | true =>
      obtain ⟨hg, h⟩ := sp_push_true_noGrowth_values runtime target B state hobj hp hmax hmod
      rw [hg]
      exact h

private structure PushGrowthFrame (before after : MutableMemory U64) (a : Nat) : Prop where
  arrayCount : after.arrays.length = before.arrays.length
  otherArrays : ∀ j, j ≠ a → after.arrays[j]? = before.arrays[j]?
  memoryMin : before.memories.length ≤ after.memories.length
  memoryMax : after.memories.length ≤ before.memories.length + 1
  oldMemorySizes : ∀ j, j < before.memories.length →
    (after.memories[j]?).map List.length = (before.memories[j]?).map List.length
  otherMemories : ∀ header, before.arrays[a]? = some header →
    ∀ j, j < before.memories.length → j ≠ header.reference.1 →
      after.memories[j]? = before.memories[j]?
  backing : ∀ old current, before.arrays[a]? = some old → after.arrays[a]? = some current →
    current.reference.1 = old.reference.1 ∨ before.memories.length ≤ current.reference.1

private theorem PushGrowthFrame.refl (s : MutableMemory U64) (a : Nat) :
    PushGrowthFrame s s a := by
  refine ⟨rfl, fun _ _ => rfl, Nat.le_refl _, Nat.le_succ _,
    fun _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro old current ho hc
  exact Or.inl (congrArg (fun h : MutableVector => h.reference.1)
    (Option.some.inj (hc.symm.trans ho)))

private def PushWritesOnly (m : Nat) (before after : MutableMemory U64) : Prop :=
  FixedHeapShape before after ∧
  ∀ j, j ≠ m → after.memories[j]? = before.memories[j]?

private theorem PushWritesOnly.refl (m : Nat) (s : MutableMemory U64) :
    PushWritesOnly m s s :=
  ⟨⟨rfl, rfl, fun _ => rfl⟩, fun _ _ => rfl⟩

private theorem PushWritesOnly.trans {m : Nat} {s t u : MutableMemory U64}
    (hst : PushWritesOnly m s t) (htu : PushWritesOnly m t u) :
    PushWritesOnly m s u :=
  ⟨⟨htu.1.1.trans hst.1.1, htu.1.2.1.trans hst.1.2.1,
      fun j => (htu.1.2.2 j).trans (hst.1.2.2 j)⟩,
    fun j hj => (htu.2 j hj).trans (hst.2 j hj)⟩

private def PushWritesOnlyAction {α : Type} (m : Nat) (act : BitMutationM α) : Prop :=
  ∀ s, PushWritesOnly m s (act.run s).2

private theorem pushWritesOnly_bind {α β : Type} (m : Nat) (act : BitMutationM α)
    (next : α → BitMutationM β) (ha : PushWritesOnlyAction m act)
    (hn : ∀ x, PushWritesOnlyAction m (next x)) :
    PushWritesOnlyAction m (act >>= next) := by
  intro s
  have h := ha s
  rw [stateExcept_bind]
  rcases hr : act.run s with ⟨r, t⟩
  rw [hr] at h
  cases r with
  | error e => exact h
  | ok v => exact h.trans (hn v t)

private theorem pushWritesOnly_forIn {α β : Type} (m : Nat) (xs : List α) (initial : β)
    (step : α → β → BitMutationM (ForInStep β))
    (hstep : ∀ i v, PushWritesOnlyAction m (step i v)) :
    PushWritesOnlyAction m (forIn xs initial step) := by
  induction xs generalizing initial with
  | nil => exact fun s => PushWritesOnly.refl m s
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply pushWritesOnly_bind _ _ _ (hstep x initial)
    intro r
    cases r with
    | done v => exact fun s => PushWritesOnly.refl m s
    | yield v => exact ih v

private theorem pushWritesOnly_read (m n : Nat) : PushWritesOnlyAction m (memoryRead n) := by
  intro s
  unfold memoryRead
  simp only [stateExcept_bind, mutation_get_run]
  split <;> exact PushWritesOnly.refl m s

private theorem pushWritesOnly_write (m : Nat) (i : I64) (x : Option U64) :
    PushWritesOnlyAction m (memoryWrite m i x) := by
  intro s
  cases hm : s.memories[m]? with
  | none =>
    simp only [memoryWrite, memoryRead, stateExcept_bind, mutation_get_run, hm, stateExcept_throw]
    exact PushWritesOnly.refl m s
  | some slots =>
    by_cases hi : 1 ≤ i.val ∧ i.val ≤ (slots.length : Int)
    · rw [memoryWrite_run s m slots hm i hi x]
      exact ⟨sp_memory_update_shape s m _ _ x hm, fun _ hj => List.getElem?_set_ne (Ne.symm hj)⟩
    · simp only [memoryWrite, stateExcept_bind, memoryRead_run s m slots hm, hi,
        decide_false, Bool.not_false, ite_true, stateExcept_throw]
      exact PushWritesOnly.refl m s

private theorem pushWritesOnly_move (m source : Nat) (d p n : I64) :
    PushWritesOnlyAction m (memoryMove m d source p n) := by
  unfold memoryMove
  apply pushWritesOnly_bind _ _ _ (pushWritesOnly_read m source)
  intro src
  apply pushWritesOnly_bind _ _ _ (pushWritesOnly_read m m)
  intro dst
  split
  · exact fun s => PushWritesOnly.refl m s
  · apply pushWritesOnly_bind
    · apply pushWritesOnly_forIn
      rintro ⟨x, k⟩ unit
      exact pushWritesOnly_bind _ _ _ (pushWritesOnly_write m _ _) (fun _ s => PushWritesOnly.refl m s)
    · exact fun _ s => PushWritesOnly.refl m s

private theorem pushWritesOnly_unset (m : Nat) (i : I64) :
    PushWritesOnlyAction m (mutableMemoryUnset uint64Layout m i) := by
  unfold mutableMemoryUnset
  apply pushWritesOnly_bind _ _ _ (pushWritesOnly_read m m)
  intro slots
  split
  · exact pushWritesOnly_bind _ _ _ (fun s => PushWritesOnly.refl m s)
      (fun _ => pushWritesOnly_write m _ _)
  · exact pushWritesOnly_bind _ _ _ (fun s => PushWritesOnly.refl m s)
      (fun _ => pushWritesOnly_write m _ _)

private theorem PushGrowthFrame.writeAt {before middle after : MutableMemory U64} {a m : Nat}
    (h : PushGrowthFrame before middle a) (hw : PushWritesOnly m middle after)
    (hm : ∀ old, before.arrays[a]? = some old →
      m = old.reference.1 ∨ before.memories.length ≤ m) :
    PushGrowthFrame before after a := by
  have hs := hw.1
  refine ⟨(congrArg List.length hs.1).trans h.arrayCount, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hs.1]
    exact h.otherArrays j hj
  · rw [hs.2.1]; exact h.memoryMin
  · rw [hs.2.1]; exact h.memoryMax
  · intro j hj
    exact (hs.2.2 j).trans (h.oldMemorySizes j hj)
  · intro old hold j hj hne
    have hrem : j ≠ m := by
      rcases hm old hold with he | hf
      · simpa only [he] using hne
      · omega
    exact (hw.2 j hrem).trans (h.otherMemories old hold j hj hne)
  · intro old current ho hc
    rw [hs.1] at hc
    exact h.backing old current ho hc

private theorem PushGrowthFrame.header {s t : MutableMemory U64} {a : Nat}
    (h : PushGrowthFrame s t a) (v : MutableVector)
    (hv : ∀ old, s.arrays[a]? = some old →
      v.reference.1 = old.reference.1 ∨ s.memories.length ≤ v.reference.1) :
    PushGrowthFrame s {t with arrays := t.arrays.set a v} a := by
  refine ⟨List.length_set.trans h.arrayCount, ?_, h.memoryMin, h.memoryMax,
    h.oldMemorySizes, h.otherMemories, ?_⟩
  · intro j hj
    change (t.arrays.set a v)[j]? = _
    rw [List.getElem?_set_ne (Ne.symm hj)]
    exact h.otherArrays j hj
  · intro old current ho hc
    have ha : a < t.arrays.length := by
      rw [h.arrayCount]
      exact (List.getElem?_eq_some_iff.mp ho).choose
    change (t.arrays.set a v)[a]? = some current at hc
    rw [List.getElem?_set_self ha] at hc
    cases hc
    exact hv old ho

private theorem pushGrowthFrame_append (s : MutableMemory U64) (a : Nat)
    (fresh : List (Option U64)) :
    PushGrowthFrame s {s with memories := s.memories ++ [fresh]} a := by
  have h := PushGrowthFrame.refl s a
  refine ⟨rfl, h.otherArrays, ?_, ?_, ?_, ?_, h.backing⟩
  · simp
  · simp
  · intro j hj
    rw [show ({s with memories := s.memories ++ [fresh]} : MutableMemory U64).memories =
      s.memories ++ [fresh] from rfl, List.getElem?_append_left hj]
  · intro _ _ j hj _
    exact List.getElem?_append_left hj

private theorem pushGrowthFrame_setRef (runtime : AllocationData)
    (s before : MutableMemory U64) (a : Nat) (newRef : Nat × I64)
    (h : PushGrowthFrame s before a)
    (hf : ∀ old, s.arrays[a]? = some old →
      newRef.1 = old.reference.1 ∨ s.memories.length ≤ newRef.1) :
    PushGrowthFrame s (((rawChunkStorage runtime).setRef a newRef).run before).2 a := by
  cases ha : before.arrays[a]? with
  | none =>
    change PushGrowthFrame s (((mutableStorage (MemoryLayoutMetadata.ofRuntime uint64Layout)).setRef
      a newRef).run before).2 a
    simp only [mutableStorage, stateExcept_bind, mutableVector_run, ha]
    exact h
  | some v =>
    have hr := ms_setRef_run (layout := MemoryLayoutMetadata.ofRuntime uint64Layout) before a v ha newRef
    change ((rawChunkStorage runtime).setRef a newRef).run before = _ at hr
    rw [hr]
    exact h.header _ hf

private theorem pushGrowthFrame_setSize (runtime : AllocationData)
    (s before : MutableMemory U64) (a : Nat) (n : I64)
    (h : PushGrowthFrame s before a) :
    PushGrowthFrame s (((rawChunkStorage runtime).setSize a n).run before).2 a := by
  cases ha : before.arrays[a]? with
  | none =>
    change PushGrowthFrame s (((mutableStorage (MemoryLayoutMetadata.ofRuntime uint64Layout)).setSize
      a n).run before).2 a
    simp only [mutableStorage, stateExcept_bind, mutableVector_run, ha]
    exact h
  | some v =>
    have hr := ms_setSize_run (layout := MemoryLayoutMetadata.ofRuntime uint64Layout) before a v ha n
    change ((rawChunkStorage runtime).setSize a n).run before = _ at hr
    rw [hr]
    exact h.header _ (fun old ho => h.backing old v ho ha)

private def pushGrowCopy (old next : Nat × I64) (size : I64) : BitMutationM Unit := do
  memoryMove next.1 next.2 old.1 old.2 size
  if next.1 == old.1 then
    for j in intRange (max old.2 (next.2 + size)) (old.2 + size - one) do
      mutableMemoryUnset uint64Layout old.1 j

private theorem pushWritesOnly_growCopy (old next : Nat × I64) (size : I64) :
    PushWritesOnlyAction next.1 (pushGrowCopy old next size) := by
  unfold pushGrowCopy
  apply pushWritesOnly_bind _ _ _ (pushWritesOnly_move _ _ _ _ _)
  intro _
  by_cases he : next.1 = old.1
  · rw [if_pos (beq_iff_eq.mpr he)]
    apply pushWritesOnly_bind
    · apply pushWritesOnly_forIn
      intro j _
      rw [he]
      exact pushWritesOnly_bind _ _ _ (pushWritesOnly_unset _ _) (fun _ s => PushWritesOnly.refl _ s)
    · exact fun _ s => PushWritesOnly.refl _ s
  · rw [if_neg (fun h => he (beq_iff_eq.mp h))]
    exact fun s => PushWritesOnly.refl _ s

private def pushGrowFinish (runtime : AllocationData) (a : Nat) (old next : Nat × I64)
    (size : I64) : BitMutationM Unit := do
  pushGrowCopy old next size
  if !(old == (← mutableRef a)) then
    throw (.concurrency "Vector can not be resized concurrently")
  else
    (rawChunkStorage runtime).setRef a next

private theorem pushGrowthFrame_finish (runtime : AllocationData)
    (s before : MutableMemory U64) (a : Nat) (old next : Nat × I64) (size : I64)
    (h : PushGrowthFrame s before a)
    (hf : ∀ oldHeader, s.arrays[a]? = some oldHeader →
      next.1 = oldHeader.reference.1 ∨ s.memories.length ≤ next.1) :
    PushGrowthFrame s ((pushGrowFinish runtime a old next size).run before).2 a := by
  have hw := pushWritesOnly_growCopy old next size before
  unfold pushGrowFinish
  simp only [stateExcept_bind]
  rcases hr : (pushGrowCopy old next size).run before with ⟨result, after⟩
  rw [hr] at hw
  have ha := h.writeAt hw hf
  cases result with
  | error e => exact ha
  | ok _ =>
    cases hv : after.arrays[a]? with
    | none =>
      simp only [mutableRef, stateExcept_bind, mutableVector_run, hv]
      exact ha
    | some header =>
      simp only [mutableRef_run after a header hv]
      split
      · exact ha
      · exact pushGrowthFrame_setRef runtime s after a next ha hf

private theorem pushGrowthFrame_finish_alloc (runtime : AllocationData) (s : MutableMemory U64)
    (a : Nat) (old : Nat × I64) (size wanted : I64) (hw : 0 < wanted.val) :
    PushGrowthFrame s (((do
      let fresh ← (rawChunkStorage runtime).allocate old.1 wanted
      pushGrowFinish runtime a old (fresh, old.2) size : BitMutationM Unit)).run s).2 a := by
  rw [stateExcept_bind, sp_push_raw_alloc runtime s old.1 wanted hw]
  by_cases hfit : 8 * wanted.val.toNat < 2 ^ 63 - 2
  · simp only [hfit, ite_true]
    exact pushGrowthFrame_finish runtime s _ a old (s.memories.length, old.2) size
      (pushGrowthFrame_append s a _) (fun _ _ => Or.inr (Nat.le_refl _))
  · simp only [hfit, ite_false]
    exact PushGrowthFrame.refl s a

open JuliaLean.Proofs.base.array.opusGrowth in
set_option backward.isDefEq.respectTransparency false in
private theorem pushGrowthFrame_internal (runtime : AllocationData) (s : MutableMemory U64)
    (a : Nat) (header : MutableVector) (slots : List (Option U64))
    (ha : s.arrays[a]? = some header) (hm : s.memories[header.reference.1]? = some slots) :
    PushGrowthFrame s ((growendInternal (rawChunkStorage runtime) a (int 1) header.size).run s).2 a := by
  let layout := MemoryLayoutMetadata.ofRuntime uint64Layout
  let old := header.reference
  let off := old.2
  let size := header.size
  let cap : I64 := JInt.wrap .i64 slots.length
  let size' := size + int 1
  let used := off - one + size'
  have hread := mutableRef_run s a header ha
  have hcap := mutableMemLength_run (layout := layout) s old.1 slots hm
  change ((mutableStorage layout).memLength old.1).run s = (.ok cap, s) at hcap
  have hr := PushGrowthFrame.refl s a
  unfold growendInternal
  simp only [rawChunkStorage, ms_ref, ms_memory, ms_offset, hread, stateExcept_bind, gt_iff_lt]
  dsimp only [layout] at hcap
  rw [hcap]
  dsimp only
  by_cases h1 : IntTy.min .i64 ≤ size.val + (int 1).val ∧
      size.val + (int 1).val ≤ IntTy.max .i64
  · have hr1 := ms_checkedAdd_run (layout := layout) s size (int 1) h1
    dsimp only [layout, size] at hr1
    rw [hr1]
    dsimp only
    by_cases hd : off < one ∨ cap < off - one ∨ cap - (off - one) < size
    · have hbad : (decide (off < one) || decide (cap < off - one) ||
          decide (cap - (off - one) < size)) = true := by
        simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using hd
      dsimp only [off, old, size] at hbad
      simp only [hbad, ite_true, stateExcept_throw]
      exact hr
    · have hgood : (decide (off < one) || decide (cap < off - one) ||
          decide (cap - (off - one) < size)) = false := by
        have hg₁ : ¬ off < one := fun h => hd (Or.inl h)
        have hg₂ : ¬ cap < off - one := fun h => hd (Or.inr (Or.inl h))
        have hg₃ : ¬ cap - (off - one) < size := fun h => hd (Or.inr (Or.inr h))
        simp only [hg₁, hg₂, hg₃, decide_false, Bool.false_or]
      dsimp only [off, old, size] at hgood
      simp only [hgood, Bool.false_eq_true, ite_false]
      by_cases h2 : IntTy.min .i64 ≤ (off - one).val + size'.val ∧
          (off - one).val + size'.val ≤ IntTy.max .i64
      · have hr2 := ms_checkedAdd_run (layout := layout) s (off - one) size' h2
        have hdiv4 := ms_divide_run (layout := layout) s size' (JInt.wrap .i64 4) (by decide)
        have hdiv8 := ms_divide_run (layout := layout) s size' (JInt.wrap .i64 8) (by decide)
        dsimp only [layout, off, old, size', size] at hr2 hdiv4 hdiv8
        simp only [stateExcept_bind, hr2, hdiv4]
        split
        · simp only [hdiv8, stateExcept_pure, ms_memoryref, stateExcept_bind]
          have hf (v : MutableVector) (hv : s.arrays[a]? = some v) :
              old.1 = v.reference.1 ∨ s.memories.length ≤ old.1 := by
            cases Option.some.inj (ha.symm.trans hv)
            exact Or.inl rfl
          have ht := pushGrowthFrame_finish runtime s s a old
            (old.1, JInt.wrap .i64 (size'.val.tdiv (JInt.wrap .i64 8).val) + one) size hr hf
          simpa only [old, size', size, pushGrowFinish, pushGrowCopy, rawChunkStorage,
            MemoryLayoutMetadata.ofRuntime, bind_assoc, bind_pure, stateExcept_bind,
            stateExcept_pure, ms_copyRef, ms_unsetMemory, ms_sameRef, ms_sameMem,
            beq_self_eq_true, ite_true] using ht
        · have hoff : 1 ≤ off.val := by
            have hn : ¬ off < one := fun h => hd (Or.inl h)
            rw [jlt_iff, ival_one] at hn
            omega
          have hnonneg : 0 ≤ cap.val := by
            have hn : ¬ cap < off - one := fun h => hd (Or.inr (Or.inl h))
            rw [jlt_iff, ival_sub_one off (by omega)] at hn
            omega
          obtain ⟨c, hc, hcv⟩ := ms_overallocation_val (layout := layout) s cap hnonneg
          have hpos : 0 < (max c used).val := by
            have hcpos : 0 < c.val := by
              rw [hcv]
              have hp (n : Nat) : 0 < overallocationNat n := by
                let p := 2 ^ (((if n = 0 then 0 else n.log2 + 1) * 7) / 8)
                change 0 < (if typemaxNat - (p * 3 + n / 8) < n then typemaxNat
                  else n + (p * 3 + n / 8))
                split
                · exact Nat.zero_lt_succ _
                · have hp : 0 < p := Nat.pow_pos (by decide)
                  omega
              exact Int.ofNat_lt.mpr (hp _)
            rw [imax_val]
            exact Int.lt_of_lt_of_le hcpos (Int.le_max_left _ _)
          dsimp only [layout] at hc
          simp only [hc, stateExcept_bind, stateExcept_pure, ms_memoryref]
          have ht := pushGrowthFrame_finish_alloc runtime s a old size (max c used) hpos
          simpa only [used, off, old, size', size, pushGrowFinish, pushGrowCopy, rawChunkStorage,
            JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group1.frontCopyBindIte,
            bind_assoc, bind_pure, pure_bind, stateExcept_bind, stateExcept_pure, ms_copyRef,
            ms_unsetMemory, ms_sameRef, ms_sameMem, MemoryLayoutMetadata.ofRuntime] using ht
      · have hr2 := ms_checkedAdd_overflow (layout := layout) s (off - one) size' h2
        dsimp only [layout, off, old, size', size] at hr2
        simp only [stateExcept_bind, hr2]
        exact hr
  · have hr1 := ms_checkedAdd_overflow (layout := layout) s size (int 1) h1
    dsimp only [layout, size] at hr1
    rw [hr1]
    exact hr

private theorem pushGrowthFrame_raw (runtime : AllocationData)
    (s : MutableMemory U64) (a : Nat) :
    PushGrowthFrame s ((growRawChunks runtime a (int 1)).run s).2 a := by
  let raw := rawChunkStorage runtime
  let layout := MemoryLayoutMetadata.ofRuntime uint64Layout
  have hrefl := PushGrowthFrame.refl s a
  have hnonneg : int 1 ≥ (zero : I64) := by decide
  unfold growRawChunks growend
  simp only [stateExcept_bind, stateExcept_pure, hnonneg, decide_true, Bool.not_true,
    Bool.false_eq_true, ite_false, show raw.ref = mutableRef from rfl]
  cases ha : s.arrays[a]? with
  | none =>
    simp only [show (rawChunkStorage runtime).ref = mutableRef from rfl,
      mutableRef, stateExcept_bind, mutableVector_run, ha]
    exact hrefl
  | some header =>
    have hread := mutableRef_run s a header ha
    have hsize := mutableLength_run s a header ha
    simp only [show (rawChunkStorage runtime).ref = mutableRef from rfl,
      show (rawChunkStorage runtime).length = mutableLength from rfl, hread, hsize,
      show (rawChunkStorage runtime).memory header.reference = header.reference.1 from rfl,
      show (rawChunkStorage runtime).offset header.reference = header.reference.2 from rfl]
    cases hm : s.memories[header.reference.1]? with
    | none =>
      simp only [rawChunkStorage, mutableStorage, memoryRead, stateExcept_bind, mutation_get_run, hm,
        stateExcept_throw]
      exact hrefl
    | some slots =>
      have hb := mutableMemLength_run (layout := layout) s header.reference.1 slots hm
      change ((rawChunkStorage runtime).memLength _).run s = _ at hb
      simp only [hb]
      split
      · rw [stateExcept_bind]
        have hf := pushGrowthFrame_internal runtime s a header slots ha hm
        rcases hg : (growendInternal (rawChunkStorage runtime) a (int 1) header.size).run s with ⟨r, t⟩
        rw [hg] at hf
        cases r with
        | error e => exact hf
        | ok _ => exact pushGrowthFrame_setSize runtime s t a _ hf
      · exact pushGrowthFrame_setSize runtime s s a _ hrefl

private theorem PushGrowthFrame.write {before middle after : MutableMemory U64} {a : Nat}
    (h : PushGrowthFrame before middle a) (hs : FixedHeapShape middle after)
    (hm : ∀ header, middle.arrays[a]? = some header →
      ∀ j, j ≠ header.reference.1 → after.memories[j]? = middle.memories[j]?) :
    PushGrowthFrame before after a := by
  refine ⟨(congrArg List.length hs.1).trans h.arrayCount, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hs.1]
    exact h.otherArrays j hj
  · rw [hs.2.1]
    exact h.memoryMin
  · rw [hs.2.1]
    exact h.memoryMax
  · intro j hj
    exact (hs.2.2 j).trans (h.oldMemorySizes j hj)
  · intro old hold j hj hne
    have ha : a < middle.arrays.length := by
      rw [h.arrayCount]
      exact (List.getElem?_eq_some_iff.mp hold).choose
    let current := middle.arrays[a]
    have hc : middle.arrays[a]? = some current := List.getElem?_eq_getElem ha
    have hrem : j ≠ current.reference.1 := by
      rcases h.backing old current hold hc with he | hf
      · simpa only [he] using hne
      · omega
    exact (hm current hc j hrem).trans (h.otherMemories old hold j hj hne)
  · intro old current ho hc
    rw [hs.1] at hc
    exact h.backing old current ho hc

private theorem sp_push_growth_frame_of_clear (runtime : AllocationData) (target : Ref 1)
    (B : BitVector) (item : Bool) (state : ObjectState)
    (hobj : ObjectContains state target B) (hmod : B.len.val % 64 = 0)
    (hframe : PushGrowthFrame state.memory
      (((do
        growRawChunks runtime B.chunks (int 1)
        let last ← mutableLength B.chunks
        mutableSet B.chunks (u64 0) last : BitMutationM Unit)).run state.memory).2 B.chunks) :
    let result := (pushBool runtime target item).run state
    let newLength := int (B.len.val + 1)
    VectorMutationFrame state result.2 target B newLength ∧
    (match result.1 with
     | .ok returned => returned = target ∧
         ∃ updated : BitVector, ObjectContains result.2 target updated ∧ updated.len = newLength
     | .error _ => True) ∧
    (B.len.val % 64 ≠ 0 →
      ∃ updated : BitVector, ObjectContains result.2 target updated ∧ updated.len = newLength) := by
  let updated : BitVector := {B with len := B.len + int 1}
  let committed := state.objects.set target.identity ⟨1, updated⟩
  have hcontains : ∀ mem, ObjectContains ⟨mem, committed⟩ target updated :=
    fun _ => sp_object_set_contains state target B updated hobj
  have hdone (mem : MutableMemory U64) (h : PushGrowthFrame state.memory mem B.chunks) :
      VectorMutationFrame state ⟨mem, committed⟩ target B (int (B.len.val + 1)) :=
    ⟨List.length_set, fun _ hj => List.getElem?_set_ne (Ne.symm hj),
      ⟨updated, hcontains _, rfl, rfl, Or.inr rfl⟩, h.arrayCount, h.otherArrays,
      h.memoryMin, h.memoryMax, h.oldMemorySizes, h.otherMemories⟩
  have halted (mem : MutableMemory U64) (h : PushGrowthFrame state.memory mem B.chunks) :
      VectorMutationFrame state ⟨mem, state.objects⟩ target B (int (B.len.val + 1)) :=
    ⟨rfl, fun _ _ => rfl, ⟨B, hobj, rfl, rfl, Or.inl rfl⟩, h.arrayCount, h.otherArrays,
      h.memoryMin, h.memoryMax, h.oldMemorySizes, h.otherMemories⟩
  have hno (hn : B.len.val % 64 ≠ 0) : False := hn hmod
  let grow : BitMutationM Unit := do
    growRawChunks runtime B.chunks (int 1)
    let last ← mutableLength B.chunks
    mutableSet B.chunks (u64 0) last
  dsimp only
  have hrun : (pushBool runtime target item).run state =
      match grow.run state.memory with
      | (.error e, mem) => (.error e, ⟨mem, state.objects⟩)
      | (.ok _, mem) =>
        if item then
          let result := (setIndexBool updated true updated.len).run mem
          (result.1.map (fun _ => target), ⟨result.2, committed⟩)
        else (.ok target, ⟨mem, committed⟩) :=
    sp_push_growth_run runtime target B item state hobj hmod
  rw [hrun]
  change PushGrowthFrame state.memory (grow.run state.memory).2 B.chunks at hframe
  rcases hg : grow.run state.memory with ⟨r, mem⟩
  rw [hg] at hframe
  cases r with
  | error e => exact ⟨halted mem hframe, trivial, fun hn => (hno hn).elim⟩
  | ok _ =>
    cases item
    · exact ⟨hdone mem hframe, ⟨rfl, updated, hcontains _, rfl⟩, fun hn => (hno hn).elim⟩
    · simp only [ite_true]
      have hw := sp_push_set_frame mem updated updated.len
      rcases he : (setIndexBool updated true updated.len).run mem with ⟨res, out⟩
      rw [he] at hw
      have hf := hdone out (hframe.write hw.1 hw.2)
      cases res with
      | error e => exact ⟨hf, trivial, fun hn => (hno hn).elim⟩
      | ok _ => exact ⟨hf, ⟨rfl, updated, hcontains _, rfl⟩, fun hn => (hno hn).elim⟩

private theorem pushGrowthFrame_clear (runtime : AllocationData) (s : MutableMemory U64) (a : Nat) :
    PushGrowthFrame s (((do
      growRawChunks runtime a (int 1)
      let last ← mutableLength a
      mutableSet a (u64 0) last : BitMutationM Unit)).run s).2 a := by
  have hf := pushGrowthFrame_raw runtime s a
  rw [stateExcept_bind]
  rcases hrun : (growRawChunks runtime a (int 1)).run s with ⟨r, t⟩
  rw [hrun] at hf
  cases r with
  | error e => exact hf
  | ok _ =>
    dsimp only
    rw [stateExcept_bind]
    cases ha : t.arrays[a]? with
    | none =>
      simp only [mutableLength, stateExcept_bind, mutableVector_run, ha]
      exact hf
    | some v =>
      rw [mutableLength_run t a v ha]
      apply hf.write (sp_mutableSet_frame t a (u64 0) v.size).1
      intro header hh j hne
      have he := Option.some.inj (hh.symm.trans ha)
      subst header
      simp only [sp_mutableSet_run, ha]
      split
      · split
        · rfl
        · split
          · exact List.getElem?_set_ne (Ne.symm hne)
          · rfl
      · rfl

theorem PushBoolFrameAndCommittedLength_proven : PushBoolFrameAndCommittedLength := by
  intro runtime target B item state hobj
  by_cases hmod : B.len.val % 64 = 0
  · exact sp_push_growth_frame_of_clear runtime target B item state hobj hmod
      (pushGrowthFrame_clear runtime state.memory B.chunks)
  · have h := sp_push_noGrowth_frame runtime target B item state hobj hmod
    exact ⟨h.1, h.2.1, fun _ => h.2.2⟩


theorem sp_wrappedAddress : getChunksId (int (-9223372036854775808)) =
    (int 144115188075855872, int 63) := by decide

theorem sp_wrappedPosition (off : I64) :
    (off + int 144115188075855872 - one).val =
      wrapInt .i64 (off.val + 144115188075855872 - 1) := by
  change wrapInt .i64 (wrapInt .i64 (off.val + 144115188075855872) - 1) = _
  exact JuliaLean.Proofs.base.int.wrapInt_sub_left .i64 _ 1

theorem sp_wrappedPosition_check (off : I64) (length : Nat) :
    (1 ≤ (off + int 144115188075855872 - one).val ∧
      (off + int 144115188075855872 - one).val ≤ (length : Int)) ↔
    (1 ≤ off.val + 144115188075855872 - 1 ∧
      off.val + 144115188075855872 - 1 ≤ IntTy.max .i64 ∧
      off.val + 144115188075855872 - 1 ≤ (length : Int)) := by
  rw [sp_wrappedPosition]
  have hb := off.property
  change -9223372036854775808 ≤ off.val ∧ off.val ≤ 9223372036854775807 at hb
  change (1 ≤ (off.val + 144115188075855872 - 1 + 9223372036854775808) %
      18446744073709551616 - 9223372036854775808 ∧
    (off.val + 144115188075855872 - 1 + 9223372036854775808) %
      18446744073709551616 - 9223372036854775808 ≤ (length : Int)) ↔
    (1 ≤ off.val + 144115188075855872 - 1 ∧
      off.val + 144115188075855872 - 1 ≤ 9223372036854775807 ∧
      off.val + 144115188075855872 - 1 ≤ (length : Int))
  omega

theorem sp_wrappedSetter_run (s : MutableMemory U64) (chunks : Nat) :
    (unsafeBitSetIndex chunks true (int (-9223372036854775808))).run s =
      match s.arrays[chunks]? with
      | none => (.error .bounds, s)
      | some header =>
          if header.size.val < 144115188075855872 then (.error .bounds, s)
          else match s.memories[header.reference.1]? with
            | none => (.error .bounds, s)
            | some slots =>
                let position := header.reference.2.val + 144115188075855872 - 1
                match slots[(position - 1).toNat]? with
                | none => (.error .bounds, s)
                | some none => (.error .undefinedReference, s)
                | some (some old) =>
                    if 1 ≤ position ∧ position ≤ IntTy.max .i64 ∧
                        position ≤ (slots.length : Int) then
                      (.ok (), {s with memories := (s.memories.set header.reference.1
                        (slots.set (position - 1).toNat
                          (some (or_int old (shl_int (u64 1) (int 63))))))})
                    else (.error .bounds, s) := by
  have hc : (int 144115188075855872).val = 144115188075855872 := by decide
  simp only [unsafeBitSetIndex, sp_wrappedAddress, unsafeBitSetIndexAt, stateExcept_bind,
    sp_mutableGet_run, hc, ite_true]
  cases ha : s.arrays[chunks]? with
  | none => rfl
  | some header =>
      by_cases hsize : header.size.val < 144115188075855872
      · have hno : ¬ (1 ≤ (144115188075855872 : Int) ∧ 144115188075855872 ≤ header.size.val) := by omega
        simp only [hsize, hno, ite_false, ite_true]
      · have hyes : 1 ≤ (144115188075855872 : Int) ∧ 144115188075855872 ≤ header.size.val := by omega
        simp only [hsize, hyes, and_self, ite_true, ite_false]
        cases hm : s.memories[header.reference.1]? with
        | none => rfl
        | some slots =>
            have haddr : header.reference.2.val + 144115188075855872 - 2 =
                header.reference.2.val + 144115188075855872 - 1 - 1 := by omega
            simp only [haddr]
            cases hread : slots[(header.reference.2.val + 144115188075855872 - 1 - 1).toNat]? with
            | none => simp only [hread]
            | some cell =>
                cases cell with
                | none => simp only [hread]
                | some old =>
                    simp only [hread, sp_mutableSet_run, ha, hc, hyes, and_self, ite_true, hm]
                    simp only [sp_wrappedPosition_check]
                    by_cases hp : 1 ≤ header.reference.2.val + 144115188075855872 - 1 ∧
                        header.reference.2.val + 144115188075855872 - 1 ≤ IntTy.max .i64 ∧
                        header.reference.2.val + 144115188075855872 - 1 ≤ (slots.length : Int)
                    · have hpos : (header.reference.2 + int 144115188075855872 - one).val =
                          header.reference.2.val + 144115188075855872 - 1 := by
                        rw [sp_wrappedPosition]
                        exact wrapInt_of_inRange .i64 _ ⟨by change -9223372036854775808 ≤ _; omega, hp.2.1⟩
                      simp only [hp, and_self, ite_true, hpos]
                    · simp only [hp, ite_false]

theorem sp_wrappedWriteOutcome (s : MutableMemory U64) (chunks : Nat) (target : Ref 1) :
    let result := (unsafeBitSetIndex chunks true (int (-9223372036854775808))).run s
    WrappedPushStorageOutcome s result.2 chunks target (result.1.map (fun _ => target)) := by
  dsimp only
  rw [sp_wrappedSetter_run]
  unfold WrappedPushStorageOutcome
  have hpow : (2 : Int) ^ 57 = 144115188075855872 := by decide
  simp only [hpow]
  cases ha : s.arrays[chunks]? with
  | none => simp only [Except.map, and_self]
  | some header =>
      by_cases hsize : header.size.val < 144115188075855872
      · simp only [hsize, ite_true, Except.map, and_self]
      · simp only [hsize, ite_false]
        cases hm : s.memories[header.reference.1]? with
        | none => simp only [Except.map, and_self]
        | some slots =>
            cases hread : slots[(header.reference.2.val + 144115188075855872 - 1 - 1).toNat]? with
            | none => simp only [hread, Except.map, and_self]
            | some cell =>
                cases cell with
                | none => simp only [hread, Except.map, and_self]
                | some old =>
                    by_cases hp : 1 ≤ header.reference.2.val + 144115188075855872 - 1 ∧
                        header.reference.2.val + 144115188075855872 - 1 ≤ IntTy.max .i64 ∧
                        header.reference.2.val + 144115188075855872 - 1 ≤ (slots.length : Int)
                    · simp only [hread, hp, and_self, ite_true, Except.map]
                      constructor
                      · trivial
                      · refine ⟨or_int old (shl_int (u64 1) (int 63)), ?_⟩
                        exact sp_singleBitUpdate s header.reference.1
                          (header.reference.2.val + 144115188075855872 - 1 - 1).toNat
                          slots old 63 true hm hread (by decide)
                    · simp only [hread, hp, ite_false, Except.map, and_self]

theorem sp_push_wrap_run (runtime : AllocationData) (target : Ref 1)
    (B : BitVector) (item : Bool) (state : ObjectState)
    (hobj : ObjectContains state target B) (hlen : B.len.val = IntTy.max .i64) :
    let updated : BitVector := {B with len := int (-9223372036854775808)}
    let committed : ObjectState :=
      {state with objects := state.objects.set target.identity ⟨1, updated⟩}
    (pushBool runtime target item).run state =
      if item then
        let result := (unsafeBitSetIndex B.chunks true (int (-9223372036854775808))).run state.memory
        (result.1.map (fun _ => target), {committed with memory := result.2})
      else (.ok target, committed) := by
  have hmod : B.len.val % 64 ≠ 0 := by rw [hlen]; decide
  have hinc : B.len + int 1 = int (-9223372036854775808) := by
    apply Subtype.ext
    change wrapInt .i64 (B.len.val + 1) = _
    rw [hlen]
    decide
  have hrun := sp_push_noGrowth_run runtime target B item state hobj hmod
  dsimp only at hrun ⊢
  rw [hinc] at hrun
  rw [hrun]
  cases item
  · rfl
  · simp only [ite_true]
    have hbounds : ScalarIndexAccepted
        ({B with len := int (-9223372036854775808)} : BitVector)
        (int (-9223372036854775808)) = true := by
      change decide (((int (-9223372036854775808)).val - 1) % (2 : Int) ^ 64 <
        (int (-9223372036854775808)).val % (2 : Int) ^ 64) = true
      exact (by decide : decide (((int (-9223372036854775808)).val - 1) % (2 : Int) ^ 64 <
        (int (-9223372036854775808)).val % (2 : Int) ^ 64) = true)
    rw [sp_publicWrite_run, if_pos hbounds]
    cases hr : (unsafeBitSetIndex B.chunks true (int (-9223372036854775808))).run state.memory with
    | mk result memory => cases result <;> rfl

theorem Models1G15PushBoolNativeWrap_proven :
    JuliaLean.Proofs.base.bitarray.Models1Group15.PushBoolNativeLengthWrap := by
  intro runtime target B item state hobj hlen
  dsimp only
  rw [sp_push_wrap_run runtime target B item state hobj hlen]
  have hnew := sp_object_set_contains state target B
    {B with len := int (-9223372036854775808)} hobj
  have hlenmin : (int (-9223372036854775808)).val = IntTy.min .i64 := by decide
  cases item
  · exact ⟨⟨rfl, rfl⟩, List.length_set,
      fun identity hne => List.getElem?_set_ne (Ne.symm hne),
      {B with len := int (-9223372036854775808)}, hnew, hlenmin, rfl, rfl⟩
  · exact ⟨sp_wrappedWriteOutcome state.memory B.chunks target, List.length_set,
      fun identity hne => List.getElem?_set_ne (Ne.symm hne),
      {B with len := int (-9223372036854775808)}, hnew, hlenmin, rfl, rfl⟩
end JuliaLean.Derived.Topic9.Group5



set_option Elab.async false



set_option Elab.async false
namespace JuliaLean.Proofs.base.bitarray.Models1Group15

open JuliaLean JuliaLean.base.array JuliaLean.base.bitarray

/-- Mathematical low-bit mask over every signed native length, including
wrapped lengths. Julia source: base/bitarray.jl:118-119. -/
def ReusedMaskEndLowBits : Prop :=
  (∀ length : I64,
    (maskEnd length).val =
      (2 : Int) ^ (if length.val % 64 = 0 then 64 else (length.val % 64).toNat) - 1) ∧
  (∀ (N : Nat) (B : BitArray N),
    (maskEndArray B).val =
      (2 : Int) ^ (if B.len.val % 64 = 0 then 64 else (B.len.val % 64).toNat) - 1)

/-- Full signed-index mathematical address, including predecessor wrap.
Julia source: base/bitarray.jl:122. -/
def ReusedChunkAddressFull : Prop :=
  ∀ index : I64,
    (getChunksId index).1.val = WrappedZeroBasedScalar index / 64 + 1 ∧
    (getChunksId index).2.val = WrappedZeroBasedScalar index % 64
end JuliaLean.Proofs.base.bitarray.Models1Group15



set_option Elab.async false



set_option Elab.async false
namespace JuliaLean.Derived.Topic9.Group5
open JuliaLean JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray
open JuliaLean.Derived.Topic2.Group4
open JuliaLean.Derived.Topic3.Group1

theorem Models1G15ReusedMaskLowBits_proven :
    JuliaLean.Proofs.base.bitarray.Models1Group15.ReusedMaskEndLowBits := by
  constructor
  · exact bh_mask_val
  · intro N B
    exact bh_mask_val B.len

theorem Models1G15ReusedChunkAddressFull_proven :
    JuliaLean.Proofs.base.bitarray.Models1Group15.ReusedChunkAddressFull :=
  bh_address
end JuliaLean.Derived.Topic9.Group5



set_option Elab.async false



set_option Elab.async false
namespace JuliaLean.Proofs.base.bitarray
namespace Models1Group16

open JuliaLean JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray

def NewArrayResult {N : Nat} (s : Heap) (A : BitArray N) (expected : List Bool)
    (result : Except JuliaLean.base.array.Error (BitArray N) × Heap) : Prop :=
  PreservesExisting s result.2 ∧
  match result.1 with
  | .ok output =>
      s.arrays[output.chunks]? = none ∧ output.len = A.len ∧
      bitArraySizeRanked output = bitArraySizeRanked A ∧
      bits result.2 output = expected ∧
      Readable result.2 output
  | .error _ => False

def BangResult {D : Nat} (s : Heap) (dest : BitArray D) (expected : List Bool)
    (result : Except JuliaLean.base.array.Error (BitArray D) × Heap) : Prop :=
  result.1 = .ok dest ∧ bits result.2 dest = expected ∧
  (Packed s dest → Packed result.2 dest)

/-- Native Int output-store representation. Every old memory has an admissible
eight-byte allocation size and every stored header describes a live window.
Raw unknown cells and arbitrary shared references are retained; there is no
initialization or separation precondition. Source: base/boot.jl:821-845 and
src/genericmemory.c:55-73. -/
def NativeIntStore (s : JuliaLean.base.array.MutableMemory I64) : Prop :=
  (∀ slots ∈ s.memories, slots.length < 2 ^ 60) ∧
  (∀ handle, handle < s.arrays.length → s.validVector handle)

/-- The output's old native-Int arrays and memories are unchanged even if a later
source access or output bounds check throws. The UInt64 input is the immutable
ReaderT component, so it and its existing aliases cannot be changed by this model.
Julia source: base/bitarray.jl:1145-1172. -/
def UnaryMinusPreservesOld (before after : JuliaLean.base.array.MutableMemory I64) : Prop :=
  after.arrays.take before.arrays.length = before.arrays ∧
  after.memories.take before.memories.length = before.memories

/-- Independent elementwise negation, ranked shape, and allocation-failure promise.
The full Readable input domain is retained, including empty and rank-zero arrays,
dirty padding, shared chunks, excess chunks, and native lengths too large for the
unpacked Int output. The allocator rejects n >= 2^60: its eight-byte elements would
reach the native byte bound 2^63-2. For smaller lengths, this states the public
elementwise result rather than reproducing the chunk traversal.
Julia source: base/bitarray.jl:1145-1172; base/array.jl:590-608;
src/genericmemory.c:55-73. -/
def UnaryMinusContract : Prop :=
  ∀ (N : Nat) (input : Heap) (outputBefore : JuliaLean.base.array.MutableMemory I64)
    (B : BitArray N), Readable input B → NativeIntStore outputBefore →
    let result := ((JuliaLean.base.bitarray.Models1Group16.unaryMinus B).run input).run outputBefore
    UnaryMinusPreservesOld outputBefore result.2 ∧
    if (2 : Int)^60 ≤ B.len.val then
      result.1 = .error (.argument
        "invalid GenericMemory size: the number of elements is either negative or too large for system address width") ∧
      result.2 = outputBefore
    else
      match result.1 with
      | .ok A =>
          outputBefore.arrays[A.handle]? = none ∧
          A.elementType = .i64 ∧
          A.dimensions = (bitArraySizeRanked B).map (fun d => d.val.toNat) ∧
          A.axes = A.dimensions.map (fun d => ((1 : Int), d)) ∧
          result.2.validVector A.handle ∧
          result.2.contents A.handle =
            (bits input B).map (fun bit => some (int (if bit then -1 else 0)))
      | .error _ => False

/-- Mathematical shape compatibility: append singleton dimensions to the shorter
shape, then compare all extents. This independent statement does not invoke
promote_shape, its mismatch logic, or any array iterator.
Documentation: base/indices.jl:156-173. -/
def ArithmeticShapesCompatible (a b : List I64) : Prop :=
  a ++ List.replicate (b.length - a.length) (int 1) =
    b ++ List.replicate (a.length - b.length) (int 1)

instance (a b : List I64) : Decidable (ArithmeticShapesCompatible a b) := by
  unfold ArithmeticShapesCompatible
  infer_instance

/-- Independent mathematical Bool addition/subtraction. Only the property uses
unbounded Int; the model calls the actual native-Int Bool arithmetic methods.
Julia source: base/bool.jl:145-146. -/
def arithmeticValue (f : JuliaLean.base.bitarray.Models1Group16.ArithmeticFunction) (a b : Bool) : Int :=
  let x : Int := if a then 1 else 0
  let y : Int := if b then 1 else 0
  match f with
  | .add => x + y
  | .subtract => x - y

/-- Full generated addition/subtraction contract: shape disagreement throws before allocation;
compatible shapes select the input with more dimensions and native Int storage.
The output allocation bound is part of the conclusion, not a restriction on
readable input lengths. On success old storage is unchanged, the result is fresh,
and all values are the independent elementwise arithmetic result. Shared input
chunks, dirty padding, excess chunks, rank zero, and empty arrays remain included.
Julia source: base/bitarray.jl:1176-1190; base/bool.jl:145-146.
Documentation: base/indices.jl:156-173; src/genericmemory.c:55-73. -/
def BinaryArithmeticContract : Prop :=
  ∀ (N K : Nat) (f : JuliaLean.base.bitarray.Models1Group16.ArithmeticFunction) (input : Heap)
    (outputBefore : JuliaLean.base.array.MutableMemory I64) (A : BitArray N) (B : BitArray K),
    Readable input A → Readable input B → NativeIntStore outputBefore →
    let result := ((JuliaLean.base.bitarray.Models1Group16.binaryArithmetic f A B).run input).run outputBefore
    UnaryMinusPreservesOld outputBefore result.2 ∧
    if ¬ ArithmeticShapesCompatible (bitArraySizeRanked A) (bitArraySizeRanked B) then
      (∃ message, result.1 = .error (.dimensionMismatch message)) ∧ result.2 = outputBefore
    else if (2 : Int)^60 ≤ A.len.val then
      result.1 = .error (.argument
        "invalid GenericMemory size: the number of elements is either negative or too large for system address width") ∧
      result.2 = outputBefore
    else
      match result.1 with
      | .ok output =>
          outputBefore.arrays[output.handle]? = none ∧
          output.elementType = .i64 ∧
          output.dimensions =
            (if N < K then bitArraySizeRanked B else bitArraySizeRanked A).map
              (fun d => d.val.toNat) ∧
          output.axes = output.dimensions.map (fun d => ((1 : Int), d)) ∧
          result.2.validVector output.handle ∧
          result.2.contents output.handle =
            List.zipWith (fun a b => some (int (arithmeticValue f a b)))
              (bits input A) (bits input B)
      | .error _ => False

/-- A Boolean whole-array sum is the mathematical number of logical true
elements. The sum is representable because a constructible BitArray has native
nonnegative length. Aliases and dirty padding are included; they may expose a
source bug rather than being excluded by the statement.
Julia source: base/bitarray.jl:1722; base/reduce.jl count/sum documentation. -/
def SumColonContract : Prop :=
  ∀ (N : Nat) (s : Heap) (B : BitArray N),
    Readable s B →
    let result := (JuliaLean.base.bitarray.Models1Group16.sumColon B).run s
    result.2 = s ∧
    match result.1 with
    | .ok n => n.val = ((bits s B).count true : Int)
    | .error _ => False


/-- Allocating logical complement preserves shape, returns fresh storage,
and leaves every input/alias unchanged. This includes every native constructible
rank and readable input, rather than assuming raw dims is initialized for vectors.
Julia source: base/bitarray.jl:1756; base/abstractarray.jl map documentation. -/
def MapNotContract : Prop :=
  ∀ (N : Nat) (s : Heap) (A : BitArray N), Readable s A →
    NewArrayResult s A ((bits s A).map Bool.not) ((JuliaLean.base.bitarray.Models1Group16.mapNot A).run s)

/-- Allocating zero-map returns one false bit per logical input element at the
same shape. Its output is fully packed even if the input has extra aliased chunks.
Julia source: base/bitarray.jl:1757; zero and map documentation. -/
def MapZeroContract : Prop :=
  ∀ (N : Nat) (s : Heap) (A : BitArray N), Readable s A →
    let result := (JuliaLean.base.bitarray.Models1Group16.mapZero A).run s
    NewArrayResult s A (List.replicate A.len.val.toNat false) result ∧
    match result.1 with
    | .ok output => Packed result.2 output
    | .error _ => False

/-- Allocating one-map returns one true value per logical element and zero
padding in a fresh array of the same ranked shape. Every old object is preserved,
including when the source shares excess chunks with another header.
Julia source: base/bitarray.jl:1758; one and map documentation. -/
def MapOneContract : Prop :=
  ∀ (N : Nat) (s : Heap) (A : BitArray N), Readable s A →
    let result := (JuliaLean.base.bitarray.Models1Group16.mapOne A).run s
    NewArrayResult s A (List.replicate A.len.val.toNat true) result ∧
    match result.1 with
    | .ok output => Packed result.2 output
    | .error _ => False

/-- Identity mapping returns an independent copy of the logical elements and
actual ranked shape, and preserves all old objects. No comparison to another
implementation is used as the expected value.
Julia source: base/bitarray.jl:1759; base/abstractarray.jl:1154-1157,1211-1214. -/
def MapIdentityContract : Prop :=
  ∀ (N : Nat) (s : Heap) (A : BitArray N), Readable s A →
    let result := (JuliaLean.base.bitarray.Models1Group16.mapIdentity A).run s
    NewArrayResult s A (bits s A) result ∧
    match result.1 with
    | .ok output => Packed s A → Packed result.2 output
    | .error _ => False

/-- Complement-map! checks capacity before writing and preserves the unused
logical suffix. Identical-view aliases are included; shifted partial overlaps
are subject to the documented alias warning, while the frame still holds.
Julia source: base/bitarray.jl:1761,1795-1813.
Documentation: base/abstractarray.jl:3563-3568. -/
def MapNotBangContract : Prop :=
  ∀ (D N : Nat) (s : Heap) (dest : BitArray D) (A : BitArray N),
    Readable s dest → Readable s A →
    let result := (JuliaLean.base.bitarray.Models1Group16.mapNotBang dest A).run s
    MutationFrame s result.2 dest.chunks ∧
    if dest.len.val < A.len.val then
      result.1 = .error (.dimensionMismatch "length of destination must be >= length of collection") ∧
      result.2 = s
    else SnapshotSafe s dest A →
      BangResult s dest (((bits s A).map Bool.not) ++ (bits s dest).drop A.len.val.toNat) result

/-- Constant-zero map! overwrites precisely the logical prefix selected by
the source length, even when source and destination overlap arbitrarily.
Julia source: base/bitarray.jl:1762,1789-1793.
Documentation: base/abstractarray.jl:3563-3568. -/
def MapZeroBangContract : Prop :=
  ∀ (D N : Nat) (s : Heap) (dest : BitArray D) (A : BitArray N),
    Readable s dest → Readable s A →
    let result := (JuliaLean.base.bitarray.Models1Group16.mapZeroBang dest A).run s
    MutationFrame s result.2 dest.chunks ∧
    if dest.len.val < A.len.val then
      result.1 = .error (.dimensionMismatch "length of destination must be >= length of collection") ∧
      result.2 = s
    else BangResult s dest
      (List.replicate A.len.val.toNat false ++ (bits s dest).drop A.len.val.toNat) result

/-- Constant-one map! preserves every destination bit beyond the affected
prefix and permits arbitrary aliases, since it need not read source values.
Julia source: base/bitarray.jl:1763,1789-1793.
Documentation: base/abstractarray.jl:3563-3568. -/
def MapOneBangContract : Prop :=
  ∀ (D N : Nat) (s : Heap) (dest : BitArray D) (A : BitArray N),
    Readable s dest → Readable s A →
    let result := (JuliaLean.base.bitarray.Models1Group16.mapOneBang dest A).run s
    MutationFrame s result.2 dest.chunks ∧
    if dest.len.val < A.len.val then
      result.1 = .error (.dimensionMismatch "length of destination must be >= length of collection") ∧
      result.2 = s
    else BangResult s dest
      (List.replicate A.len.val.toNat true ++ (bits s dest).drop A.len.val.toNat) result

/-- Identity map! uses the documented logical prefix/suffix behavior, and
preserves the actual copyto! BoundsError on a short destination. Identical-view
aliases are included. Julia source: base/bitarray.jl:1764,429-447.
Documentation: base/abstractarray.jl:3563-3568. -/
def MapIdentityBangContract : Prop :=
  ∀ (D N : Nat) (s : Heap) (dest : BitArray D) (A : BitArray N),
    Readable s dest → Readable s A →
    let result := (JuliaLean.base.bitarray.Models1Group16.mapIdentityBang dest A).run s
    MutationFrame s result.2 dest.chunks ∧
    if dest.len.val < A.len.val then result.1 = .error .bounds ∧ result.2 = s
    else SnapshotSafe s dest A →
      BangResult s dest (bits s A ++ (bits s dest).drop A.len.val.toNat) result


/-- Independent Boolean meanings of the public functions. These apply to
logical values, not the UInt64 operations or their masks. -/
def binaryTruth (f : JuliaLean.base.bitarray.Models1Group16.BinaryFunction) (a b : Bool) : Bool :=
  match f with
  | .bitAnd | .multiply | .minimum => a && b
  | .bitOr | .maximum => a || b
  | .bitXor | .notEqual => a != b
  | .nand => !(a && b)
  | .nor => !(a || b)
  | .greaterEqual | .power => decide ((if b then 1 else 0 : Nat) ≤ (if a then 1 else 0))
  | .lessEqual => decide ((if a then 1 else 0 : Nat) ≤ (if b then 1 else 0))
  | .equal => a == b
  | .less => decide ((if a then 1 else 0 : Nat) < (if b then 1 else 0))
  | .greater => decide ((if b then 1 else 0 : Nat) < (if a then 1 else 0))


/-- Mathematical shape selected by two-array map. Different ranks produce a
vector, vectors use the shorter length, and every other common rank retains the
input shape after checking that both shapes agree. This describes the public
shape rule without reusing zip, axes-promotion, allocation or chunk operations.
Julia source: base/bitarray.jl:1776,1783-1787; base/iterators.jl:71-75,413-416. -/
def binaryExpectedShape {N K : Nat} (A : BitArray N) (B : BitArray K) : List I64 :=
  if N = K ∧ N ≠ 1 then bitArraySizeRanked A
  else [int (min A.len.val B.len.val)]

/-- All fifteen generated allocating maps preserve old objects, allocate fresh
storage, use the documented shortest logical iteration, and return the correct
ranked shape. Incompatible equal-rank multidimensional shapes throw before any
allocation or mutation. Readable alias states remain in the domain.
Julia source: base/bitarray.jl:1766-1787; base/abstractarray.jl map documentation;
base/iterators.jl:413-416; base/indices.jl:192-204. -/
def MapBinaryContract : Prop :=
  ∀ (N K : Nat) (f : JuliaLean.base.bitarray.Models1Group16.BinaryFunction) (s : Heap)
    (A : BitArray N) (B : BitArray K), Readable s A → Readable s B →
    let result := (JuliaLean.base.bitarray.Models1Group16.mapBinary f A B).run s
    if N = K ∧ 1 < N ∧ bitArraySizeRanked A ≠ bitArraySizeRanked B then
      (∃ message, result.1 = .error (.dimensionMismatch message)) ∧ result.2 = s
    else
      PreservesExisting s result.2 ∧
      match result.1 with
      | .ok output =>
          s.arrays[output.chunks]? = none ∧
          output.len.val = min A.len.val B.len.val ∧
          bitArraySizeRanked output = binaryExpectedShape A B ∧
          bits result.2 output = List.zipWith (binaryTruth f) (bits s A) (bits s B) ∧
          Packed result.2 output
      | .error _ => False


/-- Every generated binary map! operates on the shorter logical prefix,
preserves the unused destination suffix, checks its capacity before mutation,
and retains metadata and the physical frame. Independently ranked arrays and
identical-view aliases are included. Shifted overlap retains the source behavior
without an undocumented snapshot promise.
Julia source: base/bitarray.jl:1766-1778,1814-1835.
Documentation: base/abstractarray.jl:3563-3568; source alias-order comment. -/
def MapBinaryBangContract : Prop :=
  ∀ (D N K : Nat) (f : JuliaLean.base.bitarray.Models1Group16.BinaryFunction) (s : Heap)
    (dest : BitArray D) (A : BitArray N) (B : BitArray K),
    Readable s dest → Readable s A → Readable s B →
    let result := (JuliaLean.base.bitarray.Models1Group16.mapBinaryBang f dest A B).run s
    let n := min A.len.val.toNat B.len.val.toNat
    MutationFrame s result.2 dest.chunks ∧
    if dest.len.val < min A.len.val B.len.val then
      result.1 = .error (.dimensionMismatch "length of destination must be >= length of smallest input collection") ∧
      result.2 = s
    else SnapshotSafe s dest A → SnapshotSafe s dest B →
      BangResult s dest
        (List.zipWith (binaryTruth f) (bits s A) (bits s B) ++ (bits s dest).drop n) result

/-- Constant mapping preserves the destination suffix and every physical cell
outside its destination window, for either Boolean and arbitrary storage aliases.
Julia source: base/bitarray.jl:1789-1793. -/
def ConstantMapPrefix : Prop :=
  ∀ (D N : Nat) (s : Heap) (dest : BitArray D) (A : BitArray N) (value : Bool),
    Readable s dest → Readable s A →
    let result := (JuliaLean.base.bitarray.Models1Group16.bitMapConstant dest A value).run s
    MutationFrame s result.2 dest.chunks ∧
    if dest.len.val < A.len.val then
      result.1 = .error (.dimensionMismatch "length of destination must be >= length of collection") ∧
      result.2 = s
    else BangResult s dest
      (List.replicate A.len.val.toNat value ++ (bits s dest).drop A.len.val.toNat) result
end Models1Group16
end JuliaLean.Proofs.base.bitarray



set_option Elab.async false



set_option Elab.async false
namespace JuliaLean.Derived.Topic9.Group10

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

open JuliaLean JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Models1Group16


def mapsShortSource : BitArray 2 := ⟨0, int 1, [int 1, int 1]⟩


def mapsLongDestination : BitArray 1 := ⟨1, int 65, [int 65]⟩


def mapsExampleHeap (first second : U64) : Heap :=
  ⟨[[some (u64 0), some (u64 0)], [some first, some second]],
   [⟨(0, int 1), int 2⟩, ⟨(1, int 1), int 2⟩]⟩

theorem mapsShortSourceReadable (first second : U64) :
    Readable (mapsExampleHeap first second) mapsShortSource := by
  simp only [Readable, mapsExampleHeap, mapsShortSource, MutableMemory.validVector,
    MutableMemory.contents, bitArraySizeRanked, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, List.length_cons, List.length_nil,
    Option.isSome_some, ite_self,
    show ((int 2).val).toNat = 2 from rfl,
    show ((int 1).val - 1).toNat = 0 from rfl,
    List.drop_zero, List.take_succ_cons, List.take_zero]
  decide

theorem mapsLongDestinationReadable (first second : U64) :
    Readable (mapsExampleHeap first second) mapsLongDestination := by
  simp only [Readable, mapsExampleHeap, mapsLongDestination, MutableMemory.validVector,
    MutableMemory.contents, bitArraySizeRanked, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, List.length_cons, List.length_nil,
    Option.isSome_some, ite_self,
    show ((int 2).val).toNat = 2 from rfl,
    show ((int 1).val - 1).toNat = 0 from rfl,
    List.drop_zero, List.take_succ_cons, List.take_zero]
  decide

theorem mapsIndependentWindows (first second : U64) :
    SnapshotSafe (mapsExampleHeap first second) mapsLongDestination mapsShortSource := by
  exact Or.inl (by decide)


theorem mapsNotBangSecondBit :
    (bits ((JuliaLean.base.bitarray.Models1Group16.mapNotBang
      mapsLongDestination mapsShortSource).run (mapsExampleHeap (u64 0) (u64 0))).2
      mapsLongDestination)[1]? = some true := by
  rfl

theorem Models1G16MapNotBang_refuted :
    ¬ JuliaLean.Proofs.base.bitarray.Models1Group16.MapNotBangContract := by
  intro contract
  have observed := contract 1 2 (mapsExampleHeap (u64 0) (u64 0))
    mapsLongDestination mapsShortSource
    (mapsLongDestinationReadable _ _) (mapsShortSourceReadable _ _)
  have enough : ¬ mapsLongDestination.len.val < mapsShortSource.len.val := by decide
  have values := ((if_neg enough).mp observed.2) (mapsIndependentWindows _ _)
  have second := congrArg (fun xs : List Bool => xs[1]?) values.2.1
  rw [mapsNotBangSecondBit] at second
  change some true = some false at second
  cases second


theorem mapsIdentityBangSecondBit :
    (bits ((JuliaLean.base.bitarray.Models1Group16.mapIdentityBang
      mapsLongDestination mapsShortSource).run (mapsExampleHeap u64Max (u64 1))).2
      mapsLongDestination)[1]? = some false := by
  rfl

theorem Models1G16MapIdentityBang_refuted :
    ¬ JuliaLean.Proofs.base.bitarray.Models1Group16.MapIdentityBangContract := by
  intro contract
  have observed := contract 1 2 (mapsExampleHeap u64Max (u64 1))
    mapsLongDestination mapsShortSource
    (mapsLongDestinationReadable _ _) (mapsShortSourceReadable _ _)
  have enough : ¬ mapsLongDestination.len.val < mapsShortSource.len.val := by decide
  have values := ((if_neg enough).mp observed.2) (mapsIndependentWindows _ _)
  have second := congrArg (fun xs : List Bool => xs[1]?) values.2.1
  rw [mapsIdentityBangSecondBit] at second
  change some false = some true at second
  cases second


theorem mapsBinaryBangSecondBit :
    (bits ((JuliaLean.base.bitarray.Models1Group16.mapBinaryBang .bitOr
      mapsLongDestination mapsShortSource mapsShortSource).run
        (mapsExampleHeap u64Max (u64 1))).2 mapsLongDestination)[1]? = some false := by
  rfl

theorem Models1G16MapBinaryBang_refuted :
    ¬ JuliaLean.Proofs.base.bitarray.Models1Group16.MapBinaryBangContract := by
  intro contract
  have observed := contract 1 2 2 .bitOr (mapsExampleHeap u64Max (u64 1))
    mapsLongDestination mapsShortSource mapsShortSource
    (mapsLongDestinationReadable _ _) (mapsShortSourceReadable _ _)
    (mapsShortSourceReadable _ _)
  have enough : ¬ mapsLongDestination.len.val <
      min mapsShortSource.len.val mapsShortSource.len.val := by decide
  have values := ((if_neg enough).mp observed.2)
    (mapsIndependentWindows _ _) (mapsIndependentWindows _ _)
  have second := congrArg (fun xs : List Bool => xs[1]?) values.2.1
  rw [mapsBinaryBangSecondBit] at second
  change some false = some true at second
  cases second

def mapsIsBounds {α : Type} (result : Except Error α) : Bool :=
  match result with
  | .error .bounds => true
  | _ => false

theorem mapsIsBoundsSound {α : Type} (result : Except Error α)
    (classified : mapsIsBounds result = true) : result = .error .bounds := by
  cases result with
  | ok _ => cases classified
  | error error =>
    cases error <;> (try rfl) <;> cases classified


theorem mapsBinaryAllocationError :
    ((JuliaLean.base.bitarray.Models1Group16.mapBinary .bitOr
      mapsShortSource mapsShortSource).run (mapsExampleHeap (u64 0) (u64 0))).1 =
      .error .bounds := by
  apply mapsIsBoundsSound
  decide +kernel

theorem Models1G16MapBinary_refuted :
    ¬ JuliaLean.Proofs.base.bitarray.Models1Group16.MapBinaryContract := by
  intro contract
  have observed := contract 2 2 .bitOr (mapsExampleHeap (u64 0) (u64 0))
    mapsShortSource mapsShortSource
    (mapsShortSourceReadable _ _) (mapsShortSourceReadable _ _)
  have sameShape : ¬ (2 = 2 ∧ 1 < 2 ∧
      bitArraySizeRanked mapsShortSource ≠ bitArraySizeRanked mapsShortSource) := by
    intro incompatible
    exact incompatible.2.2 rfl
  have success := ((if_neg sameShape).mp observed).2
  rw [mapsBinaryAllocationError] at success
  exact success
end JuliaLean.Derived.Topic9.Group10



set_option Elab.async false



set_option Elab.async false
namespace JuliaLean.Derived.Topic9.Group10

open JuliaLean JuliaLean.base.array JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Models1Group16

theorem Models1G16SumColon_refuted :
    ¬ JuliaLean.Proofs.base.bitarray.Models1Group16.SumColonContract := by
  intro h
  have hv := (h 2 countAliasHeap countAliasArray countAliasReadable).2
  have hrun : ((JuliaLean.base.bitarray.Models1Group16.sumColon countAliasArray).run
      countAliasHeap).1 = .ok (int 1) := by decide
  change (match ((JuliaLean.base.bitarray.Models1Group16.sumColon countAliasArray).run
    countAliasHeap).1 with
    | .ok n => n.val = ((bits countAliasHeap countAliasArray).count true : Int)
    | .error _ => False) at hv
  rw [hrun] at hv
  change (1 : Int) = 0 at hv
  exact (by decide : (1 : Int) ≠ 0) hv
end JuliaLean.Derived.Topic9.Group10



set_option Elab.async false



set_option Elab.async false
namespace JuliaLean.Derived.Topic9.Group10

open JuliaLean JuliaLean.base.array JuliaLean.base.bitarray

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def allocTinyVector : BitVector := ⟨0, int 1, [int 1]⟩
def allocExtraZeroHeap : MutableMemory U64 :=
  MutableMemory.initial [some (u64 0), some (u64 0)]
def allocExtraTrueHeap : MutableMemory U64 :=
  MutableMemory.initial [some (u64 0), some (u64 1)]
def allocEmptyIntHeap : MutableMemory I64 := ⟨[], []⟩

theorem allocExtraZeroReadable :
    JuliaLean.Proofs.base.bitarray.Models1Group16.Readable allocExtraZeroHeap allocTinyVector := by
  unfold JuliaLean.Proofs.base.bitarray.Models1Group16.Readable
  decide

theorem allocExtraTrueReadable :
    JuliaLean.Proofs.base.bitarray.Models1Group16.Readable allocExtraTrueHeap allocTinyVector := by
  unfold JuliaLean.Proofs.base.bitarray.Models1Group16.Readable
  decide

theorem allocEmptyIntValid :
    JuliaLean.Proofs.base.bitarray.Models1Group16.NativeIntStore allocEmptyIntHeap := by
  constructor
  · intro slots hs
    cases hs
  · intro handle hh
    exact False.elim (Nat.not_lt_zero handle hh)


theorem Models1G16MapNot_refuted :
    ¬ JuliaLean.Proofs.base.bitarray.Models1Group16.MapNotContract := by
  intro h
  have hx := h 1 allocExtraZeroHeap allocTinyVector allocExtraZeroReadable
  have hr : ((JuliaLean.base.bitarray.Models1Group16.mapNot allocTinyVector).run
      allocExtraZeroHeap).1 = .error .bounds := by rfl
  unfold JuliaLean.Proofs.base.bitarray.Models1Group16.NewArrayResult at hx
  rw [hr] at hx
  exact hx.2


private theorem allocUnaryMinusBounds :
    (((JuliaLean.base.bitarray.Models1Group16.unaryMinus allocTinyVector).run
      allocExtraTrueHeap).run allocEmptyIntHeap).1 = .error .bounds := rfl

theorem Models1G16UnaryMinus_refuted :
    ¬ JuliaLean.Proofs.base.bitarray.Models1Group16.UnaryMinusContract := by
  intro h
  have hx := (h 1 allocExtraTrueHeap allocEmptyIntHeap allocTinyVector
    allocExtraTrueReadable allocEmptyIntValid).2
  have hsmall : ¬ (2 : Int)^60 ≤ allocTinyVector.len.val := by decide
  rw [if_neg hsmall] at hx
  rw [allocUnaryMinusBounds] at hx
  exact hx
end JuliaLean.Derived.Topic9.Group10



set_option Elab.async false



set_option Elab.async false
namespace JuliaLean.Proofs.base.bitarray.Models2Group11

open JuliaLean JuliaLean.base.bitarray
open JuliaLean.base.bitarray.Models2Group11

/-- On every primitive signed or unsigned integer type, _div64 gives the
mathematical floor quotient by 64. The selected Base shift is instantiated by
its installed model; the expected result is integer arithmetic, not a second
shift expression. Every primitive value is quantified, including negative
signed values, zero, and both endpoints of every width.
This is the internal helper's narrow numeric invariant; arbitrary nonnumeric
dispatch has no invented division contract.
Julia source: base/bitarray.jl:115; base/int.jl:604-612
@ f755f49a9e41380d7da126b3c1db9fe7f83dd027.
Julia documentation: doc/src/manual/mathematical-operations.md:88-101. -/
def Div64PrimitiveFloorQuotient : Prop :=
  ∀ (t : IntTy) (value : JInt t),
    let ops : Div64Ops Id (JInt t) (JInt t) :=
      { shiftRight := fun input count => pure (JuliaLean.base.int.shr_Int input count) }
    (Id.run (div64Generic ops value)).val = value.val / 64

/-- For the native Int case used by BitArray indexing, _mod64 returns the
nonnegative mathematical remainder modulo 64. This includes the entire signed
domain, so negative inputs must still yield their low-six-bit residue rather
than a signed remainder or an error. The Base bitwise-and method is concrete;
the expected value does not call any bitwise or model helper.
Julia source: base/bitarray.jl:116; base/int.jl:407
@ f755f49a9e41380d7da126b3c1db9fe7f83dd027.
Julia documentation: doc/src/manual/mathematical-operations.md:88-101. -/
def Mod64NativeEuclideanRemainder : Prop :=
  ∀ value : I64,
    let ops : Mod64Ops Id I64 I64 :=
      { bitAnd := fun input mask => pure (JuliaLean.base.int.band input mask) }
    (Id.run (mod64Generic ops value)).val = value.val % 64

/-- On native Int, _blsr leaves zero unchanged and removes exactly the lowest
set bit of every nonzero 64-bit two's-complement pattern. A least set bit at k
is characterized independently by the arithmetic residue
`pattern % 2^(k+1) = 2^k`; subtracting that power leaves every other bit intact.
The expected result contains no bitwise-and or wrapped predecessor expression.
There are no sign or nonzero preconditions: typemin(Int), every negative value,
and zero are included. Thus the wrap at typemin(Int)-1 is part of the invariant.
This is a narrow true invariant of an internal helper, not a contract imposed
on arbitrary overloaded subtraction/bitwise-and methods.
Julia source: base/bitarray.jl:117; base/int.jl:87,407
@ f755f49a9e41380d7da126b3c1db9fe7f83dd027.
Julia documentation: doc/src/manual/mathematical-operations.md:88-101;
doc/src/manual/integers-and-floating-point-numbers.md:235-249. -/
def BlsrNativeClearsLeastSetBit : Prop :=
  ∀ value : I64,
    let ops : BlsrOps Id I64 I64 I64 :=
      { subtract := fun input one => pure (JuliaLean.base.int.sub input one)
        bitAnd := fun input difference => pure (JuliaLean.base.int.band input difference) }
    let pattern := value.val % (2 : Int) ^ 64
    let result := (Id.run (blsrGeneric ops value)).val % (2 : Int) ^ 64
    if pattern = 0 then result = 0
    else ∃ k : Nat, k < 64 ∧
      pattern % (2 : Int) ^ (k + 1) = (2 : Int) ^ k ∧
      result = pattern - (2 : Int) ^ k

/-- A generic test carrier records arbitrary state, arbitrary exceptions with
their throw-state, and divergence. It adds no laws for selected operators. -/
abbrev BitHelperEffect (E S A : Type) := StateT S (ExceptT (E × S) Option) A

/-- Subtraction is evaluated before bitwise-and. If the actual selected
subtraction diverges or throws, _blsr cannot return a value, call a recovery
path, replace the exception, roll back earlier state changes, or add later
state changes. This observation quantifies every operand/intermediate/result
type and every pair of selected operators. It matches the actual first
operation's outcome rather than assuming a correctness law for that operation.
The successful-subtraction branch intentionally makes no claim about arbitrary
custom bitwise-and behavior.
Julia source: base/bitarray.jl:117
@ f755f49a9e41380d7da126b3c1db9fe7f83dd027.
Source invariant: evaluation of the right operand finishes before the outer
operator call, and an exception prevents that outer call. -/
def BlsrSubtractionFaultPreserved : Prop :=
  ∀ (E S A Difference R : Type)
    (ops : BlsrOps (BitHelperEffect E S) A Difference R) (value : A) (before : S),
    match ops.subtract value (int 1) before with
    | none => blsrGeneric ops value before = none
    | some (.error failure) => blsrGeneric ops value before = some (.error failure)
    | some (.ok _) => True

private theorem div64ShiftOfCount (t : IntTy) (value : JInt t) (count : I64)
    (hnonneg : JuliaLean.base.int.le_BitSigned (JuliaLean.base.int.lit .i64 0) count = true)
    (hpattern : JuliaLean.Proofs.base.int.pattern (JuliaLean.base.int.unsigned count) = 6) :
    (JuliaLean.base.int.shr_Int value count).val = value.val / 64 := by
  simp only [JuliaLean.base.int.shr_Int, hnonneg, JuliaLean.base.int.ifelse, ite_true]
  rw [JuliaLean.Proofs.base.int.shrU_val, hpattern, show (2 : Int) ^ 6 = 64 by decide]

private theorem div64CountNonnegative :
    JuliaLean.base.int.le_BitSigned (JuliaLean.base.int.lit .i64 0) (int 6) = true := rfl

private theorem div64CountPattern :
    JuliaLean.Proofs.base.int.pattern (JuliaLean.base.int.unsigned (int 6)) = 6 := rfl

private theorem div64BaseReduction {A R : Type} (f : A → I64 → R) (value : A) :
    Id.run (div64Generic { shiftRight := fun input count => pure (f input count) } value)
      = f value (int 6) := rfl

private theorem div64GenericValue {t : IntTy} (f : JInt t → I64 → JInt t) (value : JInt t)
    (q : Int) (h : (f value (int 6)).val = q) :
    (Id.run (div64Generic { shiftRight := fun input count => pure (f input count) } value)).val =
      q :=
  (congrArg Subtype.val (div64BaseReduction f value)).trans h

theorem Div64PrimitiveFloorQuotient_proven : Div64PrimitiveFloorQuotient :=
  fun t value => div64GenericValue JuliaLean.base.int.shr_Int value (value.val / 64)
    (div64ShiftOfCount t value (int 6) div64CountNonnegative div64CountPattern)

theorem Mod64NativeEuclideanRemainder_proven : Mod64NativeEuclideanRemainder := by
  intro value
  exact JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group1.scalar_mod64_val value

theorem BlsrSubtractionFaultPreserved_proven : BlsrSubtractionFaultPreserved := by
  intro E S A Difference R ops value before
  cases h : ops.subtract value (int 1) before with
  | none =>
      simp [blsrGeneric, Bind.bind, StateT.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, h]
  | some result =>
      cases result with
      | error failure =>
          simp [blsrGeneric, Bind.bind, StateT.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, h]
      | ok result => trivial

open JuliaLean.base.int JuliaLean.Proofs.base.int

theorem blsrNatClearsLeastSetBit (n : Nat) : n ≠ 0 →
    ∃ k : Nat, 2 ^ k ≤ n ∧ n % 2 ^ (k + 1) = 2 ^ k ∧
      n &&& (n - 1) = n - 2 ^ k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have hzero : (n &&& (n - 1)) % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one (n &&& (n - 1)) with hz | ho
      · exact hz
      · have hboth := Nat.and_mod_two_eq_one.mp ho
        omega
    rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
    · have hhalfPositive : n / 2 ≠ 0 := by omega
      have hhalfLess : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
      obtain ⟨k, hk, hm, hr⟩ := ih (n / 2) hhalfLess hhalfPositive
      have hpred : (n - 1) / 2 = n / 2 - 1 := by omega
      have hhalf : (n &&& (n - 1)) / 2 = n / 2 - 2 ^ k := by
        rw [Nat.and_div_two, hpred, hr]
      have heq : n = 2 * (n / 2) := by omega
      have hpower : 2 ^ (k + 1) ≤ n := by
        rw [Nat.pow_succ]
        omega
      have hexp : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hmod : n % 2 ^ (k + 1 + 1) = 2 ^ (k + 1) := by
        calc
          n % 2 ^ (k + 1 + 1) = (2 * (n / 2)) % 2 ^ (k + 1 + 1) :=
            congrArg (fun x => x % 2 ^ (k + 1 + 1)) heq
          _ = (2 * (n / 2)) % (2 * 2 ^ (k + 1)) :=
            congrArg (fun d => (2 * (n / 2)) % d) hexp
          _ = 2 * ((n / 2) % 2 ^ (k + 1)) := Nat.mul_mod_mul_left _ _ _
          _ = 2 * 2 ^ k := by rw [hm]
          _ = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      refine ⟨k + 1, hpower, hmod, ?_⟩
      rw [Nat.pow_succ]
      omega
    · have hpred : (n - 1) / 2 = n / 2 := by omega
      have hhalf : (n &&& (n - 1)) / 2 = n / 2 := by
        rw [Nat.and_div_two, hpred, Nat.and_self]
      refine ⟨0, ?_, ?_, ?_⟩
      · change 1 ≤ n
        omega
      · simpa using hodd
      · simp only [Nat.pow_zero]
        omega

theorem BlsrNativeClearsLeastSetBit_proven : BlsrNativeClearsLeastSetBit := by
  intro value
  let p := pattern value
  have hpBound : p < 2 ^ 64 := pattern_lt value
  have hpCast : (p : Int) = value.val % (2 : Int) ^ 64 := pattern_cast value
  have hresult : (band value (sub value (int 1))).val % (2 : Int) ^ 64 =
      ((p &&& pattern (sub value (int 1)) : Nat) : Int) := by
    exact (pattern_cast (band value (sub value (int 1)))).symm.trans
      (congrArg (fun n : Nat => (n : Int)) (pattern_band value (sub value (int 1))))
  change (if value.val % (2 : Int) ^ 64 = 0 then
    (band value (sub value (int 1))).val % (2 : Int) ^ 64 = 0
    else ∃ k : Nat, k < 64 ∧ value.val % (2 : Int) ^ 64 % (2 : Int) ^ (k + 1) =
      (2 : Int) ^ k ∧ (band value (sub value (int 1))).val % (2 : Int) ^ 64 =
        value.val % (2 : Int) ^ 64 - (2 : Int) ^ k)
  rw [← hpCast, hresult]
  by_cases hp : p = 0
  · simp [hp]
  · have hsub : pattern (sub value (int 1)) = p - 1 := by
      have hcast : (pattern (sub value (int 1)) : Int) = (p : Int) - 1 := by
        rw [pattern_cast, sub, sub_int_val]
        change wrapInt .i64 (value.val - 1) % (2 : Int) ^ 64 = (p : Int) - 1
        have hw : wrapInt .i64 (value.val - 1) % (2 : Int) ^ 64 =
            (value.val - 1) % (2 : Int) ^ 64 := wrapInt_emod_self .i64 (value.val - 1)
        rw [hw, Int.sub_emod, ← hpCast]
        have hone : (1 : Int) % (2 : Int) ^ 64 = 1 := by decide
        rw [hone]
        apply Int.emod_eq_of_lt <;> omega
      omega
    obtain ⟨k, hpower, hmod, hclear⟩ := blsrNatClearsLeastSetBit p hp
    have hk : k < 64 := by
      by_cases hsmall : k < 64
      · exact hsmall
      · have hmono : (2 : Nat) ^ 64 ≤ 2 ^ k :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
    have hmodInt := congrArg (fun n : Nat => (n : Int)) hmod
    push_cast at hmodInt
    have hclearInt := congrArg (fun n : Nat => (n : Int)) hclear
    rw [Int.ofNat_sub hpower] at hclearInt
    push_cast at hclearInt
    have hpInt : (p : Int) ≠ 0 := by omega
    rw [if_neg hpInt]
    refine ⟨k, hk, hmodInt, ?_⟩
    rw [hsub]
    exact hclearInt

end JuliaLean.Proofs.base.bitarray.Models2Group11



set_option Elab.async false



set_option Elab.async false
namespace JuliaLean.Proofs.base.bitarray

open JuliaLean.Registry
section

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable
open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray

def MapAgreesReasonable : Prop :=
  ∀ (xs ys zs : List Bool),
    ReasonableInt (Int.ofNat xs.length) →
    ReasonableInt (Int.ofNat ys.length) →
    ReasonableInt (Int.ofNat zs.length) →
    ys.length = zs.length → xs.length = ys.length →
    MapAgreesAt xs ys zs

theorem MapAgreesReasonable_weaken : MapAgrees → MapAgreesReasonable := by
  intro h
  unfold MapAgrees at h
  unfold MapAgreesReasonable
  intro xs ys zs _ hys _ hy hx
  have hn : ys.length ≤ 9223372036854775807 := by
    simp [ReasonableInt] at hys
    omega
  with_reducible exact h xs ys zs hy hx hn

end
def entriesArith2 : List JuliaLean.Registry.Entry := [
  { id := "bitarray-bit-array-chunk-count", juliaFile := "base/bitarray.jl", juliaFns := ["_div64@115", "_mod64@116", "_blsr@117", "_msk_end@118", "num_bit_chunks@120", "BitArray@28", "get_chunks_id@122", "similar@359", "similar@363", "similar@366", "unsafe_bitsetindex!@675", "_bitreshape@476", "BitArray@500", "BitArray@498", "falses@396", "falses@397", "trues@415", "trues@416", "fill_bitarray_from_itr!@634", "gen_bitarray@576", "gen_bitarray@585", "gen_bitarray@589", "gen_bitarrayN@598", "similar@360", "similar@361", "reshape@472", "BitArray{N}@567", "generated@1177"],
    statement := "A BitArray stores exactly the ceiling of its logical length divided by 64 chunks.", source := "obvious invariant; base/bitarray.jl:28",
    status := .proven, prop := ``BitArrayChunkCount, thm := some ``JuliaLean.Derived.Topic4.Group8.BitarrayBitArrayChunkCount_proven }
]
def entriesArith3 : List JuliaLean.Registry.Entry := [
  { id := "bitarray-bit-array-equality-agrees", juliaFile := "base/bitarray.jl", juliaFns := ["==@1206"],
    statement := "BitArray equality is true exactly when dimensions and logical bit sequences match, across arbitrary ranks.", source := "base/bitarray.jl:1206-1210",
    status := .proven, prop := ``Layer5.BitArrayEqualityAgrees, thm := some ``JuliaLean.Derived.Topic3.Group1.BitarrayBitArrayEqualityAgrees_proven }
]
def entriesArith4 : List JuliaLean.Registry.Entry := [
  { id := "bitarray-bit-vector-unary-minus-agrees", juliaFile := "base/bitarray.jl", juliaFns := ["-@1145"],
    statement := "Unary minus maps false to zero and true to negative one in the integer result array.", source := "obvious invariant; base/bitarray.jl:1145",
    status := .todo, prop := ``BitVectorUnaryMinusAgrees, thm := none,
    rprop := some ``BitVectorUnaryMinusAgreesReasonable,
    rweaken := some ``BitVectorUnaryMinusAgreesReasonable_weaken,
    rstatus := .proven,
    rthm := some ``JuliaLean.Derived.Topic5.Group2.BitVectorUnaryMinusAgreesReasonable_proven,
    notes := "Statement defect: false for List.replicate (2^64) false, whose modeled native length wraps to zero and allocates an empty output while the observation still requires 2^64 cells; Julia cannot construct this input, and xs.length \u2264 2^59 is a sufficient installed-allocation bound by root9UnaryMinusSupported." }
]
def entriesArith5 : List JuliaLean.Registry.Entry := [
  { id := "bitarray-div64-native-quotient",
    juliaFile := "base/bitarray.jl",
    juliaFns := ["_div64(l)"],
    statement := "For every primitive signed or unsigned integer value, the concrete Base shift instantiation of _div64 returns the mathematical floor quotient by 64.",
    source := "base/bitarray.jl:115; base/int.jl:604-612; doc/src/manual/mathematical-operations.md:88-101",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.bitarray.Models2Group11.Div64PrimitiveFloorQuotient,
    thm := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.Div64PrimitiveFloorQuotient_proven },
  { id := "bitarray-mod64-native-remainder",
    juliaFile := "base/bitarray.jl",
    juliaFns := ["_mod64(l)"],
    statement := "For every native signed Int, the concrete Base bitwise-and instantiation of _mod64 returns the nonnegative mathematical remainder modulo 64.",
    source := "base/bitarray.jl:116; base/int.jl:407; doc/src/manual/mathematical-operations.md:88-101",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.bitarray.Models2Group11.Mod64NativeEuclideanRemainder,
    thm := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.Mod64NativeEuclideanRemainder_proven },
  { id := "bitarray-blsr-native-lowest-bit",
    juliaFile := "base/bitarray.jl",
    juliaFns := ["_blsr(x)"],
    statement := "For every native signed Int, including zero and typemin, the concrete Base operator instantiation of _blsr clears exactly the least set bit of its 64-bit two's-complement pattern.",
    source := "base/bitarray.jl:117; base/int.jl:87,407; doc/src/manual/integers-and-floating-point-numbers.md:235-249",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.bitarray.Models2Group11.BlsrNativeClearsLeastSetBit,
    thm := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.BlsrNativeClearsLeastSetBit_proven },
  { id := "bitarray-blsr-subtraction-fault",
    juliaFile := "base/bitarray.jl",
    juliaFns := ["_blsr(x)"],
    statement := "For arbitrary selected subtraction and bitwise-and operators, subtraction failure or divergence propagates before the outer AND call and preserves the exact error and reached state.",
    source := "base/bitarray.jl:117; ordered evaluation and exception propagation invariant",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.bitarray.Models2Group11.BlsrSubtractionFaultPreserved,
    thm := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.BlsrSubtractionFaultPreserved_proven }
]
namespace Models1Group16

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable
open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable

def ConstantMapPrefixReasonable : Prop :=
  ∀ (D N : Nat) (s : Heap) (dest : BitArray D) (A : BitArray N) (value : Bool),
    ArrayInput dest → ArrayInput A → HeapInput s →
    Readable s dest → Readable s A →
    let result := (JuliaLean.base.bitarray.Models1Group16.bitMapConstant dest A value).run s
    MutationFrame s result.2 dest.chunks ∧
    if dest.len.val < A.len.val then
      result.1 = .error (.dimensionMismatch "length of destination must be >= length of collection") ∧
      result.2 = s
    else BangResult s dest
      (List.replicate A.len.val.toNat value ++ (bits s dest).drop A.len.val.toNat) result

theorem ConstantMapPrefixReasonable_weaken : ConstantMapPrefix → ConstantMapPrefixReasonable := by
  intro h D N s dest A value _ _ _ hd hA
  apply h D N s dest A value hd hA

private theorem constantMapFrameRefl (s : Heap) (chunks : Nat) : MutationFrame s s chunks :=
  ⟨rfl, rfl, fun _ _ _ => rfl⟩

theorem constantMapShortRun {D N : Nat} (s : Heap) (dest : BitArray D)
    (A : BitArray N) (value : Bool) (h : dest.len.val < A.len.val) :
    (JuliaLean.base.bitarray.Models1Group16.bitMapConstant dest A value).run s =
      (.error (.dimensionMismatch "length of destination must be >= length of collection"), s) := by
  have hc : A.len > dest.len := h
  simp only [JuliaLean.base.bitarray.Models1Group16.bitMapConstant,
    bitArrayMapBangConstant, JuliaLean.base.bitarray.Models1Group16.rankView, hc, ite_true]
  rfl

theorem constantMapEmptyResult {D N : Nat} (s : Heap) (dest : BitArray D)
    (A : BitArray N) (value : Bool) (hn : A.len = int 0) (hd : 0 ≤ dest.len.val) :
    let result := (JuliaLean.base.bitarray.Models1Group16.bitMapConstant dest A value).run s
    MutationFrame s result.2 dest.chunks ∧ BangResult s dest (bits s dest) result := by
  have hshort : ¬ A.len > dest.len := by
    change ¬ dest.len.val < A.len.val
    rw [hn]
    exact Int.not_lt.mpr hd
  have hz : A.len ≤ int 0 := hn ▸ Int.le_refl _
  have hr : (JuliaLean.base.bitarray.Models1Group16.bitMapConstant dest A value).run s =
      (.ok dest, s) := by
    simp only [JuliaLean.base.bitarray.Models1Group16.bitMapConstant,
      bitArrayMapBangConstant, JuliaLean.base.bitarray.Models1Group16.rankView,
      hshort, ite_false, fillChunks, hz, ite_true]
    rfl
  dsimp only
  rw [hr]
  exact ⟨constantMapFrameRefl s dest.chunks, rfl, rfl, id⟩

open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group1
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic2.Group4
open JuliaLean.base.bitarray.Models1Group15 (Dims)
open JuliaLean.Proofs.base.bitarray.Models1Group15 (DimensionProduct AcceptedNativeDimensions)

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
open JuliaLean.Derived.Topic9.Group5 (rc_checkedDims_run rc_int_val)

theorem constantMapMaskedBit (word mask : U64) (value : Bool) (bit : Nat) (hb : bit < 64) :
    packedBit (if value then or_int word mask else and_int word (not_int mask)) bit =
      if packedBit mask bit then value else packedBit word bit := by
  cases value <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, packedBit_or,
      scalar_packedBit_and, scalar_packedBit_not _ _ hb] <;>
    cases packedBit mask bit <;> simp

private theorem mapDimensionProduct (dims : List I64) (h : ∀ d ∈ dims, 0 ≤ d.val) :
    DimensionProduct dims = (((dims.map fun d => d.val.toNat).prod : Nat) : Int) := by
  induction dims with
  | nil => rfl
  | cons d ds ih =>
    simp only [DimensionProduct, List.map_cons, List.prod_cons, Int.natCast_mul]
    have htail := ih (fun x hx => h x (List.mem_cons_of_mem d hx))
    unfold DimensionProduct at htail
    rw [Int.toNat_of_nonneg (h d List.mem_cons_self), htail]

private theorem mapValidateDims (dims : List I64) (i : I64) (s : Heap)
    (h : ∀ d ∈ dims, 0 ≤ d.val) :
    ((forIn dims i (fun d j => do
      if d.val < 0 then
        throw (.argument s!"dimension size must be ≥ 0, got {d.val} for dimension {j.val}")
      pure (ForInStep.yield (j + int 1))) : BitMutationM I64)).run s =
      (.ok (dims.foldl (fun j _ => j + int 1) i), s) := by
  induction dims generalizing i with
  | nil => rfl
  | cons d ds ih =>
    have hd : ¬ d.val < 0 := Int.not_lt.mpr (h d List.mem_cons_self)
    simp only [List.forIn_cons, hd, ite_false, shape_run_bind, shape_run_pure, List.foldl_cons]
    exact ih _ (fun x hx => h x (List.mem_cons_of_mem d hx))

private theorem mapUndefRun {N : Nat} (s : Heap) (dims : List I64)
    (checked : List I64 → BitMutationM I64) (allocate : Nat → BitMutationM Nat)
    (n : I64) (k : Nat) (hk : k ≤ 9223372036854775807)
    (hd : ∀ d ∈ dims, 0 ≤ d.val) (hc : (checked dims).run s = (.ok n, s))
    (hn : numBitChunks n = int k)
    (ha : (allocate k).run s = (.ok s.arrays.length, shiftFreshHeap s (List.replicate k none))) :
    (BitArrayUndef (N := N) checked allocate dims).run s =
      (.ok ⟨s.arrays.length, n, dims⟩,
        shiftFreshHeap s ((List.replicate k none).set (k - 1) (some (u64 0)))) := by
  unfold BitArrayUndef
  rw [shape_run_bind, mapValidateDims dims (int 1) s hd]
  simp only [shape_run_bind, hc, hn, packedInt_val k hk, Int.toNat_natCast, ha]
  by_cases hp : 0 < k
  · have hw := shiftFreshSet s (List.replicate k none) (k - 1) (u64 0)
      (by simpa only [List.length_replicate] using hk)
      (by rw [List.length_replicate]; omega)
    rw [show k - 1 + 1 = k by omega] at hw
    simp only [show (k : Int) > 0 by omega, ite_true, shape_run_bind, hw, shape_run_pure]
  · have hz : k = 0 := by omega
    simp only [hz, Int.natCast_zero, Int.lt_irrefl, ite_false, shape_run_pure,
      List.replicate_zero, List.set_nil]

/-- A fresh map allocation uses the ranked shape and initializes its last word. -/
theorem mapSimilarRankedRun {N : Nat} (s : Heap) (A : BitArray N) (h : Readable s A) :
    (JuliaLean.base.bitarray.Models1Group16.similarRanked A).run s =
      (.ok (⟨s.arrays.length, A.len, bitArraySizeRanked A⟩ : BitArray N),
        shiftFreshHeap s (shiftFreshInitial A.len.val.toNat)) := by
  let n := A.len.val.toNat
  let dims := bitArraySizeRanked A
  have hn : A.len = int n := by
    dsimp only [n]
    rw [Int.toNat_of_nonneg h.2.1, rc_int_val]
  have hb : n ≤ 9223372036854775807 := by
    have hv := A.len.property
    change -9223372036854775808 ≤ A.len.val ∧ A.len.val ≤ 9223372036854775807 at hv
    dsimp only [n]
    omega
  have hprod : DimensionProduct dims = A.len.val := by
    calc
      DimensionProduct dims = (((dims.map fun d => d.val.toNat).prod : Nat) : Int) :=
        mapDimensionProduct dims h.2.2.2.2.1
      _ = (A.len.val.toNat : Int) :=
        congrArg (fun x : Nat => (x : Int)) h.2.2.2.2.2.2.1
      _ = A.len.val := Int.toNat_of_nonneg h.2.1
  let ranked : Dims N := ⟨dims, h.2.2.2.1⟩
  have hok : AcceptedNativeDimensions ranked := by
    refine ⟨h.2.2.2.2.1, ?_, ?_⟩
    · by_cases hr : N = 1
      · exact Or.inl (by omega)
      · exact Or.inr (h.2.2.2.2.2.1 hr)
    · rw [show ranked.val = dims from rfl, hprod]
      exact A.len.property.2
  have hc := rc_checkedDims_run ranked s
  have hchecked : Models1Group15.ReshapeDimensionsChecked ranked := Or.inr hok
  rw [if_pos hchecked, show ranked.val = dims from rfl, hprod, rc_int_val] at hc
  let k := wordCount n
  have hk : k ≤ 576460752303423488 := by dsimp only [k]; unfold wordCount; omega
  have hcount : numBitChunks A.len = int k := by rw [hn, shiftFreshNumChunks n hb]
  have ha := shiftFreshAllocate s k hk
  change (mutableAllocate (some (allocationSummary uint64Layout)) 0 (int k)).run s = _ at ha
  have hc' : (checkedDims (bitArraySizeRanked A) : BitMutationM I64).run s =
      (.ok A.len, s) := hc
  unfold JuliaLean.base.bitarray.Models1Group16.similarRanked similarBitArrayDimsTuple
    JuliaLean.base.bitarray.Models1Group16.allocate
  refine mapUndefRun (N := N) s dims
    (checkedDims (m := BitMutationM))
    (fun count => mutableAllocate (some (allocationSummary uint64Layout)) 0 (int count))
    A.len k (Nat.le_trans hk (by decide)) h.2.2.2.2.1 hc' hcount ha

private theorem mapFreshFillWords (s : Heap) (slots : List (Option U64)) (word : U64)
    (h : slots.length ≤ 9223372036854775807) :
    (JuliaLean.base.bitarray.Models1Group16.fillWords s.arrays.length word).run
      (shiftFreshHeap s slots) =
      (.ok (), shiftFreshHeap s (List.replicate slots.length (some word))) := by
  have hloop := shiftFreshWriteLoop s (List.range slots.length) slots (fun _ => word) h
    (fun i hi => List.mem_range.mp hi)
  rw [shiftFreshFoldConstant] at hloop
  have hf :
      (fillTyped (fun handle => do
        let axis ← JuliaLean.base.abstractarray.eachindexDense mutableLength
          (JuliaLean.base.range.unchecked_oneto (T := I64)) handle
        pure (intRange (int 1) axis.stop)) mutableSet s.arrays.length word).run
          (shiftFreshHeap s slots) =
        (.ok s.arrays.length, shiftFreshHeap s (List.replicate slots.length (some word))) := by
    simp only [fillTyped, JuliaLean.base.abstractarray.eachindexDense,
      shape_run_bind, shiftFreshLength, shape_run_pure, JuliaLean.base.range.unchecked_oneto,
      packedObserve_intRange slots.length h, List.forIn_map, hloop]
  by_cases hz : word = u64 0
  · subst word
    have hc : JuliaLean.base.int.convert .u64 (int 0) = .ok (u64 0) := rfl
    simp only [JuliaLean.base.bitarray.Models1Group16.fillWords, beq_self_eq_true, ite_true,
      fillBang, Bool.false_eq_true, ite_false, hc, pure_bind, shape_run_bind, hf, shape_run_pure]
  · simp only [JuliaLean.base.bitarray.Models1Group16.fillWords, beq_eq_false_iff_ne.mpr hz,
      Bool.false_eq_true, ite_false, fillBang, ite_true, pure_bind, shape_run_bind, hf, shape_run_pure]

private theorem mapTrueEncoding (n : Nat) (hp : 0 < n) (hn : n ≤ 9223372036854775807) :
    (List.replicate (wordCount n) (some u64Max)).set (wordCount n - 1)
        (some (and_int u64Max (maskEnd (int n)))) =
      (encodeBits (List.replicate n true)).map some := by
  have hk : 0 < wordCount n := by unfold wordCount; omega
  apply List.ext_getElem
  · simp only [List.length_set, List.length_replicate, List.length_map, packedEncoded_length]
  · intro j hj _
    have hjk : j < wordCount n := by simpa only [List.length_set, List.length_replicate] using hj
    rw [List.getElem_eq_getD (fallback := none), shiftFreshGetSet _ _ _ _
      (by rw [List.length_replicate]; omega)]
    simp only [List.getElem_map, packedPrefix_eq_encode, List.getElem_range]
    by_cases he : wordCount n - 1 = j
    · rw [if_pos he, ← he]
      congr 1
      apply packedBit_ext
      intro b hb
      rw [scalar_packedBit_and, packedBit_max, decide_eq_true hb, Bool.true_and,
        packedMask_last_bit n b hp hn, packedWord_bit _ _ _ hb]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> simp_all
    · rw [if_neg he, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hjk]
      simp only [Option.getD_some]
      congr 1
      apply packedBit_ext
      intro b hb
      have hidx : j * 64 + b < n := by unfold wordCount at hjk he; omega
      rw [packedBit_max, decide_eq_true hb, packedWord_bit _ _ _ hb]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hidx, ite_true,
        Option.getD_some, List.length_replicate]

private theorem mapConstantFreshRun {N : Nat} (s : Heap) (A : BitArray N) (h : Readable s A)
    (x : Bool) :
    ((if x then JuliaLean.base.bitarray.Models1Group16.mapOne A
      else JuliaLean.base.bitarray.Models1Group16.mapZero A).run s) =
      (.ok (⟨s.arrays.length, A.len, bitArraySizeRanked A⟩ : BitArray N),
        shiftFreshHeap s ((encodeBits (List.replicate A.len.val.toNat x)).map some)) := by
  let n := A.len.val.toNat
  let k := wordCount n
  let slots := shiftFreshInitial n
  let B : BitArray N := ⟨s.arrays.length, A.len, bitArraySizeRanked A⟩
  have hn : A.len = int n := by
    dsimp only [n]
    rw [Int.toNat_of_nonneg h.2.1, rc_int_val]
  have hb : n ≤ 9223372036854775807 := by
    have hv := A.len.property
    change -9223372036854775808 ≤ A.len.val ∧ A.len.val ≤ 9223372036854775807 at hv
    dsimp only [n]
    omega
  have hsize : slots.length = k := shiftFreshInitialLength n
  have ha := mapSimilarRankedRun s A h
  change _ = (Except.ok B, shiftFreshHeap s slots) at ha
  by_cases hz : n = 0
  · have he : (A.len == int 0) = true := by rw [hn, hz]; rfl
    have hempty : slots = [] := by simp [slots, hz, shiftFreshInitial, wordCount]
    cases x <;>
      simp only [Bool.false_eq_true, ite_true, ite_false,
        JuliaLean.base.bitarray.Models1Group16.mapZero,
        JuliaLean.base.bitarray.Models1Group16.mapOne,
        JuliaLean.base.bitarray.Models1Group16.fillBoolForMap,
        bitArrayMapZero, bitArrayMapOne, fillBitArray, shape_run_bind, ha, shape_run_pure,
        JuliaLean.base.number.convertSame, B, he, hempty, show A.len.val.toNat = 0 from hz] <;> rfl
  · have he : (A.len == int 0) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro he
      apply hz
      exact congrArg (fun v : I64 => v.val.toNat) he
    cases x
    · have hf := mapFreshFillWords s slots (u64 0) (by rw [hsize]; unfold k wordCount; omega)
      rw [hsize, shiftFreshZeroSlots n] at hf
      simp only [Bool.false_eq_true, Bool.not_false, ite_false, ite_true,
        JuliaLean.base.bitarray.Models1Group16.mapZero, bitArrayMapZero, shape_run_bind,
        ha, fillBitArray, shape_run_pure, B, he, hf]
      rfl
    · let full := List.replicate k (some u64Max)
      have hf := mapFreshFillWords s slots u64Max (by rw [hsize]; unfold k wordCount; omega)
      rw [hsize] at hf
      change _ = (Except.ok (), shiftFreshHeap s full) at hf
      have hfull : full.length = k := List.length_replicate
      have hpos : 0 < k := by unfold k wordCount; omega
      have hlen := shiftFreshLength s full
      rw [hfull] at hlen
      have hread := shiftFreshRead s full (k - 1) u64Max
        (by rw [hfull]; unfold k wordCount; omega) (by rw [hfull]; omega)
        (by simp only [full, List.getElem?_replicate, show k - 1 < k by omega, ite_true])
      have hwrite := shiftFreshSet s full (k - 1) (and_int u64Max (maskEnd (int n)))
        (by rw [hfull]; unfold k wordCount; omega) (by rw [hfull]; omega)
      rw [show k - 1 + 1 = k by omega] at hread hwrite
      have hmask : maskEnd A.len = maskEnd (int n) := congrArg maskEnd hn
      rw [mapTrueEncoding n (by omega) hb, ← hmask] at hwrite
      simp only [ite_true, ite_false, Bool.false_eq_true, Bool.not_true,
        JuliaLean.base.bitarray.Models1Group16.mapOne, bitArrayMapOne,
        JuliaLean.base.bitarray.Models1Group16.fillBoolForMap, JuliaLean.base.number.convertSame,
        shape_run_bind, ha, B, he, hf, hlen, hread, bitArrayLength, maskEndArray,
        hwrite, shape_run_pure]
      rfl

private theorem mapBitValues {N : Nat} (s : Heap) (B : BitArray N) :
    bits s B = bitValues s B := by
  unfold bits bitValues
  apply List.map_congr_left
  intro i _
  unfold bitAt JuliaLean.Proofs.base.bitarray.bitAt
  have zeroBit : decide ((u64 0).val.toNat / 2 ^ (i % 64) % 2 = 1) = false := by
    change decide (0 / 2 ^ (i % 64) % 2 = 1) = false
    simp
  cases ho : (s.contents B.chunks)[i / 64]? with
  | none => exact zeroBit
  | some o =>
    cases o with
    | none => exact zeroBit
    | some w =>
      simp only [Option.getD_some, Option.map_some]
      rw [scalar_mask_test_ofNat _ _ (Nat.mod_lt _ (by decide))]
      exact Nat.testBit_eq_decide_div_mod_eq.symm

private theorem mapFreshPackedResult {N : Nat} (s : Heap) (A : BitArray N) (xs : List Bool)
    (h : Readable s A) (hlen : xs.length = A.len.val.toNat) :
    let B : BitArray N := ⟨s.arrays.length, A.len, bitArraySizeRanked A⟩
    let out := shiftFreshHeap s ((encodeBits xs).map some)
    NewArrayResult s A xs (.ok B, out) ∧ Packed out B := by
  let slots := (encodeBits xs).map some
  let out := shiftFreshHeap s slots
  let B : BitArray N := ⟨s.arrays.length, A.len, bitArraySizeRanked A⟩
  have hd : bitArraySizeRanked B = bitArraySizeRanked A := by
    by_cases hr : N = 1 <;> simp only [bitArraySizeRanked, hr, ite_true, ite_false, B]
  have hb : A.len = int xs.length := by rw [hlen, Int.toNat_of_nonneg h.2.1, rc_int_val]
  have hn : xs.length ≤ 9223372036854775807 := by
    have hv := A.len.property
    change -9223372036854775808 ≤ A.len.val ∧ A.len.val ≤ 9223372036854775807 at hv
    omega
  have hs : slots.length = wordCount xs.length := by simp only [slots, List.length_map, packedEncoded_length]
  have hcap : slots.length < 2 ^ 60 := by rw [hs]; unfold wordCount; omega
  have hc : out.contents B.chunks = slots := shiftFreshContents s slots (by omega)
  have hch : slots.length = (B.len.val.toNat + 63) / 64 := by
    rw [hs, show B.len = A.len from rfl, ← hlen]
    rfl
  have hvalid : out.validVector B.chunks := by
    change out.validVector s.arrays.length
    simp only [out, MutableMemory.validVector, shiftFreshHeader, shiftFreshMemory,
      show one.val = 1 from rfl, packedInt_val slots.length (by omega)]
    omega
  have hread : Readable out B := by
    refine ⟨hvalid, h.2.1, h.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hd]; exact h.2.2.2.1
    · rw [hd]; exact h.2.2.2.2.1
    · rw [hd]; exact h.2.2.2.2.2.1
    · rw [hd]; exact h.2.2.2.2.2.2.1
    · rw [hc, hch]; exact Nat.le_refl _
    · rw [hc]
      rintro cell hcell
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hcell
      rfl
    · intro mem hm
      change mem ∈ s.memories ++ [slots] at hm
      rcases List.mem_append.mp hm with hm | hm
      · exact h.2.2.2.2.2.2.2.2.2 mem hm
      · simpa only [List.mem_singleton.mp hm] using hcap
  have hv : bits out B = xs := by
    rw [mapBitValues]
    exact scalar_bitValues_contents out B xs hn hb hc
  have hf : PreservesExisting s out := by
    simp [PreservesExisting, out, shiftFreshHeap]
  refine ⟨⟨hf, List.getElem?_eq_none (Nat.le_refl _), rfl, hd, hv, hread⟩,
    hread, (by rw [hc, hch]), ?_⟩
  intro w hlast hmod
  have hrem : xs.length % 64 ≠ 0 := by
    simpa only [B, hlen] using hmod
  have hpos : 0 < xs.length := by omega
  rw [hc, scalar_encoded_last_some xs hpos] at hlast
  cases hlast
  let value := (packedPrefix xs (wordCount xs.length - 1) 64).val.toNat
  have he : value % 2 ^ (xs.length % 64) = value := by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : b < xs.length % 64
    · simp [hi]
    · have hz : value.testBit b = false := by
        change packedBit _ b = false
        by_cases hb : b < 64
        · rw [packedWord_bit _ _ _ hb, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by unfold wordCount; omega)]
          rfl
        · exact dequePackedBitHigh _ _ (by omega)
      simp [hi, hz]
  have hm := Nat.mod_lt value (Nat.two_pow_pos (xs.length % 64))
  rw [he] at hm
  simpa only [B, value, hlen] using hm

theorem MapZeroContract_proven : MapZeroContract := by
  intro N s A h
  dsimp only
  rw [show (JuliaLean.base.bitarray.Models1Group16.mapZero A).run s = _ from
    mapConstantFreshRun s A h false]
  exact mapFreshPackedResult s A (List.replicate A.len.val.toNat false) h List.length_replicate

theorem MapOneContract_proven : MapOneContract := by
  intro N s A h
  dsimp only
  rw [show (JuliaLean.base.bitarray.Models1Group16.mapOne A).run s = _ from
    mapConstantFreshRun s A h true]
  exact mapFreshPackedResult s A (List.replicate A.len.val.toNat true) h List.length_replicate

open JuliaLean.Proofs.base.array (VecAt validVector_vecAt vwGet_run vwWindow_length mutableLength_run)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem mapCopySourceWord (s : Heap) (a mem : Nat) (off size : I64)
    (old fresh : List (Option U64)) (h : VecAt s a mem off size old)
    (j : Nat) (hj : j < (s.contents a).length)
    (hn : j + 1 ≤ 9223372036854775807)
    (word : U64) (hw : (s.contents a)[j]? = some (some word)) :
    (mutableGet a (int ((j + 1 : Nat) : Int))).run (shiftFreshHeap s fresh) =
      (.ok word, shiftFreshHeap s fresh) := by
  obtain ⟨ha, hm, hoff, hsize, hfit, hcap⟩ := h
  have haf : (shiftFreshHeap s fresh).arrays[a]? = some (⟨(mem, off), size⟩ : MutableVector) := by
    change (s.arrays ++ [_])[a]? = _
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).choose]
    exact ha
  have hmf : (shiftFreshHeap s fresh).memories[mem]? = some old := by
    change (s.memories ++ [fresh])[mem]? = _
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hm).choose]
    exact hm
  have h : VecAt s a mem off size old := ⟨ha, hm, hoff, hsize, hfit, hcap⟩
  have hf : VecAt (shiftFreshHeap s fresh) a mem off size old :=
    ⟨haf, hmf, hoff, hsize, hfit, hcap⟩
  have hval := packedInt_val (j + 1) hn
  have hlen : (s.contents a).length = size.val.toNat := by rw [h.contents, vwWindow_length h]
  have hpos : 0 ≤ size.val := h.2.2.2.1
  have hjv : 1 ≤ (int ((j + 1 : Nat) : Int)).val ∧ (int ((j + 1 : Nat) : Int)).val ≤ size.val := by
    rw [hval]
    have hb : j + 1 ≤ size.val.toNat := by rw [← hlen]; exact hj
    constructor
    · exact Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le j))
    · have hle : (↑(j + 1 : Nat) : Int) ≤ (↑size.val.toNat : Int) := Int.ofNat_le.mpr hb
      rwa [Int.toNat_of_nonneg hpos] at hle
  have hr := vwGet_run (shiftFreshHeap s fresh) a mem off size old hf
    (int ((j + 1 : Nat) : Int)) hjv
  have hindex : ((int ((j + 1 : Nat) : Int)).val - 1).toNat = j := by
    rw [hval, Int.natCast_add]
    simp
  have hword : (JuliaLean.Proofs.base.array.vwWindow old off size)[((int ((j + 1 : Nat) : Int)).val - 1).toNat]? =
      some (some word) := by
    rw [← h.contents, hindex]
    exact hw
  rw [hword] at hr
  exact hr

private theorem mapWindowWord {N : Nat} (s : Heap) (A : BitArray N) (h : Readable s A)
    (j : Nat) (hj : j < (s.contents A.chunks).length) :
    ∃ w : U64, (s.contents A.chunks)[j]? = some (some w) := by
  have hi := h.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem hj)
  rw [List.getElem?_eq_getElem hj]
  cases hw : (s.contents A.chunks)[j] with
  | none => rw [hw] at hi; contradiction
  | some w => exact ⟨w, rfl⟩

private theorem mapCopyPrefixRun {N : Nat} (s : Heap) (A B : BitArray N) (h : Readable s A)
    (fresh : List (Option U64)) (hd : B.chunks = s.arrays.length) (hl : B.len = A.len)
    (hs : fresh.length = wordCount A.len.val.toNat) :
    (bitArrayCopyto B A).run (shiftFreshHeap s fresh) =
      (.ok B, shiftFreshHeap s ((s.contents A.chunks).take fresh.length)) := by
  let k := fresh.length
  let source := s.contents A.chunks
  have hk : k ≤ source.length := by
    change fresh.length ≤ (s.contents A.chunks).length
    rw [hs]
    exact h.2.2.2.2.2.2.2.1
  obtain ⟨mem, off, size, old, hv⟩ := validVector_vecAt h.1
  have hsize : source.length = size.val.toNat := by
    change (s.contents A.chunks).length = size.val.toNat
    rw [hv.contents, vwWindow_length hv]
  have hn := size.property.2
  change size.val ≤ 9223372036854775807 at hn
  have hkb : k ≤ 9223372036854775807 := by omega
  have hmin : (if int k < size then int k else size) = int k := by
    split
    · rfl
    · rename_i hnot
      change ¬ (int k).val < size.val at hnot
      apply Subtype.ext
      rw [packedInt_val k hkb] at hnot ⊢
      have hpos := hv.2.2.2.1
      omega
  have hsrc := mutableLength_run (shiftFreshHeap s fresh) A.chunks ⟨(mem, off), size⟩
    (by simpa only [shiftFreshHeap, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv.1).choose] using hv.1)
  have hdst := shiftFreshLength s fresh
  let value := fun j : Nat => ((source[j]?.getD none).getD (u64 0))
  have hread (slots : List (Option U64)) (j : Nat) (hj : j < k) :
      (mutableGet A.chunks (int ((j + 1 : Nat) : Int))).run (shiftFreshHeap s slots) =
        (.ok (value j), shiftFreshHeap s slots) := by
    have hj' : j < (s.contents A.chunks).length := Nat.lt_of_lt_of_le hj hk
    obtain ⟨w, hw⟩ := mapWindowWord s A h j hj'
    have hr := mapCopySourceWord s A.chunks mem off size old slots hv j hj' (by omega) w hw
    simpa only [value, source, hw, Option.getD_some] using hr
  have hshort : ¬ A.len > A.len := Int.lt_irrefl _
  have hsrc' : (mutableLength A.chunks).run (shiftFreshHeap s fresh) =
      (.ok size, shiftFreshHeap s fresh) := hsrc
  have hmin' : (if int fresh.length < size then int fresh.length else size) = int k := hmin
  simp only [bitArrayCopyto, hl, hshort, ite_false, shape_run_bind, hd, hdst, hsrc', hmin']
  by_cases hz : k = 0
  · have hk0 : fresh.length = 0 := hz
    simp only [hz, beq_self_eq_true, ite_true, shape_run_pure, List.take_zero]
    simp only [List.length_eq_zero_iff.mp hk0, List.length_nil, List.take_zero,
      Int.natCast_zero, beq_self_eq_true, ite_true, shape_run_pure]
  · have hp : 0 < k := by omega
    have hne : (int k == int 0) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro he
      have hval := congrArg Subtype.val he
      rw [packedInt_val k hkb] at hval
      change (k : Int) = 0 at hval
      omega
    have hsub : int k - int 1 = int ((k - 1 : Nat) : Int) := by
      rw [dequeIntSub]
      apply congrArg int
      omega
    let indices := List.range (k - 1)
    let stage := indices.foldl (fun slots j => slots.set j (some (value j))) fresh
    have hstage : stage.length = k := shiftFreshFoldLength indices fresh _
    have hloop := dequeForInFold
      (fun j : Nat => do
        let w ← mutableGet A.chunks (int ((j + 1 : Nat) : Int))
        mutableSet s.arrays.length w (int ((j + 1 : Nat) : Int)))
      (fun slots j => slots.set j (some (value j))) (shiftFreshHeap s)
      (fun slots => slots.length = k) indices
      (by
        intro slots hlen j hj
        have hi : j < k - 1 := List.mem_range.mp hj
        simp only [shape_run_bind, hread slots j (by omega)]
        exact shiftFreshSet s slots j _ (by omega) (by omega))
      (by intro slots hlen _ _; rwa [List.length_set]) fresh rfl
    have hreadLast := hread stage (k - 1) (by omega)
    have hwriteLast := shiftFreshSet s stage (k - 1) (value (k - 1)) (by omega) (by omega)
    rw [show k - 1 + 1 = k by omega] at hreadLast hwriteLast
    have hout : stage.set (k - 1) (some (value (k - 1))) = source.take k := by
      have hfull : List.range k = indices ++ [k - 1] := by
        change List.range k = List.range (k - 1) ++ [k - 1]
        exact (congrArg List.range (show k = k - 1 + 1 by omega)).trans List.range_succ
      rw [← show (List.range k).foldl (fun slots j => slots.set j (some (value j))) fresh =
        stage.set (k - 1) (some (value (k - 1))) by rw [hfull, List.foldl_append]; rfl]
      rw [shiftFreshFoldAll]
      apply List.ext_getElem
      · simp only [List.length_map, List.length_range, List.length_take, Nat.min_eq_left hk]
        rfl
      · intro j _ hj
        have hlt : j < k := by simpa only [List.length_take, Nat.min_eq_left hk] using hj
        have hs : j < source.length := by omega
        obtain ⟨w, hw⟩ := mapWindowWord s A h j hs
        have hcell : source[j] = some w := by
          rw [List.getElem?_eq_getElem hs] at hw
          exact Option.some.inj hw
        simp only [List.getElem_map, List.getElem_range, List.getElem_take, value,
          show source[j]? = some (some w) from hw, hcell, Option.getD_some]
    rw [hout] at hwriteLast
    have hloop' : (forIn (List.range (k - 1)) PUnit.unit (fun j _ => do
        let w ← mutableGet A.chunks (int ((j + 1 : Nat) : Int))
        mutableSet s.arrays.length w (int ((j + 1 : Nat) : Int))
        pure (ForInStep.yield PUnit.unit))).run (shiftFreshHeap s fresh) =
      (.ok PUnit.unit, shiftFreshHeap s stage) := by
      simpa only [bind_assoc, indices, stage] using hloop
    simp only [hne, Bool.false_eq_true, ite_false, hsub, packedObserve_intRange (k - 1) (by omega),
      List.forIn_map, shape_run_bind, hloop', beq_self_eq_true, ite_true, hreadLast, hwriteLast,
      shape_run_pure]
    rfl

theorem MapIdentityContract_proven : MapIdentityContract := by
  intro N s A h
  dsimp only
  let B : BitArray N := ⟨s.arrays.length, A.len, bitArraySizeRanked A⟩
  let k := wordCount A.len.val.toNat
  let slots := (s.contents A.chunks).take k
  let out := shiftFreshHeap s slots
  have hs : k ≤ (s.contents A.chunks).length := h.2.2.2.2.2.2.2.1
  have hk : k ≤ 9223372036854775807 := by
    have hlen := A.len.property.2
    change A.len.val ≤ 9223372036854775807 at hlen
    unfold k wordCount
    omega
  have hcap : k < 2 ^ 60 := by
    have hlen := A.len.property.2
    change A.len.val ≤ 9223372036854775807 at hlen
    unfold k wordCount
    omega
  have hsl : slots.length = k := by simp only [slots, List.length_take, Nat.min_eq_left hs]
  have hf : PreservesExisting s out := by simp [PreservesExisting, out, shiftFreshHeap]
  have hc : out.contents B.chunks = slots := shiftFreshContents s slots (by omega)
  have hd : bitArraySizeRanked B = bitArraySizeRanked A := by
    by_cases hr : N = 1 <;> simp only [bitArraySizeRanked, hr, ite_true, ite_false, B]
  have hvalid : out.validVector B.chunks := by
    change out.validVector s.arrays.length
    simp only [out, MutableMemory.validVector, shiftFreshHeader, shiftFreshMemory,
      show one.val = 1 from rfl, packedInt_val slots.length (by omega)]
    omega
  have hread : Readable out B := by
    refine ⟨hvalid, h.2.1, h.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hd]; exact h.2.2.2.1
    · rw [hd]; exact h.2.2.2.2.1
    · rw [hd]; exact h.2.2.2.2.2.1
    · rw [hd]; exact h.2.2.2.2.2.2.1
    · rw [hc, hsl]; exact Nat.le_refl _
    · rw [hc]
      intro cell he
      exact h.2.2.2.2.2.2.2.2.1 cell (List.mem_of_mem_take he)
    · intro mem hm
      change mem ∈ s.memories ++ [slots] at hm
      rcases List.mem_append.mp hm with hm | hm
      · exact h.2.2.2.2.2.2.2.2.2 mem hm
      · have he := List.mem_singleton.mp hm
        simpa only [he, hsl] using hcap
  have hbits : bits out B = bits s A := by
    unfold bits
    apply List.map_congr_left
    intro j hj
    have hjb : j < A.len.val.toNat := List.mem_range.mp hj
    have hjk : j / 64 < k := by unfold k wordCount; omega
    unfold bitAt
    rw [hc, List.getElem?_take_of_lt hjk]
  have ha := mapSimilarRankedRun s A h
  have hr := mapCopyPrefixRun s A B h (shiftFreshInitial A.len.val.toNat) rfl rfl
    (shiftFreshInitialLength _)
  rw [shiftFreshInitialLength] at hr
  unfold JuliaLean.base.bitarray.Models1Group16.mapIdentity bitArrayMapIdentity
    JuliaLean.base.bitarray.Models1Group16.copyRanked JuliaLean.base.abstractarray.copyArray
    JuliaLean.base.abstractarray.copyMutableArray
  have hrun : ((do
      let dest ← JuliaLean.base.bitarray.Models1Group16.similarRanked A
      bitArrayCopyto dest A) : BitMutationM (BitArray N)).run s = (.ok B, out) := by
    simp only [shape_run_bind, ha]
    exact hr
  rw [hrun]
  refine ⟨⟨hf, List.getElem?_eq_none (Nat.le_refl _), rfl, hd, hbits, hread⟩,
    fun hp => ⟨hread, (by rw [hc, hsl]; rfl), ?_⟩⟩
  intro w hw hmod
  have hsame : slots = s.contents A.chunks := by
    have hlen : (s.contents A.chunks).length = k := hp.2.1
    simp only [slots, ← hlen, List.take_length]
  rw [hc, hsame] at hw
  exact hp.2.2 w hw hmod

open JuliaLean.Proofs.base.array (ival_add vwSet_run vwWindow vwWindow_set)

private theorem constantMapSetFrame (s : Heap) (a mem : Nat) (off size : I64)
    (slots : List (Option U64)) (h : VecAt s a mem off size slots)
    (j : Nat) (hj : j < size.val.toNat) (word : U64) :
    let pos := (off.val - 1).toNat + j
    MutationFrame s { s with memories := s.memories.set mem (slots.set pos (some word)) } a := by
  intro pos
  refine ⟨rfl, List.length_set, ?_⟩
  intro m cell hout
  by_cases hm : m = mem
  · subst m
    have hmem := h.2.1
    have hoff := h.2.2.1
    have hne : cell ≠ pos := by
      intro he
      apply hout
      refine ⟨⟨(mem, off), size⟩, h.1, rfl, ?_, ?_⟩
      · change off.val - 1 ≤ (cell : Int)
        change cell = (off.val - 1).toNat + j at he
        omega
      · change (cell : Int) < off.val - 1 + size.val
        change cell = (off.val - 1).toNat + j at he
        omega
    simp only [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hmem).choose,
      hmem, Option.getD_some]
    exact List.getElem?_set_ne (Ne.symm hne)
  · simp only [List.getElem?_set_ne (Ne.symm hm)]

private theorem constantMapFrameTrans {s mid out : Heap} {a : Nat}
    (h₁ : MutationFrame s mid a) (h₂ : MutationFrame mid out a) :
    MutationFrame s out a := by
  refine ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, ?_⟩
  intro m cell hnot
  have hm : ¬ InChunkWindow mid a m cell := by
    simpa only [InChunkWindow, h₁.1] using hnot
  exact (h₂.2.2 m cell hm).trans (h₁.2.2 m cell hnot)

private theorem constantMapWrite (s : Heap) (a mem : Nat) (off size : I64)
    (slots : List (Option U64)) (h : VecAt s a mem off size slots)
    (j : Nat) (hj : j < size.val.toNat) (word : U64) :
    ∃ out : Heap,
      (mutableSet a word (int ((j + 1 : Nat) : Int))).run s = (.ok (), out) ∧
      (∃ next, VecAt out a mem off size next) ∧
      out.contents a = (s.contents a).set j (some word) ∧ MutationFrame s out a ∧
      ∀ m : Nat, (out.memories[m]?).map List.length = (s.memories[m]?).map List.length := by
  let i := int ((j + 1 : Nat) : Int)
  have hn := size.property.2
  change size.val ≤ 9223372036854775807 at hn
  have hi : i.val = (j : Int) + 1 := by
    rw [show i = int ((j + 1 : Nat) : Int) from rfl, packedInt_val _ (by omega)]
    rfl
  have hir : 1 ≤ i.val ∧ i.val ≤ size.val := by omega
  have hp : (off.val - 1 + i.val - 1).toNat = (off.val - 1).toNat + j := by
    have hoff := h.2.2.1
    omega
  let out : Heap :=
    { s with memories := s.memories.set mem (slots.set ((off.val - 1).toNat + j) (some word)) }
  have ho : VecAt out a mem off size (slots.set ((off.val - 1).toNat + j) (some word)) :=
    h.set ((off.val - 1).toNat + j) (some word)
  have hr := vwSet_run s a mem off size slots h i hir word
  rw [hp] at hr
  have hshape := (JuliaLean.Derived.Topic9.Group5.sp_mutableSet_frame s a word i).1
  rw [hr] at hshape
  refine ⟨out, hr, ⟨_, ho⟩, ?_, constantMapSetFrame s a mem off size slots h j hj word, hshape.2.2⟩
  have hindex : (i.val - 1).toNat = j := by rw [hi]; simp
  calc
    out.contents a = vwWindow (slots.set ((off.val - 1).toNat + j) (some word)) off size :=
      ho.contents
    _ = vwWindow (slots.set (off.val - 1 + i.val - 1).toNat (some word)) off size := by rw [hp]
    _ = (s.contents a).set j (some word) := by
      rw [vwWindow_set _ _ _ _ _ h.2.2.1 hir.1, hindex, ← h.contents]

private theorem constantMapWriteLoop (a mem : Nat) (off size : I64) (word : U64)
    (indices : List Nat) (hidx : ∀ j ∈ indices, j < size.val.toNat) :
    ∀ (s : Heap) (slots : List (Option U64)), VecAt s a mem off size slots →
    ∃ out : Heap,
      (forIn indices PUnit.unit (fun j _ => do
        mutableSet a word (int ((j + 1 : Nat) : Int))
        pure (ForInStep.yield PUnit.unit))).run s = (.ok PUnit.unit, out) ∧
      (∃ next, VecAt out a mem off size next) ∧
      out.contents a = indices.foldl (fun ws j => ws.set j (some word)) (s.contents a) ∧
      MutationFrame s out a ∧
      ∀ m : Nat, (out.memories[m]?).map List.length = (s.memories[m]?).map List.length := by
  induction indices with
  | nil =>
    intro s slots h
    exact ⟨s, rfl, ⟨slots, h⟩, rfl, constantMapFrameRefl s a, fun _ => rfl⟩
  | cons j js ih =>
    intro s slots h
    obtain ⟨mid, hr, ⟨cells, hm⟩, hc, hf, hmem⟩ :=
      constantMapWrite s a mem off size slots h j (hidx j List.mem_cons_self) word
    obtain ⟨out, ht, hv, hs, hft, hmem'⟩ :=
      ih (fun k hk => hidx k (List.mem_cons_of_mem j hk)) mid cells hm
    refine ⟨out, ?_, hv, ?_, constantMapFrameTrans hf hft,
      fun m => (hmem' m).trans (hmem m)⟩
    · simp only [List.forIn_cons, shape_run_bind, hr, shape_run_pure, ht]
    · rw [List.foldl_cons, hs, hc]

private theorem constantMapRead (s : Heap) (a mem : Nat) (off size : I64)
    (slots : List (Option U64)) (h : VecAt s a mem off size slots)
    (j : Nat) (hj : j < size.val.toNat) (word : U64)
    (hw : (s.contents a)[j]? = some (some word)) :
    (mutableGet a (int ((j + 1 : Nat) : Int))).run s = (.ok word, s) := by
  have hsize := size.property.2
  change size.val ≤ 9223372036854775807 at hsize
  have hv := packedInt_val (j + 1) (by omega)
  have hb : 1 ≤ (int ((j + 1 : Nat) : Int)).val ∧
      (int ((j + 1 : Nat) : Int)).val ≤ size.val := by rw [hv]; omega
  have hr := vwGet_run s a mem off size slots h _ hb
  have hi : ((int ((j + 1 : Nat) : Int)).val - 1).toNat = j := by rw [hv]; omega
  rw [← h.contents, hi, hw] at hr
  exact hr

private def constantMapWord (word mask : U64) (value : Bool) : U64 :=
  if value then or_int word mask else and_int word (not_int mask)

private theorem constantMapOneWord (a : Nat) (value : Bool) (n : I64) (s : Heap)
    (k : Nat) (hk : k = 1) (hn : ¬ n ≤ int 0)
    (hi : getChunksId (int 1 + n - int 1) = (int k, mod64 (n - int 1)))
    (word : U64) (hr : (mutableGet a (int 1)).run s = (.ok word, s))
    (out : Heap)
    (hw : (mutableSet a
      (constantMapWord word (not_int (shl_int u64Max (mod64 (n - int 1) + int 1))) value)
      (int 1)).run s = (.ok (), out)) :
    (fillChunks a value (int 1) n).run s = (.ok (), out) := by
  subst k
  have hinterior : intRange (int 1 + int 1) (int 1 - int 1) = [] := rfl
  have hmask (mask : U64) : and_int u64Max mask = mask := by
    apply packedBit_ext
    intro j hj
    rw [scalar_packedBit_and, packedBit_max, decide_eq_true hj, Bool.true_and]
  cases value <;>
    simp only [constantMapWord, Bool.false_eq_true, ite_false, ite_true] at hw ⊢ <;>
    simp only [fillChunks, hn, ite_false, hi, Int.natCast_one,
      show getChunksId (int 1) = (int 1, int 0) from rfl,
      show shl_int u64Max (int 0) = u64Max from rfl, beq_self_eq_true,
      hmask, Bool.false_eq_true, ite_true, shape_run_bind, hr, hw, hinterior,
      List.forIn_nil, shape_run_pure, show ¬ int 1 > int 1 from Int.lt_irrefl _]

private theorem constantMapManyWords (a : Nat) (value : Bool) (n : I64) (s : Heap)
    (k : I64) (hk : int 1 < k) (hne : (k == int 1) = false) (hn : ¬ n ≤ int 0)
    (hi : getChunksId (int 1 + n - int 1) = (k, mod64 (n - int 1)))
    (first last : U64) (mid middle out : Heap)
    (hr : (mutableGet a (int 1)).run s = (.ok first, s))
    (hw : (mutableSet a (if value then u64Max else u64 0) (int 1)).run s = (.ok (), mid))
    (hl : (forIn (intRange (int 1 + int 1) (k - int 1)) PUnit.unit (fun j _ => do
      mutableSet a (if value then u64Max else u64 0) j
      pure (ForInStep.yield PUnit.unit))).run mid = (.ok PUnit.unit, middle))
    (hrlast : (mutableGet a k).run middle = (.ok last, middle))
    (hwlast : (mutableSet a
      (constantMapWord last (not_int (shl_int u64Max (mod64 (n - int 1) + int 1))) value)
      k).run middle = (.ok (), out)) :
    (fillChunks a value (int 1) n).run s = (.ok (), out) := by
  have hfull : constantMapWord first u64Max value = (if value then u64Max else u64 0) := by
    apply packedBit_ext
    intro j hj
    rw [constantMapWord, constantMapMaskedBit _ _ _ _ hj, packedBit_max, decide_eq_true hj]
    cases value <;> simp only [ite_true, ite_false, Bool.false_eq_true,
      packedBit_zero, packedBit_max, decide_eq_true hj]
  rw [← hfull] at hw
  unfold fillChunks
  simp only [hn, ite_false, hi, show getChunksId (int 1) = (int 1, int 0) from rfl,
    show shl_int u64Max (int 0) = u64Max from rfl, hne, Bool.false_eq_true, hk, ite_true]
  cases value <;>
    simp only [constantMapWord, Bool.false_eq_true, ite_false, ite_true] at hw hl hwlast <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, shape_run_bind, hr, hw, hl, hrlast, hwlast]

private theorem constantMapEndMask (n : Nat) (hp : 0 < n) (hn : n ≤ 9223372036854775807) :
    not_int (shl_int u64Max (mod64 (int n - int 1) + int 1)) = maskEnd (int n) := by
  have hi := scalar_chunks_nat (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at hi
  have hmod : mod64 (int n - int 1) = int ((n - 1) % 64 : Nat) := by
    change (getChunksId (int n)).2 = _
    rw [hi]
  rw [hmod]
  apply packedBit_ext
  intro j hj
  have hz : (n - 1) % 64 + 1 ≤ 64 := by omega
  have he : (int (((n - 1) % 64 : Nat) : Int) + int 1) =
      int ((((n - 1) % 64 + 1 : Nat)) : Int) := by rw [packedInt_add, Int.natCast_add]; rfl
  rw [he, scalar_packedBit_not _ _ hj,
    rangeSingleHighMaskBit _ _ hz hj, packedMask_last_bit n j hp hn]
  have hcmp : ((n - 1) % 64 + 1 ≤ j) ↔ ¬ (wordCount n - 1) * 64 + j < n := by
    unfold wordCount
    omega
  simp only [hcmp, decide_not, Bool.not_not]

private theorem constantMapInterior (k : Nat) (hk : 1 < k) (hb : k ≤ 9223372036854775807) :
    intRange (int 1 + int 1) (int k - int 1) =
      ((List.range (k - 2)).map Nat.succ).map (fun j => int ((j + 1 : Nat) : Int)) := by
  have he : int k - int 1 = int ((k - 1 : Nat) : Int) := by
    rw [dequeIntSub]
    congr 1
    omega
  unfold intRange
  rw [he, show (int 1 + int 1).val = 2 from rfl, packedInt_val _ (by omega),
    show ((↑(k - 1 : Nat) : Int) - 2 + 1).toNat = k - 2 by omega, List.map_map]
  apply List.map_congr_left
  intro j _
  change int (2 + (j : Int)) = int ((j + 1 + 1 : Nat) : Int)
  congr 1
  omega

private theorem constantMapFillRun {D : Nat} (s : Heap) (B : BitArray D) (h : Readable s B)
    (n : Nat) (hp : 0 < n) (hle : n ≤ B.len.val.toNat) (value : Bool) :
    let k := wordCount n
    let original := s.contents B.chunks
    let last := ((original.getD (k - 1) none).getD (u64 0))
    ∃ out : Heap,
      (fillChunks B.chunks value (int 1) (int n)).run s = (.ok (), out) ∧
      MutationFrame s out B.chunks ∧ out.validVector B.chunks ∧
      (∀ m : Nat, (out.memories[m]?).map List.length = (s.memories[m]?).map List.length) ∧
      (out.contents B.chunks).length = original.length ∧
      ∀ j, (out.contents B.chunks).getD j none =
        if j < k - 1 then some (if value then u64Max else u64 0)
        else if j = k - 1 then some (constantMapWord last (maskEnd (int n)) value)
        else original.getD j none := by
  intro k original last
  obtain ⟨mem, off, size, slots, hs⟩ := validVector_vecAt h.1
  have hsize : original.length = size.val.toNat := by
    change (s.contents B.chunks).length = _
    rw [hs.contents, vwWindow_length hs]
  have hn : n ≤ 9223372036854775807 := by
    have hb := B.len.property.2
    change B.len.val ≤ 9223372036854775807 at hb
    omega
  have hcount : k = (n + 63) / 64 := rfl
  have hpos : 0 < k := by omega
  have hk : k ≤ size.val.toNat := by
    have hc := h.2.2.2.2.2.2.2.1
    change (B.len.val.toNat + 63) / 64 ≤ original.length at hc
    omega
  have hkbound : k ≤ 9223372036854775807 := by omega
  have haddr : getChunksId (int 1 + int n - int 1) = (int k, mod64 (int n - int 1)) := by
    rw [packedInt_add, dequeIntSub, show 1 + (n : Int) - 1 = n by omega]
    have he := scalar_chunks_nat (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega, show (n - 1) / 64 + 1 = k by omega] at he
    change getChunksId (int n) = (int k, (getChunksId (int n)).2)
    rw [he]
  have hnonzero : ¬ int n ≤ int 0 := by
    change ¬ (int n).val ≤ 0
    rw [packedInt_val n hn]
    omega
  obtain ⟨first, hfirst⟩ := mapWindowWord s B h 0 (by change 0 < original.length; omega)
  obtain ⟨word, hword⟩ := mapWindowWord s B h (k - 1) (by change k - 1 < original.length; omega)
  have hlast : last = word := by
    change (((s.contents B.chunks).getD (k - 1) none).getD (u64 0)) = _
    simp only [List.getD_eq_getElem?_getD, hword, Option.getD_some]
  rw [hlast]
  have hread := constantMapRead s B.chunks mem off size slots hs 0 (by omega) first hfirst
  change (mutableGet B.chunks (int 1)).run s = (.ok first, s) at hread
  have hmask := constantMapEndMask n hp hn
  let updated := constantMapWord word (maskEnd (int n)) value
  by_cases hsingle : k = 1
  · obtain ⟨out, hwrite, ⟨_, ho⟩, hc, hf, hmem⟩ :=
      constantMapWrite s B.chunks mem off size slots hs (k - 1) (by omega) updated
    have hw : (mutableSet B.chunks updated (int 1)).run s = (.ok (), out) := by
      rw [hsingle] at hwrite
      exact hwrite
    have hr := constantMapOneWord B.chunks value (int n) s k hsingle hnonzero haddr first hread out
    have he : first = word := by
      rw [hsingle] at hword
      exact Option.some.inj (Option.some.inj (hfirst.symm.trans hword))
    rw [he, hmask] at hr
    refine ⟨out, hr hw, hf, ho.valid, hmem, ?_, ?_⟩
    · rw [hc, List.length_set]
    · intro j
      rw [hc, shiftFreshGetSet _ _ _ _ (by change k - 1 < original.length; omega)]
      simp only [hsingle, Nat.sub_self, Nat.not_lt_zero, ite_false, eq_comm]
      rfl
  · have hmore : 1 < k := by omega
    let full := if value then u64Max else u64 0
    obtain ⟨mid, hw, ⟨mslots, hm⟩, hmid, hf, hmem⟩ :=
      constantMapWrite s B.chunks mem off size slots hs 0 (by omega) full
    let indices := (List.range (k - 2)).map Nat.succ
    have hind (j : Nat) : j ∈ indices ↔ 0 < j ∧ j < k - 1 := by
      simp only [indices, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        omega
      · intro hj
        exact ⟨j - 1, by omega, by omega⟩
    obtain ⟨middle, hl, ⟨cells, hv⟩, hcontent, hframe, hmem'⟩ :=
      constantMapWriteLoop B.chunks mem off size full indices
        (fun j hj => by have := (hind j).mp hj; omega) mid mslots hm
    have hcell (j : Nat) : (middle.contents B.chunks).getD j none =
        if j < k - 1 then some full else original.getD j none := by
      rw [hcontent, shiftFreshFoldGet _ _ _ (by
        rw [hmid, List.length_set]
        intro i hi
        have := (hind i).mp hi
        change i < original.length
        omega), hmid, shiftFreshGetSet _ _ _ _ (by change 0 < original.length; omega)]
      simp only [hind]
      by_cases hj : j = 0
      · subst j
        simp only [Nat.lt_irrefl, false_and, ite_false, if_pos rfl, if_pos (show 0 < k - 1 by omega)]
        rfl
      · by_cases hf : j < k - 1
        · simp only [show 0 < j by omega, hf, true_and, ite_true]
        · simp only [hf, and_false, ite_false, Ne.symm hj]
          rfl
    have hlastRead : (middle.contents B.chunks)[k - 1]? = some (some word) := by
      have hlen : (middle.contents B.chunks).length = original.length := by
        rw [hcontent, shiftFreshFoldLength, hmid, List.length_set]
      have hmj : k - 1 < (middle.contents B.chunks).length := by omega
      have hoj : k - 1 < (s.contents B.chunks).length := by change k - 1 < original.length; omega
      have hh := hcell (k - 1)
      rw [if_neg (Nat.lt_irrefl _), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hmj, Option.getD_some] at hh
      change _ = (s.contents B.chunks).getD (k - 1) none at hh
      rw [List.getD_eq_getElem?_getD, hword, Option.getD_some] at hh
      rw [List.getElem?_eq_getElem hmj, hh]
    have hreadlast := constantMapRead middle B.chunks mem off size cells hv (k - 1)
      (by omega) word hlastRead
    obtain ⟨out, hfwrite, ⟨_, ho⟩, hc, hff, hmem''⟩ :=
      constantMapWrite middle B.chunks mem off size cells hv (k - 1) (by omega) updated
    rw [show k - 1 + 1 = k by omega] at hreadlast hfwrite
    have hgt : int 1 < int k := by
      change 1 < (int k).val
      rw [packedInt_val k hkbound]
      omega
    have hne : (int k == int 1) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro he
      rw [he] at hgt
      exact (Int.lt_irrefl 1) hgt
    have hr := constantMapManyWords B.chunks value (int n) s (int k) hgt hne hnonzero haddr
      first word mid middle out hread hw
    have hloop :
        (forIn (intRange (int 1 + int 1) (int k - int 1)) PUnit.unit (fun j _ => do
          mutableSet B.chunks full j
          pure (ForInStep.yield PUnit.unit))).run mid = (.ok PUnit.unit, middle) := by
      simpa only [constantMapInterior k hmore hkbound, List.forIn_map, indices] using hl
    rw [hmask] at hr
    refine ⟨out, hr hloop hreadlast hfwrite, constantMapFrameTrans hf (constantMapFrameTrans hframe hff),
      ho.valid, (fun m => (hmem'' m).trans ((hmem' m).trans (hmem m))), ?_, ?_⟩
    · rw [hc, List.length_set, hcontent, shiftFreshFoldLength, hmid, List.length_set]
    · intro j
      have hbound : k - 1 < (middle.contents B.chunks).length := by
        rw [hcontent, shiftFreshFoldLength, hmid, List.length_set]
        change k - 1 < original.length
        omega
      rw [hc, shiftFreshGetSet _ _ _ _ hbound, hcell]
      by_cases he : j = k - 1
      · subst j
        simp only [Nat.lt_irrefl, ite_false, ite_true, eq_self]
        rfl
      · simp only [he, Ne.symm he, ite_false]
        rfl

private theorem constantMapBit (s out : Heap) {D : Nat} (B : BitArray D)
    (n : Nat) (hp : 0 < n) (hn : n ≤ 9223372036854775807) (value : Bool)
    (hc : ∀ j, (out.contents B.chunks).getD j none =
      if j < wordCount n - 1 then some (if value then u64Max else u64 0)
      else if j = wordCount n - 1 then
        some (constantMapWord (((s.contents B.chunks).getD j none).getD (u64 0)) (maskEnd (int n)) value)
      else (s.contents B.chunks).getD j none) (i : Nat) :
    bitAt out B i = if i < n then value else bitAt s B i := by
  unfold bitAt
  simp only [← List.getD_eq_getElem?_getD, ← Nat.testBit_eq_decide_div_mod_eq]
  change packedBit (((out.contents B.chunks).getD (i / 64) none).getD (u64 0)) (i % 64) = _
  rw [hc]
  have hb : i % 64 < 64 := by omega
  by_cases hlt : i / 64 < wordCount n - 1
  · have hin : i < n := by unfold wordCount at hlt; omega
    rw [if_pos hlt, if_pos hin, Option.getD_some]
    cases value <;> simp only [Bool.false_eq_true, ite_false, ite_true, packedBit_zero,
      packedBit_max, decide_eq_true hb]
  · by_cases he : i / 64 = wordCount n - 1
    · rw [if_neg hlt, if_pos he, Option.getD_some, constantMapWord,
        constantMapMaskedBit _ _ _ _ hb, packedMask_last_bit n _ hp hn]
      have hidx : (wordCount n - 1) * 64 + i % 64 = i := by omega
      rw [hidx]
      by_cases hi : i < n <;> simp only [hi, decide_true, decide_false, Bool.false_eq_true,
        ite_true, ite_false, he, packedBit]
    · have hout : ¬ i < n := by unfold wordCount at hlt he; omega
      simp only [hlt, he, hout, ite_false, packedBit]

private theorem constantMapPacked {D : Nat} (s out : Heap) (B : BitArray D)
    (n : Nat) (hle : n ≤ B.len.val.toNat) (value : Bool)
    (hread : Readable out B)
    (hlen : (out.contents B.chunks).length = (s.contents B.chunks).length)
    (hbit : ∀ i, bitAt out B i = if i < n then value else bitAt s B i)
    (h : Packed s B) : Packed out B := by
  refine ⟨hread, hlen.trans h.2.1, ?_⟩
  intro w hw hm
  let len := B.len.val.toNat
  let count := wordCount len
  have hcount : 0 < count := by
    change len % 64 ≠ 0 at hm
    unfold count wordCount
    omega
  have hlast := hlen.trans h.2.1
  change (out.contents B.chunks).length = count at hlast
  rw [List.getLast?_eq_getElem?, hlast] at hw
  have hs : count - 1 < (s.contents B.chunks).length := by rw [h.2.1]; exact Nat.sub_lt hcount (by decide)
  obtain ⟨old, hold⟩ := mapWindowWord s B h.1 (count - 1) hs
  have hOldLast : (s.contents B.chunks).getLast? = some (some old) := by
    rw [List.getLast?_eq_getElem?, show (s.contents B.chunks).length = count from h.2.1]
    exact hold
  have hpadding := h.2.2 old hOldLast hm
  have hzero (b : Nat) (hrem : len % 64 ≤ b) : w.val.toNat.testBit b = false := by
    by_cases hb : b < 64
    · let i := (count - 1) * 64 + b
      have hix : i / 64 = count - 1 := by dsimp only [i]; omega
      have hmod : i % 64 = b := by dsimp only [i]; omega
      have hi : ¬ i < n := by
        change len % 64 ≠ 0 at hm
        dsimp only [i, count, wordCount, len] at *
        omega
      have he := hbit i
      rw [if_neg hi] at he
      simp only [bitAt, hix, hmod, hw, hold, Option.getD_some,
        ← Nat.testBit_eq_decide_div_mod_eq] at he
      apply he.trans
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hpadding (Nat.pow_le_pow_right (by decide) hrem))
    · exact dequePackedBitHigh w b (by omega)
  have he : w.val.toNat % 2 ^ (len % 64) = w.val.toNat := by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_mod_two_pow]
    by_cases hb : b < len % 64
    · simp [hb]
    · simp [hb, hzero b (by omega)]
  have hlt := Nat.mod_lt w.val.toNat (Nat.two_pow_pos (len % 64))
  rwa [he] at hlt

private theorem constantMapListPrefix {α : Type} (len n : Nat) (hle : n ≤ len)
    (value : α) (before after : Nat → α)
    (h : ∀ i, after i = if i < n then value else before i) :
    (List.range len).map after = List.replicate n value ++ ((List.range len).map before).drop n := by
  apply List.ext_getElem
  · simp only [List.length_append, List.length_replicate, List.length_drop, List.length_map,
      List.length_range]
    exact (Nat.add_sub_of_le hle).symm
  · intro j hj hj'
    simp only [List.getElem_map, List.getElem_range, h]
    by_cases hjn : j < n
    · rw [if_pos hjn, List.getElem_append_left (by simpa only [List.length_replicate] using hjn),
        List.getElem_replicate]
    · rw [if_neg hjn, List.getElem_append_right (by simp only [List.length_replicate]; omega)]
      simp only [List.length_replicate, List.getElem_drop, List.getElem_map, List.getElem_range]
      rw [Nat.add_sub_of_le (Nat.le_of_not_gt hjn)]

private theorem constantMapReadableAfter {D : Nat} (s out : Heap) (B : BitArray D)
    (hd : Readable s B) (hvalid : out.validVector B.chunks)
    (hlen : (out.contents B.chunks).length = (s.contents B.chunks).length)
    (hmemory : ∀ m : Nat, (out.memories[m]?).map List.length = (s.memories[m]?).map List.length)
    (hwords : ∀ j, j < (out.contents B.chunks).length →
      ((out.contents B.chunks).getD j none).isSome = true) :
    Readable out B := by
  refine ⟨hvalid, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1,
    hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
  · rw [hlen]
    exact hd.2.2.2.2.2.2.2.1
  · intro cell hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    have hw := hwords j hj
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hw
  · intro slots hs
    obtain ⟨m, hm, he⟩ := List.mem_iff_getElem.mp hs
    have hslots : out.memories[m]? = some slots := List.getElem?_eq_some_iff.mpr ⟨hm, he⟩
    specialize hmemory m
    rw [hslots] at hmemory
    cases hs' : s.memories[m]? with
    | none =>
      rw [hs'] at hmemory
      have hempty : (some slots.length : Option Nat) = none := hmemory
      cases hempty
    | some old =>
      simp only [hs', Option.map_some, Option.some.injEq] at hmemory
      rw [hmemory]
      exact hd.2.2.2.2.2.2.2.2.2 _ (List.mem_of_getElem? hs')

private theorem constantMapNonemptyFill {D : Nat} (s : Heap) (B : BitArray D)
    (hd : Readable s B) (n : Nat) (hp : 0 < n) (hle : n ≤ B.len.val.toNat)
    (hn : n ≤ 9223372036854775807) (value : Bool) :
    ∃ out, (fillChunks B.chunks value (int 1) (int n)).run s = (.ok (), out) ∧
      MutationFrame s out B.chunks ∧
      BangResult s B (List.replicate n value ++ (bits s B).drop n) (.ok B, out) := by
  obtain ⟨out, hrun, hf, hvalid, hmemory, hlen, hword⟩ := constantMapFillRun s B hd n hp hle value
  have hwords (j : Nat) (hj : j < (out.contents B.chunks).length) :
      ((out.contents B.chunks).getD j none).isSome = true := by
    rw [hword]
    split
    · rfl
    · split
      · rfl
      · have hs : j < (s.contents B.chunks).length := hlen ▸ hj
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
        exact hd.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem hs)
  have hout := constantMapReadableAfter s out B hd hvalid hlen hmemory hwords
  have hb (i : Nat) : bitAt out B i = if i < n then value else bitAt s B i := by
    apply constantMapBit s out B n hp hn value _ i
    intro j
    specialize hword j
    by_cases he : j = wordCount n - 1
    · subst j
      exact hword
    · simpa only [he, ite_false] using hword
  refine ⟨out, hrun, hf, rfl, ?_, constantMapPacked s out B n hle value hout hlen hb⟩
  exact constantMapListPrefix B.len.val.toNat n hle value (bitAt s B) (bitAt out B) hb

private theorem constantMapSuccessRun {D N : Nat} (s out : Heap) (B : BitArray D)
    (A : BitArray N) (value : Bool) (hshort : ¬ B.len.val < A.len.val)
    (hrun : (fillChunks B.chunks value (int 1) A.len).run s = (.ok (), out)) :
    (JuliaLean.base.bitarray.Models1Group16.bitMapConstant B A value).run s = (.ok B, out) := by
  have runRank (source : BitArray D) (h : ¬ source.len > B.len)
      (hf : (fillChunks B.chunks value (int 1) source.len).run s = (.ok (), out)) :
      (bitArrayMapBangConstant fillChunks B source value).run s = (.ok B, out) := by
    simp only [bitArrayMapBangConstant, h, ite_false, shape_run_bind, hf, shape_run_pure]
  exact runRank (JuliaLean.base.bitarray.Models1Group16.rankView A) hshort hrun

theorem ConstantMapPrefix_proven : ConstantMapPrefix := by
  intro D N s B A value hd ha
  dsimp only
  by_cases hshort : B.len.val < A.len.val
  · rw [if_pos hshort, constantMapShortRun s B A value hshort]
    exact ⟨constantMapFrameRefl s B.chunks, rfl, rfl⟩
  · rw [if_neg hshort]
    let n := A.len.val.toNat
    have han := ha.2.1
    have hnative : A.len = int n := by
      dsimp only [n]
      rw [Int.toNat_of_nonneg han, rc_int_val]
    by_cases hz : n = 0
    · have hr := constantMapEmptyResult s B A value (by rw [hnative, hz]; rfl) hd.2.1
      simpa only [show A.len.val.toNat = 0 from hz, List.replicate_zero, List.drop_zero, List.nil_append] using hr
    · have hle : n ≤ B.len.val.toNat := by omega
      have hn : n ≤ 9223372036854775807 := by
        have hb := A.len.property.2
        change A.len.val ≤ 9223372036854775807 at hb
        dsimp only [n]
        omega
      obtain ⟨out, hfill, hf, hb⟩ := constantMapNonemptyFill s B hd n (Nat.pos_of_ne_zero hz) hle hn value
      rw [← hnative] at hfill
      have hmap := constantMapSuccessRun s out B A value hshort hfill
      rw [hmap]
      exact ⟨hf, hb⟩

theorem ConstantMapPrefixReasonable_proven : ConstantMapPrefixReasonable :=
  ConstantMapPrefixReasonable_weaken ConstantMapPrefix_proven

end Models1Group16
def entriesArith6 : List JuliaLean.Registry.Entry := [
  { id := "bitarray-constant-map-prefix", juliaFile := "base/bitarray.jl",
    juliaFns := ["bit_map_constant!(::BitArray, ::BitArray, ::Bool)"],
    statement := "Constant bit mapping checks destination capacity before mutation, changes precisely the source-length prefix, and preserves the destination suffix and physical frame.",
    source := "base/bitarray.jl:1789-1793", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.ConstantMapPrefixReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.ConstantMapPrefixReasonable_weaken,
    rstatus := .proven, rthm := some ``Models1Group16.ConstantMapPrefixReasonable_proven,
    prop := ``Models1Group16.ConstantMapPrefix, thm := some ``Models1Group16.ConstantMapPrefix_proven }
]
namespace Models1Group16

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable
open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable

def UnaryMinusContractReasonable : Prop :=
  ∀ (N : Nat) (input : Heap) (outputBefore : JuliaLean.base.array.MutableMemory I64)
    (B : BitArray N), ArrayInput B → HeapInput input → HeapInput outputBefore →
    Readable input B → NativeIntStore outputBefore →
    let result := ((JuliaLean.base.bitarray.Models1Group16.unaryMinus B).run input).run outputBefore
    UnaryMinusPreservesOld outputBefore result.2 ∧
    if (2 : Int)^60 ≤ B.len.val then
      result.1 = .error (.argument
        "invalid GenericMemory size: the number of elements is either negative or too large for system address width") ∧
      result.2 = outputBefore
    else
      match result.1 with
      | .ok A =>
          outputBefore.arrays[A.handle]? = none ∧
          A.elementType = .i64 ∧
          A.dimensions = (bitArraySizeRanked B).map (fun d => d.val.toNat) ∧
          A.axes = A.dimensions.map (fun d => ((1 : Int), d)) ∧
          result.2.validVector A.handle ∧
          result.2.contents A.handle =
            (bits input B).map (fun bit => some (int (if bit then -1 else 0)))
      | .error _ => False

theorem UnaryMinusContractReasonable_weaken : UnaryMinusContract → UnaryMinusContractReasonable := by
  intro h N input outputBefore B _ _ _ hB hStore
  apply h N input outputBefore B hB hStore

def BinaryArithmeticContractReasonable : Prop :=
  ∀ (N K : Nat) (f : JuliaLean.base.bitarray.Models1Group16.ArithmeticFunction) (input : Heap)
    (outputBefore : JuliaLean.base.array.MutableMemory I64) (A : BitArray N) (B : BitArray K),
    ArrayInput A → ArrayInput B → HeapInput input → HeapInput outputBefore →
    Readable input A → Readable input B → NativeIntStore outputBefore →
    let result := ((JuliaLean.base.bitarray.Models1Group16.binaryArithmetic f A B).run input).run outputBefore
    UnaryMinusPreservesOld outputBefore result.2 ∧
    if ¬ ArithmeticShapesCompatible (bitArraySizeRanked A) (bitArraySizeRanked B) then
      (∃ message, result.1 = .error (.dimensionMismatch message)) ∧ result.2 = outputBefore
    else if (2 : Int)^60 ≤ A.len.val then
      result.1 = .error (.argument
        "invalid GenericMemory size: the number of elements is either negative or too large for system address width") ∧
      result.2 = outputBefore
    else
      match result.1 with
      | .ok output =>
          outputBefore.arrays[output.handle]? = none ∧
          output.elementType = .i64 ∧
          output.dimensions =
            (if N < K then bitArraySizeRanked B else bitArraySizeRanked A).map
              (fun d => d.val.toNat) ∧
          output.axes = output.dimensions.map (fun d => ((1 : Int), d)) ∧
          result.2.validVector output.handle ∧
          result.2.contents output.handle =
            List.zipWith (fun a b => some (int (arithmeticValue f a b)))
              (bits input A) (bits input B)
      | .error _ => False

theorem BinaryArithmeticContractReasonable_weaken : BinaryArithmeticContract → BinaryArithmeticContractReasonable := by
  intro h N K f input outputBefore A B _ _ _ _ hA hB hStore
  apply h N K f input outputBefore A B hA hB hStore

theorem arithmeticCompatibleLengths {N K : Nat} (s : Heap) (A : BitArray N) (B : BitArray K)
    (ha : Readable s A) (hb : Readable s B)
    (h : ArithmeticShapesCompatible (bitArraySizeRanked A) (bitArraySizeRanked B)) :
    A.len.val = B.len.val := by
  have hpad (dims : List I64) (n : Nat) :
      ((dims ++ List.replicate n (int 1)).map (fun d => d.val.toNat)).prod =
        (dims.map (fun d => d.val.toNat)).prod := by
    have hone : (int 1).val.toNat = 1 := rfl
    simp [List.map_append, List.prod_append, List.map_replicate, hone]
  unfold ArithmeticShapesCompatible at h
  have hp := congrArg (fun shape : List I64 => (shape.map fun d => d.val.toNat).prod) h
  rw [hpad, hpad, ha.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.1] at hp
  have hza := ha.2.1
  have hzb := hb.2.1
  omega

open JuliaLean.Proofs.base.array (validVector_vecAt vwGet_run vwWindow_length ival_add)
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group1
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic2.Group4

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

private def arithmeticModelName (name : Lean.Name) : Lean.Name :=
  let base : Lean.Name := .str (.str (.str (.num `_private.JuliaLean.base.bitarray 0)
    "JuliaLean") "base") "bitarray"
  .str (.str base "Models1Group16") name.toString

macro "arithmeticModel%" name:ident : term =>
  pure (Lean.mkIdent (arithmeticModelName name.getId))
macro "arithmeticIterate%" input:term:max array:term:max cursor:term:max : term => do
  let f := Lean.mkIdent (arithmeticModelName `arithmeticIterate)
  `(@$f _ $input $array $cursor)


macro "unfoldArithmeticModel" name:ident : tactic =>
  `(tactic| unfold $(Lean.mkIdent (arithmeticModelName name.getId)))

/-- The trailing-singleton loop starts at typemin(Int) when the shorter
shape has typemax(Int) dimensions. The first tuple access then fails. -/
theorem arithmeticTrailingIndexWrap (dims : List I64)
    (hlen : dims.length = 9223372036854775807) :
    (arithmeticModel% arithmeticTupleGet) dims
        ((arithmeticModel% arithmeticTupleLength) dims + int 1) =
      .error (.core .boundsError) := by
  have hsize : (arithmeticModel% arithmeticTupleLength) dims = int 9223372036854775807 := by
    unfoldArithmeticModel arithmeticTupleLength
    change int (dims.length : Int) = _
    rw [hlen]
    rfl
  have hwrap : int 9223372036854775807 + int 1 = int (-9223372036854775808) := by decide
  rw [hsize, hwrap]
  unfoldArithmeticModel arithmeticTupleGet
  unfoldArithmeticModel binaryLiftArray
  have hbad : (int (-9223372036854775808)).val < 1 := by decide
  simp only [JuliaLean.base.abstractarray.tupleGet, if_pos hbad, Except.mapError]
macro "arithmeticMismatch%" a:term:max b:term:max i:term:max : term =>
  `($(Lean.mkIdent (arithmeticModelName `arithmeticShapeMismatch)) $a $b $i)


private theorem arithmeticTupleAt (dims : List I64) (i : I64) (hi : 1 ≤ i.val) :
    (arithmeticModel% arithmeticTupleGet) dims i =
      match dims[(i.val - 1).toNat]? with
      | some v => .ok v
      | none => .error (.core .boundsError) := by
  unfoldArithmeticModel arithmeticTupleGet
  unfoldArithmeticModel binaryLiftArray
  simp only [JuliaLean.base.abstractarray.tupleGet, if_neg (by omega : ¬ i.val < 1)]
  cases dims[(i.val - 1).toNat]? <;> rfl

private theorem arithmeticShapeIfBind {A B : Type} (p : Prop) [Decidable p]
    (yes no : JuliaLean.base.indices.IndexResult A)
    (next : A → JuliaLean.base.indices.IndexResult B) :
    ((if p then yes else no) >>= next) = (if p then yes >>= next else no >>= next) := by
  by_cases hp : p <;> simp only [hp, if_true, if_false]

private theorem arithmeticShapeBindOk {A B : Type}
    (action : JuliaLean.base.indices.IndexResult A) (next : A → JuliaLean.base.indices.IndexResult B)
    (x : A) (h : action = .ok x) : (action >>= next) = next x := by
  rw [h]
  rfl

private theorem arithmeticShapeBindError {A B : Type}
    (action : JuliaLean.base.indices.IndexResult A) (next : A → JuliaLean.base.indices.IndexResult B)
    (h : action = .error err) : (action >>= next) = .error err := by
  rw [h]
  rfl

private theorem arithmeticShapeLoopSuccess
    (action : I64 → JuliaLean.base.indices.IndexResult Unit) (indices : List I64)
    (h : ∀ i ∈ indices, action i = .ok ()) :
    (forIn indices PUnit.unit (fun i _ => do
      action i
      pure (ForInStep.yield PUnit.unit)) : JuliaLean.base.indices.IndexResult PUnit) =
      .ok PUnit.unit := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    rw [List.forIn_cons]
    simp only [h i List.mem_cons_self, bind, Except.bind, pure, Except.pure]
    exact ih (fun j hj => h j (List.mem_cons_of_mem i hj))

private theorem arithmeticRangeContains (lo hi i : I64) (h : lo.val ≤ i.val ∧ i.val ≤ hi.val) :
    i ∈ intRange lo hi := by
  unfold intRange
  apply List.mem_map.mpr
  refine ⟨(i.val - lo.val).toNat, List.mem_range.mpr (by omega), ?_⟩
  apply Subtype.ext
  have hi := JuliaLean.Proofs.base.array.ival_bounds i
  rw [JuliaLean.Proofs.base.array.ival_wrap _ (by omega)]
  omega

private theorem arithmeticRangeIndex (lo hi : I64) (k : Nat)
    (hk : k + 1 ≤ 9223372036854775807)
    (hlo : lo.val ≤ (k : Int) + 1) (hhi : (k : Int) + 1 ≤ hi.val) :
    ∃ i ∈ intRange lo hi, (i.val - 1).toNat = k := by
  let i := int ((k + 1 : Nat) : Int)
  have hv : i.val = (k : Int) + 1 := by
    change (int ((k + 1 : Nat) : Int)).val = _
    rw [packedInt_val (k + 1) hk, Int.natCast_add, Int.natCast_one]
  exact ⟨i, arithmeticRangeContains lo hi i (by rw [hv]; exact ⟨hlo, hhi⟩),
    by rw [hv]; omega⟩

private theorem arithmeticShapeFromRanges (a b : List I64) (na nb : I64)
    (ha : na.val = (a.length : Int)) (hb : nb.val = (b.length : Int))
    (hstart : (nb + int 1).val = (b.length : Int) + 1)
    (hle : b.length ≤ a.length) (hbound : a.length < 9223372036854775807)
    (hfirst : ∀ i ∈ intRange (int 1) nb, a[(i.val - 1).toNat]? = b[(i.val - 1).toNat]?)
    (hlast : ∀ i ∈ intRange (nb + int 1) na, a[(i.val - 1).toNat]? = some (int 1)) :
    ArithmeticShapesCompatible a b := by
  simp only [ArithmeticShapesCompatible, Nat.sub_eq_zero_of_le hle,
    List.replicate_zero, List.append_nil]
  apply List.ext_getElem
  · simp only [List.length_append, List.length_replicate]
    omega
  · intro k hk hk'
    have hfit : k + 1 ≤ 9223372036854775807 := by omega
    have hget : a[k]? = (b ++ List.replicate (a.length - b.length) (int 1))[k]? := by
      by_cases hkb : k < b.length
      · obtain ⟨i, hi, hind⟩ := arithmeticRangeIndex (int 1) nb k hfit
          (show (1 : Int) ≤ (k : Int) + 1 by omega) (by rw [hb]; omega)
        have ht := hfirst i hi
        rw [hind] at ht
        rw [List.getElem?_append_left hkb]
        exact ht
      · obtain ⟨i, hi, hind⟩ := arithmeticRangeIndex (nb + int 1) na k hfit
          (by rw [hstart]; omega) (by rw [ha]; omega)
        have ht := hlast i hi
        rw [hind] at ht
        rw [List.getElem?_append_right (by omega), List.getElem?_replicate, if_pos (by omega)]
        exact ht
    rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk'] at hget
    exact Option.some.inj hget

private def ArithmeticShapeResult {X : Type} (r : JuliaLean.base.indices.IndexResult X)
    (expected : X) (p : Prop) : Prop :=
  (r = .ok expected ∧ p) ∨ (∃ message, r = .error (.dimensionMismatch message) ∧ ¬ p)

private theorem arithmeticShapeLoopResult
    (act : I64 → JuliaLean.base.indices.IndexResult Unit) (p : I64 → Prop)
    (indices : List I64) (h : ∀ i ∈ indices, ArithmeticShapeResult (act i) () (p i)) :
    ArithmeticShapeResult
      (forIn indices PUnit.unit (fun i _ => do
        act i
        pure (ForInStep.yield PUnit.unit)) : JuliaLean.base.indices.IndexResult PUnit)
      PUnit.unit (∀ i ∈ indices, p i) := by
  induction indices with
  | nil => exact Or.inl ⟨rfl, fun _ hx => (List.not_mem_nil hx).elim⟩
  | cons i indices ih =>
    rw [List.forIn_cons]
    rcases h i List.mem_cons_self with ⟨hi, hpi⟩ | ⟨msg, hi, hpi⟩
    · simp only [hi, bind, Except.bind, pure, Except.pure]
      rcases ih (fun j hj => h j (List.mem_cons_of_mem i hj)) with ⟨hr, hp⟩ | ⟨msg, hr, hp⟩
      · refine Or.inl ⟨hr, ?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hpi
        · exact hp j hj
      · exact Or.inr ⟨msg, hr, fun hall => hp (fun j hj => hall j (List.mem_cons_of_mem i hj))⟩
    · exact Or.inr ⟨msg, by simp only [hi, bind, Except.bind],
        fun hall => hpi (hall i List.mem_cons_self)⟩

private theorem arithmeticMismatchReturns (a : List I64) (b : Option (List I64))
    (i : Option I64) (ha : a ≠ []) :
    ∃ message, arithmeticMismatch% a b i = .error (.dimensionMismatch message) := by
  cases a with
  | nil => contradiction
  | cons first rest =>
    let calls := arithmeticModel% binaryShapeCalls
    have hOne : (List.map calls.ofInt (first :: rest)).all calls.isOneTo = false := rfl
    have hInt (dims : List I64) : (dims.map calls.ofInt).all calls.isInt = true := by
      induction dims with
      | nil => rfl
      | cons d ds ih =>
        simp only [List.map_cons, List.all_cons, show calls.isInt (calls.ofInt d) = true from rfl,
          ih, Bool.and_self]
    unfoldArithmeticModel arithmeticShapeMismatch
    change ∃ message, JuliaLean.base.indices.throw_promote_shape_mismatch calls
      ((first :: rest).map calls.ofInt) (b.map fun ds => ds.map calls.ofInt) i =
      .error (.dimensionMismatch message)
    unfold JuliaLean.base.indices.throw_promote_shape_mismatch
    cases b <;> simp only [Option.map_none, Option.map_some, hOne, hInt, Bool.false_and,
      Bool.false_eq_true, ite_false, ite_true, bind, pure, Except.bind, Except.pure,
      Option.isNone_none, Option.isNone_some, Option.getD_none, Option.getD_some, Bool.true_or,
      Bool.false_or, Bool.and_self, Bool.not_true] <;> exact ⟨_, rfl⟩

private theorem arithmeticTupleLengthVal (dims : List I64)
    (h : dims.length ≤ 9223372036854775807) :
    ((arithmeticModel% arithmeticTupleLength) dims).val = (dims.length : Int) := by
  unfoldArithmeticModel arithmeticTupleLength
  exact packedInt_val dims.length h

private def arithmeticCommonDims (a b : List I64) (i : I64) : JuliaLean.base.indices.IndexResult Unit := do
  let ai ← (arithmeticModel% arithmeticTupleGet) a i
  let bi ← (arithmeticModel% arithmeticTupleGet) b i
  if ai ≠ bi then arithmeticMismatch% a (some b) (some i)

private def arithmeticTrailingDims (a : List I64) (i : I64) : JuliaLean.base.indices.IndexResult Unit := do
  let ai ← (arithmeticModel% arithmeticTupleGet) a i
  if ai ≠ int 1 then arithmeticMismatch% a none (some i)

private theorem arithmeticPromoteGeneralRuns (a b : List I64)
    (horder : ¬ (arithmeticModel% arithmeticTupleLength) a < (arithmeticModel% arithmeticTupleLength) b) :
    (arithmeticModel% arithmeticPromoteDimsGeneral) a b = (do
      let na := (arithmeticModel% arithmeticTupleLength) a
      let nb := (arithmeticModel% arithmeticTupleLength) b
      for i in intRange (int 1) nb do arithmeticCommonDims a b i
      for i in intRange (nb + int 1) na do arithmeticTrailingDims a i
      pure a) := by
  unfoldArithmeticModel arithmeticPromoteDimsGeneral
  rw [dif_neg horder]
  simpa only [arithmeticCommonDims, arithmeticTrailingDims, bind_assoc, arithmeticShapeIfBind, pure_bind]

private theorem arithmeticPromoteGeneralOrdered (a b : List I64)
    (hle : b.length ≤ a.length) (hbound : a.length < 9223372036854775807)
    (hshape : ArithmeticShapesCompatible a b) :
    (arithmeticModel% arithmeticPromoteDimsGeneral) a b = .ok a := by
  let na := (arithmeticModel% arithmeticTupleLength) a
  let nb := (arithmeticModel% arithmeticTupleLength) b
  have ha : na.val = (a.length : Int) := arithmeticTupleLengthVal a (by omega)
  have hb : nb.val = (b.length : Int) := arithmeticTupleLengthVal b (by omega)
  have hstart : (nb + int 1).val = (b.length : Int) + 1 := by
    change (nb + one).val = (b.length : Int) + 1
    rw [JuliaLean.Proofs.base.array.ival_add_one nb (by omega), hb]
  have horder : ¬ na < nb := by
    change ¬ na.val < nb.val
    omega
  have hpad : a = b ++ List.replicate (a.length - b.length) (int 1) := by
    simpa only [ArithmeticShapesCompatible, Nat.sub_eq_zero_of_le hle,
      List.replicate_zero, List.append_nil] using hshape
  let common := arithmeticCommonDims a b
  let tail := arithmeticTrailingDims a
  have hfirst := arithmeticShapeLoopSuccess common (intRange (int 1) nb) (by
    intro i hi
    have hv := JuliaLean.Proofs.base.array.intRange_mem _ _ _ hi
    rw [hb] at hv
    change 1 ≤ i.val ∧ i.val ≤ b.length at hv
    have hindex : (i.val - 1).toNat < b.length := by omega
    have hslot : a[(i.val - 1).toNat]? = some b[(i.val - 1).toNat] := by
      rw [hpad, List.getElem?_append_left hindex, List.getElem?_eq_getElem hindex]
    simp only [common, arithmeticCommonDims, arithmeticTupleAt a i hv.1, arithmeticTupleAt b i hv.1,
      hslot, List.getElem?_eq_getElem hindex, bind, Except.bind, ne_eq, eq_self,
      not_true_eq_false, ite_false, pure, Except.pure])
  have hlast := arithmeticShapeLoopSuccess tail (intRange (nb + int 1) na) (by
    intro i hi
    have hv := JuliaLean.Proofs.base.array.intRange_mem _ _ _ hi
    rw [hstart, ha] at hv
    have hslot : a[(i.val - 1).toNat]? = some (int 1) := by
      rw [hpad, List.getElem?_append_right (by omega), List.getElem?_replicate, if_pos (by omega)]
    simp only [tail, arithmeticTrailingDims, arithmeticTupleAt a i (by omega), hslot, bind, Except.bind, ne_eq,
      eq_self, not_true_eq_false, ite_false, pure, Except.pure])
  have hrun : (arithmeticModel% arithmeticPromoteDimsGeneral) a b = (do
      for i in intRange (int 1) nb do common i
      for i in intRange (nb + int 1) na do tail i
      pure a) := arithmeticPromoteGeneralRuns a b horder
  refine hrun.trans ?_
  rw [arithmeticShapeBindOk _ _ _ hfirst, arithmeticShapeBindOk _ _ _ hlast]
  rfl

private theorem arithmeticPromoteGeneralMismatch (a b : List I64)
    (hle : b.length ≤ a.length) (hbound : a.length < 9223372036854775807)
    (hshape : ¬ ArithmeticShapesCompatible a b) :
    ∃ message, (arithmeticModel% arithmeticPromoteDimsGeneral) a b =
      .error (.dimensionMismatch message) := by
  let na := (arithmeticModel% arithmeticTupleLength) a
  let nb := (arithmeticModel% arithmeticTupleLength) b
  have ha : na.val = (a.length : Int) := arithmeticTupleLengthVal a (by omega)
  have hb : nb.val = (b.length : Int) := arithmeticTupleLengthVal b (by omega)
  have hstart : (nb + int 1).val = (b.length : Int) + 1 := by
    change (nb + one).val = (b.length : Int) + 1
    rw [JuliaLean.Proofs.base.array.ival_add_one nb (by omega), hb]
  have horder : ¬ na < nb := by change ¬ na.val < nb.val; omega
  let common := arithmeticCommonDims a b
  let tail := arithmeticTrailingDims a
  let prefixOK (i : I64) := a[(i.val - 1).toNat]? = b[(i.val - 1).toNat]?
  let tailOK (i : I64) := a[(i.val - 1).toNat]? = some (int 1)
  have hfirst := arithmeticShapeLoopResult common prefixOK (intRange (int 1) nb) (by
    intro i hi
    have hv := JuliaLean.Proofs.base.array.intRange_mem _ _ _ hi
    rw [hb] at hv
    change 1 ≤ i.val ∧ i.val ≤ b.length at hv
    let k := (i.val - 1).toNat
    have hkb : k < b.length := by omega
    have hka : k < a.length := by omega
    have hnonempty : a ≠ [] := by intro h; rw [h, List.length_nil] at hka; omega
    have hgetA := arithmeticTupleAt a i hv.1
    have hgetB := arithmeticTupleAt b i hv.1
    change _ = (match a[k]? with
      | some v => Except.ok v
      | none => Except.error (JuliaLean.base.indices.IndexError.core .boundsError)) at hgetA
    change _ = (match b[k]? with
      | some v => Except.ok v
      | none => Except.error (JuliaLean.base.indices.IndexError.core .boundsError)) at hgetB
    rw [List.getElem?_eq_getElem hka] at hgetA
    rw [List.getElem?_eq_getElem hkb] at hgetB
    have hp : prefixOK i ↔ a[k] = b[k] := by
      change a[k]? = b[k]? ↔ _
      simp only [List.getElem?_eq_getElem hka, List.getElem?_eq_getElem hkb, Option.some.injEq]
    by_cases he : a[k] = b[k]
    · refine Or.inl ⟨?_, hp.mpr he⟩
      simp only [common, arithmeticCommonDims, hgetA, hgetB, bind, Except.bind, he, ne_eq,
        eq_self, not_true_eq_false, ite_false]
      rfl
    · obtain ⟨msg, herr⟩ := arithmeticMismatchReturns a (some b) (some i) hnonempty
      refine Or.inr ⟨msg, ?_, fun h => he (hp.mp h)⟩
      simp only [common, arithmeticCommonDims, hgetA, hgetB, bind, Except.bind, if_pos he, herr])
  have hlast := arithmeticShapeLoopResult tail tailOK (intRange (nb + int 1) na) (by
    intro i hi
    have hv := JuliaLean.Proofs.base.array.intRange_mem _ _ _ hi
    rw [hstart, ha] at hv
    let k := (i.val - 1).toNat
    have hk : k < a.length := by omega
    have hnonempty : a ≠ [] := by intro h; rw [h, List.length_nil] at hk; omega
    have hget := arithmeticTupleAt a i (by omega)
    change _ = (match a[k]? with
      | some v => Except.ok v
      | none => Except.error (JuliaLean.base.indices.IndexError.core .boundsError)) at hget
    rw [List.getElem?_eq_getElem hk] at hget
    have hp : tailOK i ↔ a[k] = int 1 := by
      change a[k]? = some (int 1) ↔ _
      simp only [List.getElem?_eq_getElem hk, Option.some.injEq]
    by_cases he : a[k] = int 1
    · refine Or.inl ⟨?_, hp.mpr he⟩
      simp only [tail, arithmeticTrailingDims, hget, bind, Except.bind, he, ne_eq,
        eq_self, not_true_eq_false, ite_false]
      rfl
    · obtain ⟨msg, herr⟩ := arithmeticMismatchReturns a none (some i) hnonempty
      refine Or.inr ⟨msg, ?_, fun h => he (hp.mp h)⟩
      simp only [tail, arithmeticTrailingDims, hget, bind, Except.bind, if_pos he, herr])
  have hrun : (arithmeticModel% arithmeticPromoteDimsGeneral) a b = (do
      for i in intRange (int 1) nb do common i
      for i in intRange (nb + int 1) na do tail i
      pure a) := arithmeticPromoteGeneralRuns a b horder
  rcases hfirst with ⟨hfirst, hp⟩ | ⟨msg, hfirst, _⟩
  · rcases hlast with ⟨_, htail⟩ | ⟨msg, hlast, _⟩
    · exact (hshape (arithmeticShapeFromRanges a b na nb ha hb hstart hle hbound hp htail)).elim
    · exact ⟨msg, hrun.trans ((arithmeticShapeBindOk _ _ _ hfirst).trans
        (arithmeticShapeBindError _ _ hlast))⟩
  · exact ⟨msg, hrun.trans (arithmeticShapeBindError _ _ hfirst)⟩

private theorem arithmeticPromoteCompatible (a b : List I64)
    (ha : a.length < 9223372036854775807) (hb : b.length < 9223372036854775807)
    (hshape : ArithmeticShapesCompatible a b) :
    (arithmeticModel% arithmeticPromoteDims) a b = .ok (if a.length < b.length then b else a) := by
  have hgeneral : (arithmeticModel% arithmeticPromoteDimsGeneral) a b =
      .ok (if a.length < b.length then b else a) := by
    by_cases hlt : a.length < b.length
    · have hnative : (arithmeticModel% arithmeticTupleLength) a <
          (arithmeticModel% arithmeticTupleLength) b := by
        rw [JuliaLean.Proofs.base.array.jlt_iff, arithmeticTupleLengthVal a (by omega),
          arithmeticTupleLengthVal b (by omega)]
        omega
      have hreverse : ArithmeticShapesCompatible b a := Eq.symm hshape
      have hin := arithmeticPromoteGeneralOrdered b a (by omega) hb hreverse
      unfoldArithmeticModel arithmeticPromoteDimsGeneral
      rw [dif_pos hnative, hin, if_pos hlt]
    · rw [if_neg hlt]
      exact arithmeticPromoteGeneralOrdered a b (by omega) ha hshape
  unfoldArithmeticModel arithmeticPromoteDims
  split
  · rfl
  · unfoldArithmeticModel arithmeticPromoteOneOne
    simp_all [ArithmeticShapesCompatible, pure, Except.pure]
  · unfoldArithmeticModel arithmeticPromoteTwoOne
    simp_all [ArithmeticShapesCompatible, pure, Except.pure]
  · unfoldArithmeticModel arithmeticPromoteTwoOne
    simp_all [ArithmeticShapesCompatible, pure, Except.pure]
  · unfoldArithmeticModel arithmeticPromoteTwoTwo
    simp_all [ArithmeticShapesCompatible, pure, Except.pure]
  · exact hgeneral

private theorem arithmeticPromoteMismatch (a b : List I64)
    (ha : a.length < 9223372036854775807) (hb : b.length < 9223372036854775807)
    (hshape : ¬ ArithmeticShapesCompatible a b) :
    ∃ message, (arithmeticModel% arithmeticPromoteDims) a b =
      .error (.dimensionMismatch message) := by
  have hgeneral : ∃ message, (arithmeticModel% arithmeticPromoteDimsGeneral) a b =
      .error (.dimensionMismatch message) := by
    by_cases hlt : a.length < b.length
    · have hnative : (arithmeticModel% arithmeticTupleLength) a <
          (arithmeticModel% arithmeticTupleLength) b := by
        rw [JuliaLean.Proofs.base.array.jlt_iff, arithmeticTupleLengthVal a (by omega),
          arithmeticTupleLengthVal b (by omega)]
        omega
      have hin := arithmeticPromoteGeneralMismatch b a (by omega) hb
        (fun h => hshape (Eq.symm h))
      rcases hin with ⟨message, hm⟩
      refine ⟨message, ?_⟩
      unfoldArithmeticModel arithmeticPromoteDimsGeneral
      rw [dif_pos hnative, hm]
    · exact arithmeticPromoteGeneralMismatch a b (by omega) ha hshape
  unfoldArithmeticModel arithmeticPromoteDims
  split
  · exact False.elim (hshape rfl)
  · rename_i x y
    have hbad : x ≠ y := by intro h; subst y; exact hshape rfl
    obtain ⟨message, hm⟩ := arithmeticMismatchReturns [x] (some [y]) none (by simp)
    refine ⟨message, ?_⟩
    unfoldArithmeticModel arithmeticPromoteOneOne
    simp only [if_pos hbad, hm, bind, Except.bind]
  · rename_i x y z
    have hbad : x ≠ z ∨ y ≠ int 1 := by
      by_cases hx : x = z
      · right
        intro hy
        subst z
        subst y
        exact hshape rfl
      · exact Or.inl hx
    obtain ⟨message, hm⟩ := arithmeticMismatchReturns [x, y] (some [z]) none (by simp)
    refine ⟨message, ?_⟩
    unfoldArithmeticModel arithmeticPromoteTwoOne
    simp only [if_pos hbad, hm, bind, Except.bind]
  · rename_i x y z
    have hbad : y ≠ x ∨ z ≠ int 1 := by
      by_cases hx : y = x
      · right
        intro hz
        subst x
        subst z
        exact hshape rfl
      · exact Or.inl hx
    obtain ⟨message, hm⟩ := arithmeticMismatchReturns [y, z] (some [x]) none (by simp)
    refine ⟨message, ?_⟩
    unfoldArithmeticModel arithmeticPromoteTwoOne
    simp only [if_pos hbad, hm, bind, Except.bind]
  · rename_i w x y z
    have hbad : w ≠ y ∨ x ≠ z := by
      by_cases hw : w = y
      · right
        intro hx
        subst y
        subst z
        exact hshape rfl
      · exact Or.inl hw
    obtain ⟨message, hm⟩ := arithmeticMismatchReturns [w, x] (some [y, z]) none (by simp)
    refine ⟨message, ?_⟩
    unfoldArithmeticModel arithmeticPromoteTwoTwo
    simp only [if_pos hbad, hm, bind, Except.bind]
  · exact hgeneral


/-- The actual arithmetic iterator either ends or reads the bit at its existing
logical index, without changing the input store. -/
theorem arithmeticIteratorRun {N : Nat} (s : Heap) (A : BitArray N)
    (h : Readable s A) (i : I64) (hi : 0 ≤ i.val) :
    (bitArrayIterate A i).run s =
      if A.len.val ≤ i.val then (.ok none, s)
      else (.ok (some (bitAt s A i.val.toNat, i + int 1)), s) := by
  by_cases hend : A.len.val ≤ i.val
  · have he : i ≥ A.len := hend
    simp only [bitArrayIterate, he, hend, ite_true]
    rfl
  · let j := div64 i + int 1
    have hj : j.val = i.val / 64 + 1 := by
      have hdiv := scalar_div64_val i
      have hib := i.property.2
      change i.val ≤ 9223372036854775807 at hib
      rw [ival_add _ _ (by rw [hdiv]; change -9223372036854775808 ≤ i.val / 64 + 1 ∧
        i.val / 64 + 1 ≤ 9223372036854775807; omega), hdiv]
      rfl
    have hindex : (j.val - 1).toNat = i.val.toNat / 64 := by rw [hj]; omega
    obtain ⟨mem, off, size, slots, hv⟩ := validVector_vecAt h.1
    have hn := h.2.2.2.2.2.2.2.1
    have hs : (s.contents A.chunks).length = size.val.toNat := hv.contents ▸ vwWindow_length hv
    have hjb : i.val.toNat / 64 < (s.contents A.chunks).length := by omega
    have hp := hv.2.2.2.1
    have hjv : 1 ≤ j.val ∧ j.val ≤ size.val := by omega
    have hr := vwGet_run s A.chunks mem off size slots hv j hjv
    rw [← hv.contents, hindex] at hr
    let k := i.val.toNat / 64
    have hsome := h.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem hjb)
    rw [List.getElem?_eq_getElem hjb] at hr
    cases hw : (s.contents A.chunks)[k] with
    | none =>
      change (s.contents A.chunks)[k].isSome = true at hsome
      rw [hw] at hsome
      contradiction
    | some word =>
      dsimp only [k] at hw
      simp only [hw] at hr
      have hg : (s.contents A.chunks)[i.val.toNat / 64]? = some (some word) :=
        List.getElem?_eq_some_iff.mpr ⟨hjb, hw⟩
      have hm : mod64 i = int ((i.val.toNat % 64 : Nat) : Int) := by
        apply Subtype.ext
        rw [scalar_mod64_val, packedInt_val _ (by omega)]
        omega
      have he : ¬ i ≥ A.len := hend
      simp only [bitArrayIterate, he, hend, ite_false, shape_run_bind,
        show div64 i + int 1 = j from rfl, hr, shape_run_pure, hm, bitAt, hg,
        Option.getD_some]
      have hb := scalar_mask_test word (i.val.toNat % 64) (Nat.mod_lt _ (by decide))
      have hv := hb.trans Nat.testBit_eq_decide_div_mod_eq
      exact congrArg (fun b => ((Except.ok (some (b, i + int 1)) : Except Error _), s)) hv
open JuliaLean.Proofs.base.array in
private theorem arithmeticStoreAt (s : MutableMemory I64) (out : HeapArray IntTy)
    (mem : Nat) (off size : I64) (slots : List (Option I64)) (i value : I64)
    (hv : VecAt s out.handle mem off size slots) (hi : 1 ≤ i.val ∧ i.val ≤ size.val) :
    ((arithmeticModel% arithmeticSet) out value i).run s =
      (.ok (), {s with memories := s.memories.set mem (slots.set (off.val - 1 + i.val - 1).toNat (some value))}) := by
  have ho := hv.2.2.1
  have he := hv.2.2.2.2.1
  have hn := hv.2.2.2.2.2
  have hpos : (off + i - one).val = off.val + i.val - 1 :=
    ival_add_sub_one off i (by omega)
  have hw := memoryWrite_run s mem slots hv.2.1 (off + i - one)
    (by rw [hpos]; omega) (some value)
  rw [hpos, show off.val + i.val - 1 - 1 = off.val - 1 + i.val - 1 by omega] at hw
  unfoldArithmeticModel arithmeticSet
  simp only [setindexScalar, ite_true, setindexTyped, stateExcept_bind, stateExcept_pure,
    mutableMemoryref, mutableRef_run s out.handle _ hv.1, hw]

private theorem arithmeticNativeValue (f : JuliaLean.base.bitarray.Models1Group16.ArithmeticFunction)
    (x y : Bool) :
    (arithmeticModel% arithmeticNative) f x y = int (arithmeticValue f x y) := by
  cases f <;> cases x <;> cases y <;> decide

open JuliaLean.Proofs.base.array in
private theorem arithmeticLoopRun {Cursor : Type}
    (step : Unit → Cursor → JuliaLean.base.array.MutationM I64 (ForInStep Cursor))
    (cursor : Nat → Cursor) (memory : Nat → MutableMemory I64) (n : Nat)
    (hstep : ∀ j, j < n →
      (step () (cursor j)).run (memory j) = (.ok (.yield (cursor (j + 1))), memory (j + 1)))
    (hdone : (step () (cursor n)).run (memory n) = (.ok (.done (cursor n)), memory n)) :
    (forIn ({} : Lean.Loop) (cursor 0) step).run (memory 0) = (.ok (cursor n), memory n) := by
  induction n generalizing cursor memory with
  | zero =>
    change (Lean.Loop.forIn ({} : Lean.Loop) (cursor 0) step).run (memory 0) = _
    rw [Lean.Loop.forIn_eq_of_monadTail]
    simp only [stateExcept_bind, hdone, stateExcept_pure]
  | succ n ih =>
    change (Lean.Loop.forIn ({} : Lean.Loop) (cursor 0) step).run (memory 0) = _
    rw [Lean.Loop.forIn_eq_of_monadTail]
    simp only [stateExcept_bind, hstep 0 (Nat.zero_lt_succ _)]
    exact ih (fun j => cursor (j + 1)) (fun j => memory (j + 1))
      (fun j hj => hstep (j + 1) (by omega)) hdone


open JuliaLean.Proofs.base.array in
private theorem arithmeticIterateFromRun {N : Nat} (input : Heap) (A : BitArray N)
    (out : MutableMemory I64) (cursor : I64) (result : Option (Bool × I64))
    (hr : (bitArrayIterate A cursor).run input = (.ok result, input)) :
    (arithmeticIterate% input A cursor).run out = (.ok result, out) := by
  let observe (r : Except JuliaLean.base.array.Error (Option (Bool × I64)) × Heap) :=
    ((match r with
      | (.ok v, _) => pure v
      | (.error e, _) => throw e) : JuliaLean.base.array.MutationM I64 (Option (Bool × I64))).run out
  change observe ((bitArrayIterate A cursor).run input) = observe (.ok result, input)
  exact congrArg observe hr

open JuliaLean.Proofs.base.array in
set_option maxRecDepth 32768 in
private theorem arithmeticIteratorAtNat {N : Nat} (input : Heap) (A : BitArray N)
    (n k : Nat) (h : Readable input A) (hn : A.len.val = (n : Int)) (hk : k ≤ n) :
    (bitArrayIterate A (int k)).run input =
      (.ok (if k < n then some (bitAt input A k, int ((k + 1 : Nat) : Int)) else none), input) := by
  have hmax := ival_bounds A.len
  have hv := packedInt_val k (by omega)
  have hh := arithmeticIteratorRun input A h (int k) (by rw [hv]; omega)
  by_cases hlt : k < n
  · have hguard : ¬ A.len.val ≤ (k : Int) := by omega
    have hi : int k + int 1 = int ((k + 1 : Nat) : Int) := by
      rw [packedInt_add, Int.natCast_add, Int.natCast_one]
    simpa only [hv, hguard, hlt, ite_true, ite_false, Int.toNat_natCast, hi] using hh
  · have hguard : A.len.val ≤ (int k).val := by rw [hn, hv]; omega
    simpa only [hguard, hlt, ite_false, ite_true] using hh

private theorem arithmeticIterateAt {N : Nat} (input : Heap) (A : BitArray N)
    (out : MutableMemory I64) (n k : Nat) (h : Readable input A)
    (hn : A.len.val = (n : Int)) (hk : k ≤ n) :
    (arithmeticIterate% input A (int k)).run out =
      (.ok (if k < n then some (bitAt input A k, int ((k + 1 : Nat) : Int)) else none), out) :=
  arithmeticIterateFromRun input A out (int k) _ (arithmeticIteratorAtNat input A n k h hn hk)

private abbrev ArithmeticCursor :=
  Option (HeapArray IntTy) × Option (Bool × I64) × Option (Bool × I64) × I64

private def arithmeticPairStep {N K : Nat}
    (f : JuliaLean.base.bitarray.Models1Group16.ArithmeticFunction) (input : Heap)
    (A : BitArray N) (B : BitArray K) (out : HeapArray IntTy) (_ : Unit)
    (cursor : ArithmeticCursor) : JuliaLean.base.array.MutationM I64 (ForInStep ArithmeticCursor) := do
  let left := cursor.2.1
  let right := cursor.2.2.1
  let index := cursor.2.2.2
  if left.isSome then
    match left, right with
    | some (x, nx), some (y, ny) =>
      (arithmeticModel% arithmeticSet) out ((arithmeticModel% arithmeticNative) f x y) index
      let left' ← arithmeticIterate% input A nx
      let right' ← arithmeticIterate% input B ny
      pure (.yield (none, left', right', index + int 1))
    | some _, none =>
      throw (.method "getindex")
      pure (.yield (none, left, right, index))
    | none, _ => pure (.done (some out, left, right, index))
  else pure (.done (none, left, right, index))

private def arithmeticBitCursor {N : Nat} (input : Heap) (B : BitArray N)
    (n k : Nat) : Option (Bool × I64) :=
  if k < n then some (bitAt input B k, int ((k + 1 : Nat) : Int)) else none

open JuliaLean.Proofs.base.array in
private theorem arithmeticAdvanceRun {N K : Nat}
    (f : JuliaLean.base.bitarray.Models1Group16.ArithmeticFunction) (input : Heap)
    (A : BitArray N) (B : BitArray K) (out : HeapArray IntTy)
    (x y : Bool) (ix iy index : I64) (s t : MutableMemory I64)
    (left right : Option (Bool × I64))
    (hs : ((arithmeticModel% arithmeticSet) out
      (int (arithmeticValue f x y)) index).run s = (.ok (), t))
    (hx : (arithmeticIterate% input A ix).run t = (.ok left, t))
    (hy : (arithmeticIterate% input B iy).run t = (.ok right, t)) :
    (arithmeticPairStep f input A B out () (none, some (x, ix), some (y, iy), index)).run s =
      (.ok (.yield (none, left, right, index + int 1)), t) := by
  simp only [arithmeticPairStep, Option.isSome_some, ite_true, arithmeticNativeValue,
    stateExcept_bind, hs, hx, hy, stateExcept_pure]

open JuliaLean.Proofs.base.array in
private theorem arithmeticPairLoopRun {N K : Nat}
    (f : JuliaLean.base.bitarray.Models1Group16.ArithmeticFunction) (input : Heap)
    (A : BitArray N) (B : BitArray K) (out : HeapArray IntTy)
    (n : Nat) (memory : Nat → MutableMemory I64)
    (ha : Readable input A) (hb : Readable input B)
    (hla : A.len.val = (n : Int)) (hlb : B.len.val = (n : Int))
    (hn : n + 1 ≤ 9223372036854775807)
    (hstore : ∀ k, k < n →
      ((arithmeticModel% arithmeticSet) out
        (int (arithmeticValue f (bitAt input A k) (bitAt input B k)))
        (int ((k + 1 : Nat) : Int))).run (memory k) = (.ok (), memory (k + 1))) :
    (forIn ({} : Lean.Loop)
      (none, arithmeticBitCursor input A n 0, arithmeticBitCursor input B n 0, int 1)
      (arithmeticPairStep f input A B out)).run (memory 0) =
      (.ok (none, none, none, int ((n + 1 : Nat) : Int)), memory n) := by
  let cursor (k : Nat) : ArithmeticCursor :=
    (none, arithmeticBitCursor input A n k, arithmeticBitCursor input B n k,
      int ((k + 1 : Nat) : Int))
  have hdone : cursor n = (none, none, none, int ((n + 1 : Nat) : Int)) := by
    simp only [cursor, arithmeticBitCursor, Nat.lt_irrefl, ite_false]
  have hrun := arithmeticLoopRun (arithmeticPairStep f input A B out) cursor memory n
  refine (hrun ?_ ?_).trans (congrArg (fun c => (Except.ok (ε := Error) c, memory n)) hdone)
  · intro k hk
    have hreadA := arithmeticIterateAt input A (memory (k + 1)) n (k + 1) ha hla (by omega)
    have hreadB := arithmeticIterateAt input B (memory (k + 1)) n (k + 1) hb hlb (by omega)
    have hnext : int ((k + 1 : Nat) : Int) + int 1 = int ((k + 1 + 1 : Nat) : Int) := by
      rw [packedInt_add]
      exact congrArg int (by omega)
    have hrun := arithmeticAdvanceRun f input A B out (bitAt input A k) (bitAt input B k)
      (int ((k + 1 : Nat) : Int)) (int ((k + 1 : Nat) : Int)) (int ((k + 1 : Nat) : Int))
      (memory k) (memory (k + 1)) _ _ (hstore k hk) hreadA hreadB
    rw [hnext] at hrun
    simpa only [cursor, arithmeticBitCursor, if_pos hk] using hrun
  · simpa only [hdone, arithmeticPairStep, Option.isSome_none, Bool.false_eq_true, ite_false,
      stateExcept_pure]

private def arithmeticSlots (n done : Nat) (word : Nat → I64) : List (Option I64) :=
  (List.range n).map fun k => if k < done then some (word k) else none

private theorem arithmeticSlots_next (n k : Nat) (word : Nat → I64) (hk : k < n) :
    (arithmeticSlots n k word).set k (some (word k)) = arithmeticSlots n (k + 1) word := by
  apply List.ext_getElem
  · simp only [List.length_set, arithmeticSlots, List.length_map, List.length_range]
  · intro j hj hnext
    by_cases he : j = k
    · subst j
      simp only [List.getElem_set_self, arithmeticSlots, List.getElem_map, List.getElem_range,
        Nat.lt_succ_self, ite_true]
    · rw [List.getElem_set_ne (Ne.symm he)]
      simp only [arithmeticSlots, List.getElem_map, List.getElem_range,
        show j < k + 1 ↔ j < k by omega]

private def arithmeticOutputHeap (s : MutableMemory I64) (n : Nat) (slots : List (Option I64)) :
    MutableMemory I64 :=
  ⟨s.memories ++ [slots], s.arrays ++ [⟨(s.memories.length, one), int n⟩]⟩

open JuliaLean.Proofs.base.array in
private theorem arithmeticOutputPost (s : MutableMemory I64) (n : Nat)
    (slots : List (Option I64)) (hslen : slots.length = n) (hn : n < 2 ^ 60) :
    let after := arithmeticOutputHeap s n slots
    UnaryMinusPreservesOld s after ∧ s.arrays[s.arrays.length]? = none ∧
      after.validVector s.arrays.length ∧ after.contents s.arrays.length = slots := by
  let after := arithmeticOutputHeap s n slots
  have hnv := packedInt_val n (by omega)
  have hv : VecAt after s.arrays.length s.memories.length one (int n) slots := by
    refine ⟨?_, ?_, by decide, ?_, ?_, by omega⟩
    · simp only [after, arithmeticOutputHeap,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    · simp only [after, arithmeticOutputHeap,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    · rw [hnv]; omega
    · rw [ival_one, hnv, hslen]; omega
  refine ⟨?_, List.getElem?_eq_none (Nat.le_refl _), hv.valid, ?_⟩
  · simp only [UnaryMinusPreservesOld, arithmeticOutputHeap, List.take_left, and_self]
  · rw [hv.contents]
    simp only [vwWindow, ival_one, Int.sub_self, Int.toNat_zero, List.drop_zero,
      hnv, Int.toNat_natCast]
    rw [← hslen, List.take_length]

open JuliaLean.Proofs.base.array in
private theorem arithmeticOutputStep (s : MutableMemory I64) (out : HeapArray IntTy)
    (n k : Nat) (word : Nat → I64) (hfresh : out.handle = s.arrays.length)
    (hn : n ≤ 9223372036854775807) (hk : k < n) :
    ((arithmeticModel% arithmeticSet) out (word k) (int ((k + 1 : Nat) : Int))).run
      (arithmeticOutputHeap s n (arithmeticSlots n k word)) =
      (.ok (), arithmeticOutputHeap s n (arithmeticSlots n (k + 1) word)) := by
  let slots := arithmeticSlots n k word
  let state := arithmeticOutputHeap s n slots
  have hlen : slots.length = n := by simp only [slots, arithmeticSlots, List.length_map, List.length_range]
  have hv : VecAt state out.handle s.memories.length one (int n) slots := by
    refine ⟨?_, ?_, by decide, ?_, ?_, by omega⟩
    · simp only [state, arithmeticOutputHeap, hfresh,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    · simp only [state, arithmeticOutputHeap,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    · rw [packedInt_val n hn]; omega
    · rw [packedInt_val n hn, hlen, ival_one]; omega
  have hi := packedInt_val (k + 1) (by omega)
  rw [arithmeticStoreAt state out _ _ _ _ _ _ hv (by rw [hi, packedInt_val n hn]; omega)]
  simp only [state, arithmeticOutputHeap, List.set_append_right _ _ (Nat.le_refl _),
    Nat.sub_self, List.set_cons_zero, ival_one, hi,
    show ((1 : Int) - 1 + ((k + 1 : Nat) : Int) - 1).toNat = k by omega,
    slots, arithmeticSlots_next n k word hk]

private theorem arithmeticRunWithDims {N K : Nat}
    (f : JuliaLean.base.bitarray.Models1Group16.ArithmeticFunction) (input : Heap)
    (A : BitArray N) (B : BitArray K) (dims : List I64)
    (hshape : (arithmeticModel% arithmeticPromoteDims) (bitArraySizeRanked A) (bitArraySizeRanked B) =
      .ok dims) :
    (JuliaLean.base.bitarray.Models1Group16.binaryArithmetic f A B).run input = (do
      let out ← (arithmeticModel% unaryMinusAllocate) dims
      let left ← (arithmeticModel% arithmeticIterate) input A
      let right ← (arithmeticModel% arithmeticIterate) input B
      let final ← forIn ({} : Lean.Loop) (none, left, right, int 1)
        (arithmeticPairStep f input A B out)
      match final.1 with
      | some returned => pure returned
      | none => pure out) := by
  simp only [JuliaLean.base.bitarray.Models1Group16.binaryArithmetic, ReaderT.run, hshape,
    pure_bind, ForIn.forIn]
  apply congrArg (fun next => (arithmeticModel% unaryMinusAllocate) dims >>= next)
  funext out
  apply congrArg (fun next => (arithmeticModel% arithmeticIterate) input A >>= next)
  funext left
  apply congrArg (fun next => (arithmeticModel% arithmeticIterate) input B >>= next)
  funext right
  have hstep : (fun (_ : Unit) (c : ArithmeticCursor) =>
      if c.2.1.isSome then
        match c.2.1, c.2.2.1 with
        | some (x, stateA), some (y, stateB) => do
          (arithmeticModel% arithmeticSet) out ((arithmeticModel% arithmeticNative) f x y) c.2.2.2
          let ay ← arithmeticIterate% input A stateA
          let byValue ← arithmeticIterate% input B stateB
          pure (.yield (none, ay, byValue, c.2.2.2 + int 1))
        | some _, none => do
          throw (.method "getindex")
          pure (.yield (none, c.2.1, c.2.2.1, c.2.2.2))
        | none, _ => pure (.done (some out, c.2.1, c.2.2.1, c.2.2.2))
      else pure (.done (none, c.2.1, c.2.2.1, c.2.2.2))) =
      arithmeticPairStep f input A B out := by
    funext unit cursor
    rcases cursor with ⟨returned, left, right, index⟩
    cases left with
    | none => rfl
    | some l =>
      rcases l with ⟨x, nextA⟩
      cases right with
      | none => rfl
      | some r => rcases r with ⟨y, nextB⟩; rfl
  rw [← hstep]
  congr 1
  funext final
  cases final.1 <;> rfl

open JuliaLean.Proofs.base.array in
private theorem arithmeticMemoryAllocate (s : MutableMemory I64) (n : Nat)
    (hn : n ≤ 9223372036854775807) :
    (memoryUndef (some (arithmeticModel% unaryMinusIntLayout))
      (do let m ← mutableFreshMemory 0; pure (m, int 0))
      (fun k => do let m ← mutableFreshMemory k; pure (m, int k)) (int n)
      : JuliaLean.base.array.MutationM I64 (Nat × I64)).run s =
      if n < 2 ^ 60 then
        (.ok (s.memories.length, int n), {s with memories := s.memories ++ [List.replicate n none]})
      else (.error (.argument genericMemorySizeMessage), s) := by
  have hmod : ((int n).val % (2 : Int) ^ 64).toNat = n := by
    rw [packedInt_val n hn, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  have hlayout : (arithmeticModel% unaryMinusIntLayout) = ⟨8, false, false⟩ := by decide
  by_cases hz : n = 0
  · subst n
    rfl
  · simp only [memoryUndef, memorynew, hmod, hlayout, allocGenericMemory, hz, ite_false,
      Bool.false_eq_true, newGenericMemory, sizeMulOverflow, maxIntVal]
    by_cases hf : n < 2 ^ 60
    · have hmul : n * 8 < 2 ^ 64 := by omega
      have hbytes : ¬ 9223372036854775807 - 1 ≤ n * 8 := by omega
      have hcount : ¬ 9223372036854775807 - 1 ≤ n := by omega
      simp only [hf, ite_true, hcount, hbytes, Nat.mod_eq_of_lt hmul, Nat.not_le_of_gt hmul,
        decide_false, Bool.false_or, Bool.false_eq_true, ite_false, mutableFreshMemory,
        stateExcept_bind, mutation_get_run, stateExcept_pure]
      rfl
    · have hcount : 9223372036854775807 - 1 ≤ n * 8 % 2 ^ 64 ∨ 2 ^ 64 ≤ n * 8 := by
        by_cases hm : n * 8 < 2 ^ 64
        · left
          rw [Nat.mod_eq_of_lt hm]
          omega
        · right
          omega
      rcases hcount with h | h
      · simp only [hf, h, decide_true, Bool.or_true, Bool.true_or, ite_true, ite_false,
          stateExcept_bind, stateExcept_throw]
      · simp only [hf, h, decide_true, Bool.or_true, ite_true, ite_false,
          stateExcept_bind, stateExcept_throw]

open _root_.JuliaLean.Derived.Topic9.Group5 (rc_run_bind rc_run_get rc_run_set rc_run_pure) in
private theorem arithmeticRegisterOutputRun (s : MutableMemory I64)
    (allocation : Nat × I64) (dims : List I64) :
    ((do
      let state ← (get : JuliaLean.base.array.MutationM I64 (MutableMemory I64))
      let handle := state.arrays.length
      set {state with arrays := state.arrays ++ [MutableVector.mk (allocation.1, int 1) allocation.2]}
      pure ⟨handle, .i64, dims.map (fun d => d.val.toNat),
        dims.map (fun d => ((1 : Int), d.val.toNat))⟩) :
          JuliaLean.base.array.MutationM I64 (HeapArray IntTy)).run s =
      (.ok ⟨s.arrays.length, .i64, dims.map (fun d => d.val.toNat),
        dims.map (fun d => ((1 : Int), d.val.toNat))⟩,
        {s with arrays := s.arrays ++ [⟨(allocation.1, int 1), allocation.2⟩]}) := by
  simp only [rc_run_bind, rc_run_get, rc_run_set, rc_run_pure]

open JuliaLean.Proofs.base.array in
private theorem arithmeticArrayUndefBind {Mem Result : Type}
    (s : MutableMemory I64) (dims : List I64) (size : I64) (layout : Option MemoryLayout)
    (empty : JuliaLean.base.array.MutationM I64 Mem)
    (allocate : Nat → JuliaLean.base.array.MutationM I64 Mem)
    (header : Mem → List I64 → JuliaLean.base.array.MutationM I64 Result)
    (hcheck : (checkedDims dims : JuliaLean.base.array.MutationM I64 I64).run s = (.ok size, s))
    (hsingle : ∀ m, dims = [m] → m = size) :
    (arrayUndef layout empty allocate header dims).run s =
      ((memoryUndef layout empty allocate size) >>= fun m => header m dims).run s := by
  rcases dims with _ | ⟨m, _ | ⟨k, _ | ⟨z, _ | ⟨q, rest⟩⟩⟩⟩
  all_goals
    simp only [arrayUndef, arrayUndef1, arrayUndef2, arrayUndef3, arrayUndefN, newAsMemoryref,
      bind_assoc, stateExcept_bind, hcheck]
  rw [hsingle m rfl]

private theorem arithmeticAllocationPost {Result : Type}
    (allocate : JuliaLean.base.array.MutationM I64 (Nat × I64))
    (header : (Nat × I64) → JuliaLean.base.array.MutationM I64 Result)
    (s t : MutableMemory I64) (n : Nat) (value : Nat × I64) (result : Result)
    (u : MutableMemory I64)
    (hmem : allocate.run s = if n < 2 ^ 60 then (.ok value, t)
      else (.error (.argument genericMemorySizeMessage), s))
    (hheader : (header value).run t = (.ok result, u)) :
    (allocate >>= header).run s = if n < 2 ^ 60 then (.ok result, u)
      else (.error (.argument genericMemorySizeMessage), s) := by
  rw [_root_.JuliaLean.Derived.Topic9.Group5.rc_run_bind, hmem]
  by_cases hn : n < 2 ^ 60 <;> simp only [hn, if_true, if_false, hheader]

open JuliaLean.Proofs.base.array in
private theorem arithmeticAllocate (s : MutableMemory I64) (dims : List I64) (n : Nat)
    (hn : n ≤ 9223372036854775807)
    (hcheck : (checkedDims dims : JuliaLean.base.array.MutationM I64 I64).run s = (.ok (int n), s))
    (hsingle : ∀ m, dims = [m] → m = int n) :
    ((arithmeticModel% unaryMinusAllocate) dims).run s =
      if n < 2 ^ 60 then
        (.ok ⟨s.arrays.length, .i64, dims.map (fun d => d.val.toNat),
          dims.map (fun d => ((1 : Int), d.val.toNat))⟩,
          arithmeticOutputHeap s n (List.replicate n none))
      else (.error (.argument genericMemorySizeMessage), s) := by
  have hmem := arithmeticMemoryAllocate s n hn
  unfoldArithmeticModel unaryMinusAllocate
  refine (arithmeticArrayUndefBind s dims (int n) _ _ _ _ hcheck hsingle).trans ?_
  exact arithmeticAllocationPost _ _ s _ n (s.memories.length, int n) _ _ hmem
    (arithmeticRegisterOutputRun ({s with memories := s.memories ++ [List.replicate n none]})
      (s.memories.length, int n) dims)

open JuliaLean.Proofs.base.array JuliaLean.Proofs.base.array.opusGrowth in
private theorem arithmeticCheckedDims (s : MutableMemory I64) (dims : List I64) (n : Nat)
    (hn : n ≤ 9223372036854775807)
    (hd : ∀ d ∈ dims, 0 ≤ d.val ∧ d.val < 9223372036854775807)
    (hprod : (dims.map (fun d => d.val.toNat)).prod = n) :
    (checkedDims dims : JuliaLean.base.array.MutationM I64 I64).run s = (.ok (int n), s) := by
  have hnonneg : ∀ d ∈ dims, 0 ≤ d.val := fun d hm => (hd d hm).1
  have hp := dimProd_toNat dims hnonneg
  rw [List.map_map] at hp
  change (dims.map (fun d => d.val.toNat)).prod = _ at hp
  have hq := dimProd_nonneg dims hnonneg
  have hval : dimProd dims = (n : Int) := by omega
  by_cases hr : 2 ≤ dims.length
  · have hgood : ∀ d ∈ dims, ¬ badDim d := by
      intro d hm
      have hi := hd d hm
      unfold badDim
      omega
    obtain ⟨hflag, hresult⟩ := (checkedMulDims_spec dims hr).2 hgood
    have hf : (checkedMulDims dims).2 = false := by
      rw [hflag, hval, decide_eq_false_iff_not]
      omega
    have hlen : (checkedMulDims dims).1 = int n := by
      apply Subtype.ext
      rw [hresult hf, hval, packedInt_val n hn]
    cases dims with
    | nil => simp at hr
    | cons m rest =>
      cases rest with
      | nil => simp at hr
      | cons z rest =>
        simp only [checkedDims, checkedDimsMany, hf, Bool.false_eq_true, ite_false, hlen,
          stateExcept_pure]
  · cases dims with
    | nil =>
      change 1 = n at hprod
      subst n
      rfl
    | cons m rest =>
      cases rest with
      | nil =>
        have hm := hd m List.mem_cons_self
        have he : m = int n := by
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one] at hprod
          apply Subtype.ext
          rw [packedInt_val n hn]
          omega
        simp only [checkedDims, checkedDims1, stateExcept_pure, he]
      | cons z rest => simp at hr

open JuliaLean.Proofs.base.array in
private theorem arithmeticCompatibleRun {N K : Nat}
    (f : JuliaLean.base.bitarray.Models1Group16.ArithmeticFunction) (input : Heap)
    (A : BitArray N) (B : BitArray K) (output : MutableMemory I64)
    (dims : List I64) (n : Nat)
    (ha : Readable input A) (hb : Readable input B)
    (hla : A.len.val = (n : Int)) (hlb : B.len.val = (n : Int))
    (hd : ∀ d ∈ dims, 0 ≤ d.val ∧ d.val < 9223372036854775807)
    (hprod : (dims.map (fun d => d.val.toNat)).prod = n)
    (hshape : (arithmeticModel% arithmeticPromoteDims) (bitArraySizeRanked A) (bitArraySizeRanked B) =
      .ok dims) :
    let word := fun j => int (arithmeticValue f (bitAt input A j) (bitAt input B j))
    ((JuliaLean.base.bitarray.Models1Group16.binaryArithmetic f A B).run input).run output =
      if n < 2 ^ 60 then
        (.ok ⟨output.arrays.length, .i64, dims.map (fun d => d.val.toNat),
          dims.map (fun d => ((1 : Int), d.val.toNat))⟩,
          arithmeticOutputHeap output n (arithmeticSlots n n word))
      else (.error (.argument genericMemorySizeMessage), output) := by
  let word := fun j => int (arithmeticValue f (bitAt input A j) (bitAt input B j))
  have hbound := ival_bounds A.len
  have hn : n ≤ 9223372036854775807 := by omega
  have hs : ∀ m, dims = [m] → m = int n := by
    intro m hm
    have hz := (hd m (by rw [hm]; exact List.mem_cons_self)).1
    rw [hm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one] at hprod
    apply Subtype.ext
    rw [packedInt_val n hn]
    omega
  dsimp only
  rw [arithmeticRunWithDims f input A B dims hshape, stateExcept_bind,
    arithmeticAllocate output dims n hn (arithmeticCheckedDims output dims n hn hd hprod) hs]
  by_cases hfit : n < 2 ^ 60
  · simp only [if_pos hfit]
    let out : HeapArray IntTy := ⟨output.arrays.length, .i64, dims.map (fun d => d.val.toNat),
      dims.map (fun d => ((1 : Int), d.val.toNat))⟩
    let memory := fun k => arithmeticOutputHeap output n (arithmeticSlots n k word)
    have hzero : arithmeticSlots n 0 word = List.replicate n none := by
      simp only [arithmeticSlots, Nat.not_lt_zero, ite_false, List.map_const', List.length_range]
    rw [← hzero]
    have hleft : ((arithmeticModel% arithmeticIterate) input A).run (memory 0) =
        (.ok (arithmeticBitCursor input A n 0), memory 0) :=
      arithmeticIterateAt input A (memory 0) n 0 ha hla (Nat.zero_le _)
    have hright : ((arithmeticModel% arithmeticIterate) input B).run (memory 0) =
        (.ok (arithmeticBitCursor input B n 0), memory 0) :=
      arithmeticIterateAt input B (memory 0) n 0 hb hlb (Nat.zero_le _)
    have hloop := arithmeticPairLoopRun f input A B out n memory ha hb hla hlb (by omega)
      (fun k hk => arithmeticOutputStep output out n k word rfl hn hk)
    change ((do
      let left ← (arithmeticModel% arithmeticIterate) input A
      let right ← (arithmeticModel% arithmeticIterate) input B
      let final ← forIn ({} : Lean.Loop) (none, left, right, int 1) (arithmeticPairStep f input A B out)
      match final.1 with
      | some returned => pure returned
      | none => pure out) : JuliaLean.base.array.MutationM I64 (HeapArray IntTy)).run
        (memory 0) = (.ok out, memory n)
    simp only [stateExcept_bind, hleft, hright, hloop, stateExcept_pure]
  · simp only [hfit, ite_false]

private theorem arithmeticReasonableDims {N : Nat} (input : Heap) (A : BitArray N)
    (hA : ArrayInput A) (h : Readable input A) :
    ∀ d ∈ bitArraySizeRanked A, 0 ≤ d.val ∧ d.val < 9223372036854775807 := by
  intro d hd
  have hnonneg := h.2.2.2.2.1 d hd
  refine ⟨hnonneg, ?_⟩
  by_cases hvector : N = 1
  · simp only [bitArraySizeRanked, hvector, ite_true, List.mem_singleton] at hd
    subst d
    have hlen := hA.2.2.1
    simp only [ReasonableJInt, ReasonableInt] at hlen
    omega
  · have hmax := h.2.2.2.2.2.1 hvector d hd
    exact hmax

private theorem arithmeticSlotsResult {N K : Nat}
    (f : JuliaLean.base.bitarray.Models1Group16.ArithmeticFunction) (input : Heap)
    (A : BitArray N) (B : BitArray K) (n : Nat)
    (ha : A.len.val.toNat = n) (hb : B.len.val.toNat = n) :
    arithmeticSlots n n (fun j => int (arithmeticValue f (bitAt input A j) (bitAt input B j))) =
      List.zipWith (fun a b => some (int (arithmeticValue f a b))) (bits input A) (bits input B) := by
  unfold bits arithmeticSlots
  rw [ha, hb]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_zipWith, Nat.min_self]
  · intro i hi hj
    have hbnd : i < n := by simpa only [List.length_map, List.length_range] using hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith, if_pos hbnd]

open JuliaLean.Proofs.base.array in
theorem BinaryArithmeticContractReasonable_proven : BinaryArithmeticContractReasonable := by
  intro N K f input output A B hAi hBi _ _ hA hB _
  have hcountA := hAi.1
  have hcountB := hBi.1
  change N ≤ 2 ^ 31 at hcountA
  change K ≤ 2 ^ 31 at hcountB
  have hsizeA := hA.2.2.2.1
  have hsizeB := hB.2.2.2.1
  have hrA : (bitArraySizeRanked A).length < 9223372036854775807 := by omega
  have hrB : (bitArraySizeRanked B).length < 9223372036854775807 := by omega
  let dims := if N < K then bitArraySizeRanked B else bitArraySizeRanked A
  let n := A.len.val.toNat
  have hn : A.len.val = (n : Int) := by have := hA.2.1; omega
  have hlim := hAi.2.2.1
  simp only [ReasonableJInt, ReasonableInt] at hlim
  have hlarge : ¬ (2 : Int) ^ 60 ≤ A.len.val := by omega
  have hfit : n < 2 ^ 60 := by omega
  dsimp only
  by_cases hshape : ArithmeticShapesCompatible (bitArraySizeRanked A) (bitArraySizeRanked B)
  · have hlen := arithmeticCompatibleLengths input A B hA hB hshape
    have hnb : B.len.val = (n : Int) := hlen.symm.trans hn
    have hprod : (dims.map (fun d => d.val.toNat)).prod = n := by
      dsimp only [dims]
      split
      · rw [hB.2.2.2.2.2.2.1, ← hlen]
      · exact hA.2.2.2.2.2.2.1
    have hdims : ∀ d ∈ dims, 0 ≤ d.val ∧ d.val < 9223372036854775807 := by
      dsimp only [dims]
      split
      · exact arithmeticReasonableDims input B hBi hB
      · exact arithmeticReasonableDims input A hAi hA
    have hpromote := arithmeticPromoteCompatible _ _ hrA hrB hshape
    rw [hsizeA, hsizeB] at hpromote
    have hrun := arithmeticCompatibleRun f input A B output dims n hA hB hn hnb hdims hprod hpromote
    dsimp only at hrun
    rw [if_pos hfit] at hrun
    let slots := arithmeticSlots n n (fun j => int (arithmeticValue f (bitAt input A j) (bitAt input B j)))
    have hslen : slots.length = n := by
      simp only [slots, arithmeticSlots, List.length_map, List.length_range]
    obtain ⟨hframe, hfresh, hvalid, hcontents⟩ := arithmeticOutputPost output n slots hslen hfit
    rw [hrun, if_neg (fun h => h hshape), if_neg hlarge]
    refine ⟨hframe, hfresh, rfl, rfl, by simp only [List.map_map, Function.comp_def],
      hvalid, hcontents.trans ?_⟩
    exact arithmeticSlotsResult f input A B n rfl (by omega)
  · obtain ⟨message, hpromote⟩ := arithmeticPromoteMismatch _ _ hrA hrB hshape
    have hrun : ((JuliaLean.base.bitarray.Models1Group16.binaryArithmetic f A B).run input).run output =
        (.error (.dimensionMismatch message), output) := by
      simp only [JuliaLean.base.bitarray.Models1Group16.binaryArithmetic, ReaderT.run,
        hpromote, stateExcept_bind, stateExcept_throw]
      rfl
    rw [hrun, if_pos hshape]
    exact ⟨⟨List.take_length, List.take_length⟩, ⟨message, rfl⟩, rfl⟩



end Models1Group16
namespace Models1Group16

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable
open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable
open JuliaLean.Derived.Topic9.Group10

private theorem nov21arithAllocVectorInput : ArrayInput allocTinyVector := by
  simp only [ArrayInput, allocTinyVector, List.length_cons, List.length_nil,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  decide

private theorem nov21arithAllocTrueInput : HeapInput allocExtraTrueHeap := by
  simp only [HeapInput, allocExtraTrueHeap, MutableMemory.initial,
    List.mem_cons, List.not_mem_nil, or_false,
    List.mem_append, List.mem_replicate, Option.some.injEq, reduceCtorEq,
    and_false, forall_eq_or_imp, forall_eq,
    List.length_cons, List.length_nil, List.length_append, List.length_replicate]
  all_goals decide

private theorem nov21arithEmptyIntInput : HeapInput allocEmptyIntHeap := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro slots hs
    cases hs
  · intro header hs
    cases hs

theorem UnaryMinusContractReasonable_refuted : ¬ UnaryMinusContractReasonable := by
  intro h
  unfold UnaryMinusContractReasonable at h
  let vector : BitArray 1 := allocTinyVector
  have hvector : ArrayInput vector := nov21arithAllocVectorInput
  have hreadable : Readable allocExtraTrueHeap vector := allocExtraTrueReadable
  have houtput : NativeIntStore allocEmptyIntHeap := allocEmptyIntValid
  with_reducible specialize h 1 allocExtraTrueHeap allocEmptyIntHeap vector hvector nov21arithAllocTrueInput nov21arithEmptyIntInput hreadable houtput
  dsimp only [vector] at h
  have hsmall : ¬ (2 : Int)^60 ≤ allocTinyVector.len.val := by decide
  simp only [if_neg hsmall, allocUnaryMinusBounds, and_false] at h

end Models1Group16
def entriesArith7 : List JuliaLean.Registry.Entry := [
  { id := "bitarray-unary-minus", juliaFile := "base/bitarray.jl",
    juliaFns := ["-(::BitArray)"],
    statement := "Unary minus preserves all old storage, allocates fresh native-Int output of the same ranked shape, and negates each logical Boolean; lengths >=2^60 retain the actual allocation ArgumentError before allocation.",
    source := "base/bitarray.jl:1145-1172; base/array.jl:631-653; src/genericmemory.c:55-73", issue := "Searched JuliaLang/julia issues and PRs; matches #64147; see bugs/bitarrays-vec-resize-alias.yaml", status := .refuted,
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.UnaryMinusContractReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.UnaryMinusContractReasonable_weaken,
    rstatus := .refuted, rthm := some ``_root_.JuliaLean.Proofs.base.bitarray.Models1Group16.UnaryMinusContractReasonable_refuted,
    prop := ``JuliaLean.Proofs.base.bitarray.Models1Group16.UnaryMinusContract, thm := some ``JuliaLean.Derived.Topic9.Group10.Models1G16UnaryMinus_refuted,
    notes := "Counterexample confirmed on Julia 1.13.2 and pinned master. Shared root cause and runtime evidence: bugs/bitarrays-vec-resize-alias.yaml." },
  { id := "bitarray-binary-arithmetic", juliaFile := "base/bitarray.jl",
    juliaFns := ["+(::BitArray, ::BitArray)", "-(::BitArray, ::BitArray)"],
    statement := "Generated addition/subtraction checks trailing-singleton shape compatibility before allocation, preserves native Int allocation failures, and returns fresh ranked elementwise Int results while preserving old input and output storage.",
    source := "base/bitarray.jl:1176-1190; base/indices.jl:108,139-186; base/bool.jl:145-146", status := .todo,
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.BinaryArithmeticContractReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.BinaryArithmeticContractReasonable_weaken,
    rstatus := .proven, rthm := some ``Models1Group16.BinaryArithmeticContractReasonable_proven,
    prop := ``JuliaLean.Proofs.base.bitarray.Models1Group16.BinaryArithmeticContract, thm := none,
    notes := "Statement defect: Two rank-typemax(Int) arrays with every dimension 1 and logical length 1 make promote_shape overflow the second-loop start rank + 1; Julia cannot construct the required typemax(Int)-entry shape tuples, so the statement needs each represented rank < typemax(Int)." }
]
namespace Models1Group16

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable
open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable

def SumColonContractReasonable : Prop :=
  ∀ (N : Nat) (s : Heap) (B : BitArray N),
    ArrayInput B → HeapInput s → Readable s B →
    let result := (JuliaLean.base.bitarray.Models1Group16.sumColon B).run s
    result.2 = s ∧
    match result.1 with
    | .ok n => n.val = ((bits s B).count true : Int)
    | .error _ => False

theorem SumColonContractReasonable_weaken : SumColonContract → SumColonContractReasonable := by
  intro h N s B _ _ hB
  apply h N s B hB

def MapNotContractReasonable : Prop :=
  ∀ (N : Nat) (s : Heap) (A : BitArray N), ArrayInput A → HeapInput s → Readable s A →
    NewArrayResult s A ((bits s A).map Bool.not) ((JuliaLean.base.bitarray.Models1Group16.mapNot A).run s)

theorem MapNotContractReasonable_weaken : MapNotContract → MapNotContractReasonable := by
  intro h N s A _ _ hA
  apply h N s A hA

def MapZeroContractReasonable : Prop :=
  ∀ (N : Nat) (s : Heap) (A : BitArray N), ArrayInput A → HeapInput s → Readable s A →
    let result := (JuliaLean.base.bitarray.Models1Group16.mapZero A).run s
    NewArrayResult s A (List.replicate A.len.val.toNat false) result ∧
    match result.1 with
    | .ok output => Packed result.2 output
    | .error _ => False

theorem MapZeroContractReasonable_weaken : MapZeroContract → MapZeroContractReasonable := by
  intro h N s A _ _ hA
  apply h N s A hA

theorem MapZeroContractReasonable_proven : MapZeroContractReasonable :=
  MapZeroContractReasonable_weaken MapZeroContract_proven

def MapOneContractReasonable : Prop :=
  ∀ (N : Nat) (s : Heap) (A : BitArray N), ArrayInput A → HeapInput s → Readable s A →
    let result := (JuliaLean.base.bitarray.Models1Group16.mapOne A).run s
    NewArrayResult s A (List.replicate A.len.val.toNat true) result ∧
    match result.1 with
    | .ok output => Packed result.2 output
    | .error _ => False

theorem MapOneContractReasonable_weaken : MapOneContract → MapOneContractReasonable := by
  intro h N s A _ _ hA
  apply h N s A hA

theorem MapOneContractReasonable_proven : MapOneContractReasonable :=
  MapOneContractReasonable_weaken MapOneContract_proven

def MapIdentityContractReasonable : Prop :=
  ∀ (N : Nat) (s : Heap) (A : BitArray N), ArrayInput A → HeapInput s → Readable s A →
    let result := (JuliaLean.base.bitarray.Models1Group16.mapIdentity A).run s
    NewArrayResult s A (bits s A) result ∧
    match result.1 with
    | .ok output => Packed s A → Packed result.2 output
    | .error _ => False

theorem MapIdentityContractReasonable_weaken : MapIdentityContract → MapIdentityContractReasonable := by
  intro h N s A _ _ hA
  apply h N s A hA

theorem MapIdentityContractReasonable_proven : MapIdentityContractReasonable :=
  MapIdentityContractReasonable_weaken MapIdentityContract_proven

def MapNotBangContractReasonable : Prop :=
  ∀ (D N : Nat) (s : Heap) (dest : BitArray D) (A : BitArray N),
    ArrayInput dest → ArrayInput A → HeapInput s →
    Readable s dest → Readable s A →
    let result := (JuliaLean.base.bitarray.Models1Group16.mapNotBang dest A).run s
    MutationFrame s result.2 dest.chunks ∧
    if dest.len.val < A.len.val then
      result.1 = .error (.dimensionMismatch "length of destination must be >= length of collection") ∧
      result.2 = s
    else SnapshotSafe s dest A →
      BangResult s dest (((bits s A).map Bool.not) ++ (bits s dest).drop A.len.val.toNat) result

theorem MapNotBangContractReasonable_weaken : MapNotBangContract → MapNotBangContractReasonable := by
  intro h D N s dest A _ _ _ hd hA
  apply h D N s dest A hd hA

def MapZeroBangContractReasonable : Prop :=
  ∀ (D N : Nat) (s : Heap) (dest : BitArray D) (A : BitArray N),
    ArrayInput dest → ArrayInput A → HeapInput s →
    Readable s dest → Readable s A →
    let result := (JuliaLean.base.bitarray.Models1Group16.mapZeroBang dest A).run s
    MutationFrame s result.2 dest.chunks ∧
    if dest.len.val < A.len.val then
      result.1 = .error (.dimensionMismatch "length of destination must be >= length of collection") ∧
      result.2 = s
    else BangResult s dest
      (List.replicate A.len.val.toNat false ++ (bits s dest).drop A.len.val.toNat) result

theorem MapZeroBangContractReasonable_weaken : MapZeroBangContract → MapZeroBangContractReasonable := by
  intro h D N s dest A _ _ _ hd hA
  apply h D N s dest A hd hA

def MapOneBangContractReasonable : Prop :=
  ∀ (D N : Nat) (s : Heap) (dest : BitArray D) (A : BitArray N),
    ArrayInput dest → ArrayInput A → HeapInput s →
    Readable s dest → Readable s A →
    let result := (JuliaLean.base.bitarray.Models1Group16.mapOneBang dest A).run s
    MutationFrame s result.2 dest.chunks ∧
    if dest.len.val < A.len.val then
      result.1 = .error (.dimensionMismatch "length of destination must be >= length of collection") ∧
      result.2 = s
    else BangResult s dest
      (List.replicate A.len.val.toNat true ++ (bits s dest).drop A.len.val.toNat) result

theorem MapOneBangContractReasonable_weaken : MapOneBangContract → MapOneBangContractReasonable := by
  intro h D N s dest A _ _ _ hd hA
  apply h D N s dest A hd hA

theorem constantMapImpliesZeroBang (h : ConstantMapPrefix) : MapZeroBangContract := by
  intro D N s dest A hd ha
  exact h D N s dest A false hd ha

theorem constantMapImpliesOneBang (h : ConstantMapPrefix) : MapOneBangContract := by
  intro D N s dest A hd ha
  exact h D N s dest A true hd ha

theorem MapZeroBangContract_proven : MapZeroBangContract :=
  constantMapImpliesZeroBang ConstantMapPrefix_proven

theorem MapOneBangContract_proven : MapOneBangContract :=
  constantMapImpliesOneBang ConstantMapPrefix_proven

theorem MapZeroBangContractReasonable_proven : MapZeroBangContractReasonable :=
  MapZeroBangContractReasonable_weaken MapZeroBangContract_proven

theorem MapOneBangContractReasonable_proven : MapOneBangContractReasonable :=
  MapOneBangContractReasonable_weaken MapOneBangContract_proven

def MapIdentityBangContractReasonable : Prop :=
  ∀ (D N : Nat) (s : Heap) (dest : BitArray D) (A : BitArray N),
    ArrayInput dest → ArrayInput A → HeapInput s →
    Readable s dest → Readable s A →
    let result := (JuliaLean.base.bitarray.Models1Group16.mapIdentityBang dest A).run s
    MutationFrame s result.2 dest.chunks ∧
    if dest.len.val < A.len.val then result.1 = .error .bounds ∧ result.2 = s
    else SnapshotSafe s dest A →
      BangResult s dest (bits s A ++ (bits s dest).drop A.len.val.toNat) result

theorem MapIdentityBangContractReasonable_weaken : MapIdentityBangContract → MapIdentityBangContractReasonable := by
  intro h D N s dest A _ _ _ hd hA
  apply h D N s dest A hd hA

def MapBinaryContractReasonable : Prop :=
  ∀ (N K : Nat) (f : JuliaLean.base.bitarray.Models1Group16.BinaryFunction) (s : Heap)
    (A : BitArray N) (B : BitArray K),
    ArrayInput A → ArrayInput B → HeapInput s → Readable s A → Readable s B →
    let result := (JuliaLean.base.bitarray.Models1Group16.mapBinary f A B).run s
    if N = K ∧ 1 < N ∧ bitArraySizeRanked A ≠ bitArraySizeRanked B then
      (∃ message, result.1 = .error (.dimensionMismatch message)) ∧ result.2 = s
    else
      PreservesExisting s result.2 ∧
      match result.1 with
      | .ok output =>
          s.arrays[output.chunks]? = none ∧
          output.len.val = min A.len.val B.len.val ∧
          bitArraySizeRanked output = binaryExpectedShape A B ∧
          bits result.2 output = List.zipWith (binaryTruth f) (bits s A) (bits s B) ∧
          Packed result.2 output
      | .error _ => False

theorem MapBinaryContractReasonable_weaken : MapBinaryContract → MapBinaryContractReasonable := by
  intro h N K f s A B _ _ _ hA hB
  apply h N K f s A B hA hB

def MapBinaryBangContractReasonable : Prop :=
  ∀ (D N K : Nat) (f : JuliaLean.base.bitarray.Models1Group16.BinaryFunction) (s : Heap)
    (dest : BitArray D) (A : BitArray N) (B : BitArray K),
    ArrayInput dest → ArrayInput A → ArrayInput B → HeapInput s →
    Readable s dest → Readable s A → Readable s B →
    let result := (JuliaLean.base.bitarray.Models1Group16.mapBinaryBang f dest A B).run s
    let n := min A.len.val.toNat B.len.val.toNat
    MutationFrame s result.2 dest.chunks ∧
    if dest.len.val < min A.len.val B.len.val then
      result.1 = .error (.dimensionMismatch "length of destination must be >= length of smallest input collection") ∧
      result.2 = s
    else SnapshotSafe s dest A → SnapshotSafe s dest B →
      BangResult s dest
        (List.zipWith (binaryTruth f) (bits s A) (bits s B) ++ (bits s dest).drop n) result

theorem MapBinaryBangContractReasonable_weaken : MapBinaryBangContract → MapBinaryBangContractReasonable := by
  intro h D N K f s dest A B _ _ _ _ hd hA hB
  apply h D N K f s dest A B hd hA hB

end Models1Group16
namespace Models1Group16

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable
open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable
open JuliaLean.Derived.Topic9.Group10

private theorem nov21arithMapsSourceInput : ArrayInput mapsShortSource := by
  simp only [ArrayInput, mapsShortSource, List.length_cons, List.length_nil,
    List.mem_cons, List.not_mem_nil, or_false, or_self, forall_eq]
  decide

private theorem nov21arithMapsDestinationInput : ArrayInput mapsLongDestination := by
  simp only [ArrayInput, mapsLongDestination, List.length_cons, List.length_nil,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  decide

private theorem nov21arithMapsHeapInput (first second : U64)
    (hf : ReasonableJInt first) (hs : ReasonableJInt second) :
    HeapInput (mapsExampleHeap first second) := by
  simp only [HeapInput, mapsExampleHeap, List.mem_cons, List.not_mem_nil,
    or_false, or_self, forall_eq_or_imp, forall_eq, Option.some.injEq,
    List.length_cons, List.length_nil]
  simp_all only [hf, hs, and_true]
  all_goals decide

private theorem nov21arithAllocZeroInput : HeapInput allocExtraZeroHeap := by
  simp only [HeapInput, allocExtraZeroHeap, MutableMemory.initial,
    List.mem_cons, List.not_mem_nil, or_false, or_self,
    List.mem_append, List.mem_replicate, Option.some.injEq, reduceCtorEq,
    and_false, forall_eq_or_imp, forall_eq,
    List.length_cons, List.length_nil, List.length_append, List.length_replicate]
  all_goals decide

private theorem nov21arithIdentitySecond :
    (bits ((JuliaLean.base.bitarray.Models1Group16.mapIdentityBang
      mapsLongDestination mapsShortSource).run
        (mapsExampleHeap (u64 2) (u64 0))).2 mapsLongDestination)[1]? = some false := by
  rfl

private theorem nov21arithBinarySecond :
    (bits ((JuliaLean.base.bitarray.Models1Group16.mapBinaryBang .bitOr
      mapsLongDestination mapsShortSource mapsShortSource).run
        (mapsExampleHeap (u64 2) (u64 0))).2 mapsLongDestination)[1]? = some false := by
  rfl

private theorem nov21arithSumRun :
    ((JuliaLean.base.bitarray.Models1Group16.sumColon allocTinyVector).run
      allocExtraTrueHeap).1 = .ok (int 1) := by
  decide

theorem SumColonContractReasonable_refuted : ¬ SumColonContractReasonable := by
  intro h
  have hx := (h 1 allocExtraTrueHeap allocTinyVector
    nov21arithAllocVectorInput nov21arithAllocTrueInput allocExtraTrueReadable).2
  change (match ((JuliaLean.base.bitarray.Models1Group16.sumColon allocTinyVector).run
      allocExtraTrueHeap).1 with
    | .ok n => n.val = ((bits allocExtraTrueHeap allocTinyVector).count true : Int)
    | .error _ => False) at hx
  rw [nov21arithSumRun] at hx
  change (1 : Int) = 0 at hx
  exact (by decide : (1 : Int) ≠ 0) hx

theorem MapNotContractReasonable_refuted : ¬ MapNotContractReasonable := by
  intro h
  have hx := h 1 allocExtraZeroHeap allocTinyVector
    nov21arithAllocVectorInput nov21arithAllocZeroInput allocExtraZeroReadable
  have hr : ((JuliaLean.base.bitarray.Models1Group16.mapNot allocTinyVector).run
      allocExtraZeroHeap).1 = .error .bounds := by rfl
  unfold NewArrayResult at hx
  rw [hr] at hx
  exact hx.2

theorem MapNotBangContractReasonable_refuted : ¬ MapNotBangContractReasonable := by
  intro h
  have observed := h 1 2 (mapsExampleHeap (u64 0) (u64 0))
    mapsLongDestination mapsShortSource
    nov21arithMapsDestinationInput nov21arithMapsSourceInput
    (nov21arithMapsHeapInput _ _ (by decide) (by decide))
    (mapsLongDestinationReadable _ _) (mapsShortSourceReadable _ _)
  have enough : ¬ mapsLongDestination.len.val < mapsShortSource.len.val := by decide
  have values := ((if_neg enough).mp observed.2) (mapsIndependentWindows _ _)
  have second := congrArg (fun xs : List Bool => xs[1]?) values.2.1
  rw [mapsNotBangSecondBit] at second
  change some true = some false at second
  cases second

theorem MapIdentityBangContractReasonable_refuted : ¬ MapIdentityBangContractReasonable := by
  intro h
  have observed := h 1 2 (mapsExampleHeap (u64 2) (u64 0))
    mapsLongDestination mapsShortSource
    nov21arithMapsDestinationInput nov21arithMapsSourceInput
    (nov21arithMapsHeapInput _ _ (by decide) (by decide))
    (mapsLongDestinationReadable _ _) (mapsShortSourceReadable _ _)
  have enough : ¬ mapsLongDestination.len.val < mapsShortSource.len.val := by decide
  have values := ((if_neg enough).mp observed.2) (mapsIndependentWindows _ _)
  have second := congrArg (fun xs : List Bool => xs[1]?) values.2.1
  rw [nov21arithIdentitySecond] at second
  change some false = some true at second
  cases second

theorem MapBinaryContractReasonable_refuted : ¬ MapBinaryContractReasonable := by
  intro h
  have observed := h 2 2 .bitOr (mapsExampleHeap (u64 0) (u64 0))
    mapsShortSource mapsShortSource
    nov21arithMapsSourceInput nov21arithMapsSourceInput
    (nov21arithMapsHeapInput _ _ (by decide) (by decide))
    (mapsShortSourceReadable _ _) (mapsShortSourceReadable _ _)
  have sameShape : ¬ (2 = 2 ∧ 1 < 2 ∧
      bitArraySizeRanked mapsShortSource ≠ bitArraySizeRanked mapsShortSource) := by
    intro incompatible
    exact incompatible.2.2 rfl
  have success := ((if_neg sameShape).mp observed).2
  rw [mapsBinaryAllocationError] at success
  exact success

theorem MapBinaryBangContractReasonable_refuted : ¬ MapBinaryBangContractReasonable := by
  intro h
  have observed := h 1 2 2 .bitOr (mapsExampleHeap (u64 2) (u64 0))
    mapsLongDestination mapsShortSource mapsShortSource
    nov21arithMapsDestinationInput nov21arithMapsSourceInput nov21arithMapsSourceInput
    (nov21arithMapsHeapInput _ _ (by decide) (by decide))
    (mapsLongDestinationReadable _ _) (mapsShortSourceReadable _ _)
    (mapsShortSourceReadable _ _)
  have enough : ¬ mapsLongDestination.len.val <
      min mapsShortSource.len.val mapsShortSource.len.val := by decide
  have values := ((if_neg enough).mp observed.2)
    (mapsIndependentWindows _ _) (mapsIndependentWindows _ _)
  have second := congrArg (fun xs : List Bool => xs[1]?) values.2.1
  rw [nov21arithBinarySecond] at second
  change some false = some true at second
  cases second

end Models1Group16
def entriesArith8 : List JuliaLean.Registry.Entry := [
  { id := "bitarray-sum-colon", juliaFile := "base/bitarray.jl",
    juliaFns := ["_sum(::BitArray, ::Colon)"],
    statement := "Whole-array Boolean sum equals the mathematical number of logical true bits and leaves the complete heap unchanged, including readable alias states.",
    source := "base/bitarray.jl:1722", issue := "Searched JuliaLang/julia issues and PRs; matches #64147; see bugs/bitarrays-vec-resize-alias.yaml", status := .refuted,
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.SumColonContractReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.SumColonContractReasonable_weaken,
    rstatus := .refuted, rthm := some ``_root_.JuliaLean.Proofs.base.bitarray.Models1Group16.SumColonContractReasonable_refuted,
    prop := ``JuliaLean.Proofs.base.bitarray.Models1Group16.SumColonContract, thm := some ``JuliaLean.Derived.Topic9.Group10.Models1G16SumColon_refuted,
    notes := "Counterexample confirmed on Julia 1.13.2 and pinned master. Shared root cause and runtime evidence: bugs/bitarrays-vec-resize-alias.yaml." },
  { id := "bitarray-map-not", juliaFile := "base/bitarray.jl",
    juliaFns := ["map(!, ::BitArray)", "map(~, ::BitArray)"],
    statement := "Allocating complement preserves actual ranked shape, creates fresh storage, complements each logical bit and leaves all pre-existing objects unchanged.",
    source := "base/bitarray.jl:1756", issue := "Searched JuliaLang/julia issues and PRs; matches #64147; see bugs/bitarrays-vec-resize-alias.yaml", status := .refuted,
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.MapNotContractReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.MapNotContractReasonable_weaken,
    rstatus := .refuted, rthm := some ``_root_.JuliaLean.Proofs.base.bitarray.Models1Group16.MapNotContractReasonable_refuted,
    prop := ``JuliaLean.Proofs.base.bitarray.Models1Group16.MapNotContract, thm := some ``JuliaLean.Derived.Topic9.Group10.Models1G16MapNot_refuted,
    notes := "Counterexample confirmed on Julia 1.13.2 and pinned master. Shared root cause and runtime evidence: bugs/bitarrays-vec-resize-alias.yaml." },
  { id := "bitarray-map-zero", juliaFile := "base/bitarray.jl",
    juliaFns := ["map(zero, ::BitArray)"],
    statement := "Allocating zero-map creates a fresh fully packed false array with the same logical length and ranked shape, preserving all old storage.",
    source := "base/bitarray.jl:1757", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.MapZeroContractReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.MapZeroContractReasonable_weaken,
    rstatus := .proven,
    rthm := some ``Models1Group16.MapZeroContractReasonable_proven,
    prop := ``Models1Group16.MapZeroContract, thm := some ``Models1Group16.MapZeroContract_proven },
  { id := "bitarray-map-one", juliaFile := "base/bitarray.jl",
    juliaFns := ["map(one, ::BitArray)"],
    statement := "Allocating one-map returns a fresh fully packed all-true array of the same ranked shape, preserving every old object and alias.",
    source := "base/bitarray.jl:1758; required Bool fill dependency368-379", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.MapOneContractReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.MapOneContractReasonable_weaken,
    rstatus := .proven,
    rthm := some ``Models1Group16.MapOneContractReasonable_proven,
    prop := ``Models1Group16.MapOneContract, thm := some ``Models1Group16.MapOneContract_proven },
  { id := "bitarray-map-identity", juliaFile := "base/bitarray.jl",
    juliaFns := ["map(identity, ::BitArray)"],
    statement := "Allocating identity-map returns an independent logical copy of the actual ranked shape and preserves every pre-existing memory and header.",
    source := "base/bitarray.jl:1759", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.MapIdentityContractReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.MapIdentityContractReasonable_weaken,
    rstatus := .proven,
    rthm := some ``Models1Group16.MapIdentityContractReasonable_proven,
    prop := ``Models1Group16.MapIdentityContract, thm := some ``Models1Group16.MapIdentityContract_proven },
  { id := "bitarray-map-not-bang", juliaFile := "base/bitarray.jl",
    juliaFns := ["map!(!, ::BitArray, ::BitArray)", "map!(~, ::BitArray, ::BitArray)"],
    statement := "Complement-map! supports independent ranks, rejects short destinations before mutation, preserves the suffix and destination frame, and supports identical-view aliases.",
    source := "base/bitarray.jl:1761,1795-1813", issue := "Searched JuliaLang/julia issues and PRs; matches #64147; see bugs/bitarrays-vec-resize-alias.yaml", status := .refuted,
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.MapNotBangContractReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.MapNotBangContractReasonable_weaken,
    rstatus := .refuted, rthm := some ``_root_.JuliaLean.Proofs.base.bitarray.Models1Group16.MapNotBangContractReasonable_refuted,
    prop := ``JuliaLean.Proofs.base.bitarray.Models1Group16.MapNotBangContract, thm := some ``JuliaLean.Derived.Topic9.Group10.Models1G16MapNotBang_refuted,
    notes := "Counterexample confirmed on Julia 1.13.2 and pinned master. Shared root cause and runtime evidence: bugs/bitarrays-vec-resize-alias.yaml." },
  { id := "bitarray-map-zero-bang", juliaFile := "base/bitarray.jl",
    juliaFns := ["map!(zero, ::BitArray, ::BitArray)"],
    statement := "Constant-zero map! overwrites precisely the affected logical prefix, preserves the suffix and physical frame, and handles arbitrary source aliases.",
    source := "base/bitarray.jl:1762,1789-1793", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.MapZeroBangContractReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.MapZeroBangContractReasonable_weaken,
    rstatus := .proven, rthm := some ``Models1Group16.MapZeroBangContractReasonable_proven,
    prop := ``Models1Group16.MapZeroBangContract, thm := some ``Models1Group16.MapZeroBangContract_proven },
  { id := "bitarray-map-one-bang", juliaFile := "base/bitarray.jl",
    juliaFns := ["map!(one, ::BitArray, ::BitArray)"],
    statement := "Constant-one map! overwrites precisely the affected logical prefix, preserves the suffix and physical frame, and handles arbitrary source aliases.",
    source := "base/bitarray.jl:1763,1789-1793", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.MapOneBangContractReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.MapOneBangContractReasonable_weaken,
    rstatus := .proven, rthm := some ``Models1Group16.MapOneBangContractReasonable_proven,
    prop := ``Models1Group16.MapOneBangContract, thm := some ``Models1Group16.MapOneBangContract_proven },
  { id := "bitarray-map-identity-bang", juliaFile := "base/bitarray.jl",
    juliaFns := ["map!(identity, ::BitArray, ::BitArray)"],
    statement := "Identity map! copies the source logical prefix, leaves the destination suffix unchanged on documented snapshot-safe inputs, and reports BoundsError before writing a short destination.",
    source := "base/bitarray.jl:1764,429-447", issue := "Searched JuliaLang/julia issues and PRs; matches #64147; see bugs/bitarrays-vec-resize-alias.yaml", status := .refuted,
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.MapIdentityBangContractReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.MapIdentityBangContractReasonable_weaken,
    rstatus := .refuted, rthm := some ``_root_.JuliaLean.Proofs.base.bitarray.Models1Group16.MapIdentityBangContractReasonable_refuted,
    prop := ``JuliaLean.Proofs.base.bitarray.Models1Group16.MapIdentityBangContract, thm := some ``JuliaLean.Derived.Topic9.Group10.Models1G16MapIdentityBang_refuted,
    notes := "Counterexample confirmed on Julia 1.13.2 and pinned master. Shared root cause and runtime evidence: bugs/bitarrays-vec-resize-alias.yaml." },
  { id := "bitarray-map-binary", juliaFile := "base/bitarray.jl",
    juliaFns := ["map(::$T, ::BitArray, ::BitArray) [all fifteen generated tags]"],
    statement := "Every generated binary map preserves old storage, allocates a fresh packed result with the source-defined rank and shape, and maps the shorter logical input; incompatible equal-rank multidimensional shapes throw before allocation.",
    source := "base/bitarray.jl:1766-1787; base/iterators.jl:71-75,413-416; base/indices.jl:192-204", issue := "Searched JuliaLang/julia issues and PRs; matches #64147; see bugs/bitarrays-vec-resize-alias.yaml", status := .refuted,
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.MapBinaryContractReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.MapBinaryContractReasonable_weaken,
    rstatus := .refuted, rthm := some ``_root_.JuliaLean.Proofs.base.bitarray.Models1Group16.MapBinaryContractReasonable_refuted,
    prop := ``JuliaLean.Proofs.base.bitarray.Models1Group16.MapBinaryContract, thm := some ``JuliaLean.Derived.Topic9.Group10.Models1G16MapBinary_refuted,
    notes := "Counterexample confirmed on Julia 1.13.2 and pinned master. Shared root cause and runtime evidence: bugs/bitarrays-vec-resize-alias.yaml." },
  { id := "bitarray-map-binary-bang", juliaFile := "base/bitarray.jl",
    juliaFns := ["map!(::$T, ::BitArray, ::BitArray, ::BitArray) [all fifteen generated tags]"],
    statement := "Every generated binary map! checks destination capacity before mutation, maps the shortest prefix, preserves the destination suffix and physical frame, and supports independent ranks and documented aliases.",
    source := "base/bitarray.jl:1766-1778,1814-1835; base/abstractarray.jl:3563-3568", issue := "Searched JuliaLang/julia issues and PRs; matches #64147; see bugs/bitarrays-vec-resize-alias.yaml", status := .refuted,
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.MapBinaryBangContractReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.MapBinaryBangContractReasonable_weaken,
    rstatus := .refuted, rthm := some ``_root_.JuliaLean.Proofs.base.bitarray.Models1Group16.MapBinaryBangContractReasonable_refuted,
    prop := ``JuliaLean.Proofs.base.bitarray.Models1Group16.MapBinaryBangContract, thm := some ``JuliaLean.Derived.Topic9.Group10.Models1G16MapBinaryBang_refuted,
    notes := "Counterexample confirmed on Julia 1.13.2 and pinned master. Shared root cause and runtime evidence: bugs/bitarrays-vec-resize-alias.yaml." }
]
namespace Models1Group15

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable
open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.base.bitarray.Models1Group15
open JuliaLean.Proofs.base.bitarray.Part1Reasonable

def PushBoolFrameAndCommittedLengthReasonable : Prop :=
  ∀ (runtime : AllocationData) (target : Ref 1) (B : BitVector) (item : Bool)
    (state : ObjectState),
    RuntimeInput runtime → ReferenceInput target → ArrayInput B → ObjectInput state →
    ObjectContains state target B →
    let result := (JuliaLean.base.bitarray.Models1Group15.pushBool runtime target item).run state
    let newLength := int (B.len.val + 1)
    VectorMutationFrame state result.2 target B newLength ∧
    (match result.1 with
     | .ok returned => returned = target ∧
         ∃ updated : BitVector, ObjectContains result.2 target updated ∧ updated.len = newLength
     | .error _ => True) ∧
    (B.len.val % 64 ≠ 0 →
      ∃ updated : BitVector, ObjectContains result.2 target updated ∧ updated.len = newLength)

theorem PushBoolFrameAndCommittedLengthReasonable_weaken :
    PushBoolFrameAndCommittedLength → PushBoolFrameAndCommittedLengthReasonable := by
  intro h runtime target B item state _ _ _ _ hB
  apply h runtime target B item state hB

theorem PushBoolFrameAndCommittedLengthReasonable_proven : PushBoolFrameAndCommittedLengthReasonable :=
  PushBoolFrameAndCommittedLengthReasonable_weaken
    JuliaLean.Derived.Topic9.Group5.PushBoolFrameAndCommittedLength_proven

def PushBoolAppendOneAndNativeLimitsReasonable : Prop :=
  ∀ (runtime : AllocationData) (target : Ref 1) (B : BitVector) (item : Bool)
    (state : ObjectState),
    RuntimeInput runtime → ReferenceInput target → ArrayInput B → ObjectInput state →
    ObjectContains state target B →
    AllocationInput runtime state.memory → NativeRawChunkMemory state.memory →
    ConsistentPackedArray state.memory B → B.len.val < IntTy.max .i64 →
    let result := (JuliaLean.base.bitarray.Models1Group15.pushBool runtime target item).run state
    if GrowthExceedsNativeByteLimit state.memory B.chunks ((B.len.val.toNat + 1 + 63) / 64) then
      result.1 = .error (.argument JuliaLean.base.array.genericMemorySizeMessage) ∧ result.2 = state
    else result.1 = .ok target ∧
      ∃ updated : BitVector, ObjectContains result.2 target updated ∧
        updated.len.val = B.len.val + 1 ∧ updated.chunks = B.chunks ∧ updated.dims = B.dims ∧
        ConsistentPackedArray result.2.memory updated ∧
        PackedBitValue result.2.memory updated B.len.val.toNat = some (if item then 1 else 0) ∧
        (∀ position : Nat, position < B.len.val.toNat →
          PackedBitValue result.2.memory updated position = PackedBitValue state.memory B position)

theorem PushBoolAppendOneAndNativeLimitsReasonable_weaken :
    PushBoolAppendOneAndNativeLimits → PushBoolAppendOneAndNativeLimitsReasonable := by
  intro h runtime target B item state _ _ _ _ hB
  apply h runtime target B item state hB

theorem PushBoolAppendOneAndNativeLimitsReasonable_proven : PushBoolAppendOneAndNativeLimitsReasonable :=
  PushBoolAppendOneAndNativeLimitsReasonable_weaken
    JuliaLean.Derived.Topic9.Group5.PushBoolAppendOneAndNativeLimits_proven

end Models1Group15
def entriesArith9 : List JuliaLean.Registry.Entry := [
  { id := "bitarray-push-bool-frame", juliaFile := "base/bitarray.jl",
    juliaFns := ["push!(B::BitVector, item) [Bool specialization]"],
    statement := "Bool-valued push retains target identity and the global mutation frame. Its length field uses native wrapping; whenever no chunk growth is needed, that new length is committed before a possible scalar-write error, including alias-underbacked inputs.",
    source := "base/bitarray.jl:739-755; base/array.jl:1326-1349", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models1Group15.PushBoolFrameAndCommittedLengthReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models1Group15.PushBoolFrameAndCommittedLengthReasonable_weaken,
    rstatus := .proven, rthm := some ``Models1Group15.PushBoolFrameAndCommittedLengthReasonable_proven,
    prop := ``JuliaLean.Proofs.base.bitarray.Models1Group15.PushBoolFrameAndCommittedLength,
    thm := some ``JuliaLean.Derived.Topic9.Group5.PushBoolFrameAndCommittedLength_proven },
  { id := "bitarray-push-bool-values", juliaFile := "base/bitarray.jl",
    juliaFns := ["push!(B::BitVector, item) [Bool specialization]"],
    statement := "Below native maximum length, Bool push appends the requested Boolean, preserves all old logical elements and zero padding, and returns the same mutable object. The full native capacity and offset domain is included, with exact no-mutation GenericMemory size errors when required growth exceeds the byte limit.",
    source := "base/bitarray.jl:739-755,1-23; base/array.jl:1326-1349; src/genericmemory.c:55-73", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models1Group15.PushBoolAppendOneAndNativeLimitsReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models1Group15.PushBoolAppendOneAndNativeLimitsReasonable_weaken,
    rstatus := .proven, rthm := some ``Models1Group15.PushBoolAppendOneAndNativeLimitsReasonable_proven,
    prop := ``JuliaLean.Proofs.base.bitarray.Models1Group15.PushBoolAppendOneAndNativeLimits,
    thm := some ``JuliaLean.Derived.Topic9.Group5.PushBoolAppendOneAndNativeLimits_proven },
  { id := "bitarray-push-bool-native-wrap", juliaFile := "base/bitarray.jl",
    juliaFns := ["push!(B::BitVector, item) [Bool specialization]"],
    statement := "At typemax(Int) length, push stores typemin(Int). False returns without touching chunks. True passes the rank-one unsigned bounds check and addresses chunk 2^57, bit 63: readable backing permits that bit write and a successful return; missing or short backing yields BoundsError, and explicit unassigned raw cells yield undefinedReference. Every outcome retains the wrapped length and preserves other object headers; failed writes preserve the backing heap.",
    source := "base/bitarray.jl:122,675-692,745-754; base/abstractarray.jl:100-103,141,396,753", status := .proven,
    prop := ``JuliaLean.Proofs.base.bitarray.Models1Group15.PushBoolNativeLengthWrap, thm := some ``JuliaLean.Derived.Topic9.Group5.Models1G15PushBoolNativeWrap_proven,
    notes := "Extreme source-behavior invariant of the useful Bool specialization. Full physical capacity and malformed-boundary outcomes are classified without a convenient size restriction; 2^57 UInt64 words are within the native byte bound. Explicit unassigned-cell errors describe the existing Option-memory boundary, not native uninitialized UInt64 values. This is not a claimed documented correctness guarantee or a runtime-confirmed Julia defect." }
]
def entriesArith10 : List JuliaLean.Registry.Entry := [
  { id := "bitarray-reused-mask-low-bits", juliaFile := "base/bitarray.jl",
    juliaFns := ["_msk_end(l::Int)", "_msk_end(B::BitArray)"],
    statement := "For every native signed length, both mask spellings return the low remainder bits set, with a full word when the length is divisible by 64.",
    source := "base/bitarray.jl:118-119", status := .proven,
    prop := ``JuliaLean.Proofs.base.bitarray.Models1Group15.ReusedMaskEndLowBits,
    thm := some ``JuliaLean.Derived.Topic9.Group5.Models1G15ReusedMaskLowBits_proven },
  { id := "bitarray-reused-chunk-address-full", juliaFile := "base/bitarray.jl",
    juliaFns := ["get_chunks_id(i::Int)"],
    statement := "Every signed scalar index maps to the mathematical quotient and remainder of its two's-complement wrapped predecessor.",
    source := "base/bitarray.jl:122", status := .proven,
    prop := ``JuliaLean.Proofs.base.bitarray.Models1Group15.ReusedChunkAddressFull,
    thm := some ``JuliaLean.Derived.Topic9.Group5.Models1G15ReusedChunkAddressFull_proven }
]
end JuliaLean.Proofs.base.bitarray


namespace JuliaLean.Proofs.base.bitarray

namespace Part1Map

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable
open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.base.bitarray.Models1Group15
open JuliaLean.Proofs.base.bitarray
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic2.Group4
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group1
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group2
open JuliaLean.Derived.Topic5.Group1
open _root_.JuliaLean.Derived.Topic5.Group4 (mtx_run_bind_ok)


private theorem mpRunBind {S α β : Type}
    (action : ExceptT Error (StateM S) α)
    (next : α → ExceptT Error (StateM S) β) (s : S) :
    (action >>= next).run s =
      match action.run s with
      | (.ok value, after) => (next value).run after
      | (.error error, after) => (.error error, after) := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases action s with
  | mk result after => cases result <;> rfl

private theorem mpRunPure {S α : Type} (value : α) (s : S) :
    (pure value : ExceptT Error (StateM S) α).run s = (.ok value, s) := rfl

private theorem mpRunGet {S : Type} (s : S) :
    (get : ExceptT Error (StateM S) S).run s = (.ok s, s) := rfl

private theorem mpLiftRun {α : Type} (action : BitMutationM α)
    (s : State) (headers : List (Sigma BitArray)) :
    (liftBit action).run ⟨s, headers⟩ =
      ((action.run s).1, ⟨(action.run s).2, headers⟩) := by
  simp only [liftBit, mpRunBind, mpRunGet]
  cases h : action.run s with
  | mk result after => cases result <;> rfl

private theorem mpLiftPure {α : Type} (value : α) :
    liftBit (pure value : BitMutationM α) = (pure value : ObjectM α) := by
  funext s
  cases s
  rfl

private theorem mpLiftBind {α β : Type} (action : BitMutationM α)
    (next : α → BitMutationM β) :
    liftBit (action >>= next) = (liftBit action >>= fun value => liftBit (next value)) := by
  funext state
  rcases state with ⟨s, headers⟩
  change (liftBit (action >>= next)).run ⟨s, headers⟩ =
    (liftBit action >>= fun value => liftBit (next value)).run ⟨s, headers⟩
  simp only [mpLiftRun, mpRunBind]
  cases h : action.run s with
  | mk result after => cases result <;> simp only [mpLiftRun, Prod.fst, Prod.snd]

private theorem mpLiftForIn {ι β : Type} (indices : List ι)
    (body : ι → β → BitMutationM (ForInStep β)) :
    ∀ initial : β,
      liftBit (forIn indices initial body) =
        forIn indices initial (fun i value => liftBit (body i value)) := by
  induction indices with
  | nil => intro initial; simp only [List.forIn_nil, mpLiftPure]
  | cons i indices ih =>
    intro initial
    rw [List.forIn_cons, List.forIn_cons, mpLiftBind]
    apply congrArg (fun next => liftBit (body i initial) >>= next)
    funext step
    cases step with
    | done value => exact mpLiftPure value
    | yield value => exact ih value

private theorem mpAssign (chunks : Nat) (i : I64) (word : U64) :
    assignMappedWord (⟨some, pure, some⟩ : WordAssignment U64 U64) chunks i word =
      liftBit (mutableSet chunks word i) := by
  simp [assignMappedWord, mutableSet, setindexTyped, mpLiftBind, mpLiftPure, bind_assoc, pure_bind, bind_pure]

private def mpUnaryAction (f : U64 → U64) (dest source : Nat)
    (i : I64) : BitMutationM Unit := do
  let value ← mutableGet source i
  mutableSet dest (f value) i

private def mpBinaryAction (f : U64 → U64 → U64) (dest left right : Nat)
    (i : I64) : BitMutationM Unit := do
  let a ← mutableGet left i
  let b ← mutableGet right i
  mutableSet dest (f a b) i

private def mpUnaryBody (f : U64 → U64) (dest source : Nat)
    (i : I64) (_ : PUnit) : BitMutationM (ForInStep PUnit) := do
  mpUnaryAction f dest source i
  pure (.yield PUnit.unit)

private def mpBinaryBody (f : U64 → U64 → U64) (dest left right : Nat)
    (i : I64) (_ : PUnit) : BitMutationM (ForInStep PUnit) := do
  mpBinaryAction f dest left right i
  pure (.yield PUnit.unit)

private theorem mpUnaryBodyLift (f : U64 → U64) (dest source : Nat) (i : I64) :
    (do
      let value ← (pure (f (← liftBit (mutableGet source i))) : ObjectM U64)
      assignMappedWord (⟨some, pure, some⟩ : WordAssignment U64 U64) dest i value
      pure (.yield PUnit.unit)) =
    liftBit (mpUnaryBody f dest source i PUnit.unit) := by
  simp only [mpUnaryBody, mpUnaryAction, mpAssign, bind_assoc, pure_bind, map_eq_pure_bind,
    mpLiftBind, mpLiftPure]

private theorem mpBinaryBodyLift (f : U64 → U64 → U64) (dest left right : Nat) (i : I64) :
    (do
      let a ← liftBit (mutableGet left i)
      let b ← liftBit (mutableGet right i)
      let value ← (pure (f a b) : ObjectM U64)
      assignMappedWord (⟨some, pure, some⟩ : WordAssignment U64 U64) dest i value
      pure (.yield PUnit.unit)) =
    liftBit (mpBinaryBody f dest left right i PUnit.unit) := by
  simp only [mpBinaryBody, mpBinaryAction, mpAssign, bind_assoc, pure_bind, map_eq_pure_bind,
    mpLiftBind, mpLiftPure]

private theorem mpUnaryLoopLift (f : U64 → U64) (dest source : Nat) (indices : List I64)
    (s out : State) (headers : List (Sigma BitArray))
    (h : (forIn indices PUnit.unit (mpUnaryBody f dest source)).run s =
      (.ok PUnit.unit, out)) :
    (forIn indices PUnit.unit (fun i _ => do
      let value ← (pure (f (← liftBit (mutableGet source i))) : ObjectM U64)
      assignMappedWord (⟨some, pure, some⟩ : WordAssignment U64 U64) dest i value
      pure (.yield PUnit.unit))).run ⟨s, headers⟩ =
        (.ok PUnit.unit, ⟨out, headers⟩) := by
  rw [show (fun i (_ : PUnit) => do
      let value ← (pure (f (← liftBit (mutableGet source i))) : ObjectM U64)
      assignMappedWord (⟨some, pure, some⟩ : WordAssignment U64 U64) dest i value
      pure (.yield PUnit.unit)) =
      (fun i a => liftBit (mpUnaryBody f dest source i a)) from
    by funext i a; cases a; exact mpUnaryBodyLift f dest source i]
  rw [← mpLiftForIn, mpLiftRun, h]

private theorem mpBinaryLoopLift (f : U64 → U64 → U64) (dest left right : Nat)
    (indices : List I64) (s out : State) (headers : List (Sigma BitArray))
    (h : (forIn indices PUnit.unit (mpBinaryBody f dest left right)).run s =
      (.ok PUnit.unit, out)) :
    (forIn indices PUnit.unit (fun i _ => do
      let a ← liftBit (mutableGet left i)
      let b ← liftBit (mutableGet right i)
      let value ← (pure (f a b) : ObjectM U64)
      assignMappedWord (⟨some, pure, some⟩ : WordAssignment U64 U64) dest i value
      pure (.yield PUnit.unit))).run ⟨s, headers⟩ =
        (.ok PUnit.unit, ⟨out, headers⟩) := by
  rw [show (fun i (_ : PUnit) => do
      let a ← liftBit (mutableGet left i)
      let b ← liftBit (mutableGet right i)
      let value ← (pure (f a b) : ObjectM U64)
      assignMappedWord (⟨some, pure, some⟩ : WordAssignment U64 U64) dest i value
      pure (.yield PUnit.unit)) =
      (fun i a => liftBit (mpBinaryBody f dest left right i a)) from
    by funext i a; cases a; exact mpBinaryBodyLift f dest left right i]
  rw [← mpLiftForIn, mpLiftRun, h]

private theorem mpZeroOr (word : U64) : or_int (u64 0) word = word := by
  apply packedBit_ext
  intro k _
  rw [packedBit_or, packedBit_zero, Bool.false_or]

private def mpUnaryStage (f : U64 → U64) (dest source : List U64) : List U64 :=
  (List.range (source.length - 1)).foldl
    (fun ws j => ws.set j (f (source.getD j (u64 0)))) dest

private def mpBinaryStage (f : U64 → U64 → U64) (dest left right : List U64) : List U64 :=
  (List.range (left.length - 1)).foldl
    (fun ws j => ws.set j (f (left.getD j (u64 0)) (right.getD j (u64 0)))) dest

private theorem mpUnaryStageLength (f : U64 → U64) (dest source : List U64) :
    (mpUnaryStage f dest source).length = dest.length := b5MapFoldLength _ _ _

private theorem mpBinaryStageLength (f : U64 → U64 → U64) (dest left right : List U64) :
    (mpBinaryStage f dest left right).length = dest.length := b5MapFoldLength _ _ _

private theorem mpUnaryStageLast (f : U64 → U64) (dest source : List U64)
    (h : source.length = dest.length) :
    (mpUnaryStage f dest source).getD (source.length - 1) (u64 0) =
      dest.getD (source.length - 1) (u64 0) := by
  unfold mpUnaryStage
  rw [b5MapFoldGet _ _ dest (by intro i hi; have := List.mem_range.mp hi; omega),
    if_neg (by simp only [List.mem_range, Nat.lt_irrefl, not_false_eq_true])]

private theorem mpBinaryStageLast (f : U64 → U64 → U64) (dest left right : List U64)
    (h : left.length = dest.length) :
    (mpBinaryStage f dest left right).getD (left.length - 1) (u64 0) =
      dest.getD (left.length - 1) (u64 0) := by
  unfold mpBinaryStage
  rw [b5MapFoldGet _ _ dest (by intro i hi; have := List.mem_range.mp hi; omega),
    if_neg (by simp only [List.mem_range, Nat.lt_irrefl, not_false_eq_true])]

private theorem mpUnaryLoop (f : U64 → U64) (dest left right : List U64)
    (hn : dest.length ≤ 9223372036854775807) (hs : left.length = dest.length) :
    (forIn (intRange (int 1) (int ((left.length - 1 : Nat) : Int))) PUnit.unit
      (mpUnaryBody f 0 1)).run (b5MapStore dest left right) =
        (.ok PUnit.unit, b5MapStore (mpUnaryStage f dest left) left right) := by
  have h := dequeForInFold
    (fun j : Nat => mpUnaryAction f 0 1 (int ((j + 1 : Nat) : Int)))
    (fun ws j => ws.set j (f (left.getD j (u64 0))))
    (fun ws => b5MapStore ws left right) (fun ws => ws.length = dest.length)
    (List.range (left.length - 1))
    (by
      intro ws hw j hj
      have hjn := List.mem_range.mp hj
      have hjl : j < left.length := by omega
      have hjw : j < ws.length := by omega
      have hnl : left.length ≤ 9223372036854775807 := by omega
      unfold mpUnaryAction
      rw [mtx_run_bind_ok (b5MapReadLeft ws left right j hnl hjl)]
      exact b5MapWriteDest ws left right j _ (by omega) (by omega))
    (by intro ws hw j hj; rw [List.length_set]; exact hw) dest rfl
  have rangeEq := packedObserve_intRange (left.length - 1) (by omega)
  rw [rangeEq, List.forIn_map]
  exact h

private theorem mpBinaryLoop (f : U64 → U64 → U64) (dest left right : List U64)
    (hn : dest.length ≤ 9223372036854775807)
    (hl : left.length = dest.length) (hr : right.length = dest.length) :
    (forIn (intRange (int 1) (int ((left.length - 1 : Nat) : Int))) PUnit.unit
      (mpBinaryBody f 0 1 2)).run (b5MapStore dest left right) =
        (.ok PUnit.unit, b5MapStore (mpBinaryStage f dest left right) left right) := by
  have h := dequeForInFold
    (fun j : Nat => mpBinaryAction f 0 1 2 (int ((j + 1 : Nat) : Int)))
    (fun ws j => ws.set j (f (left.getD j (u64 0)) (right.getD j (u64 0))))
    (fun ws => b5MapStore ws left right) (fun ws => ws.length = dest.length)
    (List.range (left.length - 1))
    (by
      intro ws hw j hj
      have hjn := List.mem_range.mp hj
      have hjl : j < left.length := by omega
      have hjr : j < right.length := by omega
      have hjw : j < ws.length := by omega
      have hnl : left.length ≤ 9223372036854775807 := by omega
      have hnr : right.length ≤ 9223372036854775807 := by omega
      unfold mpBinaryAction
      rw [mtx_run_bind_ok (b5MapReadLeft ws left right j hnl hjl)]
      rw [mtx_run_bind_ok (b5MapReadRight ws left right j hnr hjr)]
      exact b5MapWriteDest ws left right j _ (by omega) (by omega))
    (by intro ws hw j hj; rw [List.length_set]; exact hw) dest rfl
  have rangeEq := packedObserve_intRange (left.length - 1) (by omega)
  rw [rangeEq, List.forIn_map]
  exact h

private theorem mpUnaryFromRuns (f : U64 → U64) (dest A : BitVector)
    (s stage out : State) (nc : I64) (destLast sourceLast : U64)
    (hcapacity : ¬ A.len > dest.len) (hzero : (A.len == int 0) = false)
    (hlen : (mutableLength A.chunks).run s = (.ok nc, s))
    (hloop : (forIn (intRange (int 1) (nc - int 1)) PUnit.unit
      (mpUnaryBody f dest.chunks A.chunks)).run s = (.ok PUnit.unit, stage))
    (hd : (mutableGet dest.chunks nc).run stage = (.ok destLast, stage))
    (ha : (mutableGet A.chunks nc).run stage = (.ok sourceLast, stage))
    (hw : (mutableSet dest.chunks
      (or_int (and_int destLast (not_int (maskEnd A.len)))
        (and_int (f sourceLast) (maskEnd A.len))) nc).run stage = (.ok (), out)) :
    (bitArrayMapBangUnary f dest A).run s = (.ok dest, out) := by
  let headers : List (Sigma BitArray) := [⟨1, dest⟩, ⟨1, A⟩]
  have readA (memory : State) :
      (readObject (⟨1⟩ : Ref 1)).run ⟨memory, headers⟩ =
        (.ok A, ⟨memory, headers⟩) := by rfl
  have readDest (memory : State) :
      (readObject (⟨0⟩ : Ref 1)).run ⟨memory, headers⟩ =
        (.ok dest, ⟨memory, headers⟩) := by rfl
  have hloopObject := mpUnaryLoopLift f dest.chunks A.chunks
    (intRange (int 1) (nc - int 1)) s stage headers hloop
  have hassign :
      (assignMappedWord (⟨some, pure, some⟩ : WordAssignment U64 U64) dest.chunks nc
        (or_int (and_int destLast (not_int (maskEnd A.len)))
          (and_int (f sourceLast) (maskEnd A.len)))).run ⟨stage, headers⟩ =
            (.ok (), ⟨out, headers⟩) := by
    rw [mpAssign, mpLiftRun, hw]
  have hg :
      (bitMapUnaryGeneric (fun value => pure (f value))
        (fun value mask => pure (and_int value mask))
        (fun kept value => pure (or_int kept value))
        (⟨some, pure, some⟩ : WordAssignment U64 U64)
        (⟨some, pure, some⟩ : WordAssignment U64 U64)
        (⟨0⟩ : Ref 1) (⟨1⟩ : Ref 1)).run ⟨s, headers⟩ =
          (.ok (⟨0⟩ : Ref 1), ⟨out, headers⟩) := by
    simp only [bitMapUnaryGeneric, mpRunBind, readA, readDest,
      hcapacity, ite_false, hzero, Bool.false_eq_true,
      mpLiftRun, hlen, hloopObject, hd, ha, mpRunPure, hassign]
  unfold bitArrayMapBangUnary withObjectHeaders
  change (let (result, final) :=
    ((do
      let _ ← bitMapUnaryGeneric (fun value => pure (f value))
        (fun value mask => pure (and_int value mask))
        (fun kept value => pure (or_int kept value))
        (⟨some, pure, some⟩ : WordAssignment U64 U64)
        (⟨some, pure, some⟩ : WordAssignment U64 U64)
        (⟨0⟩ : Ref 1) (⟨1⟩ : Ref 1)
      pure dest) : ObjectM BitVector).run ⟨s, headers⟩
    (result, final.memory)) = (.ok dest, out)
  rw [mpRunBind, hg]
  rfl

private theorem mpBinaryFromRuns (f : U64 → U64 → U64) (dest A B : BitVector)
    (s stage out : State) (nc : I64) (destLast leftLast rightLast : U64)
    (hAB : B.len = A.len)
    (hcapacity : ¬ A.len > dest.len) (hzero : (A.len == int 0) = false)
    (hl : (mutableLength A.chunks).run s = (.ok nc, s))
    (hr : (mutableLength B.chunks).run s = (.ok nc, s))
    (hloop : (forIn (intRange (int 1) (nc - int 1)) PUnit.unit
      (mpBinaryBody f dest.chunks A.chunks B.chunks)).run s = (.ok PUnit.unit, stage))
    (hd : (mutableGet dest.chunks nc).run stage = (.ok destLast, stage))
    (ha : (mutableGet A.chunks nc).run stage = (.ok leftLast, stage))
    (hb : (mutableGet B.chunks nc).run stage = (.ok rightLast, stage))
    (hw : (mutableSet dest.chunks
      (or_int (and_int destLast (not_int (maskEnd A.len)))
        (and_int (f leftLast rightLast) (maskEnd A.len))) nc).run stage = (.ok (), out)) :
    (bitArrayMapBangBinary f dest A B).run s = (.ok dest, out) := by
  let headers : List (Sigma BitArray) := [⟨1, dest⟩, ⟨1, A⟩, ⟨1, B⟩]
  have readA (memory : State) :
      (readObject (⟨1⟩ : Ref 1)).run ⟨memory, headers⟩ =
        (.ok A, ⟨memory, headers⟩) := by rfl
  have readB (memory : State) :
      (readObject (⟨2⟩ : Ref 1)).run ⟨memory, headers⟩ =
        (.ok B, ⟨memory, headers⟩) := by rfl
  have readDest (memory : State) :
      (readObject (⟨0⟩ : Ref 1)).run ⟨memory, headers⟩ =
        (.ok dest, ⟨memory, headers⟩) := by rfl
  have hloopObject := mpBinaryLoopLift f dest.chunks A.chunks B.chunks
    (intRange (int 1) (nc - int 1)) s stage headers hloop
  have hassign :
      (assignMappedWord (⟨some, pure, some⟩ : WordAssignment U64 U64) dest.chunks nc
        (or_int (and_int destLast (not_int (maskEnd A.len)))
          (and_int (f leftLast rightLast) (maskEnd A.len)))).run ⟨stage, headers⟩ =
            (.ok (), ⟨out, headers⟩) := by
    rw [mpAssign, mpLiftRun, hw]
  have hg :
      (bitMapBinaryGeneric (fun a b => pure (f a b))
        (fun value mask => pure (and_int value mask))
        (fun kept value => pure (or_int kept value))
        (⟨some, pure, some⟩ : WordAssignment U64 U64)
        (⟨some, pure, some⟩ : WordAssignment U64 U64)
        (⟨0⟩ : Ref 1) (⟨1⟩ : Ref 1) (⟨2⟩ : Ref 1)).run ⟨s, headers⟩ =
          (.ok (⟨0⟩ : Ref 1), ⟨out, headers⟩) := by
    simp only [bitMapBinaryGeneric, mpRunBind, readA, readB, readDest,
      hAB, ite_self, hcapacity, ite_false, hzero, Bool.false_eq_true,
      mpLiftRun, hl, hr, hloopObject, hd, ha, hb, mpRunPure, hassign]
  unfold bitArrayMapBangBinary withObjectHeaders
  change (let (result, final) :=
    ((do
      let _ ← bitMapBinaryGeneric (fun a b => pure (f a b))
        (fun value mask => pure (and_int value mask))
        (fun kept value => pure (or_int kept value))
        (⟨some, pure, some⟩ : WordAssignment U64 U64)
        (⟨some, pure, some⟩ : WordAssignment U64 U64)
        (⟨0⟩ : Ref 1) (⟨1⟩ : Ref 1) (⟨2⟩ : Ref 1)
      pure dest) : ObjectM BitVector).run ⟨s, headers⟩
    (result, final.memory)) = (.ok dest, out)
  rw [mpRunBind, hg]
  rfl

private theorem mpUnaryWordsRun (f : U64 → U64) (len : I64)
    (dest left right wanted : List U64)
    (hn : dest.length ≤ 9223372036854775807) (hp : 0 < left.length)
    (hl : left.length = dest.length) (hw : wanted.length = dest.length)
    (hz : (len == int 0) = false)
    (hbefore : ∀ j, j + 1 < left.length → f (left.getD j (u64 0)) = wanted.getD j (u64 0))
    (htail : or_int
      (and_int (dest.getD (left.length - 1) (u64 0)) (not_int (maskEnd len)))
      (and_int (f (left.getD (left.length - 1) (u64 0))) (maskEnd len)) =
        wanted.getD (left.length - 1) (u64 0)) :
    (bitArrayMapBangUnary f
      (⟨0, len, [len]⟩ : BitVector) (⟨1, len, [len]⟩ : BitVector)).run
        (b5MapStore dest left right) =
      (.ok (⟨0, len, [len]⟩ : BitVector), b5MapStore wanted left right) := by
  let stage := mpUnaryStage f dest left
  have hs : stage.length = dest.length := mpUnaryStageLength f dest left
  have hidx : left.length - 1 + 1 = left.length := by omega
  have hsub : int left.length - int 1 = int ((left.length - 1 : Nat) : Int) := by
    rw [concat_int_sub]
    apply congrArg int
    omega
  have hfinish : stage.set (left.length - 1) (wanted.getD (left.length - 1) (u64 0)) = wanted := by
    have h := b5MapFoldFinish dest wanted (fun j => f (left.getD j (u64 0)))
      (by omega) hw.symm (by intro j hj; exact hbefore j (by omega))
    simpa only [stage, mpUnaryStage, ← hl] using h
  have hd := b5MapReadDest stage left right (left.length - 1) (by omega) (by omega)
  have ha := b5MapReadLeft stage left right (left.length - 1) (by omega) (by omega)
  have hwrite := b5MapWriteDest stage left right (left.length - 1)
    (wanted.getD (left.length - 1) (u64 0)) (by omega) (by omega)
  rw [hfinish] at hwrite
  refine mpUnaryFromRuns f
    (⟨0, len, [len]⟩ : BitVector) (⟨1, len, [len]⟩ : BitVector)
    (b5MapStore dest left right) (b5MapStore stage left right)
    (b5MapStore wanted left right) (int left.length)
    (stage.getD (left.length - 1) (u64 0)) (left.getD (left.length - 1) (u64 0))
    (by change ¬ len.val > len.val; omega) hz (b5MapLengthLeft dest left right) ?_ ?_ ?_ ?_
  · simpa only [hsub] using mpUnaryLoop f dest left right hn hl
  · simpa only [hidx] using hd
  · simpa only [hidx] using ha
  · have ht : or_int
        (and_int (stage.getD (left.length - 1) (u64 0)) (not_int (maskEnd len)))
        (and_int (f (left.getD (left.length - 1) (u64 0))) (maskEnd len)) =
          wanted.getD (left.length - 1) (u64 0) := by
      rw [mpUnaryStageLast f dest left hl]
      exact htail
    rw [ht]
    simpa only [hidx] using hwrite

private theorem mpBinaryWordsRun (f : U64 → U64 → U64) (len : I64)
    (dest left right wanted : List U64)
    (hn : dest.length ≤ 9223372036854775807) (hp : 0 < left.length)
    (hl : left.length = dest.length) (hr : right.length = dest.length)
    (hw : wanted.length = dest.length) (hz : (len == int 0) = false)
    (hbefore : ∀ j, j + 1 < left.length →
      f (left.getD j (u64 0)) (right.getD j (u64 0)) = wanted.getD j (u64 0))
    (htail : or_int
      (and_int (dest.getD (left.length - 1) (u64 0)) (not_int (maskEnd len)))
      (and_int (f (left.getD (left.length - 1) (u64 0))
        (right.getD (left.length - 1) (u64 0))) (maskEnd len)) =
          wanted.getD (left.length - 1) (u64 0)) :
    (bitArrayMapBangBinary f
      (⟨0, len, [len]⟩ : BitVector) (⟨1, len, [len]⟩ : BitVector)
      (⟨2, len, [len]⟩ : BitVector)).run (b5MapStore dest left right) =
      (.ok (⟨0, len, [len]⟩ : BitVector), b5MapStore wanted left right) := by
  let stage := mpBinaryStage f dest left right
  have hs : stage.length = dest.length := mpBinaryStageLength f dest left right
  have hidx : left.length - 1 + 1 = left.length := by omega
  have hsub : int left.length - int 1 = int ((left.length - 1 : Nat) : Int) := by
    rw [concat_int_sub]
    apply congrArg int
    omega
  have hfinish : stage.set (left.length - 1) (wanted.getD (left.length - 1) (u64 0)) = wanted := by
    have h := b5MapFoldFinish dest wanted
      (fun j => f (left.getD j (u64 0)) (right.getD j (u64 0)))
      (by omega) hw.symm (by intro j hj; exact hbefore j (by omega))
    simpa only [stage, mpBinaryStage, ← hl] using h
  have hd := b5MapReadDest stage left right (left.length - 1) (by omega) (by omega)
  have ha := b5MapReadLeft stage left right (left.length - 1) (by omega) (by omega)
  have hb := b5MapReadRight stage left right (left.length - 1) (by omega) (by omega)
  have hwrite := b5MapWriteDest stage left right (left.length - 1)
    (wanted.getD (left.length - 1) (u64 0)) (by omega) (by omega)
  rw [hfinish] at hwrite
  refine mpBinaryFromRuns f
    (⟨0, len, [len]⟩ : BitVector) (⟨1, len, [len]⟩ : BitVector)
    (⟨2, len, [len]⟩ : BitVector)
    (b5MapStore dest left right) (b5MapStore stage left right)
    (b5MapStore wanted left right) (int left.length)
    (stage.getD (left.length - 1) (u64 0))
    (left.getD (left.length - 1) (u64 0)) (right.getD (left.length - 1) (u64 0))
    rfl (by change ¬ len.val > len.val; omega) hz
    (b5MapLengthLeft dest left right) ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [hr, ← hl] using b5MapLengthRight dest left right
  · simpa only [hsub] using mpBinaryLoop f dest left right hn hl hr
  · simpa only [hidx] using hd
  · simpa only [hidx] using ha
  · simpa only [hidx] using hb
  · have ht : or_int
        (and_int (stage.getD (left.length - 1) (u64 0)) (not_int (maskEnd len)))
        (and_int (f (left.getD (left.length - 1) (u64 0))
          (right.getD (left.length - 1) (u64 0))) (maskEnd len)) =
            wanted.getD (left.length - 1) (u64 0) := by
      rw [mpBinaryStageLast f dest left right hl]
      exact htail
    rw [ht]
    simpa only [hidx] using hwrite

private theorem mpNonzero (n : Nat) (hp : 0 < n) (hn : n ≤ 9223372036854775807) :
    (int (n : Int) == int 0) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro he
  have hv := congrArg Subtype.val he
  rw [packedInt_val n hn] at hv
  change (n : Int) = 0 at hv
  omega

private theorem mpNotCanonical (xs ys zs : List Bool)
    (hxy : xs.length = ys.length) (hp : 0 < ys.length)
    (hn : ys.length ≤ 9223372036854775807) :
    (bitArrayMapBangUnary not_int
      (⟨0, int xs.length, [int xs.length]⟩ : BitVector)
      (⟨1, int ys.length, [int ys.length]⟩ : BitVector)).run
      (b5MapStore (encodeBits xs) (encodeBits ys) (encodeBits zs)) =
    (.ok (⟨0, int xs.length, [int xs.length]⟩ : BitVector),
      b5MapStore (encodeBits (ys.map (!·))) (encodeBits ys) (encodeBits zs)) := by
  have hpw : 0 < wordCount ys.length := by unfold wordCount; omega
  have hcl : (encodeBits ys).length = (encodeBits xs).length := by
    simp only [packedEncoded_length, hxy]
  have hcw : (encodeBits (ys.map (!·))).length = (encodeBits xs).length := by
    simp only [packedEncoded_length, List.length_map, hxy]
  have hbefore : ∀ j, j + 1 < (encodeBits ys).length →
      not_int ((encodeBits ys).getD j (u64 0)) =
        (encodeBits (ys.map (!·))).getD j (u64 0) := by
    intro j hj
    rw [packedEncoded_length] at hj
    rw [dequeEncodedGet ys j (by omega), b5MapNotBefore ys j hj,
      dequeEncodedGet (ys.map (!·)) j (by simpa only [List.length_map] using (show j < wordCount ys.length by omega))]
  have htail : or_int
      (and_int ((encodeBits xs).getD ((encodeBits ys).length - 1) (u64 0))
        (not_int (maskEnd (int ys.length))))
      (and_int (not_int ((encodeBits ys).getD ((encodeBits ys).length - 1) (u64 0)))
        (maskEnd (int ys.length))) =
      (encodeBits (ys.map (!·))).getD ((encodeBits ys).length - 1) (u64 0) := by
    have hpad : and_int (packedPrefix xs (wordCount ys.length - 1) 64)
        (not_int (maskEnd (int ys.length))) = u64 0 := by
      simpa only [hxy] using scalar_encoded_padding xs (by omega) (by omega)
    simp only [packedEncoded_length]
    rw [dequeEncodedGet xs _ (by simpa only [hxy] using (show wordCount ys.length - 1 < wordCount ys.length by omega)),
      dequeEncodedGet ys _ (by omega),
      dequeEncodedGet (ys.map (!·)) _ (by simpa only [List.length_map] using (show wordCount ys.length - 1 < wordCount ys.length by omega)),
      hpad, b5MapNotLast ys hp hn, mpZeroOr]
  have h := mpUnaryWordsRun not_int (int ys.length)
    (encodeBits xs) (encodeBits ys) (encodeBits zs) (encodeBits (ys.map (!·)))
    (packedEncoded_lengthBound xs (by change xs.length ≤ 9223372036854775807; omega))
    (by simpa only [packedEncoded_length] using hpw) hcl hcw
    (mpNonzero ys.length hp hn) hbefore htail
  simpa only [hxy] using h

private theorem mpAndCanonical (xs ys zs : List Bool)
    (hxy : xs.length = ys.length) (hyz : ys.length = zs.length)
    (hp : 0 < ys.length) (hn : ys.length ≤ 9223372036854775807) :
    (bitArrayMapBangBinary and_int
      (⟨0, int xs.length, [int xs.length]⟩ : BitVector)
      (⟨1, int ys.length, [int ys.length]⟩ : BitVector)
      (⟨2, int zs.length, [int zs.length]⟩ : BitVector)).run
      (b5MapStore (encodeBits xs) (encodeBits ys) (encodeBits zs)) =
    (.ok (⟨0, int xs.length, [int xs.length]⟩ : BitVector),
      b5MapStore (encodeBits (List.zipWith (· && ·) ys zs)) (encodeBits ys) (encodeBits zs)) := by
  let wanted := List.zipWith (· && ·) ys zs
  have hwl : wanted.length = ys.length := by
    simp only [wanted, List.length_zipWith, hyz, Nat.min_self]
  have hpw : 0 < wordCount ys.length := by unfold wordCount; omega
  have hcl : (encodeBits ys).length = (encodeBits xs).length := by
    simp only [packedEncoded_length, hxy]
  have hcr : (encodeBits zs).length = (encodeBits xs).length := by
    simp only [packedEncoded_length, hxy, hyz]
  have hcw : (encodeBits wanted).length = (encodeBits xs).length := by
    simp only [packedEncoded_length, hwl, hxy]
  have hbefore : ∀ j, j + 1 < (encodeBits ys).length →
      and_int ((encodeBits ys).getD j (u64 0)) ((encodeBits zs).getD j (u64 0)) =
        (encodeBits wanted).getD j (u64 0) := by
    intro j hj
    rw [packedEncoded_length] at hj
    rw [dequeEncodedGet ys j (by omega),
      dequeEncodedGet zs j (by simpa only [← hyz] using (show j < wordCount ys.length by omega)),
      b5MapAndWord ys zs j,
      dequeEncodedGet wanted j (by simpa only [hwl] using (show j < wordCount ys.length by omega))]
  have htail : or_int
      (and_int ((encodeBits xs).getD ((encodeBits ys).length - 1) (u64 0))
        (not_int (maskEnd (int ys.length))))
      (and_int (and_int ((encodeBits ys).getD ((encodeBits ys).length - 1) (u64 0))
        ((encodeBits zs).getD ((encodeBits ys).length - 1) (u64 0)))
        (maskEnd (int ys.length))) =
      (encodeBits wanted).getD ((encodeBits ys).length - 1) (u64 0) := by
    have hpad : and_int (packedPrefix xs (wordCount ys.length - 1) 64)
        (not_int (maskEnd (int ys.length))) = u64 0 := by
      simpa only [hxy] using scalar_encoded_padding xs (by omega) (by omega)
    have hmask : and_int (packedPrefix wanted (wordCount ys.length - 1) 64)
        (maskEnd (int ys.length)) = packedPrefix wanted (wordCount ys.length - 1) 64 := by
      simpa only [hwl] using b5MapMaskLast wanted (by omega) (by omega)
    simp only [packedEncoded_length]
    rw [dequeEncodedGet xs _ (by simpa only [hxy] using (show wordCount ys.length - 1 < wordCount ys.length by omega)),
      dequeEncodedGet ys _ (by omega),
      dequeEncodedGet zs _ (by simpa only [← hyz] using (show wordCount ys.length - 1 < wordCount ys.length by omega)),
      dequeEncodedGet wanted _ (by simpa only [hwl] using (show wordCount ys.length - 1 < wordCount ys.length by omega)),
      hpad, b5MapAndWord ys zs _, hmask, mpZeroOr]
  have h := mpBinaryWordsRun and_int (int ys.length)
    (encodeBits xs) (encodeBits ys) (encodeBits zs) (encodeBits wanted)
    (packedEncoded_lengthBound xs (by change xs.length ≤ 9223372036854775807; omega))
    (by simpa only [packedEncoded_length] using hpw) hcl hcr hcw
    (mpNonzero ys.length hp hn) hbefore htail
  simpa only [hxy, ← hyz] using h

private theorem mpNotRun (xs ys zs : List Bool)
    (hxy : xs.length = ys.length) (hn : ys.length ≤ 9223372036854775807) :
    (bitArrayMapBangUnary not_int
      (⟨0, int xs.length, [int xs.length]⟩ : BitVector)
      (⟨1, int ys.length, [int ys.length]⟩ : BitVector)).run
      (b5MapStore (encodeBits xs) (encodeBits ys) (encodeBits zs)) =
    (.ok (⟨0, int xs.length, [int xs.length]⟩ : BitVector),
      b5MapStore (encodeBits (ys.map (!·))) (encodeBits ys) (encodeBits zs)) := by
  cases ys with
  | nil =>
    have he : xs = [] := List.length_eq_zero_iff.mp hxy
    subst xs
    rfl
  | cons y ys => exact mpNotCanonical xs (y :: ys) zs hxy (by simp) hn

private theorem mpAndRun (xs ys zs : List Bool)
    (hxy : xs.length = ys.length) (hyz : ys.length = zs.length)
    (hn : ys.length ≤ 9223372036854775807) :
    (bitArrayMapBangBinary and_int
      (⟨0, int xs.length, [int xs.length]⟩ : BitVector)
      (⟨1, int ys.length, [int ys.length]⟩ : BitVector)
      (⟨2, int zs.length, [int zs.length]⟩ : BitVector)).run
      (b5MapStore (encodeBits xs) (encodeBits ys) (encodeBits zs)) =
    (.ok (⟨0, int xs.length, [int xs.length]⟩ : BitVector),
      b5MapStore (encodeBits (List.zipWith (· && ·) ys zs)) (encodeBits ys) (encodeBits zs)) := by
  cases ys with
  | nil =>
    have heX : xs = [] := List.length_eq_zero_iff.mp hxy
    have heZ : zs = [] := List.length_eq_zero_iff.mp hyz.symm
    subst xs
    subst zs
    rfl
  | cons y ys => exact mpAndCanonical xs (y :: ys) zs hxy hyz (by simp) hn

private theorem mpObserve (ys zs : List Bool) (d : BitVector)
    (unary binary : Except Error BitVector × State) (su sb : State)
    (hu : unary = (.ok d, su)) (hb : binary = (.ok d, sb))
    (hvu : bitValues su d = ys.map (!·)) (hvb : bitValues sb d = List.zipWith (· && ·) ys zs) :
    mapAgreesResults ys zs unary binary := by
  rw [hu, hb]
  exact ⟨hvu, hvb⟩

private theorem mpBounded (xs ys zs : List Bool)
    (hyz : ys.length = zs.length) (hxy : xs.length = ys.length)
    (hn : ys.length ≤ 9223372036854775807) : MapAgreesAt xs ys zs := by
  have hu := mpNotRun xs ys zs hxy hn
  have hb := mpAndRun xs ys zs hxy hyz hn
  rw [← b5MapStoreInitial] at hu hb
  let d : BitVector := ⟨0, int xs.length, [int xs.length]⟩
  let su := b5MapStore (encodeBits (ys.map (!·))) (encodeBits ys) (encodeBits zs)
  let sb := b5MapStore (encodeBits (List.zipWith (· && ·) ys zs)) (encodeBits ys) (encodeBits zs)
  have hvu : bitValues su d = ys.map (!·) := by
    apply scalar_bitValues_contents _ _ (ys.map (!·))
      (by simpa only [List.length_map] using hn)
    · simp only [d, List.length_map, hxy]
    · exact b5MapContents _ _ _
        (packedEncoded_lengthBound (ys.map (!·))
          (by change (ys.map (!·)).length ≤ 9223372036854775807
              simpa only [List.length_map] using hn))
  have hvb : bitValues sb d = List.zipWith (· && ·) ys zs := by
    have hlen : (List.zipWith (· && ·) ys zs).length = ys.length := by
      simp only [List.length_zipWith, hyz, Nat.min_self]
    apply scalar_bitValues_contents _ _ (List.zipWith (· && ·) ys zs)
      (by simpa only [hlen] using hn)
    · simp only [d, hlen, hxy]
    · exact b5MapContents _ _ _
        (packedEncoded_lengthBound (List.zipWith (· && ·) ys zs)
          (by change (List.zipWith (· && ·) ys zs).length ≤ 9223372036854775807
              simpa only [hlen] using hn))
  unfold MapAgreesAt
  with_reducible exact mpObserve ys zs d _ _ su sb hu hb hvu hvb

end Part1Map

section

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable
open JuliaLean JuliaLean.C JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int
open JuliaLean.base.bitarray JuliaLean.Proofs.base.bitarray.Part1Map


theorem MapAgreesReasonable_proven : MapAgreesReasonable := by
  intro xs ys zs _ hy _ hyz hxy
  have hn : ys.length ≤ 9223372036854775807 := by
    simp [ReasonableInt] at hy
    omega
  with_reducible exact mpBounded xs ys zs hyz hxy hn

theorem MapAgrees_proven : MapAgrees := by
  intro xs ys zs hyz hxy hn
  with_reducible exact mpBounded xs ys zs hyz hxy hn

end

def entriesArith1 : List JuliaLean.Registry.Entry := [
  { id := "bitarrays-map", juliaFile := "base/bitarray.jl", juliaFns := ["map!(!, dest::BitArray, A::BitArray)", "map!(f, dest::BitArray, A::BitArray, B::BitArray)", "bit_map!"],
    statement := "For canonically packed, equal-length BitVectors with independent storage, chunkwise complement and conjunction agree with their elementwise results.",
    source := "base/bitarray.jl:24-41,1795-1835",
    rprop := some ``MapAgreesReasonable, rweaken := some ``MapAgreesReasonable_weaken,
    rstatus := .proven, rthm := some ``MapAgreesReasonable_proven,
    status := .proven, prop := ``MapAgrees, thm := some ``MapAgrees_proven }
]

end JuliaLean.Proofs.base.bitarray
