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
import JuliaLean.Proofs.base.bitarray.copyto_append

namespace JuliaLean.CompletionState2

@[simp] theorem runBind {E S A B : Type} (action : ExceptT E (StateM S) A)
    (next : A → ExceptT E (StateM S) B) (state : S) :
    ((action >>= next).run state) =
      match action.run state with
      | (.ok value, final) => (next value).run final
      | (.error error, final) => (.error error, final) := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases action state with
  | mk result final => cases result <;> rfl

@[simp] theorem runMap {E S A B : Type} (action : ExceptT E (StateM S) A)
    (f : A → B) (state : S) :
    ((f <$> action).run state) =
      match action.run state with
      | (.ok value, final) => (.ok (f value), final)
      | (.error error, final) => (.error error, final) := by
  simp only [Functor.map, ExceptT.map, Bind.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases action state with
  | mk result final => cases result <;> rfl

@[simp] theorem runCatch {E S A : Type} (action : ExceptT E (StateM S) A)
    (handler : E → ExceptT E (StateM S) A) (state : S) :
    (tryCatchThe E action handler).run state =
      match action.run state with
      | (.ok value, final) => (.ok value, final)
      | (.error error, final) => (handler error).run final := by
  simp only [tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch, Bind.bind,
    ExceptT.run, ExceptT.mk, StateT.bind]
  cases action state with
  | mk result final => cases result <;> rfl

@[simp] theorem runPure {E S A : Type} (value : A) (state : S) :
    ((pure value : ExceptT E (StateM S) A).run state) = (.ok value, state) := rfl

@[simp] theorem runThrow {E S A : Type} (error : E) (state : S) :
    ((throwThe E error : ExceptT E (StateM S) A).run state) = (.error error, state) := rfl

@[simp] theorem runGet {E S : Type} (state : S) :
    ((get : ExceptT E (StateM S) S).run state) = (.ok state, state) := rfl

@[simp] theorem byteToListLength (bytes : ByteArray) : bytes.toList.length = bytes.size := by
  have loop : ∀ (i : Nat) (r : List UInt8),
      (ByteArray.toList.loop bytes i r).length = bytes.size - i + r.length := by
    intro i r
    fun_induction ByteArray.toList.loop bytes i r with
    | case1 i r h ih => simp only [List.length_cons] at ih; omega
    | case2 i r h => simp only [List.length_reverse]; omega
  exact loop 0 []


end JuliaLean.CompletionState2

namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
namespace JuliaLean.Derived.Topic3.Group1

set_option maxRecDepth 4096

open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray
open JuliaLean.Derived.Topic2.Group4

/-- Rejected fill conversions leave every part of the state unchanged. -/
theorem fillConversionError {N : Nat} {X : Type}
    [JuliaLean.base.range.JConvert Bool X] (B : BitArray N) (x : X)
    (e : JuliaLean.base.range.Exc) (s : State)
    (hx : JuliaLean.base.range.JConvert.convert (T := Bool) x = .error e) :
    (fillBitArray Layer5.Layer2.convertBoolMutation Layer5.Layer2.fillChunkVectorModel B x).run s =
      (.error (Layer5.Layer2.mutationErrorOfRange e), s) := by
  simp only [fillBitArray, Layer5.Layer2.convertBoolMutation, hx,
    Layer5.Layer2.liftRangeResult, shape_run_bind]
  rfl
end JuliaLean.Derived.Topic3.Group1
end JuliaLean.Proofs.base.bitarray

namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
namespace JuliaLean.Derived.Topic3.Group1

open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.int
open JuliaLean.base.bitarray JuliaLean.Proofs.base.bitarray
open JuliaLean.Derived.Topic2.Group4

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- A fold of point updates preserves the visible chunk count. -/
theorem fillFoldLength (indices : List Nat) (words : List U64) (value : U64) :
    (indices.foldl (fun ws j => ws.set j value) words).length = words.length := by
  induction indices generalizing words with
  | nil => rfl
  | cons i indices ih =>
    rw [List.foldl_cons, ih, List.length_set]

/-- A constant-write fold changes exactly the visited word positions. -/
theorem fillFoldGet (indices : List Nat) (value : U64) :
    ∀ (words : List U64), (∀ i ∈ indices, i < words.length) → ∀ j : Nat,
    (indices.foldl (fun ws i => ws.set i value) words).getD j (u64 0) =
      if j ∈ indices then value else words.getD j (u64 0) := by
  induction indices with
  | nil =>
    intro words _ j
    simp only [List.foldl_nil, List.not_mem_nil, ite_false]
  | cons i indices ih =>
    intro words hi j
    have hib := hi i List.mem_cons_self
    have hr := ih (words.set i value)
      (by intro k hk; rw [List.length_set]; exact hi k (List.mem_cons_of_mem i hk)) j
    rw [List.foldl_cons, hr]
    by_cases hj : j ∈ indices
    · rw [if_pos hj, if_pos (List.mem_cons_of_mem i hj)]
    · rw [if_neg hj, dequeWordGetSet words i j value hib]
      by_cases he : i = j
      · subst j
        rw [if_pos rfl, if_pos List.mem_cons_self]
      · have hnot : ¬ j ∈ i :: indices := by
          intro hmem
          rcases List.mem_cons.mp hmem with hmem | hmem
          · exact he hmem.symm
          · exact hj hmem
        rw [if_neg he, if_neg hnot]

/-- Visiting every visible word once produces a constant word list. -/
theorem fillFoldAll (words : List U64) (value : U64) :
    (List.range words.length).foldl (fun ws i => ws.set i value) words =
      List.replicate words.length value := by
  apply List.ext_getElem
  · rw [fillFoldLength, List.length_replicate]
  · intro j hj hj'
    have hbound : j < words.length := by rw [fillFoldLength] at hj; exact hj
    rw [List.getElem_eq_getD (fallback := u64 0),
      fillFoldGet (List.range words.length) value words
        (by intro i hi; exact List.mem_range.mp hi) j,
      if_pos (List.mem_range.mpr hbound), List.getElem_replicate]

/-- Every complete all-true chunk is the full one-bit mask. -/
theorem fillTrueFullWord (n chunk : Nat) (hc : chunk < wordCount n) (hm : n % 64 = 0) :
    packedPrefix (List.replicate n true) chunk 64 = u64Max := by
  apply packedBit_ext
  intro k hk
  have hi : chunk * 64 + k < n := by unfold wordCount at hc; omega
  rw [packedWord_bit _ _ _ hk, fillReplicateGet, if_pos hi, packedBit_max]
  exact (decide_eq_true hk).symm

/-- An all-true sequence occupying complete words has a constant full-mask encoding. -/
theorem fillTrueFullEncoding (n : Nat) (hm : n % 64 = 0) :
    encodeBits (List.replicate n true) = List.replicate (wordCount n) u64Max := by
  apply List.ext_getElem
  · rw [packedEncoded_length, List.length_replicate, List.length_replicate]
  · intro j hj hj'
    have hc : j < wordCount n := by simpa only [List.length_replicate] using hj'
    simp only [packedPrefix_eq_encode, List.getElem_map, List.getElem_range]
    rw [fillTrueFullWord n j hc hm, List.getElem_replicate]

/-- The end mask is a full word when the logical length is a multiple of sixty-four. -/
theorem fillFullMask (n : Nat) (hn : n ≤ 9223372036854775807) (hm : n % 64 = 0) :
    maskEnd (int (n : Int)) = u64Max := by
  apply packedBit_ext
  intro k hk
  rw [packedMask_bit n k hn, packedBit_max]
  have hz : (-(n : Int)) % 64 = 0 := by omega
  rw [hz]
  rfl

/-- Intersecting the full mask with a word preserves that word. -/
theorem fillAndMax (word : U64) : and_int u64Max word = word := by
  apply packedBit_ext
  intro k hk
  rw [scalar_packedBit_and, packedBit_max, decide_eq_true hk, Bool.true_and]

/-- A nonempty all-true sequence contained in one word encodes as its end mask. -/
theorem fillTrueSingleEncoding (n : Nat) (hp : 0 < n) (hn : n ≤ 64) :
    encodeBits (List.replicate n true) = [maskEnd (int (n : Int))] := by
  have hw : wordCount n = 1 := by unfold wordCount; omega
  apply List.ext_getElem
  · rw [packedEncoded_length, List.length_replicate, hw]
    rfl
  · intro j hj hj'
    have hj0 : j = 0 := by simp only [List.length_cons, List.length_nil] at hj'; omega
    subst j
    simp only [packedPrefix_eq_encode, List.getElem_map, List.getElem_range, List.getElem_cons_zero]
    apply packedBit_ext
    intro k hk
    rw [packedWord_bit _ _ _ hk, packedMask_last_bit n k hp (by omega), fillReplicateGet, hw]
    simp only [Nat.sub_self, Nat.zero_mul, Nat.zero_add]
    by_cases hi : k < n <;> simp only [hi, ite_true, ite_false, decide_true, decide_false]

/-- The natural-index action used by the installed chunk-vector fill loop. -/
def fillWordAction (value : U64) (i : Nat) : BitMutationM Unit :=
  mutableSet 0 value (int ((i + 1 : Nat) : Int))

/-- A concrete chunk-fill loop realizes the point-update fold without changing capacity. -/
theorem fillWordLoopRun (indices : List Nat) (words : List U64) (value : U64) (spare : Nat)
    (hn : words.length ≤ 9223372036854775807)
    (hi : ∀ i ∈ indices, i < words.length) :
    (forIn (indices.map (fun i => int ((i + 1 : Nat) : Int))) PUnit.unit
      (fun i _ => do
        mutableSet 0 value i
        pure (ForInStep.yield PUnit.unit))).run (dequeWordStore words spare) =
          (.ok PUnit.unit, dequeWordStore
            (indices.foldl (fun ws i => ws.set i value) words) spare) := by
  have hf := dequeForInFold (fillWordAction value) (fun ws i => ws.set i value)
    (fun ws => dequeWordStore ws spare) (fun ws => ws.length = words.length) indices
    (by
      intro ws hw i hi'
      exact dequeWordSet ws spare i value (by rw [hw]; exact hn) (by rw [hw]; exact hi i hi'))
    (by intro ws hw i _; rw [List.length_set]; exact hw) words rfl
  rw [List.forIn_map]
  simpa only [fillWordAction] using hf

/-- Filling a canonical chunk vector produces the exact constant-word store. -/
theorem fillChunkVectorRun (words : List U64) (word : U64) (spare : Nat)
    (hn : words.length ≤ 9223372036854775807) :
    (Layer5.Layer2.fillChunkVectorModel 0 word).run (dequeWordStore words spare) =
      (.ok (), dequeWordStore (List.replicate words.length word) spare) := by
  have hlo := fillWordLoopRun (List.range words.length) words word spare hn
    (by intro i hi; exact List.mem_range.mp hi)
  have hl : (forIn (intRange (int 1) (int words.length)) PUnit.unit (fun i _ => do
      mutableSet 0 word i
      pure (ForInStep.yield PUnit.unit))).run (dequeWordStore words spare) =
        (.ok PUnit.unit, dequeWordStore (List.replicate words.length word) spare) := by
    rw [packedObserve_intRange words.length hn]
    exact hlo.trans (congrArg (fun ws : List U64 =>
      ((.ok PUnit.unit : Except Error PUnit), dequeWordStore ws spare)) (fillFoldAll words word))
  exact fillChunkVectorFrom 0 word (int words.length) _ _ (dequeWordLength words spare) hl

/-- True fill sets all chunks and then masks the last physical word. -/
theorem fillTrueFrom {N : Nat} {X : Type} (convert : X → BitMutationM Bool)
    (fill : Nat → U64 → BitMutationM Unit) (B : BitArray N) (x : X)
    (s full out : State) (nc : I64) (word : U64)
    (hc : (convert x).run s = (.ok true, s)) (hz : (B.len == int 0) = false)
    (hf : (fill B.chunks u64Max).run s = (.ok (), full))
    (hl : (mutableLength B.chunks).run full = (.ok nc, full))
    (hr : (mutableGet B.chunks nc).run full = (.ok word, full))
    (hw : (mutableSet B.chunks (and_int word (maskEndArray B)) nc).run full = (.ok (), out)) :
    (fillBitArray convert fill B x).run s = (.ok B, out) := by
  simp only [fillBitArray, shape_run_bind, hc, hz, Bool.false_eq_true, ite_false,
    Bool.not_true, hf, hl, hr, hw, shape_run_pure]

/-- Complete words are full; the final word is masked to the logical length. -/
def fillTrueModelWords (n : Nat) : List U64 :=
  (List.replicate (wordCount n) u64Max).set (wordCount n - 1) (maskEnd (int (n : Int)))

/-- Converted false fills are correct for every native-sized logical sequence and rank. -/
theorem fillFalseRun {N : Nat} (xs : List Bool) (dims : List I64)
    {X : Type} [JuliaLean.base.range.JConvert Bool X] (x : X)
    (hn : xs.length ≤ 9223372036854775807)
    (he : JuliaLean.base.range.JConvert.convert (T := Bool) x = .ok false) :
    let B : BitArray N := ⟨0, int xs.length, dims⟩
    (fillBitArray Layer5.Layer2.convertBoolMutation Layer5.Layer2.fillChunkVectorModel B x).run
      (initWords (encodeBits xs)) =
        (.ok B, initWords (encodeBits (List.replicate xs.length false))) := by
  let B : BitArray N := ⟨0, int xs.length, dims⟩
  by_cases hp : 0 < xs.length
  · let words := encodeBits xs
    have hw : words.length ≤ 9223372036854775807 := packedEncoded_lengthBound xs hn
    have hfill := fillChunkVectorRun words (u64 0) 32 hw
    have hr := fillFalseFrom Layer5.Layer2.convertBoolMutation Layer5.Layer2.fillChunkVectorModel
      B x (dequeWordStore words 32) _ (scalar_conversion_ok x false _ he)
      (fillPositiveLength xs.length hp hn) hfill
    have hinit := congrArg (fun st : State =>
      (fillBitArray Layer5.Layer2.convertBoolMutation Layer5.Layer2.fillChunkVectorModel B x).run st)
      (dequeWordStoreInitial words).symm
    exact hinit.trans (hr.trans (by
      rw [dequeWordStoreInitial, packedEncoded_length, ← fillFalseEncoding]))
  · have hz : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    exact fillEmptyFrom Layer5.Layer2.convertBoolMutation Layer5.Layer2.fillChunkVectorModel
      B x false _ (scalar_conversion_ok x false _ he) rfl

/-- The words produced by true fill on a nonempty native-sized input. -/
theorem fillTrueModelRun {N : Nat} (xs : List Bool) (dims : List I64)
    {X : Type} [JuliaLean.base.range.JConvert Bool X] (x : X)
    (hp : 0 < xs.length) (hn : xs.length ≤ 9223372036854775807)
    (he : JuliaLean.base.range.JConvert.convert (T := Bool) x = .ok true) :
    let B : BitArray N := ⟨0, int xs.length, dims⟩
    (fillBitArray Layer5.Layer2.convertBoolMutation Layer5.Layer2.fillChunkVectorModel B x).run
      (initWords (encodeBits xs)) = (.ok B, initWords (fillTrueModelWords xs.length)) := by
  let B : BitArray N := ⟨0, int xs.length, dims⟩
  let words := encodeBits xs
  let full := List.replicate words.length u64Max
  have hcount : words.length = wordCount xs.length := packedEncoded_length xs
  have hw : words.length ≤ 9223372036854775807 := packedEncoded_lengthBound xs hn
  have hpos : 0 < words.length := by rw [hcount]; unfold wordCount; omega
  have hflen : full.length = words.length := List.length_replicate
  have hfill := fillChunkVectorRun words u64Max 32 hw
  have hl := dequeWordLength full 32
  rw [hflen] at hl
  have hg := dequeWordRead full 32 (words.length - 1)
    (by rw [hflen]; exact hw) (by rw [hflen]; omega)
  have hget : full.getD (words.length - 1) (u64 0) = u64Max := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos (by omega), Option.getD_some]
  rw [show words.length - 1 + 1 = words.length by omega, hget] at hg
  have hset := dequeWordSet full 32 (words.length - 1) (and_int u64Max (maskEndArray B))
    (by rw [hflen]; exact hw) (by rw [hflen]; omega)
  rw [show words.length - 1 + 1 = words.length by omega] at hset
  have hset' : (mutableSet 0 (and_int u64Max (maskEndArray B)) (int words.length)).run
      (dequeWordStore full 32) =
        (.ok (), dequeWordStore (fillTrueModelWords xs.length) 32) := by
    exact hset.trans (by
      rw [fillAndMax]
      simp only [fillTrueModelWords, full, hcount, maskEndArray, bitArrayLength]
      rfl)
  have hr := fillTrueFrom Layer5.Layer2.convertBoolMutation Layer5.Layer2.fillChunkVectorModel
    B x (dequeWordStore words 32) (dequeWordStore full 32) _ (int words.length) u64Max
    (scalar_conversion_ok x true _ he) (fillPositiveLength xs.length hp hn) hfill hl hg hset'
  have hinit := congrArg (fun st : State =>
    (fillBitArray Layer5.Layer2.convertBoolMutation Layer5.Layer2.fillChunkVectorModel B x).run st)
    (dequeWordStoreInitial words).symm
  exact hinit.trans (hr.trans (by rw [dequeWordStoreInitial]))

/-- Complete-word true fills coincide with the documented Boolean encoding. -/
theorem fillTrueModelFull (n : Nat) (hn : n ≤ 9223372036854775807) (hm : n % 64 = 0) :
    fillTrueModelWords n = encodeBits (List.replicate n true) := by
  rw [fillTrueModelWords, fillFullMask n hn hm, List.set_replicate_self]
  exact (fillTrueFullEncoding n hm).symm

/-- A nonempty single-word true fill masks the same word that was filled. -/
theorem fillTrueModelSingle (n : Nat) (hp : 0 < n) (hn : n ≤ 64) :
    fillTrueModelWords n = encodeBits (List.replicate n true) := by
  have hw : wordCount n = 1 := by unfold wordCount; omega
  rw [fillTrueModelWords, hw, fillTrueSingleEncoding n hp hn]
  rfl

theorem fillTrueEncoding (n : Nat) (hn : n ≤ 9223372036854775807) :
    fillTrueModelWords n = encodeBits (List.replicate n true) := by
  by_cases hp : 0 < n
  · apply List.ext_getElem
    · simp only [fillTrueModelWords, List.length_set, List.length_replicate, packedEncoded_length]
    · intro j hj hj'
      have hc : j < wordCount n := by simpa only [fillTrueModelWords, List.length_set, List.length_replicate] using hj
      simp only [packedPrefix_eq_encode, List.getElem_map, List.getElem_range]
      by_cases hlast : j = wordCount n - 1
      · subst j
        rw [show (fillTrueModelWords n)[wordCount n - 1] = maskEnd (int n) by
          simp [fillTrueModelWords]]
        apply packedBit_ext
        intro k hk
        rw [packedMask_last_bit n k hp hn, packedWord_bit _ _ _ hk, fillReplicateGet]
        split <;> simp_all
      · rw [show (fillTrueModelWords n)[j] = u64Max by
          simp [fillTrueModelWords, List.getElem_set_ne, Ne.symm hlast]]
        apply packedBit_ext
        intro k hk
        have hi : j * 64 + k < n := by unfold wordCount at *; omega
        rw [packedBit_max, packedWord_bit _ _ _ hk, fillReplicateGet, if_pos hi, decide_eq_true hk]
  · have hz : n = 0 := by omega
    subst n
    exact fillTrueModelFull 0 (by decide) (by decide)

/-- Any converted Boolean is filled correctly in an empty logical array. -/
theorem fillEmptyRun {N : Nat} (dims : List I64)
    {X : Type} [JuliaLean.base.range.JConvert Bool X] (x : X) (value : Bool)
    (he : JuliaLean.base.range.JConvert.convert (T := Bool) x = .ok value) :
    let B : BitArray N := ⟨0, int 0, dims⟩
    (fillBitArray Layer5.Layer2.convertBoolMutation Layer5.Layer2.fillChunkVectorModel B x).run
      (initWords (encodeBits [])) = (.ok B, initWords (encodeBits [])) := by
  exact fillEmptyFrom Layer5.Layer2.convertBoolMutation Layer5.Layer2.fillChunkVectorModel
    _ x value _ (scalar_conversion_ok x value _ he) rfl

/-- True fills are correct for one-word arrays and lengths that occupy complete words. -/
theorem fillTrueRestrictedRun {N : Nat} (xs : List Bool) (dims : List I64)
    {X : Type} [JuliaLean.base.range.JConvert Bool X] (x : X)
    (hn : xs.length ≤ 9223372036854775807)
    (hscope : xs.length ≤ 64 ∨ xs.length % 64 = 0)
    (he : JuliaLean.base.range.JConvert.convert (T := Bool) x = .ok true) :
    let B : BitArray N := ⟨0, int xs.length, dims⟩
    (fillBitArray Layer5.Layer2.convertBoolMutation Layer5.Layer2.fillChunkVectorModel B x).run
      (initWords (encodeBits xs)) =
        (.ok B, initWords (encodeBits (List.replicate xs.length true))) := by
  by_cases hp : 0 < xs.length
  · have hr := fillTrueModelRun (N := N) xs dims x hp hn he
    exact hr.trans (by
      rcases hscope with hsmall | hfull
      · rw [fillTrueModelSingle xs.length hp hsmall]
      · rw [fillTrueModelFull xs.length hn hfull])
  · have hz : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    exact fillEmptyRun dims x true he

/-- All-false fills return exactly the expected logical sequence with valid packed padding. -/
theorem fillFalseCorrect {N : Nat} (xs : List Bool) (dims : List I64)
    {X : Type} [JuliaLean.base.range.JConvert Bool X] (x : X)
    (hn : xs.length ≤ 9223372036854775807)
    (he : JuliaLean.base.range.JConvert.convert (T := Bool) x = .ok false) :
    let B : BitArray N := ⟨0, int xs.length, dims⟩
    ∃ (out : State),
      (fillBitArray Layer5.Layer2.convertBoolMutation Layer5.Layer2.fillChunkVectorModel B x).run
        (initWords (encodeBits xs)) = (.ok B, out) ∧
      bitValues out B = List.replicate xs.length false ∧ Layer5.Layer2.PackedInvariant out B := by
  refine ⟨initWords (encodeBits (List.replicate xs.length false)), fillFalseRun xs dims x hn he, ?_, ?_⟩
  · have hp := scalar_bits_initial (N := N) (List.replicate xs.length false) dims
      (by simpa only [List.length_replicate] using hn)
    simpa only [List.length_replicate] using hp
  · have hp := scalar_initial_invariant (N := N) (List.replicate xs.length false) dims
      (by simpa only [List.length_replicate] using hn)
    simpa only [List.length_replicate] using hp

/-- The correct true-fill scopes also preserve all logical bits and the packed invariant. -/
theorem fillTrueRestrictedCorrect {N : Nat} (xs : List Bool) (dims : List I64)
    {X : Type} [JuliaLean.base.range.JConvert Bool X] (x : X)
    (hn : xs.length ≤ 9223372036854775807)
    (hscope : xs.length ≤ 64 ∨ xs.length % 64 = 0)
    (he : JuliaLean.base.range.JConvert.convert (T := Bool) x = .ok true) :
    let B : BitArray N := ⟨0, int xs.length, dims⟩
    ∃ (out : State),
      (fillBitArray Layer5.Layer2.convertBoolMutation Layer5.Layer2.fillChunkVectorModel B x).run
        (initWords (encodeBits xs)) = (.ok B, out) ∧
      bitValues out B = List.replicate xs.length true ∧ Layer5.Layer2.PackedInvariant out B := by
  refine ⟨initWords (encodeBits (List.replicate xs.length true)),
    fillTrueRestrictedRun xs dims x hn hscope he, ?_, ?_⟩
  · have hp := scalar_bits_initial (N := N) (List.replicate xs.length true) dims
      (by simpa only [List.length_replicate] using hn)
    simpa only [List.length_replicate] using hp
  · have hp := scalar_initial_invariant (N := N) (List.replicate xs.length true) dims
      (by simpa only [List.length_replicate] using hn)
    simpa only [List.length_replicate] using hp
end JuliaLean.Derived.Topic3.Group1
end JuliaLean.Proofs.base.bitarray

namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
namespace JuliaLean.Derived.Topic3.Group1

open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.int
open JuliaLean.base.bitarray JuliaLean.Proofs.base.bitarray
open JuliaLean.Derived.Topic2.Group4

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- The exact true-fill word list also covers the empty input. -/
theorem fillTrueModelRunAll {N : Nat} (xs : List Bool) (dims : List I64)
    {X : Type} [JuliaLean.base.range.JConvert Bool X] (x : X)
    (hn : xs.length ≤ 9223372036854775807)
    (he : JuliaLean.base.range.JConvert.convert (T := Bool) x = .ok true) :
    let B : BitArray N := ⟨0, int xs.length, dims⟩
    (fillBitArray Layer5.Layer2.convertBoolMutation Layer5.Layer2.fillChunkVectorModel B x).run
      (initWords (encodeBits xs)) = (.ok B, initWords (fillTrueModelWords xs.length)) := by
  cases xs with
  | nil => exact fillEmptyRun dims x true he
  | cons b xs => exact fillTrueModelRun (b :: xs) dims x (by simp only [List.length_cons]; omega) hn he

/-- A failed fill conversion leaves every store unchanged and reports its translated error. -/
theorem fillConversionErrorRun {N : Nat} (B : BitArray N) (s : State)
    {X : Type} [JuliaLean.base.range.JConvert Bool X] (x : X)
    (e : JuliaLean.base.range.Exc)
    (he : JuliaLean.base.range.JConvert.convert (T := Bool) x = .error e) :
    (fillBitArray Layer5.Layer2.convertBoolMutation Layer5.Layer2.fillChunkVectorModel B x).run s =
      (.error (Layer5.Layer2.mutationErrorOfRange e), s) := by
  simp only [fillBitArray, shape_run_bind, scalar_conversion_error x e s he]

/-- True conversion fills all logical bits and clears packed padding. -/
theorem fillPublicTrueCorrect {N : Nat} (dims : List I64) (xs : List Bool)
    {X : Type} [JuliaLean.base.range.JConvert Bool X] (x : X)
    (hRank : dims.length = N) (hDims : ∀ d ∈ dims, int 0 ≤ d)
    (hSize : dims.foldl (· * ·) (int 1) = int xs.length)
    (hn : xs.length ≤ 9223372036854775807)
    (he : JuliaLean.base.range.JConvert.convert (T := Bool) x = .ok true) :
    Layer5.Layer2.FillAgrees dims xs x hRank hDims hSize := by
  have hr := fillTrueModelRunAll (N := N) xs dims x hn he
  unfold Layer5.Layer2.FillAgrees
  dsimp only
  rw [he, hr, fillTrueEncoding xs.length hn]
  have hb := scalar_bits_initial (N := N) (List.replicate xs.length true) dims
    (by simpa only [List.length_replicate] using hn)
  have hp := scalar_initial_invariant (N := N) (List.replicate xs.length true) dims
    (by simpa only [List.length_replicate] using hn)
  exact ⟨by simpa only [List.length_replicate] using hb,
    by simpa only [List.length_replicate] using hp⟩

/-- Every successful false conversion satisfies the exact per-input fill statement. -/
theorem fillPublicFalseCorrect {N : Nat} (dims : List I64) (xs : List Bool)
    {X : Type} [JuliaLean.base.range.JConvert Bool X] (x : X)
    (hRank : dims.length = N) (hDims : ∀ d ∈ dims, int 0 ≤ d)
    (hSize : dims.foldl (· * ·) (int 1) = int xs.length)
    (hn : xs.length ≤ 9223372036854775807)
    (he : JuliaLean.base.range.JConvert.convert (T := Bool) x = .ok false) :
    Layer5.Layer2.FillAgrees dims xs x hRank hDims hSize := by
  obtain ⟨out, hr, hb, hi⟩ := fillFalseCorrect (N := N) xs dims x hn he
  unfold Layer5.Layer2.FillAgrees
  dsimp only
  rw [he, hr]
  exact ⟨hb, hi⟩

/-- Every failed conversion satisfies the exact error-preservation requirement. -/
theorem fillPublicErrorCorrect {N : Nat} (dims : List I64) (xs : List Bool)
    {X : Type} [JuliaLean.base.range.JConvert Bool X] (x : X)
    (hRank : dims.length = N) (hDims : ∀ d ∈ dims, int 0 ≤ d)
    (hSize : dims.foldl (· * ·) (int 1) = int xs.length)
    (e : JuliaLean.base.range.Exc)
    (he : JuliaLean.base.range.JConvert.convert (T := Bool) x = .error e) :
    Layer5.Layer2.FillAgrees dims xs x hRank hDims hSize := by
  have hr := fillConversionErrorRun (⟨0, int xs.length, dims⟩ : BitArray N)
    (initWords (encodeBits xs)) x e he
  unfold Layer5.Layer2.FillAgrees
  dsimp only
  rw [he, hr]

theorem fillAgrees_proven : Layer5.FillAgrees := by
  intro N dims xs X inst x hRank hDims hSize _ hBound
  have hn : xs.length ≤ 9223372036854775807 := by
    change xs.length < 4611686018427387903 at hBound
    omega
  cases he : JuliaLean.base.range.JConvert.convert (T := Bool) x with
  | error e => exact fillPublicErrorCorrect dims xs x hRank hDims hSize e he
  | ok value =>
    cases value with
    | false => exact fillPublicFalseCorrect dims xs x hRank hDims hSize hn he
    | true => exact fillPublicTrueCorrect dims xs x hRank hDims hSize hn he
end JuliaLean.Derived.Topic3.Group1
end JuliaLean.Proofs.base.bitarray

section
namespace JuliaLean.Derived.Topic5.Group2

open JuliaLean JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic2.Group4
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group1
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group2

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Negative dimensions are rejected before either allocation or filling occurs. -/
theorem ctor_fill_negative_dimension {N : Nat}
    (checked : List I64 → BitMutationM I64) (allocate : Nat → BitMutationM Nat)
    (fill : BitArray N → Bool → BitMutationM (BitArray N))
    (dim : I64) (rest : List I64) (s : State) (hdim : dim.val < 0) :
    (falsesIntegerDims (BitArrayUndef checked allocate) fill (dim :: rest)).run s =
      (.error (.argument s!"dimension size must be ≥ 0, got {dim.val} for dimension {1}"), s) ∧
    (truesIntegerDims (BitArrayUndef checked allocate) fill (dim :: rest)).run s =
      (.error (.argument s!"dimension size must be ≥ 0, got {dim.val} for dimension {1}"), s) := by
  constructor <;>
    simp only [falsesIntegerDims, truesIntegerDims, BitArrayUndef,
      List.forIn_cons, hdim, ite_true, shape_run_bind] <;> rfl

/-- True fill on newly allocated storage masks the final word. -/
theorem ctor_fill_true_positive {N : Nat} (s : State) (n : Nat) (dims : List I64)
    (hp : 0 < n) (hn : n ≤ 9223372036854775807) :
    (fillBitArray (fun b => pure b) fillVectorChunks
      (⟨s.arrays.length, int n, dims⟩ : BitArray N) true).run
      (shiftFreshHeap s (shiftFreshInitial n)) =
      (.ok ⟨s.arrays.length, int n, dims⟩,
        shiftFreshHeap s ((fillTrueModelWords n).map some)) := by
  let count := wordCount n
  let full := List.replicate count (some u64Max)
  have hc : count ≤ 9223372036854775807 := by dsimp only [count]; unfold wordCount; omega
  have hcpos : 0 < count := by dsimp only [count]; unfold wordCount; omega
  have hflen : full.length = count := List.length_replicate
  have hf := ctor_fill_fresh s (shiftFreshInitial n) u64Max
    (by rw [shiftFreshInitialLength]; exact hc)
  rw [shiftFreshInitialLength] at hf
  have hl := shiftFreshLength s full
  rw [hflen] at hl
  have hr := shiftFreshRead s full (count - 1) u64Max
    (by rw [hflen]; exact hc) (by rw [hflen]; omega)
    (by simp only [full, List.getElem?_replicate, show count - 1 < count by omega, ite_true])
  rw [show count - 1 + 1 = count by omega] at hr
  have hw := shiftFreshSet s full (count - 1) (and_int u64Max (maskEnd (int n)))
    (by rw [hflen]; exact hc) (by rw [hflen]; omega)
  rw [fillAndMax, show count - 1 + 1 = count by omega] at hw
  have hout : full.set (count - 1) (some (maskEnd (int n))) = (fillTrueModelWords n).map some := by
    simp only [full, fillTrueModelWords, List.map_set, List.map_replicate]
    rfl
  rw [hout] at hw
  refine fillTrueFrom (fun b => pure b) fillVectorChunks
    (⟨s.arrays.length, int n, dims⟩ : BitArray N) true
    (shiftFreshHeap s (shiftFreshInitial n)) (shiftFreshHeap s full)
    (shiftFreshHeap s ((fillTrueModelWords n).map some)) (int count) u64Max
    rfl (fillPositiveLength n hp hn) hf hl hr ?_
  simpa only [maskEndArray, bitArrayLength, fillAndMax] using hw

/-- The true-fill word list is correct on its complete supported length classes. -/
theorem ctor_true_encoding (n : Nat) (hn : n ≤ 9223372036854775807)
    (hscope : n ≤ 64 ∨ n % 64 = 0) :
    fillTrueModelWords n = encodeBits (List.replicate n true) := by
  rcases hscope with hsmall | hfull
  · by_cases hp : 0 < n
    · exact fillTrueModelSingle n hp hsmall
    · have hz : n = 0 := by omega
      subst n
      exact fillTrueModelFull 0 (by decide) (by decide)
  · exact fillTrueModelFull n hn hfull

/-- Both public fill constructors factor through their successful allocation and fill phases. -/
theorem ctor_fill_pair_from {N : Nat}
    (undef : List I64 → BitMutationM (BitArray N))
    (fill : BitArray N → Bool → BitMutationM (BitArray N))
    (dims : List I64) (B : BitArray N) (s allocated falseState trueState : State)
    (ha : (undef dims).run s = (.ok B, allocated))
    (hf : (fill B false).run allocated = (.ok B, falseState))
    (ht : (fill B true).run allocated = (.ok B, trueState)) :
    (falsesIntegerDims undef fill dims).run s = (.ok B, falseState) ∧
    (truesIntegerDims undef fill dims).run s = (.ok B, trueState) := by
  constructor <;>
    simp only [falsesIntegerDims, truesIntegerDims, shape_run_bind, ha, hf, ht]

/-- Validated fill constructors have exact encodings on the true-fill model's valid scope. -/
theorem ctor_fill_constructors_run {N : Nat} (s : State) (dims : List I64) (n : Nat)
    (hdims : ∀ d ∈ dims, int 0 ≤ d)
    (hproduct : dims.foldl (· * ·) (int 1) = int n)
    (hn : n ≤ 9223372036854775807) (hscope : n ≤ 64 ∨ n % 64 = 0) :
    let undef : List I64 → BitMutationM (BitArray N) :=
      BitArrayUndef (fun ds => pure (ds.foldl (· * ·) (int 1))) allocateChunkVectorModel
    let fill : BitArray N → Bool → BitMutationM (BitArray N) :=
      fillBitArray (fun b => pure b) fillVectorChunks
    (falsesIntegerDims undef fill dims).run s =
      (.ok ⟨s.arrays.length, int n, dims⟩,
        shiftFreshHeap s ((encodeBits (List.replicate n false)).map some)) ∧
    (truesIntegerDims undef fill dims).run s =
      (.ok ⟨s.arrays.length, int n, dims⟩,
        shiftFreshHeap s ((encodeBits (List.replicate n true)).map some)) := by
  dsimp only
  by_cases hp : 0 < n
  · have ha := ctor_native_undef_positive (N := N) dims n s hdims hproduct hp hn
    have hf := ctor_fill_false_positive (N := N) s n dims hp hn
    have ht := ctor_fill_true_positive (N := N) s n dims hp hn
    rw [ctor_true_encoding n hn hscope] at ht
    exact ctor_fill_pair_from _ _ dims _ s _ _ _ ha hf ht
  · have hz : n = 0 := by omega
    subst n
    have ha := ctor_native_undef_zero (N := N) dims s hdims hproduct
    have hf := fillEmptyFrom (fun b => pure b) fillVectorChunks
      (⟨s.arrays.length, int 0, dims⟩ : BitArray N) false false (shiftFreshHeap s []) rfl rfl
    have ht := fillEmptyFrom (fun b => pure b) fillVectorChunks
      (⟨s.arrays.length, int 0, dims⟩ : BitArray N) true true (shiftFreshHeap s []) rfl rfl
    exact ctor_fill_pair_from _ _ dims _ s _ _ _ ha hf ht

/-- A checked pair of constructor executions supplies its original logical observations. -/
theorem ctor_fill_observation_from (dims : List I64) (B : BitArray 2)
    (falseResult trueResult : Except Error (BitArray 2) × State)
    (falseState trueState : State)
    (hf : falseResult = (.ok B, falseState)) (ht : trueResult = (.ok B, trueState))
    (hdims : B.dims = dims)
    (hfalse : bitValues falseState B = List.replicate B.len.val.toNat false)
    (htrue : bitValues trueState B = List.replicate B.len.val.toNat true) :
    (match falseResult.1, trueResult.1 with
    | .ok f, .ok t =>
      f.dims = dims ∧ t.dims = dims ∧
      bitValues falseResult.2 f = List.replicate f.len.val.toNat false ∧
      bitValues trueResult.2 t = List.replicate t.len.val.toNat true
    | _, _ => False) := by
  rw [hf, ht]
  exact ⟨hdims, hdims, hfalse, htrue⟩

/-- The original per-input fill observation holds with explicit size and valid true-fill guards. -/
theorem ctor_fill_constructors_bounded (dims : List I64) (n : Nat)
    (hdims : ∀ d ∈ dims, int 0 ≤ d)
    (hproduct : dims.foldl (· * ·) (int 1) = int n)
    (hn : n ≤ 9223372036854775807) (hscope : n ≤ 64 ∨ n % 64 = 0) :
    let checked : List I64 → BitMutationM I64 := fun ds => pure (ds.foldl (· * ·) (int 1))
    let allocate : Nat → BitMutationM Nat := fun n =>
      mutableAllocate (some ⟨8, false, false⟩) 0 (int (Int.ofNat n))
    let undef : List I64 → BitMutationM (BitArray 2) := BitArrayUndef checked allocate
    let fill : BitArray 2 → Bool → BitMutationM (BitArray 2) :=
      fun B value => fillBitArray (fun x => pure x) fillVectorChunks B value
    let falseResult := (falsesIntegerDims undef fill dims).run (MutableMemory.initial [])
    let trueResult := (truesIntegerDims undef fill dims).run (MutableMemory.initial [])
    match falseResult.1, trueResult.1 with
    | .ok f, .ok t =>
      f.dims = dims ∧ t.dims = dims ∧
      bitValues falseResult.2 f = List.replicate f.len.val.toNat false ∧
      bitValues trueResult.2 t = List.replicate t.len.val.toNat true
    | _, _ => False := by
  have hr := ctor_fill_constructors_run (N := 2) (MutableMemory.initial []) dims n
    hdims hproduct hn hscope
  dsimp only at hr ⊢
  refine ctor_fill_observation_from dims _ _ _ _ _ hr.1 hr.2 rfl ?_ ?_
  all_goals simp only [packedInt_val n hn, Int.toNat_natCast]
  · have h := ctor_fresh_bits (N := 2) (MutableMemory.initial [])
      (List.replicate n false) dims (by simpa only [List.length_replicate] using hn)
    simpa only [List.length_replicate] using h
  · have h := ctor_fresh_bits (N := 2) (MutableMemory.initial [])
      (List.replicate n true) dims (by simpa only [List.length_replicate] using hn)
    simpa only [List.length_replicate] using h
end JuliaLean.Derived.Topic5.Group2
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

/-- Writing every slot once creates the corresponding constant slot list. -/
theorem mtx_fillfold_all {α : Type} (slots : List α) (value : α) :
    (List.range slots.length).foldl (fun ws i => ws.set i value) slots =
      List.replicate slots.length value := by
  apply List.ext_getElem
  · rw [mtx_fillfold_length, List.length_replicate]
  · intro j hj hj'
    have hbound : j < slots.length := by rw [mtx_fillfold_length] at hj; exact hj
    rw [List.getElem_eq_getD (fallback := value),
      mtx_fillfold_get (List.range slots.length) value value slots
        (by intro i hi; exact List.mem_range.mp hi) j,
      if_pos (List.mem_range.mpr hbound), List.getElem_replicate]

/-- The public fill loop initializes every fresh chunk while preserving the
complete earlier heap. -/
theorem mtx_fill_fresh_loop (s : State) (slots : List (Option U64))
    (hn : slots.length ≤ 9223372036854775807) :
    (forIn (intRange (int 1) (int slots.length)) PUnit.unit (fun i _ => do
      mutableSet s.arrays.length (u64 0) i
      pure (ForInStep.yield PUnit.unit))).run (shiftFreshHeap s slots) =
        (.ok PUnit.unit, shiftFreshHeap s (List.replicate slots.length (some (u64 0)))) := by
  have hf := dequeForInFold
    (fun i : Nat => mutableSet s.arrays.length (u64 0) (int ((i + 1 : Nat) : Int)))
    (fun ws i => ws.set i (some (u64 0))) (shiftFreshHeap s)
    (fun ws => ws.length = slots.length) (List.range slots.length)
    (by
      intro ws hw i hi
      exact shiftFreshSet s ws i (u64 0) (by rw [hw]; exact hn)
        (by rw [hw]; exact List.mem_range.mp hi))
    (by intro ws hw i hi; rw [List.length_set]; exact hw) slots rfl
  rw [packedObserve_intRange slots.length hn, List.forIn_map]
  exact hf.trans (congrArg (fun ws => ((.ok PUnit.unit : Except Error PUnit), shiftFreshHeap s ws))
    (mtx_fillfold_all slots (some (u64 0))))

/-- The public typed-fill dispatcher composes its index collection and write loop. -/
theorem mtx_fill_typed_from (handle : Nat) (indices : List I64) (s out : State)
    (hindices : (chunkIndices handle).run s = (.ok indices, s))
    (hloop : (forIn indices PUnit.unit (fun i _ => do
      mutableSet handle (u64 0) i
      pure (ForInStep.yield PUnit.unit))).run s = (.ok PUnit.unit, out)) :
    (fillTyped chunkIndices mutableSet handle (u64 0)).run s = (.ok handle, out) := by
  unfold fillTyped
  rw [mtx_run_bind_ok hindices, mtx_run_bind_ok hloop]
  rfl

/-- The source-selected native Int-to-UInt64 fill dispatch uses its typed loop. -/
theorem mtx_fill_native_from (handle : Nat) (s out : State)
    (hfill : (fillTyped chunkIndices mutableSet handle (u64 0)).run s = (.ok handle, out)) :
    (fillChunksNative handle (u64 0)).run s = (.ok (), out) := by
  have hconvert :
      (liftArray (JuliaLean.base.abstractarray.liftJulia
        (JuliaLean.base.int.convert .u64 (int 0))) : BitMutationM U64).run s =
          (.ok (u64 0), s) := rfl
  have hbang : (fillBang
      (fun (_ : I64) => false) (fun (_ : I64) => u64 0)
      (fun x => liftArray (JuliaLean.base.abstractarray.liftJulia
        (JuliaLean.base.int.convert .u64 x)))
      (fillTyped chunkIndices mutableSet) handle (int 0)).run s = (.ok handle, out) := by
    unfold fillBang
    simp only [Bool.false_eq_true, ite_false]
    rw [mtx_run_bind_ok hconvert]
    exact hfill
  unfold fillChunksNative
  simp only [beq_self_eq_true, ite_true]
  rw [mtx_run_bind_ok hbang]
  rfl
end JuliaLean.Derived.Topic5.Group4



set_option Elab.async false



set_option Elab.async false
namespace JuliaLean.Proofs.base.bitarray.Models1Group15

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int
open JuliaLean.base.bitarray JuliaLean.base.bitarray.Models1Group15

/-- Logical capacity of the partial final chunk, in ordinary arithmetic. -/
def FinalChunkBitCount (len : I64) : Nat :=
  if len.val % 64 = 0 then 64 else (len.val % 64).toNat

/-- Physical mutation invariant for a packed fill. Headers, allocation counts,
all memory sizes, and all cells outside the destination chunk window remain
unchanged. The retained physical final chunk has zero padding; every earlier
chunk is uniformly filled. This describes the actual shared chunk window even
when another alias has changed its length since B's header was created. -/
def FilledChunkWindow {N : Nat} (B : BitArray N) (x : Bool)
    (header : MutableVector) (before after : MutableMemory U64) : Prop :=
  after.arrays = before.arrays ∧ after.memories.length = before.memories.length ∧
  (∀ memory : Nat,
    (after.memories[memory]?).map List.length = (before.memories[memory]?).map List.length) ∧
  (∀ (memory position : Nat),
    (memory ≠ header.reference.1 ∨
      (position : Int) + 1 < header.reference.2.val ∨
      header.reference.2.val + header.size.val ≤ (position : Int) + 1) →
    StoredCell after memory position = StoredCell before memory position) ∧
  (after.contents B.chunks).length = header.size.val.toNat ∧
  (∀ wordIndex : Nat, wordIndex < header.size.val.toNat →
    ∃ word : U64, (after.contents B.chunks)[wordIndex]? = some (some word) ∧
      ∀ bit : Nat, bit < 64 →
        (word.val / (2 : Int) ^ bit) % 2 =
          (if x ∧ (wordIndex + 1 < header.size.val.toNat ∨ bit < FinalChunkBitCount B.len)
           then 1 else 0)) ∧
  (B.len.val ≤ 64 * header.size.val → LogicalBitsEqual after B x)

/-- Bool-valued fill! preserves B's identity and metadata, fills all logical
values when the shared chunk vector still covers them, and records exact
physical writes and padding even after alias growth or shrinkage. Empty B
returns without accessing chunks. For a nonempty B whose shared chunk vector
has been shrunk to zero, false succeeds without writes, while true raises
BoundsError at the final-chunk read after the empty fill. Valid physical vectors
may start with unassigned raw cells because fill overwrites them before reading.
The property does not require chunk count = ceil(length(B)/64), equal ranks,
nonaliasing, or valid unused dims.
Julia source: base/bitarray.jl:368-379 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
Julia documentation: base/array.jl:336-366; doc/src/manual/arrays.md:72.
This property covers the full Bool specialization; the Any-valued method remains
blocked on extensible convert(Bool,x). -/
def FillBoolValuesAndSharedStorage : Prop :=
  ∀ (N : Nat) (B : BitArray N) (x : Bool) (s : MutableMemory U64),
    0 ≤ B.len.val → (B.len.val = 0 ∨ s.validVector B.chunks) →
    let result := (JuliaLean.base.bitarray.Models1Group15.fillBool B x).run s
    if B.len.val = 0 then result.1 = .ok B ∧ result.2 = s
    else ∃ header : MutableVector, s.arrays[B.chunks]? = some header ∧
      if x = true ∧ header.size.val = 0 then
        result.1 = .error .bounds ∧ result.2 = s
      else result.1 = .ok B ∧ FilledChunkWindow B x header s result.2
end JuliaLean.Proofs.base.bitarray.Models1Group15



set_option Elab.async false



set_option Elab.async false
namespace JuliaLean.Derived.Topic9.Group5

open JuliaLean JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.array
open JuliaLean.Proofs.base.bitarray.Models1Group15

def bh_shape_action {α : Type} (action : BitMutationM α) : Prop :=
  ∀ s, FixedHeapShape s (action.run s).2

theorem bh_shape_refl (s : MutableMemory U64) : FixedHeapShape s s :=
  ⟨rfl, rfl, fun _ => rfl⟩

theorem bh_shape_pure {α : Type} (x : α) :
    bh_shape_action (pure x : BitMutationM α) := fun s => bh_shape_refl s

theorem bh_shape_bind {α β : Type} (action : BitMutationM α)
    (next : α → BitMutationM β) (ha : bh_shape_action action)
    (hn : ∀ x, bh_shape_action (next x)) :
    bh_shape_action (action >>= next) := by
  intro s
  simp only [stateExcept_bind]
  rcases he : action.run s with ⟨res, middle⟩
  have hs := ha s
  rw [he] at hs
  cases res with
  | error e => exact hs
  | ok x => exact bh_shape_trans hs (hn x middle)

theorem bh_shape_forIn {α β : Type} (indices : List α)
    (body : α → β → BitMutationM (ForInStep β))
    (hbody : ∀ i b, bh_shape_action (body i b)) (initial : β) :
    bh_shape_action (forIn indices initial body) := by
  induction indices generalizing initial with
  | nil => exact bh_shape_pure initial
  | cons i indices ih =>
    rw [List.forIn_cons]
    apply bh_shape_bind _ _ (hbody i initial)
    intro step
    cases step with
    | done b => exact bh_shape_pure b
    | yield b => exact ih b

theorem bh_shape_read (chunks : Nat) (index : I64) :
    bh_shape_action (mutableGet chunks index : BitMutationM U64) := by
  intro s
  rw [sp_mutableGet_readonly]
  exact bh_shape_refl s

theorem bh_shape_write (chunks : Nat) (word : U64) (index : I64) :
    bh_shape_action (mutableSet chunks word index) :=
  fun s => (sp_mutableSet_frame s chunks word index).1



theorem bh_fill_branch (chunks : Nat) (first last : I64)
    (f g : U64 → U64) (middle : U64) :
    bh_shape_action (do
      let c0 ← mutableGet chunks first
      mutableSet chunks (f c0) first
      forIn (intRange (first + int 1) (last - int 1)) PUnit.unit (fun k _ => do
        mutableSet chunks middle k
        pure (ForInStep.yield PUnit.unit))
      if last > first then
        let c1 ← mutableGet chunks last
        let word := g c1
        mutableSet chunks word last
        pure (some (Sum.inr word))
      else pure (some (Sum.inl false)) :
      BitMutationM JuliaLean.base.bitarray.Models1Group15.FillChunkResult) := by
  apply bh_shape_bind _ _ (bh_shape_read chunks first)
  intro c0
  apply bh_shape_bind _ _ (bh_shape_write chunks (f c0) first)
  intro unit
  apply bh_shape_bind
  · apply bh_shape_forIn
    intro k unit
    apply bh_shape_bind _ _ (bh_shape_write chunks middle k)
    intro unit
    exact bh_shape_pure _
  · intro unit
    split
    · apply bh_shape_bind _ _ (bh_shape_read chunks last)
      intro c1
      apply bh_shape_bind _ _ (bh_shape_write chunks (g c1) last)
      intro unit
      exact bh_shape_pure _
    · exact bh_shape_pure _

theorem bh_fill_shape (chunks : Nat) (value : Bool) (position count : I64) :
    bh_shape_action (JuliaLean.base.bitarray.Models1Group15.fillChunks
      chunks value position count) := by
  unfold JuliaLean.base.bitarray.Models1Group15.fillChunks
  split
  · exact bh_shape_pure _
  · cases getChunksId position with
    | mk k0 l0 =>
      cases getChunksId (position + count - int 1) with
      | mk k1 l1 =>
        dsimp only
        split <;> cases value <;>
          simp only [Bool.false_eq_true, ite_false, ite_true]
        all_goals exact bh_fill_branch chunks k0 k1 _ _ _
end JuliaLean.Derived.Topic9.Group5



set_option Elab.async false



set_option Elab.async false
namespace JuliaLean.Proofs.base.bitarray.Models1Group15

open JuliaLean JuliaLean.base.array JuliaLean.base.bitarray

/-- Full-domain storage-accounting invariant for base/bitarray.jl:235-259.
Nonpositive counts perform no access. Every other outcome, including a partial
write followed by an instrumented unsafe-access error, preserves array headers,
memory-object count and every memory object's size. -/
def FillChunksStorageAccounting : Prop :=
  ∀ (chunks : Nat) (value : Bool) (position count : I64) (before : MutableMemory U64),
    let result := (JuliaLean.base.bitarray.Models1Group15.fillChunks
      chunks value position count).run before
    result.2.arrays = before.arrays ∧
    result.2.memories.length = before.memories.length ∧
    (∀ memory : Nat,
      (result.2.memories[memory]?).map List.length =
        (before.memories[memory]?).map List.length) ∧
    (count.val ≤ 0 → result.1 = .ok none ∧ result.2 = before)
end JuliaLean.Proofs.base.bitarray.Models1Group15



set_option Elab.async false



set_option Elab.async false
namespace JuliaLean.Derived.Topic9.Group5
open JuliaLean JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.array
open JuliaLean.Proofs.base.bitarray.Models1Group15

theorem Models1G15FillChunksStorageAccounting_proven :
    JuliaLean.Proofs.base.bitarray.Models1Group15.FillChunksStorageAccounting := by
  intro chunks value position count before
  have hshape := bh_fill_shape chunks value position count before
  refine ⟨hshape.1, hshape.2.1, hshape.2.2, ?_⟩
  intro hcount
  have hle : count ≤ int 0 := hcount
  simp only [JuliaLean.base.bitarray.Models1Group15.fillChunks, hle,
    ite_true, stateExcept_pure, and_self]
end JuliaLean.Derived.Topic9.Group5



set_option Elab.async false



set_option Elab.async false
namespace JuliaLean.Proofs.base.bitarray

open JuliaLean.Registry
open JuliaLean JuliaLean.base.bitarray

def BooleanVarargsErrors : Prop :=
  ∀ (World D R : Type) (dims : List D)
    (dispatch : List D → ExceptT JuliaLean.base.array.Error (StateM World) R)
    (s final : World) (error : JuliaLean.base.array.Error),
    (dispatch dims).run s = (.error error, final) →
    (falsesVarargsDispatch dispatch dims).run s = (.error error, final) ∧
    (truesVarargsDispatch dispatch dims).run s = (.error error, final)

def BooleanAxesAllocationErrors : Prop :=
  ∀ (World D A R : Type) (dims : D)
    (similar : D → ExceptT JuliaLean.base.array.Error (StateM World) A)
    (fill : A → Bool → ExceptT JuliaLean.base.array.Error (StateM World) R)
    (s final : World) (error : JuliaLean.base.array.Error),
    (similar dims).run s = (.error error, final) →
    (falsesAxesDispatch similar fill dims).run s = (.error error, final) ∧
    (truesAxesDispatch similar fill dims).run s = (.error error, final)

namespace Completion
open JuliaLean JuliaLean.base.array JuliaLean.base.bitarray

theorem booleanVarargsErrors : BooleanVarargsErrors := by
  intro World D R dims dispatch s final error h
  exact ⟨h, h⟩

end Completion

namespace Completion
open JuliaLean JuliaLean.base.array JuliaLean.base.bitarray

theorem booleanAxesAllocationErrors : BooleanAxesAllocationErrors := by
  intro World D A R dims similar fill s final error h
  simp [falsesAxesDispatch, truesAxesDispatch, h]

end Completion

def entriesFill1 : List JuliaLean.Registry.Entry := [
  { id := "bitarray-boolean-varargs-errors", juliaFile := "base/bitarray.jl",
    juliaFns := ["falses(dims::DimOrInd...)", "trues(dims::DimOrInd...)"],
    statement := "Variadic Boolean array construction preserves every requested axis or dimension and propagates the selected tuple constructor's exception and prior effects.",
    source := "base/bitarray.jl:394,413", status := .proven,
    prop := ``BooleanVarargsErrors, thm := some ``Completion.booleanVarargsErrors },
  { id := "bitarray-boolean-axes-allocation-errors", juliaFile := "base/bitarray.jl",
    juliaFns := ["falses(dims::NTuple{N,DimOrInd}) where N",
      "trues(dims::NTuple{N,DimOrInd}) where N"],
    statement := "Axis-aware Boolean construction propagates allocation exceptions and prior effects before any attempt to fill the resulting array.",
    source := "base/bitarray.jl:398,417", status := .proven,
    prop := ``BooleanAxesAllocationErrors, thm := some ``Completion.booleanAxesAllocationErrors },
  { id := "bitarrays-fill", juliaFile := "base/bitarray.jl", juliaFns := ["fill!(::BitArray, x)"],
    statement := "For every valid rank and shape within the size bound, fill! converts x to Bool and fills every logical bit while preserving packed padding; failed conversions leave state unchanged.", source := "base/bitarray.jl:368-379; unused bits are zero (base/bitarray.jl:5-6)",
    status := .proven, prop := ``Layer5.FillAgrees, thm := some ``JuliaLean.Derived.Topic3.Group1.fillAgrees_proven }
]
namespace Models1Group15

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable
open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int
open JuliaLean.base.bitarray JuliaLean.Proofs.base.bitarray
open JuliaLean.base.bitarray.Models1Group15
open JuliaLean.Proofs.base.bitarray.Part1Reasonable

def FillBoolValuesAndSharedStorageReasonable : Prop :=
  ∀ (N : Nat) (B : BitArray N) (x : Bool) (s : MutableMemory U64),
    ArrayInput B → HeapInput s →
    0 ≤ B.len.val → (B.len.val = 0 ∨ s.validVector B.chunks) →
    let result := (JuliaLean.base.bitarray.Models1Group15.fillBool B x).run s
    if B.len.val = 0 then result.1 = .ok B ∧ result.2 = s
    else ∃ header : MutableVector, s.arrays[B.chunks]? = some header ∧
      if x = true ∧ header.size.val = 0 then
        result.1 = .error .bounds ∧ result.2 = s
      else result.1 = .ok B ∧ FilledChunkWindow B x header s result.2

theorem FillBoolValuesAndSharedStorageReasonable_weaken : FillBoolValuesAndSharedStorage → FillBoolValuesAndSharedStorageReasonable := by
  intro h N B x s _ _
  apply h N B x s

end Models1Group15
def entriesFill3 : List JuliaLean.Registry.Entry := [
  { id := "bitarray-fill-chunks-storage-accounting",
    juliaFile := "base/bitarray.jl",
    juliaFns := ["fill_chunks!(Bc::Array{UInt64}, x::Bool, pos::Int, numbits::Int)"],
    statement := "Chunk fill preserves all array headers, memory-object counts and memory sizes on every result, including partial failures. Nonpositive counts return nothing without accessing storage.",
    source := "base/bitarray.jl:235-259",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.bitarray.Models1Group15.FillChunksStorageAccounting,
    thm := some ``JuliaLean.Derived.Topic9.Group5.Models1G15FillChunksStorageAccounting_proven,
    notes := "Full signed position/count and arbitrary instrumented heap domain. Invalid unchecked accesses remain obligations at the existing memory boundary." }
]
end JuliaLean.Proofs.base.bitarray


namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.base.array JuliaLean.base.bitarray

def FillConversionErrors : Prop :=
  ∀ (N : Nat) (X : Type) (B : BitArray N) (x : X)
    (convertBool : X → BitMutationM Bool) (s final : MutableMemory U64)
    (error : JuliaLean.base.array.Error),
    (convertBool x).run s = (.error error, final) →
    (JuliaLean.base.bitarray.Models1Group15.fillConvert convertBool B x).run s =
      (.error error, final)

namespace Completion
open JuliaLean JuliaLean.base.array JuliaLean.base.bitarray

theorem fillConversionErrors : FillConversionErrors := by
  intro N X B x convertBool s final error h
  simp [Models1Group15.fillConvert, h]

end Completion

def entriesFill4 : List JuliaLean.Registry.Entry := [
  { id := "bitarray-fill-conversion-errors", juliaFile := "base/bitarray.jl",
    juliaFns := ["fill!(B::BitArray, x)"],
    statement := "Filling propagates the exception and prior effects of a failed element conversion, even for an empty BitArray, without performing any subsequent packed-storage writes.",
    source := "base/bitarray.jl:368-379",
    status := .proven, prop := ``FillConversionErrors, thm := some ``Completion.fillConversionErrors }
]

end JuliaLean.Proofs.base.bitarray

namespace JuliaLean.Proofs.base.bitarray

namespace Part1BooleanConstruction

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable
open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.base.bitarray.Models1Group15
open JuliaLean.Proofs.base.bitarray JuliaLean.Proofs.base.bitarray.Models1Group15
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic2.Group4
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group1
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group2
open JuliaLean.Derived.Topic5.Group2
open JuliaLean.Derived.Topic5.Group4 JuliaLean.Derived.Topic9.Group5
open JuliaLean.Proofs.base.int


private theorem fbZeroFill (handle : Nat) : fillChunkZero handle = fillChunkWord handle (u64 0) := rfl

private theorem fbMathBit (word : U64) (bit : Nat) :
    (word.val / (2 : Int) ^ bit) % 2 = if packedBit word bit then 1 else 0 := by
  have h := bh_int_bit word bit
  rw [pattern_of_nonneg word word.property.1] at h
  change ((word.val / (2 : Int) ^ bit) % 2 == 1) = packedBit word bit at h
  have hnonneg := Int.emod_nonneg (word.val / (2 : Int) ^ bit) (by decide : (2 : Int) ≠ 0)
  have hlt := Int.emod_lt_of_pos (word.val / (2 : Int) ^ bit) (by decide : (0 : Int) < 2)
  cases hb : packedBit word bit with
  | false =>
    rw [hb] at h
    have hne := beq_eq_false_iff_ne.mp h
    simp only [hb, Bool.false_eq_true, ite_false]
    omega
  | true =>
    rw [hb] at h
    have he := beq_iff_eq.mp h
    simp only [hb, ite_true]
    exact he

end Part1BooleanConstruction

namespace Part1FillWindow

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable
open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.base.bitarray.Models1Group15
open JuliaLean.Proofs.base.array JuliaLean.Proofs.base.bitarray
open JuliaLean.Proofs.base.bitarray.Models1Group15
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic2.Group4
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group1
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group2
open JuliaLean.Derived.Topic5.Group2
open JuliaLean.Derived.Topic5.Group4 JuliaLean.Derived.Topic9.Group5
open JuliaLean.Proofs.base.bitarray.Part1BooleanConstruction


private def fwStore (s : State) (memory : Nat)
    (front cells back : List (Option U64)) : State :=
  {s with memories := s.memories.set memory (front ++ cells ++ back)}

private theorem fwMemory (s : State) (memory : Nat)
    (front cells back : List (Option U64)) (hm : memory < s.memories.length) :
    (fwStore s memory front cells back).memories[memory]? = some (front ++ cells ++ back) :=
  List.getElem?_set_self hm

private theorem fwOriginal (s : State) (memory : Nat)
    (front cells back : List (Option U64))
    (hm : s.memories[memory]? = some (front ++ cells ++ back)) :
    fwStore s memory front cells back = s := by
  obtain ⟨hbound, hvalue⟩ := List.getElem?_eq_some_iff.mp hm
  have hset : s.memories.set memory (front ++ cells ++ back) = s.memories := by
    rw [← hvalue]
    exact List.set_getElem_self hbound
  simp only [fwStore, hset]

private theorem fwShape (s : State) (memory : Nat)
    (front before after back : List (Option U64)) (hm : memory < s.memories.length)
    (hlen : after.length = before.length) :
    FixedHeapShape (fwStore s memory front before back) (fwStore s memory front after back) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [fwStore, List.length_set]
  · intro m
    by_cases he : memory = m
    · subst m
      rw [fwMemory s memory front before back hm, fwMemory s memory front after back hm]
      simp only [Option.map_some, List.length_append, hlen]
    · simp only [fwStore, List.getElem?_set_ne he]

private theorem fwContents (s : State) (handle memory : Nat) (offset count : I64)
    (front cells back : List (Option U64)) (hm : memory < s.memories.length)
    (ha : s.arrays[handle]? = some ⟨(memory, offset), count⟩)
    (hoff : offset.val = (front.length : Int) + 1)
    (hn : count.val = (cells.length : Int)) :
    (fwStore s memory front cells back).contents handle = cells := by
  have hbase : (offset.val - 1).toNat = front.length := by rw [hoff]; omega
  have hsize : count.val.toNat = cells.length := by rw [hn, Int.toNat_natCast]
  simp only [MutableMemory.contents, show (fwStore s memory front cells back).arrays = s.arrays from rfl,
    ha, fwMemory s memory front cells back hm, Option.getD_some, hbase, hsize]
  rw [List.append_assoc]
  have hdrop : (front ++ (cells ++ back)).drop front.length = cells ++ back :=
    List.drop_left' rfl
  rw [hdrop]
  exact List.take_left

private theorem fwLength (s : State) (handle memory : Nat) (offset count : I64)
    (front cells back : List (Option U64))
    (ha : s.arrays[handle]? = some ⟨(memory, offset), count⟩) :
    (mutableLength handle).run (fwStore s memory front cells back) =
      (.ok count, fwStore s memory front cells back) := by
  simp only [mutableLength, mutableVector, shape_run_bind, shape_run_get,
    show (fwStore s memory front cells back).arrays = s.arrays from rfl, ha, shape_run_pure]

private theorem fwIndexBounds (count i : I64) (size j : Nat)
    (hc : count.val = (size : Int)) (hi : i.val = ((j + 1 : Nat) : Int))
    (hj : j < size) : 1 ≤ i.val ∧ i.val ≤ count.val := by
  rw [hi, hc]
  exact ⟨by omega, by omega⟩

private theorem fwIndexAddress (offset i : I64) (front j : Nat)
    (hoff : offset.val = (front : Int) + 1) (hi : i.val = ((j + 1 : Nat) : Int)) :
    (offset.val + i.val - 2).toNat = front + j := by
  rw [hoff, hi]
  omega

private theorem fwIndexAddressSet (offset i : I64) (front j : Nat)
    (hoff : offset.val = (front : Int) + 1) (hi : i.val = ((j + 1 : Nat) : Int)) :
    (offset.val - 1 + i.val - 1).toNat = front + j := by
  rw [show offset.val - 1 + i.val - 1 = offset.val + i.val - 2 by omega]
  exact fwIndexAddress offset i front j hoff hi

private theorem fwSet (s : State) (handle memory : Nat) (offset count : I64)
    (front cells back : List (Option U64)) (hm : memory < s.memories.length)
    (ha : s.arrays[handle]? = some ⟨(memory, offset), count⟩)
    (hoff : offset.val = (front.length : Int) + 1)
    (hn : count.val = (cells.length : Int))
    (hv : (fwStore s memory front cells back).validVector handle)
    (j : Nat) (hj : j < cells.length) (word : U64) :
    (mutableSet handle word (int ((j + 1 : Nat) : Int))).run
      (fwStore s memory front cells back) =
        (.ok (), fwStore s memory front (cells.set j (some word)) back) := by
  have hm' := fwMemory s memory front cells back hm
  have hvec : VecAt (fwStore s memory front cells back) handle memory offset count
      (front ++ cells ++ back) := by
    have hv' := hv
    unfold MutableMemory.validVector at hv'
    simp only [show (fwStore s memory front cells back).arrays = s.arrays from rfl,
      ha, hm'] at hv'
    exact ⟨ha, hm', hv'.2.1, hv'.1, hv'.2.2.1, hv'.2.2.2⟩
  have hc : cells.length ≤ 9223372036854775807 := by
    have hc := count.property.2
    change count.val ≤ 9223372036854775807 at hc
    omega
  have hi := packedInt_val (j + 1) (by omega : j + 1 ≤ 9223372036854775807)
  have hbounds := fwIndexBounds count (int ((j + 1 : Nat) : Int)) cells.length j hn hi hj
  have hindex := fwIndexAddressSet offset (int ((j + 1 : Nat) : Int)) front.length j hoff hi
  have hwrite := vwSet_run (fwStore s memory front cells back) handle memory offset count
    (front ++ cells ++ back) hvec (int ((j + 1 : Nat) : Int)) hbounds word
  have hset : (front ++ cells ++ back).set (front.length + j) (some word) =
      front ++ cells.set j (some word) ++ back := by
    rw [List.append_assoc, List.set_append_right _ _ (Nat.le_add_right front.length j),
      Nat.add_sub_cancel_left, List.set_append_left _ _ hj, ← List.append_assoc]
  simpa only [hindex, fwStore, List.set_set, hset] using hwrite

private theorem fwGet (s : State) (handle memory : Nat) (offset count : I64)
    (front cells back : List (Option U64)) (hm : memory < s.memories.length)
    (ha : s.arrays[handle]? = some ⟨(memory, offset), count⟩)
    (hoff : offset.val = (front.length : Int) + 1)
    (hn : count.val = (cells.length : Int)) (j : Nat) (hj : j < cells.length)
    (word : U64) (hword : cells[j]? = some (some word)) :
    (mutableGet handle (int ((j + 1 : Nat) : Int))).run
      (fwStore s memory front cells back) =
        (.ok word, fwStore s memory front cells back) := by
  have hc : cells.length ≤ 9223372036854775807 := by
    have hc := count.property.2
    change count.val ≤ 9223372036854775807 at hc
    omega
  have hi := packedInt_val (j + 1) (by omega : j + 1 ≤ 9223372036854775807)
  have hbounds := fwIndexBounds count (int ((j + 1 : Nat) : Int)) cells.length j hn hi hj
  have hindex := fwIndexAddress offset (int ((j + 1 : Nat) : Int)) front.length j hoff hi
  have hget : (front ++ cells ++ back)[front.length + j]? = some (some word) := by
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right front.length j),
      Nat.add_sub_cancel_left, List.getElem?_append_left hj, hword]
  rw [sp_mutableGet_run]
  simp only [show (fwStore s memory front cells back).arrays = s.arrays from rfl,
    ha, hbounds, and_self, ite_true, fwMemory s memory front cells back hm, hindex, hget]

private theorem fwWordLoop (s : State) (handle memory : Nat) (offset count : I64)
    (front cells back : List (Option U64)) (hm : memory < s.memories.length)
    (ha : s.arrays[handle]? = some ⟨(memory, offset), count⟩)
    (hoff : offset.val = (front.length : Int) + 1)
    (hn : count.val = (cells.length : Int))
    (hv : (fwStore s memory front cells back).validVector handle) (word : U64) :
    (forIn (intRange (int 1) count) PUnit.unit (fun i _ => do
      mutableSet handle word i
      pure (ForInStep.yield PUnit.unit))).run (fwStore s memory front cells back) =
        (.ok PUnit.unit, fwStore s memory front (List.replicate cells.length (some word)) back) := by
  have hc : cells.length ≤ 9223372036854775807 := by
    have hc := count.property.2
    change count.val ≤ 9223372036854775807 at hc
    omega
  have hcount : count = int cells.length := Subtype.ext (hn.trans (packedInt_val cells.length hc).symm)
  have h := dequeForInFold
    (fun j : Nat => mutableSet handle word (int ((j + 1 : Nat) : Int)))
    (fun ws j => ws.set j (some word)) (fun ws => fwStore s memory front ws back)
    (fun ws => ws.length = cells.length) (List.range cells.length)
    (by
      intro ws hw j hj
      exact fwSet s handle memory offset count front ws back hm ha hoff
        (by rw [hw]; exact hn)
        (bh_shape_preserves_valid (fwShape s memory front cells ws back hm hw) handle hv)
        j (by rw [hw]; exact List.mem_range.mp hj) word)
    (by intro ws hw j hj; rw [List.length_set]; exact hw) cells rfl
  rw [hcount, packedObserve_intRange cells.length hc, List.forIn_map]
  exact h.trans (congrArg
    (fun ws => ((.ok PUnit.unit : Except Error PUnit), fwStore s memory front ws back))
    (mtx_fillfold_all cells (some word)))

theorem fillChunkWordRun (handle : Nat) (word : U64) (indices : List I64) (s out : State)
    (hindices : (chunkIndices handle).run s = (.ok indices, s))
    (hloop : (forIn indices PUnit.unit (fun i _ => do
      mutableSet handle word i
      pure (ForInStep.yield PUnit.unit))).run s = (.ok PUnit.unit, out)) :
    (fillChunkWord handle word).run s = (.ok (), out) := by
  simp only [fillChunkWord, JuliaLean.base.array.fillBang, ite_true,
    JuliaLean.base.array.fillTyped, shape_run_bind, hindices, hloop, shape_run_pure]

private theorem fwWordFill (s : State) (handle memory : Nat) (offset count : I64)
    (front cells back : List (Option U64)) (hm : memory < s.memories.length)
    (ha : s.arrays[handle]? = some ⟨(memory, offset), count⟩)
    (hoff : offset.val = (front.length : Int) + 1)
    (hn : count.val = (cells.length : Int))
    (hv : (fwStore s memory front cells back).validVector handle) (word : U64) :
    (fillChunkWord handle word).run (fwStore s memory front cells back) =
      (.ok (), fwStore s memory front (List.replicate cells.length (some word)) back) := by
  have hindices : (chunkIndices handle).run (fwStore s memory front cells back) =
      (.ok (intRange (int 1) count), fwStore s memory front cells back) := by
    simp only [chunkIndices, JuliaLean.base.abstractarray.eachindexDense, shape_run_bind,
      fwLength s handle memory offset count front cells back ha, shape_run_pure]
  exact fillChunkWordRun handle word _ _ _ hindices
    (fwWordLoop s handle memory offset count front cells back hm ha hoff hn hv word)

private theorem fwWordPost (P : State → Prop) (handle : Nat) (word : U64)
    (hset : ∀ value index, rc_actionPost P (fun _ => True) (mutableSet handle value index)) :
    rc_actionPost P (fun _ => True) (fillChunkWord handle word) := by
  simp only [fillChunkWord, JuliaLean.base.array.fillBang, ite_true,
    JuliaLean.base.array.fillTyped, chunkIndices,
    JuliaLean.base.abstractarray.eachindexDense, bind_assoc, pure_bind]
  apply rc_ap_bind P _ _ _ (rc_ap_length P handle)
  intro count
  apply rc_ap_bind P _ _ _ (rc_ap_forIn P _ PUnit.unit _ (by
    intro index unit
    apply rc_ap_bind P _ _ _ (hset word index)
    intro unit
    exact rc_ap_pure P _ (ForInStep.yield PUnit.unit) True.intro))
  intro unit
  exact rc_ap_pure P _ () True.intro

private theorem fwBoolPost {N : Nat} (P : State → Prop) (B : BitArray N) (value : Bool)
    (hset : ∀ word index, rc_actionPost P (fun _ => True) (mutableSet B.chunks word index)) :
    rc_actionPost P (fun _ => True) (fillBool B value) := by
  simp only [fillBool, fillConvert, JuliaLean.base.number.convertSame, pure_bind]
  split
  · exact rc_ap_pure P _ B True.intro
  · cases value with
    | false =>
      simp only [Bool.not_false, ite_true, fbZeroFill]
      apply rc_ap_bind P _ _ _ (fwWordPost P B.chunks (u64 0) hset)
      intro unit
      exact rc_ap_pure P _ B True.intro
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      apply rc_ap_bind P _ _ _ (fwWordPost P B.chunks u64Max hset)
      intro unit
      apply rc_ap_bind P _ _ _ (rc_ap_length P B.chunks)
      intro index
      apply rc_ap_bind P _ _ _ (rc_ap_get P B.chunks index)
      intro word
      apply rc_ap_bind P _ _ _ (hset (and_int word (maskEndArray B)) index)
      intro unit
      exact rc_ap_pure P _ B True.intro

private theorem fwFrame {N : Nat} (s : State) (B : BitArray N) (value : Bool) :
    DestinationFrame s ((fillBool B value).run s).2 B.chunks := by
  have hp := fwBoolPost (fun after => DestinationFrame s after B.chunks) B value
    (fun word index => bh_ap_frame_set s B.chunks word index)
  exact (hp s (sp_frame_refl s B.chunks)).1

private def fwResultWords {N : Nat} (B : BitArray N) (value : Bool) (count : Nat) : List (Option U64) :=
  if value then (List.replicate count (some u64Max)).set (count - 1) (some (maskEndArray B))
  else List.replicate count (some (u64 0))

private theorem fwResultLength {N : Nat} (B : BitArray N) (value : Bool) (count : Nat) :
    (fwResultWords B value count).length = count := by
  cases value <;> simp only [fwResultWords, Bool.false_eq_true, ite_false, ite_true,
    List.length_set, List.length_replicate]

private theorem fwFalseRun {N : Nat} (s : State) (B : BitArray N) (memory : Nat) (offset count : I64)
    (front cells back : List (Option U64)) (hm : memory < s.memories.length)
    (ha : s.arrays[B.chunks]? = some ⟨(memory, offset), count⟩)
    (hoff : offset.val = (front.length : Int) + 1)
    (hn : count.val = (cells.length : Int))
    (hv : (fwStore s memory front cells back).validVector B.chunks)
    (hz : (B.len == int 0) = false) :
    (fillBool B false).run (fwStore s memory front cells back) =
      (.ok B, fwStore s memory front (fwResultWords B false cells.length) back) := by
  have hf := fwWordFill s B.chunks memory offset count front cells back hm ha hoff hn hv (u64 0)
  simp only [fillBool, fillConvert, JuliaLean.base.number.convertSame,
    shape_run_bind, shape_run_pure, hz, Bool.false_eq_true, ite_false,
    Bool.not_false, ite_true, fbZeroFill, hf, fwResultWords]

private theorem fwTrueRun {N : Nat} (s : State) (B : BitArray N) (memory : Nat) (offset count : I64)
    (front cells back : List (Option U64)) (hm : memory < s.memories.length)
    (ha : s.arrays[B.chunks]? = some ⟨(memory, offset), count⟩)
    (hoff : offset.val = (front.length : Int) + 1)
    (hn : count.val = (cells.length : Int))
    (hv : (fwStore s memory front cells back).validVector B.chunks)
    (hz : (B.len == int 0) = false) (hp : 0 < cells.length) :
    (fillBool B true).run (fwStore s memory front cells back) =
      (.ok B, fwStore s memory front (fwResultWords B true cells.length) back) := by
  let full := List.replicate cells.length (some u64Max)
  have hfull : full.length = cells.length := List.length_replicate
  have hvalid := bh_shape_preserves_valid (fwShape s memory front cells full back hm hfull) B.chunks hv
  have hc : cells.length ≤ 9223372036854775807 := by
    have h := count.property.2
    change count.val ≤ 9223372036854775807 at h
    omega
  have hcount : count = int cells.length := Subtype.ext (hn.trans (packedInt_val cells.length hc).symm)
  have hidx : cells.length - 1 + 1 = cells.length := by omega
  have hf := fwWordFill s B.chunks memory offset count front cells back hm ha hoff hn hv u64Max
  have hl := fwLength s B.chunks memory offset count front full back ha
  have hr := fwGet s B.chunks memory offset count front full back hm ha hoff
    (by rw [hfull]; exact hn) (cells.length - 1) (by rw [hfull]; omega) u64Max
    (by simp only [full, List.getElem?_replicate, show cells.length - 1 < cells.length by omega, ite_true])
  have hw := fwSet s B.chunks memory offset count front full back hm ha hoff
    (by rw [hfull]; exact hn) hvalid (cells.length - 1) (by rw [hfull]; omega) (maskEndArray B)
  rw [hidx, ← hcount] at hr hw
  dsimp only [full] at hl hr hw
  simp only [fillBool, fillConvert, JuliaLean.base.number.convertSame,
    shape_run_bind, shape_run_pure, hz, Bool.false_eq_true, ite_false,
    Bool.not_true, hf, hl, hr, fillAndMax, hw, fwResultWords, ite_true]

private theorem fwTrueZeroRun {N : Nat} (s : State) (B : BitArray N) (memory : Nat) (offset count : I64)
    (front cells back : List (Option U64)) (hm : memory < s.memories.length)
    (ha : s.arrays[B.chunks]? = some ⟨(memory, offset), count⟩)
    (hoff : offset.val = (front.length : Int) + 1)
    (hn : count.val = (cells.length : Int))
    (hv : (fwStore s memory front cells back).validVector B.chunks)
    (hz : (B.len == int 0) = false) (hc : count.val = 0) :
    (fillBool B true).run (fwStore s memory front cells back) =
      (.error .bounds, fwStore s memory front cells back) := by
  have hempty : cells = [] := List.length_eq_zero_iff.mp (by omega)
  have hcount : count = int 0 := Subtype.ext hc
  subst cells
  subst count
  have hf := fwWordFill s B.chunks memory offset (int 0) front [] back hm ha hoff hn hv u64Max
  have hl := fwLength s B.chunks memory offset (int 0) front [] back ha
  have hr : (mutableGet B.chunks (int 0)).run (fwStore s memory front [] back) =
      (.error .bounds, fwStore s memory front [] back) := by
    rw [sp_mutableGet_run]
    simp only [show (fwStore s memory front [] back).arrays = s.arrays from rfl, ha,
      show ¬ (1 ≤ (int 0).val ∧ (int 0).val ≤ (int 0).val) by decide, ite_false]
  simp only [fillBool, fillConvert, JuliaLean.base.number.convertSame,
    shape_run_bind, shape_run_pure, hz, Bool.false_eq_true, ite_false,
    Bool.not_true, hf, List.length_nil, List.replicate_zero, hl, hr]

private theorem fwMaskBit {N : Nat} (B : BitArray N) (hB : 0 ≤ B.len.val) (bit : Nat) :
    packedBit (maskEndArray B) bit = decide (bit < FinalChunkBitCount B.len) := by
  let n := B.len.val.toNat
  have hn : (n : Int) = B.len.val := Int.toNat_of_nonneg hB
  have hmax := B.len.property.2
  change B.len.val ≤ 9223372036854775807 at hmax
  have hnmax : n ≤ 9223372036854775807 := by omega
  have hlen : B.len = int n := Subtype.ext (by rw [packedInt_val n hnmax]; exact hn.symm)
  simp only [maskEndArray, bitArrayLength, hlen, packedMask_bit n bit hnmax,
    FinalChunkBitCount, packedInt_val n hnmax]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  split <;> omega

private theorem fwWordsMeaning {N : Nat} (B : BitArray N) (value : Bool) (count : Nat)
    (hB : 0 ≤ B.len.val) (j : Nat) (hj : j < count) :
    ∃ word : U64, (fwResultWords B value count)[j]? = some (some word) ∧
      ∀ bit : Nat, bit < 64 →
        (word.val / (2 : Int) ^ bit) % 2 =
          (if value ∧ (j + 1 < count ∨ bit < FinalChunkBitCount B.len) then 1 else 0) := by
  cases value with
  | false =>
    refine ⟨u64 0, ?_, ?_⟩
    · simp only [fwResultWords, Bool.false_eq_true, ite_false, List.getElem?_replicate, hj, ite_true]
    · intro bit hb
      rw [fbMathBit, packedBit_zero]
      simp only [Bool.false_eq_true, false_and, ite_false]
  | true =>
    by_cases he : count - 1 = j
    · subst j
      refine ⟨maskEndArray B, ?_, ?_⟩
      · simp only [fwResultWords, ite_true]
        exact List.getElem?_set_self (by rw [List.length_replicate]; omega)
      · intro bit hb
        rw [fbMathBit, fwMaskBit B hB bit]
        simp only [show ¬ count - 1 + 1 < count by omega, false_or,
          true_and, decide_eq_true_eq]
    · refine ⟨u64Max, ?_, ?_⟩
      · simp only [fwResultWords, ite_true, List.getElem?_set_ne he,
          List.getElem?_replicate, hj, ite_true]
      · intro bit hb
        rw [fbMathBit, packedBit_max]
        simp only [hb, decide_true, ite_true,
          show j + 1 < count by omega, true_or, true_and]

private theorem fwLogicalTail (len : I64) (count position : Nat) (hlen : 0 ≤ len.val)
    (hcover : len.val ≤ 64 * (count : Int)) (hi : position < len.val.toNat) :
    position / 64 + 1 < count ∨ position % 64 < FinalChunkBitCount len := by
  unfold FinalChunkBitCount
  split <;> omega

private theorem fwLogicalBits {N : Nat} (after : State) (B : BitArray N) (value : Bool)
    (count : Nat) (hB : 0 ≤ B.len.val)
    (hcontents : after.contents B.chunks = fwResultWords B value count)
    (hcover : B.len.val ≤ 64 * (count : Int)) : LogicalBitsEqual after B value := by
  intro position hi
  have hk : position / 64 < count := by omega
  obtain ⟨word, hget, hbit⟩ := fwWordsMeaning B value count hB (position / 64) hk
  have htail := fwLogicalTail B.len count position hB hcover hi
  dsimp only [PackedBitValue]
  rw [hcontents, hget]
  change some (word.val / 2 ^ (position % 64) % 2) = _
  rw [hbit (position % 64) (Nat.mod_lt _ (by decide))]
  cases value <;> simp only [Bool.false_eq_true, false_and, ite_false, htail, and_true, ite_true]

private theorem fwComplete {N : Nat} (B : BitArray N) (value : Bool) (s : State)
    (hlen : 0 ≤ B.len.val) (hinput : B.len.val = 0 ∨ s.validVector B.chunks) :
    let result := (fillBool B value).run s
    if B.len.val = 0 then result.1 = .ok B ∧ result.2 = s
    else ∃ header : MutableVector, s.arrays[B.chunks]? = some header ∧
      if value = true ∧ header.size.val = 0 then
        result.1 = .error .bounds ∧ result.2 = s
      else result.1 = .ok B ∧ FilledChunkWindow B value header s result.2 := by
  dsimp only
  by_cases hzero : B.len.val = 0
  · rw [if_pos hzero]
    have hz : B.len = int 0 := Subtype.ext hzero
    simp only [fillBool, fillConvert, JuliaLean.base.number.convertSame,
      shape_run_bind, shape_run_pure, hz, beq_self_eq_true, ite_true, and_self]
  · rw [if_neg hzero]
    have hv : s.validVector B.chunks := hinput.resolve_left hzero
    have hz : (B.len == int 0) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro he
      exact hzero (congrArg Subtype.val he)
    cases ha : s.arrays[B.chunks]? with
    | none => simp only [MutableMemory.validVector, ha] at hv
    | some header =>
      cases hm : s.memories[header.reference.1]? with
      | none => simp only [MutableMemory.validVector, ha, hm] at hv
      | some slots =>
        have hg : 0 ≤ header.size.val ∧ 1 ≤ header.reference.2.val ∧
            header.reference.2.val - 1 + header.size.val ≤ (slots.length : Int) ∧
            slots.length < 2 ^ 63 := by
          simpa only [MutableMemory.validVector, ha, hm] using hv
        let start := (header.reference.2.val - 1).toNat
        let count := header.size.val.toNat
        let front := slots.take start
        let cells := (slots.drop start).take count
        let back := (slots.drop start).drop count
        have hs : (start : Int) = header.reference.2.val - 1 := Int.toNat_of_nonneg (by omega)
        have hn : (count : Int) = header.size.val := Int.toNat_of_nonneg hg.1
        have hstart : start ≤ slots.length := by omega
        have hcount : count ≤ slots.length - start := by omega
        have hfront : front.length = start := by
          simp only [front, List.length_take, Nat.min_eq_left hstart]
        have hcells : cells.length = count := by
          simp only [cells, List.length_take, List.length_drop, Nat.min_eq_left hcount]
        have hsum : front ++ cells ++ back = slots := by
          dsimp only [front, cells, back]
          rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
        have hmemory : header.reference.1 < s.memories.length :=
          (List.getElem?_eq_some_iff.mp hm).choose
        have hnativeCount : header.size.val = (cells.length : Int) := by rw [hcells]; exact hn.symm
        have hoffset : header.reference.2.val = (front.length : Int) + 1 := by
          rw [hfront]
          omega
        have horiginal : fwStore s header.reference.1 front cells back = s :=
          fwOriginal s header.reference.1 front cells back (by rw [hsum]; exact hm)
        have hvalid : (fwStore s header.reference.1 front cells back).validVector B.chunks := by
          rw [horiginal]
          exact hv
        refine ⟨header, rfl, ?_⟩
        by_cases hbad : value = true ∧ header.size.val = 0
        · rw [if_pos hbad]
          rcases hbad with ⟨rfl, hcountzero⟩
          have hr := fwTrueZeroRun s B header.reference.1 header.reference.2 header.size
            front cells back hmemory ha hoffset hnativeCount hvalid hz hcountzero
          rw [horiginal] at hr
          exact ⟨congrArg Prod.fst hr, congrArg Prod.snd hr⟩
        · rw [if_neg hbad]
          let after := fwStore s header.reference.1 front (fwResultWords B value cells.length) back
          have hr : (fillBool B value).run s = (.ok B, after) := by
            cases value with
            | false =>
              have h := fwFalseRun s B header.reference.1 header.reference.2 header.size
                front cells back hmemory ha hoffset hnativeCount hvalid hz
              simpa only [horiginal] using h
            | true =>
              have hp : 0 < cells.length := by
                have hne : header.size.val ≠ 0 := fun he => hbad ⟨rfl, he⟩
                omega
              have h := fwTrueRun s B header.reference.1 header.reference.2 header.size
                front cells back hmemory ha hoffset hnativeCount hvalid hz hp
              simpa only [horiginal] using h
          rw [hr]
          refine ⟨rfl, ?_⟩
          have hframe := fwFrame s B value
          rw [hr] at hframe
          have hcontents : after.contents B.chunks = fwResultWords B value cells.length := by
            exact fwContents s B.chunks header.reference.1 header.reference.2 header.size
              front (fwResultWords B value cells.length) back hmemory ha hoffset
              (by rw [fwResultLength]; exact hnativeCount)
          refine ⟨hframe.1.1, hframe.1.2.1, hframe.1.2.2, ?_, ?_, ?_, ?_⟩
          · intro memory position houtside
            exact hframe.2 header ha hv memory position houtside
          · rw [hcontents, fwResultLength, hcells]
          · intro j hj
            change j < count at hj
            rw [← hcells] at hj
            rw [hcontents]
            simpa only [hcells] using fwWordsMeaning B value cells.length hlen j hj
          · intro hcover
            apply fwLogicalBits after B value cells.length hlen hcontents
            simpa only [hnativeCount] using hcover

end Part1FillWindow

namespace Models1Group15

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable
open JuliaLean.Proofs.base.bitarray.Part1FillWindow


theorem FillBoolValuesAndSharedStorageReasonable_proven :
    FillBoolValuesAndSharedStorageReasonable := by
  intro N B value s _ _ hlen hinput
  exact fwComplete B value s hlen hinput

theorem FillBoolValuesAndSharedStorage_proven : FillBoolValuesAndSharedStorage := by
  intro N B value s hlen hinput
  exact fwComplete B value s hlen hinput

end Models1Group15

def entriesFill2 : List JuliaLean.Registry.Entry := [
  { id := "bitarray-fill-bool-storage", juliaFile := "base/bitarray.jl",
    juliaFns := ["fill!(B::BitArray, x) (Bool-valued specialization)"],
    statement := "Bool-valued fill! preserves B's header and all cells outside its shared chunk window, fills logical values when sufficient chunks remain, and preserves final physical-chunk padding. It also models alias growth/shrinkage: an empty logical array performs no access, and a nonempty array with zero remaining chunks throws BoundsError only for true.",
    source := "base/bitarray.jl:368-379; base/array.jl:336-366; doc/src/manual/arrays.md:72", status := .proven,
    rprop := some ``Models1Group15.FillBoolValuesAndSharedStorageReasonable,
    rweaken := some ``Models1Group15.FillBoolValuesAndSharedStorageReasonable_weaken,
    rstatus := .proven, rthm := some ``Models1Group15.FillBoolValuesAndSharedStorageReasonable_proven,
    prop := ``Models1Group15.FillBoolValuesAndSharedStorage,
    thm := some ``Models1Group15.FillBoolValuesAndSharedStorage_proven }
]

end JuliaLean.Proofs.base.bitarray
