import JuliaLean.Proofs.base.bitarray.common.count
import JuliaLean.Proofs.base.bitarray.common.shift
import JuliaLean.Proofs.base.bitarray.common.reshape
import JuliaLean.Proofs.base.bitarray.PushProofHelpersCopy

namespace JuliaLean.Proofs.base.bitarray.PushProofHelpersDelete

open JuliaLean JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic2.Group4
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group1
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group2
open JuliaLean.Derived.Topic5.Group2
open JuliaLean.Proofs.base.bitarray.PushProofHelpersCopy

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

private abbrev vec1 (xs : List Bool) : BitArray 1 := ⟨0, int xs.length, [int xs.length]⟩

private abbrev vec1Len (xs : List Bool) (n : Nat) : BitArray 1 := ⟨0, int n, [int xs.length]⟩

private abbrev bvLen (xs : List Bool) (n : Nat) : BitVector := ⟨0, int n, [int xs.length]⟩

private theorem loop_bind_done {α β : Type} (body : Unit → α → BitMutationM (ForInStep α))
    (rest : α → BitMutationM β) (r r' : α) (s0 s1 s2 : State) (b : β)
    (hstep : (body () r).run s0 = (.ok (.done r'), s1))
    (hrest : (rest r').run s1 = (.ok b, s2)) :
    ((forIn ({} : Lean.Loop) r body) >>= rest).run s0 = (.ok b, s2) := by
  rw [resizeFrontLoopUnfold]
  simp only [bind_assoc, shape_run_bind, hstep, shape_run_pure, hrest]

private theorem loop_bind_yield {α β : Type} (body : Unit → α → BitMutationM (ForInStep α))
    (rest : α → BitMutationM β) (r r' : α) (s0 s1 s2 : State) (b : β)
    (hstep : (body () r).run s0 = (.ok (.yield r'), s1))
    (hrest : ((forIn ({} : Lean.Loop) r' body) >>= rest).run s1 = (.ok b, s2)) :
    ((forIn ({} : Lean.Loop) r body) >>= rest).run s0 = (.ok b, s2) := by
  rw [resizeFrontLoopUnfold]
  simp only [bind_assoc, shape_run_bind, hstep]
  simpa only [shape_run_bind] using hrest

private theorem mem_intRange_nat (lo hi : Nat) (hlo : 1 ≤ lo) (hlohi : lo ≤ hi)
    (hhi : hi ≤ 9223372036854775807)
    (j : I64) (hj : j ∈ intRange (int (lo : Int)) (int (hi : Int))) :
    1 ≤ j.val ∧ j.val ≤ (hi : Int) := by
  have hloV : (int (lo : Int)).val = (lo : Int) := packedInt_val lo (by omega)
  have hhiV : (int (hi : Int)).val = (hi : Int) := packedInt_val hi hhi
  simp only [intRange, List.mem_map, List.mem_range] at hj
  obtain ⟨m, hm, rfl⟩ := hj
  rw [hloV, hhiV] at hm
  change 1 ≤ (JInt.wrap .i64 ((int (lo : Int)).val + (m : Int))).val ∧
    (JInt.wrap .i64 ((int (lo : Int)).val + (m : Int))).val ≤ (hi : Int)
  rw [hloV]
  have hmNat : (m : Int) ≤ (hi : Int) - (lo : Int) := by omega
  have hwrap : (JInt.wrap .i64 ((lo : Int) + (m : Int))).val = (lo : Int) + (m : Int) :=
    wrapInt_of_inRange .i64 _ ⟨by change -9223372036854775808 ≤ _; omega,
      by change _ ≤ 9223372036854775807; omega⟩
  rw [hwrap]; omega

private theorem tailStore_length (words : List U64) (tail : List (Option U64)) :
    (mutableLength 0).run (dequeTailStore words tail) =
      (.ok (int words.length), dequeTailStore words tail) := by
  exact shiftSingleLengthFrom (dequeTailStore words tail) 0 0 (int words.length) rfl

private theorem tailStore_read (words : List U64) (tail : List (Option U64)) (j : Nat)
    (hn : words.length ≤ 9223372036854775807) (hj : j < words.length) :
    (mutableGet 0 (int ((j + 1 : Nat) : Int))).run (dequeTailStore words tail) =
      (.ok (words.getD j (u64 0)), dequeTailStore words tail) := by
  have hsize := packedInt_val words.length hn
  have hi := packedInt_val (j + 1) (by omega)
  have hindex : ((int ((j + 1 : Nat) : Int)).val - 1).toNat = j := by rw [hi]; omega
  have hg : (words.map some ++ tail)[j]? = some (some (words.getD j (u64 0))) := by
    rw [List.getElem?_append_left (by rw [List.length_map]; exact hj), List.getElem?_map,
      List.getElem?_eq_getElem hj, List.getElem_eq_getD]
    rfl
  exact shiftFreshReadFrom (dequeTailStore words tail) 0 0 (words.map some ++ tail)
    (int words.length) (int ((j + 1 : Nat) : Int)) (words.getD j (u64 0)) rfl rfl
    (by rw [hi, hsize]; omega) (by rw [hindex]; exact hg)

private theorem tailStore_set (words : List U64) (tail : List (Option U64)) (j : Nat) (w : U64)
    (hn : words.length ≤ 9223372036854775807) (hj : j < words.length) :
    (mutableSet 0 w (int ((j + 1 : Nat) : Int))).run (dequeTailStore words tail) =
      (.ok (), dequeTailStore (words.set j w) tail) := by
  have hsize := packedInt_val words.length hn
  have hi := packedInt_val (j + 1) (by omega)
  have hindex : ((int ((j + 1 : Nat) : Int)).val - 1).toNat = j := by rw [hi]; omega
  have h := shiftFreshSetFrom (dequeTailStore words tail) 0 0 (words.map some ++ tail)
    (int words.length) (int ((j + 1 : Nat) : Int)) w rfl rfl
    (by rw [hsize, List.length_append, List.length_map]; omega) (by rw [hi, hsize]; omega)
  rw [h, hindex]
  have hset : (words.map some ++ tail).set j (some w) = (words.set j w).map some ++ tail := by
    rw [List.set_append_left _ _ (by rw [List.length_map]; exact hj), ← List.map_set]
  simp only [dequeTailStore, List.set_cons_zero, hset, List.length_set]

private theorem tailStore_contents (words : List U64) (tail : List (Option U64))
    (hn : words.length ≤ 9223372036854775807) :
    (dequeTailStore words tail).contents 0 = words.map some := by
  change ((words.map some ++ tail).drop 0).take (int words.length).val.toNat = words.map some
  rw [packedInt_val words.length hn, Int.toNat_natCast, List.drop_zero]
  exact List.take_left' (List.length_map ..)

private theorem wordStore_deleteEnd (words : List U64) (k spare : Nat)
    (hn : words.length ≤ 9223372036854775807) (hk : k < words.length) :
    (deleteChunkEnd 0 (int ((words.length - k : Nat) : Int))).run (dequeWordStore words spare) =
      (.ok (), dequeTailStore (words.take k) ((words.drop k).map some ++ List.replicate spare none)) := by
  let n := int words.length
  let delta := int ((words.length - k : Nat) : Int)
  let slots := words.map some ++ List.replicate spare none
  let s := dequeWordStore words spare
  have hv : n.val = (words.length : Int) := packedInt_val words.length hn
  have hdv : delta.val = ((words.length - k : Nat) : Int) := packedInt_val (words.length - k) (by omega)
  have hsub : n - delta = int k := by
    change int words.length - int ((words.length - k : Nat) : Int) = int k
    rw [dequeIntSub]; apply congrArg int; omega
  have hremN : (JInt.rem .u64 n).val = (words.length : Int) := by
    change wrapInt .u64 n.val = _; rw [hv]
    exact wrapInt_of_inRange .u64 _ ⟨by change 0 ≤ (words.length : Int); omega,
      by change (words.length : Int) ≤ 18446744073709551615; omega⟩
  have hremD : (JInt.rem .u64 delta).val = ((words.length - k : Nat) : Int) := by
    change wrapInt .u64 delta.val = _; rw [hdv]
    exact wrapInt_of_inRange .u64 _ ⟨by change 0 ≤ ((words.length - k : Nat) : Int); omega,
      by change ((words.length - k : Nat) : Int) ≤ 18446744073709551615; omega⟩
  have hstart : n - delta + one = int ((k + 1 : Nat) : Int) := by
    rw [hsub]; change int k + int 1 = _; rw [packedInt_add]; rfl
  have hraw := dequeDeleteChunks s slots n delta rfl rfl
    (by rw [hv]; simp only [slots, List.length_append, List.length_map]; omega)
    (by change ¬ (JInt.rem .u64 n).val < (JInt.rem .u64 delta).val; rw [hremN, hremD]; omega)
    (by
      intro j hj
      rw [hstart] at hj
      have hb := mem_intRange_nat (k + 1) words.length (by omega) (by omega) hn j hj
      rw [hv]; exact hb)
  rw [hraw, hsub]
  have htakeLen : (words.take k).length = k := by rw [List.length_take, Nat.min_eq_left (by omega)]
  have hsplit : words.map some ++ List.replicate spare none =
      (words.take k).map some ++ ((words.drop k).map some ++ List.replicate spare none) := by
    rw [← List.append_assoc, ← List.map_append, List.take_append_drop]
  simp only [s, dequeWordStore, dequeTailStore, List.set_cons_zero, htakeLen, hsplit]

private theorem rangeSingleFinish_zero_eq (B : BitArray 1) (newL oldC : I64) (s s1 : State)
    (htrim : ((if numBitChunks newL - oldC < int 0 then
        deleteChunkEnd B.chunks (-(numBitChunks newL - oldC))
      else pure ()) : BitMutationM Unit).run s = (.ok (), s1))
    (hnotpos : ¬ (newL > int 0)) :
    (rangeSingleFinish B newL oldC).run s = (.ok { B with len := newL }, s1) := by
  unfold rangeSingleFinish
  by_cases hc : numBitChunks newL - oldC < int 0
  · rw [if_pos hc] at htrim ⊢
    simp only [shape_run_bind, htrim, if_neg hnotpos, shape_run_pure]
  · rw [if_neg hc] at htrim ⊢
    have hsEq : s = s1 := congrArg Prod.snd htrim
    rw [hsEq]
    simp only [if_neg hnotpos, shape_run_pure]

private theorem rangeSingleFinish_pos_eq (B : BitArray 1) (newL oldC lenC : I64)
    (lastWord : U64) (s s1 s2 : State)
    (htrim : ((if numBitChunks newL - oldC < int 0 then
        deleteChunkEnd B.chunks (-(numBitChunks newL - oldC))
      else pure ()) : BitMutationM Unit).run s = (.ok (), s1))
    (hpos : newL > int 0)
    (hlen : (mutableLength B.chunks).run s1 = (.ok lenC, s1))
    (hget : (mutableGet B.chunks lenC).run s1 = (.ok lastWord, s1))
    (hset : (mutableSet B.chunks (and_int lastWord (maskEnd newL)) lenC).run s1 = (.ok (), s2)) :
    (rangeSingleFinish B newL oldC).run s = (.ok { B with len := newL }, s2) := by
  unfold rangeSingleFinish
  by_cases hc : numBitChunks newL - oldC < int 0
  · rw [if_pos hc] at htrim ⊢
    simp only [shape_run_bind, htrim, if_pos hpos, hlen, hget, hset, shape_run_pure]
  · rw [if_neg hc] at htrim ⊢
    have hsEq : s = s1 := congrArg Prod.snd htrim
    rw [hsEq]
    simp only [shape_run_bind, if_pos hpos, hlen, hget, hset, shape_run_pure]

/-- Multiword post-copy cleanup: trims excess chunks and masks unused high bits in the final word,
yielding the exact canonical encoding of `ys`. -/
theorem multiword_rangeSingleFinish (xs ys : List Bool) (ws : List U64) (spare : Nat)
    (hn : xs.length ≤ 9223372036854775807)
    (hwl : ws.length = wordCount xs.length)
    (hle : ys.length ≤ xs.length)
    (hbits : ∀ i < ys.length, packedBit (ws.getD (i / 64) (u64 0)) (i % 64) = ys.getD i false) :
    ∃ out : State,
      (rangeSingleFinish (vec1 xs) (int ys.length) (int ws.length)).run (dequeWordStore ws spare) =
        (.ok (vec1Len xs ys.length), out) ∧
      out.contents 0 = (encodeBits ys).map some ∧
      bitValues out (vec1Len xs ys.length) = ys ∧
      Layer5.Layer2.PackedInvariant out (vec1Len xs ys.length) := by
  let k := wordCount ys.length
  have hkle : k ≤ ws.length := by rw [hwl]; dsimp only [k]; unfold wordCount; omega
  have hwsMax : ws.length ≤ 9223372036854775807 := by rw [hwl]; unfold wordCount; omega
  have hkMax : k ≤ 9223372036854775807 := by omega
  have hysMax : ys.length ≤ 9223372036854775807 := by omega
  have hnc : numBitChunks (int ys.length) = int k := shiftFreshNumChunks ys.length hysMax
  have htrim : ∃ tail : List (Option U64),
      ((if numBitChunks (int ys.length) - int ws.length < int 0 then
          deleteChunkEnd 0 (-(numBitChunks (int ys.length) - int ws.length))
        else pure ()) : BitMutationM Unit).run (dequeWordStore ws spare) =
        (.ok (), dequeTailStore (ws.take k) tail) := by
    rw [hnc]
    have hdiff : (int (k : Int) - int (ws.length : Int)).val = (k : Int) - (ws.length : Int) := by
      change wrapInt .i64 ((int k).val - (int ws.length).val) = _
      rw [packedInt_val k hkMax, packedInt_val ws.length hwsMax]
      exact wrapInt_of_inRange .i64 _ ⟨by change -9223372036854775808 ≤ _; omega,
        by change _ ≤ 9223372036854775807; omega⟩
    by_cases hlt : k < ws.length
    · have hneg : int (k : Int) - int (ws.length : Int) < int 0 := by
        change (int k - int ws.length).val < 0; rw [hdiff]; omega
      have hnegEq : -(int (k : Int) - int (ws.length : Int)) = int ((ws.length - k : Nat) : Int) := by
        apply Subtype.ext
        change wrapInt .i64 (-(int k - int ws.length).val) = (int ((ws.length - k : Nat) : Int)).val
        rw [hdiff, packedInt_val (ws.length - k) (by omega)]
        have he : -((k : Int) - (ws.length : Int)) = ((ws.length - k : Nat) : Int) := by omega
        rw [he]
        exact wrapInt_of_inRange .i64 _ ⟨by change -9223372036854775808 ≤ _; omega,
          by change _ ≤ 9223372036854775807; omega⟩
      rw [if_pos hneg, hnegEq]
      exact ⟨(ws.drop k).map some ++ List.replicate spare none, wordStore_deleteEnd ws k spare hwsMax hlt⟩
    · have heq : k = ws.length := by omega
      have hnotneg : ¬ (int (k : Int) - int (ws.length : Int) < int 0) := by
        change ¬ (int k - int ws.length).val < 0; rw [hdiff]; omega
      rw [if_neg hnotneg, heq, List.take_length]
      exact ⟨List.replicate spare none, rfl⟩
  obtain ⟨tail, htrimRun⟩ := htrim
  have htakeLen : (ws.take k).length = k := by rw [List.length_take, Nat.min_eq_left hkle]
  let B' : BitArray 1 := { vec1 xs with len := int ys.length }
  by_cases hys0 : ys.length = 0
  · have hk0 : k = 0 := by dsimp only [k]; rw [hys0]; rfl
    have hysNil : ys = [] := List.eq_nil_of_length_eq_zero hys0
    have hnotpos : ¬ (int ys.length > int 0) := by rw [hys0]; decide
    have htakeNil : ws.take k = encodeBits ys := by rw [hk0, hysNil]; rfl
    let out := dequeTailStore (ws.take k) tail
    have hcont : out.contents 0 = (encodeBits ys).map some := by
      rw [tailStore_contents _ tail (by rw [htakeLen]; exact hkMax), htakeNil]
    refine ⟨out, ?_, hcont, scalar_bitValues_contents out B' ys hysMax rfl hcont,
      scalar_invariant_of_contents out B' ys hysMax rfl hcont⟩
    exact rangeSingleFinish_zero_eq (vec1 xs) (int ys.length) (int ws.length) _ _ htrimRun hnotpos
  · have hysPos : 0 < ys.length := Nat.pos_of_ne_zero hys0
    have hkPos : 0 < k := by dsimp only [k]; unfold wordCount; omega
    have hposI : int ys.length > int 0 := by
      change 0 < (int ys.length).val; rw [packedInt_val ys.length hysMax]; omega
    let trimmed := ws.take k
    have htrLen : trimmed.length = k := htakeLen
    have hlastIdx : k - 1 + 1 = k := by omega
    have hlenRun := tailStore_length trimmed tail
    rw [htrLen] at hlenRun
    have hgetRun := tailStore_read trimmed tail (k - 1) (by rw [htrLen]; exact hkMax) (by rw [htrLen]; omega)
    rw [hlastIdx] at hgetRun
    let lastWord := trimmed.getD (k - 1) (u64 0)
    let masked := and_int lastWord (maskEnd (int ys.length))
    have hsetRun := tailStore_set trimmed tail (k - 1) masked (by rw [htrLen]; exact hkMax) (by rw [htrLen]; omega)
    rw [hlastIdx] at hsetRun
    let finalWords := trimmed.set (k - 1) masked
    have hfinalEq : finalWords = encodeBits ys := by
      apply List.ext_getElem
      · rw [List.length_set, htrLen, packedEncoded_length ys]
      · intro c hc hc'
        have hcb : c < k := by simpa only [finalWords, List.length_set, htrLen] using hc
        rw [List.getElem_eq_getD (fallback := u64 0),
          dequeWordGetSet trimmed (k - 1) c masked (by rw [htrLen]; omega)]
        have henc : (encodeBits ys)[c] = packedPrefix ys c 64 := by
          simp only [packedPrefix_eq_encode, List.getElem_map, List.getElem_range]
        rw [henc]
        apply packedBit_ext
        intro bit hb
        rw [packedWord_bit ys c bit hb]
        by_cases hlastC : k - 1 = c
        · rw [if_pos hlastC]
          dsimp only [masked]
          rw [dequePackedAnd, packedMask_last_bit ys.length bit hysPos hysMax]
          by_cases hbitIn : (k - 1) * 64 + bit < ys.length
          · rw [decide_eq_true hbitIn, Bool.and_true]
            have hgetTrim : lastWord = ws.getD (k - 1) (u64 0) := by
              dsimp only [lastWord, trimmed]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : k - 1 < k)]
            rw [hgetTrim]
            have hb' := hbits ((k - 1) * 64 + bit) hbitIn
            have hdiv : ((k - 1) * 64 + bit) / 64 = k - 1 := by omega
            have hmod : ((k - 1) * 64 + bit) % 64 = bit := by omega
            rw [hdiv, hmod] at hb'
            rw [hb', ← hlastC]
          · rw [decide_eq_false hbitIn, Bool.and_false]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        · rw [if_neg hlastC]
          have hbitIn : c * 64 + bit < ys.length := by dsimp only [k] at *; unfold wordCount at *; omega
          have hgetTrim : trimmed.getD c (u64 0) = ws.getD c (u64 0) := by
            dsimp only [trimmed]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hcb]
          rw [hgetTrim]
          have hb' := hbits (c * 64 + bit) hbitIn
          have hdiv : (c * 64 + bit) / 64 = c := by omega
          have hmod : (c * 64 + bit) % 64 = bit := by omega
          rw [hdiv, hmod] at hb'
          exact hb'
    let out := dequeTailStore finalWords tail
    have hcont : out.contents 0 = (encodeBits ys).map some := by
      rw [tailStore_contents finalWords tail (by rw [List.length_set, htrLen]; exact hkMax), hfinalEq]
    refine ⟨out, ?_, hcont, scalar_bitValues_contents out B' ys hysMax rfl hcont,
      scalar_invariant_of_contents out B' ys hysMax rfl hcont⟩
    exact rangeSingleFinish_pos_eq (vec1 xs) (int ys.length) (int ws.length) (int k) lastWord _ _ _
      htrimRun hposI hlenRun hgetRun hsetRun

private theorem deleteRange_run_eq (rangeLength : BitRange → I64) (B : BitVector) (r : BitRange)
    (oldC : I64) (s0 s1 s2 : State)
    (hnotF : ¬ (r.first < int 1)) (hnotL : ¬ (r.last > B.len))
    (hlen : (mutableLength B.chunks).run s0 = (.ok oldC, s0))
    (hcopy : (copyChunks B.chunks r.first B.chunks (r.last + int 1) (B.len - r.last)).run s0 = (.ok (), s1))
    (hfin : (rangeSingleFinish B (B.len - rangeLength r) oldC).run s1 =
      (.ok { B with len := B.len - rangeLength r }, s2)) :
    (bitVectorDeleteRange rangeLength B r).run s0 = (.ok { B with len := B.len - rangeLength r }, s2) := by
  unfold bitVectorDeleteRange
  unfold rangeSingleFinish at hfin
  simp only [if_neg hnotF, if_neg hnotL, shape_run_bind, hlen, hcopy]
  exact hfin

/-- Full-tier proof of `bitarrays-deleteat-range-inside` (`Layer5.DeleteatRangeInsideAgrees`). -/
theorem deleteatRangeInside_proven : Layer5.DeleteatRangeInsideAgrees := by
  intro xs first last hn hle hlo hhi
  have hnMax : xs.length ≤ 9223372036854775807 := by
    change xs.length < 4611686018427387903 at hn; omega
  have hfv : 1 ≤ first.val := hlo
  have hlv : first.val ≤ last.val := hle
  have hlastHi : last.val ≤ (xs.length : Int) := by
    have h : last.val ≤ (int (xs.length : Int)).val := hhi
    rwa [packedInt_val xs.length hnMax] at h
  let f := first.val.toNat - 1
  let l := last.val.toNat
  have hfLtL : f < l := by dsimp only [f, l]; omega
  have hlLeN : l ≤ xs.length := by dsimp only [l]; omega
  have hfirstEq : first = int ((f + 1 : Nat) : Int) := by
    apply Subtype.ext; rw [packedInt_val (f + 1) (by omega)]; dsimp only [f]; omega
  have hlastEq : last = int (l : Int) := by
    apply Subtype.ext; rw [packedInt_val l (by omega)]; dsimp only [l]; omega
  let ys := xs.take f ++ xs.drop l
  have hysLen : ys.length = f + (xs.length - l) := by
    simp only [ys, List.length_append, List.length_take, List.length_drop,
      Nat.min_eq_left (show f ≤ xs.length by omega)]
  have hdelList : deleteRangeList xs ⟨first, last⟩ = ys := by
    unfold deleteRangeList
    have hnot : ¬ (first > last) := Int.not_lt.mpr hle
    simp only [hnot, decide_false, Bool.false_eq_true, ite_false]
    have hfEq : (first.val - 1).toNat = f := by dsimp only [f]; omega
    rw [hfEq]
  have hnewL : int xs.length - (int 1 + (last - first)) = int ys.length := by
    rw [hfirstEq, hlastEq, dequeIntSub, packedInt_add, dequeIntSub]
    apply congrArg int
    rw [hysLen]; omega
  have hposS : last + int 1 = int ((l + 1 : Nat) : Int) := by
    rw [hlastEq, packedInt_add]; rfl
  have hcnt : int xs.length - last = int ((xs.length - l : Nat) : Int) := by
    rw [hlastEq, dequeIntSub]; apply congrArg int; omega
  have hnotF : ¬ (first < int 1) := Int.not_lt.mpr hlo
  have hnotL : ¬ (last > int xs.length) := Int.not_lt.mpr hhi
  let ws0 := encodeBits xs
  have hws0Len : ws0.length = wordCount xs.length := packedEncoded_length xs
  have hws0Bound : ws0.length ≤ 9223372036854775807 := packedEncoded_lengthBound xs hnMax
  have hcap : xs.length ≤ 64 * ws0.length := by rw [hws0Len]; unfold wordCount; omega
  obtain ⟨ws1, hws1Len, hcopyRun, hcopyBits⟩ := copyChunks_inplace_words ws0 32 f l (xs.length - l)
    hws0Bound (by omega) (by omega) (by omega)
  have hws1Bits : ∀ i < ys.length, packedBit (ws1.getD (i / 64) (u64 0)) (i % 64) = ys.getD i false := by
    intro i hi
    have hws0Bit (j : Nat) (hj : j < xs.length) :
        packedBit (ws0.getD (j / 64) (u64 0)) (j % 64) = xs.getD j false := by
      have hc : j / 64 < wordCount xs.length := by unfold wordCount; omega
      rw [shiftNearLeftEncodedGet xs _ hc, packedWord_bit xs _ _ (Nat.mod_lt _ (by decide)),
        show j / 64 * 64 + j % 64 = j by omega]
    rw [hcopyBits i (by rw [hws0Len]; unfold wordCount; omega)]
    have htakeLen : (xs.take f).length = f := by rw [List.length_take]; omega
    by_cases hltF : i < f
    · rw [if_neg (by omega), hws0Bit i (by omega)]
      simp only [ys, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [htakeLen]; exact hltF), List.getElem?_take_of_lt hltF]
    · rw [if_pos (by omega), hws0Bit (l + (i - f)) (by omega)]
      simp only [ys, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [htakeLen]; omega), htakeLen, List.getElem?_drop]
  obtain ⟨out, hfinRun, _, hbv, hinv⟩ := multiword_rangeSingleFinish xs ys ws1 32 hnMax
    (hws1Len.trans hws0Len) (by rw [hysLen]; omega) hws1Bits
  have hlenRun : (mutableLength 0).run (dequeWordStore ws0 32) = (.ok (int ws0.length), dequeWordStore ws0 32) :=
    dequeWordLength ws0 32
  have hfullRun : (Layer5.Layer2.deleteBitRangePublic (vectorBits xs) ⟨first, last⟩).run
      (initWords (encodeBits xs)) = (.ok (bvLen xs ys.length), out) := by
    rw [rangeDelete_public_eq, ← dequeWordStoreInitial]
    have hcopy' : (copyChunks (vectorBits xs).chunks first (vectorBits xs).chunks (last + int 1)
        ((vectorBits xs).len - last)).run (dequeWordStore ws0 32) = (.ok (), dequeWordStore ws1 32) := by
      dsimp only [vectorBits]
      rw [hfirstEq, hposS, hcnt]
      exact hcopyRun
    have hfin' : (rangeSingleFinish (vectorBits xs) ((vectorBits xs).len - (int 1 + (last - first)))
        (int ws0.length)).run (dequeWordStore ws1 32) =
        (.ok { vectorBits xs with len := (vectorBits xs).len - (int 1 + (last - first)) }, out) := by
      dsimp only [vectorBits]
      rw [hnewL, ← hws1Len]
      exact hfinRun
    have h := deleteRange_run_eq (fun r => int 1 + (r.last - r.first)) (vectorBits xs) ⟨first, last⟩
      (int ws0.length) (dequeWordStore ws0 32) (dequeWordStore ws1 32) out
      hnotF hnotL hlenRun hcopy' hfin'
    have hB : ({ vectorBits xs with len := (vectorBits xs).len - (int 1 + (last - first)) } : BitVector) =
        bvLen xs ys.length := by
      dsimp only [vectorBits, bvLen]; rw [hnewL]
    rw [hB] at h
    exact h
  dsimp only
  rw [hfullRun, hdelList]
  exact ⟨hbv, hinv⟩

/-- Multiword prefix/suffix invariants for in-place compaction loops (`deleteat!` indices & mask). -/
private def mwPrefix (ws : List U64) (kept : List Bool) : Prop :=
  ∀ i < kept.length, packedBit (ws.getD (i / 64) (u64 0)) (i % 64) = kept.getD i false

private def mwSuffix (ws : List U64) (xs : List Bool) (start : Nat) : Prop :=
  ∀ i, start ≤ i → i < xs.length → packedBit (ws.getD (i / 64) (u64 0)) (i % 64) = xs.getD i false

private theorem mwInitial (xs : List Bool) (i : Nat) (hi : i ≤ xs.length) :
    mwPrefix (encodeBits xs) (xs.take i) ∧ mwSuffix (encodeBits xs) xs (i + 1) := by
  have hbit (j : Nat) (hj : j < xs.length) :
      packedBit ((encodeBits xs).getD (j / 64) (u64 0)) (j % 64) = xs.getD j false := by
    have hc : j / 64 < wordCount xs.length := by unfold wordCount; omega
    rw [shiftNearLeftEncodedGet xs _ hc, packedWord_bit xs _ _ (Nat.mod_lt _ (by decide)),
      show j / 64 * 64 + j % 64 = j by omega]
  constructor
  · intro j hj
    have hji : j < i := by rw [List.length_take, Nat.min_eq_left hi] at hj; exact hj
    rw [hbit j (by omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hji]
  · intro j hlo hhi
    exact hbit j hhi

private theorem mwIntervalCopy (xs kept : List Bool) (ws : List U64) (start finish spare : Nat)
    (hn : xs.length ≤ 2 ^ 31) (hwl : ws.length = wordCount xs.length)
    (hk : kept.length ≤ start) (hs : start ≤ finish) (hf : finish ≤ xs.length)
    (hpref : mwPrefix ws kept) (hsuf : mwSuffix ws xs start) :
    ∃ ws' : List U64, ws'.length = ws.length ∧
      ((if int ((finish + 1 : Nat) : Int) > int ((start + 1 : Nat) : Int) then
          copyChunks 0 (int ((kept.length + 1 : Nat) : Int)) 0 (int ((start + 1 : Nat) : Int))
            (int ((finish + 1 : Nat) : Int) - int ((start + 1 : Nat) : Int))
        else pure ()) : BitMutationM Unit).run (dequeWordStore ws spare) =
        (.ok (), dequeWordStore ws' spare) ∧
      mwPrefix ws' (kept ++ (xs.drop start).take (finish - start)) ∧
      mwSuffix ws' xs finish := by
  have hwsMax : ws.length ≤ 9223372036854775807 := by rw [hwl]; unfold wordCount; omega
  have hcap : xs.length ≤ 64 * ws.length := by rw [hwl]; unfold wordCount; omega
  have hcond : (int ((finish + 1 : Nat) : Int) > int ((start + 1 : Nat) : Int)) ↔ start < finish := by
    change (int ((start + 1 : Nat) : Int)).val < (int ((finish + 1 : Nat) : Int)).val ↔ _
    rw [packedInt_val (start + 1) (by omega), packedInt_val (finish + 1) (by omega)]
    omega
  by_cases hlt : start < finish
  · have hcnt : int ((finish + 1 : Nat) : Int) - int ((start + 1 : Nat) : Int) =
        int ((finish - start : Nat) : Int) := by
      rw [dequeIntSub]; apply congrArg int; omega
    obtain ⟨ws', hwl', hrun, hbits⟩ := copyChunks_inplace_words ws spare kept.length start (finish - start)
      hwsMax hk (by omega) (by omega)
    refine ⟨ws', hwl', by rw [if_pos (hcond.mpr hlt), hcnt]; exact hrun, ?_, ?_⟩
    · intro j hj
      have hlenApp : (kept ++ (xs.drop start).take (finish - start)).length = kept.length + (finish - start) := by
        simp only [List.length_append, List.length_take, List.length_drop]; omega
      rw [hlenApp] at hj
      rw [hbits j (by rw [hwl]; unfold wordCount; omega)]
      by_cases hjK : j < kept.length
      · rw [if_neg (by omega), hpref j hjK]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hjK]
      · rw [if_pos (by omega), hsuf (start + (j - kept.length)) (by omega) (by omega)]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : kept.length ≤ j),
          List.getElem?_take_of_lt (by omega : j - kept.length < finish - start), List.getElem?_drop]
    · intro j hlo hhi
      rw [hbits j (by rw [hwl]; unfold wordCount; omega), if_neg (by omega)]
      exact hsuf j (by omega) hhi
  · have heq : finish = start := by omega
    subst heq
    refine ⟨ws, rfl, by rw [if_neg (fun h => hlt (hcond.mp h))]; rfl, ?_, hsuf⟩
    simpa only [Nat.sub_self, List.take_zero, List.append_nil] using hpref

private theorem mwTailFinish_run_eq (B : BitVector) (p q newL oldC : I64) (s0 s1 s2 : State)
    (hcopy : ((if q ≤ B.len then copyChunks B.chunks p B.chunks q (B.len - q + int 1)
      else pure ()) : BitMutationM Unit).run s0 = (.ok (), s1))
    (hlen : (mutableLength B.chunks).run s1 = (.ok oldC, s1))
    (hfin : (rangeSingleFinish B newL oldC).run s1 = (.ok { B with len := newL }, s2)) :
    ((do
      if q ≤ B.len then copyChunks B.chunks p B.chunks q (B.len - q + int 1)
      let deltaK := numBitChunks newL - (← mutableLength B.chunks)
      if deltaK < int 0 then deleteChunkEnd B.chunks (-deltaK)
      let B := { B with len := newL }
      if newL > int 0 then
        let last ← mutableGet B.chunks (← mutableLength B.chunks)
        mutableSet B.chunks (and_int last (maskEnd newL)) (← mutableLength B.chunks)
      return B) : BitMutationM BitVector).run s0 = (.ok { B with len := newL }, s2) := by
  unfold rangeSingleFinish at hfin
  by_cases hq : q ≤ B.len
  · rw [if_pos hq] at hcopy ⊢
    simp only [shape_run_bind, hcopy, hlen]
    exact hfin
  · rw [if_neg hq] at hcopy ⊢
    have hsEq : s0 = s1 := congrArg Prod.snd hcopy
    rw [hsEq]
    simp only [shape_run_bind, hlen]
    exact hfin

private theorem mwTailFinish (xs kept : List Bool) (ws : List U64) (start deleted spare : Nat)
    (hn : xs.length ≤ 2 ^ 31) (hwl : ws.length = wordCount xs.length)
    (hs : start ≤ xs.length) (hbal : kept.length + deleted = start)
    (hpref : mwPrefix ws kept) (hsuf : mwSuffix ws xs start) :
    ∃ out : State,
      ((do
        if int ((start + 1 : Nat) : Int) ≤ (vectorBits xs).len then
          copyChunks (vectorBits xs).chunks (int ((kept.length + 1 : Nat) : Int))
            (vectorBits xs).chunks (int ((start + 1 : Nat) : Int))
            ((vectorBits xs).len - int ((start + 1 : Nat) : Int) + int 1)
        let deltaK := numBitChunks (int ((xs.length - deleted : Nat) : Int)) - (← mutableLength (vectorBits xs).chunks)
        if deltaK < int 0 then deleteChunkEnd (vectorBits xs).chunks (-deltaK)
        let B := { vectorBits xs with len := int ((xs.length - deleted : Nat) : Int) }
        if int ((xs.length - deleted : Nat) : Int) > int 0 then
          let last ← mutableGet (vectorBits xs).chunks (← mutableLength (vectorBits xs).chunks)
          mutableSet (vectorBits xs).chunks (and_int last (maskEnd (int ((xs.length - deleted : Nat) : Int))))
            (← mutableLength (vectorBits xs).chunks)
        return B) : BitMutationM BitVector).run
        (dequeWordStore ws spare) =
        (.ok (bvLen xs (xs.length - deleted)), out) ∧
      bitValues (N := 1) out (bvLen xs (xs.length - deleted)) =
        kept ++ xs.drop start := by
  have hwsMax : ws.length ≤ 9223372036854775807 := by rw [hwl]; unfold wordCount; omega
  have hcap : xs.length ≤ 64 * ws.length := by rw [hwl]; unfold wordCount; omega
  have hcond : (int ((start + 1 : Nat) : Int) ≤ int xs.length) ↔ start < xs.length := by
    change (int ((start + 1 : Nat) : Int)).val ≤ (int xs.length).val ↔ _
    rw [packedInt_val (start + 1) (by omega), packedInt_val xs.length (by omega)]
    omega
  have hcopy : ∃ ws' : List U64, ws'.length = ws.length ∧
      ((if int ((start + 1 : Nat) : Int) ≤ int xs.length then
          copyChunks 0 (int ((kept.length + 1 : Nat) : Int)) 0 (int ((start + 1 : Nat) : Int))
            (int xs.length - int ((start + 1 : Nat) : Int) + int 1)
        else pure ()) : BitMutationM Unit).run (dequeWordStore ws spare) =
        (.ok (), dequeWordStore ws' spare) ∧
      mwPrefix ws' (kept ++ xs.drop start) := by
    by_cases hlt : start < xs.length
    · have hcnt : int xs.length - int ((start + 1 : Nat) : Int) + int 1 =
          int ((xs.length - start : Nat) : Int) := by
        rw [dequeIntSub, packedInt_add]; apply congrArg int; omega
      obtain ⟨ws', hwl', hrun, hbits⟩ := copyChunks_inplace_words ws spare kept.length start (xs.length - start)
        hwsMax (by omega) (by omega) (by omega)
      refine ⟨ws', hwl', by rw [if_pos (hcond.mpr hlt), hcnt]; exact hrun, ?_⟩
      intro j hj
      have hlenApp : (kept ++ xs.drop start).length = kept.length + (xs.length - start) := by
        simp only [List.length_append, List.length_drop]
      rw [hlenApp] at hj
      rw [hbits j (by rw [hwl]; unfold wordCount; omega)]
      by_cases hjK : j < kept.length
      · rw [if_neg (by omega), hpref j hjK]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hjK]
      · rw [if_pos (by omega), hsuf (start + (j - kept.length)) (by omega) (by omega)]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : kept.length ≤ j),
          List.getElem?_drop]
    · have heq : start = xs.length := by omega
      subst heq
      refine ⟨ws, rfl, by rw [if_neg (fun h => hlt (hcond.mp h))]; rfl, ?_⟩
      simpa only [List.drop_length, List.append_nil] using hpref
  obtain ⟨ws', hwl', hcopyRun, hpref'⟩ := hcopy
  let ys := kept ++ xs.drop start
  have hysLen : ys.length = xs.length - deleted := by
    simp only [ys, List.length_append, List.length_drop]; omega
  obtain ⟨out, hfinRun, _, hbv, _⟩ := multiword_rangeSingleFinish xs ys ws' spare (by omega)
    (hwl'.trans hwl) (by omega) hpref'
  have hlenRun := dequeWordLength ws' spare
  refine ⟨out, ?_, ?_⟩
  · rw [hysLen] at hfinRun
    exact mwTailFinish_run_eq (vectorBits xs) (int ((kept.length + 1 : Nat) : Int))
      (int ((start + 1 : Nat) : Int)) (int ((xs.length - deleted : Nat) : Int)) (int ws'.length)
      (dequeWordStore ws spare) (dequeWordStore ws' spare) out hcopyRun hlenRun hfinRun
  · rw [hysLen] at hbv
    exact hbv

private theorem ordered_after_nat (selected before after : List Nat) (i : Nat)
    (hordered : selected.Pairwise (· < ·)) (hdecomp : selected = before ++ i :: after) :
    selected.filter (fun j => i < j) = after := by
  rw [hdecomp] at hordered ⊢
  have hp := List.pairwise_append.mp hordered
  have hbefore : before.filter (fun j => i < j) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj
    simp only [decide_eq_true_eq]
    have hji := hp.2.2 j hj i List.mem_cons_self
    omega
  have hafter : after.filter (fun j => i < j) = after := by
    apply List.filter_eq_self.mpr
    intro j hj
    exact decide_eq_true ((List.pairwise_cons.mp hp.2.1).1 j hj)
  simp only [List.filter_append, List.filter_cons, Nat.lt_irrefl, decide_false,
    Bool.false_eq_true, ite_false, hbefore, hafter, List.nil_append]

private abbrev MaskRegs := I64 × Option I64 × I64 × I64 × I64

private def mwMaskAfter (B : BitVector) (next : I64 → BitMutationM (Option I64))
    (r : MaskRegs) : BitMutationM BitVector := do
  let n := B.len
  let mut newL := r.1
  let mut y := r.2.1
  let mut p := r.2.2.1
  let mut s := r.2.2.2.1
  let mut q := r.2.2.2.2
  let Bc := B.chunks
  while y.isSome do
    let i := y.get!
    s := i + int 1
    newL := newL - int 1
    if i > q then
      copyChunks Bc p Bc q (i - q)
      p := p + i - q
    q := i + int 1
    y ← next s
  if q ≤ n then copyChunks Bc p Bc q (n - q + int 1)
  let deltaK := numBitChunks newL - (← mutableLength Bc)
  if deltaK < int 0 then deleteChunkEnd Bc (-deltaK)
  let B := { B with len := newL }
  if newL > int 0 then
    let last ← mutableGet Bc (← mutableLength Bc)
    mutableSet Bc (and_int last (maskEnd newL)) (← mutableLength Bc)
  return B

private theorem bitVectorDeleteAtBoolMask_none {I : Type}
    (length : I → I64) (findfirst : I → BitMutationM (Option I64))
    (findnext : I → I64 → BitMutationM (Option I64))
    (checkbounds : BitVector → I64 → BitMutationM Unit)
    (B : BitVector) (inds : I) (s0 s1 : State)
    (hlen : (length inds != B.len) = false)
    (hff : (findfirst inds).run s0 = (.ok none, s1)) :
    (bitVectorDeleteAtBoolMask length findfirst findnext checkbounds B inds).run s0 =
      (.ok B, s1) := by
  unfold bitVectorDeleteAtBoolMask
  simp only [hlen, Bool.false_eq_true, ite_false, shape_run_bind, hff, Option.isNone_none,
    ite_true, shape_run_pure]

private theorem bitVectorDeleteAtBoolMask_step {I : Type}
    (length : I → I64) (findfirst : I → BitMutationM (Option I64))
    (findnext : I → I64 → BitMutationM (Option I64))
    (checkbounds : BitVector → I64 → BitMutationM Unit)
    (B : BitVector) (inds : I) (p : I64) (y1 : Option I64) (s0 s1 s2 s3 : State)
    (hlen : (length inds != B.len) = false)
    (hff : (findfirst inds).run s0 = (.ok (some p), s1))
    (hcb : (checkbounds B p).run s1 = (.ok (), s2))
    (hfn : (findnext inds (p + int 1)).run s2 = (.ok y1, s3)) :
    (bitVectorDeleteAtBoolMask length findfirst findnext checkbounds B inds).run s0 =
      (mwMaskAfter B (findnext inds) (B.len - int 1, y1, p, p + int 1, p + int 1)).run s3 := by
  unfold bitVectorDeleteAtBoolMask mwMaskAfter
  simp only [hlen, Bool.false_eq_true, ite_false, shape_run_bind, hff, Option.isNone_some,
    Option.get!_some, hcb, hfn]
  rfl

private theorem mwMaskAfter_done (B : BitVector) (next : I64 → BitMutationM (Option I64))
    (newL p s q : I64) (s0 s1 : State) (out : BitVector)
    (hfin : ((do
      if q ≤ B.len then copyChunks B.chunks p B.chunks q (B.len - q + int 1)
      let deltaK := numBitChunks newL - (← mutableLength B.chunks)
      if deltaK < int 0 then deleteChunkEnd B.chunks (-deltaK)
      let B := { B with len := newL }
      if newL > int 0 then
        let last ← mutableGet B.chunks (← mutableLength B.chunks)
        mutableSet B.chunks (and_int last (maskEnd newL)) (← mutableLength B.chunks)
      return B) : BitMutationM BitVector).run s0 = (.ok out, s1)) :
    (mwMaskAfter B next (newL, none, p, s, q)).run s0 = (.ok out, s1) := by
  unfold mwMaskAfter
  exact loop_bind_done _ _ _ (newL, none, p, s, q) s0 s0 s1 out
    (by simp only [Option.isSome_none, Bool.false_eq_true, ite_false, shape_run_pure])
    hfin

private theorem mwMaskAfter_yield (B : BitVector) (next : I64 → BitMutationM (Option I64))
    (newL i p s q : I64) (y' : Option I64) (s0 s1 s2 s3 : State) (out : BitVector)
    (hcopy : ((if i > q then copyChunks B.chunks p B.chunks q (i - q) else pure ()) : BitMutationM Unit).run s0 = (.ok (), s1))
    (hnext : (next (i + int 1)).run s1 = (.ok y', s2))
    (hrest : (mwMaskAfter B next (newL - int 1, y',
        (if i > q then p + i - q else p), i + int 1, i + int 1)).run s2 = (.ok out, s3)) :
    (mwMaskAfter B next (newL, some i, p, s, q)).run s0 = (.ok out, s3) := by
  unfold mwMaskAfter at hrest ⊢
  apply loop_bind_yield _ _ _
    (newL - int 1, y', (if i > q then p + i - q else p), i + int 1, i + int 1) s0 s2 s3 out _ hrest
  dsimp only [Option.isSome_some, Option.get!_some]
  rw [if_pos rfl]
  by_cases hg : i > q
  · rw [if_pos hg] at hcopy
    simp only [hg, ite_true, shape_run_bind, hcopy, hnext, shape_run_pure]
  · rw [if_neg hg] at hcopy
    have hsEq : s0 = s1 := congrArg Prod.snd hcopy
    rw [hsEq]
    simp only [hg, ite_false, shape_run_bind, hnext, shape_run_pure]

private theorem mwMaskAfter_complete (xs : List Bool) (positions : List Nat) (kept : List Bool)
    (ws : List U64) (start deleted spare : Nat)
    (next : I64 → BitMutationM (Option I64))
    (hn : xs.length ≤ 2 ^ 31) (hwl : ws.length = wordCount xs.length)
    (hs : start ≤ xs.length) (hbal : kept.length + deleted = start)
    (hordered : positions.Pairwise (· < ·))
    (hbound : ∀ i ∈ positions, start ≤ i ∧ i < xs.length)
    (hpref : mwPrefix ws kept) (hsuf : mwSuffix ws xs start)
    (hsearch : ∀ before i after, positions = before ++ i :: after → ∀ state : State,
      (next (int ((i + 2 : Nat) : Int))).run state =
        (.ok (after.head?.map (fun j => int ((j + 1 : Nat) : Int))), state)) :
    ∃ out : State,
      (mwMaskAfter (vectorBits xs) next
        (int ((xs.length - deleted : Nat) : Int),
          positions.head?.map (fun j => int ((j + 1 : Nat) : Int)),
          int ((kept.length + 1 : Nat) : Int), int ((start + 1 : Nat) : Int),
          int ((start + 1 : Nat) : Int))).run (dequeWordStore ws spare) =
        (.ok (bvLen xs (xs.length - deleted - positions.length)), out) ∧
      bitValues (N := 1) out (bvLen xs (xs.length - deleted - positions.length)) =
        kept ++ scan_maskDelete_blocks xs positions start := by
  induction positions generalizing kept ws start deleted with
  | nil =>
      obtain ⟨out, hfin, hbv⟩ := mwTailFinish xs kept ws start deleted spare hn hwl hs hbal hpref hsuf
      refine ⟨out, ?_, hbv⟩
      dsimp only [List.head?_nil, Option.map_none]
      exact mwMaskAfter_done (vectorBits xs) next _ _ _ _ _ _ _
        (by simpa only [List.length_nil, Nat.sub_zero] using hfin)
  | cons i rest ih =>
      have hi := hbound i List.mem_cons_self
      have htail := List.pairwise_cons.mp hordered
      let retained := kept ++ (xs.drop start).take (i - start)
      have hretLen : retained.length = kept.length + (i - start) := by
        simp only [retained, List.length_append, List.length_take, List.length_drop]; omega
      obtain ⟨ws', hwl', hcopyRun, hnewPref, hnewSuf0⟩ :=
        mwIntervalCopy xs kept ws start i spare hn hwl (by omega) hi.1 (by omega) hpref hsuf
      have hnewSuf : mwSuffix ws' xs (i + 1) := fun j hj hjn => hnewSuf0 j (by omega) hjn
      have hinc : int ((i + 1 : Nat) : Int) + int 1 = int ((i + 2 : Nat) : Int) := by
        rw [packedInt_add]; rfl
      have hinc11 : int ((i + 1 : Nat) : Int) + int 1 = int ((i + 1 + 1 : Nat) : Int) := hinc
      have hnewL : int ((xs.length - deleted : Nat) : Int) - int 1 =
          int ((xs.length - (deleted + 1) : Nat) : Int) := by
        rw [dequeIntSub]; apply congrArg int; omega
      have hcond : (int ((i + 1 : Nat) : Int) > int ((start + 1 : Nat) : Int)) ↔ start < i := by
        change (int ((start + 1 : Nat) : Int)).val < (int ((i + 1 : Nat) : Int)).val ↔ _
        rw [packedInt_val (start + 1) (by omega), packedInt_val (i + 1) (by omega)]; omega
      have hpEq : (if int ((i + 1 : Nat) : Int) > int ((start + 1 : Nat) : Int) then
          int ((kept.length + 1 : Nat) : Int) + int ((i + 1 : Nat) : Int) - int ((start + 1 : Nat) : Int)
        else int ((kept.length + 1 : Nat) : Int)) = int ((retained.length + 1 : Nat) : Int) := by
        by_cases hg : start < i
        · rw [if_pos (hcond.mpr hg), packedInt_add, dequeIntSub]; apply congrArg int; rw [hretLen]; omega
        · rw [if_neg (fun h => hg (hcond.mp h)), hretLen, show i - start = 0 by omega, Nat.add_zero]
      have hnextRun : (next (int ((i + 1 : Nat) : Int) + int 1)).run (dequeWordStore ws' spare) =
          (.ok (rest.head?.map (fun j => int ((j + 1 : Nat) : Int))), dequeWordStore ws' spare) := by
        rw [hinc]; exact hsearch [] i rest rfl (dequeWordStore ws' spare)
      obtain ⟨out, hrecRun, hrecBv⟩ := ih retained ws' (i + 1) (deleted + 1)
        (hwl'.trans hwl) (by omega) (by rw [hretLen]; omega) htail.2
        (fun j hj => ⟨by have := htail.1 j hj; omega, (hbound j (List.mem_cons_of_mem i hj)).2⟩)
        hnewPref hnewSuf (fun before j after he st => hsearch (i :: before) j after (by rw [he]; rfl) st)
      have hlenEq : xs.length - (deleted + 1) - rest.length = xs.length - deleted - (i :: rest).length := by
        simp only [List.length_cons]; omega
      refine ⟨out, ?_, ?_⟩
      · dsimp only [List.head?_cons, Option.map_some]
        rw [← hlenEq]
        exact mwMaskAfter_yield (vectorBits xs) next _ _ _ _ _ _ _ _ _ _ _
          hcopyRun hnextRun (by rw [hnewL, hpEq, hinc11]; exact hrecRun)
      · rw [← hlenEq]
        simpa only [retained, scan_maskDelete_blocks, List.append_assoc] using hrecBv

private theorem deleteAtMask_bounded_success (xs mask : List Bool)
    (hn : xs.length ≤ 2 ^ 31) (hl : xs.length = mask.length) :
    ∃ output : BitVector, ∃ outState : State,
      (bitVectorDeleteAtBoolMask (fun _ : List Bool => int mask.length)
        (fun _ => pure (((List.range mask.length).filter fun i => mask.getD i false).head?.map
          fun i => int (Int.ofNat (i + 1))))
        (fun _ start => pure (((((List.range mask.length).filter fun i => mask.getD i false).filter
          fun i => int (Int.ofNat (i + 1)) ≥ start).head?).map fun i => int (Int.ofNat (i + 1))))
        (fun _ i => if int 1 ≤ i ∧ i ≤ int (Int.ofNat xs.length) then pure () else throw .bounds)
        (vectorBits xs) mask).run (initWords (encodeBits xs)) = (.ok output, outState) ∧
      bitValues outState output =
        (List.range xs.length).filterMap (fun i => if mask.getD i false then none else some (xs.getD i false)) := by
  have hselPair : ((List.range mask.length).filter (fun i => mask.getD i false)).Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  have hselMem (j : Nat) :
      j ∈ (List.range mask.length).filter (fun i => mask.getD i false) ↔ j < mask.length ∧ mask.getD j false = true := by
    simp only [List.mem_filter, List.mem_range]
  have hselValid : ∀ j ∈ (List.range mask.length).filter (fun i => mask.getD i false), j < xs.length := fun j hj => by
    have := (hselMem j).mp hj; omega
  have hexp : scan_maskDelete_blocks xs ((List.range mask.length).filter (fun i => mask.getD i false)) 0 =
      (List.range xs.length).filterMap (fun i => if mask.getD i false then none else some (xs.getD i false)) := by
    rw [ctor_mask_blocks_filterMap xs _ hselPair hselValid]
    apply ctor_mask_filterMap_congr
    intro j hj
    have hjb : j < mask.length := by have := List.mem_range.mp hj; omega
    have hm : ((List.range mask.length).filter (fun i => mask.getD i false)).contains j = mask.getD j false := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem, hselMem, hjb, true_and]
    rw [hm]
  have hsizeEq : (int mask.length != int xs.length) = false := by
    rw [← hl]; exact bne_self_eq_false _
  generalize (List.range mask.length).filter (fun i => mask.getD i false) = selected at hselPair hselValid hexp ⊢
  cases selected with
  | nil =>
      have hnilRun := bitVectorDeleteAtBoolMask_none
        (fun _ : List Bool => int mask.length)
        (fun _ => pure (([] : List Nat).head?.map fun i => int (Int.ofNat (i + 1))))
        (fun _ start => pure (((([] : List Nat).filter fun i => int (Int.ofNat (i + 1)) ≥ start).head?).map
          fun i => int (Int.ofNat (i + 1))))
        (fun _ i => if int 1 ≤ i ∧ i ≤ int (Int.ofNat xs.length) then pure () else throw .bounds)
        (vectorBits xs) mask (initWords (encodeBits xs)) (initWords (encodeBits xs))
        hsizeEq rfl
      refine ⟨vectorBits xs, initWords (encodeBits xs), hnilRun, ?_⟩
      rw [vectorBits, scalar_bits_initial (N := 1) xs [int xs.length] (by omega), ← hexp,
        scan_maskDelete_blocks, List.drop_zero]
  | cons i rest =>
      have hi : i < xs.length := hselValid i List.mem_cons_self
      have hpair := List.pairwise_cons.mp hselPair
      have hcheck : int 1 ≤ int ((i + 1 : Nat) : Int) ∧ int ((i + 1 : Nat) : Int) ≤ int (Int.ofNat xs.length) := by
        change (int 1).val ≤ (int ((i + 1 : Nat) : Int)).val ∧
          (int ((i + 1 : Nat) : Int)).val ≤ (int xs.length).val
        rw [packedInt_val (i + 1) (by omega), packedInt_val xs.length (by omega)]
        change (1 : Int) ≤ (i + 1 : Nat) ∧ ((i + 1 : Nat) : Int) ≤ (xs.length : Int)
        omega
      have hinc : int ((i + 1 : Nat) : Int) + int 1 = int (Int.ofNat (i + 2)) := by
        rw [packedInt_add]; rfl
      have hnextEq (before after : List Nat) (k : Nat) (hdec : i :: rest = before ++ k :: after) :
          (((i :: rest).filter (fun j => int (Int.ofNat (j + 1)) ≥ int (Int.ofNat (k + 2)))).head?).map
            (fun j => int (Int.ofNat (j + 1))) =
          after.head?.map (fun j => int ((j + 1 : Nat) : Int)) := by
        have hk : k < xs.length := hselValid k (by rw [hdec]; exact List.mem_append_right _ List.mem_cons_self)
        have hf : (i :: rest).filter (fun j => int (Int.ofNat (j + 1)) ≥ int (Int.ofNat (k + 2))) =
            (i :: rest).filter (fun j => k < j) := by
          apply List.filter_congr
          intro j hj
          have hjb : j < xs.length := hselValid j hj
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          change (int ((k + 2 : Nat) : Int)).val ≤ (int ((j + 1 : Nat) : Int)).val ↔ k < j
          rw [packedInt_val (k + 2) (by omega), packedInt_val (j + 1) (by omega)]; omega
        rw [hf, ordered_after_nat (i :: rest) before after k hselPair hdec]; rfl
      have hinit := mwInitial xs i (Nat.le_of_lt hi)
      have hprefLen : (xs.take i).length = i := by rw [List.length_take]; omega
      have hnew1 : int xs.length - int 1 = int ((xs.length - 1 : Nat) : Int) := by
        rw [dequeIntSub]; apply congrArg int; omega
      have hfirstNext := hnextEq [] rest i rfl
      have hstepRun := bitVectorDeleteAtBoolMask_step
        (fun _ : List Bool => int mask.length)
        (fun _ => pure ((i :: rest).head?.map fun j => int (Int.ofNat (j + 1))))
        (fun _ start => pure ((((i :: rest).filter fun j => int (Int.ofNat (j + 1)) ≥ start).head?).map
          fun j => int (Int.ofNat (j + 1))))
        (fun _ j => if int 1 ≤ j ∧ j ≤ int (Int.ofNat xs.length) then pure () else throw .bounds)
        (vectorBits xs) mask (int ((i + 1 : Nat) : Int))
        (rest.head?.map (fun j => int ((j + 1 : Nat) : Int)))
        (initWords (encodeBits xs)) (initWords (encodeBits xs))
        (initWords (encodeBits xs)) (initWords (encodeBits xs))
        hsizeEq
        rfl
        (by simp only [hcheck, and_self, ite_true, shape_run_pure])
        (by
          change (pure ((((i :: rest).filter fun j => int (Int.ofNat (j + 1)) ≥ int ((i + 1 : Nat) : Int) + int 1).head?).map
            fun j => int (Int.ofNat (j + 1))) : BitMutationM (Option I64)).run _ = _
          rw [hinc, hfirstNext]; rfl)
      obtain ⟨out, hloopRun, hbv⟩ := mwMaskAfter_complete xs rest (xs.take i) (encodeBits xs) (i + 1) 1 32
        (fun start => pure ((((i :: rest).filter fun j => int (Int.ofNat (j + 1)) ≥ start).head?).map
          fun j => int (Int.ofNat (j + 1))))
        hn (packedEncoded_length xs) (by omega) (by rw [hprefLen]) hpair.2
        (fun j hj => ⟨by have := hpair.1 j hj; omega, hselValid j (List.mem_cons_of_mem i hj)⟩)
        hinit.1 hinit.2 (fun before j after he st => by
          have h := hnextEq (i :: before) after j (by rw [he]; rfl)
          change (pure ((((i :: rest).filter fun k => int (Int.ofNat (k + 1)) ≥ int (Int.ofNat (j + 2))).head?).map
            fun k => int (Int.ofNat (k + 1))) : BitMutationM (Option I64)).run st = _
          rw [h]; rfl)
      refine ⟨bvLen xs (xs.length - 1 - rest.length), out, ?_, ?_⟩
      · rw [hstepRun]
        have hlenB : (vectorBits xs).len = int xs.length := rfl
        have hinc2 : int ((i + 1 : Nat) : Int) + int 1 = int ((i + 1 + 1 : Nat) : Int) := hinc
        have hp : int ((i + 1 : Nat) : Int) = int (((xs.take i).length + 1 : Nat) : Int) := by rw [hprefLen]
        rw [hlenB, hnew1, hinc2, hp, ← dequeWordStoreInitial]
        exact hloopRun
      · rw [hbv, ← hexp, scan_maskDelete_blocks, List.drop_zero, Nat.sub_zero]

private def maskDeleteHighObservation (xs mask : List Bool)
    (result : Id (Except Error BitVector × MutableMemory U64)) : Prop :=
  let _operation :=
    let B := vectorBits xs
    let indices := (List.range mask.length).filter fun i => mask.getD i false
    let first : List Bool → BitMutationM (Option I64) := fun _ => pure (indices.head?.map fun i => int (Int.ofNat (i+1)))
    let next : List Bool → I64 → BitMutationM (Option I64) := fun _ start =>
      pure (((indices.filter fun i => int (Int.ofNat (i+1)) ≥ start).head?).map fun i => int (Int.ofNat (i+1)))
    let check : BitVector → I64 → BitMutationM Unit := fun _ i =>
      if int 1 ≤ i ∧ i ≤ int (Int.ofNat xs.length) then pure () else throw .bounds
    (bitVectorDeleteAtBoolMask (fun _ => int mask.length) first next check B mask).run (initWords (encodeBits xs))
  JuliaLean.Proofs.base.bitarray.InsertDeleteAgrees.match_1 (fun _ => Prop) result.1
    (fun output => bitValues result.2 output = (List.range xs.length).filterMap fun i =>
      if mask.getD i false then none else some (xs.getD i false))
    (fun _ => False)

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 4096 in
private theorem maskDeleteHighBridge (xs mask : List Bool) :
    maskDeleteHighObservation xs mask
      ((bitVectorDeleteAtBoolMask (fun _ : List Bool => int mask.length)
        (fun _ => pure (((List.range mask.length).filter fun i => mask.getD i false).head?.map
          fun i => int (Int.ofNat (i + 1))))
        (fun _ start => pure (((((List.range mask.length).filter fun i => mask.getD i false).filter
          fun i => int (Int.ofNat (i + 1)) ≥ start).head?).map fun i => int (Int.ofNat (i + 1))))
        (fun _ i => if int 1 ≤ i ∧ i ≤ int (Int.ofNat xs.length) then pure () else throw .bounds)
        (vectorBits xs) mask).run (initWords (encodeBits xs))) →
      DeleteAtMaskAgreesAt xs mask := by
  intro h
  assumption

private theorem maskDeleteHighObservationOk (xs mask : List Bool)
    (result : Id (Except Error BitVector × MutableMemory U64)) (output : BitVector) (outState : State)
    (hrun : result = (.ok output, outState))
    (hbits : bitValues outState output = (List.range xs.length).filterMap fun i =>
      if mask.getD i false then none else some (xs.getD i false)) :
    maskDeleteHighObservation xs mask result := by
  rw [hrun]
  exact hbits

set_option linter.constructorNameAsVariable false in
/-- Multiword proof of `DeleteAtMaskAgreesAt` for all lists up to `2^31` bits. -/
theorem deleteAtMask_bounded (xs mask : List Bool)
    (hn : xs.length ≤ 2 ^ 31) (hl : xs.length = mask.length) :
    DeleteAtMaskAgreesAt xs mask := by
  with_reducible exact (@maskDeleteHighBridge xs mask
    (Exists.elim (deleteAtMask_bounded_success xs mask hn hl) fun output h1 =>
      Exists.elim h1 fun out h2 =>
        @maskDeleteHighObservationOk xs mask _ output out h2.1 h2.2))

private def mwIdxAfter {S : Type} (B : BitVector) (next : S → Option (I64 × S))
    (isBool : I64 → Bool) (toInt : I64 → I64)
    (r : I64 × Option (I64 × S) × I64 × I64) : BitMutationM BitVector := do
  let n := B.len
  let mut newL := r.1
  let mut y := r.2.1
  let mut p := r.2.2.1
  let mut q := r.2.2.2
  let Bc := B.chunks
  while y.isSome do
    match y with
    | none => pure ()
    | some (i0, s) => do
      let i := toInt i0
      if !(q ≤ i ∧ i ≤ n) then
        if isBool i then throw (Error.argument "invalid Bool index")
        if i < q then throw (Error.argument "indices must be unique and sorted")
        throw Error.bounds
      newL := newL - int 1
      if i > q then
        copyChunks Bc p Bc q (i - q)
        p := p + i - q
      q := i + int 1
      y := next s
  if q ≤ n then copyChunks Bc p Bc q (n - q + int 1)
  let deltaK := numBitChunks newL - (← mutableLength Bc)
  if deltaK < int 0 then deleteChunkEnd Bc (-deltaK)
  let B := { B with len := newL }
  if newL > int 0 then
    let last ← mutableGet Bc (← mutableLength Bc)
    mutableSet Bc (and_int last (maskEnd newL)) (← mutableLength Bc)
  return B

private theorem bitVectorDeleteAtIndices_step {I S : Type}
    (iterate : I → Option (I64 × S)) (next : I → S → Option (I64 × S))
    (checkbounds : BitVector → I64 → BitMutationM Unit)
    (isBool : I64 → Bool) (toInt : I64 → I64)
    (B : BitVector) (inds : I) (i0 : I64) (st0 : S) (s0 s1 : State)
    (hiter : iterate inds = some (i0, st0))
    (hcb : (checkbounds B (toInt i0)).run s0 = (.ok (), s1))
    (hbool : isBool (toInt i0) = false) :
    (bitVectorDeleteAtIndices iterate next checkbounds isBool toInt B inds).run s0 =
      (mwIdxAfter B (next inds) isBool toInt
        (B.len - int 1, next inds st0, toInt i0, toInt i0 + int 1)).run s1 := by
  unfold bitVectorDeleteAtIndices mwIdxAfter
  rw [hiter]
  simp only [shape_run_bind, shape_run_pure, hcb, hbool, Bool.false_eq_true, ite_false]
  rfl

private theorem mwIdxAfter_done {S : Type} (B : BitVector) (next : S → Option (I64 × S))
    (isBool : I64 → Bool) (toInt : I64 → I64)
    (newL p q : I64) (s0 s1 : State) (out : BitVector)
    (hfin : ((do
      if q ≤ B.len then copyChunks B.chunks p B.chunks q (B.len - q + int 1)
      let deltaK := numBitChunks newL - (← mutableLength B.chunks)
      if deltaK < int 0 then deleteChunkEnd B.chunks (-deltaK)
      let B := { B with len := newL }
      if newL > int 0 then
        let last ← mutableGet B.chunks (← mutableLength B.chunks)
        mutableSet B.chunks (and_int last (maskEnd newL)) (← mutableLength B.chunks)
      return B) : BitMutationM BitVector).run s0 = (.ok out, s1)) :
    (mwIdxAfter B next isBool toInt (newL, none, p, q)).run s0 = (.ok out, s1) := by
  unfold mwIdxAfter
  exact loop_bind_done _ _ _ (newL, none, p, q) s0 s0 s1 out
    (by simp only [Option.isSome_none, Bool.false_eq_true, ite_false, shape_run_pure])
    hfin

private theorem mwIdxAfter_yield {S : Type} (B : BitVector) (next : S → Option (I64 × S))
    (isBool : I64 → Bool) (toInt : I64 → I64)
    (newL i0 p q : I64) (st : S) (s0 s1 s2 : State) (out : BitVector)
    (hin : q ≤ toInt i0 ∧ toInt i0 ≤ B.len)
    (hcopy : ((if toInt i0 > q then copyChunks B.chunks p B.chunks q (toInt i0 - q) else pure ()) : BitMutationM Unit).run s0 = (.ok (), s1))
    (hrest : (mwIdxAfter B next isBool toInt (newL - int 1, next st,
        (if toInt i0 > q then p + toInt i0 - q else p), toInt i0 + int 1)).run s1 = (.ok out, s2)) :
    (mwIdxAfter B next isBool toInt (newL, some (i0, st), p, q)).run s0 = (.ok out, s2) := by
  unfold mwIdxAfter at hrest ⊢
  apply loop_bind_yield _ _ _
    (newL - int 1, next st, (if toInt i0 > q then p + toInt i0 - q else p), toInt i0 + int 1) s0 s1 s2 out _ hrest
  dsimp only [Option.isSome_some]
  rw [if_pos rfl]
  simp only [hin, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
  by_cases hg : toInt i0 > q
  · rw [if_pos hg] at hcopy
    simp only [hg, ite_true, shape_run_bind, hcopy, shape_run_pure]
  · rw [if_neg hg] at hcopy
    have hsEq : s0 = s1 := congrArg Prod.snd hcopy
    rw [hsEq]
    simp only [hg, ite_false, shape_run_pure]

private theorem mwIdxAfter_complete (xs : List Bool) (positions : List Nat) (kept : List Bool)
    (ws : List U64) (start deleted spare : Nat)
    (allIndices : List I64) (curIdx : Nat)
    (hn : xs.length ≤ 2 ^ 31) (hwl : ws.length = wordCount xs.length)
    (hs : start ≤ xs.length) (hbal : kept.length + deleted = start)
    (hordered : positions.Pairwise (· < ·))
    (hbound : ∀ i ∈ positions, start ≤ i ∧ i < xs.length)
    (hpref : mwPrefix ws kept) (hsuf : mwSuffix ws xs start)
    (hdrop : allIndices.drop (curIdx + 1) = positions.map (fun j => int ((j + 1 : Nat) : Int))) :
    let nextFn : Nat → Option (I64 × Nat) := fun idx => allIndices[idx + 1]?.map (fun v => (v, idx + 1))
    ∃ out : State,
      (mwIdxAfter (vectorBits xs) nextFn (fun _ => false) id
        (int ((xs.length - deleted : Nat) : Int),
          nextFn curIdx,
          int ((kept.length + 1 : Nat) : Int),
          int ((start + 1 : Nat) : Int))).run (dequeWordStore ws spare) =
        (.ok (bvLen xs (xs.length - deleted - positions.length)), out) ∧
      bitValues (N := 1) out (bvLen xs (xs.length - deleted - positions.length)) =
        kept ++ scan_maskDelete_blocks xs positions start := by
  induction positions generalizing kept ws start deleted curIdx with
  | nil =>
      have hhead : allIndices[curIdx + 1]? = (allIndices.drop (curIdx + 1)).head? := by
        rw [List.head?_drop]
      have hnone : allIndices[curIdx + 1]?.map (fun v => (v, curIdx + 1)) = none := by
        rw [hhead, hdrop]; rfl
      dsimp only
      rw [hnone]
      obtain ⟨out, hfin, hbv⟩ := mwTailFinish xs kept ws start deleted spare hn hwl hs hbal hpref hsuf
      refine ⟨out, ?_, hbv⟩
      exact mwIdxAfter_done (vectorBits xs) _ (fun _ => false) id _ _ _ _ _ _
        (by simpa only [List.length_nil, Nat.sub_zero] using hfin)
  | cons i rest ih =>
      have hhead : allIndices[curIdx + 1]? = (allIndices.drop (curIdx + 1)).head? := by
        rw [List.head?_drop]
      have hsome : allIndices[curIdx + 1]?.map (fun v => (v, curIdx + 1)) = some (int ((i + 1 : Nat) : Int), curIdx + 1) := by
        rw [hhead, hdrop]; rfl
      have hdropNext : allIndices.drop (curIdx + 1 + 1) = rest.map (fun j => int ((j + 1 : Nat) : Int)) := by
        have h1 : allIndices.drop (curIdx + 1 + 1) = (allIndices.drop (curIdx + 1)).drop 1 := by
          rw [List.drop_drop]
        rw [h1, hdrop]; rfl
      have hi := hbound i List.mem_cons_self
      have htail := List.pairwise_cons.mp hordered
      let retained := kept ++ (xs.drop start).take (i - start)
      have hretLen : retained.length = kept.length + (i - start) := by
        simp only [retained, List.length_append, List.length_take, List.length_drop]; omega
      obtain ⟨ws', hwl', hcopyRun, hnewPref, hnewSuf0⟩ :=
        mwIntervalCopy xs kept ws start i spare hn hwl (by omega) hi.1 (by omega) hpref hsuf
      have hnewSuf : mwSuffix ws' xs (i + 1) := fun j hj hjn => hnewSuf0 j (by omega) hjn
      have hinBounds : int ((start + 1 : Nat) : Int) ≤ int ((i + 1 : Nat) : Int) ∧
          int ((i + 1 : Nat) : Int) ≤ int xs.length := by
        change (int ((start + 1 : Nat) : Int)).val ≤ (int ((i + 1 : Nat) : Int)).val ∧
          (int ((i + 1 : Nat) : Int)).val ≤ (int xs.length).val
        rw [packedInt_val (start + 1) (by omega), packedInt_val (i + 1) (by omega),
          packedInt_val xs.length (by omega)]
        omega
      have hinc : int ((i + 1 : Nat) : Int) + int 1 = int ((i + 1 + 1 : Nat) : Int) := by
        rw [packedInt_add]; rfl
      have hnewL : int ((xs.length - deleted : Nat) : Int) - int 1 =
          int ((xs.length - (deleted + 1) : Nat) : Int) := by
        rw [dequeIntSub]; apply congrArg int; omega
      have hcond : (int ((i + 1 : Nat) : Int) > int ((start + 1 : Nat) : Int)) ↔ start < i := by
        change (int ((start + 1 : Nat) : Int)).val < (int ((i + 1 : Nat) : Int)).val ↔ _
        rw [packedInt_val (start + 1) (by omega), packedInt_val (i + 1) (by omega)]; omega
      have hpEq : (if int ((i + 1 : Nat) : Int) > int ((start + 1 : Nat) : Int) then
          int ((kept.length + 1 : Nat) : Int) + int ((i + 1 : Nat) : Int) - int ((start + 1 : Nat) : Int)
        else int ((kept.length + 1 : Nat) : Int)) = int ((retained.length + 1 : Nat) : Int) := by
        by_cases hg : start < i
        · rw [if_pos (hcond.mpr hg), packedInt_add, dequeIntSub]; apply congrArg int; rw [hretLen]; omega
        · rw [if_neg (fun h => hg (hcond.mp h)), hretLen, show i - start = 0 by omega, Nat.add_zero]
      obtain ⟨out, hrecRun, hrecBv⟩ := ih retained ws' (i + 1) (deleted + 1) (curIdx + 1)
        (hwl'.trans hwl) (by omega) (by rw [hretLen]; omega) htail.2
        (fun j hj => ⟨by have := htail.1 j hj; omega, (hbound j (List.mem_cons_of_mem i hj)).2⟩)
        hnewPref hnewSuf hdropNext
      have hlenEq : xs.length - (deleted + 1) - rest.length = xs.length - deleted - (i :: rest).length := by
        simp only [List.length_cons]; omega
      dsimp only at hrecRun ⊢
      refine ⟨out, ?_, ?_⟩
      · rw [hsome, ← hlenEq]
        exact mwIdxAfter_yield (vectorBits xs) _ (fun _ => false) id _ _ _ _ _ _ _ _ _
          hinBounds hcopyRun (by dsimp only [id_eq]; rw [hnewL, hpEq, hinc]; exact hrecRun)
      · rw [← hlenEq]
        simpa only [retained, scan_maskDelete_blocks, List.append_assoc] using hrecBv

/-- Multiword proof for `DeleteAtIndicesAgreesReasonable` when `xs.length ≤ 2^31`. -/
theorem deleteAtIndices_bounded (xs : List Bool) (indices : List I64)
    (hn : xs.length ≤ 2 ^ 31)
    (hvalid : ∀ i ∈ indices, int 1 ≤ i ∧ i ≤ int (Int.ofNat xs.length))
    (hpair : indices.Pairwise (· < ·)) :
    let B := vectorBits xs
    let iterate : List I64 → Option (I64 × Nat) := fun values => values.head?.map fun value => (value, 0)
    let next : List I64 → Nat → Option (I64 × Nat) := fun values index => values[index + 1]?.map fun value => (value, index + 1)
    let check : BitVector → I64 → BitMutationM Unit := fun _ i =>
      if int 1 ≤ i ∧ i ≤ int (Int.ofNat xs.length) then pure () else throw .bounds
    let result := (bitVectorDeleteAtIndices iterate next check (fun _ => false) id B indices).run (initWords (encodeBits xs))
    let expected := (List.range xs.length).filterMap fun i =>
      if indices.contains (int (Int.ofNat (i + 1))) then none else some (xs.getD i false)
    match result.1 with | .ok output => bitValues result.2 output = expected | .error _ => False := by
  dsimp only
  let positions := indices.map (fun v => v.val.toNat - 1)
  have hposValid : ∀ p ∈ positions, p < xs.length := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    obtain ⟨h1, h2⟩ := hvalid v hv
    have h1' : 1 ≤ v.val := h1
    have h2' : v.val ≤ (xs.length : Int) := by
      have hh : v.val ≤ (int xs.length).val := h2
      rwa [packedInt_val xs.length (by omega)] at hh
    omega
  have hindMap : indices = positions.map (fun j => int ((j + 1 : Nat) : Int)) := by
    dsimp only [positions]
    rw [List.map_map]
    conv => lhs; rw [← List.map_id indices]
    apply List.map_congr_left
    intro v hv
    obtain ⟨h1, h2⟩ := hvalid v hv
    have h1' : 1 ≤ v.val := h1
    have h2' : v.val ≤ (xs.length : Int) := by
      have hh : v.val ≤ (int xs.length).val := h2
      rwa [packedInt_val xs.length (by omega)] at hh
    apply Subtype.ext
    change v.val = (int (((v.val.toNat - 1) + 1 : Nat) : Int)).val
    rw [packedInt_val _ (by omega)]
    omega
  have hposPair : positions.Pairwise (· < ·) := by
    have aux : ∀ (l : List I64), (∀ v ∈ l, int 1 ≤ v ∧ v ≤ int xs.length) →
        l.Pairwise (· < ·) → (l.map (fun v => v.val.toNat - 1)).Pairwise (· < ·) := by
      intro l
      induction l with
      | nil => intro _ _; exact List.Pairwise.nil
      | cons a as ih =>
          intro hv hp
          obtain ⟨ha1, ha2⟩ := hv a List.mem_cons_self
          have ha1' : 1 ≤ a.val := ha1
          have hpc := List.pairwise_cons.mp hp
          refine List.Pairwise.cons ?_ (ih (fun b hb => hv b (List.mem_cons_of_mem a hb)) hpc.2)
          intro q hq
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
          have hab : a.val < b.val := hpc.1 b hb
          dsimp only; omega
    exact aux indices hvalid hpair
  have hexp : scan_maskDelete_blocks xs positions 0 =
      (List.range xs.length).filterMap (fun i =>
        if indices.contains (int (Int.ofNat (i + 1))) then none else some (xs.getD i false)) := by
    rw [ctor_mask_blocks_filterMap xs positions hposPair hposValid]
    apply ctor_mask_filterMap_congr
    intro j hj
    have hjb : j < xs.length := List.mem_range.mp hj
    have hmem : positions.contains j = indices.contains (int (Int.ofNat (j + 1))) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem, hindMap, List.mem_map]
      constructor
      · intro h; exact ⟨j, h, rfl⟩
      · rintro ⟨k, hk, heq⟩
        have hkb : k < xs.length := hposValid k hk
        have hv : (int ((k + 1 : Nat) : Int)).val = (int ((j + 1 : Nat) : Int)).val :=
          congrArg Subtype.val heq
        rw [packedInt_val (k + 1) (by omega), packedInt_val (j + 1) (by omega)] at hv
        have : k = j := by omega
        rwa [← this]
    rw [hmem]
  cases hpos : positions with
  | nil =>
      have hindNil : indices = [] := by rw [hindMap, hpos]; rfl
      rw [hindNil] at hexp ⊢
      unfold bitVectorDeleteAtIndices
      simp only [List.head?_nil, Option.map_none, shape_run_pure]
      rw [vectorBits, scalar_bits_initial (N := 1) xs [int xs.length] (by omega), ← hexp, hpos,
        scan_maskDelete_blocks, List.drop_zero]
  | cons i rest =>
      have hindCons : indices = int ((i + 1 : Nat) : Int) :: rest.map (fun j => int ((j + 1 : Nat) : Int)) := by
        rw [hindMap, hpos]; rfl
      have hi : i < xs.length := hposValid i (by rw [hpos]; exact List.mem_cons_self)
      have hpairPos := List.pairwise_cons.mp (hpos ▸ hposPair)
      have hcheck : int 1 ≤ int ((i + 1 : Nat) : Int) ∧ int ((i + 1 : Nat) : Int) ≤ int (Int.ofNat xs.length) := by
        change (1 : Int) ≤ (int ((i + 1 : Nat) : Int)).val ∧
          (int ((i + 1 : Nat) : Int)).val ≤ (int (xs.length : Int)).val
        rw [packedInt_val (i + 1) (by omega), packedInt_val xs.length (by omega)]
        omega
      have hinc : int ((i + 1 : Nat) : Int) + int 1 = int ((i + 2 : Nat) : Int) := by
        rw [packedInt_add]; rfl
      have hnew1 : int xs.length - int 1 = int ((xs.length - 1 : Nat) : Int) := by
        rw [dequeIntSub]; apply congrArg int; omega
      have hinit := mwInitial xs i (Nat.le_of_lt hi)
      have hprefLen : (xs.take i).length = i := by rw [List.length_take]; omega
      have hdrop1 : indices.drop 1 = rest.map (fun j => int ((j + 1 : Nat) : Int)) := by
        rw [hindCons]; rfl
      obtain ⟨out, hloopRun, hbv⟩ := mwIdxAfter_complete xs rest (xs.take i) (encodeBits xs) (i + 1) 1 32
        indices 0 hn (packedEncoded_length xs) (by omega) (by rw [hprefLen]) hpairPos.2
        (fun j hj => ⟨by have := hpairPos.1 j hj; omega, hposValid j (by rw [hpos]; exact List.mem_cons_of_mem i hj)⟩)
        hinit.1 hinit.2 hdrop1
      have hstepRun := bitVectorDeleteAtIndices_step
        (fun values : List I64 => values.head?.map fun value => (value, 0))
        (fun values index => values[index + 1]?.map fun value => (value, index + 1))
        (fun _ j => if int 1 ≤ j ∧ j ≤ int (Int.ofNat xs.length) then pure () else throw .bounds)
        (fun _ => false) id (vectorBits xs) indices
        (int ((i + 1 : Nat) : Int)) 0 (initWords (encodeBits xs)) (initWords (encodeBits xs))
        (by rw [hindCons]; rfl)
        (by simp only [id_eq, hcheck, and_self, ite_true, shape_run_pure])
        rfl
      have hfullRun : (bitVectorDeleteAtIndices
          (fun values : List I64 => values.head?.map fun value => (value, 0))
          (fun values index => values[index + 1]?.map fun value => (value, index + 1))
          (fun _ j => if int 1 ≤ j ∧ j ≤ int (Int.ofNat xs.length) then pure () else throw .bounds)
          (fun _ => false) id (vectorBits xs) indices).run (initWords (encodeBits xs)) =
          (.ok (bvLen xs (xs.length - 1 - rest.length)), out) := by
        rw [hstepRun]
        have hlenB : (vectorBits xs).len = int xs.length := rfl
        have hinc2 : int ((i + 1 : Nat) : Int) + int 1 = int ((i + 1 + 1 : Nat) : Int) := hinc
        dsimp only [id_eq]
        dsimp only at hloopRun
        rw [hprefLen] at hloopRun
        rw [hlenB, hnew1, hinc2, ← dequeWordStoreInitial]
        exact hloopRun
      rw [hfullRun]
      dsimp only
      rw [hbv, ← hexp, hpos, scan_maskDelete_blocks, List.drop_zero, Nat.sub_zero]

end JuliaLean.Proofs.base.bitarray.PushProofHelpersDelete
