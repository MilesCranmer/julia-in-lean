import JuliaLean.Proofs.base.bitarray.common.count
import JuliaLean.Proofs.base.bitarray.common.shift

namespace JuliaLean.Proofs.base.bitarray.PushProofHelpersCopy

open JuliaLean JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic2.Group4
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group1
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group2

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

private def wordPrefix (target old : List U64) (start : Nat) : Nat → List U64
  | 0 => old
  | count + 1 =>
      (wordPrefix target old start count).set (start + count)
        (target.getD (start + count) (u64 0))

private theorem wordPrefix_length (target old : List U64) (start count : Nat) :
    (wordPrefix target old start count).length = old.length := by
  induction count with
  | zero => rfl
  | succ count ih => simp only [wordPrefix, List.length_set, ih]

private theorem wordPrefix_get (target old : List U64) (start count j : Nat)
    (hc : start + count ≤ old.length) :
    (wordPrefix target old start count).getD j (u64 0) =
      if start ≤ j ∧ j < start + count then target.getD j (u64 0)
      else old.getD j (u64 0) := by
  revert hc
  induction count with
  | zero =>
      intro hc
      simp only [wordPrefix, Nat.add_zero, if_neg (by omega : ¬ (start ≤ j ∧ j < start))]
  | succ count ih =>
      intro hc
      rw [wordPrefix,
        dequeWordGetSet _ (start + count) j _ (by rw [wordPrefix_length]; omega)]
      by_cases he : start + count = j
      · rw [if_pos he, if_pos (by omega), he]
      · rw [if_neg he, ih (by omega)]
        by_cases hi : start ≤ j ∧ j < start + count
        · rw [if_pos hi, if_pos (by omega)]
        · rw [if_neg hi, if_neg (by omega)]

theorem forIn_append {ι α : Type}
    (action : ι → α → BitMutationM α) (left right : List ι) (initial : α) :
    forIn (left ++ right) initial (fun i previous => do
      let next ← action i previous
      pure (ForInStep.yield next)) = (do
        let middle ← forIn left initial (fun i previous => do
          let next ← action i previous
          pure (ForInStep.yield next))
        forIn right middle (fun i previous => do
          let next ← action i previous
          pure (ForInStep.yield next))) := by
  induction left generalizing initial with
  | nil => simp only [List.nil_append, List.forIn_nil, pure_bind]
  | cons i left ih =>
      simp only [List.cons_append, List.forIn_cons, bind_assoc, pure_bind, ih]

theorem forIn_range {α : Type}
    (action : Nat → α → BitMutationM α) (values : Nat → α) (states : Nat → State)
    (count : Nat) :
    (∀ j, j < count →
      (action (j + 1) (values j)).run (states j) =
        (.ok (values (j + 1)), states (j + 1))) →
    (forIn (List.range count) (values 0) (fun j previous => do
      let next ← action (j + 1) previous
      pure (ForInStep.yield next))).run (states 0) =
        (.ok (values count), states count) := by
  induction count with
  | zero => intro _; rfl
  | succ count ih =>
      intro hstep
      have hprefix := ih (fun j hj => hstep j (by omega))
      rw [List.range_succ, forIn_append]
      simp only [shape_run_bind, hprefix, List.forIn_cons, List.forIn_nil,
        shape_run_bind, hstep count (by omega), shape_run_pure]

private theorem carryBit (low high : U64) (offset bit : Nat)
    (ho : offset ≤ 64) (hb : bit < 64) :
    packedBit (copyPairCarry low high offset) bit =
      if offset ≤ bit then packedBit high (bit - offset)
      else packedBit low (bit + (64 - offset)) := by
  rw [copyPairCarry, packedBit_or,
    copyPairRightBit low (64 - offset) bit (by omega) hb,
    reversePackedLeft high offset bit ho hb]
  by_cases hi : offset ≤ bit
  · simp only [hi, show ¬ bit + (64 - offset) < 64 by omega,
      ite_true, ite_false, Bool.false_or]
  · simp only [hi, show bit + (64 - offset) < 64 by omega,
      ite_true, ite_false, Bool.or_false]

private theorem copyCarryValue (source : Nat → U64) (value : Nat → Bool)
    (offset count j bit : Nat) (hoff : offset < 64) (hj : 0 < j) (hb : bit < 64)
    (hfit : offset ≤ 64 * j + bit ∧ 64 * j + bit < offset + count)
    (hwords : ∀ w b, b < 64 → 64 * w + b < count →
      packedBit (source w) b = value (64 * w + b)) :
    packedBit (copyPairCarry (source (j - 1)) (source j) offset) bit =
      value (64 * j + bit - offset) := by
  rw [carryBit _ _ offset bit (by omega) hb]
  by_cases hp : offset ≤ bit
  · rw [if_pos hp, hwords j (bit - offset) (by omega) (by omega)]
    congr 1; omega
  · rw [if_neg hp, hwords (j - 1) (bit + (64 - offset)) (by omega) (by omega)]
    congr 1; omega

private def spanWord (words : Nat → U64) (old : U64)
    (offset extent delta j : Nat) : U64 :=
  if j = 0 then copyPairPaste old (words 0) offset (64 - offset)
  else
    let carry := copyPairCarry (words (j - 1)) (words j) offset
    if j = delta then copyPairPaste old carry 0 extent else carry

private theorem spanWordBit (words : Nat → U64) (old : U64)
    (value : Nat → Bool) (offset extent delta count j bit : Nat)
    (hoff : offset < 64) (hext : 0 < extent ∧ extent ≤ 64)
    (hd : 0 < delta) (hend : offset + count = 64 * delta + extent)
    (hj : j ≤ delta) (hb : bit < 64)
    (hwords : ∀ w b, b < 64 → 64 * w + b < count →
      packedBit (words w) b = value (64 * w + b)) :
    packedBit (spanWord words old offset extent delta j) bit =
      if offset ≤ 64 * j + bit ∧ 64 * j + bit < offset + count then
        value (64 * j + bit - offset) else packedBit old bit := by
  by_cases hz : j = 0
  · subst j
    simp only [spanWord, if_pos (show (0 : Nat) = 0 from rfl), ite_true,
      Nat.mul_zero, Nat.zero_add]
    rw [copyPairPasteBit old (words 0) offset (64 - offset) bit (by omega) hb]
    by_cases h : offset ≤ bit
    · rw [if_pos ⟨h, by omega⟩, if_pos ⟨h, by omega⟩,
        hwords 0 (bit - offset) (by omega) (by omega), Nat.mul_zero, Nat.zero_add]
    · rw [if_neg (fun hh => h hh.1), if_neg (fun hh => h hh.1)]
  · have hjp : 0 < j := by omega
    by_cases hl : j = delta
    · rw [spanWord, if_neg hz, if_pos hl,
        copyPairPasteBit old (copyPairCarry (words (j - 1)) (words j) offset) 0 extent bit (by omega) hb]
      simp only [Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]
      by_cases h : bit < extent
      · rw [if_pos h, if_pos (by omega)]
        exact copyCarryValue words value offset count j bit hoff hjp hb (by omega) hwords
      · rw [if_neg h, if_neg (by omega)]
    · have hi : offset ≤ 64 * j + bit ∧ 64 * j + bit < offset + count := by omega
      rw [spanWord, if_neg hz, if_neg hl, if_pos hi]
      exact copyCarryValue words value offset count j bit hoff hjp hb hi hwords

private theorem nativeCopyEnd (start count : Nat) (hc : 0 < count)
    (hfit : start + count ≤ 9223372036854775807) :
    int ((start + 1 : Nat) : Int) + int (count : Int) - int 1 =
      int ((start + count : Nat) : Int) := by
  rw [packedInt_add, dequeIntSub]
  exact congrArg int (by omega)

private theorem nativeCopyChunks (start count : Nat) (hc : 0 < count)
    (hfit : start + count ≤ 9223372036854775807) :
    getChunksId (int ((start + 1 : Nat) : Int)) =
      (int ((start / 64 + 1 : Nat) : Int), int ((start % 64 : Nat) : Int)) ∧
    getChunksId (int ((start + 1 : Nat) : Int) + int (count : Int) - int 1) =
      (int (((start + count - 1) / 64 + 1 : Nat) : Int), int (((start + count - 1) % 64 : Nat) : Int)) := by
  refine ⟨scalar_chunks_nat start (by omega), ?_⟩
  rw [nativeCopyEnd start count hc hfit]
  have hi := scalar_chunks_nat (start + count - 1) (by omega)
  rwa [show start + count - 1 + 1 = start + count by omega] at hi

private theorem forwardRun
    (dest src : Nat) (posD posS count kd0 kd1 ks0 ks1 ld0 ld1 ls0 ls1 : I64)
    (mask first middle last oldFirst oldLast : U64) (before afterFirst afterLoop out : State)
    (hcount : (count == int 0) = false)
    (halias : ¬ (dest = src ∧ posD > posS))
    (hD0 : getChunksId posD = (kd0, ld0))
    (hD1 : getChunksId (posD + count - int 1) = (kd1, ld1))
    (hS0 : getChunksId posS = (ks0, ls0))
    (hS1 : getChunksId (posS + count - int 1) = (ks1, ls1))
    (hD : (kd1 - kd0 == int 0) = false)
    (hmask : copyPairSourceMask ks0 ks1 ls0 ls1 = mask)
    (hg : (glueSrcBitChunks src ks0 ks1 mask ls0).run before =
      (.ok first, before))
    (hr0 : (mutableGet dest kd0).run before = (.ok oldFirst, before))
    (hw0 : (mutableSet dest
      (or_int (and_int oldFirst (not_int (shl_int u64Max ld0)))
        (and_int (shl_int first ld0) (not_int (not_int (shl_int u64Max ld0)))))
      kd0).run before = (.ok (), afterFirst))
    (hloop : (forIn (intRange (int 1) (kd1 - kd0 - int 1)) first (fun i previous => do
      let next ← glueSrcBitChunks src (ks0 + i) ks1 mask ls0
      mutableSet dest
        (or_int (lshr_int previous (int 64 - ld0)) (shl_int next ld0)) (kd0 + i)
      pure (ForInStep.yield next))).run afterFirst = (.ok middle, afterLoop))
    (hlast : ((if ks1 ≥ ks0 + (kd1 - kd0) then
        glueSrcBitChunks src (ks0 + (kd1 - kd0)) ks1 mask ls0
      else pure (u64 0)) : BitMutationM U64).run afterLoop = (.ok last, afterLoop))
    (hr1 : (mutableGet dest kd1).run afterLoop = (.ok oldLast, afterLoop))
    (hw1 : (mutableSet dest
      (or_int (and_int oldLast (shl_int u64Max (ld1 + int 1)))
        (and_int (or_int (lshr_int middle (int 64 - ld0)) (shl_int last ld0))
          (not_int (shl_int u64Max (ld1 + int 1))))) kd1).run afterLoop = (.ok (), out)) :
    (copyChunks dest posD src posS count).run before = (.ok (), out) := by
  rw [← hmask] at hg hloop hlast
  cases hS : ks1 - ks0 == int 0
  all_goals
    simp only [copyPairSourceMask, hS, Bool.false_eq_true, ite_true, ite_false] at hg hloop hlast
    by_cases hfinal : ks1 ≥ ks0 + (kd1 - kd0)
    all_goals
      simp only [hfinal, ite_true, ite_false] at hlast
      simp only [copyChunks, hcount, Bool.false_eq_true, ite_false, halias, dite_false,
        hD0, hD1, hS0, hS1, hD, hS, hfinal, ite_true, shape_run_bind, hg, hr0, hw0,
        hloop, hlast, hr1, hw1, shape_run_pure]

private def copyStep (read : BitMutationM U64)
    (write : U64 → BitMutationM Unit) : BitMutationM U64 := do
  let w ← read
  write w
  pure w

private theorem copyStepFromRuns (read : BitMutationM U64)
    (write : U64 → BitMutationM Unit) (s out : State) (next : U64)
    (hr : read.run s = (.ok next, s)) (hw : (write next).run s = (.ok (), out)) :
    (copyStep read write).run s = (.ok next, out) := by
  simp only [copyStep, shape_run_bind, hr, hw, shape_run_pure]

private theorem spanningLoop (dest src : Nat) (kd ks last offset srcOffset maskCount : I64)
    (mask : U64) (delta dOffset : Nat) (hdelta : 0 < delta) (hbit : dOffset ≤ 64)
    (hcount : maskCount = int delta) (hoffset : offset = int dOffset)
    (hfit : delta ≤ 9223372036854775807)
    (words : Nat → U64) (heap : Nat → State)
    (hread : ∀ j, j < delta →
      (glueSrcBitChunks src (ks + int j) last mask srcOffset).run (heap j) =
        (.ok (words j), heap j))
    (hwrite : ∀ j, 0 < j → j < delta →
      (mutableSet dest (copyPairCarry (words (j - 1)) (words j) dOffset)
        (kd + int j)).run (heap j) = (.ok (), heap (j + 1))) :
    (forIn (intRange (int 1) (maskCount - int 1)) (words 0) (fun i prev => do
      let next ← glueSrcBitChunks src (ks + i) last mask srcOffset
      mutableSet dest (or_int (lshr_int prev (int 64 - offset)) (shl_int next offset)) (kd + i)
      pure (ForInStep.yield next))).run (heap 1) = (.ok (words (delta - 1)), heap delta) := by
  subst maskCount offset
  let action (j : Nat) (prev : U64) := copyStep
    (glueSrcBitChunks src (ks + int j) last mask srcOffset)
    (fun next => mutableSet dest (copyPairCarry prev next dOffset) (kd + int j))
  have hstep (j : Nat) (hj : j < delta - 1) :
      (action (j + 1) (words j)).run (heap (j + 1)) =
        (.ok (words (j + 1)), heap (j + 2)) := by
    apply copyStepFromRuns
    · exact hread (j + 1) (by omega)
    · simpa only [show j + 1 - 1 = j by omega] using hwrite (j + 1) (by omega) (by omega)
  have h := forIn_range action words (fun j => heap (j + 1)) (delta - 1) hstep
  have he : int delta - int 1 = int ((delta - 1 : Nat) : Int) := by
    rw [dequeIntSub]; exact congrArg int (by omega)
  rw [he, packedObserve_intRange (delta - 1) (by omega), List.forIn_map]
  rw [show delta - 1 + 1 = delta by omega] at h
  have hshift : int 64 - int (dOffset : Int) = int ((64 - dOffset : Nat) : Int) := by
    rw [dequeIntSub]; exact congrArg int (by omega)
  rw [hshift]
  simpa only [action, copyStep, copyPairCarry, bind_assoc, pure_bind] using h

private theorem spanningRun (dest src : Nat) (posD posS count : I64)
    (kd0 kd1 ks0 ks1 : I64) (offset extent : Nat) (ls0 ls1 : I64) (mask : U64)
    (delta : Nat) (hdelta : 0 < delta) (hfit : delta ≤ 9223372036854775807)
    (ho : offset ≤ 64) (he : 0 < extent ∧ extent ≤ 64)
    (hcount : (count == int 0) = false) (halias : ¬ (dest = src ∧ posD > posS))
    (hD0 : getChunksId posD = (kd0, int offset))
    (hD1 : getChunksId (posD + count - int 1) = (kd1, int ((extent - 1 : Nat) : Int)))
    (hS0 : getChunksId posS = (ks0, ls0))
    (hS1 : getChunksId (posS + count - int 1) = (ks1, ls1))
    (hspan : kd1 - kd0 = int delta)
    (hmask : copyPairSourceMask ks0 ks1 ls0 ls1 = mask)
    (words : Nat → U64) (heap : Nat → State) (oldFirst oldLast : U64)
    (hread0 : (mutableGet dest kd0).run (heap 0) = (.ok oldFirst, heap 0))
    (hread1 : (mutableGet dest kd1).run (heap delta) = (.ok oldLast, heap delta))
    (hgather : ∀ j, j ≤ delta → ks1 ≥ ks0 + int j →
      (glueSrcBitChunks src (ks0 + int j) ks1 mask ls0).run (heap j) =
        (.ok (words j), heap j))
    (hmain : ∀ j, j < delta → ks1 ≥ ks0 + int j)
    (hzero : ¬ ks1 ≥ ks0 + int delta → words delta = u64 0)
    (hwrite0 : (mutableSet dest (copyPairPaste oldFirst (words 0) offset (64 - offset)) kd0).run
      (heap 0) = (.ok (), heap 1))
    (hwrite : ∀ j, 0 < j → j < delta →
      (mutableSet dest (copyPairCarry (words (j - 1)) (words j) offset)
        (kd0 + int j)).run (heap j) = (.ok (), heap (j + 1)))
    (hwrite1 : (mutableSet dest
      (copyPairPaste oldLast (copyPairCarry (words (delta - 1)) (words delta) offset) 0 extent) kd1).run
      (heap delta) = (.ok (), heap (delta + 1))) :
    (copyChunks dest posD src posS count).run (heap 0) = (.ok (), heap (delta + 1)) := by
  have hg := hgather 0 (Nat.zero_le _) (hmain 0 hdelta)
  simp only [Int.natCast_zero, shape_int_add_zero] at hg
  have hloop := spanningLoop dest src kd0 ks0 ks1 (int offset) ls0
    (kd1 - kd0) mask delta offset hdelta ho hspan rfl hfit words heap
    (fun j hj => hgather j (by omega) (hmain j hj)) hwrite
  have hlast : ((if ks1 ≥ ks0 + (kd1 - kd0) then
      glueSrcBitChunks src (ks0 + (kd1 - kd0)) ks1 mask ls0
      else pure (u64 0)) : BitMutationM U64).run (heap delta) = (.ok (words delta), heap delta) := by
    rw [hspan]
    by_cases h : ks1 ≥ ks0 + int delta
    · rw [if_pos h]; exact hgather delta (Nat.le_refl _) h
    · simp only [if_neg h, hzero h, shape_run_pure]
  have hD : (kd1 - kd0 == int 0) = false := by
    rw [hspan]; exact fillPositiveLength delta hdelta hfit
  have hinc : int ((extent - 1 : Nat) : Int) + int 1 = int (extent : Int) := by
    rw [packedInt_add]; exact congrArg int (by omega)
  have hsub : int 64 - int (offset : Int) = int ((64 - offset : Nat) : Int) := by
    rw [dequeIntSub]; exact congrArg int (by omega)
  simp only [copyPairPaste, copyPairKeepHigh offset ho] at hwrite0
  have hshl (word : U64) : shl_int word (int ((0 : Nat) : Int)) = word := concat_shl_zero word
  simp only [copyPairPaste, copyPairKeepLow extent he.2, hshl, copyPairCarry] at hwrite1
  refine forwardRun dest src posD posS count kd0 kd1 ks0 ks1
    (int offset) (int ((extent - 1 : Nat) : Int)) ls0 ls1 mask (words 0) (words (delta - 1))
    (words delta) oldFirst oldLast (heap 0) (heap 1) (heap delta) (heap (delta + 1))
    hcount halias hD0 hD1 hS0 hS1 hD hmask hg hread0 hwrite0 hloop hlast hread1 ?_
  rw [hinc, hsub]
  exact hwrite1

private def gatheredWord (srcWord : Nat → U64) (posS count j : Nat) : U64 :=
  let firstS := posS / 64
  let lastS := (posS + count - 1) / 64
  let offset := posS % 64
  let final := (posS + count - 1) % 64
  if lastS = firstS then
    if j = 0 then
      lshr_int (and_int (srcWord firstS)
        (and_int (shl_int u64Max (int offset)) (not_int (shl_int u64Max (int ((final + 1 : Nat) : Int))))))
        (int offset)
    else u64 0
  else if firstS + j < lastS then
    copyPairGlue (srcWord (firstS + j)) (srcWord (firstS + j + 1)) offset
  else if firstS + j = lastS then
    lshr_int (and_int (srcWord lastS) (shl_int u64Max (int offset))) (int offset)
  else u64 0

private theorem gatheredWord_zero (srcWord : Nat → U64) (posS count j : Nat)
    (h : (posS + count - 1) / 64 < posS / 64 + j) :
    gatheredWord srcWord posS count j = u64 0 := by
  unfold gatheredWord
  dsimp only
  split
  · rename_i hs
    rw [if_neg (by omega)]
  · rw [if_neg (by omega), if_neg (by omega)]

private theorem gatheredWord_bit (srcWord : Nat → U64) (posS count j bit : Nat)
    (hc : 0 < count) (hb : bit < 64) (hk : 64 * j + bit < count) :
    packedBit (gatheredWord srcWord posS count j) bit =
      packedBit (srcWord ((posS + (64 * j + bit)) / 64)) ((posS + (64 * j + bit)) % 64) := by
  let firstS := posS / 64
  let lastS := (posS + count - 1) / 64
  let offset := posS % 64
  let final := (posS + count - 1) % 64
  have hoff : offset < 64 := Nat.mod_lt _ (by decide)
  have hfin : final < 64 := Nat.mod_lt _ (by decide)
  have heS : 64 * firstS + offset = posS := by dsimp only [firstS, offset]; omega
  have heE : 64 * lastS + final + 1 = posS + count := by dsimp only [lastS, final]; omega
  unfold gatheredWord
  dsimp only
  change packedBit (if lastS = firstS then
    if j = 0 then
      lshr_int (and_int (srcWord firstS)
        (and_int (shl_int u64Max (int offset)) (not_int (shl_int u64Max (int ((final + 1 : Nat) : Int))))))
        (int offset)
    else u64 0
  else if firstS + j < lastS then
    copyPairGlue (srcWord (firstS + j)) (srcWord (firstS + j + 1)) offset
  else if firstS + j = lastS then
    lshr_int (and_int (srcWord lastS) (shl_int u64Max (int offset))) (int offset)
  else u64 0) bit = _
  by_cases hsame : lastS = firstS
  · have hj0 : j = 0 := by omega
    rw [if_pos hsame, if_pos hj0]
    have hbit : bit + offset < 64 := by omega
    rw [copyPairRightBit _ offset bit (by omega) hb, if_pos hbit,
      dequePackedAnd, dequePackedAnd, scalar_packedBit_not _ _ hbit,
      rangeSingleHighMaskBit offset _ (by omega) hbit,
      rangeSingleHighMaskBit (final + 1) _ (by omega) hbit]
    simp only [show offset ≤ bit + offset by omega,
      show ¬ final + 1 ≤ bit + offset by omega,
      decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_true]
    have hdiv : (posS + (64 * j + bit)) / 64 = firstS := by omega
    have hmod : (posS + (64 * j + bit)) % 64 = bit + offset := by omega
    rw [hdiv, hmod]
  · rw [if_neg hsame]
    by_cases hlt : firstS + j < lastS
    · rw [if_pos hlt, copyPairGlueBit _ _ offset bit hoff hb]
      by_cases hlow : bit + offset < 64
      · rw [if_pos hlow]
        have hdiv : (posS + (64 * j + bit)) / 64 = firstS + j := by omega
        have hmod : (posS + (64 * j + bit)) % 64 = bit + offset := by omega
        rw [hdiv, hmod]
      · rw [if_neg hlow]
        have hdiv : (posS + (64 * j + bit)) / 64 = firstS + j + 1 := by omega
        have hmod : (posS + (64 * j + bit)) % 64 = bit + offset - 64 := by omega
        rw [hdiv, hmod]
    · have heq : firstS + j = lastS := by omega
      rw [if_neg hlt, if_pos heq]
      have hbit : bit + offset < 64 := by omega
      rw [copyPairRightBit _ offset bit (by omega) hb, if_pos hbit,
        dequePackedAnd, rangeSingleHighMaskBit offset _ (by omega) hbit]
      simp only [show offset ≤ bit + offset by omega, decide_true, Bool.and_true]
      have hdiv : (posS + (64 * j + bit)) / 64 = lastS := by omega
      have hmod : (posS + (64 * j + bit)) % 64 = bit + offset := by omega
      rw [hdiv, hmod]

private theorem gatheredWord_run (src : Nat) (srcWord : Nat → U64) (s : State)
    (posS count j : Nat) (hc : 0 < count) (hfitS : posS + count ≤ 9223372036854775807)
    (hj : posS / 64 + j ≤ (posS + count - 1) / 64)
    (hread : ∀ k, posS / 64 + j ≤ k → k ≤ (posS + count - 1) / 64 →
      (mutableGet src (int ((k + 1 : Nat) : Int))).run s = (.ok (srcWord k), s)) :
    let first := int ((posS / 64 + 1 : Nat) : Int)
    let last := int (((posS + count - 1) / 64 + 1 : Nat) : Int)
    let offset := int ((posS % 64 : Nat) : Int)
    let final := int (((posS + count - 1) % 64 : Nat) : Int)
    (glueSrcBitChunks src (first + int j) last
      (copyPairSourceMask first last offset final) offset).run s =
        (.ok (gatheredWord srcWord posS count j), s) := by
  let firstS := posS / 64
  let lastS := (posS + count - 1) / 64
  let offset := posS % 64
  let final := (posS + count - 1) % 64
  have hoff : offset < 64 := Nat.mod_lt _ (by decide)
  have hf : lastS + 1 ≤ 9223372036854775807 := by dsimp only [lastS]; omega
  dsimp only
  have hi : int ((posS / 64 + 1 : Nat) : Int) + int (j : Int) =
      int ((firstS + j + 1 : Nat) : Int) := by
    rw [packedInt_add]; apply congrArg int; dsimp only [firstS]; omega
  rw [hi]
  unfold gatheredWord
  dsimp only
  change (glueSrcBitChunks src (int ((firstS + j + 1 : Nat) : Int)) (int ((lastS + 1 : Nat) : Int))
    (copyPairSourceMask (int ((firstS + 1 : Nat) : Int)) (int ((lastS + 1 : Nat) : Int))
      (int offset) (int final)) (int offset)).run s =
    (.ok (if lastS = firstS then
      if j = 0 then
        lshr_int (and_int (srcWord firstS)
          (and_int (shl_int u64Max (int offset)) (not_int (shl_int u64Max (int ((final + 1 : Nat) : Int))))))
          (int offset)
      else u64 0
    else if firstS + j < lastS then
      copyPairGlue (srcWord (firstS + j)) (srcWord (firstS + j + 1)) offset
    else if firstS + j = lastS then
      lshr_int (and_int (srcWord lastS) (shl_int u64Max (int offset))) (int offset)
    else u64 0), s)
  by_cases hsame : lastS = firstS
  · have hj0 : j = 0 := by dsimp only [firstS, lastS] at *; omega
    subst hj0
    have hinc : int final + int 1 = int ((final + 1 : Nat) : Int) := by
      rw [packedInt_add, Int.natCast_add, Int.natCast_one]
    have hmask : copyPairSourceMask (int ((firstS + 1 : Nat) : Int))
        (int ((firstS + 1 : Nat) : Int)) (int offset) (int final) =
        and_int (shl_int u64Max (int offset)) (not_int (shl_int u64Max (int ((final + 1 : Nat) : Int)))) := by
      simp only [copyPairSourceMask, shape_int_sub_self, beq_self_eq_true, ite_true, hinc]
    rw [if_pos hsame, if_pos rfl, hsame, Nat.add_zero, hmask]
    exact shiftNearGlueLastRun src _ _ _ (srcWord firstS) s
      (hread firstS (by omega) (by omega))
  · have hltS : firstS < lastS := by dsimp only [firstS, lastS] at *; omega
    have hne : (int ((lastS + 1 : Nat) : Int) - int ((firstS + 1 : Nat) : Int) == int 0) = false := by
      have heq : int ((lastS + 1 : Nat) : Int) - int ((firstS + 1 : Nat) : Int) =
          int ((lastS - firstS : Nat) : Int) := by
        rw [dequeIntSub]; apply congrArg int; omega
      rw [heq]; exact fillPositiveLength _ (by omega) (by omega)
    have hmask : copyPairSourceMask (int ((firstS + 1 : Nat) : Int)) (int ((lastS + 1 : Nat) : Int))
        (int offset) (int final) = shl_int u64Max (int offset) := by
      simp only [copyPairSourceMask, hne, Bool.false_eq_true, ite_false]
    rw [if_neg hsame, hmask]
    by_cases hlt : firstS + j < lastS
    · rw [if_pos hlt]
      exact shiftWindowGluePairRun src (firstS + j) lastS offset
        (srcWord (firstS + j)) (srcWord (firstS + j + 1)) s hf hlt hoff
        (hread (firstS + j) (by omega) (by omega))
        (by simpa only [Nat.add_assoc] using hread (firstS + j + 1) (by omega) (by omega))
    · have heq : firstS + j = lastS := by dsimp only [firstS, lastS] at *; omega
      rw [if_neg hlt, if_pos heq, heq]
      exact shiftNearGlueLastRun src _ _ _ (srcWord lastS) s
        (hread lastS (by omega) (by omega))

/-- General forward `copyChunks` correctness on any word-backed heap, covering both
distinct handles (`dest ≠ src`) and in-place left shifts (`dest = src ∧ posD ≤ posS`). -/
theorem copyChunks_forward_words (heap : List U64 → State) (dest src : Nat)
    (old : List U64) (srcWord : Nat → U64) (posD posS count : Nat)
    (hfitD : posD + count ≤ 9223372036854775807)
    (hfitS : posS + count ≤ 9223372036854775807)
    (hsize : posD + count ≤ 64 * old.length)
    (halias : dest ≠ src ∨ posD ≤ posS)
    (hread : ∀ (j : Nat) (ws : List U64), ws.length = old.length → j < old.length →
      (mutableGet dest (int ((j + 1 : Nat) : Int))).run (heap ws) =
        (.ok (ws.getD j (u64 0)), heap ws))
    (hwrite : ∀ (j : Nat) (ws : List U64) (w : U64), ws.length = old.length → j < old.length →
      (mutableSet dest w (int ((j + 1 : Nat) : Int))).run (heap ws) =
        (.ok (), heap (ws.set j w)))
    (hsrc : 0 < count → ∀ (ws : List U64) (j : Nat), ws.length = old.length →
      (∀ k, posD / 64 + j ≤ k → k < old.length → ws.getD k (u64 0) = old.getD k (u64 0)) →
      ∀ k, posS / 64 + j ≤ k → k ≤ (posS + count - 1) / 64 →
        (mutableGet src (int ((k + 1 : Nat) : Int))).run (heap ws) = (.ok (srcWord k), heap ws)) :
    ∃ out : List U64, out.length = old.length ∧
      (copyChunks dest (int ((posD + 1 : Nat) : Int)) src
        (int ((posS + 1 : Nat) : Int)) (int count)).run (heap old) = (.ok (), heap out) ∧
      ∀ i, i / 64 < old.length →
        packedBit (out.getD (i / 64) (u64 0)) (i % 64) =
          if posD ≤ i ∧ i < posD + count then
            packedBit (srcWord ((posS + (i - posD)) / 64)) ((posS + (i - posD)) % 64)
          else packedBit (old.getD (i / 64) (u64 0)) (i % 64) := by
  by_cases hzero : count = 0
  · subst hzero
    refine ⟨old, rfl, concat_copy_zero dest src _ _ (heap old), ?_⟩
    intro i _
    rw [if_neg (by omega)]
  have hc : 0 < count := Nat.pos_of_ne_zero hzero
  have hnoRtol : ¬ (dest = src ∧ int ((posD + 1 : Nat) : Int) > int ((posS + 1 : Nat) : Int)) := by
    intro ⟨heq, hgt⟩
    rcases halias with hne | hle
    · exact hne heq
    · change (int ((posS + 1 : Nat) : Int)).val < (int ((posD + 1 : Nat) : Int)).val at hgt
      rw [packedInt_val (posS + 1) (by omega), packedInt_val (posD + 1) (by omega)] at hgt
      omega
  let d := posD / 64
  let e := (posD + count - 1) / 64
  let delta := e - d
  let offset := posD % 64
  have hfirst : d < old.length := by dsimp only [d]; omega
  have hlast : e < old.length := by dsimp only [e]; omega
  have ho : offset < 64 := Nat.mod_lt _ (by decide)
  let words := gatheredWord srcWord posS count
  by_cases hsame : d = e
  · have hfit : offset + count ≤ 64 := by dsimp only [d, e, offset] at *; omega
    have hdst := nativeCopyChunks posD count hc hfitD
    have hsrcC := nativeCopyChunks posS count hc hfitS
    have hmodE : (posD + count - 1) % 64 = offset + count - 1 := by
      dsimp only [d, e, offset] at *; omega
    have hdst2 : getChunksId (int ((posD + 1 : Nat) : Int) + int count - int 1) =
        (int ((d + 1 : Nat) : Int), int ((offset + count - 1 : Nat) : Int)) := by
      have h2 := hdst.2
      change getChunksId _ = (int ((e + 1 : Nat) : Int), _) at h2
      rw [← hsame, hmodE] at h2
      exact h2
    have hg0 := gatheredWord_run src srcWord (heap old) posS count 0 hc hfitS (by omega)
      (hsrc hc old 0 rfl (fun _ _ _ => rfl))
    simp only [Int.natCast_zero, shape_int_add_zero] at hg0
    let w := copyPairPaste (old.getD d (u64 0)) (words 0) offset count
    have hrun := copyPairOneRun dest src _ _ count offset _ _ _ _ _ (heap old) (heap (old.set d w))
      (old.getD d (u64 0)) (words 0) hc hfit hnoRtol hdst.1 hdst2 hsrcC.1 hsrcC.2 hg0
      (hread d old rfl hfirst) (hwrite d old w rfl hfirst)
    refine ⟨old.set d w, List.length_set, hrun, ?_⟩
    intro i hi
    rw [dequeWordGetSet _ d (i / 64) w hfirst]
    by_cases hj : d = i / 64
    · rw [if_pos hj, copyPairPasteBit _ _ _ _ _ hfit (Nat.mod_lt _ (by decide))]
      rw [← hj]
      by_cases h : posD ≤ i ∧ i < posD + count
      · rw [if_pos h, if_pos (show offset ≤ i % 64 ∧ i % 64 < offset + count by omega)]
        have hb := gatheredWord_bit srcWord posS count 0 (i % 64 - offset) hc (by omega) (by omega)
        simp only [Nat.mul_zero, Nat.zero_add] at hb
        rw [hb, show i % 64 - offset = i - posD by omega]
      · rw [if_neg h, if_neg (show ¬ (offset ≤ i % 64 ∧ i % 64 < offset + count) by omega)]
    · rw [if_neg hj, if_neg (by omega)]
  · have hspan : d < e := by omega
    have hdelta : 0 < delta := by omega
    let lastBit := (posD + count - 1) % 64
    let extent := lastBit + 1
    have hext : 0 < extent ∧ extent ≤ 64 := by dsimp only [extent, lastBit]; omega
    have hend : offset + count = 64 * delta + extent := by dsimp only [d, e, delta, offset, extent, lastBit]; omega
    let firstS := posS / 64
    let lastS := (posS + count - 1) / 64
    let ks0 := int ((firstS + 1 : Nat) : Int)
    let ks1 := int ((lastS + 1 : Nat) : Int)
    let ls0 := int ((posS % 64 : Nat) : Int)
    let ls1 := int (((posS + count - 1) % 64 : Nat) : Int)
    let mask := copyPairSourceMask ks0 ks1 ls0 ls1
    let target := (List.range old.length).map (fun j =>
      spanWord words (old.getD j (u64 0)) offset extent delta (j - d))
    let stage := wordPrefix target old d
    have hlastEq : d + delta = e := by omega
    have hlen j : (stage j).length = old.length := wordPrefix_length _ _ _ _
    have ht (j : Nat) (hj : j ≤ delta) :
        target.getD (d + j) (u64 0) =
          spanWord words (old.getD (d + j) (u64 0)) offset extent delta j := by
      have hmem' : d + j < (List.range old.length).length := by simpa only [List.length_range] using (by omega : d + j < old.length)
      simp only [target, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hmem', List.getElem_range, Option.map_some, Option.getD_some,
        show d + j - d = j by omega]
    have hidx (j : Nat) :
        int ((d + 1 : Nat) : Int) + int j = int ((d + j + 1 : Nat) : Int) := by
      rw [packedInt_add]; exact congrArg int (by omega)
    have hcompare (j : Nat) (hj : j ≤ delta) : ks1 ≥ ks0 + int j ↔ firstS + j ≤ lastS := by
      have hindex : ks0 + int j = int ((firstS + j + 1 : Nat) : Int) := by
        dsimp only [ks0]; rw [packedInt_add]; exact congrArg int (by omega)
      have hval := (congrArg Subtype.val hindex).trans (packedInt_val _ (by omega))
      change (ks0 + int j).val ≤ ks1.val ↔ firstS + j ≤ lastS
      rw [hval, show ks1.val = ((lastS + 1 : Nat) : Int) from packedInt_val _ (by omega)]
      exact Int.ofNat_le.trans Nat.succ_le_succ_iff
    have hD := nativeCopyChunks posD count hc hfitD
    have hS := nativeCopyChunks posS count hc hfitS
    have hdiff : int ((e + 1 : Nat) : Int) - int ((d + 1 : Nat) : Int) = int delta := by
      rw [dequeIntSub]; exact congrArg int (by omega)
    have hreadLast : (stage delta).getD e (u64 0) = old.getD e (u64 0) := by
      rw [wordPrefix_get _ _ _ _ _ (by omega), if_neg (by omega)]
    have hrun : (copyChunks dest (int ((posD + 1 : Nat) : Int)) src
        (int ((posS + 1 : Nat) : Int)) (int count)).run (heap old) =
        (.ok (), heap (stage (delta + 1))) := by
      change (copyChunks dest _ src _ _).run (heap (stage 0)) = (.ok (), heap (stage (delta + 1)))
      apply spanningRun dest src _ _ _
        (int ((d + 1 : Nat) : Int)) (int ((e + 1 : Nat) : Int)) ks0 ks1 offset extent ls0 ls1 mask
        delta hdelta (by omega) (by omega) hext (fillPositiveLength _ hc (by omega)) hnoRtol hD.1
        (by simpa only [extent, show lastBit + 1 - 1 = lastBit by omega] using hD.2)
        hS.1 hS.2 hdiff rfl words (fun j => heap (stage j))
        (old.getD d (u64 0)) (old.getD e (u64 0))
      · exact hread d old rfl hfirst
      · rw [← hreadLast]; exact hread e (stage delta) (hlen _) hlast
      · intro j hjd hj
        have hjb : firstS + j ≤ lastS := (hcompare j hjd).mp hj
        exact gatheredWord_run src srcWord (heap (stage j)) posS count j hc hfitS hjb
          (hsrc hc (stage j) j (hlen j) (fun k hk _ => by
            rw [wordPrefix_get _ _ _ _ _ (by omega), if_neg (by omega)]))
      · intro j hj
        apply (hcompare j (by omega)).mpr
        dsimp only [firstS, lastS, delta, e, d] at *
        omega
      · intro hj
        apply gatheredWord_zero
        exact Nat.lt_of_not_ge (fun h => hj ((hcompare delta (Nat.le_refl _)).mpr h))
      · have ht0 : target.getD d (u64 0) = copyPairPaste (old.getD d (u64 0)) (words 0)
            offset (64 - offset) := by
          simpa only [Nat.add_zero, spanWord, if_pos (Eq.refl (0 : Nat)), ite_true]
            using ht 0 (Nat.zero_le _)
        simpa only [stage, wordPrefix, Nat.add_zero, ht0] using
          hwrite d old (target.getD d (u64 0)) rfl hfirst
      · intro j hj hj'
        have h := hwrite (d + j) (stage j) (target.getD (d + j) (u64 0)) (hlen _) (by omega)
        rw [hidx]
        have htj := ht j (by omega)
        simp only [spanWord, if_neg (show j ≠ 0 by omega),
          if_neg (show j ≠ delta by omega)] at htj
        simpa only [stage, wordPrefix, htj] using h
      · have h := hwrite (d + delta) (stage delta) (target.getD (d + delta) (u64 0))
          (hlen _) (by omega)
        have htLast := ht delta (Nat.le_refl _)
        simp only [spanWord, if_neg (show delta ≠ 0 by omega),
          if_pos (Eq.refl delta), ite_true] at htLast
        rw [hlastEq] at htLast
        have h1 : (mutableSet dest (target.getD e (u64 0)) (int ((e + 1 : Nat) : Int))).run
            (heap (stage delta)) = (.ok (), heap (stage (delta + 1))) := by
          simpa only [stage, wordPrefix, hlastEq] using h
        rw [← htLast]
        exact h1
    refine ⟨stage (delta + 1), hlen _, hrun, ?_⟩
    intro i hi
    let j := i / 64
    let bit := i % 64
    change j < old.length at hi
    change packedBit ((stage (delta + 1)).getD j (u64 0)) bit = _
    dsimp only [stage]
    rw [wordPrefix_get _ _ _ _ _ (by omega)]
    by_cases hj : d ≤ j ∧ j < d + (delta + 1)
    · rw [if_pos hj]
      have ht' : target.getD j (u64 0) =
          spanWord words (old.getD j (u64 0)) offset extent delta (j - d) := by
        have hi' : j < (List.range old.length).length := by simpa only [List.length_range]
        simp only [target, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hi', List.getElem_range, Option.map_some, Option.getD_some]
      rw [ht', spanWordBit words _
        (fun k => packedBit (srcWord ((posS + k) / 64)) ((posS + k) % 64))
        offset extent delta count (j - d) bit ho hext hdelta hend (by omega)
        (Nat.mod_lt _ (by decide))
        (fun w b hb hk => gatheredWord_bit srcWord posS count w b hc hb hk)]
      by_cases h : posD ≤ i ∧ i < posD + count
      · rw [if_pos h, if_pos (show offset ≤ 64 * (j - d) + bit ∧ 64 * (j - d) + bit < offset + count by omega),
          show 64 * (j - d) + bit - offset = i - posD by omega]
      · rw [if_neg h, if_neg (show ¬ (offset ≤ 64 * (j - d) + bit ∧ 64 * (j - d) + bit < offset + count) by omega)]
    · rw [if_neg hj, if_neg (by omega)]

/-- Specialized `copyChunks` from handle 0 (`encodeBits xs`) into fresh handle 1 (`ws`). -/
theorem copyChunks_fresh_heap (xs : List Bool) (ws : List U64) (posD posS count : Nat)
    (hn : xs.length ≤ 9223372036854775807) (hl : ws.length = wordCount xs.length)
    (hd : posD + count ≤ xs.length) (hs : posS + count ≤ xs.length) :
    ∃ out : List U64, out.length = ws.length ∧
      (copyChunks 1 (int ((posD + 1 : Nat) : Int)) 0 (int ((posS + 1 : Nat) : Int))
        (int count)).run (shiftFreshHeap (initWords (encodeBits xs)) (ws.map some)) =
          (.ok (), shiftFreshHeap (initWords (encodeBits xs)) (out.map some)) ∧
      ∀ i, i < xs.length →
        packedBit (out.getD (i / 64) (u64 0)) (i % 64) =
          if posD ≤ i ∧ i < posD + count then xs.getD (posS + (i - posD)) false
          else packedBit (ws.getD (i / 64) (u64 0)) (i % 64) := by
  have hw : ws.length ≤ 9223372036854775807 := by rw [hl]; unfold wordCount; omega
  have hxsLen : (encodeBits xs).length = wordCount xs.length := packedEncoded_length xs
  have hxsBound : (encodeBits xs).length ≤ 9223372036854775807 := packedEncoded_lengthBound xs hn
  have hcap : xs.length ≤ 64 * ws.length := by rw [hl]; unfold wordCount; omega
  obtain ⟨out, houtLen, hrun, hbits⟩ := copyChunks_forward_words
    (fun w => shiftFreshHeap (initWords (encodeBits xs)) (w.map some))
    1 0 ws (fun k => (encodeBits xs).getD k (u64 0)) posD posS count
    (by omega) (by omega) (by omega) (Or.inl (by decide))
    (fun j w he hj => by
      have h := shiftFreshRead (initWords (encodeBits xs)) (w.map some) j (w.getD j (u64 0))
        (by rw [List.length_map, he]; exact hw) (by rw [List.length_map, he]; exact hj)
        (by rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [he]; exact hj), List.getElem_eq_getD]; rfl)
      exact h)
    (fun j w word he hj => by
      have h := shiftFreshSet (initWords (encodeBits xs)) (w.map some) j word
        (by rw [List.length_map, he]; exact hw) (by rw [List.length_map, he]; exact hj)
      change (mutableSet 1 word (int ((j + 1 : Nat) : Int))).run
        (shiftFreshHeap (initWords (encodeBits xs)) (w.map some)) =
        (.ok (), shiftFreshHeap (initWords (encodeBits xs)) ((w.map some).set j (some word))) at h
      simpa only [List.map_set] using h)
    (fun hc w j _ _ k _ hk => by
      have hkb : k < (encodeBits xs).length := by rw [hxsLen]; unfold wordCount; omega
      exact shiftFreshSource (encodeBits xs) (w.map some) k hxsBound hkb)
  refine ⟨out, houtLen, hrun, ?_⟩
  intro i hi
  rw [hbits i (by omega)]
  by_cases h : posD ≤ i ∧ i < posD + count
  · rw [if_pos h, if_pos h]
    have hidx : posS + (i - posD) < xs.length := by omega
    have hk : (posS + (i - posD)) / 64 < wordCount xs.length := by unfold wordCount; omega
    rw [shiftNearLeftEncodedGet xs _ hk,
      packedWord_bit xs _ _ (Nat.mod_lt _ (by decide)),
      show (posS + (i - posD)) / 64 * 64 + (posS + (i - posD)) % 64 = posS + (i - posD) by omega]
  · rw [if_neg h, if_neg h]

/-- Specialized in-place forward `copyChunks` (`posD ≤ posS`) on `dequeWordStore`. -/
theorem copyChunks_inplace_words (ws : List U64) (spare posD posS count : Nat)
    (hw : ws.length ≤ 9223372036854775807)
    (hle : posD ≤ posS)
    (hfitS : posS + count ≤ 9223372036854775807)
    (hsizeS : posS + count ≤ 64 * ws.length) :
    ∃ out : List U64, out.length = ws.length ∧
      (copyChunks 0 (int ((posD + 1 : Nat) : Int)) 0 (int ((posS + 1 : Nat) : Int))
        (int count)).run (dequeWordStore ws spare) = (.ok (), dequeWordStore out spare) ∧
      ∀ i, i / 64 < ws.length →
        packedBit (out.getD (i / 64) (u64 0)) (i % 64) =
          if posD ≤ i ∧ i < posD + count then
            packedBit (ws.getD ((posS + (i - posD)) / 64) (u64 0)) ((posS + (i - posD)) % 64)
          else packedBit (ws.getD (i / 64) (u64 0)) (i % 64) := by
  exact copyChunks_forward_words (fun w => dequeWordStore w spare)
    0 0 ws (fun k => ws.getD k (u64 0)) posD posS count
    (by omega) hfitS (by omega) (Or.inr hle)
    (fun j w he hj => dequeWordRead w spare j (by rw [he]; exact hw) (by rw [he]; exact hj))
    (fun j w word he hj => dequeWordSet w spare j word (by rw [he]; exact hw) (by rw [he]; exact hj))
    (fun hc w j he hpres k hklo hkhi => by
      have hk : k < ws.length := by omega
      have hget := dequeWordRead w spare k (by rw [he]; exact hw) (by rw [he]; exact hk)
      have hposD : posD / 64 + j ≤ k := by omega
      rw [hpres k hposD hk] at hget
      exact hget)

/-- Reading a bit from source handle 0 in `shiftFreshHeap` returns the logical bit. -/
theorem fresh_unsafeBitGetIndex (xs : List Bool) (ws : List U64) (i : Nat)
    (hn : xs.length ≤ 9223372036854775807) (hi : i < xs.length) :
    (unsafeBitGetIndex 0 (int ((i + 1 : Nat) : Int))).run
      (shiftFreshHeap (initWords (encodeBits xs)) (ws.map some)) =
        (.ok (xs.getD i false), shiftFreshHeap (initWords (encodeBits xs)) (ws.map some)) := by
  have hxsBound : (encodeBits xs).length ≤ 9223372036854775807 := packedEncoded_lengthBound xs hn
  have hc : i / 64 < wordCount xs.length := by unfold wordCount; omega
  have hc' : i / 64 < (encodeBits xs).length := by rw [packedEncoded_length]; exact hc
  have hrun := scalar_internal_read_run (shiftFreshHeap (initWords (encodeBits xs)) (ws.map some)) 0
    (int ((i + 1 : Nat) : Int)) (int ((i / 64 + 1 : Nat) : Int)) (int ((i % 64 : Nat) : Int))
    ((encodeBits xs).getD (i / 64) (u64 0)) (scalar_chunks_nat i (by omega))
    (shiftFreshSource (encodeBits xs) (ws.map some) (i / 64) hxsBound hc')
  rw [hrun, scalar_mask_test _ (i % 64) (Nat.mod_lt i (by decide)),
    shiftNearLeftEncodedGet xs _ hc, packedWord_bit xs _ _ (Nat.mod_lt _ (by decide)),
    show i / 64 * 64 + i % 64 = i by omega]

/-- Writing a bit to fresh handle 1 in `shiftFreshHeap` updates only that bit. -/
theorem fresh_unsafeBitSetIndex (xs : List Bool) (ws : List U64) (i : Nat) (val : Bool)
    (hn : xs.length ≤ 9223372036854775807) (hl : ws.length = wordCount xs.length)
    (hi : i < xs.length) :
    ∃ out : List U64, out.length = ws.length ∧
      (unsafeBitSetIndex 1 val (int ((i + 1 : Nat) : Int))).run
        (shiftFreshHeap (initWords (encodeBits xs)) (ws.map some)) =
          (.ok (), shiftFreshHeap (initWords (encodeBits xs)) (out.map some)) ∧
      ∀ k, k < xs.length →
        packedBit (out.getD (k / 64) (u64 0)) (k % 64) =
          if k = i then val else packedBit (ws.getD (k / 64) (u64 0)) (k % 64) := by
  have hw : ws.length ≤ 9223372036854775807 := by rw [hl]; unfold wordCount; omega
  have hc : i / 64 < ws.length := by rw [hl]; unfold wordCount; omega
  let w := scalar_set_word (ws.getD (i / 64) (u64 0)) (i % 64) val
  have hget := shiftFreshRead (initWords (encodeBits xs)) (ws.map some) (i / 64)
    (ws.getD (i / 64) (u64 0)) (by rw [List.length_map]; exact hw) (by rw [List.length_map]; exact hc)
    (by rw [List.getElem?_map, List.getElem?_eq_getElem hc, List.getElem_eq_getD]; rfl)
  have hset := shiftFreshSet (initWords (encodeBits xs)) (ws.map some) (i / 64) w
    (by rw [List.length_map]; exact hw) (by rw [List.length_map]; exact hc)
  rw [← List.map_set] at hset
  refine ⟨ws.set (i / 64) w, List.length_set,
    scalar_internal_write_run _ _ 1 (int ((i + 1 : Nat) : Int))
      (int ((i / 64 + 1 : Nat) : Int)) (int ((i % 64 : Nat) : Int))
      (ws.getD (i / 64) (u64 0)) val (scalar_chunks_nat i (by omega)) hget hset, ?_⟩
  intro k hk
  rw [dequeWordGetSet ws (i / 64) (k / 64) w hc]
  by_cases hchunk : i / 64 = k / 64
  · rw [if_pos hchunk]
    dsimp only [w, scalar_set_word]
    rw [scalar_set_word_bits _ (i % 64) (k % 64) val (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
    by_cases heq : k = i
    · rw [if_pos heq, if_pos (by omega)]
    · rw [if_neg heq, if_neg (by omega), hchunk]
  · rw [if_neg hchunk, if_neg (by omega)]

end JuliaLean.Proofs.base.bitarray.PushProofHelpersCopy
