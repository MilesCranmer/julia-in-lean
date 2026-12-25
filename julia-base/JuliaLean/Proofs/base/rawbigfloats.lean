import JuliaLean.base.rawbigfloats
import JuliaLean.base.gmp
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.rawbigfloats

open JuliaLean JuliaLean.base.rawbigfloats

/-- Word and bit access contracts for the installed source model, including
machine-Int wraparound and the complete out-of-range bit domain. -/
def RawCountingAndIndexingCorrect : Prop :=
  ∀ (Word R : Type) (ops : Ops Word R),
    (∀ x : BigFloatData Word, elemCountWords x = JInt.wrap .i64 (x.length : Int)) ∧
    (∀ x : BigFloatData Word, elemCountDataBits ops x =
      (ops.wordBytes * int 8) * JInt.wrap .i64 (x.length : Int)) ∧
    (∀ (x : BigFloatData Word) (i : I),
      getElemDescending (fun data (_ : Unit) => elemCountWords data)
        (fun data index (_ : Unit) => getElemWordsAscending ops data index) x i () =
      ops.wordAtUnchecked x (elemCountWords x - i - int 1 + int 1)) ∧
    (∀ (x : BigFloatData Word) (i : I),
      (i < int 0 ∨ elemCountDataBits ops x ≤ i) →
        getElemDataBitAscending ops x i = .ok false) ∧
    (∀ n i : I, reversedIndexInt n i = n - i - int 1) ∧
    (∀ (x : BigFloatData Word) (i : I),
      splitBitIndex ops x i = ops.divremToZero i (ops.wordBytes * int 8))

theorem rawCountingAndIndexingCorrect : RawCountingAndIndexingCorrect := by
  intro Word R ops
  refine ⟨by intro; rfl, by intro; rfl, by intros; rfl, ?_, by intros; rfl,
    by intros; rfl⟩
  intro x i h
  unfold getElemDataBitAscending
  split
  · rename_i hin
    change i.val < (int 0).val ∨ (elemCountDataBits ops x).val ≤ i.val at h
    change (int 0).val ≤ i.val ∧ i.val < (elemCountDataBits ops x).val at hin
    omega
  · rfl

/-- The tail scan preserves short-circuiting and propagates division errors. -/
def RawTailCorrect : Prop :=
  ∀ (Word R : Type) (ops : Ops Word R),
    (∀ (x : BigFloatData Word) (len : I),
      tailWordsNonzero ops x len =
        ops.anyIntRange (fun i => !ops.wordIsZero
          (ops.wordAtUnchecked x (i + int 1))) (int 0) (len - int 1)) ∧
    (∀ (x : BigFloatData Word) (len : I),
      tailBitsNonzero ops x len =
        if int 0 < len then do
          let (q, r) ← ops.divremToZero len (ops.wordBytes * int 8)
          if r != int 0 && !ops.wordIsZero
              (ops.wordShiftLeft (ops.wordAtUnchecked x (q + int 1))
                (ops.wordBytes * int 8 - r)) then pure true
          else pure (tailWordsNonzero ops x q)
        else pure false)

theorem rawTailCorrect : RawTailCorrect := by
  intro Word R ops
  exact ⟨by intros; rfl, by intros; rfl⟩

/-- Chunked word truncation must agree with consuming descending bits, with
zero extension. The cached bits and sticky tail use machine-Int indexing. -/
def RawTruncationAndRoundingCorrect : Prop :=
  (∀ (ops : Ops (JInt .u64) JuliaLean.base.gmp.BigInt)
      (x : BigFloatData (JInt .u64)) (len : I),
    (truncated ops x len).map (fun result => result.val) =
      (List.range len.val.toNat).foldlM (fun acc i => do
        let bit ← getElemDataBitAscending ops x
          (elemCountDataBits ops x - int (Int.ofNat i) - int 1)
        pure (2 * acc + if bit then 1 else 0)) (0 : Int)) ∧
  (∀ (Word R : Type) (ops : Ops Word R)
      (x : BigFloatData Word) (len : I) (h : BigFloatDataRoundingIncrementHelper Word),
    roundingHelperInner ops x len = .ok h →
      h.n = x ∧ h.truncLen = len ∧
      getElemDataBitAscending ops x
        (elemCountDataBits ops x - (len - int 1) - int 1) = .ok h.finalBit ∧
      getElemDataBitAscending ops x
        (elemCountDataBits ops x - len - int 1) = .ok h.roundBit ∧
      roundingFinalBit h = h.finalBit ∧ roundingRoundBit h = h.roundBit ∧
      roundingStickyBit ops h =
        tailBitsNonzero ops x (elemCountDataBits ops x - len - int 1))

open JuliaLean JuliaLean.base.rawbigfloats

/- The numeric hypotheses below unfold ReasonableInt and ReasonableJInt. Bounds apply to inputs only. -/

private theorem raw_rounding_helper_observations
    (Word R : Type) (ops : Ops Word R) (x : BigFloatData Word)
    (len : I) (h : BigFloatDataRoundingIncrementHelper Word)
    (success : roundingHelperInner ops x len = .ok h) :
    h.n = x ∧ h.truncLen = len ∧
    getElemDataBitAscending ops x
      (elemCountDataBits ops x - (len - int 1) - int 1) = .ok h.finalBit ∧
    getElemDataBitAscending ops x
      (elemCountDataBits ops x - len - int 1) = .ok h.roundBit ∧
    roundingFinalBit h = h.finalBit ∧ roundingRoundBit h = h.roundBit ∧
    roundingStickyBit ops h =
      tailBitsNonzero ops x (elemCountDataBits ops x - len - int 1) := by
  change
    (do
      let finalBit ← getElemDataBitAscending ops x
        (elemCountDataBits ops x - (len - int 1) - int 1)
      let roundBit ← getElemDataBitAscending ops x
        (elemCountDataBits ops x - len - int 1)
      pure (⟨x, len, finalBit, roundBit⟩ : BigFloatDataRoundingIncrementHelper Word)) =
        .ok h at success
  cases hf : getElemDataBitAscending ops x
      (elemCountDataBits ops x - (len - int 1) - int 1) with
  | error e =>
      rw [hf] at success
      cases success
  | ok finalBit =>
      cases hr : getElemDataBitAscending ops x
          (elemCountDataBits ops x - len - int 1) with
      | error e =>
          rw [hf, hr] at success
          cases success
      | ok roundBit =>
          simp only [hf, hr, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
          have fields :
              (⟨x, len, finalBit, roundBit⟩ : BigFloatDataRoundingIncrementHelper Word) = h :=
            Except.ok.inj success
          subst h
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem raw_zero_length
    (ops : Ops (JInt .u64) JuliaLean.base.gmp.BigInt)
    (x : BigFloatData (JInt .u64)) :
    truncated ops x (int 0) = .ok ops.zeroR := by
  have hz : ¬ int 0 < int 0 := by
    change ¬ (int 0).val < (int 0).val
    omega
  rw [truncated, if_neg hz]
  rfl

def RawTruncationAndRoundingCorrectReasonable : Prop :=
  (∀ (ops : Ops (JInt .u64) JuliaLean.base.gmp.BigInt)
      (x : BigFloatData (JInt .u64)) (len : I),
    ops.wordBytes.val.natAbs ≤ 2 ^ 31 →
    ops.zeroWord.val.natAbs ≤ 2 ^ 31 →
    ops.zeroR.val.natAbs ≤ 2 ^ 31 →
    (x.length : Int).natAbs ≤ 2 ^ 31 →
    (∀ word ∈ (show List (JInt .u64) from x), word.val.natAbs ≤ 2 ^ 31) →
    len.val.natAbs ≤ 2 ^ 31 →
    (truncated ops x len).map (fun result => result.val) =
      (List.range len.val.toNat).foldlM (fun acc i => do
        let bit ← getElemDataBitAscending ops x
          (elemCountDataBits ops x - int (Int.ofNat i) - int 1)
        pure (2 * acc + if bit then 1 else 0)) (0 : Int)) ∧
  (∀ (Word R : Type) (ops : Ops Word R)
      (x : BigFloatData Word) (len : I) (h : BigFloatDataRoundingIncrementHelper Word),
    ops.wordBytes.val.natAbs ≤ 2 ^ 31 →
    (x.length : Int).natAbs ≤ 2 ^ 31 →
    len.val.natAbs ≤ 2 ^ 31 →
    roundingHelperInner ops x len = .ok h →
      h.n = x ∧ h.truncLen = len ∧
      getElemDataBitAscending ops x
        (elemCountDataBits ops x - (len - int 1) - int 1) = .ok h.finalBit ∧
      getElemDataBitAscending ops x
        (elemCountDataBits ops x - len - int 1) = .ok h.roundBit ∧
      roundingFinalBit h = h.finalBit ∧ roundingRoundBit h = h.roundBit ∧
      roundingStickyBit ops h =
        tailBitsNonzero ops x (elemCountDataBits ops x - len - int 1))

/- Diagnostic consequence of the reasonable tier.  Even at length zero,
it forces an additional law on an otherwise unrestricted operation record.
The source fixes this field with zero(R); it is not a user-chosen Julia value. -/
private theorem rawReasonable_requires_zeroR
    (contract : RawTruncationAndRoundingCorrectReasonable)
    (ops : Ops (JInt .u64) JuliaLean.base.gmp.BigInt)
    (widthBound : ops.wordBytes.val.natAbs ≤ 2 ^ 31)
    (wordBound : ops.zeroWord.val.natAbs ≤ 2 ^ 31)
    (zeroBound : ops.zeroR.val.natAbs ≤ 2 ^ 31) :
    ops.zeroR.val = 0 := by
  have h := contract.1 ops (show BigFloatData (JInt .u64) from []) (int 0)
    widthBound wordBound zeroBound
    (by decide) (by intro word member; cases member) (by decide)
  rw [raw_zero_length] at h
  change (Except.ok ops.zeroR.val : Jl Int) = .ok 0 at h
  exact Except.ok.inj h

private def rawNonzeroSeedOps : Ops (JInt .u64) JuliaLean.base.gmp.BigInt where
  wordBytes := int 8
  zeroWord := JInt.wrap .u64 0
  wordAtUnchecked := fun _ _ => JInt.wrap .u64 0
  wordIsZero := fun w => decide (w.val = 0)
  wordModBool := fun w => decide (w.val % 2 = 1)
  wordShiftLeft := fun w _ => w
  wordShiftRight := fun w _ => w
  divremToZero := fun i _ => .ok (int 0, i)
  anyIntRange := fun _ _ _ => false
  foldIntRange := fun _ _ seed _ => .ok seed
  zeroR := JuliaLean.base.gmp.ofInt 1
  ofWord := fun w => .ok (JuliaLean.base.gmp.ofInt w.val)
  shiftLeftR := fun r _ => r
  orR := fun r _ => r

/-- The unrestricted record admits a nonzero seed even at reasonable sizes. -/
theorem RawTruncationAndRoundingCorrectReasonable_model_refuted :
    ¬ RawTruncationAndRoundingCorrectReasonable := by
  intro h
  have hzero := rawReasonable_requires_zeroR h rawNonzeroSeedOps
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hone : rawNonzeroSeedOps.zeroR.val = 1 := by decide +kernel
  omega

theorem RawTruncationAndRoundingCorrectReasonable_weaken :
    RawTruncationAndRoundingCorrect → RawTruncationAndRoundingCorrectReasonable := by
  intro full
  apply And.intro
  · intro ops x len _ _ _ _ _ _
    apply full.1
  · intro Word R ops x len h _ _ _ success
    apply full.2 Word R ops x len h success

theorem RawTruncationAndRoundingCorrect_model_refuted :
    ¬ RawTruncationAndRoundingCorrect :=
  fun h => RawTruncationAndRoundingCorrectReasonable_model_refuted
    (RawTruncationAndRoundingCorrectReasonable_weaken h)

/-- The rounding-helper conjunct, unchanged and with unrestricted inputs. -/
def RawRoundingHelperCorrect : Prop :=
  ∀ (Word R : Type) (ops : Ops Word R)
      (x : BigFloatData Word) (len : I) (h : BigFloatDataRoundingIncrementHelper Word),
    roundingHelperInner ops x len = .ok h →
      h.n = x ∧ h.truncLen = len ∧
      getElemDataBitAscending ops x
        (elemCountDataBits ops x - (len - int 1) - int 1) = .ok h.finalBit ∧
      getElemDataBitAscending ops x
        (elemCountDataBits ops x - len - int 1) = .ok h.roundBit ∧
      roundingFinalBit h = h.finalBit ∧ roundingRoundBit h = h.roundBit ∧
      roundingStickyBit ops h =
        tailBitsNonzero ops x (elemCountDataBits ops x - len - int 1)

theorem RawRoundingHelperCorrect_proven : RawRoundingHelperCorrect := by
  intro Word R ops x len h success
  exact raw_rounding_helper_observations Word R ops x len h success

/-- Truncation with a specified native operation record, paired with the rounding helper contract. -/
def RawTruncationAndRoundingCorrectWithNativeOps
    (nativeOps : Ops (JInt .u64) JuliaLean.base.gmp.BigInt) : Prop :=
  (∀ (x : BigFloatData (JInt .u64)) (len : I),
    (truncated nativeOps x len).map (fun result => result.val) =
      (List.range len.val.toNat).foldlM (fun acc i => do
        let bit ← getElemDataBitAscending nativeOps x
          (elemCountDataBits nativeOps x - int (Int.ofNat i) - int 1)
        pure (2 * acc + if bit then 1 else 0)) (0 : Int)) ∧
  RawRoundingHelperCorrect

open JuliaLean.Registry

def entries : List Entry := [
  { id := "bignumscov-raw-count-index", juliaFile := "base/rawbigfloats.jl"
    juliaFns := ["elem_count", "word_length", "reversed_index", "split_bit_index", "get_elem words", "get_elem bits"]
    statement := "Raw BigFloat word and bit counts, zero-based ascending access, descending reversal, and out-of-range bit behavior follow the source formulas."
    source := "base/rawbigfloats.jl:5-24,66-81"
    status := .proven, prop := ``RawCountingAndIndexingCorrect, thm := some ``rawCountingAndIndexingCorrect },
  { id := "bignumscov-raw-tail", juliaFile := "base/rawbigfloats.jl"
    juliaFns := ["word_is_nonzero", "tail_is_nonzero words", "tail_is_nonzero word", "tail_is_nonzero bits"]
    statement := "Raw BigFloat tail predicates scan exactly the requested least-significant words and the quotient/remainder bit tail, returning false for a zero bit length."
    source := "base/rawbigfloats.jl:26-60"
    status := .proven, prop := ``RawTailCorrect, thm := some ``rawTailCorrect },
  { id := "bignumscov-raw-trunc-round", juliaFile := "base/rawbigfloats.jl"
    juliaFns := ["truncated", "BigFloatDataRoundingIncrementHelper", "FinalBit", "RoundBit", "StickyBit"]
    statement := "Truncation consumes descending significant bits with zero extension, and the rounding helper caches the final and round bits while computing sticky bits from the remaining tail."
    source := "base/rawbigfloats.jl:89-142"
    status := .todo, prop := ``RawTruncationAndRoundingCorrect, thm := none
    rprop := some ``RawTruncationAndRoundingCorrectReasonable,
    rweaken := some ``RawTruncationAndRoundingCorrectReasonable_weaken,
    notes := "The truncation clause quantifies over arbitrary operations, allowing nonzero zeroR. The rounding helper clause is proved separately." }
]

end JuliaLean.Proofs.base.rawbigfloats
