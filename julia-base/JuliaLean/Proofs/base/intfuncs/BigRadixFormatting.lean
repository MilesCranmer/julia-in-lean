import JuliaLean.Proofs.base.intfuncs

namespace JuliaLean.Proofs.base.intfuncs.holdRestated

open JuliaLean JuliaLean.base.intfuncs
open JuliaLean.Derived.Topic4.Group12.FormatWork
open JuliaLean.Derived.Topic4.Group12.NativeFormatWork
open JuliaLean.Derived.Topic4.Group12.PositiveCountWork
open JuliaLean.Derived.Topic4.Group12.BinaryFormatWork
open JuliaLean.Derived.Topic4.Group12.HexFormatWork
open approvedLayer3.Concrete (bigTopBit bigLowByte bigBin bigOct bigHex)

private theorem bigRadix_count (n : Int) (pad : JInt64) (k : Nat) (hk : 0 < k)
    (hrep : BigIntRepresentable n) :
    let m := (bigTopBit n + k - 1) / k
    m ≤ 137438953408 ∧ DigitCount n ((2 : Int) ^ k) pad.val (max pad.val (m : Int)) := by
  dsimp only
  by_cases h : n = 0
  · subst n
    simp only [bigTopBit, ite_true, Nat.zero_add, Nat.div_eq_of_lt (show k - 1 < k by omega), Int.natCast_zero]
    exact ⟨by decide, zero_count _ _ (Int.pow_pos (by decide))⟩
  · obtain ⟨limbs, hlimbs, hmag⟩ := hrep
    have hlog := (Nat.log2_lt (by omega : n.natAbs ≠ 0)).mpr hmag
    have hb : (1 : Int) < 2 ^ k := by
      simpa only [Int.pow_zero] using (Int.pow_lt_pow_of_lt (by decide : (1 : Int) < 2) hk)
    have hcount := binary_count_bounds n h k hk
    simp only [bigTopBit, h, ite_false, show n.natAbs.log2 + 1 + k - 1 = n.natAbs.log2 + k by omega]
    exact ⟨by omega, padded_of_bounds n _ pad.val _ hb h hcount.1 hcount.2.2.1 hcount.2.2.2⟩

private theorem bigRadix_write (call : Jl Buffer) (n base : Int) (pad : JInt64) (neg : Bool)
    (m : Nat) (hm : m ≤ 137438953408) (hc : DigitCount n base pad.val (max pad.val (m : Int)))
    (hb : 2 ≤ base) (hb16 : base ≤ 16) (hn : 0 ≤ n) (hneg : neg = false ∨ 0 < n)
    (run : ∀ size, wrapInt .i64 (boolInt neg + max pad.val (m : Int)) = size →
      (size < 0 → inexactError call) ∧
      (∀ before, newBuffer size = .ok before → 0 ≤ size →
        size.toNat = (boolInt neg).toNat + (max pad.val (m : Int)).toNat →
        before.bytes = List.replicate size.toNat 0 →
        ∃ after, call = .ok after ∧ after.bytes =
          (if neg then [45] else []) ++ writtenDigits base false (max pad.val (m : Int)).toNat n)) :
    FormattingWriterResult call (if neg then -n else n) base pad.val neg := by
  unfold FormattingWriterResult
  by_cases herr : neg = true ∧ pad.val = IntTy.max .i64
  · rw [if_pos herr]
    have hmax : max pad.val (m : Int) = IntTy.max .i64 := by
      rw [herr.2, Int.max_eq_left (by change (m : Int) ≤ 9223372036854775807; omega)]
    have hw : wrapInt .i64 (boolInt neg + max pad.val (m : Int)) = -9223372036854775808 := by
      rw [hmax, herr.1]; decide
    exact (run _ hw).1 (by decide)
  · rw [if_neg herr]
    let count := max pad.val (m : Int)
    let size := boolInt neg + count
    have hsign : 0 ≤ boolInt neg ∧ boolInt neg ≤ 1 := by cases neg <;> decide
    have hcount := hc.1
    have hl : 0 ≤ size := by dsimp only [size, count]; omega
    have hhi : size ≤ 9223372036854775807 := by
      have hpad : pad.val ≤ 9223372036854775807 := pad.property.2
      cases h : neg
      · simpa only [size, count, h, boolInt, Bool.false_eq_true, ite_false, Int.zero_add] using
          Int.max_le.mpr ⟨hpad, (by omega : (m : Int) ≤ 9223372036854775807)⟩
      · have hp : pad.val ≠ 9223372036854775807 := fun he => herr ⟨h, he⟩
        simp only [size, count, h, boolInt, ite_true]
        omega
    have hw : wrapInt .i64 size = size := wrapInt_of_inRange _ _ ⟨by change -9223372036854775808 ≤ size; omega, hhi⟩
    have hnew := newBuffer_nonnegative size hl (by change size ≤ 18446744073709551615; omega)
    have hsize : size.toNat = (boolInt neg).toNat + count.toNat := by dsimp only [size, count]; omega
    obtain ⟨after, hr, hbytes⟩ := (run size hw).2 _ hnew hl hsize rfl
    refine ⟨after, hr, ?_⟩
    rw [hbytes]
    simpa only [show ¬ 36 < base by omega, decide_false] using
      writtenDigits_representation base n pad.val count neg hb (by omega) hn hneg hc

private theorem low_eq (n : Nat) : bigLowByte (n : Int) = n % 256 := rfl

private theorem shr_eq (n k : Nat) : bigOps.shiftRight (n : Int) k = (n / 2 ^ k : Nat) := by
  change (n : Int) / (2 : Int) ^ k = _
  rw [Int.natCast_ediv, Int.natCast_pow]
  rfl

private theorem binLoop4_big (fuel : Nat) (buf : Buffer) (n : Nat) (i : Int) :
    let (b, m, j) := binLoop4 (· % 256) (fun n k : Nat => n / 2 ^ k) fuel buf n i
    binLoop4 bigLowByte bigOps.shiftRight fuel buf (n : Int) i = (b, (m : Int), j) := by
  induction fuel generalizing buf n i with
  | zero => rfl
  | succ fuel ih =>
    rw [binLoop4, binLoop4]
    by_cases h : i < 4
    · simp only [h, ite_true]
    · simp only [h, ite_false, low_eq, shr_eq]
      exact ih _ _ _

private theorem binLoop1_big (neg : Bool) (fuel : Nat) (buf : Buffer) (n : Nat) (i : Int) :
    binLoop1 bigLowByte bigOps.shiftRight neg fuel buf (n : Int) i =
      binLoop1 (· % 256) (fun n k : Nat => n / 2 ^ k) neg fuel buf n i := by
  induction fuel generalizing buf n i with
  | zero => rfl
  | succ fuel ih =>
    rw [binLoop1, binLoop1]
    by_cases h : i ≤ boolInt neg
    · simp only [h, ite_true]
    · simp only [h, ite_false, low_eq, shr_eq]
      exact ih _ _ _

theorem bigBin_positive (n : Int) (pad : JInt64) (neg : Bool)
    (hrep : BigIntRepresentable n) (hn : 0 ≤ n) (hneg : neg = false ∨ 0 < n) :
    FormattingWriterResult (bigBin n pad neg) (if neg then -n else n) 2 pad.val neg := by
  have hm := bigRadix_count n pad 1 (by decide) hrep
  simp only [Nat.add_sub_cancel, Nat.div_one, Int.pow_one] at hm
  apply bigRadix_write _ n 2 pad neg (bigTopBit n) hm.1 hm.2 (by decide) (by decide) hn hneg
  intro size hw
  refine ⟨bin_negative _ _ _ _ _ _ _ hw, ?_⟩
  intro before hnew hsize hlen hb
  have hi := (JInt.wrap .i64 (boolInt neg + max pad.val (bigTopBit n : Int))).property.2
  change wrapInt .i64 (boolInt neg + max pad.val (bigTopBit n : Int)) ≤ IntTy.max .i64 at hi
  rw [hw] at hi
  have he : before = ⟨List.replicate size.toNat 0, [], []⟩ :=
    Except.ok.inj (hnew.symm.trans (newBuffer_nonnegative size hsize (Int.le_trans hi (by decide))))
  subst before
  refine ⟨_, bin_call _ _ _ _ _ _ _ _ hw hnew, ?_⟩
  have hcast : (n.toNat : Int) = n := Int.toNat_of_nonneg hn
  have hc := binLoop4_big (size.toNat / 4 + 1) ⟨List.replicate size.toNat 0, [], []⟩ n.toNat size
  rw [hcast] at hc
  have hf := binary_fill id (fun n : Nat => n % 256) (fun n k : Nat => n / 2 ^ k)
    (fun _ => Nat.mod_mod _ _)
    (fun n => Nat.mod_mod_of_dvd n (by decide : 2 ∣ 256))
    (fun _ => rfl) (fun _ => rfl) n.toNat size.toNat neg (by omega)
  dsimp only [id] at hf
  have hpad : size.toNat - (boolInt neg).toNat =
      (max pad.val (bigTopBit n : Int)).toNat := by omega
  rw [Int.toNat_of_nonneg hsize, hcast, hpad] at hf
  generalize binLoop4 (fun n : Nat => n % 256) (fun n k : Nat => n / 2 ^ k)
    (size.toNat / 4 + 1) ⟨List.replicate size.toNat 0, [], []⟩ n.toNat size = s at hc hf
  obtain ⟨b, m, j⟩ := s
  change binLoop4 bigLowByte bigOps.shiftRight _ _ n size = (b, (m : Int), j) at hc
  simp only [hc, binLoop1_big]
  exact hf

theorem bigOct_positive (n : Int) (pad : JInt64) (neg : Bool)
    (hrep : BigIntRepresentable n) (hn : 0 ≤ n) (hneg : neg = false ∨ 0 < n) :
    FormattingWriterResult (bigOct n pad neg) (if neg then -n else n) 8 pad.val neg := by
  let m := (bigTopBit n + 2) / 3
  have hm := bigRadix_count n pad 3 (by decide) hrep
  have hmi : ((bigTopBit n : Int) + 2) / 3 = (m : Int) := by
    dsimp only [m]
    rw [Int.natCast_ediv, Int.natCast_add]
    rfl
  apply bigRadix_write _ n 8 pad neg m hm.1 hm.2 (by decide) (by decide) hn hneg
  intro size hw
  have hs : wrapInt .i64 (boolInt neg + max pad.val (((bigTopBit n : Int) + 2) / 3)) = size := by
    rw [hmi]
    exact hw
  constructor
  · intro h
    rw [show bigOct n pad neg = .error (.inexactError IntTy.u64.name) from
      oct_error _ _ _ _ _ _ _ _ hs (newBuffer_negative size h)]
    trivial
  · intro before hnew hnsize hlen hb
    refine ⟨_, oct_success _ _ _ _ _ _ _ _ hs hnew, ?_⟩
    let count := (max pad.val (m : Int)).toNat
    have hcast : boolInt neg + (count : Int) = size := by
      have hneg0 : 0 ≤ boolInt neg := by cases neg <;> decide
      change size.toNat = (boolInt neg).toNat + count at hlen
      omega
    have hloop := octLoop_written id bigLowByte bigOps.shiftRight
      (fun y _ => by
        change (y % 256).toNat % (8 : Int).toNat = (y % 8).toNat
        rw [← Int.toNat_emod (Int.emod_nonneg y (by decide : (256 : Int) ≠ 0))
          (by decide : (0 : Int) ≤ 8), Int.emod_emod_of_dvd _ (by decide : (8 : Int) ∣ 256)])
      (fun _ _ => rfl)
      neg count (size.toNat + 1) n before [] (by omega) hn
      (by rw [List.append_nil, ← show size.toNat = (boolInt neg).toNat + count from hlen]; exact hb)
    rw [hcast, List.append_nil] at hloop
    exact minusSign_prefix _ _ _ hloop

theorem bigHex_positive (n : Int) (pad : JInt64) (neg : Bool)
    (hrep : BigIntRepresentable n) (hn : 0 ≤ n) (hneg : neg = false ∨ 0 < n) :
    FormattingWriterResult (bigHex n pad neg) (if neg then -n else n) 16 pad.val neg := by
  let m := (bigTopBit n + 3) / 4
  have hm := bigRadix_count n pad 4 (by decide) hrep
  have hmi : ((bigTopBit n : Int) + 3) / 4 = (m : Int) := by
    dsimp only [m]
    rw [Int.natCast_ediv, Int.natCast_add]
    rfl
  apply bigRadix_write _ n 16 pad neg m hm.1 hm.2 (by decide) (by decide) hn hneg
  intro size hw
  constructor
  · intro h
    rw [show bigHex n pad neg = .error (.inexactError IntTy.u64.name) from
      hex_call_error _ _ _ _ _ _ _ _ _ hmi hw (newBuffer_negative size h)]
    trivial
  · intro before hnew hnsize hlen hb
    exact ⟨_, hex_call_success _ _ _ _ _ _ _ _ _ hmi hw hnew,
      hex_output_written id bigLowByte bigOps.shiftRight
        (fun y _ => by
          change (y % 256).toNat % 256 = (y % 256).toNat
          exact Nat.mod_eq_of_lt (by have := Int.emod_lt_of_pos y (by decide : (0 : Int) < 256); omega))
        (fun _ _ => rfl) n before _ size neg hn hnsize hlen hb⟩

end JuliaLean.Proofs.base.intfuncs.holdRestated
