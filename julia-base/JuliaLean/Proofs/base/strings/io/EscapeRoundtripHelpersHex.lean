import JuliaLean.Proofs.base.strings.io.escapeRoundTrip
import JuliaLean.Proofs.base.intfuncs

namespace JuliaLean.Proofs.base.strings.io.EscapeRoundtrip

open JuliaLean JuliaLean.base JuliaLean.base.intfuncs JuliaLean.base.show JuliaLean.base.strings.io
open JuliaLean.Proofs.base.intfuncs
open JuliaLean.Derived.Topic4.Group12.FormatWork (writtenDigits asciiDigit newBuffer_nonnegative)
open JuliaLean.Derived.Topic4.Group12.NativeFormatWork
  (native_power_count native_lowByte_mod unsigned_nonnegative)
open JuliaLean.Derived.Topic4.Group12.HexFormatWork (hexOutput hex_call_success hex_output_written)
open JuliaLean.Show.EscRT (hexDs nibbles_lt nibbles_le hexDs_length hexStr_eq)
open JuliaLean.Derived.Topic4.Group12.PositiveCountWork (unsignedAbs_value)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem intMax (a b : Nat) : max (a : Int) (b : Int) = (max a b : Nat) := by
  by_cases h : a ≤ b
  · rw [Int.max_eq_right (by omega), Nat.max_eq_right h]
  · rw [Int.max_eq_left (by omega), Nat.max_eq_left (by omega)]

private theorem hexDigitMap (d : Nat) (hd : d < 16) :
    (asciiDigit false d).toUInt8 = JuliaLean.Show.hexDigit d := by
  have h : ∀ k : Fin 16, (asciiDigit false k.val).toUInt8 = JuliaLean.Show.hexDigit k.val := by decide
  exact h ⟨d, hd⟩

private theorem hexDsAppend (n k : Nat) :
    hexDs n (k + 1) = hexDs (n / 16) k ++ [n % 16] := by
  induction k with
  | zero => simp [hexDs]
  | succ k ih =>
    rw [JuliaLean.Show.EscRT.hexDs_succ, ih, JuliaLean.Show.EscRT.hexDs_succ]
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    rfl

private theorem mapWrittenHex (n k : Nat) :
    (writtenDigits 16 false k n).map UInt8.ofNat = (hexDs n k).map JuliaLean.Show.hexDigit := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [writtenDigits, hexDsAppend, List.map_append, List.map_append]
    have hv : (↑n : Int) / 16 = (n / 16 : Nat) := (Int.natCast_ediv n 16).symm
    have hm : ((↑n : Int) % 16).toNat = n % 16 := by
      change ((↑n : Int) % (↑(16 : Nat) : Int)).toNat = n % 16
      rw [← Int.natCast_emod n 16, Int.toNat_natCast]
    simp only [List.map_cons, List.map_nil, hv, hm, ih,
      hexDigitMap _ (Nat.mod_lt _ (by decide))]

private theorem hexWidth (n pad count : Nat) (hn : n < 16 ^ 16)
    (h : DigitCount n 16 pad count) : count = max pad (JuliaLean.Show.nibbles 16 n) := by
  have hs := h.2.2
  rw [if_pos (by decide : (0 : Int) < 16)] at hs
  have hp : pad ≤ count := by have := h.2.1; omega
  by_cases hz : n = 0
  · subst n
    have hc := hs.1 rfl
    have hmax : max (pad : Int) 0 = pad := Int.max_eq_left (by omega)
    rw [hmax] at hc
    have he : count = pad := by omega
    simp [he, JuliaLean.Show.nibbles]
  · let w := JuliaLean.Show.nibbles 16 n
    have hh := hs.2 (by omega : (n : Int) ≠ 0)
    have hlen : (n : Int) < (16 : Int) ^ count := by
      simpa only [Int.natAbs_natCast, Int.toNat_natCast] using hh.2.1
    have hv : n < (16 : Nat) ^ count := by exact_mod_cast hlen
    have hwc : w ≤ count := nibbles_le 16 n count hv
    apply Nat.le_antisymm _ (Nat.max_le.mpr ⟨hp, hwc⟩)
    by_cases hpad : count ≤ pad
    · exact Nat.le_trans hpad (Nat.le_max_left _ _)
    · have hlow := hh.2.2 (by omega : (pad : Int) < count)
      simp only [Int.natAbs_natCast, Int.toNat_natCast] at hlow
      have hlow' : 16 ^ (count - 1) ≤ n := by exact_mod_cast hlow
      have hw := nibbles_lt 16 n hn
      have hcw : count ≤ w := by
        apply Nat.le_of_not_gt
        intro bad
        have hpow : 16 ^ w ≤ (16 : Nat) ^ (count - 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.not_lt_of_ge (Nat.le_trans hpow hlow') hw
      exact Nat.le_trans hcw (Nat.le_max_right _ _)

open JuliaLean.Proofs.base.int in
private theorem shiftEight {t : IntTy} (ht : t.signed = false) (x : JInt t) :
    (int.lshr_int x (int.lit .i64 8)).val = x.val / 256 := by
  have h := pattern_lshr_int x (int.lit .i64 8)
  rw [pattern_of_unsigned ht, pattern_of_unsigned ht,
    show pattern (int.lit .i64 8) = 8 from rfl] at h
  have hx := unsigned_nonnegative ht x
  have hy := unsigned_nonnegative ht (int.lshr_int x (int.lit .i64 8))
  have he := congrArg (fun n : Nat => (n : Int)) h
  change (int.lshr_int x (int.lit .i64 8)).val = x.val / (↑(2 : Nat) : Int) ^ 8
  simpa only [Int.natCast_ediv, Int.natCast_pow, Int.toNat_of_nonneg hx,
    Int.toNat_of_nonneg hy] using he

private theorem wrapSmall (n : Nat) (h : n ≤ 128) : wrapInt .i64 n = n := by
  apply wrapInt_of_inRange
  change -9223372036854775808 ≤ (n : Int) ∧ (n : Int) ≤ 9223372036854775807
  omega

private theorem newBufferSmall (n : Nat) (h : n ≤ 128) :
    newBuffer (n : Int) = .ok ⟨List.replicate n 0, [], []⟩ := by
  apply newBuffer_nonnegative _ (Int.natCast_nonneg _)
  change (n : Int) ≤ 18446744073709551615
  omega

private theorem hexResult {t : IntTy} (number : JInt t) (pad n : Nat)
    (ht : t.signed = false) (hn : number.val = n) (hpad : pad ≤ 8)
    (hsize : n < 16 ^ 16) :
    ∃ b, formatHex number (JInt.wrap .i64 pad) false = .ok b ∧
      b.bytes.map UInt8.ofNat = JuliaLean.Show.hexStr n pad := by
  let k := (topBit number + 3) / 4
  let width := max pad k
  have hk : ((topBit number : Int) + 3) / 4 = (k : Int) := by
    dsimp only [k]; rw [Int.natCast_ediv, Int.natCast_add]; rfl
  obtain ⟨hbound, hdigits⟩ := native_power_count ht number (pad : Int) 4 (by decide)
  have he : (topBit number + 4 - 1) / 4 = k := by dsimp only [k]; omega
  change (topBit number + 4 - 1) / 4 ≤ 128 at hbound
  rw [he] at hdigits hbound
  rw [hn] at hdigits
  have hw : DigitCount (n : Int) 16 pad width := by
    have hd : (2 : Int) ^ 4 = 16 := by decide
    simpa only [width, intMax, hd] using hdigits
  have hw' := hexWidth n pad width hsize hw
  have hp : pad ≤ 128 := Nat.le_trans hpad (by decide)
  have hv : (JInt.wrap .i64 (pad : Int)).val = pad := wrapSmall pad hp
  have hlen : width ≤ 128 := Nat.max_le.mpr ⟨hp, hbound⟩
  have hwrap : wrapInt .i64 (boolInt false + max (JInt.wrap .i64 (pad : Int)).val
      (((topBit number : Int) + 3) / 4)) = (width : Int) := by
    rw [hv, hk, intMax]
    rw [show boolInt false = 0 from rfl, Int.zero_add]
    exact wrapSmall width hlen
  let low := fun x : JInt t => (JuliaLean.base.int.remT .u8 x).val.toNat
  let shr := fun (x : JInt t) (k : Nat) => JuliaLean.base.int.lshr_int x (JuliaLean.base.int.lit .i64 k)
  let init : Buffer := ⟨List.replicate width 0, [], []⟩
  have hnew : newBuffer (width : Int) = .ok init := newBufferSmall width hlen
  refine ⟨hexOutput low shr number false width init, ?_, ?_⟩
  · exact hex_call_success topBit low shr number _ false _ _ init hk hwrap hnew
  · have ho := hex_output_written (fun x : JInt t => x.val) low shr
        (fun x _ => native_lowByte_mod x 8 (by decide))
        (fun x _ => shiftEight ht x)
        number init width width false (unsigned_nonnegative ht number) (Int.natCast_nonneg _)
        (by rw [show boolInt false = 0 from rfl, Int.toNat_zero, Nat.zero_add, Int.toNat_natCast])
        (by simp only [init, Int.toNat_natCast])
    rw [ho, hn]
    simp only [if_false, Bool.false_eq_true, List.nil_append, mapWrittenHex, hw', hexStr_eq]

private theorem unsignedFormat {t : IntTy} (x : JInt t) (ht : t.signed = false)
    (p : Nat) (hp : p ≤ 8) :
    JuliaLean.base.intfuncs.stringBits exactDigitCallees x (JInt.wrap .i64 16) (JInt.wrap .i64 p) =
      formatHex (JuliaLean.base.int.unsigned (JuliaLean.base.int.abs x)) (JInt.wrap .i64 p) false := by
  have hx : 0 ≤ x.val := unsigned_nonnegative ht x
  have hv : (JInt.wrap .i64 (p : Int)).val = p :=
    wrapInt_of_inRange .i64 _ (by
      change -9223372036854775808 ≤ (p : Int) ∧ (p : Int) ≤ 9223372036854775807; omega)
  have clamp : min (max (p : Int) (IntTy.min .i64)) (IntTy.max .i64) = p := by
    change min (max (p : Int) (-9223372036854775808)) 9223372036854775807 = p
    rw [Int.max_eq_left (by omega), Int.min_eq_left (by omega)]
  simp only [JuliaLean.base.intfuncs.stringBits, string_Integer, splitSign_Integer,
    show (JInt.wrap .i64 16).val = 16 from rfl, hv, clamp, show (16 : Int) ≠ 2 by decide,
    show (16 : Int) ≠ 8 by decide, show (16 : Int) ≠ 10 by decide, if_false, if_true,
    decide_eq_false (Int.not_lt.mpr hx)]
  rfl

open JuliaLean.base in
theorem nativeHex {E : Type} {t : IntTy} (x : JInt t) (n p : Nat) (ht : t.signed = false)
    (hn : x.val = n) (hp : p ≤ 8) (hsize : n < 16 ^ 16) :
    (show.stringBits exactDigitCallees x (JInt.wrap .i64 16) (JInt.wrap .i64 p) :
      BufferShowM (StrIOError E) Bytes) = pure (JuliaLean.Show.hexStr n p) := by
  have huv := unsignedAbs_value x
  have hx : (int.unsigned (int.abs x)).val = n := by
    rw [huv, hn, Int.natAbs_natCast]
  have hunsigned : t.toUnsigned.signed = false := by cases t <;> rfl
  obtain ⟨b, hrun, hb⟩ := hexResult (int.unsigned (int.abs x)) p n hunsigned hx hp hsize
  simp only [show.stringBits, unsignedFormat x ht p hp, hrun, ofJl, pure_bind, hb]

end JuliaLean.Proofs.base.strings.io.EscapeRoundtrip
