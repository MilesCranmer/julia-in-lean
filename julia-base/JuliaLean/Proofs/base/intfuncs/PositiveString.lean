import JuliaLean.Proofs.base.intfuncs.DecimalNumeral
import JuliaLean.Proofs.base.intfuncs.BigRadixFormatting

namespace JuliaLean.Proofs.base.intfuncs.holdRestated

open JuliaLean JuliaLean.base.intfuncs
open JuliaLean.Derived.Topic4.Group12.FormatWork

private theorem decodeStep_mul_add (base seed : Int) (ch : Nat) (hb : 0 < base)
    (d : Int) (h : decodeStep base seed ch = some d) :
    d + 1 ≤ (seed + 1) * base := by
  unfold decodeStep at h
  cases hv : digitValue base ch with
  | none => simp [hv] at h
  | some v =>
    simp only [hv, Bind.bind, Option.bind, Int.natAbs_of_nonneg (Int.le_of_lt hb)] at h
    split at h
    · rename_i hr
      rw [← Option.some.inj h, Int.add_mul, Int.one_mul]
      omega
    · cases h

private theorem decodeFold_bound (base : Int) (hb : 0 < base) (payload : List Nat) (seed v : Int)
    (h : payload.foldlM (decodeStep base) seed = some v) :
    v + 1 ≤ (seed + 1) * base ^ payload.length := by
  induction payload generalizing seed with
  | nil =>
    have he : some seed = some v := h
    rw [← Option.some.inj he]
    simp only [List.length_nil, Int.pow_zero, Int.mul_one, Int.le_refl]
  | cons ch tail ih =>
    rw [List.foldlM_cons] at h
    cases hs : decodeStep base seed ch with
    | none => simp [hs, Bind.bind, Option.bind] at h
    | some d =>
      rw [hs] at h
      have he := ih d h
      have hl := Int.mul_le_mul_of_nonneg_right (decodeStep_mul_add base seed ch hb d hs)
        (Int.le_of_lt (Int.pow_pos hb : 0 < base ^ tail.length))
      rw [Int.mul_assoc, Int.mul_comm base, ← Int.pow_succ] at hl
      exact Int.le_trans he hl

private theorem signedWriter_of_numeral (call : Jl Buffer) (base value : Int) (pad : JInt64) (neg : Bool)
    (hb : 2 ≤ base) (hb62 : base ≤ 62) (hx : 0 ≤ value) (hneg : neg = false ∨ 0 < value)
    (h : approvedLayer6.WriterNumeral call value base pad.val neg) :
    FormattingWriterResult call (if neg then -value else value) base pad.val neg := by
  unfold approvedLayer6.WriterNumeral at h
  unfold FormattingWriterResult
  by_cases herr : neg = true ∧ pad.val = IntTy.max .i64
  · rwa [if_pos herr] at h ⊢
  · rw [if_neg herr] at h ⊢
    obtain ⟨out, payload, hrun, hbytes, hd, hcount⟩ := h
    have hb0 : 0 < base := by omega
    have hp : (max 0 pad.val).toNat ≤ payload.length := by
      have h := hcount.2.1
      omega
    have hlead : (max 0 pad.val).toNat < payload.length → payload.head? ≠ some 48 := by
      intro hlen hhead
      cases payload with
      | nil => cases hhead
      | cons ch tail =>
        have he : ch = 48 := Option.some.inj hhead
        subst ch
        change (48 :: tail).foldlM (decodeStep base) 0 = some value at hd
        have h0 : decodeStep base 0 48 = some 0 := by
          simpa only [asciiDigit, show (0 : Nat) < 10 by decide, ite_true, Nat.add_zero,
            Int.zero_mul, Int.zero_add, Int.natCast_zero] using
            decodeStep_ascii base 0 0 hb hb62 (by omega)
        rw [List.foldlM_cons, h0] at hd
        have hupper := decodeFold_bound base hb0 tail 0 value hd
        simp only [Int.zero_add, Int.one_mul] at hupper
        have hspec := hcount.2.2
        rw [if_pos hb0] at hspec
        have hlen' : pad.val < ((48 :: tail).length : Int) := by omega
        have hv : value ≠ 0 := by
          intro hv
          have h := hspec.1 hv
          omega
        have hv' := (hspec.2 hv).2.2 hlen'
        simp only [Int.natAbs_of_nonneg hx, List.length_cons, Int.toNat_natCast,
          Nat.add_sub_cancel] at hv'
        omega
    have hunsigned : decodeNumeral base payload = some value := by
      cases payload with
      | nil => exact hd
      | cons ch tail =>
        by_cases hh : ch = 45
        · subst ch
          change (45 :: tail).foldlM (decodeStep base) 0 = some value at hd
          simp [List.foldlM_cons, decodeStep, digitValue, Bind.bind, Option.bind] at hd
        · unfold decodeNumeral
          split
          · rename_i _ _ heq
            exact False.elim (hh (List.cons.inj heq).1)
          · exact hd
    refine ⟨out, hrun, ?_⟩
    rw [hbytes]
    unfold StringRepresentation
    have habs := Int.natAbs_of_nonneg (Int.le_of_lt hb0)
    have habounds : 2 ≤ base.natAbs ∧ base.natAbs ≤ 62 := by omega
    cases neg with
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.nil_append, hb0, show ¬ value < 0 by omega,
        and_false, Nat.zero_add, List.drop_zero]
      exact ⟨habounds.1, habounds.2, hunsigned, hp, hlead⟩
    | true =>
      have hv : 0 < value := hneg.resolve_left (by decide)
      simp only [ite_true, List.singleton_append, hb0, show -value < 0 by omega,
        and_self, decodeNumeral, hd, Option.map_some, List.length_cons,
        List.drop_succ_cons, List.drop_zero]
      exact ⟨habounds.1, habounds.2, rfl, by omega, fun hl => hlead (by omega)⟩

private abbrev lowByte {t : IntTy} (x : JInt t) : Nat := (JuliaLean.base.int.remT .u8 x).val.toNat
private abbrev logicalShift {t : IntTy} (x : JInt t) (n : Nat) : JInt t :=
  JuliaLean.base.int.lshr_int x (JuliaLean.base.int.lit .i64 n)
private abbrev signedShift {t : IntTy} (x : JInt t) (n : Nat) : JInt t :=
  JuliaLean.base.int.lshr_Int x (JuliaLean.base.int.lit .i64 n)

open JuliaLean.Proofs.base.int in
private theorem logicalShift_eq_signedShift {t : IntTy} (x : JInt t) (n : Nat) (h : n ≤ 8) :
    logicalShift x n = signedShift x n := by
  let y := JuliaLean.base.int.lit .i64 n
  have hy : y.val = n := lit_of_fits (show fits .i64 (n : Int) from
    ⟨by change -9223372036854775808 ≤ (n : Int); omega,
      by change (n : Int) ≤ 9223372036854775807; omega⟩)
  have h0 : 0 ≤ y.val := by rw [hy]; omega
  apply Subtype.ext
  change (JuliaLean.base.int.lshr_int x y).val = (JuliaLean.base.int.lshr_Int x y).val
  rw [lshr_int_val, (shiftIntCount_proven t x y).2.2, if_pos h0, pattern_of_nonneg y h0]

set_option maxRecDepth 8192

private theorem nativeBin_model {t : IntTy} (x : JInt t) (pad : JInt64) (neg : Bool) :
    formatBin x pad neg = approvedLayer6.Concrete.binBits x pad neg := by
  have hfour (fuel : Nat) (buf : Buffer) (y : JInt t) (i : Int) :
      binLoop4 lowByte logicalShift fuel buf y i = binLoop4 lowByte signedShift fuel buf y i := by
    induction fuel generalizing buf y i with
    | zero => simp only [binLoop4.eq_1]
    | succ fuel ih =>
      rw [binLoop4, binLoop4]
      split <;> simp only [logicalShift_eq_signedShift _ 4 (by decide), ih]
  have hone (fuel : Nat) (buf : Buffer) (y : JInt t) (i : Int) :
      binLoop1 lowByte logicalShift neg fuel buf y i = binLoop1 lowByte signedShift neg fuel buf y i := by
    induction fuel generalizing buf y i with
    | zero => simp only [binLoop1.eq_1]
    | succ fuel ih =>
      rw [binLoop1, binLoop1]
      split <;> simp only [logicalShift_eq_signedShift _ 1 (by decide), ih]
  simp only [formatBin, approvedLayer6.Concrete.binBits, bin, topBit, hfour, hone]

private theorem nativeOct_model {t : IntTy} (x : JInt t) (pad : JInt64) (neg : Bool) :
    formatOct x pad neg = approvedLayer6.Concrete.octBits x pad neg := by
  have h (fuel : Nat) (buf : Buffer) (y : JInt t) (i : Int) :
      octLoop lowByte logicalShift neg fuel buf y i = octLoop lowByte signedShift neg fuel buf y i := by
    induction fuel generalizing buf y i with
    | zero => simp only [octLoop.eq_1]
    | succ fuel ih =>
      rw [octLoop, octLoop]
      split <;> simp only [logicalShift_eq_signedShift _ 3 (by decide), ih]
  simp only [formatOct, approvedLayer6.Concrete.octBits, oct, topBit, h]

private theorem nativeHex_model {t : IntTy} (x : JInt t) (pad : JInt64) (neg : Bool) :
    formatHex x pad neg = approvedLayer6.Concrete.hexBits x pad neg := by
  have h (fuel : Nat) (buf : Buffer) (y : JInt t) (i : Int) :
      hexLoop lowByte logicalShift fuel buf y i = hexLoop lowByte signedShift fuel buf y i := by
    induction fuel generalizing buf y i with
    | zero => simp only [hexLoop.eq_1]
    | succ fuel ih =>
      rw [hexLoop, hexLoop]
      split <;> simp only [logicalShift_eq_signedShift _ 8 (by decide), ih]
  simp only [formatHex, approvedLayer6.Concrete.hexBits, hex, topBit, h]

private theorem clampPad_val (pad : Int) :
    (JuliaLean.base.int.lit .i64 (min (max pad (IntTy.min .i64)) (IntTy.max .i64))).val =
      min (max pad (IntTy.min .i64)) (IntTy.max .i64) := by
  apply JuliaLean.Proofs.base.int.lit_of_fits
  exact ⟨Int.le_min.mpr ⟨Int.le_max_right _ _, by decide⟩, Int.min_le_right _ _⟩

private theorem signedMagnitude_laws (n : Int) :
    (decide (n < 0) = false ∨ 0 < (n.natAbs : Int)) ∧
    (if decide (n < 0) then -(n.natAbs : Int) else (n.natAbs : Int)) = n := by
  by_cases h : n < 0
  · have hv : ((-n).natAbs : Int) = -n := Int.natAbs_of_nonneg (by omega)
    rw [Int.natAbs_neg] at hv
    rw [show decide (n < 0) = true from decide_eq_true h, if_pos rfl]
    exact ⟨Or.inr (by rw [hv]; omega), by rw [hv, Int.neg_neg]⟩
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, true_or, true_and]
    exact Int.natAbs_of_nonneg (by omega)

open JuliaLean.Derived.Topic4.Group12.PositiveCountWork (unsignedAbs_value) in
open JuliaLean.Derived.Topic4.Group12.BinaryFormatWork (bin_numeral) in
open JuliaLean.Derived.Topic4.Group12.HexFormatWork (native_hex_writer) in
private theorem nativeString_writer {t b p : IntTy} (n : JInt t) (base : JInt b) (pad : JInt p)
    (hb : 2 ≤ base.val) (hmax : base.val ≤ 62) :
    FormattingWriterResult (stringBits digitCallees n base pad) n.val base.val
      (min (max pad.val (IntTy.min .i64)) (IntTy.max .i64)) (decide (n.val < 0)) := by
  let neg := decide (n.val < 0)
  let x := unsignedAbs n
  let P := JuliaLean.base.int.lit .i64 (min (max pad.val (IntTy.min .i64)) (IntTy.max .i64))
  have hp : P.val = _ := clampPad_val pad.val
  have hx : x.val = (n.val.natAbs : Int) := unsignedAbs_value n
  have hu : t.toUnsigned.signed = false := by cases t <;> decide
  have hnonneg := JuliaLean.Proofs.base.int.nonneg_of_unsigned hu x
  have hm := signedMagnitude_laws n.val
  rw [← hx] at hm
  change FormattingWriterResult (stringBits digitCallees n base pad) n.val base.val _ neg
  rw [← hp, ← hm.2]
  change FormattingWriterResult (stringBits digitCallees n base pad)
    (if neg then -x.val else x.val) base.val P.val neg
  unfold stringBits string_Integer
  simp only [splitSign_Integer, show 0 < base.val by omega, ite_true]
  by_cases h₂ : base.val = 2
  · simp only [h₂, ite_true]
    exact signedWriter_of_numeral (formatBin x P neg) 2 x.val P neg (by decide) (by decide) hnonneg hm.1
      (by rw [nativeBin_model]; exact bin_numeral hu x P neg)
  · by_cases h₈ : base.val = 8
    · simp only [h₂, h₈, ite_false, ite_true]
      exact signedWriter_of_numeral (formatOct x P neg) 8 x.val P neg (by decide) (by decide) hnonneg hm.1
        (by rw [nativeOct_model]; exact JuliaLean.Derived.Topic4.Group12.NativeFormatWork.oct_numeral hu x P neg)
    · by_cases h₁₀ : base.val = 10
      · simp only [h₂, h₈, h₁₀, ite_false, ite_true]
        exact nativeDecimal_positive x P neg hu hm.1
      · by_cases h₁₆ : base.val = 16
        · simp only [h₂, h₈, h₁₀, h₁₆, ite_false, ite_true]
          exact signedWriter_of_numeral (formatHex x P neg) 16 x.val P neg (by decide) (by decide) hnonneg hm.1
            (by rw [nativeHex_model]; exact native_hex_writer _ x P neg hu)
        · simpa only [h₂, h₈, h₁₀, h₁₆, ite_false] using
            formatBase_positive digitCallees x base P neg hb hmax hnonneg hm.1

open approvedLayer3.Concrete (bigString bigBin bigOct bigHex bigDec bigBase) in
private theorem bigString_writer (decimal : Int → Jl JInt64) (n base pad : Int)
    (hrep : BigIntRepresentable n) (hb : 2 ≤ base) (hmax : base ≤ 62) :
    FormattingWriterResult (bigString decimal n base pad) n base
      (min (max pad (IntTy.min .i64)) (IntTy.max .i64)) (decide (n < 0)) := by
  let neg := decide (n < 0)
  let x : Int := n.natAbs
  let P := JuliaLean.base.int.lit .i64 (min (max pad (IntTy.min .i64)) (IntTy.max .i64))
  have hp : P.val = _ := clampPad_val pad
  have hm := signedMagnitude_laws n
  have hx : 0 ≤ x := Int.natCast_nonneg _
  have hrepx : BigIntRepresentable x := by
    unfold BigIntRepresentable at hrep ⊢
    simpa only [x, Int.natAbs_natCast] using hrep
  change FormattingWriterResult (bigString decimal n base pad) n base _ neg
  rw [← hp]
  have h : FormattingWriterResult (bigString decimal n base pad)
      (if neg then -x else x) base P.val neg := by
    unfold bigString string_Integer
    simp only [id, splitSign_Integer, bigOps, show 0 < base by omega, ite_true]
    by_cases h₂ : base = 2
    · simpa only [h₂, ite_true] using bigBin_positive x P neg hrepx hx hm.1
    · by_cases h₈ : base = 8
      · simpa only [h₈, show (8 : Int) ≠ 2 by decide, ite_false, ite_true] using
          bigOct_positive x P neg hrepx hx hm.1
      · by_cases h₁₀ : base = 10
        · simpa only [h₁₀, show (10 : Int) ≠ 2 by decide, show (10 : Int) ≠ 8 by decide,
            ite_false, ite_true] using bigDecimal_positive decimal x P neg hrepx hx hm.1
        · by_cases h₁₆ : base = 16
          · simpa only [h₁₆, show (16 : Int) ≠ 2 by decide, show (16 : Int) ≠ 8 by decide,
              show (16 : Int) ≠ 10 by decide, ite_false, ite_true] using bigHex_positive x P neg hrepx hx hm.1
          · simpa only [h₂, h₈, h₁₀, h₁₆, ite_false] using bigBase_positive decimal x base P neg hrepx hb hmax hx hm.1
  exact hm.2 ▸ h

theorem stringRoundtrip_proven : StringRoundtrip := by
  constructor
  · intro t b p n base pad hb hmax
    simpa only [FormattingWriterResult, decide_eq_true_eq] using nativeString_writer n base pad hb hmax
  · intro decimal n base pad hrep hb hmax
    simpa only [FormattingWriterResult, decide_eq_true_eq] using bigString_writer decimal n base pad hrep hb hmax

end JuliaLean.Proofs.base.intfuncs.holdRestated
