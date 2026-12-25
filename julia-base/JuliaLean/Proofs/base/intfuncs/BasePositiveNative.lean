import JuliaLean.Proofs.base.intfuncs.PositiveDigitArithmetic
import JuliaLean.Proofs.base.intfuncs.BasePositiveBig

namespace JuliaLean.Proofs.base.intfuncs.holdRestated

open JuliaLean JuliaLean.base.intfuncs
open JuliaLean.Derived.Topic4.Group12.FormatWork
open JuliaLean.Derived.Topic4.Group12.PositiveCountWork (native_of_positive_count pow_mono)
open JuliaLean.Proofs.base.int (lit_of_fits)

theorem nativeCount_bound {t : IntTy} (x : JInt t) (base : Int) (pad count : JInt64)
    (hb : 2 ≤ base) (hcount : DigitCount x.val base pad.val count.val) :
    count.val ≤ max pad.val 128 := by
  have hcount := hcount.2.2
  rw [if_pos (show 0 < base by omega)] at hcount
  by_cases hz : x.val = 0
  · have he := hcount.1 hz
    omega
  · by_cases hc : count.val ≤ max pad.val 128
    · exact hc
    exfalso
    have hl : 128 ≤ count.val.toNat - 1 := by omega
    have hpow : (2 : Int) ^ 128 ≤ base ^ 128 := by
      have hbase : 2 ≤ base.toNat := by omega
      have hcast : (base.toNat : Int) = base := Int.toNat_of_nonneg (by omega)
      have he := Int.ofNat_le.mpr (Nat.pow_le_pow_left hbase 128)
      simpa only [Int.natCast_pow, hcast, show ((2 : Nat) : Int) = 2 from rfl] using he
    have hlt : (x.val.natAbs : Int) < (2 : Int) ^ 128 := by
      have hmin : -((2 : Int) ^ 128) < t.min := by cases t <;> decide
      have hmax : t.max < (2 : Int) ^ 128 := by cases t <;> decide
      have hx := x.property
      omega
    have h := (hcount.2 hz).2.2 (by omega)
    exact (Int.not_lt_of_ge (Int.le_trans hpow (Int.le_trans (pow_mono (by omega) hl) h))) hlt

set_option maxRecDepth 8192 in
theorem formatBase_positive (c : DigitCallees) {t b : IntTy}
    (x : JInt t) (base : JInt b) (pad : JInt64) (neg : Bool)
    (hb : 2 ≤ base.val) (hb62 : base.val ≤ 62) (hx : 0 ≤ x.val)
    (hneg : neg = false ∨ 0 < x.val) :
    FormattingWriterResult (formatBase c base x pad neg)
      (if neg then -x.val else x.val) base.val pad.val neg := by
  let B := JuliaLean.base.int.remT .i64 base
  have hB : B.val = base.val := by
    change (JuliaLean.base.int.remT .i64 base).val = base.val
    rw [JuliaLean.Proofs.base.int.remT_val, wrapInt_of_inRange]
    change (-9223372036854775808 : Int) ≤ base.val ∧ base.val ≤ 9223372036854775807
    omega
  have habs : (bitsOps b).value ((bitsOps b).abs base) = (bitsOps b).value base := by
    change (JuliaLean.base.int.abs base).val = base.val
    rw [JuliaLean.Proofs.base.int.abs_val]
    have hm : b.min ≤ 0 := by cases b <;> decide
    rw [if_neg (show ¬ (b.signed = true ∧ base.val = b.min) by omega)]
    exact Int.natAbs_of_nonneg (by omega)
  obtain ⟨raw, hraw, hspec⟩ := positiveNative_count x B (by rwa [hB]) (by rwa [hB])
  obtain ⟨hrun, hcount⟩ := native_of_positive_count c x B pad raw (by rw [hB]; omega) hraw hspec
  let count := JuliaLean.base.int.lit .i64 (max pad.val raw.val)
  have hv : count.val = max pad.val raw.val := lit_of_fits
    ⟨Int.le_trans (by decide) (Int.le_trans hspec.1 (Int.le_max_right _ _)),
      Int.max_le.mpr ⟨pad.property.2, raw.property.2⟩⟩
  have hcount' : DigitCount x.val base.val pad.val count.val := by rw [hv, ← hB]; exact hcount
  have hcall : (do pure (JuliaLean.base.int.lit .i64 (← ndigitsBits c x B pad))) = .ok count := by
    simp only [hrun, Bind.bind, Except.bind, Pure.pure, Except.pure, count]
  have hpad := pad.property.2
  have hmax := count.property.2
  change pad.val ≤ 9223372036854775807 at hpad
  change count.val ≤ 9223372036854775807 at hmax
  unfold FormattingWriterResult formatBase
  by_cases hp : neg = true ∧ pad.val = IntTy.max .i64
  · rw [if_pos hp]
    have hc : count.val = IntTy.max .i64 := by
      have h := hcount'.2.1
      have hp' : pad.val = 9223372036854775807 := hp.2
      change count.val = 9223372036854775807
      omega
    have hw : wrapInt .i64 (boolInt neg + count.val) = -9223372036854775808 := by
      rw [hp.1, hc]
      decide
    unfold baseString
    rw [if_neg (not_not_intro (show (bitsOps t).value x ≥ 0 ∨ (bitsOps b).value base < 0 from .inl hx)),
      if_neg (not_not_intro (show 2 ≤ (bitsOps b).value ((bitsOps b).abs base) ∧
        (bitsOps b).value ((bitsOps b).abs base) ≤ 62 by rw [habs]; exact ⟨hb, hb62⟩))]
    have hrun' : ndigitsBits c x (JuliaLean.base.int.remT .i64 base) pad =
        .ok (max pad.val raw.val) := hrun
    simp only [hrun', Bind.bind, Except.bind, Pure.pure, Except.pure, show
      wrapInt .i64 (boolInt neg + (JuliaLean.base.int.lit .i64 (max pad.val raw.val)).val) =
        -9223372036854775808 from hw, newBuffer_negative (-9223372036854775808) (by decide),
      inexactError]
  · rw [if_neg hp]
    have halloc : boolInt neg + count.val ≤ IntTy.max .i64 := by
      cases h : neg
      · simpa only [boolInt, h, Bool.false_eq_true, ite_false, Int.zero_add,
          show IntTy.max .i64 = 9223372036854775807 from rfl] using hmax
      · have hh := nativeCount_bound x base.val pad count hb hcount'
        have hpad' : pad.val < 9223372036854775807 := by
          by_cases he : pad.val = 9223372036854775807
          · exact False.elim (hp ⟨h, he⟩)
          · omega
        simpa only [boolInt, h, ite_true, show IntTy.max .i64 = 9223372036854775807 from rfl] using
          (show (1 : Int) + count.val ≤ 9223372036854775807 by omega)
    exact baseString_positive_success (bitsOps t) (bitsOps b) (JuliaLean.base.int.remT .i64)
      _ _ _ _ _ base x pad count neg hb hb62 hx habs hB hneg hcall hcount' halloc
      (fun y hy => by
        change 0 ≤ y.val at hy
        change (if base.val = 0 then Except.error JlError.divideError else
          Except.ok (y.val.tmod base.val)) = Except.ok (y.val % base.val)
        simp only [show base.val ≠ 0 by omega, ite_false, Int.tmod_eq_emod_of_nonneg hy,
          Pure.pure, Except.pure])
      (fun y hy => by
        change 0 ≤ y.val at hy
        have hbase : 0 < base.val := by omega
        have hnonneg := Int.ediv_nonneg hy (Int.le_of_lt hbase)
        have hle := Int.ediv_le_self base.val hy
        have hmin : t.min ≤ 0 := by cases t <;> decide
        have hfits : fits t (y.val / base.val) :=
          ⟨Int.le_trans hmin hnonneg, Int.le_trans hle y.property.2⟩
        refine ⟨JuliaLean.base.int.lit t (y.val / base.val), ?_, lit_of_fits hfits⟩
        change (if base.val = 0 then Except.error JlError.divideError else
          Except.ok (JuliaLean.base.int.lit t (y.val.tdiv base.val))) = _
        simp only [Int.ne_of_gt hbase, ite_false, Int.tdiv_eq_ediv_of_nonneg hy])

theorem baseStringPositive_proven : BaseStringPositive :=
  ⟨fun c _ _ _ n base pad neg hb hmax hx hneg => formatBase_positive c n base pad neg hb hmax hx hneg,
    baseStringPositive_big_of_count
      (fun x b => if b = 0 then .error .divideError else pure (x % b))
      (fun x b => if b = 0 then .error .divideError else pure (-(x / (-b))))⟩

open approvedLayer3.Concrete (bigBase bigNdigits bigFldmod bigCeiling) in
theorem bigBase_positive (decimal : Int → Jl JInt64) (n base : Int) (pad : JInt64) (neg : Bool)
    (hn : BigIntRepresentable n) (hb : 2 ≤ base) (hb62 : base ≤ 62) (hnonneg : 0 ≤ n)
    (hneg : neg = false ∨ 0 < n) :
    FormattingWriterResult (bigBase decimal base n pad neg)
      (if neg then -n else n) base pad.val neg := by
  have hbval : (JuliaLean.base.int.lit .i64 base).val = base := by
    apply lit_of_fits
    change (-9223372036854775808 : Int) ≤ base ∧ base ≤ 9223372036854775807
    omega
  obtain ⟨raw, hrun, hcount⟩ := positiveBig_count decimal n base hn hb hb62
  let count := JuliaLean.base.int.lit .i64 (max pad.val raw.val)
  have hv : count.val = max pad.val raw.val := lit_of_fits
    ⟨Int.le_trans (by decide) (Int.le_trans hcount.1 (Int.le_max_right _ _)),
      Int.max_le.mpr ⟨pad.property.2, raw.property.2⟩⟩
  have hcount' : DigitCount n base pad.val count.val := by
    rw [hv]
    exact JuliaLean.Derived.Topic4.Group12.PositiveCountWork.pad_count (by omega) hcount pad.val
  have hnd : bigNdigits decimal n base pad.val = .ok (max pad.val raw.val) := by
    simp only [bigNdigits, JuliaLean.base.intfuncs.ndigits, approvedLayer3.Concrete.bigZero,
      ndigitsZero, id, show ¬ base < -1 by omega, show 1 < base by omega,
      ite_false, ite_true, hrun, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hcall :
      (bigNdigits decimal n (JuliaLean.base.int.lit .i64 base).val pad.val).map
        (JuliaLean.base.int.lit .i64) = .ok count := by
    rw [hbval, hnd]
    rfl
  exact baseStringPositive_big_of_count
    (fun x b => (bigFldmod x b).map Prod.snd) bigCeiling
    n base pad neg (fun n b p => (bigNdigits decimal n b.val p.val).map (JuliaLean.base.int.lit .i64))
    count hn hb hb62 hnonneg hneg hcall hcount'

end JuliaLean.Proofs.base.intfuncs.holdRestated
