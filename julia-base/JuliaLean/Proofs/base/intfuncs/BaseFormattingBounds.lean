import JuliaLean.Proofs.base.intfuncs.FormattingBounds
import JuliaLean.Proofs.base.intfuncs.PositiveDigitArithmetic
import JuliaLean.Proofs.base.intfuncs.NegativeCountBounds

namespace JuliaLean.Proofs.base.intfuncs.holdRestated

open JuliaLean JuliaLean.base.intfuncs
open approvedLayer3.Concrete (bigBase bigFldmod bigCeiling bigNdigits bigZero bigNegative bigPositive)
open JuliaLean.Proofs.base.int (lit_of_fits)

private theorem paddedCount_nonnegative (pad raw : JInt64) (hraw : 0 ≤ raw.val) :
    0 ≤ (JuliaLean.base.int.lit .i64 (max pad.val raw.val)).val := by
  have h := Int.le_trans hraw (Int.le_max_right pad.val raw.val)
  rw [lit_of_fits ⟨Int.le_trans (by decide) h, Int.max_le.mpr ⟨pad.property.2, raw.property.2⟩⟩]
  exact h

set_option maxRecDepth 8192 in
theorem bigBase_storeBounds (decimal : Int → Jl JInt64) (n base : Int)
    (pad : JInt64) (neg : Bool) (out : Buffer) (hn : BigIntRepresentable n)
    (hrun : bigBase decimal base n pad neg = .ok out) : BufferSafe out := by
  have hguard : 2 ≤ (base.natAbs : Int) ∧ (base.natAbs : Int) ≤ 62 := by
    by_cases h : 2 ≤ (base.natAbs : Int) ∧ (base.natAbs : Int) ≤ 62
    · exact h
    · unfold bigBase baseString at hrun
      split at hrun
      · cases hrun
      · rw [if_pos (show ¬ (2 ≤ bigOps.value (bigOps.abs base) ∧
          bigOps.value (bigOps.abs base) ≤ 62) from h)] at hrun
        cases hrun
  let b := JuliaLean.base.int.lit .i64 base
  have hval : b.val = base := by
    apply lit_of_fits
    change (-9223372036854775808 : Int) ≤ base ∧ base ≤ 9223372036854775807
    omega
  have hstart : 0 < b.val → 0 ≤ n := by
    intro hp
    by_cases h : 0 ≤ n
    · exact h
    · unfold bigBase baseString at hrun
      rw [if_pos (show ¬ (bigOps.value n ≥ 0 ∨ bigOps.value base < 0) by
        change ¬ (0 ≤ n ∨ base < 0)
        omega)] at hrun
      cases hrun
  have threshold (r : Int) (hr : r < (base.natAbs : Int)) :
      r < (if b.val.natAbs > 36 then 62 else 36 : Int) := by
    rw [hval]
    split <;> omega
  unfold bigBase at hrun
  refine baseString_storeBounds bigOps bigOps (JuliaLean.base.int.lit .i64)
    bigOps.rem bigOps.div (fun x b => (bigFldmod x b).map Prod.snd) bigCeiling
    (fun x b p => (bigNdigits decimal x b.val p.val).map (JuliaLean.base.int.lit .i64))
    base n pad neg out (fun y => 0 < b.val → 0 ≤ y) hstart ?_ ?_ ?_ ?_ ?_ hrun
  · intro y r hp hy h
    change 0 < b.val at hp
    have hyn := hy hp
    rw [hval] at hp
    change (if b.val = 0 then Except.error JlError.divideError else Except.ok (y.tmod b.val)) =
      Except.ok r at h
    simp only [hval, Int.ne_of_gt hp, ite_false, Int.tmod_eq_emod_of_nonneg hyn, Except.ok.injEq] at h
    subst r
    exact ⟨Int.emod_nonneg _ (Int.ne_of_gt hp), threshold _ (Int.emod_lt _ (Int.ne_of_gt hp))⟩
  · intro y r hp _ h
    change ¬ 0 < b.val at hp
    have hb : 0 < -b.val := by omega
    change (bigFldmod y (-b.val)).map Prod.snd = Except.ok r at h
    rw [bigFldmod_positive y _ hb] at h
    have e : y % (-b.val) = r := Except.ok.inj h
    rw [← e, hval]
    refine ⟨Int.emod_nonneg _ (by omega), ?_⟩
    have ht := threshold (y % -base) (by
      simpa only [Int.natAbs_neg] using Int.emod_lt y (show -base ≠ 0 by omega))
    simpa only [hval] using ht
  · intro y q hp hy h _
    change 0 < b.val at hp
    have hyn := hy hp
    change (if b.val = 0 then Except.error JlError.divideError else Except.ok (y.tdiv b.val)) =
      Except.ok q at h
    simp only [Int.ne_of_gt hp, ite_false, Int.tdiv_eq_ediv_of_nonneg hyn, Except.ok.injEq] at h
    rw [← h]
    exact Int.ediv_nonneg hyn (Int.le_of_lt hp)
  · intro _ _ hp _ _ h
    exact (hp h).elim
  · intro count h
    change ((bigNdigits decimal n b.val pad.val).map (JuliaLean.base.int.lit .i64)) = .ok count at h
    rw [hval] at h
    have finish (raw : JInt64) (hraw : 0 ≤ raw.val)
        (he : bigNdigits decimal n base pad.val = .ok (max pad.val raw.val)) : 0 ≤ count.val := by
      rw [he] at h
      have hc : JuliaLean.base.int.lit .i64 (max pad.val raw.val) = count := Except.ok.inj h
      rw [← hc]
      exact paddedCount_nonnegative pad raw hraw
    by_cases hneg : base < -1
    · cases hr : bigNegative n base with
      | error e => simp [bigNdigits, bigZero, ndigits, ndigitsZero, id, hneg, hr,
          Bind.bind, Except.bind, Except.map] at h
      | ok raw =>
        apply finish raw (bigNegative_nonnegative n base hn hneg raw hr)
        simp only [bigNdigits, bigZero, ndigits, ndigitsZero, id, hneg, ite_true, hr,
          Bind.bind, Except.bind, Pure.pure, Except.pure]
    · have hb : 2 ≤ base := by omega
      obtain ⟨raw, hr, hs⟩ := positiveBig_count decimal n base hn hb (by omega)
      apply finish raw hs.1
      simp only [bigNdigits, bigZero, ndigits, ndigitsZero, id, hneg, ite_false,
        show base > 1 by omega, ite_true, hr, Bind.bind, Except.bind, Pure.pure, Except.pure]

open JuliaLean.Derived.Topic4.Group12.PositiveCountWork (native_of_positive_count) in
set_option maxRecDepth 16384 in
theorem nativeBase_storeBounds {t b : IntTy} (n : JInt t) (base : JInt b)
    (pad : JInt64) (neg : Bool) (out : Buffer)
    (hrun : formatBase approvedLayer2.Concrete.digitCallees base n pad neg = .ok out) :
    BufferSafe out := by
  let c := approvedLayer2.Concrete.digitCallees
  let B := JuliaLean.base.int.remT .i64 base
  have hguard : 2 ≤ (JuliaLean.base.int.abs base).val ∧
      (JuliaLean.base.int.abs base).val ≤ 62 := by
    by_cases h : 2 ≤ (JuliaLean.base.int.abs base).val ∧ (JuliaLean.base.int.abs base).val ≤ 62
    · exact h
    · unfold formatBase baseString at hrun
      split at hrun
      · cases hrun
      · rw [if_pos (show ¬ (2 ≤ (bitsOps b).value ((bitsOps b).abs base) ∧
            (bitsOps b).value ((bitsOps b).abs base) ≤ 62) from h)] at hrun
        cases hrun
  have habs : 2 ≤ (base.val.natAbs : Int) ∧ (base.val.natAbs : Int) ≤ 62 := by
    rw [JuliaLean.Proofs.base.int.abs_val] at hguard
    split at hguard
    · have hmin : b.min ≤ 0 := by cases b <;> decide
      omega
    · exact hguard
  have hB : B.val = base.val := by
    change (JuliaLean.base.int.remT .i64 base).val = base.val
    rw [JuliaLean.Proofs.base.int.remT_val, wrapInt_of_inRange]
    change (-9223372036854775808 : Int) ≤ base.val ∧ base.val ≤ 9223372036854775807
    omega
  have hstart : 0 < B.val → 0 ≤ n.val := by
    intro hp
    by_cases h : 0 ≤ n.val
    · exact h
    · unfold formatBase baseString at hrun
      rw [if_pos (show ¬ ((bitsOps t).value n ≥ 0 ∨ (bitsOps b).value base < 0) by
        change ¬ (0 ≤ n.val ∨ base.val < 0)
        omega)] at hrun
      cases hrun
  have threshold (r : Int) (hr : r < (B.val.natAbs : Int)) :
      r < (if B.val.natAbs > 36 then 62 else 36 : Int) := by
    rw [hB] at hr ⊢
    split <;> omega
  unfold formatBase at hrun
  apply baseString_storeBounds _ _ _ _ _ _ _ _ base n pad neg out
    (fun y => 0 < B.val → 0 ≤ y.val) hstart _ _ _ _ _ hrun
  · intro y r hp hy h
    change 0 < B.val at hp
    change (if B.val = 0 then Except.error JlError.divideError else Except.ok (y.val.tmod B.val)) =
      Except.ok r at h
    simp only [Int.ne_of_gt hp, ite_false, Int.tmod_eq_emod_of_nonneg (hy hp), Except.ok.injEq] at h
    subst r
    exact ⟨Int.emod_nonneg _ (Int.ne_of_gt hp), threshold _ (Int.emod_lt _ (Int.ne_of_gt hp))⟩
  · intro y r hp _ h
    change ¬ 0 < B.val at hp
    have hn : -B.val ≠ 0 := by omega
    change (if -B.val = 0 then Except.error JlError.divideError else Except.ok (y.val % (-B.val))) =
      Except.ok r at h
    simp only [hn, ite_false, Except.ok.injEq] at h
    subst r
    exact ⟨Int.emod_nonneg _ hn, threshold _ (by simpa only [Int.natAbs_neg] using Int.emod_lt _ hn)⟩
  · intro y q hp hy h _
    change 0 < B.val at hp
    let z := y.val / B.val
    have hz : 0 ≤ z := Int.ediv_nonneg (hy hp) (Int.le_of_lt hp)
    have hmin : t.min ≤ 0 := by cases t <;> decide
    have hfit : fits t z := ⟨Int.le_trans hmin hz,
      Int.le_trans (Int.ediv_le_self B.val (hy hp)) y.property.2⟩
    change (if B.val = 0 then Except.error JlError.divideError else
      Except.ok (JuliaLean.base.int.lit t (y.val.tdiv B.val))) = Except.ok q at h
    simp only [Int.ne_of_gt hp, ite_false, Int.tdiv_eq_ediv_of_nonneg (hy hp), Except.ok.injEq] at h
    rw [← h, lit_of_fits hfit]
    exact hz
  · intro _ _ hp _ _ h
    exact (hp h).elim
  · intro count h
    change (Except.bind (ndigitsBits c n B pad) (fun q => Except.ok (JuliaLean.base.int.lit .i64 q))) =
      Except.ok count at h
    have finish (raw : JInt64) (hraw : 0 ≤ raw.val)
        (he : ndigitsBits c n B pad = .ok (max pad.val raw.val)) : 0 ≤ count.val := by
      rw [he] at h
      have hc : JuliaLean.base.int.lit .i64 (max pad.val raw.val) = count := Except.ok.inj h
      rw [← hc]
      exact paddedCount_nonnegative pad raw hraw
    by_cases hneg : B.val < -1
    · cases hr : ndigitsNegativeBits c n B with
      | error e =>
        simp [ndigitsBits, ndigitsZeroBits, ndigits, ndigitsZero, hneg, hr, Bind.bind, Except.bind] at h
      | ok raw =>
        apply finish raw (nativeNegative_nonnegative n B hneg raw hr)
        simp only [ndigitsBits, ndigitsZeroBits, ndigits, ndigitsZero, hneg, ite_true, hr,
          Bind.bind, Except.bind, Pure.pure, Except.pure]
    · have hb : 2 ≤ B.val := by omega
      obtain ⟨raw, hr, hc⟩ := positiveNative_count n B hb (by omega)
      exact finish raw hc.1 (native_of_positive_count c n B pad raw (by omega) hr hc).1

theorem formattingMemorySafeFull_proven : FormattingMemorySafeFull :=
  formattingMemorySafe_of_baseBounds DefaultDecimalGeneric_proven
    (fun _ _ => nativeBase_storeBounds)
    (fun decimal n base pad neg out => bigBase_storeBounds decimal n base pad neg out)

end JuliaLean.Proofs.base.intfuncs.holdRestated
