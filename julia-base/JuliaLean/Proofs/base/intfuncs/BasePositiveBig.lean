import JuliaLean.Proofs.base.intfuncs

namespace JuliaLean.Proofs.base.intfuncs.holdRestated

open JuliaLean JuliaLean.base.intfuncs
open JuliaLean.Derived.Topic4.Group12.FormatWork

theorem bigPositiveCount_bound (n base : Int) (pad count : JInt64)
    (hrep : BigIntRepresentable n) (hbase : 2 ≤ base) (hn : 0 ≤ n)
    (hc : DigitCount n base pad.val count.val) :
    count.val ≤ max pad.val 137438953408 := by
  obtain ⟨limbs, hl, hr⟩ := hrep
  have hn' : (n.natAbs : Int) = n := Int.natAbs_of_nonneg hn
  have hb0 : 0 < base := by omega
  change 0 ≤ count.val ∧ pad.val ≤ count.val ∧ _ at hc
  have hcount := hc.2.2
  rw [if_pos hb0] at hcount
  by_cases hz : n = 0
  · have he := hcount.1 hz
    omega
  · by_cases h : count.val ≤ max pad.val 137438953408
    · exact h
    · have hm := (hcount.2 hz).2.2 (by omega)
      have h1 : (64 * limbs) ≤ count.val.toNat - 1 := by omega
      have h2 : (2 : Nat) ≤ base.toNat := by omega
      have h3 : ((base.toNat : Nat) : Int) = base := Int.toNat_of_nonneg (by omega)
      have hp := Nat.le_trans (Nat.pow_le_pow_left h2 (64 * limbs))
        (Nat.pow_le_pow_right (show 0 < base.toNat by omega) h1)
      have hp' := Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le hr hp)
      rw [Int.natCast_pow, h3] at hp'
      omega

open JuliaLean.Proofs.base.int (lit_of_fits) in
set_option maxRecDepth 8192 in
theorem baseStringPositive_big_of_count (mod cld : Int → Int → Jl Int) :
    ∀ (n base : Int) (pad : JInt64) (neg : Bool)
      (ndigitsFn : Int → JInt64 → JInt64 → Jl JInt64) (count : JInt64),
    BigIntRepresentable n →
    2 ≤ base → base ≤ 62 → 0 ≤ n → (neg = false ∨ 0 < n) →
    ndigitsFn n (JuliaLean.base.int.lit .i64 base) pad = .ok count →
    DigitCount n base pad.val count.val →
    FormattingWriterResult
      (baseString bigOps bigOps (JuliaLean.base.int.lit .i64)
        (fun x b => if b = 0 then .error .divideError else pure (x.tmod b))
        (fun x b => if b = 0 then .error .divideError else pure (x.tdiv b))
        mod cld
        ndigitsFn base n pad neg)
      (if neg then -n else n) base pad.val neg := by
  intro n base pad neg ndigitsFn count hrep hb hb62 hn hneg hcall hcount
  have hbase : (JuliaLean.base.int.lit .i64 base).val = base := by
    apply lit_of_fits
    change (-9223372036854775808 : Int) ≤ base ∧ base ≤ 9223372036854775807
    omega
  have habs : bigOps.value (bigOps.abs base) = bigOps.value base := Int.natAbs_of_nonneg (by omega)
  have hpad := pad.property.2
  have hmax := count.property.2
  change pad.val ≤ 9223372036854775807 at hpad
  change count.val ≤ 9223372036854775807 at hmax
  unfold FormattingWriterResult
  by_cases hp : neg = true ∧ pad.val = IntTy.max .i64
  · rw [if_pos hp]
    have hc : count.val = IntTy.max .i64 := by
      have h := hcount.2.1
      have hp' : pad.val = 9223372036854775807 := hp.2
      change count.val = 9223372036854775807
      omega
    have hwrap : wrapInt .i64 (boolInt neg + count.val) = -9223372036854775808 := by
      rw [hp.1, hc]
      decide
    unfold baseString
    rw [if_neg (not_not_intro (show bigOps.value n ≥ 0 ∨ bigOps.value base < 0 from .inl hn)),
      if_neg (not_not_intro (show 2 ≤ bigOps.value (bigOps.abs base) ∧
        bigOps.value (bigOps.abs base) ≤ 62 by rw [habs]; exact ⟨hb, hb62⟩))]
    dsimp only [Bind.bind, Except.bind]
    rw [hcall]
    simp only [hwrap, newBuffer_negative (-9223372036854775808) (by decide), inexactError]
  · rw [if_neg hp]
    have halloc : boolInt neg + count.val ≤ IntTy.max .i64 := by
      cases h : neg
      · simpa only [boolInt, h, Bool.false_eq_true, ite_false, Int.zero_add,
          show IntTy.max .i64 = 9223372036854775807 from rfl] using hmax
      · have hlt : pad.val < 9223372036854775807 := by
          by_cases he : pad.val = 9223372036854775807
          · exact False.elim (hp ⟨h, he⟩)
          · omega
        have hu := bigPositiveCount_bound n base pad count hrep hb hn hcount
        simpa only [boolInt, h, ite_true, show IntTy.max .i64 = 9223372036854775807 from rfl] using
          (show (1 : Int) + count.val ≤ 9223372036854775807 by omega)
    exact baseString_positive_success bigOps bigOps (JuliaLean.base.int.lit .i64)
      _ _ _ _ ndigitsFn base n pad count neg hb hb62 hn habs hbase hneg hcall hcount halloc
      (fun y hy => by
        change 0 ≤ y at hy
        change (if base = 0 then Except.error JlError.divideError else Except.ok (y.tmod base)) =
          Except.ok (y % base)
        simp only [show base ≠ 0 by omega, ite_false, Int.tmod_eq_emod_of_nonneg hy, Pure.pure, Except.pure])
      (fun y hy => by
        change 0 ≤ y at hy
        refine ⟨y / base, ?_, rfl⟩
        change (if base = 0 then Except.error JlError.divideError else Except.ok (y.tdiv base)) =
          Except.ok (y / base)
        simp only [show base ≠ 0 by omega, ite_false, Int.tdiv_eq_ediv_of_nonneg hy, Pure.pure, Except.pure])

end JuliaLean.Proofs.base.intfuncs.holdRestated
