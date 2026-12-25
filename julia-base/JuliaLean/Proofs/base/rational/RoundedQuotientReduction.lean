import JuliaLean.Proofs.base.rational.RoundedQuotientContracts

namespace JuliaLean.Derived.Topic10.Group2
open JuliaLean JuliaLean.base.rational
open JuliaLean.Proofs.base.int

theorem g2TmodBoundsStrict (a b : Int) (hb : b ≠ 0) :
    a.tdiv b * b + a.tmod b = a ∧
    (0 ≤ a → 0 ≤ a.tmod b ∧ a.tmod b < b.natAbs) ∧
    (a < 0 → -(b.natAbs : Int) < a.tmod b ∧ a.tmod b ≤ 0) := by
  have hqr := Int.tdiv_mul_add_tmod a b
  have hlt : (a.tmod b).natAbs < b.natAbs := by
    rw [Int.natAbs_tmod]
    exact Nat.mod_lt _ (Int.natAbs_pos.mpr hb)
  have htb := tmod_between a b
  refine ⟨hqr, fun ha => ⟨(htb.1 ha).1, by omega⟩,
    fun ha => ⟨by omega, (htb.2 ha).2⟩⟩

theorem g2NearestQuadrantRaw (a b q r : Int)
    (hy0 : b ≠ 0) (hr_val : r = a.tmod b)
    (fPP fPN fNP fNN : Bool) (tieChoice : Int)
    (hodd_f : b.tmod 2 ≠ 0 → fPP = true ∧ fPN = true ∧ fNP = true ∧ fNN = true)
    (heven_f : b.tmod 2 = 0 →
      (a ≥ 0 → b ≥ 0 → (if fPP then q else q + 1) = tieChoice) ∧
      (a ≥ 0 → b < 0 → (if fPN then q else q - 1) = tieChoice) ∧
      (a < 0 → b ≥ 0 → (if fNP then q else q - 1) = tieChoice) ∧
      (a < 0 → b < 0 → (if fNN then q else q + 1) = tieChoice)) :
    (if a ≥ 0 then
      if b ≥ 0 then
        if r ≥ b.tdiv 2 + JuliaLean.base.div.boolInt fPP then q + 1 else q
      else
        if r ≥ -(b.tdiv 2) + JuliaLean.base.div.boolInt fPN then q - 1 else q
    else if b ≥ 0 then
      if r ≤ -(b.tdiv 2) - JuliaLean.base.div.boolInt fNP then q - 1 else q
    else if r ≤ b.tdiv 2 - JuliaLean.base.div.boolInt fNN then q + 1 else q) =
      (if 2 * (a.tmod b).natAbs < b.natAbs then q
       else if 2 * (a.tmod b).natAbs > b.natAbs then
         q + (if (a < 0) ≠ (b < 0) then -1 else 1)
       else tieChoice) := by
  have hy2 := Int.tdiv_mul_add_tmod b 2
  have hy2_b := g2TmodBoundsStrict b 2 (by decide)
  obtain ⟨_, hr_pos, hr_neg⟩ := g2TmodBoundsStrict a b hy0
  rw [hr_val]
  by_cases hx_nn : a ≥ 0 <;> by_cases hy_nn : b ≥ 0
  · have hy_pos : 0 < b := by omega
    have hr_b := hr_pos hx_nn
    have hy2_pos := hy2_b.2.1 hy_nn
    clear hy2_b hr_pos hr_neg
    have hsame : ¬ ((a < 0) ≠ (b < 0)) := by
      simp [show ¬ a < 0 by omega, show ¬ b < 0 by omega]
    simp only [hx_nn, hy_nn, hsame, ↓reduceIte]
    by_cases hcond : a.tmod b ≥ b.tdiv 2 + JuliaLean.base.div.boolInt fPP
    · simp only [ite_eq_left hcond]
      by_cases hm2 : b.tmod 2 = 0
      · have hev := (heven_f hm2).1 hx_nn hy_nn
        clear hodd_f heven_f
        cases fPP <;> simp [JuliaLean.base.div.boolInt] at hcond hev <;>
          split <;> (try split) <;> omega
      · have hf := (hodd_f hm2).1
        clear hodd_f heven_f
        simp [hf, JuliaLean.base.div.boolInt] at hcond
        split <;> (try split) <;> omega
    · simp only [ite_eq_right hcond]
      by_cases hm2 : b.tmod 2 = 0
      · have hev := (heven_f hm2).1 hx_nn hy_nn
        clear hodd_f heven_f
        cases fPP <;> simp [JuliaLean.base.div.boolInt] at hcond hev <;>
          split <;> (try split) <;> omega
      · have hf := (hodd_f hm2).1
        clear hodd_f heven_f
        simp [hf, JuliaLean.base.div.boolInt] at hcond
        split <;> (try split) <;> omega
  · have hy_neg : b < 0 := by omega
    have hr_b := hr_pos hx_nn
    have hy2_neg := hy2_b.2.2 hy_neg
    clear hy2_b hr_pos hr_neg
    have hdiff : (a < 0) ≠ (b < 0) := by
      simp [show ¬ a < 0 by omega, hy_neg]
    simp only [hx_nn, hy_nn, ↓reduceIte]
    by_cases hcond : a.tmod b ≥ -(b.tdiv 2) + JuliaLean.base.div.boolInt fPN
    · simp only [ite_eq_left hcond]
      by_cases hm2 : b.tmod 2 = 0
      · have hev := (heven_f hm2).2.1 hx_nn hy_neg
        clear hodd_f heven_f
        cases fPN <;> simp [JuliaLean.base.div.boolInt] at hcond hev <;>
          split <;> (try split) <;> omega
      · have hf := (hodd_f hm2).2.1
        clear hodd_f heven_f
        simp [hf, JuliaLean.base.div.boolInt] at hcond
        split <;> (try split) <;> omega
    · simp only [ite_eq_right hcond]
      by_cases hm2 : b.tmod 2 = 0
      · have hev := (heven_f hm2).2.1 hx_nn hy_neg
        clear hodd_f heven_f
        cases fPN <;> simp [JuliaLean.base.div.boolInt] at hcond hev <;>
          split <;> (try split) <;> omega
      · have hf := (hodd_f hm2).2.1
        clear hodd_f heven_f
        simp [hf, JuliaLean.base.div.boolInt] at hcond
        split <;> (try split) <;> omega
  · have hx_neg : a < 0 := by omega
    have hy_pos : 0 < b := by omega
    have hr_b := hr_neg hx_neg
    have hy2_pos := hy2_b.2.1 hy_nn
    clear hy2_b hr_pos hr_neg
    have hdiff : (a < 0) ≠ (b < 0) := by
      simp [hx_neg, show ¬ b < 0 by omega]
    simp only [hx_nn, hy_nn, ↓reduceIte]
    by_cases hcond : a.tmod b ≤ -(b.tdiv 2) - JuliaLean.base.div.boolInt fNP
    · simp only [ite_eq_left hcond]
      by_cases hm2 : b.tmod 2 = 0
      · have hev := (heven_f hm2).2.2.1 hx_neg hy_nn
        clear hodd_f heven_f
        cases fNP <;> simp [JuliaLean.base.div.boolInt] at hcond hev <;>
          split <;> (try split) <;> omega
      · have hf := (hodd_f hm2).2.2.1
        clear hodd_f heven_f
        simp [hf, JuliaLean.base.div.boolInt] at hcond
        split <;> (try split) <;> omega
    · simp only [ite_eq_right hcond]
      by_cases hm2 : b.tmod 2 = 0
      · have hev := (heven_f hm2).2.2.1 hx_neg hy_nn
        clear hodd_f heven_f
        cases fNP <;> simp [JuliaLean.base.div.boolInt] at hcond hev <;>
          split <;> (try split) <;> omega
      · have hf := (hodd_f hm2).2.2.1
        clear hodd_f heven_f
        simp [hf, JuliaLean.base.div.boolInt] at hcond
        split <;> (try split) <;> omega
  · have hx_neg : a < 0 := by omega
    have hy_neg : b < 0 := by omega
    have hr_b := hr_neg hx_neg
    have hy2_neg := hy2_b.2.2 hy_neg
    clear hy2_b hr_pos hr_neg
    have hsame : ¬ ((a < 0) ≠ (b < 0)) := by
      simp [hx_neg, hy_neg]
    simp only [hx_nn, hy_nn, hsame, ↓reduceIte]
    by_cases hcond : a.tmod b ≤ b.tdiv 2 - JuliaLean.base.div.boolInt fNN
    · simp only [ite_eq_left hcond]
      by_cases hm2 : b.tmod 2 = 0
      · have hev := (heven_f hm2).2.2.2 hx_neg hy_neg
        clear hodd_f heven_f
        cases fNN <;> simp [JuliaLean.base.div.boolInt] at hcond hev <;>
          split <;> (try split) <;> omega
      · have hf := (hodd_f hm2).2.2.2
        clear hodd_f heven_f
        simp [hf, JuliaLean.base.div.boolInt] at hcond
        split <;> (try split) <;> omega
    · simp only [ite_eq_right hcond]
      by_cases hm2 : b.tmod 2 = 0
      · have hev := (heven_f hm2).2.2.2 hx_neg hy_neg
        clear hodd_f heven_f
        cases fNN <;> simp [JuliaLean.base.div.boolInt] at hcond hev <;>
          split <;> (try split) <;> omega
      · have hf := (hodd_f hm2).2.2.2
        clear hodd_f heven_f
        simp [hf, JuliaLean.base.div.boolInt] at hcond
        split <;> (try split) <;> omega



end JuliaLean.Derived.Topic10.Group2

namespace JuliaLean.Derived.Topic10.Group2
open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational
open JuliaLean.Proofs.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.rational.DivGcdCtorLemmas
open JuliaLean.Proofs.base.rational.ComparisonAndRoundingLemmas
open JuliaLean.Proofs.base.int

abbrev g20MixedTrunc := @DivGcdCtorLemmas.unsignedDivide

def g20MixedRem {t s : IntTy} (x : JInt t) (y : JInt s) : Jl (JInt (t.promote s)) :=
  let (a, b) := JuliaLean.base.int.promoteSameSign x y
  JuliaLean.base.int.remSame a b

theorem g20MixedWidenLeft {t s : IntTy} (hs : t.signed = s.signed)
    (x : JInt t) (y : JInt s) :
    (JuliaLean.base.int.promoteSameSign x y).1.val = x.val := by
  change wrapInt (t.promote s) x.val = x.val
  exact widen_promote_left hs x

theorem g20MixedWidenRight {t s : IntTy} (hs : t.signed = s.signed)
    (x : JInt t) (y : JInt s) :
    (JuliaLean.base.int.promoteSameSign x y).2.val = y.val := by
  change wrapInt (t.promote s) y.val = y.val
  exact widen_promote_right hs y

theorem g20MixedTruncSame {t s : IntTy} (hs : t.signed = s.signed)
    (x : JInt t) (y : JInt s) :
    g20MixedTrunc x y =
      if y.val = 0 ∨ ((t.promote s).signed = true ∧
          x.val = (t.promote s).min ∧ y.val = -1) then .error .divideError
      else .ok (JInt.lit (t.promote s) (x.val.tdiv y.val)) := by
  have hx := g20MixedWidenLeft hs x y
  have hy := g20MixedWidenRight hs x y
  unfold g20MixedTrunc DivGcdCtorLemmas.unsignedDivide
  dsimp only [JuliaLean.base.int.promoteSameSign] at hx hy ⊢
  rw [divSame_eq, hx, hy]
  rfl

theorem g20MixedRemSame {t s : IntTy} (hs : t.signed = s.signed)
    (x : JInt t) (y : JInt s) :
    g20MixedRem x y = if y.val = 0 then .error .divideError
      else .ok (JInt.lit (t.promote s) (x.val.tmod y.val)) := by
  have hx := g20MixedWidenLeft hs x y
  have hy := g20MixedWidenRight hs x y
  unfold g20MixedRem
  dsimp only [JuliaLean.base.int.promoteSameSign] at hx hy ⊢
  rw [remSame_eq, hx, hy]
  rfl

theorem g20MixedDivremToZeroForm {t : IntTy} (x y : JInt t) :
    JuliaLean.base.div.divremBitIntegerToZero x y = (do
      let q ← JuliaLean.base.int.divSame x y
      pure (q, JuliaLean.base.div.bitSub x (JuliaLean.base.div.bitMul q y))) := by
  unfold JuliaLean.base.div.divremBitIntegerToZero
  split <;> rfl

theorem g20MixedTruncRemainder {t : IntTy} (x y : JInt t) :
    JuliaLean.base.div.bitSub x
      (JuliaLean.base.div.bitMul (JInt.lit t (x.val.tdiv y.val)) y) =
      JInt.lit t (x.val.tmod y.val) := by
  apply Subtype.ext
  change wrapInt t (x.val - (JuliaLean.base.div.bitMul
    (JInt.lit t (x.val.tdiv y.val)) y).val) = wrapInt t (x.val.tmod y.val)
  rw [JuliaLean.base.div.bitMul, mulSame_val]
  change wrapInt t (x.val - wrapInt t (wrapInt t (x.val.tdiv y.val) * y.val)) = _
  rw [wrapInt_mul_left, wrapInt_sub_right]
  have hqr := Int.tdiv_mul_add_tmod x.val y.val
  congr 1
  omega

theorem g20SameTruncDivrem {t : IntTy} (x y : JInt t) :
    JuliaLean.base.div.divremBitIntegerToZero x y =
      if y.val = 0 ∨ (t.signed = true ∧ x.val = t.min ∧ y.val = -1) then
        .error .divideError
      else .ok (JInt.lit t (x.val.tdiv y.val), JInt.lit t (x.val.tmod y.val)) := by
  rw [g20MixedDivremToZeroForm, divSame_eq]
  split
  · rfl
  · simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    exact congrArg (fun r => Except.ok (JInt.lit t (x.val.tdiv y.val), r))
      (g20MixedTruncRemainder x y)

theorem g20MixedTruncDivremSame {t s : IntTy} (hs : t.signed = s.signed)
    (x : JInt t) (y : JInt s) :
    JuliaLean.base.div.sameSignTruncDivrem x y =
      if y.val = 0 ∨ ((t.promote s).signed = true ∧
          x.val = (t.promote s).min ∧ y.val = -1) then .error .divideError
      else .ok (JInt.lit (t.promote s) (x.val.tdiv y.val),
        JInt.lit (t.promote s) (x.val.tmod y.val)) := by
  have hx := g20MixedWidenLeft hs x y
  have hy := g20MixedWidenRight hs x y
  unfold JuliaLean.base.div.sameSignTruncDivrem
  dsimp only [JuliaLean.base.int.promoteSameSign] at hx hy ⊢
  rw [g20SameTruncDivrem, hx, hy]

theorem g20UnsignedTruncDivrem_spec :
    UnsignedDivremSpec @JuliaLean.base.div.sameSignTruncDivrem := by
  intro t s ht hs x y
  rw [g20MixedTruncDivremSame (ht.trans hs.symm)]
  have hp := promote_unsigned ht hs
  have hx := nonneg_of_unsigned ht x
  rw [Int.tdiv_eq_ediv_of_nonneg hx, Int.tmod_eq_emod_of_nonneg hx]
  simp only [hp, Bool.false_eq_true, false_and, or_false]
  rfl

theorem g20UnsignedRem_spec : UnsignedRemSpec @g20MixedRem := by
  intro t s ht hs x y
  rw [g20MixedRemSame (ht.trans hs.symm),
    Int.tmod_eq_emod_of_nonneg (nonneg_of_unsigned ht x)]
  rfl


end JuliaLean.Derived.Topic10.Group2

namespace JuliaLean.Derived.Topic10.Group2
open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational
open JuliaLean.Proofs.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.rational.DivGcdCtorLemmas
open JuliaLean.Proofs.base.rational.ComparisonAndRoundingLemmas
open JuliaLean.Proofs.base.int

theorem g20MixedSignbit_eq {t : IntTy} (x : JInt t) :
    JuliaLean.base.int.signbit x = decide (x.val < 0) := by
  unfold JuliaLean.base.int.signbit
  cases ht : t.signed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ((signPredicates_proven t x).2 ht).1
  · simp only [↓reduceIte]
    exact (signPredicates_proven t x).1

theorem g20MixedAddBool_val {t : IntTy} (x : JInt t) (b : Bool) :
    (JuliaLean.base.div.bitAddBool x b).val =
      wrapInt t (x.val + if b then 1 else 0) := by
  change wrapInt t (x.val + wrapInt t (if b then 1 else 0)) = _
  exact wrapInt_add_right t _ _

theorem g20MixedSubBool_val {t : IntTy} (x : JInt t) (b : Bool) :
    (JuliaLean.base.div.bitSubBool x b).val =
      wrapInt t (x.val - if b then 1 else 0) := by
  change wrapInt t (x.val - wrapInt t (if b then 1 else 0)) = _
  exact wrapInt_sub_right t _ _

theorem g20MixedParityWrap (t : IntTy) (n : Int) :
    wrapInt t n % 2 = n % 2 := by
  have hd : (2 : Int) ∣ ((2 ^ t.bits : Nat) : Int) := by
    cases t <;> decide
  have he := congrArg (fun z : Int => z % 2) (wrapInt_emod_self t n)
  simpa only [Int.emod_emod_of_dvd _ hd] using he

theorem g20MixedTmodZeroIff (n : Int) : n.tmod 2 = 0 ↔ n % 2 = 0 := by
  rw [← Int.dvd_iff_tmod_eq_zero, Int.dvd_iff_emod_eq_zero]

theorem g20SignedHalfCall {s : IntTy} (hs : s.signed = true) (y : JInt s) :
    g20MixedTrunc y (JuliaLean.base.int.lit .i64 2) =
      .ok (JInt.lit (s.promote .i64) (y.val.tdiv 2)) := by
  rw [g20MixedTruncSame hs]
  have htwo : (JuliaLean.base.int.lit .i64 2).val = 2 := rfl
  rw [htwo]
  simp only [Int.reduceEq, and_false, or_self, ↓reduceIte]

theorem g20SignedHalfRanges {s : IntTy} (hs : s.signed = true) (y : JInt s) :
    let h := y.val.tdiv 2
    let p := s.promote .i64
    (p.min ≤ h ∧ h ≤ p.max) ∧
    (p.min ≤ -h ∧ -h ≤ p.max) ∧
    (p.min ≤ h + 1 ∧ h + 1 ≤ p.max) ∧
    (p.min ≤ -h + 1 ∧ -h + 1 ≤ p.max) := by
  have hlo := Int.tdiv_le_tdiv (by decide : (0 : Int) < 2) y.property.1
  have hhi := Int.tdiv_le_tdiv (by decide : (0 : Int) < 2) y.property.2
  cases s <;>
    simp [IntTy.signed, IntTy.promote, IntTy.bits, IntTy.min, IntTy.max] at hs hlo hhi ⊢ <;>
    omega

theorem g20SignedHalfValue {s : IntTy} (hs : s.signed = true) (y : JInt s) :
    (JInt.lit (s.promote .i64) (y.val.tdiv 2)).val = y.val.tdiv 2 := by
  exact wrapInt_of_inRange _ _ (g20SignedHalfRanges hs y).1

theorem g20SignedParityRem {s : IntTy} (hs : s.signed = true) (y : JInt s) :
    ∃ r : JInt (s.promote .i64),
      g20MixedRem y (JuliaLean.base.int.lit .i64 2) = .ok r ∧
      r.val = y.val.tmod 2 := by
  refine ⟨JInt.lit (s.promote .i64) (y.val.tmod 2), ?_, ?_⟩
  · rw [g20MixedRemSame hs]
    have htwo : (JuliaLean.base.int.lit .i64 2).val = 2 := rfl
    rw [htwo]
    rfl
  · apply wrapInt_of_inRange
    have hlo := Int.lt_tmod_of_pos y.val (by decide : (0 : Int) < 2)
    have hhi := Int.tmod_lt_of_pos y.val (by decide : (0 : Int) < 2)
    have hmin := neg_one_ge_min_of_signed (promote_signed hs (by rfl : IntTy.i64.signed = true))
    have hmax := one_le_max (s.promote .i64)
    omega

theorem g20UnsignedParityRem {u : IntTy} (hu : u.signed = false) (y : JInt u) :
    ∃ r : JInt (u.promote IntTy.i64.toUnsigned),
      JuliaLean.base.int.rem_Unsigned_BitSigned @g20MixedRem y
        (JuliaLean.base.int.lit .i64 2) = .ok r ∧
      r.val = y.val.tmod 2 := by
  refine ⟨JInt.lit (u.promote IntTy.i64.toUnsigned) (y.val % 2), ?_, ?_⟩
  · rw [rem_Unsigned_BitSigned_eq @g20MixedRem g20UnsignedRem_spec hu
      (by rfl : IntTy.i64.signed = true)]
    have htwo : (JuliaLean.base.int.lit .i64 2).val = 2 := rfl
    rw [htwo]
    rfl
  · rw [Int.tmod_eq_emod_of_nonneg (nonneg_of_unsigned hu y)]
    apply wrapInt_of_inRange
    have hlo := Int.emod_nonneg y.val (by decide : (2 : Int) ≠ 0)
    have hhi := Int.emod_lt_of_pos y.val (by decide : (0 : Int) < 2)
    have hmin := min_le_zero (u.promote IntTy.i64.toUnsigned)
    have hmax := one_le_max (u.promote IntTy.i64.toUnsigned)
    omega


end JuliaLean.Derived.Topic10.Group2

namespace JuliaLean.Derived.Topic10.Group2
open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational
open JuliaLean.Proofs.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.DivGcdCtorLemmas
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.rational.ComparisonAndRoundingLemmas

theorem g20CheckedMulMixed_spec {t s : IntTy} (a : JInt t) (b : JInt s) :
    (¬ (RoundedFits (t.promote s) a.val ∧ RoundedFits (t.promote s) b.val) →
      RoundedInexact (JuliaLean.base.checked.checkedMulMixedBits a b)) ∧
    ((RoundedFits (t.promote s) a.val ∧ RoundedFits (t.promote s) b.val) →
      (RoundedFits (t.promote s) (a.val * b.val) →
        ∃ out, JuliaLean.base.checked.checkedMulMixedBits a b = .ok out ∧
          out.val = a.val * b.val) ∧
      (¬ RoundedFits (t.promote s) (a.val * b.val) →
        RoundedOverflow (JuliaLean.base.checked.checkedMulMixedBits a b))) := by
  exact Layer4.prom_checkedMulXY_spec (Layer4.PromotionParameters.bits t s) a b

def g20NativeRoundedLaw : Prop :=
  ∀ {t s : IntTy} (a : JInt t) (b : JInt s) (r : Rounding),
    RoundedOutcome (JuliaLean.base.div.divBitIntegerMixedMode a b (sourceRoundingMode r))
      a.val b.val r ∧
    RoundedNativeFinalOutcome t s
      (JuliaLean.base.div.divBitIntegerMixedMode a b (sourceRoundingMode r)) a.val b.val r

def g20ScaleRoundedLaw : Prop :=
  ∀ {t : IntTy} (run : Jl (JInt t)) (a b g : Int) (r : Rounding),
    0 < g → RoundedOutcome run a b r → RoundedOutcome run (a * g) (b * g) r

theorem g20ScaleRoundedLaw_proven : g20ScaleRoundedLaw := by
  intro t run a b g r hg h
  exact g2RoundedOutcomeScale run a b g hg r h

theorem g20RoundedRatInteger_of_native
    (hNative : g20NativeRoundedLaw) (hScale : g20ScaleRoundedLaw) :
    RoundedRatIntegerCorrect := by
  intro t s x y r _hx
  unfold RoundedRatIntegerOutcome
  dsimp only
  simp only [Int.ofNat_eq_natCast]
  have hgcd := dgBits_spec x.num y
  refine ⟨?_, ?_⟩
  · intro hg0
    unfold roundedRatInteger
    rw [g20DivgcdMixed_eq_dgBits, hgcd.1 hg0]
    rfl
  · intro hg
    obtain ⟨xn, yn, hxy, hxn, hyn, _, _, _, hxscale, hyscale, _⟩ := hgcd.2 hg
    have hrun : roundedRatInteger x y r = (do
        let d ← JuliaLean.base.checked.checkedMulMixedBits x.den yn
        JuliaLean.base.div.divBitIntegerMixedMode xn d (sourceRoundingMode r)) := by
      unfold roundedRatInteger
      rw [g20DivgcdMixed_eq_dgBits, hxy]
      rfl
    have hmul := g20CheckedMulMixed_spec x.den yn
    refine ⟨?_, ?_⟩
    · intro hnot
      obtain ⟨message, herr⟩ := hmul.1 (by simpa only [hyn] using hnot)
      exact ⟨message, by rw [hrun, herr]; rfl⟩
    · intro hconv
      have hconv' : RoundedFits (t.promote s) x.den.val ∧
          RoundedFits (t.promote s) yn.val := by simpa only [hyn] using hconv
      refine ⟨?_, ?_⟩
      · intro hnot
        obtain ⟨message, herr⟩ := (hmul.2 hconv').2 (by simpa only [hyn] using hnot)
        exact ⟨message, by rw [hrun, herr]; rfl⟩
      · intro hfit
        obtain ⟨d, hd, hdval⟩ := (hmul.2 hconv').1 (by simpa only [hyn] using hfit)
        have hfinal : roundedRatInteger x y r =
            JuliaLean.base.div.divBitIntegerMixedMode xn d (sourceRoundingMode r) := by
          rw [hrun, hd]
          rfl
        have hnative := hNative xn d r
        have hgpos : (0 : Int) < (Nat.gcd x.num.val.natAbs y.val.natAbs : Int) := by
          exact Int.lt_iff_le_and_ne.mpr ⟨Int.natCast_nonneg _, Ne.symm hg⟩
        have hdscale : d.val * (Nat.gcd x.num.val.natAbs y.val.natAbs : Int) =
            x.den.val * y.val := by
          rw [hdval, Int.mul_assoc, hyscale]
        rw [hfinal]
        refine ⟨?_, ?_⟩
        · have hs := hScale _ xn.val d.val _ r hgpos hnative.1
          simpa only [hxscale, hdscale] using hs
        · simpa only [hxn, hdval, hyn] using hnative.2

theorem g20RoundedIntegerRat_of_native
    (hNative : g20NativeRoundedLaw) (hScale : g20ScaleRoundedLaw) :
    RoundedIntegerRatCorrect := by
  intro t s x y r _hy
  unfold RoundedIntegerRatOutcome
  dsimp only
  simp only [Int.ofNat_eq_natCast]
  have hgcd := dgBits_spec x y.num
  refine ⟨?_, ?_⟩
  · intro hg0
    unfold roundedIntegerRat
    rw [g20DivgcdMixed_eq_dgBits, hgcd.1 hg0]
    rfl
  · intro hg
    obtain ⟨xn, yn, hxy, hxn, hyn, _, _, _, hxscale, hyscale, _⟩ := hgcd.2 hg
    have hrun : roundedIntegerRat x y r = (do
        let n ← JuliaLean.base.checked.checkedMulMixedBits xn y.den
        JuliaLean.base.div.divBitIntegerMixedMode n yn (sourceRoundingMode r)) := by
      unfold roundedIntegerRat
      rw [g20DivgcdMixed_eq_dgBits, hxy]
      rfl
    have hmul := g20CheckedMulMixed_spec xn y.den
    refine ⟨?_, ?_⟩
    · intro hnot
      obtain ⟨message, herr⟩ := hmul.1 (by simpa only [hxn] using hnot)
      exact ⟨message, by rw [hrun, herr]; rfl⟩
    · intro hconv
      have hconv' : RoundedFits (t.promote s) xn.val ∧
          RoundedFits (t.promote s) y.den.val := by simpa only [hxn] using hconv
      refine ⟨?_, ?_⟩
      · intro hnot
        obtain ⟨message, herr⟩ := (hmul.2 hconv').2 (by simpa only [hxn] using hnot)
        exact ⟨message, by rw [hrun, herr]; rfl⟩
      · intro hfit
        obtain ⟨n, hn, hnval⟩ := (hmul.2 hconv').1 (by simpa only [hxn] using hfit)
        have hfinal : roundedIntegerRat x y r =
            JuliaLean.base.div.divBitIntegerMixedMode n yn (sourceRoundingMode r) := by
          rw [hrun, hn]
          rfl
        have hnative := hNative n yn r
        have hgpos : (0 : Int) < (Nat.gcd x.val.natAbs y.num.val.natAbs : Int) := by
          exact Int.lt_iff_le_and_ne.mpr ⟨Int.natCast_nonneg _, Ne.symm hg⟩
        have hnscale : n.val * (Nat.gcd x.val.natAbs y.num.val.natAbs : Int) =
            x.val * y.den.val := by
          rw [hnval, Int.mul_right_comm, hxscale]
        rw [hfinal]
        refine ⟨?_, ?_⟩
        · have hs := hScale _ n.val yn.val _ r hgpos hnative.1
          simpa only [hnscale, hyscale] using hs
        · simpa only [hnval, hxn, hyn] using hnative.2


end JuliaLean.Derived.Topic10.Group2

namespace JuliaLean.Derived.Topic10.Group2
open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational
open JuliaLean.Proofs.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.ComparisonAndRoundingLemmas
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.int

theorem g2EqOfMulSubLT {q1 q2 d diff : Int} (hd : 0 < d)
    (h : (q1 - q2) * d = diff) (hdiff : -d < diff ∧ diff < d) :
    q1 = q2 := by
  by_cases hlt : q1 < q2
  · have : (q1 - q2) * d ≤ (-1) * d := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  · by_cases hgt : q2 < q1
    · have : 1 * d ≤ (q1 - q2) * d := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    · omega

theorem g2Fdiv_eq_tdiv_sub (a b : Int) (hb : b ≠ 0) :
    a.fdiv b = a.tdiv b - (if ((a < 0) ≠ (b < 0)) ∧ a.tmod b ≠ 0 then 1 else 0) := by
  rw [Int.fdiv_eq_ediv]
  have hqr := Int.tdiv_mul_add_tmod a b
  have hed := Int.ediv_mul_add_emod a b
  have hmod_nn := Int.emod_nonneg a hb
  have hmod_lt : a % b < (b.natAbs : Int) := by
    by_cases hb_pos : 0 < b
    · have := Int.emod_lt_of_pos a hb_pos; omega
    · have := Int.emod_lt a hb; omega
  obtain ⟨_, hr_pos, hr_neg⟩ := g2TmodBoundsStrict a b hb
  have hdvd_iff : b ∣ a ↔ a.tmod b = 0 := Int.dvd_iff_tmod_eq_zero
  by_cases ha : a < 0 <;> by_cases hbn : b < 0 <;> by_cases hr0 : a.tmod b = 0
  · have hdvd : b ∣ a := hdvd_iff.mpr hr0
    have hb_ge : ¬ (0 ≤ b) := by omega
    simp only [ha, hbn, hr0, hdvd, hb_ge, ne_eq, not_true_eq_false, false_and, or_true, ↓reduceIte, Int.sub_zero]
    have hrem0 : a % b = 0 := Int.emod_eq_zero_of_dvd hdvd
    have h2 : (a / b - a.tdiv b) * (-b) = 0 := by
      rw [Int.mul_neg, Int.sub_mul]; omega
    exact g2EqOfMulSubLT (by omega) h2 ⟨by omega, by omega⟩
  · have hndvd : ¬ (b ∣ a) := fun h => hr0 (hdvd_iff.mp h)
    have hb_ge : ¬ (0 ≤ b) := by omega
    simp only [ha, hbn, hr0, hndvd, hb_ge, ne_eq, not_true_eq_false, not_false_eq_true, false_and, or_false, ↓reduceIte, Int.sub_zero]
    have hr := hr_neg ha
    have hrem_pos : 0 < a % b := Decidable.byContradiction fun hle =>
      hndvd (Int.dvd_of_emod_eq_zero (by omega))
    have h2 : ((a / b - 1) - a.tdiv b) * (-b) = a % b + b - a.tmod b := by
      rw [Int.mul_neg, Int.sub_mul, Int.sub_mul, Int.one_mul]; omega
    exact g2EqOfMulSubLT (by omega) h2 ⟨by omega, by omega⟩
  · have hdvd : b ∣ a := hdvd_iff.mpr hr0
    have hb_ge : 0 ≤ b := by omega
    simp only [ha, hbn, hr0, hdvd, hb_ge, ne_eq, not_true_eq_false, and_false, true_or, ↓reduceIte, Int.sub_zero]
    have hrem0 : a % b = 0 := Int.emod_eq_zero_of_dvd hdvd
    have h2 : (a / b - a.tdiv b) * b = 0 := by rw [Int.sub_mul]; omega
    exact g2EqOfMulSubLT (by omega) h2 ⟨by omega, by omega⟩
  · have hndvd : ¬ (b ∣ a) := fun h => hr0 (hdvd_iff.mp h)
    have hb_ge : 0 ≤ b := by omega
    simp only [ha, hbn, hr0, hndvd, hb_ge, ne_eq, not_false_eq_true, and_true, true_or, ↓reduceIte, Int.sub_zero]
    have hr := hr_neg ha
    have h2 : (a / b - (a.tdiv b - 1)) * b = (a.tmod b + b) - a % b := by
      rw [Int.sub_mul, Int.sub_mul]; omega
    exact g2EqOfMulSubLT (by omega) h2 ⟨by omega, by omega⟩
  · have hdvd : b ∣ a := hdvd_iff.mpr hr0
    have hb_ge : ¬ (0 ≤ b) := by omega
    simp only [ha, hbn, hr0, hdvd, hb_ge, ne_eq, not_true_eq_false, and_false, or_true, ↓reduceIte, Int.sub_zero]
    have hrem0 : a % b = 0 := Int.emod_eq_zero_of_dvd hdvd
    have h2 : (a / b - a.tdiv b) * (-b) = 0 := by
      rw [Int.mul_neg, Int.sub_mul]; omega
    exact g2EqOfMulSubLT (by omega) h2 ⟨by omega, by omega⟩
  · have hndvd : ¬ (b ∣ a) := fun h => hr0 (hdvd_iff.mp h)
    have hb_ge : ¬ (0 ≤ b) := by omega
    simp only [ha, hbn, hr0, hndvd, hb_ge, ne_eq, not_false_eq_true, and_true, or_false, ↓reduceIte]
    have hr := hr_pos (by omega)
    have h2 : ((a / b - 1) - (a.tdiv b - 1)) * (-b) = a % b - a.tmod b := by
      rw [Int.mul_neg, Int.sub_mul, Int.sub_mul, Int.sub_mul]; omega
    exact g2EqOfMulSubLT (by omega) h2 ⟨by omega, by omega⟩
  · have hdvd : b ∣ a := hdvd_iff.mpr hr0
    have hb_ge : 0 ≤ b := by omega
    simp only [ha, hbn, hr0, hdvd, hb_ge, ne_eq, not_true_eq_false, false_and, true_or, ↓reduceIte, Int.sub_zero]
    have hrem0 : a % b = 0 := Int.emod_eq_zero_of_dvd hdvd
    have h2 : (a / b - a.tdiv b) * b = 0 := by rw [Int.sub_mul]; omega
    exact g2EqOfMulSubLT (by omega) h2 ⟨by omega, by omega⟩
  · have hndvd : ¬ (b ∣ a) := fun h => hr0 (hdvd_iff.mp h)
    have hb_ge : 0 ≤ b := by omega
    simp only [ha, hbn, hr0, hndvd, hb_ge, ne_eq, not_true_eq_false, false_and, true_or, ↓reduceIte, Int.sub_zero]
    have hr := hr_pos (by omega)
    have h2 : (a / b - a.tdiv b) * b = a.tmod b - a % b := by rw [Int.sub_mul]; omega
    exact g2EqOfMulSubLT (by omega) h2 ⟨by omega, by omega⟩
theorem g2Cdiv_eq_tdiv_add (a b : Int) (hb : b ≠ 0) :
    -((-a).fdiv b) = a.tdiv b + (if ((a < 0) = (b < 0)) ∧ a.tmod b ≠ 0 then 1 else 0) := by
  rw [g2Fdiv_eq_tdiv_sub (-a) b hb, Int.neg_tdiv, Int.neg_tmod]
  by_cases ha0 : a = 0
  · subst ha0; simp [Int.zero_fdiv]
  · by_cases ha : a < 0 <;> by_cases hbn : b < 0 <;> by_cases hr : a.tmod b = 0 <;>
      simp [ha, hbn, hr, show (-a < 0) ↔ 0 < a by omega, show 0 < a ↔ ¬ a < 0 by omega,
        show -a.tmod b = 0 ↔ a.tmod b = 0 by omega] <;> omega


def g2SignedUnsignedRoundedFormula : Prop :=
  ∀ (s u : IntTy), s.signed = true → u.signed = false →
    ∀ (x : JInt s) (y : JInt u) (mode : Rounding),
      JuliaLean.base.div.mixedDivSignedUnsigned x y (sourceRoundingMode mode) =
        if y.val = 0 then .error .divideError
        else .ok (JInt.wrap (s.toUnsigned.promote u).toSigned
          (rounded x.val y.val mode))

def g2UnsignedSignedRoundedFormula : Prop :=
  ∀ (u s : IntTy), u.signed = false → s.signed = true →
    ∀ (x : JInt u) (y : JInt s) (mode : Rounding),
      JuliaLean.base.div.mixedDivUnsignedSigned x y (sourceRoundingMode mode) =
        if y.val = 0 then .error .divideError
        else .ok (JInt.wrap (u.promote s.toUnsigned).toSigned.toUnsigned
          (rounded x.val y.val mode))

theorem g2MixedOutcomesOfFormula {s u result : IntTy}
    (x : JInt s) (y : JInt u) (mode : Rounding)
    (run : Jl (JInt result)) (hdiff : s.signed ≠ u.signed)
    (hrun : run = if y.val = 0 then .error .divideError
      else .ok (JInt.wrap result (rounded x.val y.val mode)))
    (hrel : ∀ q, y.val ≠ 0 →
      (RoundedValue x.val y.val mode q ↔ q = rounded x.val y.val mode)) :
    RoundedOutcome run x.val y.val mode ∧
    RoundedNativeFinalOutcome s u run x.val y.val mode := by
  have hover : ¬ RoundedSignedQuotientOverflow s u result x.val y.val := by
    intro h
    exact hdiff (h.1.trans h.2.1.symm)
  constructor
  · constructor
    · intro hy
      rw [hrun, ite_eq_left hy]
    · intro hy
      have hsuccess : run = .ok (JInt.wrap result (rounded x.val y.val mode)) := by
        rw [hrun, ite_eq_right hy]
      refine ⟨?_, ?_, ?_⟩
      · intro q hq hfit
        have hqeq := (hrel q hy).mp hq
        refine ⟨JInt.wrap result (rounded x.val y.val mode), hsuccess, ?_⟩
        change wrapInt result (rounded x.val y.val mode) = q
        rw [← hqeq]
        exact wrapInt_of_inRange result q hfit
      · intro out hout
        have heq : out = JInt.wrap result (rounded x.val y.val mode) :=
          Except.ok.inj (hout.symm.trans hsuccess)
        exact ⟨rounded x.val y.val mode, (hrel _ hy).mpr rfl,
          congrArg (fun z : JInt result => z.val) heq⟩
      · intro e he
        rw [hsuccess] at he
        cases he
  · refine ⟨x.property, y.property, ?_, ?_⟩
    · intro hbad
      rcases hbad with hy | hbad
      · rw [hrun, ite_eq_left hy]
      · exact False.elim (hover hbad)
    · intro hy _
      refine ⟨rounded x.val y.val mode,
        JInt.wrap result (rounded x.val y.val mode), (hrel _ hy).mpr rfl, ?_, rfl⟩
      rw [hrun, ite_eq_right hy]

theorem g2PromoteSameSign {t s : IntTy} (hs : t.signed = s.signed) :
    (t.promote s).signed = t.signed := by
  cases t <;> cases s <;> first | rfl | contradiction

theorem g2MixedSameSignOutcomes {t s : IntTy} (x : JInt t) (y : JInt s)
    (mode : Rounding) (hs : t.signed = s.signed)
    (hRel : ∀ (a b q : Int) (mode : Rounding), b ≠ 0 →
      (RoundedValue a b mode q ↔ q = rounded a b mode)) :
    RoundedOutcome (JuliaLean.base.div.mixedDivRoundSameSign x y (sourceRoundingMode mode))
      x.val y.val mode ∧
    RoundedNativeFinalOutcome t s
      (JuliaLean.base.div.mixedDivRoundSameSign x y (sourceRoundingMode mode))
      x.val y.val mode := by
  let a := JuliaLean.base.int.widenTo (t.promote s) x
  let b := JuliaLean.base.int.widenTo (t.promote s) y
  have ha : a.val = x.val := by
    rw [show a.val = wrapInt (t.promote s) x.val from rfl,
      widen_promote_left hs]
  have hb : b.val = y.val := by
    rw [show b.val = wrapInt (t.promote s) y.val from rfl,
      widen_promote_right hs]
  have hout := g2SameTypeOutcomes a b mode (fun q hnonzero => hRel _ _ q mode hnonzero)
  change RoundedOutcome (JuliaLean.base.div.mixedDivRoundSameSign x y (sourceRoundingMode mode))
      a.val b.val mode ∧
    RoundedNativeFinalOutcome (t.promote s) (t.promote s)
      (JuliaLean.base.div.mixedDivRoundSameSign x y (sourceRoundingMode mode))
      a.val b.val mode at hout
  rw [ha, hb] at hout
  have hpo := g2PromoteSameSign hs
  have hov : RoundedSignedQuotientOverflow t s (t.promote s) x.val y.val ↔
      RoundedSignedQuotientOverflow (t.promote s) (t.promote s) (t.promote s)
        x.val y.val := by
    simp only [RoundedSignedQuotientOverflow, hpo, hs]
  refine ⟨hout.1, x.property, y.property, ?_, ?_⟩
  · intro hbad
    exact hout.2.2.2.1 (hbad.imp_right hov.mp)
  · intro hy hbad
    exact hout.2.2.2.2 hy (fun h => hbad (hov.mpr h))


theorem g2SameSignDispatchOutcomes
    (hRel : ∀ (a b q : Int) (mode : Rounding), b ≠ 0 →
      (RoundedValue a b mode q ↔ q = rounded a b mode))
    {t s : IntTy} (a : JInt t) (b : JInt s) (r : Rounding)
    (hs : t.signed = s.signed) :
    RoundedOutcome (JuliaLean.base.div.divBitIntegerMixedMode a b (sourceRoundingMode r))
      a.val b.val r ∧
    RoundedNativeFinalOutcome t s
      (JuliaLean.base.div.divBitIntegerMixedMode a b (sourceRoundingMode r)) a.val b.val r := by
  cases t <;> cases s <;> try contradiction
  all_goals exact g2MixedSameSignOutcomes a b r rfl hRel

theorem g2SignedUnsignedDispatchOutcomes
    (hSU : g2SignedUnsignedRoundedFormula)
    (hRel : ∀ (a b q : Int) (mode : Rounding), b ≠ 0 →
      (RoundedValue a b mode q ↔ q = rounded a b mode))
    {t s : IntTy} (a : JInt t) (b : JInt s) (r : Rounding)
    (ht : t.signed = true) (hs : s.signed = false) :
    RoundedOutcome (JuliaLean.base.div.divBitIntegerMixedMode a b (sourceRoundingMode r))
      a.val b.val r ∧
    RoundedNativeFinalOutcome t s
      (JuliaLean.base.div.divBitIntegerMixedMode a b (sourceRoundingMode r)) a.val b.val r := by
  cases t <;> cases s <;> try contradiction
  all_goals
    exact g2MixedOutcomesOfFormula a b r _ (by decide)
      (hSU _ _ rfl rfl a b r) (fun q hb => hRel _ _ q r hb)

theorem g2UnsignedSignedDispatchOutcomes
    (hUS : g2UnsignedSignedRoundedFormula)
    (hRel : ∀ (a b q : Int) (mode : Rounding), b ≠ 0 →
      (RoundedValue a b mode q ↔ q = rounded a b mode))
    {t s : IntTy} (a : JInt t) (b : JInt s) (r : Rounding)
    (ht : t.signed = false) (hs : s.signed = true) :
    RoundedOutcome (JuliaLean.base.div.divBitIntegerMixedMode a b (sourceRoundingMode r))
      a.val b.val r ∧
    RoundedNativeFinalOutcome t s
      (JuliaLean.base.div.divBitIntegerMixedMode a b (sourceRoundingMode r)) a.val b.val r := by
  cases t <;> cases s <;> try contradiction
  all_goals
    exact g2MixedOutcomesOfFormula a b r _ (by decide)
      (hUS _ _ rfl rfl a b r) (fun q hb => hRel _ _ q r hb)

theorem g2NativeRounded_of_branch_formulas
    (hSU : g2SignedUnsignedRoundedFormula)
    (hUS : g2UnsignedSignedRoundedFormula)
    (hRel : ∀ (a b q : Int) (mode : Rounding), b ≠ 0 →
      (RoundedValue a b mode q ↔ q = rounded a b mode)) :
    ∀ {t s : IntTy} (a : JInt t) (b : JInt s) (r : Rounding),
      RoundedOutcome (JuliaLean.base.div.divBitIntegerMixedMode a b (sourceRoundingMode r))
        a.val b.val r ∧
      RoundedNativeFinalOutcome t s
        (JuliaLean.base.div.divBitIntegerMixedMode a b (sourceRoundingMode r)) a.val b.val r := by
  intro t s a b r
  by_cases heq : t.signed = s.signed
  · exact g2SameSignDispatchOutcomes hRel a b r heq
  · by_cases ht : t.signed = true
    · have hs : s.signed = false :=
        Bool.eq_false_iff.mpr (fun h => heq (ht.trans h.symm))
      exact g2SignedUnsignedDispatchOutcomes hSU hRel a b r ht hs
    · have htfalse : t.signed = false := Bool.eq_false_iff.mpr ht
      have hs : s.signed = true := by
        cases hss : s.signed with
        | false => exact False.elim (heq (htfalse.trans hss.symm))
        | true => rfl
      exact g2UnsignedSignedDispatchOutcomes hUS hRel a b r htfalse hs

theorem g2RoundedFromZero (a b : Int) (hb : b ≠ 0) :
    rounded a b .fromZero =
      if (a < 0) = (b < 0) then -((-a).fdiv b) else a.fdiv b := by
  rw [g2Fdiv_eq_tdiv_sub a b hb, g2Cdiv_eq_tdiv_add a b hb]
  unfold rounded
  by_cases hs : (a < 0) = (b < 0) <;> by_cases hr : a.tmod b = 0 <;>
    simp only [hs, hr, ne_eq, not_true_eq_false, not_false_eq_true, and_self,
      and_false, and_true, ite_true, ite_false, Int.add_zero, Int.sub_zero,
      Int.sub_eq_add_neg, Int.neg_zero]


end JuliaLean.Derived.Topic10.Group2

namespace JuliaLean.Derived.Topic10.Group2
open JuliaLean JuliaLean.base.rational
open JuliaLean.Proofs.base.rational.ComparisonAndRoundingLemmas

def g20NearestRounding : JuliaLean.base.div.NearestMode → Rounding
  | .Nearest => .nearest
  | .NearestTiesAway => .nearestAway
  | .NearestTiesUp => .nearestUp

def g20NearestRawAnswer (a b : Int) (mode : JuliaLean.base.div.NearestMode) : Int :=
  let q := a.tdiv b
  let r := a.tmod b
  let tie := if mode = .Nearest then decide (b.tmod 2 ≠ 0) || decide (q % 2 = 0)
    else decide (b.tmod 2 ≠ 0)
  let tieNeg := if mode = .NearestTiesUp then true else tie
  if 0 ≤ a then
    if 0 ≤ b then
      if b.tdiv 2 + JuliaLean.base.div.boolInt tie ≤ r then q + 1 else q
    else if -(b.tdiv 2) + JuliaLean.base.div.boolInt tieNeg ≤ r then q - 1 else q
  else if 0 ≤ b then
    if r ≤ -(b.tdiv 2) - JuliaLean.base.div.boolInt tieNeg then q - 1 else q
  else if r ≤ b.tdiv 2 - JuliaLean.base.div.boolInt tie then q + 1 else q

theorem g20NearestRawAnswer_eq_rounded (a b : Int) (hb : b ≠ 0)
    (mode : JuliaLean.base.div.NearestMode) :
    g20NearestRawAnswer a b mode = rounded a b (g20NearestRounding mode) := by
  let q := a.tdiv b
  let r := a.tmod b
  have hquad := g2NearestQuadrantRaw a b q r hb rfl
  cases mode
  · let tie := decide (b.tmod 2 ≠ 0) || decide (q % 2 = 0)
    have hstep := hquad tie tie tie tie
      (if q % 2 = 0 then q else q + if (a < 0) ≠ (b < 0) then -1 else 1)
      (fun hm2 => by simp [tie, hm2])
      (fun hm2 => by
        have hodd : decide (b.tmod 2 ≠ 0) = false :=
          decide_eq_false (not_not_intro hm2)
        simp only [tie, hodd, Bool.false_or]
        by_cases hqeven : q % 2 = 0 <;>
          by_cases haneg : a < 0 <;> by_cases hbneg : b < 0 <;>
          simp [hqeven, haneg, hbneg] <;> omega)
    simpa only [g20NearestRawAnswer, g20NearestRounding, rounded,
      reduceCtorEq, ite_true, ite_false] using hstep
  · let odd := decide (b.tmod 2 ≠ 0)
    have hstep := hquad odd odd odd odd
      (q + if (a < 0) ≠ (b < 0) then -1 else 1)
      (fun hm2 => by simp [odd, hm2])
      (fun hm2 => by
        have hodd : odd = false := decide_eq_false (not_not_intro hm2)
        by_cases haneg : a < 0 <;> by_cases hbneg : b < 0 <;>
          simp [hodd, haneg, hbneg] <;> omega)
    simpa only [g20NearestRawAnswer, g20NearestRounding, rounded,
      reduceCtorEq, ite_true, ite_false] using hstep
  · let odd := decide (b.tmod 2 ≠ 0)
    have hstep := hquad odd true true odd
      (if (if (a < 0) ≠ (b < 0) then (-1 : Int) else 1) < 0 then q
       else q + if (a < 0) ≠ (b < 0) then -1 else 1)
      (fun hm2 => by simp [odd, hm2])
      (fun hm2 => by
        have hodd : odd = false := decide_eq_false (not_not_intro hm2)
        by_cases haneg : a < 0 <;> by_cases hbneg : b < 0 <;>
          simp [hodd, haneg, hbneg] <;> omega)
    simpa only [g20NearestRawAnswer, g20NearestRounding, rounded,
      reduceCtorEq, ite_true, ite_false] using hstep

def g20USNearestRawAnswer (a b : Int) (mode : JuliaLean.base.div.NearestMode) : Int :=
  let q := a.tdiv b
  let r := a.tmod b
  let tie := if mode = .Nearest then decide (b.tmod 2 ≠ 0) || decide (q % 2 = 0)
    else decide (b.tmod 2 ≠ 0)
  let tieNeg := if mode = .NearestTiesUp then true else tie
  if 0 ≤ b then
    if b.tdiv 2 + JuliaLean.base.div.boolInt tie ≤ r then q + 1 else q
  else if -(b.tdiv 2) + JuliaLean.base.div.boolInt tieNeg ≤ r then q - 1 else q

theorem g20USNearestRawAnswer_eq_rounded (a b : Int) (ha : 0 ≤ a) (hb : b ≠ 0)
    (mode : JuliaLean.base.div.NearestMode) :
    g20USNearestRawAnswer a b mode = rounded a b (g20NearestRounding mode) := by
  simpa only [g20NearestRawAnswer, g20USNearestRawAnswer, ha, ite_true] using
    g20NearestRawAnswer_eq_rounded a b hb mode

def g20SUNearestRawAnswer (a b : Int) (mode : JuliaLean.base.div.NearestMode) : Int :=
  let q := a.tdiv b
  let r := a.tmod b
  let tie := if mode = .Nearest then decide (b.tmod 2 ≠ 0) || decide (q % 2 = 0)
    else decide (b.tmod 2 ≠ 0)
  let tieNeg := if mode = .NearestTiesUp then true else tie
  if 0 ≤ a then
    if b.tdiv 2 + JuliaLean.base.div.boolInt tie ≤ r then q + 1 else q
  else if r ≤ -(b.tdiv 2) - JuliaLean.base.div.boolInt tieNeg then q - 1 else q

theorem g20SUNearestRawAnswer_eq_rounded (a b : Int) (hbnonneg : 0 ≤ b) (hb : b ≠ 0)
    (mode : JuliaLean.base.div.NearestMode) :
    g20SUNearestRawAnswer a b mode = rounded a b (g20NearestRounding mode) := by
  simpa only [g20NearestRawAnswer, g20SUNearestRawAnswer, hbnonneg, ite_true] using
    g20NearestRawAnswer_eq_rounded a b hb mode


end JuliaLean.Derived.Topic10.Group2
