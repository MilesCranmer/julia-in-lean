import JuliaLean.Proofs.base.rational.DivgcdEffectsProofs
import JuliaLean.Proofs.base.rational.ConversionTiers
import JuliaLean.Proofs.base.rational.NativeOutcomeProofs

namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.Models1Group20
open JuliaLean.Reasonable

private theorem remainder_preserves_coprimality
    (floorMode : Bool) (n d k : Int)
    (hcop : Nat.gcd n.natAbs d.natAbs = 1) :
    Nat.gcd (RemainderMathematical floorMode n (d * k)).natAbs d.natAbs = 1 := by
  cases floorMode
  · simpa only [RemainderMathematical, Bool.false_eq_true, ↓reduceIte,
      Int.mul_assoc] using
      (Layer4.gcd_sub_mul_coprime n d (k * n.tdiv (d * k)) hcop)
  · simpa only [RemainderMathematical, ↓reduceIte, Int.mul_assoc] using
      (Layer4.gcd_sub_mul_coprime n d (k * n.fdiv (d * k)) hcop)

private theorem remainder_normalized_of_fields
    {t p : IntTy} (floorMode : Bool) (x : Rat t) (q : Rat p) (k : Int)
    (hx : Normalized x) (hden : q.den.val = x.den.val)
    (hnum : q.num.val = RemainderMathematical floorMode x.num.val (x.den.val * k)) :
    Normalized q := by
  change 0 ≤ q.den.val ∧ Nat.gcd q.num.val.natAbs q.den.val.natAbs = 1
  constructor
  · rw [hden]
    exact hx.1
  · rw [hnum, hden]
    exact remainder_preserves_coprimality floorMode x.num.val x.den.val k hx.2

private theorem remainder_denominator_positive
    {t : IntTy} (x : Rat t) (k : Int) (hx : Normalized x)
    (hnonzero : x.den.val * k ≠ 0) : 0 < x.den.val := by
  have hden : x.den.val ≠ 0 := by
    intro hz
    apply hnonzero
    rw [hz, Int.zero_mul]
  have hnonnegative : 0 ≤ x.den.val := hx.1
  omega

end JuliaLean.Proofs.base.rational.RemainingPart2

namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20 JuliaLean.base.div
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.rational.DivGcdCtorLemmas
open JuliaLean.Proofs.base.int
open JuliaLean.Derived.Topic10.Group2

private theorem remainingRemSameEquation {a b : IntTy}
    (hs : a.signed = b.signed) (x : JInt a) (y : JInt b) :
    remainderSameSign x y =
      if y.val = 0 then .error .divideError
      else .ok (JInt.lit (a.promote b) (x.val.tmod y.val)) := by
  have hpx : (JuliaLean.base.int.promoteSameSign x y).1.val = x.val := by
    change wrapInt (a.promote b) x.val = x.val
    exact wrapInt_of_inRange _ _
      ⟨Int.le_trans (min_ge_promote_same_sign hs).1 x.property.1,
        Int.le_trans x.property.2 (max_le_promote_left a b)⟩
  have hpy : (JuliaLean.base.int.promoteSameSign x y).2.val = y.val := by
    change wrapInt (a.promote b) y.val = y.val
    exact wrapInt_of_inRange _ _
      ⟨Int.le_trans (min_ge_promote_same_sign hs).2 y.property.1,
        Int.le_trans y.property.2 (max_le_promote_right a b)⟩
  change JuliaLean.base.int.remSame
    (JuliaLean.base.int.promoteSameSign x y).1
    (JuliaLean.base.int.promoteSameSign x y).2 = _
  rw [remSame_eq, hpx, hpy] <;> rfl

private theorem remainingRemSameValue {a b : IntTy}
    (hs : a.signed = b.signed) (x : JInt a) (y : JInt b) :
    (JInt.lit (a.promote b) (x.val.tmod y.val)).val =
      x.val.tmod y.val := by
  apply wrapInt_of_inRange
  have hfit := fits_between x (tmod_between x.val y.val)
  exact ⟨Int.le_trans (min_ge_promote_same_sign hs).1 hfit.1,
    Int.le_trans hfit.2 (max_le_promote_left a b)⟩

private theorem remainingRemSameOutcome {a b : IntTy}
    (hs : a.signed = b.signed) (x : JInt a) (y : JInt b) :
    (y.val = 0 → remainderSameSign x y = .error .divideError) ∧
    (y.val ≠ 0 → ∃ r, remainderSameSign x y = .ok r ∧
      r.val = x.val.tmod y.val) := by
  simp only [remainingRemSameEquation hs x y]
  refine ⟨?_, ?_⟩
  · intro hy
    exact if_pos hy
  · intro hy
    exact ⟨_, if_neg hy, remainingRemSameValue hs x y⟩

private theorem remainingUnsignedRemProjection {a b : IntTy}
    (ha : a.signed = false) (hb : b.signed = false)
    (x : JInt a) (y : JInt b) :
    remainderSameSign x y =
      (do let qr ← sameSignTruncDivrem x y; pure qr.2) := by
  rw [remainingRemSameEquation (ha.trans hb.symm) x y,
    g20UnsignedTruncDivrem_spec a b ha hb x y]
  rw [Int.tmod_eq_emod_of_nonneg (nonneg_of_unsigned ha x)]
  by_cases hy : y.val = 0 <;>
    simp only [hy, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] <;> rfl

private theorem remainingSURemProjection {s u : IntTy}
    (hu : u.signed = false) (x : JInt s) (y : JInt u) :
    JuliaLean.base.int.rem_BitSigned_Unsigned remainderSameSign x y =
      (do
        let qr ← JuliaLean.base.int.divrem_BitSigned_Unsigned
          @sameSignTruncDivrem x y
        pure qr.2) := by
  let ux := JuliaLean.base.int.unsigned (JuliaLean.base.int.abs x)
  have hp := remainingUnsignedRemProjection (toUnsigned_signed s) hu ux y
  change
    (do
      let r ← remainderSameSign ux y
      pure (JuliaLean.base.int.flipsign (JuliaLean.base.int.signed r) x)) =
    (do
      let qr ← (do
        let qr ← sameSignTruncDivrem ux y
        pure (JuliaLean.base.int.flipsign (JuliaLean.base.int.signed qr.1) x,
          JuliaLean.base.int.flipsign (JuliaLean.base.int.signed qr.2) x))
      pure qr.2)
  rw [hp]
  cases sameSignTruncDivrem ux y <;> rfl

private theorem remainingSURemOutcome {s u : IntTy}
    (hs : s.signed = true) (hu : u.signed = false)
    (x : JInt s) (y : JInt u) :
    (y.val = 0 →
      JuliaLean.base.int.rem_BitSigned_Unsigned remainderSameSign x y =
        .error .divideError) ∧
    (y.val ≠ 0 → ∃ r,
      JuliaLean.base.int.rem_BitSigned_Unsigned remainderSameSign x y = .ok r ∧
      r.val = x.val.tmod y.val) := by
  simp only [remainingSURemProjection hu x y]
  obtain ⟨q, r, hrun, _hq, hr⟩ := divrem_BitSigned_Unsigned_form
    @sameSignTruncDivrem g20UnsignedTruncDivrem_spec hs hu x y
  simp only [hrun]
  refine ⟨?_, ?_⟩
  · intro hy
    simp only [hy, ↓reduceIte, Bind.bind, Except.bind]
  · intro hy
    refine ⟨r, ?_, hr hy⟩
    simp only [hy, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem remainingUSRemProjection {u s : IntTy}
    (hu : u.signed = false) (x : JInt u) (y : JInt s) :
    JuliaLean.base.int.rem_Unsigned_BitSigned remainderSameSign x y =
      (do
        let qr ← JuliaLean.base.int.divrem_Unsigned_BitSigned
          @sameSignTruncDivrem x y
        pure qr.2) := by
  let uy := JuliaLean.base.int.unsigned (JuliaLean.base.int.abs y)
  have hp := remainingUnsignedRemProjection hu (toUnsigned_signed s) x uy
  change remainderSameSign x uy =
    (do
      let qr ← (do
        let qr ← sameSignTruncDivrem x uy
        pure (JuliaLean.base.int.unsigned
          (JuliaLean.base.int.flipsign (JuliaLean.base.int.signed qr.1) y),
          qr.2))
      pure qr.2)
  rw [hp]
  cases sameSignTruncDivrem x uy <;> rfl

private theorem remainingUSRemOutcome {u s : IntTy}
    (hu : u.signed = false) (hs : s.signed = true)
    (x : JInt u) (y : JInt s) :
    (y.val = 0 →
      JuliaLean.base.int.rem_Unsigned_BitSigned remainderSameSign x y =
        .error .divideError) ∧
    (y.val ≠ 0 → ∃ r,
      JuliaLean.base.int.rem_Unsigned_BitSigned remainderSameSign x y = .ok r ∧
      r.val = x.val.tmod y.val) := by
  simp only [remainingUSRemProjection hu x y, g20USDivrem hu hs x y]
  refine ⟨?_, ?_⟩
  · intro hy
    simp only [hy, ↓reduceIte, Bind.bind, Except.bind]
  · intro hy
    refine ⟨_, ?_, g20USRemValue hu hs x y⟩
    simp only [hy, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem remainingRemainderRemNative_spec {a b : IntTy}
    (x : JInt a) (y : JInt b) :
    (y.val = 0 → remainderRemNative x y = .error .divideError) ∧
    (y.val ≠ 0 → ∃ r, remainderRemNative x y = .ok r ∧
      r.val = x.val.tmod y.val) := by
  have step (same left : Bool) (hs : same = (a.signed == b.signed))
      (hl : left = a.signed) :
      (y.val = 0 → remainderRemNative.dispatch x y same left = .error .divideError) ∧
      (y.val ≠ 0 → ∃ r, remainderRemNative.dispatch x y same left = .ok r ∧
        r.val = x.val.tmod y.val) := by
    cases ha : a.signed <;> cases hb : b.signed <;>
      rw [ha, hb] at hs <;> rw [ha] at hl <;> subst same <;> subst left
    · exact remainingRemSameOutcome (ha.trans hb.symm) x y
    · exact remainingUSRemOutcome ha hb x y
    · exact remainingSURemOutcome ha hb x y
    · exact remainingRemSameOutcome (ha.trans hb.symm) x y
  exact step _ _ rfl rfl

end JuliaLean.Proofs.base.rational.RemainingPart2

namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.base.rational JuliaLean.base.div
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.int
open JuliaLean.Derived.Topic10.Group2

private theorem remainingFmodBalance (a b : Int) :
    a.fdiv b * b + a.fmod b = a := by
  have h := Int.ediv_mul_add_emod a b
  rw [Int.fdiv_eq_ediv, Int.fmod_eq_emod]
  by_cases hc : 0 ≤ b ∨ b ∣ a
  · simp only [if_pos hc, Int.sub_zero, Int.add_zero]
    exact h
  · simp only [if_neg hc]
    rw [Int.sub_mul, Int.one_mul]
    omega

private theorem remainingSUModCorrection (a b : Int) (hb : 0 < b) :
    a.fmod b = a.tmod b + (if a.tmod b < 0 then b else 0) := by
  have hb0 : b ≠ 0 := by omega
  have hbn : ¬ b < 0 := by omega
  have hbounds := tmod_between a b
  have ht := Int.tdiv_mul_add_tmod a b
  have hf := remainingFmodBalance a b
  have hdiv := g2Fdiv_eq_tdiv_sub a b hb0
  by_cases ha : a < 0 <;> by_cases hr : a.tmod b = 0
  all_goals
    simp [ha, hbn, hr] at hdiv
    rw [hdiv] at hf
    simp (config := { failIfUnchanged := false }) only
      [Int.sub_mul, Int.one_mul, Int.zero_mul, Int.sub_zero] at hf
    split <;> omega

private theorem remainingUSModCorrection (a b : Int)
    (ha : 0 ≤ a) (hb : b ≠ 0) :
    a.fmod b = a.tmod b +
      (if a.tmod b ≠ 0 ∧ b < 0 then b else 0) := by
  have han : ¬ a < 0 := by omega
  have ht := Int.tdiv_mul_add_tmod a b
  have hf := remainingFmodBalance a b
  have hdiv := g2Fdiv_eq_tdiv_sub a b hb
  by_cases hbn : b < 0 <;> by_cases hr : a.tmod b = 0
  all_goals
    simp [han, hbn, hr] at hdiv
    rw [hdiv] at hf
    simp (config := { failIfUnchanged := false }) only
      [Int.sub_mul, Int.one_mul, Int.zero_mul, Int.sub_zero] at hf
    simp only [hr, hbn, ne_eq, not_true_eq_false, not_false_eq_true,
      and_true, and_false, false_and, true_and, ↓reduceIte]
    omega

private theorem remainingUSRemFitsSigned {u s : IntTy}
    (hu : u.signed = false) (hs : s.signed = true)
    (x : JInt u) (y : JInt s) (hy : y.val ≠ 0) :
    (u.promote s.toUnsigned).toSigned.min ≤ x.val.tmod y.val ∧
      x.val.tmod y.val ≤ (u.promote s.toUnsigned).toSigned.max := by
  have heq : (u.promote s.toUnsigned).toSigned = u.toSigned.promote s := by
    cases u <;> cases s <;>
      simp_all [IntTy.signed, IntTy.toSigned, IntTy.toUnsigned,
        IntTy.promote, IntTy.bits]
  rw [heq]
  have hsig : u.toSigned.signed = s.signed := by
    rw [hs]
    cases u <;> rfl
  have hmin := (min_ge_promote_same_sign hsig).2
  have hmax := max_le_promote_right u.toSigned s
  have hmin0 := min_le_zero (u.toSigned.promote s)
  have hsmin := max_lt_neg_min_of_signed hs
  have hyrange := y.property
  have hx0 := nonneg_of_unsigned hu x
  have hrange := tmod_between x.val y.val
  have hremabs : (x.val.tmod y.val).natAbs < y.val.natAbs := by
    rw [Int.natAbs_tmod]
    exact Nat.mod_lt _ (by omega)
  omega

private theorem remainingUSRemSignedValue {u s : IntTy}
    (hu : u.signed = false) (hs : s.signed = true)
    (x : JInt u) (y : JInt s) (hy : y.val ≠ 0) :
    (JuliaLean.base.int.signed
      (JuliaLean.base.int.lit (u.promote s.toUnsigned)
        (x.val.tmod y.val))).val = x.val.tmod y.val := by
  rw [signed_val, g20USRemValue hu hs x y]
  exact wrapInt_of_inRange _ _ (remainingUSRemFitsSigned hu hs x y hy)

end JuliaLean.Proofs.base.rational.RemainingPart2

namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.base.rational JuliaLean.base.div
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.int

private theorem remainingSamePromotedLeft {a b : IntTy}
    (hs : a.signed = b.signed) (x : JInt a) :
    (JInt.lit (a.promote b) x.val).val = x.val := by
  exact wrapInt_of_inRange _ _
    ⟨Int.le_trans (min_ge_promote_same_sign hs).1 x.property.1,
      Int.le_trans x.property.2 (max_le_promote_left a b)⟩

private theorem remainingSamePromotedRight {a b : IntTy}
    (hs : a.signed = b.signed) (y : JInt b) :
    (JInt.lit (a.promote b) y.val).val = y.val := by
  exact wrapInt_of_inRange _ _
    ⟨Int.le_trans (min_ge_promote_same_sign hs).2 y.property.1,
      Int.le_trans y.property.2 (max_le_promote_right a b)⟩

private theorem remainingModSameEquation {a b : IntTy}
    (hs : a.signed = b.signed) (x : JInt a) (y : JInt b) :
    modMixedSameSign x y =
      if y.val = 0 then .error .divideError
      else .ok (JInt.lit (a.promote b) (x.val.fmod y.val)) := by
  let px := (JuliaLean.base.int.promoteSameSign x y).1
  let py := (JuliaLean.base.int.promoteSameSign x y).2
  have hpx : px.val = x.val := remainingSamePromotedLeft hs x
  have hpy : py.val = y.val := remainingSamePromotedRight hs y
  have hpy0 : py.val = 0 ↔ y.val = 0 := by rw [hpy]
  have hp : JuliaLean.base.int.promoteSameSign x y = (px, py) :=
    (Prod.eta _).symm
  unfold modMixedSameSign
  change (let (u, v) := JuliaLean.base.int.promoteSameSign x y
          if (a.promote b).signed then
            JuliaLean.base.int.mod_BitSigned fldBitInteger u v
          else JuliaLean.base.int.mod_Unsigned u v) = _
  rw [hp]
  change (if (a.promote b).signed then
      JuliaLean.base.int.mod_BitSigned fldBitInteger px py
    else JuliaLean.base.int.mod_Unsigned px py) = _
  have finish (run : Jl (JInt (a.promote b)))
      (hzero : run = .error .divideError ↔ py.val = 0)
      (hok : ∀ r : JInt (a.promote b), run = .ok r ↔
        py.val ≠ 0 ∧ r.val = px.val.fmod py.val) :
      run = if y.val = 0 then .error .divideError
        else .ok (JInt.lit (a.promote b) (x.val.fmod y.val)) := by
    by_cases hz : y.val = 0
    · rw [if_pos hz]
      exact hzero.mpr (hpy0.mpr hz)
    · rw [if_neg hz]
      have hz' : py.val ≠ 0 := fun h => hz (hpy0.mp h)
      apply (hok _).mpr
      refine ⟨hz', ?_⟩
      rw [← hpx, ← hpy]
      exact wrapInt_of_inRange _ _ (fmod_fits px py hz')
  by_cases hsign : (a.promote b).signed = true
  · rw [if_pos hsign]
    have hfld : FldSpec (t := a.promote b) fldBitInteger := by
      intro u v hv_ne
      unfold fldBitInteger fld_same_numeric
      have hspec := ComparisonAndRoundingLemmas.divBitIntegerMode_spec u v .down
      dsimp only [sourceRoundingMode] at hspec
      by_cases hv0 : v.val = 0
      · rw [if_pos hv0]; exact hspec.1 hv0
      · rw [if_neg hv0]
        have hnot : ¬ ((a.promote b).signed = true ∧
            u.val = (a.promote b).min ∧ v.val = -1) := fun h => hv_ne h.2.2
        have hf := (ComparisonAndRoundingLemmas.rounded_fits_iff u v hv0 .down).mpr hnot
        obtain ⟨q, hq, hv⟩ := hspec.2.1 hv0 hf
        rw [hq]
        apply congrArg Except.ok
        apply Subtype.ext
        dsimp only [ComparisonAndRoundingLemmas.rounded] at hf hv
        exact hv.trans (lit_of_fits hf).symm
    have hmod := modSigned_proven.1 (a.promote b) hsign fldBitInteger hfld px py
    exact finish _ hmod.1 hmod.2
  · rw [if_neg hsign]
    have hmod := modUnsigned_proven (a.promote b) (Bool.eq_false_iff.mpr hsign) px py
    exact finish _ hmod.1 hmod.2

private theorem remainingModSameValue {a b : IntTy}
    (hs : a.signed = b.signed) (x : JInt a) (y : JInt b)
    (hy : y.val ≠ 0) :
    (JInt.lit (a.promote b) (x.val.fmod y.val)).val =
      x.val.fmod y.val := by
  let px := JInt.lit (a.promote b) x.val
  let py := JInt.lit (a.promote b) y.val
  have hpx : px.val = x.val := remainingSamePromotedLeft hs x
  have hpy : py.val = y.val := remainingSamePromotedRight hs y
  apply wrapInt_of_inRange
  rw [← hpx, ← hpy]
  exact fmod_fits px py (by rw [hpy]; exact hy)

private theorem remainingModSameOutcome {a b : IntTy}
    (hs : a.signed = b.signed) (x : JInt a) (y : JInt b) :
    (y.val = 0 → modMixedSameSign x y = .error .divideError) ∧
    (y.val ≠ 0 → ∃ r, modMixedSameSign x y = .ok r ∧
      r.val = x.val.fmod y.val) := by
  simp only [remainingModSameEquation hs x y]
  refine ⟨?_, ?_⟩
  · intro hy
    exact if_pos hy
  · intro hy
    exact ⟨_, if_neg hy, remainingModSameValue hs x y hy⟩

end JuliaLean.Proofs.base.rational.RemainingPart2

namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.base.rational JuliaLean.base.div
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.int

private theorem remainingModZeroLit (t : IntTy) :
    (JInt.lit t 0).val = 0 := by
  exact wrapInt_of_inRange _ _ ⟨min_le_zero t, zero_le_max t⟩

private theorem remainingModOneLit (t : IntTy) :
    (JInt.lit t 1).val = 1 := by
  exact wrapInt_of_inRange _ _
    ⟨Int.le_trans (min_le_zero t) (by omega), one_le_max t⟩

private theorem remainingModZeroValue {t : IntTy} (x : JInt t) :
    (JuliaLean.base.int.zero x).val = 0 := remainingModZeroLit t

private theorem remainingModOfBoolValue (t : IntTy) (b : Bool) :
    (JuliaLean.base.int.ofBool t b).val = (if b then 1 else 0) := by
  cases b
  · exact remainingModZeroLit t
  · exact remainingModOneLit t

private theorem remainingWrapCongruence (t : IntTy) {a b : Int}
    (h : a % ((2 ^ t.bits : Nat) : Int) =
      b % ((2 ^ t.bits : Nat) : Int)) :
    wrapInt t a = wrapInt t b := by
  cases t <;> simp only [wrapInt, IntTy.signed, IntTy.bits] at h ⊢ <;>
    simp at h ⊢ <;> omega

private theorem remainingEncodedIntegerValue (t : IntTy) (z : Int) :
    wrapInt t (if t.signed then (BitVec.ofInt t.bits z).toInt
      else ((BitVec.ofInt t.bits z).toNat : Int)) = wrapInt t z := by
  apply remainingWrapCongruence
  split
  · rw [BitVec.toInt_ofInt]
    exact Int.bmod_emod
  · have hpNat : 0 < (2 : Nat) ^ t.bits := Nat.two_pow_pos _
    have hp : 0 < ((2 ^ t.bits : Nat) : Int) := by omega
    rw [BitVec.toNat_ofInt,
      Int.toNat_of_nonneg (Int.emod_nonneg z (by omega)), Int.emod_emod]

private theorem remainingNativeAddValue {t : IntTy} (x y : JInt t) :
    (JuliaLean.base.int.add x y).val = wrapInt t (x.val + y.val) := by
  change wrapInt t
    (if t.signed then
      (BitVec.ofInt t.bits x.val + BitVec.ofInt t.bits y.val).toInt
    else ((BitVec.ofInt t.bits x.val + BitVec.ofInt t.bits y.val).toNat : Int)) = _
  simp only [← BitVec.ofInt_add]
  exact remainingEncodedIntegerValue t (x.val + y.val)

private theorem remainingNativeMulValue {t : IntTy} (x y : JInt t) :
    (JuliaLean.base.int.mulSame x y).val = wrapInt t (x.val * y.val) := by
  have hraw : (JuliaLean.base.int.mulSame x y).val =
      wrapInt t (if t.signed then
        (BitVec.ofInt t.bits x.val * BitVec.ofInt t.bits y.val).toInt
      else ((BitVec.ofInt t.bits x.val * BitVec.ofInt t.bits y.val).toNat : Int)) := by
    cases t <;> rfl
  rw [hraw]
  simp only [← BitVec.ofInt_mul]
  exact remainingEncodedIntegerValue t (x.val * y.val)

private theorem remainingWrapAddRight (t : IntTy) (a b : Int) :
    wrapInt t (a + wrapInt t b) = wrapInt t (a + b) := by
  calc
    wrapInt t (a + wrapInt t b) = wrapInt t (wrapInt t b + a) := by
      rw [Int.add_comm a]
    _ = wrapInt t (b + a) := wrapInt_add_left t b a
    _ = wrapInt t (a + b) := by rw [Int.add_comm b]

private theorem remainingBinopAddValue {s t : IntTy} (x : JInt s) (y : JInt t) :
    (JuliaLean.base.int.binop JuliaLean.base.int.add x y).val =
      wrapInt (s.promote t) (x.val + y.val) := by
  have hrun : JuliaLean.base.int.binop JuliaLean.base.int.add x y =
      JuliaLean.base.int.add (JuliaLean.base.int.remT (s.promote t) x)
        (JuliaLean.base.int.remT (s.promote t) y) := by
    unfold JuliaLean.base.int.binop
    split <;> rfl
  rw [hrun, remainingNativeAddValue, remT_val, remT_val,
    wrapInt_add_left, remainingWrapAddRight]

private theorem remainingNativeBoolProductValue {t : IntTy}
    (b : Bool) (y : JInt t) :
    (JuliaLean.base.int.mulSame (JuliaLean.base.int.ofBool t b)
      (JuliaLean.base.int.remT t y)).val = (if b then y.val else 0) := by
  rw [remainingNativeMulValue, remainingModOfBoolValue, remT_val, wrapInt_val]
  cases b
  · simp only [Bool.false_eq_true, ite_false, Int.zero_mul]
    exact wrapInt_of_inRange _ _ ⟨min_le_zero t, zero_le_max t⟩
  · simp only [ite_true, Int.one_mul]
    exact wrapInt_val y

private theorem remainingUnsignedBits (t : IntTy) : t.toUnsigned.bits ≤ t.bits := by
  cases t <;> decide

private theorem remainingSignedSign (t : IntTy) : t.toSigned.signed = true := by
  cases t <;> rfl

private theorem remainingUnsignedMax (t : IntTy) : t.max ≤ t.toUnsigned.max := by
  let x : JInt t := ⟨t.max,
    Int.le_trans (min_le_zero t) (zero_le_max t), Int.le_refl _⟩
  have h := natAbs_le_toUnsigned_max x
  change (t.max.natAbs : Int) ≤ t.toUnsigned.max at h
  rw [Int.natAbs_of_nonneg (zero_le_max t)] at h
  exact h

private theorem remainingFmodBounds (a b : Int) (hb : b ≠ 0) :
    (0 < b → 0 ≤ a.fmod b ∧ a.fmod b < b) ∧
      (b < 0 → b < a.fmod b ∧ a.fmod b ≤ 0) := by
  refine ⟨fun h => ⟨Int.fmod_nonneg_of_pos a h, Int.fmod_lt_of_pos a h⟩,
    fun h => ?_⟩
  have e := Int.neg_fmod_neg (-a) (-b)
  rw [Int.neg_neg, Int.neg_neg] at e
  have h1 := Int.fmod_nonneg_of_pos (-a) (show 0 < -b by omega)
  have h2 := Int.fmod_lt_of_pos (-a) (show 0 < -b by omega)
  omega

private theorem remainingSUModProgram {s u : IntTy} (x : JInt s) (y : JInt u) :
    modMixedSignedUnsigned x y = (do
      let r ← JuliaLean.base.int.rem_BitSigned_Unsigned remainderSameSign x y
      pure (JuliaLean.base.int.unsigned
        (JuliaLean.base.int.binop JuliaLean.base.int.add r
          (JuliaLean.base.int.mulSame
            (JuliaLean.base.int.ofBool u
              (JuliaLean.base.int.lt r (JuliaLean.base.int.zero r)))
            (JuliaLean.base.int.remT u y))))) := by
  cases s <;> cases u <;> rfl

private theorem remainingUSModProgram {u s : IntTy} (x : JInt u) (y : JInt s) :
    modMixedUnsignedSigned x y = (do
      let r ← JuliaLean.base.int.rem_Unsigned_BitSigned remainderSameSign x y
      let sr := JuliaLean.base.int.signed r
      pure (JuliaLean.base.int.binop JuliaLean.base.int.add sr
        (JuliaLean.base.int.mulSame
          (JuliaLean.base.int.ofBool s
            (!(JuliaLean.base.int.eq sr (JuliaLean.base.int.zero sr)) &&
              JuliaLean.base.int.lt y (JuliaLean.base.int.zero y)))
          (JuliaLean.base.int.remT s y)))) := by
  cases u <;> cases s <;> rfl

private theorem remainingSUModOutcome {s u : IntTy}
    (hs : s.signed = true) (hu : u.signed = false)
    (x : JInt s) (y : JInt u) :
    (y.val = 0 → modMixedSignedUnsigned x y = .error .divideError) ∧
    (y.val ≠ 0 → ∃ r, modMixedSignedUnsigned x y = .ok r ∧
      r.val = x.val.fmod y.val) := by
  have hr := remainingSURemOutcome hs hu x y
  refine ⟨?_, ?_⟩
  · intro hy
    rw [remainingSUModProgram, hr.1 hy]
    rfl
  · intro hy
    obtain ⟨r, hrun, hval⟩ := hr.2 hy
    rw [remainingSUModProgram, hrun]
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    refine ⟨_, rfl, ?_⟩
    rw [unsigned_val, remainingBinopAddValue,
      wrapInt_narrow (remainingUnsignedBits _), remainingNativeBoolProductValue,
      lt_eq, remainingModZeroValue, hval]
    simp only [decide_eq_true_eq]
    have hy0 := nonneg_of_unsigned hu y
    have hp : 0 < y.val := by omega
    rw [← remainingSUModCorrection x.val y.val hp]
    apply wrapInt_of_inRange
    have hf := (remainingFmodBounds x.val y.val hy).1 hp
    have hmin := min_le_zero ((s.toUnsigned.promote u).toSigned.promote u).toUnsigned
    have hmax := Int.le_trans
      (max_le_promote_right (s.toUnsigned.promote u).toSigned u)
      (remainingUnsignedMax ((s.toUnsigned.promote u).toSigned.promote u))
    have hymax := y.property.2
    omega

private theorem remainingUSModOutcome {u s : IntTy}
    (hu : u.signed = false) (hs : s.signed = true)
    (x : JInt u) (y : JInt s) :
    (y.val = 0 → modMixedUnsignedSigned x y = .error .divideError) ∧
    (y.val ≠ 0 → ∃ r, modMixedUnsignedSigned x y = .ok r ∧
      r.val = x.val.fmod y.val) := by
  have hr := remainingUSRemOutcome hu hs x y
  refine ⟨?_, ?_⟩
  · intro hy
    rw [remainingUSModProgram, hr.1 hy]
    rfl
  · intro hy
    obtain ⟨r, hrun, hval⟩ := hr.2 hy
    have hsv : (JuliaLean.base.int.signed r).val = x.val.tmod y.val := by
      rw [signed_val, hval]
      exact wrapInt_of_inRange _ _ (remainingUSRemFitsSigned hu hs x y hy)
    rw [remainingUSModProgram, hrun]
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    refine ⟨_, rfl, ?_⟩
    rw [remainingBinopAddValue, remainingNativeBoolProductValue,
      eq_eq, lt_eq, remainingModZeroValue, remainingModZeroValue, hsv]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq]
    have hx0 := nonneg_of_unsigned hu x
    rw [← remainingUSModCorrection x.val y.val hx0 hy]
    apply wrapInt_of_inRange
    have hsig : (u.promote s.toUnsigned).toSigned.signed = s.signed :=
      (remainingSignedSign _).trans hs.symm
    have hmin := (min_ge_promote_same_sign hsig).2
    have hmax := max_le_promote_right (u.promote s.toUnsigned).toSigned s
    have hmin0 := min_le_zero ((u.promote s.toUnsigned).toSigned.promote s)
    have hmax0 := zero_le_max ((u.promote s.toUnsigned).toSigned.promote s)
    have hyrange := y.property
    have hf := remainingFmodBounds x.val y.val hy
    by_cases hp : 0 < y.val
    · have h := hf.1 hp
      omega
    · have h := hf.2 (by omega)
      omega

private theorem remainingRemainderModNative_spec {a b : IntTy}
    (x : JInt a) (y : JInt b) :
    (y.val = 0 → remainderModNative x y = .error .divideError) ∧
    (y.val ≠ 0 → ∃ r, remainderModNative x y = .ok r ∧
      r.val = x.val.fmod y.val) := by
  have step (same left : Bool) (hs : same = (a.signed == b.signed))
      (hl : left = a.signed) :
      (y.val = 0 → remainderModNative.dispatch x y same left = .error .divideError) ∧
      (y.val ≠ 0 → ∃ r, remainderModNative.dispatch x y same left = .ok r ∧
        r.val = x.val.fmod y.val) := by
    cases ha : a.signed <;> cases hb : b.signed <;>
      rw [ha, hb] at hs <;> rw [ha] at hl <;> subst same <;> subst left
    · exact remainingModSameOutcome (ha.trans hb.symm) x y
    · exact remainingUSModOutcome ha hb x y
    · exact remainingSUModOutcome ha hb x y
    · exact remainingModSameOutcome (ha.trans hb.symm) x y
  exact step _ _ rfl rfl

end JuliaLean.Proofs.base.rational.RemainingPart2

namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.CoreLemmas

private theorem remainder_rem_result_signed (t s : IntTy) :
    (remainderRemResultTy t s).signed = t.signed := by
  cases t <;> cases s <;> rfl

private theorem remainder_fits_same_sign_left {t s : IntTy}
    (hs : t.signed = s.signed) (x : JInt t) :
    RemainderFits (t.promote s) x.val := by
  exact ⟨Int.le_trans (min_ge_promote_same_sign hs).1 x.property.1,
    Int.le_trans x.property.2 (max_le_promote_left t s)⟩

private theorem remainder_fits_same_sign_right {t s : IntTy}
    (hs : t.signed = s.signed) (y : JInt s) :
    RemainderFits (t.promote s) y.val := by
  exact ⟨Int.le_trans (min_ge_promote_same_sign hs).2 y.property.1,
    Int.le_trans y.property.2 (max_le_promote_right t s)⟩

private theorem remainder_checked_product {t s : IntTy} (a : JInt t) (b : JInt s) :
    (¬ (RemainderFits (t.promote s) a.val ∧
        RemainderFits (t.promote s) b.val) →
      RemainderInexact (JuliaLean.base.checked.checkedMulMixedBits a b)) ∧
    ((RemainderFits (t.promote s) a.val ∧
        RemainderFits (t.promote s) b.val) →
      (RemainderFits (t.promote s) (a.val * b.val) →
        ∃ out, JuliaLean.base.checked.checkedMulMixedBits a b = .ok out ∧
          out.val = a.val * b.val) ∧
      (¬ RemainderFits (t.promote s) (a.val * b.val) →
        RemainderOverflow (JuliaLean.base.checked.checkedMulMixedBits a b))) := by
  let i : Layer4.IntegerParameters (JInt t) := .bits t
  let j : Layer4.IntegerParameters (JInt s) := .bits s
  let p : Layer4.IntegerParameters (JInt (t.promote s)) := .bits (t.promote s)
  let m : Layer4.PromotionParameters i j p := .bits t s
  have h := Layer4.prom_checkedMulXY_spec m a b
  have heq : m.prom.checkedMulXY a b =
      JuliaLean.base.checked.checkedMulMixedBits a b := rfl
  constructor
  · intro hnot
    have hnot' : ¬ Layer4.FitsPair p a.val b.val := hnot
    obtain ⟨msg, herr⟩ := h.1 hnot'
    exact ⟨msg, by simpa only [heq] using herr⟩
  · intro hf
    have hf' : Layer4.FitsPair p a.val b.val := hf
    obtain ⟨hsuccess, herror⟩ := h.2 hf'
    constructor
    · intro hproduct
      obtain ⟨out, hout, hval⟩ := hsuccess hproduct
      exact ⟨out, by simpa only [heq] using hout, hval⟩
    · intro hproduct
      obtain ⟨msg, herr⟩ := herror hproduct
      exact ⟨msg, by simpa only [heq] using herr⟩

private theorem remainder_unsafe_promote {t s : IntTy} (n : JInt t) (d : JInt s)
    (hn : RemainderFits (t.promote s) n.val)
    (hd : RemainderFits (t.promote s) d.val) :
    ∃ q, unsafeRationalPromoteSource JuliaLean.base.checked.promoteBits n d = .ok q ∧
      q.num.val = n.val ∧ q.den.val = d.val := by
  let i : Layer4.IntegerParameters (JInt t) := .bits t
  let j : Layer4.IntegerParameters (JInt s) := .bits s
  let p : Layer4.IntegerParameters (JInt (t.promote s)) := .bits (t.promote s)
  let m : Layer4.PromotionParameters i j p := .bits t s
  have hf : Layer4.FitsPair p n.val d.val := ⟨hn, hd⟩
  obtain ⟨q, hq, hqn, hqd⟩ :=
    (Layer4.promoted_components_proven i j p m n d).1 hf
  exact ⟨q, hq, hqn, hqd⟩

private theorem remainder_tmod_mathematical (a b : Int) :
    a.tmod b = RemainderMathematical false a b := by
  have h := Int.tdiv_mul_add_tmod a b
  simp only [RemainderMathematical, Bool.false_eq_true, ↓reduceIte]
  rw [Int.mul_comm b (a.tdiv b)]
  omega

private theorem rational_rem_from_native_law
    (hrem : ∀ {a b : IntTy} (x : JInt a) (y : JInt b),
      (y.val = 0 → remainderRemNative x y = .error .divideError) ∧
      (y.val ≠ 0 → ∃ r, remainderRemNative x y = .ok r ∧
        r.val = x.val.tmod y.val)) :
    RationalRemIntegerNativeCorrect := by
  intro t s x y hx
  have hproduct := remainder_checked_product x.den y
  change
    (¬ (RemainderFits (t.promote s) x.den.val ∧
         RemainderFits (t.promote s) y.val) →
       RemainderInexact (rationalRemIntegerNative x y)) ∧
    ((RemainderFits (t.promote s) x.den.val ∧
        RemainderFits (t.promote s) y.val) →
      ¬ RemainderFits (t.promote s) (x.den.val * y.val) →
       RemainderOverflow (rationalRemIntegerNative x y)) ∧
    ((RemainderFits (t.promote s) x.den.val ∧
        RemainderFits (t.promote s) y.val) →
      RemainderFits (t.promote s) (x.den.val * y.val) →
      (x.den.val * y.val = 0 →
        rationalRemIntegerNative x y = .error .divideError) ∧
      (x.den.val * y.val ≠ 0 →
        ∃ q, rationalRemIntegerNative x y = .ok q ∧ Normalized q ∧
          q.den.val = x.den.val ∧
          q.num.val = RemainderMathematical false x.num.val (x.den.val * y.val)))
  refine ⟨?_, ?_, ?_⟩
  · intro hcv
    obtain ⟨msg, herr⟩ := hproduct.1 hcv
    refine ⟨msg, ?_⟩
    simp only [rationalRemIntegerNative, herr, Bind.bind, Except.bind]
  · intro hcv hfit
    obtain ⟨msg, herr⟩ := (hproduct.2 hcv).2 hfit
    refine ⟨msg, ?_⟩
    simp only [rationalRemIntegerNative, herr, Bind.bind, Except.bind]
  · intro hcv hfit
    obtain ⟨product, hrun, hval⟩ := (hproduct.2 hcv).1 hfit
    constructor
    · intro hz
      have hzero : product.val = 0 := hval.trans hz
      have herr := (hrem x.num product).1 hzero
      simp only [rationalRemIntegerNative, hrun, herr, Bind.bind, Except.bind]
    · intro hnz
      have hnonzero : product.val ≠ 0 := by
        intro hz
        exact hnz (hval.symm.trans hz)
      obtain ⟨r, hr, hrv⟩ := (hrem x.num product).2 hnonzero
      have hsign : (remainderRemResultTy t (t.promote s)).signed = t.signed :=
        remainder_rem_result_signed t (t.promote s)
      obtain ⟨q, hq, hqn, hqd⟩ := remainder_unsafe_promote r x.den
        (remainder_fits_same_sign_left hsign r)
        (remainder_fits_same_sign_right hsign x.den)
      have hnum : q.num.val =
          RemainderMathematical false x.num.val (x.den.val * y.val) := by
        rw [hqn, hrv, hval]
        exact remainder_tmod_mathematical _ _
      refine ⟨q, ?_, remainder_normalized_of_fields false x q y.val hx hqd hnum,
        hqd, hnum⟩
      simp only [rationalRemIntegerNative, hrun, hr, hq, Bind.bind, Except.bind]

end JuliaLean.Proofs.base.rational.RemainingPart2

namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.CoreLemmas

private theorem remainder_mod_result_absorbs (t s : IntTy) :
    (remainderModResultTy t (t.promote s)).promote t =
      remainderModResultTy t (t.promote s) := by
  cases t <;> cases s <;> rfl

private theorem remainder_mod_result_max (t s : IntTy) :
    t.max ≤ (remainderModResultTy t (t.promote s)).max := by
  cases t <;> cases s <;> decide

private theorem remainder_fmod_mathematical (a b : Int) :
    a.fmod b = RemainderMathematical true a b := by
  have hfm : a.fdiv b * b + a.fmod b = a := by
    have h := Int.ediv_mul_add_emod a b
    rw [Int.fdiv_eq_ediv, Int.fmod_eq_emod]
    by_cases hc : 0 ≤ b ∨ b ∣ a
    · simp only [if_pos hc, Int.sub_zero, Int.add_zero]
      exact h
    · simp only [if_neg hc]
      rw [Int.sub_mul, Int.one_mul]
      omega
  simp only [RemainderMathematical, ↓reduceIte]
  rw [Int.mul_comm b (a.fdiv b)]
  omega

private theorem rational_mod_from_native_law
    (hmod : ∀ {a b : IntTy} (x : JInt a) (y : JInt b),
      (y.val = 0 → remainderModNative x y = .error .divideError) ∧
      (y.val ≠ 0 → ∃ r, remainderModNative x y = .ok r ∧
        r.val = x.val.fmod y.val)) :
    RationalModIntegerNativeCorrect := by
  intro t s x y hx
  have hproduct := remainder_checked_product x.den y
  change
    (¬ (RemainderFits (t.promote s) x.den.val ∧
         RemainderFits (t.promote s) y.val) →
       RemainderInexact (rationalModIntegerNative x y)) ∧
    ((RemainderFits (t.promote s) x.den.val ∧
        RemainderFits (t.promote s) y.val) →
      ¬ RemainderFits (t.promote s) (x.den.val * y.val) →
       RemainderOverflow (rationalModIntegerNative x y)) ∧
    ((RemainderFits (t.promote s) x.den.val ∧
        RemainderFits (t.promote s) y.val) →
      RemainderFits (t.promote s) (x.den.val * y.val) →
      (x.den.val * y.val = 0 →
        rationalModIntegerNative x y = .error .divideError) ∧
      (x.den.val * y.val ≠ 0 →
        ∃ q, rationalModIntegerNative x y = .ok q ∧ Normalized q ∧
          q.den.val = x.den.val ∧
          q.num.val = RemainderMathematical true x.num.val (x.den.val * y.val)))
  refine ⟨?_, ?_, ?_⟩
  · intro hcv
    obtain ⟨msg, herr⟩ := hproduct.1 hcv
    refine ⟨msg, ?_⟩
    simp only [rationalModIntegerNative, herr, Bind.bind, Except.bind]
  · intro hcv hfit
    obtain ⟨msg, herr⟩ := (hproduct.2 hcv).2 hfit
    refine ⟨msg, ?_⟩
    simp only [rationalModIntegerNative, herr, Bind.bind, Except.bind]
  · intro hcv hfit
    obtain ⟨product, hrun, hval⟩ := (hproduct.2 hcv).1 hfit
    constructor
    · intro hz
      have hzero : product.val = 0 := hval.trans hz
      have herr := (hmod x.num product).1 hzero
      simp only [rationalModIntegerNative, hrun, herr, Bind.bind, Except.bind]
    · intro hnz
      have hnonzero : product.val ≠ 0 := by
        intro hz
        exact hnz (hval.symm.trans hz)
      obtain ⟨r, hr, hrv⟩ := (hmod x.num product).2 hnonzero
      have hrfits : RemainderFits
          ((remainderModResultTy t (t.promote s)).promote t) r.val := by
        change ((remainderModResultTy t (t.promote s)).promote t).min ≤ r.val ∧
          r.val ≤ ((remainderModResultTy t (t.promote s)).promote t).max
        rw [remainder_mod_result_absorbs]
        exact r.property
      have hdfits : RemainderFits
          ((remainderModResultTy t (t.promote s)).promote t) x.den.val := by
        change ((remainderModResultTy t (t.promote s)).promote t).min ≤ x.den.val ∧
          x.den.val ≤ ((remainderModResultTy t (t.promote s)).promote t).max
        rw [remainder_mod_result_absorbs]
        exact ⟨Int.le_trans (min_le_zero _) hx.1,
          Int.le_trans x.den.property.2 (remainder_mod_result_max t s)⟩
      obtain ⟨q, hq, hqn, hqd⟩ := remainder_unsafe_promote r x.den hrfits hdfits
      have hnum : q.num.val =
          RemainderMathematical true x.num.val (x.den.val * y.val) := by
        rw [hqn, hrv, hval]
        exact remainder_fmod_mathematical _ _
      refine ⟨q, ?_, remainder_normalized_of_fields true x q y.val hx hqd hnum,
        hqd, hnum⟩
      simp only [rationalModIntegerNative, hrun, hr, hq, Bind.bind, Except.bind]

end JuliaLean.Proofs.base.rational.RemainingPart2

namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.base.rational
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.int

private theorem remainingNativeConvertSelf {t : IntTy} (x : JInt t) :
    JuliaLean.base.int.convert t x = .ok x := by
  unfold JuliaLean.base.int.convert
  rw [convert_of_fits x.property]

private theorem remainingNativeIszero {t : IntTy} (x : JInt t) :
    JuliaLean.base.intfuncs.bitsIszeroCall x = .ok (x.val == 0) := by
  change (Except.ok (JuliaLean.base.int.eq x (JuliaLean.base.int.zero x)) : Jl Bool) = _
  have hzero : (JuliaLean.base.int.zero x).val = 0 := by
    change wrapInt t 0 = 0
    exact wrapInt_of_inRange _ _ ⟨min_le_zero t, zero_le_max t⟩
  rw [eq_eq, hzero]
  by_cases hx : x.val = 0 <;> simp [hx]

private theorem remainingNativeSignbit {t : IntTy} (x : JInt t) :
    JuliaLean.base.int.signbit x = decide (x.val < 0) := by
  by_cases hs : t.signed = true
  · simp only [JuliaLean.base.int.signbit, hs, ↓reduceIte]
    change JuliaLean.base.int.lt x (JInt.lit .i64 0) = decide (x.val < 0)
    rw [lt_eq]
    rfl
  · have hu : t.signed = false := Bool.eq_false_iff.mpr hs
    simp only [JuliaLean.base.int.signbit, hu, Bool.false_eq_true, ↓reduceIte]
    change false = decide (x.val < 0)
    simp [Int.not_lt.mpr (nonneg_of_unsigned hu x)]

private theorem remainingNativePromoteSame {T : Type} (x y : T) :
    JuliaLean.base.intfuncs.promoteSamePair x y = (x, y) := by
  rfl

private theorem remainingNativeUnsafeSame {t : IntTy} (x y : JInt t) :
    unsafeRationalTypeSource (JInt t) (JuliaLean.base.int.convert t)
      (JuliaLean.base.int.convert t) x y = .ok (unsafeRationalSameSource x y) := by
  simp only [unsafeRationalTypeSource, remainingNativeConvertSelf,
    Bind.bind, Except.bind, Pure.pure, Except.pure] <;> rfl

end JuliaLean.Proofs.base.rational.RemainingPart2

namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.int

private theorem remainingLiteralSelf {t : IntTy} (x : JInt t) :
    JInt.lit t x.val = x := by
  apply Subtype.ext
  exact wrapInt_val x

private theorem remainingNativeConvertResult {t : IntTy} (r : Jl (JInt t)) :
    (do let q ← r; JuliaLean.base.int.convert t q) = r := by
  cases r <;> simp only [remainingNativeConvertSelf, Bind.bind, Except.bind]

private theorem remainingDivByUnsignedBridge {t : IntTy}
    (x : JInt t) (g : JInt t.toUnsigned) :
    JuliaLean.base.intfuncs.divByUnsigned t x g =
      (do
        let q ← JuliaLean.base.div.divBitIntegerMixedMode x g .ToZero
        JuliaLean.base.int.convert t q) := by
  cases t
  all_goals
    first
    | (change JuliaLean.base.int.div_BitSigned_Unsigned Layer4.unsignedDivide x g =
          (do
            let q ← JuliaLean.base.int.div_BitSigned_Unsigned Layer4.unsignedDivide x g
            JuliaLean.base.int.convert _ q)
       cases hrun : JuliaLean.base.int.div_BitSigned_Unsigned Layer4.unsignedDivide x g <;>
         simp only [hrun, remainingNativeConvertSelf, Bind.bind, Except.bind])
    | (change JuliaLean.base.int.divSame x g =
          (do
            let q ← JuliaLean.base.int.divSame
              (JuliaLean.base.int.promoteSameSign x g).1
              (JuliaLean.base.int.promoteSameSign x g).2
            JuliaLean.base.int.convert _ q)
       have hpx : (JuliaLean.base.int.promoteSameSign x g).1 = x := by
         apply Subtype.ext
         exact wrapInt_val x
       have hpy : (JuliaLean.base.int.promoteSameSign x g).2 = g := by
         apply Subtype.ext
         exact wrapInt_val g
       rw [hpx, hpy]
       exact (remainingNativeConvertResult (JuliaLean.base.int.divSame x g)).symm)

private theorem remainingDivgcdBitsOfMixedOk {t : IntTy}
    (x y a b : JInt t) (h : divgcdMixed x y = .ok (a, b)) :
    divgcdBits x y = .ok (a, b) := by
  let targetTy := t
  cases t
  all_goals
    have hpair : JuliaLean.base.int.promoteSameSign
        (JuliaLean.base.float.uabs x) (JuliaLean.base.float.uabs y) =
        (JuliaLean.base.float.uabs x, JuliaLean.base.float.uabs y) := by
      apply Prod.ext
      · apply Subtype.ext
        exact wrapInt_val (JuliaLean.base.float.uabs x)
      · apply Subtype.ext
        exact wrapInt_val (JuliaLean.base.float.uabs y)
    have h' := h
    simp only [divgcdMixed, hpair] at h'
    change (do
      let g ← JuliaLean.base.intfuncs.gcd_BitInteger
        (JuliaLean.base.float.uabs x) (JuliaLean.base.float.uabs y)
      let qx ← JuliaLean.base.div.divBitIntegerMixedMode x g .ToZero
      let qy ← JuliaLean.base.div.divBitIntegerMixedMode y g .ToZero
      let ax ← JuliaLean.base.int.convert targetTy qx
      let by_ ← JuliaLean.base.int.convert targetTy qy
      pure (ax, by_)) = .ok (a, b) at h'
    cases hg : JuliaLean.base.intfuncs.gcd_BitInteger
        (JuliaLean.base.float.uabs x) (JuliaLean.base.float.uabs y) with
    | error e =>
      simp only [hg, Bind.bind, Except.bind] at h'
      cases h'
    | ok g =>
      cases hqx : JuliaLean.base.div.divBitIntegerMixedMode x g .ToZero with
      | error e =>
        simp only [hg, hqx, Bind.bind, Except.bind] at h'
        cases h'
      | ok qx =>
        cases hqy : JuliaLean.base.div.divBitIntegerMixedMode y g .ToZero with
        | error e =>
          simp only [hg, hqx, hqy, Bind.bind, Except.bind] at h'
          cases h'
        | ok qy =>
          cases hcx : JuliaLean.base.int.convert targetTy qx with
          | error e =>
            simp only [hg, hqx, hqy, hcx, Bind.bind, Except.bind] at h'
            cases h'
          | ok ax =>
            cases hcy : JuliaLean.base.int.convert targetTy qy with
            | error e =>
              simp only [hg, hqx, hqy, hcx, hcy, Bind.bind, Except.bind] at h'
              cases h'
            | ok by_ =>
              have hp : (ax, by_) = (a, b) := by
                simpa only [hg, hqx, hqy, hcx, hcy, Bind.bind, Except.bind,
                  Pure.pure, Except.pure, Except.ok.injEq] using h'
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
              change (do
                let ax ← (do let g ← JuliaLean.base.intfuncs.gcd_BitInteger
                              (JuliaLean.base.float.uabs x) (JuliaLean.base.float.uabs y)
                             JuliaLean.base.intfuncs.divByUnsigned targetTy x g)
                let by_ ← (do let g ← JuliaLean.base.intfuncs.gcd_BitInteger
                               (JuliaLean.base.float.uabs x) (JuliaLean.base.float.uabs y)
                              JuliaLean.base.intfuncs.divByUnsigned targetTy y g)
                pure (ax, by_)) = .ok _
              simp only [hg, remainingDivByUnsignedBridge, hqx, hqy, hcx, hcy,
                Bind.bind, Except.bind, Pure.pure, Except.pure]

end JuliaLean.Proofs.base.rational.RemainingPart2

namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.int

private theorem remainingNativeDivgcdPositive {t : IntTy} (n d : JInt t)
    (hd : 0 < d.val) :
    ∃ a b, divgcdBits n d = .ok (a, b) ∧
      Nat.gcd a.val.natAbs b.val.natAbs = 1 ∧ 0 < b.val ∧
      a.val * d.val = n.val * b.val := by
  have hdne : d.val ≠ 0 := by omega
  have hgNat : 0 < Nat.gcd n.val.natAbs d.val.natAbs :=
    Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hdne)
  have hg : 0 < (Nat.gcd n.val.natAbs d.val.natAbs : Int) := by omega
  have h := JuliaLean.Derived.Topic10.Group2.Models1G20DivgcdNative_proven t t n d
  dsimp only at h
  rw [if_neg (by omega : (Nat.gcd n.val.natAbs d.val.natAbs : Int) ≠ 0)] at h
  obtain ⟨a, b, hab, han, hbd, hcop⟩ := h
  have hbpos : 0 < b.val := by
    apply Classical.byContradiction
    intro hn
    have hble : b.val ≤ 0 := by omega
    have hmul : b.val * (Nat.gcd n.val.natAbs d.val.natAbs : Int) ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg hble (by omega)
    rw [hbd] at hmul
    omega
  refine ⟨a, b, remainingDivgcdBitsOfMixedOk n d a b hab, hcop, hbpos, ?_⟩
  calc
    a.val * d.val = a.val * (b.val * (Nat.gcd n.val.natAbs d.val.natAbs : Int)) := by
      rw [hbd]
    _ = (a.val * (Nat.gcd n.val.natAbs d.val.natAbs : Int)) * b.val := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = n.val * b.val := by rw [han]

private theorem remainingNativeConstructorZero {t : IntTy} (n d : JInt t)
    (hn : n.val = 0) (hd : d.val = 0) :
    RemainderArgument (rationalSameBitsSource n d) := by
  unfold RemainderArgument
  simp only [rationalSameBitsSource, remainingNativeIszero, hn, hd,
    ↓reduceIte, Bind.bind, Except.bind, throwRationalZeroSource]
  exact ⟨_, rfl⟩

private theorem remainingNativeConstructorPositive {t : IntTy} (n d : JInt t)
    (hd : 0 < d.val) :
    ∃ q, rationalSameBitsSource n d = .ok q ∧ Normalized q ∧
      0 < q.den.val ∧ q.num.val * d.val = n.val * q.den.val := by
  have hdne : d.val ≠ 0 := by omega
  have hdtest : (d.val == 0) = false := by simp [hdne]
  by_cases hs : t.signed = true
  · obtain ⟨a, b, hrun, hcop, hb, hratio⟩ := remainingNativeDivgcdPositive n d hd
    have hbneg : ¬ b.val < 0 := by omega
    refine ⟨unsafeRationalSameSource a b, ?_, ?_, hb, hratio⟩
    · simp only [rationalSameBitsSource, remainingNativeIszero, hdtest,
        Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
        rationalConstructNonzero, hs, Bool.not_true,
        hrun, remainingNativeConvertSelf, remainingNativePromoteSame,
        checkedDenTypeSource, remainingNativeSignbit, hbneg,
        decide_false, jintOps, Pure.pure, Except.pure] <;> rfl
    · change 0 ≤ b.val ∧ Nat.gcd a.val.natAbs b.val.natAbs = 1
      exact ⟨by omega, hcop⟩
  · have hu : t.signed = false := Bool.eq_false_iff.mpr hs
    have hnnonneg : 0 ≤ n.val := nonneg_of_unsigned hu n
    have hnneg : ¬ n.val < 0 := by omega
    have hdneg : ¬ d.val < 0 := by omega
    have huN : (JuliaLean.base.float.uabs n).val = n.val := by
      rw [uabs_val, Int.natAbs_of_nonneg hnnonneg]
    have huD : (JuliaLean.base.float.uabs d).val = d.val := by
      rw [uabs_val, Int.natAbs_of_nonneg (by omega : 0 ≤ d.val)]
    obtain ⟨a, b, hrun, hcop, hb, hratio⟩ :=
      remainingNativeDivgcdPositive (JuliaLean.base.float.uabs n)
        (JuliaLean.base.float.uabs d) (by rw [huD]; exact hd)
    have hbounds : t.toUnsigned.min = t.min ∧ t.toUnsigned.max = t.max := by
      cases t <;> simp_all [IntTy.signed, IntTy.toUnsigned]
    have hafit : t.min ≤ a.val ∧ a.val ≤ t.max := by
      rw [← hbounds.1, ← hbounds.2]
      exact a.property
    have hbfit : t.min ≤ b.val ∧ b.val ≤ t.max := by
      rw [← hbounds.1, ← hbounds.2]
      exact b.property
    let an : JInt t := ⟨a.val, hafit⟩
    let bd : JInt t := ⟨b.val, hbfit⟩
    have hca : JuliaLean.base.int.convert t a = .ok an := by
      unfold JuliaLean.base.int.convert
      exact convert_of_fits hafit
    have hcb : JuliaLean.base.int.convert t b = .ok bd := by
      unfold JuliaLean.base.int.convert
      exact convert_of_fits hbfit
    refine ⟨unsafeRationalSameSource an bd, ?_, ?_, hb, ?_⟩
    · simp only [rationalSameBitsSource, remainingNativeIszero, hdtest,
        Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
        rationalConstructNonzero, hu, Bool.not_false,
        remainingNativeSignbit, hnneg, hdneg, decide_false,
        bne_self_eq_false, Bool.and_false, hrun, hca, hcb,
        remainingNativePromoteSame, remainingNativeUnsafeSame,
        Pure.pure, Except.pure]
    · change 0 ≤ b.val ∧ Nat.gcd a.val.natAbs b.val.natAbs = 1
      exact ⟨by omega, hcop⟩
    · change a.val * d.val = n.val * b.val
      simpa only [huN, huD] using hratio

private theorem remainingNativeConstructorForRemainders {t : IntTy} (n d : JInt t) :
    (n.val = 0 → d.val = 0 → RemainderArgument (rationalSameBitsSource n d)) ∧
    (0 < d.val → ∃ q, rationalSameBitsSource n d = .ok q ∧
      Normalized q ∧ 0 < q.den.val ∧ q.num.val * d.val = n.val * q.den.val) :=
  ⟨remainingNativeConstructorZero n d, remainingNativeConstructorPositive n d⟩

end JuliaLean.Proofs.base.rational.RemainingPart2

namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.CoreLemmas

private theorem integer_rem_result_absorbs (t s : IntTy) :
    (remainderRemResultTy (t.promote s) t).promote t =
      remainderRemResultTy (t.promote s) t := by
  cases t <;> cases s <;> rfl

private theorem integer_rem_result_max (t s : IntTy) :
    t.max ≤ (remainderRemResultTy (t.promote s) t).max := by
  cases t <;> cases s <;> decide

private theorem integer_mod_result_absorbs (t s : IntTy) :
    (remainderModResultTy (t.promote s) t).promote t =
      remainderModResultTy (t.promote s) t := by
  cases t <;> cases s <;> rfl

private theorem integer_mod_result_max (t s : IntTy) :
    t.max ≤ (remainderModResultTy (t.promote s) t).max := by
  cases t <;> cases s <;> decide

private theorem remainder_promote_pair {t s : IntTy} (n : JInt t) (d : JInt s)
    (hn : RemainderFits (t.promote s) n.val)
    (hd : RemainderFits (t.promote s) d.val) :
    ∃ np dp, JuliaLean.base.checked.promoteBits n d = .ok (np, dp) ∧
      np.val = n.val ∧ dp.val = d.val := by
  refine ⟨⟨n.val, hn⟩, ⟨d.val, hd⟩, ?_, rfl, rfl⟩
  change (do
    let np ← JInt.convert ((t.promote s).name) (t.promote s) n.val
    let dp ← JInt.convert ((t.promote s).name) (t.promote s) d.val
    pure (np, dp)) = .ok (⟨n.val, hn⟩, ⟨d.val, hd⟩)
  rw [convert_of_fits hn, convert_of_fits hd]
  rfl

private theorem integer_rem_from_native_laws
    (hrem : ∀ {a b : IntTy} (x : JInt a) (y : JInt b),
      (y.val = 0 → remainderRemNative x y = .error .divideError) ∧
      (y.val ≠ 0 → ∃ r, remainderRemNative x y = .ok r ∧
        r.val = x.val.tmod y.val))
    (hctor : ∀ {t : IntTy} (n d : JInt t),
      (n.val = 0 → d.val = 0 → RemainderArgument (rationalSameBitsSource n d)) ∧
      (0 < d.val → ∃ q, rationalSameBitsSource n d = .ok q ∧
        Normalized q ∧ 0 < q.den.val ∧ q.num.val * d.val = n.val * q.den.val)) :
    IntegerRemRationalNativeCorrect := by
  intro t s y x hx
  have hproduct := remainder_checked_product x.den y
  change
    (¬ (RemainderFits (t.promote s) x.den.val ∧
         RemainderFits (t.promote s) y.val) →
       RemainderInexact (integerRemRationalNative y x)) ∧
    ((RemainderFits (t.promote s) x.den.val ∧
        RemainderFits (t.promote s) y.val) →
      ¬ RemainderFits (t.promote s) (x.den.val * y.val) →
       RemainderOverflow (integerRemRationalNative y x)) ∧
    ((RemainderFits (t.promote s) x.den.val ∧
        RemainderFits (t.promote s) y.val) →
      RemainderFits (t.promote s) (x.den.val * y.val) →
      (x.num.val = 0 → integerRemRationalNative y x = .error .divideError) ∧
      (x.num.val ≠ 0 → x.den.val = 0 →
        RemainderArgument (integerRemRationalNative y x)) ∧
      (x.num.val ≠ 0 → 0 < x.den.val →
        ∃ q, integerRemRationalNative y x = .ok q ∧ Normalized q ∧
          0 < q.den.val ∧ q.num.val * x.den.val =
            RemainderMathematical false (x.den.val * y.val) x.num.val * q.den.val))
  refine ⟨?_, ?_, ?_⟩
  · intro hcv
    obtain ⟨msg, herr⟩ := hproduct.1 hcv
    refine ⟨msg, ?_⟩
    simp only [integerRemRationalNative, herr, Bind.bind, Except.bind]
  · intro hcv hfit
    obtain ⟨msg, herr⟩ := (hproduct.2 hcv).2 hfit
    refine ⟨msg, ?_⟩
    simp only [integerRemRationalNative, herr, Bind.bind, Except.bind]
  · intro hcv hfit
    obtain ⟨product, hrun, hval⟩ := (hproduct.2 hcv).1 hfit
    refine ⟨?_, ?_, ?_⟩
    · intro hz
      have herr := (hrem product x.num).1 hz
      simp only [integerRemRationalNative, hrun, herr, Bind.bind, Except.bind]
    · intro hnz hd0
      obtain ⟨r, hr, hrv⟩ := (hrem product x.num).2 hnz
      have hr0 : r.val = 0 := by
        rw [hrv, hval, hd0, Int.zero_mul]
        simp
      have hrfits : RemainderFits
          ((remainderRemResultTy (t.promote s) t).promote t) r.val := by
        change ((remainderRemResultTy (t.promote s) t).promote t).min ≤ r.val ∧
          r.val ≤ ((remainderRemResultTy (t.promote s) t).promote t).max
        rw [integer_rem_result_absorbs]
        exact r.property
      have hdfits : RemainderFits
          ((remainderRemResultTy (t.promote s) t).promote t) x.den.val := by
        change ((remainderRemResultTy (t.promote s) t).promote t).min ≤ x.den.val ∧
          x.den.val ≤ ((remainderRemResultTy (t.promote s) t).promote t).max
        rw [integer_rem_result_absorbs]
        exact ⟨Int.le_trans (min_le_zero _) hx.1,
          Int.le_trans x.den.property.2 (integer_rem_result_max t s)⟩
      obtain ⟨np, dp, hp, hnp, hdp⟩ := remainder_promote_pair r x.den hrfits hdfits
      obtain ⟨msg, he⟩ := (hctor np dp).1 (hnp.trans hr0) (hdp.trans hd0)
      refine ⟨msg, ?_⟩
      simp only [integerRemRationalNative, hrun, hr, rationalPromoteSource,
        hp, he, Bind.bind, Except.bind]
    · intro hnz hpos
      obtain ⟨r, hr, hrv⟩ := (hrem product x.num).2 hnz
      have hrfits : RemainderFits
          ((remainderRemResultTy (t.promote s) t).promote t) r.val := by
        change ((remainderRemResultTy (t.promote s) t).promote t).min ≤ r.val ∧
          r.val ≤ ((remainderRemResultTy (t.promote s) t).promote t).max
        rw [integer_rem_result_absorbs]
        exact r.property
      have hdfits : RemainderFits
          ((remainderRemResultTy (t.promote s) t).promote t) x.den.val := by
        change ((remainderRemResultTy (t.promote s) t).promote t).min ≤ x.den.val ∧
          x.den.val ≤ ((remainderRemResultTy (t.promote s) t).promote t).max
        rw [integer_rem_result_absorbs]
        exact ⟨Int.le_trans (min_le_zero _) hx.1,
          Int.le_trans x.den.property.2 (integer_rem_result_max t s)⟩
      obtain ⟨np, dp, hp, hnp, hdp⟩ := remainder_promote_pair r x.den hrfits hdfits
      obtain ⟨q, hq, hqn, hqd, hratio⟩ := (hctor np dp).2 (by rw [hdp]; exact hpos)
      refine ⟨q, ?_, hqn, hqd, ?_⟩
      · simp only [integerRemRationalNative, hrun, hr, rationalPromoteSource,
          hp, hq, Bind.bind, Except.bind]
      · rw [hdp, hnp, hrv, hval] at hratio
        rw [← remainder_tmod_mathematical]
        exact hratio

private theorem integer_mod_from_native_laws
    (hmod : ∀ {a b : IntTy} (x : JInt a) (y : JInt b),
      (y.val = 0 → remainderModNative x y = .error .divideError) ∧
      (y.val ≠ 0 → ∃ r, remainderModNative x y = .ok r ∧
        r.val = x.val.fmod y.val))
    (hctor : ∀ {t : IntTy} (n d : JInt t),
      (n.val = 0 → d.val = 0 → RemainderArgument (rationalSameBitsSource n d)) ∧
      (0 < d.val → ∃ q, rationalSameBitsSource n d = .ok q ∧
        Normalized q ∧ 0 < q.den.val ∧ q.num.val * d.val = n.val * q.den.val)) :
    IntegerModRationalNativeCorrect := by
  intro t s y x hx
  have hproduct := remainder_checked_product x.den y
  change
    (¬ (RemainderFits (t.promote s) x.den.val ∧
         RemainderFits (t.promote s) y.val) →
       RemainderInexact (integerModRationalNative y x)) ∧
    ((RemainderFits (t.promote s) x.den.val ∧
        RemainderFits (t.promote s) y.val) →
      ¬ RemainderFits (t.promote s) (x.den.val * y.val) →
       RemainderOverflow (integerModRationalNative y x)) ∧
    ((RemainderFits (t.promote s) x.den.val ∧
        RemainderFits (t.promote s) y.val) →
      RemainderFits (t.promote s) (x.den.val * y.val) →
      (x.num.val = 0 → integerModRationalNative y x = .error .divideError) ∧
      (x.num.val ≠ 0 → x.den.val = 0 →
        RemainderArgument (integerModRationalNative y x)) ∧
      (x.num.val ≠ 0 → 0 < x.den.val →
        ∃ q, integerModRationalNative y x = .ok q ∧ Normalized q ∧
          0 < q.den.val ∧ q.num.val * x.den.val =
            RemainderMathematical true (x.den.val * y.val) x.num.val * q.den.val))
  refine ⟨?_, ?_, ?_⟩
  · intro hcv
    obtain ⟨msg, herr⟩ := hproduct.1 hcv
    refine ⟨msg, ?_⟩
    simp only [integerModRationalNative, herr, Bind.bind, Except.bind]
  · intro hcv hfit
    obtain ⟨msg, herr⟩ := (hproduct.2 hcv).2 hfit
    refine ⟨msg, ?_⟩
    simp only [integerModRationalNative, herr, Bind.bind, Except.bind]
  · intro hcv hfit
    obtain ⟨product, hrun, hval⟩ := (hproduct.2 hcv).1 hfit
    refine ⟨?_, ?_, ?_⟩
    · intro hz
      have herr := (hmod product x.num).1 hz
      simp only [integerModRationalNative, hrun, herr, Bind.bind, Except.bind]
    · intro hnz hd0
      obtain ⟨r, hr, hrv⟩ := (hmod product x.num).2 hnz
      have hr0 : r.val = 0 := by
        rw [hrv, hval, hd0, Int.zero_mul]
        simp
      have hrfits : RemainderFits
          ((remainderModResultTy (t.promote s) t).promote t) r.val := by
        change ((remainderModResultTy (t.promote s) t).promote t).min ≤ r.val ∧
          r.val ≤ ((remainderModResultTy (t.promote s) t).promote t).max
        rw [integer_mod_result_absorbs]
        exact r.property
      have hdfits : RemainderFits
          ((remainderModResultTy (t.promote s) t).promote t) x.den.val := by
        change ((remainderModResultTy (t.promote s) t).promote t).min ≤ x.den.val ∧
          x.den.val ≤ ((remainderModResultTy (t.promote s) t).promote t).max
        rw [integer_mod_result_absorbs]
        exact ⟨Int.le_trans (min_le_zero _) hx.1,
          Int.le_trans x.den.property.2 (integer_mod_result_max t s)⟩
      obtain ⟨np, dp, hp, hnp, hdp⟩ := remainder_promote_pair r x.den hrfits hdfits
      obtain ⟨msg, he⟩ := (hctor np dp).1 (hnp.trans hr0) (hdp.trans hd0)
      refine ⟨msg, ?_⟩
      simp only [integerModRationalNative, hrun, hr, rationalPromoteSource,
        hp, he, Bind.bind, Except.bind]
    · intro hnz hpos
      obtain ⟨r, hr, hrv⟩ := (hmod product x.num).2 hnz
      have hrfits : RemainderFits
          ((remainderModResultTy (t.promote s) t).promote t) r.val := by
        change ((remainderModResultTy (t.promote s) t).promote t).min ≤ r.val ∧
          r.val ≤ ((remainderModResultTy (t.promote s) t).promote t).max
        rw [integer_mod_result_absorbs]
        exact r.property
      have hdfits : RemainderFits
          ((remainderModResultTy (t.promote s) t).promote t) x.den.val := by
        change ((remainderModResultTy (t.promote s) t).promote t).min ≤ x.den.val ∧
          x.den.val ≤ ((remainderModResultTy (t.promote s) t).promote t).max
        rw [integer_mod_result_absorbs]
        exact ⟨Int.le_trans (min_le_zero _) hx.1,
          Int.le_trans x.den.property.2 (integer_mod_result_max t s)⟩
      obtain ⟨np, dp, hp, hnp, hdp⟩ := remainder_promote_pair r x.den hrfits hdfits
      obtain ⟨q, hq, hqn, hqd, hratio⟩ := (hctor np dp).2 (by rw [hdp]; exact hpos)
      refine ⟨q, ?_, hqn, hqd, ?_⟩
      · simp only [integerModRationalNative, hrun, hr, rationalPromoteSource,
          hp, hq, Bind.bind, Except.bind]
      · rw [hdp, hnp, hrv, hval] at hratio
        rw [← remainder_fmod_mathematical]
        exact hratio

end JuliaLean.Proofs.base.rational.RemainingPart2

namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.base.rational JuliaLean.base.div
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.rational.ComparisonAndRoundingLemmas
open JuliaLean.Proofs.base.int
open JuliaLean.Derived.Topic10.Group2
open JuliaLean.Reasonable

private def remainingIdivAt {t p : IntTy} (x : Rat t) (c : Rat p)
    (run : Jl (JInt (gcdxIdivResultTy t p))) : Prop :=
  if c.num.val = 0 ∨ (t.signed = true ∧ p.signed = true ∧
      x.num.val = (divMixedResultTy t p).min ∧ c.num.val = -1) then
    run = .error .divideError
  else if x.den.val = 0 then
    run = .error .divideError
  else
    ∃ out, run = .ok out ∧ out.val =
      wrapInt (gcdxIdivResultTy t p)
        (x.num.val.tdiv c.num.val * c.den.val.tdiv x.den.val)

private theorem remainingSameTruncEquation {a b : IntTy}
    (hs : a.signed = b.signed) (x : JInt a) (y : JInt b) :
    mixedDivRoundSameSign x y .ToZero =
      if y.val = 0 ∨ ((a.promote b).signed = true ∧
          x.val = (a.promote b).min ∧ y.val = -1)
      then .error .divideError
      else .ok (JInt.wrap (a.promote b) (x.val.tdiv y.val)) := by
  have hx : (JuliaLean.base.int.promoteSameSign x y).1.val = x.val := by
    change wrapInt (a.promote b) x.val = x.val
    exact wrapInt_of_inRange _ _
      ⟨Int.le_trans (min_ge_promote_same_sign hs).1 x.property.1,
        Int.le_trans x.property.2 (max_le_promote_left a b)⟩
  have hy : (JuliaLean.base.int.promoteSameSign x y).2.val = y.val := by
    change wrapInt (a.promote b) y.val = y.val
    exact wrapInt_of_inRange _ _
      ⟨Int.le_trans (min_ge_promote_same_sign hs).2 y.property.1,
        Int.le_trans y.property.2 (max_le_promote_right a b)⟩
  change JuliaLean.base.int.divSame
    (JuliaLean.base.int.promoteSameSign x y).1
    (JuliaLean.base.int.promoteSameSign x y).2 = _
  rw [divSame_eq, hx, hy] <;> rfl

private theorem remainingPromoteSignedSame {a b : IntTy}
    (hs : a.signed = b.signed) : (a.promote b).signed = a.signed := by
  cases a <;> cases b <;> simp_all [IntTy.signed, IntTy.promote, IntTy.bits]

private theorem remainingMixedTruncEquation {a b : IntTy}
    (x : JInt a) (y : JInt b) :
    divBitIntegerMixedMode x y .ToZero =
      if y.val = 0 ∨ (a.signed = true ∧ b.signed = true ∧
          x.val = (divMixedResultTy a b).min ∧ y.val = -1)
      then .error .divideError
      else .ok (JInt.wrap (divMixedResultTy a b) (x.val.tdiv y.val)) := by
  have step (same left : Bool)
      (hs : same = (a.signed == b.signed)) (hl : left = a.signed) :
      let t := if same then a.promote b else if left then
        (a.toUnsigned.promote b).toSigned else (a.promote b.toUnsigned).toSigned.toUnsigned
      divBitIntegerMixedMode.go x y .ToZero same left =
        if y.val = 0 ∨ (a.signed = true ∧ b.signed = true ∧
            x.val = t.min ∧ y.val = -1)
        then .error .divideError
        else .ok (JInt.wrap t (x.val.tdiv y.val)) := by
    cases ha : a.signed <;> cases hb : b.signed <;>
      simp (config := { failIfUnchanged := false }) only [ha, hb] at hs hl
    all_goals
      first | change same = true at hs | change same = false at hs
      subst same
      subst left
      dsimp only [divBitIntegerMixedMode.go]
    · change mixedDivRoundSameSign x y .ToZero =
        (if y.val = 0 ∨ (false = true ∧ false = true ∧
            x.val = (a.promote b).min ∧ y.val = -1)
         then .error .divideError
         else .ok (JInt.wrap (a.promote b) (x.val.tdiv y.val)))
      have h := ha.trans hb.symm
      simpa only [ha, hb, remainingPromoteSignedSame h, Bool.false_eq_true,
        false_and, or_false] using remainingSameTruncEquation h x y
    · change mixedDivUnsignedSigned x y .ToZero =
        (if y.val = 0 ∨ (false = true ∧ true = true ∧
            x.val = (a.promote b.toUnsigned).toSigned.toUnsigned.min ∧ y.val = -1)
         then .error .divideError
         else .ok (JInt.wrap (a.promote b.toUnsigned).toSigned.toUnsigned (x.val.tdiv y.val)))
      simpa only [ha, hb, Bool.false_eq_true, false_and, or_false,
        sourceRoundingMode, rounded] using g20USDirectedToZero ha hb x y
    · change mixedDivSignedUnsigned x y .ToZero =
        (if y.val = 0 ∨ (true = true ∧ false = true ∧
            x.val = (a.toUnsigned.promote b).toSigned.min ∧ y.val = -1)
         then .error .divideError
         else .ok (JInt.wrap (a.toUnsigned.promote b).toSigned (x.val.tdiv y.val)))
      simpa only [ha, hb, Bool.false_eq_true, true_and, false_and, or_false] using
        g20SUToZero ha hb x y
    · change mixedDivRoundSameSign x y .ToZero =
        (if y.val = 0 ∨ (true = true ∧ true = true ∧
            x.val = (a.promote b).min ∧ y.val = -1)
         then .error .divideError
         else .ok (JInt.wrap (a.promote b) (x.val.tdiv y.val)))
      have h := ha.trans hb.symm
      simpa only [ha, hb, remainingPromoteSignedSame h, true_and] using
        remainingSameTruncEquation h x y
  exact step _ _ rfl rfl

private theorem remainingIdivFirstWidth (t p : IntTy) :
    (gcdxIdivResultTy t p).bits ≤ (divMixedResultTy t p).bits := by
  cases t <;> cases p <;> decide

private theorem remainingIdivSecondWidth (t p : IntTy) :
    (gcdxIdivResultTy t p).bits ≤ (divMixedResultTy p t).bits := by
  cases t <;> cases p <;> decide

private theorem remainingIdivWrapResidue (t : IntTy) (z : Int) :
    wrapInt t z % ((2 ^ t.bits : Nat) : Int) =
      z % ((2 ^ t.bits : Nat) : Int) := by
  cases t <;> simp only [wrapInt, IntTy.signed, IntTy.bits] <;> simp <;> omega

private theorem remainingIdivWrapMulLeft (t : IntTy) (a b : Int) :
    wrapInt t (wrapInt t a * b) = wrapInt t (a * b) := by
  apply remainingWrapCongruence
  rw [Int.mul_emod, remainingIdivWrapResidue, ← Int.mul_emod]

private theorem remainingIdivWrapMulRight (t : IntTy) (a b : Int) :
    wrapInt t (a * wrapInt t b) = wrapInt t (a * b) := by
  apply remainingWrapCongruence
  rw [Int.mul_emod, remainingIdivWrapResidue, ← Int.mul_emod]

private theorem remainingWrappedProduct {a b : IntTy} (x : JInt a) (y : JInt b) :
    (JuliaLean.base.int.binop JuliaLean.base.int.mulSame x y).val =
      wrapInt (a.promote b) (x.val * y.val) := by
  have hrun : JuliaLean.base.int.binop JuliaLean.base.int.mulSame x y =
      JuliaLean.base.int.mulSame (JuliaLean.base.int.remT (a.promote b) x)
        (JuliaLean.base.int.remT (a.promote b) y) := by
    unfold JuliaLean.base.int.binop
    split <;> rfl
  rw [hrun, remainingNativeMulValue, remT_val, remT_val,
    remainingIdivWrapMulLeft, remainingIdivWrapMulRight]

private theorem remainingIdivProduct (t p : IntTy) (n d : Int) :
    (JuliaLean.base.int.binop JuliaLean.base.int.mulSame
      (JInt.wrap (divMixedResultTy t p) n)
      (JInt.wrap (divMixedResultTy p t) d)).val =
        wrapInt (gcdxIdivResultTy t p) (n * d) := by
  rw [remainingWrappedProduct]
  change wrapInt (gcdxIdivResultTy t p)
    (wrapInt (divMixedResultTy t p) n * wrapInt (divMixedResultTy p t) d) = _
  rw [← remainingIdivWrapMulLeft, wrapInt_narrow (remainingIdivFirstWidth t p),
    remainingIdivWrapMulLeft]
  rw [← remainingIdivWrapMulRight, wrapInt_narrow (remainingIdivSecondWidth t p),
    remainingIdivWrapMulRight]

private theorem remainingIdivOutcome (t p : IntTy) (x : Rat t) (c : Rat p)
    (hx : Normalized x) :
    remainingIdivAt x c (gcdxIdivNative x c) := by
  have hden : ¬ (p.signed = true ∧ t.signed = true ∧
      c.den.val = (divMixedResultTy p t).min ∧ x.den.val = -1) := by
    intro h
    have hnonnegative : 0 ≤ x.den.val := hx.1
    omega
  unfold remainingIdivAt
  unfold gcdxIdivNative
  simp only [remainingMixedTruncEquation]
  simp only [hden, or_false]
  by_cases hn : c.num.val = 0 ∨ (t.signed = true ∧ p.signed = true ∧
      x.num.val = (divMixedResultTy t p).min ∧ c.num.val = -1)
  · simp only [hn, ↓reduceIte, Bind.bind, Except.bind]
  · by_cases hd : x.den.val = 0
    · simp only [hn, hd, ↓reduceIte, Bind.bind, Except.bind,
        Pure.pure, Except.pure]
    · simp only [hn, hd, ↓reduceIte, Bind.bind, Except.bind,
        Pure.pure, Except.pure]
      exact ⟨_, rfl, remainingIdivProduct t p
        (x.num.val.tdiv c.num.val) (c.den.val.tdiv x.den.val)⟩

end JuliaLean.Proofs.base.rational.RemainingPart2


namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.Models1Group20

private theorem complex_native_negation_eq {t : IntTy} (x : Rat t) :
    nativeRationalNegation x = Layer4.neg (.bits t) x := by
  rfl

private theorem complex_native_negation_total {t : IntTy} (x : Rat t)
    (hx : Normalized x) :
    (ComplexRationalFits t (-x.num.val) →
      ∃ q, nativeRationalNegation x = .ok q ∧ Normalized q ∧
        q.num.val = -x.num.val ∧ q.den.val = x.den.val) ∧
    (¬ ComplexRationalFits t (-x.num.val) →
      ∃ message, nativeRationalNegation x = .error (.overflowError message)) := by
  have h := Layer4.unary_spec_proven (Layer4.IntegerParameters.bits t) x hx
  constructor
  · intro hfit
    obtain ⟨q, hq, hn, hd⟩ := h.1 hfit
    refine ⟨q, ?_, ?_, hn, hd⟩
    · rw [complex_native_negation_eq]
      exact hq
    · change 0 ≤ q.den.val ∧
        Nat.gcd q.num.val.natAbs q.den.val.natAbs = 1
      change q.num.val = -x.num.val at hn
      change q.den.val = x.den.val at hd
      rw [hn, hd, Int.natAbs_neg]
      exact hx
  · intro hfit
    obtain ⟨message, hm⟩ := h.2.1 hfit
    refine ⟨message, ?_⟩
    rw [complex_native_negation_eq]
    exact hm

private theorem complex_native_conjugate_eq {t : IntTy}
    (y : JuliaLean.base.complex.Complex (Rat t)) :
    nativeComplexRationalConjugate y =
      (do
        let q ← nativeRationalNegation y.im
        pure (⟨y.re, q⟩ : JuliaLean.base.complex.Complex (Rat t))) := by
  rfl

private theorem complex_native_conjugate_total {t : IntTy}
    (y : JuliaLean.base.complex.Complex (Rat t))
    (hre : Normalized y.re) (him : Normalized y.im) :
    (ComplexRationalFits t (-y.im.num.val) →
      ∃ z, nativeComplexRationalConjugate y = .ok z ∧
        Normalized z.re ∧ Normalized z.im ∧ z.re = y.re ∧
        z.im.num.val = -y.im.num.val ∧ z.im.den.val = y.im.den.val) ∧
    (¬ ComplexRationalFits t (-y.im.num.val) →
      ∃ message, nativeComplexRationalConjugate y = .error (.overflowError message)) := by
  have h := complex_native_negation_total y.im him
  constructor
  · intro hfit
    obtain ⟨q, hq, hn, hv, hd⟩ := h.1 hfit
    refine ⟨⟨y.re, q⟩, ?_, hre, hn, rfl, hv, hd⟩
    simp only [complex_native_conjugate_eq, hq, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  · intro hfit
    obtain ⟨message, hm⟩ := h.2 hfit
    refine ⟨message, ?_⟩
    simp only [complex_native_conjugate_eq, hm, Bind.bind, Except.bind]

private theorem complex_divgcd_coprime {t s : IntTy} (a : JInt t) (b : JInt s)
    (hc : Nat.gcd a.val.natAbs b.val.natAbs = 1) :
    divgcdMixed a b = .ok (a, b) := by
  have h := JuliaLean.Derived.Topic10.Group2.Models1G20DivgcdNative_proven t s a b
  have hnz : (Nat.gcd a.val.natAbs b.val.natAbs : Int) ≠ 0 := by
    rw [hc]
    decide
  rw [if_neg hnz] at h
  obtain ⟨u, v, hr, hu, hv, _⟩ := h
  have hue : u = a := Subtype.ext (by simpa only [hc, Int.natCast_one, Int.mul_one] using hu)
  have hve : v = b := Subtype.ext (by simpa only [hc, Int.natCast_one, Int.mul_one] using hv)
  simpa only [hue, hve] using hr

private theorem complex_checked_mul_total {t : IntTy} (a b : JInt t) :
    (ComplexRationalFits t (a.val * b.val) →
      ∃ c, checkedMul a b = .ok c ∧ c.val = a.val * b.val) ∧
    (¬ ComplexRationalFits t (a.val * b.val) →
      ∃ message, checkedMul a b = .error (.overflowError message)) := by
  have h := JuliaLean.Proofs.base.checked.mulExact t a b
  unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at h
  unfold ComplexRationalFits
  constructor
  · intro hfit
    rw [if_pos hfit] at h
    exact h
  · intro hfit
    rw [if_neg hfit] at h
    cases he : JuliaLean.base.checked.checkedMulBits a b with
    | ok c =>
      rw [he] at h
      simp only [JuliaLean.Proofs.base.checked.Overflowed] at h
    | error e =>
      rw [he] at h
      cases e <;> first
        | exact ⟨_, he⟩
        | simp only [JuliaLean.Proofs.base.checked.Overflowed] at h

private theorem complex_native_square_eq {t : IntTy} (x : Rat t)
    (hx : Normalized x) :
    nativeRationalMultiplication x x =
      (do
        let n ← checkedMul x.num x.num
        let d ← checkedMul x.den x.den
        pure (unsafeRationalSameSource n d)) := by
  have hnd := complex_divgcd_coprime x.num x.den hx.2
  have hdn := complex_divgcd_coprime x.den x.num
    (by simpa only [Nat.gcd_comm] using hx.2)
  unfold nativeRationalMultiplication mulRatRatSource
  simp only [samePromoteOps, Bind.bind, Except.bind, Pure.pure, Except.pure,
    hnd, hdn] <;> rfl

private theorem complex_square_normalized {t : IntTy} (x q : Rat t)
    (hx : Normalized x)
    (hn : q.num.val = x.num.val * x.num.val)
    (hd : q.den.val = x.den.val * x.den.val) : Normalized q := by
  change 0 ≤ q.den.val ∧ Nat.gcd q.num.val.natAbs q.den.val.natAbs = 1
  rw [hn, hd]
  constructor
  · exact Int.mul_nonneg hx.1 hx.1
  · have hc : Nat.Coprime (x.num.val.natAbs ^ 2) (x.den.val.natAbs ^ 2) := by
      apply Nat.Coprime.pow_left
      apply Nat.coprime_comm.mp
      apply Nat.Coprime.pow_left
      exact Nat.coprime_comm.mp hx.2
    change Nat.gcd (x.num.val.natAbs ^ 2) (x.den.val.natAbs ^ 2) = 1 at hc
    simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Int.natAbs_mul] using hc

private theorem complex_native_square_total {t : IntTy} (x : Rat t)
    (hx : Normalized x) :
    ((ComplexRationalFits t (x.num.val * x.num.val) ∧
        ComplexRationalFits t (x.den.val * x.den.val)) →
      ∃ q, nativeRationalMultiplication x x = .ok q ∧ Normalized q ∧
        q.num.val = x.num.val * x.num.val ∧
        q.den.val = x.den.val * x.den.val) ∧
    (¬ (ComplexRationalFits t (x.num.val * x.num.val) ∧
        ComplexRationalFits t (x.den.val * x.den.val)) →
      ∃ message, nativeRationalMultiplication x x = .error (.overflowError message)) := by
  have hn := complex_checked_mul_total x.num x.num
  have hd := complex_checked_mul_total x.den x.den
  constructor
  · intro hfit
    obtain ⟨n, hnr, hnv⟩ := hn.1 hfit.1
    obtain ⟨d, hdr, hdv⟩ := hd.1 hfit.2
    refine ⟨unsafeRationalSameSource n d, ?_, ?_, hnv, hdv⟩
    · simp only [complex_native_square_eq x hx, hnr, hdr, Bind.bind, Except.bind,
        Pure.pure, Except.pure]
    · exact complex_square_normalized x (unsafeRationalSameSource n d) hx hnv hdv
  · intro hfit
    by_cases hnf : ComplexRationalFits t (x.num.val * x.num.val)
    · obtain ⟨n, hnr, _⟩ := hn.1 hnf
      have hdf : ¬ ComplexRationalFits t (x.den.val * x.den.val) := by
        intro hdf
        exact hfit ⟨hnf, hdf⟩
      obtain ⟨message, hdr⟩ := hd.2 hdf
      refine ⟨message, ?_⟩
      simp only [complex_native_square_eq x hx, hnr, hdr, Bind.bind, Except.bind]
    · obtain ⟨message, hnr⟩ := hn.2 hnf
      refine ⟨message, ?_⟩
      simp only [complex_native_square_eq x hx, hnr, Bind.bind, Except.bind]

private theorem complex_native_abs2_eq {t : IntTy}
    (y : JuliaLean.base.complex.Complex (Rat t)) :
    nativeComplexRationalAbs2 y =
      (do
        let r ← nativeRationalMultiplication y.re y.re
        let i ← nativeRationalMultiplication y.im y.im
        nativeRationalAddition r i) := by
  rfl

private theorem complex_native_abs2_square_stages {t : IntTy}
    (y : JuliaLean.base.complex.Complex (Rat t))
    (hre : Normalized y.re) (him : Normalized y.im) :
    let safe :=
      ComplexRationalFits t (y.re.num.val * y.re.num.val) ∧
      ComplexRationalFits t (y.re.den.val * y.re.den.val) ∧
      ComplexRationalFits t (y.im.num.val * y.im.num.val) ∧
      ComplexRationalFits t (y.im.den.val * y.im.den.val)
    (safe → ∃ r i,
      nativeComplexRationalAbs2 y = nativeRationalAddition r i ∧
      Normalized r ∧ Normalized i ∧
      r.num.val = y.re.num.val * y.re.num.val ∧
      r.den.val = y.re.den.val * y.re.den.val ∧
      i.num.val = y.im.num.val * y.im.num.val ∧
      i.den.val = y.im.den.val * y.im.den.val) ∧
    (¬ safe → ∃ message,
      nativeComplexRationalAbs2 y = .error (.overflowError message)) := by
  intro safe
  have hr := complex_native_square_total y.re hre
  have hi := complex_native_square_total y.im him
  constructor
  · intro hsafe
    obtain ⟨r, hrr, hrn, hrnv, hrdv⟩ := hr.1 ⟨hsafe.1, hsafe.2.1⟩
    obtain ⟨i, hir, hin, hinv, hidv⟩ := hi.1 hsafe.2.2
    refine ⟨r, i, ?_, hrn, hin, hrnv, hrdv, hinv, hidv⟩
    simp only [complex_native_abs2_eq, hrr, hir, Bind.bind, Except.bind]
  · intro hsafe
    by_cases hrsafe :
        ComplexRationalFits t (y.re.num.val * y.re.num.val) ∧
        ComplexRationalFits t (y.re.den.val * y.re.den.val)
    · obtain ⟨r, hrr, _, _, _⟩ := hr.1 hrsafe
      have hisafe : ¬
          (ComplexRationalFits t (y.im.num.val * y.im.num.val) ∧
           ComplexRationalFits t (y.im.den.val * y.im.den.val)) := by
        intro h
        exact hsafe ⟨hrsafe.1, hrsafe.2, h⟩
      obtain ⟨message, hir⟩ := hi.2 hisafe
      refine ⟨message, ?_⟩
      simp only [complex_native_abs2_eq, hrr, hir, Bind.bind, Except.bind]
    · obtain ⟨message, hrr⟩ := hr.2 hrsafe
      refine ⟨message, ?_⟩
      simp only [complex_native_abs2_eq, hrr, Bind.bind, Except.bind]

private theorem complex_inverse_finite_eq {s : IntTy}
    (y : JuliaLean.base.complex.Complex (Rat s))
    (hre : nativeRationalIsInfinite y.re = false)
    (him : nativeRationalIsInfinite y.im = false) :
    complexRationalExactInverse y =
      (do
        let n ← nativeComplexRationalConjugate y
        let d ← nativeComplexRationalAbs2 y
        pure (n, d)) := by
  simp [complexRationalExactInverse, complexExactInvSource,
    JuliaLean.base.complex.reim, JuliaLean.base.complex.real_Complex,
    JuliaLean.base.complex.imag_Complex, bwor, hre, him]

private theorem complex_quotient_inverse_error {t s : IntTy}
    (x : Rat t) (y : JuliaLean.base.complex.Complex (Rat s)) (error : JlError)
    (herror : complexRationalExactInverse y = .error error) :
    rationalComplexQuotient x y = .error error := by
  simp only [rationalComplexQuotient, divideNumberComplexSource, herror,
    Bind.bind, Except.bind]

private theorem complex_conjugation_overflow_precedes_promotion {t s : IntTy}
    (x : Rat t) (y : JuliaLean.base.complex.Complex (Rat s))
    (hnre : Normalized y.re) (hnim : Normalized y.im)
    (hfre : nativeRationalIsInfinite y.re = false)
    (hfim : nativeRationalIsInfinite y.im = false)
    (hfit : ¬ ComplexRationalFits s (-y.im.num.val)) :
    ∃ message, rationalComplexQuotient x y = .error (.overflowError message) := by
  obtain ⟨message, herror⟩ := (complex_native_conjugate_total y hnre hnim).2 hfit
  refine ⟨message, complex_quotient_inverse_error x y (.overflowError message) ?_⟩
  simp only [complex_inverse_finite_eq y hfre hfim, herror, Bind.bind, Except.bind]



private theorem complex_reduced_scale (n d k : Int) (hd : 0 < d) (hk : 0 < k) :
    ComplexRationalReduced (n * k) (d * k) = ComplexRationalReduced n d := by
  let g : Int := Nat.gcd n.natAbs d.natAbs
  have hgpos : 0 < g := Int.natCast_pos.mpr
    (Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr (by omega)))
  have hg : g ≠ 0 := by omega
  have hgk : g * k ≠ 0 := Int.mul_ne_zero hg (by omega)
  have hn : n.tdiv g * g = n :=
    DivGcdCtorLemmas.tdiv_mul_cancel_of_dvd n _ (Nat.gcd_dvd_left _ _)
  have hdn : d.tdiv g * g = d :=
    DivGcdCtorLemmas.tdiv_mul_cancel_of_dvd d _ (Nat.gcd_dvd_right _ _)
  have hgscale : (Nat.gcd (n * k).natAbs (d * k).natAbs : Int) = g * k := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Nat.mul_comm n.natAbs k.natAbs,
      Nat.mul_comm d.natAbs k.natAbs, Nat.gcd_mul_left]
    calc
      (Int.ofNat (k.natAbs * Nat.gcd n.natAbs d.natAbs)) = k * g := by
        simp [g, Int.natAbs_of_nonneg (by omega : 0 ≤ k)]
      _ = g * k := Int.mul_comm _ _
  unfold ComplexRationalReduced
  change ((n * k).tdiv (↑(Nat.gcd (n * k).natAbs (d * k).natAbs)),
    (d * k).tdiv (↑(Nat.gcd (n * k).natAbs (d * k).natAbs))) = (n.tdiv g, d.tdiv g)
  rw [hgscale]
  apply Prod.ext
  · change (n * k).tdiv (g * k) = n.tdiv g
    calc
      (n * k).tdiv (g * k) = ((n.tdiv g * g) * k).tdiv (g * k) := by rw [hn]
      _ = (n.tdiv g * (g * k)).tdiv (g * k) := by rw [Int.mul_assoc]
      _ = n.tdiv g := Int.mul_tdiv_cancel _ hgk
  · change (d * k).tdiv (g * k) = d.tdiv g
    calc
      (d * k).tdiv (g * k) = ((d.tdiv g * g) * k).tdiv (g * k) := by rw [hdn]
      _ = (d.tdiv g * (g * k)).tdiv (g * k) := by rw [Int.mul_assoc]
      _ = d.tdiv g := Int.mul_tdiv_cancel _ hgk

private theorem complex_reduced_cross_sum (a b c d : Int) (hc : 0 < c) (hd : 0 < d) :
    let g : Int := Nat.gcd c.natAbs d.natAbs
    ComplexRationalReduced (a * d.tdiv g + b * c.tdiv g) (c * d.tdiv g) =
      ComplexRationalReduced (a * d + b * c) (c * d) := by
  intro g
  have hgpos : 0 < g := Int.natCast_pos.mpr
    (Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr (by omega)))
  have hcmul : c.tdiv g * g = c :=
    DivGcdCtorLemmas.tdiv_mul_cancel_of_dvd c _ (Nat.gcd_dvd_left _ _)
  have hdmul : d.tdiv g * g = d :=
    DivGcdCtorLemmas.tdiv_mul_cancel_of_dvd d _ (Nat.gcd_dvd_right _ _)
  have hdq : 0 < d.tdiv g := by
    apply Decidable.byContradiction
    intro h
    have hprod := Int.mul_nonpos_of_nonpos_of_nonneg
      (by omega : d.tdiv g ≤ 0) (by omega : 0 ≤ g)
    rw [hdmul] at hprod
    omega
  have hnscale : (a * d.tdiv g + b * c.tdiv g) * g = a * d + b * c := by
    simp only [Int.add_mul, Int.mul_assoc, hdmul, hcmul]
  have hdscale : (c * d.tdiv g) * g = c * d := by
    rw [Int.mul_assoc, hdmul]
  have he := (complex_reduced_scale (a * d.tdiv g + b * c.tdiv g)
    (c * d.tdiv g) g (Int.mul_pos hc hdq) hgpos).symm
  simpa only [hnscale, hdscale] using he

private theorem complex_canonical_reduced_finite {t : IntTy}
    (q : Rat t) (n d : Int) (hq : Normalized q)
    (hqd : 0 < q.den.val) (hd : 0 < d)
    (hcross : q.num.val * d = n * q.den.val) :
    (q.num.val, q.den.val) = ComplexRationalReduced n d := by
  have habs := congrArg Int.natAbs hcross
  simp only [Int.natAbs_mul] at habs
  have hdivNat : q.den.val.natAbs ∣ d.natAbs := by
    apply Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_comm.mp hq.2)
    rw [habs]
    exact ⟨n.natAbs, Nat.mul_comm _ _⟩
  have hdivInt : q.den.val ∣ d := by
    have h : (q.den.val.natAbs : Int) ∣ d := Int.ofNat_dvd_left.mpr hdivNat
    simpa only [Int.natAbs_of_nonneg (Int.le_of_lt hqd)] using h
  obtain ⟨k, hk⟩ := hdivInt
  have hkpos : 0 < k := by
    apply Decidable.byContradiction
    intro h
    have hprod := Int.mul_nonpos_of_nonpos_of_nonneg
      (by omega : k ≤ 0) (by omega : 0 ≤ q.den.val)
    have hdnonpos : d ≤ 0 := by
      calc
        d = q.den.val * k := hk
        _ = k * q.den.val := Int.mul_comm _ _
        _ ≤ 0 := hprod
    omega
  have hn : n = q.num.val * k := by
    apply (Int.mul_eq_mul_right_iff (by omega : q.den.val ≠ 0)).mp
    calc
      n * q.den.val = q.num.val * d := hcross.symm
      _ = q.num.val * (q.den.val * k) := by rw [hk]
      _ = q.num.val * (k * q.den.val) := by rw [Int.mul_comm q.den.val k]
      _ = (q.num.val * k) * q.den.val := (Int.mul_assoc _ _ _).symm
  calc
    (q.num.val, q.den.val) = ComplexRationalReduced q.num.val q.den.val := by
      simp [ComplexRationalReduced, hq.2]
    _ = ComplexRationalReduced (q.num.val * k) (q.den.val * k) :=
      (complex_reduced_scale q.num.val q.den.val k hqd hkpos).symm
    _ = ComplexRationalReduced n d := by rw [← hn, ← hk]


private theorem complex_int_sign_positive_mul (n k : Int) (hk : 0 < k) :
    intSign (n * k) = intSign n := by
  by_cases hn : n < 0
  · have hnk : n * k < 0 := Int.mul_neg_of_neg_of_pos hn hk
    simp [intSign, hn, hnk]
  · by_cases hnz : n = 0
    · simp [intSign, hnz]
    · have hnp : 0 < n := by omega
      have hnkp : 0 < n * k := Int.mul_pos hnp hk
      simp [intSign, hn, hnp, show ¬ n * k < 0 by omega, hnkp]

private theorem complex_represents_infinite {t : IntTy}
    (q : Rat t) (n : Int)
    (hrep : Layer4.Represents (.bits t) q n 0) :
    n ≠ 0 ∧ q.den.val = 0 ∧ q.num.val = (if n < 0 then -1 else 1) := by
  change Normalized q ∧ q.num.val * 0 = n * q.den.val ∧
    (0 ≠ 0 → 0 < q.den.val) ∧
    (0 = 0 → q.den.val = 0 ∧ intSign q.num.val = intSign n) at hrep
  obtain ⟨hqd, hsign⟩ := hrep.2.2.2 rfl
  have hqabs : q.num.val.natAbs = 1 := by
    simpa only [hqd, Int.natAbs_zero, Nat.gcd_zero_right] using hrep.1.2
  have hqn : q.num.val = -1 ∨ q.num.val = 1 := by
    by_cases hqpos : 0 ≤ q.num.val
    · right
      have habs := Int.natAbs_of_nonneg hqpos
      rw [hqabs] at habs
      omega
    · left
      have habs := Int.ofNat_natAbs_of_nonpos (by omega : q.num.val ≤ 0)
      rw [hqabs] at habs
      omega
  have hqnonzero : q.num.val ≠ 0 := by
    rcases hqn with h | h <;> omega
  have hsignq : intSign q.num.val = q.num.val := by
    rcases hqn with h | h <;> simp [intSign, h]
  have hsignn : q.num.val = intSign n := hsignq.symm.trans hsign
  have hn : n ≠ 0 := by
    intro hn
    rw [hn] at hsignn
    have hqzero : q.num.val = 0 := by simpa [intSign] using hsignn
    exact hqnonzero hqzero
  refine ⟨hn, hqd, ?_⟩
  rw [hsignn]
  by_cases hneg : n < 0
  · simp [intSign, hneg]
  · have hpos : 0 < n := by omega
    simp [intSign, hneg, hpos]

private theorem complex_represents_scalar_value {t : IntTy}
    (q : Rat t) (n d : Int)
    (hrep : Layer4.Represents (.bits t) q n d) :
    ComplexScalarFractionValue q n d := by
  have hnorm : Normalized q := hrep.1
  have hcross : q.num.val * d = n * q.den.val := hrep.2.1
  have hfinite : d ≠ 0 → 0 < q.den.val := hrep.2.2.1
  by_cases hd : d = 0
  · have hi := complex_represents_infinite q n (by simpa only [hd] using hrep)
    refine ⟨Or.inl hi.1, hnorm, ?_, ?_⟩
    · intro hn
      exact False.elim (hn hd)
    · intro _
      exact hi.2
  · exact ⟨Or.inr hd, hnorm, fun _ => ⟨hfinite hd, hcross⟩,
      fun hz => False.elim (hd hz)⟩

private theorem complex_reduced_infinite (n : Int) (hn : n ≠ 0) :
    ComplexRationalReduced n 0 = ((if n < 0 then -1 else 1), 0) := by
  have habsne : (n.natAbs : Int) ≠ 0 := by
    have hnabs : 0 < n.natAbs := Int.natAbs_pos.mpr hn
    omega
  have hnscale : (if n < 0 then (-1 : Int) else 1) * (n.natAbs : Int) = n := by
    by_cases hneg : n < 0
    · rw [if_pos hneg]
      have h := Int.ofNat_natAbs_of_nonpos (by omega : n ≤ 0)
      rw [h]
      omega
    · rw [if_neg hneg, Int.one_mul]
      exact Int.natAbs_of_nonneg (by omega)
  have hquot : n.tdiv (n.natAbs : Int) = (if n < 0 then -1 else 1) := by
    calc
      n.tdiv (n.natAbs : Int) =
          ((if n < 0 then (-1 : Int) else 1) * (n.natAbs : Int)).tdiv (n.natAbs : Int) := by
        rw [hnscale]
      _ = (if n < 0 then -1 else 1) := Int.mul_tdiv_cancel _ habsne
  simp only [ComplexRationalReduced, Int.natAbs_zero, Nat.gcd_zero_right, Int.zero_tdiv]
  exact congrArg (fun v : Int => (v, (0 : Int))) hquot

private theorem complex_represents_reduced {t : IntTy}
    (q : Rat t) (n d : Int) (hdnonneg : 0 ≤ d)
    (hrep : Layer4.Represents (.bits t) q n d) :
    Normalized q ∧ (q.num.val, q.den.val) = ComplexRationalReduced n d := by
  refine ⟨hrep.1, ?_⟩
  by_cases hd : d = 0
  · have hi := complex_represents_infinite q n (by simpa only [hd] using hrep)
    rw [hd, complex_reduced_infinite n hi.1]
    exact Prod.ext hi.2.2 hi.2.1
  · exact complex_canonical_reduced_finite q n d hrep.1
      (hrep.2.2.1 hd) (by omega) hrep.2.1

private theorem complex_represents_scale {t : IntTy}
    (q : Rat t) (n d k : Int) (hk : 0 < k) :
    Layer4.Represents (.bits t) q (n * k) (d * k) ↔
      Layer4.Represents (.bits t) q n d := by
  have hkne : k ≠ 0 := by omega
  change (Normalized q ∧ q.num.val * (d * k) = (n * k) * q.den.val ∧
      (d * k ≠ 0 → 0 < q.den.val) ∧
      (d * k = 0 → q.den.val = 0 ∧ intSign q.num.val = intSign (n * k))) ↔
    (Normalized q ∧ q.num.val * d = n * q.den.val ∧
      (d ≠ 0 → 0 < q.den.val) ∧
      (d = 0 → q.den.val = 0 ∧ intSign q.num.val = intSign n))
  constructor
  · rintro ⟨hnorm, hcross, hfinite, hinfinite⟩
    refine ⟨hnorm, ?_, ?_, ?_⟩
    · apply (Int.mul_eq_mul_right_iff hkne).mp
      calc
        (q.num.val * d) * k = q.num.val * (d * k) := Int.mul_assoc _ _ _
        _ = (n * k) * q.den.val := hcross
        _ = (n * q.den.val) * k := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    · intro hd
      exact hfinite (Int.mul_ne_zero hd hkne)
    · intro hd
      obtain ⟨hqd, hsign⟩ := hinfinite (by rw [hd, Int.zero_mul])
      exact ⟨hqd, hsign.trans (complex_int_sign_positive_mul n k hk)⟩
  · rintro ⟨hnorm, hcross, hfinite, hinfinite⟩
    refine ⟨hnorm, ?_, ?_, ?_⟩
    · calc
        q.num.val * (d * k) = (q.num.val * d) * k := (Int.mul_assoc _ _ _).symm
        _ = (n * q.den.val) * k := by rw [hcross]
        _ = (n * k) * q.den.val := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    · intro hdk
      apply hfinite
      intro hd
      apply hdk
      rw [hd, Int.zero_mul]
    · intro hdk
      have hd : d = 0 := by
        rcases Int.mul_eq_zero.mp hdk with hd | hk0
        · exact hd
        · exact False.elim (hkne hk0)
      obtain ⟨hqd, hsign⟩ := hinfinite hd
      exact ⟨hqd, hsign.trans (complex_int_sign_positive_mul n k hk).symm⟩


private theorem complex_native_infinite_eq {t : IntTy} (x : Rat t) :
    nativeRationalIsInfinite x = decide (x.den.val = 0) := by
  have hz : (JInt.lit .i64 0).val = 0 :=
    JuliaLean.Proofs.base.int.lit_of_fits
      ⟨CoreLemmas.min_le_zero .i64, CoreLemmas.zero_le_max .i64⟩
  simp [nativeRationalIsInfinite, JuliaLean.base.float.isinf_Real,
    JuliaLean.base.float.isnan_Number, JuliaLean.base.float.isfinite_Real,
    decomposeSource, denominatorRationalSource, JuliaLean.Proofs.base.int.eq_eq, hz, bwand]

private theorem complex_native_add_eq {t : IntTy} (x y : Rat t) :
    nativeRationalAddition x y =
      (if nativeRationalIsInfinite x &&
          eqRatSource JuliaLean.base.int.eq JuliaLean.base.int.eq x y then
        pure x
      else do
        let (xd, yd) ← divgcdMixed x.den y.den
        let a ← checkedMul x.num yd
        let b ← checkedMul y.num xd
        let n ← checkedAdd a b
        let d ← checkedMul x.den yd
        rationalSameBitsSource n d) := by
  rfl

private theorem complex_checked_add_total {t : IntTy} (a b : JInt t) :
    (ComplexRationalFits t (a.val + b.val) →
      ∃ c, checkedAdd a b = .ok c ∧ c.val = a.val + b.val) ∧
    (¬ ComplexRationalFits t (a.val + b.val) →
      ∃ message, checkedAdd a b = .error (.overflowError message)) := by
  have h := JuliaLean.Proofs.base.checked.addExact t a b
  unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at h
  unfold ComplexRationalFits
  constructor
  · intro hfit
    rw [if_pos hfit] at h
    exact h
  · intro hfit
    rw [if_neg hfit] at h
    cases he : JuliaLean.base.checked.checkedAddBits a b with
    | ok c =>
      rw [he] at h
      simp only [JuliaLean.Proofs.base.checked.Overflowed] at h
    | error e =>
      rw [he] at h
      cases e <;> first
        | exact ⟨_, he⟩
        | simp only [JuliaLean.Proofs.base.checked.Overflowed] at h

private theorem complex_native_constructor_positive_exact {t : IntTy}
    (n d : JInt t) (hd : 0 < d.val) :
    ∃ q, rationalSameBitsSource n d = .ok q ∧ Normalized q ∧
      (q.num.val, q.den.val) = ComplexRationalReduced n.val d.val := by
  obtain ⟨q, hq, hn, hqd, hc⟩ := remainingNativeConstructorPositive n d hd
  exact ⟨q, hq, hn, complex_canonical_reduced_finite q n.val d.val hn hqd hd hc⟩

private theorem complex_native_add_finite_total {t : IntTy}
    (x y : Rat t) (hdx : 0 < x.den.val) (hdy : 0 < y.den.val) :
    let g : Int := Nat.gcd x.den.val.natAbs y.den.val.natAbs
    let a := x.num.val * y.den.val.tdiv g
    let b := y.num.val * x.den.val.tdiv g
    let d := x.den.val * y.den.val.tdiv g
    let safe := ComplexRationalFits t a ∧ ComplexRationalFits t b ∧
      ComplexRationalFits t (a + b) ∧ ComplexRationalFits t d
    (safe → ∃ q, nativeRationalAddition x y = .ok q ∧ Normalized q ∧
      (q.num.val, q.den.val) = ComplexRationalReduced (a + b) d) ∧
    (¬ safe → ∃ message,
      nativeRationalAddition x y = .error (.overflowError message)) := by
  intro g a b d safe
  have hgpos : 0 < g := by
    exact Int.natCast_pos.mpr
      (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (by omega)))
  have hg : g ≠ 0 := by omega
  have hdg := JuliaLean.Derived.Topic10.Group2.Models1G20DivgcdNative_proven
    t t x.den y.den
  rw [if_neg hg] at hdg
  obtain ⟨xd, yd, hdgr, hxd, hyd, _⟩ := hdg
  have hxdv : xd.val = x.den.val.tdiv g := by
    calc
      xd.val = (xd.val * g).tdiv g := (Int.mul_tdiv_cancel _ hg).symm
      _ = x.den.val.tdiv g := by rw [hxd]
  have hydv : yd.val = y.den.val.tdiv g := by
    calc
      yd.val = (yd.val * g).tdiv g := (Int.mul_tdiv_cancel _ hg).symm
      _ = y.den.val.tdiv g := by rw [hyd]
  have hxdpos : 0 < xd.val := by
    apply Decidable.byContradiction
    intro h
    have hprod := Int.mul_nonpos_of_nonpos_of_nonneg
      (by omega : xd.val ≤ 0) (by omega : 0 ≤ g)
    rw [hxd] at hprod
    omega
  have hydpos : 0 < yd.val := by
    apply Decidable.byContradiction
    intro h
    have hprod := Int.mul_nonpos_of_nonpos_of_nonneg
      (by omega : yd.val ≤ 0) (by omega : 0 ≤ g)
    rw [hyd] at hprod
    omega
  have ha := complex_checked_mul_total x.num yd
  have hb := complex_checked_mul_total y.num xd
  have hd := complex_checked_mul_total x.den yd
  rw [hydv] at ha hd
  rw [hxdv] at hb
  have hfinite : nativeRationalIsInfinite x = false := by
    rw [complex_native_infinite_eq]
    simp [show x.den.val ≠ 0 by omega]
  have hdv : 0 < d := by
    change 0 < x.den.val * y.den.val.tdiv g
    rw [← hydv]
    exact Int.mul_pos hdx hydpos
  constructor
  · intro hsafe
    obtain ⟨an, har, han⟩ := ha.1 hsafe.1
    obtain ⟨bn, hbr, hbn⟩ := hb.1 hsafe.2.1
    have hab := complex_checked_add_total an bn
    rw [han, hbn] at hab
    obtain ⟨n, hnr, hnv⟩ := hab.1 hsafe.2.2.1
    obtain ⟨dn, hdr, hdnv⟩ := hd.1 hsafe.2.2.2
    have hdpositive : 0 < dn.val := by rw [hdnv]; exact hdv
    obtain ⟨q, hqr, hqn, hqv⟩ :=
      complex_native_constructor_positive_exact n dn hdpositive
    refine ⟨q, ?_, hqn, ?_⟩
    · simp only [complex_native_add_eq, hfinite, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, hdgr, har, hbr, hnr, hdr, hqr,
        Bind.bind, Except.bind]
    · simpa only [hnv, hdnv] using hqv
  · intro hsafe
    by_cases hfa : ComplexRationalFits t a
    · obtain ⟨an, har, han⟩ := ha.1 hfa
      by_cases hfb : ComplexRationalFits t b
      · obtain ⟨bn, hbr, hbn⟩ := hb.1 hfb
        have hab := complex_checked_add_total an bn
        rw [han, hbn] at hab
        by_cases hfs : ComplexRationalFits t (a + b)
        · obtain ⟨n, hnr, _⟩ := hab.1 hfs
          have hfd : ¬ ComplexRationalFits t d := by
            intro hf
            exact hsafe ⟨hfa, hfb, hfs, hf⟩
          obtain ⟨message, hdr⟩ := hd.2 hfd
          refine ⟨message, ?_⟩
          simp only [complex_native_add_eq, hfinite, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, hdgr, har, hbr, hnr, hdr,
            Bind.bind, Except.bind]
        · obtain ⟨message, hnr⟩ := hab.2 hfs
          refine ⟨message, ?_⟩
          simp only [complex_native_add_eq, hfinite, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, hdgr, har, hbr, hnr,
            Bind.bind, Except.bind]
      · obtain ⟨message, hbr⟩ := hb.2 hfb
        refine ⟨message, ?_⟩
        simp only [complex_native_add_eq, hfinite, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, hdgr, har, hbr,
          Bind.bind, Except.bind]
    · obtain ⟨message, har⟩ := ha.2 hfa
      refine ⟨message, ?_⟩
      simp only [complex_native_add_eq, hfinite, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, hdgr, har, Bind.bind, Except.bind]


private theorem complex_native_abs2_finite_total {t : IntTy}
    (y : JuliaLean.base.complex.Complex (Rat t))
    (hre : Normalized y.re) (him : Normalized y.im)
    (hred : 0 < y.re.den.val) (himd : 0 < y.im.den.val) :
    (ComplexRationalMagnitudeFits t
        (y.re.num.val, y.re.den.val) (y.im.num.val, y.im.den.val) →
      ∃ q, nativeComplexRationalAbs2 y = .ok q ∧ Normalized q ∧
        (q.num.val, q.den.val) = ComplexRationalMagnitude
          (y.re.num.val, y.re.den.val) (y.im.num.val, y.im.den.val)) ∧
    (¬ ComplexRationalMagnitudeFits t
        (y.re.num.val, y.re.den.val) (y.im.num.val, y.im.den.val) →
      ∃ message, nativeComplexRationalAbs2 y = .error (.overflowError message)) := by
  let cn := y.re.num.val * y.re.num.val
  let cd := y.re.den.val * y.re.den.val
  let dn := y.im.num.val * y.im.num.val
  let dd := y.im.den.val * y.im.den.val
  let g : Int := Nat.gcd cd.natAbs dd.natAbs
  let a := cn * dd.tdiv g
  let b := dn * cd.tdiv g
  let d := cd * dd.tdiv g
  let squareSafe := ComplexRationalFits t cn ∧ ComplexRationalFits t cd ∧
    ComplexRationalFits t dn ∧ ComplexRationalFits t dd
  let addSafe := ComplexRationalFits t a ∧ ComplexRationalFits t b ∧
    ComplexRationalFits t (a + b) ∧ ComplexRationalFits t d
  have hcd : 0 < cd := Int.mul_pos hred hred
  have hdd : 0 < dd := Int.mul_pos himd himd
  have hgpos : 0 < g := Int.natCast_pos.mpr
    (Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr (by omega)))
  have hg : g ≠ 0 := by omega
  have hrne : y.re.den.val ≠ 0 := by omega
  have hine : y.im.den.val ≠ 0 := by omega
  have hcriterion :
      ComplexRationalMagnitudeFits t
        (y.re.num.val, y.re.den.val) (y.im.num.val, y.im.den.val) ↔
      squareSafe ∧ addSafe := by
    simp [ComplexRationalMagnitudeFits, squareSafe, addSafe, a, b, d,
      cn, cd, dn, dd, g, Int.pow_succ, Int.pow_zero, Int.one_mul,
      hrne, hine, hg, and_assoc]
  have hmag : ComplexRationalMagnitude
        (y.re.num.val, y.re.den.val) (y.im.num.val, y.im.den.val) =
      ComplexRationalReduced (cn * dd + dn * cd) (cd * dd) := by
    simp [ComplexRationalMagnitude, cn, cd, dn, dd,
      hrne, hine, Int.pow_succ, Int.pow_zero, Int.one_mul]
  have hsquare := complex_native_abs2_square_stages y hre him
  by_cases hs : squareSafe
  · obtain ⟨r, i, hrun, hr, hi, hrn, hrd, hin, hid⟩ := hsquare.1 hs
    have hrdpos : 0 < r.den.val := by rw [hrd]; exact hcd
    have hidpos : 0 < i.den.val := by rw [hid]; exact hdd
    have hadd := complex_native_add_finite_total r i hrdpos hidpos
    rw [hrn, hrd, hin, hid] at hadd
    constructor
    · intro hfit
      obtain ⟨q, hq, hnorm, hvalue⟩ := hadd.1 (hcriterion.mp hfit).2
      refine ⟨q, hrun.trans hq, hnorm, ?_⟩
      calc
        (q.num.val, q.den.val) = ComplexRationalReduced (a + b) d := hvalue
        _ = ComplexRationalReduced (cn * dd + dn * cd) (cd * dd) :=
          complex_reduced_cross_sum cn dn cd dd hcd hdd
        _ = ComplexRationalMagnitude
            (y.re.num.val, y.re.den.val) (y.im.num.val, y.im.den.val) := hmag.symm
    · intro hfit
      have hbad : ¬ addSafe := by
        intro h
        exact hfit (hcriterion.mpr ⟨hs, h⟩)
      obtain ⟨message, he⟩ := hadd.2 hbad
      exact ⟨message, hrun.trans he⟩
  · constructor
    · intro hfit
      exact (hs (hcriterion.mp hfit).1).elim
    · intro _
      exact hsquare.2 hs


private theorem complex_native_constructor_normalized {t : IntTy}
    (q : Rat t) (hq : Normalized q) :
    rationalSameBitsSource q.num q.den = .ok q := by
  have hbody : rationalSameBitsSource q.num q.den =
      rationalConstructNonzero q.num q.den := by
    by_cases hd : q.den.val = 0
    · have hn : q.num.val ≠ 0 := by
        intro hn
        have hc := hq.2
        simp [hn, hd] at hc
      simp [rationalSameBitsSource, remainingNativeIszero, hd, hn,
        Bind.bind, Except.bind]
    · simp [rationalSameBitsSource, remainingNativeIszero, hd,
        Bind.bind, Except.bind]
  rw [hbody]
  have hdneg : ¬ q.den.val < 0 := by have h := hq.1; omega
  by_cases hs : t.signed = true
  · have hdiv : divgcdBits q.num q.den = .ok (q.num, q.den) :=
      remainingDivgcdBitsOfMixedOk q.num q.den q.num q.den
        (complex_divgcd_coprime q.num q.den hq.2)
    simp only [rationalConstructNonzero, hs, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hdiv, Bind.bind, Except.bind,
      remainingNativeConvertSelf, remainingNativePromoteSame,
      checkedDenTypeSource, remainingNativeSignbit, hdneg, decide_false,
      jintOps, Pure.pure, Except.pure] <;> rfl
  · have hu : t.signed = false := Bool.eq_false_iff.mpr hs
    have hnnonneg : 0 ≤ q.num.val := JuliaLean.Proofs.base.int.nonneg_of_unsigned hu q.num
    have hnneg : ¬ q.num.val < 0 := by omega
    have huN : (JuliaLean.base.float.uabs q.num).val = q.num.val := by
      rw [CoreLemmas.uabs_val, Int.natAbs_of_nonneg hnnonneg]
    have huD : (JuliaLean.base.float.uabs q.den).val = q.den.val := by
      rw [CoreLemmas.uabs_val, Int.natAbs_of_nonneg hq.1]
    have hcop : Nat.gcd (JuliaLean.base.float.uabs q.num).val.natAbs
        (JuliaLean.base.float.uabs q.den).val.natAbs = 1 := by
      simpa only [huN, huD] using hq.2
    have hdiv : divgcdBits (JuliaLean.base.float.uabs q.num)
        (JuliaLean.base.float.uabs q.den) =
        .ok (JuliaLean.base.float.uabs q.num, JuliaLean.base.float.uabs q.den) :=
      remainingDivgcdBitsOfMixedOk _ _ _ _
        (complex_divgcd_coprime _ _ hcop)
    have hcn : JuliaLean.base.int.convert t (JuliaLean.base.float.uabs q.num) = .ok q.num := by
      unfold JuliaLean.base.int.convert
      rw [huN]
      rw [CoreLemmas.convert_of_fits q.num.property]
    have hcd : JuliaLean.base.int.convert t (JuliaLean.base.float.uabs q.den) = .ok q.den := by
      unfold JuliaLean.base.int.convert
      rw [huD]
      rw [CoreLemmas.convert_of_fits q.den.property]
    simp only [rationalConstructNonzero, hu, Bool.not_false,
      ↓reduceIte, remainingNativeIszero, remainingNativeSignbit,
      hnneg, hdneg, decide_false, Bool.xor, bne_self_eq_false, Bool.and_false,
      hdiv, hcn, hcd, Bind.bind, Except.bind,
      remainingNativePromoteSame, remainingNativeUnsafeSame,
      Pure.pure, Except.pure] <;> rfl

private theorem complex_normalized_infinite_num_square {t : IntTy}
    (q : Rat t) (hq : Normalized q) (hd : q.den.val = 0) :
    q.num.val * q.num.val = 1 := by
  have ha : q.num.val.natAbs = 1 := by simpa [hd] using hq.2
  by_cases hn : 0 ≤ q.num.val
  · have h := Int.natAbs_of_nonneg hn
    rw [ha] at h
    have hv : q.num.val = 1 := by omega
    simp [hv]
  · have h := Int.ofNat_natAbs_of_nonpos (by omega : q.num.val ≤ 0)
    rw [ha] at h
    have hv : q.num.val = -1 := by omega
    simp [hv]

private theorem complex_fits_zero (t : IntTy) : ComplexRationalFits t 0 :=
  ⟨CoreLemmas.min_le_zero t, CoreLemmas.zero_le_max t⟩

private theorem complex_fits_one (t : IntTy) : ComplexRationalFits t 1 := by
  exact ⟨by have h := CoreLemmas.min_le_zero t; omega, CoreLemmas.one_le_max t⟩

private theorem complex_native_add_positive_infinities {t : IntTy}
    (x y : Rat t) (hxn : x.num.val = 1) (hxd : x.den.val = 0)
    (hyn : y.num.val = 1) (hyd : y.den.val = 0) :
    nativeRationalAddition x y = .ok x := by
  simp [complex_native_add_eq, complex_native_infinite_eq, eqRatSource,
    JuliaLean.Proofs.base.int.eq_eq, bwand, hxn, hxd, hyn, hyd]

private theorem complex_native_abs2_both_infinite {t : IntTy}
    (y : JuliaLean.base.complex.Complex (Rat t))
    (hre : Normalized y.re) (him : Normalized y.im)
    (hred : y.re.den.val = 0) (himd : y.im.den.val = 0) :
    ComplexRationalMagnitudeFits t
      (y.re.num.val, y.re.den.val) (y.im.num.val, y.im.den.val) ∧
    ∃ q, nativeComplexRationalAbs2 y = .ok q ∧ Normalized q ∧
      (q.num.val, q.den.val) = (1, 0) := by
  have hrn := complex_normalized_infinite_num_square y.re hre hred
  have hin := complex_normalized_infinite_num_square y.im him himd
  have hfits : ComplexRationalMagnitudeFits t
      (y.re.num.val, y.re.den.val) (y.im.num.val, y.im.den.val) := by
    refine ⟨?_, ?_, ?_, ?_, Or.inl ⟨hred, himd⟩⟩
    · simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul, hrn] using complex_fits_one t
    · simpa only [hred, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.zero_mul] using
        complex_fits_zero t
    · simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul, hin] using complex_fits_one t
    · simpa only [himd, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.zero_mul] using
        complex_fits_zero t
  refine ⟨hfits, ?_⟩
  have hrsafe : ComplexRationalFits t (y.re.num.val * y.re.num.val) ∧
      ComplexRationalFits t (y.re.den.val * y.re.den.val) := by
    simpa only [hrn, hred, Int.zero_mul] using
      (And.intro (complex_fits_one t) (complex_fits_zero t))
  have hisafe : ComplexRationalFits t (y.im.num.val * y.im.num.val) ∧
      ComplexRationalFits t (y.im.den.val * y.im.den.val) := by
    simpa only [hin, himd, Int.zero_mul] using
      (And.intro (complex_fits_one t) (complex_fits_zero t))
  obtain ⟨r, hrr, hr, hrvn, hrvd⟩ := (complex_native_square_total y.re hre).1 hrsafe
  obtain ⟨i, hir, hi, hivn, hivd⟩ := (complex_native_square_total y.im him).1 hisafe
  have hrn1 : r.num.val = 1 := hrvn.trans hrn
  have hin1 : i.num.val = 1 := hivn.trans hin
  have hrd0 : r.den.val = 0 := by simpa only [hred, Int.zero_mul] using hrvd
  have hid0 : i.den.val = 0 := by simpa only [himd, Int.zero_mul] using hivd
  have hadd := complex_native_add_positive_infinities r i hrn1 hrd0 hin1 hid0
  refine ⟨r, ?_, hr, ?_⟩
  · simp only [complex_native_abs2_eq, hrr, hir, hadd, Bind.bind, Except.bind]
  · exact Prod.ext hrn1 hrd0

private theorem complex_divgcd_zero_positive {t : IntTy} (a b : JInt t)
    (ha : a.val = 0) (hb : 0 < b.val) :
    ∃ u v, divgcdMixed a b = .ok (u, v) ∧ u.val = 0 ∧ v.val = 1 := by
  have hg : (Nat.gcd a.val.natAbs b.val.natAbs : Int) = b.val := by
    simp [ha, Int.natAbs_of_nonneg (Int.le_of_lt hb)]
  have h := JuliaLean.Derived.Topic10.Group2.Models1G20DivgcdNative_proven t t a b
  rw [hg, if_neg (by omega : b.val ≠ 0)] at h
  obtain ⟨u, v, hr, hu, hv, _⟩ := h
  refine ⟨u, v, hr, ?_, ?_⟩
  · apply (Int.mul_eq_mul_right_iff (by omega : b.val ≠ 0)).mp
    simpa only [ha, Int.zero_mul] using hu
  · apply (Int.mul_eq_mul_right_iff (by omega : b.val ≠ 0)).mp
    simpa only [Int.one_mul] using hv

private theorem complex_divgcd_positive_zero {t : IntTy} (a b : JInt t)
    (ha : 0 < a.val) (hb : b.val = 0) :
    ∃ u v, divgcdMixed a b = .ok (u, v) ∧ u.val = 1 ∧ v.val = 0 := by
  have hg : (Nat.gcd a.val.natAbs b.val.natAbs : Int) = a.val := by
    simp [hb, Int.natAbs_of_nonneg (Int.le_of_lt ha)]
  have h := JuliaLean.Derived.Topic10.Group2.Models1G20DivgcdNative_proven t t a b
  rw [hg, if_neg (by omega : a.val ≠ 0)] at h
  obtain ⟨u, v, hr, hu, hv, _⟩ := h
  refine ⟨u, v, hr, ?_, ?_⟩
  · apply (Int.mul_eq_mul_right_iff (by omega : a.val ≠ 0)).mp
    simpa only [Int.one_mul] using hu
  · apply (Int.mul_eq_mul_right_iff (by omega : a.val ≠ 0)).mp
    simpa only [hb, Int.zero_mul] using hv

private theorem complex_native_add_to_infinity {t : IntTy}
    (x y : Rat t) (xd yd : JInt t)
    (hgate : (nativeRationalIsInfinite x &&
      eqRatSource JuliaLean.base.int.eq JuliaLean.base.int.eq x y) = false)
    (hdg : divgcdMixed x.den y.den = .ok (xd, yd))
    (hfa : ComplexRationalFits t (x.num.val * yd.val))
    (hfb : ComplexRationalFits t (y.num.val * xd.val))
    (hsum : x.num.val * yd.val + y.num.val * xd.val = 1)
    (hden : x.den.val * yd.val = 0) :
    ∃ q, nativeRationalAddition x y = .ok q ∧ Normalized q ∧
      (q.num.val, q.den.val) = (1, 0) := by
  obtain ⟨a, har, hav⟩ := (complex_checked_mul_total x.num yd).1 hfa
  obtain ⟨b, hbr, hbv⟩ := (complex_checked_mul_total y.num xd).1 hfb
  have hfs : ComplexRationalFits t (a.val + b.val) := by
    rw [hav, hbv, hsum]
    exact complex_fits_one t
  obtain ⟨n, hnr, hnv⟩ := (complex_checked_add_total a b).1 hfs
  have hn : n.val = 1 := by rw [hnv, hav, hbv, hsum]
  have hfd : ComplexRationalFits t (x.den.val * yd.val) := by
    rw [hden]
    exact complex_fits_zero t
  obtain ⟨d, hdr, hdv⟩ := (complex_checked_mul_total x.den yd).1 hfd
  have hd : d.val = 0 := hdv.trans hden
  let q : Rat t := ⟨n, d⟩
  have hqnorm : Normalized q := by
    change 0 ≤ d.val ∧ Nat.gcd n.val.natAbs d.val.natAbs = 1
    simp [hn, hd]
  have hctor := complex_native_constructor_normalized q hqnorm
  refine ⟨q, ?_, hqnorm, ?_⟩
  · simp only [complex_native_add_eq, hgate, Bool.false_eq_true,
      ↓reduceIte, hdg, har, hbr, hnr, hdr, Bind.bind, Except.bind]
    exact hctor
  · exact Prod.ext hn hd

private theorem complex_native_add_one_infinite {t : IntTy}
    (x y : Rat t)
    (hinf :
      (x.num.val = 1 ∧ x.den.val = 0 ∧ 0 < y.den.val) ∨
      (0 < x.den.val ∧ y.num.val = 1 ∧ y.den.val = 0)) :
    ∃ q, nativeRationalAddition x y = .ok q ∧ Normalized q ∧
      (q.num.val, q.den.val) = (1, 0) := by
  rcases hinf with ⟨hxn, hxd, hyd⟩ | ⟨hxd, hyn, hyd⟩
  · obtain ⟨xd, yd, hdg, hxdv, hydv⟩ :=
      complex_divgcd_zero_positive x.den y.den hxd hyd
    have hgate : (nativeRationalIsInfinite x &&
        eqRatSource JuliaLean.base.int.eq JuliaLean.base.int.eq x y) = false := by
      simp [complex_native_infinite_eq, eqRatSource, JuliaLean.Proofs.base.int.eq_eq,
        bwand, hxd, show y.den.val ≠ 0 by omega, eq_comm]
    apply complex_native_add_to_infinity x y xd yd hgate hdg
    · simpa only [hxn, hydv, Int.one_mul] using complex_fits_one t
    · simpa only [hxdv, Int.mul_zero] using complex_fits_zero t
    · simp [hxn, hxdv, hydv]
    · simp [hxd]
  · obtain ⟨xd, yd, hdg, hxdv, hydv⟩ :=
      complex_divgcd_positive_zero x.den y.den hxd hyd
    have hgate : (nativeRationalIsInfinite x &&
        eqRatSource JuliaLean.base.int.eq JuliaLean.base.int.eq x y) = false := by
      simp [complex_native_infinite_eq, show x.den.val ≠ 0 by omega]
    apply complex_native_add_to_infinity x y xd yd hgate hdg
    · simpa only [hydv, Int.mul_zero] using complex_fits_zero t
    · simpa only [hyn, hxdv, Int.one_mul] using complex_fits_one t
    · simp [hyn, hxdv, hydv]
    · simp [hydv]


private theorem complex_native_abs2_one_infinite {t : IntTy}
    (y : JuliaLean.base.complex.Complex (Rat t))
    (hre : Normalized y.re) (him : Normalized y.im)
    (hinf :
      (y.re.den.val = 0 ∧ 0 < y.im.den.val) ∨
      (0 < y.re.den.val ∧ y.im.den.val = 0)) :
    (ComplexRationalMagnitudeFits t
        (y.re.num.val, y.re.den.val) (y.im.num.val, y.im.den.val) →
      ∃ q, nativeComplexRationalAbs2 y = .ok q ∧ Normalized q ∧
        (q.num.val, q.den.val) = (1, 0)) ∧
    (¬ ComplexRationalMagnitudeFits t
        (y.re.num.val, y.re.den.val) (y.im.num.val, y.im.den.val) →
      ∃ message, nativeComplexRationalAbs2 y = .error (.overflowError message)) := by
  let squareSafe :=
    ComplexRationalFits t (y.re.num.val * y.re.num.val) ∧
    ComplexRationalFits t (y.re.den.val * y.re.den.val) ∧
    ComplexRationalFits t (y.im.num.val * y.im.num.val) ∧
    ComplexRationalFits t (y.im.den.val * y.im.den.val)
  have hsq := complex_native_abs2_square_stages y hre him
  rcases hinf with ⟨hred, himd⟩ | ⟨hred, himd⟩
  · have hrn := complex_normalized_infinite_num_square y.re hre hred
    have hddpos : 0 < y.im.den.val * y.im.den.val := Int.mul_pos himd himd
    have hddne : y.im.den.val * y.im.den.val ≠ 0 := by omega
    have hdabs : ((y.im.den.val * y.im.den.val).natAbs : Int) =
        y.im.den.val * y.im.den.val := Int.natAbs_of_nonneg (by omega)
    have hcriterion : ComplexRationalMagnitudeFits t
        (y.re.num.val, y.re.den.val) (y.im.num.val, y.im.den.val) ↔ squareSafe := by
      simp [ComplexRationalMagnitudeFits, squareSafe, Int.pow_succ, Int.pow_zero,
        Int.one_mul, hred, hrn, show y.im.den.val ≠ 0 by omega, hdabs, hddne,
        complex_fits_zero, complex_fits_one]
    constructor
    · intro hfit
      obtain ⟨r, i, hrun, hr, hi, hrnv, hrdv, hinv, hidv⟩ := hsq.1 (hcriterion.mp hfit)
      have hrn1 : r.num.val = 1 := hrnv.trans hrn
      have hrd0 : r.den.val = 0 := by simpa only [hred, Int.zero_mul] using hrdv
      have hidpos : 0 < i.den.val := by rw [hidv]; exact hddpos
      obtain ⟨q, hq, hqn, hqv⟩ := complex_native_add_one_infinite r i
        (Or.inl ⟨hrn1, hrd0, hidpos⟩)
      exact ⟨q, hrun.trans hq, hqn, hqv⟩
    · intro hfit
      apply hsq.2
      intro hs
      exact hfit (hcriterion.mpr hs)
  · have hin := complex_normalized_infinite_num_square y.im him himd
    have hcdpos : 0 < y.re.den.val * y.re.den.val := Int.mul_pos hred hred
    have hcdne : y.re.den.val * y.re.den.val ≠ 0 := by omega
    have hdabs : ((y.re.den.val * y.re.den.val).natAbs : Int) =
        y.re.den.val * y.re.den.val := Int.natAbs_of_nonneg (by omega)
    have hcriterion : ComplexRationalMagnitudeFits t
        (y.re.num.val, y.re.den.val) (y.im.num.val, y.im.den.val) ↔ squareSafe := by
      simp [ComplexRationalMagnitudeFits, squareSafe, Int.pow_succ, Int.pow_zero,
        Int.one_mul, himd, hin, show y.re.den.val ≠ 0 by omega, hdabs, hcdne,
        complex_fits_zero, complex_fits_one]
    constructor
    · intro hfit
      obtain ⟨r, i, hrun, hr, hi, hrnv, hrdv, hinv, hidv⟩ := hsq.1 (hcriterion.mp hfit)
      have hin1 : i.num.val = 1 := hinv.trans hin
      have hid0 : i.den.val = 0 := by simpa only [himd, Int.zero_mul] using hidv
      have hrdpos : 0 < r.den.val := by rw [hrdv]; exact hcdpos
      obtain ⟨q, hq, hqn, hqv⟩ := complex_native_add_one_infinite r i
        (Or.inr ⟨hrdpos, hin1, hid0⟩)
      exact ⟨q, hrun.trans hq, hqn, hqv⟩
    · intro hfit
      apply hsq.2
      intro hs
      exact hfit (hcriterion.mpr hs)

private theorem complex_native_abs2_total {t : IntTy}
    (y : JuliaLean.base.complex.Complex (Rat t))
    (hre : Normalized y.re) (him : Normalized y.im) :
    (ComplexRationalMagnitudeFits t
        (y.re.num.val, y.re.den.val) (y.im.num.val, y.im.den.val) →
      ∃ q, nativeComplexRationalAbs2 y = .ok q ∧ Normalized q ∧
        (q.num.val, q.den.val) = ComplexRationalMagnitude
          (y.re.num.val, y.re.den.val) (y.im.num.val, y.im.den.val)) ∧
    (¬ ComplexRationalMagnitudeFits t
        (y.re.num.val, y.re.den.val) (y.im.num.val, y.im.den.val) →
      ∃ message, nativeComplexRationalAbs2 y = .error (.overflowError message)) := by
  by_cases hred : y.re.den.val = 0
  · by_cases himd : y.im.den.val = 0
    · obtain ⟨hfit, q, hq, hnorm, hv⟩ :=
        complex_native_abs2_both_infinite y hre him hred himd
      constructor
      · intro _
        refine ⟨q, hq, hnorm, ?_⟩
        simpa [ComplexRationalMagnitude, hred, himd] using hv
      · intro hn
        exact (hn hfit).elim
    · have hidpos : 0 < y.im.den.val := by have h := him.1; omega
      have h := complex_native_abs2_one_infinite y hre him (Or.inl ⟨hred, hidpos⟩)
      constructor
      · intro hf
        obtain ⟨q, hq, hnorm, hv⟩ := h.1 hf
        refine ⟨q, hq, hnorm, ?_⟩
        simpa [ComplexRationalMagnitude, hred] using hv
      · exact h.2
  · have hrdpos : 0 < y.re.den.val := by have h := hre.1; omega
    by_cases himd : y.im.den.val = 0
    · have h := complex_native_abs2_one_infinite y hre him (Or.inr ⟨hrdpos, himd⟩)
      constructor
      · intro hf
        obtain ⟨q, hq, hnorm, hv⟩ := h.1 hf
        refine ⟨q, hq, hnorm, ?_⟩
        simpa [ComplexRationalMagnitude, himd] using hv
      · exact h.2
    · have hidpos : 0 < y.im.den.val := by have h := him.1; omega
      exact complex_native_abs2_finite_total y hre him hrdpos hidpos


private theorem complex_square_nonnegative (n : Int) : 0 ≤ n ^ 2 := by
  rw [Int.pow_succ, Int.pow_one]
  by_cases hn : n < 0
  · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg hn hn)
  · exact Int.mul_nonneg (by omega) (by omega)

private theorem complex_square_positive (n : Int) (hn : n ≠ 0) : 0 < n ^ 2 := by
  rw [Int.pow_succ, Int.pow_one]
  by_cases hneg : n < 0
  · exact Int.mul_pos_of_neg_of_neg hneg hneg
  · exact Int.mul_pos (by omega) (by omega)

private theorem complex_magnitude_nonnegative (c d : Int × Int) :
    0 ≤ (ComplexRationalMagnitude c d).1 ∧
      0 ≤ (ComplexRationalMagnitude c d).2 := by
  by_cases hi : c.2 = 0 ∨ d.2 = 0
  · simp [ComplexRationalMagnitude, hi]
  · simp only [ComplexRationalMagnitude, if_neg hi, ComplexRationalReduced]
    have hcn := complex_square_nonnegative c.1
    have hcd := complex_square_nonnegative c.2
    have hdn := complex_square_nonnegative d.1
    have hdd := complex_square_nonnegative d.2
    constructor
    · exact Int.tdiv_nonneg
        (Int.add_nonneg (Int.mul_nonneg hcn hdd) (Int.mul_nonneg hdn hcd))
        (Int.natCast_nonneg _)
    · exact Int.tdiv_nonneg (Int.mul_nonneg hcd hdd) (Int.natCast_nonneg _)

private theorem complex_reduced_factors {t : IntTy} (q : Rat t) (n d : Int)
    (hq : Normalized q)
    (hv : (q.num.val, q.den.val) = ComplexRationalReduced n d) :
    ∃ g : Int, 0 < g ∧ q.num.val * g = n ∧ q.den.val * g = d := by
  let g : Int := Nat.gcd n.natAbs d.natAbs
  have hnv : q.num.val = n.tdiv g := congrArg Prod.fst hv
  have hdv : q.den.val = d.tdiv g := congrArg Prod.snd hv
  have hgnonneg : 0 ≤ g := Int.natCast_nonneg _
  have hgne : g ≠ 0 := by
    intro hg
    have hqn : q.num.val = 0 := by simpa [hg] using hnv
    have hqd : q.den.val = 0 := by simpa [hg] using hdv
    have hcop := hq.2
    simp [hqn, hqd] at hcop
  refine ⟨g, by omega, ?_, ?_⟩
  · rw [hnv]
    exact DivGcdCtorLemmas.tdiv_mul_cancel_of_dvd n (Nat.gcd n.natAbs d.natAbs)
      (Nat.gcd_dvd_left _ _)
  · rw [hdv]
    exact DivGcdCtorLemmas.tdiv_mul_cancel_of_dvd d (Nat.gcd n.natAbs d.natAbs)
      (Nat.gcd_dvd_right _ _)

private theorem complex_magnitude_zero_real (cn cd dn dd : Int)
    (hcd : 0 < cd) (hdd : 0 < dd)
    (hm : cn ^ 2 * dd ^ 2 + dn ^ 2 * cd ^ 2 = 0) : cn = 0 := by
  have hright : 0 ≤ dn ^ 2 * cd ^ 2 :=
    Int.mul_nonneg (complex_square_nonnegative dn) (complex_square_nonnegative cd)
  apply Classical.byContradiction
  intro hcn
  have hleft : 0 < cn ^ 2 * dd ^ 2 :=
    Int.mul_pos (complex_square_positive cn hcn)
      (complex_square_positive dd (by omega))
  omega

private def complex_inverse_value {s : IntTy}
    (y n : JuliaLean.base.complex.Complex (Rat s)) (d : Rat s) : Prop :=
  let infinite := y.re.den.val = 0 ∨ y.im.den.val = 0
  Normalized n.re ∧ Normalized n.im ∧ Normalized d ∧
  (n.re.num.val, n.re.den.val) =
    (if infinite then (0, 1) else (y.re.num.val, y.re.den.val)) ∧
  (n.im.num.val, n.im.den.val) =
    (if infinite then (0, 1) else (-y.im.num.val, y.im.den.val)) ∧
  (d.num.val, d.den.val) = ComplexRationalMagnitude
    (y.re.num.val, y.re.den.val) (y.im.num.val, y.im.den.val)

private theorem complex_inverse_value_nonnegative {s : IntTy}
    (y n : JuliaLean.base.complex.Complex (Rat s)) (d : Rat s)
    (h : complex_inverse_value y n d) : 0 ≤ d.num.val ∧ 0 ≤ d.den.val := by
  have hv := h.2.2.2.2.2
  have hm := complex_magnitude_nonnegative
    (y.re.num.val, y.re.den.val) (y.im.num.val, y.im.den.val)
  have hn := congrArg Prod.fst hv
  have hd := congrArg Prod.snd hv
  dsimp only at hn hd
  rw [hn, hd]
  exact hm


private theorem complex_convert_number {α β : Type}
    (construct : α → Jl β) (x : α) :
    JuliaLean.base.number.convertNumber construct x = construct x := by
  have hshape : JuliaLean.base.number.convertNumber construct x =
      JuliaLean.base.number.convertNumber (fun _ : Unit => construct x) () := rfl
  rw [hshape]
  cases construct x <;> rfl

private theorem complex_native_zero_total {t : IntTy}
    (y : JuliaLean.base.complex.Complex (Rat t)) :
    ∃ z, nativeComplexRationalZero y = .ok z ∧
      Normalized z.re ∧ Normalized z.im ∧
      (z.re.num.val, z.re.den.val) = (0, 1) ∧
      (z.im.num.val, z.im.den.val) = (0, 1) := by
  have hf0 : t.min ≤ 0 ∧ 0 ≤ t.max :=
    ⟨CoreLemmas.min_le_zero t, CoreLemmas.zero_le_max t⟩
  have hf1 : t.min ≤ 1 ∧ 1 ≤ t.max :=
    ⟨by have h := CoreLemmas.min_le_zero t; omega, CoreLemmas.one_le_max t⟩
  let n : JInt t := ⟨0, hf0⟩
  let d : JInt t := ⟨1, hf1⟩
  let q : Rat t := ⟨n, d⟩
  have hl0 : (JInt.lit .i64 0).val = 0 :=
    JuliaLean.Proofs.base.int.lit_of_fits
      ⟨CoreLemmas.min_le_zero .i64, CoreLemmas.zero_le_max .i64⟩
  have hl1 : (JInt.lit .i64 1).val = 1 :=
    JuliaLean.Proofs.base.int.lit_of_fits
      ⟨by have h := CoreLemmas.min_le_zero .i64; omega, CoreLemmas.one_le_max .i64⟩
  have hc0 : JuliaLean.base.int.convert t (JInt.lit .i64 0) = .ok n := by
    unfold JuliaLean.base.int.convert
    rw [hl0]
    exact CoreLemmas.convert_of_fits hf0
  have hc1 : JuliaLean.base.int.convert t (JInt.lit .i64 1) = .ok d := by
    unfold JuliaLean.base.int.convert
    rw [hl1]
    exact CoreLemmas.convert_of_fits hf1
  have hcomponent : rationalIntAsSource (JInt t) (JuliaLean.base.int.convert t)
      (fun _ : JInt .i64 => JInt.lit .i64 1) (JInt.lit .i64 0) = .ok q := by
    simp only [rationalIntAsSource, hc0, hc1, Bind.bind, Except.bind,
      Pure.pure, Except.pure] <;> rfl
  have hq : Normalized q := by
    change 0 ≤ (1 : Int) ∧ Nat.gcd (0 : Int).natAbs (1 : Int).natAbs = 1
    decide
  refine ⟨⟨q, q⟩, ?_, hq, hq, rfl, rfl⟩
  simp only [nativeComplexRationalZero, JuliaLean.base.number.zeroValue,
    complex_convert_number, JuliaLean.base.complex.Complex_T_Real,
    JuliaLean.base.complex.constructTypedComplex]
  change (do
    let re ← rationalIntAsSource (JInt t) (JuliaLean.base.int.convert t)
      (fun _ : JInt .i64 => JInt.lit .i64 1) (JInt.lit .i64 0)
    let im ← rationalIntAsSource (JInt t) (JuliaLean.base.int.convert t)
      (fun _ : JInt .i64 => JInt.lit .i64 1) (JInt.lit .i64 0)
    pure (⟨re, im⟩ : JuliaLean.base.complex.Complex (Rat t))) = .ok ⟨q, q⟩
  simp only [hcomponent, Bind.bind, Except.bind, Pure.pure, Except.pure]

private def complex_inverse_numerator_run {s : IntTy}
    (y : JuliaLean.base.complex.Complex (Rat s)) :
    Jl (JuliaLean.base.complex.Complex (Rat s)) :=
  if bwor (nativeRationalIsInfinite y.re) (nativeRationalIsInfinite y.im) then do
    let z ← nativeComplexRationalZero y
    nativeComplexRationalConjugate z
  else nativeComplexRationalConjugate y

private def complex_inverse_numerator_value {s : IntTy}
    (y n : JuliaLean.base.complex.Complex (Rat s)) : Prop :=
  let infinite := y.re.den.val = 0 ∨ y.im.den.val = 0
  Normalized n.re ∧ Normalized n.im ∧
  (n.re.num.val, n.re.den.val) =
    (if infinite then (0, 1) else (y.re.num.val, y.re.den.val)) ∧
  (n.im.num.val, n.im.den.val) =
    (if infinite then (0, 1) else (-y.im.num.val, y.im.den.val))

private theorem complex_inverse_program {s : IntTy}
    (y : JuliaLean.base.complex.Complex (Rat s)) :
    complexRationalExactInverse y = (do
      let n ← complex_inverse_numerator_run y
      let d ← nativeComplexRationalAbs2 y
      pure (n, d)) := by
  let gate := bwor (nativeRationalIsInfinite y.re) (nativeRationalIsInfinite y.im) = true
  let finish (n : JuliaLean.base.complex.Complex (Rat s)) := do
    let d ← nativeComplexRationalAbs2 y
    pure (n, d)
  let zeroRun := nativeComplexRationalZero y
  let conj := @nativeComplexRationalConjugate s
  change (if gate then (do let z ← zeroRun; let n ← conj z; finish n)
    else (do let n ← conj y; finish n)) =
    (do let n ← (if gate then (do let z ← zeroRun; conj z) else conj y)
        finish n)
  by_cases h : gate
  · simp only [if_pos h]
    generalize zeroRun = run
    cases run <;> rfl
  · simp only [if_neg h]

private theorem complex_inverse_gate {s : IntTy}
    (y : JuliaLean.base.complex.Complex (Rat s)) :
    bwor (nativeRationalIsInfinite y.re) (nativeRationalIsInfinite y.im) =
      decide (y.re.den.val = 0 ∨ y.im.den.val = 0) := by
  rw [complex_native_infinite_eq, complex_native_infinite_eq]
  by_cases hr : y.re.den.val = 0 <;> by_cases hi : y.im.den.val = 0 <;>
    simp [bwor, hr, hi]

private theorem complex_inverse_numerator_total {s : IntTy}
    (y : JuliaLean.base.complex.Complex (Rat s))
    (hre : Normalized y.re) (him : Normalized y.im) :
    let safe := (y.re.den.val = 0 ∨ y.im.den.val = 0) ∨
      ComplexRationalFits s (-y.im.num.val)
    (safe → ∃ n, complex_inverse_numerator_run y = .ok n ∧
      complex_inverse_numerator_value y n) ∧
    (¬ safe → ∃ message,
      complex_inverse_numerator_run y = .error (.overflowError message)) := by
  intro safe
  by_cases hi : y.re.den.val = 0 ∨ y.im.den.val = 0
  · obtain ⟨z, hz, hzr, hzi, hzrv, hziv⟩ := complex_native_zero_total y
    have hzrn : z.re.num.val = 0 := congrArg Prod.fst hzrv
    have hzrd : z.re.den.val = 1 := congrArg Prod.snd hzrv
    have hzin : z.im.num.val = 0 := congrArg Prod.fst hziv
    have hzid : z.im.den.val = 1 := congrArg Prod.snd hziv
    have hnegfit : ComplexRationalFits s (-z.im.num.val) := by
      rw [hzin, Int.neg_zero]
      exact complex_fits_zero s
    obtain ⟨n, hn, hnr, hni, hnre, hnin, hnid⟩ :=
      (complex_native_conjugate_total z hzr hzi).1 hnegfit
    have hrun : complex_inverse_numerator_run y = .ok n := by
      simp only [complex_inverse_numerator_run, complex_inverse_gate, hi,
        decide_true, ↓reduceIte, hz, hn, Bind.bind, Except.bind]
    have hvalue : complex_inverse_numerator_value y n := by
      refine ⟨hnr, hni, ?_, ?_⟩
      · simpa only [hi, ↓reduceIte, hnre] using hzrv
      · simp only [hi, ↓reduceIte]
        apply Prod.ext
        · rw [hnin, hzin, Int.neg_zero]
        · exact hnid.trans hzid
    exact ⟨fun _ => ⟨n, hrun, hvalue⟩,
      fun h => False.elim (h (Or.inl hi))⟩
  · have hconj := complex_native_conjugate_total y hre him
    constructor
    · intro hsafe
      have hfit : ComplexRationalFits s (-y.im.num.val) := hsafe.resolve_left hi
      obtain ⟨n, hn, hnr, hni, hnre, hnin, hnid⟩ := hconj.1 hfit
      refine ⟨n, ?_, hnr, hni, ?_, ?_⟩
      · simp only [complex_inverse_numerator_run, complex_inverse_gate, hi,
          decide_false, Bool.false_eq_true, ↓reduceIte, hn]
      · simp only [hi, ↓reduceIte, hnre]
      · simp only [hi, ↓reduceIte]
        exact Prod.ext hnin hnid
    · intro hsafe
      have hfit : ¬ ComplexRationalFits s (-y.im.num.val) :=
        fun h => hsafe (Or.inr h)
      obtain ⟨message, he⟩ := hconj.2 hfit
      refine ⟨message, ?_⟩
      simp only [complex_inverse_numerator_run, complex_inverse_gate, hi,
        decide_false, Bool.false_eq_true, ↓reduceIte, he]

private theorem complex_inverse_total {s : IntTy}
    (y : JuliaLean.base.complex.Complex (Rat s))
    (hre : Normalized y.re) (him : Normalized y.im) :
    let safe :=
      ((y.re.den.val = 0 ∨ y.im.den.val = 0) ∨
        ComplexRationalFits s (-y.im.num.val)) ∧
      ComplexRationalMagnitudeFits s
        (y.re.num.val, y.re.den.val) (y.im.num.val, y.im.den.val)
    (safe → ∃ n d, complexRationalExactInverse y = .ok (n, d) ∧
      complex_inverse_value y n d) ∧
    (¬ safe → ∃ message,
      complexRationalExactInverse y = .error (.overflowError message)) ∧
    (∀ n d, complexRationalExactInverse y = .ok (n, d) →
      safe ∧ complex_inverse_value y n d) := by
  intro safe
  have hnum := complex_inverse_numerator_total y hre him
  have hden := complex_native_abs2_total y hre him
  have hsuccess : safe → ∃ n d,
      complexRationalExactInverse y = .ok (n, d) ∧
      complex_inverse_value y n d := by
    intro hsafe
    obtain ⟨n, hn, hnv⟩ := hnum.1 hsafe.1
    obtain ⟨d, hd, hdn, hdv⟩ := hden.1 hsafe.2
    refine ⟨n, d, ?_, hnv.1, hnv.2.1, hdn, hnv.2.2.1, hnv.2.2.2, hdv⟩
    simp only [complex_inverse_program, hn, hd, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  have hfailure : ¬ safe → ∃ message,
      complexRationalExactInverse y = .error (.overflowError message) := by
    intro hsafe
    by_cases hns : (y.re.den.val = 0 ∨ y.im.den.val = 0) ∨
        ComplexRationalFits s (-y.im.num.val)
    · obtain ⟨n, hn, _⟩ := hnum.1 hns
      have hds : ¬ ComplexRationalMagnitudeFits s
          (y.re.num.val, y.re.den.val) (y.im.num.val, y.im.den.val) :=
        fun h => hsafe ⟨hns, h⟩
      obtain ⟨message, hd⟩ := hden.2 hds
      refine ⟨message, ?_⟩
      simp only [complex_inverse_program, hn, hd, Bind.bind, Except.bind]
    · obtain ⟨message, hn⟩ := hnum.2 hns
      refine ⟨message, ?_⟩
      simp only [complex_inverse_program, hn, Bind.bind, Except.bind]
  refine ⟨hsuccess, hfailure, ?_⟩
  intro n d hrun
  by_cases hsafe : safe
  · obtain ⟨n', d', hr, hv⟩ := hsuccess hsafe
    have hp : (n', d') = (n, d) := Except.ok.inj (hr.symm.trans hrun)
    have hn : n' = n := congrArg Prod.fst hp
    have hd : d' = d := congrArg Prod.snd hp
    exact ⟨hsafe, by simpa only [hn, hd] using hv⟩
  · obtain ⟨message, he⟩ := hfailure hsafe
    rw [hrun] at he
    cases he


private theorem complex_divgcd_layer4 {t : IntTy} (a b : JInt t) :
    divgcdMixed a b = Layer4.dg (.bits t) (.bits t) a b := by
  let g : Int := Nat.gcd a.val.natAbs b.val.natAbs
  have hn := JuliaLean.Derived.Topic10.Group2.Models1G20DivgcdNative_proven t t a b
  have ho := DivGcdCtorLemmas.dgBits_spec a b
  by_cases hg : g = 0
  · rw [if_pos hg] at hn
    exact hn.trans (ho.1 hg).symm
  · rw [if_neg hg] at hn
    obtain ⟨u, v, hrn, hu, hv, _⟩ := hn
    obtain ⟨u', v', hro, hu', hv', _⟩ := ho.2 hg
    have huq : u.val = a.val.tdiv g := by
      calc
        u.val = (u.val * g).tdiv g := (Int.mul_tdiv_cancel _ hg).symm
        _ = a.val.tdiv g := by rw [hu]
    have hvq : v.val = b.val.tdiv g := by
      calc
        v.val = (v.val * g).tdiv g := (Int.mul_tdiv_cancel _ hg).symm
        _ = b.val.tdiv g := by rw [hv]
    have hue : u = u' := Subtype.ext (huq.trans hu'.symm)
    have hve : v = v' := Subtype.ext (hvq.trans hv'.symm)
    calc
      divgcdMixed a b = .ok (u, v) := hrn
      _ = .ok (u', v') := by rw [hue, hve]
      _ = Layer4.dg (.bits t) (.bits t) a b := hro.symm

private theorem complex_native_mixed_mul_bridge {t s : IntTy} (x : Rat t) (y : Rat s) :
    mulRatRatSource (jintPromoteOps t s) divgcdMixed x y =
      mulRatRatSource (jintPromoteOps t s)
        (Layer4.dg (.bits (t.promote s)) (.bits (t.promote s))) x y := by
  have h : @divgcdMixed (t.promote s) (t.promote s) =
      Layer4.dg (.bits (t.promote s)) (.bits (t.promote s)) := by
    funext a b
    exact complex_divgcd_layer4 a b
  rw [h]

private theorem complex_native_mixed_mul_success {t s : IntTy}
    (x : Rat t) (y : Rat s) (hx : Normalized x) (hy : Normalized y)
    (hfit : ComplexRationalProductFits (t.promote s)
      (x.num.val, x.den.val) (y.num.val, y.den.val)) :
    ∃ q, mulRatRatSource (jintPromoteOps t s) divgcdMixed x y = .ok q ∧
      Layer4.Represents (.bits (t.promote s)) q
        (x.num.val * y.num.val) (x.den.val * y.den.val) := by
  obtain ⟨hxn, hyd, hg, hxd, hyn, hh, hn, hd⟩ := hfit
  have h := Layer11.multiplication_exact_proven
    (Layer4.IntegerParameters.bits t) (Layer4.IntegerParameters.bits s)
    (Layer4.IntegerParameters.bits (t.promote s))
    (Layer4.PromotionParameters.bits t s) x y hx hy
  have hc : Layer4.Converts (.bits t) (.bits s) (.bits (t.promote s)) x y :=
    ⟨hxn, hxd, hyn, hyd⟩
  obtain ⟨q, hq, hvalue⟩ := ((h.2 hc).2 hg hh).1 ⟨hn, hd⟩
  refine ⟨q, ?_, hvalue⟩
  rw [complex_native_mixed_mul_bridge]
  exact hq

private theorem complex_native_mixed_mul_failure {t s : IntTy}
    (x : Rat t) (y : Rat s) (hx : Normalized x) (hy : Normalized y)
    (hfit : ¬ ComplexRationalProductFits (t.promote s)
      (x.num.val, x.den.val) (y.num.val, y.den.val)) :
    ∃ error, mulRatRatSource (jintPromoteOps t s) divgcdMixed x y = .error error := by
  let p := Layer4.IntegerParameters.bits (t.promote s)
  let i := Layer4.IntegerParameters.bits t
  let j := Layer4.IntegerParameters.bits s
  let g : Int := Nat.gcd x.num.val.natAbs y.den.val.natAbs
  let k : Int := Nat.gcd x.den.val.natAbs y.num.val.natAbs
  let n := x.num.val.tdiv g * y.num.val.tdiv k
  let d := x.den.val.tdiv k * y.den.val.tdiv g
  have h := Layer11.multiplication_exact_proven i j p
    (Layer4.PromotionParameters.bits t s) x y hx hy
  have herr : JuliaLean.Statements.rational.Layer11.HasError
      (mulRatRatSource (jintPromoteOps t s) (Layer4.dg p p) x y) := by
    by_cases hc : Layer4.Converts i j p x y
    · by_cases hg : g = 0
      · exact (h.2 hc).1 (Or.inl hg)
      · by_cases hk : k = 0
        · exact (h.2 hc).1 (Or.inr hk)
        · have hpair : ¬ Layer4.FitsPair p n d := by
            intro hp
            exact hfit ⟨hc.1, hc.2.2.2, hg, hc.2.1, hc.2.2.1, hk, hp.1, hp.2⟩
          exact ((h.2 hc).2 hg hk).2 hpair
    · exact h.1 hc
  obtain ⟨error, he⟩ := herr
  refine ⟨error, ?_⟩
  rw [complex_native_mixed_mul_bridge]
  exact he


private def complex_stage_total {α : Type} (run : Jl α) : Prop :=
  (∃ a, run = .ok a) ∨ ComplexRationalDivisionError run

private theorem complex_stage_pure {α : Type} (a : α) :
    complex_stage_total (pure a : Jl α) := by
  exact Or.inl ⟨a, rfl⟩

private theorem complex_stage_bind {α β : Type} (run : Jl α) (next : α → Jl β)
    (hrun : complex_stage_total run) (hnext : ∀ a, complex_stage_total (next a)) :
    complex_stage_total (do let a ← run; next a) := by
  rcases hrun with ⟨a, ha⟩ | he
  · simpa only [ha, Bind.bind, Except.bind] using hnext a
  · right
    rcases he with he | ⟨message, he⟩ | ⟨message, he⟩
    · exact Or.inl (by simp only [he, Bind.bind, Except.bind])
    · exact Or.inr (Or.inl ⟨message, by simp only [he, Bind.bind, Except.bind]⟩)
    · exact Or.inr (Or.inr ⟨message, by simp only [he, Bind.bind, Except.bind]⟩)

private theorem complex_convert_stage {p : IntTy} (n : Int) :
    complex_stage_total (JInt.convert p.name p n) := by
  by_cases hfit : p.min ≤ n ∧ n ≤ p.max
  · exact Or.inl ⟨⟨n, hfit⟩, CoreLemmas.convert_of_fits hfit⟩
  · exact Or.inr (Or.inr (Or.inl ⟨p.name, CoreLemmas.convert_of_not_fits hfit⟩))

private theorem complex_promote_stage {t s : IntTy} (a : JInt t) (b : JInt s) :
    complex_stage_total ((jintPromoteOps t s).promote a b) := by
  change complex_stage_total (do
    let ap ← JInt.convert (t.promote s).name (t.promote s) a.val
    let bp ← JInt.convert (t.promote s).name (t.promote s) b.val
    pure (ap, bp))
  apply complex_stage_bind
  · exact complex_convert_stage a.val
  · intro ap
    apply complex_stage_bind
    · exact complex_convert_stage b.val
    · intro bp
      exact complex_stage_pure (ap, bp)

private theorem complex_divgcd_stage {t s : IntTy} (a : JInt t) (b : JInt s) :
    complex_stage_total (divgcdMixed a b) := by
  have h := JuliaLean.Derived.Topic10.Group2.Models1G20DivgcdNative_proven t s a b
  by_cases hg : (Nat.gcd a.val.natAbs b.val.natAbs : Int) = 0
  · rw [if_pos hg] at h
    exact Or.inr (Or.inl h)
  · rw [if_neg hg] at h
    obtain ⟨u, v, hr, _⟩ := h
    exact Or.inl ⟨(u, v), hr⟩

private theorem complex_checked_mul_stage {t : IntTy} (a b : JInt t) :
    complex_stage_total (checkedMul a b) := by
  have h := complex_checked_mul_total a b
  by_cases hfit : ComplexRationalFits t (a.val * b.val)
  · obtain ⟨c, hc, _⟩ := h.1 hfit
    exact Or.inl ⟨c, hc⟩
  · obtain ⟨message, hm⟩ := h.2 hfit
    exact Or.inr (Or.inr (Or.inr ⟨message, hm⟩))

private theorem complex_native_mixed_mul_stage {t s : IntTy} (x : Rat t) (y : Rat s) :
    complex_stage_total (mulRatRatSource (jintPromoteOps t s) divgcdMixed x y) := by
  unfold mulRatRatSource
  apply complex_stage_bind
  · exact complex_promote_stage x.num y.den
  · intro promoted
    rcases promoted with ⟨xnum, yden⟩
    apply complex_stage_bind
    · exact complex_divgcd_stage xnum yden
    · intro reduced
      rcases reduced with ⟨xn, yd⟩
      apply complex_stage_bind
      · exact complex_promote_stage x.den y.num
      · intro promoted
        rcases promoted with ⟨xden, ynum⟩
        apply complex_stage_bind
        · exact complex_divgcd_stage xden ynum
        · intro reduced
          rcases reduced with ⟨xd, yn⟩
          apply complex_stage_bind
          · exact complex_checked_mul_stage xn yn
          · intro n
            apply complex_stage_bind
            · exact complex_checked_mul_stage xd yd
            · intro d
              exact complex_stage_pure (unsafeRationalSameSource n d)

private theorem complex_native_mixed_mul_complete {t s : IntTy}
    (x : Rat t) (y : Rat s) (hx : Normalized x) (hy : Normalized y) :
    let run := mulRatRatSource (jintPromoteOps t s) divgcdMixed x y
    let fits := ComplexRationalProductFits (t.promote s)
      (x.num.val, x.den.val) (y.num.val, y.den.val)
    (fits → ∃ q, run = .ok q ∧
      Layer4.Represents (.bits (t.promote s)) q
        (x.num.val * y.num.val) (x.den.val * y.den.val)) ∧
    (¬ fits → ComplexRationalDivisionError run) ∧
    (∀ q, run = .ok q →
      Layer4.Represents (.bits (t.promote s)) q
        (x.num.val * y.num.val) (x.den.val * y.den.val)) := by
  intro run fits
  refine ⟨complex_native_mixed_mul_success x y hx hy, ?_, ?_⟩
  · intro hfit
    obtain ⟨error, he⟩ := complex_native_mixed_mul_failure x y hx hy hfit
    rcases complex_native_mixed_mul_stage x y with ⟨q, hq⟩ | herror
    · rw [he] at hq
      cases hq
    · exact herror
  · intro q hq
    by_cases hfit : fits
    · obtain ⟨r, hr, hvalue⟩ := complex_native_mixed_mul_success x y hx hy hfit
      have he : r = q := Except.ok.inj (hr.symm.trans hq)
      simpa only [he] using hvalue
    · obtain ⟨error, he⟩ := complex_native_mixed_mul_failure x y hx hy hfit
      dsimp only [run] at hq
      rw [he] at hq
      cases hq


private theorem complex_promote_pair_values {t s : IntTy}
    (a : JInt t) (b : JInt s) (ap bp : JInt (t.promote s))
    (h : (jintPromoteOps t s).promote a b = .ok (ap, bp)) :
    ap.val = a.val ∧ bp.val = b.val := by
  change (do
    let u ← JInt.convert (t.promote s).name (t.promote s) a.val
    let v ← JInt.convert (t.promote s).name (t.promote s) b.val
    pure (u, v)) = .ok (ap, bp) at h
  cases ha : JInt.convert (t.promote s).name (t.promote s) a.val with
  | error e => simp [ha, Bind.bind, Except.bind] at h
  | ok u =>
    cases hb : JInt.convert (t.promote s).name (t.promote s) b.val with
    | error e => simp [ha, hb, Bind.bind, Except.bind] at h
    | ok v =>
      have hp : (u, v) = (ap, bp) := Except.ok.inj (by
        simpa only [ha, hb, Bind.bind, Except.bind, Pure.pure, Except.pure] using h)
      have hu : u.val = a.val := ((CoreLemmas.convert_eq_ok_iff a.val u).mp ha).2
      have hv : v.val = b.val := ((CoreLemmas.convert_eq_ok_iff b.val v).mp hb).2
      have hup : u = ap := congrArg Prod.fst hp
      have hvp : v = bp := congrArg Prod.snd hp
      simpa only [hup, hvp] using And.intro hu hv

private theorem complex_divgcd_success_values {t s : IntTy}
    (a : JInt t) (b : JInt s) (u : JInt t) (v : JInt s)
    (h : divgcdMixed a b = .ok (u, v)) :
    let g : Int := Nat.gcd a.val.natAbs b.val.natAbs
    0 < g ∧ u.val * g = a.val ∧ v.val * g = b.val := by
  let g : Int := Nat.gcd a.val.natAbs b.val.natAbs
  have hspec := JuliaLean.Derived.Topic10.Group2.Models1G20DivgcdNative_proven t s a b
  by_cases hg : g = 0
  · rw [if_pos hg, h] at hspec
    cases hspec
  · rw [if_neg hg] at hspec
    obtain ⟨u', v', hrun, hu, hv, _⟩ := hspec
    have hp : (u', v') = (u, v) := Except.ok.inj (hrun.symm.trans h)
    have hue : u' = u := congrArg Prod.fst hp
    have hve : v' = v := congrArg Prod.snd hp
    have hgnonneg : 0 ≤ g := Int.natCast_nonneg _
    refine ⟨by omega, ?_, ?_⟩
    · simpa only [hue] using hu
    · simpa only [hve] using hv

private theorem complex_divgcd_nonnegative_left {t s : IntTy}
    (a : JInt t) (b : JInt s) (u : JInt t) (v : JInt s)
    (ha : 0 ≤ a.val) (h : divgcdMixed a b = .ok (u, v)) :
    0 ≤ u.val := by
  obtain ⟨hg, hu, _⟩ := complex_divgcd_success_values a b u v h
  apply Classical.byContradiction
  intro hn
  have hmul := Int.mul_neg_of_neg_of_pos (by omega : u.val < 0) hg
  rw [hu] at hmul
  omega

private theorem complex_divgcd_nonnegative_right {t s : IntTy}
    (a : JInt t) (b : JInt s) (u : JInt t) (v : JInt s)
    (hb : 0 ≤ b.val) (h : divgcdMixed a b = .ok (u, v)) :
    0 ≤ v.val := by
  obtain ⟨hg, _, hv⟩ := complex_divgcd_success_values a b u v h
  apply Classical.byContradiction
  intro hn
  have hmul := Int.mul_neg_of_neg_of_pos (by omega : v.val < 0) hg
  rw [hv] at hmul
  omega

private theorem complex_checked_mul_success_value {t : IntTy}
    (a b c : JInt t) (h : checkedMul a b = .ok c) :
    c.val = a.val * b.val := by
  have hspec := complex_checked_mul_total a b
  by_cases hfit : ComplexRationalFits t (a.val * b.val)
  · obtain ⟨d, hd, hv⟩ := hspec.1 hfit
    have he : d = c := Except.ok.inj (hd.symm.trans h)
    simpa only [he] using hv
  · obtain ⟨message, he⟩ := hspec.2 hfit
    rw [h] at he
    cases he

private theorem complex_native_div_as_mul_reciprocal {t s : IntTy}
    (x : Rat t) (y : Rat s) (hx : Normalized x)
    (hy : Normalized y) (hyn : 0 ≤ y.num.val) :
    divRatRatSource (jintPromoteOps t s) divgcdMixed x y =
      mulRatRatSource (jintPromoteOps t s) divgcdMixed x
        (⟨y.den, y.num⟩ : Rat s) := by
  change (do
    let (an, bn) ← (jintPromoteOps t s).promote x.num y.num
    let (ar, br) ← divgcdMixed an bn
    let (ad, bd) ← (jintPromoteOps t s).promote x.den y.den
    let (adr, bdr) ← divgcdMixed ad bd
    let ar ← if (adr.val == 0) && decide (br.val < 0) then checkedNeg ar else pure ar
    let n ← checkedMul ar bdr
    let d ← checkedMul adr br
    checkedDenSameSource (jintOps (t.promote s)) n d) =
      (do
        let (an, bn) ← (jintPromoteOps t s).promote x.num y.num
        let (ar, br) ← divgcdMixed an bn
        let (ad, bd) ← (jintPromoteOps t s).promote x.den y.den
        let (adr, bdr) ← divgcdMixed ad bd
        let n ← checkedMul ar bdr
        let d ← checkedMul adr br
        pure (unsafeRationalSameSource n d))
  cases hpn : (jintPromoteOps t s).promote x.num y.num with
  | error e => simp only [hpn, Bind.bind, Except.bind]
  | ok pn =>
    rcases pn with ⟨an, bn⟩
    simp only [hpn, Bind.bind, Except.bind]
    cases hgn : divgcdMixed an bn with
    | error e => simp only [hgn, Bind.bind, Except.bind]
    | ok gn =>
      rcases gn with ⟨ar, br⟩
      simp only [hgn, Bind.bind, Except.bind]
      cases hpd : (jintPromoteOps t s).promote x.den y.den with
      | error e => simp only [hpd, Bind.bind, Except.bind]
      | ok pd =>
        rcases pd with ⟨ad, bd⟩
        simp only [hpd, Bind.bind, Except.bind]
        cases hgd : divgcdMixed ad bd with
        | error e => simp only [hgd, Bind.bind, Except.bind]
        | ok gd =>
          rcases gd with ⟨adr, bdr⟩
          have hpnv := complex_promote_pair_values x.num y.num an bn hpn
          have hpdv := complex_promote_pair_values x.den y.den ad bd hpd
          have hbr : 0 ≤ br.val := complex_divgcd_nonnegative_right an bn ar br
            (by rw [hpnv.2]; exact hyn) hgn
          have hadr : 0 ≤ adr.val := complex_divgcd_nonnegative_left ad bd adr bdr
            (by rw [hpdv.1]; exact hx.1) hgd
          have hbrneg : ¬ br.val < 0 := by omega
          simp only [hgd, hbrneg, decide_false, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
            Pure.pure, Except.pure]
          cases hn : checkedMul ar bdr with
          | error e => simp only [hn, Bind.bind, Except.bind]
          | ok n =>
            simp only [hn, Bind.bind, Except.bind]
            cases hd : checkedMul adr br with
            | error e => simp only [hd, Bind.bind, Except.bind]
            | ok d =>
              have hdv := complex_checked_mul_success_value adr br d hd
              have hdnonneg : 0 ≤ d.val := by
                rw [hdv]
                exact Int.mul_nonneg hadr hbr
              have hdneg : ¬ d.val < 0 := by omega
              simp only [hd, Bind.bind, Except.bind, checkedDenSameSource,
                checkedDenTypeSource, jintOps, hdneg, decide_false,
                Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] <;> rfl

private theorem complex_nonnegative_reciprocal_normalized {s : IntTy}
    (y : Rat s) (hy : Normalized y) (hyn : 0 ≤ y.num.val) :
    Normalized (⟨y.den, y.num⟩ : Rat s) := by
  refine ⟨hyn, ?_⟩
  simpa only [Nat.gcd_comm] using hy.2


private theorem complex_native_mixed_div_complete {t s : IntTy}
    (x : Rat t) (y : Rat s) (hx : Normalized x) (hy : Normalized y)
    (hyn : 0 ≤ y.num.val) :
    let run := divRatRatSource (jintPromoteOps t s) divgcdMixed x y
    let fits := ComplexRationalMagnitudeDivisionFits (t.promote s)
      (x.num.val, x.den.val) (y.num.val, y.den.val)
    (fits → ∃ q, run = .ok q ∧
      Layer4.Represents (.bits (t.promote s)) q
        (x.num.val * y.den.val) (x.den.val * y.num.val)) ∧
    (¬ fits → ComplexRationalDivisionError run) ∧
    (∀ q, run = .ok q →
      Layer4.Represents (.bits (t.promote s)) q
        (x.num.val * y.den.val) (x.den.val * y.num.val)) := by
  intro run fits
  let reciprocal : Rat s := ⟨y.den, y.num⟩
  have hr : Normalized reciprocal := complex_nonnegative_reciprocal_normalized y hy hyn
  have h := complex_native_mixed_mul_complete x reciprocal hx hr
  have he : run = mulRatRatSource (jintPromoteOps t s) divgcdMixed x reciprocal :=
    complex_native_div_as_mul_reciprocal x y hx hy hyn
  have hf : fits ↔ ComplexRationalProductFits (t.promote s)
      (x.num.val, x.den.val) (reciprocal.num.val, reciprocal.den.val) := by
    change (0 ≤ y.num.val ∧ 0 ≤ y.den.val ∧ _) ↔ _
    exact ⟨fun h => h.2.2, fun h => ⟨hyn, hy.1, h⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hfit
    obtain ⟨q, hq, hv⟩ := h.1 (hf.mp hfit)
    exact ⟨q, he.trans hq, hv⟩
  · intro hfit
    rw [he]
    apply h.2.1
    intro hp
    exact hfit (hf.mpr hp)
  · intro q hq
    exact h.2.2 q (he.symm.trans hq)

private theorem complex_error_not_ok {α : Type} (run : Jl α)
    (h : ComplexRationalDivisionError run) (q : α) : run ≠ .ok q := by
  intro hq
  rcases h with he | ⟨message, he⟩ | ⟨message, he⟩ <;> rw [he] at hq <;> cases hq

private theorem complex_product_success_fits {t s : IntTy}
    (x : Rat t) (y : Rat s) (q : Rat (t.promote s))
    (hx : Normalized x) (hy : Normalized y)
    (h : mulRatRatSource (jintPromoteOps t s) divgcdMixed x y = .ok q) :
    ComplexRationalProductFits (t.promote s)
      (x.num.val, x.den.val) (y.num.val, y.den.val) := by
  apply Classical.byContradiction
  intro hf
  exact complex_error_not_ok _ ((complex_native_mixed_mul_complete x y hx hy).2.1 hf) q h

private theorem complex_division_success_fits {t s : IntTy}
    (x : Rat t) (y : Rat s) (q : Rat (t.promote s))
    (hx : Normalized x) (hy : Normalized y) (hyn : 0 ≤ y.num.val)
    (h : divRatRatSource (jintPromoteOps t s) divgcdMixed x y = .ok q) :
    ComplexRationalMagnitudeDivisionFits (t.promote s)
      (x.num.val, x.den.val) (y.num.val, y.den.val) := by
  apply Classical.byContradiction
  intro hf
  exact complex_error_not_ok _ ((complex_native_mixed_div_complete x y hx hy hyn).2.1 hf) q h


private theorem complex_represents_zero {t : IntTy} (q : Rat t) (d : Int)
    (h : Layer4.Represents (.bits t) q 0 d) :
    d ≠ 0 ∧ q.num.val = 0 ∧ q.den.val = 1 := by
  have hv := complex_represents_scalar_value q 0 d h
  have hd : d ≠ 0 := by
    rcases hv.1 with hn | hd
    · exact False.elim (hn rfl)
    · exact hd
  have hqn : q.num.val = 0 := by
    have hc := h.2.1
    change q.num.val * d = 0 * q.den.val at hc
    rw [Int.zero_mul] at hc
    rcases Int.mul_eq_zero.mp hc with hn | hd0
    · exact hn
    · exact False.elim (hd hd0)
  have hqabs : q.den.val.natAbs = 1 := by
    have hc : Nat.gcd q.num.val.natAbs q.den.val.natAbs = 1 := h.1.2
    simpa only [hqn, Int.natAbs_zero, Nat.gcd_zero_left] using hc
  have hden : 0 ≤ q.den.val := h.1.1
  have habs := Int.natAbs_of_nonneg hden
  rw [hqabs] at habs
  exact ⟨hd, hqn, by omega⟩

private theorem complex_fraction_composition {p s r : IntTy}
    (product : Rat p) (magnitude : Rat s) (q : Rat r)
    (A B M D : Int) (hB : 0 ≤ B)
    (hp : Layer4.Represents (.bits p) product A B)
    (hm : Normalized magnitude)
    (hmv : (magnitude.num.val, magnitude.den.val) = ComplexRationalReduced M D)
    (hq : Layer4.Represents (.bits r) q
      (product.num.val * magnitude.den.val) (product.den.val * magnitude.num.val)) :
    Layer4.Represents (.bits r) q (A * D) (B * M) := by
  have hpv := (complex_represents_reduced product A B hB hp).2
  obtain ⟨gp, hgp, hpn, hpd⟩ := complex_reduced_factors product A B hp.1 hpv
  obtain ⟨gm, hgm, hmn, hmd⟩ := complex_reduced_factors magnitude M D hm hmv
  have hs := (complex_represents_scale q
    (product.num.val * magnitude.den.val) (product.den.val * magnitude.num.val)
    (gp * gm) (Int.mul_pos hgp hgm)).mpr hq
  have hn : (product.num.val * magnitude.den.val) * (gp * gm) = A * D := by
    calc
      (product.num.val * magnitude.den.val) * (gp * gm) =
          (product.num.val * gp) * (magnitude.den.val * gm) := by ac_rfl
      _ = A * D := by rw [hpn, hmd]
  have hd : (product.den.val * magnitude.num.val) * (gp * gm) = B * M := by
    calc
      (product.den.val * magnitude.num.val) * (gp * gm) =
          (product.den.val * gp) * (magnitude.num.val * gm) := by ac_rfl
      _ = B * M := by rw [hpd, hmn]
  simpa only [hn, hd] using hs

private theorem complex_quotient_finite_value {t s p r : IntTy}
    (x : Rat t) (y n : JuliaLean.base.complex.Complex (Rat s))
    (magnitude : Rat s) (pr pi : Rat p) (qr qi : Rat r)
    (hx : Normalized x) (hre : Normalized y.re) (him : Normalized y.im)
    (hinverse : complex_inverse_value y n magnitude)
    (hfinite : ¬ (y.re.den.val = 0 ∨ y.im.den.val = 0))
    (hpr : Layer4.Represents (.bits p) pr
      (x.num.val * n.re.num.val) (x.den.val * n.re.den.val))
    (hpi : Layer4.Represents (.bits p) pi
      (x.num.val * n.im.num.val) (x.den.val * n.im.den.val))
    (hqr : Layer4.Represents (.bits r) qr
      (pr.num.val * magnitude.den.val) (pr.den.val * magnitude.num.val))
    (hqi : Layer4.Represents (.bits r) qi
      (pi.num.val * magnitude.den.val) (pi.den.val * magnitude.num.val)) :
    ComplexRationalQuotientValue x y ⟨qr, qi⟩ := by
  have hcd : 0 < y.re.den.val := by
    have hh := hre.1
    have hn : y.re.den.val ≠ 0 := fun hz => hfinite (Or.inl hz)
    omega
  have hdd : 0 < y.im.den.val := by
    have hh := him.1
    have hn : y.im.den.val ≠ 0 := fun hz => hfinite (Or.inr hz)
    omega
  have hnr : (n.re.num.val, n.re.den.val) = (y.re.num.val, y.re.den.val) := by
    simpa only [complex_inverse_value, if_neg hfinite] using hinverse.2.2.2.1
  have hni : (n.im.num.val, n.im.den.val) = (-y.im.num.val, y.im.den.val) := by
    simpa only [complex_inverse_value, if_neg hfinite] using hinverse.2.2.2.2.1
  have hnrv := congrArg Prod.fst hnr
  have hnrd := congrArg Prod.snd hnr
  have hniv := congrArg Prod.fst hni
  have hnid := congrArg Prod.snd hni
  dsimp only at hnrv hnrd hniv hnid
  let M := y.re.num.val ^ 2 * y.im.den.val ^ 2 + y.im.num.val ^ 2 * y.re.den.val ^ 2
  let D := y.re.den.val ^ 2 * y.im.den.val ^ 2
  have hm : (magnitude.num.val, magnitude.den.val) = ComplexRationalReduced M D := by
    simpa only [ComplexRationalMagnitude, if_neg hfinite] using hinverse.2.2.2.2.2
  have hpr' : Layer4.Represents (.bits p) pr
      (x.num.val * y.re.num.val) (x.den.val * y.re.den.val) := by
    simpa only [hnrv, hnrd] using hpr
  have hpi' : Layer4.Represents (.bits p) pi
      (-(x.num.val * y.im.num.val)) (x.den.val * y.im.den.val) := by
    simpa only [hniv, hnid, Int.mul_neg] using hpi
  have hrr := complex_fraction_composition pr magnitude qr
    (x.num.val * y.re.num.val) (x.den.val * y.re.den.val) M D
    (Int.mul_nonneg hx.1 hre.1) hpr' hinverse.2.2.1 hm hqr
  have hir := complex_fraction_composition pi magnitude qi
    (-(x.num.val * y.im.num.val)) (x.den.val * y.im.den.val) M D
    (Int.mul_nonneg hx.1 him.1) hpi' hinverse.2.2.1 hm hqi
  let nr := x.num.val * y.re.num.val * y.re.den.val * y.im.den.val ^ 2
  let ni := -(x.num.val * y.im.num.val * y.re.den.val ^ 2 * y.im.den.val)
  let denominator := x.den.val * M
  have hnrscale : (x.num.val * y.re.num.val) * D = nr * y.re.den.val := by
    dsimp only [D, nr]
    simp only [Int.pow_succ, Int.pow_one, Int.pow_zero, Int.one_mul, Int.mul_one]
    ac_rfl
  have hniscal : (-(x.num.val * y.im.num.val)) * D = ni * y.im.den.val := by
    dsimp only [D, ni]
    simp only [Int.neg_mul, Int.pow_succ, Int.pow_one, Int.pow_zero, Int.one_mul, Int.mul_one]
    congr 1
    ac_rfl
  have hdrscale : (x.den.val * y.re.den.val) * M = denominator * y.re.den.val := by
    dsimp only [denominator]
    ac_rfl
  have hdiscale : (x.den.val * y.im.den.val) * M = denominator * y.im.den.val := by
    dsimp only [denominator]
    ac_rfl
  have hr : Layer4.Represents (.bits r) qr nr denominator := by
    apply (complex_represents_scale qr nr denominator y.re.den.val hcd).mp
    simpa only [hnrscale, hdrscale] using hrr
  have hi : Layer4.Represents (.bits r) qi ni denominator := by
    apply (complex_represents_scale qi ni denominator y.im.den.val hdd).mp
    simpa only [hniscal, hdiscale] using hir
  have hmne : M ≠ 0 := by
    intro hM
    have hcn : y.re.num.val = 0 := complex_magnitude_zero_real
      y.re.num.val y.re.den.val y.im.num.val y.im.den.val hcd hdd hM
    have hnrzero : nr = 0 := by simp only [nr, hcn, Int.mul_zero, Int.zero_mul]
    have hdzero : denominator = 0 := by simp only [denominator, hM, Int.mul_zero]
    have hbad := (complex_represents_scalar_value qr nr denominator hr).1
    rcases hbad with hn | hd
    · exact hn hnrzero
    · exact hd hdzero
  refine ⟨hqr.1, hqi.1, ?_⟩
  simp only [if_neg hfinite]
  exact ⟨hmne, complex_represents_scalar_value qr nr denominator hr,
    complex_represents_scalar_value qi ni denominator hi⟩

private theorem complex_quotient_infinite_value {t s p r : IntTy}
    (x : Rat t) (y n : JuliaLean.base.complex.Complex (Rat s))
    (magnitude : Rat s) (pr pi : Rat p) (qr qi : Rat r)
    (hinverse : complex_inverse_value y n magnitude)
    (hinfinite : y.re.den.val = 0 ∨ y.im.den.val = 0)
    (hpr : Layer4.Represents (.bits p) pr
      (x.num.val * n.re.num.val) (x.den.val * n.re.den.val))
    (hpi : Layer4.Represents (.bits p) pi
      (x.num.val * n.im.num.val) (x.den.val * n.im.den.val))
    (hqr : Layer4.Represents (.bits r) qr
      (pr.num.val * magnitude.den.val) (pr.den.val * magnitude.num.val))
    (hqi : Layer4.Represents (.bits r) qi
      (pi.num.val * magnitude.den.val) (pi.den.val * magnitude.num.val)) :
    ComplexRationalQuotientValue x y ⟨qr, qi⟩ := by
  have hnr : (n.re.num.val, n.re.den.val) = (0, 1) := by
    simpa only [if_pos hinfinite] using hinverse.2.2.2.1
  have hni : (n.im.num.val, n.im.den.val) = (0, 1) := by
    simpa only [if_pos hinfinite] using hinverse.2.2.2.2.1
  have hm : (magnitude.num.val, magnitude.den.val) = (1, 0) := by
    simpa only [ComplexRationalMagnitude, if_pos hinfinite] using hinverse.2.2.2.2.2
  have hnrv := congrArg Prod.fst hnr
  have hnrd := congrArg Prod.snd hnr
  have hniv := congrArg Prod.fst hni
  have hnid := congrArg Prod.snd hni
  have hmn := congrArg Prod.fst hm
  have hmd := congrArg Prod.snd hm
  dsimp only at hnrv hnrd hniv hnid hmn hmd
  have hprzero : Layer4.Represents (.bits p) pr 0 x.den.val := by
    simpa only [hnrv, hnrd, Int.mul_zero, Int.mul_one] using hpr
  have hpizero : Layer4.Represents (.bits p) pi 0 x.den.val := by
    simpa only [hniv, hnid, Int.mul_zero, Int.mul_one] using hpi
  have hrprod := complex_represents_zero pr x.den.val hprzero
  have hiprod := complex_represents_zero pi x.den.val hpizero
  have hqrzero : Layer4.Represents (.bits r) qr 0 1 := by
    simpa only [hmn, hmd, hrprod.2.2, Int.mul_zero, Int.one_mul] using hqr
  have hqizero : Layer4.Represents (.bits r) qi 0 1 := by
    simpa only [hmn, hmd, hiprod.2.2, Int.mul_zero, Int.one_mul] using hqi
  have hrzero := complex_represents_zero qr 1 hqrzero
  have hizero := complex_represents_zero qi 1 hqizero
  refine ⟨hqr.1, hqi.1, ?_⟩
  simp only [if_pos hinfinite]
  exact ⟨hrprod.1, hrzero.2.1, hrzero.2.2, hizero.2.1, hizero.2.2⟩

private theorem complex_quotient_program_value {t s p r : IntTy}
    (x : Rat t) (y n : JuliaLean.base.complex.Complex (Rat s))
    (magnitude : Rat s) (pr pi : Rat p) (qr qi : Rat r)
    (hx : Normalized x) (hre : Normalized y.re) (him : Normalized y.im)
    (hinverse : complex_inverse_value y n magnitude)
    (hpr : Layer4.Represents (.bits p) pr
      (x.num.val * n.re.num.val) (x.den.val * n.re.den.val))
    (hpi : Layer4.Represents (.bits p) pi
      (x.num.val * n.im.num.val) (x.den.val * n.im.den.val))
    (hqr : Layer4.Represents (.bits r) qr
      (pr.num.val * magnitude.den.val) (pr.den.val * magnitude.num.val))
    (hqi : Layer4.Represents (.bits r) qi
      (pi.num.val * magnitude.den.val) (pi.den.val * magnitude.num.val)) :
    ComplexRationalQuotientValue x y ⟨qr, qi⟩ := by
  by_cases hinfinite : y.re.den.val = 0 ∨ y.im.den.val = 0
  · exact complex_quotient_infinite_value x y n magnitude pr pi qr qi
      hinverse hinfinite hpr hpi hqr hqi
  · exact complex_quotient_finite_value x y n magnitude pr pi qr qi
      hx hre him hinverse hinfinite hpr hpi hqr hqi


private theorem complex_quotient_program_eq {t s : IntTy}
    (x : Rat t) (y : JuliaLean.base.complex.Complex (Rat s)) :
    rationalComplexQuotient x y = (do
      let (n, magnitude) ← complexRationalExactInverse y
      let pr ← mulRatRatSource (jintPromoteOps t s) divgcdMixed x n.re
      let pi ← mulRatRatSource (jintPromoteOps t s) divgcdMixed x n.im
      let qr ← divRatRatSource (jintPromoteOps (t.promote s) s) divgcdMixed pr magnitude
      let qi ← divRatRatSource (jintPromoteOps (t.promote s) s) divgcdMixed pi magnitude
      pure (⟨qr, qi⟩ : JuliaLean.base.complex.Complex (Rat ((t.promote s).promote s)))) := by
  simp only [rationalComplexQuotient, divideNumberComplexSource,
    JuliaLean.base.complex.mul_Real_ComplexM, exactDivideComplexReal,
    JuliaLean.base.complex.real_Complex, JuliaLean.base.complex.imag_Complex,
    JuliaLean.base.complex.complexOfPromoted, remainingNativePromoteSame,
    bind_assoc, pure_bind]

private theorem complex_program_fit_values {t s : IntTy}
    (x : Rat t) (y n : JuliaLean.base.complex.Complex (Rat s))
    (magnitude : Rat s) (pr pi : Rat (t.promote s))
    (hx : Normalized x) (hinverse : complex_inverse_value y n magnitude)
    (hpr : Layer4.Represents (.bits (t.promote s)) pr
      (x.num.val * n.re.num.val) (x.den.val * n.re.den.val))
    (hpi : Layer4.Represents (.bits (t.promote s)) pi
      (x.num.val * n.im.num.val) (x.den.val * n.im.den.val)) :
    ComplexRationalDivisionStagesFit x y ↔
      ((((y.re.den.val = 0 ∨ y.im.den.val = 0) ∨
        ComplexRationalFits s (-y.im.num.val)) ∧
        ComplexRationalMagnitudeFits s
          (y.re.num.val, y.re.den.val) (y.im.num.val, y.im.den.val)) ∧
      ComplexRationalProductFits (t.promote s)
        (x.num.val, x.den.val) (n.re.num.val, n.re.den.val) ∧
      ComplexRationalProductFits (t.promote s)
        (x.num.val, x.den.val) (n.im.num.val, n.im.den.val) ∧
      ComplexRationalMagnitudeDivisionFits ((t.promote s).promote s)
        (pr.num.val, pr.den.val) (magnitude.num.val, magnitude.den.val) ∧
      ComplexRationalMagnitudeDivisionFits ((t.promote s).promote s)
        (pi.num.val, pi.den.val) (magnitude.num.val, magnitude.den.val)) := by
  have hnr := hinverse.2.2.2.1
  have hni := hinverse.2.2.2.2.1
  have hm := hinverse.2.2.2.2.2
  have hnrv := congrArg Prod.fst hnr
  have hnrd := congrArg Prod.snd hnr
  have hniv := congrArg Prod.fst hni
  have hnid := congrArg Prod.snd hni
  dsimp only at hnrv hnrd hniv hnid
  have hprv := (complex_represents_reduced pr
    (x.num.val * n.re.num.val) (x.den.val * n.re.den.val)
    (Int.mul_nonneg hx.1 hinverse.1.1) hpr).2
  have hpiv := (complex_represents_reduced pi
    (x.num.val * n.im.num.val) (x.den.val * n.im.den.val)
    (Int.mul_nonneg hx.1 hinverse.2.1.1) hpi).2
  rw [hnrv, hnrd] at hprv
  rw [hniv, hnid] at hpiv
  simp only [ComplexRationalDivisionStagesFit, hnr, hni, hm, hprv, hpiv, and_assoc]

private theorem complex_stage_bind_known {α β : Type} (run : Jl α) (next : α → Jl β)
    (hrun : complex_stage_total run)
    (hnext : ∀ a, run = .ok a → complex_stage_total (next a)) :
    complex_stage_total (do let a ← run; next a) := by
  rcases hrun with ⟨a, ha⟩ | he
  · simpa only [ha, Bind.bind, Except.bind] using hnext a ha
  · right
    rcases he with he | ⟨message, he⟩ | ⟨message, he⟩
    · exact Or.inl (by simp only [he, Bind.bind, Except.bind])
    · exact Or.inr (Or.inl ⟨message, by simp only [he, Bind.bind, Except.bind]⟩)
    · exact Or.inr (Or.inr ⟨message, by simp only [he, Bind.bind, Except.bind]⟩)

private theorem complex_inverse_stage {s : IntTy}
    (y : JuliaLean.base.complex.Complex (Rat s))
    (hre : Normalized y.re) (him : Normalized y.im) :
    complex_stage_total (complexRationalExactInverse y) := by
  have h := complex_inverse_total y hre him
  by_cases hs : ((y.re.den.val = 0 ∨ y.im.den.val = 0) ∨
      ComplexRationalFits s (-y.im.num.val)) ∧
      ComplexRationalMagnitudeFits s
        (y.re.num.val, y.re.den.val) (y.im.num.val, y.im.den.val)
  · obtain ⟨n, d, hr, _⟩ := h.1 hs
    exact Or.inl ⟨(n, d), hr⟩
  · obtain ⟨message, he⟩ := h.2.1 hs
    exact Or.inr (Or.inr (Or.inr ⟨message, he⟩))

private theorem complex_division_stage {t s : IntTy}
    (x : Rat t) (y : Rat s) (hx : Normalized x) (hy : Normalized y)
    (hyn : 0 ≤ y.num.val) :
    complex_stage_total (divRatRatSource (jintPromoteOps t s) divgcdMixed x y) := by
  have h := complex_native_mixed_div_complete x y hx hy hyn
  by_cases hs : ComplexRationalMagnitudeDivisionFits (t.promote s)
      (x.num.val, x.den.val) (y.num.val, y.den.val)
  · obtain ⟨q, hq, _⟩ := h.1 hs
    exact Or.inl ⟨q, hq⟩
  · exact Or.inr (h.2.1 hs)

private theorem complex_quotient_stage {t s : IntTy}
    (x : Rat t) (y : JuliaLean.base.complex.Complex (Rat s))
    (hx : Normalized x) (hre : Normalized y.re) (him : Normalized y.im) :
    complex_stage_total (rationalComplexQuotient x y) := by
  rw [complex_quotient_program_eq]
  apply complex_stage_bind_known
  · exact complex_inverse_stage y hre him
  · intro inverse hrun
    rcases inverse with ⟨n, magnitude⟩
    have hv := ((complex_inverse_total y hre him).2.2 n magnitude hrun).2
    have hmnonneg := (complex_inverse_value_nonnegative y n magnitude hv).1
    apply complex_stage_bind_known
    · exact complex_native_mixed_mul_stage x n.re
    · intro pr hpr
      have hprv := (complex_native_mixed_mul_complete x n.re hx hv.1).2.2 pr hpr
      apply complex_stage_bind_known
      · exact complex_native_mixed_mul_stage x n.im
      · intro pi hpi
        have hpiv := (complex_native_mixed_mul_complete x n.im hx hv.2.1).2.2 pi hpi
        apply complex_stage_bind_known
        · exact complex_division_stage pr magnitude hprv.1 hv.2.2.1 hmnonneg
        · intro qr _
          apply complex_stage_bind_known
          · exact complex_division_stage pi magnitude hpiv.1 hv.2.2.1 hmnonneg
          · intro qi _
            exact complex_stage_pure (⟨qr, qi⟩ : JuliaLean.base.complex.Complex (Rat _))


private theorem complex_quotient_success {t s : IntTy}
    (x : Rat t) (y : JuliaLean.base.complex.Complex (Rat s))
    (hx : Normalized x) (hre : Normalized y.re) (him : Normalized y.im)
    (q : JuliaLean.base.complex.Complex (Rat ((t.promote s).promote s)))
    (h : rationalComplexQuotient x y = .ok q) :
    ComplexRationalDivisionStagesFit x y ∧ ComplexRationalQuotientValue x y q := by
  rw [complex_quotient_program_eq] at h
  cases hInv : complexRationalExactInverse y with
  | error error => simp [hInv, Bind.bind, Except.bind] at h
  | ok inverse =>
    rcases inverse with ⟨n, magnitude⟩
    simp only [hInv, Bind.bind, Except.bind] at h
    have hinverse := (complex_inverse_total y hre him).2.2 n magnitude hInv
    have hv := hinverse.2
    have hmn := (complex_inverse_value_nonnegative y n magnitude hv).1
    cases hpr : mulRatRatSource (jintPromoteOps t s) divgcdMixed x n.re with
    | error error => simp [hpr, Bind.bind, Except.bind] at h
    | ok pr =>
      simp only [hpr, Bind.bind, Except.bind] at h
      have hprv := (complex_native_mixed_mul_complete x n.re hx hv.1).2.2 pr hpr
      cases hpi : mulRatRatSource (jintPromoteOps t s) divgcdMixed x n.im with
      | error error => simp [hpi, Bind.bind, Except.bind] at h
      | ok pi =>
        simp only [hpi, Bind.bind, Except.bind] at h
        have hpiv := (complex_native_mixed_mul_complete x n.im hx hv.2.1).2.2 pi hpi
        cases hqr : divRatRatSource (jintPromoteOps (t.promote s) s) divgcdMixed pr magnitude with
        | error error => simp [hqr, Bind.bind, Except.bind] at h
        | ok qr =>
          simp only [hqr, Bind.bind, Except.bind] at h
          have hqrv := (complex_native_mixed_div_complete pr magnitude
            hprv.1 hv.2.2.1 hmn).2.2 qr hqr
          cases hqi : divRatRatSource (jintPromoteOps (t.promote s) s) divgcdMixed pi magnitude with
          | error error => simp [hqi, Bind.bind, Except.bind] at h
          | ok qi =>
            have he : (⟨qr, qi⟩ : JuliaLean.base.complex.Complex
                (Rat ((t.promote s).promote s))) = q := Except.ok.inj (by
              simpa only [hqi, Bind.bind, Except.bind, Pure.pure, Except.pure] using h)
            subst q
            have hqiv := (complex_native_mixed_div_complete pi magnitude
              hpiv.1 hv.2.2.1 hmn).2.2 qi hqi
            refine ⟨?_, complex_quotient_program_value x y n magnitude pr pi qr qi
              hx hre him hv hprv hpiv hqrv hqiv⟩
            apply (complex_program_fit_values x y n magnitude pr pi hx hv hprv hpiv).mpr
            exact ⟨hinverse.1,
              complex_product_success_fits x n.re pr hx hv.1 hpr,
              complex_product_success_fits x n.im pi hx hv.2.1 hpi,
              complex_division_success_fits pr magnitude qr hprv.1 hv.2.2.1 hmn hqr,
              complex_division_success_fits pi magnitude qi hpiv.1 hv.2.2.1 hmn hqi⟩

private theorem complex_quotient_safe {t s : IntTy}
    (x : Rat t) (y : JuliaLean.base.complex.Complex (Rat s))
    (hx : Normalized x) (hre : Normalized y.re) (him : Normalized y.im)
    (hfit : ComplexRationalDivisionStagesFit x y) :
    ∃ q, rationalComplexQuotient x y = .ok q ∧ ComplexRationalQuotientValue x y q := by
  have hs : (((y.re.den.val = 0 ∨ y.im.den.val = 0) ∨
      ComplexRationalFits s (-y.im.num.val)) ∧
      ComplexRationalMagnitudeFits s
        (y.re.num.val, y.re.den.val) (y.im.num.val, y.im.den.val)) :=
    ⟨hfit.1, hfit.2.1⟩
  obtain ⟨n, magnitude, hInv, hv⟩ := (complex_inverse_total y hre him).1 hs
  have hprfit : ComplexRationalProductFits (t.promote s)
      (x.num.val, x.den.val) (n.re.num.val, n.re.den.val) := by
    rw [hv.2.2.2.1]
    exact hfit.2.2.1
  have hpifit : ComplexRationalProductFits (t.promote s)
      (x.num.val, x.den.val) (n.im.num.val, n.im.den.val) := by
    rw [hv.2.2.2.2.1]
    exact hfit.2.2.2.1
  obtain ⟨pr, hpr, hprv⟩ := (complex_native_mixed_mul_complete x n.re hx hv.1).1 hprfit
  obtain ⟨pi, hpi, hpiv⟩ := (complex_native_mixed_mul_complete x n.im hx hv.2.1).1 hpifit
  have hstages := (complex_program_fit_values x y n magnitude pr pi hx hv hprv hpiv).mp hfit
  have hmn := (complex_inverse_value_nonnegative y n magnitude hv).1
  obtain ⟨qr, hqr, hqrv⟩ := (complex_native_mixed_div_complete pr magnitude
    hprv.1 hv.2.2.1 hmn).1 hstages.2.2.2.1
  obtain ⟨qi, hqi, hqiv⟩ := (complex_native_mixed_div_complete pi magnitude
    hpiv.1 hv.2.2.1 hmn).1 hstages.2.2.2.2
  refine ⟨⟨qr, qi⟩, ?_, complex_quotient_program_value x y n magnitude pr pi qr qi
    hx hre him hv hprv hpiv hqrv hqiv⟩
  simp only [complex_quotient_program_eq, hInv, hpr, hpi, hqr, hqi,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem complex_quotient_unsafe {t s : IntTy}
    (x : Rat t) (y : JuliaLean.base.complex.Complex (Rat s))
    (hx : Normalized x) (hre : Normalized y.re) (him : Normalized y.im)
    (hfit : ¬ ComplexRationalDivisionStagesFit x y) :
    ComplexRationalDivisionError (rationalComplexQuotient x y) := by
  rcases complex_quotient_stage x y hx hre him with ⟨q, hq⟩ | he
  · exact False.elim (hfit (complex_quotient_success x y hx hre him q hq).1)
  · exact he

private theorem complex_quotient_overflow_first {t s : IntTy}
    (x : Rat t) (y : JuliaLean.base.complex.Complex (Rat s))
    (hre : Normalized y.re) (him : Normalized y.im)
    (h : (y.re.den.val ≠ 0 ∧ y.im.den.val ≠ 0 ∧
        ¬ ComplexRationalFits s (-y.im.num.val)) ∨
      ¬ ComplexRationalMagnitudeFits s
        (y.re.num.val, y.re.den.val) (y.im.num.val, y.im.den.val)) :
    ∃ message, rationalComplexQuotient x y = .error (.overflowError message) := by
  have hunsafe : ¬ (((y.re.den.val = 0 ∨ y.im.den.val = 0) ∨
      ComplexRationalFits s (-y.im.num.val)) ∧
      ComplexRationalMagnitudeFits s
        (y.re.num.val, y.re.den.val) (y.im.num.val, y.im.den.val)) := by
    intro hs
    rcases h with ⟨hred, himd, hneg⟩ | hmag
    · rcases hs.1 with hinfinite | hfit
      · rcases hinfinite with hr | hi
        · exact hred hr
        · exact himd hi
      · exact hneg hfit
    · exact hmag hs.2
  obtain ⟨message, he⟩ := (complex_inverse_total y hre him).2.1 hunsafe
  exact ⟨message, complex_quotient_inverse_error x y (.overflowError message) he⟩

private theorem complex_rational_division_contract (t s : IntTy)
    (x : Rat t) (y : JuliaLean.base.complex.Complex (Rat s))
    (hx : Normalized x) (hre : Normalized y.re) (him : Normalized y.im) :
    let run := rationalComplexQuotient x y
    let fits := ComplexRationalDivisionStagesFit x y
    (fits → ∃ q, run = .ok q ∧ ComplexRationalQuotientValue x y q) ∧
    (¬ fits → ComplexRationalDivisionError run) ∧
    (∀ q, run = .ok q → ComplexRationalQuotientValue x y q) ∧
    (((y.re.den.val ≠ 0 ∧ y.im.den.val ≠ 0 ∧
        ¬ ComplexRationalFits s (-y.im.num.val)) ∨
      ¬ ComplexRationalMagnitudeFits s
        (y.re.num.val, y.re.den.val) (y.im.num.val, y.im.den.val)) →
      ∃ message, run = .error (.overflowError message)) := by
  exact ⟨complex_quotient_safe x y hx hre him,
    complex_quotient_unsafe x y hx hre him,
    fun q hq => (complex_quotient_success x y hx hre him q hq).2,
    complex_quotient_overflow_first x y hre him⟩

end JuliaLean.Proofs.base.rational.RemainingPart2


namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.int

private abbrev remainingGcdxFits (t : IntTy) (n : Int) : Prop :=
  t.min ≤ n ∧ n ≤ t.max

private def remainingGcdxInexact {A : Type} (run : Jl A) : Prop :=
  ∃ message, run = .error (.inexactError message)

private def remainingGcdxOverflow {A : Type} (run : Jl A) : Prop :=
  ∃ message, run = .error (.overflowError message)

private def remainingGcdxDomain {A : Type} (run : Jl A) : Prop :=
  ∃ message, run = .error (.domainError message)

private abbrev remainingGcdxMagnitudeInexact (t s : IntTy) (a b : Int) : Prop :=
  t.signed ≠ s.signed ∧ (t.promote s).signed = false ∧
    ((t.signed = true ∧ a = (t.promote s).toSigned.min) ∨
     (s.signed = true ∧ b = (t.promote s).toSigned.min))

private theorem remainingPromotionComm (t s : IntTy) : t.promote s = s.promote t := by
  cases t <;> cases s <;> rfl

private theorem remainingMixedMagnitudeTypeFacts {t s : IntTy}
    (ht : t.signed = true) (hs : s.signed = false) :
    let p := t.promote s
    p.toSigned.signed = true ∧ p.toSigned.min ≤ t.min ∧
    t.max ≤ p.toSigned.max ∧ p.toSigned.min < 0 ∧
    (p.signed = true → p.toSigned = p ∧ p.min = t.min ∧ p.max = t.max) ∧
    (p.signed = false → p.min = 0 ∧ -t.min ≤ p.max) := by
  cases t <;> cases s <;>
    simp_all [IntTy.signed, IntTy.promote, IntTy.toSigned,
      IntTy.min, IntTy.max, IntTy.bits]

private theorem remainingMixedMagnitudeFit {t s : IntTy}
    (ht : t.signed = true) (hs : s.signed = false) (a : JInt t) :
    let p := t.promote s
    let aa := JuliaLean.base.int.abs (JuliaLean.base.int.remT p.toSigned a)
    (remainingGcdxFits p aa.val ↔ ¬ (p.signed = false ∧ a.val = p.toSigned.min)) ∧
      aa.val.natAbs = a.val.natAbs := by
  intro p aa
  obtain ⟨hps, hmin, hmax, hpmin, hpSigned, hpUnsigned⟩ :=
    remainingMixedMagnitudeTypeFacts ht hs
  change p.toSigned.signed = true at hps
  change p.toSigned.min < 0 at hpmin
  change p.signed = false → p.min = 0 ∧ -t.min ≤ p.max at hpUnsigned
  have hrem : (JuliaLean.base.int.remT p.toSigned a).val = a.val := by
    rw [remT_val]
    exact wrapInt_of_inRange _ _
      ⟨Int.le_trans hmin a.property.1, Int.le_trans a.property.2 hmax⟩
  have habs : aa.val =
      if a.val = p.toSigned.min then p.toSigned.min else (a.val.natAbs : Int) := by
    change (JuliaLean.base.int.abs (JuliaLean.base.int.remT p.toSigned a)).val = _
    rw [abs_val, hrem]
    simp only [hps, true_and]
  have ha := a.property
  have htmin := neg_one_ge_min_of_signed ht
  have htmax : t.min = -(t.max + 1) := max_lt_neg_min_of_signed ht
  by_cases he : a.val = p.toSigned.min
  · rw [if_pos he] at habs
    have habsa : aa.val = a.val := habs.trans he.symm
    refine ⟨?_, by rw [habsa]⟩
    constructor
    · intro hfit hbad
      obtain ⟨hpzero, _⟩ := hpUnsigned hbad.1
      have hnonneg : 0 ≤ aa.val := by rw [← hpzero]; exact hfit.1
      rw [habs] at hnonneg
      omega
    · intro hbad
      have hpsigned : p.signed = true := by
        cases hp : p.signed
        · exact False.elim (hbad ⟨hp, he⟩)
        · rfl
      obtain ⟨_, hpmin', hpmax'⟩ := hpSigned hpsigned
      change p.min ≤ aa.val ∧ aa.val ≤ p.max
      rw [habsa, hpmin', hpmax']
      exact ha
  · rw [if_neg he] at habs
    refine ⟨?_, ?_⟩
    · constructor
      · intro _ hbad
        exact he hbad.2
      · intro _
        change p.min ≤ aa.val ∧ aa.val ≤ p.max
        rw [habs]
        cases hp : p.signed
        · obtain ⟨hpzero, hpbound⟩ := hpUnsigned hp
          rw [hpzero]
          constructor
          · exact Int.natCast_nonneg _
          · omega
        · obtain ⟨hpt, hpmin', hpmax'⟩ := hpSigned hp
          have hamin : a.val ≠ t.min := by
            intro h
            apply he
            rw [hpt, hpmin']
            exact h
          rw [hpmin', hpmax']
          constructor
          · have hn := Int.natCast_nonneg a.val.natAbs
            omega
          · by_cases hneg : 0 ≤ a.val
            · rw [Int.natAbs_of_nonneg hneg]
              exact ha.2
            · rw [Int.ofNat_natAbs_of_nonpos (by omega : a.val ≤ 0)]
              omega
    · rw [habs, Int.natAbs_natCast]

private def remainingSignedUnsignedGcdRun (r : IntTy) {t s : IntTy}
    (a : JInt t) (b : JInt s) : Jl (JInt r) := do
  let (ap, bp) ← (do
    let ap ← JuliaLean.base.int.convert r
      (JuliaLean.base.int.abs (JuliaLean.base.int.remT r.toSigned a))
    let bp ← JuliaLean.base.int.convert r b
    pure (ap, bp))
  JuliaLean.base.intfuncs.gcd_BitInteger ap bp

private theorem remainingSignedUnsignedGcdOutcome {t s : IntTy}
    (r : IntTy) (ht : t.signed = true) (hs : s.signed = false)
    (hr : r = t.promote s) (a : JInt t) (b : JInt s) :
    let g : Int := Nat.gcd a.val.natAbs b.val.natAbs
    if r.signed = false ∧ a.val = r.toSigned.min then
      remainingGcdxInexact (remainingSignedUnsignedGcdRun r a b)
    else if ¬ remainingGcdxFits r g then
      remainingGcdxOverflow (remainingSignedUnsignedGcdRun r a b)
    else ∃ out, remainingSignedUnsignedGcdRun r a b = .ok out ∧ out.val = g := by
  subst r
  intro g
  let p := t.promote s
  let aa := JuliaLean.base.int.abs (JuliaLean.base.int.remT p.toSigned a)
  have hmag := remainingMixedMagnitudeFit ht hs a
  have hbnonneg := nonneg_of_unsigned hs b
  have hbfit : remainingGcdxFits p b.val :=
    ⟨Int.le_trans (min_le_zero p) hbnonneg,
      Int.le_trans b.property.2 (max_le_promote_right t s)⟩
  have hcb : JuliaLean.base.int.convert p b = .ok (⟨b.val, hbfit⟩ : JInt p) := by
    unfold JuliaLean.base.int.convert
    exact convert_of_fits hbfit
  have hbody : remainingSignedUnsignedGcdRun (t.promote s) a b =
      (do
        let ap ← JuliaLean.base.int.convert p aa
        let bp ← JuliaLean.base.int.convert p b
        JuliaLean.base.intfuncs.gcd_BitInteger ap bp) := by
    unfold remainingSignedUnsignedGcdRun
    change (do
      let (ap, bp) ← (do
        let ap ← JuliaLean.base.int.convert p aa
        let bp ← JuliaLean.base.int.convert p b
        pure (ap, bp))
      JuliaLean.base.intfuncs.gcd_BitInteger ap bp) = _
    cases JuliaLean.base.int.convert p aa <;> cases JuliaLean.base.int.convert p b <;> rfl
  rw [hbody]
  by_cases hbad : p.signed = false ∧ a.val = p.toSigned.min
  · rw [if_pos hbad]
    have hnotfit : ¬ remainingGcdxFits p aa.val := by
      intro hfit
      exact hmag.1.mp hfit hbad
    have herror : ∃ message, JuliaLean.base.int.convert p aa = .error (.inexactError message) := by
      unfold JuliaLean.base.int.convert
      exact ⟨_, convert_of_not_fits hnotfit⟩
    obtain ⟨message, he⟩ := herror
    refine ⟨message, ?_⟩
    simp only [he, Bind.bind, Except.bind]
  · rw [if_neg hbad]
    have hafit : remainingGcdxFits p aa.val := hmag.1.mpr hbad
    have hca : JuliaLean.base.int.convert p aa = .ok (⟨aa.val, hafit⟩ : JInt p) := by
      unfold JuliaLean.base.int.convert
      exact convert_of_fits hafit
    have hcall : (do
          let ap ← JuliaLean.base.int.convert p aa
          let bp ← JuliaLean.base.int.convert p b
          JuliaLean.base.intfuncs.gcd_BitInteger ap bp) =
        JuliaLean.base.intfuncs.gcd_BitInteger
          (⟨aa.val, hafit⟩ : JInt p) (⟨b.val, hbfit⟩ : JInt p) := by
      simp only [hca, hcb, Bind.bind, Except.bind]
    have hspec := gcd_BitInteger_exact
      (⟨aa.val, hafit⟩ : JInt p) (⟨b.val, hbfit⟩ : JInt p)
    dsimp only at hspec
    rw [hmag.2] at hspec
    by_cases hfit : remainingGcdxFits p g
    · rw [if_neg (by intro hn; exact hn hfit), hcall]
      exact hspec.1 hfit
    · rw [if_pos hfit]
      obtain ⟨message, he⟩ := hspec.2 hfit
      exact ⟨message, hcall.trans he⟩

private theorem remainingSameSignGcdOutcome {t s : IntTy}
    (hsign : t.signed = s.signed) (a : JInt t) (b : JInt s) :
    let p := t.promote s
    let g : Int := Nat.gcd a.val.natAbs b.val.natAbs
    let run : Jl (JInt p) := do
      let (ap, bp) ← (do
        let ap ← JuliaLean.base.int.convert p a
        let bp ← JuliaLean.base.int.convert p b
        pure (ap, bp))
      JuliaLean.base.intfuncs.gcd_BitInteger ap bp
    if ¬ remainingGcdxFits p g then remainingGcdxOverflow run
    else ∃ out, run = .ok out ∧ out.val = g := by
  intro p g run
  have hmins := min_ge_promote_same_sign hsign
  have hafit : remainingGcdxFits p a.val :=
    ⟨Int.le_trans hmins.1 a.property.1,
      Int.le_trans a.property.2 (max_le_promote_left t s)⟩
  have hbfit : remainingGcdxFits p b.val :=
    ⟨Int.le_trans hmins.2 b.property.1,
      Int.le_trans b.property.2 (max_le_promote_right t s)⟩
  have hca : JuliaLean.base.int.convert p a = .ok (⟨a.val, hafit⟩ : JInt p) := by
    unfold JuliaLean.base.int.convert
    exact convert_of_fits hafit
  have hcb : JuliaLean.base.int.convert p b = .ok (⟨b.val, hbfit⟩ : JInt p) := by
    unfold JuliaLean.base.int.convert
    exact convert_of_fits hbfit
  have hcall : run = JuliaLean.base.intfuncs.gcd_BitInteger
      (⟨a.val, hafit⟩ : JInt p) (⟨b.val, hbfit⟩ : JInt p) := by
    simp only [run, hca, hcb, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hspec := gcd_BitInteger_exact
    (⟨a.val, hafit⟩ : JInt p) (⟨b.val, hbfit⟩ : JInt p)
  by_cases hfit : remainingGcdxFits p g
  · rw [if_neg (by intro hn; exact hn hfit), hcall]
    exact hspec.1 hfit
  · rw [if_pos hfit]
    obtain ⟨message, he⟩ := hspec.2 hfit
    exact ⟨message, hcall.trans he⟩

private theorem remainingNativeMixedGcdOutcome {t s : IntTy}
    (a : JInt t) (b : JInt s) :
    let p := t.promote s
    let g : Int := Nat.gcd a.val.natAbs b.val.natAbs
    if remainingGcdxMagnitudeInexact t s a.val b.val then
      remainingGcdxInexact (JuliaLean.base.intfuncs.gcdMixedBits a b)
    else if ¬ remainingGcdxFits p g then
      remainingGcdxOverflow (JuliaLean.base.intfuncs.gcdMixedBits a b)
    else ∃ out, JuliaLean.base.intfuncs.gcdMixedBits a b = .ok out ∧ out.val = g := by
  intro p g
  have hrun : JuliaLean.base.intfuncs.gcdMixedBits a b =
      if t.signed && !s.signed then remainingSignedUnsignedGcdRun p a b
      else if !t.signed && s.signed then remainingSignedUnsignedGcdRun p b a
      else (do
        let (ap, bp) ← (do
          let ap ← JuliaLean.base.int.convert p a
          let bp ← JuliaLean.base.int.convert p b
          pure (ap, bp))
        JuliaLean.base.intfuncs.gcd_BitInteger ap bp) := rfl
  rw [hrun]
  have casesBool (b : Bool) : b = false ∨ b = true := by cases b <;> simp
  rcases casesBool t.signed with ht | ht <;> rcases casesBool s.signed with hs | hs
  · simpa only [remainingGcdxMagnitudeInexact, ht, hs, ne_eq, not_true_eq_false,
      false_and, and_false, Bool.false_and, Bool.not_false, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte] using
      remainingSameSignGcdOutcome (by rw [ht, hs]) a b
  · have h := remainingSignedUnsignedGcdOutcome p hs ht
      (remainingPromotionComm t s) b a
    simpa only [remainingGcdxMagnitudeInexact, ht, hs, Bool.false_eq_true,
      Bool.true_eq_false, Bool.false_and, Bool.not_false, Bool.true_and,
      Bool.not_true, Bool.and_false, Bool.and_true, false_and, true_and,
      false_or, or_false, ne_eq, not_false_eq_true, ↓reduceIte, Nat.gcd_comm] using h
  · have h := remainingSignedUnsignedGcdOutcome p ht hs rfl a b
    simpa only [remainingGcdxMagnitudeInexact, ht, hs, Bool.false_eq_true,
      Bool.true_eq_false, Bool.true_and, Bool.not_false, Bool.not_true,
      Bool.false_and, Bool.and_false, false_and, true_and, or_false,
      ne_eq, not_false_eq_true, ↓reduceIte] using h
  · simpa only [remainingGcdxMagnitudeInexact, ht, hs, ne_eq, not_true_eq_false,
      false_and, and_false, Bool.true_and, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] using
      remainingSameSignGcdOutcome (by rw [ht, hs]) a b

end JuliaLean.Proofs.base.rational.RemainingPart2

namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.int

private def remainingGcdxFinish {t : IntTy} (a u v : JInt t) :
    Jl (JInt t × JInt t × JInt t) :=
  if a.val < 0 ∧ (JuliaLean.base.int.abs a).val < 0 then
    .error (.domainError "")
  else .ok (if a.val < 0 then
    (JuliaLean.base.int.abs a, JuliaLean.base.int.neg u, JuliaLean.base.int.neg v)
    else (a, u, v))

private def remainingGcdxDivrem {t : IntTy} (a b : JInt t) :
    Jl (JInt t × JInt t) := do
  let q ← JuliaLean.base.int.divSame a b
  let r ← JuliaLean.base.int.remSame a b
  pure (q, r)

private def remainingGcdxUpdate {t : IntTy} (u q v : JInt t) : JInt t :=
  JuliaLean.base.int.sub u (JuliaLean.base.int.mul q v)

private def remainingGcdxLoop (t : IntTy) :
    Nat → JInt t → JInt t → JInt t → JInt t → JInt t → JInt t →
      Jl (JInt t × JInt t × JInt t)
  | 0, a, _, u, _, v, _ => remainingGcdxFinish a u v
  | n + 1, a, b, u, u', v, v' => do
      if b.val = 0 then remainingGcdxFinish a u v
      else
        let (q, r) ← remainingGcdxDivrem a b
        let update := if !t.signed then remainingGcdxUpdate else remainingGcdxUpdate
        remainingGcdxLoop t n b r u' (update u q u') v' (update v q v')

private def remainingGcdxProgram {t : IntTy} (a b : JInt t) :
    Jl (JInt t × JInt t × JInt t) :=
  if a.val = 0 ∧ b.val = 0 then
    .ok (JInt.lit t 0, JInt.lit t 0, JInt.lit t 0)
  else if (JuliaLean.base.int.abs b).val = 1 then
    .ok (JInt.lit t 1, JInt.lit t 0, b)
  else if (JuliaLean.base.int.abs a).val = 1 then
    .ok (JInt.lit t 1, a, JInt.lit t 0)
  else remainingGcdxLoop t (b.val.natAbs + 1) a b
    (JInt.lit t 1) (JInt.lit t 0) (JInt.lit t 0) (JInt.lit t 1)

private theorem remainingGcdxLoop_eq (t : IntTy) (n : Nat)
    (a b u u' v v' : JInt t) :
    JuliaLean.base.intfuncs.gcdxLoop (JuliaLean.base.intfuncs.bitsOps t)
      n a b u u' v v' = remainingGcdxLoop t n a b u u' v v' := by
  induction n generalizing a b u u' v v' with
  | zero => rfl
  | succ n ih =>
    rw [JuliaLean.base.intfuncs.gcdxLoop, remainingGcdxLoop]
    change (if b.val = 0 then remainingGcdxFinish a u v else
      (do let (q, r) ← remainingGcdxDivrem a b
          let update := if !t.signed then remainingGcdxUpdate else remainingGcdxUpdate
          JuliaLean.base.intfuncs.gcdxLoop (JuliaLean.base.intfuncs.bitsOps t)
            n b r u' (update u q u') v' (update v q v'))) = _
    by_cases hz : b.val = 0
    · simp only [if_pos hz]
    · simp only [if_neg hz, ih]

private theorem remainingGcdxProgram_eq {t : IntTy} (a b : JInt t) :
    JuliaLean.base.intfuncs.gcdxBits a b = remainingGcdxProgram a b := by
  unfold JuliaLean.base.intfuncs.gcdxBits JuliaLean.base.intfuncs.gcdx_Integer remainingGcdxProgram
  rw [remainingGcdxLoop_eq]
  rfl

private theorem remainingGcdxSubValue {t : IntTy} (a b : JInt t) :
    (JuliaLean.base.int.sub a b).val = wrapInt t (a.val - b.val) := by
  change wrapInt t (if t.signed then
      (BitVec.ofInt t.bits a.val - BitVec.ofInt t.bits b.val).toInt
    else ((BitVec.ofInt t.bits a.val - BitVec.ofInt t.bits b.val).toNat : Int)) = _
  simp only [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add,
    Int.sub_eq_add_neg]
  exact remainingEncodedIntegerValue t (a.val + -b.val)

private theorem remainingGcdxMulValue {t : IntTy} (a b : JInt t) :
    (JuliaLean.base.int.mul a b).val = wrapInt t (a.val * b.val) := by
  change wrapInt t (if t.signed then
      (BitVec.ofInt t.bits a.val * BitVec.ofInt t.bits b.val).toInt
    else ((BitVec.ofInt t.bits a.val * BitVec.ofInt t.bits b.val).toNat : Int)) = _
  simp only [← BitVec.ofInt_mul]
  exact remainingEncodedIntegerValue t (a.val * b.val)

private theorem remainingGcdxWrapDvd (t : IntTy) (z : Int) :
    (2 ^ t.bits : Int) ∣ wrapInt t z - z := by
  have h := remainingIdivWrapResidue t z
  have hc : ((2 ^ t.bits : Nat) : Int) = (2 ^ t.bits : Int) := by simp
  rw [hc] at h
  exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)

private theorem remainingGcdxUpdateResidue {t : IntTy} (u q v : JInt t) :
    (2 ^ t.bits : Int) ∣ (remainingGcdxUpdate u q v).val -
      (u.val - q.val * v.val) := by
  unfold remainingGcdxUpdate
  rw [remainingGcdxSubValue, remainingGcdxMulValue]
  have he : wrapInt t (u.val - wrapInt t (q.val * v.val)) -
      (u.val - q.val * v.val) =
      (wrapInt t (u.val - wrapInt t (q.val * v.val)) -
        (u.val - wrapInt t (q.val * v.val))) -
      (wrapInt t (q.val * v.val) - q.val * v.val) := by omega
  rw [he]
  exact Int.dvd_sub (remainingGcdxWrapDvd t _) (remainingGcdxWrapDvd t _)

private theorem remainingGcdxDivremSpec {t : IntTy} (a b : JInt t)
    (hb : b.val ≠ 0) (hmin : b.val = -1 → a.val ≠ t.min) :
    ∃ q r, remainingGcdxDivrem a b = .ok (q, r) ∧
      r.val = a.val.tmod b.val ∧ a.val = q.val * b.val + r.val := by
  have hns : ¬ (t.signed = true ∧ a.val = t.min ∧ b.val = -1) :=
    fun h => hmin h.2.2 h.2.1
  let q := JInt.lit t (a.val.tdiv b.val)
  let r := JInt.lit t (a.val.tmod b.val)
  have hqv : q.val = a.val.tdiv b.val :=
    lit_of_fits (tdiv_fits a b hb hns)
  have hrv : r.val = a.val.tmod b.val := lit_of_fits (tmod_fits a b)
  refine ⟨q, r, ?_, hrv, ?_⟩
  · unfold remainingGcdxDivrem
    rw [divSame_eq, if_neg (by
      intro h
      rcases h with h | h
      · exact hb h
      · exact hns h), remSame_eq, if_neg hb]
    rfl
  · rw [hqv, hrv]
    exact (Int.tdiv_mul_add_tmod a.val b.val).symm

private theorem remainingGcdxMinRange {t : IntTy} (hmin : t.min ≠ 0) (a : JInt t) :
    t.min ≤ a.val ∧ a.val < -t.min := by
  have hs : t.signed = true := by
    cases ht : t.signed
    · exact False.elim (hmin (min_eq_zero_of_unsigned ht))
    · rfl
  have hbounds := max_lt_neg_min_of_signed hs
  have ha := a.property
  exact ⟨ha.1, by omega⟩

private theorem remainingGcdxTmodSelfOrSmall (a lo : Int)
    (hlo : lo ≠ 0) (h1 : lo ≤ a) (h2 : a < -lo) :
    a.tmod lo = 0 ∨ a.tmod lo = a := by
  have hn := Int.natAbs_tmod a lo
  have hb := tmod_between a lo
  by_cases he : a = lo
  · left
    subst he
    exact Int.tmod_self
  · right
    have hlt : a.natAbs < lo.natAbs := by omega
    rw [Nat.mod_eq_of_lt hlt] at hn
    by_cases ha : 0 ≤ a
    · have h := hb.1 ha
      omega
    · have h := hb.2 (by omega)
      omega

private theorem remainingGcdxLoopInvariant (t : IntTy) (A B : Int) :
    ∀ (n : Nat) (a b u u' v v' : JInt t), b.val.natAbs < n →
      (b.val = -1 → a.val ≠ t.min) →
      (b.val = t.min → b.val ≠ 0 → a.val ≠ -1) →
      (2 ^ t.bits : Int) ∣ u.val * A + v.val * B - a.val →
      (2 ^ t.bits : Int) ∣ u'.val * A + v'.val * B - b.val →
      ∃ c e f, remainingGcdxLoop t n a b u u' v v' = remainingGcdxFinish c e f ∧
        c.val.natAbs = Nat.gcd a.val.natAbs b.val.natAbs ∧
        (2 ^ t.bits : Int) ∣ e.val * A + f.val * B - c.val := by
  intro n
  induction n with
  | zero =>
    intro a b u u' v v' hn
    omega
  | succ n ih =>
    intro a b u u' v v' hn h1 h2 hu hv
    by_cases hb : b.val = 0
    · refine ⟨a, u, v, ?_, ?_, hu⟩
      · simp only [remainingGcdxLoop, hb, if_true]
      · rw [hb]
        simp
    · obtain ⟨q, r, hqr, hrv, hbalance⟩ := remainingGcdxDivremSpec a b hb h1
      have hrlt : r.val.natAbs < b.val.natAbs := by
        rw [hrv, Int.natAbs_tmod]
        exact Nat.mod_lt _ (Int.natAbs_pos.mpr hb)
      have hloop : remainingGcdxLoop t (n + 1) a b u u' v v' =
          remainingGcdxLoop t n b r u' (remainingGcdxUpdate u q u')
            v' (remainingGcdxUpdate v q v') := by
        simp only [remainingGcdxLoop, hb, if_false, hqr, Bind.bind, Except.bind, ite_self]
      have hr1 : r.val = -1 → b.val ≠ t.min := by
        intro hr1 hblo
        have hlo : t.min ≠ 0 := by omega
        have hra := remainingGcdxMinRange hlo a
        have ha1 := h2 hblo hb
        have hv : a.val.tmod b.val = -1 := hrv.symm.trans hr1
        rw [hblo] at hv
        rcases remainingGcdxTmodSelfOrSmall a.val t.min hlo hra.1 hra.2 with h | h <;> omega
      have hr2 : r.val = t.min → r.val ≠ 0 → b.val ≠ -1 := by
        intro _ hr0 hb1
        have hrpos := Int.natAbs_pos.mpr hr0
        have hblen : b.val.natAbs = 1 := by simp [hb1]
        rw [hblen] at hrlt
        omega
      have huUpdate := remainingGcdxUpdateResidue u q u'
      have hvUpdate := remainingGcdxUpdateResidue v q v'
      have hdivision : (2 ^ t.bits : Int) ∣ a.val - (q.val * b.val + r.val) := by
        rw [hbalance]
        simp
      have hnew : (2 ^ t.bits : Int) ∣
          (remainingGcdxUpdate u q u').val * A +
            (remainingGcdxUpdate v q v').val * B - r.val := by
        have key : (remainingGcdxUpdate u q u').val * A +
            (remainingGcdxUpdate v q v').val * B - r.val =
            ((remainingGcdxUpdate u q u').val - (u.val - q.val * u'.val)) * A +
            ((remainingGcdxUpdate v q v').val - (v.val - q.val * v'.val)) * B +
            (u.val * A + v.val * B - a.val) -
            q.val * (u'.val * A + v'.val * B - b.val) +
            (a.val - (q.val * b.val + r.val)) := by
          simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.add_mul]
          rw [Int.mul_assoc q.val u'.val A, Int.mul_assoc q.val v'.val B]
          omega
        rw [key]
        exact Int.dvd_add (Int.dvd_sub (Int.dvd_add (Int.dvd_add
          (Int.dvd_trans huUpdate (Int.dvd_mul_right _ A))
          (Int.dvd_trans hvUpdate (Int.dvd_mul_right _ B))) hu)
          (Int.dvd_trans hv (Int.dvd_mul_left q.val _))) hdivision
      obtain ⟨c, e, f, hres, hg, hbez⟩ :=
        ih b r u' (remainingGcdxUpdate u q u') v' (remainingGcdxUpdate v q v')
          (by omega) hr1 hr2 hv hnew
      refine ⟨c, e, f, hloop.trans hres, ?_, hbez⟩
      rw [hg, hrv, Int.natAbs_tmod, Nat.gcd_comm b.val.natAbs,
        ← Nat.gcd_rec, Nat.gcd_comm]

private theorem remainingGcdxAbsOne {t : IntTy} (a : JInt t) :
    (JuliaLean.base.int.abs a).val = 1 ↔ a.val.natAbs = 1 := by
  rw [abs_val]
  by_cases hm : t.signed = true ∧ a.val = t.min
  · rw [if_pos hm]
    have hmin := neg_one_ge_min_of_signed hm.1
    have hstrong : t.min ≤ -128 := by
      cases t <;> simp_all [IntTy.signed, IntTy.min, IntTy.bits]
    constructor <;> intro h <;> omega
  · rw [if_neg hm]
    omega

private theorem remainingGcdxMagnitudeFits {t : IntTy} (a : JInt t)
    (hm : ¬ (t.signed = true ∧ a.val = t.min)) :
    remainingGcdxFits t (a.val.natAbs : Int) := by
  have ha := a.property
  have hnonneg := Int.natCast_nonneg a.val.natAbs
  refine ⟨Int.le_trans (min_le_zero t) hnonneg, ?_⟩
  by_cases hs : t.signed = true
  · have he := max_lt_neg_min_of_signed hs
    have hne : a.val ≠ t.min := fun h => hm ⟨hs, h⟩
    omega
  · have hu : t.signed = false := Bool.eq_false_iff.mpr hs
    have hapos := nonneg_of_unsigned hu a
    rw [Int.natAbs_of_nonneg hapos]
    exact ha.2

private theorem remainingGcdxBitsSpec (t : IntTy) (a b : JInt t) :
    let g : Int := Nat.gcd a.val.natAbs b.val.natAbs
    if remainingGcdxFits t g then
      ∃ d u v, JuliaLean.base.intfuncs.gcdxBits a b = .ok (d, u, v) ∧
        d.val = g ∧
        (a.val * u.val + b.val * v.val - d.val) % (2 ^ t.bits : Int) = 0
    else remainingGcdxDomain (JuliaLean.base.intfuncs.gcdxBits a b) := by
  intro g
  have h0 := remainingModZeroLit t
  have h1 := remainingModOneLit t
  have hf0 : remainingGcdxFits t 0 := ⟨min_le_zero t, zero_le_max t⟩
  have hf1 : remainingGcdxFits t 1 :=
    ⟨by have h := min_le_zero t; omega, one_le_max t⟩
  rw [remainingGcdxProgram_eq]
  unfold remainingGcdxProgram
  by_cases h00 : a.val = 0 ∧ b.val = 0
  · have hg : g = 0 := by simp [g, h00.1, h00.2]
    rw [if_pos h00, hg, if_pos hf0]
    refine ⟨JInt.lit t 0, JInt.lit t 0, JInt.lit t 0, rfl, h0, ?_⟩
    rw [h0]
    simp
  rw [if_neg h00]
  by_cases hb1 : (JuliaLean.base.int.abs b).val = 1
  · have hba : b.val.natAbs = 1 := (remainingGcdxAbsOne b).mp hb1
    have hg : g = 1 := by simp [g, hba]
    rw [if_pos hb1, hg, if_pos hf1]
    refine ⟨JInt.lit t 1, JInt.lit t 0, b, rfl, h1, ?_⟩
    rw [h0, h1]
    rcases Int.natAbs_eq b.val with h | h <;> rw [h, hba] <;> simp
  rw [if_neg hb1]
  have hbne : b.val ≠ -1 := by
    intro h
    apply hb1
    exact (remainingGcdxAbsOne b).mpr (by rw [h]; rfl)
  by_cases ha1 : (JuliaLean.base.int.abs a).val = 1
  · have haa : a.val.natAbs = 1 := (remainingGcdxAbsOne a).mp ha1
    have hg : g = 1 := by simp [g, haa]
    rw [if_pos ha1, hg, if_pos hf1]
    refine ⟨JInt.lit t 1, a, JInt.lit t 0, rfl, h1, ?_⟩
    rw [h0, h1]
    rcases Int.natAbs_eq a.val with h | h <;> rw [h, haa] <;> simp
  rw [if_neg ha1]
  have hane : a.val ≠ -1 := by
    intro h
    apply ha1
    exact (remainingGcdxAbsOne a).mpr (by rw [h]; rfl)
  obtain ⟨c, e, f, hrun, hg, hbez⟩ :=
    remainingGcdxLoopInvariant t a.val b.val (b.val.natAbs + 1) a b
      (JInt.lit t 1) (JInt.lit t 0) (JInt.lit t 0) (JInt.lit t 1)
      (by omega) (fun h => False.elim (hbne h)) (fun _ _ => hane)
      (by rw [h0, h1]; simp) (by rw [h0, h1]; simp)
  have hgm : g = (c.val.natAbs : Int) := by dsimp only [g]; rw [hg]
  rw [hrun, hgm]
  have hc := c.property
  have habs := abs_val c
  by_cases hmin : t.signed = true ∧ c.val = t.min
  · rw [if_pos hmin] at habs
    have hminneg := neg_one_ge_min_of_signed hmin.1
    have hmax := max_lt_neg_min_of_signed hmin.1
    have hnf : ¬ remainingGcdxFits t (c.val.natAbs : Int) := by
      unfold remainingGcdxFits
      omega
    rw [if_neg hnf]
    refine ⟨"", ?_⟩
    unfold remainingGcdxFinish
    rw [if_pos ⟨by omega, by omega⟩]
  · rw [if_neg hmin] at habs
    have hfit := remainingGcdxMagnitudeFits c hmin
    rw [if_pos hfit]
    have hcheck : ¬ (c.val < 0 ∧ (JuliaLean.base.int.abs c).val < 0) := by
      rw [habs]
      have hnonneg := Int.natCast_nonneg c.val.natAbs
      omega
    unfold remainingGcdxFinish
    rw [if_neg hcheck]
    by_cases hneg : c.val < 0
    · rw [if_pos hneg]
      refine ⟨JuliaLean.base.int.abs c, JuliaLean.base.int.neg e,
        JuliaLean.base.int.neg f, rfl, habs, ?_⟩
      apply Int.emod_eq_zero_of_dvd
      rw [JuliaLean.base.int.neg, neg_int_val,
        JuliaLean.base.int.neg, neg_int_val, habs]
      have hnc : (c.val.natAbs : Int) = -c.val :=
        Int.ofNat_natAbs_of_nonpos (by omega)
      have he : a.val * wrapInt t (-e.val) + b.val * wrapInt t (-f.val) -
          (c.val.natAbs : Int) =
          a.val * (wrapInt t (-e.val) - -e.val) +
          b.val * (wrapInt t (-f.val) - -f.val) -
          (e.val * a.val + f.val * b.val - c.val) := by
        rw [hnc]
        simp only [Int.mul_sub, Int.mul_neg]
        rw [Int.mul_comm a.val e.val, Int.mul_comm b.val f.val]
        omega
      rw [he]
      exact Int.dvd_sub (Int.dvd_add
        (Int.dvd_trans (remainingGcdxWrapDvd t _) (Int.dvd_mul_left _ _))
        (Int.dvd_trans (remainingGcdxWrapDvd t _) (Int.dvd_mul_left _ _))) hbez
    · rw [if_neg hneg]
      refine ⟨c, e, f, rfl, ?_, ?_⟩
      · exact (Int.natAbs_of_nonneg (by omega)).symm
      · apply Int.emod_eq_zero_of_dvd
        have he : a.val * e.val + b.val * f.val - c.val =
            e.val * a.val + f.val * b.val - c.val := by
          rw [Int.mul_comm a.val e.val, Int.mul_comm b.val f.val]
        rw [he]
        exact hbez

private theorem remainingNativeGcdxBitsOutcome (t : IntTy) (a b : JInt t) :
    let g : Int := Nat.gcd a.val.natAbs b.val.natAbs
    if ¬ remainingGcdxFits t g then
      remainingGcdxDomain (JuliaLean.base.intfuncs.gcdxBits a b)
    else ∃ d u v, JuliaLean.base.intfuncs.gcdxBits a b = .ok (d, u, v) ∧
      d.val = g ∧
      (a.val * u.val + b.val * v.val - d.val) % (2 ^ t.bits : Int) = 0 := by
  intro g
  have h := remainingGcdxBitsSpec t a b
  by_cases hfit : remainingGcdxFits t g
  · rw [if_pos hfit] at h
    rw [if_neg (by intro hn; exact hn hfit)]
    exact h
  · rw [if_neg hfit] at h
    rw [if_pos hfit]
    exact h

end JuliaLean.Proofs.base.rational.RemainingPart2

namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.int

private theorem remainingGcdxOfBoolValue (t : IntTy) (b : Bool) :
    (JuliaLean.base.int.ofBool t b).val = if b then 1 else 0 := by
  cases b
  · exact lit_of_fits ⟨min_le_zero t, zero_le_max t⟩
  · exact lit_of_fits ⟨Int.le_trans (min_le_zero t) (by decide), one_le_max t⟩

private theorem remainingGcdxWrapBelowMinimum (t : IntTy) :
    wrapInt t (t.min - 1) = t.max := by
  have hwidth : ((2 ^ t.bits : Nat) : Int) = t.max - t.min + 1 := by
    cases t <;> simp [IntTy.bits, IntTy.min, IntTy.max, IntTy.signed]
  have hcongr : wrapInt t (t.min - 1) = wrapInt t t.max := by
    apply remainingWrapCongruence
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    refine ⟨-1, ?_⟩
    rw [Int.mul_neg, Int.mul_one]
    omega
  exact hcongr.trans (wrapInt_of_inRange t t.max
    ⟨Int.le_trans (min_le_zero t) (zero_le_max t), Int.le_refl _⟩)

private def remainingGcdxSignValue {t : IntTy} (p : IntTy) (a : JInt t) : JInt t :=
  JuliaLean.base.int.sub a
    (JuliaLean.base.int.ofBool t (decide (a.val < 0) && p.signed))

private theorem remainingGcdxSignOrientation {t s : IntTy}
    (ht : t.signed = true) (hs : s.signed = false) (a : JInt t)
    (hgood : ¬ ((t.promote s).signed = false ∧
      a.val = (t.promote s).toSigned.min)) :
    let p := t.promote s
    let aa := JuliaLean.base.int.abs (JuliaLean.base.int.remT p.toSigned a)
    (if (remainingGcdxSignValue p a).val < 0 then -aa.val else aa.val) = a.val := by
  intro p aa
  obtain ⟨hps, hmin, hmax, hpmin, hpSigned, hpUnsigned⟩ :=
    remainingMixedMagnitudeTypeFacts ht hs
  change p.toSigned.signed = true at hps
  change p.toSigned.min < 0 at hpmin
  have hrem : (JuliaLean.base.int.remT p.toSigned a).val = a.val := by
    rw [remT_val]
    exact wrapInt_of_inRange _ _
      ⟨Int.le_trans hmin a.property.1, Int.le_trans a.property.2 hmax⟩
  have habs : aa.val =
      if a.val = p.toSigned.min then p.toSigned.min else (a.val.natAbs : Int) := by
    change (JuliaLean.base.int.abs (JuliaLean.base.int.remT p.toSigned a)).val = _
    rw [abs_val, hrem]
    simp only [hps, true_and]
  have hsign : (remainingGcdxSignValue p a).val =
      wrapInt t (a.val - if decide (a.val < 0) && p.signed then 1 else 0) := by
    unfold remainingGcdxSignValue
    rw [remainingGcdxSubValue, remainingGcdxOfBoolValue]
  by_cases ha : 0 ≤ a.val
  · have hn : ¬ a.val < 0 := by omega
    have hne : a.val ≠ p.toSigned.min := by omega
    rw [if_neg hne] at habs
    have hcor : (remainingGcdxSignValue p a).val = a.val := by
      rw [hsign]
      simp only [decide_eq_false hn, Bool.false_and, Bool.false_eq_true, if_false,
        Int.sub_zero]
      exact wrapInt_of_inRange _ _ a.property
    rw [hcor, if_neg hn, habs]
    omega
  · have hneg : a.val < 0 := by omega
    by_cases he : a.val = p.toSigned.min
    · have hp : p.signed = true := by
        cases hp : p.signed
        · exact False.elim (hgood ⟨hp, he⟩)
        · rfl
      obtain ⟨hpt, hpmin', _⟩ := hpSigned hp
      have hamin : a.val = t.min := by rw [he, hpt, hpmin']
      have hcor : (remainingGcdxSignValue p a).val = t.max := by
        rw [hsign]
        simp only [decide_eq_true hneg, hp, Bool.true_and, if_true]
        rw [hamin, remainingGcdxWrapBelowMinimum]
      rw [hcor, if_neg (by have := zero_le_max t; omega), habs, if_pos he]
      exact he.symm
    · rw [if_neg he] at habs
      have hcor : (remainingGcdxSignValue p a).val < 0 := by
        rw [hsign]
        cases hp : p.signed
        · simp only [Bool.and_false, Bool.false_eq_true, if_false, Int.sub_zero]
          rw [wrapInt_of_inRange _ _ a.property]
          exact hneg
        · obtain ⟨hpt, hpmin', _⟩ := hpSigned hp
          have hamin : a.val ≠ t.min := by
            intro h
            apply he
            rw [hpt, hpmin']
            exact h
          simp only [decide_eq_true hneg, Bool.and_true, if_true]
          rw [wrapInt_of_inRange _ _
            ⟨by have := a.property.1; omega, by have := a.property.2; omega⟩]
          omega
      rw [if_pos hcor, habs]
      omega

private def remainingSignedUnsignedGcdxRun (r : IntTy) {t s : IntTy}
    (a : JInt t) (b : JInt s) : Jl (JInt r × JInt r × JInt r) := do
  let (ap, bp) ← (do
    let ap ← JuliaLean.base.int.convert r
      (JuliaLean.base.int.abs (JuliaLean.base.int.remT r.toSigned a))
    let bp ← JuliaLean.base.int.convert r b
    pure (ap, bp))
  let (d, u, v) ← JuliaLean.base.intfuncs.gcdxBits ap bp
  pure (d, if (remainingGcdxSignValue r a).val < 0 then
    JuliaLean.base.int.neg u else u, v)

private theorem remainingSignedUnsignedGcdxOutcome {t s : IntTy}
    (r : IntTy) (ht : t.signed = true) (hs : s.signed = false)
    (hr : r = t.promote s) (a : JInt t) (b : JInt s) :
    let g : Int := Nat.gcd a.val.natAbs b.val.natAbs
    if r.signed = false ∧ a.val = r.toSigned.min then
      remainingGcdxInexact (remainingSignedUnsignedGcdxRun r a b)
    else if ¬ remainingGcdxFits r g then
      remainingGcdxDomain (remainingSignedUnsignedGcdxRun r a b)
    else ∃ d u v, remainingSignedUnsignedGcdxRun r a b = .ok (d, u, v) ∧
      d.val = g ∧ (a.val * u.val + b.val * v.val - d.val) % (2 : Int) ^ r.bits = 0 := by
  subst r
  intro g
  let p := t.promote s
  let aa := JuliaLean.base.int.abs (JuliaLean.base.int.remT p.toSigned a)
  have hmag := remainingMixedMagnitudeFit ht hs a
  have hbnonneg := nonneg_of_unsigned hs b
  have hbfit : remainingGcdxFits p b.val :=
    ⟨Int.le_trans (min_le_zero p) hbnonneg,
      Int.le_trans b.property.2 (max_le_promote_right t s)⟩
  have hcb : JuliaLean.base.int.convert p b = .ok (⟨b.val, hbfit⟩ : JInt p) := by
    unfold JuliaLean.base.int.convert
    exact convert_of_fits hbfit
  by_cases hbad : p.signed = false ∧ a.val = p.toSigned.min
  · rw [if_pos hbad]
    have hnotfit : ¬ remainingGcdxFits p aa.val := fun hfit => hmag.1.mp hfit hbad
    have herror : ∃ message, JuliaLean.base.int.convert p aa = .error (.inexactError message) := by
      unfold JuliaLean.base.int.convert
      exact ⟨_, convert_of_not_fits hnotfit⟩
    obtain ⟨message, he⟩ := herror
    refine ⟨message, ?_⟩
    unfold remainingSignedUnsignedGcdxRun
    dsimp only [p, aa] at he
    simp only [he, Bind.bind, Except.bind]
  · rw [if_neg hbad]
    have hafit : remainingGcdxFits p aa.val := hmag.1.mpr hbad
    have hca : JuliaLean.base.int.convert p aa = .ok (⟨aa.val, hafit⟩ : JInt p) := by
      unfold JuliaLean.base.int.convert
      exact convert_of_fits hafit
    dsimp only [p, aa] at hca
    dsimp only [p] at hcb
    have hspec := remainingNativeGcdxBitsOutcome p
      (⟨aa.val, hafit⟩ : JInt p) (⟨b.val, hbfit⟩ : JInt p)
    dsimp only at hspec
    rw [hmag.2] at hspec
    by_cases hfit : remainingGcdxFits p g
    · rw [if_neg (by intro hn; exact hn hfit)] at hspec ⊢
      obtain ⟨d, u, v, hcall, hd, hbez⟩ := hspec
      have ho := remainingGcdxSignOrientation ht hs a hbad
      change (if (remainingGcdxSignValue p a).val < 0 then -aa.val else aa.val) = a.val at ho
      by_cases hneg : (remainingGcdxSignValue p a).val < 0
      · have haa : aa.val = -a.val := by rw [if_pos hneg] at ho; omega
        refine ⟨d, JuliaLean.base.int.neg u, v, ?_, hd, ?_⟩
        · have hn : (remainingGcdxSignValue (t.promote s) a).val < 0 := hneg
          dsimp only [p, aa] at hcall
          simp only [remainingSignedUnsignedGcdxRun, hca, hcb, hcall,
            Bind.bind, Except.bind, Pure.pure, Except.pure, if_pos hn]
        · rw [haa] at hbez
          apply Int.emod_eq_zero_of_dvd
          have hnval : (JuliaLean.base.int.neg u).val = wrapInt p (-u.val) := by
            simpa only [JuliaLean.base.int.neg] using neg_int_val u
          rw [hnval]
          have heq : a.val * wrapInt p (-u.val) + b.val * v.val - d.val =
              a.val * (wrapInt p (-u.val) - -u.val) +
                (-a.val * u.val + b.val * v.val - d.val) := by
            rw [Int.mul_sub, Int.mul_neg, Int.neg_mul]
            omega
          rw [heq]
          apply Int.dvd_add
          · exact Int.dvd_trans (remainingGcdxWrapDvd p (-u.val))
              (Int.dvd_mul_left _ _)
          · exact Int.dvd_of_emod_eq_zero hbez
      · have haa : aa.val = a.val := by simpa only [if_neg hneg] using ho
        refine ⟨d, u, v, ?_, hd, ?_⟩
        · have hn : ¬ (remainingGcdxSignValue (t.promote s) a).val < 0 := hneg
          dsimp only [p, aa] at hcall
          simp only [remainingSignedUnsignedGcdxRun, hca, hcb, hcall,
            Bind.bind, Except.bind, Pure.pure, Except.pure, if_neg hn]
        · simpa only [haa] using hbez
    · rw [if_pos hfit] at hspec ⊢
      obtain ⟨message, he⟩ := hspec
      dsimp only [p, aa] at he
      exact ⟨message, by simp only [remainingSignedUnsignedGcdxRun, hca, hcb, he,
        Bind.bind, Except.bind, Pure.pure, Except.pure]⟩

private def remainingSameSignGcdxRun {t s : IntTy} (a : JInt t) (b : JInt s) :
    Jl (JInt (t.promote s) × JInt (t.promote s) × JInt (t.promote s)) := do
  let (ap, bp) ← (do
    let ap ← JuliaLean.base.int.convert (t.promote s) a
    let bp ← JuliaLean.base.int.convert (t.promote s) b
    pure (ap, bp))
  JuliaLean.base.intfuncs.gcdxBits ap bp

private theorem remainingSameSignGcdxOutcome {t s : IntTy}
    (hsign : t.signed = s.signed) (a : JInt t) (b : JInt s) :
    let p := t.promote s
    let g : Int := Nat.gcd a.val.natAbs b.val.natAbs
    if ¬ remainingGcdxFits p g then remainingGcdxDomain (remainingSameSignGcdxRun a b)
    else ∃ d u v, remainingSameSignGcdxRun a b = .ok (d, u, v) ∧ d.val = g ∧
      (a.val * u.val + b.val * v.val - d.val) % (2 : Int) ^ p.bits = 0 := by
  intro p g
  have hmins := min_ge_promote_same_sign hsign
  have hafit : remainingGcdxFits p a.val :=
    ⟨Int.le_trans hmins.1 a.property.1,
      Int.le_trans a.property.2 (max_le_promote_left t s)⟩
  have hbfit : remainingGcdxFits p b.val :=
    ⟨Int.le_trans hmins.2 b.property.1,
      Int.le_trans b.property.2 (max_le_promote_right t s)⟩
  have hca : JuliaLean.base.int.convert p a = .ok (⟨a.val, hafit⟩ : JInt p) := by
    unfold JuliaLean.base.int.convert
    exact convert_of_fits hafit
  have hcb : JuliaLean.base.int.convert p b = .ok (⟨b.val, hbfit⟩ : JInt p) := by
    unfold JuliaLean.base.int.convert
    exact convert_of_fits hbfit
  have hcall : remainingSameSignGcdxRun a b =
      JuliaLean.base.intfuncs.gcdxBits (⟨a.val, hafit⟩ : JInt p)
        (⟨b.val, hbfit⟩ : JInt p) := by
    dsimp only [p] at hca hcb
    simp only [remainingSameSignGcdxRun, hca, hcb,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [hcall]
  exact remainingNativeGcdxBitsOutcome p ⟨a.val, hafit⟩ ⟨b.val, hbfit⟩

private theorem remainingNativeMixedGcdxOutcome {t s : IntTy}
    (a : JInt t) (b : JInt s) :
    let p := t.promote s
    let g : Int := Nat.gcd a.val.natAbs b.val.natAbs
    if remainingGcdxMagnitudeInexact t s a.val b.val then
      remainingGcdxInexact (JuliaLean.base.intfuncs.gcdxMixedBits a b)
    else if ¬ remainingGcdxFits p g then
      remainingGcdxDomain (JuliaLean.base.intfuncs.gcdxMixedBits a b)
    else ∃ d u v, JuliaLean.base.intfuncs.gcdxMixedBits a b = .ok (d, u, v) ∧
      d.val = g ∧ (a.val * u.val + b.val * v.val - d.val) % (2 : Int) ^ p.bits = 0 := by
  intro p g
  have hrun : JuliaLean.base.intfuncs.gcdxMixedBits a b =
      if t.signed && !s.signed then remainingSignedUnsignedGcdxRun p a b
      else if !t.signed && s.signed then do
        let (d, v, u) ← remainingSignedUnsignedGcdxRun p b a
        pure (d, u, v)
      else remainingSameSignGcdxRun a b := rfl
  rw [hrun]
  have casesBool (b : Bool) : b = false ∨ b = true := by cases b <;> simp
  rcases casesBool t.signed with ht | ht <;> rcases casesBool s.signed with hs | hs
  · simpa only [remainingGcdxMagnitudeInexact, ht, hs, ne_eq, not_true_eq_false,
      false_and, and_false, Bool.false_and, Bool.not_false, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte] using
      remainingSameSignGcdxOutcome (by rw [ht, hs]) a b
  · simp only [remainingGcdxMagnitudeInexact, ht, hs, Bool.false_eq_true,
      Bool.true_eq_false, Bool.false_and, Bool.not_false, Bool.true_and,
      Bool.not_true, Bool.and_false, Bool.and_true, false_and, true_and,
      false_or, or_false, ne_eq, not_false_eq_true, ↓reduceIte]
    have h := remainingSignedUnsignedGcdxOutcome p hs ht
      (remainingPromotionComm t s) b a
    rw [Nat.gcd_comm] at h
    by_cases hbad : p.signed = false ∧ b.val = p.toSigned.min
    · rw [if_pos hbad] at h ⊢
      obtain ⟨message, he⟩ := h
      exact ⟨message, by simp only [he, Bind.bind, Except.bind]⟩
    · rw [if_neg hbad] at h ⊢
      by_cases hfit : remainingGcdxFits p g
      · rw [if_neg (by intro hn; exact hn hfit)] at h ⊢
        obtain ⟨d, v, u, he, hd, hb⟩ := h
        refine ⟨d, u, v, ?_, hd, ?_⟩
        · simp only [he, Bind.bind, Except.bind, Pure.pure, Except.pure]
        · simpa only [Int.add_comm] using hb
      · rw [if_pos hfit] at h ⊢
        obtain ⟨message, he⟩ := h
        exact ⟨message, by simp only [he, Bind.bind, Except.bind]⟩
  · have h := remainingSignedUnsignedGcdxOutcome p ht hs rfl a b
    simpa only [remainingGcdxMagnitudeInexact, ht, hs, Bool.false_eq_true,
      Bool.true_eq_false, Bool.true_and, Bool.not_false, Bool.not_true,
      Bool.false_and, Bool.and_false, false_and, true_and, or_false,
      ne_eq, not_false_eq_true, ↓reduceIte] using h
  · simpa only [remainingGcdxMagnitudeInexact, ht, hs, ne_eq, not_true_eq_false,
      false_and, and_false, Bool.true_and, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] using
      remainingSameSignGcdxOutcome (by rw [ht, hs]) a b

end JuliaLean.Proofs.base.rational.RemainingPart2

namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.int
open JuliaLean.Reasonable

private theorem remainingAbsNonnegative {t : IntTy} (x : JInt t)
    (hx : 0 ≤ x.val) : (JuliaLean.base.int.abs x).val = x.val := by
  rw [abs_val]
  have hmin : ¬ (t.signed = true ∧ x.val = t.min) := by
    intro h
    have hb := neg_one_ge_min_of_signed h.1
    omega
  rw [if_neg hmin, Int.natAbs_of_nonneg hx]

private theorem remainingConvertValue {s t : IntTy} (x : JInt s) (v : Int)
    (hx : x.val = v) (hv : t.min ≤ v ∧ v ≤ t.max) :
    JuliaLean.base.int.convert t x = .ok (⟨v, hv⟩ : JInt t) := by
  unfold JuliaLean.base.int.convert
  rw [hx]
  exact convert_of_fits hv

private theorem remainingSignedPromoteRange (s t : IntTy) (hs : s.signed = true) :
    (s.promote t).toSigned.min ≤ s.min ∧
      s.max ≤ (s.promote t).toSigned.max := by
  cases s <;> cases t <;> simp_all [IntTy.signed, IntTy.promote,
    IntTy.toSigned, IntTy.bits, IntTy.min, IntTy.max] <;> decide

private theorem remainingNonnegativeLcmEquation (t s : IntTy)
    (a : JInt t) (b : JInt s) (ha : 0 ≤ a.val) (hb : 0 ≤ b.val) :
    let hpa : (t.promote s).min ≤ a.val ∧ a.val ≤ (t.promote s).max :=
      ⟨Int.le_trans (min_le_zero _) ha,
        Int.le_trans a.property.2 (max_le_promote_left t s)⟩
    let hpb : (t.promote s).min ≤ b.val ∧ b.val ≤ (t.promote s).max :=
      ⟨Int.le_trans (min_le_zero _) hb,
        Int.le_trans b.property.2 (max_le_promote_right t s)⟩
    JuliaLean.base.intfuncs.lcmMixedBits a b =
      JuliaLean.base.intfuncs.lcmBits
        (⟨a.val, hpa⟩ : JInt (t.promote s)) (⟨b.val, hpb⟩ : JInt (t.promote s)) := by
  intro hpa hpb
  have hca := remainingConvertValue a a.val rfl hpa
  have hcb := remainingConvertValue b b.val rfl hpb
  have habs := remainingAbsNonnegative b hb
  have hcab := remainingConvertValue (JuliaLean.base.int.abs b) b.val habs hpb
  unfold JuliaLean.base.intfuncs.lcmMixedBits
  cases ht : t.signed <;> cases hs : s.signed
  · change (do
      let (a', b') ← (do
        let a' ← JuliaLean.base.int.convert (t.promote s) a
        let b' ← JuliaLean.base.int.convert (t.promote s) b
        pure (a', b'))
      JuliaLean.base.intfuncs.lcmBits a' b') = _
    simp only [hca, hcb, Bind.bind, Except.bind, Pure.pure, Except.pure]
  · change (do
      let (a', b') ← (do
        let a' ← JuliaLean.base.int.convert (t.promote s) a
        let b' ← JuliaLean.base.int.convert (t.promote s) (JuliaLean.base.int.abs b)
        pure (a', b'))
      JuliaLean.base.intfuncs.lcmBits a' b') = _
    simp only [hca, hcab, Bind.bind, Except.bind, Pure.pure, Except.pure]
  · have hrange := remainingSignedPromoteRange t s ht
    have hr : (JuliaLean.base.int.remT (t.promote s).toSigned a).val = a.val := by
      rw [remT_val]
      exact wrapInt_of_inRange _ _
        ⟨Int.le_trans hrange.1 a.property.1,
          Int.le_trans a.property.2 hrange.2⟩
    have hm : (JuliaLean.base.int.abs
        (JuliaLean.base.int.remT (t.promote s).toSigned a)).val = a.val := by
      rw [remainingAbsNonnegative _ (by rw [hr]; exact ha), hr]
    have hcam := remainingConvertValue
      (JuliaLean.base.int.abs (JuliaLean.base.int.remT (t.promote s).toSigned a))
      a.val hm hpa
    change (do
      let (a', b') ← (do
        let a' ← JuliaLean.base.int.convert (t.promote s)
          (JuliaLean.base.int.abs (JuliaLean.base.int.remT (t.promote s).toSigned a))
        let b' ← JuliaLean.base.int.convert (t.promote s) b
        pure (a', b'))
      JuliaLean.base.intfuncs.lcmBits a' b') = _
    simp only [hcam, hcb, Bind.bind, Except.bind, Pure.pure, Except.pure]
  · change (do
      let (a', b') ← (do
        let a' ← JuliaLean.base.int.convert (t.promote s) a
        let b' ← JuliaLean.base.int.convert (t.promote s) b
        pure (a', b'))
      JuliaLean.base.intfuncs.lcmBits a' b') = _
    simp only [hca, hcb, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem remainingNonnegativeLcm (t s : IntTy)
    (a : JInt t) (b : JInt s) (ha : 0 ≤ a.val) (hb : 0 ≤ b.val) :
    let l : Int := Nat.lcm a.val.natAbs b.val.natAbs
    ((t.promote s).min ≤ l ∧ l ≤ (t.promote s).max →
      ∃ r, JuliaLean.base.intfuncs.lcmMixedBits a b = .ok r ∧ r.val = l) ∧
    (¬ ((t.promote s).min ≤ l ∧ l ≤ (t.promote s).max) →
      ∃ message, JuliaLean.base.intfuncs.lcmMixedBits a b =
        .error (.overflowError message)) := by
  rw [remainingNonnegativeLcmEquation t s a b ha hb]
  exact lcmBits_exact (⟨a.val, Int.le_trans (min_le_zero _) ha,
    Int.le_trans a.property.2 (max_le_promote_left t s)⟩ : JInt (t.promote s))
    (⟨b.val, Int.le_trans (min_le_zero _) hb,
      Int.le_trans b.property.2 (max_le_promote_right t s)⟩ : JInt (t.promote s))

private theorem remainingCoprimeOfDvdLeft (a b c : Nat)
    (hab : Nat.gcd a b = 1) (hc : c ∣ a) : Nat.gcd c b = 1 := by
  apply Nat.eq_one_of_dvd_one
  have h := Nat.dvd_gcd
    (Nat.dvd_trans (Nat.gcd_dvd_left c b) hc) (Nat.gcd_dvd_right c b)
  rwa [hab] at h

private theorem remainingGcdLcmCoprime (a b c d : Nat)
    (hab : Nat.gcd a b = 1) (hcd : Nat.gcd c d = 1) :
    Nat.gcd (Nat.gcd a c) (Nat.lcm b d) = 1 := by
  have hb := remainingCoprimeOfDvdLeft a b (Nat.gcd a c) hab (Nat.gcd_dvd_left a c)
  have hd := remainingCoprimeOfDvdLeft c d (Nat.gcd a c) hcd (Nat.gcd_dvd_right a c)
  have hp : Nat.gcd (Nat.gcd a c) (b * d) = 1 := Nat.Coprime.mul_right hb hd
  have hl : Nat.lcm b d ∣ b * d := by
    refine ⟨Nat.gcd b d, ?_⟩
    exact (Nat.gcd_mul_lcm b d).symm.trans (Nat.mul_comm _ _)
  apply Nat.eq_one_of_dvd_one
  have h := Nat.dvd_gcd (Nat.gcd_dvd_left (Nat.gcd a c) (Nat.lcm b d))
    (Nat.dvd_trans (Nat.gcd_dvd_right (Nat.gcd a c) (Nat.lcm b d)) hl)
  rwa [hp] at h

private theorem remainingGcdRationalCanonical {t s p : IntTy}
    (x : Rat t) (y : Rat s) (n d : JInt p)
    (hx : Normalized x) (hy : Normalized y)
    (hn : n.val = (Nat.gcd x.num.val.natAbs y.num.val.natAbs : Int))
    (hd : d.val = (Nat.lcm x.den.val.natAbs y.den.val.natAbs : Int)) :
    Normalized (unsafeRationalSameSource n d) := by
  change 0 ≤ d.val ∧ Nat.gcd n.val.natAbs d.val.natAbs = 1
  rw [hn, hd]
  exact ⟨Int.natCast_nonneg _, remainingGcdLcmCoprime _ _ _ _ hx.2 hy.2⟩

private theorem remainingGcdxInfinity {t : IntTy} (x : Rat t) :
    gcdxNativeInfinity x = decide (x.den.val = 0) := by
  change nativeRationalIsInfinite x = decide (x.den.val = 0)
  exact complex_native_infinite_eq x

private theorem remainingZeroNumeratorDenominator {t : IntTy} (x : Rat t)
    (hx : Normalized x) (hn : x.num.val = 0) : x.den.val = 1 := by
  have hcop := hx.2
  rw [hn, Int.natAbs_zero, Nat.gcd_zero_left] at hcop
  have hnonnegative := hx.1
  omega

private theorem remainingInfiniteNumerator {t : IntTy} (x : Rat t)
    (hx : Normalized x) (hd : x.den.val = 0) : x.num.val.natAbs = 1 := by
  have hcop := hx.2
  simpa only [hd, Int.natAbs_zero, Nat.gcd_zero_right] using hcop

private theorem remainingGcdZeroInputs {t s : IntTy} (x : Rat t) (y : Rat s)
    (hx : Normalized x) (hy : Normalized y)
    (hg : (Nat.gcd x.num.val.natAbs y.num.val.natAbs : Int) = 0) :
    x.num.val = 0 ∧ y.num.val = 0 ∧ x.den.val = 1 ∧ y.den.val = 1 := by
  have hg' : Nat.gcd x.num.val.natAbs y.num.val.natAbs = 0 := by omega
  obtain ⟨hxn, hyn⟩ := Nat.gcd_eq_zero_iff.mp hg'
  have hxn' : x.num.val = 0 := by omega
  have hyn' : y.num.val = 0 := by omega
  exact ⟨hxn', hyn', remainingZeroNumeratorDenominator x hx hxn',
    remainingZeroNumeratorDenominator y hy hyn'⟩

private theorem remainingLcmZeroInputs {t s : IntTy} (x : Rat t) (y : Rat s)
    (hx : Normalized x) (hy : Normalized y)
    (hmix : ¬ ((x.den.val = 0 ∧ y.den.val ≠ 0) ∨
      (x.den.val ≠ 0 ∧ y.den.val = 0)))
    (hl : (Nat.lcm x.den.val.natAbs y.den.val.natAbs : Int) = 0) :
    x.den.val = 0 ∧ y.den.val = 0 ∧
      (Nat.gcd x.num.val.natAbs y.num.val.natAbs : Int) = 1 := by
  have hxd : x.den.val = 0 := by
    apply Classical.byContradiction
    intro hxd
    have hyd : y.den.val ≠ 0 := fun hyd => hmix (Or.inr ⟨hxd, hyd⟩)
    have hp := Nat.lcm_pos (Int.natAbs_pos.mpr hxd) (Int.natAbs_pos.mpr hyd)
    omega
  have hyd : y.den.val = 0 := by
    apply Classical.byContradiction
    intro hyd
    exact hmix (Or.inl ⟨hxd, hyd⟩)
  refine ⟨hxd, hyd, ?_⟩
  rw [remainingInfiniteNumerator x hx hxd, remainingInfiniteNumerator y hy hyd]
  rfl

private theorem remainingLcmNonzeroInputs {t s : IntTy} (x : Rat t) (y : Rat s)
    (hl : (Nat.lcm x.den.val.natAbs y.den.val.natAbs : Int) ≠ 0) :
    x.den.val ≠ 0 ∧ y.den.val ≠ 0 := by
  constructor
  · intro hx
    apply hl
    simp only [hx, Int.natAbs_zero, Nat.lcm_zero_left, Int.natCast_zero]
  · intro hy
    apply hl
    simp only [hy, Int.natAbs_zero, Nat.lcm_zero_right, Int.natCast_zero]

end JuliaLean.Proofs.base.rational.RemainingPart2

namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.int
open JuliaLean.Reasonable

private def remainingGcdxArgument {A : Type} (run : Jl A) : Prop :=
  ∃ message, run = .error (.argumentError message)

private def remainingRationalGcdxAt {t s : IntTy} (x : Rat t) (y : Rat s)
    (run : Jl (NativeRationalGcdxResult t s)) : Prop :=
  let p := t.promote s
  let gn : Int := Nat.gcd x.num.val.natAbs y.num.val.natAbs
  let ld : Int := Nat.lcm x.den.val.natAbs y.den.val.natAbs
  if (x.den.val = 0 ∧ y.den.val ≠ 0) ∨ (x.den.val ≠ 0 ∧ y.den.val = 0) then
    remainingGcdxArgument run
  else if remainingGcdxMagnitudeInexact t s x.num.val y.num.val then
    remainingGcdxInexact run
  else if ¬ remainingGcdxFits p gn then
    remainingGcdxOverflow run
  else if ¬ remainingGcdxFits p ld then
    remainingGcdxOverflow run
  else if gn = 0 then
    ∃ (c : Rat p) (a b : JInt p),
      run = .ok (c, .direct a b) ∧ Normalized c ∧
      c.num.val = 0 ∧ c.den.val = 1 ∧ a.val = 0 ∧ b.val = 0
  else if ld = 0 then
    ∃ (c : Rat p) (a b : JInt p),
      run = .ok (c, .direct a b) ∧ Normalized c ∧
      c.num.val = 1 ∧ c.den.val = 0 ∧ a.val = 1 ∧ b.val = 1
  else
    let tx := gcdxIdivResultTy t p
    let ty := gcdxIdivResultTy s p
    let r := gcdxComputedCoefficientTy t s
    let ix := x.num.val.tdiv gn * ld.tdiv x.den.val
    let iy := y.num.val.tdiv gn * ld.tdiv y.den.val
    let wx := wrapInt tx ix
    let wy := wrapInt ty iy
    let integerGcd : Int := Nat.gcd wx.natAbs wy.natAbs
    if remainingGcdxMagnitudeInexact tx ty wx wy then
      remainingGcdxInexact run
    else if ¬ remainingGcdxFits r integerGcd then
      remainingGcdxDomain run
    else
      ∃ (c : Rat p) (a b : JInt r),
        run = .ok (c, .computed a b) ∧ Normalized c ∧
        c.num.val = gn ∧ c.den.val = ld ∧
        (a.val * wx + b.val * wy - integerGcd) % (2 : Int) ^ r.bits = 0

private def remainingRationalGcdStageRun {t s : IntTy} (x : Rat t) (y : Rat s) :
    Jl (Rat (t.promote s)) :=
  if (x.den.val = 0 ∧ y.den.val ≠ 0) ∨ (x.den.val ≠ 0 ∧ y.den.val = 0) then
    .error (.argumentError "gcd is not defined between infinite and finite numbers")
  else do
    let n ← JuliaLean.base.intfuncs.gcdMixedBits x.num y.num
    let d ← JuliaLean.base.intfuncs.lcmMixedBits x.den y.den
    pure (unsafeRationalSameSource n d)

private theorem remainingRationalGcdStageEquation {t s : IntTy}
    (x : Rat t) (y : Rat s) :
    gcdRationalSource gcdxNativeInfinity gcdxNativeInfinity
      JuliaLean.base.intfuncs.gcdMixedBits JuliaLean.base.intfuncs.lcmMixedBits x y =
        remainingRationalGcdStageRun x y := by
  have hb : (gcdxNativeInfinity x != gcdxNativeInfinity y) =
      decide ((x.den.val = 0 ∧ y.den.val ≠ 0) ∨
        (x.den.val ≠ 0 ∧ y.den.val = 0)) := by
    rw [remainingGcdxInfinity, remainingGcdxInfinity]
    by_cases hx : x.den.val = 0 <;> by_cases hy : y.den.val = 0 <;> simp [hx, hy]
  by_cases hmix : (x.den.val = 0 ∧ y.den.val ≠ 0) ∨
      (x.den.val ≠ 0 ∧ y.den.val = 0) <;>
    simp only [gcdRationalSource, hb, remainingRationalGcdStageRun,
      hmix, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true,
      Bind.bind, Except.bind, Pure.pure, Except.pure] <;> rfl

private theorem remainingRationalGcdStageOutcome {t s : IntTy}
    (x : Rat t) (y : Rat s) (hx : Normalized x) (hy : Normalized y) :
    let p := t.promote s
    let gn : Int := Nat.gcd x.num.val.natAbs y.num.val.natAbs
    let ld : Int := Nat.lcm x.den.val.natAbs y.den.val.natAbs
    if (x.den.val = 0 ∧ y.den.val ≠ 0) ∨ (x.den.val ≠ 0 ∧ y.den.val = 0) then
      remainingGcdxArgument (remainingRationalGcdStageRun x y)
    else if remainingGcdxMagnitudeInexact t s x.num.val y.num.val then
      remainingGcdxInexact (remainingRationalGcdStageRun x y)
    else if ¬ remainingGcdxFits p gn then
      remainingGcdxOverflow (remainingRationalGcdStageRun x y)
    else if ¬ remainingGcdxFits p ld then
      remainingGcdxOverflow (remainingRationalGcdStageRun x y)
    else ∃ c, remainingRationalGcdStageRun x y = .ok c ∧
      Normalized c ∧ c.num.val = gn ∧ c.den.val = ld := by
  intro p gn ld
  by_cases hmix : (x.den.val = 0 ∧ y.den.val ≠ 0) ∨
      (x.den.val ≠ 0 ∧ y.den.val = 0)
  · rw [if_pos hmix]
    exact ⟨"gcd is not defined between infinite and finite numbers",
      if_pos hmix⟩
  · rw [if_neg hmix]
    have hnum := remainingNativeMixedGcdOutcome x.num y.num
    by_cases hmag : remainingGcdxMagnitudeInexact t s x.num.val y.num.val
    · rw [if_pos hmag] at hnum ⊢
      obtain ⟨message, he⟩ := hnum
      exact ⟨message, by simp only [remainingRationalGcdStageRun, if_neg hmix,
        he, Bind.bind, Except.bind]⟩
    · rw [if_neg hmag] at hnum ⊢
      by_cases hnfit : remainingGcdxFits p gn
      · rw [if_neg (by intro hn; exact hn hnfit)] at hnum ⊢
        obtain ⟨n, hncall, hn⟩ := hnum
        have hden := remainingNonnegativeLcm t s x.den y.den hx.1 hy.1
        by_cases hdfit : remainingGcdxFits p ld
        · rw [if_neg (by intro hd; exact hd hdfit)]
          obtain ⟨d, hdcall, hd⟩ := hden.1 hdfit
          refine ⟨unsafeRationalSameSource n d, ?_,
            remainingGcdRationalCanonical x y n d hx hy hn hd, hn, hd⟩
          simp only [remainingRationalGcdStageRun, if_neg hmix, hncall, hdcall,
            Bind.bind, Except.bind, Pure.pure, Except.pure]
        · rw [if_pos hdfit]
          obtain ⟨message, he⟩ := hden.2 hdfit
          exact ⟨message, by simp only [remainingRationalGcdStageRun, if_neg hmix,
            hncall, he, Bind.bind, Except.bind, Pure.pure, Except.pure]⟩
      · rw [if_pos hnfit] at hnum ⊢
        obtain ⟨message, he⟩ := hnum
        exact ⟨message, by simp only [remainingRationalGcdStageRun, if_neg hmix,
          he, Bind.bind, Except.bind]⟩

private def remainingRationalGcdxBody {t s : IntTy} (x : Rat t) (y : Rat s)
    (c : Rat (t.promote s)) : Jl (NativeRationalGcdxResult t s) :=
  if c.num.val = 0 then
    .ok (c, .direct (JInt.lit (t.promote s) 0) c.num)
  else if c.den.val = 0 then
    .ok (c, .direct
      (if x.den.val = 0 then JInt.lit (t.promote s) 1 else c.den)
      (if y.den.val = 0 then JInt.lit (t.promote s) 1 else c.den))
  else do
    let xi ← gcdxIdivNative x c
    let yi ← gcdxIdivNative y c
    let (_, a, b) ← JuliaLean.base.intfuncs.gcdxMixedBits xi yi
    pure (c, .computed a b)

private theorem remainingRationalGcdxProgramEquation {t s : IntTy}
    (x : Rat t) (y : Rat s) :
    gcdxRationalNative x y = (do
      let c ← remainingRationalGcdStageRun x y
      remainingRationalGcdxBody x y c) := by
  unfold gcdxRationalNative gcdxRationalSource
  rw [remainingRationalGcdStageEquation]
  apply congrArg (fun f : Rat (t.promote s) → Jl (NativeRationalGcdxResult t s) =>
    remainingRationalGcdStageRun x y >>= f)
  funext c
  by_cases hn : c.num.val = 0
  · simp [remainingRationalGcdxBody, jintOps, hn]
  · by_cases hd : c.den.val = 0
    · simp [remainingRationalGcdxBody, jintOps, JuliaLean.base.int.ifelse, hn, hd]
    · simp only [remainingRationalGcdxBody, if_neg hn, if_neg hd,
        jintOps, beq_iff_eq, hn, hd, ↓reduceIte]
      unfold gcdxIdivNative
      cases JuliaLean.base.div.divBitIntegerMixedMode x.num c.num .ToZero <;>
        simp only [Bind.bind, Except.bind]
      cases JuliaLean.base.div.divBitIntegerMixedMode c.den x.den .ToZero <;>
        simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      cases JuliaLean.base.div.divBitIntegerMixedMode y.num c.num .ToZero <;>
        simp only [Bind.bind, Except.bind]
      cases JuliaLean.base.div.divBitIntegerMixedMode c.den y.den .ToZero <;>
        rfl

private theorem remainingRationalGcdxOutcome {t s : IntTy}
    (x : Rat t) (y : Rat s) (hx : Normalized x) (hy : Normalized y) :
    remainingRationalGcdxAt x y (gcdxRationalNative x y) := by
  unfold remainingRationalGcdxAt
  intro p gn ld
  rw [remainingRationalGcdxProgramEquation]
  have hstage := remainingRationalGcdStageOutcome x y hx hy
  by_cases hmix : (x.den.val = 0 ∧ y.den.val ≠ 0) ∨
      (x.den.val ≠ 0 ∧ y.den.val = 0)
  · rw [if_pos hmix] at hstage ⊢
    obtain ⟨message, he⟩ := hstage
    exact ⟨message, by rw [he]; rfl⟩
  · rw [if_neg hmix] at hstage ⊢
    by_cases hmag : remainingGcdxMagnitudeInexact t s x.num.val y.num.val
    · rw [if_pos hmag] at hstage ⊢
      obtain ⟨message, he⟩ := hstage
      exact ⟨message, by rw [he]; rfl⟩
    · rw [if_neg hmag] at hstage ⊢
      by_cases hnfit : remainingGcdxFits p gn
      · rw [if_neg (by intro hn; exact hn hnfit)] at hstage ⊢
        by_cases hdfit : remainingGcdxFits p ld
        · rw [if_neg (by intro hd; exact hd hdfit)] at hstage ⊢
          obtain ⟨c, hcall, hc, hcn, hcd⟩ := hstage
          change c.num.val = gn at hcn
          change c.den.val = ld at hcd
          simp only [hcall, Bind.bind, Except.bind]
          by_cases hgn0 : gn = 0
          · rw [if_pos hgn0]
            have hz := remainingGcdZeroInputs x y hx hy hgn0
            have hld : ld = 1 := by
              simp only [ld, hz.2.2.1, hz.2.2.2, Int.natAbs_one, Nat.lcm_one_left] <;> rfl
            refine ⟨c, JInt.lit p 0, c.num, ?_, hc,
              hcn.trans hgn0, hcd.trans hld, ?_, hcn.trans hgn0⟩
            · simp only [remainingRationalGcdxBody, if_pos (hcn.trans hgn0)] <;> rfl
            · exact remainingModZeroLit p
          · rw [if_neg hgn0]
            by_cases hld0 : ld = 0
            · rw [if_pos hld0]
              have hz := remainingLcmZeroInputs x y hx hy hmix hld0
              have hgn1 : gn = 1 := hz.2.2
              refine ⟨c, JInt.lit p 1, JInt.lit p 1, ?_, hc,
                hcn.trans hgn1, hcd.trans hld0,
                remainingModOneLit p, remainingModOneLit p⟩
              have hn : c.num.val ≠ 0 := fun h => hgn0 (hcn.symm.trans h)
              simp only [remainingRationalGcdxBody, if_neg hn, if_pos (hcd.trans hld0),
                if_pos hz.1, if_pos hz.2.1] <;> rfl
            · rw [if_neg hld0]
              let tx := gcdxIdivResultTy t p
              let ty := gcdxIdivResultTy s p
              let r := tx.promote ty
              let ix := x.num.val.tdiv gn * ld.tdiv x.den.val
              let iy := y.num.val.tdiv gn * ld.tdiv y.den.val
              let wx := wrapInt tx ix
              let wy := wrapInt ty iy
              let integerGcd : Int := Nat.gcd wx.natAbs wy.natAbs
              have hcn0 : c.num.val ≠ 0 := by rw [hcn]; exact hgn0
              have hcd0 : c.den.val ≠ 0 := by rw [hcd]; exact hld0
              obtain ⟨hxd, hyd⟩ := remainingLcmNonzeroInputs x y hld0
              have hgnpos : 0 < gn := by
                have hnonnegative : 0 ≤ gn := Int.natCast_nonneg _
                omega
              have hxp := remainingIdivOutcome t p x c hx
              have hyp := remainingIdivOutcome s p y c hy
              unfold remainingIdivAt at hxp hyp
              rw [hcn, hcd] at hxp hyp
              have hfx : ¬ (gn = 0 ∨ (t.signed = true ∧ p.signed = true ∧
                  x.num.val = (JuliaLean.base.div.divMixedResultTy t p).min ∧ gn = -1)) := by
                intro h
                rcases h with h | h <;> omega
              have hfy : ¬ (gn = 0 ∨ (s.signed = true ∧ p.signed = true ∧
                  y.num.val = (JuliaLean.base.div.divMixedResultTy s p).min ∧ gn = -1)) := by
                intro h
                rcases h with h | h <;> omega
              rw [if_neg hfx, if_neg hxd] at hxp
              rw [if_neg hfy, if_neg hyd] at hyp
              obtain ⟨xi, hxcall, hxi⟩ := hxp
              obtain ⟨yi, hycall, hyi⟩ := hyp
              have hbody : remainingRationalGcdxBody x y c = (do
                  let (_, a, b) ← JuliaLean.base.intfuncs.gcdxMixedBits xi yi
                  pure (c, .computed a b)) := by
                simp only [remainingRationalGcdxBody, if_neg hcn0, if_neg hcd0, hxcall, hycall,
                  Bind.bind, Except.bind] <;> rfl
              rw [hbody]
              have hint := remainingNativeMixedGcdxOutcome xi yi
              dsimp only at hint
              rw [hxi, hyi] at hint
              by_cases hibad : remainingGcdxMagnitudeInexact tx ty wx wy
              · rw [if_pos hibad] at hint ⊢
                obtain ⟨message, he⟩ := hint
                exact ⟨message, by rw [he]; rfl⟩
              · rw [if_neg hibad] at hint ⊢
                by_cases hifit : remainingGcdxFits r integerGcd
                · rw [if_neg (by intro hn; exact hn hifit)] at hint ⊢
                  obtain ⟨d, a, b, he, hd, hb⟩ := hint
                  refine ⟨c, a, b, ?_, hc, hcn, hcd, ?_⟩
                  · rw [he]; rfl
                  · rw [hd] at hb
                    simpa only [Int.mul_comm, gcdxComputedCoefficientTy] using hb
                · have hfit' : ¬ remainingGcdxFits (gcdxComputedCoefficientTy t s) integerGcd := hifit
                  rw [if_pos hifit] at hint
                  rw [if_pos hfit']
                  obtain ⟨message, he⟩ := hint
                  exact ⟨message, by rw [he]; rfl⟩
        · rw [if_pos hdfit] at hstage ⊢
          obtain ⟨message, he⟩ := hstage
          exact ⟨message, by rw [he]; rfl⟩
      · rw [if_pos hnfit] at hstage ⊢
        obtain ⟨message, he⟩ := hstage
        exact ⟨message, by rw [he]; rfl⟩

end JuliaLean.Proofs.base.rational.RemainingPart2

namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.Promotion

private def remainingBinaryIndex (n d : Nat) : Nat :=
  if n * 2 ^ d.log2 < d * 2 ^ n.log2 then n.log2 else n.log2 + 1

private def remainingBinaryExponent (n d : Nat) : Int :=
  let e : Int := (n.log2 : Int) - d.log2
  let below := if e ≥ 0 then n < d * 2 ^ e.toNat
    else n * 2 ^ (-e).toNat < d
  if below then e - 1 else e

private theorem remainingBinaryBelow (n d : Nat) :
    (if (n.log2 : Int) - d.log2 ≥ 0 then
      n < d * 2 ^ ((n.log2 : Int) - d.log2).toNat
    else n * 2 ^ (-((n.log2 : Int) - d.log2)).toNat < d) ↔
      n * 2 ^ d.log2 < d * 2 ^ n.log2 := by
  by_cases he : (n.log2 : Int) - d.log2 ≥ 0
  · rw [if_pos he]
    have hp : 2 ^ n.log2 =
        2 ^ ((n.log2 : Int) - d.log2).toNat * 2 ^ d.log2 := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hp, ← Nat.mul_assoc]
    exact (Nat.mul_lt_mul_right (Nat.two_pow_pos d.log2)).symm
  · rw [if_neg he]
    have hp : 2 ^ d.log2 =
        2 ^ (-((n.log2 : Int) - d.log2)).toNat * 2 ^ n.log2 := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hp, ← Nat.mul_assoc]
    exact (Nat.mul_lt_mul_right (Nat.two_pow_pos n.log2)).symm

private theorem remainingBinaryExponentIndex (n d : Nat) :
    remainingBinaryExponent n d =
      (remainingBinaryIndex n d : Int) - (d.log2 + 1 : Nat) := by
  unfold remainingBinaryExponent remainingBinaryIndex
  dsimp only
  simp only [remainingBinaryBelow]
  split <;> omega

private theorem remainingBinaryInterval (n d : Nat) (hn : n ≠ 0) (hd : d ≠ 0) :
    d * 2 ^ remainingBinaryIndex n d ≤ n * 2 ^ (d.log2 + 1) ∧
      n * 2 ^ (d.log2 + 1) < d * 2 ^ (remainingBinaryIndex n d + 1) := by
  have hnlo := Nat.log2_self_le hn
  have hdlo := Nat.log2_self_le hd
  have hnhi : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have hdhi : d < 2 ^ (d.log2 + 1) := Nat.lt_log2_self
  unfold remainingBinaryIndex
  split
  · rename_i hbelow
    refine ⟨?_, ?_⟩
    · calc
        d * 2 ^ n.log2 ≤ 2 ^ (d.log2 + 1) * 2 ^ n.log2 :=
          Nat.mul_le_mul_right _ (Nat.le_of_lt hdhi)
        _ ≤ 2 ^ (d.log2 + 1) * n := Nat.mul_le_mul_left _ hnlo
        _ = n * 2 ^ (d.log2 + 1) := Nat.mul_comm _ _
    · have h := (Nat.mul_lt_mul_right (by decide : 0 < 2)).2 hbelow
      simpa only [Nat.pow_succ, Nat.mul_assoc] using h
  · rename_i hbelow
    refine ⟨?_, ?_⟩
    · have hle : d * 2 ^ n.log2 ≤ n * 2 ^ d.log2 := by omega
      have h := Nat.mul_le_mul_right 2 hle
      simpa only [Nat.pow_succ, Nat.mul_assoc] using h
    · calc
        n * 2 ^ (d.log2 + 1) < 2 ^ (n.log2 + 1) * 2 ^ (d.log2 + 1) :=
          (Nat.mul_lt_mul_right (Nat.two_pow_pos _)).2 hnhi
        _ = 2 ^ d.log2 * 2 ^ (n.log2 + 1 + 1) := by
          simp only [Nat.pow_succ]
          ac_rfl
        _ ≤ d * 2 ^ (n.log2 + 1 + 1) := Nat.mul_le_mul_right _ hdlo

private theorem remainingPowIntervalUnique (D M a b : Nat)
    (ha₁ : D * 2 ^ a ≤ M) (ha₂ : M < D * 2 ^ (a + 1))
    (hb₁ : D * 2 ^ b ≤ M) (hb₂ : M < D * 2 ^ (b + 1)) : a = b := by
  have hab : a ≤ b := by
    apply Classical.byContradiction
    intro h
    have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
      (show b + 1 ≤ a by omega)
    have hm := Nat.mul_le_mul_left D hp
    omega
  have hba : b ≤ a := by
    apply Classical.byContradiction
    intro h
    have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
      (show a + 1 ≤ b by omega)
    have hm := Nat.mul_le_mul_left D hp
    omega
  exact Nat.le_antisymm hab hba

private theorem remainingBinaryExponentRatio (n₁ d₁ n₂ d₂ : Nat)
    (hn₁ : n₁ ≠ 0) (hd₁ : d₁ ≠ 0) (hn₂ : n₂ ≠ 0) (hd₂ : d₂ ≠ 0)
    (hcross : n₁ * d₂ = n₂ * d₁) :
    remainingBinaryExponent n₁ d₁ = remainingBinaryExponent n₂ d₂ := by
  obtain ⟨h₁lo, h₁hi⟩ := remainingBinaryInterval n₁ d₁ hn₁ hd₁
  obtain ⟨h₂lo, h₂hi⟩ := remainingBinaryInterval n₂ d₂ hn₂ hd₂
  let k₁ := d₁.log2 + 1
  let k₂ := d₂.log2 + 1
  let j₁ := remainingBinaryIndex n₁ d₁
  let j₂ := remainingBinaryIndex n₂ d₂
  let D := d₁ * d₂
  let M := (n₁ * d₂) * 2 ^ (k₁ + k₂)
  have ha₁ : D * 2 ^ (j₁ + k₂) ≤ M := by
    have h := Nat.mul_le_mul_right (d₂ * 2 ^ k₂) h₁lo
    simpa only [D, M, j₁, k₁, Nat.pow_add, Nat.mul_assoc,
      Nat.mul_comm, Nat.mul_left_comm] using h
  have ha₂ : M < D * 2 ^ (j₁ + k₂ + 1) := by
    have h := (Nat.mul_lt_mul_right
      (Nat.mul_pos (Nat.pos_of_ne_zero hd₂) (Nat.two_pow_pos k₂))).2 h₁hi
    simpa only [D, M, j₁, k₁, Nat.pow_add, Nat.pow_succ,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  have hb₁ : D * 2 ^ (j₂ + k₁) ≤ M := by
    have h := Nat.mul_le_mul_right (d₁ * 2 ^ k₁) h₂lo
    have he : M = (n₂ * d₁) * 2 ^ (k₁ + k₂) := by
      change (n₁ * d₂) * 2 ^ (k₁ + k₂) = _
      rw [hcross]
    rw [he]
    simpa only [D, j₂, k₂, Nat.pow_add, Nat.mul_assoc,
      Nat.mul_comm, Nat.mul_left_comm] using h
  have hb₂ : M < D * 2 ^ (j₂ + k₁ + 1) := by
    have h := (Nat.mul_lt_mul_right
      (Nat.mul_pos (Nat.pos_of_ne_zero hd₁) (Nat.two_pow_pos k₁))).2 h₂hi
    have he : M = (n₂ * d₁) * 2 ^ (k₁ + k₂) := by
      change (n₁ * d₂) * 2 ^ (k₁ + k₂) = _
      rw [hcross]
    rw [he]
    simpa only [D, j₂, k₂, Nat.pow_add, Nat.pow_succ,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  have he := remainingPowIntervalUnique D M (j₁ + k₂) (j₂ + k₁)
    ha₁ ha₂ hb₁ hb₂
  rw [remainingBinaryExponentIndex, remainingBinaryExponentIndex]
  dsimp only [j₁, j₂, k₁, k₂] at he
  omega

private theorem remainingBinaryExponentScale (n d c : Nat)
    (hn : n ≠ 0) (hd : d ≠ 0) (hc : 0 < c) :
    remainingBinaryExponent (n * c) (d * c) = remainingBinaryExponent n d := by
  apply remainingBinaryExponentRatio
    _ _ _ _ (Nat.mul_ne_zero hn (Nat.ne_of_gt hc))
      (Nat.mul_ne_zero hd (Nat.ne_of_gt hc)) hn hd
  ac_rfl

private def remainingRoundedNatural (n d : Nat) : Nat :=
  let q := n / d
  let r := n % d
  if 2 * r > d || (2 * r == d && q % 2 == 1) then q + 1 else q

private theorem remainingRoundedNaturalScale (n d c : Nat) (hc : 0 < c) :
    remainingRoundedNatural (n * c) (d * c) = remainingRoundedNatural n d := by
  simp only [remainingRoundedNatural, Nat.mul_div_mul_right _ _ hc,
    Nat.mul_mod_mul_right, ← Nat.mul_assoc, Nat.mul_lt_mul_right hc,
    Bool.beq_eq_decide_eq, Nat.mul_right_cancel_iff hc]

private def remainingRoundBody {α : Type} (nan : α)
    (inf zero : Bool → α) (pack : Bool → Nat → Int → α)
    (emax bias sb : Nat) (n : Int) (d : Nat) (z : Bool) : α :=
  if d == 0 then if n == 0 then nan else inf (decide (n < 0))
  else if n == 0 then zero z
  else
    let negative := decide (n < 0)
    let a := n.natAbs
    let e := remainingBinaryExponent a d
    if e ≥ (emax : Int) - bias then inf negative
    else if e < -((bias : Int) + sb) - 1 then zero negative
    else
      let k := max (e - sb) (1 - (bias : Int) - sb)
      let scaled := if k ≥ 0 then (a, d * 2 ^ k.toNat)
        else (a * 2 ^ (-k).toNat, d)
      pack negative (remainingRoundedNatural scaled.1 scaled.2) k

private theorem remainingRoundBodyScale {α : Type} (nan : α)
    (inf zero : Bool → α) (pack : Bool → Nat → Int → α)
    (emax bias sb : Nat) (n : Int) (d c : Nat) (z : Bool) (hc : 0 < c) :
    remainingRoundBody nan inf zero pack emax bias sb (n * (c : Int)) (d * c) z =
      remainingRoundBody nan inf zero pack emax bias sb n d z := by
  have hcI : 0 < (c : Int) := by omega
  have hzI : (c : Int) ≠ 0 := by omega
  have hsign : decide (n * (c : Int) < 0) = decide (n < 0) := by
    by_cases hn : n < 0
    · rw [decide_eq_true hn,
        decide_eq_true (Int.mul_neg_of_neg_of_pos hn hcI)]
    · rw [decide_eq_false hn,
        decide_eq_false (show ¬ n * (c : Int) < 0 from
          Int.not_lt.mpr (Int.mul_nonneg (by omega) (by omega)))]
  by_cases hd : d = 0
  · subst d
    by_cases hn : n = 0
    · subst n
      simp only [remainingRoundBody, Nat.zero_mul, Int.zero_mul,
        beq_self_eq_true, ↓reduceIte]
    · have hnc : n * (c : Int) ≠ 0 := Int.mul_ne_zero hn hzI
      simp only [remainingRoundBody, Nat.zero_mul, beq_iff_eq,
        hn, hnc, ↓reduceIte, hsign]
  · have hdc : d * c ≠ 0 := Nat.mul_ne_zero hd (Nat.ne_of_gt hc)
    by_cases hn : n = 0
    · subst n
      simp only [remainingRoundBody, Int.zero_mul, beq_iff_eq,
        hd, hdc, ↓reduceIte]
    · have hnc : n * (c : Int) ≠ 0 := Int.mul_ne_zero hn hzI
      have hna : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
      simp only [remainingRoundBody, beq_iff_eq, hd, hdc, hn, hnc,
        ↓reduceIte, hsign, Int.natAbs_mul, Int.natAbs_natCast]
      rw [remainingBinaryExponentScale _ _ _ hna hd hc]
      split
      · rfl
      · split
        · rfl
        · generalize max (remainingBinaryExponent n.natAbs d - sb)
            (1 - (bias : Int) - sb) = k
          by_cases hk : k ≥ 0
          · simp only [hk, ↓reduceIte]
            rw [Nat.mul_right_comm d c, remainingRoundedNaturalScale _ _ _ hc]
          · simp only [hk, ↓reduceIte]
            rw [Nat.mul_right_comm n.natAbs c,
              remainingRoundedNaturalScale _ _ _ hc]

private theorem remainingRoundRatBody {f : Fmt} :
    ∃ (nan : Fl f) (inf zero : Bool → Fl f) (pack : Bool → Nat → Int → Fl f),
      ∀ (n : Int) (d : Nat) (z : Bool),
        Fl.roundRat (f := f) n d z =
          remainingRoundBody nan inf zero pack f.emax f.bias f.sb n d z := by
  exact ⟨_, _, _, _, fun _ _ _ => rfl⟩

private theorem remainingRoundRatScale {f : Fmt}
    (n : Int) (d c : Nat) (z : Bool) (hc : 0 < c) :
    Fl.roundRat (f := f) (n * (c : Int)) (d * c) z = Fl.roundRat n d z := by
  obtain ⟨nan, inf, zero, pack, heq⟩ := remainingRoundRatBody (f := f)
  rw [heq, heq]
  exact remainingRoundBodyScale nan inf zero pack f.emax f.bias f.sb n d c z hc

private theorem remainingRoundRatRatio {f : Fmt}
    (n₁ n₂ : Int) (d₁ d₂ : Nat) (z : Bool)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hcross : n₁ * (d₂ : Int) = n₂ * (d₁ : Int)) :
    Fl.roundRat (f := f) n₁ d₁ z = Fl.roundRat n₂ d₂ z := by
  calc
    Fl.roundRat (f := f) n₁ d₁ z =
        Fl.roundRat (n₁ * (d₂ : Int)) (d₁ * d₂) z :=
      (remainingRoundRatScale n₁ d₁ d₂ z hd₂).symm
    _ = Fl.roundRat (n₂ * (d₁ : Int)) (d₂ * d₁) z := by
      rw [hcross, Nat.mul_comm d₁ d₂]
    _ = Fl.roundRat n₂ d₂ z := remainingRoundRatScale n₂ d₂ d₁ z hd₁

end JuliaLean.Proofs.base.rational.RemainingPart2

namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.Promotion

private def remainingFloatEncode (f : Fmt) (s : Bool) (B r : Nat) : Fl f :=
  Fl.ofBits ((if s then 2 ^ (f.eb + f.sb) else 0) + (B * 2 ^ f.sb + r))

private theorem remainingFloatEncodeParts (f : Fmt) (s : Bool) (B r : Nat)
    (hB : B < 2 ^ f.eb) (hr : r < 2 ^ f.sb) :
    (remainingFloatEncode f s B r).signbit = s ∧
    (remainingFloatEncode f s B r).expField = B ∧
    (remainingFloatEncode f s B r).frac = r ∧
    (remainingFloatEncode f s B r).magnitude = B * 2 ^ f.sb + r := by
  have hP := Nat.two_pow_pos f.sb
  have hM : B * 2 ^ f.sb + r < 2 ^ (f.eb + f.sb) := by
    rw [Nat.pow_add]
    have hb := Nat.mul_le_mul_right (2 ^ f.sb) hB
    rw [Nat.succ_mul] at hb
    omega
  have hW : 2 ^ (1 + f.eb + f.sb) = 2 * 2 ^ (f.eb + f.sb) := by
    rw [show 1 + f.eb + f.sb = f.eb + f.sb + 1 by omega,
      Nat.pow_succ, Nat.mul_comm]
  have ht : (remainingFloatEncode f s B r).toBits =
      (if s then 2 ^ (f.eb + f.sb) else 0) + (B * 2 ^ f.sb + r) := by
    change _ % 2 ^ (1 + f.eb + f.sb) = _
    apply Nat.mod_eq_of_lt
    rw [hW]
    cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.zero_add] <;>
      omega
  have hs : (remainingFloatEncode f s B r).signbit = s := by
    change decide ((remainingFloatEncode f s B r).toBits ≥ 2 ^ (f.eb + f.sb)) = s
    rw [ht]
    cases s
    · simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
      exact decide_eq_false (by omega)
    · simp only [ite_true]
      exact decide_eq_true (by omega)
  have hm : (remainingFloatEncode f s B r).magnitude = B * 2 ^ f.sb + r := by
    change (remainingFloatEncode f s B r).toBits % 2 ^ (f.eb + f.sb) = _
    rw [ht]
    cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.zero_add,
      Nat.add_mod, Nat.mod_self, Nat.mod_eq_of_lt hM, Nat.zero_add]
  refine ⟨hs, ?_, ?_, hm⟩
  · rw [Fl.expField_eq, hm, Nat.add_comm, Nat.add_mul_div_right _ _ hP,
      Nat.div_eq_of_lt hr, Nat.zero_add]
  · change (remainingFloatEncode f s B r).toBits % 2 ^ f.sb = r
    rw [ht, Nat.pow_add]
    cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.zero_add,
      Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt hr, Nat.zero_add]

private theorem remainingRoundRatNonzeroSign {f : Fmt} (n : Int) (d : Nat)
    (z : Bool) (hn : n ≠ 0) :
    Fl.roundRat (f := f) n d z = Fl.roundRat n d false := by
  simp only [Fl.roundRat, beq_eq_false_iff_ne.mpr hn,
    Bool.false_eq_true, ite_false]

private theorem remainingFloatOfIntExact (n : Int) (hnsmall : n.natAbs ≤ 2 ^ 31) :
    (Fl.ofInt n : JuliaLean.base.float.FV .f64).isfinite = true ∧
      (Fl.ofInt n : JuliaLean.base.float.FV .f64).toRat.1 =
        n * ((Fl.ofInt n : JuliaLean.base.float.FV .f64).toRat.2 : Int) := by
  by_cases hn : n = 0
  · subst n
    refine ⟨rfl, ?_⟩
    change (0 : Int) = 0 * _
    simp only [Int.zero_mul]
  · let m := n.natAbs
    let L := m.log2
    let f : Fmt := ⟨7, L + 1⟩
    let B := 63 + L
    let r := 2 * m - 2 ^ (L + 1)
    let s := decide (n < 0)
    let x : Fl f := remainingFloatEncode f s B r
    have hm : m ≠ 0 := Int.natAbs_ne_zero.mpr hn
    have hL : L ≤ 31 := by
      have hp : 2 ^ 31 < (2 : Nat) ^ 32 :=
        Nat.pow_lt_pow_right (by decide) (by decide)
      have h := (Nat.log2_lt hm).2 (Nat.lt_of_le_of_lt hnsmall hp)
      exact Nat.le_of_lt_succ h
    have hlo : 2 ^ (L + 1) ≤ 2 * m := by
      have h := Nat.mul_le_mul_left 2 (Nat.log2_self_le hm)
      simpa only [Nat.pow_succ, Nat.mul_comm, L] using h
    have hhi : 2 * m < 2 * 2 ^ (L + 1) :=
      (Nat.mul_lt_mul_left (by decide : 0 < 2)).2 Nat.lt_log2_self
    have hr : r < 2 ^ f.sb := by change 2 * m - 2 ^ (L + 1) < 2 ^ (L + 1); omega
    have hB : B < 2 ^ f.eb := by change 63 + L < 128; omega
    obtain ⟨hs, he, hf, _⟩ := remainingFloatEncodeParts f s B r hB hr
    change x.signbit = s at hs
    change x.expField = B at he
    change x.frac = r at hf
    have hfin : x.isfinite = true := by
      change (x.expField != 127) = true
      rw [he]
      exact bne_iff_ne.mpr (by dsimp only [B]; omega)
    have hnan : x.isnan = false := by
      change ((x.expField == 127) && (x.frac != 0)) = false
      rw [he, beq_eq_false_iff_ne.mpr (show B ≠ 127 by dsimp only [B]; omega)]
      rfl
    have hinf : x.isinf = false := by
      change ((x.expField == 127) && (x.frac == 0)) = false
      rw [he, beq_eq_false_iff_ne.mpr (show B ≠ 127 by dsimp only [B]; omega)]
      rfl
    have hB0 : B ≠ 0 := by dsimp only [B]; omega
    have hsig : r + 2 ^ f.sb = 2 * m := by
      change 2 * m - 2 ^ (L + 1) + 2 ^ (L + 1) = 2 * m
      exact Nat.sub_add_cancel hlo
    have hpower : (B : Int) - f.bias - f.sb = -1 := by
      change ((63 + L : Nat) : Int) - 63 - (L + 1 : Nat) = -1
      omega
    have hrat : x.toRat = (2 * n, 2) := by
      unfold Fl.toRat
      rw [hfin, he, hf, hs]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, beq_iff_eq,
        hB0, hpower, hsig]
      change (if s then -((2 * m : Nat) : Int) else ((2 * m : Nat) : Int), 2) = _
      refine Prod.ext ?_ rfl
      by_cases hneg : n < 0
      · have ha : (m : Int) = -n := Int.ofNat_natAbs_of_nonpos (by omega)
        simp only [s, hneg, decide_true, ite_true, Int.natCast_mul, Int.cast_ofNat_Int]
        rw [ha]
        omega
      · have ha : (m : Int) = n := Int.natAbs_of_nonneg (by omega)
        simp only [s, hneg, decide_false, Bool.false_eq_true, ite_false,
          Int.natCast_mul, Int.cast_ofNat_Int]
        rw [ha]
    have hne : (JuliaLean.base.float.FTy.f64.fmt == f) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro h
      have hb := congrArg (fun a : Fmt => a.eb) h
      change (11 : Nat) = 7 at hb
      omega
    have hwiden := Fl.convert_widen_key (f := f)
      (g := JuliaLean.base.float.FTy.f64.fmt)
      (by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rfl
        · rfl
        · change (1 : Nat) ≤ 63
          decide
        · change 1 ≤ L + 1
          omega
        · change L + 1 ≤ 63
          omega)
      (JuliaLean.Proofs.base.float.good_fty .f64) hne
      (by change L + 1 ≤ 52; omega)
      (by change 63 + (L + 1) ≤ 1023; omega) x
    have hconvert : (Fl.convert x : JuliaLean.base.float.FV .f64) = Fl.ofInt n := by
      simp only [Fl.convert, hne, hnan, hinf, Bool.false_eq_true, ite_false, hrat]
      have hscale := remainingRoundRatScale (f := JuliaLean.base.float.FTy.f64.fmt)
        n 1 2 x.signbit (by decide)
      change Fl.roundRat (n * (2 : Int)) 2 x.signbit = _ at hscale
      rw [Int.mul_comm n 2] at hscale
      rw [hscale, remainingRoundRatNonzeroSign n 1 x.signbit hn]
      rfl
    have hvalue := (hwiden.2.2.2.2 hfin).2
    rw [hconvert, hrat] at hvalue
    refine ⟨by rw [← hconvert]; exact hwiden.2.2.1.trans hfin, ?_⟩
    change (Fl.ofInt n : JuliaLean.base.float.FV .f64).toRat.1 * 2 =
      (2 * n) * ((Fl.ofInt n : JuliaLean.base.float.FV .f64).toRat.2 : Int) at hvalue
    rw [Int.mul_assoc] at hvalue
    omega

end JuliaLean.Proofs.base.rational.RemainingPart2

namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.Promotion

private theorem remainingFiniteFlags {f : Fmt} (x : Fl f) (hx : x.isfinite = true) :
    x.isnan = false ∧ x.isinf = false := by
  have he : x.expField ≠ f.emax := by simpa only [Fl.isfinite, bne_iff_ne] using hx
  simp only [Fl.isnan, Fl.isinf, beq_eq_false_iff_ne.mpr he, Bool.false_and, and_self]

private theorem remainingFiniteDenPositive {f : Fmt} (x : Fl f)
    (hx : x.isfinite = true) : 0 < x.toRat.2 := by
  simp only [Fl.toRat, hx, Bool.not_true, Bool.false_eq_true, ite_false]
  split <;> split
  all_goals first | exact Nat.zero_lt_one | exact Nat.two_pow_pos _

private theorem remainingFloatFracMagnitude {f : Fmt} (x : Fl f) :
    x.frac = x.magnitude % 2 ^ f.sb := by
  have hd : 2 ^ f.sb ∣ 2 ^ (f.eb + f.sb) := by
    refine ⟨2 ^ f.eb, ?_⟩
    rw [Nat.pow_add, Nat.mul_comm]
  exact (Nat.mod_mod_of_dvd x.toBits hd).symm

private theorem remainingFiniteZeroNumerator {f : Fmt} (x : Fl f)
    (hx : x.isfinite = true) (hz : x.iszero = true) : x.toRat.1 = 0 := by
  have hm : x.magnitude = 0 := by simpa only [Fl.iszero, beq_iff_eq] using hz
  have he : x.expField = 0 := by rw [Fl.expField_eq, hm, Nat.zero_div]
  have hr : x.frac = 0 := by rw [remainingFloatFracMagnitude, hm, Nat.zero_mod]
  simp only [Fl.toRat, hx, Bool.not_true, Bool.false_eq_true, ite_false, he, hr,
    beq_self_eq_true, ite_true, Nat.zero_add, Int.natCast_zero, Int.neg_zero,
    ite_self, Int.zero_mul]
  all_goals (split <;> rfl)

private theorem remainingFiniteSignBounds {f : Fmt} (x : Fl f)
    (hx : x.isfinite = true) :
    (x.signbit = false → 0 ≤ x.toRat.1) ∧
      (x.signbit = true → x.toRat.1 ≤ 0) := by
  constructor
  · intro hs
    simp only [Fl.toRat, hx, Bool.not_true, Bool.false_eq_true, ite_false, hs]
    split <;> split
    all_goals first
      | exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      | exact Int.natCast_nonneg _
  · intro hs
    simp only [Fl.toRat, hx, Bool.not_true, Bool.false_eq_true, ite_false, hs, ite_true]
    have hn (n : Nat) : -(n : Int) ≤ 0 := by omega
    split <;> split
    all_goals first
      | exact Int.mul_nonpos_of_nonpos_of_nonneg (hn _) (Int.natCast_nonneg _)
      | exact hn _

private theorem remainingFiniteExactSign {f : Fmt} (x : Fl f) (n : Int)
    (hx : x.isfinite = true) (hv : x.toRat.1 = n * (x.toRat.2 : Int))
    (hn : n ≠ 0) : x.signbit = decide (n < 0) := by
  have hd : 0 < (x.toRat.2 : Int) := by
    have h := remainingFiniteDenPositive x hx
    omega
  have hs := remainingFiniteSignBounds x hx
  cases he : x.signbit
  · have h0 := hs.1 he
    have hn0 : ¬ n < 0 := by
      intro hnneg
      have hneg := Int.mul_neg_of_neg_of_pos hnneg hd
      omega
    exact (decide_eq_false hn0).symm
  · have h0 := hs.2 he
    have hnneg : n < 0 := by
      apply Classical.byContradiction
      intro h
      have hpos := Int.mul_pos (show 0 < n by omega) hd
      omega
    exact (decide_eq_true hnneg).symm

private theorem remainingFloatOfIntSign (n : Int) (hn : n.natAbs ≤ 2 ^ 31) :
    (Fl.ofInt n : JuliaLean.base.float.FV .f64).signbit = decide (n < 0) := by
  by_cases hz : n = 0
  · subst n
    rfl
  · have h := remainingFloatOfIntExact n hn
    exact remainingFiniteExactSign _ n h.1 h.2 hz

private def remainingFloatDivisionBody {f : Fmt} (quiet : Fl f → Fl f)
    (invalid : Fl f) (zero : Bool → Fl f) (x y : Fl f) : Fl f :=
  let neg := x.signbit != y.signbit
  if x.isnan then quiet x else if y.isnan then quiet y
  else if (x.isinf && y.isinf) || (x.iszero && y.iszero) then invalid
  else if x.isinf then Fl.inf neg else if y.isinf then zero neg
  else if y.iszero then Fl.inf neg
  else
    Fl.roundRat
      (if y.toRat.1 < 0 then -(x.toRat.1 * (y.toRat.2 : Int))
        else x.toRat.1 * (y.toRat.2 : Int))
      (x.toRat.2 * y.toRat.1.natAbs) neg

private theorem remainingNativeFloatDivisionBody :
    ∃ (quiet : JuliaLean.base.float.FV .f64 → JuliaLean.base.float.FV .f64)
      (invalid : JuliaLean.base.float.FV .f64)
      (zero : Bool → JuliaLean.base.float.FV .f64),
      ∀ x y : JuliaLean.base.float.FV .f64,
        JuliaLean.base.float.div_IEEEFloat x y =
          remainingFloatDivisionBody quiet invalid zero x y := by
  exact ⟨_, _, _, fun _ _ => rfl⟩

private theorem remainingNativeFloatDivisionFinite
    (x y : JuliaLean.base.float.FV .f64)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : y.iszero = false) :
    JuliaLean.base.float.div_IEEEFloat x y =
      Fl.roundRat
        (if y.toRat.1 < 0 then -(x.toRat.1 * (y.toRat.2 : Int))
          else x.toRat.1 * (y.toRat.2 : Int))
        (x.toRat.2 * y.toRat.1.natAbs) (x.signbit != y.signbit) := by
  obtain ⟨quiet, invalid, zero, heq⟩ := remainingNativeFloatDivisionBody
  obtain ⟨hxn, hxi⟩ := remainingFiniteFlags x hx
  obtain ⟨hyn, hyi⟩ := remainingFiniteFlags y hy
  rw [heq]
  simp only [remainingFloatDivisionBody, hxn, hxi, hyn, hyi, hz,
    Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false]

private theorem remainingNativeFloatDivisionZero
    (x y : JuliaLean.base.float.FV .f64)
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hxz : x.iszero = false) (hyz : y.iszero = true) :
    JuliaLean.base.float.div_IEEEFloat x y = Fl.inf (x.signbit != y.signbit) := by
  obtain ⟨quiet, invalid, zero, heq⟩ := remainingNativeFloatDivisionBody
  obtain ⟨hxn, hxi⟩ := remainingFiniteFlags x hx
  obtain ⟨hyn, hyi⟩ := remainingFiniteFlags y hy
  rw [heq]
  simp only [remainingFloatDivisionBody, hxn, hxi, hyn, hyi, hxz, hyz,
    Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true,
    ite_false, ite_true]

private theorem remainingExactFloatNonzero {f : Fmt} (x : Fl f) (n : Int)
    (hx : x.isfinite = true) (hv : x.toRat.1 = n * (x.toRat.2 : Int))
    (hn : n ≠ 0) : x.iszero = false := by
  cases hz : x.iszero
  · rfl
  · have hnum := remainingFiniteZeroNumerator x hx hz
    have hd := remainingFiniteDenPositive x hx
    have hp : n * (x.toRat.2 : Int) ≠ 0 :=
      Int.mul_ne_zero hn (by omega)
    exact False.elim (hp (hv.symm.trans hnum))

private theorem remainingExactFloatDivision
    (x y : JuliaLean.base.float.FV .f64) (a b : Int)
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hxa : x.toRat.1 = a * (x.toRat.2 : Int))
    (hyb : y.toRat.1 = b * (y.toRat.2 : Int))
    (hxs : x.signbit = decide (a < 0)) (hys : y.signbit = decide (b < 0))
    (hb : b ≠ 0) :
    JuliaLean.base.float.div_IEEEFloat x y =
      Fl.roundRat (if b < 0 then -a else a) b.natAbs
        (decide (a < 0) != decide (b < 0)) := by
  have hyz := remainingExactFloatNonzero y b hy hyb hb
  have hxd := remainingFiniteDenPositive x hx
  have hyd := remainingFiniteDenPositive y hy
  have hydI : 0 < (y.toRat.2 : Int) := by omega
  have hneg : y.toRat.1 < 0 ↔ b < 0 := by
    rw [hyb]
    simpa only [Int.zero_mul] using
      (Int.mul_lt_mul_right (b := b) (c := 0) hydI)
  rw [remainingNativeFloatDivisionFinite x y hx hy hyz]
  simp only [hxa, hyb, hxs, hys, Int.natAbs_mul, Int.natAbs_natCast]
  have hsign : b * (y.toRat.2 : Int) < 0 ↔ b < 0 := by
    simpa only [hyb] using hneg
  simp only [hsign]
  have hden : x.toRat.2 * (b.natAbs * y.toRat.2) =
      b.natAbs * (x.toRat.2 * y.toRat.2) := by ac_rfl
  have hnum : (if b < 0 then -((a * (x.toRat.2 : Int)) * (y.toRat.2 : Int))
      else (a * (x.toRat.2 : Int)) * (y.toRat.2 : Int)) =
      (if b < 0 then -a else a) * ((x.toRat.2 * y.toRat.2 : Nat) : Int) := by
    split <;> simp only [Int.natCast_mul, Int.mul_assoc, Int.neg_mul]
  rw [hden, hnum]
  exact remainingRoundRatScale _ _ _ _ (Nat.mul_pos hxd hyd)

end JuliaLean.Proofs.base.rational.RemainingPart2

namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.Promotion

private def remainingZero64 (s : Bool) : JuliaLean.base.float.FV .f64 :=
  Fl.ofBits (if s then 2 ^ 63 else 0)

private def remainingPack64 (s : Bool) (q : Nat) (k : Int) : JuliaLean.base.float.FV .f64 :=
  if q == 0 then remainingZero64 s
  else
    let carry := q ≥ 2 ^ 53
    let m := if carry then q / 2 else q
    let p := if carry then k + 1 else k
    let e := p + 1023 + 52
    if e ≥ 2047 then Fl.inf s
    else
      let mag := if m < 2 ^ 52 then m else e.toNat * 2 ^ 52 + (m - 2 ^ 52)
      Fl.ofBits ((if s then 2 ^ 63 else 0) + mag)

private theorem remainingRoundRat64Body :
    ∃ nan : JuliaLean.base.float.FV .f64,
      ∀ n d z, (Fl.roundRat n d z : JuliaLean.base.float.FV .f64) =
        remainingRoundBody nan (fun s => Fl.inf s) remainingZero64 remainingPack64 2047 1023 52 n d z := by
  exact ⟨Fl.nan, fun _ _ _ => rfl⟩

private theorem remainingBinaryExponentOne (n : Nat) (hn : n ≠ 0) :
    remainingBinaryExponent n 1 = (n.log2 : Int) := by
  unfold remainingBinaryExponent
  have he : (n.log2 : Int) ≥ 0 := Int.natCast_nonneg _
  have hlo : ¬ n < 2 ^ n.log2 := Nat.not_lt.mpr (Nat.log2_self_le hn)
  have hlog : (1 : Nat).log2 = 0 := rfl
  simp only [hlog, Int.natCast_zero, Int.sub_zero, he, ite_true,
    Int.toNat_natCast, Nat.one_mul, hlo, ite_false]

private theorem remainingRoundedNaturalOne (n : Nat) : remainingRoundedNatural n 1 = n := by
  unfold remainingRoundedNatural
  simp [Nat.mod_one, Nat.div_one]

private theorem remainingFloatSignificandBounds (n : Nat) (hn : n ≠ 0)
    (hlog : n.log2 ≤ 52) :
    2 ^ 52 ≤ n * 2 ^ (52 - n.log2) ∧ n * 2 ^ (52 - n.log2) < 2 ^ 53 := by
  constructor
  · calc
      2 ^ 52 = 2 ^ n.log2 * 2 ^ (52 - n.log2) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hlog]
      _ ≤ n * 2 ^ (52 - n.log2) := Nat.mul_le_mul_right _ (Nat.log2_self_le hn)
  · calc
      n * 2 ^ (52 - n.log2) < 2 ^ (n.log2 + 1) * 2 ^ (52 - n.log2) :=
        (Nat.mul_lt_mul_right (Nat.two_pow_pos _)).2 Nat.lt_log2_self
      _ = 2 ^ 53 := by rw [← Nat.pow_add]; congr 1; omega

private theorem remainingFloatOfIntLayout (n : Int) (hn : n ≠ 0)
    (hnsmall : n.natAbs ≤ 2 ^ 31) :
    (Fl.ofInt n : JuliaLean.base.float.FV .f64) =
      remainingFloatEncode JuliaLean.base.float.FTy.f64.fmt (decide (n < 0))
        (n.natAbs.log2 + 1023)
        (n.natAbs * 2 ^ (52 - n.natAbs.log2) - 2 ^ 52) := by
  have ha : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have hL : n.natAbs.log2 ≤ 31 := by
    have hp : 2 ^ 31 < (2 : Nat) ^ 32 := Nat.pow_lt_pow_right (by decide) (by decide)
    have h := (Nat.log2_lt ha).2 (Nat.lt_of_le_of_lt hnsmall hp)
    exact Nat.le_of_lt_succ h
  have hq := remainingFloatSignificandBounds n.natAbs ha (by omega)
  obtain ⟨nan, heq⟩ := remainingRoundRat64Body
  change (Fl.roundRat n 1 false : JuliaLean.base.float.FV .f64) = _
  rw [heq]
  unfold remainingRoundBody
  simp only [beq_iff_eq, show ¬ (1 : Nat) = 0 by decide, hn, ite_false]
  rw [remainingBinaryExponentOne n.natAbs ha]
  simp only [Int.cast_ofNat_Int]
  have hover : ¬ (n.natAbs.log2 : Int) ≥ 2047 - 1023 := by omega
  have hunder : ¬ (n.natAbs.log2 : Int) < -((1023 : Int) + 52) - 1 := by omega
  have hk : max ((n.natAbs.log2 : Int) - 52) (1 - (1023 : Int) - 52) =
      (n.natAbs.log2 : Int) - 52 := by omega
  have hkneg : ¬ (n.natAbs.log2 : Int) - 52 ≥ 0 := by omega
  have hkpow : (-((n.natAbs.log2 : Int) - 52)).toNat = 52 - n.natAbs.log2 := by omega
  rw [if_neg hover, if_neg hunder, hk, if_neg hkneg]
  simp only [hkpow, remainingRoundedNaturalOne]
  have hq0 : n.natAbs * 2 ^ (52 - n.natAbs.log2) ≠ 0 := by
    have hp := Nat.two_pow_pos 52
    omega
  have hcarry : ¬ n.natAbs * 2 ^ (52 - n.natAbs.log2) ≥ 2 ^ 53 := by omega
  have hmag : ¬ n.natAbs * 2 ^ (52 - n.natAbs.log2) < 2 ^ 52 := by omega
  have he : ¬ (n.natAbs.log2 : Int) - 52 + 1023 + 52 ≥ 2047 := by omega
  have heNat : ((n.natAbs.log2 : Int) - 52 + 1023 + 52).toNat =
      n.natAbs.log2 + 1023 := by omega
  simp only [remainingPack64, beq_iff_eq, hq0, hcarry, hmag, he,
    ite_false, heNat]
  rfl

private theorem remainingFloatEncodeBits (f : Fmt) (s : Bool) (B r : Nat)
    (hB : B < 2 ^ f.eb) (hr : r < 2 ^ f.sb) :
    (remainingFloatEncode f s B r).toBits =
      (if s then 2 ^ (f.eb + f.sb) else 0) + (B * 2 ^ f.sb + r) := by
  have hM : B * 2 ^ f.sb + r < 2 ^ (f.eb + f.sb) := by
    rw [Nat.pow_add]
    have hb := Nat.mul_le_mul_right (2 ^ f.sb) hB
    rw [Nat.succ_mul] at hb
    omega
  have hW : 2 ^ (1 + f.eb + f.sb) = 2 * 2 ^ (f.eb + f.sb) := by
    rw [show 1 + f.eb + f.sb = f.eb + f.sb + 1 by omega,
      Nat.pow_succ, Nat.mul_comm]
  change _ % 2 ^ (1 + f.eb + f.sb) = _
  apply Nat.mod_eq_of_lt
  rw [hW]
  cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.zero_add] <;> omega

private theorem remainingFloatRestoreSign (z : Int) (hz : z.natAbs ≤ 2 ^ 31) :
    (Fl.ofBits ((if z < 0 then 2 ^ 63 else 0) +
      (Fl.ofInt (z.natAbs : Int) : JuliaLean.base.float.FV .f64).toBits) :
        JuliaLean.base.float.FV .f64) = Fl.ofInt z := by
  by_cases hzero : z = 0
  · subst z
    simp only [Int.lt_irrefl, ite_false, Int.natAbs_zero, Int.natCast_zero, Nat.zero_add]
    rfl
  · have hm : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hzero
    have hcast : (z.natAbs : Int) ≠ 0 := by omega
    have hcastSmall : (z.natAbs : Int).natAbs ≤ 2 ^ 31 := by
      simpa only [Int.natAbs_natCast] using hz
    rw [remainingFloatOfIntLayout _ hcast hcastSmall,
      remainingFloatOfIntLayout z hzero hz]
    simp only [Int.natAbs_natCast, show ¬ (z.natAbs : Int) < 0 from
      Int.not_lt.mpr (Int.natCast_nonneg _), decide_false]
    have hL : z.natAbs.log2 ≤ 31 := by
      have hp : 2 ^ 31 < (2 : Nat) ^ 32 := Nat.pow_lt_pow_right (by decide) (by decide)
      exact Nat.le_of_lt_succ ((Nat.log2_lt hm).2 (Nat.lt_of_le_of_lt hz hp))
    have hq := remainingFloatSignificandBounds z.natAbs hm (by omega)
    have hB : z.natAbs.log2 + 1023 <
        2 ^ JuliaLean.base.float.FTy.f64.fmt.eb := by change _ < 2048; omega
    have hr : z.natAbs * 2 ^ (52 - z.natAbs.log2) - 2 ^ 52 <
        2 ^ JuliaLean.base.float.FTy.f64.fmt.sb := by
      change _ < 2 ^ 52
      have hp : (2 : Nat) ^ 53 = 2 ^ 52 + 2 ^ 52 := by
        rw [Nat.pow_succ] <;> omega
      omega
    rw [remainingFloatEncodeBits _ false _ _ hB hr]
    simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
    change Fl.ofBits ((if z < 0 then 2 ^ 63 else 0) + _) =
      Fl.ofBits ((if decide (z < 0) then 2 ^ 63 else 0) + _)
    simp only [decide_eq_true_eq]

end JuliaLean.Proofs.base.rational.RemainingPart2

namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.Promotion

private def remainingFloatSub64
    (x y : JuliaLean.base.float.FV .f64) : JuliaLean.base.float.FV .f64 :=
  if x.isnan then Fl.ofBits (Nat.lor x.toBits (2 ^ 51))
  else if y.isnan then Fl.ofBits (Nat.lor y.toBits (2 ^ 51))
  else JuliaLean.base.float.add_float x y.neg

private def remainingFloatAdditionBody {f : Fmt}
    (quiet : Fl f → Fl f) (invalid : Fl f) (x y : Fl f) : Fl f :=
  if x.isnan then quiet x else if y.isnan then quiet y
  else if x.isinf then
    (if y.isinf && x.signbit != y.signbit then invalid else x)
  else if y.isinf then y
  else Fl.roundRat
    (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int))
    (x.toRat.2 * y.toRat.2) (x.signbit && y.signbit)

private theorem remainingNativeFloatAdditionBody :
    ∃ (quiet : JuliaLean.base.float.FV .f64 → JuliaLean.base.float.FV .f64)
      (invalid : JuliaLean.base.float.FV .f64),
      ∀ x y : JuliaLean.base.float.FV .f64,
        JuliaLean.base.float.add_float x y =
          remainingFloatAdditionBody quiet invalid x y := by
  exact ⟨_, _, fun _ _ => rfl⟩

private theorem remainingNativeFloatAdditionFinite
    (x y : JuliaLean.base.float.FV .f64)
    (hx : x.isfinite = true) (hy : y.isfinite = true) :
    JuliaLean.base.float.add_float x y =
      Fl.roundRat
        (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int))
        (x.toRat.2 * y.toRat.2) (x.signbit && y.signbit) := by
  obtain ⟨quiet, invalid, heq⟩ := remainingNativeFloatAdditionBody
  obtain ⟨hxn, hxi⟩ := remainingFiniteFlags x hx
  obtain ⟨hyn, hyi⟩ := remainingFiniteFlags y hy
  rw [heq]
  simp only [remainingFloatAdditionBody, hxn, hxi, hyn, hyi,
    Bool.false_eq_true, ite_false]

private theorem remainingExactFloatAddition
    (x y : JuliaLean.base.float.FV .f64) (a b : Int)
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hxa : x.toRat.1 = a * (x.toRat.2 : Int))
    (hyb : y.toRat.1 = b * (y.toRat.2 : Int))
    (hs : (x.signbit && y.signbit) = false) :
    JuliaLean.base.float.add_float x y = Fl.ofInt (a + b) := by
  have hxd := remainingFiniteDenPositive x hx
  have hyd := remainingFiniteDenPositive y hy
  rw [remainingNativeFloatAdditionFinite x y hx hy, hxa, hyb, hs]
  have hn : (a * (x.toRat.2 : Int)) * (y.toRat.2 : Int) +
      (b * (y.toRat.2 : Int)) * (x.toRat.2 : Int) =
        (a + b) * ((x.toRat.2 * y.toRat.2 : Nat) : Int) := by
    simp only [Int.natCast_mul, Int.add_mul]
    ac_rfl
  rw [hn]
  have hscale := remainingRoundRatScale (f := JuliaLean.base.float.FTy.f64.fmt)
    (a + b) 1 (x.toRat.2 * y.toRat.2) false (Nat.mul_pos hxd hyd)
  simpa only [Nat.one_mul, Fl.ofInt] using hscale

private theorem remainingFloatEncodeNeg (B r : Nat)
    (hB : B < 2048) (hr : r < 2 ^ 52) :
    (remainingFloatEncode JuliaLean.base.float.FTy.f64.fmt false B r).neg =
      remainingFloatEncode JuliaLean.base.float.FTy.f64.fmt true B r := by
  have hparts := remainingFloatEncodeParts JuliaLean.base.float.FTy.f64.fmt
    false B r hB hr
  simp only [Fl.neg, hparts.1, Bool.false_eq_true, ite_false]
  rw [remainingFloatEncodeBits JuliaLean.base.float.FTy.f64.fmt false B r hB hr]
  simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
  change Fl.ofBits ((B * 2 ^ 52 + r) + 2 ^ 63) =
    Fl.ofBits (2 ^ 63 + (B * 2 ^ 52 + r))
  rw [Nat.add_comm]

private theorem remainingFloatEncodeInteger64 (s : Bool) (B r : Nat)
    (hB0 : 1075 ≤ B) (hB1 : B < 2047) (hr : r < 2 ^ 52) :
    let x := remainingFloatEncode JuliaLean.base.float.FTy.f64.fmt s B r
    x.isfinite = true ∧ x.signbit = s ∧
      x.toRat =
        ((if s then -((r + 2 ^ 52 : Nat) : Int) else ((r + 2 ^ 52 : Nat) : Int)) *
          ((2 ^ (B - 1075) : Nat) : Int), 1) := by
  dsimp only
  have hparts := remainingFloatEncodeParts JuliaLean.base.float.FTy.f64.fmt
    s B r (by change B < 2048; omega) hr
  have hfin : (remainingFloatEncode JuliaLean.base.float.FTy.f64.fmt s B r).isfinite = true := by
    change (_ != 2047) = true
    rw [hparts.2.1]
    exact bne_iff_ne.mpr (by omega)
  refine ⟨hfin, hparts.1, ?_⟩
  have hBne : B ≠ 0 := by omega
  have hp : (B : Int) - 1023 - 52 ≥ 0 := by omega
  have hpn : ((B : Int) - 1023 - 52).toNat = B - 1075 := by omega
  simp only [Fl.toRat, hfin, Bool.not_true, Bool.false_eq_true, ite_false,
    hparts.2.1, hparts.2.2.1, hparts.1, beq_iff_eq, hBne]
  change (if (B : Int) - 1023 - 52 ≥ 0 then _ else _) = _
  rw [if_pos hp]
  change ((if s then -((r + 2 ^ 52 : Nat) : Int) else ((r + 2 ^ 52 : Nat) : Int)) *
    ((2 ^ ((B : Int) - 1023 - 52).toNat : Nat) : Int), (1 : Nat)) = _
  rw [hpn]

private theorem remainingFloatPackedSubtract (B r : Nat)
    (hB0 : 1075 ≤ B) (hB1 : B < 2047) (hr : r < 2 ^ 52) :
    remainingFloatSub64 (Fl.ofBits (B * 2 ^ 52 + r))
      (Fl.ofBits (B * 2 ^ 52)) =
        (Fl.ofInt ((r : Int) * ((2 ^ (B - 1075) : Nat) : Int)) :
          JuliaLean.base.float.FV .f64) := by
  let x := remainingFloatEncode JuliaLean.base.float.FTy.f64.fmt false B r
  let y := remainingFloatEncode JuliaLean.base.float.FTy.f64.fmt false B 0
  let ny := remainingFloatEncode JuliaLean.base.float.FTy.f64.fmt true B 0
  have hx := remainingFloatEncodeInteger64 false B r hB0 hB1 hr
  have hy := remainingFloatEncodeInteger64 false B 0 hB0 hB1 (Nat.two_pow_pos 52)
  have hny := remainingFloatEncodeInteger64 true B 0 hB0 hB1 (Nat.two_pow_pos 52)
  change x.isfinite = true ∧ x.signbit = false ∧ _ at hx
  change y.isfinite = true ∧ y.signbit = false ∧ _ at hy
  change ny.isfinite = true ∧ ny.signbit = true ∧ _ at hny
  have hxn := (remainingFiniteFlags x hx.1).1
  have hyn := (remainingFiniteFlags y hy.1).1
  have hneg : y.neg = ny := remainingFloatEncodeNeg B 0 (by omega) (Nat.two_pow_pos 52)
  have hex : (Fl.ofBits (B * 2 ^ 52 + r) : JuliaLean.base.float.FV .f64) = x := by
    unfold x remainingFloatEncode
    simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
    rfl
  have hey : (Fl.ofBits (B * 2 ^ 52) : JuliaLean.base.float.FV .f64) = y := by
    unfold y remainingFloatEncode
    simp only [Bool.false_eq_true, ite_false, Nat.zero_add, Nat.add_zero]
    rfl
  rw [hex, hey]
  rw [remainingFloatSub64, if_neg (by rw [hxn]; decide),
    if_neg (by rw [hyn]; decide), hneg]
  have hsum := remainingExactFloatAddition x ny
    (((r + 2 ^ 52 : Nat) : Int) * ((2 ^ (B - 1075) : Nat) : Int))
    (-((2 ^ 52 : Nat) : Int) * ((2 ^ (B - 1075) : Nat) : Int)) hx.1 hny.1
    (by have hv := hx.2.2; change x.toRat = _ at hv
        rw [hv]; simp only [Bool.false_eq_true, ite_false, Int.natCast_one, Int.mul_one])
    (by have hv := hny.2.2; change ny.toRat = _ at hv
        rw [hv]; simp only [ite_true, Nat.zero_add, Int.natCast_one, Int.mul_one])
    (by rw [hx.2.1]; rfl)
  rw [hsum]
  have harg :
      ↑(r + 2 ^ 52 : Nat) * ((2 ^ (B - 1075) : Nat) : Int) +
      -↑(2 ^ 52 : Nat) * ((2 ^ (B - 1075) : Nat) : Int) =
      (r : Int) * ((2 ^ (B - 1075) : Nat) : Int) := by
    simp only [Int.natCast_add, Int.add_mul, Int.neg_mul]
    omega
  exact congrArg (fun n : Int => (Fl.ofInt n : JuliaLean.base.float.FV .f64)) harg

private theorem remainingFloat128SmallArithmetic (n : Nat) (hn : n ≤ 2 ^ 31) :
    JuliaLean.base.float.add_float
      (remainingFloatSub64 (Fl.ofBits (1075 * 2 ^ 52 + n))
        (Fl.ofBits (1075 * 2 ^ 52)))
      (remainingFloatSub64 (Fl.ofBits (1127 * 2 ^ 52))
        (Fl.ofBits (1127 * 2 ^ 52))) =
      (Fl.ofInt (n : Int) : JuliaLean.base.float.FV .f64) := by
  have hn52 : n < 2 ^ 52 :=
    Nat.lt_of_le_of_lt hn (Nat.pow_lt_pow_right (by decide) (by decide))
  have hlo := remainingFloatPackedSubtract 1075 n (by decide) (by decide) hn52
  have hhi := remainingFloatPackedSubtract 1127 0 (by decide) (by decide)
    (Nat.two_pow_pos 52)
  simp only [Nat.sub_self, Nat.pow_zero, Int.natCast_one, Int.mul_one] at hlo
  simp only [Nat.add_zero, Int.natCast_zero, Int.zero_mul] at hhi
  rw [hlo, hhi]
  have hx := remainingFloatOfIntExact (n : Int) (by simpa only [Int.natAbs_natCast] using hn)
  have hy := remainingFloatOfIntExact 0 (by simp)
  have h := remainingExactFloatAddition (Fl.ofInt (n : Int)) (Fl.ofInt 0)
    (n : Int) 0 hx.1 hy.1 hx.2 hy.2 (by
      have hz : (Fl.ofInt 0 : JuliaLean.base.float.FV .f64).signbit = false := rfl
      rw [hz, Bool.and_false])
  simpa only [Int.add_zero] using h

end JuliaLean.Proofs.base.rational.RemainingPart2

namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.Promotion
open JuliaLean.Proofs.base.int
open JuliaLean.Proofs.base.rational.CoreLemmas

private theorem remainingSignedBitsValue {t : IntTy} (x : JInt t)
    (ht : t.signed = true) : (BitVec.ofInt t.bits x.val).toInt = x.val := by
  have hx := x.property
  rw [BitVec.toInt_ofInt]
  cases t <;> simp_all [IntTy.signed, IntTy.bits, IntTy.min, IntTy.max,
    Int.bmod_def] <;> split <;> omega

private theorem remainingUnsignedBitsValue {t : IntTy} (x : JInt t)
    (ht : t.signed = false) : ((BitVec.ofInt t.bits x.val).toNat : Int) = x.val := by
  have hx := nonneg_of_unsigned ht x
  have hbits : t.max < ((2 ^ t.bits : Nat) : Int) := by
    simp only [IntTy.max, ht, Bool.false_eq_true, ite_false, Int.natCast_pow,
      Int.cast_ofNat_Int]
    omega
  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt hx (Int.lt_of_le_of_lt x.property.2 hbits)]
  exact Int.toNat_of_nonneg hx

private theorem remainingNativeFloatBelow128 {t : IntTy} (x : JInt t)
    (hi : t ≠ .i128) (hu : t ≠ .u128) :
    JuliaLean.base.float.float_BitInteger x =
      (Fl.ofInt x.val : JuliaLean.base.float.FV .f64) := by
  cases t with
  | i8 =>
    change Fl.ofInt ((BitVec.ofInt IntTy.i8.bits x.val).toInt) = _
    rw [remainingSignedBitsValue x rfl]
  | i16 =>
    change Fl.ofInt ((BitVec.ofInt IntTy.i16.bits x.val).toInt) = _
    rw [remainingSignedBitsValue x rfl]
  | i32 =>
    change Fl.ofInt ((BitVec.ofInt IntTy.i32.bits x.val).toInt) = _
    rw [remainingSignedBitsValue x rfl]
  | i64 =>
    change Fl.ofInt ((BitVec.ofInt IntTy.i64.bits x.val).toInt) = _
    rw [remainingSignedBitsValue x rfl]
  | i128 => exact False.elim (hi rfl)
  | u8 =>
    change Fl.ofInt (((BitVec.ofInt IntTy.u8.bits x.val).toNat : Nat) : Int) = _
    rw [remainingUnsignedBitsValue x rfl]
  | u16 =>
    change Fl.ofInt (((BitVec.ofInt IntTy.u16.bits x.val).toNat : Nat) : Int) = _
    rw [remainingUnsignedBitsValue x rfl]
  | u32 =>
    change Fl.ofInt (((BitVec.ofInt IntTy.u32.bits x.val).toNat : Nat) : Int) = _
    rw [remainingUnsignedBitsValue x rfl]
  | u64 =>
    change Fl.ofInt (((BitVec.ofInt IntTy.u64.bits x.val).toNat : Nat) : Int) = _
    rw [remainingUnsignedBitsValue x rfl]
  | u128 => exact False.elim (hu rfl)

end JuliaLean.Proofs.base.rational.RemainingPart2

namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.Promotion
open JuliaLean.Proofs.base.int
open JuliaLean.Proofs.base.rational.CoreLemmas

private def remainingFloatWord64 (b : BitVec 64) : JInt .u64 :=
  JInt.wrap .u64 (b.toNat : Int)

private def remainingFloatBand64 (x y : JInt .u64) : JInt .u64 :=
  remainingFloatWord64 (BitVec.ofInt 64 x.val &&& BitVec.ofInt 64 y.val)

private def remainingFloatBor64 (x y : JInt .u64) : JInt .u64 :=
  remainingFloatWord64 (BitVec.ofInt 64 x.val ||| BitVec.ofInt 64 y.val)

private def remainingFloatReinterpret64 (x : JInt .u64) : JuliaLean.base.float.FV .f64 :=
  Fl.ofBits (BitVec.ofInt 64 x.val).toNat

private def remainingFloatFromBits64 (x : JuliaLean.base.float.FV .f64) : JInt .u64 :=
  remainingFloatWord64 (BitVec.ofNat 64 x.toBits)

private def remainingFloatLess128 (x y : JInt .u128) : Bool :=
  decide ((BitVec.ofInt 128 x.val).toNat < (BitVec.ofInt 128 y.val).toNat)

private theorem remainingFloatUnsignedBits {t : IntTy} (ht : t.signed = false)
    (x : JInt t) : (BitVec.ofInt t.bits x.val).toNat = x.val.toNat := by
  have h := congrArg Int.toNat (remainingUnsignedBitsValue x ht)
  simpa only [Int.toNat_natCast] using h

private theorem remainingFloatWordBits64 (x : JInt .u64) :
    (BitVec.ofInt 64 x.val).toNat = x.val.toNat :=
  remainingFloatUnsignedBits rfl x

private theorem remainingFloatWordBits128 (x : JInt .u128) :
    (BitVec.ofInt 128 x.val).toNat = x.val.toNat :=
  remainingFloatUnsignedBits rfl x

private theorem remainingFloatWord64Nat (b : BitVec 64) :
    (remainingFloatWord64 b).val.toNat = b.toNat := by
  have hb := b.isLt
  have hval : (remainingFloatWord64 b).val = (b.toNat : Int) := by
    change wrapInt .u64 (b.toNat : Int) = _
    apply wrapInt_of_inRange
    constructor
    · exact Int.natCast_nonneg _
    · change (b.toNat : Int) ≤ 2 ^ 64 - 1
      omega
  rw [hval]
  rfl

private theorem remainingFloatBand64Nat (x y : JInt .u64) :
    (remainingFloatBand64 x y).val.toNat = x.val.toNat &&& y.val.toNat := by
  rw [remainingFloatBand64, remainingFloatWord64Nat, BitVec.toNat_and,
    remainingFloatWordBits64, remainingFloatWordBits64]

private theorem remainingFloatBor64Nat (x y : JInt .u64) :
    (remainingFloatBor64 x y).val.toNat = x.val.toNat ||| y.val.toNat := by
  rw [remainingFloatBor64, remainingFloatWord64Nat, BitVec.toNat_or,
    remainingFloatWordBits64, remainingFloatWordBits64]

private theorem remainingFloatReinterpret64Eq (x : JInt .u64) :
    remainingFloatReinterpret64 x = Fl.ofBits x.val.toNat := by
  rw [remainingFloatReinterpret64, remainingFloatWordBits64]

private theorem remainingFloatFromBits64Nat (x : JuliaLean.base.float.FV .f64) :
    (remainingFloatFromBits64 x).val.toNat = x.toBits := by
  rw [remainingFloatFromBits64, remainingFloatWord64Nat, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt x.bits.isLt

private theorem remainingFloatLess128Eq (x y : JInt .u128) :
    remainingFloatLess128 x y = decide (x.val < y.val) := by
  rw [remainingFloatLess128, remainingFloatWordBits128, remainingFloatWordBits128]
  have hx : 0 ≤ x.val := x.property.1
  have hy : 0 ≤ y.val := y.property.1
  have he : x.val.toNat < y.val.toNat ↔ x.val < y.val := by omega
  simp only [he]

private theorem remainingFloatI64Literal (n : Nat) (hn : n ≤ 127) :
    (JInt.lit .i64 (n : Int)).val = (n : Int) := by
  have hn128 : n < 2 ^ 7 := by change n < 128; omega
  have hp : (2 : Nat) ^ 7 ≤ 2 ^ 63 :=
    Nat.pow_le_pow_right (by decide) (by decide)
  have hn63 : (n : Int) < (2 : Int) ^ 63 := by
    exact_mod_cast Nat.lt_of_lt_of_le hn128 hp
  change wrapInt .i64 (n : Int) = _
  apply wrapInt_of_inRange
  constructor
  · exact Int.le_trans (min_le_zero .i64) (Int.natCast_nonneg _)
  · change (n : Int) ≤ 2 ^ 63 - 1
    omega

private theorem remainingFloatBitsOfLt {f : Fmt} (n : Nat) (h : n < 2 ^ f.width) :
    (Fl.ofBits n : Fl f).toBits = n :=
  Nat.mod_eq_of_lt h

private theorem remainingFloatExponentBits (B : Nat) (hB : B < 2 ^ 12) :
    (Fl.ofBits (B * 2 ^ 52) : JuliaLean.base.float.FV .f64).toBits =
      B * 2 ^ 52 := by
  apply remainingFloatBitsOfLt
  have hw : JuliaLean.base.float.FTy.f64.fmt.width = 12 + 52 := rfl
  rw [hw, Nat.pow_add]
  exact (Nat.mul_lt_mul_right (Nat.two_pow_pos 52)).2 hB

private theorem remainingFloatNegativeHalfMod (k : Nat) :
    (-((2 : Int) ^ k)) % (2 * 2 ^ k) = 2 ^ k := by
  have hp : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
  rw [Int.neg_emod_eq_sub_emod,
    show 2 * (2 : Int) ^ k - 2 ^ k = 2 ^ k by omega]
  exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem remainingFloat128Threshold :
    (JuliaLean.base.int.shl_Int (JInt.lit .u128 1)
      (JInt.lit .i64 104)).val = (2 : Int) ^ 104 := by
  have h := (shiftIntCount_proven .u128 (JInt.lit .u128 1)
    (JInt.lit .i64 104)).2.1
  have hcount : (JInt.lit .i64 104).val = 104 :=
    remainingFloatI64Literal 104 (by decide)
  rw [remainingModOneLit, hcount,
    if_pos (by decide)] at h
  change _ = wrapInt .u128 (1 * (2 : Int) ^ 104) at h
  rw [Int.one_mul] at h
  rw [h]
  apply wrapInt_of_inRange
  constructor
  · exact Int.le_of_lt (Int.pow_pos (by decide))
  · change (2 : Int) ^ 104 ≤ 2 ^ 128 - 1
    have hp : (2 : Int) ^ 104 < 2 ^ 128 :=
      by exact_mod_cast (Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat)) (by decide : 104 < 128))
    omega

private theorem remainingFloat128SmallBranch (x : JInt .u128)
    (hx : x.val.natAbs ≤ 2 ^ 31) :
    remainingFloatLess128 x (JuliaLean.base.int.shl_Int (JInt.lit .u128 1)
      (JInt.lit .i64 104)) = true := by
  rw [remainingFloatLess128Eq, remainingFloat128Threshold]
  apply decide_eq_true
  have hx0 : 0 ≤ x.val := x.property.1
  have hxa : (x.val.natAbs : Int) = x.val := Int.natAbs_of_nonneg hx0
  have hp : (2 : Int) ^ 31 < 2 ^ 104 :=
    by exact_mod_cast (Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat)) (by decide : 31 < 104))
  omega

private def remainingFloat128Low (x : JInt .u128) : JuliaLean.base.float.FV .f64 :=
  let lo : JuliaLean.base.float.FV .f64 := Fl.ofBits (1075 * 2 ^ 52)
  let hi : JuliaLean.base.float.FV .f64 := Fl.ofBits (1127 * 2 ^ 52)
  let lowBits := remainingFloatBand64 (JuliaLean.base.int.remT .u64 x)
    (JInt.lit .u64 (2 ^ 52 - 1))
  let lowValue := remainingFloatSub64
    (remainingFloatReinterpret64 (remainingFloatBor64 (remainingFloatFromBits64 lo) lowBits)) lo
  let highBits := JuliaLean.base.int.remT .u64
    (JuliaLean.base.int.shr_Int x (JInt.lit .i64 52))
  let highValue := remainingFloatSub64
    (remainingFloatReinterpret64 (remainingFloatBor64 (remainingFloatFromBits64 hi) highBits)) hi
  JuliaLean.base.float.add_float lowValue highValue

private theorem remainingFloatU128Program :
    ∃ rest : JInt .u128 → JuliaLean.base.float.FV .f64,
      ∀ x : JInt .u128,
        JuliaLean.base.float.float_BitInteger x =
          if remainingFloatLess128 x
            (JuliaLean.base.int.shl_Int (JInt.lit .u128 1) (JInt.lit .i64 104))
          then remainingFloat128Low x else rest x := by
  exact ⟨_, fun _ => rfl⟩

private theorem remainingFloat128LowValue (x : JInt .u128)
    (hx : x.val.natAbs ≤ 2 ^ 31) : remainingFloat128Low x = Fl.ofInt x.val := by
  have hx0 : 0 ≤ x.val := x.property.1
  have hxn : (x.val.toNat : Int) = x.val := Int.toNat_of_nonneg hx0
  have hxa : (x.val.natAbs : Int) = x.val := Int.natAbs_of_nonneg hx0
  have hsmall : x.val.toNat ≤ 2 ^ 31 := by omega
  have hn52 : x.val.toNat < 2 ^ 52 := by
    have hp : (2 : Nat) ^ 31 < 2 ^ 52 :=
      Nat.pow_lt_pow_right (by decide) (by decide)
    omega
  have hconv : (JuliaLean.base.int.remT .u64 x).val = x.val := by
    rw [remT_val]
    apply wrapInt_of_inRange
    constructor
    · exact hx0
    · change x.val ≤ 2 ^ 64 - 1
      have hp : (2 : Int) ^ 31 < 2 ^ 64 :=
        by exact_mod_cast (Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat)) (by decide : 31 < 64))
      omega
  have hmask : (JInt.lit .u64 (2 ^ 52 - 1)).val.toNat = 2 ^ 52 - 1 := by
    have hv : (JInt.lit .u64 (2 ^ 52 - 1)).val = (2 : Int) ^ 52 - 1 := by
      have hp : (0 : Int) < 2 ^ 52 := Int.pow_pos (by decide)
      have hle : (2 : Int) ^ 52 ≤ 2 ^ 64 := by
        exact_mod_cast (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : Nat))
          (by decide : 52 ≤ 64))
      change wrapInt .u64 (2 ^ 52 - 1) = _
      apply wrapInt_of_inRange
      constructor
      · change (0 : Int) ≤ 2 ^ 52 - 1
        omega
      · change (2 : Int) ^ 52 - 1 ≤ 2 ^ 64 - 1
        omega
    rw [hv]
    rw [show (2 : Int) ^ 52 - 1 = ((2 ^ 52 - 1 : Nat) : Int) by
      rw [Int.natCast_sub (by decide), Int.natCast_pow]
      rfl, Int.toNat_natCast]
  have hlow : (remainingFloatBand64 (JuliaLean.base.int.remT .u64 x)
      (JInt.lit .u64 (2 ^ 52 - 1))).val.toNat = x.val.toNat := by
    rw [remainingFloatBand64Nat, hconv, hmask,
      Nat.and_two_pow_sub_one_of_lt_two_pow hn52]
  have hshift : (JuliaLean.base.int.shr_Int x (JInt.lit .i64 52)).val = 0 := by
    have hs := (shiftIntCount_proven .u128 x (JInt.lit .i64 52)).1
    have hcount : (JInt.lit .i64 52).val = 52 :=
      remainingFloatI64Literal 52 (by decide)
    rw [hcount, if_pos (by decide)] at hs
    change _ = x.val / (2 : Int) ^ 52 at hs
    rw [hs]
    apply Int.ediv_eq_zero_of_lt hx0
    have h := (show (x.val.toNat : Int) < (2 : Int) ^ 52 by exact_mod_cast hn52)
    rw [hxn] at h
    exact h
  have hhigh : (JuliaLean.base.int.remT .u64
      (JuliaLean.base.int.shr_Int x (JInt.lit .i64 52))).val.toNat = 0 := by
    rw [remT_val, hshift]
    rfl
  have hlo : (Fl.ofBits (1075 * 2 ^ 52) : JuliaLean.base.float.FV .f64).toBits =
      1075 * 2 ^ 52 := by
    exact remainingFloatExponentBits 1075 (by decide)
  have hhi : (Fl.ofBits (1127 * 2 ^ 52) : JuliaLean.base.float.FV .f64).toBits =
      1127 * 2 ^ 52 := by
    exact remainingFloatExponentBits 1127 (by decide)
  unfold remainingFloat128Low
  dsimp only
  rw [remainingFloatReinterpret64Eq, remainingFloatReinterpret64Eq,
    remainingFloatBor64Nat, remainingFloatBor64Nat,
    remainingFloatFromBits64Nat, remainingFloatFromBits64Nat,
    hlo, hhi, hlow, hhigh, Nat.or_zero]
  have hor : (1075 * 2 ^ 52) ||| x.val.toNat = 1075 * 2 ^ 52 + x.val.toNat := by
    rw [Nat.mul_comm 1075, ← Nat.two_pow_add_eq_or_of_lt hn52]
  rw [hor]
  rw [remainingFloat128SmallArithmetic x.val.toNat hsmall, hxn]

private theorem remainingNativeFloatU128 (x : JInt .u128)
    (hx : x.val.natAbs ≤ 2 ^ 31) :
    JuliaLean.base.float.float_BitInteger x =
      (Fl.ofInt x.val : JuliaLean.base.float.FV .f64) := by
  obtain ⟨rest, heq⟩ := remainingFloatU128Program
  refine (heq x).trans ?_
  rw [if_pos (by rw [remainingFloat128SmallBranch x hx])]
  exact remainingFloat128LowValue x hx

private def remainingFloat128SignWord (x : JInt .i128) : JInt .u64 :=
  JuliaLean.base.int.shl_Int
    (JuliaLean.base.int.remT .u64
      (JuliaLean.base.int.shr_Int x (JInt.lit .i64 127)))
    (JInt.lit .i64 63)

private theorem remainingFloat128SignWordNat (x : JInt .i128) :
    (remainingFloat128SignWord x).val.toNat =
      if x.val < 0 then 2 ^ 63 else 0 := by
  have hs := (shiftIntCount_proven .i128 x (JInt.lit .i64 127)).1
  have hcount : (JInt.lit .i64 127).val = 127 :=
    remainingFloatI64Literal 127 (by decide)
  rw [hcount, if_pos (by decide)] at hs
  change _ = x.val / (2 : Int) ^ 127 at hs
  have hx := x.property
  change -((2 : Int) ^ 127) ≤ x.val ∧ x.val ≤ 2 ^ 127 - 1 at hx
  have hsign : x.val / (2 : Int) ^ 127 = if x.val < 0 then -1 else 0 := by
    by_cases hneg : x.val < 0
    · rw [if_pos hneg]
      exact Int.ediv_eq_neg_one_of_neg_of_le hneg (by omega)
    · rw [if_neg hneg]
      exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [hsign] at hs
  have hl := (shiftIntCount_proven .u64
    (JuliaLean.base.int.remT .u64
      (JuliaLean.base.int.shr_Int x (JInt.lit .i64 127)))
    (JInt.lit .i64 63)).2.1
  have hcount' : (JInt.lit .i64 63).val = 63 :=
    remainingFloatI64Literal 63 (by decide)
  rw [hcount', if_pos (by decide), remT_val, hs] at hl
  change (remainingFloat128SignWord x).val =
    wrapInt .u64 (wrapInt .u64 (if x.val < 0 then -1 else 0) * (2 : Int) ^ 63) at hl
  rw [remainingIdivWrapMulLeft] at hl
  rw [hl]
  by_cases hneg : x.val < 0
  · have hw : wrapInt .u64 ((if x.val < 0 then -1 else 0) * (2 : Int) ^ 63) =
        wrapInt .u64 (-((2 : Int) ^ 63)) := by rw [if_pos hneg, Int.neg_one_mul]
    have hresult : (wrapInt .u64 (-((2 : Int) ^ 63))).toNat = 2 ^ 63 := by
      change ((-((2 : Int) ^ 63)) % (2 : Int) ^ 64).toNat = _
      have hp : (2 : Int) ^ 64 = 2 * 2 ^ 63 := by
        rw [show 64 = 63 + 1 by rfl, Int.pow_succ, Int.mul_comm]
      rw [hp, remainingFloatNegativeHalfMod]
      have castPow (k : Nat) : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by
        rw [Int.natCast_pow]
        rfl
      rw [← castPow 63, Int.toNat_natCast]
    calc
      _ = (wrapInt .u64 (-((2 : Int) ^ 63))).toNat := congrArg Int.toNat hw
      _ = 2 ^ 63 := hresult
      _ = _ := (if_pos hneg).symm
  · simp only [if_neg hneg, Int.zero_mul]
    rfl

private theorem remainingFloatI128Program :
    ∃ rest : JInt .i128 → JuliaLean.base.float.FV .f64,
      ∀ x : JInt .i128,
        JuliaLean.base.float.float_BitInteger x =
          if remainingFloatLess128 (JuliaLean.base.float.uabs_BitSigned x)
            (JuliaLean.base.int.shl_Int (JInt.lit .u128 1) (JInt.lit .i64 104))
          then remainingFloatReinterpret64
            (remainingFloatBor64 (remainingFloat128SignWord x)
              (remainingFloatFromBits64
                (remainingFloat128Low (JuliaLean.base.float.uabs_BitSigned x))))
          else rest x := by
  exact ⟨_, fun _ => rfl⟩

private theorem remainingNativeFloatI128 (x : JInt .i128)
    (hx : x.val.natAbs ≤ 2 ^ 31) :
    JuliaLean.base.float.float_BitInteger x =
      (Fl.ofInt x.val : JuliaLean.base.float.FV .f64) := by
  let ux : JInt .u128 := JuliaLean.base.float.uabs_BitSigned x
  have hu : ux.val = (x.val.natAbs : Int) := unsigned_abs_val rfl x
  have husmall : ux.val.natAbs ≤ 2 ^ 31 := by
    rw [hu, Int.natAbs_natCast]
    exact hx
  obtain ⟨rest, heq⟩ := remainingFloatI128Program
  rw [heq, remainingFloat128SmallBranch ux husmall]
  change remainingFloatReinterpret64
    (remainingFloatBor64 (remainingFloat128SignWord x)
      (remainingFloatFromBits64 (remainingFloat128Low ux))) = _
  rw [remainingFloat128LowValue ux husmall, hu,
    remainingFloatReinterpret64Eq, remainingFloatBor64Nat,
    remainingFloat128SignWordNat, remainingFloatFromBits64Nat]
  have hs : (Fl.ofInt (x.val.natAbs : Int) : JuliaLean.base.float.FV .f64).signbit = false := by
    rw [remainingFloatOfIntSign _ (by simpa only [Int.natAbs_natCast] using hx)]
    exact decide_eq_false (by omega)
  have hb : (Fl.ofInt (x.val.natAbs : Int) : JuliaLean.base.float.FV .f64).toBits < 2 ^ 63 := by
    change decide (_ ≥ 2 ^ 63) = false at hs
    have hh := of_decide_eq_false hs
    omega
  have hor : (if x.val < 0 then 2 ^ 63 else 0) |||
      (Fl.ofInt (x.val.natAbs : Int) : JuliaLean.base.float.FV .f64).toBits =
      (if x.val < 0 then 2 ^ 63 else 0) +
      (Fl.ofInt (x.val.natAbs : Int) : JuliaLean.base.float.FV .f64).toBits := by
    by_cases hn : x.val < 0
    · rw [if_pos hn]
      simpa only [Nat.mul_one] using (Nat.two_pow_add_eq_or_of_lt hb 1).symm
    · rw [if_neg hn, Nat.zero_or, Nat.zero_add]
  rw [hor]
  exact remainingFloatRestoreSign x.val hx

end JuliaLean.Proofs.base.rational.RemainingPart2

namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.base.rational
open JuliaLean.Proofs.base.rational.Layer4

private theorem remainingConstructorContractSuccess {T : Type}
    (i : IntegerParameters T) (run : Jl (Rational T)) (q : Rational T) (n d : Int)
    (hc : ConstructorContract i run n d) (hq : run = .ok q) :
    Represents i q n d := by
  classical
  let a := if i.ops.isUnsignedOrBool then ((reduced n d).1.natAbs : Int)
    else (reduced n d).1
  let b := if i.ops.isUnsignedOrBool then ((reduced n d).2.natAbs : Int)
    else (reduced n d).2
  let negativeUnsigned := i.ops.isUnsignedOrBool = true ∧ n ≠ 0 ∧ ((n < 0) ≠ (d < 0))
  let converted := FitsPair i a b
  let normalized := b < 0 → FitsPair i (-a) (-b)
  dsimp only [ConstructorContract] at hc
  by_cases hg : Nat.gcd n.natAbs d.natAbs = 0
  · obtain ⟨message, he⟩ := hc.1 hg
    rw [hq] at he
    cases he
  · by_cases hu : negativeUnsigned
    · obtain ⟨message, he⟩ := hc.2.1 hg hu
      rw [hq] at he
      cases he
    · by_cases hcv : converted
      · by_cases hnorm : normalized
        · obtain ⟨q', hq', hv⟩ := (hc.2.2.2 hg hu hcv).1 hnorm
          have he : q' = q := Except.ok.inj (hq'.symm.trans hq)
          simpa only [he] using hv
        · obtain ⟨message, he⟩ := (hc.2.2.2 hg hu hcv).2 hnorm
          rw [hq] at he
          cases he
      · obtain ⟨message, he⟩ := hc.2.2.1 hg hu hcv
        rw [hq] at he
        cases he

private theorem remainingRepresentsAbsBounds {t : IntTy}
    (q : Rat t) (n d : Int) (h : Represents (.bits t) q n d) :
    q.num.val.natAbs ≤ n.natAbs ∧ q.den.val.natAbs ≤ d.natAbs := by
  by_cases hd : d = 0
  · have hi := complex_represents_infinite q n (by simpa only [hd] using h)
    have hna : 0 < n.natAbs := Int.natAbs_pos.mpr hi.1
    have hqa : q.num.val.natAbs = 1 := by
      have hg : Nat.gcd q.num.val.natAbs q.den.val.natAbs = 1 := h.1.2
      simpa only [hi.2.1, Int.natAbs_zero, Nat.gcd_zero_right] using hg
    constructor
    · rw [hqa]
      omega
    · simp only [hi.2.1, hd, Int.natAbs_zero, Nat.le_refl]
  · have hqd : 0 < q.den.val := h.2.2.1 hd
    have hqda : 0 < q.den.val.natAbs := Int.natAbs_pos.mpr (by omega)
    have hda : 0 < d.natAbs := Int.natAbs_pos.mpr hd
    have habs := congrArg Int.natAbs h.2.1
    simp only [Int.natAbs_mul] at habs
    have hdvd : q.den.val.natAbs ∣ d.natAbs := by
      apply Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_comm.mp h.1.2)
      rw [habs]
      exact ⟨n.natAbs, Nat.mul_comm _ _⟩
    obtain ⟨k, hk⟩ := hdvd
    have hkpos : 0 < k := by
      apply Classical.byContradiction
      intro hz
      have hkzero : k = 0 := by omega
      rw [hkzero, Nat.mul_zero] at hk
      omega
    have hscaled : q.num.val.natAbs * k = n.natAbs := by
      apply Nat.eq_of_mul_eq_mul_right hqda
      calc
        (q.num.val.natAbs * k) * q.den.val.natAbs =
            q.num.val.natAbs * (q.den.val.natAbs * k) := by ac_rfl
        _ = q.num.val.natAbs * d.natAbs := by rw [← hk]
        _ = n.natAbs * q.den.val.natAbs := habs
    constructor
    · rw [← hscaled]
      exact Nat.le_mul_of_pos_right _ hkpos
    · rw [hk]
      exact Nat.le_mul_of_pos_right _ hkpos

private theorem remainingManualConstructorRepresents (s t : IntTy)
    (a : JInt s) (b : JInt t) (q : Rat (s.promote t))
    (h : exactDivideIntsSource
      (rationalPromoteSource (jintPromoteOps s t).promote
        (rational (.bits (s.promote t)))) a b = .ok q) :
    Represents (.bits (s.promote t)) q a.val b.val := by
  change (do
    let (ap, bp) ← (jintPromoteOps s t).promote a b
    rational (.bits (s.promote t)) ap bp) = .ok q at h
  cases hp : (jintPromoteOps s t).promote a b with
  | error e => simp [hp, Bind.bind, Except.bind] at h
  | ok pair =>
    rcases pair with ⟨ap, bp⟩
    simp only [hp, Bind.bind, Except.bind] at h
    have hpv := complex_promote_pair_values a b ap bp hp
    have hv := remainingConstructorContractSuccess (.bits (s.promote t))
      (rational (.bits (s.promote t)) ap bp) q ap.val bp.val
      (native_constructor_proven (s.promote t) ap bp) h
    simpa only [hpv.1, hpv.2] using hv

private theorem remainingManualConstructorFacts (s t : IntTy)
    (a : JInt s) (b : JInt t) (q : Rat (s.promote t))
    (h : exactDivideIntsSource
      (rationalPromoteSource (jintPromoteOps s t).promote
        (rational (.bits (s.promote t)))) a b = .ok q) :
    Normalized q ∧ q.num.val.natAbs ≤ a.val.natAbs ∧
    q.den.val.natAbs ≤ b.val.natAbs ∧
    q.num.val * b.val = a.val * q.den.val ∧
    (b.val ≠ 0 → 0 < q.den.val) ∧
    (b.val = 0 → q.den.val = 0 ∧ q.num.val.natAbs = 1 ∧
      intSign q.num.val = intSign a.val) ∧
    (a.val = 0 → q.num.val = 0 ∧ q.den.val = 1) := by
  have hv := remainingManualConstructorRepresents s t a b q h
  have hb := remainingRepresentsAbsBounds q a.val b.val hv
  refine ⟨hv.1, hb.1, hb.2, hv.2.1, hv.2.2.1, ?_, ?_⟩
  · intro hd
    obtain ⟨hqd, hsign⟩ := hv.2.2.2 hd
    refine ⟨hqd, ?_, hsign⟩
    have hqd' : q.den.val = 0 := hqd
    have hg : Nat.gcd q.num.val.natAbs q.den.val.natAbs = 1 := hv.1.2
    simpa only [hqd', Int.natAbs_zero, Nat.gcd_zero_right] using hg
  · intro hn
    have hz := complex_represents_zero q b.val (by simpa only [hn] using hv)
    exact hz.2

end JuliaLean.Proofs.base.rational.RemainingPart2

namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
open JuliaLean.Proofs.base.rational.Layer4
open JuliaLean.Reasonable

private theorem remainingManualRoundedFinite (n d a b : Int)
    (hd : 0 < d) (hb : b ≠ 0) (hcross : n * b = a * d)
    (hab : a ≠ 0 ∨ 0 < b) :
    (Fl.roundRat (if d < 0 then -n else n) d.natAbs
      (decide (n < 0) != decide (d < 0)) : JuliaLean.base.float.FV .f64) =
    Fl.roundRat (if b < 0 then -a else a) b.natAbs
      (decide (a < 0) != decide (b < 0)) := by
  have hdneg : ¬ d < 0 := by omega
  have hdabs : (d.natAbs : Int) = d := Int.natAbs_of_nonneg (by omega)
  have hda : 0 < d.natAbs := Int.natAbs_pos.mpr (by omega)
  have hba : 0 < b.natAbs := Int.natAbs_pos.mpr hb
  have hratio : n * (b.natAbs : Int) =
      (if b < 0 then -a else a) * (d.natAbs : Int) := by
    rw [hdabs]
    by_cases hbn : b < 0
    · rw [if_pos hbn, Int.ofNat_natAbs_of_nonpos (by omega),
        Int.mul_neg, Int.neg_mul, hcross]
    · rw [if_neg hbn, Int.natAbs_of_nonneg (by omega)]
      exact hcross
  simp only [hdneg, ite_false, decide_false, Bool.bne_false]
  by_cases ha : a = 0
  · have hbpos : 0 < b := hab.resolve_left (fun h => h ha)
    have hn : n = 0 := by
      rw [ha, Int.zero_mul] at hcross
      exact (Int.mul_eq_zero.mp hcross).resolve_right hb
    have hbneg : ¬ b < 0 := by omega
    subst a
    subst n
    simp only [Int.lt_irrefl, decide_false, hbneg, ite_false, bne_self_eq_false]
    exact remainingRoundRatRatio 0 0 d.natAbs b.natAbs false hda hba
      (by simp only [Int.zero_mul])
  · have hn : n ≠ 0 := by
      intro hz
      rw [hz, Int.zero_mul] at hcross
      have hd0 := (Int.mul_eq_zero.mp hcross.symm).resolve_left ha
      omega
    have ha' : (if b < 0 then -a else a) ≠ 0 := by
      split
      · intro hz
        apply ha
        omega
      · exact ha
    rw [remainingRoundRatNonzeroSign n d.natAbs _ hn,
      remainingRoundRatNonzeroSign (if b < 0 then -a else a) b.natAbs _ ha']
    exact remainingRoundRatRatio n (if b < 0 then -a else a) d.natAbs
      b.natAbs false hda hba hratio

private theorem remainingIntSignNegative (a b : Int) (h : intSign a = intSign b) :
    decide (a < 0) = decide (b < 0) := by
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · simp only [ha, hb, decide_true]
  · simp only [intSign, ha, hb, ite_true, ite_false] at h
    split at h <;> omega
  · simp only [intSign, ha, hb, ite_true, ite_false] at h
    split at h <;> omega
  · simp only [ha, hb, decide_false]

private theorem remainingManualQuotientEquality
    (convertSmall : ∀ (t : IntTy) (x : JInt t), ReasonableJInt x →
      JuliaLean.base.float.float_BitInteger x =
        (Fl.ofInt x.val : JuliaLean.base.float.FV .f64))
    (s t : IntTy) (a : JInt s) (b : JInt t)
    (ha : ReasonableJInt a) (hb : ReasonableJInt b)
    (hab : a.val ≠ 0 ∨ 0 < b.val) (q : Rat (s.promote t))
    (hrun : exactDivideIntsSource
      (rationalPromoteSource (jintPromoteOps s t).promote
        (rational (.bits (s.promote t)))) a b = .ok q) :
    JuliaLean.base.float.div_IEEEFloat
        (JuliaLean.base.float.float_BitInteger q.num)
        (JuliaLean.base.float.float_BitInteger q.den) =
      JuliaLean.base.float.div_IEEEFloat
        (JuliaLean.base.float.float_BitInteger a)
        (JuliaLean.base.float.float_BitInteger b) := by
  obtain ⟨_, hnBound, hdBound, hcross, hden, hinf, hzero⟩ :=
    remainingManualConstructorFacts s t a b q hrun
  have hnSmall : ReasonableJInt q.num := Nat.le_trans hnBound ha
  have hdSmall : ReasonableJInt q.den := Nat.le_trans hdBound hb
  rw [convertSmall _ q.num hnSmall, convertSmall _ q.den hdSmall,
    convertSmall _ a ha, convertSmall _ b hb]
  have hqn := remainingFloatOfIntExact q.num.val hnSmall
  have hqd := remainingFloatOfIntExact q.den.val hdSmall
  have hfa := remainingFloatOfIntExact a.val ha
  have hfb := remainingFloatOfIntExact b.val hb
  have sqn := remainingFloatOfIntSign q.num.val hnSmall
  have sqd := remainingFloatOfIntSign q.den.val hdSmall
  have sa := remainingFloatOfIntSign a.val ha
  have sb := remainingFloatOfIntSign b.val hb
  by_cases hb0 : b.val = 0
  · obtain ⟨hqd0, hqna, hsign⟩ := hinf hb0
    have ha0 : a.val ≠ 0 := hab.resolve_right (by omega)
    have hqn0 : q.num.val ≠ 0 := by
      intro hz
      simp only [hz, Int.natAbs_zero] at hqna
      omega
    have hqnz := remainingExactFloatNonzero (Fl.ofInt q.num.val) q.num.val
      hqn.1 hqn.2 hqn0
    have haz := remainingExactFloatNonzero (Fl.ofInt a.val) a.val hfa.1 hfa.2 ha0
    have hqdz : (Fl.ofInt q.den.val : JuliaLean.base.float.FV .f64).iszero = true := by
      rw [hqd0]
      rfl
    have hbz : (Fl.ofInt b.val : JuliaLean.base.float.FV .f64).iszero = true := by
      rw [hb0]
      rfl
    rw [remainingNativeFloatDivisionZero _ _ hqn.1 hqd.1 hqnz hqdz,
      remainingNativeFloatDivisionZero _ _ hfa.1 hfb.1 haz hbz,
      sqn, sqd, sa, sb, hqd0, hb0, remainingIntSignNegative _ _ hsign]
  · have hqdpos := hden hb0
    rw [remainingExactFloatDivision _ _ q.num.val q.den.val
      hqn.1 hqd.1 hqn.2 hqd.2 sqn sqd (by omega),
      remainingExactFloatDivision _ _ a.val b.val
      hfa.1 hfb.1 hfa.2 hfb.2 sa sb hb0]
    exact remainingManualRoundedFinite q.num.val q.den.val a.val b.val
      hqdpos hb0 hcross hab

private theorem remainingManualIdentityFromConversions
    (convertSmall : ∀ (t : IntTy) (x : JInt t), ReasonableJInt x →
      JuliaLean.base.float.float_BitInteger x =
        (Fl.ofInt x.val : JuliaLean.base.float.FV .f64)) :
    ∀ (s t : IntTy) (a : JInt s) (b : JInt t)
      (ha : ReasonableJInt a) (hb : ReasonableJInt b)
      (hab : a.val ≠ 0 ∨ b.val > 0) (q : Rat (s.promote t)),
      let p := IntegerParameters.bits (s.promote t)
      exactDivideIntsSource
        (rationalPromoteSource (jintPromoteOps s t).promote (rational p)) a b = .ok q →
      JuliaLean.base.float.isequal_IEEEFloat (abstractFloat p q)
        (JuliaLean.base.int.fdiv_BitInteger JuliaLean.base.float.float_BitInteger
          JuliaLean.base.float.float_BitInteger JuliaLean.base.float.div_IEEEFloat a b) = true := by
  intro s t a b ha hb hab q
  dsimp only
  intro hrun
  change JuliaLean.base.float.isequal_IEEEFloat
    (JuliaLean.base.float.div_IEEEFloat
      (JuliaLean.base.float.float_BitInteger q.num)
      (JuliaLean.base.float.float_BitInteger q.den))
    (JuliaLean.base.float.div_IEEEFloat
      (JuliaLean.base.float.float_BitInteger a)
      (JuliaLean.base.float.float_BitInteger b)) = true
  rw [remainingManualQuotientEquality convertSmall s t a b ha hb hab q hrun]
  change Fl.isequal _ _ = true
  simp only [Fl.isequal, beq_self_eq_true, Bool.or_true]

end JuliaLean.Proofs.base.rational.RemainingPart2

namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
open JuliaLean.Proofs.base.rational.Layer4
open JuliaLean.Reasonable

private theorem remainingNativeFloatSmall (t : IntTy) (x : JInt t)
    (hx : ReasonableJInt x) :
    JuliaLean.base.float.float_BitInteger x =
      (Fl.ofInt x.val : JuliaLean.base.float.FV .f64) := by
  by_cases hi : t = .i128
  · subst t
    exact remainingNativeFloatI128 x hx
  · by_cases hu : t = .u128
    · subst t
      exact remainingNativeFloatU128 x hx
    · exact remainingNativeFloatBelow128 x hi hu

end JuliaLean.Proofs.base.rational.RemainingPart2

namespace JuliaLean.Proofs.base.rational.RemainingPart2

open JuliaLean.Proofs.base.rational.Models1Group20

theorem RationalRemIntegerNativeCorrect_proven : RationalRemIntegerNativeCorrect :=
  rational_rem_from_native_law
    (fun {a b} (u : JInt a) (v : JInt b) => remainingRemainderRemNative_spec u v)

theorem RationalModIntegerNativeCorrect_proven : RationalModIntegerNativeCorrect :=
  rational_mod_from_native_law
    (fun {a b} (u : JInt a) (v : JInt b) => remainingRemainderModNative_spec u v)

theorem IntegerRemRationalNativeCorrect_proven : IntegerRemRationalNativeCorrect :=
  integer_rem_from_native_laws
    (fun {a b} (u : JInt a) (v : JInt b) => remainingRemainderRemNative_spec u v)
    (fun {a} (n d : JInt a) => remainingNativeConstructorForRemainders n d)

theorem IntegerModRationalNativeCorrect_proven : IntegerModRationalNativeCorrect :=
  integer_mod_from_native_laws
    (fun {a b} (u : JInt a) (v : JInt b) => remainingRemainderModNative_spec u v)
    (fun {a} (n d : JInt a) => remainingNativeConstructorForRemainders n d)

theorem NativeGcdxIdivCorrect_proven : NativeGcdxIdivCorrect := by
  intro t p x c hx _
  exact remainingIdivOutcome t p x c hx


theorem RationalComplexDivisionCorrect_proven :
    JuliaLean.Proofs.base.rational.Models1Group20.RationalComplexDivisionCorrect := by
  intro t s x y hx hre him
  exact complex_rational_division_contract t s x y hx hre him

theorem NativeRationalGcdxCorrect_proven : NativeRationalGcdxCorrect := by
  intro t s x y hx hy
  exact remainingRationalGcdxOutcome x y hx hy

theorem manual_float_identityRegisteredReasonable_proven :
    JuliaLean.Statements.rational.Layer11.manual_float_identityReasonable := by
  intro s t a b
  intros
  apply remainingManualIdentityFromConversions remainingNativeFloatSmall s t a b <;> assumption

theorem RationalComplexDivisionCorrectReasonable_registered_proven :
    JuliaLean.Proofs.base.rational.Models1Group20.RationalComplexDivisionCorrectReasonable :=
  JuliaLean.Proofs.base.rational.Models1Group20.RationalComplexDivisionCorrectReasonable_weaken
    RationalComplexDivisionCorrect_proven

theorem RationalRemIntegerNativeCorrectReasonable_registered_proven :
    JuliaLean.Proofs.base.rational.Models1Group20.RationalRemIntegerNativeCorrectReasonable :=
  JuliaLean.Proofs.base.rational.Models1Group20.RationalRemIntegerNativeCorrectReasonable_weaken
    RationalRemIntegerNativeCorrect_proven

theorem RationalModIntegerNativeCorrectReasonable_registered_proven :
    JuliaLean.Proofs.base.rational.Models1Group20.RationalModIntegerNativeCorrectReasonable :=
  JuliaLean.Proofs.base.rational.Models1Group20.RationalModIntegerNativeCorrectReasonable_weaken
    RationalModIntegerNativeCorrect_proven

theorem IntegerRemRationalNativeCorrectReasonable_registered_proven :
    JuliaLean.Proofs.base.rational.Models1Group20.IntegerRemRationalNativeCorrectReasonable :=
  JuliaLean.Proofs.base.rational.Models1Group20.IntegerRemRationalNativeCorrectReasonable_weaken
    IntegerRemRationalNativeCorrect_proven

theorem IntegerModRationalNativeCorrectReasonable_registered_proven :
    JuliaLean.Proofs.base.rational.Models1Group20.IntegerModRationalNativeCorrectReasonable :=
  JuliaLean.Proofs.base.rational.Models1Group20.IntegerModRationalNativeCorrectReasonable_weaken
    IntegerModRationalNativeCorrect_proven

theorem NativeRationalGcdxCorrectReasonable_registered_proven :
    JuliaLean.Proofs.base.rational.Models1Group20.NativeRationalGcdxCorrectReasonable :=
  JuliaLean.Proofs.base.rational.Models1Group20.NativeRationalGcdxCorrectReasonable_weaken
    NativeRationalGcdxCorrect_proven

theorem NativeGcdxIdivCorrectReasonable_registered_proven :
    JuliaLean.Proofs.base.rational.Models1Group20.NativeGcdxIdivCorrectReasonable :=
  JuliaLean.Proofs.base.rational.Models1Group20.NativeGcdxIdivCorrectReasonable_weaken
    NativeGcdxIdivCorrect_proven

end JuliaLean.Proofs.base.rational.RemainingPart2
