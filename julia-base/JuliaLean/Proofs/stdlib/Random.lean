import JuliaLean.Core
import JuliaLean.Registry.Types
import JuliaLean.stdlib.Random.src.generation
import JuliaLean.stdlib.Random.src.misc
import JuliaLean.Proofs.stdlib.Random.contracts
import JuliaLean.Proofs.stdlib.Random.src.generation.count
import JuliaLean.Proofs.stdlib.Random.src.generation.ndl
import JuliaLean.Proofs.stdlib.Random.src.generation.fast
import JuliaLean.Proofs.stdlib.Random.src.misc.permutation
import JuliaLean.Proofs.stdlib.Random.refutations
import JuliaLean.Proofs.stdlib.Random.validation
import JuliaLean.Reasonable.Array

namespace JuliaLean.RandomSampling

open JuliaLean.Registry
open JuliaLean JuliaLean.Float JuliaLean.Reasonable

private theorem wrapInt_i64_eq {x : Int} (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x ≤ 2 ^ 63 - 1) :
    wrapInt .i64 x = x := by
  simp [wrapInt, IntTy.signed, IntTy.bits]
  omega

private theorem wrapInt_u64_eq {x : Int} (hlo : 0 ≤ x) (hhi : x ≤ 2 ^ 64 - 1) :
    wrapInt .u64 x = x := by
  simp [wrapInt, IntTy.signed, IntTy.bits]
  omega

private theorem wrapInt_i64_wrapInt_u64 (x : Int) :
    wrapInt .i64 (wrapInt .u64 x) = wrapInt .i64 x := by
  simp only [wrapInt, IntTy.signed, IntTy.bits, Bool.false_eq_true, ↓reduceIte]
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem tmod_bounds_of_pos {x y : Int} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ x.tmod y ∧ x.tmod y ≤ x := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hx
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hy)
  change 0 ≤ ((m % n : Nat) : Int) ∧ ((m % n : Nat) : Int) ≤ (m : Int)
  exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.mod_le m n)⟩

private theorem tdiv_bounds_of_pos {x y : Int} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ x.tdiv y ∧ x.tdiv y ≤ x := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hx
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hy)
  change 0 ≤ ((m / n : Nat) : Int) ∧ ((m / n : Nat) : Int) ≤ (m : Int)
  exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.div_le_self m n)⟩

private theorem num_cast_i64 (v : JInt64) :
    Ranges.Num.cast (.bit .i64) ⟨.bit .i64, v⟩ = .ok ⟨.bit .i64, v⟩ := by
  simp [Ranges.Num.cast, Ranges.Num.val, JInt.convert, v.property, bind, Except.bind, pure, Except.pure]

private theorem num_cast_u64 (v : JInt .u64) :
    Ranges.Num.cast (.bit .u64) ⟨.bit .u64, v⟩ = .ok ⟨.bit .u64, v⟩ := by
  simp [Ranges.Num.cast, Ranges.Num.val, JInt.convert, v.property, bind, Except.bind, pure, Except.pure]

private theorem num_sub_i64 (x y : JInt64) :
    Ranges.Num.sub ⟨.bit .i64, x⟩ ⟨.bit .i64, y⟩ =
      ⟨.bit .i64, JInt.wrap .i64 (x.val - y.val)⟩ := by
  have hx : wrapInt .i64 x.val = x.val := wrapInt_of_inRange .i64 x.val x.property
  have hy : wrapInt .i64 y.val = y.val := wrapInt_of_inRange .i64 y.val y.property
  change (⟨.bit .i64, JInt.wrap .i64 x.val - JInt.wrap .i64 y.val⟩ : Ranges.Num) = _
  congr 1
  apply Subtype.ext
  change wrapInt .i64 (wrapInt .i64 x.val - wrapInt .i64 y.val) = wrapInt .i64 (x.val - y.val)
  rw [hx, hy]

private theorem num_add_i64 (x y : JInt64) :
    Ranges.Num.add ⟨.bit .i64, x⟩ ⟨.bit .i64, y⟩ =
      ⟨.bit .i64, JInt.wrap .i64 (x.val + y.val)⟩ := by
  have hx : wrapInt .i64 x.val = x.val := wrapInt_of_inRange .i64 x.val x.property
  have hy : wrapInt .i64 y.val = y.val := wrapInt_of_inRange .i64 y.val y.property
  change (⟨.bit .i64, JInt.wrap .i64 x.val + JInt.wrap .i64 y.val⟩ : Ranges.Num) = _
  congr 1
  apply Subtype.ext
  change wrapInt .i64 (wrapInt .i64 x.val + wrapInt .i64 y.val) = wrapInt .i64 (x.val + y.val)
  rw [hx, hy]

private theorem num_neg_i64 (x : JInt64) :
    Ranges.Num.neg ⟨.bit .i64, x⟩ = ⟨.bit .i64, JInt.wrap .i64 (-x.val)⟩ := by
  have hx : wrapInt .i64 x.val = x.val := wrapInt_of_inRange .i64 x.val x.property
  change (⟨.bit .i64, -(JInt.wrap .i64 x.val)⟩ : Ranges.Num) = _
  congr 1
  apply Subtype.ext
  change wrapInt .i64 (-wrapInt .i64 x.val) = wrapInt .i64 (-x.val)
  rw [hx]

private theorem num_flipsign_i64 (x s : JInt64) :
    Ranges.Num.flipsign ⟨.bit .i64, x⟩ ⟨.bit .i64, s⟩ =
      if s.val < 0 then ⟨.bit .i64, JInt.wrap .i64 (-x.val)⟩ else ⟨.bit .i64, x⟩ := by
  change (if s.val < 0 then Ranges.Num.neg ⟨.bit .i64, x⟩ else ⟨.bit .i64, x⟩) = _
  split
  · exact num_neg_i64 x
  · rfl

private theorem num_unsigned_i64 (x : JInt64) :
    Ranges.Num.unsigned ⟨.bit .i64, x⟩ = ⟨.bit .u64, JInt.wrap .u64 x.val⟩ := rfl

private theorem num_rem_i64 (x y : JInt64) (hy : y.val ≠ 0) :
    Ranges.Num.rem ⟨.bit .i64, x⟩ ⟨.bit .i64, y⟩ =
      .ok ⟨.bit .i64, JInt.wrap .i64 (x.val.tmod y.val)⟩ := by
  have hx : wrapInt .i64 x.val = x.val := wrapInt_of_inRange .i64 x.val x.property
  have hyw : wrapInt .i64 y.val = y.val := wrapInt_of_inRange .i64 y.val y.property
  change Ranges.Num.primitiveDivRem true ⟨.bit .i64, x⟩ ⟨.bit .i64, y⟩ = _
  unfold Ranges.Num.primitiveDivRem
  change (do
    let a ← Ranges.Num.cast (.bit .i64) ⟨.bit .i64, x⟩
    let b ← Ranges.Num.cast (.bit .i64) ⟨.bit .i64, y⟩
    let z ← JInt.remInt (JInt.wrap .i64 a.val) (JInt.wrap .i64 b.val)
    pure (⟨.bit .i64, z⟩ : Ranges.Num)) = _
  rw [num_cast_i64, num_cast_i64]
  simp only [bind, Except.bind, pure, Except.pure, Ranges.Num.val, JInt.remInt]
  have hyw' : (JInt.wrap .i64 y.val).val = y.val := hyw
  have hxw' : (JInt.wrap .i64 x.val).val = x.val := hx
  simp only [hyw', hxw', hy, ↓reduceIte]

private theorem steprangeLast_reasonable_nonempty (a s b : JInt64) (z : Ranges.Num)
    (ha : ReasonableJInt a) (hs : ReasonableJInt s) (hb : ReasonableJInt b)
    (hz : Ranges.steprangeLast ⟨.bit .i64, a⟩ ⟨.bit .i64, s⟩ ⟨.bit .i64, b⟩ = .ok z)
    (hne : Ranges.isEmpty ⟨.step, ⟨.bit .i64, a⟩, ⟨.bit .i64, s⟩, z⟩ = false) :
    ∃ zv : JInt64, z = ⟨.bit .i64, zv⟩ ∧ s.val ≠ 0 ∧
      (0 < s.val → 0 ≤ zv.val - a.val ∧ zv.val - a.val ≤ 2 ^ 32) ∧
      (s.val < 0 → 0 ≤ a.val - zv.val ∧ a.val - zv.val ≤ 2 ^ 32) := by
  have ha' : -(2 ^ 31 : Int) ≤ a.val ∧ a.val ≤ 2 ^ 31 := by
    unfold ReasonableJInt ReasonableInt at ha; omega
  have hs' : -(2 ^ 31 : Int) ≤ s.val ∧ s.val ≤ 2 ^ 31 := by
    unfold ReasonableJInt ReasonableInt at hs; omega
  have hb' : -(2 ^ 31 : Int) ≤ b.val ∧ b.val ≤ 2 ^ 31 := by
    unfold ReasonableJInt ReasonableInt at hb; omega
  unfold Ranges.steprangeLast at hz
  split at hz
  · cases hz
  · rename_i hs0
    have hs0 : s.val ≠ 0 := hs0
    split at hz
    · rename_i hba
      have hba : b.val = a.val := hba
      cases hz
      refine ⟨b, rfl, hs0, ?_, ?_⟩ <;> intro _ <;> omega
    · rename_i hba
      have hba : b.val ≠ a.val := hba
      split at hz
      · unfold Ranges.steprangeLastEmpty at hz
        change (Ranges.Num.cast (.bit .i64)
          (if s.val > 0 then Ranges.Num.sub ⟨.bit .i64, a⟩ ⟨.bit .i64, JInt.wrap .i64 1⟩
           else Ranges.Num.add ⟨.bit .i64, a⟩ ⟨.bit .i64, JInt.wrap .i64 1⟩)) = .ok z at hz
        by_cases hsp : s.val > 0
        · simp only [hsp, ↓reduceIte, num_sub_i64, num_cast_i64] at hz
          cases hz
          have hsub : (JInt.wrap .i64 (a.val - (JInt.wrap .i64 1).val)).val = a.val - 1 := by
            change wrapInt .i64 (a.val - wrapInt .i64 1) = a.val - 1
            rw [wrapInt_i64_eq (x := 1) (by omega) (by omega),
                wrapInt_i64_eq (x := a.val - 1) (by omega) (by omega)]
          simp [Ranges.isEmpty, Ranges.Num.eq, Ranges.Num.val, hsub, hsp] at hne
          omega
        · simp only [hsp, ↓reduceIte, num_add_i64, num_cast_i64] at hz
          cases hz
          have hadd : (JInt.wrap .i64 (a.val + (JInt.wrap .i64 1).val)).val = a.val + 1 := by
            change wrapInt .i64 (a.val + wrapInt .i64 1) = a.val + 1
            rw [wrapInt_i64_eq (x := 1) (by omega) (by omega),
                wrapInt_i64_eq (x := a.val + 1) (by omega) (by omega)]
          simp [Ranges.isEmpty, Ranges.Num.eq, Ranges.Num.val, hadd, hsp] at hne
          omega
      · rename_i hdir
        have hdirF : (decide (s.val > 0) != decide (b.val > a.val)) = false :=
          Bool.eq_false_iff.mpr hdir
        by_cases hgt : b.val > a.val
        · have hsp : 0 < s.val := by
            simp [hgt] at hdirF; omega
          simp only [Ranges.Num.val, hgt, ↓reduceIte, num_sub_i64] at hz
          have hdiff : (JInt.wrap .i64 (b.val - a.val)).val = b.val - a.val :=
            wrapInt_i64_eq (by omega) (by omega)
          have hdiffNonneg : ¬ (JInt.wrap .i64 (b.val - a.val)).val < 0 := by omega
          simp only [Ranges.NType.signed, IntTy.signed, hdiffNonneg, decide_false,
            Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            num_rem_i64 _ _ hs0, bind, Except.bind, num_cast_i64, num_sub_i64] at hz
          cases hz
          have htb := tmod_bounds_of_pos (x := b.val - a.val) (y := s.val) (by omega) hsp
          have hrem : (JInt.wrap .i64 ((JInt.wrap .i64 (b.val - a.val)).val.tmod s.val)).val =
              (b.val - a.val).tmod s.val := by
            rw [hdiff]
            exact wrapInt_i64_eq (by omega) (by omega)
          have hzval : (JInt.wrap .i64 (b.val -
              (JInt.wrap .i64 ((JInt.wrap .i64 (b.val - a.val)).val.tmod s.val)).val)).val =
              b.val - (b.val - a.val).tmod s.val := by
            rw [hrem]
            exact wrapInt_i64_eq (by omega) (by omega)
          refine ⟨_, rfl, hs0, ?_, ?_⟩
          · intro _; rw [hzval]; omega
          · intro _; omega
        · have hsn : s.val < 0 := by
            simp [hgt] at hdirF; omega
          simp only [Ranges.Num.val, hgt, ↓reduceIte, num_sub_i64, num_neg_i64] at hz
          have hdiff : (JInt.wrap .i64 (a.val - b.val)).val = a.val - b.val :=
            wrapInt_i64_eq (by omega) (by omega)
          have hdiffNonneg : ¬ (JInt.wrap .i64 (a.val - b.val)).val < 0 := by omega
          have hst : (JInt.wrap .i64 (-s.val)).val = -s.val :=
            wrapInt_i64_eq (by omega) (by omega)
          have hstNe : (JInt.wrap .i64 (-s.val)).val ≠ 0 := by omega
          simp only [Ranges.NType.signed, IntTy.signed, hdiffNonneg, decide_false,
            Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            num_rem_i64 _ _ hstNe, bind, Except.bind, num_cast_i64, num_add_i64] at hz
          cases hz
          have htb := tmod_bounds_of_pos (x := a.val - b.val) (y := -s.val) (by omega) (by omega)
          have hrem : (JInt.wrap .i64 ((JInt.wrap .i64 (a.val - b.val)).val.tmod
              (JInt.wrap .i64 (-s.val)).val)).val = (a.val - b.val).tmod (-s.val) := by
            rw [hdiff, hst]
            exact wrapInt_i64_eq (by omega) (by omega)
          have hzval : (JInt.wrap .i64 (b.val +
              (JInt.wrap .i64 ((JInt.wrap .i64 (a.val - b.val)).val.tmod
                (JInt.wrap .i64 (-s.val)).val)).val)).val =
              b.val + (a.val - b.val).tmod (-s.val) := by
            rw [hrem]
            exact wrapInt_i64_eq (by omega) (by omega)
          refine ⟨_, rfl, hs0, ?_, ?_⟩
          · intro _; omega
          · intro _; rw [hzval]; omega

private theorem num_div_u64_i64 (u : JInt .u64) (s : JInt64)
    (hu : 0 ≤ u.val ∧ u.val ≤ 2 ^ 32) (hs : ReasonableJInt s) (hs0 : s.val ≠ 0) :
    let absS : Int := if s.val < 0 then -s.val else s.val
    let qv : Int := u.val.tdiv absS
    Ranges.Num.div ⟨.bit .u64, u⟩ ⟨.bit .i64, s⟩ =
      .ok ⟨.bit .u64, JInt.wrap .u64 (if s.val < 0 then -qv else qv)⟩ := by
  intro absS qv
  have hs' : -(2 ^ 31 : Int) ≤ s.val ∧ s.val ≤ 2 ^ 31 := by
    unfold ReasonableJInt ReasonableInt at hs; omega
  have habsS : 1 ≤ absS ∧ absS ≤ 2 ^ 31 := by
    dsimp only [absS]; split <;> omega
  have hqv : 0 ≤ qv ∧ qv ≤ 2 ^ 32 := by
    have h := tdiv_bounds_of_pos (x := u.val) (y := absS) hu.1 (by omega)
    exact ⟨h.1, by omega⟩
  have hufs : Ranges.Num.unsigned (Ranges.Num.flipsign ⟨.bit .i64, s⟩ ⟨.bit .i64, s⟩) =
      ⟨.bit .u64, JInt.wrap .u64 absS⟩ := by
    rw [num_flipsign_i64]
    dsimp only [absS]
    split
    · rw [num_unsigned_i64]
      congr 1; apply Subtype.ext
      change wrapInt .u64 (wrapInt .i64 (-s.val)) = wrapInt .u64 (-s.val)
      rw [wrapInt_i64_eq (by omega) (by omega)]
    · exact num_unsigned_i64 s
  have huw : wrapInt .u64 u.val = u.val := wrapInt_of_inRange .u64 u.val u.property
  have habsSw : wrapInt .u64 absS = absS := wrapInt_u64_eq (by omega) (by omega)
  have hprim : Ranges.Num.primitiveDivRem false ⟨.bit .u64, u⟩ ⟨.bit .u64, JInt.wrap .u64 absS⟩ =
      .ok ⟨.bit .u64, JInt.wrap .u64 qv⟩ := by
    unfold Ranges.Num.primitiveDivRem
    change (do
      let a ← Ranges.Num.cast (.bit .u64) ⟨.bit .u64, u⟩
      let b ← Ranges.Num.cast (.bit .u64) ⟨.bit .u64, JInt.wrap .u64 absS⟩
      let z ← JInt.div (JInt.wrap .u64 a.val) (JInt.wrap .u64 b.val)
      pure (⟨.bit .u64, z⟩ : Ranges.Num)) = _
    rw [num_cast_u64, num_cast_u64]
    simp only [bind, Except.bind, pure, Except.pure, Ranges.Num.val, JInt.div, IntTy.signed,
      Bool.false_eq_true, false_and, ↓reduceIte]
    have hbv : (JInt.wrap .u64 (JInt.wrap .u64 absS).val).val = absS := by
      change wrapInt .u64 (wrapInt .u64 absS) = absS
      rw [habsSw, habsSw]
    have hav : (JInt.wrap .u64 u.val).val = u.val := huw
    simp only [hbv, hav, show absS ≠ 0 by omega, ↓reduceIte, qv]
  change (do
    let q ← Ranges.Num.primitiveDivRem false ⟨.bit .u64, u⟩
      (Ranges.Num.unsigned (Ranges.Num.flipsign ⟨.bit .i64, s⟩ ⟨.bit .i64, s⟩))
    pure (Ranges.Num.unsigned (Ranges.Num.flipsign (Ranges.Num.lit q.ty.signedType q.val) ⟨.bit .i64, s⟩))) = _
  rw [hufs, hprim]
  simp only [bind, Except.bind, pure, Except.pure]
  change Except.ok (Ranges.Num.unsigned (Ranges.Num.flipsign
    ⟨.bit .i64, JInt.wrap .i64 (JInt.wrap .u64 qv).val⟩ ⟨.bit .i64, s⟩)) = _
  have hqvU : (JInt.wrap .u64 qv).val = qv := wrapInt_u64_eq (by omega) (by omega)
  rw [hqvU, num_flipsign_i64]
  congr 1
  split
  · rw [num_unsigned_i64]
    congr 1; apply Subtype.ext
    change wrapInt .u64 (wrapInt .i64 (-(wrapInt .i64 qv))) = wrapInt .u64 (-qv)
    rw [wrapInt_i64_eq (x := qv) (by omega) (by omega),
        wrapInt_i64_eq (x := -qv) (by omega) (by omega)]
  · rw [num_unsigned_i64]
    congr 1; apply Subtype.ext
    change wrapInt .u64 (wrapInt .i64 qv) = wrapInt .u64 qv
    rw [wrapInt_i64_eq (x := qv) (by omega) (by omega)]

def StepRangeSamplerNonemptyReasonable : Prop :=
  ∀ (a s b : JInt64) (r : Ranges.Rng),
    ReasonableJInt a → ReasonableJInt s → ReasonableJInt b →
    Ranges.stepRange ⟨.bit .i64, a⟩ ⟨.bit .i64, s⟩ ⟨.bit .i64, b⟩ = .ok r →
    Ranges.isEmpty r = false → ∀ e, stepRangeSampler r ≠ .error e

theorem StepRangeSamplerNonemptyReasonable_weaken (h : StepRangeSamplerNonempty) :
    StepRangeSamplerNonemptyReasonable :=
  fun a s b r _ _ _ => h a s b r

theorem StepRangeSamplerNonemptyReasonable_proven : StepRangeSamplerNonemptyReasonable := by
  intro a s b r ha hs hb hsr hne e
  unfold Ranges.stepRange at hsr
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hsr
  cases hz : Ranges.steprangeLast ⟨.bit .i64, a⟩ ⟨.bit .i64, s⟩ ⟨.bit .i64, b⟩ with
  | error err => simp [hz] at hsr
  | ok z =>
    simp only [hz] at hsr
    cases hsr
    obtain ⟨zv, rfl, hs0, hpos, hneg⟩ :=
      steprangeLast_reasonable_nonempty a s b z ha hs hb hz hne
    let d : Int := if s.val < 0 then a.val - zv.val else zv.val - a.val
    have hd : 0 ≤ d ∧ d ≤ 2 ^ 32 := by
      dsimp only [d]; split
      · exact hneg (by assumption)
      · exact hpos (by omega)
    let absS : Int := if s.val < 0 then -s.val else s.val
    let qv : Int := d.tdiv absS
    have habsS : 1 ≤ absS ∧ absS ≤ 2 ^ 31 := by
      have hs' : -(2 ^ 31 : Int) ≤ s.val ∧ s.val ≤ 2 ^ 31 := by
        unfold ReasonableJInt ReasonableInt at hs; omega
      dsimp only [absS]; split <;> omega
    have hqv : 0 ≤ qv ∧ qv ≤ 2 ^ 32 := by
      have h := tdiv_bounds_of_pos (x := d) (y := absS) hd.1 (by omega)
      exact ⟨h.1, by omega⟩
    have hdiff_fs :
        Ranges.Num.flipsign (Ranges.Num.sub ⟨.bit .i64, zv⟩ ⟨.bit .i64, a⟩) ⟨.bit .i64, s⟩ =
          ⟨.bit .i64, JInt.wrap .i64 d⟩ := by
      rw [num_sub_i64, num_flipsign_i64]
      dsimp only [d]
      split
      · congr 1; apply Subtype.ext
        have hsub : -(2 ^ 32 : Int) ≤ zv.val - a.val ∧ zv.val - a.val ≤ 0 := by
          have := hneg (by assumption); omega
        change wrapInt .i64 (-wrapInt .i64 (zv.val - a.val)) = wrapInt .i64 (a.val - zv.val)
        rw [wrapInt_i64_eq (x := zv.val - a.val) (by omega) (by omega)]
        congr 1; omega
      · rfl
    have hdiff_u :
        Ranges.Num.unsigned
          (Ranges.Num.flipsign (Ranges.Num.sub ⟨.bit .i64, zv⟩ ⟨.bit .i64, a⟩) ⟨.bit .i64, s⟩) =
          ⟨.bit .u64, JInt.wrap .u64 d⟩ := by
      rw [hdiff_fs, num_unsigned_i64]
      congr 1; apply Subtype.ext
      change wrapInt .u64 (wrapInt .i64 d) = wrapInt .u64 d
      rw [wrapInt_i64_eq (x := d) (by omega) (by omega)]
    have hu_val : (JInt.wrap .u64 d).val = d := wrapInt_u64_eq (by omega) (by omega)
    have hdiv := num_div_u64_i64 (JInt.wrap .u64 d) s (by rw [hu_val]; exact hd) hs hs0
    simp only [hu_val] at hdiv
    have hlen : Ranges.length ⟨.step, ⟨.bit .i64, a⟩, ⟨.bit .i64, s⟩, ⟨.bit .i64, zv⟩⟩ =
        .ok ⟨.bit .i64, JInt.wrap .i64 (qv + 1)⟩ := by
      unfold Ranges.length
      simp only [Ranges.first, Ranges.last, Ranges.step,
        show (Ranges.RangeKind.step = .oneTo) = false by decide,
        show (Ranges.NType.bit .i64).small = false by decide,
        show (Ranges.NType.bit .i64 = .bool) = false by decide,
        ne_eq, not_true_eq_false, Bool.false_eq_true, ↓reduceIte, hne,
        hdiff_u, hdiv, bind, Except.bind, pure, Except.pure]
      have hlit : Ranges.Num.lit (Ranges.Num.sub ⟨.bit .i64, zv⟩ ⟨.bit .i64, a⟩).ty
          (⟨.bit .u64, JInt.wrap .u64 (if s.val < 0 then -qv else qv)⟩ : Ranges.Num).val =
          ⟨.bit .i64, JInt.wrap .i64 (if s.val < 0 then -qv else qv)⟩ := by
        rw [num_sub_i64]
        simp only [Ranges.Num.lit, Ranges.Num.val]
        congr 1; apply Subtype.ext
        exact wrapInt_i64_wrapInt_u64 _
      rw [hlit]
      have hfq : Ranges.Num.flipsign ⟨.bit .i64, JInt.wrap .i64 (if s.val < 0 then -qv else qv)⟩
          ⟨.bit .i64, s⟩ = ⟨.bit .i64, JInt.wrap .i64 qv⟩ := by
        rw [num_flipsign_i64]
        split
        · congr 1; apply Subtype.ext
          change wrapInt .i64 (-wrapInt .i64 (-qv)) = wrapInt .i64 qv
          rw [wrapInt_i64_eq (x := -qv) (by omega) (by omega), Int.neg_neg]
        · rfl
      rw [hfq]
      simp only [Ranges.Num.one, Ranges.Num.lit, num_add_i64]
      congr 2; apply Subtype.ext
      change wrapInt .i64 (wrapInt .i64 qv + wrapInt .i64 1) = wrapInt .i64 (qv + 1)
      rw [wrapInt_i64_eq (x := qv) (by omega) (by omega),
          wrapInt_i64_eq (x := 1) (by omega) (by omega)]
    unfold stepRangeSampler
    rw [hlen]
    simp only [bind, Except.bind, Ranges.Num.val, ndlSampler]
    have h1 : (JInt.lit .i64 1).val = 1 := wrapInt_i64_eq (x := 1) (by omega) (by omega)
    have h2 : (JInt.wrap .i64 (JInt.wrap .i64 (qv + 1)).val).val = qv + 1 := by
      change wrapInt .i64 (wrapInt .i64 (qv + 1)) = qv + 1
      rw [wrapInt_i64_eq (x := qv + 1) (by omega) (by omega),
          wrapInt_i64_eq (x := qv + 1) (by omega) (by omega)]
    have hnotlt : ¬ (JInt.wrap .i64 (JInt.wrap .i64 (qv + 1)).val).val < (JInt.lit .i64 1).val := by
      omega
    simp [hnotlt]

def RandstringCharacterLengthReasonable : Prop :=
  ∀ (σ : Type) (g : Rng σ) (fuel : Nat) (chars : List UInt8) (n : Nat) (st : σ)
    (bytes : List UInt8) (st' : σ),
    ReasonableArray [(1, chars.length)] chars.length → ReasonableInt (n : Int) →
    chars ≠ [] → n < 2 ^ 40 →
    randstringBytes g fuel chars n st = some (.ok (bytes, st')) →
    ∀ h : bytes.length < 2 ^ 62, (Strings.length ⟨bytes, h⟩).val = n

theorem RandstringCharacterLengthReasonable_weaken (h : RandstringCharacterLength) :
    RandstringCharacterLengthReasonable :=
  fun σ g fuel chars n st bytes st' _ _ => h σ g fuel chars n st bytes st'

theorem RandstringCharacterLengthReasonable_refuted : ¬ RandstringCharacterLengthReasonable := by
  intro h
  have hh := h Nat alternatingRng 0 [0xc3, 0xa9] 2 0 [0xc3, 0xa9] 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  revert hh
  decide

def StringSamplerAcceptsValidReasonable : Prop :=
  ∀ (s : Strings.JStr) (i : JInt64),
    ReasonableInt (s.bytes.length : Int) → ReasonableJInt i →
    1 ≤ i.val → i.val ≤ (Strings.ncodeunits s).val →
    isvalidUnsafe s i = Strings.isvalidAt s i

theorem StringSamplerAcceptsValidReasonable_weaken (h : StringSamplerAcceptsValid) :
    StringSamplerAcceptsValidReasonable :=
  fun s i _ _ => h s i

theorem StringSamplerAcceptsValidReasonable_refuted : ¬ StringSamplerAcceptsValidReasonable := by
  intro h
  have hh := h ⟨[0x80], by decide⟩ (JInt.lit .i64 1)
    (by decide) (by decide) (by decide) (by decide)
  revert hh
  decide

def RandsubseqTotalReasonable : Prop :=
  ∀ (σ : Type) (g : Rng σ) (fuel : Nat) (A : List Int) (p : F64) (st : σ)
    (res : Jl (List Int × σ)),
    ReasonableArray [(1, A.length)] A.length → ReasonableF64 p →
    A.length < 2 ^ 40 → F64.le F64.zero p = true → F64.le p F64.one = true →
    randsubseq g fuel A p st = some res → ∃ S st', res = .ok (S, st')

theorem RandsubseqTotalReasonable_weaken (h : RandsubseqTotal) : RandsubseqTotalReasonable :=
  fun σ g fuel A p st res _ _ => h σ g fuel A p st res

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem RandsubseqTotalReasonable_refuted : ¬ RandsubseqTotalReasonable := by
  intro h
  have hrun : randsubseq zeroRng 1 [10, 20, 30] (F64.ofBits 0x3fb999999999999a) () =
      some (.error .boundsError) := by decide
  obtain ⟨_, _, hc⟩ := h Unit zeroRng 1 [10, 20, 30] (F64.ofBits 0x3fb999999999999a) ()
    (.error .boundsError) (by decide) (by decide) (by decide) (by decide) (by decide) hrun
  cases hc

/-- Registry entries of this area. -/
def entries : List Entry := [
  -- refuted
  { id := "randomsampling-steprange-full-width", juliaFile := "stdlib/Random/src/generation.jl"
    juliaFns := ["rand(::AbstractRNG, ::StepRange)", "Sampler(::Type, ::AbstractArray, ::Repetition)"]
    statement := "For every non-empty StepRange{Int,Int} r, building the sampler of rand(rng, r) does not throw."
    source := "stdlib/Random/src/Random.jl:326-330 (rand picks from any indexable collection)"
    status := .refuted, prop := ``StepRangeSamplerNonempty, thm := some ``stepRangeSamplerNonempty_refuted
    rprop := some ``StepRangeSamplerNonemptyReasonable, rweaken := some ``StepRangeSamplerNonemptyReasonable_weaken
    rstatus := .proven, rthm := some ``StepRangeSamplerNonemptyReasonable_proven
    issue := "none found (queries: rand StepRange typemin typemax, rand full range StepRange, rand collection must be non-empty range, rand range overflow, Random StepRange, PR rand StepRange)"
    notes := "rand(Xoshiro(1), typemin(Int):1:typemax(Int)) throws ArgumentError(\"collection must be non-empty\"): the index sampler is 1:length(r) and length wraps to 0. The UnitRange typemin(Int):typemax(Int) works. Root cause is the wrapped length (Ranges)." },
  { id := "randomsampling-string-continuation", juliaFile := "stdlib/Random/src/generation.jl"
    juliaFns := ["rand(::AbstractRNG, ::AbstractString)", "isvalid_unsafe(::String, ::Int)"]
    statement := "The single-draw String sampler accepts exactly the byte positions i with isvalid(s, i), the positions of the characters iteration yields."
    source := "stdlib/Random/src/Random.jl:326-335 (a string is a collection of characters)"
    status := .refuted, prop := ``StringSamplerAcceptsValid, thm := some ``stringSamplerAcceptsValid_refuted
    rprop := some ``StringSamplerAcceptsValidReasonable, rweaken := some ``StringSamplerAcceptsValidReasonable_weaken
    rstatus := .refuted, rthm := some ``StringSamplerAcceptsValidReasonable_refuted
    issue := "none found (queries: rand invalid string, rand String, rand string invalid UTF-8, rand String continuation, rand malformed string, rand AbstractString, rand string hang, PR rand string)"
    notes := "String(UInt8[0x80]): isvalid(s, 1) but the sampler rejects position 1, so rand loops forever; rand on \"a\\x80\" never returns '\\x80'." },
  { id := "randomsampling-randsubseq-zero", juliaFile := "stdlib/Random/src/misc.jl"
    juliaFns := ["randsubseq(::AbstractRNG, ::AbstractArray, ::Real)", "randexp(::AbstractRNG)"]
    statement := "randsubseq(rng, A, p) with 0 <= p <= 1 never throws, for every RNG."
    source := "stdlib/Random/src/misc.jl:170-175 (randsubseq docstring)"
    status := .refuted, prop := ``RandsubseqTotal, thm := some ``randsubseqTotal_refuted
    rprop := some ``RandsubseqTotalReasonable, rweaken := some ``RandsubseqTotalReasonable_weaken
    rstatus := .refuted, rthm := some ``RandsubseqTotalReasonable_refuted
    issue := "none found (queries: randsubseq zero randexp, randsubseq, randsubseq BoundsError, PR randsubseq)"
    notes := "With an RNG returning zero words, randexp returns 0.0, the skip ceil(Int, 0.0) is 0 and randsubseq indexes A[0] (BoundsError). A zero 52-bit word has probability 2^-52 per exponential draw." },
  { id := "randomsampling-randstring-uint8-length", juliaFile := "stdlib/Random/src/misc.jl"
    juliaFns := ["randstring(::AbstractRNG, ::Vector{UInt8}, ::Int)"]
    statement := "randstring(rng, chars::Vector{UInt8}, n) returns a string of length n."
    source := "stdlib/Random/src/misc.jl:46-47,63-66 (randstring docstring)"
    status := .refuted, prop := ``RandstringCharacterLength, thm := some ``randstringCharacterLength_refuted
    rprop := some ``RandstringCharacterLengthReasonable, rweaken := some ``RandstringCharacterLengthReasonable_weaken
    rstatus := .refuted, rthm := some ``RandstringCharacterLengthReasonable_refuted
    issue := "none found (queries: randstring UInt8 length, randstring UTF, randstring length, PR randstring UInt8)"
    notes := "randstring(rng, UInt8[0xc3, 0xa9], 2) can return \"é\", of length 1: the UInt8 path writes bytes. Documentation finding (P3)." },
  -- proven
  { id := "randomsampling-ndl-in-range", juliaFile := "stdlib/Random/src/generation.jl"
    juliaFns := ["rand(::AbstractRNG, ::UnitRange{T}) for T of at most 64 bits", "SamplerRangeNDL"]
    statement := "For every BitInteger type of at most 64 bits, every a <= b (including typemin:typemax) and every RNG, rand(rng, a:b) returns a value in a:b and never throws."
    source := "stdlib/Random/src/Random.jl:326-330 (rand docstring)", status := .proven
    prop := ``NdlInRange, thm := some ``ndlInRange_proven },
  { id := "randomsampling-ndl-uniform", juliaFile := "stdlib/Random/src/generation.jl"
    juliaFns := ["rand(::AbstractRNG, ::SamplerRangeNDL)", "rand_unlikely"]
    statement := "rand(rng, a:b) (types up to 64 bits) returns the value of the first word its acceptance test accepts, accepted words yield only values in a:b, and every value of a:b is yielded by the same positive number of uint_sup(T) words."
    source := "stdlib/Random/src/generation.jl:370-407 (Lemire's nearly divisionless method, arXiv:1805.10941)"
    status := .proven, prop := ``NdlUniform, thm := some ``ndlUniform_proven
    notes := "Equal counts per value make the result exactly uniform for independent uniform words." },
  { id := "randomsampling-fast128-uniform", juliaFile := "stdlib/Random/src/generation.jl"
    juliaFns := ["rand(::AbstractRNG, ::UnitRange{Int128})", "rand(::AbstractRNG, ::UnitRange{UInt128})", "SamplerRangeFast"]
    statement := "For Int128/UInt128 and every a <= b (including typemin:typemax), rand(rng, a:b) returns a value in a:b, is rejection sampling on UInt64 or UInt128 words, and every value is yielded by the same positive number of words."
    source := "stdlib/Random/src/Random.jl:326-330; generation.jl:247-301"
    status := .proven, prop := ``FastUniform, thm := some ``fastUniform_proven
    notes := "Modelled for RNGs with rng_native_52(rng) == UInt64 (Xoshiro, TaskLocalRNG, RandomDevice); MersenneTwister's Float64-native branches are not modelled." },
  { id := "randomsampling-empty-argerror", juliaFile := "stdlib/Random/src/generation.jl"
    juliaFns := ["SamplerRangeNDL", "SamplerRangeFast", "Sampler(::Type, ::String, ::Val{1})"]
    statement := "Sampling from an empty unit range of any BitInteger type, an empty array index range or an empty String throws ArgumentError(\"collection must be non-empty\")."
    source := "invariant; stdlib/Random/src/generation.jl:244,260,380 (empty_collection_error)"
    status := .proven, prop := ``EmptyArgumentError, thm := some ``emptyArgumentError_proven
    notes := "Also observed for empty Vector, Dict, Set, BitSet, IdDict, keys/values, String, SubString, Tuple{}, OneTo(0), BigInt, float and Char ranges, Val(1) and Val(Inf)." },
  { id := "randomsampling-randperm-perm", juliaFile := "stdlib/Random/src/misc.jl"
    juliaFns := ["randperm(::AbstractRNG, ::Int)", "randperm!"]
    statement := "For every n >= 0 and every RNG, randperm(rng, n) returns a permutation of 1:n."
    source := "stdlib/Random/src/misc.jl:295-300 (randperm docstring)", status := .proven
    prop := ``RandpermIsPerm, thm := some ``randpermIsPerm_proven },
  { id := "randomsampling-randcycle-cycle", juliaFile := "stdlib/Random/src/misc.jl"
    juliaFns := ["randcycle(::AbstractRNG, ::Int)", "randcycle!"]
    statement := "For every n >= 0 and every RNG, randcycle(rng, n) returns a permutation of 1:n in which every element is reached from 1, i.e. a single n-cycle."
    source := "stdlib/Random/src/misc.jl:369-378 (randcycle docstring)", status := .proven
    prop := ``RandcycleSingleCycle, thm := some ``randcycleSingleCycle_proven },
  { id := "randomsampling-shuffle-randperm", juliaFile := "stdlib/Random/src/misc.jl"
    juliaFns := ["shuffle!(::AbstractRNG, ::Vector{Int})", "randperm(::AbstractRNG, ::Int)"]
    statement := "For every RNG state, shuffle!(rng, v) equals v[randperm(rng, length(v))] and leaves the RNG in the same state."
    source := "stdlib/Random/src/misc.jl:237 (keep consistent with randperm!) and the identical docstring examples (misc.jl:226-233,312-319)"
    status := .proven, prop := ``ShuffleIsRandperm, thm := some ``shuffleIsRandperm_proven
    notes := "Implies shuffle! is a permutation of its input. shuffle!(::AbstractArray{Bool}) uses a different algorithm and is not covered." },
  { id := "randomsampling-char-valid", juliaFile := "stdlib/Random/src/generation.jl"
    juliaFns := ["rand(::AbstractRNG, ::Type{Char})"]
    statement := "For every RNG, rand(rng, Char) returns a valid Unicode scalar value (at most 0x10ffff, not a surrogate)."
    source := "stdlib/Random/src/Random.jl:346 (AbstractChar types sample valid Unicode scalars)", status := .proven
    prop := ``RandCharValid, thm := some ``randCharValid_proven }
]

end JuliaLean.RandomSampling
