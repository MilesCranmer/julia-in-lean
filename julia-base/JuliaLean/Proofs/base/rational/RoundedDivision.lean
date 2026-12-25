import JuliaLean.Proofs.base.rational.ComparisonLemmas

namespace JuliaLean.Proofs.base.rational

open JuliaLean JuliaLean.Promotion
open JuliaLean.base.rational
attribute [local instance] instDecidableEqExceptTJlErrorOption

namespace ComparisonAndRoundingLemmas

open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
open JuliaLean.Proofs.base.int
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.rational.DivGcdCtorLemmas
set_option maxRecDepth 4096

/-! ## Integer Rounded Division (`divBitIntegerMode`) and `rounded` -/

def rounded (a b : Int) (mode : Rounding) : Int :=
  let q := a.tdiv b
  let r := a.tmod b
  let step := if (a < 0) ≠ (b < 0) then -1 else 1
  let away := q + step
  match mode with
  | .toZero => q
  | .down => a.fdiv b
  | .up => -((-a).fdiv b)
  | .fromZero => if r = 0 then q else away
  | .nearest | .nearestAway | .nearestUp =>
    if 2 * r.natAbs < b.natAbs then q
    else if 2 * r.natAbs > b.natAbs then away
    else if mode = .nearestAway then away
    else if mode = .nearestUp then if step < 0 then q else away
    else if q % 2 = 0 then q else away

private theorem eq_of_mul_sub_lt {q1 q2 d diff : Int} (hd : 0 < d)
    (h : (q1 - q2) * d = diff) (hdiff : -d < diff ∧ diff < d) :
    q1 = q2 := by
  by_cases hlt : q1 < q2
  · have : (q1 - q2) * d ≤ (-1) * d := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  · by_cases hgt : q2 < q1
    · have : 1 * d ≤ (q1 - q2) * d := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    · omega

private theorem natAbs_tmod_lt (a b : Int) (hb : b ≠ 0) :
    (a.tmod b).natAbs < b.natAbs := by
  rw [Int.natAbs_tmod]
  exact Nat.mod_lt _ (Int.natAbs_pos.mpr hb)

private theorem tmod_bounds_strict (a b : Int) (hb : b ≠ 0) :
    a.tdiv b * b + a.tmod b = a ∧
    (0 ≤ a → 0 ≤ a.tmod b ∧ a.tmod b < b.natAbs) ∧
    (a < 0 → -(b.natAbs : Int) < a.tmod b ∧ a.tmod b ≤ 0) := by
  have hqr := Int.tdiv_mul_add_tmod a b
  have hlt : (a.tmod b).natAbs < b.natAbs := natAbs_tmod_lt a b hb
  have htb := tmod_between a b
  refine ⟨hqr, fun ha => ⟨(htb.1 ha).1, by omega⟩, fun ha => ⟨by omega, (htb.2 ha).2⟩⟩

private theorem fdiv_eq_tdiv_sub (a b : Int) (hb : b ≠ 0) :
    a.fdiv b = a.tdiv b - (if ((a < 0) ≠ (b < 0)) ∧ a.tmod b ≠ 0 then 1 else 0) := by
  rw [Int.fdiv_eq_ediv]
  have hqr := Int.tdiv_mul_add_tmod a b
  have hed := Int.ediv_mul_add_emod a b
  have hmod_nn := Int.emod_nonneg a hb
  have hmod_lt : a % b < (b.natAbs : Int) := by
    by_cases hb_pos : 0 < b
    · have := Int.emod_lt_of_pos a hb_pos; omega
    · have := Int.emod_lt a hb; omega
  obtain ⟨_, hr_pos, hr_neg⟩ := tmod_bounds_strict a b hb
  have hdvd_iff : b ∣ a ↔ a.tmod b = 0 := Int.dvd_iff_tmod_eq_zero
  by_cases ha : a < 0 <;> by_cases hbn : b < 0 <;> by_cases hr0 : a.tmod b = 0
  · have hdvd : b ∣ a := hdvd_iff.mpr hr0
    have hb_ge : ¬ (0 ≤ b) := by omega
    simp only [ha, hbn, hr0, hdvd, hb_ge, ne_eq, not_true_eq_false, false_and, or_true, ↓reduceIte, Int.sub_zero]
    have hrem0 : a % b = 0 := Int.emod_eq_zero_of_dvd hdvd
    have h2 : (a / b - a.tdiv b) * (-b) = 0 := by
      rw [Int.mul_neg, Int.sub_mul]; omega
    exact eq_of_mul_sub_lt (by omega) h2 ⟨by omega, by omega⟩
  · have hndvd : ¬ (b ∣ a) := fun h => hr0 (hdvd_iff.mp h)
    have hb_ge : ¬ (0 ≤ b) := by omega
    simp only [ha, hbn, hr0, hndvd, hb_ge, ne_eq, not_true_eq_false, not_false_eq_true, false_and, or_false, ↓reduceIte, Int.sub_zero]
    have hr := hr_neg ha
    have hrem_pos : 0 < a % b := Decidable.byContradiction fun hle =>
      hndvd (Int.dvd_of_emod_eq_zero (by omega))
    have h2 : ((a / b - 1) - a.tdiv b) * (-b) = a % b + b - a.tmod b := by
      rw [Int.mul_neg, Int.sub_mul, Int.sub_mul, Int.one_mul]; omega
    exact eq_of_mul_sub_lt (by omega) h2 ⟨by omega, by omega⟩
  · have hdvd : b ∣ a := hdvd_iff.mpr hr0
    have hb_ge : 0 ≤ b := by omega
    simp only [ha, hbn, hr0, hdvd, hb_ge, ne_eq, not_true_eq_false, and_false, true_or, ↓reduceIte, Int.sub_zero]
    have hrem0 : a % b = 0 := Int.emod_eq_zero_of_dvd hdvd
    have h2 : (a / b - a.tdiv b) * b = 0 := by rw [Int.sub_mul]; omega
    exact eq_of_mul_sub_lt (by omega) h2 ⟨by omega, by omega⟩
  · have hndvd : ¬ (b ∣ a) := fun h => hr0 (hdvd_iff.mp h)
    have hb_ge : 0 ≤ b := by omega
    simp only [ha, hbn, hr0, hndvd, hb_ge, ne_eq, not_false_eq_true, and_true, true_or, ↓reduceIte, Int.sub_zero]
    have hr := hr_neg ha
    have h2 : (a / b - (a.tdiv b - 1)) * b = (a.tmod b + b) - a % b := by
      rw [Int.sub_mul, Int.sub_mul]; omega
    exact eq_of_mul_sub_lt (by omega) h2 ⟨by omega, by omega⟩
  · have hdvd : b ∣ a := hdvd_iff.mpr hr0
    have hb_ge : ¬ (0 ≤ b) := by omega
    simp only [ha, hbn, hr0, hdvd, hb_ge, ne_eq, not_true_eq_false, and_false, or_true, ↓reduceIte, Int.sub_zero]
    have hrem0 : a % b = 0 := Int.emod_eq_zero_of_dvd hdvd
    have h2 : (a / b - a.tdiv b) * (-b) = 0 := by
      rw [Int.mul_neg, Int.sub_mul]; omega
    exact eq_of_mul_sub_lt (by omega) h2 ⟨by omega, by omega⟩
  · have hndvd : ¬ (b ∣ a) := fun h => hr0 (hdvd_iff.mp h)
    have hb_ge : ¬ (0 ≤ b) := by omega
    simp only [ha, hbn, hr0, hndvd, hb_ge, ne_eq, not_false_eq_true, and_true, or_false, ↓reduceIte]
    have hr := hr_pos (by omega)
    have h2 : ((a / b - 1) - (a.tdiv b - 1)) * (-b) = a % b - a.tmod b := by
      rw [Int.mul_neg, Int.sub_mul, Int.sub_mul, Int.sub_mul]; omega
    exact eq_of_mul_sub_lt (by omega) h2 ⟨by omega, by omega⟩
  · have hdvd : b ∣ a := hdvd_iff.mpr hr0
    have hb_ge : 0 ≤ b := by omega
    simp only [ha, hbn, hr0, hdvd, hb_ge, ne_eq, not_true_eq_false, false_and, true_or, ↓reduceIte, Int.sub_zero]
    have hrem0 : a % b = 0 := Int.emod_eq_zero_of_dvd hdvd
    have h2 : (a / b - a.tdiv b) * b = 0 := by rw [Int.sub_mul]; omega
    exact eq_of_mul_sub_lt (by omega) h2 ⟨by omega, by omega⟩
  · have hndvd : ¬ (b ∣ a) := fun h => hr0 (hdvd_iff.mp h)
    have hb_ge : 0 ≤ b := by omega
    simp only [ha, hbn, hr0, hndvd, hb_ge, ne_eq, not_true_eq_false, false_and, true_or, ↓reduceIte, Int.sub_zero]
    have hr := hr_pos (by omega)
    have h2 : (a / b - a.tdiv b) * b = a.tmod b - a % b := by rw [Int.sub_mul]; omega
    exact eq_of_mul_sub_lt (by omega) h2 ⟨by omega, by omega⟩
private theorem cdiv_eq_tdiv_add (a b : Int) (hb : b ≠ 0) :
    -((-a).fdiv b) = a.tdiv b + (if ((a < 0) = (b < 0)) ∧ a.tmod b ≠ 0 then 1 else 0) := by
  rw [fdiv_eq_tdiv_sub (-a) b hb, Int.neg_tdiv, Int.neg_tmod]
  by_cases ha0 : a = 0
  · subst ha0; simp
  · by_cases ha : a < 0 <;> by_cases hbn : b < 0 <;> by_cases hr : a.tmod b = 0 <;>
      simp [ha, hbn, hr, show (-a < 0) ↔ 0 < a by omega, show 0 < a ↔ ¬ a < 0 by omega,
        show -a.tmod b = 0 ↔ a.tmod b = 0 by omega] <;> omega

theorem away_fits_of_rem_ne_zero {t : IntTy} (x y : JInt t)
    (hy0 : y.val ≠ 0) (hr0 : x.val.tmod y.val ≠ 0) :
    let q := x.val.tdiv y.val
    let step := if (x.val < 0) ≠ (y.val < 0) then (-1 : Int) else 1
    t.min ≤ q + step ∧ q + step ≤ t.max := by
  intro q step
  have hx := x.property
  have hy := y.property
  have hmin0 := min_le_zero t
  have hmax127 : 127 ≤ t.max := by cases t <;> decide
  obtain ⟨hqr, hr_pos, hr_neg⟩ := tmod_bounds_strict x.val y.val hy0
  change q * y.val + x.val.tmod y.val = x.val at hqr
  have hy_abs2 : 2 ≤ y.val.natAbs := by
    have hlt := natAbs_tmod_lt x.val y.val hy0
    have hpos := Int.natAbs_pos.mpr hr0
    omega
  have hq_bounds : (0 ≤ x.val → (0 < y.val → 0 ≤ q ∧ q < x.val) ∧ (y.val < 0 → -x.val < q ∧ q ≤ 0)) ∧
      (x.val < 0 → (0 < y.val → x.val < q ∧ q ≤ 0) ∧ (y.val < 0 → 0 ≤ q ∧ q < -x.val)) := by
    refine ⟨fun hx0 => ⟨fun hy_pos => ?_, fun hy_neg => ?_⟩,
            fun hx_neg => ⟨fun hy_pos => ?_, fun hy_neg => ?_⟩⟩
    · have hr := hr_pos hx0
      have hq_nn : 0 ≤ q := (tdiv_between x.val y.val hy_pos).1 hx0 |>.1
      have hmul : q * 2 ≤ q * y.val := Int.mul_le_mul_of_nonneg_left (by omega) hq_nn
      omega
    · have hr := hr_pos hx0
      have hq_np : q ≤ 0 := by
        have := (tdiv_between x.val (-y.val) (by omega)).1 hx0 |>.1
        dsimp [q] at *; rw [Int.tdiv_neg] at this; omega
      have hmul : (-q) * 2 ≤ (-q) * (-y.val) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have hprod : (-q) * (-y.val) = q * y.val := by rw [Int.neg_mul_neg]
      omega
    · have hr := hr_neg hx_neg
      have hq_np : q ≤ 0 := (tdiv_between x.val y.val hy_pos).2 hx_neg |>.2
      have hmul : (-q) * 2 ≤ (-q) * y.val := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have hprod : (-q) * y.val = -(q * y.val) := by rw [Int.neg_mul]
      omega
    · have hr := hr_neg hx_neg
      have hq_nn : 0 ≤ q := by
        have := (tdiv_between x.val (-y.val) (by omega)).2 hx_neg |>.2
        dsimp [q] at *; rw [Int.tdiv_neg] at this; omega
      have hmul : q * 2 ≤ q * (-y.val) := Int.mul_le_mul_of_nonneg_left (by omega) hq_nn
      have hprod : q * (-y.val) = -(q * y.val) := by rw [Int.mul_neg]
      omega
  by_cases hs : t.signed = true
  · have hmin_eq := max_lt_neg_min_of_signed hs
    have hmin_neg1 := neg_one_ge_min_of_signed hs
    dsimp only [step]
    by_cases hx_lt : x.val < 0 <;> by_cases hy_lt : y.val < 0
    · have hb := (hq_bounds.2 hx_lt).2 hy_lt
      have hq_le_max : q < t.max := by
        have hr := hr_neg hx_lt
        have hmul : q * 2 ≤ q * (-y.val) := Int.mul_le_mul_of_nonneg_left (by omega) hb.1
        have hprod : q * (-y.val) = -(q * y.val) := by rw [Int.mul_neg]
        omega
      have hsame : ¬ ((x.val < 0) ≠ (y.val < 0)) := by simp [hx_lt, hy_lt]
      rw [if_neg hsame]; omega
    · have hb := (hq_bounds.2 hx_lt).1 (by omega)
      have hdiff : (x.val < 0) ≠ (y.val < 0) := by simp [hx_lt, hy_lt]
      rw [if_pos hdiff]; omega
    · have hb := (hq_bounds.1 (by omega)).2 hy_lt
      have hdiff : (x.val < 0) ≠ (y.val < 0) := by simp [hx_lt, hy_lt]
      rw [if_pos hdiff]; omega
    · have hb := (hq_bounds.1 (by omega)).1 (by omega)
      have hsame : ¬ ((x.val < 0) ≠ (y.val < 0)) := by simp [hx_lt, hy_lt]
      rw [if_neg hsame]; omega
  · have hu : t.signed = false := Bool.eq_false_iff.mpr hs
    have hx0 : 0 ≤ x.val := nonneg_of_unsigned hu x
    have hy_pos : 0 < y.val := by have := nonneg_of_unsigned hu y; omega
    have hmin0' : t.min = 0 := min_eq_zero_of_unsigned hu
    have hb := (hq_bounds.1 hx0).1 hy_pos
    dsimp only [step]
    have hsame : ¬ ((x.val < 0) ≠ (y.val < 0)) := by
      have h1 : ¬ (x.val < 0) := by omega
      have h2 : ¬ (y.val < 0) := by omega
      simp [h1, h2]
    rw [if_neg hsame]; omega

theorem rounded_fits_iff {t : IntTy} (x y : JInt t) (hy0 : y.val ≠ 0) (mode : Rounding) :
    (t.min ≤ rounded x.val y.val mode ∧ rounded x.val y.val mode ≤ t.max) ↔
      ¬ (t.signed = true ∧ x.val = t.min ∧ y.val = -1) := by
  constructor
  · rintro ⟨hmin, hmax⟩ ⟨hs, hxmin, hy_neg1⟩
    have hmin_eq := max_lt_neg_min_of_signed hs
    have hmin_lt0 : t.min < 0 := by have := neg_one_ge_min_of_signed hs; omega
    have hq : x.val.tdiv y.val = -t.min := by
      rw [hxmin, hy_neg1, Int.tdiv_neg, Int.tdiv_one]
    have hr : x.val.tmod y.val = 0 := by
      rw [hxmin, hy_neg1, Int.tmod_neg, Int.tmod_one]
    have hf : x.val.fdiv y.val = -t.min := by
      rw [fdiv_eq_tdiv_sub x.val y.val hy0, hq, hr]; simp
    have hc : -((-x.val).fdiv y.val) = -t.min := by
      rw [cdiv_eq_tdiv_add x.val y.val hy0, hq, hr]; simp
    have hlt_abs : 2 * (x.val.tmod y.val).natAbs < y.val.natAbs := by
      rw [hr, hy_neg1]; decide
    unfold rounded at hmax
    dsimp only at hmax
    cases mode <;> simp only [hq, hr, hf, hc, hlt_abs, ↓reduceIte] at hmax <;> omega
  · intro hnot_min
    have hq_fits : t.min ≤ x.val.tdiv y.val ∧ x.val.tdiv y.val ≤ t.max :=
      tdiv_fits x y hy0 hnot_min
    by_cases hr0 : x.val.tmod y.val = 0
    · have hf : x.val.fdiv y.val = x.val.tdiv y.val := by
        rw [fdiv_eq_tdiv_sub x.val y.val hy0, hr0]; simp
      have hc : -((-x.val).fdiv y.val) = x.val.tdiv y.val := by
        rw [cdiv_eq_tdiv_add x.val y.val hy0, hr0]; simp
      have hpos_y : 0 < y.val.natAbs := Int.natAbs_pos.mpr hy0
      cases mode <;> (unfold rounded; dsimp only; (try simp only [hr0, Int.natAbs_zero, Nat.mul_zero, hpos_y, hf, hc, ↓reduceIte]); exact hq_fits)
    · have haway_fits : t.min ≤ x.val.tdiv y.val + (if (x.val < 0) ≠ (y.val < 0) then -1 else 1) ∧
          x.val.tdiv y.val + (if (x.val < 0) ≠ (y.val < 0) then -1 else 1) ≤ t.max :=
        away_fits_of_rem_ne_zero x y hy0 hr0
      have hf : x.val.fdiv y.val =
          if (x.val < 0) ≠ (y.val < 0) then x.val.tdiv y.val - 1 else x.val.tdiv y.val := by
        rw [fdiv_eq_tdiv_sub x.val y.val hy0]
        by_cases hs : (x.val < 0) ≠ (y.val < 0) <;> simp [hs, hr0]
      have hc : -((-x.val).fdiv y.val) =
          if (x.val < 0) = (y.val < 0) then x.val.tdiv y.val + 1 else x.val.tdiv y.val := by
        rw [cdiv_eq_tdiv_add x.val y.val hy0]
        by_cases hs : (x.val < 0) = (y.val < 0) <;> simp [hs, hr0]
      cases mode <;> dsimp [rounded]
      · exact hq_fits
      · rw [hf]
        by_cases hs : (x.val < 0) ≠ (y.val < 0)
        · rw [if_pos hs] at haway_fits ⊢; omega
        · rw [if_neg hs]; exact hq_fits
      · rw [hc]
        by_cases hs : (x.val < 0) = (y.val < 0)
        · have hnot_ne : ¬ ((x.val < 0) ≠ (y.val < 0)) := fun h => h hs
          rw [if_neg hnot_ne] at haway_fits
          rw [if_pos hs]
          exact haway_fits
        · rw [if_neg hs]; exact hq_fits
      all_goals
        have haway_fits' : t.min ≤ x.val.tdiv y.val + (if ¬ (x.val < 0) = (y.val < 0) then -1 else 1) ∧
            x.val.tdiv y.val + (if ¬ (x.val < 0) = (y.val < 0) then -1 else 1) ≤ t.max := haway_fits
        by_cases hs : ¬ (x.val < 0) = (y.val < 0)
        · rw [if_pos hs] at haway_fits'
          simp only [hs, ↓reduceIte]
          repeat (first | exact hq_fits | exact haway_fits' | split)
        · rw [if_neg hs] at haway_fits'
          simp only [hs, ↓reduceIte]
          repeat (first | exact hq_fits | exact haway_fits' | split)
private theorem bitSignbit_eq {t : IntTy} (x : JInt t) :
    JuliaLean.base.div.bitSignbit x = decide (x.val < 0) := by
  unfold JuliaLean.base.div.bitSignbit JuliaLean.base.int.signbit
  by_cases hs : t.signed = true
  · simp only [hs, ↓reduceIte]
    exact (signPredicates_proven t x).1
  · have hu : t.signed = false := Bool.eq_false_iff.mpr hs
    simp only [hu, Bool.false_eq_true, ↓reduceIte]
    exact ((signPredicates_proven t x).2 hu).1

private theorem bitAddBool_val {t : IntTy} (x : JInt t) (b : Bool) :
    (JuliaLean.base.div.bitAddBool x b).val = wrapInt t (x.val + if b then 1 else 0) := by
  unfold JuliaLean.base.div.bitAddBool
  change wrapInt t (x.val + (JuliaLean.base.int.ofBool t b).val) = _
  have hob : (JuliaLean.base.int.ofBool t b).val = if b then 1 else 0 := by
    cases t <;> cases b <;> decide
  rw [hob]

private theorem bitSubBool_val {t : IntTy} (x : JInt t) (b : Bool) :
    (JuliaLean.base.div.bitSubBool x b).val = wrapInt t (x.val - if b then 1 else 0) := by
  unfold JuliaLean.base.div.bitSubBool
  change wrapInt t (x.val - (JuliaLean.base.int.ofBool t b).val) = _
  have hob : (JuliaLean.base.int.ofBool t b).val = if b then 1 else 0 := by
    cases t <;> cases b <;> decide
  rw [hob]
private theorem divSame_mul_eq {t : IntTy} (x y d : JInt t)
    (_hy0 : y.val ≠ 0) (_hnot_min : ¬ (t.signed = true ∧ x.val = t.min ∧ y.val = -1))
    (hd : d.val = x.val.tdiv y.val) :
    (JuliaLean.base.div.bitMul d y).val = x.val - x.val.tmod y.val ∧
    (JuliaLean.base.div.bitSub x (JuliaLean.base.div.bitMul d y)).val = x.val.tmod y.val ∧
    JuliaLean.base.div.bitNeq (JuliaLean.base.div.bitMul d y) x = decide (x.val.tmod y.val ≠ 0) := by
  have hqr := Int.tdiv_mul_add_tmod x.val y.val
  have hr_fits := tmod_fits x y
  have hx_prop := x.property
  have hmin0 := min_le_zero t
  have hmax0 := zero_le_max t
  have hprod_eq : d.val * y.val = x.val - x.val.tmod y.val := by rw [hd]; omega
  have hprod_fits : t.min ≤ d.val * y.val ∧ d.val * y.val ≤ t.max := by
    rw [hprod_eq]
    have htb := tmod_between x.val y.val
    by_cases hx0 : 0 ≤ x.val
    · have := htb.1 hx0; omega
    · have := htb.2 (by omega); omega
  have hmul_val : (JuliaLean.base.div.bitMul d y).val = x.val - x.val.tmod y.val := by
    unfold JuliaLean.base.div.bitMul
    rw [mulSame_val, wrapInt_of_inRange t _ hprod_fits, hprod_eq]
  have hsub_val : (JuliaLean.base.div.bitSub x (JuliaLean.base.div.bitMul d y)).val = x.val.tmod y.val := by
    unfold JuliaLean.base.div.bitSub
    change wrapInt t (x.val - (JuliaLean.base.div.bitMul d y).val) = _
    rw [hmul_val, show x.val - (x.val - x.val.tmod y.val) = x.val.tmod y.val by omega,
      wrapInt_of_inRange t _ hr_fits]
  have hneq : JuliaLean.base.div.bitNeq (JuliaLean.base.div.bitMul d y) x = decide (x.val.tmod y.val ≠ 0) := by
    unfold JuliaLean.base.div.bitNeq
    rw [hmul_val]
    apply decide_eq_decide.mpr
    omega
  exact ⟨hmul_val, hsub_val, hneq⟩

private theorem nearest_quadrant_val {t : IntTy} (x y d rJ : JInt t)
    (hy0 : y.val ≠ 0) (hd_val : d.val = x.val.tdiv y.val) (hrJ_val : rJ.val = x.val.tmod y.val)
    (fPP fPN fNP fNN : Bool) (tieChoice : Int)
    (hodd_f : y.val.tmod 2 ≠ 0 → fPP = true ∧ fPN = true ∧ fNP = true ∧ fNN = true)
    (heven_f : y.val.tmod 2 = 0 →
      (x.val ≥ 0 → y.val ≥ 0 → (if fPP then d.val else d.val + 1) = tieChoice) ∧
      (x.val ≥ 0 → y.val < 0 → (if fPN then d.val else d.val - 1) = tieChoice) ∧
      (x.val < 0 → y.val ≥ 0 → (if fNP then d.val else d.val - 1) = tieChoice) ∧
      (x.val < 0 → y.val < 0 → (if fNN then d.val else d.val + 1) = tieChoice)) :
    (if x.val ≥ 0 then
      if y.val ≥ 0 then
        if rJ.val ≥ y.val.tdiv 2 + JuliaLean.base.div.boolInt fPP
        then (JuliaLean.base.div.bitAddBool d true, JuliaLean.base.div.bitSub rJ y) else (d, rJ)
      else
        if rJ.val ≥ -(y.val.tdiv 2) + JuliaLean.base.div.boolInt fPN
        then (JuliaLean.base.div.bitSubBool d true, JuliaLean.base.div.bitAdd rJ y) else (d, rJ)
    else if y.val ≥ 0 then
      if rJ.val ≤ -(y.val.tdiv 2) - JuliaLean.base.div.boolInt fNP
      then (JuliaLean.base.div.bitSubBool d true, JuliaLean.base.div.bitAdd rJ y) else (d, rJ)
    else if rJ.val ≤ y.val.tdiv 2 - JuliaLean.base.div.boolInt fNN
    then (JuliaLean.base.div.bitAddBool d true, JuliaLean.base.div.bitSub rJ y)
    else (d, rJ)).1.val =
      (if 2 * (x.val.tmod y.val).natAbs < y.val.natAbs then d.val
       else if 2 * (x.val.tmod y.val).natAbs > y.val.natAbs then
         d.val + (if (x.val < 0) ≠ (y.val < 0) then -1 else 1)
       else tieChoice) := by
  have hy2 := Int.tdiv_mul_add_tmod y.val 2
  have hy2_b := tmod_bounds_strict y.val 2 (by decide)
  obtain ⟨_, hr_pos, hr_neg⟩ := tmod_bounds_strict x.val y.val hy0
  rw [hrJ_val]
  by_cases hx_nn : x.val ≥ 0 <;> by_cases hy_nn : y.val ≥ 0
  · have hy_pos : 0 < y.val := by omega
    have hr_b := hr_pos hx_nn
    have hy2_pos := hy2_b.2.1 hy_nn
    clear hy2_b hr_pos hr_neg
    have hsame : ¬ ((x.val < 0) ≠ (y.val < 0)) := by
      simp [show ¬ x.val < 0 by omega, show ¬ y.val < 0 by omega]
    simp only [hx_nn, hy_nn, hsame, ↓reduceIte]
    by_cases hcond : x.val.tmod y.val ≥ y.val.tdiv 2 + JuliaLean.base.div.boolInt fPP
    · have hr_nz : x.val.tmod y.val ≠ 0 := by
        intro hr0
        by_cases hm2 : y.val.tmod 2 = 0
        · clear hodd_f heven_f
          unfold JuliaLean.base.div.boolInt at hcond; split at hcond <;> omega
        · have hf := (hodd_f hm2).1
          clear hodd_f heven_f
          unfold JuliaLean.base.div.boolInt at hcond; simp [hf] at hcond; omega
      have haway : t.min ≤ d.val + 1 ∧ d.val + 1 ≤ t.max := by
        have h := away_fits_of_rem_ne_zero x y hy0 hr_nz
        dsimp only at h
        rw [if_neg hsame, ← hd_val] at h
        exact h
      have hadd : (JuliaLean.base.div.bitAddBool d true).val = d.val + 1 := by
        rw [bitAddBool_val, if_pos rfl, wrapInt_of_inRange t _ haway]
      simp only [if_pos hcond, hadd]
      by_cases hm2 : y.val.tmod 2 = 0
      · have hev := (heven_f hm2).1 hx_nn hy_nn
        clear hodd_f heven_f
        cases fPP <;> simp [JuliaLean.base.div.boolInt] at hcond hev <;>
          split <;> (try split) <;> omega
      · have hf := (hodd_f hm2).1
        clear hodd_f heven_f
        simp [hf, JuliaLean.base.div.boolInt] at hcond
        split <;> (try split) <;> omega
    · simp only [if_neg hcond]
      by_cases hm2 : y.val.tmod 2 = 0
      · have hev := (heven_f hm2).1 hx_nn hy_nn
        clear hodd_f heven_f
        cases fPP <;> simp [JuliaLean.base.div.boolInt] at hcond hev <;>
          split <;> (try split) <;> omega
      · have hf := (hodd_f hm2).1
        clear hodd_f heven_f
        simp [hf, JuliaLean.base.div.boolInt] at hcond
        split <;> (try split) <;> omega
  · have hy_neg : y.val < 0 := by omega
    have hr_b := hr_pos hx_nn
    have hy2_neg := hy2_b.2.2 hy_neg
    clear hy2_b hr_pos hr_neg
    have hdiff : (x.val < 0) ≠ (y.val < 0) := by
      simp [show ¬ x.val < 0 by omega, hy_neg]
    simp only [hx_nn, hy_nn, hdiff, ↓reduceIte]
    by_cases hcond : x.val.tmod y.val ≥ -(y.val.tdiv 2) + JuliaLean.base.div.boolInt fPN
    · have hr_nz : x.val.tmod y.val ≠ 0 := by
        intro hr0
        by_cases hm2 : y.val.tmod 2 = 0
        · clear hodd_f heven_f
          unfold JuliaLean.base.div.boolInt at hcond; split at hcond <;> omega
        · have hf := (hodd_f hm2).2.1
          clear hodd_f heven_f
          unfold JuliaLean.base.div.boolInt at hcond; simp [hf] at hcond; omega
      have haway : t.min ≤ d.val - 1 ∧ d.val - 1 ≤ t.max := by
        have h := away_fits_of_rem_ne_zero x y hy0 hr_nz
        dsimp only at h
        rw [if_pos hdiff, ← hd_val] at h
        omega
      have hsub : (JuliaLean.base.div.bitSubBool d true).val = d.val - 1 := by
        rw [bitSubBool_val, if_pos rfl, wrapInt_of_inRange t _ haway]
      simp only [if_pos hcond, hsub]
      by_cases hm2 : y.val.tmod 2 = 0
      · have hev := (heven_f hm2).2.1 hx_nn hy_neg
        clear hodd_f heven_f
        cases fPN <;> simp [JuliaLean.base.div.boolInt] at hcond hev <;>
          split <;> (try split) <;> omega
      · have hf := (hodd_f hm2).2.1
        clear hodd_f heven_f
        simp [hf, JuliaLean.base.div.boolInt] at hcond
        split <;> (try split) <;> omega
    · simp only [if_neg hcond]
      by_cases hm2 : y.val.tmod 2 = 0
      · have hev := (heven_f hm2).2.1 hx_nn hy_neg
        clear hodd_f heven_f
        cases fPN <;> simp [JuliaLean.base.div.boolInt] at hcond hev <;>
          split <;> (try split) <;> omega
      · have hf := (hodd_f hm2).2.1
        clear hodd_f heven_f
        simp [hf, JuliaLean.base.div.boolInt] at hcond
        split <;> (try split) <;> omega
  · have hx_neg : x.val < 0 := by omega
    have hy_pos : 0 < y.val := by omega
    have hr_b := hr_neg hx_neg
    have hy2_pos := hy2_b.2.1 hy_nn
    clear hy2_b hr_pos hr_neg
    have hdiff : (x.val < 0) ≠ (y.val < 0) := by
      simp [hx_neg, show ¬ y.val < 0 by omega]
    simp only [hx_nn, hy_nn, hdiff, ↓reduceIte]
    by_cases hcond : x.val.tmod y.val ≤ -(y.val.tdiv 2) - JuliaLean.base.div.boolInt fNP
    · have hr_nz : x.val.tmod y.val ≠ 0 := by
        intro hr0
        by_cases hm2 : y.val.tmod 2 = 0
        · clear hodd_f heven_f
          unfold JuliaLean.base.div.boolInt at hcond; split at hcond <;> omega
        · have hf := (hodd_f hm2).2.2.1
          clear hodd_f heven_f
          unfold JuliaLean.base.div.boolInt at hcond; simp [hf] at hcond; omega
      have haway : t.min ≤ d.val - 1 ∧ d.val - 1 ≤ t.max := by
        have h := away_fits_of_rem_ne_zero x y hy0 hr_nz
        dsimp only at h
        rw [if_pos hdiff, ← hd_val] at h
        omega
      have hsub : (JuliaLean.base.div.bitSubBool d true).val = d.val - 1 := by
        rw [bitSubBool_val, if_pos rfl, wrapInt_of_inRange t _ haway]
      simp only [if_pos hcond, hsub]
      by_cases hm2 : y.val.tmod 2 = 0
      · have hev := (heven_f hm2).2.2.1 hx_neg hy_nn
        clear hodd_f heven_f
        cases fNP <;> simp [JuliaLean.base.div.boolInt] at hcond hev <;>
          split <;> (try split) <;> omega
      · have hf := (hodd_f hm2).2.2.1
        clear hodd_f heven_f
        simp [hf, JuliaLean.base.div.boolInt] at hcond
        split <;> (try split) <;> omega
    · simp only [if_neg hcond]
      by_cases hm2 : y.val.tmod 2 = 0
      · have hev := (heven_f hm2).2.2.1 hx_neg hy_nn
        clear hodd_f heven_f
        cases fNP <;> simp [JuliaLean.base.div.boolInt] at hcond hev <;>
          split <;> (try split) <;> omega
      · have hf := (hodd_f hm2).2.2.1
        clear hodd_f heven_f
        simp [hf, JuliaLean.base.div.boolInt] at hcond
        split <;> (try split) <;> omega
  · have hx_neg : x.val < 0 := by omega
    have hy_neg : y.val < 0 := by omega
    have hr_b := hr_neg hx_neg
    have hy2_neg := hy2_b.2.2 hy_neg
    clear hy2_b hr_pos hr_neg
    have hsame : ¬ ((x.val < 0) ≠ (y.val < 0)) := by
      simp [hx_neg, hy_neg]
    simp only [hx_nn, hy_nn, hsame, ↓reduceIte]
    by_cases hcond : x.val.tmod y.val ≤ y.val.tdiv 2 - JuliaLean.base.div.boolInt fNN
    · have hr_nz : x.val.tmod y.val ≠ 0 := by
        intro hr0
        by_cases hm2 : y.val.tmod 2 = 0
        · clear hodd_f heven_f
          unfold JuliaLean.base.div.boolInt at hcond; split at hcond <;> omega
        · have hf := (hodd_f hm2).2.2.2
          clear hodd_f heven_f
          unfold JuliaLean.base.div.boolInt at hcond; simp [hf] at hcond; omega
      have haway : t.min ≤ d.val + 1 ∧ d.val + 1 ≤ t.max := by
        have h := away_fits_of_rem_ne_zero x y hy0 hr_nz
        dsimp only at h
        rw [if_neg hsame, ← hd_val] at h
        exact h
      have hadd : (JuliaLean.base.div.bitAddBool d true).val = d.val + 1 := by
        rw [bitAddBool_val, if_pos rfl, wrapInt_of_inRange t _ haway]
      simp only [if_pos hcond, hadd]
      by_cases hm2 : y.val.tmod 2 = 0
      · have hev := (heven_f hm2).2.2.2 hx_neg hy_neg
        clear hodd_f heven_f
        cases fNN <;> simp [JuliaLean.base.div.boolInt] at hcond hev <;>
          split <;> (try split) <;> omega
      · have hf := (hodd_f hm2).2.2.2
        clear hodd_f heven_f
        simp [hf, JuliaLean.base.div.boolInt] at hcond
        split <;> (try split) <;> omega
    · simp only [if_neg hcond]
      by_cases hm2 : y.val.tmod 2 = 0
      · have hev := (heven_f hm2).2.2.2 hx_neg hy_neg
        clear hodd_f heven_f
        cases fNN <;> simp [JuliaLean.base.div.boolInt] at hcond hev <;>
          split <;> (try split) <;> omega
      · have hf := (hodd_f hm2).2.2.2
        clear hodd_f heven_f
        simp [hf, JuliaLean.base.div.boolInt] at hcond
        split <;> (try split) <;> omega

private theorem nearest_quadrant_ok {t : IntTy} (x y d rJ : JInt t) (fPP fPN fNP fNN : Bool) :
    Except.bind
      (if x.val ≥ 0 then
        if y.val ≥ 0 then
          if rJ.val ≥ y.val.tdiv 2 + JuliaLean.base.div.boolInt fPP
          then (Except.ok (JuliaLean.base.div.bitAddBool d true, JuliaLean.base.div.bitSub rJ y) : Except JlError (JInt t × JInt t))
          else Except.ok (d, rJ)
        else
          if rJ.val ≥ -(y.val.tdiv 2) + JuliaLean.base.div.boolInt fPN
          then Except.ok (JuliaLean.base.div.bitSubBool d true, JuliaLean.base.div.bitAdd rJ y)
          else Except.ok (d, rJ)
      else if y.val ≥ 0 then
        if rJ.val ≤ -(y.val.tdiv 2) - JuliaLean.base.div.boolInt fNP
        then Except.ok (JuliaLean.base.div.bitSubBool d true, JuliaLean.base.div.bitAdd rJ y)
        else Except.ok (d, rJ)
      else if rJ.val ≤ y.val.tdiv 2 - JuliaLean.base.div.boolInt fNN
      then Except.ok (JuliaLean.base.div.bitAddBool d true, JuliaLean.base.div.bitSub rJ y)
      else Except.ok (d, rJ))
      (fun v => Except.ok v.1) =
    Except.ok (if x.val ≥ 0 then
      if y.val ≥ 0 then
        if rJ.val ≥ y.val.tdiv 2 + JuliaLean.base.div.boolInt fPP
        then (JuliaLean.base.div.bitAddBool d true, JuliaLean.base.div.bitSub rJ y) else (d, rJ)
      else
        if rJ.val ≥ -(y.val.tdiv 2) + JuliaLean.base.div.boolInt fPN
        then (JuliaLean.base.div.bitSubBool d true, JuliaLean.base.div.bitAdd rJ y) else (d, rJ)
    else if y.val ≥ 0 then
      if rJ.val ≤ -(y.val.tdiv 2) - JuliaLean.base.div.boolInt fNP
      then (JuliaLean.base.div.bitSubBool d true, JuliaLean.base.div.bitAdd rJ y) else (d, rJ)
    else if rJ.val ≤ y.val.tdiv 2 - JuliaLean.base.div.boolInt fNN
    then (JuliaLean.base.div.bitAddBool d true, JuliaLean.base.div.bitSub rJ y)
    else (d, rJ)).1 := by
  by_cases h1 : x.val ≥ 0 <;> by_cases h2 : y.val ≥ 0 <;> simp only [h1, h2, ↓reduceIte]
  · by_cases h3 : rJ.val ≥ y.val.tdiv 2 + JuliaLean.base.div.boolInt fPP <;> simp [h3, Except.bind]
  · by_cases h4 : rJ.val ≥ -(y.val.tdiv 2) + JuliaLean.base.div.boolInt fPN <;> simp [h4, Except.bind]
  · by_cases h5 : rJ.val ≤ -(y.val.tdiv 2) - JuliaLean.base.div.boolInt fNP <;> simp [h5, Except.bind]
  · by_cases h6 : rJ.val ≤ y.val.tdiv 2 - JuliaLean.base.div.boolInt fNN <;> simp [h6, Except.bind]
theorem divBitIntegerMode_spec {t : IntTy} (x y : JInt t) (mode : Rounding) :
    let ans := rounded x.val y.val mode
    (y.val = 0 →
      JuliaLean.base.div.divBitIntegerMode x y (sourceRoundingMode mode) = .error .divideError) ∧
    (y.val ≠ 0 → (t.min ≤ ans ∧ ans ≤ t.max) →
      ∃ q : JInt t,
        JuliaLean.base.div.divBitIntegerMode x y (sourceRoundingMode mode) = .ok q ∧
        q.val = ans) ∧
    (y.val ≠ 0 → ¬ (t.min ≤ ans ∧ ans ≤ t.max) →
      JuliaLean.base.div.divBitIntegerMode x y (sourceRoundingMode mode) = .error .divideError) := by
  intro ans
  have herr : (y.val = 0 ∨ (t.signed = true ∧ x.val = t.min ∧ y.val = -1)) →
      JuliaLean.base.div.divBitIntegerMode x y (sourceRoundingMode mode) = .error .divideError := by
    intro hbad
    have hdiv_err : JuliaLean.base.int.divSame x y = .error .divideError := by
      rw [divSame_eq, if_pos hbad]
    have htoZero_err : JuliaLean.base.div.divBitIntegerToZero x y = .error .divideError := hdiv_err
    have hdown_err : JuliaLean.base.div.divBitIntegerDown x y = .error .divideError := by
      unfold JuliaLean.base.div.divBitIntegerDown
      split <;> simp [JuliaLean.base.div.div_Integer_Down, JuliaLean.base.div.div_Unsigned_Down,
        htoZero_err, hdiv_err, Bind.bind, Except.bind]
    have hup_err : JuliaLean.base.div.divBitIntegerUp x y = .error .divideError := by
      unfold JuliaLean.base.div.divBitIntegerUp
      split <;> simp [JuliaLean.base.div.div_Integer_Up, JuliaLean.base.div.div_Unsigned_Up,
        htoZero_err, Bind.bind, Except.bind]
    have hdr_err : JuliaLean.base.div.divremBitIntegerToZero x y = .error .divideError := by
      unfold JuliaLean.base.div.divremBitIntegerToZero
      split <;> simp [JuliaLean.base.div.divrem_BitSigned_Directed,
        JuliaLean.base.div.divrem_Integer_Directed, htoZero_err, Bind.bind, Except.bind]
    cases mode <;> simp [JuliaLean.base.div.divBitIntegerMode, sourceRoundingMode,
      htoZero_err, hdown_err, hup_err, JuliaLean.base.div.div_Integer_FromZero,
      JuliaLean.base.div.divBitIntegerUpDown, JuliaLean.base.div.div_Integer_Nearest,
      JuliaLean.base.div.divremBitIntegerNearestModes,
      JuliaLean.base.div.divremBitIntegerNearest, JuliaLean.base.div.divrem_Integer_Nearest,
      JuliaLean.base.div.divremBitIntegerTiesAway, JuliaLean.base.div.divrem_Integer_NearestTiesAway,
      JuliaLean.base.div.divremBitIntegerTiesUp, JuliaLean.base.div.divrem_Integer_NearestTiesUp,
      hdr_err, Bind.bind, Except.bind]
  refine ⟨fun hy0 => herr (Or.inl hy0), fun hy0 hfit => ?_, fun hy0 hnot_fit => ?_⟩
  · have hnot_min : ¬ (t.signed = true ∧ x.val = t.min ∧ y.val = -1) :=
      (rounded_fits_iff x y hy0 mode).mp hfit
    have hnot_bad : ¬ (y.val = 0 ∨ (t.signed = true ∧ x.val = t.min ∧ y.val = -1)) :=
      fun h => h.elim hy0 hnot_min
    have hq_fits := tdiv_fits x y hy0 hnot_min
    let d := JuliaLean.base.int.lit t (x.val.tdiv y.val)
    have hd_val : d.val = x.val.tdiv y.val := lit_of_fits hq_fits
    have hdiv_ok : JuliaLean.base.int.divSame x y = .ok d := by
      rw [divSame_eq, if_neg hnot_bad]
    have htoZero_ok : JuliaLean.base.div.divBitIntegerToZero x y = .ok d := hdiv_ok
    obtain ⟨hmul_val, hsub_val, hneq⟩ := divSame_mul_eq x y d hy0 hnot_min hd_val
    let rJ := JuliaLean.base.div.bitSub x (JuliaLean.base.div.bitMul d y)
    have hdr_ok : JuliaLean.base.div.divremBitIntegerToZero x y = .ok (d, rJ) := by
      unfold JuliaLean.base.div.divremBitIntegerToZero
      split <;> simp [JuliaLean.base.div.divrem_BitSigned_Directed,
        JuliaLean.base.div.divrem_Integer_Directed, htoZero_ok, Bind.bind, Except.bind,
        Pure.pure, Except.pure, rJ]
    have hdown_ok : ∃ qd : JInt t,
        JuliaLean.base.div.divBitIntegerDown x y = .ok qd ∧ qd.val = x.val.fdiv y.val := by
      unfold JuliaLean.base.div.divBitIntegerDown
      have hf_eq := fdiv_eq_tdiv_sub x.val y.val hy0
      have hf_fits : t.min ≤ x.val.fdiv y.val ∧ x.val.fdiv y.val ≤ t.max :=
        (rounded_fits_iff x y hy0 .down).mpr hnot_min
      by_cases hs : t.signed = true
      · simp only [hs, ↓reduceIte, JuliaLean.base.div.div_Integer_Down, htoZero_ok,
          Bind.bind, Except.bind, Pure.pure, Except.pure]
        refine ⟨_, rfl, ?_⟩
        rw [bitSubBool_val, bitSignbit_eq, hneq, hd_val]
        have hxor_neg : ((JuliaLean.base.div.bitXor x y).val < 0) ↔ ((x.val < 0) ≠ (y.val < 0)) := by
          have hbx := bxor_neg_iff hs x y
          unfold JuliaLean.base.div.bitXor
          change (JuliaLean.base.int.bxor x y).val < 0 ↔ _
          rw [hbx]
          by_cases h1 : x.val < 0 <;> by_cases h2 : y.val < 0 <;> simp [h1, h2]
        have hcond : (decide ((JuliaLean.base.div.bitXor x y).val < 0) && decide (x.val.tmod y.val ≠ 0)) =
            decide (((x.val < 0) ≠ (y.val < 0)) ∧ x.val.tmod y.val ≠ 0) := by
          rw [← Bool.decide_and]
          exact decide_eq_decide.mpr (and_congr_left' hxor_neg)
        rw [hcond]
        have hval_eq : x.val.tdiv y.val -
            (if decide (((x.val < 0) ≠ (y.val < 0)) ∧ x.val.tmod y.val ≠ 0) = true then 1 else 0) =
            x.val.fdiv y.val := by
          rw [hf_eq]
          by_cases hc : ((x.val < 0) ≠ (y.val < 0)) ∧ x.val.tmod y.val ≠ 0 <;> simp [hc]
        rw [hval_eq, wrapInt_of_inRange t _ hf_fits]
      · have hu : t.signed = false := Bool.eq_false_iff.mpr hs
        simp only [hu, Bool.false_eq_true, ↓reduceIte, JuliaLean.base.div.div_Unsigned_Down, hdiv_ok]
        have hx0 : 0 ≤ x.val := nonneg_of_unsigned hu x
        have hy_nn : 0 ≤ y.val := nonneg_of_unsigned hu y
        refine ⟨d, rfl, ?_⟩
        have hsame : ¬ (((x.val < 0) ≠ (y.val < 0)) ∧ x.val.tmod y.val ≠ 0) := by
          have h1 : ¬ (x.val < 0) := by omega
          have h2 : ¬ (y.val < 0) := by omega
          simp [h1, h2]
        rw [hd_val, hf_eq, if_neg hsame, Int.sub_zero]
    have hup_ok : ∃ qu : JInt t,
        JuliaLean.base.div.divBitIntegerUp x y = .ok qu ∧ qu.val = -((-x.val).fdiv y.val) := by
      unfold JuliaLean.base.div.divBitIntegerUp
      have hc_eq := cdiv_eq_tdiv_add x.val y.val hy0
      have hc_fits : t.min ≤ -((-x.val).fdiv y.val) ∧ -((-x.val).fdiv y.val) ≤ t.max :=
        (rounded_fits_iff x y hy0 .up).mpr hnot_min
      by_cases hs : t.signed = true
      · simp only [hs, ↓reduceIte, JuliaLean.base.div.div_Integer_Up, htoZero_ok,
          Bind.bind, Except.bind, Pure.pure, Except.pure]
        refine ⟨_, rfl, ?_⟩
        rw [bitAddBool_val, hneq, hd_val]
        have hcond : (decide (JuliaLean.base.div.bitGtZero x = JuliaLean.base.div.bitGtZero y) &&
            decide (x.val.tmod y.val ≠ 0)) =
            decide (((x.val < 0) = (y.val < 0)) ∧ x.val.tmod y.val ≠ 0) := by
          unfold JuliaLean.base.div.bitGtZero
          rw [← Bool.decide_and]
          apply decide_eq_decide.mpr
          by_cases hr0 : x.val.tmod y.val = 0
          · simp [hr0]
          · have hx0 : x.val ≠ 0 := fun h => hr0 (by rw [h, Int.zero_tmod])
            by_cases h1 : x.val < 0 <;> by_cases h2 : y.val < 0 <;>
              simp [hr0, h1, h2, show (x.val > 0) ↔ ¬ (x.val < 0) by omega,
                show (y.val > 0) ↔ ¬ (y.val < 0) by omega]
        rw [hcond]
        have hval_eq : x.val.tdiv y.val +
            (if decide (((x.val < 0) = (y.val < 0)) ∧ x.val.tmod y.val ≠ 0) = true then 1 else 0) =
            -((-x.val).fdiv y.val) := by
          rw [hc_eq]
          by_cases hc : ((x.val < 0) = (y.val < 0)) ∧ x.val.tmod y.val ≠ 0 <;> simp [hc]
        rw [hval_eq, wrapInt_of_inRange t _ hc_fits]
      · have hu : t.signed = false := Bool.eq_false_iff.mpr hs
        simp only [hu, Bool.false_eq_true, ↓reduceIte, JuliaLean.base.div.div_Unsigned_Up,
          htoZero_ok, Bind.bind, Except.bind, Pure.pure, Except.pure]
        have hx0 : 0 ≤ x.val := nonneg_of_unsigned hu x
        have hy_nn : 0 ≤ y.val := nonneg_of_unsigned hu y
        refine ⟨_, rfl, ?_⟩
        rw [bitAddBool_val, hneq, hd_val]
        have hval_eq : x.val.tdiv y.val + (if decide (x.val.tmod y.val ≠ 0) = true then 1 else 0) =
            -((-x.val).fdiv y.val) := by
          rw [hc_eq]
          have hsame : (x.val < 0) = (y.val < 0) := by
            apply propext; exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
          by_cases hr0 : x.val.tmod y.val = 0 <;> simp [hsame, hr0]
        rw [hval_eq, wrapInt_of_inRange t _ hc_fits]
    have hquad := nearest_quadrant_val x y d rJ hy0 hd_val hsub_val
    cases mode
    · simp only [JuliaLean.base.div.divBitIntegerMode, sourceRoundingMode, ↓reduceIte]
      exact ⟨d, htoZero_ok, hd_val⟩
    · simp only [JuliaLean.base.div.divBitIntegerMode, sourceRoundingMode, reduceCtorEq, ↓reduceIte]
      exact hdown_ok
    · simp only [JuliaLean.base.div.divBitIntegerMode, sourceRoundingMode, reduceCtorEq, ↓reduceIte]
      exact hup_ok
    · -- .nearest
      simp only [JuliaLean.base.div.divBitIntegerMode, sourceRoundingMode, reduceCtorEq, ↓reduceIte,
        JuliaLean.base.div.div_Integer_Nearest, JuliaLean.base.div.divremBitIntegerNearestModes,
        JuliaLean.base.div.divremBitIntegerNearest, JuliaLean.base.div.divrem_Integer_Nearest,
        hdr_ok, Bind.bind, Except.bind, Pure.pure, Except.pure]
      unfold JuliaLean.base.div.bitVal JuliaLean.base.div.bitHalf
      let tie := JuliaLean.base.div.bitIsOdd y || JuliaLean.base.div.bitIsEven d
      have hd2_iff : (d.val.tmod 2 = 0) ↔ (d.val % 2 = 0) := by
        rw [← Int.dvd_iff_tmod_eq_zero, Int.dvd_iff_emod_eq_zero]
      refine ⟨_, nearest_quadrant_ok x y d rJ tie tie tie tie, ?_⟩
      have hq_step := hquad tie tie tie tie
        (if d.val % 2 = 0 then d.val else d.val + if (x.val < 0) ≠ (y.val < 0) then -1 else 1)
        (fun hm2 => by
          have : JuliaLean.base.div.bitIsOdd y = true := decide_eq_true hm2
          simp [tie, this])
        (fun hm2 => by
          have : JuliaLean.base.div.bitIsOdd y = false := decide_eq_false (not_not_intro hm2)
          have hev : JuliaLean.base.div.bitIsEven d = decide (d.val % 2 = 0) :=
            decide_eq_decide.mpr hd2_iff
          simp only [tie, this, Bool.false_or, hev]
          by_cases hd_ev : d.val % 2 = 0 <;>
            by_cases hx_lt : x.val < 0 <;> by_cases hy_lt : y.val < 0 <;>
            simp [hd_ev, hx_lt, hy_lt] <;> omega)
      unfold ans rounded
      simp only [reduceCtorEq, ↓reduceIte, ← hd_val]
      exact hq_step
    · -- .nearestAway
      simp only [JuliaLean.base.div.divBitIntegerMode, sourceRoundingMode, reduceCtorEq, ↓reduceIte,
        JuliaLean.base.div.div_Integer_Nearest, JuliaLean.base.div.divremBitIntegerNearestModes,
        JuliaLean.base.div.divremBitIntegerTiesAway, JuliaLean.base.div.divrem_Integer_NearestTiesAway,
        hdr_ok, Bind.bind, Except.bind, Pure.pure, Except.pure]
      unfold JuliaLean.base.div.bitVal JuliaLean.base.div.bitHalf
      let oddY := JuliaLean.base.div.bitIsOdd y
      refine ⟨_, nearest_quadrant_ok x y d rJ oddY oddY oddY oddY, ?_⟩
      have hq_step := hquad oddY oddY oddY oddY
        (d.val + if (x.val < 0) ≠ (y.val < 0) then -1 else 1)
        (fun hm2 => by
          have : oddY = true := decide_eq_true hm2
          simp [this])
        (fun hm2 => by
          have : oddY = false := decide_eq_false (not_not_intro hm2)
          by_cases hx_lt : x.val < 0 <;> by_cases hy_lt : y.val < 0 <;>
            simp [this, hx_lt, hy_lt] <;> omega)
      unfold ans rounded
      simp only [↓reduceIte, ← hd_val]
      exact hq_step
    · -- .nearestUp
      simp only [JuliaLean.base.div.divBitIntegerMode, sourceRoundingMode, reduceCtorEq, ↓reduceIte,
        JuliaLean.base.div.div_Integer_Nearest, JuliaLean.base.div.divremBitIntegerNearestModes,
        JuliaLean.base.div.divremBitIntegerTiesUp, JuliaLean.base.div.divrem_Integer_NearestTiesUp,
        hdr_ok, Bind.bind, Except.bind, Pure.pure, Except.pure]
      unfold JuliaLean.base.div.bitVal JuliaLean.base.div.bitHalf
      let oddY := JuliaLean.base.div.bitIsOdd y
      refine ⟨_, nearest_quadrant_ok x y d rJ oddY true true oddY, ?_⟩
      have hq_step := hquad oddY true true oddY
        (if (if (x.val < 0) ≠ (y.val < 0) then (-1 : Int) else 1) < 0 then d.val
         else d.val + if (x.val < 0) ≠ (y.val < 0) then -1 else 1)
        (fun hm2 => by
          have : oddY = true := decide_eq_true hm2
          simp [this])
        (fun hm2 => by
          have : oddY = false := decide_eq_false (not_not_intro hm2)
          by_cases hx_lt : x.val < 0 <;> by_cases hy_lt : y.val < 0 <;>
            simp [this, hx_lt, hy_lt] <;> omega)
      unfold ans rounded
      simp only [reduceCtorEq, ↓reduceIte, ← hd_val]
      exact hq_step
    · -- .fromZero
      simp only [JuliaLean.base.div.divBitIntegerMode, sourceRoundingMode, reduceCtorEq, ↓reduceIte,
        JuliaLean.base.div.div_Integer_FromZero, JuliaLean.base.div.divBitIntegerUpDown]
      rw [bitSignbit_eq x, bitSignbit_eq y]
      unfold ans rounded
      have hf_eq := fdiv_eq_tdiv_sub x.val y.val hy0
      have hc_eq := cdiv_eq_tdiv_add x.val y.val hy0
      by_cases hs : decide (x.val < 0) = decide (y.val < 0)
      · simp only [hs, ↓reduceIte]
        obtain ⟨qu, hqu_ok, hqu_val⟩ := hup_ok
        refine ⟨qu, hqu_ok, ?_⟩
        have hsame : (x.val < 0) = (y.val < 0) := by
          apply propext; exact decide_eq_decide.mp hs
        rw [hqu_val, hc_eq]
        by_cases hr0 : x.val.tmod y.val = 0 <;> simp [hsame, hr0]
      · simp only [hs, ↓reduceIte]
        obtain ⟨qd, hqd_ok, hqd_val⟩ := hdown_ok
        refine ⟨qd, hqd_ok, ?_⟩
        have hdiff : (x.val < 0) ≠ (y.val < 0) := fun heq => hs (decide_eq_decide.mpr (Eq.to_iff heq))
        rw [hqd_val, hf_eq]
        by_cases hr0 : x.val.tmod y.val = 0 <;> simp [hdiff, hr0] <;> omega
  · have hbad : y.val = 0 ∨ (t.signed = true ∧ x.val = t.min ∧ y.val = -1) :=
      Or.inr (Decidable.byContradiction fun hnot => hnot_fit ((rounded_fits_iff x y hy0 mode).mpr hnot))
    exact herr hbad

end ComparisonAndRoundingLemmas

end JuliaLean.Proofs.base.rational
