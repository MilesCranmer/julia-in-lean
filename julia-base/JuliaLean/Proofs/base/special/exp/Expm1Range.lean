import JuliaLean.Proofs.base.special.exp.Expm1Intervals

namespace JuliaLean.Proofs.base.special.exp.Expm1Range

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov
open JuliaLean.Proofs.RemainingGaps
open Expm1Intervals
open scoped Rat

set_option maxRecDepth 4096
set_option exponentiation.threshold 4096

private theorem neg_range_of_magnitude (T : FTy) (x : FV T)
    (h : x.magnitude ≤ (Promotion.one T).magnitude) :
    x.isnan = false ∧ FP.le (FP.ofInt T (-1)) x = true := by
  let a := FP.ofInt T (-1)
  let s := 2^(T.fmt.eb+T.fmt.sb)
  have ha : a.magnitude = (Promotion.one T).magnitude ∧
      a.signbit = true ∧ a.isnan = false ∧ a.iszero = false := by cases T <;> decide
  have ho : (Promotion.one T).magnitude < T.fmt.emax*2^T.fmt.sb := by cases T <;> decide
  have hf : x.isfinite = true := by
    have hm := Nat.lt_of_le_of_lt h ho
    have he : x.expField ≠ T.fmt.emax := by
      intro he
      rw [NaNEncoding.magnitude_parts, he, Nat.mul_comm (2^T.fmt.sb)] at hm
      omega
    simp [Fl.isfinite, he]
  have hn := UnitValue.finite_not_nan x hf
  refine ⟨hn, ?_⟩
  cases hs : x.signbit
  · exact nonnegative_at_least_neg_one T x hn hs
  have bits (y : FV T) (hy : y.signbit = true) : y.magnitude = y.toBits - s := by
    have hB : s ≤ y.toBits := of_decide_eq_true hy
    have hw : 2^T.fmt.width = s+s := by cases T <;> decide
    have hU : y.toBits < s+s := hw ▸ y.bits.isLt
    change y.toBits % s = y.toBits-s
    rw [Nat.mod_eq_sub_mod hB, Nat.mod_eq_of_lt (by omega)]
  have hb := bits x hs
  have hA := bits a ha.2.1
  have hL : s ≤ x.toBits := of_decide_eq_true hs
  have hU : s ≤ a.toBits := of_decide_eq_true ha.2.1
  have hle : x.toBits ≤ a.toBits := by omega
  change Fl.le a x = true
  simp only [Fl.le, Fl.lt, Fl.eq, hn, hs, ha.2.1, ha.2.2.1, ha.2.2.2,
    Bool.not_false, Bool.false_and, Bool.false_or, Bool.true_and, bne_self_eq_false,
    Bool.false_eq_true, ite_true, ite_false, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

private theorem pack_sign_magnitude (T : FTy) (q : Nat) (k : Int) (s : Bool) :
    (Fl.packRounded s q k : FV T).magnitude = (Fl.packRounded false q k : FV T).magnitude := by
  have word (m : Nat) : (Fl.ofBits ((if s then 2^(T.fmt.eb+T.fmt.sb) else 0)+m) : FV T).magnitude =
      (Fl.ofBits m : FV T).magnitude := by
    let b := T.fmt.eb+T.fmt.sb
    have hW : 2^T.fmt.width = 2^b*2 := by cases T <;> decide
    change (((if s then 2^b else 0)+m) % 2^T.fmt.width) % 2^b = (m%2^T.fmt.width)%2^b
    simp only [hW, Nat.mod_mul_right_mod]
    cases s <;> simp
  by_cases hz : q = 0
  · subst q
    change (Fl.zero s : FV T).magnitude = (Fl.zero false : FV T).magnitude
    cases T <;> cases s <;> decide
  unfold Fl.packRounded
  simp only [beq_iff_eq, hz, ite_false]
  have infs : (Fl.inf s : FV T).magnitude = (Fl.inf false : FV T).magnitude := by
    simpa only [Fl.inf, Bool.false_eq_true, ite_false, Nat.zero_add] using
      word (T.fmt.emax*2^T.fmt.sb)
  by_cases hc : q ≥ 2^(T.fmt.sb+1)
  · simp only [hc, ite_true]
    split
    · exact infs
    · simpa only [Bool.false_eq_true, ite_false, Nat.zero_add] using word _
  · simp only [hc, ite_false]
    split
    · exact infs
    · simpa only [Bool.false_eq_true, ite_false, Nat.zero_add] using word _

theorem round_range (T : FTy) (n : Int) (d : Nat) (s : Bool) (hd : 0 < d)
    (hn : -(d : Int) ≤ n) :
    (Fl.roundRat n d s : FV T).isnan = false ∧
      FP.le (FP.ofInt T (-1)) (Fl.roundRat n d s) = true := by
  let r : FV T := Fl.roundRat n d s
  by_cases hz : n = 0
  · subst n
    simp only [Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hd, ite_false, ite_true]
    cases T <;> cases s <;> decide
  by_cases hs : 0 ≤ n
  · have h := RationalRounding.roundRat_positive_sign T n d s (by omega) hd
    exact ⟨h.1, nonnegative_at_least_neg_one T r h.1 h.2⟩
  let a := n.natAbs
  have ha : (a : Int) ≠ 0 := by omega
  let p : FV T := Fl.roundRat (a : Int) d false
  have hp := RationalOrder.roundRat_at_most_one T a d hd (Int.natCast_nonneg _) (by omega)
  have hc := RationalRounding.roundRat_positive_sign T a d false (by omega) hd
  have ho := UnitValue.one_class T
  have hb := (FloatOrdering.nonnegative_le_iff p (Promotion.one T) hc.1 ho.1 hc.2 ho.2).mp hp
  have hm : r.magnitude = p.magnitude := by
    have hh : (a : Int).natAbs = n.natAbs := Int.natAbs_natCast _
    change (Fl.roundRat n d s : FV T).magnitude = (Fl.roundRat (a : Int) d false : FV T).magnitude
    simp only [Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hd, hz, ha, ite_false,
      show n < 0 by omega, show ¬ (a : Int) < 0 by omega, decide_true, decide_false, hh]
    split
    · cases T <;> decide
    · split
      · cases T <;> decide
      · exact pack_sign_magnitude T _ _ _
  apply neg_range_of_magnitude T r
  rw [hm, Fl.magnitude, Fl.magnitude,
    Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits p hc.2),
    Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits (Promotion.one T) ho.2)]
  exact hb

theorem convert_range (S T : FTy) (x : FV S) (hf : x.isfinite = true)
    (hv : (-1 : Rat) ≤ value x) :
    let y : FV T := FP.conv x
    y.isnan = false ∧ FP.le (FP.ofInt T (-1)) y = true := by
  by_cases he : S = T
  · subst S
    have h : (FP.conv x : FV T) = x := by
      simp only [FP.conv, Fl.convert, BEq.rfl, ite_true, NaNEncoding.ofBits_toBits]
    rw [h]
    exact ⟨UnitValue.finite_not_nan x hf, finite_at_least_neg_one T x hf hv⟩
  have hfmt : T.fmt ≠ S.fmt := by
    cases S <;> cases T <;> simp_all [FTy.fmt, half, single, double]
  have hd := finite_denominator_positive x hf
  have hden : (0 : Int) < x.toRat.2 := Int.natCast_pos.mpr hd
  have hbound : -(x.toRat.2 : Int) ≤ x.toRat.1 := by
    have hneg : ((-1 : Int) /. 1) = (-1 : Rat) := by decide
    have hh : (-1 : Int) /. 1 ≤ value x := hneg ▸ hv
    have h := (div_le (show (0 : Int) < 1 by decide) hden).mp hh
    omega
  have hc : (FP.conv x : FV T) = Fl.roundRat x.toRat.1 x.toRat.2 x.signbit := by
    simp only [FP.conv, Fl.convert, beq_iff_eq, hfmt, DivisionZero.finite_not_nan x hf,
      DivisionZero.finite_not_inf x hf, Bool.false_eq_true, ite_false]
  rw [hc]
  exact round_range T _ _ _ hd hbound

theorem narrow_range (S T : FTy) (x : FV S) (hn : x.isnan = false)
    (hx : FP.le (FP.ofInt S (-1)) x = true) :
    let y : FV T := FP.conv x
    y.isnan = false ∧ FP.le (FP.ofInt T (-1)) y = true := by
  cases hs : x.signbit
  · have hc := RationalRounding.convert_class S T x hn
    exact ⟨hc.1, nonnegative_at_least_neg_one T _ hc.1 (hc.2.trans hs)⟩
  let l := FP.ofInt S (-1)
  let u := FP.ofInt S 1
  have hc : l.signbit = true ∧ u.signbit = false ∧ l.iszero = false ∧
      u.iszero = false ∧ l.isnan = false ∧ u.isnan = false := by cases S <;> decide
  have hl : FP.lt x l = false := by
    change Fl.le l x = true at hx
    simp [Fl.le, Fl.lt, Fl.eq, hc.1, hc.2.2.1, hc.2.2.2.2.1, hn, hs] at hx
    simp [FP.lt, Fl.lt, hc.1, hc.2.2.1, hc.2.2.2.2.1, hn, hs,
      show ¬l.toBits < x.toBits by omega]
  have hu : FP.lt u x = false := by
    simp [FP.lt, Fl.lt, hn, hs, hc.2.1, hc.2.2.2.1, hc.2.2.2.2.2]
  have h := Expm1Bounds.cutoff_magnitude S x l u u hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1
    hc.2.2.2.2.1 hc.2.2.2.2.2 hn hl hu (by cases S <;> decide)
    (by cases S <;> decide) (by cases S <;> decide) 1 1 (by cases S <;> decide)
  have hd := Int.natCast_pos.mpr (finite_denominator_positive x h.1)
  apply convert_range S T x h.1
  have hneg : ((-1 : Int) /. 1) = (-1 : Rat) := by decide
  rw [← hneg]
  apply (div_le (by decide) hd).mpr
  omega

private theorem fma_range (T : FTy)
    (fma_exact : ∀ x y z : FV T, x.isfinite = true → y.isfinite = true → z.isfinite = true →
      ∃ s : Bool, FP.fma x y z =
        Fl.roundRat (x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
          z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int))
          (x.toRat.2*y.toRat.2*z.toRat.2) s)
    (x y z : FV T) (hx : x.isfinite = true)
    (hy : y.isfinite = true) (hz : z.isfinite = true)
    (h : (-1 : Rat) ≤ value x * value y + value z) :
    (FP.fma x y z).isnan = false ∧ FP.le (FP.ofInt T (-1)) (FP.fma x y z) = true := by
  obtain ⟨s, hs⟩ := fma_exact x y z hx hy hz
  let d := x.toRat.2*y.toRat.2*z.toRat.2
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos (finite_denominator_positive x hx)
    (finite_denominator_positive y hy)) (finite_denominator_positive z hz)
  rw [fma_ideal x y z hx hy hz] at h
  have hneg : ((-1 : Int) /. 1) = (-1 : Rat) := by decide
  rw [← hneg] at h
  have hh := (div_le (by decide : (0 : Int) < 1) (Int.natCast_pos.mpr hd)).mp h
  rw [hs]
  apply round_range T _ _ s hd
  change -(d : Int) ≤ _
  omega

abbrev fma32_range := fma_range .f32 RoundBound.fma32_eq_roundRat

abbrev fma64_range := fma_range .f64
  (fun x y z hx hy hz => ⟨_, Expm1Arithmetic.fma64_eq_roundRat x y z hx hy hz⟩)

end JuliaLean.Proofs.base.special.exp.Expm1Range
