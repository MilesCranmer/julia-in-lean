import JuliaLean.Proofs.Search.roundints.SandwichPart2
import JuliaLean.Proofs.RemainingGaps.Arithmetic.RatOrder
import JuliaLean.Proofs.RemainingGaps.Arithmetic.DecodedPacking
import JuliaLean.Proofs.RemainingGaps.Arithmetic.Packing
import JuliaLean.Proofs.RemainingGaps.Arithmetic.RoundTrip
import JuliaLean.Proofs.Search.roundints.TiesAway

namespace JuliaLean.Proofs.Search.roundints.Rounding.TiesUpGrid

open JuliaLean
open JuliaLean.Promotion hiding magKey magKey_zero magKey_strictMono
open JuliaLean.MathFuncs.ProofsBits (rq)
open JuliaLean.FloatFuncs.ProofRound (rq_upper_bound rq_lower_bound rq_monotone rq_cross_eq dyadic_grid_gap)
open JuliaLean.Proofs.RemainingGaps.RationalOrder (log2_monotone)

set_option maxRecDepth 32768
set_option exponentiation.threshold 4096

private def quantizeNat (p n : Nat) : Nat :=
  rq n (2 ^ (n.log2 - p)) * 2 ^ (n.log2 - p)

private theorem quantizeNat_zero (p : Nat) : quantizeNat p 0 = 0 := by
  simp [quantizeNat, rq]

private theorem quantize_bounds (p n : Nat) :
    n < 2 ^ (p + 1) * 2 ^ (n.log2 - p) ∧
    (0 < n.log2 - p → 2 ^ p * 2 ^ (n.log2 - p) ≤ n) := by
  by_cases hp : p ≤ n.log2
  · rw [← Nat.pow_add, ← Nat.pow_add]
    have hu : p + 1 + (n.log2 - p) = n.log2 + 1 := by omega
    rw [hu, Nat.add_sub_of_le hp]
    exact ⟨Nat.lt_log2_self, fun h => Nat.log2_self_le (by intro hn; subst n; simp at h)⟩
  · have hk : n.log2 - p = 0 := by omega
    simp only [hk, Nat.pow_zero, Nat.mul_one]
    constructor
    · by_cases hz : n = 0
      · rw [hz]; exact Nat.two_pow_pos _
      · exact (Nat.log2_lt hz).mp (by omega)
    · omega

private theorem quantizeNat_monotone (p n m : Nat) (h : n ≤ m) :
    quantizeNat p n ≤ quantizeNat p m := by
  let k := n.log2 - p
  let l := m.log2 - p
  have hkl : k ≤ l := Nat.sub_le_sub_right (log2_monotone n m h) p
  change rq n (2 ^ k) * 2 ^ k ≤ rq m (2 ^ l) * 2 ^ l
  rcases Nat.lt_or_eq_of_le hkl with hlt | heq
  · obtain ⟨hu, _⟩ := quantize_bounds p n
    obtain ⟨_, hl⟩ := quantize_bounds p m
    have hn := rq_upper_bound _ _ _ (Nat.two_pow_pos k) hu
    have hm := rq_lower_bound _ _ _ (Nat.two_pow_pos l) (hl (by omega))
    calc
      _ ≤ 2 ^ (p + 1) * 2 ^ k := Nat.mul_le_mul_right _ hn
      _ = 2 ^ p * (2 * 2 ^ k) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ 2 ^ p * 2 ^ l := Nat.mul_le_mul_left _ (dyadic_grid_gap _ _ hlt)
      _ ≤ _ := Nat.mul_le_mul_right _ hm
  · rw [← heq]
    exact Nat.mul_le_mul_right _ (rq_monotone n m _ (Nat.two_pow_pos _) h)
open JuliaLean.MathFuncs.ProofsBits (rq_exact) in
private theorem quantizeNat_scale (p n d : Nat) :
    quantizeNat p (n * 2 ^ d) = quantizeNat p n * 2 ^ d := by
  by_cases hn : n = 0
  · subst n
    simp only [Nat.zero_mul, quantizeNat_zero]
  unfold quantizeNat
  rw [Fl.log2_mul_pow n d hn]
  by_cases h : p ≤ n.log2
  · have he : n.log2 + d - p = n.log2 - p + d := by omega
    rw [he, Nat.pow_add, JuliaLean.FloatFuncs.ProofRound.rq_scale _ _
      _ (Nat.two_pow_pos _) (Nat.two_pow_pos _), Nat.mul_assoc]
  · have he : n.log2 - p = 0 := by omega
    let k := n.log2 + d - p
    have hk : k ≤ d := by dsimp only [k]; omega
    have hd : 2 ^ k ∣ n * 2 ^ d :=
      Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 hk) n
    have hq : rq n 1 = n := by rw [rq_exact _ _ (by decide) (Nat.mod_one _)]; exact Nat.div_one _
    change rq (n * 2 ^ d) (2 ^ k) * 2 ^ k = _
    rw [rq_exact _ _ (Nat.two_pow_pos k) (Nat.mod_eq_zero_of_dvd hd), Nat.div_mul_cancel hd,
      he, Nat.pow_zero, hq, Nat.mul_one]


def quantize (p : Nat) (n : Int) : Int :=
  if n < 0 then -(quantizeNat p n.natAbs : Int) else (quantizeNat p n.natAbs : Int)

theorem quantize_monotone (p : Nat) (n m : Int) (h : n ≤ m) : quantize p n ≤ quantize p m := by
  by_cases hn : n < 0 <;> by_cases hm : m < 0
  · have h' := quantizeNat_monotone p m.natAbs n.natAbs (by omega)
    simp only [quantize, hn, hm, ite_true]
    omega
  · simp only [quantize, hn, hm, ite_true, ite_false]
    omega
  · omega
  · have h' := quantizeNat_monotone p n.natAbs m.natAbs (by omega)
    simp only [quantize, hn, hm, ite_false]
    omega

theorem quantize_scale (p : Nat) (n : Int) (d : Nat) :
    quantize p (n * ((2 ^ d : Nat) : Int)) = quantize p n * ((2 ^ d : Nat) : Int) := by
  have hp : (0 : Int) < (2 ^ d : Nat) := Int.natCast_pos.mpr (Nat.two_pow_pos d)
  by_cases h : n < 0
  · simp only [quantize, h, Int.mul_neg_of_neg_of_pos h hp, ite_true, Int.natAbs_mul,
      Int.natAbs_natCast, quantizeNat_scale, Int.natCast_mul, Int.neg_mul]
  · have hn : 0 ≤ n := Int.le_of_not_gt h
    have hm := Int.mul_nonneg hn (Int.le_of_lt hp)
    simp only [quantize, h, Int.not_lt.mpr hm, ite_false, Int.natAbs_mul,
      Int.natAbs_natCast, quantizeNat_scale, Int.natCast_mul]

open SandwichPart2 (sw_good)
open JuliaLean.Proofs.RemainingGaps.DecodedPacking (signedMantissa packRounded_value)
open JuliaLean.Proofs.RemainingGaps.FloatPacking (packRounded_finite)

theorem roundRat_key (T : FTy) (n : Int) (zs : Bool)
    (hcap : n.natAbs.log2 - T.fmt.sb + 2 < T.fmt.emax) :
    let r : FV T := Fl.roundRat n T.fmt.den zs
    r.isfinite = true ∧ r.key = quantize T.fmt.sb n := by
  let f := T.fmt
  let D := f.bias + f.sb - 1
  let K := n.natAbs.log2 - f.sb
  let k := (K : Int) - D
  let q := rq n.natAbs (2 ^ K)
  have hgood := sw_good T
  have hb := hgood.bias_pos
  change 1 ≤ f.bias at hb
  have hd₀ : (T.fmt.den == 0) = false :=
    beq_eq_false_iff_ne.mpr (Nat.ne_of_gt T.fmt.den_pos)
  by_cases hz : n = 0
  · subst n
    simpa only [Fl.roundRat, hd₀, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true,
      quantize, Int.natAbs_zero, quantizeNat_zero, Int.natCast_zero,
      show ¬ (0 : Int) < 0 by decide] using Fl.zero_spec hgood zs
  have hn : n.natAbs ≠ 0 := by omega
  have hn₀ : (n == 0) = false := by simpa only [beq_eq_false_iff_ne] using hz
  have hD : (D : Int) = f.bias + f.sb - 1 := by dsimp only [D]; omega
  have hk₀ : 1 - (f.bias : Int) - f.sb ≤ k := by dsimp only [k]; omega
  have hk₁ : k + 1 + f.bias + f.sb < f.emax := by
    change K + 2 < f.emax at hcap
    dsimp only [k]
    omega
  have he : Fl.floorLog2Rat n.natAbs f.den = (n.natAbs.log2 : Int) - D :=
    Fl.floorLog2Rat_pow _ _ hn
  have hsmall : (n.natAbs.log2 : Int) - (D : Int) < (f.emax : Int) - f.bias := by
    have hk : (n.natAbs.log2 : Int) ≤ (K : Int) + f.sb := by dsimp only [K]; omega
    omega
  have hscale : max ((n.natAbs.log2 : Int) - D - f.sb) (1 - (f.bias : Int) - f.sb) = k := by
    dsimp only [k, K]
    omega
  have hrq (a b : Nat) : Fl.roundQuotient a b = rq a b := rfl
  have hpack : (Fl.roundRat n f.den zs : FV T) = Fl.packRounded (decide (n < 0)) q k := by
    change (Fl.roundRat n f.den zs : Fl f) = _
    change (f.den == 0) = false at hd₀
    unfold Fl.roundRat
    simp only [hd₀, hn₀, Bool.false_eq_true, ite_false, he, hscale, Int.not_le.mpr hsmall,
      show ¬ (n.natAbs.log2 : Int) - D < -((f.bias : Int) + f.sb) - 1 by omega]
    by_cases h : 0 ≤ k
    · rw [if_pos h]
      have hp : f.den * 2 ^ k.toNat = 2 ^ K := by
        change 2 ^ D * 2 ^ k.toNat = _
        rw [← Nat.pow_add, show D + k.toNat = K by dsimp only [k] at h ⊢; omega]
      rw [hp, hrq]
    · rw [if_neg h]
      change Fl.packRounded _ (Fl.roundQuotient (n.natAbs * 2 ^ (-k).toNat) f.den) k = _
      rw [hrq]
      congr 1
      apply rq_cross_eq _ _ _ _ f.den_pos (Nat.two_pow_pos _)
      rw [Nat.mul_assoc, ← Nat.pow_add, show (-k).toNat + K = D by dsimp only [k] at h ⊢; omega]
      rfl
  obtain ⟨hu, hl⟩ := quantize_bounds f.sb n.natAbs
  have hq : q ≤ 2 ^ (f.sb + 1) := rq_upper_bound _ _ _ (Nat.two_pow_pos K) hu
  have hlo : 2 ^ f.sb ≤ q ∨ k = 1 - (f.bias : Int) - f.sb := by
    by_cases h : 0 < K
    · exact Or.inl (rq_lower_bound _ _ _ (Nat.two_pow_pos K) (hl h))
    · exact Or.inr (by dsimp only [k]; omega)
  rw [hpack]
  let r : FV T := Fl.packRounded (decide (n < 0)) q k
  have hf : r.isfinite = true := packRounded_finite T _ q k hq hk₀ hk₁
  refine ⟨hf, ?_⟩
  obtain ⟨hp, hkey⟩ := Fl.toRat_key hgood r hf
  have hv := packRounded_value (f := f) (decide (n < 0)) q k hq hk₀ hk₁ hlo
  change r.toRat.1 * ((2 ^ (-k).toNat : Nat) : Int) =
    signedMantissa (decide (n < 0)) q * ((2 ^ k.toNat : Nat) : Int) * (r.toRat.2 : Int) at hv
  have hpow : f.den * 2 ^ k.toNat = 2 ^ K * 2 ^ (-k).toNat := by
    change 2 ^ D * 2 ^ k.toNat = _
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    have hh := Int.toNat_sub_toNat_neg k
    dsimp only [k] at hh
    omega
  have hs : quantize f.sb n = signedMantissa (decide (n < 0)) q * ((2 ^ K : Nat) : Int) := by
    by_cases h : n < 0 <;>
      simp only [quantize, quantizeNat, signedMantissa, h, decide_true, decide_false,
        ite_true, ite_false, Bool.false_eq_true, Int.natCast_mul, Int.neg_mul, q, K]
  apply Int.eq_of_mul_eq_mul_right (show (r.toRat.2 : Int) ≠ 0 by omega)
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos ((-k).toNat))))
  rw [← hkey, hs]
  calc
    _ = (r.toRat.1 * ((2 ^ (-k).toNat : Nat) : Int)) * (f.den : Int) := by ac_rfl
    _ = (signedMantissa (decide (n < 0)) q * ((2 ^ k.toNat : Nat) : Int) *
          (r.toRat.2 : Int)) * (f.den : Int) := by rw [hv]
    _ = (signedMantissa (decide (n < 0)) q * (r.toRat.2 : Int)) *
        ((f.den * 2 ^ k.toNat : Nat) : Int) := by rw [Int.natCast_mul]; ac_rfl
    _ = _ := by rw [hpow, Int.natCast_mul]; ac_rfl

private def wideShift (T : FTy) : Nat := 1074 - (T.fmt.bias + T.fmt.sb - 1)

private theorem wideDen (T : FTy) :
    (2 ^ 1074 : Nat) = T.fmt.den * 2 ^ wideShift T := by
  cases T <;> decide

open JuliaLean.FloatFuncs.ProofRound (key64 key64_rat) in
open SandwichPart2 (sw_toF64_isfinite sw_toF64_toRat) in
open SandwichPart2 (sw_convert_same) in
private theorem toD_key (T : FTy) (x : FV T) (hx : x.isfinite = true) :
    let w := JuliaLean.MathCov.FP.toD x
    Float.F64.isfinite w = true ∧ key64 w = x.key * ((2 ^ wideShift T : Nat) : Int) := by
  let w : FV .f64 := Fl.convert x
  have hwk : w.isfinite = true ∧ w.key * (T.fmt.den : Int) =
      x.key * (FTy.f64.fmt.den : Int) := by
    dsimp only [w]
    cases T with
    | f16 =>
      have h := Fl.convert_widen_key (sw_good .f16) (sw_good .f64) (by decide) (by decide) (by decide) x
      exact ⟨h.2.2.1.trans hx, (h.2.2.2.2 hx).1⟩
    | f32 =>
      have h := Fl.convert_widen_key (sw_good .f32) (sw_good .f64) (by decide) (by decide) (by decide) x
      exact ⟨h.2.2.1.trans hx, (h.2.2.2.2 hx).1⟩
    | f64 =>
      rw [sw_convert_same]
      exact ⟨hx, rfl⟩
  obtain ⟨hw, hkey⟩ := hwk
  change Float.F64.isfinite (Fl.toF64 w) = true ∧
    key64 (Fl.toF64 w) = x.key * ((2 ^ wideShift T : Nat) : Int)
  have hf : Float.F64.isfinite (Fl.toF64 w) = true := (sw_toF64_isfinite w).trans hw
  refine ⟨hf, ?_⟩
  have hk := key64_rat (Fl.toF64 w) hf
  rw [sw_toF64_toRat] at hk
  obtain ⟨hd, hwk⟩ := Fl.toRat_key (sw_good .f64) w hw
  change w.toRat.1 * ((2 ^ 1074 : Nat) : Int) = w.key * (w.toRat.2 : Int) at hwk
  have h64 : key64 (Fl.toF64 w) = w.key :=
    Int.eq_of_mul_eq_mul_right (by omega : (w.toRat.2 : Int) ≠ 0) (hk.symm.trans hwk)
  rw [h64]
  have hD : (FTy.f64.fmt.den : Int) = (T.fmt.den : Int) * ((2 ^ wideShift T : Nat) : Int) := by
    change ((2 ^ 1074 : Nat) : Int) = _
    rw [wideDen T, Int.natCast_mul]
  rw [hD, ← Int.mul_assoc, Int.mul_right_comm x.key] at hkey
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr T.fmt.den_pos)) hkey

open JuliaLean.FloatFuncs.ProofRound (add_small_key key64 key64_rat) in
open SandwichPart2 (sw_ofF64_isfinite sw_ofF64_toRat) in
open JuliaLean.Proofs.RemainingGaps.RoundTrip (roundRat_common_factor) in
set_option maxRecDepth 8192 in
theorem add_key (T : FTy) (hT : T ≠ .f64) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hwide : ((x.key + y.key) * ((2 ^ wideShift T : Nat) : Int)).natAbs < 2 ^ 1126)
    (hcap : (quantize 52 (x.key + y.key)).natAbs.log2 - T.fmt.sb + 2 < T.fmt.emax) :
    let z := JuliaLean.MathCov.FP.add x y
    z.isfinite = true ∧ z.key = quantize T.fmt.sb (quantize 52 (x.key + y.key)) := by
  let a := JuliaLean.MathCov.FP.toD x
  let b := JuliaLean.MathCov.FP.toD y
  let w := Float.F64.add a b
  let V : FV .f64 := Fl.ofF64 w
  let q := quantize 52 (x.key + y.key)
  let C : Int := ((2 ^ wideShift T : Nat) : Int)
  obtain ⟨ha, hak⟩ := toD_key T x hx
  obtain ⟨hb, hbk⟩ := toD_key T y hy
  change key64 a = x.key * C at hak
  change key64 b = y.key * C at hbk
  have hs : key64 a + key64 b = (x.key + y.key) * C := by rw [hak, hbk, Int.add_mul]
  obtain ⟨hw, hkey⟩ := add_small_key a b ha hb (by rw [hs]; exact hwide)
  rw [hs] at hkey
  have hquant (n : Int) : JuliaLean.FloatFuncs.ProofRound.quantizeSigned n = quantize 52 n := by
    simp only [JuliaLean.FloatFuncs.ProofRound.quantizeSigned, JuliaLean.FloatFuncs.ProofRound.quantizeNat,
      JuliaLean.FloatFuncs.ProofRound.quantizeKey, Nat.one_mul, quantize, quantizeNat]
  rw [hquant] at hkey
  change key64 w = quantize 52 ((x.key + y.key) * ((2 ^ wideShift T : Nat) : Int)) at hkey
  rw [quantize_scale] at hkey
  have hv : V.isfinite = true := (sw_ofF64_isfinite w).trans hw
  have hvd := (Fl.toRat_key (sw_good .f64) V hv).1
  have hr := key64_rat w hw
  rw [← sw_ofF64_toRat, hkey, wideDen T, Int.natCast_mul] at hr
  change V.toRat.1 * ((T.fmt.den : Int) * C) = (q * C) * (V.toRat.2 : Int) at hr
  have hratio : V.toRat.1 * (T.fmt.den : Int) = q * (V.toRat.2 : Int) := by
    have hC : 0 < C := Int.natCast_pos.mpr (Nat.two_pow_pos _)
    apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hC)
    simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using hr
  have hfmt : (T.fmt == FTy.f64.fmt) = false := by cases T <;> first | decide | contradiction
  have hconv : (Fl.convert V : FV T) = Fl.roundRat q T.fmt.den V.signbit := by
    simp only [Fl.convert, hfmt, ite_false, Fl.isnan_of_finite hv, Fl.isinf_of_finite hv, Bool.false_eq_true]
    change (Fl.roundRat V.toRat.1 V.toRat.2 V.signbit : FV T) = _
    rw [← roundRat_common_factor V.toRat.1 V.toRat.2 T.fmt.den V.signbit hvd T.fmt.den_pos,
      hratio, Nat.mul_comm V.toRat.2 T.fmt.den, roundRat_common_factor _ _ _ _ T.fmt.den_pos hvd]
  change (Fl.convert V : FV T).isfinite = true ∧ (Fl.convert V : FV T).key = _
  rw [hconv]
  exact roundRat_key T q V.signbit hcap

open JuliaLean.MathFuncs.ProofsBits (rq_exact) in
private theorem quantizeNat_pow (p j : Nat) : quantizeNat p (2 ^ j) = 2 ^ j := by
  unfold quantizeNat
  rw [Nat.log2_two_pow]
  have hd : 2 ^ (j - p) ∣ (2 ^ j : Nat) := Nat.pow_dvd_pow 2 (by omega)
  rw [rq_exact _ _ (Nat.two_pow_pos _) (Nat.mod_eq_zero_of_dvd hd)]
  exact Nat.div_mul_cancel hd

theorem quantize_abs_le_pow (p j : Nat) (n : Int) (h : n.natAbs ≤ 2 ^ j) :
    (quantize p n).natAbs ≤ 2 ^ j := by
  have h' := quantizeNat_monotone p n.natAbs (2 ^ j) h
  rw [quantizeNat_pow] at h'
  by_cases hn : n < 0 <;>
    simpa only [quantize, hn, ite_true, ite_false, Int.natAbs_neg, Int.natAbs_natCast] using h'

open JuliaLean.MathFuncs.ProofsBits (rq_exact) in
private theorem quantizeNat_exact (p n : Nat) (h : n < 2 ^ (p + 1)) :
    quantizeNat p n = n := by
  by_cases hz : n = 0
  · subst n
    exact quantizeNat_zero p
  have hl := (Nat.log2_lt hz).mpr h
  have he : n.log2 - p = 0 := by omega
  unfold quantizeNat
  rw [he, Nat.pow_zero, rq_exact _ _ (by decide) (Nat.mod_one _), Nat.div_one, Nat.mul_one]

theorem quantize_exact (p : Nat) (n : Int) (h : n.natAbs < 2 ^ (p + 1)) :
    quantize p n = n := by
  unfold quantize
  rw [quantizeNat_exact p n.natAbs h]
  split <;> omega

private theorem quantize_neg (p : Nat) (n : Int) : quantize p (-n) = -(quantize p n) := by
  by_cases hz : n = 0
  · subst n
    simp [quantize, quantizeNat_zero]
  · by_cases hn : n < 0
    · simp only [quantize, hn, show ¬ -n < 0 by omega, ite_true, ite_false,
        Int.natAbs_neg, Int.neg_neg]
    · simp only [quantize, hn, show -n < 0 by omega, ite_true, ite_false, Int.natAbs_neg]

open JuliaLean.FloatFuncs.ProofRound (rq_near_upper rq_near_lower) in
private theorem quantizeNat_near (p m k r : Nat)
    (hm : 2 ^ p < m) (hm' : m < 2 ^ (p + 1)) (hr : 2 * r < 2 ^ k) :
    quantizeNat p (m * 2 ^ k + r) = m * 2 ^ k ∧
    quantizeNat p (m * 2 ^ k - r) = m * 2 ^ k := by
  let g := 2 ^ k
  have hg : 0 < g := Nat.two_pow_pos _
  have hbase : 2 ^ (p + k) = 2 ^ p * g := Nat.pow_add _ _ _
  have hhigh : 2 ^ (p + k + 1) = 2 ^ (p + 1) * g := by
    rw [show p + k + 1 = p + 1 + k by omega, Nat.pow_add]
  have hl := Nat.mul_le_mul_right g (show 2 ^ p + 1 ≤ m by omega)
  have hu := Nat.mul_le_mul_right g (show m + 1 ≤ 2 ^ (p + 1) by omega)
  simp only [Nat.add_mul, Nat.one_mul] at hl hu
  have scale (z : Nat) (hz₁ : 2 ^ (p + k) ≤ z) (hz₂ : z < 2 ^ (p + k + 1)) :
      z.log2 - p = k := by
    have hz : z ≠ 0 := by have := Nat.two_pow_pos (p + k); omega
    have h₁ := (Nat.le_log2 hz).mpr hz₁
    have h₂ := (Nat.log2_lt hz).mpr hz₂
    omega
  have hs₁ : (m * g + r).log2 - p = k := scale _ (by rw [hbase]; omega) (by rw [hhigh]; omega)
  have hs₂ : (m * g - r).log2 - p = k := scale _ (by rw [hbase]; omega) (by rw [hhigh]; omega)
  change quantizeNat p (m * g + r) = m * g ∧ quantizeNat p (m * g - r) = m * g
  unfold quantizeNat
  rw [hs₁, hs₂, rq_near_upper m g r hg hr, rq_near_lower m g r (by omega) hg hr]
  exact ⟨rfl, rfl⟩

private theorem quantize_near (p k r : Nat) (m : Int)
    (hm : 2 ^ p < m.natAbs) (hm' : m.natAbs < 2 ^ (p + 1)) (hr : 2 * r < 2 ^ k) :
    let g := ((2 ^ k : Nat) : Int)
    quantize p (m * g + r) = m * g ∧ quantize p (m * g - r) = m * g := by
  let g := 2 ^ k
  have hg : 0 < g := Nat.two_pow_pos _
  have hmg : g ≤ m.natAbs * g := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right g
      (show 1 ≤ m.natAbs by have := Nat.two_pow_pos p; omega)
  obtain ⟨h₁, h₂⟩ := quantizeNat_near p m.natAbs k r hm hm' hr
  have positive (a : Nat) : quantize p (a : Int) = (quantizeNat p a : Int) := by
    simp only [quantize, show ¬ (a : Int) < 0 by omega, ite_false, Int.natAbs_natCast]
  have hr' : r ≤ m.natAbs * g := by omega
  have plus : ((m.natAbs * g + r : Nat) : Int) = (m.natAbs : Int) * (g : Int) + (r : Int) := by
    rw [Int.natCast_add, Int.natCast_mul]
  have minus : ((m.natAbs * g - r : Nat) : Int) = (m.natAbs : Int) * (g : Int) - (r : Int) := by
    rw [Int.ofNat_sub hr', Int.natCast_mul]
  change quantize p (m * (g : Int) + r) = m * (g : Int) ∧
    quantize p (m * (g : Int) - r) = m * (g : Int)
  by_cases hn : m < 0
  · have he : m = -(m.natAbs : Int) := by omega
    have hmg' : m * (g : Int) = -((m.natAbs : Int) * (g : Int)) := by
      conv => lhs; rw [he, Int.neg_mul]
    have l : m * (g : Int) + (r : Int) = -((m.natAbs * g - r : Nat) : Int) := by
      rw [minus, hmg']
      omega
    have u : m * (g : Int) - (r : Int) = -((m.natAbs * g + r : Nat) : Int) := by
      rw [plus, hmg', Int.neg_add]
      omega
    rw [l, u, quantize_neg, quantize_neg, positive, positive, h₁, h₂, Int.natCast_mul, hmg']
    exact ⟨rfl, rfl⟩
  · have he : (m.natAbs : Int) = m := Int.natAbs_of_nonneg (by omega)
    rw [he] at plus minus
    rw [← plus, ← minus, positive, positive, h₁, h₂, Int.natCast_mul, he]
    exact ⟨rfl, rfl⟩

private def keyExponent (T : FTy) : Nat := T.fmt.bias + T.fmt.sb - 1

private theorem add_key_of_small (T : FTy) (hT : T ≠ .f64) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (h : (x.key + y.key).natAbs ≤ 2 ^ (keyExponent T + T.fmt.sb + 2)) :
    let z := JuliaLean.MathCov.FP.add x y
    z.isfinite = true ∧ z.key = quantize T.fmt.sb (quantize 52 (x.key + y.key)) := by
  apply add_key T hT x y hx hy
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h)
    revert hT
    cases T <;> decide
  · have hq := quantize_abs_le_pow 52 _ _ h
    let q := (quantize 52 (x.key + y.key)).natAbs
    have hs : q.log2 ≤ keyExponent T + T.fmt.sb + 2 := by
      have h' := log2_monotone _ _ hq
      rwa [Nat.log2_two_pow] at h'
    have hb : keyExponent T + 4 < T.fmt.emax := by
      revert hT
      cases T <;> decide
    change q.log2 - T.fmt.sb + 2 < T.fmt.emax
    omega

open JuliaLean.MathCov.FP

private def firstQuarter (T : FTy) : FV T :=
  sub (div (one T) (ofInt T 4)) (epsOf (div (one T) (ofInt T 2)))

private def secondQuarter (T : FTy) : FV T :=
  add (div (one T) (ofInt T 4)) (epsOf (div (one T) (ofInt T 2)))

def tiesUpSum (T : FTy) (x : FV T) : FV T := add (add x (firstQuarter T)) (secondQuarter T)

private theorem quarter_bounds (T : FTy) (hT : T ≠ .f64) :
    (firstQuarter T).isfinite = true ∧ (secondQuarter T).isfinite = true ∧
    (firstQuarter T).key.natAbs ≤ 2 ^ keyExponent T ∧
    (secondQuarter T).key.natAbs ≤ 2 ^ keyExponent T := by
  revert hT
  cases T <;> decide

private theorem quarter_keys (T : FTy) (hT : T ≠ .f64) :
    let C := ((2 ^ (keyExponent T - 2) : Nat) : Int)
    let E := ((2 ^ (keyExponent T - (T.fmt.sb + 1)) : Nat) : Int)
    (firstQuarter T).key = C - E ∧ (secondQuarter T).key = C + E := by
  revert hT
  cases T <;> decide

private def addGrid (T : FTy) (n : Int) : Int := quantize T.fmt.sb (quantize 52 n)

private def tiesUpGrid (T : FTy) (n : Int) : Int :=
  addGrid T (addGrid T (n + (firstQuarter T).key) + (secondQuarter T).key)

private theorem tiesUpGrid_monotone (T : FTy) {x y : Int} (hxy : x ≤ y) :
    tiesUpGrid T x ≤ tiesUpGrid T y := by
  unfold tiesUpGrid addGrid
  apply quantize_monotone
  apply quantize_monotone
  apply Int.add_le_add_right
  apply quantize_monotone
  apply quantize_monotone
  exact Int.add_le_add_right hxy _

theorem tiesUpSum_key (T : FTy) (hT : T ≠ .f64) (x : FV T) (hx : x.isfinite = true)
    (hsmall : x.key.natAbs ≤ 2 ^ (keyExponent T + T.fmt.sb)) :
    (tiesUpSum T x).isfinite = true ∧
      (tiesUpSum T x).key = tiesUpGrid T x.key := by
  let A := keyExponent T + T.fmt.sb
  have hbase : 2 ^ keyExponent T ≤ 2 ^ A := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  change x.key.natAbs ≤ 2 ^ A at hsmall
  obtain ⟨ha, hb, hak, hbk⟩ := quarter_bounds T hT
  have h₁ : (x.key + (firstQuarter T).key).natAbs ≤ 2 ^ (A + 1) := by
    have hh := Int.natAbs_add_le x.key (firstQuarter T).key
    rw [Nat.pow_succ]
    omega
  let intermediate := add x (firstQuarter T)
  obtain ⟨hi, hik⟩ := add_key_of_small T hT x (firstQuarter T) hx ha
    (Nat.le_trans h₁ (Nat.pow_le_pow_right (by decide) (by omega)))
  have hib : intermediate.key.natAbs ≤ 2 ^ (A + 1) := by
    change intermediate.key = addGrid T (x.key + (firstQuarter T).key) at hik
    rw [hik]
    exact quantize_abs_le_pow _ _ _ (quantize_abs_le_pow _ _ _ h₁)
  have h₂ : (intermediate.key + (secondQuarter T).key).natAbs ≤ 2 ^ (A + 2) := by
    have hs : 2 ^ A ≤ 2 ^ (A + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hh := Int.natAbs_add_le intermediate.key (secondQuarter T).key
    rw [show A + 2 = (A + 1) + 1 by omega, Nat.pow_succ]
    omega
  obtain ⟨hfin, hkey⟩ := add_key_of_small T hT intermediate (secondQuarter T) hi hb h₂
  refine ⟨hfin, ?_⟩
  change (tiesUpSum T x).key = addGrid T (intermediate.key + (secondQuarter T).key) at hkey
  rw [hik] at hkey
  exact hkey

theorem tiesUpSum_key_monotone (T : FTy) (hT : T ≠ .f64) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hsx : x.key.natAbs ≤ 2 ^ (keyExponent T + T.fmt.sb))
    (hsy : y.key.natAbs ≤ 2 ^ (keyExponent T + T.fmt.sb)) (hxy : x.key ≤ y.key) :
    (tiesUpSum T x).key ≤ (tiesUpSum T y).key := by
  rw [(tiesUpSum_key T hT x hx hsx).2, (tiesUpSum_key T hT y hy hsy).2]
  exact tiesUpGrid_monotone T hxy

theorem key_dvd_of_ge (T : FTy) (x : FV T) (k : Nat)
    (h : 2 ^ T.fmt.sb * 2 ^ k ≤ x.key.natAbs) : ((2 ^ k : Nat) : Int) ∣ x.key := by
  have hm : x.key.natAbs = JuliaLean.Proofs.base.float.magKey T.fmt x.magnitude := by
    unfold Fl.key
    cases x.signbit <;> simp
  obtain ⟨m, hmul⟩ := JuliaLean.Proofs.base.float.magKey_grid_of_ge T.fmt k x.magnitude (hm ▸ h)
  unfold Fl.key
  rw [hmul, Int.natCast_mul]
  cases x.signbit <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · exact ⟨(m : Int), Int.mul_comm _ _⟩
  · exact ⟨-(m : Int), by rw [Int.mul_neg, Int.mul_comm ((2 ^ k : Nat) : Int)]⟩

theorem key_predecessor_bound (T : FTy) (x : FV T) (m : Int) (k : Nat)
    (h₁ : 2 ^ T.fmt.sb < m.natAbs)
    (hx : x.key < m * ((2 ^ k : Nat) : Int)) :
    x.key ≤ (m - 1) * ((2 ^ k : Nat) : Int) := by
  let g := 2 ^ k
  have hg : (0 : Int) < (g : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  by_cases h : x.key ≤ (m - 1) * (g : Int)
  · exact h
  have hlarge : 2 ^ T.fmt.sb * g ≤ x.key.natAbs := by
    by_cases hpos : 0 ≤ m
    · have hp := Int.mul_le_mul_of_nonneg_right
        (show ((2 ^ T.fmt.sb : Nat) : Int) ≤ m - 1 by omega) (Int.le_of_lt hg)
      rw [← Int.natCast_mul] at hp
      omega
    · have hp := Int.mul_le_mul_of_nonneg_right
        (show m ≤ -((2 ^ T.fmt.sb : Nat) : Int) by omega) (Int.le_of_lt hg)
      change x.key < m * (g : Int) at hx
      rw [Int.neg_mul, ← Int.natCast_mul] at hp
      omega
  obtain ⟨j, hj⟩ := key_dvd_of_ge T x k hlarge
  have hl : (m - 1) * (g : Int) < j * (g : Int) := by
    rw [Int.mul_comm j, ← hj]
    omega
  have hu : j * (g : Int) < m * (g : Int) := by rwa [Int.mul_comm j, ← hj]
  have hl' := Int.lt_of_mul_lt_mul_right hl (Int.le_of_lt hg)
  have hu' := Int.lt_of_mul_lt_mul_right hu (Int.le_of_lt hg)
  omega

private theorem quantize_wide_offset (z s : Int) (k j : Nat) (hj : j ≤ k)
    (hs : s = 1 ∨ s = -1)
    (hz : z.natAbs ≤ 2 ^ 24) (hk : k - j ≤ 24) :
    quantize 52 (z * ((2 ^ k : Nat) : Int) + s * ((2 ^ j : Nat) : Int)) =
      z * ((2 ^ k : Nat) : Int) + s * ((2 ^ j : Nat) : Int) := by
  have hp : 2 ^ k = 2 ^ (k - j) * 2 ^ j := by rw [← Nat.pow_add, Nat.sub_add_cancel hj]
  rw [hp, Int.natCast_mul, ← Int.mul_assoc, ← Int.add_mul, quantize_scale]
  congr 1
  apply quantize_exact
  have hh := Int.natAbs_add_le (z * ((2 ^ (k - j) : Nat) : Int)) s
  have hm : (z * ((2 ^ (k - j) : Nat) : Int)).natAbs ≤ (2 ^ 24) * (2 ^ 24) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul hz (Nat.pow_le_pow_right (by decide) hk)
  have he : s.natAbs = 1 := by rcases hs with rfl | rfl <;> rfl
  rw [he] at hh
  omega

private theorem midpoint_grid (T : FTy) (m : Int) (a k r : Nat)
    (hnear : 2 * r < 2 ^ k)
    (h₁ : 2 ^ T.fmt.sb < (m + (a : Int)).natAbs ∧
      (m + (a : Int)).natAbs < 2 ^ (T.fmt.sb + 1))
    (h₂ : 2 ^ T.fmt.sb < (m + (a : Int) - 1).natAbs ∧
      (m + (a : Int) - 1).natAbs < 2 ^ (T.fmt.sb + 1))
    (h₃ : 2 ^ T.fmt.sb < (m + 2 * (a : Int) - 1).natAbs ∧
      (m + 2 * (a : Int) - 1).natAbs < 2 ^ (T.fmt.sb + 1))
    (hwide : ∀ z ∈ [m + (a : Int), m + (a : Int) - 1,
      m + 2 * (a : Int), m + 2 * (a : Int) - 1],
      ∀ (s : Int), s = (r : Int) ∨ s = -(r : Int) →
        quantize 52 (z * ((2 ^ k : Nat) : Int) + s) = z * ((2 ^ k : Nat) : Int) + s)
    (hfix : quantize T.fmt.sb ((m + 2 * (a : Int)) * ((2 ^ k : Nat) : Int)) =
      (m + 2 * (a : Int)) * ((2 ^ k : Nat) : Int)) :
    let g := ((2 ^ k : Nat) : Int)
    let first := (a : Int) * g - r
    let second := (a : Int) * g + r
    (m + 2 * (a : Int)) * g ≤ addGrid T (addGrid T (m * g + first) + second) ∧
    addGrid T (addGrid T ((m - 1) * g + first) + second) = (m + 2 * (a : Int) - 1) * g := by
  let g := ((2 ^ k : Nat) : Int)
  let u := m + (a : Int)
  let v := m + 2 * (a : Int)
  have w₁ : quantize 52 (u * g - r) = u * g - r := by
    simpa only [Int.add_neg_eq_sub] using hwide u (by simp [u]) (-(r : Int)) (Or.inr rfl)
  have w₂ : quantize 52 ((u - 1) * g - r) = (u - 1) * g - r := by
    simpa only [Int.add_neg_eq_sub] using hwide (u - 1) (by simp [u]) (-(r : Int)) (Or.inr rfl)
  have w₃ := hwide v (by simp [v]) (r : Int) (Or.inl rfl)
  have w₄ := hwide (v - 1) (by simp [v]) (r : Int) (Or.inl rfl)
  have a₁ : m * g + ((a : Int) * g - r) = u * g - r := by dsimp only [u]; rw [Int.add_mul]; omega
  have a₂ : (m - 1) * g + ((a : Int) * g - r) = (u - 1) * g - r := by
    dsimp only [u]
    simp only [Int.add_mul, Int.sub_mul, Int.one_mul]
    omega
  have a₃ : u * g + ((a : Int) * g + r) = v * g + r := by
    dsimp only [u, v]
    simp only [Int.add_mul, Int.mul_assoc]
    omega
  have a₄ : (u - 1) * g + ((a : Int) * g + r) = (v - 1) * g + r := by
    dsimp only [u, v]
    simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.mul_assoc]
    omega
  have n₁ := (quantize_near _ k r u h₁.1 h₁.2 hnear).2
  have n₂ := (quantize_near _ k r (u - 1) h₂.1 h₂.2 hnear).2
  have n₃ := (quantize_near _ k r (v - 1) h₃.1 h₃.2 hnear).1
  dsimp only
  change v * g ≤ addGrid T (addGrid T (m * g + ((a : Int) * g - r)) + ((a : Int) * g + r)) ∧ _
  unfold addGrid
  constructor
  · rw [a₁, w₁, n₁, a₃, w₃, ← hfix]
    exact quantize_monotone _ _ _ (by omega)
  · rw [a₂, w₂, n₂, a₄, w₄, n₃]

private def Midpoint (T : FTy) (h : Int) : Prop :=
  ∃ g : Int, 0 < g ∧
    (∀ x : FV T, x.key < h → x.key ≤ h - g) ∧
    h + ((2 ^ (keyExponent T - 1) : Nat) : Int) ≤ tiesUpGrid T h ∧
    tiesUpGrid T (h - g) < h + ((2 ^ (keyExponent T - 1) : Nat) : Int)

private theorem midpoint_of_normal (T : FTy) (hT : T ≠ .f64) (m : Int) (a k : Nat)
    (ha : a * 2 ^ k = 2 ^ (keyExponent T - 2))
    (hk : keyExponent T - T.fmt.sb < k)
    (hmax : k ≤ keyExponent T - 2)
    (hm : 2 ^ T.fmt.sb < m.natAbs)
    (h₁ : 2 ^ T.fmt.sb < (m + (a : Int)).natAbs ∧ (m + (a : Int)).natAbs < 2 ^ (T.fmt.sb + 1))
    (h₂ : 2 ^ T.fmt.sb < (m + (a : Int) - 1).natAbs ∧ (m + (a : Int) - 1).natAbs < 2 ^ (T.fmt.sb + 1))
    (h₃ : 2 ^ T.fmt.sb < (m + 2 * (a : Int) - 1).natAbs ∧
      (m + 2 * (a : Int) - 1).natAbs < 2 ^ (T.fmt.sb + 1))
    (hv : (m + 2 * (a : Int)).natAbs ≤ 2 ^ (T.fmt.sb + 1)) :
    Midpoint T (m * ((2 ^ k : Nat) : Int)) := by
  let D := keyExponent T
  let j := D - (T.fmt.sb + 1)
  let r := 2 ^ j
  let g := ((2 ^ k : Nat) : Int)
  have hg : 0 < g := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have hD : T.fmt.sb + 2 ≤ D := by cases T <;> decide
  have hjk : j + 1 ≤ k := by dsimp only [j]; omega
  have hnear : 2 * r < 2 ^ k := by
    have hlt : j + 1 < k := by
      have he : D - T.fmt.sb = j + 1 := by dsimp only [j]; omega
      omega
    rw [Nat.mul_comm, ← Nat.pow_succ]
    exact Nat.pow_lt_pow_right (by decide) hlt
  have hscale : (a : Int) * g = ((2 ^ (D - 2) : Nat) : Int) := by
    change _ = ((2 ^ (D - 2) : Nat) : Int)
    rw [← Int.natCast_mul, ha]
  have hhalf : (2 : Int) * ((2 ^ (D - 2) : Nat) : Int) = ((2 ^ (D - 1) : Nat) : Int) := by
    rw [show D - 1 = D - 2 + 1 by omega, Nat.pow_succ, Int.natCast_mul]
    omega
  have hsb : T.fmt.sb ≤ 23 := by revert hT; cases T <;> decide
  have hv' : quantize T.fmt.sb ((m + 2 * (a : Int)) * g) = (m + 2 * (a : Int)) * g := by
    rw [quantize_scale]
    congr 1
    let v := m + 2 * (a : Int)
    by_cases h : v.natAbs < 2 ^ (T.fmt.sb + 1)
    · exact quantize_exact _ _ h
    · have he : v.natAbs = 2 ^ (T.fmt.sb + 1) := by change v.natAbs ≤ _ at hv; omega
      unfold quantize
      rw [he, quantizeNat_pow]
      split <;> omega
  have hc : (m + 2 * (a : Int)) * g = m * g + ((2 ^ (D - 1) : Nat) : Int) := by
    rw [Int.add_mul, Int.mul_assoc, hscale, hhalf]
  obtain ⟨hl, hu⟩ := midpoint_grid T m a k r hnear h₁ h₂ h₃ (by
    intro z hz s hs
    have hz' : z.natAbs ≤ 2 ^ (T.fmt.sb + 1) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> omega
    have hbound : z.natAbs ≤ 2 ^ 24 :=
      Nat.le_trans hz' (Nat.pow_le_pow_right (by decide) (by omega))
    have hspan : k - j ≤ 24 := by dsimp only [j]; omega
    rcases hs with rfl | rfl
    · simpa only [Int.one_mul] using quantize_wide_offset z 1 k j (by omega) (.inl rfl) hbound hspan
    · simpa only [Int.neg_mul, Int.one_mul] using quantize_wide_offset z (-1) k j (by omega) (.inr rfl) hbound hspan)
    hv'
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · intro x hx
    have hh := key_predecessor_bound T x m k hm hx
    rwa [Int.sub_mul, Int.one_mul] at hh
  · unfold tiesUpGrid
    rw [(quarter_keys T hT).1, (quarter_keys T hT).2]
    rw [hc, hscale] at hl
    exact hl
  · unfold tiesUpGrid
    rw [(quarter_keys T hT).1, (quarter_keys T hT).2, ← hscale]
    change _ < m * g + ((2 ^ (D - 1) : Nat) : Int)
    rw [← hc]
    rw [show m * ((2 ^ k : Nat) : Int) - g = (m - 1) * g by
      simp only [Int.sub_mul, Int.one_mul]; rfl]
    change _ < (m + 2 * (a : Int)) * g
    rw [hu]
    change (m + 2 * (a : Int) - 1) * g < (m + 2 * (a : Int)) * g
    exact Int.mul_lt_mul_of_pos_right (by omega) hg

private theorem midpoint_normal (T : FTy) (hT : T ≠ .f64) (s : Bool) (q : Nat)
    (hlo : 5 ≤ q) (hhi : q < 2 ^ T.fmt.sb) (hodd : q % 2 = 1) :
    Midpoint T (if s then -((q * 2 ^ (keyExponent T - 1) : Nat) : Int)
      else ((q * 2 ^ (keyExponent T - 1) : Nat) : Int)) := by
  let L := q.log2
  let p := T.fmt.sb
  let D := keyExponent T
  have hDp : p + 2 ≤ D := by cases T <;> decide
  have hL₀ : 2 ≤ L := by
    by_cases h : L < 2
    · have hh := (Nat.log2_lt (by omega : q ≠ 0)).mp h
      omega
    · omega
  have hL₁ : L < p := (Nat.log2_lt (by omega : q ≠ 0)).mpr hhi
  let P := 2 ^ L
  let a := 2 ^ (p - 1 - L)
  let k := D - p + L - 1
  let M := q * (2 * a)
  have ha₀ : 0 < a := Nat.two_pow_pos _
  have hP₀ : P ≤ q := Nat.log2_self_le (by omega)
  have hP₁ : q < P * 2 := by
    dsimp only [P]
    rw [← Nat.pow_succ]
    exact Nat.lt_log2_self
  have hPparity : P % 2 = 0 := by
    dsimp only [P]
    rw [show L = (L - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm, Nat.mul_mod_right]
  have hPscale : P * (2 * a) = 2 ^ p := by
    dsimp only [P, a]
    rw [Nat.mul_comm 2, ← Nat.pow_succ, ← Nat.pow_add]
    congr 1
    omega
  have hPscale₂ : (2 * P) * (2 * a) = 2 ^ (p + 1) := by
    rw [Nat.mul_assoc, hPscale, Nat.pow_succ, Nat.mul_comm]
  have hM₀ : 2 ^ p + 2 * a ≤ M := by
    have hh := Nat.mul_le_mul_right (2 * a) (show P + 1 ≤ q by omega)
    rwa [Nat.add_mul, Nat.one_mul, hPscale] at hh
  have hM₁ : M + 2 * a ≤ 2 ^ (p + 1) := by
    have hh := Nat.mul_le_mul_right (2 * a) (show q + 1 ≤ 2 * P by omega)
    rwa [Nat.add_mul, Nat.one_mul, hPscale₂] at hh
  have ha : a * 2 ^ k = 2 ^ (D - 2) := by
    dsimp only [a, k]
    rw [← Nat.pow_add]
    congr 1
    omega
  have hMg : M * 2 ^ k = q * 2 ^ (D - 1) := by
    dsimp only [M]
    rw [Nat.mul_assoc q, Nat.mul_assoc 2, ha, show D - 1 = (D - 2) + 1 by omega,
      Nat.pow_succ, Nat.mul_comm 2]
  let m := if s then -(M : Int) else (M : Int)
  have hm : m * ((2 ^ k : Nat) : Int) =
      if s then -((q * 2 ^ (D - 1) : Nat) : Int) else ((q * 2 ^ (D - 1) : Nat) : Int) := by
    cases s <;> simp only [m, Bool.false_eq_true, ite_false, ite_true, Int.neg_mul,
      ← Int.natCast_mul, hMg]
  rw [← hm]
  change 2 ^ T.fmt.sb + 2 * a ≤ M at hM₀
  change M + 2 * a ≤ 2 ^ (T.fmt.sb + 1) at hM₁
  apply midpoint_of_normal T hT m a k ha (by change D - p < k; dsimp only [k]; omega)
    (by change k ≤ D - 2; dsimp only [k]; omega)
  all_goals cases s <;> simp only [m, Bool.false_eq_true, ite_false, ite_true] <;> omega

private def signedMagnitude (T : FTy) (s : Bool) (m : Nat) : Int :=
  if s then -(m : Int) else m

open JuliaLean.Proofs.base.float (magKey magKey_zero magKey_strictMono)

private theorem signedMagnitude_key_order (T : FTy) (s t : Bool) (m n : Nat) :
    signedMagnitude T s (magKey T.fmt m) ≤ signedMagnitude T t (magKey T.fmt n) ↔
      signedMagnitude T s m ≤ signedMagnitude T t n := by
  have hm : magKey T.fmt m = 0 ↔ m = 0 := by
    by_cases h : m = 0
    · simp [h, magKey_zero]
    · have hp := magKey_strictMono T.fmt (show 0 < m by omega)
      rw [magKey_zero] at hp
      omega
  have hn : magKey T.fmt n = 0 ↔ n = 0 := by
    by_cases h : n = 0
    · simp [h, magKey_zero]
    · have hp := magKey_strictMono T.fmt (show 0 < n by omega)
      rw [magKey_zero] at hp
      omega
  rcases Nat.lt_trichotomy m n with h | rfl | h
  · have hk := magKey_strictMono T.fmt h
    cases s <;> cases t <;> simp only [signedMagnitude, Bool.false_eq_true, ite_false, ite_true] <;> omega
  · cases s <;> cases t <;> simp only [signedMagnitude, Bool.false_eq_true, ite_false, ite_true] <;> omega
  · have hk := magKey_strictMono T.fmt h
    cases s <;> cases t <;> simp only [signedMagnitude, Bool.false_eq_true, ite_false, ite_true] <;> omega

private theorem midpoint_of_codes (T : FTy) (s : Bool) (m prev : Nat) (h g : Int)
    (hgap : 0 < g) (hc : signedMagnitude T s prev = signedMagnitude T s m - 1)
    (hm : signedMagnitude T s (magKey T.fmt m) = h)
    (hp : signedMagnitude T s (magKey T.fmt prev) = h - g)
    (hl : h + ((2 ^ (keyExponent T - 1) : Nat) : Int) ≤ tiesUpGrid T h)
    (hu : tiesUpGrid T (h - g) < h + ((2 ^ (keyExponent T - 1) : Nat) : Int)) :
    Midpoint T h := by
  refine ⟨g, hgap, ?_, hl, hu⟩
  intro x hx
  have he : x.key = signedMagnitude T x.signbit (magKey T.fmt x.magnitude) := rfl
  rw [he, ← hm] at hx
  have hcode : signedMagnitude T x.signbit x.magnitude < signedMagnitude T s m := by
    apply Int.lt_of_not_ge
    intro hh
    have hh' := (signedMagnitude_key_order T s x.signbit m x.magnitude).mpr hh
    omega
  rw [he, ← hp]
  apply (signedMagnitude_key_order T x.signbit s x.magnitude prev).mpr
  omega

private theorem midpoint_small (T : FTy) (hT : T ≠ .f64) (s : Bool) (q : Nat)
    (hq : q = 1 ∨ q = 3 ∨ q = 2 ^ T.fmt.sb + 1) :
    Midpoint T (signedMagnitude T s (q * 2 ^ (keyExponent T - 1))) := by
  rcases hq with rfl | rfl | rfl
  all_goals revert hT
  all_goals cases T <;> intro hT
  all_goals try exact (hT rfl).elim
  all_goals cases s
  · exact midpoint_of_codes _ false 0x3800 0x37ff _ (2 ^ 12) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact midpoint_of_codes _ true 0x3800 0x3801 _ (2 ^ 13) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact midpoint_of_codes _ false 0x3f000000 0x3effffff _ (2 ^ 124) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact midpoint_of_codes _ true 0x3f000000 0x3f000001 _ (2 ^ 125) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact midpoint_of_codes _ false 0x3e00 0x3dff _ (2 ^ 14) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact midpoint_of_codes _ true 0x3e00 0x3e01 _ (2 ^ 14) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact midpoint_of_codes _ false 0x3fc00000 0x3fbfffff _ (2 ^ 126) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact midpoint_of_codes _ true 0x3fc00000 0x3fc00001 _ (2 ^ 126) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact midpoint_of_codes _ false 0x6001 0x6000 _ (2 ^ 23) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact midpoint_of_codes _ true 0x6001 0x6002 _ (2 ^ 23) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact midpoint_of_codes _ false 0x4a800001 0x4a800000 _ (2 ^ 148) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact midpoint_of_codes _ true 0x4a800001 0x4a800002 _ (2 ^ 148) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

private theorem midpoint_odd (T : FTy) (hT : T ≠ .f64) (q : Int)
    (hbound : q.natAbs ≤ 2 ^ T.fmt.sb + 1) (hodd : q % 2 = 1) :
    Midpoint T (q * ((2 ^ (keyExponent T - 1) : Nat) : Int)) := by
  have hP : (2 ^ T.fmt.sb : Nat) % 2 = 0 := by cases T <;> decide
  have go (s : Bool) (n : Nat) (hb : n ≤ 2 ^ T.fmt.sb + 1) (ho : n % 2 = 1) :
      Midpoint T (signedMagnitude T s (n * 2 ^ (keyExponent T - 1))) := by
    by_cases h : n = 1 ∨ n = 3 ∨ n = 2 ^ T.fmt.sb + 1
    · exact midpoint_small T hT s n h
    · have he : (2 : Nat) ^ T.fmt.sb % 2 = 0 := by
        have hs := (sw_good T).sb_pos
        rw [show T.fmt.sb = T.fmt.sb - 1 + 1 by omega, Nat.pow_succ, Nat.mul_mod_left]
      exact midpoint_normal T hT s n (by omega) (by omega) ho
  cases q with
  | ofNat n =>
    change n ≤ 2 ^ T.fmt.sb + 1 at hbound
    change (n : Int) % 2 = 1 at hodd
    have ho : n % 2 = 1 := by omega
    change Midpoint T ((n : Int) * ((2 ^ (keyExponent T - 1) : Nat) : Int))
    simpa only [signedMagnitude, Bool.false_eq_true, ite_false, Int.natCast_mul] using go false n hbound ho
  | negSucc n =>
    have hn : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
    rw [hn] at hodd ⊢
    change n + 1 ≤ 2 ^ T.fmt.sb + 1 at hbound
    simpa only [signedMagnitude, ite_true, Int.natCast_mul, Int.neg_mul] using
      go true (n + 1) hbound (by omega)

theorem tiesUpSum_floor_key (T : FTy) (hT : T ≠ .f64) (x : FV T) (hx : x.isfinite = true)
    (hs : x.key.natAbs ≤ 2 ^ (keyExponent T + T.fmt.sb - 1)) :
    (tiesUpSum T x).isfinite = true ∧
      (tiesUpSum T x).key / (T.fmt.den : Int) =
        (2 * x.key + (T.fmt.den : Int)) / (2 * (T.fmt.den : Int)) := by
  let D := keyExponent T
  let p := T.fmt.sb
  let R := ((2 ^ (D - 1) : Nat) : Int)
  let G := (T.fmt.den : Int)
  let t := x.key
  let N := (2 * t + G) / (2 * G)
  have hpr : 1 ≤ p := (sw_good T).sb_pos
  have hD : 1 ≤ D := by cases T <;> decide
  have hG : 0 < G := Int.natCast_pos.mpr T.fmt.den_pos
  have hGR : G = 2 * R := by
    change ((2 ^ D : Nat) : Int) = _
    rw [show D = D - 1 + 1 by omega, Nat.pow_succ, Int.natCast_mul, Int.mul_comm]
    rfl
  have hN := (Int.ediv_eq_iff_of_pos (by omega : 0 < 2 * G)).mp (rfl :
    (2 * t + G) / (2 * G) = N)
  have hNR : N * (2 * G) = 2 * (N * G) := by ac_rfl
  rw [hNR] at hN
  have hNG : (2 * N) * R = N * G := by rw [hGR]; ac_rfl
  have hl : (2 * N - 1) * R ≤ t := by
    rw [Int.sub_mul, Int.one_mul, hNG]
    omega
  have hu : t < (2 * N + 1) * R := by
    rw [Int.add_mul, Int.one_mul, hNG]
    omega
  have hs' : t.natAbs ≤ 2 ^ (D + p - 1) := hs
  have hbound : ((2 ^ (D + p - 1) : Nat) : Int) = ((2 ^ (p - 1) : Nat) : Int) * G := by
    change _ = ((2 ^ (p - 1) : Nat) : Int) * ((2 ^ D : Nat) : Int)
    rw [← Int.natCast_mul, ← Nat.pow_add, show (p - 1) + D = D + p - 1 by omega]
  have hB : ((2 ^ p : Nat) : Int) = 2 * ((2 ^ (p - 1) : Nat) : Int) := by
    rw [show p = (p - 1) + 1 by omega, Nat.pow_succ, Int.natCast_mul, Int.mul_comm]
    rfl
  have ht : -(((2 ^ (p - 1) : Nat) : Int) * G) ≤ t ∧
      t ≤ ((2 ^ (p - 1) : Nat) : Int) * G := by omega
  have hn : -((2 ^ (p - 1) : Nat) : Int) ≤ N ∧ N ≤ ((2 ^ (p - 1) : Nat) : Int) := by
    constructor
    · by_cases h : -((2 ^ (p - 1) : Nat) : Int) ≤ N
      · exact h
      · have hh := Int.mul_le_mul_of_nonneg_right
          (show N + 1 ≤ -((2 ^ (p - 1) : Nat) : Int) by omega) (Int.le_of_lt hG)
        rw [Int.add_mul, Int.one_mul, Int.neg_mul] at hh
        omega
    · by_cases h : N ≤ ((2 ^ (p - 1) : Nat) : Int)
      · exact h
      · have hh := Int.mul_le_mul_of_nonneg_right
          (show ((2 ^ (p - 1) : Nat) : Int) + 1 ≤ N by omega) (Int.le_of_lt hG)
        rw [Int.add_mul, Int.one_mul] at hh
        omega
  have hleft := midpoint_odd T hT (2 * N - 1) (show (2 * N - 1).natAbs ≤ 2 ^ p + 1 by omega) (by omega)
  have hright := midpoint_odd T hT (2 * N + 1) (show (2 * N + 1).natAbs ≤ 2 ^ p + 1 by omega) (by omega)
  obtain ⟨_, _, _, hLo, _⟩ := hleft
  obtain ⟨g, _, hgap, _, hHi⟩ := hright
  have hmid := tiesUpGrid_monotone T hl
  have hup := tiesUpGrid_monotone T (hgap x hu)
  obtain ⟨hfin, hkey⟩ := tiesUpSum_key T hT x hx
    (Nat.le_trans hs (Nat.pow_le_pow_right (by decide) (by omega)))
  refine ⟨hfin, ?_⟩
  rw [hkey]
  change tiesUpGrid T t / G = N
  apply (Int.ediv_eq_iff_of_pos hG).mpr
  change tiesUpGrid T ((2 * N - 1) * R) ≤ tiesUpGrid T t at hmid
  change tiesUpGrid T t ≤ tiesUpGrid T ((2 * N + 1) * R - g) at hup
  change (2 * N - 1) * R + R ≤ tiesUpGrid T ((2 * N - 1) * R) at hLo
  change tiesUpGrid T ((2 * N + 1) * R - g) < (2 * N + 1) * R + R at hHi
  have hlo : (2 * N - 1) * R + R = N * G := by
    rw [Int.sub_mul, Int.one_mul, hNG]; omega
  have hhi : (2 * N + 1) * R + R = N * G + G := by
    rw [Int.add_mul, Int.one_mul, hNG]; omega
  exact ⟨hlo ▸ Int.le_trans hLo hmid, hhi ▸ Int.lt_of_le_of_lt hup hHi⟩

private theorem critical_grid (T : FTy) (hT : T ≠ .f64) (m : Int)
    (hm₀ : 2 ^ T.fmt.sb < m.natAbs) (hm₁ : m.natAbs < 2 ^ (T.fmt.sb + 1))
    (hodd : m % 2 = 1) :
    let g := ((2 ^ (keyExponent T - 1) : Nat) : Int)
    tiesUpGrid T (m * g) = (m + 1) * g := by
  let D := keyExponent T
  let p := T.fmt.sb
  let k := D - 1
  let j := D - (p + 1)
  let C := 2 ^ (D - 2)
  let E := 2 ^ j
  let r := C - E
  let g := ((2 ^ k : Nat) : Int)
  have hD : p + 2 ≤ D := by cases T <;> decide
  have hp : 1 < p := by cases T <;> decide
  have hp' : p ≤ 23 := by revert hT; cases T <;> decide
  change 2 ^ p < m.natAbs at hm₀
  change m.natAbs < 2 ^ (p + 1) at hm₁
  have hC : 2 * C = 2 ^ k := by
    dsimp only [C, k]
    rw [show D - 1 = D - 2 + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hE : E ≤ C := by
    apply Nat.pow_le_pow_right (by decide)
    dsimp only [j]
    omega
  have hr : 2 * r < 2 ^ k := by
    have he : 0 < E := Nat.two_pow_pos _
    dsimp only [r]
    omega
  have heC : C = 2 ^ (D - 2 - j) * E := by
    dsimp only [C, E]
    rw [← Nat.pow_add, Nat.sub_add_cancel (by dsimp only [j]; omega)]
  have hrCast : (r : Int) = (C : Int) - (E : Int) := Int.ofNat_sub hE
  have wide (z : Int) (hz : z.natAbs ≤ 2 ^ 24) (s : Int) (hs : s = 1 ∨ s = -1) :
      quantize 52 (z * g + s * (r : Int)) = z * g + s * (r : Int) := by
    let a := 2 ^ (k - j)
    let b := 2 ^ (D - 2 - j)
    have hke : j ≤ k := by dsimp only [j, k]; omega
    have hscale : g = (a : Int) * (E : Int) := by
      dsimp only [g, a, E]
      rw [← Int.natCast_mul, ← Nat.pow_add, Nat.sub_add_cancel hke]
    have hrc : (r : Int) = ((b : Int) - 1) * (E : Int) := by
      rw [hrCast, heC, Int.natCast_mul, Int.sub_mul, Int.one_mul]
    rw [hscale, hrc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.add_mul]
    change quantize 52 ((z * (a : Int) + s * ((b : Int) - 1)) *
      ((2 ^ j : Nat) : Int)) = _
    rw [quantize_scale]
    congr 1
    apply quantize_exact
    have ha : a ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by dsimp only [k, j]; omega)
    have hb : b ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by dsimp only [j]; omega)
    have habs := Int.natAbs_add_le (z * (a : Int)) (s * ((b : Int) - 1))
    have hva : (z * (a : Int)).natAbs ≤ (2 ^ 24) * (2 ^ 23) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul hz ha
    have hvb : (s * ((b : Int) - 1)).natAbs ≤ 2 ^ 23 := by
      have hb' : (b : Int) ≤ ((2 ^ 23 : Nat) : Int) := Int.ofNat_le.mpr hb
      have hpos : 0 ≤ (b : Int) - 1 := by
        have hp : 0 < b := Nat.two_pow_pos _
        omega
      rcases hs with rfl | rfl <;>
        simp only [Int.one_mul, Int.neg_mul, Int.natAbs_neg] <;>
        exact Int.ofNat_le.mp (by rw [Int.natAbs_of_nonneg hpos]; omega)
    omega
  have hm₂ : m.natAbs ≤ 2 ^ 24 :=
    Nat.le_trans (Nat.le_of_lt hm₁) (Nat.pow_le_pow_right (by decide) (by omega))
  have hm₃ : (m + 1).natAbs ≤ 2 ^ (p + 1) := by
    have h := Int.natAbs_add_le m 1
    rw [show (1 : Int).natAbs = 1 by decide] at h
    exact Nat.le_trans h hm₁
  have hm₄ := Nat.le_trans hm₃ (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : Nat)) (show p + 1 ≤ 24 by omega))
  have hfirst : addGrid T (m * g + (firstQuarter T).key) = m * g := by
    have hw := wide m hm₂ 1 (.inl rfl)
    rw [Int.one_mul, hrCast] at hw
    rw [(quarter_keys T hT).1]
    change quantize p (quantize 52 (m * g + ((C : Int) - (E : Int)))) = _
    rw [hw, ← hrCast]
    exact (quantize_near p k r m hm₀ hm₁ hr).1
  have hadd : m * g + (secondQuarter T).key = (m + 1) * g - (r : Int) := by
    rw [(quarter_keys T hT).2, Int.add_mul, Int.one_mul, hrCast]
    change m * g + ((C : Int) + (E : Int)) = m * g + g - ((C : Int) - (E : Int))
    have hh := congrArg (fun n : Nat => (n : Int)) hC
    simp only [Int.natCast_mul, Int.ofNat_two] at hh
    change 2 * (C : Int) = g at hh
    omega
  change addGrid T (addGrid T (m * g + (firstQuarter T).key) + (secondQuarter T).key) = (m + 1) * g
  rw [hfirst, hadd]
  have hw := wide (m + 1) hm₄ (-1) (.inr rfl)
  rw [Int.neg_mul, Int.one_mul, Int.add_neg_eq_sub] at hw
  unfold addGrid
  rw [hw]
  have hpow (j : Nat) (hj : 0 < j) : (2 : Nat) ^ j % 2 = 0 := by
    rw [show j = j - 1 + 1 by omega, Nat.pow_succ, Nat.mul_mod_left]
  have hloEven := hpow p (by omega)
  have hhiEven := hpow (p + 1) (by omega)
  by_cases hlow : 2 ^ p < (m + 1).natAbs
  · by_cases hhi : (m + 1).natAbs < 2 ^ (p + 1)
    · exact (quantize_near p k r (m + 1) hlow hhi hr).2
    · have h : m + 1 = ((2 ^ (p + 1) : Nat) : Int) := by omega
      rw [h]
      revert hT
      cases T <;> decide
  · have h : m + 1 = -((2 ^ p : Nat) : Int) := by omega
    rw [h]
    revert hT
    cases T <;> decide

open JuliaLean.FloatFuncs (exactRound) in
open JuliaLean.FloatFuncs.ProofRound (exactRound_tiesUp_floor) in
theorem roundM_exact_narrow_tiesUp_small (T : FTy) (x : FV T)
    (hT : T ≠ .f64) (hx : x.isfinite = true)
    (hs : x.key.natAbs ≤ 2 ^ (keyExponent T + T.fmt.sb - 1)) :
    (JuliaLean.MathCov.FloatFuncs.roundM x .NearestTiesUp).isfinite = true ∧
      (JuliaLean.MathCov.FloatFuncs.roundM x .NearestTiesUp).toRat.1 =
        exactRound x.toRat.1 x.toRat.2 .NearestTiesUp *
          ((JuliaLean.MathCov.FloatFuncs.roundM x .NearestTiesUp).toRat.2 : Int) := by
  obtain ⟨hfin, hkey⟩ := tiesUpSum_floor_key T hT x hx hs
  apply roundM_exact_tiesUp_of_key_floor T x (tiesUpSum T x) hx hfin rfl
  rw [exactRound_tiesUp_floor _ _ T.fmt.den_pos]
  exact hkey

open JuliaLean.FloatFuncs (exactRound) in
open JuliaLean.FloatFuncs.ProofRound (exactRound_tiesUp_floor) in
theorem roundM_exact_narrow_tiesUp_nonintegral (T : FTy) (x : FV T)
    (hT : T ≠ .f64) (hx : x.isfinite = true) (hint : ¬ (T.fmt.den : Int) ∣ x.key) :
    (JuliaLean.MathCov.FloatFuncs.roundM x .NearestTiesUp).isfinite = true ∧
      (JuliaLean.MathCov.FloatFuncs.roundM x .NearestTiesUp).toRat.1 =
        exactRound x.toRat.1 x.toRat.2 .NearestTiesUp *
          ((JuliaLean.MathCov.FloatFuncs.roundM x .NearestTiesUp).toRat.2 : Int) := by
  by_cases hs : x.key.natAbs ≤ 2 ^ (keyExponent T + T.fmt.sb - 1)
  · exact roundM_exact_narrow_tiesUp_small T x hT hx hs
  let D := keyExponent T
  let p := T.fmt.sb
  let R := ((2 ^ (D - 1) : Nat) : Int)
  change ¬ x.key.natAbs ≤ 2 ^ (D + p - 1) at hs
  have hD : 1 ≤ D := by cases T <;> decide
  have hR : 0 < R := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have hg : (T.fmt.den : Int) = 2 * R := by
    change ((2 ^ D : Nat) : Int) = _
    rw [show D = D - 1 + 1 by omega, Nat.pow_succ, Int.natCast_mul, Int.mul_comm]
    rfl
  have hu : x.key.natAbs < 2 ^ (D + p) := by
    by_cases h : x.key.natAbs < 2 ^ (D + p)
    · exact h
    · apply False.elim
      apply hint
      apply key_dvd_of_ge T x D
      change 2 ^ p * 2 ^ D ≤ x.key.natAbs
      rw [← Nat.pow_add, Nat.add_comm]
      omega
  have hl : 2 ^ p * 2 ^ (D - 1) < x.key.natAbs := by
    rw [← Nat.pow_add, show p + (D - 1) = D + p - 1 by omega]
    omega
  obtain ⟨m, hm⟩ := key_dvd_of_ge T x (D - 1) (Nat.le_of_lt hl)
  change x.key = R * m at hm
  have hkey : x.key = m * R := hm.trans (Int.mul_comm _ _)
  rw [hkey, Int.natAbs_mul, Int.natAbs_natCast] at hl hu
  have hm₀ : 2 ^ p < m.natAbs := (Nat.mul_lt_mul_right (Nat.two_pow_pos _)).mp hl
  have hm₁ : m.natAbs < 2 ^ (p + 1) := by
    rw [show D + p = p + 1 + (D - 1) by omega, Nat.pow_add] at hu
    exact (Nat.mul_lt_mul_right (Nat.two_pow_pos _)).mp hu
  have hodd : m % 2 = 1 := by
    by_cases h : m % 2 = 0
    · exfalso
      apply hint
      obtain ⟨a, ha⟩ := (Int.dvd_iff_emod_eq_zero (a := 2) (b := m)).mpr h
      refine ⟨a, ?_⟩
      rw [hg, hkey, ha]
      ac_rfl
    · omega
  obtain ⟨hfin, hr⟩ := tiesUpSum_key T hT x hx (Nat.le_of_lt (show x.key.natAbs < 2 ^ (D + p) by
    rw [hkey, Int.natAbs_mul, Int.natAbs_natCast]
    exact hu))
  apply roundM_exact_tiesUp_of_key_floor T x (tiesUpSum T x) hx hfin rfl
  rw [hr, hkey, critical_grid T hT m hm₀ hm₁ hodd, exactRound_tiesUp_floor _ _ T.fmt.den_pos, hg]
  have h : 2 * (m * R) + 2 * R = 2 * ((m + 1) * R) := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add]
  rw [h]
  change (m + 1) * R / (2 * R) = 2 * ((m + 1) * R) / (2 * (2 * R))
  symm
  rw [Int.mul_comm 2 ((m + 1) * R), Int.mul_comm 2 (2 * R)]
  exact Int.mul_ediv_mul_of_pos_left _ _ (by decide : (0 : Int) < 2)

open JuliaLean.FloatFuncs (exactRound) in
theorem roundM_exact_narrow_tiesUp_of_integral_fixed
    (fixed : ∀ (T : FTy) (x : FV T) (z : Int), T ≠ .f64 → x.isfinite = true →
      x.toRat.1 = z * (x.toRat.2 : Int) →
      JuliaLean.MathCov.FloatFuncs.roundM x .NearestTiesUp = x)
    (T : FTy) (x : FV T) (hT : T ≠ .f64) (hx : x.isfinite = true) :
    (JuliaLean.MathCov.FloatFuncs.roundM x .NearestTiesUp).isfinite = true ∧
      (JuliaLean.MathCov.FloatFuncs.roundM x .NearestTiesUp).toRat.1 =
        exactRound x.toRat.1 x.toRat.2 .NearestTiesUp *
          ((JuliaLean.MathCov.FloatFuncs.roundM x .NearestTiesUp).toRat.2 : Int) := by
  by_cases hint : (T.fmt.den : Int) ∣ x.key
  · obtain ⟨z, hz⟩ := hint
    obtain ⟨hd, hr⟩ := Fl.toRat_key (sw_good T) x hx
    have hpos : 0 < (T.fmt.den : Int) := Int.natCast_pos.mpr T.fmt.den_pos
    have hv : x.toRat.1 = z * (x.toRat.2 : Int) := by
      apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hpos)
      rw [hr, hz]
      ac_rfl
    have hround : exactRound x.toRat.1 x.toRat.2 .NearestTiesUp = z := by
      rw [hv]
      simp only [exactRound, Int.mul_emod_left, ite_true]
      exact Int.mul_ediv_cancel _ (Int.ne_of_gt (Int.natCast_pos.mpr hd))
    rw [fixed T x z hT hx hv, hround]
    exact ⟨hx, hv⟩
  · exact roundM_exact_narrow_tiesUp_nonintegral T x hT hx hint

end JuliaLean.Proofs.Search.roundints.Rounding.TiesUpGrid
