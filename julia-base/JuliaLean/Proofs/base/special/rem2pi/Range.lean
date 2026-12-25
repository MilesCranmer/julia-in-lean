import JuliaLean.base.special.rem2pi
import JuliaLean.Proofs.base.special.exp.RoundBound
import JuliaLean.Proofs.base.special.rem2pi.FloatArith
import JuliaLean.Proofs.base.special.rem2pi.CodyWaite
import JuliaLean.Proofs.base.special.rem2pi.PayneHanek

/-!
# Full range specification for `rem2piDown` and `rem2piUp`

Combines `CodyWaite.codyWaite2cPio2_spec`, `CodyWaite.codyWaiteExtPio2_spec`,
`PayneHanek.paynehanek_spec`, and `FloatArith.add22condh_spec` to prove:
- `remPio2Kernel_range`: unified range/ratio invariants of `remPio2Kernel x`
  for every finite `x` with `|x| ≥ pi4o2.1`,
- `rem2piDown_range_finite`: `rem2piDown x ∈ [0, pi4o2.1]` for every finite `x`,
- `rem2piUp_range_finite`: `rem2piUp x ∈ [-pi4o2.1, 0]` for every finite `x`.
-/

namespace JuliaLean.Proofs.base.special.rem2pi.Range

open JuliaLean JuliaLean.C
open JuliaLean.Promotion (Fl Fmt double)
open JuliaLean.base.float JuliaLean.base.int JuliaLean.base.math
open JuliaLean.base.special.rem_pio2 hiding F64
open JuliaLean.base.special.rem2pi
open JuliaLean.Proofs.RemainingGaps
open JuliaLean.Proofs.RemainingGaps.DecodedPacking
open JuliaLean.Proofs.RemainingGaps.RoundTrip
open JuliaLean.Proofs.base.special.rem2pi.FloatArith
open JuliaLean.Proofs.base.special.rem2pi.CodyWaite
open JuliaLean.Proofs.base.special.rem2pi.PayneHanek

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2048

/-! ## Concrete constant properties for `pi1o2..pi4o2` and their negations -/

private theorem pi1o2_props :
    pi1o2.1.isfinite = true ∧ pi1o2.2.isfinite = true ∧
    pi1o2.1.toRat = (7074237752028440, 2 ^ 52) ∧
    pi1o2.2.toRat = (4967757600021511, 2 ^ 106) ∧
    pi1o2.1.expField = 1023 ∧ pi1o2.1.signbit = false ∧
    pi1o2.1.magnitude = 0x3ff921fb54442d18 := by decide +kernel

private theorem pi2o2_props :
    pi2o2.1.isfinite = true ∧ pi2o2.2.isfinite = true ∧
    pi2o2.1.toRat = (7074237752028440, 2 ^ 51) ∧
    pi2o2.2.toRat = (4967757600021511, 2 ^ 105) ∧
    pi2o2.1.expField = 1024 ∧ pi2o2.1.signbit = false ∧
    pi2o2.1.magnitude = 0x400921fb54442d18 := by decide +kernel

private theorem pi3o2_props :
    pi3o2.1.isfinite = true ∧ pi3o2.2.isfinite = true ∧
    pi3o2.1.toRat = (5305678314021330, 2 ^ 50) ∧
    pi3o2.2.toRat = (7451636400032266, 2 ^ 105) ∧
    pi3o2.1.expField = 1025 ∧ pi3o2.1.signbit = false ∧
    pi3o2.1.magnitude = 0x4012d97c7f3321d2 := by decide +kernel

private theorem pi4o2_props :
    pi4o2.1.isfinite = true ∧ pi4o2.2.isfinite = true ∧
    pi4o2.1.toRat = (7074237752028440, 2 ^ 50) ∧
    pi4o2.2.toRat = (4967757600021511, 2 ^ 104) ∧
    pi4o2.1.expField = 1025 ∧ pi4o2.1.signbit = false ∧
    decodedScale pi4o2.1 = -50 ∧
    pi4o2.1.magnitude = 0x401921fb54442d18 := by decide +kernel

private theorem npi1o2_props :
    (neg_float pi1o2.1).isfinite = true ∧ (neg_float pi1o2.2).isfinite = true ∧
    (neg_float pi1o2.1).toRat = (-7074237752028440, 2 ^ 52) ∧
    (neg_float pi1o2.2).toRat = (-4967757600021511, 2 ^ 106) ∧
    (neg_float pi1o2.1).expField = 1023 ∧ (neg_float pi1o2.1).signbit = true ∧
    (neg_float pi1o2.1).magnitude = 0x3ff921fb54442d18 := by decide +kernel

private theorem npi2o2_props :
    (neg_float pi2o2.1).isfinite = true ∧ (neg_float pi2o2.2).isfinite = true ∧
    (neg_float pi2o2.1).toRat = (-7074237752028440, 2 ^ 51) ∧
    (neg_float pi2o2.2).toRat = (-4967757600021511, 2 ^ 105) ∧
    (neg_float pi2o2.1).expField = 1024 ∧ (neg_float pi2o2.1).signbit = true ∧
    (neg_float pi2o2.1).magnitude = 0x400921fb54442d18 := by decide +kernel

private theorem npi3o2_props :
    (neg_float pi3o2.1).isfinite = true ∧ (neg_float pi3o2.2).isfinite = true ∧
    (neg_float pi3o2.1).toRat = (-5305678314021330, 2 ^ 50) ∧
    (neg_float pi3o2.2).toRat = (-7451636400032266, 2 ^ 105) ∧
    (neg_float pi3o2.1).expField = 1025 ∧ (neg_float pi3o2.1).signbit = true ∧
    (neg_float pi3o2.1).magnitude = 0x4012d97c7f3321d2 := by decide +kernel

private theorem npi4o2_props :
    (neg_float pi4o2.1).isfinite = true ∧ (neg_float pi4o2.2).isfinite = true ∧
    (neg_float pi4o2.1).toRat = (-7074237752028440, 2 ^ 50) ∧
    (neg_float pi4o2.2).toRat = (-4967757600021511, 2 ^ 104) ∧
    (neg_float pi4o2.1).expField = 1025 ∧ (neg_float pi4o2.1).signbit = true ∧
    decodedScale (neg_float pi4o2.1) = -50 ∧
    (neg_float pi4o2.1).magnitude = 0x401921fb54442d18 ∧
    neg_float pi4o2.1 = Fl.ofBits 0xc01921fb54442d18 := by decide +kernel

private theorem zero_props :
    (zero_float .f64).isfinite = true ∧ (zero_float .f64).toRat.1 = 0 ∧
    0 < (zero_float .f64).toRat.2 := ⟨by decide, rfl, den_pos _ (by decide)⟩

private theorem zero_le_iff (a : F64) (ha : a.isfinite = true) :
    le_float (zero_float .f64) a = true ↔ 0 ≤ a.toRat.1 := by
  rw [le_rat_iff (zero_float .f64) a zero_props.1 ha, zero_props.2.1, Int.zero_mul]
  have hd : (0 : Int) < ((zero_float .f64).toRat.2 : Int) := Int.natCast_pos.mpr zero_props.2.2
  constructor
  · intro h; by_cases hnn : 0 ≤ a.toRat.1; · exact hnn
    · exfalso; have := Int.mul_neg_of_neg_of_pos (by omega : a.toRat.1 < 0) hd; omega
  · intro h; exact Int.mul_nonneg h (Int.le_of_lt hd)

private theorem le_zero_iff (a : F64) (ha : a.isfinite = true) :
    le_float a (zero_float .f64) = true ↔ a.toRat.1 ≤ 0 := by
  rw [le_rat_iff a (zero_float .f64) ha zero_props.1, zero_props.2.1, Int.zero_mul]
  have hd : (0 : Int) < ((zero_float .f64).toRat.2 : Int) := Int.natCast_pos.mpr zero_props.2.2
  constructor
  · intro h; by_cases hnp : a.toRat.1 ≤ 0; · exact hnp
    · exfalso; have := Int.mul_pos (by omega : 0 < a.toRat.1) hd; omega
  · intro h; exact Int.mul_nonpos_of_nonpos_of_nonneg h (Int.le_of_lt hd)

private theorem zero_lt_iff (a : F64) (ha : a.isfinite = true) :
    lt_float (zero_float .f64) a = true ↔ 0 < a.toRat.1 := by
  rw [lt_rat_iff (zero_float .f64) a zero_props.1 ha, zero_props.2.1, Int.zero_mul]
  have hd : (0 : Int) < ((zero_float .f64).toRat.2 : Int) := Int.natCast_pos.mpr zero_props.2.2
  constructor
  · intro h; by_cases hp : 0 < a.toRat.1; · exact hp
    · exfalso; have := Int.mul_nonpos_of_nonpos_of_nonneg (by omega : a.toRat.1 ≤ 0) (Int.le_of_lt hd); omega
  · intro h; exact Int.mul_pos h hd

private theorem lt_zero_iff (a : F64) (ha : a.isfinite = true) :
    lt_float a (zero_float .f64) = true ↔ a.toRat.1 < 0 := by
  rw [lt_rat_iff a (zero_float .f64) ha zero_props.1, zero_props.2.1, Int.zero_mul]
  have hd : (0 : Int) < ((zero_float .f64).toRat.2 : Int) := Int.natCast_pos.mpr zero_props.2.2
  constructor
  · intro h; by_cases hn : a.toRat.1 < 0; · exact hn
    · exfalso; have := Int.mul_nonneg (by omega : 0 ≤ a.toRat.1) (Int.le_of_lt hd); omega
  · intro h; exact Int.mul_neg_of_neg_of_pos h hd

/-! ## Unified `remPio2Kernel` range invariant for `|x| ≥ pi4o2.1` -/

theorem remPio2Kernel_range (x : F64) (hx : x.isfinite = true)
    (hmag : pi4o2.1.magnitude ≤ x.magnitude) :
    let (_, y) := remPio2Kernel x
    y.hi.isfinite = true ∧ y.lo.isfinite = true ∧
    y.hi.toRat.1.natAbs * 10000 ≤ 7855 * y.hi.toRat.2 ∧
    (y.hi.toRat.1 = 0 → y.lo.toRat.1 = 0) ∧
    y.lo.toRat.1.natAbs * 2 ^ 40 * y.hi.toRat.2 ≤ y.hi.toRat.1.natAbs * y.lo.toRat.2 := by
  have hpi4m : pi4o2.1.magnitude = 0x401921fb54442d18 := pi4o2_props.2.2.2.2.2.2.2
  have hdiv_lo : (0x401921fb : Int) ≤ ((x.magnitude / 2 ^ 32 : Nat) : Int) := by omega
  unfold remPio2Kernel
  dsimp only
  have hn1 : ¬ (poshighword64 x).val ≤ 0x400f6a7a := by rw [poshighword64_val x]; omega
  simp only [hn1, ite_false]
  by_cases h1 : (poshighword64 x).val ≤ 0x401c463b
  · have hn2 : ¬ (poshighword64 x).val ≤ 0x4015fdbc := by rw [poshighword64_val x]; clear hn1 h1; omega
    simp only [h1, ite_true, hn2, ite_false]
    by_cases heq : (poshighword64 x).val = 0x401921fb
    · simp only [heq, beq_self_eq_true, ite_true]
      have h := codyWaiteExtPio2_spec x hx (Or.inl ⟨heq, by rw [← hpi4m]; exact hmag⟩)
      exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
    · have hneq : ((poshighword64 x).val == 0x401921fb) = false := beq_eq_false_iff_ne.mpr heq
      simp only [hneq, Bool.false_eq_true, ite_false]
      have hlo_cw : 0x401921fc ≤ (poshighword64 x).val := by
        rw [poshighword64_val x] at heq ⊢; clear hn1 hn2 h1 hneq; omega
      have h := codyWaite2cPio2_spec x hx hlo_cw h1
      exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · simp only [h1, ite_false]
    by_cases h2 : (poshighword64 x).val < 0x413921fb
    · simp only [h2, ite_true]
      have hlo_ext : 0x401c463c ≤ (poshighword64 x).val := by
        rw [poshighword64_val x] at h1 ⊢; clear hn1 h2; omega
      have h := codyWaiteExtPio2_spec x hx (Or.inr ⟨hlo_ext, h2⟩)
      exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
    · simp only [h2, ite_false]
      have h := paynehanek_spec x
      exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-! ## Rounding sign & interval helpers -/

private theorem packRounded_signbit (neg : Bool) (q : Nat) (k : Int)
    (hq : q ≤ 2 ^ 53) :
    (Fl.packRounded neg q k : F64).signbit = neg := by
  unfold Fl.packRounded
  by_cases hq0 : q = 0
  · simp only [beq_iff_eq, hq0, ite_true]; cases neg <;> decide
  · simp only [beq_iff_eq, hq0, ite_false]
    have hm_lt : (if q ≥ 2 ^ (FTy.f64.fmt.sb + 1) then q / 2 else q) < 2 ^ 53 := by
      change (if q ≥ 2 ^ 53 then q / 2 else q) < 2 ^ 53
      split <;> omega
    generalize (if q ≥ 2 ^ (FTy.f64.fmt.sb + 1) then q / 2 else q) = m at hm_lt ⊢
    generalize (if q ≥ 2 ^ (FTy.f64.fmt.sb + 1) then k + 1 else k) = k'
    by_cases hexp : k' + ↑FTy.f64.fmt.bias + ↑FTy.f64.fmt.sb ≥ ↑FTy.f64.fmt.emax
    · simp only [hexp, ite_true]; cases neg <;> decide
    · simp only [hexp, ite_false]
      have hmag_lt : (if m < 2 ^ FTy.f64.fmt.sb
          then m
          else (k' + ↑FTy.f64.fmt.bias + ↑FTy.f64.fmt.sb).toNat * 2 ^ FTy.f64.fmt.sb +
            (m - 2 ^ FTy.f64.fmt.sb)) < 2 ^ 63 := by
        have hexp' : ¬ k' + 1023 + 52 ≥ 2047 := hexp
        by_cases hsub : m < 2 ^ FTy.f64.fmt.sb
        · simp only [hsub, ite_true]; omega
        · simp only [hsub, ite_false]
          change (k' + 1023 + 52).toNat * 2 ^ 52 + (m - 2 ^ 52) < 2 ^ 63
          have he_le : (k' + 1023 + 52).toNat ≤ 2046 := by omega
          have h1 : (k' + 1023 + 52).toNat * 2 ^ 52 ≤ 2046 * 2 ^ 52 :=
            Nat.mul_le_mul_right (2 ^ 52) he_le
          have h2 : m - 2 ^ 52 < 2 ^ 52 := by omega
          have h3 : 2046 * 2 ^ 52 + 2 ^ 52 < 2 ^ 63 := by decide
          exact Nat.lt_trans (Nat.add_lt_add_of_le_of_lt h1 h2) h3
      generalize (if m < 2 ^ FTy.f64.fmt.sb
          then m
          else (k' + ↑FTy.f64.fmt.bias + ↑FTy.f64.fmt.sb).toNat * 2 ^ FTy.f64.fmt.sb +
            (m - 2 ^ FTy.f64.fmt.sb)) = mag at hmag_lt ⊢
      have hof : ∀ b : Bool, ∀ m : Nat, m < 2 ^ 63 →
          (Fl.ofBits ((if b then 2 ^ (FTy.f64.fmt.eb + FTy.f64.fmt.sb) else 0) + m) : F64).signbit = b := by
        intro b m hm
        unfold Fl.signbit Fl.ofBits Fl.toBits
        change decide (((if b then 2 ^ 63 else 0) + m) % 2 ^ 64 ≥ 2 ^ 63) = b
        cases b
        · simp only [Bool.false_eq_true, ite_false, Nat.zero_add, Nat.mod_eq_of_lt (by omega : m < 2 ^ 64)]
          exact decide_eq_false (by omega)
        · simp only [ite_true, Nat.mod_eq_of_lt (by omega : 2 ^ 63 + m < 2 ^ 64)]
          exact decide_eq_true (by omega)
      exact hof neg mag hmag_lt

private theorem round64_signbit_of_ne_zero (n : Int) (d : Nat) (s : Bool)
    (hd : 0 < d) (hn : n ≠ 0) :
    (Fl.roundRat n d s : F64).signbit = decide (n < 0) := by
  unfold Fl.roundRat
  simp only [beq_iff_eq, Nat.ne_of_gt hd, hn, ite_false]
  split
  · cases decide (n < 0) <;> decide
  · split
    · cases decide (n < 0) <;> decide
    · exact packRounded_signbit (decide (n < 0)) _ _
        (RationalScale.scaled_roundQuotient_bound n.natAbs d FTy.f64.fmt.sb _ hd
          (by have := Int.le_max_left (Fl.floorLog2Rat n.natAbs d - ↑FTy.f64.fmt.sb)
                (1 - ↑FTy.f64.fmt.bias - ↑FTy.f64.fmt.sb); omega))

private theorem round64_nonneg_of_nonneg (n : Int) (d : Nat) (s : Bool)
    (hd : 0 < d) (hnn : 0 ≤ n)
    (hcap : n.natAbs < d * 2 ^ 100) :
    let r : F64 := Fl.roundRat n d s
    r.isfinite = true ∧ 0 ≤ r.toRat.1 := by
  have herr := round64_err_int n d s 100 hd (by decide) (by decide)
    (by simpa [show (-(100 : Int)).toNat = 0 by decide, show (100 : Int).toNat = 100 by decide] using hcap)
  refine ⟨herr.1, ?_⟩
  by_cases hn0 : n = 0
  · subst n; simp [Fl.roundRat, Nat.ne_of_gt hd, DecodedPacking.zero_numerator]
  · have hs := round64_signbit_of_ne_zero n d s hd hn0
    rw [decide_eq_false (by omega : ¬ n < 0)] at hs
    exact (finite_numerator_sign _ herr.1).1 hs

private theorem round64_nonpos_of_nonpos (n : Int) (d : Nat) (s : Bool)
    (hd : 0 < d) (hnp : n ≤ 0)
    (hcap : n.natAbs < d * 2 ^ 100) :
    let r : F64 := Fl.roundRat n d s
    r.isfinite = true ∧ r.toRat.1 ≤ 0 := by
  have herr := round64_err_int n d s 100 hd (by decide) (by decide)
    (by simpa [show (-(100 : Int)).toNat = 0 by decide, show (100 : Int).toNat = 100 by decide] using hcap)
  refine ⟨herr.1, ?_⟩
  by_cases hn0 : n = 0
  · subst n; simp [Fl.roundRat, Nat.ne_of_gt hd, DecodedPacking.zero_numerator]
  · have hs := round64_signbit_of_ne_zero n d s hd hn0
    rw [decide_eq_true (by omega : n < 0)] at hs
    exact (finite_numerator_sign _ herr.1).2 hs

/-- Core `add22condh` downward range helper: if `add22condh_spec` applies and
`2^(-80) ≤ (xh + xl + yh + yl) ≤ pi4o2.1 + pi4o2.2`, then `zh ∈ [0, pi4o2.1]`. -/
private theorem add22condh_in_down_range (xh xl yh yl : F64)
    (hxh : xh.isfinite = true) (hxl : xl.isfinite = true)
    (hyh : yh.isfinite = true) (hyl : yl.isfinite = true)
    (hyh_eL : 1020 ≤ yh.expField) (hyh_eU : yh.expField ≤ 1026)
    (hmag : xh.magnitude < yh.magnitude)
    (hxl_b : xl.toRat.1.natAbs * 2 ^ 36 < xl.toRat.2)
    (hyl_b : yl.toRat.1.natAbs * 2 ^ 50 < yl.toRat.2)
    (hlo : ((xh.toRat.2 * xl.toRat.2 * yh.toRat.2 * yl.toRat.2 : Nat) : Int) ≤
      ((xh.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (xh.toRat.2 : Int)) * ((yh.toRat.2 * yl.toRat.2 : Nat) : Int) +
        (yh.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (yh.toRat.2 : Int)) * ((xh.toRat.2 * xl.toRat.2 : Nat) : Int)) *
        (2 ^ 80 : Nat))
    (hhi : ((xh.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (xh.toRat.2 : Int)) * ((yh.toRat.2 * yl.toRat.2 : Nat) : Int) +
        (yh.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (yh.toRat.2 : Int)) * ((xh.toRat.2 * xl.toRat.2 : Nat) : Int)) *
        (2 ^ 104 : Nat) ≤
      (7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) *
        ((xh.toRat.2 * xl.toRat.2 * yh.toRat.2 * yl.toRat.2 : Nat) : Int)) :
    let zh := add22condh xh xl yh yl
    zh.isfinite = true ∧
      le_float (zero_float .f64) zh = true ∧
      le_float zh pi4o2.1 = true := by
  have hspec := add22condh_spec xh xl yh yl hxh hxl hyh hyl hyh_eL hyh_eU hmag hxl_b hyl_b
  let r := add_float xh yh
  let s := add_float (add_float (add_float (sub_float yh r) xh) xl) yl
  let zh := add22condh xh xl yh yl
  have hzh_eq : zh = add_float r s := hspec.1
  have hr_fin : r.isfinite = true := hspec.2.1
  have hs_fin : s.isfinite = true := hspec.2.2.1
  have hzh_fin : zh.isfinite = true := hspec.2.2.2.1
  have herr := hspec.2.2.2.2
  let D4 : Nat := xh.toRat.2 * xl.toRat.2 * yh.toRat.2 * yl.toRat.2
  let S4 : Int := (xh.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (xh.toRat.2 : Int)) * ((yh.toRat.2 * yl.toRat.2 : Nat) : Int) +
    (yh.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (yh.toRat.2 : Int)) * ((xh.toRat.2 * xl.toRat.2 : Nat) : Int)
  let Nrs : Int := r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int)
  let Drs : Nat := r.toRat.2 * s.toRat.2
  have hD4_pos : 0 < D4 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (den_pos xh hxh) (den_pos xl hxl)) (den_pos yh hyh)) (den_pos yl hyl)
  have hDrs_pos : 0 < Drs := Nat.mul_pos (den_pos r hr_fin) (den_pos s hs_fin)
  have herr_clean : (Nrs * (D4 : Int) - S4 * (Drs : Int)).natAbs * 2 ^ 88 ≤ D4 * Drs := by
    have h : (Nrs * (D4 : Int) - S4 * (Drs : Int)).natAbs * 2 ^ 88 ≤
        r.toRat.2 * s.toRat.2 * xh.toRat.2 * xl.toRat.2 * yh.toRat.2 * yl.toRat.2 := herr
    have hR : r.toRat.2 * s.toRat.2 * xh.toRat.2 * xl.toRat.2 * yh.toRat.2 * yl.toRat.2 = D4 * Drs := by
      dsimp [D4, Drs]; ac_rfl
    rw [← hR]; exact h
  have herrI : ((Nrs * (D4 : Int) - S4 * (Drs : Int)).natAbs : Int) * ((2 ^ 88 : Nat) : Int) ≤
      (D4 : Int) * (Drs : Int) := by
    have h := Int.ofNat_le.mpr herr_clean
    simpa only [Int.natCast_mul] using h
  -- `0 < Nrs` (since `S4/D4 ≥ 2^(-80)` and `|Nrs/Drs - S4/D4| ≤ 2^(-88)`)!
  have hNrs_nn : 0 ≤ Nrs := by
    have hdiff_le : (S4 * (Drs : Int) - Nrs * (D4 : Int)) * ((2 ^ 88 : Nat) : Int) ≤
        ((Nrs * (D4 : Int) - S4 * (Drs : Int)).natAbs : Int) * ((2 ^ 88 : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
    have hlo' := Int.mul_le_mul_of_nonneg_right hlo (Int.natCast_nonneg (Drs * 2 ^ 8))
    have hS4 : (D4 : Int) * (Drs : Int) * ((2 ^ 8 : Nat) : Int) ≤ S4 * (Drs : Int) * ((2 ^ 88 : Nat) : Int) := by
      calc
        (D4 : Int) * (Drs : Int) * ((2 ^ 8 : Nat) : Int) = (D4 : Int) * ((Drs * 2 ^ 8 : Nat) : Int) := by
          simp only [Int.natCast_mul]; ac_rfl
        _ ≤ S4 * ((2 ^ 80 : Nat) : Int) * ((Drs * 2 ^ 8 : Nat) : Int) := hlo'
        _ = S4 * (Drs : Int) * ((2 ^ 88 : Nat) : Int) := by
          rw [show (2 ^ 88 : Nat) = 2 ^ 80 * 2 ^ 8 by decide]; simp only [Int.natCast_mul]; ac_rfl
    have hNrs_pos : 0 < Nrs * ((D4 : Int) * ((2 ^ 88 : Nat) : Int)) := by
      have h1 : (D4 : Int) * (Drs : Int) < (D4 : Int) * (Drs : Int) * ((2 ^ 8 : Nat) : Int) := by
        have hp : (0 : Int) < (D4 : Int) * (Drs : Int) := Int.mul_pos (Int.natCast_pos.mpr hD4_pos) (Int.natCast_pos.mpr hDrs_pos)
        omega
      rw [Int.sub_mul] at hdiff_le
      have hA : Nrs * (D4 : Int) * ((2 ^ 88 : Nat) : Int) = Nrs * ((D4 : Int) * ((2 ^ 88 : Nat) : Int)) := by ac_rfl
      omega
    by_cases h : 0 ≤ Nrs
    · exact h
    · exfalso
      have hp : (0 : Int) < (D4 : Int) * ((2 ^ 88 : Nat) : Int) := Int.mul_pos (Int.natCast_pos.mpr hD4_pos) (by decide)
      have := Int.mul_neg_of_neg_of_pos (show Nrs < 0 by omega) hp
      omega
  -- `Nrs/Drs < pi4o2.1 + 2^(-51)`!
  have hNrs_lt_mid : Nrs * (pi4o2.1.toRat.2 : Int) * ((2 ^ (1 - decodedScale pi4o2.1).toNat : Nat) : Int) <
      (pi4o2.1.toRat.1 * ((2 ^ (1 - decodedScale pi4o2.1).toNat : Nat) : Int) +
        (pi4o2.1.toRat.2 : Int) * ((2 ^ (decodedScale pi4o2.1 - 1).toNat : Nat) : Int)) * (Drs : Int) := by
    rw [pi4o2_props.2.2.1, pi4o2_props.2.2.2.2.2.2.1]; dsimp only
    simp only [show (1 - (-50 : Int)).toNat = 51 by decide, show ((-50 : Int) - 1).toNat = 0 by decide,
      Nat.pow_zero, Int.natCast_one, Int.mul_one]
    have hdiff_le : (Nrs * (D4 : Int) - S4 * (Drs : Int)) * ((2 ^ 88 : Nat) : Int) ≤
        ((Nrs * (D4 : Int) - S4 * (Drs : Int)).natAbs : Int) * ((2 ^ 88 : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
    have hhi' := Int.mul_le_mul_of_nonneg_right hhi (Int.natCast_nonneg Drs)
    have hE16 : (Nrs * (D4 : Int) - S4 * (Drs : Int)) * ((2 ^ 104 : Nat) : Int) ≤ (D4 : Int) * (Drs : Int) * ((2 ^ 16 : Nat) : Int) := by
      have h1 := Int.mul_le_mul_of_nonneg_right (Int.le_trans hdiff_le herrI) (by decide : (0 : Int) ≤ ((2 ^ 16 : Nat) : Int))
      have hpow : ((2 ^ 88 : Nat) : Int) * ((2 ^ 16 : Nat) : Int) = ((2 ^ 104 : Nat) : Int) := by decide
      rw [Int.mul_assoc, hpow] at h1; exact h1
    have hc : ((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) + ((2 ^ 16 : Nat) : Int) <
        (7074237752028440 * ((2 ^ 51 : Nat) : Int) + ((2 ^ 50 : Nat) : Int)) * ((2 ^ 3 : Nat) : Int) := by decide
    have hpos : (0 : Int) < (D4 : Int) * (Drs : Int) :=
      Int.mul_pos (Int.natCast_pos.mpr hD4_pos) (Int.natCast_pos.mpr hDrs_pos)
    have hlt := Int.mul_lt_mul_of_pos_right hc hpos
    rw [Int.add_mul] at hlt
    rw [Int.sub_mul] at hE16
    have hN104 : Nrs * (D4 : Int) * ((2 ^ 104 : Nat) : Int) <
        (7074237752028440 * ((2 ^ 51 : Nat) : Int) + ((2 ^ 50 : Nat) : Int)) * ((2 ^ 3 : Nat) : Int) * ((D4 : Int) * (Drs : Int)) := by
      have h1 : S4 * ((2 ^ 104 : Nat) : Int) * (Drs : Int) = S4 * (Drs : Int) * ((2 ^ 104 : Nat) : Int) := by ac_rfl
      have h2 : (D4 : Int) * (Drs : Int) * ((2 ^ 16 : Nat) : Int) = ((2 ^ 16 : Nat) : Int) * ((D4 : Int) * (Drs : Int)) := by ac_rfl
      have h3 : ((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * (D4 : Int) * (Drs : Int) =
          ((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * ((D4 : Int) * (Drs : Int)) := by ac_rfl
      rw [h1, h3] at hhi'; rw [h2] at hE16; omega
    have hL : Nrs * (D4 : Int) * ((2 ^ 104 : Nat) : Int) =
        (Nrs * ((2 ^ 50 : Nat) : Int) * ((2 ^ 51 : Nat) : Int)) * ((D4 : Int) * ((2 ^ 3 : Nat) : Int)) := by
      have hpow : ((2 ^ 104 : Nat) : Int) = ((2 ^ 50 : Nat) : Int) * ((2 ^ 51 : Nat) : Int) * ((2 ^ 3 : Nat) : Int) := by decide
      rw [hpow]; ac_rfl
    have hR2 : (7074237752028440 * ((2 ^ 51 : Nat) : Int) + ((2 ^ 50 : Nat) : Int)) * ((2 ^ 3 : Nat) : Int) * ((D4 : Int) * (Drs : Int)) =
        ((7074237752028440 * ((2 ^ 51 : Nat) : Int) + ((2 ^ 50 : Nat) : Int)) * (Drs : Int)) * ((D4 : Int) * ((2 ^ 3 : Nat) : Int)) := by ac_rfl
    rw [hL, hR2] at hN104
    exact (Int.mul_lt_mul_right (Int.mul_pos (Int.natCast_pos.mpr hD4_pos) (by decide))).mp hN104
  -- Also `|Nrs/Drs| < 8 = 2^(decodedScale pi4o2.1 + 53)` (since `0 ≤ Nrs/Drs < 7 < 8`)!
  have hNrs_cap : Nrs.natAbs * 2 ^ (-(decodedScale pi4o2.1 + 53)).toNat <
      Drs * 2 ^ (decodedScale pi4o2.1 + 53).toNat := by
    rw [pi4o2_props.2.2.2.2.2.2.1]
    simp only [show (-((-50 : Int) + 53)).toNat = 0 by decide, show ((-50 : Int) + 53).toNat = 3 by decide,
      Nat.pow_zero, Nat.mul_one]
    have hlt := hNrs_lt_mid
    rw [pi4o2_props.2.2.1, pi4o2_props.2.2.2.2.2.2.1] at hlt; dsimp only at hlt
    simp only [show (1 - (-50 : Int)).toNat = 51 by decide, show ((-50 : Int) - 1).toNat = 0 by decide,
      Nat.pow_zero, Int.natCast_one, Int.mul_one] at hlt
    have hc : (7074237752028440 : Int) * ((2 ^ 51 : Nat) : Int) + ((2 ^ 50 : Nat) : Int) < 8 * ((2 ^ 50 : Nat) : Int) * ((2 ^ 51 : Nat) : Int) := by decide
    have h1 : Nrs * (((2 ^ 50 : Nat) : Int) * ((2 ^ 51 : Nat) : Int)) < (8 * (Drs : Int)) * (((2 ^ 50 : Nat) : Int) * ((2 ^ 51 : Nat) : Int)) := by
      have := Int.mul_lt_mul_of_pos_right hc (Int.natCast_pos.mpr hDrs_pos)
      have s1 : Nrs * ((2 ^ 50 : Nat) : Int) * ((2 ^ 51 : Nat) : Int) = Nrs * (((2 ^ 50 : Nat) : Int) * ((2 ^ 51 : Nat) : Int)) := by ac_rfl
      have s2 : 8 * ((2 ^ 50 : Nat) : Int) * ((2 ^ 51 : Nat) : Int) * (Drs : Int) = (8 * (Drs : Int)) * (((2 ^ 50 : Nat) : Int) * ((2 ^ 51 : Nat) : Int)) := by ac_rfl
      rw [s1] at hlt; rw [s2] at this; omega
    have h2 : Nrs < 8 * (Drs : Int) := (Int.mul_lt_mul_right (by decide)).mp h1
    omega
  -- Conclude `0 ≤ zh ≤ pi4o2.1` via `round64_nonneg_of_nonneg` and `round64_le_of_lt_mid`!
  have hzh_rr : zh = Fl.roundRat Nrs Drs (r.signbit && s.signbit) := by
    rw [hzh_eq]; exact add_float_eq r s hr_fin hs_fin
  have hzh_nn : 0 ≤ zh.toRat.1 := by
    rw [hzh_rr]
    exact (round64_nonneg_of_nonneg Nrs Drs (r.signbit && s.signbit) hDrs_pos hNrs_nn
      (by
        have h3 : 2 ^ 3 ≤ 2 ^ 100 := by decide
        have := Nat.mul_le_mul_left Drs h3
        rw [pi4o2_props.2.2.2.2.2.2.1] at hNrs_cap
        simp only [show (-((-50 : Int) + 53)).toNat = 0 by decide, show ((-50 : Int) + 53).toNat = 3 by decide,
          Nat.pow_zero, Nat.mul_one] at hNrs_cap
        omega)).2
  have hzh_le := round64_le_of_lt_mid Nrs Drs (r.signbit && s.signbit) pi4o2.1
    hDrs_pos pi4o2_props.1 pi4o2_props.2.2.2.2.2.1 (by rw [pi4o2_props.2.2.2.2.1]; decide)
    (by rw [pi4o2_props.2.2.2.2.1]; decide) hNrs_cap hNrs_lt_mid
  rw [← hzh_rr] at hzh_le
  refine ⟨hzh_fin, ?_, ?_⟩
  · exact (zero_le_iff zh hzh_fin).mpr hzh_nn
  · exact (le_rat_iff zh pi4o2.1 hzh_fin pi4o2_props.1).mpr hzh_le.2

/-- Core `add22condh` upward range helper: symmetric mirror for `[-pi4o2.1, 0]`. -/
private theorem add22condh_in_up_range (xh xl yh yl : F64)
    (hxh : xh.isfinite = true) (hxl : xl.isfinite = true)
    (hyh : yh.isfinite = true) (hyl : yl.isfinite = true)
    (hyh_eL : 1020 ≤ yh.expField) (hyh_eU : yh.expField ≤ 1026)
    (hmag : xh.magnitude < yh.magnitude)
    (hxl_b : xl.toRat.1.natAbs * 2 ^ 36 < xl.toRat.2)
    (hyl_b : yl.toRat.1.natAbs * 2 ^ 50 < yl.toRat.2)
    (hhi : ((xh.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (xh.toRat.2 : Int)) * ((yh.toRat.2 * yl.toRat.2 : Nat) : Int) +
        (yh.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (yh.toRat.2 : Int)) * ((xh.toRat.2 * xl.toRat.2 : Nat) : Int)) *
        (2 ^ 80 : Nat) ≤ -((xh.toRat.2 * xl.toRat.2 * yh.toRat.2 * yl.toRat.2 : Nat) : Int))
    (hlo : -((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) *
        ((xh.toRat.2 * xl.toRat.2 * yh.toRat.2 * yl.toRat.2 : Nat) : Int) ≤
      ((xh.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (xh.toRat.2 : Int)) * ((yh.toRat.2 * yl.toRat.2 : Nat) : Int) +
        (yh.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (yh.toRat.2 : Int)) * ((xh.toRat.2 * xl.toRat.2 : Nat) : Int)) *
        (2 ^ 104 : Nat)) :
    let zh := add22condh xh xl yh yl
    zh.isfinite = true ∧
      le_float (Fl.ofBits 0xc01921fb54442d18) zh = true ∧
      le_float zh (zero_float .f64) = true := by
  have hspec := add22condh_spec xh xl yh yl hxh hxl hyh hyl hyh_eL hyh_eU hmag hxl_b hyl_b
  let r := add_float xh yh
  let s := add_float (add_float (add_float (sub_float yh r) xh) xl) yl
  let zh := add22condh xh xl yh yl
  have hzh_eq : zh = add_float r s := hspec.1
  have hr_fin : r.isfinite = true := hspec.2.1
  have hs_fin : s.isfinite = true := hspec.2.2.1
  have hzh_fin : zh.isfinite = true := hspec.2.2.2.1
  have herr := hspec.2.2.2.2
  let D4 : Nat := xh.toRat.2 * xl.toRat.2 * yh.toRat.2 * yl.toRat.2
  let S4 : Int := (xh.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (xh.toRat.2 : Int)) * ((yh.toRat.2 * yl.toRat.2 : Nat) : Int) +
    (yh.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (yh.toRat.2 : Int)) * ((xh.toRat.2 * xl.toRat.2 : Nat) : Int)
  let Nrs : Int := r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int)
  let Drs : Nat := r.toRat.2 * s.toRat.2
  have hD4_pos : 0 < D4 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (den_pos xh hxh) (den_pos xl hxl)) (den_pos yh hyh)) (den_pos yl hyl)
  have hDrs_pos : 0 < Drs := Nat.mul_pos (den_pos r hr_fin) (den_pos s hs_fin)
  have herr_clean : (Nrs * (D4 : Int) - S4 * (Drs : Int)).natAbs * 2 ^ 88 ≤ D4 * Drs := by
    have h : (Nrs * (D4 : Int) - S4 * (Drs : Int)).natAbs * 2 ^ 88 ≤
        r.toRat.2 * s.toRat.2 * xh.toRat.2 * xl.toRat.2 * yh.toRat.2 * yl.toRat.2 := herr
    have hR : r.toRat.2 * s.toRat.2 * xh.toRat.2 * xl.toRat.2 * yh.toRat.2 * yl.toRat.2 = D4 * Drs := by
      dsimp [D4, Drs]; ac_rfl
    rw [← hR]; exact h
  have herrI : ((Nrs * (D4 : Int) - S4 * (Drs : Int)).natAbs : Int) * ((2 ^ 88 : Nat) : Int) ≤
      (D4 : Int) * (Drs : Int) := by
    have h := Int.ofNat_le.mpr herr_clean
    simpa only [Int.natCast_mul] using h
  have hNrs_np : Nrs ≤ 0 := by
    have hdiff_le : (Nrs * (D4 : Int) - S4 * (Drs : Int)) * ((2 ^ 88 : Nat) : Int) ≤
        ((Nrs * (D4 : Int) - S4 * (Drs : Int)).natAbs : Int) * ((2 ^ 88 : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
    have hhi' := Int.mul_le_mul_of_nonneg_right hhi (Int.natCast_nonneg (Drs * 2 ^ 8))
    have hS4 : S4 * (Drs : Int) * ((2 ^ 88 : Nat) : Int) ≤ -((D4 : Int) * (Drs : Int) * ((2 ^ 8 : Nat) : Int)) := by
      calc
        S4 * (Drs : Int) * ((2 ^ 88 : Nat) : Int) = S4 * ((2 ^ 80 : Nat) : Int) * ((Drs * 2 ^ 8 : Nat) : Int) := by
          rw [show (2 ^ 88 : Nat) = 2 ^ 80 * 2 ^ 8 by decide]; simp only [Int.natCast_mul]; ac_rfl
        _ ≤ -(D4 : Int) * ((Drs * 2 ^ 8 : Nat) : Int) := hhi'
        _ = -((D4 : Int) * (Drs : Int) * ((2 ^ 8 : Nat) : Int)) := by
          rw [Int.neg_mul]; congr 1; simp only [Int.natCast_mul]; ac_rfl
    have hNrs_neg : Nrs * ((D4 : Int) * ((2 ^ 88 : Nat) : Int)) < 0 := by
      have hp : (0 : Int) < (D4 : Int) * (Drs : Int) := Int.mul_pos (Int.natCast_pos.mpr hD4_pos) (Int.natCast_pos.mpr hDrs_pos)
      rw [Int.sub_mul] at hdiff_le
      have hA : Nrs * (D4 : Int) * ((2 ^ 88 : Nat) : Int) = Nrs * ((D4 : Int) * ((2 ^ 88 : Nat) : Int)) := by ac_rfl
      omega
    by_cases h : Nrs ≤ 0
    · exact h
    · exfalso
      have hp : (0 : Int) < (D4 : Int) * ((2 ^ 88 : Nat) : Int) := Int.mul_pos (Int.natCast_pos.mpr hD4_pos) (by decide)
      have := Int.mul_pos (show 0 < Nrs by omega) hp
      omega
  let nb : F64 := neg_float pi4o2.1
  have hnb_eq : nb = Fl.ofBits 0xc01921fb54442d18 := npi4o2_props.2.2.2.2.2.2.2.2
  have hNrs_gt_mid : (nb.toRat.1 * ((2 ^ (1 - decodedScale nb).toNat : Nat) : Int) -
        (nb.toRat.2 : Int) * ((2 ^ (decodedScale nb - 1).toNat : Nat) : Int)) * (Drs : Int) <
      Nrs * (nb.toRat.2 : Int) * ((2 ^ (1 - decodedScale nb).toNat : Nat) : Int) := by
    dsimp [nb]
    rw [npi4o2_props.2.2.1, npi4o2_props.2.2.2.2.2.2.1]; dsimp only
    simp only [show (1 - (-50 : Int)).toNat = 51 by decide, show ((-50 : Int) - 1).toNat = 0 by decide]
    have hdiff_le : (S4 * (Drs : Int) - Nrs * (D4 : Int)) * ((2 ^ 88 : Nat) : Int) ≤
        ((Nrs * (D4 : Int) - S4 * (Drs : Int)).natAbs : Int) * ((2 ^ 88 : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
    have hlo' := Int.mul_le_mul_of_nonneg_right hlo (Int.natCast_nonneg Drs)
    have hE16 : (S4 * (Drs : Int) - Nrs * (D4 : Int)) * ((2 ^ 104 : Nat) : Int) ≤ (D4 : Int) * (Drs : Int) * ((2 ^ 16 : Nat) : Int) := by
      have h1 := Int.mul_le_mul_of_nonneg_right (Int.le_trans hdiff_le herrI) (by decide : (0 : Int) ≤ ((2 ^ 16 : Nat) : Int))
      have hpow : ((2 ^ 88 : Nat) : Int) * ((2 ^ 16 : Nat) : Int) = ((2 ^ 104 : Nat) : Int) := by decide
      rw [Int.mul_assoc, hpow] at h1; exact h1
    have hc : (-7074237752028440 * ((2 ^ 51 : Nat) : Int) - ((2 ^ 50 : Nat) : Int)) * ((2 ^ 3 : Nat) : Int) <
        -((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) - ((2 ^ 16 : Nat) : Int) := by decide
    have hpos : (0 : Int) < (D4 : Int) * (Drs : Int) :=
      Int.mul_pos (Int.natCast_pos.mpr hD4_pos) (Int.natCast_pos.mpr hDrs_pos)
    have hlt := Int.mul_lt_mul_of_pos_right hc hpos
    rw [Int.sub_mul] at hlt
    rw [Int.sub_mul] at hE16
    have hN104 : (-7074237752028440 * ((2 ^ 51 : Nat) : Int) - ((2 ^ 50 : Nat) : Int)) * ((2 ^ 3 : Nat) : Int) * ((D4 : Int) * (Drs : Int)) <
        Nrs * (D4 : Int) * ((2 ^ 104 : Nat) : Int) := by
      have h1 : S4 * ((2 ^ 104 : Nat) : Int) * (Drs : Int) = S4 * (Drs : Int) * ((2 ^ 104 : Nat) : Int) := by ac_rfl
      have h2 : (D4 : Int) * (Drs : Int) * ((2 ^ 16 : Nat) : Int) = ((2 ^ 16 : Nat) : Int) * ((D4 : Int) * (Drs : Int)) := by ac_rfl
      have h3 : -((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * (D4 : Int) * (Drs : Int) =
          -((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * ((D4 : Int) * (Drs : Int)) := by ac_rfl
      rw [h1, h3] at hlo'; rw [h2] at hE16; omega
    have hL : Nrs * (D4 : Int) * ((2 ^ 104 : Nat) : Int) =
        (Nrs * ((2 ^ 50 : Nat) : Int) * ((2 ^ 51 : Nat) : Int)) * ((D4 : Int) * ((2 ^ 3 : Nat) : Int)) := by
      have hpow : ((2 ^ 104 : Nat) : Int) = ((2 ^ 50 : Nat) : Int) * ((2 ^ 51 : Nat) : Int) * ((2 ^ 3 : Nat) : Int) := by decide
      rw [hpow]; ac_rfl
    have hR2 : (-7074237752028440 * ((2 ^ 51 : Nat) : Int) - ((2 ^ 50 : Nat) : Int)) * ((2 ^ 3 : Nat) : Int) * ((D4 : Int) * (Drs : Int)) =
        ((-7074237752028440 * ((2 ^ 51 : Nat) : Int) - ((2 ^ 50 : Nat) : Int)) * (Drs : Int)) * ((D4 : Int) * ((2 ^ 3 : Nat) : Int)) := by ac_rfl
    rw [hL, hR2] at hN104
    exact (Int.mul_lt_mul_right (Int.mul_pos (Int.natCast_pos.mpr hD4_pos) (by decide))).mp hN104
  have hNrs_cap : Nrs.natAbs * 2 ^ (-(decodedScale nb + 53)).toNat <
      Drs * 2 ^ (decodedScale nb + 53).toNat := by
    dsimp [nb]
    rw [npi4o2_props.2.2.2.2.2.2.1]
    simp only [show (-((-50 : Int) + 53)).toNat = 0 by decide, show ((-50 : Int) + 53).toNat = 3 by decide,
      Nat.pow_zero, Nat.mul_one]
    have hgt : (-7074237752028440 * (2 : Int) ^ 51 - ((2 ^ 50 : Nat) : Int)) * (Drs : Int) <
        Nrs * ((2 ^ 50 : Nat) : Int) * (2 : Int) ^ 51 := by
      have h := hNrs_gt_mid
      dsimp [nb] at h
      rw [npi4o2_props.2.2.1, npi4o2_props.2.2.2.2.2.2.1] at h; dsimp only at h
      rw [show (1 - (-50 : Int)).toNat = 51 by decide, show ((-50 : Int) - 1).toNat = 0 by decide,
        Int.pow_zero, Int.mul_one] at h
      exact h
    have hc : -8 * ((2 ^ 50 : Nat) : Int) * (2 : Int) ^ 51 <
        (-7074237752028440 : Int) * (2 : Int) ^ 51 - ((2 ^ 50 : Nat) : Int) := by decide
    have h1 : (-8 * (Drs : Int)) * (((2 ^ 50 : Nat) : Int) * (2 : Int) ^ 51) <
        Nrs * (((2 ^ 50 : Nat) : Int) * (2 : Int) ^ 51) := by
      have := Int.mul_lt_mul_of_pos_right hc (Int.natCast_pos.mpr hDrs_pos)
      have s1 : Nrs * ((2 ^ 50 : Nat) : Int) * (2 : Int) ^ 51 =
          Nrs * (((2 ^ 50 : Nat) : Int) * (2 : Int) ^ 51) := by ac_rfl
      have s2 : -8 * ((2 ^ 50 : Nat) : Int) * (2 : Int) ^ 51 * (Drs : Int) =
          (-8 * (Drs : Int)) * (((2 ^ 50 : Nat) : Int) * (2 : Int) ^ 51) := by ac_rfl
      rw [s1] at hgt; rw [s2] at this; omega
    have h2 : -8 * (Drs : Int) < Nrs := (Int.mul_lt_mul_right (by decide)).mp h1
    omega
  have hzh_rr : zh = Fl.roundRat Nrs Drs (r.signbit && s.signbit) := by
    rw [hzh_eq]; exact add_float_eq r s hr_fin hs_fin
  have hzh_np : zh.toRat.1 ≤ 0 := by
    rw [hzh_rr]
    exact (round64_nonpos_of_nonpos Nrs Drs (r.signbit && s.signbit) hDrs_pos hNrs_np
      (by
        have h3 : 2 ^ 3 ≤ 2 ^ 100 := by decide
        have := Nat.mul_le_mul_left Drs h3
        dsimp [nb] at hNrs_cap
        rw [npi4o2_props.2.2.2.2.2.2.1] at hNrs_cap
        simp only [show (-((-50 : Int) + 53)).toNat = 0 by decide, show ((-50 : Int) + 53).toNat = 3 by decide,
          Nat.pow_zero, Nat.mul_one] at hNrs_cap
        omega)).2
  have hzh_ge := round64_ge_of_gt_mid Nrs Drs (r.signbit && s.signbit) nb
    hDrs_pos npi4o2_props.1 npi4o2_props.2.2.2.2.2.1 (by rw [npi4o2_props.2.2.2.2.1]; decide)
    (by rw [npi4o2_props.2.2.2.2.1]; decide) hNrs_cap hNrs_gt_mid
  rw [← hzh_rr] at hzh_ge
  refine ⟨hzh_fin, ?_, ?_⟩
  · rw [← hnb_eq]
    exact (le_rat_iff nb zh npi4o2_props.1 hzh_fin).mpr hzh_ge.2
  · exact (le_zero_iff zh hzh_fin).mpr hzh_np

/-! ## Helper for `y.hi + y.lo` in quadrant `n % 4 == 0` -/

private theorem y_sum_bound (y : DF64)
    (hhi : y.hi.isfinite = true) (hlo : y.lo.isfinite = true)
    (h7855 : y.hi.toRat.1.natAbs * 10000 ≤ 7855 * y.hi.toRat.2)
    (hrat : y.lo.toRat.1.natAbs * 2 ^ 40 * y.hi.toRat.2 ≤ y.hi.toRat.1.natAbs * y.lo.toRat.2) :
    (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)).natAbs * 10000 ≤
      7856 * (y.hi.toRat.2 * y.lo.toRat.2) ∧
    y.lo.toRat.1.natAbs * 2 ^ 36 < y.lo.toRat.2 ∧
    y.hi.magnitude < pi1o2.1.magnitude := by
  have hdhi := den_pos y.hi hhi
  have hdlo := den_pos y.lo hlo
  have hlo_36 : y.lo.toRat.1.natAbs * 2 ^ 36 < y.lo.toRat.2 := by
    have h1 := Nat.mul_le_mul_right 10000 hrat
    have h2 := Nat.mul_le_mul_right y.lo.toRat.2 h7855
    have hA : y.lo.toRat.1.natAbs * 2 ^ 40 * y.hi.toRat.2 * 10000 =
        (y.lo.toRat.1.natAbs * 2 ^ 36) * (16 * 10000 * y.hi.toRat.2) := by
      rw [show (2 ^ 40 : Nat) = 2 ^ 36 * 16 by decide]; ac_rfl
    have hB : y.hi.toRat.1.natAbs * y.lo.toRat.2 * 10000 ≤ 7855 * y.hi.toRat.2 * y.lo.toRat.2 := by
      have : y.hi.toRat.1.natAbs * y.lo.toRat.2 * 10000 = y.hi.toRat.1.natAbs * 10000 * y.lo.toRat.2 := by ac_rfl
      rw [this]; exact h2
    have hC : 7855 * y.hi.toRat.2 * y.lo.toRat.2 < y.lo.toRat.2 * (16 * 10000 * y.hi.toRat.2) := by
      have : 7855 < 16 * 10000 := by decide
      have := Nat.mul_lt_mul_of_pos_right this (Nat.mul_pos hdhi hdlo)
      calc
        7855 * y.hi.toRat.2 * y.lo.toRat.2 = 7855 * (y.hi.toRat.2 * y.lo.toRat.2) := by ac_rfl
        _ < 16 * 10000 * (y.hi.toRat.2 * y.lo.toRat.2) := this
        _ = _ := by ac_rfl
    rw [hA] at h1
    exact Nat.lt_of_mul_lt_mul_right (by omega :
      (y.lo.toRat.1.natAbs * 2 ^ 36) * (16 * 10000 * y.hi.toRat.2) < y.lo.toRat.2 * (16 * 10000 * y.hi.toRat.2))
  have hsum : (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)).natAbs * 10000 ≤
      7856 * (y.hi.toRat.2 * y.lo.toRat.2) := by
    have htri := Int.natAbs_add_le (y.hi.toRat.1 * (y.lo.toRat.2 : Int)) (y.lo.toRat.1 * (y.hi.toRat.2 : Int))
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
    have h1 := Nat.mul_le_mul_right 10000 htri
    rw [Nat.add_mul] at h1
    have hA : y.hi.toRat.1.natAbs * y.lo.toRat.2 * 10000 ≤ 7855 * (y.hi.toRat.2 * y.lo.toRat.2) := by
      have := Nat.mul_le_mul_right y.lo.toRat.2 h7855
      calc
        _ = y.hi.toRat.1.natAbs * 10000 * y.lo.toRat.2 := by ac_rfl
        _ ≤ 7855 * y.hi.toRat.2 * y.lo.toRat.2 := this
        _ = _ := by ac_rfl
    have hB : y.lo.toRat.1.natAbs * y.hi.toRat.2 * 10000 ≤ y.hi.toRat.2 * y.lo.toRat.2 := by
      have hpow : 10000 ≤ 2 ^ 36 := by decide
      have hlt := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow) hlo_36
      have := Nat.mul_le_mul_right y.hi.toRat.2 (Nat.le_of_lt hlt)
      calc
        _ = y.lo.toRat.1.natAbs * 10000 * y.hi.toRat.2 := by ac_rfl
        _ ≤ y.lo.toRat.2 * y.hi.toRat.2 := this
        _ = _ := by ac_rfl
    omega
  have hmag : y.hi.magnitude < pi1o2.1.magnitude := by
    by_cases h : y.hi.magnitude < pi1o2.1.magnitude
    · exact h
    · exfalso
      have hle := JuliaLean.Proofs.base.special.exp.RoundBound.magnitude_rat_le .f64 pi1o2.1 y.hi pi1o2_props.1 hhi (Nat.not_lt.mp h)
      rw [pi1o2_props.2.2.1] at hle; dsimp only at hle
      change 7074237752028440 * y.hi.toRat.2 ≤ y.hi.toRat.1.natAbs * 2 ^ 52 at hle
      have h1 := Nat.mul_le_mul_right 10000 hle
      have h2 := Nat.mul_le_mul_right (2 ^ 52) h7855
      have hc : 7855 * 2 ^ 52 < 7074237752028440 * 10000 := by decide
      have hlt := Nat.mul_lt_mul_of_pos_right hc hdhi
      have hA : y.hi.toRat.1.natAbs * 2 ^ 52 * 10000 = y.hi.toRat.1.natAbs * 10000 * 2 ^ 52 := by ac_rfl
      have hB : 7074237752028440 * y.hi.toRat.2 * 10000 = 7074237752028440 * 10000 * y.hi.toRat.2 := by ac_rfl
      have hC : 7855 * y.hi.toRat.2 * 2 ^ 52 = 7855 * 2 ^ 52 * y.hi.toRat.2 := by ac_rfl
      rw [hA, hB] at h1; rw [hC] at h2
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt (Nat.le_trans h1 h2))
  exact ⟨hsum, hlo_36, hmag⟩

private theorem y_sum_nonpos (y : DF64)
    (_hhi : y.hi.isfinite = true) (_hlo : y.lo.isfinite = true)
    (hz : y.hi.toRat.1 = 0 → y.lo.toRat.1 = 0)
    (hrat : y.lo.toRat.1.natAbs * 2 ^ 40 * y.hi.toRat.2 ≤ y.hi.toRat.1.natAbs * y.lo.toRat.2)
    (hnp : y.hi.toRat.1 ≤ 0) :
    y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int) ≤ 0 := by
  by_cases h0 : y.hi.toRat.1 = 0
  · rw [h0, hz h0]; simp
  · have h1 : y.lo.toRat.1.natAbs * y.hi.toRat.2 ≤ y.hi.toRat.1.natAbs * y.lo.toRat.2 := by
      have : y.lo.toRat.1.natAbs * y.hi.toRat.2 ≤ y.lo.toRat.1.natAbs * 2 ^ 40 * y.hi.toRat.2 := by
        have h := Nat.le_mul_of_pos_right y.lo.toRat.1.natAbs (by decide : 0 < 2 ^ 40)
        exact Nat.mul_le_mul_right _ h
      omega
    have hI := Int.ofNat_le.mpr h1
    simp only [Int.natCast_mul] at hI
    rw [Int.ofNat_natAbs_of_nonpos hnp, Int.neg_mul] at hI
    have habs : y.lo.toRat.1 * (y.hi.toRat.2 : Int) ≤ (y.lo.toRat.1.natAbs : Int) * (y.hi.toRat.2 : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
    omega

private theorem y_sum_nonneg (y : DF64)
    (_hhi : y.hi.isfinite = true) (_hlo : y.lo.isfinite = true)
    (hz : y.hi.toRat.1 = 0 → y.lo.toRat.1 = 0)
    (hrat : y.lo.toRat.1.natAbs * 2 ^ 40 * y.hi.toRat.2 ≤ y.hi.toRat.1.natAbs * y.lo.toRat.2)
    (hnn : 0 ≤ y.hi.toRat.1) :
    0 ≤ y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int) := by
  by_cases h0 : y.hi.toRat.1 = 0
  · rw [h0, hz h0]; simp
  · have h1 : y.lo.toRat.1.natAbs * y.hi.toRat.2 ≤ y.hi.toRat.1.natAbs * y.lo.toRat.2 := by
      have h := Nat.le_mul_of_pos_right y.lo.toRat.1.natAbs (by decide : 0 < 2 ^ 40)
      exact Nat.le_trans (Nat.mul_le_mul_right _ h) hrat
    have hI := Int.ofNat_le.mpr h1
    simp only [Int.natCast_mul] at hI
    rw [Int.ofNat_natAbs_of_nonneg hnn] at hI
    have habs : -(y.lo.toRat.1.natAbs : Int) * (y.hi.toRat.2 : Int) ≤ y.lo.toRat.1 * (y.hi.toRat.2 : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
    rw [Int.neg_mul] at habs
    omega

/-! ## Helper for `rem2piDown` / `rem2piUp` when `add22condh y.hi y.lo c.1 c.2` is called -/

private theorem add22_const_down (y : DF64) (ch cl : F64) (cn cln : Int) (cd cld : Nat)
    (hhi : y.hi.isfinite = true) (hlo : y.lo.isfinite = true)
    (hch : ch.isfinite = true) (hcl : cl.isfinite = true)
    (heL : 1020 ≤ ch.expField) (heU : ch.expField ≤ 1026)
    (hmag_c : pi1o2.1.magnitude ≤ ch.magnitude)
    (hch_r : ch.toRat = (cn, cd)) (hcl_r : cl.toRat = (cln, cld))
    (h7855 : y.hi.toRat.1.natAbs * 10000 ≤ 7855 * y.hi.toRat.2)
    (hrat : y.lo.toRat.1.natAbs * 2 ^ 40 * y.hi.toRat.2 ≤ y.hi.toRat.1.natAbs * y.lo.toRat.2)
    (hcl_b : cln.natAbs * 2 ^ 50 < cld)
    (hcd_pos : 0 < cd) (hcld_pos : 0 < cld)
    (hc_lo : 7857 * ((cd * cld : Nat) : Int) ≤ 10000 * (cn * (cld : Int) + cln * (cd : Int)))
    (hc_hi : 10000 * (cn * (cld : Int) + cln * (cd : Int)) ≤ 54975 * ((cd * cld : Nat) : Int)) :
    let zh := add22condh y.hi y.lo ch cl
    zh.isfinite = true ∧ le_float (zero_float .f64) zh = true ∧ le_float zh pi4o2.1 = true := by
  have hyb := y_sum_bound y hhi hlo h7855 hrat
  have hd_pos : (0 : Int) < ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.mul_pos (den_pos y.hi hhi) (den_pos y.lo hlo))
  have hdc_pos : (0 : Int) < ((cd * cld : Nat) : Int) := Int.natCast_pos.mpr (Nat.mul_pos hcd_pos hcld_pos)
  have hsumI := Int.ofNat_le.mpr hyb.1
  simp only [Int.natCast_mul] at hsumI
  have hy_lo : -7856 * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) ≤
      (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * 10000 := by
    have : -(((y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)).natAbs : Int) * 10000) ≤
        (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * 10000 := by omega
    rw [Int.natCast_mul]; omega
  have hy_hi : (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * 10000 ≤
      7856 * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) := by
    have : (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * 10000 ≤
        (((y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)).natAbs : Int) * 10000) := by omega
    rw [Int.natCast_mul]; omega
  apply add22condh_in_down_range y.hi y.lo ch cl hhi hlo hch hcl heL heU
    (Nat.lt_of_lt_of_le hyb.2.2 hmag_c) hyb.2.1 (by rw [hcl_r]; exact hcl_b)
  · rw [hch_r, hcl_r]; dsimp only
    have h1 := Int.mul_le_mul_of_nonneg_right hy_lo (Int.le_of_lt hdc_pos)
    have h2 := Int.mul_le_mul_of_nonneg_right hc_lo (Int.le_of_lt hd_pos)
    have htot : ((y.hi.toRat.2 * y.lo.toRat.2 * cd * cld : Nat) : Int) ≤
        ((y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * ((cd * cld : Nat) : Int) +
          (cn * (cld : Int) + cln * (cd : Int)) * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int)) * 10000 := by
      rw [Int.add_mul]
      have a1 : (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * 10000 * ((cd * cld : Nat) : Int) =
          (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * ((cd * cld : Nat) : Int) * 10000 := by ac_rfl
      have a2 : 10000 * (cn * (cld : Int) + cln * (cd : Int)) * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) =
          (cn * (cld : Int) + cln * (cd : Int)) * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) * 10000 := by ac_rfl
      have a3 : ((y.hi.toRat.2 * y.lo.toRat.2 * cd * cld : Nat) : Int) =
          ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) * ((cd * cld : Nat) : Int) := by simp only [Int.natCast_mul]; ac_rfl
      have a4 : 7857 * ((cd * cld : Nat) : Int) * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) =
          7857 * (((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) * ((cd * cld : Nat) : Int)) := by ac_rfl
      have a5 : -7856 * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) * ((cd * cld : Nat) : Int) =
          -7856 * (((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) * ((cd * cld : Nat) : Int)) := by ac_rfl
      rw [a1] at h1; rw [a2, a4] at h2; rw [a5] at h1; rw [a3]; omega
    have hmul := Int.mul_le_mul_of_nonneg_right htot (by decide : (0 : Int) ≤ (2 ^ 80 : Nat))
    have hpos_m : (0 : Int) < 10000 := by decide
    have hstep : ((y.hi.toRat.2 * y.lo.toRat.2 * cd * cld : Nat) : Int) * 10000 ≤
        ((y.hi.toRat.2 * y.lo.toRat.2 * cd * cld : Nat) : Int) * (2 ^ 80 : Nat) :=
      Int.mul_le_mul_of_nonneg_left (by decide) (Int.natCast_nonneg _)
    have hL : ((y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * ((cd * cld : Nat) : Int) +
        (cn * (cld : Int) + cln * (cd : Int)) * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int)) * 10000 * (2 ^ 80 : Nat) =
        ((y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * ((cd * cld : Nat) : Int) +
          (cn * (cld : Int) + cln * (cd : Int)) * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int)) * (2 ^ 80 : Nat) * 10000 := by ac_rfl
    rw [hL] at hmul
    exact (Int.mul_le_mul_right hpos_m).mp (Int.le_trans hstep hmul)
  · rw [hch_r, hcl_r]; dsimp only
    have h1 := Int.mul_le_mul_of_nonneg_right hy_hi (Int.le_of_lt hdc_pos)
    have h2 := Int.mul_le_mul_of_nonneg_right hc_hi (Int.le_of_lt hd_pos)
    have htot : ((y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * ((cd * cld : Nat) : Int) +
        (cn * (cld : Int) + cln * (cd : Int)) * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int)) * 10000 ≤
        62831 * ((y.hi.toRat.2 * y.lo.toRat.2 * cd * cld : Nat) : Int) := by
      rw [Int.add_mul]
      have a1 : (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * 10000 * ((cd * cld : Nat) : Int) =
          (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * ((cd * cld : Nat) : Int) * 10000 := by ac_rfl
      have a2 : 10000 * (cn * (cld : Int) + cln * (cd : Int)) * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) =
          (cn * (cld : Int) + cln * (cd : Int)) * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) * 10000 := by ac_rfl
      have a3 : ((y.hi.toRat.2 * y.lo.toRat.2 * cd * cld : Nat) : Int) =
          ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) * ((cd * cld : Nat) : Int) := by simp only [Int.natCast_mul]; ac_rfl
      have a4 : 54975 * ((cd * cld : Nat) : Int) * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) =
          54975 * (((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) * ((cd * cld : Nat) : Int)) := by ac_rfl
      have a5 : 7856 * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) * ((cd * cld : Nat) : Int) =
          7856 * (((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) * ((cd * cld : Nat) : Int)) := by ac_rfl
      rw [a1, a5] at h1; rw [a2, a4] at h2; rw [a3]; omega
    have hmul := Int.mul_le_mul_of_nonneg_right htot (by decide : (0 : Int) ≤ (2 ^ 104 : Nat))
    have hc : (62831 : Int) * (2 ^ 104 : Nat) ≤ ((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * 10000 := by decide
    have hC := Int.mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg (y.hi.toRat.2 * y.lo.toRat.2 * cd * cld))
    have hL : ((y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * ((cd * cld : Nat) : Int) +
        (cn * (cld : Int) + cln * (cd : Int)) * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int)) * 10000 * (2 ^ 104 : Nat) =
        ((y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * ((cd * cld : Nat) : Int) +
          (cn * (cld : Int) + cln * (cd : Int)) * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int)) * (2 ^ 104 : Nat) * 10000 := by ac_rfl
    have hR1 : 62831 * ((y.hi.toRat.2 * y.lo.toRat.2 * cd * cld : Nat) : Int) * (2 ^ 104 : Nat) =
        ((y.hi.toRat.2 * y.lo.toRat.2 * cd * cld : Nat) : Int) * (62831 * (2 ^ 104 : Nat)) := by ac_rfl
    have hR2 : ((y.hi.toRat.2 * y.lo.toRat.2 * cd * cld : Nat) : Int) * (((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * 10000) =
        ((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * ((y.hi.toRat.2 * y.lo.toRat.2 * cd * cld : Nat) : Int) * 10000 := by ac_rfl
    rw [hL, hR1] at hmul; rw [hR2] at hC
    exact (Int.mul_le_mul_right (by decide : (0 : Int) < 10000)).mp (Int.le_trans hmul hC)

private theorem add22_const_up (y : DF64) (ch cl : F64) (cn cln : Int) (cd cld : Nat)
    (hhi : y.hi.isfinite = true) (hlo : y.lo.isfinite = true)
    (hch : ch.isfinite = true) (hcl : cl.isfinite = true)
    (heL : 1020 ≤ ch.expField) (heU : ch.expField ≤ 1026)
    (hmag_c : pi1o2.1.magnitude ≤ ch.magnitude)
    (hch_r : ch.toRat = (cn, cd)) (hcl_r : cl.toRat = (cln, cld))
    (h7855 : y.hi.toRat.1.natAbs * 10000 ≤ 7855 * y.hi.toRat.2)
    (hrat : y.lo.toRat.1.natAbs * 2 ^ 40 * y.hi.toRat.2 ≤ y.hi.toRat.1.natAbs * y.lo.toRat.2)
    (hcl_b : cln.natAbs * 2 ^ 50 < cld)
    (hcd_pos : 0 < cd) (hcld_pos : 0 < cld)
    (hc_hi : 10000 * (cn * (cld : Int) + cln * (cd : Int)) ≤ -7857 * ((cd * cld : Nat) : Int))
    (hc_lo : -54975 * ((cd * cld : Nat) : Int) ≤ 10000 * (cn * (cld : Int) + cln * (cd : Int))) :
    let zh := add22condh y.hi y.lo ch cl
    zh.isfinite = true ∧ le_float (Fl.ofBits 0xc01921fb54442d18) zh = true ∧ le_float zh (zero_float .f64) = true := by
  have hyb := y_sum_bound y hhi hlo h7855 hrat
  have hd_pos : (0 : Int) < ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.mul_pos (den_pos y.hi hhi) (den_pos y.lo hlo))
  have hdc_pos : (0 : Int) < ((cd * cld : Nat) : Int) := Int.natCast_pos.mpr (Nat.mul_pos hcd_pos hcld_pos)
  have hsumI := Int.ofNat_le.mpr hyb.1
  simp only [Int.natCast_mul] at hsumI
  have hy_lo : -7856 * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) ≤
      (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * 10000 := by
    have : -(((y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)).natAbs : Int) * 10000) ≤
        (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * 10000 := by omega
    rw [Int.natCast_mul]; omega
  have hy_hi : (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * 10000 ≤
      7856 * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) := by
    have : (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * 10000 ≤
        (((y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)).natAbs : Int) * 10000) := by omega
    rw [Int.natCast_mul]; omega
  apply add22condh_in_up_range y.hi y.lo ch cl hhi hlo hch hcl heL heU
    (Nat.lt_of_lt_of_le hyb.2.2 hmag_c) hyb.2.1 (by rw [hcl_r]; exact hcl_b)
  · rw [hch_r, hcl_r]; dsimp only
    have h1 := Int.mul_le_mul_of_nonneg_right hy_hi (Int.le_of_lt hdc_pos)
    have h2 := Int.mul_le_mul_of_nonneg_right hc_hi (Int.le_of_lt hd_pos)
    have htot : ((y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * ((cd * cld : Nat) : Int) +
        (cn * (cld : Int) + cln * (cd : Int)) * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int)) * 10000 ≤
        -((y.hi.toRat.2 * y.lo.toRat.2 * cd * cld : Nat) : Int) := by
      rw [Int.add_mul]
      have a1 : (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * 10000 * ((cd * cld : Nat) : Int) =
          (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * ((cd * cld : Nat) : Int) * 10000 := by ac_rfl
      have a2 : 10000 * (cn * (cld : Int) + cln * (cd : Int)) * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) =
          (cn * (cld : Int) + cln * (cd : Int)) * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) * 10000 := by ac_rfl
      have a3 : ((y.hi.toRat.2 * y.lo.toRat.2 * cd * cld : Nat) : Int) =
          ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) * ((cd * cld : Nat) : Int) := by simp only [Int.natCast_mul]; ac_rfl
      have a4 : -7857 * ((cd * cld : Nat) : Int) * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) =
          -7857 * (((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) * ((cd * cld : Nat) : Int)) := by ac_rfl
      have a5 : 7856 * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) * ((cd * cld : Nat) : Int) =
          7856 * (((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) * ((cd * cld : Nat) : Int)) := by ac_rfl
      rw [a1, a5] at h1; rw [a2, a4] at h2; rw [a3]; omega
    have hmul := Int.mul_le_mul_of_nonneg_right htot (by decide : (0 : Int) ≤ (2 ^ 80 : Nat))
    have hstep : -((y.hi.toRat.2 * y.lo.toRat.2 * cd * cld : Nat) : Int) * (2 ^ 80 : Nat) ≤
        -((y.hi.toRat.2 * y.lo.toRat.2 * cd * cld : Nat) : Int) * 10000 := by
      have := Int.mul_le_mul_of_nonneg_left (by decide : (10000 : Int) ≤ (2 ^ 80 : Nat))
        (Int.natCast_nonneg (y.hi.toRat.2 * y.lo.toRat.2 * cd * cld))
      simp only [Int.neg_mul]; omega
    have hL : ((y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * ((cd * cld : Nat) : Int) +
        (cn * (cld : Int) + cln * (cd : Int)) * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int)) * 10000 * (2 ^ 80 : Nat) =
        ((y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * ((cd * cld : Nat) : Int) +
          (cn * (cld : Int) + cln * (cd : Int)) * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int)) * (2 ^ 80 : Nat) * 10000 := by ac_rfl
    rw [hL] at hmul
    exact (Int.mul_le_mul_right (by decide : (0 : Int) < 10000)).mp (Int.le_trans hmul hstep)
  · rw [hch_r, hcl_r]; dsimp only
    have h1 := Int.mul_le_mul_of_nonneg_right hy_lo (Int.le_of_lt hdc_pos)
    have h2 := Int.mul_le_mul_of_nonneg_right hc_lo (Int.le_of_lt hd_pos)
    have htot : -62831 * ((y.hi.toRat.2 * y.lo.toRat.2 * cd * cld : Nat) : Int) ≤
        ((y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * ((cd * cld : Nat) : Int) +
          (cn * (cld : Int) + cln * (cd : Int)) * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int)) * 10000 := by
      rw [Int.add_mul]
      have a1 : (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * 10000 * ((cd * cld : Nat) : Int) =
          (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * ((cd * cld : Nat) : Int) * 10000 := by ac_rfl
      have a2 : 10000 * (cn * (cld : Int) + cln * (cd : Int)) * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) =
          (cn * (cld : Int) + cln * (cd : Int)) * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) * 10000 := by ac_rfl
      have a3 : ((y.hi.toRat.2 * y.lo.toRat.2 * cd * cld : Nat) : Int) =
          ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) * ((cd * cld : Nat) : Int) := by simp only [Int.natCast_mul]; ac_rfl
      have a4 : -54975 * ((cd * cld : Nat) : Int) * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) =
          -54975 * (((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) * ((cd * cld : Nat) : Int)) := by ac_rfl
      have a5 : -7856 * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) * ((cd * cld : Nat) : Int) =
          -7856 * (((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) * ((cd * cld : Nat) : Int)) := by ac_rfl
      rw [a1, a5] at h1; rw [a2, a4] at h2; rw [a3]; omega
    have hmul := Int.mul_le_mul_of_nonneg_right htot (by decide : (0 : Int) ≤ (2 ^ 104 : Nat))
    have hc : -((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * 10000 ≤ (-62831 : Int) * (2 ^ 104 : Nat) := by decide
    have hC := Int.mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg (y.hi.toRat.2 * y.lo.toRat.2 * cd * cld))
    have hL : ((y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * ((cd * cld : Nat) : Int) +
        (cn * (cld : Int) + cln * (cd : Int)) * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int)) * 10000 * (2 ^ 104 : Nat) =
        ((y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * ((cd * cld : Nat) : Int) +
          (cn * (cld : Int) + cln * (cd : Int)) * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int)) * (2 ^ 104 : Nat) * 10000 := by ac_rfl
    have hR1 : -62831 * ((y.hi.toRat.2 * y.lo.toRat.2 * cd * cld : Nat) : Int) * (2 ^ 104 : Nat) =
        ((y.hi.toRat.2 * y.lo.toRat.2 * cd * cld : Nat) : Int) * (-62831 * (2 ^ 104 : Nat)) := by ac_rfl
    have hR2 : ((y.hi.toRat.2 * y.lo.toRat.2 * cd * cld : Nat) : Int) * (-((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * 10000) =
        -((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * ((y.hi.toRat.2 * y.lo.toRat.2 * cd * cld : Nat) : Int) * 10000 := by ac_rfl
    rw [hL, hR1] at hmul; rw [hR2] at hC
    exact (Int.mul_le_mul_right (by decide : (0 : Int) < 10000)).mp (Int.le_trans hC hmul)

/-! ## Branch-unfolding, opaque algebraic, and magnitude helpers -/

private theorem int_mul_sub_10000 (d c m : Int) :
    d * (10000 * c - 7856 * m) = c * d * 10000 - 7856 * d * m := by
  rw [Int.mul_sub]; congr 1 <;> ac_rfl

private theorem int_mul_add_10000 (d c m : Int) :
    d * (10000 * c + 7856 * m) = c * d * 10000 + 7856 * d * m := by
  rw [Int.mul_add]; congr 1 <;> ac_rfl

private theorem int_mul_nat4 (a b c d : Nat) :
    ((a * b * c * d : Nat) : Int) = ((a * b : Nat) : Int) * ((c * d : Nat) : Int) := by
  simp only [Int.natCast_mul]; ac_rfl

private theorem int_mul_nat4_z (a z c d : Nat) :
    ((a * z * c * d : Nat) : Int) = (a : Int) * ((c * d : Nat) : Int) * (z : Int) := by
  simp only [Int.natCast_mul]; ac_rfl

private theorem int_wrap_add_z (xn xd z m c p : Int) :
    (xn * z * m + c * (xd * z)) * p = (xn * m + c * xd) * p * z := by
  simp only [Int.add_mul]; congr 1 <;> ac_rfl

private theorem selectRemReduce {α : Type} (isNaN isInf inBand keepsInput wraps : Bool)
    (x nan wrapped : α) (reduce : Id α)
    (hn : isNaN = false) (hi : isInf = false)
    (hout : inBand = false ∨ (keepsInput = false ∧ wraps = false)) :
    (Id.run do
      if isNaN then return x
      if isInf then return nan
      if inBand then
        if keepsInput then return x
        else if wraps then return wrapped
      reduce) = Id.run reduce := by
  rcases hout with h1 | ⟨h2, h3⟩
  · simp only [hn, hi, h1, Bool.false_eq_true, ite_false]
  · by_cases h1 : inBand = true
    · simp only [hn, hi, h1, h2, h3, Bool.false_eq_true, ite_false, ite_true]
    · have h1f : inBand = false := Bool.eq_false_iff.mpr h1
      simp only [hn, hi, h1f, Bool.false_eq_true, ite_false]

private theorem selectRemWrap' {α : Type} (isNaN isInf inBand keepsInput wraps : Bool)
    (x nan wrapped : α) (reduce : Id α)
    (hn : isNaN = false) (hi : isInf = false)
    (hb : inBand = true) (hk : keepsInput = false) (hw : wraps = true) :
    (Id.run do
      if isNaN then return x
      if isInf then return nan
      if inBand then
        if keepsInput then return x
        else if wraps then return wrapped
      reduce) = wrapped := by
  simp only [hn, hi, hb, hk, hw, Bool.false_eq_true, ite_false, ite_true, Id.run_pure]

private theorem idRun_dispatch {α β γ : Type} (p : α × β)
    (c1 c2 : α → Bool) (c3 : β → Bool) (a1 a2 a3 a4 a5 : β → γ) :
    Id.run (if c1 p.1 then
        if c2 p.1 then pure (a1 p.2)
        else if c3 p.2 then pure (a2 p.2)
        else pure (a3 p.2)
      else if c2 p.1 then pure (a4 p.2)
      else pure (a5 p.2)) =
    (let (n, y) := p
      if c1 n then
        if c2 n then a1 y
        else if c3 y then a2 y
        else a3 y
      else if c2 n then a4 y
      else a5 y) := by
  rcases p with ⟨n, y⟩
  dsimp only
  cases c1 n <;> cases c2 n <;> cases c3 y <;> rfl

theorem rem2piDown_reduce_eq (x : F64)
    (hn : isnan_IEEEFloat x = false) (hi : isinf_IEEEFloat x = false)
    (hout : lt_float x pi4o2.1 = false ∨
      (le_float (zero_float .f64) x = false ∧ lt_float (neg_float pi4o2.1) x = false)) :
    rem2piDown x =
      let (n, y) := remPio2Kernel x
      if (n.val % 2 == 0) then
        if ((band n (JInt.lit .i64 2)).val == 2) then
          add22condh y.hi y.lo pi2o2.1 pi2o2.2
        else if lt_float (T := .f64) (zero_float .f64) y.hi then
          add_float (T := .f64) y.hi y.lo
        else
          add22condh y.hi y.lo pi4o2.1 pi4o2.2
      else if ((band n (JInt.lit .i64 2)).val == 2) then
        add22condh y.hi y.lo pi3o2.1 pi3o2.2
      else
        add22condh y.hi y.lo pi1o2.1 pi1o2.2 := by
  unfold rem2piDown
  exact Eq.trans (selectRemReduce _ _ _ _ _ _ _ _ _ hn hi hout)
    (idRun_dispatch (remPio2Kernel x)
      (fun n => n.val % 2 == 0)
      (fun n => (band n (JInt.lit .i64 2)).val == 2)
      (fun y => lt_float (T := .f64) (zero_float .f64) y.hi)
      (fun y => add22condh y.hi y.lo pi2o2.1 pi2o2.2)
      (fun y => add_float (T := .f64) y.hi y.lo)
      (fun y => add22condh y.hi y.lo pi4o2.1 pi4o2.2)
      (fun y => add22condh y.hi y.lo pi3o2.1 pi3o2.2)
      (fun y => add22condh y.hi y.lo pi1o2.1 pi1o2.2))

theorem rem2piUp_reduce_eq (x : F64)
    (hn : isnan_IEEEFloat x = false) (hi : isinf_IEEEFloat x = false)
    (hout : lt_float (neg_float pi4o2.1) x = false ∨
      (le_float x (zero_float .f64) = false ∧ lt_float x pi4o2.1 = false)) :
    rem2piUp x =
      let (n, y) := remPio2Kernel x
      if (n.val % 2 == 0) then
        if ((band n (JInt.lit .i64 2)).val == 2) then
          add22condh y.hi y.lo (neg_float pi2o2.1) (neg_float pi2o2.2)
        else if lt_float (T := .f64) y.hi (zero_float .f64) then
          add_float (T := .f64) y.hi y.lo
        else
          add22condh y.hi y.lo (neg_float pi4o2.1) (neg_float pi4o2.2)
      else if ((band n (JInt.lit .i64 2)).val == 2) then
        add22condh y.hi y.lo (neg_float pi1o2.1) (neg_float pi1o2.2)
      else
        add22condh y.hi y.lo (neg_float pi3o2.1) (neg_float pi3o2.2) := by
  unfold rem2piUp
  exact Eq.trans (selectRemReduce _ _ _ _ _ _ _ _ _ hn hi hout)
    (idRun_dispatch (remPio2Kernel x)
      (fun n => n.val % 2 == 0)
      (fun n => (band n (JInt.lit .i64 2)).val == 2)
      (fun y => lt_float (T := .f64) y.hi (zero_float .f64))
      (fun y => add22condh y.hi y.lo (neg_float pi2o2.1) (neg_float pi2o2.2))
      (fun y => add_float (T := .f64) y.hi y.lo)
      (fun y => add22condh y.hi y.lo (neg_float pi4o2.1) (neg_float pi4o2.2))
      (fun y => add22condh y.hi y.lo (neg_float pi1o2.1) (neg_float pi1o2.2))
      (fun y => add22condh y.hi y.lo (neg_float pi3o2.1) (neg_float pi3o2.2)))

theorem mag_ge_of_not_lt_pi4o2 (x : F64) (hx : x.isfinite = true)
    (hlt_hif : lt_float x pi4o2.1 = false) :
    pi4o2.1.magnitude ≤ x.magnitude := by
  have hx_ge : 7074237752028440 * (x.toRat.2 : Int) ≤ x.toRat.1 * ((2 ^ 50 : Nat) : Int) := by
    by_cases h : 7074237752028440 * (x.toRat.2 : Int) ≤ x.toRat.1 * ((2 ^ 50 : Nat) : Int)
    · exact h
    · exfalso
      have hlt := (lt_rat_iff x pi4o2.1 hx pi4o2_props.1).mpr (by rw [pi4o2_props.2.2.1]; dsimp only; omega)
      rw [hlt] at hlt_hif; exact Bool.false_ne_true hlt_hif.symm
  by_cases h : pi4o2.1.magnitude ≤ x.magnitude
  · exact h
  · exfalso
    have hle := JuliaLean.Proofs.base.special.exp.RoundBound.magnitude_rat_le .f64 x pi4o2.1 hx pi4o2_props.1 (Nat.le_of_lt (Nat.not_le.mp h))
    rw [pi4o2_props.2.2.1] at hle; dsimp only at hle
    change x.toRat.1.natAbs * 2 ^ 50 ≤ 7074237752028440 * x.toRat.2 at hle
    have hdx := den_pos x hx
    have hx_pos : 0 < x.toRat.1 := by
      by_cases hp : 0 < x.toRat.1; · exact hp
      · exfalso; have := Int.mul_nonpos_of_nonpos_of_nonneg (show x.toRat.1 ≤ 0 by omega) (by decide : (0 : Int) ≤ ((2 ^ 50 : Nat) : Int)); omega
    have hI := Int.ofNat_le.mpr hle
    simp only [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hx_pos)] at hI
    have heq_f : Fl.eq x pi4o2.1 = true := by
      have hle1 := (le_rat_iff x pi4o2.1 hx pi4o2_props.1).mpr (by rw [pi4o2_props.2.2.1]; dsimp only; omega)
      change (Fl.lt x pi4o2.1 || Fl.eq x pi4o2.1) = true at hle1
      change Fl.lt x pi4o2.1 = false at hlt_hif
      rw [hlt_hif, Bool.false_or] at hle1; exact hle1
    have hmag_eq : x.magnitude = pi4o2.1.magnitude := by
      unfold Fl.eq at heq_f
      simp only [DivisionZero.finite_not_nan x hx, DivisionZero.finite_not_nan pi4o2.1 pi4o2_props.1,
        Bool.not_false, Bool.true_and] at heq_f
      have hnz : pi4o2.1.iszero = false := by decide
      simp only [hnz, Bool.and_false, Bool.or_false, beq_iff_eq] at heq_f
      unfold Fl.magnitude; rw [heq_f]
    omega

theorem mag_ge_of_not_gt_npi4o2 (x : F64) (hx : x.isfinite = true)
    (hgt_lof : lt_float (neg_float pi4o2.1) x = false) :
    pi4o2.1.magnitude ≤ x.magnitude := by
  have hnx : x.neg.isfinite = true := by rw [DivisionZero.neg_finite .f64]; exact hx
  have hxr := RemainderSigned.neg_toRat .f64 x hx
  have hlt_neg : lt_float x.neg pi4o2.1 = false := by
    cases hc : lt_float x.neg pi4o2.1
    · rfl
    · exfalso
      have h1 := (lt_rat_iff x.neg pi4o2.1 hnx pi4o2_props.1).mp hc
      rw [hxr, pi4o2_props.2.2.1] at h1; dsimp only at h1
      rw [Int.neg_mul] at h1
      have h2 := (lt_rat_iff (neg_float pi4o2.1) x npi4o2_props.1 hx).mpr
        (by rw [npi4o2_props.2.2.1]; dsimp only; omega)
      rw [h2] at hgt_lof; exact Bool.false_ne_true hgt_lof.symm
  have hmag_neg := mag_ge_of_not_lt_pi4o2 x.neg hnx hlt_neg
  have hm : x.neg.magnitude = x.magnitude := by
    rw [NaNEncoding.magnitude_parts, NaNEncoding.magnitude_parts,
      (DivisionZero.neg_fields .f64 x).1, (DivisionZero.neg_fields .f64 x).2.1]
  rw [hm] at hmag_neg
  exact hmag_neg

/-! ## Uniform-`F64` quadrant-0 helpers for `rem2piDown` and `rem2piUp` -/

private theorem quad0_down_pos (yh yl : F64)
    (hyhi : yh.isfinite = true) (hylo : yl.isfinite = true)
    (hsum_b : (yh.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (yh.toRat.2 : Int)).natAbs * 10000 ≤
      7856 * (yh.toRat.2 * yl.toRat.2))
    (hnn : 0 ≤ yh.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (yh.toRat.2 : Int)) :
    let res := add_float (T := .f64) yh yl
    res.isfinite = true ∧ le_float (zero_float .f64) res = true ∧ le_float res pi4o2.1 = true := by
  let S := yh.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (yh.toRat.2 : Int)
  let D := yh.toRat.2 * yl.toRat.2
  have hD : 0 < D := Nat.mul_pos (den_pos yh hyhi) (den_pos yl hylo)
  have hrr : add_float (T := .f64) yh yl = Fl.roundRat S D (yh.signbit && yl.signbit) := add_float_eq yh yl hyhi hylo
  have hcap : S.natAbs < D * 2 ^ 3 := by dsimp [S, D] at *; omega
  have hres_nn := round64_nonneg_of_nonneg S D (yh.signbit && yl.signbit) hD hnn
    (by have h3 : 2 ^ 3 ≤ 2 ^ 100 := (by decide); have := Nat.mul_le_mul_left D h3; omega)
  have hres_le := round64_le_of_rat_le S D (yh.signbit && yl.signbit) pi4o2.1
    hD pi4o2_props.1 pi4o2_props.2.2.2.2.2.1 (by rw [pi4o2_props.2.2.2.2.1]; decide)
    (by rw [pi4o2_props.2.2.2.2.1]; decide)
    (by rw [pi4o2_props.2.2.2.2.2.2.1]; simpa [show (-((-50 : Int) + 53)).toNat = 0 by decide,
      show ((-50 : Int) + 53).toNat = 3 by decide] using hcap)
    (by
      rw [pi4o2_props.2.2.1]; dsimp only
      have h1 : (S.natAbs : Int) * 10000 ≤ 7856 * (D : Int) := by
        have h := Int.ofNat_le.mpr hsum_b; rw [Int.natCast_mul, Int.natCast_mul] at h; exact h
      have h2 : S * 10000 ≤ 7856 * (D : Int) := by omega
      have hc : (7856 : Int) * ((2 ^ 50 : Nat) : Int) ≤ 7074237752028440 * 10000 := by decide
      have h3 := Int.mul_le_mul_of_nonneg_right h2 (by decide : (0 : Int) ≤ ((2 ^ 50 : Nat) : Int))
      have h4 := Int.mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg D)
      have s1 : S * 10000 * ((2 ^ 50 : Nat) : Int) = S * ((2 ^ 50 : Nat) : Int) * 10000 := by ac_rfl
      have s2 : 7856 * (D : Int) * ((2 ^ 50 : Nat) : Int) = (D : Int) * (7856 * ((2 ^ 50 : Nat) : Int)) := by ac_rfl
      have s3 : (D : Int) * (7074237752028440 * 10000) = 7074237752028440 * (D : Int) * 10000 := by ac_rfl
      rw [s1, s2] at h3; rw [s3] at h4
      exact (Int.mul_le_mul_right (by decide : (0 : Int) < 10000)).mp (Int.le_trans h3 h4))
  dsimp only; rw [← hrr] at hres_nn hres_le
  exact ⟨hres_nn.1, (zero_le_iff _ hres_nn.1).mpr hres_nn.2, (le_rat_iff _ pi4o2.1 hres_nn.1 pi4o2_props.1).mpr hres_le.2⟩

private theorem quad0_down_nonpos (yh yl : F64)
    (hyhi : yh.isfinite = true) (hylo : yl.isfinite = true)
    (hsum_b : (yh.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (yh.toRat.2 : Int)).natAbs * 10000 ≤
      7856 * (yh.toRat.2 * yl.toRat.2))
    (hlo36 : yl.toRat.1.natAbs * 2 ^ 36 < yl.toRat.2)
    (hmag1 : yh.magnitude < pi1o2.1.magnitude)
    (hnp : yh.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (yh.toRat.2 : Int) ≤ 0) :
    let res := add22condh yh yl pi4o2.1 pi4o2.2
    res.isfinite = true ∧ le_float (zero_float .f64) res = true ∧ le_float res pi4o2.1 = true := by
  apply add22condh_in_down_range yh yl pi4o2.1 pi4o2.2 hyhi hylo pi4o2_props.1 pi4o2_props.2.1
    (by rw [pi4o2_props.2.2.2.2.1]; decide) (by rw [pi4o2_props.2.2.2.2.1]; decide)
    (Nat.lt_of_lt_of_le hmag1 (by rw [pi1o2_props.2.2.2.2.2.2, pi4o2_props.2.2.2.2.2.2.2]; decide))
    hlo36 (by rw [pi4o2_props.2.2.2.1]; decide)
  · rw [pi4o2_props.2.2.1, pi4o2_props.2.2.2.1]; dsimp only
    let S : Int := yh.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (yh.toRat.2 : Int)
    let D : Int := ((yh.toRat.2 * yl.toRat.2 : Nat) : Int)
    let M : Int := ((2 ^ 50 * 2 ^ 104 : Nat) : Int)
    let C : Int := 7074237752028440 * ((2 ^ 104 : Nat) : Int) + 4967757600021511 * ((2 ^ 50 : Nat) : Int)
    have hd_pos : (0 : Int) < D := Int.natCast_pos.mpr (Nat.mul_pos (den_pos yh hyhi) (den_pos yl hylo))
    have hsumI : (S.natAbs : Int) * 10000 ≤ 7856 * D := by
      have h := Int.ofNat_le.mpr hsum_b
      rw [Int.natCast_mul, Int.natCast_mul] at h
      exact h
    have hy_lo : -7856 * D ≤ S * 10000 := by omega
    have h1 := Int.mul_le_mul_of_nonneg_right hy_lo (by decide : (0 : Int) ≤ M)
    have hc : M ≤ 10000 * C - 7856 * M := by decide
    have h2 := Int.mul_le_mul_of_nonneg_left hc (Int.le_of_lt hd_pos)
    have htot : D * M ≤ (S * M + C * D) * 10000 := by
      rw [Int.add_mul]
      have a1 : S * 10000 * M = S * M * 10000 := by ac_rfl
      have a2 := int_mul_sub_10000 D C M
      have a3 : -7856 * D * M = -(7856 * D * M) := by rw [Int.neg_mul, Int.neg_mul]
      rw [a1, a3] at h1; rw [a2] at h2; omega
    have hmul := Int.mul_le_mul_of_nonneg_right htot (by decide : (0 : Int) ≤ ((2 ^ 80 : Nat) : Int))
    have hstep : (D * M) * 10000 ≤ (D * M) * ((2 ^ 80 : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_left (by decide) (Int.mul_nonneg (Int.le_of_lt hd_pos) (by decide))
    have hL : (S * M + C * D) * 10000 * ((2 ^ 80 : Nat) : Int) = (S * M + C * D) * ((2 ^ 80 : Nat) : Int) * 10000 := by ac_rfl
    rw [hL] at hmul
    have hres := (Int.mul_le_mul_right (by decide : (0 : Int) < 10000)).mp (Int.le_trans hstep hmul)
    rw [int_mul_nat4 yh.toRat.2 yl.toRat.2 (2 ^ 50) (2 ^ 104)]; exact hres
  · rw [pi4o2_props.2.2.1, pi4o2_props.2.2.2.1]; dsimp only
    let S : Int := yh.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (yh.toRat.2 : Int)
    let D : Int := ((yh.toRat.2 * yl.toRat.2 : Nat) : Int)
    let M : Int := ((2 ^ 50 * 2 ^ 104 : Nat) : Int)
    let C : Int := 7074237752028440 * ((2 ^ 104 : Nat) : Int) + 4967757600021511 * ((2 ^ 50 : Nat) : Int)
    have hnp1 : S * M * ((2 ^ 104 : Nat) : Int) ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg (Int.mul_nonpos_of_nonpos_of_nonneg hnp (by decide)) (by decide)
    have hc : C * ((2 ^ 104 : Nat) : Int) = ((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * M := by decide
    have heq : C * D * ((2 ^ 104 : Nat) : Int) =
        ((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * (D * M) := by
      calc
        C * D * ((2 ^ 104 : Nat) : Int) = (C * ((2 ^ 104 : Nat) : Int)) * D := by ac_rfl
        _ = (((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * M) * D := by rw [hc]
        _ = _ := by ac_rfl
    rw [int_mul_nat4 yh.toRat.2 yl.toRat.2 (2 ^ 50) (2 ^ 104)]
    change (S * M + C * D) * ((2 ^ 104 : Nat) : Int) ≤ _
    rw [Int.add_mul, heq]; omega

private theorem quad0_up_neg (yh yl : F64)
    (hyhi : yh.isfinite = true) (hylo : yl.isfinite = true)
    (hsum_b : (yh.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (yh.toRat.2 : Int)).natAbs * 10000 ≤
      7856 * (yh.toRat.2 * yl.toRat.2))
    (hnp : yh.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (yh.toRat.2 : Int) ≤ 0) :
    let res := add_float (T := .f64) yh yl
    res.isfinite = true ∧ le_float (Fl.ofBits 0xc01921fb54442d18) res = true ∧ le_float res (zero_float .f64) = true := by
  let S := yh.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (yh.toRat.2 : Int)
  let D := yh.toRat.2 * yl.toRat.2
  have hD : 0 < D := Nat.mul_pos (den_pos yh hyhi) (den_pos yl hylo)
  have hrr : add_float (T := .f64) yh yl = Fl.roundRat S D (yh.signbit && yl.signbit) := add_float_eq yh yl hyhi hylo
  have hcap : S.natAbs < D * 2 ^ 3 := by dsimp [S, D] at *; omega
  have hres_np := round64_nonpos_of_nonpos S D (yh.signbit && yl.signbit) hD hnp
    (by have h3 : 2 ^ 3 ≤ 2 ^ 100 := (by decide); have := Nat.mul_le_mul_left D h3; omega)
  let nb := neg_float pi4o2.1
  have hres_ge := round64_ge_of_rat_ge S D (yh.signbit && yl.signbit) nb
    hD npi4o2_props.1 npi4o2_props.2.2.2.2.2.1 (by rw [npi4o2_props.2.2.2.2.1]; decide)
    (by rw [npi4o2_props.2.2.2.2.1]; decide)
    (by dsimp [nb]; rw [npi4o2_props.2.2.2.2.2.2.1]; simpa [show (-((-50 : Int) + 53)).toNat = 0 by decide,
      show ((-50 : Int) + 53).toNat = 3 by decide] using hcap)
    (by
      dsimp [nb]; rw [npi4o2_props.2.2.1]; dsimp only
      have h1 : (S.natAbs : Int) * 10000 ≤ 7856 * (D : Int) := by
        have h := Int.ofNat_le.mpr hsum_b; rw [Int.natCast_mul, Int.natCast_mul] at h; exact h
      have h2 : -7856 * (D : Int) ≤ S * 10000 := by omega
      have hc : -7074237752028440 * 10000 ≤ (-7856 : Int) * ((2 ^ 50 : Nat) : Int) := by decide
      have h3 := Int.mul_le_mul_of_nonneg_right h2 (by decide : (0 : Int) ≤ ((2 ^ 50 : Nat) : Int))
      have h4 := Int.mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg D)
      have s1 : S * 10000 * ((2 ^ 50 : Nat) : Int) = S * ((2 ^ 50 : Nat) : Int) * 10000 := by ac_rfl
      have s2 : -7856 * (D : Int) * ((2 ^ 50 : Nat) : Int) = (D : Int) * (-7856 * ((2 ^ 50 : Nat) : Int)) := by ac_rfl
      have s3 : (D : Int) * (-7074237752028440 * 10000) = -7074237752028440 * (D : Int) * 10000 := by ac_rfl
      rw [s1, s2] at h3; rw [s3] at h4
      exact (Int.mul_le_mul_right (by decide : (0 : Int) < 10000)).mp (Int.le_trans h4 h3))
  dsimp only; rw [← hrr] at hres_np hres_ge
  refine ⟨hres_np.1, ?_, (le_zero_iff _ hres_np.1).mpr hres_np.2⟩
  rw [← npi4o2_props.2.2.2.2.2.2.2.2]
  exact (le_rat_iff nb _ npi4o2_props.1 hres_np.1).mpr hres_ge.2

private theorem quad0_up_nonneg (yh yl : F64)
    (hyhi : yh.isfinite = true) (hylo : yl.isfinite = true)
    (hsum_b : (yh.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (yh.toRat.2 : Int)).natAbs * 10000 ≤
      7856 * (yh.toRat.2 * yl.toRat.2))
    (hlo36 : yl.toRat.1.natAbs * 2 ^ 36 < yl.toRat.2)
    (hmag1 : yh.magnitude < pi1o2.1.magnitude)
    (hnn : 0 ≤ yh.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (yh.toRat.2 : Int)) :
    let res := add22condh yh yl (neg_float pi4o2.1) (neg_float pi4o2.2)
    res.isfinite = true ∧ le_float (Fl.ofBits 0xc01921fb54442d18) res = true ∧ le_float res (zero_float .f64) = true := by
  apply add22condh_in_up_range yh yl (neg_float pi4o2.1) (neg_float pi4o2.2)
    hyhi hylo npi4o2_props.1 npi4o2_props.2.1
    (by rw [npi4o2_props.2.2.2.2.1]; decide) (by rw [npi4o2_props.2.2.2.2.1]; decide)
    (Nat.lt_of_lt_of_le hmag1 (by rw [pi1o2_props.2.2.2.2.2.2, npi4o2_props.2.2.2.2.2.2.2.1]; decide))
    hlo36 (by rw [npi4o2_props.2.2.2.1]; decide)
  · rw [npi4o2_props.2.2.1, npi4o2_props.2.2.2.1]; dsimp only
    let S : Int := yh.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (yh.toRat.2 : Int)
    let D : Int := ((yh.toRat.2 * yl.toRat.2 : Nat) : Int)
    let M : Int := ((2 ^ 50 * 2 ^ 104 : Nat) : Int)
    let C : Int := -7074237752028440 * ((2 ^ 104 : Nat) : Int) + -4967757600021511 * ((2 ^ 50 : Nat) : Int)
    have hd_pos : (0 : Int) < D := Int.natCast_pos.mpr (Nat.mul_pos (den_pos yh hyhi) (den_pos yl hylo))
    have hsumI : (S.natAbs : Int) * 10000 ≤ 7856 * D := by
      have h := Int.ofNat_le.mpr hsum_b
      rw [Int.natCast_mul, Int.natCast_mul] at h
      exact h
    have hy_hi : S * 10000 ≤ 7856 * D := by omega
    have h1 := Int.mul_le_mul_of_nonneg_right hy_hi (by decide : (0 : Int) ≤ M)
    have hc : 10000 * C + 7856 * M ≤ -M := by decide
    have h2 := Int.mul_le_mul_of_nonneg_left hc (Int.le_of_lt hd_pos)
    have htot : (S * M + C * D) * 10000 ≤ -(D * M) := by
      rw [Int.add_mul]
      have a1 : S * 10000 * M = S * M * 10000 := by ac_rfl
      have a2 := int_mul_add_10000 D C M
      rw [a1] at h1; rw [a2, Int.mul_neg] at h2; omega
    have hmul := Int.mul_le_mul_of_nonneg_right htot (by decide : (0 : Int) ≤ ((2 ^ 80 : Nat) : Int))
    have hDM_nn : 0 ≤ D * M := Int.mul_nonneg (Int.le_of_lt hd_pos) (by decide : (0 : Int) ≤ M)
    have hstep : -(D * M) * ((2 ^ 80 : Nat) : Int) ≤ -(D * M) * 10000 := by
      have := Int.mul_le_mul_of_nonneg_left (by decide : (10000 : Int) ≤ ((2 ^ 80 : Nat) : Int)) hDM_nn
      simp only [Int.neg_mul]; omega
    have hL : (S * M + C * D) * 10000 * ((2 ^ 80 : Nat) : Int) = (S * M + C * D) * ((2 ^ 80 : Nat) : Int) * 10000 := by ac_rfl
    rw [hL] at hmul
    have hres := (Int.mul_le_mul_right (by decide : (0 : Int) < 10000)).mp (Int.le_trans hmul hstep)
    rw [int_mul_nat4 yh.toRat.2 yl.toRat.2 (2 ^ 50) (2 ^ 104)]; exact hres
  · rw [npi4o2_props.2.2.1, npi4o2_props.2.2.2.1]; dsimp only
    let S : Int := yh.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (yh.toRat.2 : Int)
    let D : Int := ((yh.toRat.2 * yl.toRat.2 : Nat) : Int)
    let M : Int := ((2 ^ 50 * 2 ^ 104 : Nat) : Int)
    let C : Int := -7074237752028440 * ((2 ^ 104 : Nat) : Int) + -4967757600021511 * ((2 ^ 50 : Nat) : Int)
    have hnn1 : 0 ≤ S * M * ((2 ^ 104 : Nat) : Int) :=
      Int.mul_nonneg (Int.mul_nonneg hnn (by decide)) (by decide)
    have hc : C * ((2 ^ 104 : Nat) : Int) = -((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * M := by decide
    have heq : C * D * ((2 ^ 104 : Nat) : Int) =
        -((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * (D * M) := by
      calc
        C * D * ((2 ^ 104 : Nat) : Int) = (C * ((2 ^ 104 : Nat) : Int)) * D := by ac_rfl
        _ = (-((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * M) * D := by rw [hc]
        _ = _ := by ac_rfl
    rw [int_mul_nat4 yh.toRat.2 yl.toRat.2 (2 ^ 50) (2 ^ 104)]
    change _ ≤ (S * M + C * D) * ((2 ^ 104 : Nat) : Int)
    rw [Int.add_mul, heq]; omega

/-! ## Complete finite range theorems for `rem2piDown` and `rem2piUp` -/

private theorem rem2piDown_reduce_range (x : F64) (hx : x.isfinite = true)
    (hmag : pi4o2.1.magnitude ≤ x.magnitude) :
    let (n, y) := remPio2Kernel x
    let res :=
      if (n.val % 2 == 0) then
        if ((band n (JInt.lit .i64 2)).val == 2) then
          add22condh y.hi y.lo pi2o2.1 pi2o2.2
        else if lt_float (T := .f64) (zero_float .f64) y.hi then
          add_float (T := .f64) y.hi y.lo
        else
          add22condh y.hi y.lo pi4o2.1 pi4o2.2
      else if ((band n (JInt.lit .i64 2)).val == 2) then
        add22condh y.hi y.lo pi3o2.1 pi3o2.2
      else
        add22condh y.hi y.lo pi1o2.1 pi1o2.2
    res.isfinite = true ∧ le_float (zero_float .f64) res = true ∧ le_float res pi4o2.1 = true := by
  have hkr := remPio2Kernel_range x hx hmag
  generalize hkp : remPio2Kernel x = p at hkr ⊢
  rcases p with ⟨n, y⟩
  dsimp only at hkr ⊢
  obtain ⟨hyhi, hylo, h7855, hyz, hyrat⟩ := hkr
  split
  · split
    · exact add22_const_down y pi2o2.1 pi2o2.2 7074237752028440 4967757600021511 (2 ^ 51) (2 ^ 105)
        hyhi hylo pi2o2_props.1 pi2o2_props.2.1 (by rw [pi2o2_props.2.2.2.2.1]; decide)
        (by rw [pi2o2_props.2.2.2.2.1]; decide)
        (by rw [pi1o2_props.2.2.2.2.2.2, pi2o2_props.2.2.2.2.2.2]; decide)
        pi2o2_props.2.2.1 pi2o2_props.2.2.2.1 h7855 hyrat (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · split
      · rename_i _h_ev _h_b2 hgt0
        have hyhi_pos : 0 < y.hi.toRat.1 := (zero_lt_iff y.hi hyhi).mp hgt0
        have hyb := y_sum_bound y hyhi hylo h7855 hyrat
        have hnn := y_sum_nonneg y hyhi hylo hyz hyrat (Int.le_of_lt hyhi_pos)
        exact quad0_down_pos y.hi y.lo hyhi hylo hyb.1 hnn
      · rename_i _h_ev _h_b2 hgt0
        have hyhi_np : y.hi.toRat.1 ≤ 0 := by
          by_cases h : y.hi.toRat.1 ≤ 0; · exact h
          · exfalso; exact hgt0 ((zero_lt_iff y.hi hyhi).mpr (Int.lt_of_not_ge h))
        have hyb := y_sum_bound y hyhi hylo h7855 hyrat
        have hnp := y_sum_nonpos y hyhi hylo hyz hyrat hyhi_np
        exact quad0_down_nonpos y.hi y.lo hyhi hylo hyb.1 hyb.2.1 hyb.2.2 hnp
  · split
    · exact add22_const_down y pi3o2.1 pi3o2.2 5305678314021330 7451636400032266 (2 ^ 50) (2 ^ 105)
        hyhi hylo pi3o2_props.1 pi3o2_props.2.1 (by rw [pi3o2_props.2.2.2.2.1]; decide)
        (by rw [pi3o2_props.2.2.2.2.1]; decide)
        (by rw [pi1o2_props.2.2.2.2.2.2, pi3o2_props.2.2.2.2.2.2]; decide)
        pi3o2_props.2.2.1 pi3o2_props.2.2.2.1 h7855 hyrat (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · exact add22_const_down y pi1o2.1 pi1o2.2 7074237752028440 4967757600021511 (2 ^ 52) (2 ^ 106)
        hyhi hylo pi1o2_props.1 pi1o2_props.2.1 (by rw [pi1o2_props.2.2.2.2.1]; decide)
        (by rw [pi1o2_props.2.2.2.2.1]; decide) (Nat.le_refl _)
        pi1o2_props.2.2.1 pi1o2_props.2.2.2.1 h7855 hyrat (by decide) (by decide) (by decide)
        (by decide) (by decide)

theorem rem2piDown_range_finite (x : F64) (hx : x.isfinite = true) :
    let y := rem2piDown x
    y.isfinite = true ∧
      le_float (zero_float .f64) y = true ∧
      le_float y pi4o2.1 = true := by
  have hnan : isnan_IEEEFloat x = false := by
    unfold isnan_IEEEFloat isnan_AbstractFloat eq_IEEEFloat eq_float jlEqFloat Fl.eq
    simp only [DivisionZero.finite_not_nan x hx, beq_self_eq_true, Bool.true_or, Bool.and_self, Bool.not_false, Bool.not_true]
  have hinf : isinf_IEEEFloat x = false := RemainderSigned.source_isinf_finite .f64 x hx
  dsimp only
  by_cases hlt_hi : lt_float x pi4o2.1 = true
  · by_cases hge0 : le_float (zero_float .f64) x = true
    · have hy : rem2piDown x = x := by
        unfold rem2piDown
        simp only [hnan, hinf, hlt_hi, hge0, Bool.false_eq_true, ite_false, ite_true, Id.run_pure]
      rw [hy]
      refine ⟨hx, hge0, ?_⟩
      change (Fl.lt x pi4o2.1 || Fl.eq x pi4o2.1) = true
      change Fl.lt x pi4o2.1 = true at hlt_hi
      rw [hlt_hi, Bool.true_or]
    · have hge0f : le_float (zero_float .f64) x = false := Bool.eq_false_iff.mpr hge0
      by_cases hgt_lo : lt_float (neg_float pi4o2.1) x = true
      · have hy : rem2piDown x = add22condh x (zero_float .f64) pi4o2.1 pi4o2.2 := by
          unfold rem2piDown
          exact selectRemWrap' _ _ _ _ _ _ _ _ _ hnan hinf hlt_hi hge0f hgt_lo
        rw [hy]
        have hx_neg : x.toRat.1 < 0 := by
          by_cases hnn : 0 ≤ x.toRat.1
          · exfalso; have hle := (zero_le_iff x hx).mpr hnn; rw [hle] at hge0f; exact Bool.false_ne_true hge0f.symm
          · omega
        have hx_gt : -7074237752028440 * (x.toRat.2 : Int) < x.toRat.1 * ((2 ^ 50 : Nat) : Int) := by
          have h := (lt_rat_iff (neg_float pi4o2.1) x npi4o2_props.1 hx).mp hgt_lo
          rw [npi4o2_props.2.2.1] at h; exact h
        have hx_mag : x.magnitude < pi4o2.1.magnitude := by
          by_cases h : x.magnitude < pi4o2.1.magnitude; · exact h
          · exfalso
            have hle := JuliaLean.Proofs.base.special.exp.RoundBound.magnitude_rat_le .f64 pi4o2.1 x pi4o2_props.1 hx (Nat.not_lt.mp h)
            rw [pi4o2_props.2.2.1] at hle; dsimp only at hle
            change 7074237752028440 * x.toRat.2 ≤ x.toRat.1.natAbs * 2 ^ 50 at hle
            have hI := Int.ofNat_le.mpr hle
            simp only [Int.natCast_mul, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hx_neg)] at hI
            rw [Int.neg_mul] at hI; omega
        apply add22condh_in_down_range x (zero_float .f64) pi4o2.1 pi4o2.2
          hx zero_props.1 pi4o2_props.1 pi4o2_props.2.1 (by rw [pi4o2_props.2.2.2.2.1]; decide)
          (by rw [pi4o2_props.2.2.2.2.1]; decide) hx_mag (by rw [zero_props.2.1]; simpa using zero_props.2.2)
          (by rw [pi4o2_props.2.2.2.1]; decide)
        · rw [zero_props.2.1, pi4o2_props.2.2.1, pi4o2_props.2.2.2.1]; dsimp only
          simp only [Int.zero_mul, Int.add_zero]
          let P50 : Int := ((2 ^ 50 : Nat) : Int)
          let P104 : Int := ((2 ^ 104 : Nat) : Int)
          let P80 : Int := ((2 ^ 80 : Nat) : Int)
          let M : Int := ((2 ^ 50 * 2 ^ 104 : Nat) : Int)
          let C : Int := 7074237752028440 * P104 + 4967757600021511 * P50
          have h1 : 0 < x.toRat.1 * P50 + 7074237752028440 * (x.toRat.2 : Int) := by omega
          have hM : M = P50 * P104 := by decide
          have hsum : x.toRat.1 * (P50 * P104) + C * (x.toRat.2 : Int) =
              (x.toRat.1 * P50 + 7074237752028440 * (x.toRat.2 : Int)) * P104 + 4967757600021511 * P50 * (x.toRat.2 : Int) := by
            dsimp [C]; rw [Int.add_mul, Int.add_mul]
            have s1 : x.toRat.1 * (P50 * P104) = x.toRat.1 * P50 * P104 := by ac_rfl
            have s2 : 7074237752028440 * P104 * (x.toRat.2 : Int) = 7074237752028440 * (x.toRat.2 : Int) * P104 := by ac_rfl
            rw [s1, s2]; omega
          have hpos2 : (0 : Int) ≤ (x.toRat.1 * P50 + 7074237752028440 * (x.toRat.2 : Int)) * P104 * P80 :=
            Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt h1) (by decide)) (by decide)
          have hc : P50 * P104 ≤ 4967757600021511 * P50 * P80 := by decide
          have h2 := Int.mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg x.toRat.2)
          have hB : (x.toRat.2 : Int) * (4967757600021511 * P50 * P80) = 4967757600021511 * P50 * (x.toRat.2 : Int) * P80 := by ac_rfl
          have hcore : (x.toRat.2 : Int) * M ≤ (x.toRat.1 * M + C * (x.toRat.2 : Int)) * P80 := by
            rw [hM, hsum, Int.add_mul]; rw [hB] at h2; omega
          have hmul := Int.mul_le_mul_of_nonneg_right hcore (Int.natCast_nonneg (zero_float .f64).toRat.2)
          rw [int_mul_nat4_z x.toRat.2 (zero_float .f64).toRat.2 (2 ^ 50) (2 ^ 104),
            Int.natCast_mul x.toRat.2 (zero_float .f64).toRat.2]
          rw [int_wrap_add_z x.toRat.1 (x.toRat.2 : Int) ((zero_float .f64).toRat.2 : Int) M C P80]
          exact hmul
        · rw [zero_props.2.1, pi4o2_props.2.2.1, pi4o2_props.2.2.2.1]; dsimp only
          simp only [Int.zero_mul, Int.add_zero]
          let M : Int := ((2 ^ 50 * 2 ^ 104 : Nat) : Int)
          let C : Int := 7074237752028440 * ((2 ^ 104 : Nat) : Int) + 4967757600021511 * ((2 ^ 50 : Nat) : Int)
          have hneg1 : x.toRat.1 * M * ((2 ^ 104 : Nat) : Int) ≤ 0 :=
            Int.mul_nonpos_of_nonpos_of_nonneg (Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt hx_neg) (by decide)) (by decide)
          have hc : C * ((2 ^ 104 : Nat) : Int) = ((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * M := by decide
          have heq : C * (x.toRat.2 : Int) * ((2 ^ 104 : Nat) : Int) =
              ((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * ((x.toRat.2 : Int) * M) := by
            calc
              C * (x.toRat.2 : Int) * ((2 ^ 104 : Nat) : Int) = (C * ((2 ^ 104 : Nat) : Int)) * (x.toRat.2 : Int) := by ac_rfl
              _ = (((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * M) * (x.toRat.2 : Int) := by rw [hc]
              _ = _ := by ac_rfl
          have hcore : (x.toRat.1 * M + C * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) ≤
              ((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * ((x.toRat.2 : Int) * M) := by
            rw [Int.add_mul, heq]; omega
          have hmul := Int.mul_le_mul_of_nonneg_right hcore (Int.natCast_nonneg (zero_float .f64).toRat.2)
          rw [int_mul_nat4_z x.toRat.2 (zero_float .f64).toRat.2 (2 ^ 50) (2 ^ 104),
            Int.natCast_mul x.toRat.2 (zero_float .f64).toRat.2]
          rw [int_wrap_add_z x.toRat.1 (x.toRat.2 : Int) ((zero_float .f64).toRat.2 : Int) M C ((2 ^ 104 : Nat) : Int)]
          rw [← Int.mul_assoc]
          exact hmul
      · have hgt_lof : lt_float (neg_float pi4o2.1) x = false := Bool.eq_false_iff.mpr hgt_lo
        rw [rem2piDown_reduce_eq x hnan hinf (Or.inr ⟨hge0f, hgt_lof⟩)]
        exact rem2piDown_reduce_range x hx (mag_ge_of_not_gt_npi4o2 x hx hgt_lof)
  · have hlt_hif : lt_float x pi4o2.1 = false := Bool.eq_false_iff.mpr hlt_hi
    rw [rem2piDown_reduce_eq x hnan hinf (Or.inl hlt_hif)]
    exact rem2piDown_reduce_range x hx (mag_ge_of_not_lt_pi4o2 x hx hlt_hif)

private theorem rem2piUp_reduce_range (x : F64) (hx : x.isfinite = true)
    (hmag : pi4o2.1.magnitude ≤ x.magnitude) :
    let (n, y) := remPio2Kernel x
    let res :=
      if (n.val % 2 == 0) then
        if ((band n (JInt.lit .i64 2)).val == 2) then
          add22condh y.hi y.lo (neg_float pi2o2.1) (neg_float pi2o2.2)
        else if lt_float (T := .f64) y.hi (zero_float .f64) then
          add_float (T := .f64) y.hi y.lo
        else
          add22condh y.hi y.lo (neg_float pi4o2.1) (neg_float pi4o2.2)
      else if ((band n (JInt.lit .i64 2)).val == 2) then
        add22condh y.hi y.lo (neg_float pi1o2.1) (neg_float pi1o2.2)
      else
        add22condh y.hi y.lo (neg_float pi3o2.1) (neg_float pi3o2.2)
    res.isfinite = true ∧ le_float (Fl.ofBits 0xc01921fb54442d18) res = true ∧
      le_float res (zero_float .f64) = true := by
  have hkr := remPio2Kernel_range x hx hmag
  generalize hkp : remPio2Kernel x = p at hkr ⊢
  rcases p with ⟨n, y⟩
  dsimp only at hkr ⊢
  obtain ⟨hyhi, hylo, h7855, hyz, hyrat⟩ := hkr
  split
  · split
    · exact add22_const_up y (neg_float pi2o2.1) (neg_float pi2o2.2) (-7074237752028440) (-4967757600021511) (2 ^ 51) (2 ^ 105)
        hyhi hylo npi2o2_props.1 npi2o2_props.2.1 (by rw [npi2o2_props.2.2.2.2.1]; decide)
        (by rw [npi2o2_props.2.2.2.2.1]; decide)
        (by rw [pi1o2_props.2.2.2.2.2.2, npi2o2_props.2.2.2.2.2.2]; decide)
        npi2o2_props.2.2.1 npi2o2_props.2.2.2.1 h7855 hyrat (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · split
      · rename_i _h_ev _h_b2 hlt0
        have hyhi_neg : y.hi.toRat.1 < 0 := (lt_zero_iff y.hi hyhi).mp hlt0
        have hyb := y_sum_bound y hyhi hylo h7855 hyrat
        have hnp := y_sum_nonpos y hyhi hylo hyz hyrat (Int.le_of_lt hyhi_neg)
        exact quad0_up_neg y.hi y.lo hyhi hylo hyb.1 hnp
      · rename_i _h_ev _h_b2 hlt0
        have hyhi_nn : 0 ≤ y.hi.toRat.1 := by
          by_cases h : 0 ≤ y.hi.toRat.1; · exact h
          · exfalso; exact hlt0 ((lt_zero_iff y.hi hyhi).mpr (Int.lt_of_not_ge h))
        have hyb := y_sum_bound y hyhi hylo h7855 hyrat
        have hnn := y_sum_nonneg y hyhi hylo hyz hyrat hyhi_nn
        exact quad0_up_nonneg y.hi y.lo hyhi hylo hyb.1 hyb.2.1 hyb.2.2 hnn
  · split
    · exact add22_const_up y (neg_float pi1o2.1) (neg_float pi1o2.2) (-7074237752028440) (-4967757600021511) (2 ^ 52) (2 ^ 106)
        hyhi hylo npi1o2_props.1 npi1o2_props.2.1 (by rw [npi1o2_props.2.2.2.2.1]; decide)
        (by rw [npi1o2_props.2.2.2.2.1]; decide)
        (by rw [pi1o2_props.2.2.2.2.2.2, npi1o2_props.2.2.2.2.2.2]; decide)
        npi1o2_props.2.2.1 npi1o2_props.2.2.2.1 h7855 hyrat (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · exact add22_const_up y (neg_float pi3o2.1) (neg_float pi3o2.2) (-5305678314021330) (-7451636400032266) (2 ^ 50) (2 ^ 105)
        hyhi hylo npi3o2_props.1 npi3o2_props.2.1 (by rw [npi3o2_props.2.2.2.2.1]; decide)
        (by rw [npi3o2_props.2.2.2.2.1]; decide)
        (by rw [pi1o2_props.2.2.2.2.2.2, npi3o2_props.2.2.2.2.2.2]; decide)
        npi3o2_props.2.2.1 npi3o2_props.2.2.2.1 h7855 hyrat (by decide) (by decide) (by decide)
        (by decide) (by decide)

theorem rem2piUp_range_finite (x : F64) (hx : x.isfinite = true) :
    let y := rem2piUp x
    y.isfinite = true ∧
      le_float (Fl.ofBits 0xc01921fb54442d18) y = true ∧
      le_float y (zero_float .f64) = true := by
  have hnan : isnan_IEEEFloat x = false := by
    unfold isnan_IEEEFloat isnan_AbstractFloat eq_IEEEFloat eq_float jlEqFloat Fl.eq
    simp only [DivisionZero.finite_not_nan x hx, beq_self_eq_true, Bool.true_or, Bool.and_self, Bool.not_false, Bool.not_true]
  have hinf : isinf_IEEEFloat x = false := RemainderSigned.source_isinf_finite .f64 x hx
  dsimp only
  by_cases hgt_lo : lt_float (neg_float pi4o2.1) x = true
  · by_cases hle0 : le_float x (zero_float .f64) = true
    · have hy : rem2piUp x = x := by
        unfold rem2piUp
        simp only [hnan, hinf, hgt_lo, hle0, Bool.false_eq_true, ite_false, ite_true, Id.run_pure]
      rw [hy]
      refine ⟨hx, ?_, hle0⟩
      rw [← npi4o2_props.2.2.2.2.2.2.2.2]
      change (Fl.lt (neg_float pi4o2.1) x || Fl.eq (neg_float pi4o2.1) x) = true
      change Fl.lt (neg_float pi4o2.1) x = true at hgt_lo
      rw [hgt_lo, Bool.true_or]
    · have hle0f : le_float x (zero_float .f64) = false := Bool.eq_false_iff.mpr hle0
      by_cases hlt_hi : lt_float x pi4o2.1 = true
      · have hy : rem2piUp x = add22condh x (zero_float .f64) (neg_float pi4o2.1) (neg_float pi4o2.2) := by
          unfold rem2piUp
          exact selectRemWrap' _ _ _ _ _ _ _ _ _ hnan hinf hgt_lo hle0f hlt_hi
        rw [hy]
        have hx_pos : 0 < x.toRat.1 := by
          by_cases hnp : x.toRat.1 ≤ 0
          · exfalso; have hle := (le_zero_iff x hx).mpr hnp; rw [hle] at hle0f; exact Bool.false_ne_true hle0f.symm
          · omega
        have hx_lt : x.toRat.1 * ((2 ^ 50 : Nat) : Int) < 7074237752028440 * (x.toRat.2 : Int) := by
          have h := (lt_rat_iff x pi4o2.1 hx pi4o2_props.1).mp hlt_hi
          rw [pi4o2_props.2.2.1] at h; exact h
        have hx_mag : x.magnitude < (neg_float pi4o2.1).magnitude := by
          rw [npi4o2_props.2.2.2.2.2.2.2.1, ← pi4o2_props.2.2.2.2.2.2.2]
          by_cases h : x.magnitude < pi4o2.1.magnitude; · exact h
          · exfalso
            have hle := JuliaLean.Proofs.base.special.exp.RoundBound.magnitude_rat_le .f64 pi4o2.1 x pi4o2_props.1 hx (Nat.not_lt.mp h)
            rw [pi4o2_props.2.2.1] at hle; dsimp only at hle
            change 7074237752028440 * x.toRat.2 ≤ x.toRat.1.natAbs * 2 ^ 50 at hle
            have hI := Int.ofNat_le.mpr hle
            simp only [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hx_pos)] at hI; omega
        apply add22condh_in_up_range x (zero_float .f64) (neg_float pi4o2.1) (neg_float pi4o2.2)
          hx zero_props.1 npi4o2_props.1 npi4o2_props.2.1 (by rw [npi4o2_props.2.2.2.2.1]; decide)
          (by rw [npi4o2_props.2.2.2.2.1]; decide) hx_mag (by rw [zero_props.2.1]; simpa using zero_props.2.2)
          (by rw [npi4o2_props.2.2.2.1]; decide)
        · rw [zero_props.2.1, npi4o2_props.2.2.1, npi4o2_props.2.2.2.1]; dsimp only
          simp only [Int.zero_mul, Int.add_zero]
          let P50 : Int := ((2 ^ 50 : Nat) : Int)
          let P104 : Int := ((2 ^ 104 : Nat) : Int)
          let P80 : Int := ((2 ^ 80 : Nat) : Int)
          let M : Int := ((2 ^ 50 * 2 ^ 104 : Nat) : Int)
          let C : Int := -7074237752028440 * P104 + -4967757600021511 * P50
          have h1 : x.toRat.1 * P50 - 7074237752028440 * (x.toRat.2 : Int) < 0 := by omega
          have hM : M = P50 * P104 := by decide
          have hsum : x.toRat.1 * (P50 * P104) + C * (x.toRat.2 : Int) =
              (x.toRat.1 * P50 - 7074237752028440 * (x.toRat.2 : Int)) * P104 - 4967757600021511 * P50 * (x.toRat.2 : Int) := by
            dsimp [C]; rw [Int.add_mul, Int.sub_mul, Int.neg_mul, Int.neg_mul]
            have s1 : x.toRat.1 * (P50 * P104) = x.toRat.1 * P50 * P104 := by ac_rfl
            have s2 : 7074237752028440 * P104 * (x.toRat.2 : Int) = 7074237752028440 * (x.toRat.2 : Int) * P104 := by ac_rfl
            rw [s1, s2]; omega
          have hneg1 : (x.toRat.1 * P50 - 7074237752028440 * (x.toRat.2 : Int)) * P104 * P80 ≤ 0 :=
            Int.mul_nonpos_of_nonpos_of_nonneg (Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt h1) (by decide)) (by decide)
          have hc : P50 * P104 ≤ 4967757600021511 * P50 * P80 := by decide
          have h2 := Int.mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg x.toRat.2)
          have hB : (x.toRat.2 : Int) * (4967757600021511 * P50 * P80) = 4967757600021511 * P50 * (x.toRat.2 : Int) * P80 := by ac_rfl
          have hcore : (x.toRat.1 * M + C * (x.toRat.2 : Int)) * P80 ≤ -((x.toRat.2 : Int) * M) := by
            rw [hM, hsum, Int.sub_mul]; rw [hB] at h2; omega
          have hmul := Int.mul_le_mul_of_nonneg_right hcore (Int.natCast_nonneg (zero_float .f64).toRat.2)
          rw [int_mul_nat4_z x.toRat.2 (zero_float .f64).toRat.2 (2 ^ 50) (2 ^ 104),
            Int.natCast_mul x.toRat.2 (zero_float .f64).toRat.2]
          rw [int_wrap_add_z x.toRat.1 (x.toRat.2 : Int) ((zero_float .f64).toRat.2 : Int) M C P80]
          rw [Int.neg_mul] at hmul; exact hmul
        · rw [zero_props.2.1, npi4o2_props.2.2.1, npi4o2_props.2.2.2.1]; dsimp only
          simp only [Int.zero_mul, Int.add_zero]
          let M : Int := ((2 ^ 50 * 2 ^ 104 : Nat) : Int)
          let C : Int := -7074237752028440 * ((2 ^ 104 : Nat) : Int) + -4967757600021511 * ((2 ^ 50 : Nat) : Int)
          have hpos1 : 0 ≤ x.toRat.1 * M * ((2 ^ 104 : Nat) : Int) :=
            Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hx_pos) (by decide)) (by decide)
          have hc : C * ((2 ^ 104 : Nat) : Int) = -((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * M := by decide
          have heq : C * (x.toRat.2 : Int) * ((2 ^ 104 : Nat) : Int) =
              -((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * ((x.toRat.2 : Int) * M) := by
            calc
              C * (x.toRat.2 : Int) * ((2 ^ 104 : Nat) : Int) = (C * ((2 ^ 104 : Nat) : Int)) * (x.toRat.2 : Int) := by ac_rfl
              _ = (-((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * M) * (x.toRat.2 : Int) := by rw [hc]
              _ = _ := by ac_rfl
          have hcore : -((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * ((x.toRat.2 : Int) * M) ≤
              (x.toRat.1 * M + C * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) := by
            rw [Int.add_mul, heq]; omega
          have hmul := Int.mul_le_mul_of_nonneg_right hcore (Int.natCast_nonneg (zero_float .f64).toRat.2)
          rw [int_mul_nat4_z x.toRat.2 (zero_float .f64).toRat.2 (2 ^ 50) (2 ^ 104),
            Int.natCast_mul x.toRat.2 (zero_float .f64).toRat.2]
          rw [int_wrap_add_z x.toRat.1 (x.toRat.2 : Int) ((zero_float .f64).toRat.2 : Int) M C ((2 ^ 104 : Nat) : Int)]
          rw [← Int.mul_assoc]
          exact hmul
      · have hlt_hif : lt_float x pi4o2.1 = false := Bool.eq_false_iff.mpr hlt_hi
        rw [rem2piUp_reduce_eq x hnan hinf (Or.inr ⟨hle0f, hlt_hif⟩)]
        exact rem2piUp_reduce_range x hx (mag_ge_of_not_lt_pi4o2 x hx hlt_hif)
  · have hgt_lof : lt_float (neg_float pi4o2.1) x = false := Bool.eq_false_iff.mpr hgt_lo
    rw [rem2piUp_reduce_eq x hnan hinf (Or.inl hgt_lof)]
    exact rem2piUp_reduce_range x hx (mag_ge_of_not_gt_npi4o2 x hx hgt_lof)

end JuliaLean.Proofs.base.special.rem2pi.Range
