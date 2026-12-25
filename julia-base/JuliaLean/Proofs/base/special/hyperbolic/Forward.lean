import JuliaLean.base.special.hyperbolic
import JuliaLean.Proofs.base.special.hyperbolic.ExpBounds
import JuliaLean.Proofs.base.complex.binary64

/-!
# Forward hyperbolic class, sign, and range proofs

Proves the non-NaN class, sign, and range theorems for `sinh`, `cosh`, `tanh`
(`Float32` and `Float64`) and `sinh16` (`Float16`), using `ExpBounds` on the
exponential branches and verified dyadic interval certificates on the kernels.
-/

namespace JuliaLean.Proofs.base.special.hyperbolic.Forward

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov
open JuliaLean.base.special.hyperbolic
open JuliaLean.Proofs.RemainingGaps
open JuliaLean.Proofs.base.special.exp
open JuliaLean.Proofs.base.special.exp.RoundBound
open JuliaLean.Proofs.base.special.exp.Float64Reduction
open ExpBounds

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096

local macro "hyperConst " body:ident : term => do
  let ns := Lean.Name.num `_private.JuliaLean.base.special.hyperbolic 0
  pure (Lean.mkIdent (ns.append (Lean.Name.append `JuliaLean.base.special.hyperbolic body.getId)))

local macro "unfoldHyper " body:ident : tactic => do
  let ns := Lean.Name.num `_private.JuliaLean.base.special.hyperbolic 0
  let name := Lean.mkIdent (ns.append (Lean.Name.append `JuliaLean.base.special.hyperbolic body.getId))
  `(tactic| unfold $name:ident)

private theorem fl_ext {f : Fmt} {x y : Fl f} (h : x.toBits = y.toBits) : x = y := by
  obtain ⟨⟨a, _⟩⟩ := x; obtain ⟨⟨b, _⟩⟩ := y; cases h; rfl

private theorem finite_of_not_nan_not_inf_local {f : Fmt} (x : Fl f)
    (hn : x.isnan = false) (hi : x.isinf = false) : x.isfinite = true := by
  unfold Fl.isfinite
  unfold Fl.isnan at hn; unfold Fl.isinf at hi
  cases h : (x.expField == f.emax)
  · simp only [bne, h, Bool.not_false]
  · rw [h] at hn hi
    cases hf : (x.frac == 0)
    · simp [bne, hf] at hn
    · simp [hf] at hi

private theorem inf_eq_of_isinf_nonneg (T : FTy) (e : FV T)
    (hinf : e.isinf = true) (hs : e.signbit = false) : e = Fl.inf false := by
  unfold Fl.isinf at hinf
  simp only [Bool.and_eq_true, beq_iff_eq] at hinf
  have hlt := FloatOrdering.nonnegative_bits e hs
  have hsb : 0 < 2 ^ T.fmt.sb := Nat.two_pow_pos _
  have hpow : 2 ^ (T.fmt.eb + T.fmt.sb) = 2 ^ T.fmt.eb * 2 ^ T.fmt.sb := Nat.pow_add 2 _ _
  have hdiv_lt : e.toBits / 2 ^ T.fmt.sb < 2 ^ T.fmt.eb := by
    rw [hpow] at hlt
    exact (Nat.div_lt_iff_lt_mul hsb).mpr hlt
  have hexp : e.toBits / 2 ^ T.fmt.sb = T.fmt.emax := by
    have h1 : e.expField = e.toBits / 2 ^ T.fmt.sb % 2 ^ T.fmt.eb := rfl
    rw [Nat.mod_eq_of_lt hdiv_lt] at h1
    exact h1.symm.trans hinf.1
  have hbits : e.toBits = T.fmt.emax * 2 ^ T.fmt.sb := by
    have hdm := Nat.div_add_mod e.toBits (2 ^ T.fmt.sb)
    have hfr : e.toBits % 2 ^ T.fmt.sb = 0 := hinf.2
    rw [hexp, hfr, Nat.add_zero, Nat.mul_comm] at hdm
    exact hdm.symm
  have hi : (Fl.inf false : FV T).toBits = T.fmt.emax * 2 ^ T.fmt.sb := by cases T <;> decide
  exact fl_ext (hbits.trans hi.symm)

private theorem abs_not_nan_local (T : FTy) (x : FV T) (hn : x.isnan = false) :
    (FP.abs x).isnan = false := by
  have hW := Nat.two_pow_pos (T.fmt.eb + T.fmt.sb)
  have hw : 2 ^ T.fmt.width = 2 * 2 ^ (T.fmt.eb + T.fmt.sb) := by cases T <;> decide
  have hbits : (FP.abs x).toBits = x.toBits % 2 ^ (T.fmt.eb + T.fmt.sb) := by
    unfold FP.abs Fl.magnitude
    change (x.toBits % 2 ^ (T.fmt.eb + T.fmt.sb)) % 2 ^ T.fmt.width = x.toBits % 2 ^ (T.fmt.eb + T.fmt.sb)
    exact Nat.mod_eq_of_lt (by have := Nat.mod_lt x.toBits hW; omega)
  have hpow : 2 ^ (T.fmt.eb + T.fmt.sb) = 2 ^ T.fmt.eb * 2 ^ T.fmt.sb := Nat.pow_add 2 _ _
  have hexp : (FP.abs x).expField = x.expField := by
    unfold Fl.expField
    rw [hbits, hpow, Nat.mul_comm, Nat.mod_mul_right_div_self]
    exact Nat.mod_mod _ _
  have hfr : (FP.abs x).frac = x.frac := by
    unfold Fl.frac
    rw [hbits, hpow, Nat.mul_comm, Nat.mod_mul_right_mod]
  unfold Fl.isnan; rw [hexp, hfr]; exact hn

/-! ## Generic float helpers -/

theorem toD64 (x : F64) : FP.toD x = Fl.toF64 x :=
  congrArg Fl.toF64 (NaNEncoding.ofBits_toBits x)

theorem ofD64 (x : Float.F64) : (FP.ofD x : F64) = Fl.ofF64 x := by
  simp only [FP.ofD, Fl.convert, show (FTy.f64.fmt == double) = true by decide, ite_true]
  exact NaNEncoding.ofBits_toBits _

theorem toF64_ofF64 (z : Float.F64) : Fl.toF64 (Fl.ofF64 z) = z := by
  unfold Fl.toF64 Fl.ofF64 Float.F64.ofBits Float.F64.toBits Fl.ofBits Fl.toBits double Fmt.width
  apply BitVec.eq_of_toNat_eq
  change (z.toNat % 2 ^ 64) % 2 ^ 64 = z.toNat
  rw [Nat.mod_eq_of_lt z.isLt, Nat.mod_eq_of_lt z.isLt]

theorem of_to64 (z : Float.F64) : FP.toD (T := .f64) (Fl.ofF64 z) = z := by
  change Fl.toF64 (Fl.ofBits (Fl.ofF64 z).toBits) = z
  exact (congrArg Fl.toF64 (NaNEncoding.ofBits_toBits (Fl.ofF64 z : F64))).trans (toF64_ofF64 z)

theorem raw64_of_f64 (x : F64) (hf : x.isfinite = true) :
    Float.F64.isfinite (FP.toD x) = true ∧
    Float.F64.isnan (FP.toD x) = false ∧
    Float.F64.isinf (FP.toD x) = false ∧
    Float.F64.signbit (FP.toD x) = x.signbit ∧
    Float.F64.toRat (FP.toD x) = x.toRat := by
  rw [toD64]
  have h1 : Float.F64.isfinite (Fl.toF64 x) = true :=
    (Binary64Rounding.ofF64_isfinite _).symm.trans (by rw [Binary64Rounding.ofF64_toF64]; exact hf)
  exact ⟨h1, Binary64Zeros.finite_not_nan _ h1, Binary64Zeros.finite_not_inf _ h1,
    Binary64Rounding.toF64_signbit x, by rw [← UnitValue.ofF64_toRat, Binary64Rounding.ofF64_toF64]; rfl⟩

theorem floorLog2Rat_bounds (n d : Nat) (hn : 0 < n) (hd : 0 < d) :
    let e := Fl.floorLog2Rat n d
    if e ≥ 0 then d * 2 ^ e.toNat ≤ n ∧ n < d * 2 ^ e.toNat * 2
    else d ≤ n * 2 ^ (-e).toNat ∧ n * 2 ^ (-e).toNat < d * 2 := by
  dsimp only
  have h2 : (2 : Nat) ^ (0 + 1) = 2 := rfl
  have hlt := RationalScale.scaled_numerator_lt n d 0 (Fl.floorLog2Rat n d) hd (by omega)
  have hge := RationalScale.scaled_numerator_ge n d 0 (Fl.floorLog2Rat n d) hn hd (by omega)
  rw [h2] at hlt
  by_cases he : Fl.floorLog2Rat n d ≥ 0
  · have hz : (-Fl.floorLog2Rat n d).toNat = 0 := by omega
    simp only [he, ite_true]
    simpa only [hz, Nat.pow_zero, Nat.mul_one] using And.intro hge hlt
  · have hz : (Fl.floorLog2Rat n d).toNat = 0 := by omega
    simp only [he, ite_false]
    simpa only [hz, Nat.pow_zero, Nat.mul_one] using And.intro hge hlt

theorem raw64_neg_props_any (z : Float.F64) :
    Float.F64.isnan (Float.F64.neg z) = Float.F64.isnan z ∧
    Float.F64.isinf (Float.F64.neg z) = Float.F64.isinf z ∧
    Float.F64.isfinite (Float.F64.neg z) = Float.F64.isfinite z ∧
    Float.F64.iszero (Float.F64.neg z) = Float.F64.iszero z ∧
    Float.F64.signbit (Float.F64.neg z) = !Float.F64.signbit z ∧
    (Float.F64.toRat (Float.F64.neg z)).1 = -(Float.F64.toRat z).1 ∧
    (Float.F64.toRat (Float.F64.neg z)).2 = (Float.F64.toRat z).2 :=
  ⟨JuliaLean.Proofs.base.complex.isnan_neg z,
   JuliaLean.Proofs.base.complex.isinf_neg z,
   JuliaLean.Proofs.base.complex.isfinite_neg z,
   JuliaLean.Proofs.base.complex.iszero_neg z,
   JuliaLean.Proofs.base.complex.signbit_neg z,
   by rw [JuliaLean.Proofs.base.complex.toRat_neg],
   by rw [JuliaLean.Proofs.base.complex.toRat_neg]⟩

theorem copysign_class (T : FTy) (a b : FV T) (ha : a.isnan = false) :
    (FP.copysign a b).isnan = false ∧ (FP.copysign a b).signbit = b.signbit := by
  have hW := Nat.two_pow_pos (T.fmt.eb + T.fmt.sb)
  have hlt : a.magnitude < 2 ^ (T.fmt.eb + T.fmt.sb) := Nat.mod_lt a.toBits hW
  have hw : 2 ^ T.fmt.width = 2 * 2 ^ (T.fmt.eb + T.fmt.sb) := by cases T <;> decide
  have hbits : (FP.copysign a b).toBits =
      a.magnitude + (if b.signbit then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) := by
    unfold FP.copysign
    change (a.magnitude + (if b.signbit then 2 ^ (T.fmt.eb + T.fmt.sb) else 0)) %
      2 ^ T.fmt.width = _
    cases b.signbit <;> exact Nat.mod_eq_of_lt (by simp; omega)
  have hmag : (FP.copysign a b).magnitude = a.magnitude := by
    unfold Fl.magnitude; rw [hbits]
    cases b.signbit
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; exact Nat.mod_eq_of_lt hlt
    · simp only [ite_true]; rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt hlt
  have hsign : (FP.copysign a b).signbit = b.signbit := by
    cases hbs : b.signbit
    · unfold Fl.signbit; rw [hbits, hbs]
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      exact decide_eq_false (by omega)
    · unfold Fl.signbit; rw [hbits, hbs]
      simp only [ite_true]
      exact decide_eq_true (by omega)
  have hnan : (FP.copysign a b).isnan = false := by
    have hdiv : ∀ z : FV T, z.expField = z.magnitude / 2 ^ T.fmt.sb ∧
        z.frac = z.magnitude % 2 ^ T.fmt.sb := fun z => by
      unfold Fl.expField Fl.frac Fl.magnitude
      have h1 : 2 ^ (T.fmt.eb + T.fmt.sb) = 2 ^ T.fmt.eb * 2 ^ T.fmt.sb := Nat.pow_add 2 _ _
      have h2 : z.toBits / 2 ^ T.fmt.sb % 2 ^ T.fmt.eb = z.toBits % (2 ^ T.fmt.eb * 2 ^ T.fmt.sb) / 2 ^ T.fmt.sb := by
        rw [Nat.mul_comm, Nat.mod_mul_right_div_self]
      have h3 : z.toBits % (2 ^ T.fmt.eb * 2 ^ T.fmt.sb) % 2 ^ T.fmt.sb = z.toBits % 2 ^ T.fmt.sb :=
        Nat.mod_mul_left_mod z.toBits (2 ^ T.fmt.eb) (2 ^ T.fmt.sb)
      rw [h1, h2, h3]; exact ⟨rfl, rfl⟩
    unfold Fl.isnan; rw [(hdiv _).1, (hdiv _).2, hmag, ← (hdiv a).1, ← (hdiv a).2]; exact ha
  exact ⟨hnan, hsign⟩

theorem abs_copysign_eq (T : FTy) (a b : FV T) :
    FP.abs (FP.copysign a b) = FP.abs a := by
  have hW := Nat.two_pow_pos (T.fmt.eb + T.fmt.sb)
  have hlt : a.magnitude < 2 ^ (T.fmt.eb + T.fmt.sb) := Nat.mod_lt a.toBits hW
  have hw : 2 ^ T.fmt.width = 2 * 2 ^ (T.fmt.eb + T.fmt.sb) := by cases T <;> decide
  have hcs_bits : (FP.copysign a b).toBits =
      a.magnitude + (if b.signbit then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) := by
    unfold FP.copysign
    change (a.magnitude + (if b.signbit then 2 ^ (T.fmt.eb + T.fmt.sb) else 0)) %
      2 ^ T.fmt.width = _
    cases b.signbit <;> exact Nat.mod_eq_of_lt (by simp; omega)
  have hcs_mag : (FP.copysign a b).magnitude = a.magnitude := by
    unfold Fl.magnitude; rw [hcs_bits]
    cases b.signbit
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; exact Nat.mod_eq_of_lt hlt
    · simp only [ite_true]; rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt hlt
  apply fl_ext
  unfold FP.abs
  rw [hcs_mag]

theorem abs_eq_self_of_nonneg (T : FTy) (x : FV T) (hs : x.signbit = false) :
    FP.abs x = x := by
  have hlt := FloatOrdering.nonnegative_bits x hs
  have hw : 2 ^ T.fmt.width = 2 * 2 ^ (T.fmt.eb + T.fmt.sb) := by cases T <;> decide
  apply fl_ext
  unfold FP.abs Fl.magnitude
  change x.toBits % 2 ^ (T.fmt.eb + T.fmt.sb) % 2 ^ T.fmt.width = x.toBits
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]

theorem abs_nonneg (T : FTy) (x : FV T) (hn : x.isnan = false) :
    (FP.abs x).isnan = false ∧ (FP.abs x).signbit = false := by
  have hW := Nat.two_pow_pos (T.fmt.eb + T.fmt.sb)
  have hlt : x.magnitude < 2 ^ (T.fmt.eb + T.fmt.sb) := Nat.mod_lt x.toBits hW
  have hw : 2 ^ T.fmt.width = 2 * 2 ^ (T.fmt.eb + T.fmt.sb) := by cases T <;> decide
  have hbits : (FP.abs x).toBits = x.magnitude := by
    unfold FP.abs; change x.magnitude % 2 ^ T.fmt.width = x.magnitude
    exact Nat.mod_eq_of_lt (by omega)
  have hsign : (FP.abs x).signbit = false := by
    unfold Fl.signbit; rw [hbits]; exact decide_eq_false (by omega)
  exact ⟨abs_not_nan_local T x hn, hsign⟩

theorem not_le_implies_le (T : FTy) (a b : FV T) (ha : a.isnan = false) (hb : b.isnan = false)
    (h : FP.le a b = false) : FP.le b a = true := by
  change Fl.le a b = false at h
  change Fl.le b a = true
  have h1 : Fl.lt a b = false := (Bool.or_eq_false_iff.mp h).1
  have h2 : Fl.eq a b = false := (Bool.or_eq_false_iff.mp h).2
  unfold Fl.lt at h1; unfold Fl.eq at h2; unfold Fl.le Fl.lt Fl.eq
  simp only [ha, hb, Bool.false_eq_true, Bool.or_false, ite_false] at h1 h2 ⊢
  by_cases hz : a.iszero = true ∧ b.iszero = true
  · simp [hz.1, hz.2] at h2
  · have hzz : (a.iszero && b.iszero) = false := by cases ha0 : a.iszero <;> cases hb0 : b.iszero <;> simp_all
    have hzz' : (b.iszero && a.iszero) = false := by cases ha0 : a.iszero <;> cases hb0 : b.iszero <;> simp_all
    simp only [hzz, hzz', Bool.false_eq_true, ite_false, Bool.false_or] at h1 h2 ⊢
    cases hsa : a.signbit <;> cases hsb : b.signbit <;> simp_all
    · omega
    · omega

theorem le_trans_nonneg (T : FTy) (a b c : FV T)
    (ha : a.isnan = false) (hb : b.isnan = false) (hc : c.isnan = false)
    (hsa : a.signbit = false) (hsb : b.signbit = false) (hsc : c.signbit = false)
    (h1 : FP.le a b = true) (h2 : FP.le b c = true) : FP.le a c = true := by
  have hb1 := (FloatOrdering.nonnegative_le_iff a b ha hb hsa hsb).mp h1
  have hb2 := (FloatOrdering.nonnegative_le_iff b c hb hc hsb hsc).mp h2
  exact (FloatOrdering.nonnegative_le_iff a c ha hc hsa hsc).mpr (Nat.le_trans hb1 hb2)

theorem abs_le_bound_rat (T : FTy) (x c : FV T) (hn : x.isnan = false)
    (hc : c.isfinite = true ∧ c.signbit = false ∧ c.isnan = false)
    (hle : FP.le (FP.abs x) c = true) :
    x.isfinite = true ∧ x.toRat.1.natAbs * c.toRat.2 ≤ c.toRat.1.natAbs * x.toRat.2 := by
  have ha := abs_nonneg T x hn
  have hbits := (FloatOrdering.nonnegative_le_iff (FP.abs x) c ha.1 hc.2.2 ha.2 hc.2.1).mp hle
  have hW := Nat.two_pow_pos (T.fmt.eb + T.fmt.sb)
  have hlt : x.magnitude < 2 ^ (T.fmt.eb + T.fmt.sb) := Nat.mod_lt x.toBits hW
  have hw : 2 ^ T.fmt.width = 2 * 2 ^ (T.fmt.eb + T.fmt.sb) := by cases T <;> decide
  have habs_bits : (FP.abs x).toBits = x.magnitude := by
    unfold FP.abs; change x.magnitude % 2 ^ T.fmt.width = x.magnitude
    exact Nat.mod_eq_of_lt (by omega)
  have hcmag : c.magnitude = c.toBits := Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits c hc.2.1)
  have hmag_le : x.magnitude ≤ c.magnitude := by rw [← habs_bits, hcmag]; exact hbits
  have hcf_mag : c.magnitude < T.fmt.emax * 2 ^ T.fmt.sb := by
    have he : c.expField < T.fmt.emax := by
      have hne : c.expField ≠ T.fmt.emax := by simpa [Fl.isfinite] using hc.1
      have hlt : c.expField < 2 ^ T.fmt.eb := Nat.mod_lt _ (Nat.two_pow_pos _)
      unfold Fmt.emax at hne ⊢; omega
    have hdiv : c.magnitude = c.expField * 2 ^ T.fmt.sb + c.frac := by
      unfold Fl.expField Fl.frac Fl.magnitude
      have h1 : 2 ^ (T.fmt.eb + T.fmt.sb) = 2 ^ T.fmt.eb * 2 ^ T.fmt.sb := Nat.pow_add 2 _ _
      have h2 : c.toBits / 2 ^ T.fmt.sb % 2 ^ T.fmt.eb = c.toBits % (2 ^ T.fmt.eb * 2 ^ T.fmt.sb) / 2 ^ T.fmt.sb := by
        rw [Nat.mul_comm, Nat.mod_mul_right_div_self]
      have h3 : c.toBits % (2 ^ T.fmt.eb * 2 ^ T.fmt.sb) % 2 ^ T.fmt.sb = c.toBits % 2 ^ T.fmt.sb :=
        Nat.mod_mul_left_mod c.toBits (2 ^ T.fmt.eb) (2 ^ T.fmt.sb)
      rw [h1, h2, ← h3, Nat.mul_comm (c.toBits % (2 ^ T.fmt.eb * 2 ^ T.fmt.sb) / 2 ^ T.fmt.sb)]
      exact (Nat.div_add_mod _ _).symm
    have hfrac : c.frac < 2 ^ T.fmt.sb := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [hdiv]
    have := Nat.mul_le_mul_right (2 ^ T.fmt.sb) (show c.expField + 1 ≤ T.fmt.emax by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hxf : x.isfinite = true := by
    have hxmag_lt : x.magnitude < T.fmt.emax * 2 ^ T.fmt.sb := Nat.lt_of_le_of_lt hmag_le hcf_mag
    have hexp : x.expField < T.fmt.emax := by
      have hdiv : x.expField = x.magnitude / 2 ^ T.fmt.sb := by
        unfold Fl.expField Fl.magnitude
        have h1 : 2 ^ (T.fmt.eb + T.fmt.sb) = 2 ^ T.fmt.eb * 2 ^ T.fmt.sb := Nat.pow_add 2 _ _
        rw [h1, Nat.mul_comm, Nat.mod_mul_right_div_self]
      rw [hdiv]
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hxmag_lt)
    simp [Fl.isfinite, Nat.ne_of_lt hexp]
  exact ⟨hxf, ExpBounds.magnitude_rat_le_fty T x c hxf hc.1 hmag_le⟩

/-! ## Binary64 dyadic interval arithmetic (`Box20`: units of `2^-20`, cap `< 16`) -/

/-- A finite float value in `[lo / 2^20, hi / 2^20]`. -/
def Box20 {f : Fmt} (lo hi : Int) (x : Fl f) : Prop :=
  x.isfinite = true ∧ lo * (x.toRat.2 : Int) ≤ 1048576 * x.toRat.1 ∧
    1048576 * x.toRat.1 ≤ hi * (x.toRat.2 : Int)

instance {f : Fmt} (lo hi : Int) (x : Fl f) : Decidable (Box20 lo hi x) := by
  unfold Box20; infer_instance

private theorem box20_double {lo hi : Int} {z : Float.F64}
    (h : Box20 (f := double) lo hi (Fl.ofF64 z)) :
    Box20 (f := FTy.f64.fmt) lo hi (Fl.ofF64 z) := h

private theorem raw64_round_box20 (n : Int) (d : Nat) (s : Bool) (lo hi : Int)
    (hd : 0 < d) (hcap : n.natAbs < d * 2 ^ 4)
    (hlo : (lo + 1) * (d : Int) ≤ 1048576 * n) (hhi : 1048576 * n ≤ (hi - 1) * (d : Int)) :
    Box20 (f := FTy.f64.fmt) lo hi (Fl.ofF64 (Float.F64.roundRat n d s)) := by
  have hpow : ((2 ^ (FTy.f64.fmt.sb + 2 - 4) : Nat) : Int) = 1125899906842624 := by decide
  have hrb := RoundBound.round_between .f64 n d s 4 (lo * 1073741824) (hi * 1073741824) hd
    (by decide) hcap
    (by
      rw [hpow]
      have hd0 : (0 : Int) < d := Int.natCast_pos.mpr hd
      have h1 : (lo * 1073741824 + 1) * (d : Int) ≤ ((lo + 1) * 1073741824) * (d : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hd0)
      have h1' : ((lo + 1) * 1073741824) * (d : Int) = (lo + 1) * (d : Int) * 1073741824 := by ac_rfl
      have h2 := Int.mul_le_mul_of_nonneg_right hlo (by decide : (0 : Int) ≤ 1073741824)
      have h3 : 1048576 * n * 1073741824 = 1125899906842624 * n := by grind
      omega)
    (by
      rw [hpow]
      have hd0 : (0 : Int) < d := Int.natCast_pos.mpr hd
      have h1 : ((hi - 1) * 1073741824) * (d : Int) ≤ (hi * 1073741824 - 1) * (d : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hd0)
      have h1' : ((hi - 1) * 1073741824) * (d : Int) = (hi - 1) * (d : Int) * 1073741824 := by ac_rfl
      have h2 := Int.mul_le_mul_of_nonneg_right hhi (by decide : (0 : Int) ≤ 1073741824)
      have h3 : 1048576 * n * 1073741824 = 1125899906842624 * n := by grind
      omega)
  by_cases hn0 : n = 0
  · subst n
    have hd0 : d ≠ 0 := by omega
    have hy0 : (Fl.ofF64 (Float.F64.roundRat 0 d s) : F64) = (Fl.zero s : F64) := by
      simp only [Float.F64.roundRat, beq_iff_eq, hd0, ite_false, ite_true, Binary64Rounding.ofF64_zero]; rfl
    rw [hy0]
    have hz : (Fl.zero s : F64).isfinite = true ∧ (Fl.zero s : F64).toRat.1 = 0 := by cases s <;> decide
    have hdpos : (0 : Int) < d := Int.natCast_pos.mpr hd
    have hlo0 : lo ≤ 0 := by
      have hle0 : (lo + 1) * (d : Int) ≤ 0 := by simpa using hlo
      by_cases h : lo + 1 ≤ 0
      · omega
      · have hpos := Int.mul_pos (show 0 < lo + 1 by omega) hdpos; omega
    have hhi0 : 0 ≤ hi := by
      have hge0 : 0 ≤ (hi - 1) * (d : Int) := by simpa using hhi
      by_cases h : 0 ≤ hi - 1
      · omega
      · have hneg := Int.mul_neg_of_neg_of_pos (show hi - 1 < 0 by omega) hdpos; omega
    refine ⟨hz.1, ?_, ?_⟩
    · rw [hz.2]; simp only [Int.mul_zero]; exact Int.mul_nonpos_of_nonpos_of_nonneg hlo0 (Int.natCast_nonneg _)
    · rw [hz.2]; simp only [Int.mul_zero]; exact Int.mul_nonneg hhi0 (Int.natCast_nonneg _)
  · by_cases hu : Float.F64.floorLog2Rat n.natAbs d < -1075
    · have hd0 : d ≠ 0 := by omega
      have hover : ¬ Float.F64.floorLog2Rat n.natAbs d ≥ 1024 := by omega
      have hy0 : (Fl.ofF64 (Float.F64.roundRat n d s) : F64) = (Fl.zero (decide (n < 0)) : F64) := by
        simp only [Float.F64.roundRat, beq_iff_eq, hd0, hn0, ite_false, hover, hu, ite_true,
          Binary64Rounding.ofF64_zero]; rfl
      rw [hy0]
      have hz : (Fl.zero (decide (n < 0)) : F64).isfinite = true ∧ (Fl.zero (decide (n < 0)) : F64).toRat.1 = 0 := by
        cases decide (n < 0) <;> decide
      have hsmall : 1048576 * n.natAbs < d := by
        have h1 : Float.F64.floorLog2Rat n.natAbs d = Fl.floorLog2Rat n.natAbs d := rfl
        rw [h1] at hu
        have hnorm := floorLog2Rat_bounds n.natAbs d (by omega) hd
        have heneg : ¬ Fl.floorLog2Rat n.natAbs d ≥ 0 := by omega
        simp only [heneg, ite_false] at hnorm
        have hpow2 : 2 ^ 21 ≤ 2 ^ (-Fl.floorLog2Rat n.natAbs d).toNat :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hlt := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left n.natAbs hpow2) hnorm.2
        omega
      have hdpos : (0 : Int) < d := Int.natCast_pos.mpr hd
      have hlo0 : lo ≤ 0 := by
        by_cases h : lo ≤ 0; · exact h
        · have : 2 * (d : Int) ≤ (lo + 1) * (d : Int) := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hdpos)
          omega
      have hhi0 : 0 ≤ hi := by
        by_cases h : 0 ≤ hi; · exact h
        · have : (hi - 1) * (d : Int) ≤ -2 * (d : Int) := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hdpos)
          omega
      refine ⟨hz.1, ?_, ?_⟩
      · rw [hz.2]; simp only [Int.mul_zero]; exact Int.mul_nonpos_of_nonpos_of_nonneg hlo0 (Int.natCast_nonneg _)
      · rw [hz.2]; simp only [Int.mul_zero]; exact Int.mul_nonneg hhi0 (Int.natCast_nonneg _)
    · have heq := FloatOperations.ofF64_roundRat_above_underflow n d s hd hn0 (by omega)
      rw [heq]
      refine ⟨hrb.1, ?_, ?_⟩
      · have h1 := hrb.2.1; rw [hpow] at h1
        have : (lo * ((Fl.roundRat n d s : F64).toRat.2 : Int)) * 1073741824 ≤
            (1048576 * (Fl.roundRat n d s : F64).toRat.1) * 1073741824 := by
          have : 1125899906842624 * (Fl.roundRat n d s : F64).toRat.1 =
              (1048576 * (Fl.roundRat n d s : F64).toRat.1) * 1073741824 := by grind
          have : lo * 1073741824 * ((Fl.roundRat n d s : F64).toRat.2 : Int) =
              (lo * ((Fl.roundRat n d s : F64).toRat.2 : Int)) * 1073741824 := by ac_rfl
          omega
        exact Int.le_of_mul_le_mul_right this (by decide)
      · have h2 := hrb.2.2; rw [hpow] at h2
        have : (1048576 * (Fl.roundRat n d s : F64).toRat.1) * 1073741824 ≤
            (hi * ((Fl.roundRat n d s : F64).toRat.2 : Int)) * 1073741824 := by
          have : 1125899906842624 * (Fl.roundRat n d s : F64).toRat.1 =
              (1048576 * (Fl.roundRat n d s : F64).toRat.1) * 1073741824 := by grind
          have : hi * 1073741824 * ((Fl.roundRat n d s : F64).toRat.2 : Int) =
              (hi * ((Fl.roundRat n d s : F64).toRat.2 : Int)) * 1073741824 := by ac_rfl
          omega
        exact Int.le_of_mul_le_mul_right this (by decide)

private theorem raw64_round_abs_le_twice (n : Int) (d : Nat) (s : Bool) (hd : 0 < d)
    (hcap : n.natAbs < d * 2 ^ 10) :
    let y : F64 := Fl.ofF64 (Float.F64.roundRat n d s)
    y.isfinite = true ∧ y.toRat.1.natAbs * d ≤ 2 * n.natAbs * y.toRat.2 := by
  dsimp only
  by_cases hn0 : n = 0
  · subst n
    have hd0 : d ≠ 0 := by omega
    have hy0 : (Fl.ofF64 (Float.F64.roundRat 0 d s) : F64) = (Fl.zero s : F64) := by
      simp only [Float.F64.roundRat, beq_iff_eq, hd0, ite_false, ite_true, Binary64Rounding.ofF64_zero]; rfl
    have hz : (Fl.zero s : F64).isfinite = true ∧ (Fl.zero s : F64).toRat.1 = 0 := by cases s <;> decide
    rw [hy0]; exact ⟨hz.1, by rw [hz.2]; simp⟩
  · by_cases hu : Float.F64.floorLog2Rat n.natAbs d < -1075
    · have hd0 : d ≠ 0 := by omega
      have hover : ¬ Float.F64.floorLog2Rat n.natAbs d ≥ 1024 := by omega
      have hy0 : (Fl.ofF64 (Float.F64.roundRat n d s) : F64) = (Fl.zero (decide (n < 0)) : F64) := by
        simp only [Float.F64.roundRat, beq_iff_eq, hd0, hn0, ite_false, hover, hu, ite_true,
          Binary64Rounding.ofF64_zero]; rfl
      have hz : (Fl.zero (decide (n < 0)) : F64).isfinite = true ∧ (Fl.zero (decide (n < 0)) : F64).toRat.1 = 0 := by
        cases decide (n < 0) <;> decide
      rw [hy0]; exact ⟨hz.1, by rw [hz.2]; simp⟩
    · have heq := FloatOperations.ofF64_roundRat_above_underflow n d s hd hn0 (by omega)
      have hlog : Fl.floorLog2Rat n.natAbs d < 10 := by
        have hnorm := floorLog2Rat_bounds n.natAbs d (by omega) hd
        by_cases h10 : 10 ≤ Fl.floorLog2Rat n.natAbs d
        · have hge0 : Fl.floorLog2Rat n.natAbs d ≥ 0 := by omega
          simp only [hge0, ite_true] at hnorm
          have hpow : 2 ^ 10 ≤ 2 ^ (Fl.floorLog2Rat n.natAbs d).toNat :=
            Nat.pow_le_pow_right (by decide) (by omega)
          have := Nat.le_trans (Nat.mul_le_mul_left d hpow) hnorm.1
          omega
        · omega
      have hf := RationalRounding.roundRat_finite_of_exponent .f64 n d s hd (by
        change Fl.floorLog2Rat n.natAbs d + 1 < 2047 - 1023; omega)
      have herr := RationalError.roundRat_half_spacing_abs .f64 n d s hd hf
      rw [heq]
      refine ⟨hf, ?_⟩
      let r : F64 := Fl.roundRat n d s
      let e := Fl.floorLog2Rat n.natAbs d
      let k : Int := RationalError.roundingScale FTy.f64.fmt n d
      have hk_def : k = max (e - 52) (-1074) := rfl
      have he_lo : -1075 ≤ e := by change -1075 ≤ Float.F64.floorLog2Rat n.natAbs d; omega
      have hnorm := floorLog2Rat_bounds n.natAbs d (by omega) hd
      have hdiff_le : (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs ≤ n.natAbs * r.toRat.2 := by
        have herr' : 2 * (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs * 2 ^ (-k).toNat ≤
            d * r.toRat.2 * 2 ^ k.toNat := herr
        by_cases hk0 : 0 ≤ k
        · have he0 : Fl.floorLog2Rat n.natAbs d ≥ 0 := by rw [hk_def] at hk0; dsimp only [e] at *; omega
          have hnk0 : (-k).toNat = 0 := by omega
          rw [hnk0, Nat.pow_zero, Nat.mul_one] at herr'
          simp only [he0, ite_true] at hnorm
          have hpow2 : 2 ^ k.toNat ≤ 2 ^ (Fl.floorLog2Rat n.natAbs d).toNat :=
            Nat.pow_le_pow_right (by decide) (by rw [hk_def]; dsimp only [e]; omega)
          have hmul := Nat.mul_le_mul_right r.toRat.2 (Nat.le_trans (Nat.mul_le_mul_left d hpow2) hnorm.1)
          have : 2 * (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs ≤ n.natAbs * r.toRat.2 * 2 := by
            calc
              2 * (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs ≤ d * r.toRat.2 * 2 ^ k.toNat := herr'
              _ = (d * 2 ^ k.toNat) * r.toRat.2 := by ac_rfl
              _ ≤ n.natAbs * r.toRat.2 := hmul
              _ ≤ n.natAbs * r.toRat.2 * 2 := by omega
          omega
        · have hpk0 : k.toNat = 0 := by omega
          rw [hpk0, Nat.pow_zero, Nat.mul_one] at herr'
          by_cases he0 : Fl.floorLog2Rat n.natAbs d ≥ 0
          · simp only [he0, ite_true] at hnorm
            have hdn : d ≤ n.natAbs := Nat.le_trans (Nat.le_mul_of_pos_right d (Nat.two_pow_pos _)) hnorm.1
            have h1 : (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs ≤
                2 * (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs * 2 ^ (-k).toNat := by
              have h2p : 1 ≤ 2 * 2 ^ (-k).toNat := by have := Nat.one_le_two_pow (n := (-k).toNat); omega
              calc
                (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs =
                    (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs * 1 := (Nat.mul_one _).symm
                _ ≤ (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs * (2 * 2 ^ (-k).toNat) := Nat.mul_le_mul_left _ h2p
                _ = 2 * (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs * 2 ^ (-k).toNat := by ac_rfl
            exact Nat.le_trans (Nat.le_trans h1 herr') (Nat.mul_le_mul_right r.toRat.2 hdn)
          · simp only [he0, ite_false] at hnorm
            have hpow : 2 ^ (-Fl.floorLog2Rat n.natAbs d).toNat ≤ 2 * 2 ^ (-k).toNat := by
              have hle_exp : (-Fl.floorLog2Rat n.natAbs d).toNat ≤ (-k).toNat + 1 := by
                rw [hk_def] at hk0 ⊢; dsimp only [e] at *; omega
              have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) hle_exp
              rw [Nat.pow_succ, Nat.mul_comm] at h1; exact h1
            have h1 : (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs * 2 ^ (-Fl.floorLog2Rat n.natAbs d).toNat ≤
                d * r.toRat.2 := by
              calc
                (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs * 2 ^ (-Fl.floorLog2Rat n.natAbs d).toNat ≤
                    (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs * (2 * 2 ^ (-k).toNat) := Nat.mul_le_mul_left _ hpow
                _ = 2 * (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs * 2 ^ (-k).toNat := by ac_rfl
                _ ≤ d * r.toRat.2 := herr'
            have h2 := Nat.le_trans h1 (Nat.mul_le_mul_right r.toRat.2 hnorm.1)
            exact Nat.le_of_mul_le_mul_right (by
              calc
                (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs * 2 ^ (-Fl.floorLog2Rat n.natAbs d).toNat ≤
                    n.natAbs * 2 ^ (-Fl.floorLog2Rat n.natAbs d).toNat * r.toRat.2 := h2
                _ = (n.natAbs * r.toRat.2) * 2 ^ (-Fl.floorLog2Rat n.natAbs d).toNat := by ac_rfl) (Nat.two_pow_pos _)
      have htri : (r.toRat.1 * (d : Int)).natAbs ≤
          (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs + (n * (r.toRat.2 : Int)).natAbs := by
        have h := Int.natAbs_add_le (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)) (n * (r.toRat.2 : Int))
        simpa only [Int.sub_add_cancel] using h
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
      change r.toRat.1.natAbs * d ≤ 2 * n.natAbs * r.toRat.2
      rw [Nat.mul_assoc]
      omega

private theorem raw64_round_nonneg_box20 (n : Int) (d : Nat) (s : Bool) (hi : Int)
    (hd : 0 < d) (hnn : 0 ≤ n) (hcap : n.natAbs < d * 2 ^ 4)
    (hhi : 1048576 * n ≤ (hi - 1) * (d : Int)) :
    Box20 (f := FTy.f64.fmt) 0 hi (Fl.ofF64 (Float.F64.roundRat n d s)) := by
  have hb := raw64_round_box20 n d s (-1) hi hd hcap (by omega) hhi
  refine ⟨hb.1, ?_, hb.2.2⟩
  let y : F64 := Fl.ofF64 (Float.F64.roundRat n d s)
  have hy_nn : 0 ≤ y.toRat.1 := by
    by_cases hn0 : n = 0
    · subst n; have hd0 : d ≠ 0 := by omega
      have hy0 : y = (Fl.zero s : F64) := by
        dsimp only [y]
        simp only [Float.F64.roundRat, beq_iff_eq, hd0, ite_false, ite_true, Binary64Rounding.ofF64_zero]
      rw [hy0]; cases s <;> decide
    · have hcls := Binary64Rounding.roundRat_class n d s hd
      have hs : y.signbit = false :=
        (Binary64Rounding.ofF64_signbit _).trans (hcls.2.trans (by simp [hn0, show ¬ n < 0 by omega]))
      exact (finite_numerator_sign y hb.1).1 hs
  change 0 * (y.toRat.2 : Int) ≤ 1048576 * y.toRat.1
  omega

private theorem f64_fma_pos_box20 (a b c : F64) (aU bU cU hi : Int)
    (ha : Box20 0 aU a) (hb : Box20 0 bU b) (hc : Box20 0 cU c)
    (haU : 0 ≤ aU) (hbU : 0 ≤ bU)
    (hhi : aU * bU + cU * 1048576 ≤ (hi - 1) * 1048576) (hcap_hi : hi - 1 ≤ 16777215) :
    Box20 (f := FTy.f64.fmt) 0 hi (Fl.ofF64 (Float.F64.fma (FP.toD a) (FP.toD b) (FP.toD c))) := by
  have ra := raw64_of_f64 a ha.1
  have rb := raw64_of_f64 b hb.1
  have rc := raw64_of_f64 c hc.1
  have hda := Int.natCast_pos.mpr (finite_denominator_positive a ha.1)
  have hdb := Int.natCast_pos.mpr (finite_denominator_positive b hb.1)
  have hdc := Int.natCast_pos.mpr (finite_denominator_positive c hc.1)
  have hd : 0 < a.toRat.2 * b.toRat.2 * c.toRat.2 :=
    Nat.mul_pos (Nat.mul_pos (finite_denominator_positive a ha.1) (finite_denominator_positive b hb.1))
      (finite_denominator_positive c hc.1)
  simp only [Float.F64.fma, ra.2.1, ra.2.2.1, rb.2.1, rb.2.2.1, rc.2.1, rc.2.2.1,
    Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
    ra.2.2.2.2, rb.2.2.2.2, rc.2.2.2.2]
  let n := a.toRat.1 * b.toRat.1 * (c.toRat.2 : Int) + c.toRat.1 * ((a.toRat.2 * b.toRat.2 : Nat) : Int)
  let d := a.toRat.2 * b.toRat.2 * c.toRat.2
  have ha_nn : 0 ≤ a.toRat.1 := by have := ha.2.1; omega
  have hb_nn : 0 ≤ b.toRat.1 := by have := hb.2.1; omega
  have hc_nn : 0 ≤ c.toRat.1 := by have := hc.2.1; omega
  have hnn : 0 ≤ n := Int.add_nonneg (Int.mul_nonneg (Int.mul_nonneg ha_nn hb_nn) (Int.natCast_nonneg _))
    (Int.mul_nonneg hc_nn (Int.natCast_nonneg _))
  have hab_hi : (1048576 * 1048576) * (a.toRat.1 * b.toRat.1) ≤
      aU * bU * ((a.toRat.2 : Int) * (b.toRat.2 : Int)) := by
    have h1 := Int.mul_le_mul_of_nonneg_right ha.2.2 (by omega : 0 ≤ 1048576 * b.toRat.1)
    have h2 := Int.mul_le_mul_of_nonneg_left hb.2.2 (Int.mul_nonneg haU (Int.le_of_lt hda))
    calc
      (1048576 * 1048576) * (a.toRat.1 * b.toRat.1) = (1048576 * a.toRat.1) * (1048576 * b.toRat.1) := by ac_rfl
      _ ≤ (aU * (a.toRat.2 : Int)) * (1048576 * b.toRat.1) := h1
      _ ≤ (aU * (a.toRat.2 : Int)) * (bU * (b.toRat.2 : Int)) := h2
      _ = aU * bU * ((a.toRat.2 : Int) * (b.toRat.2 : Int)) := by ac_rfl
  have hhi20 : 1048576 * n ≤ (hi - 1) * (d : Int) := by
    have h1 := Int.mul_le_mul_of_nonneg_right hab_hi (Int.le_of_lt hdc)
    have h2 := Int.mul_le_mul_of_nonneg_right hc.2.2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1048576)
      (Int.mul_nonneg (Int.le_of_lt hda) (Int.le_of_lt hdb)))
    have h3 := Int.mul_le_mul_of_nonneg_right hhi (Int.natCast_nonneg d)
    have hdI : (d : Int) = (a.toRat.2 : Int) * (b.toRat.2 : Int) * (c.toRat.2 : Int) := by simp only [d, Int.natCast_mul]
    have hsum : (1048576 * n) * 1048576 ≤ (hi - 1) * (d : Int) * 1048576 := by
      have hA : (hi - 1) * 1048576 * (d : Int) = (hi - 1) * (d : Int) * 1048576 := by ac_rfl
      have hB : (aU * bU + cU * 1048576) * (d : Int) =
          aU * bU * ((a.toRat.2 : Int) * (b.toRat.2 : Int)) * (c.toRat.2 : Int) +
          (cU * (c.toRat.2 : Int)) * (1048576 * ((a.toRat.2 : Int) * (b.toRat.2 : Int))) := by rw [hdI]; grind
      have hC : (1048576 * n) * 1048576 =
          (1048576 * 1048576) * (a.toRat.1 * b.toRat.1) * (c.toRat.2 : Int) +
          (1048576 * c.toRat.1) * (1048576 * ((a.toRat.2 : Int) * (b.toRat.2 : Int))) := by
        dsimp only [n]; simp only [Int.natCast_mul]; grind
      omega
    exact Int.le_of_mul_le_mul_right hsum (by decide)
  have hcap : n.natAbs < d * 2 ^ 4 := by
    have hdI : 0 < (d : Int) := Int.natCast_pos.mpr hd
    have hU1 := Int.mul_le_mul_of_nonneg_right hcap_hi (Int.le_of_lt hdI)
    omega
  exact raw64_round_nonneg_box20 n d ((FP.toD a).signbit != (FP.toD b).signbit && (FP.toD c).signbit)
    hi hd hnn hcap hhi20

private theorem f64_fma_signed_box20 (a b c : F64) (X Y L U lo hi : Int)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (ha : Box20 (-X) X a) (hb : Box20 (-Y) Y b) (hc : Box20 L U c)
    (hlo : (lo + 1) * 1048576 ≤ L * 1048576 - X * Y)
    (hhi : U * 1048576 + X * Y ≤ (hi - 1) * 1048576)
    (hLcap : -16777215 ≤ lo + 1) (hUcap : hi - 1 ≤ 16777215) :
    Box20 (f := FTy.f64.fmt) lo hi (Fl.ofF64 (Float.F64.fma (FP.toD a) (FP.toD b) (FP.toD c))) := by
  have ra := raw64_of_f64 a ha.1
  have rb := raw64_of_f64 b hb.1
  have rc := raw64_of_f64 c hc.1
  have hda := Int.natCast_pos.mpr (finite_denominator_positive a ha.1)
  have hdb := Int.natCast_pos.mpr (finite_denominator_positive b hb.1)
  have hdc := Int.natCast_pos.mpr (finite_denominator_positive c hc.1)
  have hd : 0 < a.toRat.2 * b.toRat.2 * c.toRat.2 :=
    Nat.mul_pos (Nat.mul_pos (finite_denominator_positive a ha.1) (finite_denominator_positive b hb.1))
      (finite_denominator_positive c hc.1)
  simp only [Float.F64.fma, ra.2.1, ra.2.2.1, rb.2.1, rb.2.2.1, rc.2.1, rc.2.2.1,
    Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
    ra.2.2.2.2, rb.2.2.2.2, rc.2.2.2.2]
  let n := a.toRat.1 * b.toRat.1 * (c.toRat.2 : Int) + c.toRat.1 * ((a.toRat.2 * b.toRat.2 : Nat) : Int)
  let d := a.toRat.2 * b.toRat.2 * c.toRat.2
  have ha_abs : 1048576 * (a.toRat.1.natAbs : Int) ≤ X * (a.toRat.2 : Int) := by
    have hL := ha.2.1; have hU := ha.2.2; rw [Int.neg_mul] at hL; omega
  have hb_abs : 1048576 * (b.toRat.1.natAbs : Int) ≤ Y * (b.toRat.2 : Int) := by
    have hL := hb.2.1; have hU := hb.2.2; rw [Int.neg_mul] at hL; omega
  have hab_abs : (1048576 * 1048576) * ((a.toRat.1 * b.toRat.1).natAbs : Int) ≤
      X * Y * ((a.toRat.2 : Int) * (b.toRat.2 : Int)) := by
    have h1 := Int.mul_le_mul_of_nonneg_right ha_abs (by omega : 0 ≤ 1048576 * (b.toRat.1.natAbs : Int))
    have h2 := Int.mul_le_mul_of_nonneg_left hb_abs (Int.mul_nonneg hX (Int.le_of_lt hda))
    rw [Int.natAbs_mul, Int.natCast_mul]
    calc
      (1048576 * 1048576) * ((a.toRat.1.natAbs : Int) * (b.toRat.1.natAbs : Int)) =
          (1048576 * (a.toRat.1.natAbs : Int)) * (1048576 * (b.toRat.1.natAbs : Int)) := by ac_rfl
      _ ≤ (X * (a.toRat.2 : Int)) * (1048576 * (b.toRat.1.natAbs : Int)) := h1
      _ ≤ (X * (a.toRat.2 : Int)) * (Y * (b.toRat.2 : Int)) := h2
      _ = X * Y * ((a.toRat.2 : Int) * (b.toRat.2 : Int)) := by ac_rfl
  have hab_L : -(X * Y * ((a.toRat.2 : Int) * (b.toRat.2 : Int))) ≤ (1048576 * 1048576) * (a.toRat.1 * b.toRat.1) := by
    have : -((a.toRat.1 * b.toRat.1).natAbs : Int) ≤ a.toRat.1 * b.toRat.1 := by omega
    have := Int.mul_le_mul_of_nonneg_left this (by decide : (0 : Int) ≤ 1048576 * 1048576)
    rw [Int.mul_neg] at this; omega
  have hab_U : (1048576 * 1048576) * (a.toRat.1 * b.toRat.1) ≤ X * Y * ((a.toRat.2 : Int) * (b.toRat.2 : Int)) := by
    have : a.toRat.1 * b.toRat.1 ≤ ((a.toRat.1 * b.toRat.1).natAbs : Int) := by omega
    have := Int.mul_le_mul_of_nonneg_left this (by decide : (0 : Int) ≤ 1048576 * 1048576)
    omega
  have hdI : (d : Int) = (a.toRat.2 : Int) * (b.toRat.2 : Int) * (c.toRat.2 : Int) := by simp only [d, Int.natCast_mul]
  have hlow : (lo + 1) * (d : Int) ≤ 1048576 * n := by
    have h1 := Int.mul_le_mul_of_nonneg_right hab_L (Int.le_of_lt hdc)
    have h2 := Int.mul_le_mul_of_nonneg_right hc.2.1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1048576)
      (Int.mul_nonneg (Int.le_of_lt hda) (Int.le_of_lt hdb)))
    have h3 := Int.mul_le_mul_of_nonneg_right hlo (Int.natCast_nonneg d)
    have hsum : (lo + 1) * (d : Int) * 1048576 ≤ (1048576 * n) * 1048576 := by
      dsimp only [n]; simp only [Int.natCast_mul]; rw [hdI] at h3; grind
    exact Int.le_of_mul_le_mul_right hsum (by decide)
  have hhigh : 1048576 * n ≤ (hi - 1) * (d : Int) := by
    have h1 := Int.mul_le_mul_of_nonneg_right hab_U (Int.le_of_lt hdc)
    have h2 := Int.mul_le_mul_of_nonneg_right hc.2.2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1048576)
      (Int.mul_nonneg (Int.le_of_lt hda) (Int.le_of_lt hdb)))
    have h3 := Int.mul_le_mul_of_nonneg_right hhi (Int.natCast_nonneg d)
    have hsum : (1048576 * n) * 1048576 ≤ (hi - 1) * (d : Int) * 1048576 := by
      dsimp only [n]; simp only [Int.natCast_mul]; rw [hdI] at h3; grind
    exact Int.le_of_mul_le_mul_right hsum (by decide)
  have hcap : n.natAbs < d * 2 ^ 4 := by
    have hdP : (0 : Int) < (d : Int) := Int.natCast_pos.mpr hd
    have h1 := Int.mul_le_mul_of_nonneg_right hLcap (Int.le_of_lt hdP)
    have h2 := Int.mul_le_mul_of_nonneg_right hUcap (Int.le_of_lt hdP)
    omega
  exact raw64_round_box20 n d ((FP.toD a).signbit != (FP.toD b).signbit && (FP.toD c).signbit) lo hi hd hcap hlow hhigh

private theorem f64_mul_pos_box20 (a b : F64) (aU bU hi : Int)
    (ha : Box20 0 aU a) (hb : Box20 0 bU b)
    (haU : 0 ≤ aU) (hbU : 0 ≤ bU)
    (hhi : aU * bU ≤ (hi - 1) * 1048576) (hcap_hi : hi - 1 ≤ 16777215) :
    Box20 (f := FTy.f64.fmt) 0 hi (Fl.ofF64 (Float.F64.mul (FP.toD a) (FP.toD b))) := by
  have ra := raw64_of_f64 a ha.1
  have rb := raw64_of_f64 b hb.1
  have hda := Int.natCast_pos.mpr (finite_denominator_positive a ha.1)
  have hdb := Int.natCast_pos.mpr (finite_denominator_positive b hb.1)
  have hd : 0 < a.toRat.2 * b.toRat.2 := Nat.mul_pos (finite_denominator_positive a ha.1) (finite_denominator_positive b hb.1)
  simp only [Float.F64.mul, ra.2.1, ra.2.2.1, rb.2.1, rb.2.2.1,
    Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
    ra.2.2.2.2, rb.2.2.2.2]
  let n := a.toRat.1 * b.toRat.1
  let d := a.toRat.2 * b.toRat.2
  have ha_nn : 0 ≤ a.toRat.1 := by have := ha.2.1; omega
  have hb_nn : 0 ≤ b.toRat.1 := by have := hb.2.1; omega
  have hnn : 0 ≤ n := Int.mul_nonneg ha_nn hb_nn
  have hab_hi : (1048576 * 1048576) * n ≤ aU * bU * (d : Int) := by
    have h1 := Int.mul_le_mul_of_nonneg_right ha.2.2 (by omega : 0 ≤ 1048576 * b.toRat.1)
    have h2 := Int.mul_le_mul_of_nonneg_left hb.2.2 (Int.mul_nonneg haU (Int.le_of_lt hda))
    have hdI : (d : Int) = (a.toRat.2 : Int) * (b.toRat.2 : Int) := by simp only [d, Int.natCast_mul]
    rw [hdI]
    calc
      (1048576 * 1048576) * n = (1048576 * a.toRat.1) * (1048576 * b.toRat.1) := by dsimp only [n]; ac_rfl
      _ ≤ (aU * (a.toRat.2 : Int)) * (1048576 * b.toRat.1) := h1
      _ ≤ (aU * (a.toRat.2 : Int)) * (bU * (b.toRat.2 : Int)) := h2
      _ = aU * bU * ((a.toRat.2 : Int) * (b.toRat.2 : Int)) := by ac_rfl
  have hhi20 : 1048576 * n ≤ (hi - 1) * (d : Int) := by
    have h3 := Int.mul_le_mul_of_nonneg_right hhi (Int.natCast_nonneg d)
    have hA : (hi - 1) * 1048576 * (d : Int) = (hi - 1) * (d : Int) * 1048576 := by ac_rfl
    have hC : (1048576 * 1048576) * n = (1048576 * n) * 1048576 := by ac_rfl
    have hmul : (1048576 * n) * 1048576 ≤ ((hi - 1) * (d : Int)) * 1048576 := by omega
    exact Int.le_of_mul_le_mul_right hmul (by decide)
  have hcap : n.natAbs < d * 2 ^ 4 := by
    have hdI : 0 < (d : Int) := Int.natCast_pos.mpr hd
    have hU1 := Int.mul_le_mul_of_nonneg_right hcap_hi (Int.le_of_lt hdI)
    omega
  exact raw64_round_nonneg_box20 n d ((FP.toD a).signbit != (FP.toD b).signbit) hi hd hnn hcap hhi20

private theorem f64_twoMul_err_box20 (a b : F64) (aU bU : Int)
    (ha : Box20 (-aU) aU a) (hb : Box20 (-bU) bU b)
    (haU : 0 ≤ aU) (hbU : 0 ≤ bU)
    (hprod_cap : aU * bU < 16777216 * 1048576) :
    let p : F64 := Fl.ofF64 (Float.F64.mul (FP.toD a) (FP.toD b))
    let err : F64 := Fl.ofF64 (Float.F64.fma (FP.toD a) (FP.toD b) (Float.F64.neg (FP.toD p)))
    Box20 (f := FTy.f64.fmt) (-2) 2 err := by
  have ra := raw64_of_f64 a ha.1
  have rb := raw64_of_f64 b hb.1
  have hda := Int.natCast_pos.mpr (finite_denominator_positive a ha.1)
  have hdb := Int.natCast_pos.mpr (finite_denominator_positive b hb.1)
  have hd : 0 < a.toRat.2 * b.toRat.2 := Nat.mul_pos (finite_denominator_positive a ha.1) (finite_denominator_positive b hb.1)
  let n := a.toRat.1 * b.toRat.1
  let d := a.toRat.2 * b.toRat.2
  have ha_abs : 1048576 * (a.toRat.1.natAbs : Int) ≤ aU * (a.toRat.2 : Int) := by
    have hL := ha.2.1; have hU := ha.2.2; rw [Int.neg_mul] at hL; omega
  have hb_abs : 1048576 * (b.toRat.1.natAbs : Int) ≤ bU * (b.toRat.2 : Int) := by
    have hL := hb.2.1; have hU := hb.2.2; rw [Int.neg_mul] at hL; omega
  have hprod_bound : (1048576 * 1048576) * (n.natAbs : Int) ≤ aU * bU * (d : Int) := by
    have h1 := Int.mul_le_mul_of_nonneg_right ha_abs (by omega : 0 ≤ 1048576 * (b.toRat.1.natAbs : Int))
    have h2 := Int.mul_le_mul_of_nonneg_left hb_abs (Int.mul_nonneg haU (Int.le_of_lt hda))
    have hdI : (d : Int) = (a.toRat.2 : Int) * (b.toRat.2 : Int) := by simp only [d, Int.natCast_mul]
    have hnI : (n.natAbs : Int) = (a.toRat.1.natAbs : Int) * (b.toRat.1.natAbs : Int) := by
      dsimp only [n]; rw [Int.natAbs_mul, Int.natCast_mul]
    rw [hdI, hnI]
    calc
      (1048576 * 1048576) * ((a.toRat.1.natAbs : Int) * (b.toRat.1.natAbs : Int)) =
          (1048576 * (a.toRat.1.natAbs : Int)) * (1048576 * (b.toRat.1.natAbs : Int)) := by ac_rfl
      _ ≤ (aU * (a.toRat.2 : Int)) * (1048576 * (b.toRat.1.natAbs : Int)) := h1
      _ ≤ (aU * (a.toRat.2 : Int)) * (bU * (b.toRat.2 : Int)) := h2
      _ = aU * bU * ((a.toRat.2 : Int) * (b.toRat.2 : Int)) := by ac_rfl
  have hcap : n.natAbs < d * 2 ^ 4 := by
    have hdI : 0 < (d : Int) := Int.natCast_pos.mpr hd
    have := Int.mul_le_mul_of_nonneg_right (show aU * bU ≤ 16777216 * 1048576 - 1 by omega) (Int.le_of_lt hdI)
    omega
  have hmul_eq : Float.F64.mul (FP.toD a) (FP.toD b) =
      Float.F64.roundRat n d (a.signbit != b.signbit) := by
    simp only [Float.F64.mul, ra.2.1, ra.2.2.1, rb.2.1, rb.2.2.1,
      Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
      ra.2.2.2.1, rb.2.2.2.1, ra.2.2.2.2, rb.2.2.2.2]; rfl
  let p : F64 := Fl.ofF64 (Float.F64.mul (FP.toD a) (FP.toD b))
  have hp_err : p.isfinite = true ∧
      1073741824 * (p.toRat.1 * (d : Int) - n * (p.toRat.2 : Int)).natAbs ≤ d * p.toRat.2 := by
    dsimp only [p]; rw [hmul_eq]
    by_cases hn0 : n = 0
    · rw [hn0]
      have hd0 : d ≠ 0 := by omega
      have hp0 : (Fl.ofF64 (Float.F64.roundRat 0 d (a.signbit != b.signbit)) : F64) =
          (Fl.zero (a.signbit != b.signbit) : F64) := by
        simp only [Float.F64.roundRat, beq_iff_eq, hd0, ite_false, ite_true, Binary64Rounding.ofF64_zero]; rfl
      rw [hp0]
      have hz : (Fl.zero (a.signbit != b.signbit) : F64).isfinite = true ∧
          (Fl.zero (a.signbit != b.signbit) : F64).toRat.1 = 0 := by cases (a.signbit != b.signbit) <;> decide
      refine ⟨hz.1, ?_⟩; rw [hz.2]; simp
    · by_cases hu : Float.F64.floorLog2Rat n.natAbs d < -1075
      · have hd0 : d ≠ 0 := by omega
        have hover : ¬ Float.F64.floorLog2Rat n.natAbs d ≥ 1024 := by omega
        have hp0 : (Fl.ofF64 (Float.F64.roundRat n d (a.signbit != b.signbit)) : F64) =
            (Fl.zero (decide (n < 0)) : F64) := by
          simp only [Float.F64.roundRat, beq_iff_eq, hd0, hn0, ite_false, hover, hu, ite_true,
            Binary64Rounding.ofF64_zero]; rfl
        rw [hp0]
        have hz : (Fl.zero (decide (n < 0)) : F64).isfinite = true ∧
            (Fl.zero (decide (n < 0)) : F64).toRat.1 = 0 := by cases decide (n < 0) <;> decide
        have hnorm := floorLog2Rat_bounds n.natAbs d (by omega) hd
        have heneg : ¬ Fl.floorLog2Rat n.natAbs d ≥ 0 := by
          change ¬ Float.F64.floorLog2Rat n.natAbs d ≥ 0; omega
        simp only [heneg, ite_false] at hnorm
        have hpow : 2 ^ 31 ≤ 2 ^ (-Fl.floorLog2Rat n.natAbs d).toNat :=
          Nat.pow_le_pow_right (by decide) (by change 31 ≤ (-Float.F64.floorLog2Rat n.natAbs d).toNat; omega)
        have hlt := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left n.natAbs hpow) hnorm.2
        refine ⟨hz.1, ?_⟩
        rw [hz.2]; simp only [Int.zero_mul, Int.zero_sub, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
        have := Nat.mul_le_mul_right (Fl.zero (decide (n < 0)) : F64).toRat.2 (show 1073741824 * n.natAbs ≤ d by omega)
        simpa only [Nat.mul_assoc] using this
      · rw [FloatOperations.ofF64_roundRat_above_underflow n d (a.signbit != b.signbit) hd hn0 (by omega)]
        have he := RoundBound.round_error_below_pow .f64 n d (a.signbit != b.signbit) 4 hd (by decide) hcap
        refine ⟨he.1, ?_⟩
        have : 1073741824 ≤ 2 ^ (FTy.f64.fmt.sb + 2 - 4) := by decide
        exact Nat.le_trans (Nat.mul_le_mul_right _ this) he.2
  have rp := raw64_of_f64 p hp_err.1
  have hnp := raw64_neg_props_any (FP.toD p)
  have hneg_p : Float.F64.isnan (Float.F64.neg (FP.toD p)) = false ∧
      Float.F64.isinf (Float.F64.neg (FP.toD p)) = false ∧
      (Float.F64.toRat (Float.F64.neg (FP.toD p))) = (-p.toRat.1, p.toRat.2) :=
    ⟨hnp.1.trans rp.2.1, hnp.2.1.trans rp.2.2.1,
      Prod.ext (hnp.2.2.2.2.2.1.trans (by rw [rp.2.2.2.2])) (hnp.2.2.2.2.2.2.trans (by rw [rp.2.2.2.2]))⟩
  change Box20 (f := FTy.f64.fmt) (-2) 2 (Fl.ofF64 (Float.F64.fma (FP.toD a) (FP.toD b) (Float.F64.neg (FP.toD p))))
  simp only [Float.F64.fma, ra.2.1, ra.2.2.1, rb.2.1, rb.2.2.1, hneg_p.1, hneg_p.2.1,
    Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
    ra.2.2.2.2, rb.2.2.2.2, hneg_p.2.2]
  let n_err := a.toRat.1 * b.toRat.1 * (p.toRat.2 : Int) + (-p.toRat.1) * ((a.toRat.2 * b.toRat.2 : Nat) : Int)
  let d_err := a.toRat.2 * b.toRat.2 * p.toRat.2
  have hd_err : 0 < d_err := Nat.mul_pos hd (finite_denominator_positive p hp_err.1)
  have herr_abs : 1073741824 * n_err.natAbs ≤ d_err := by
    have heq : n_err = -(p.toRat.1 * (d : Int) - n * (p.toRat.2 : Int)) := by
      dsimp only [n_err, n, d]; rw [Int.neg_mul]; omega
    rw [heq, Int.natAbs_neg]; exact hp_err.2
  change Box20 (f := FTy.f64.fmt) (-2) 2
    (Fl.ofF64 (Float.F64.roundRat n_err d_err ((FP.toD a).signbit != (FP.toD b).signbit && (Float.F64.neg (FP.toD p)).signbit)))
  exact raw64_round_box20 n_err d_err ((FP.toD a).signbit != (FP.toD b).signbit && (Float.F64.neg (FP.toD p)).signbit)
    (-2) 2 hd_err (by omega) (by omega) (by omega)

/-- For `|p|, |q| ≤ 4`: `sub q (sub (add p q) p)` lies in `Box20 (-2) 2`. -/
private theorem f64_twoSum_err_box20 (p q : F64)
    (hp : Box20 0 2097152 p) (hq : Box20 0 2097152 q) :
    let hi : F64 := Fl.ofF64 (Float.F64.add (FP.toD p) (FP.toD q))
    let d1 : F64 := Fl.ofF64 (Float.F64.sub (FP.toD hi) (FP.toD p))
    let d2 : F64 := Fl.ofF64 (Float.F64.sub (FP.toD q) (FP.toD d1))
    Box20 0 4194306 hi ∧ Box20 (-2) 2 d2 := by
  have rp := raw64_of_f64 p hp.1
  have rq := raw64_of_f64 q hq.1
  have hdp := finite_denominator_positive p hp.1
  have hdq := finite_denominator_positive q hq.1
  have hdpq : 0 < p.toRat.2 * q.toRat.2 := Nat.mul_pos hdp hdq
  let n_add := p.toRat.1 * (q.toRat.2 : Int) + q.toRat.1 * (p.toRat.2 : Int)
  let d_add := p.toRat.2 * q.toRat.2
  have hp_nn : 0 ≤ p.toRat.1 := by have := hp.2.1; omega
  have hq_nn : 0 ≤ q.toRat.1 := by have := hq.2.1; omega
  have hn_nn : 0 ≤ n_add := Int.add_nonneg (Int.mul_nonneg hp_nn (Int.natCast_nonneg _))
    (Int.mul_nonneg hq_nn (Int.natCast_nonneg _))
  have hn_hi : 1048576 * n_add ≤ 4194304 * (d_add : Int) := by
    have h1 := Int.mul_le_mul_of_nonneg_right hp.2.2 (Int.natCast_nonneg q.toRat.2)
    have h2 := Int.mul_le_mul_of_nonneg_right hq.2.2 (Int.natCast_nonneg p.toRat.2)
    dsimp only [n_add, d_add]; simp only [Int.natCast_mul]; grind
  have hcap_add : n_add.natAbs < d_add * 2 ^ 4 := by
    have := Int.natCast_pos.mpr hdpq; omega
  have hadd_eq : Float.F64.add (FP.toD p) (FP.toD q) =
      Float.F64.roundRat n_add d_add (p.signbit && q.signbit) := by
    simp only [Float.F64.add, rp.2.1, rp.2.2.1, rq.2.1, rq.2.2.1,
      Bool.false_and, Bool.false_eq_true, ite_false,
      rp.2.2.2.1, rq.2.2.2.1, rp.2.2.2.2, rq.2.2.2.2]; rfl
  let hi : F64 := Fl.ofF64 (Float.F64.add (FP.toD p) (FP.toD q))
  have hhi_box : Box20 0 4194306 hi := by
    dsimp only [hi]; rw [hadd_eq]
    exact raw64_round_nonneg_box20 n_add d_add (p.signbit && q.signbit) 4194306 hdpq hn_nn hcap_add (by omega)
  -- `|hi - (p + q)| ≤ 2^-30`:
  have hhi_err : 1073741824 * (hi.toRat.1 * (d_add : Int) - n_add * (hi.toRat.2 : Int)).natAbs ≤
      d_add * hi.toRat.2 := by
    dsimp only [hi]; rw [hadd_eq]
    by_cases hn0 : n_add = 0
    · rw [hn0]; have hd0 : d_add ≠ 0 := by omega
      have hp0 : (Fl.ofF64 (Float.F64.roundRat 0 d_add (p.signbit && q.signbit)) : F64) =
          (Fl.zero (p.signbit && q.signbit) : F64) := by
        simp only [Float.F64.roundRat, beq_iff_eq, hd0, ite_false, ite_true, Binary64Rounding.ofF64_zero]; rfl
      rw [hp0]
      have hz : (Fl.zero (p.signbit && q.signbit) : F64).toRat.1 = 0 := by cases (p.signbit && q.signbit) <;> decide
      rw [hz]; simp
    · by_cases hu : Float.F64.floorLog2Rat n_add.natAbs d_add < -1075
      · have hd0 : d_add ≠ 0 := by omega
        have hover : ¬ Float.F64.floorLog2Rat n_add.natAbs d_add ≥ 1024 := by omega
        have hp0 : (Fl.ofF64 (Float.F64.roundRat n_add d_add (p.signbit && q.signbit)) : F64) =
            (Fl.zero (decide (n_add < 0)) : F64) := by
          simp only [Float.F64.roundRat, beq_iff_eq, hd0, hn0, ite_false, hover, hu, ite_true,
            Binary64Rounding.ofF64_zero]; rfl
        rw [hp0]
        have hz : (Fl.zero (decide (n_add < 0)) : F64).toRat.1 = 0 := by cases decide (n_add < 0) <;> decide
        have hnorm := floorLog2Rat_bounds n_add.natAbs d_add (by omega) hdpq
        have heneg : ¬ Fl.floorLog2Rat n_add.natAbs d_add ≥ 0 := by
          change ¬ Float.F64.floorLog2Rat n_add.natAbs d_add ≥ 0; omega
        simp only [heneg, ite_false] at hnorm
        have hpow : 2 ^ 31 ≤ 2 ^ (-Fl.floorLog2Rat n_add.natAbs d_add).toNat :=
          Nat.pow_le_pow_right (by decide) (by change 31 ≤ (-Float.F64.floorLog2Rat n_add.natAbs d_add).toNat; omega)
        have hlt := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left n_add.natAbs hpow) hnorm.2
        rw [hz]; simp only [Int.zero_mul, Int.zero_sub, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
        have := Nat.mul_le_mul_right (Fl.zero (decide (n_add < 0)) : F64).toRat.2 (show 1073741824 * n_add.natAbs ≤ d_add by omega)
        simpa only [Nat.mul_assoc] using this
      · rw [FloatOperations.ofF64_roundRat_above_underflow n_add d_add (p.signbit && q.signbit) hdpq hn0 (by omega)]
        have he := RoundBound.round_error_below_pow .f64 n_add d_add (p.signbit && q.signbit) 4 hdpq (by decide) hcap_add
        have : 1073741824 ≤ 2 ^ (FTy.f64.fmt.sb + 2 - 4) := by decide
        exact Nat.le_trans (Nat.mul_le_mul_right _ this) he.2
  -- Step 2: `d1 = sub hi p` is within `2^-30` of `hi - p`, hence within `2^-29` of `q`!
  have rhi := raw64_of_f64 hi hhi_box.1
  have hnp := raw64_neg_props_any (FP.toD p)
  have hneg_p : Float.F64.isnan (Float.F64.neg (FP.toD p)) = false ∧
      Float.F64.isinf (Float.F64.neg (FP.toD p)) = false ∧
      Float.F64.toRat (Float.F64.neg (FP.toD p)) = (-p.toRat.1, p.toRat.2) :=
    ⟨hnp.1.trans rp.2.1, hnp.2.1.trans rp.2.2.1,
      Prod.ext (hnp.2.2.2.2.2.1.trans (by rw [rp.2.2.2.2])) (hnp.2.2.2.2.2.2.trans (by rw [rp.2.2.2.2]))⟩
  let n_s1 := hi.toRat.1 * (p.toRat.2 : Int) + (-p.toRat.1) * (hi.toRat.2 : Int)
  let d_s1 := hi.toRat.2 * p.toRat.2
  have hd_s1 : 0 < d_s1 := Nat.mul_pos (finite_denominator_positive hi hhi_box.1) hdp
  have hs1_eq : Float.F64.sub (FP.toD hi) (FP.toD p) =
      Float.F64.roundRat n_s1 d_s1 (hi.signbit && (Float.F64.neg (FP.toD p)).signbit) := by
    unfold Float.F64.sub
    simp only [Float.F64.add, rhi.2.1, rhi.2.2.1, rp.2.1, hneg_p.1, hneg_p.2.1,
      Bool.false_and, Bool.false_eq_true, ite_false,
      rhi.2.2.2.1, rhi.2.2.2.2, hneg_p.2.2]; rfl
  have hcap_s1 : n_s1.natAbs < d_s1 * 2 ^ 4 := by
    have h1 := Int.mul_le_mul_of_nonneg_right hhi_box.2.2 (Int.natCast_nonneg p.toRat.2)
    have h2 := Int.mul_le_mul_of_nonneg_right hp.2.2 (Int.natCast_nonneg hi.toRat.2)
    have h3 : 0 ≤ hi.toRat.1 := by have := hhi_box.2.1; omega
    have h4 := Int.natCast_pos.mpr hd_s1
    have hdI : (d_s1 : Int) = (hi.toRat.2 : Int) * (p.toRat.2 : Int) := Int.natCast_mul _ _
    have hhi_nn : 0 ≤ hi.toRat.1 * (p.toRat.2 : Int) := Int.mul_nonneg h3 (Int.natCast_nonneg _)
    have hp_nn2 : 0 ≤ p.toRat.1 * (hi.toRat.2 : Int) := Int.mul_nonneg hp_nn (Int.natCast_nonneg _)
    have hhi4 : 1048576 * (hi.toRat.1 * (p.toRat.2 : Int)) ≤ 4194306 * (d_s1 : Int) := by
      have hA : 1048576 * (hi.toRat.1 * (p.toRat.2 : Int)) = 1048576 * hi.toRat.1 * (p.toRat.2 : Int) := by ac_rfl
      have hB : 4194306 * (d_s1 : Int) = 4194306 * (hi.toRat.2 : Int) * (p.toRat.2 : Int) := by rw [hdI]; ac_rfl
      omega
    have hp2 : 1048576 * (p.toRat.1 * (hi.toRat.2 : Int)) ≤ 2097152 * (d_s1 : Int) := by
      have hA : 1048576 * (p.toRat.1 * (hi.toRat.2 : Int)) = 1048576 * p.toRat.1 * (hi.toRat.2 : Int) := by ac_rfl
      have hB : 2097152 * (d_s1 : Int) = 2097152 * (p.toRat.2 : Int) * (hi.toRat.2 : Int) := by rw [hdI]; ac_rfl
      omega
    have hns1 : n_s1 = hi.toRat.1 * (p.toRat.2 : Int) - p.toRat.1 * (hi.toRat.2 : Int) := by
      dsimp only [n_s1]; rw [Int.neg_mul]; omega
    omega
  let d1 : F64 := Fl.ofF64 (Float.F64.sub (FP.toD hi) (FP.toD p))
  have hd1_err : d1.isfinite = true ∧
      1073741824 * (d1.toRat.1 * (d_s1 : Int) - n_s1 * (d1.toRat.2 : Int)).natAbs ≤ d_s1 * d1.toRat.2 := by
    dsimp only [d1]; rw [hs1_eq]
    by_cases hn0 : n_s1 = 0
    · rw [hn0]; have hd0 : d_s1 ≠ 0 := by omega
      have hp0 : (Fl.ofF64 (Float.F64.roundRat 0 d_s1 (hi.signbit && (Float.F64.neg (FP.toD p)).signbit)) : F64) =
          (Fl.zero (hi.signbit && (Float.F64.neg (FP.toD p)).signbit) : F64) := by
        simp only [Float.F64.roundRat, beq_iff_eq, hd0, ite_false, ite_true, Binary64Rounding.ofF64_zero]; rfl
      rw [hp0]
      have hz : (Fl.zero (hi.signbit && (Float.F64.neg (FP.toD p)).signbit) : F64).isfinite = true ∧
          (Fl.zero (hi.signbit && (Float.F64.neg (FP.toD p)).signbit) : F64).toRat.1 = 0 := by
        cases (hi.signbit && (Float.F64.neg (FP.toD p)).signbit) <;> decide
      refine ⟨hz.1, ?_⟩; rw [hz.2]; simp
    · by_cases hu : Float.F64.floorLog2Rat n_s1.natAbs d_s1 < -1075
      · have hd0 : d_s1 ≠ 0 := by omega
        have hover : ¬ Float.F64.floorLog2Rat n_s1.natAbs d_s1 ≥ 1024 := by omega
        have hp0 : (Fl.ofF64 (Float.F64.roundRat n_s1 d_s1 (hi.signbit && (Float.F64.neg (FP.toD p)).signbit)) : F64) =
            (Fl.zero (decide (n_s1 < 0)) : F64) := by
          simp only [Float.F64.roundRat, beq_iff_eq, hd0, hn0, ite_false, hover, hu, ite_true,
            Binary64Rounding.ofF64_zero]; rfl
        rw [hp0]
        have hz : (Fl.zero (decide (n_s1 < 0)) : F64).isfinite = true ∧
            (Fl.zero (decide (n_s1 < 0)) : F64).toRat.1 = 0 := by cases decide (n_s1 < 0) <;> decide
        have hnorm := floorLog2Rat_bounds n_s1.natAbs d_s1 (by omega) hd_s1
        have heneg : ¬ Fl.floorLog2Rat n_s1.natAbs d_s1 ≥ 0 := by
          change ¬ Float.F64.floorLog2Rat n_s1.natAbs d_s1 ≥ 0; omega
        simp only [heneg, ite_false] at hnorm
        have hpow : 2 ^ 31 ≤ 2 ^ (-Fl.floorLog2Rat n_s1.natAbs d_s1).toNat :=
          Nat.pow_le_pow_right (by decide) (by change 31 ≤ (-Float.F64.floorLog2Rat n_s1.natAbs d_s1).toNat; omega)
        have hlt := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left n_s1.natAbs hpow) hnorm.2
        refine ⟨hz.1, ?_⟩
        rw [hz.2]; simp only [Int.zero_mul, Int.zero_sub, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
        have := Nat.mul_le_mul_right (Fl.zero (decide (n_s1 < 0)) : F64).toRat.2 (show 1073741824 * n_s1.natAbs ≤ d_s1 by omega)
        simpa only [Nat.mul_assoc] using this
      · rw [FloatOperations.ofF64_roundRat_above_underflow n_s1 d_s1 (hi.signbit && (Float.F64.neg (FP.toD p)).signbit) hd_s1 hn0 (by omega)]
        have he := RoundBound.round_error_below_pow .f64 n_s1 d_s1 (hi.signbit && (Float.F64.neg (FP.toD p)).signbit) 4 hd_s1 (by decide) hcap_s1
        refine ⟨he.1, ?_⟩
        have : 1073741824 ≤ 2 ^ (FTy.f64.fmt.sb + 2 - 4) := by decide
        exact Nat.le_trans (Nat.mul_le_mul_right _ this) he.2
  -- Combine `|hi - (p + q)| ≤ 2^-30` and `|d1 - (hi - p)| ≤ 2^-30` to get `|q - d1| ≤ 2^-29`!
  have hqd1_abs : 536870912 * (q.toRat.1 * (d1.toRat.2 : Int) - d1.toRat.1 * (q.toRat.2 : Int)).natAbs ≤
      q.toRat.2 * d1.toRat.2 := by
    have hId : (q.toRat.1 * (d1.toRat.2 : Int) - d1.toRat.1 * (q.toRat.2 : Int)) * ((hi.toRat.2 : Int) * (p.toRat.2 : Int)) =
        -(hi.toRat.1 * (d_add : Int) - n_add * (hi.toRat.2 : Int)) * (d1.toRat.2 : Int) -
        (d1.toRat.1 * (d_s1 : Int) - n_s1 * (d1.toRat.2 : Int)) * (q.toRat.2 : Int) := by
      dsimp only [n_add, d_add, n_s1, d_s1]; simp only [Int.natCast_mul]; grind
    have htri := Int.natAbs_sub_le
      (-(hi.toRat.1 * (d_add : Int) - n_add * (hi.toRat.2 : Int)) * (d1.toRat.2 : Int))
      ((d1.toRat.1 * (d_s1 : Int) - n_s1 * (d1.toRat.2 : Int)) * (q.toRat.2 : Int))
    rw [← hId] at htri
    simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] at htri
    have h1 := Nat.mul_le_mul_right d1.toRat.2 hhi_err
    have h2 := Nat.mul_le_mul_right q.toRat.2 hd1_err.2
    simp only [Nat.mul_assoc] at h1 h2
    have hpos_hp : 0 < hi.toRat.2 * p.toRat.2 := Nat.mul_pos (finite_denominator_positive hi hhi_box.1) hdp
    apply Nat.le_of_mul_le_mul_right _ hpos_hp
    have htot : 536870912 * ((q.toRat.1 * (d1.toRat.2 : Int) - d1.toRat.1 * (q.toRat.2 : Int)).natAbs * (hi.toRat.2 * p.toRat.2)) ≤
        (q.toRat.2 * d1.toRat.2) * (hi.toRat.2 * p.toRat.2) := by
      have hA : 2 * (536870912 * ((q.toRat.1 * (d1.toRat.2 : Int) - d1.toRat.1 * (q.toRat.2 : Int)).natAbs * (hi.toRat.2 * p.toRat.2))) ≤
          1073741824 * ((hi.toRat.1 * (d_add : Int) - n_add * (hi.toRat.2 : Int)).natAbs * d1.toRat.2) +
          1073741824 * ((d1.toRat.1 * (d_s1 : Int) - n_s1 * (d1.toRat.2 : Int)).natAbs * q.toRat.2) := by omega
      have hB : d_add * (hi.toRat.2 * d1.toRat.2) + d_s1 * (d1.toRat.2 * q.toRat.2) =
          2 * ((q.toRat.2 * d1.toRat.2) * (hi.toRat.2 * p.toRat.2)) := by
        dsimp only [d_add, d_s1]; grind
      omega
    simpa only [Nat.mul_assoc] using htot
  -- Step 3: `d2 = sub q d1` lies in `Box20 (-2) 2`!
  refine ⟨hhi_box, ?_⟩
  have rd1 := raw64_of_f64 d1 hd1_err.1
  have hnd1 := raw64_neg_props_any (FP.toD d1)
  have hneg_d1 : Float.F64.isnan (Float.F64.neg (FP.toD d1)) = false ∧
      Float.F64.isinf (Float.F64.neg (FP.toD d1)) = false ∧
      Float.F64.toRat (Float.F64.neg (FP.toD d1)) = (-d1.toRat.1, d1.toRat.2) :=
    ⟨hnd1.1.trans rd1.2.1, hnd1.2.1.trans rd1.2.2.1,
      Prod.ext (hnd1.2.2.2.2.2.1.trans (by rw [rd1.2.2.2.2])) (hnd1.2.2.2.2.2.2.trans (by rw [rd1.2.2.2.2]))⟩
  change Box20 (f := FTy.f64.fmt) (-2) 2 (Fl.ofF64 (Float.F64.sub (FP.toD q) (FP.toD d1)))
  unfold Float.F64.sub
  simp only [Float.F64.add, rq.2.1, rq.2.2.1, rd1.2.1, hneg_d1.1, hneg_d1.2.1,
    Bool.false_and, Bool.false_eq_true, ite_false,
    rq.2.2.2.2, hneg_d1.2.2]
  have hd2 : 0 < q.toRat.2 * d1.toRat.2 := Nat.mul_pos hdq (finite_denominator_positive d1 hd1_err.1)
  have hnum_eq : q.toRat.1 * (d1.toRat.2 : Int) + (-d1.toRat.1) * (q.toRat.2 : Int) =
      q.toRat.1 * (d1.toRat.2 : Int) - d1.toRat.1 * (q.toRat.2 : Int) := by rw [Int.neg_mul]; omega
  rw [hnum_eq]
  exact raw64_round_box20 (q.toRat.1 * (d1.toRat.2 : Int) - d1.toRat.1 * (q.toRat.2 : Int))
    (q.toRat.2 * d1.toRat.2) _ (-2) 2 hd2 (by omega) (by omega) (by omega)

/-! ## `coshKernel64`, `sinhKernel32`, `sinhKernel64`, `tanhKernel32`, `tanhKernel64` -/

private theorem sq64_le_one_box20 (x : F64) (hxf : x.isfinite = true) (hxb : x.toRat.1.natAbs ≤ x.toRat.2) :
    Box20 0 1048576 (FP.mul x x) := by
  have ra := raw64_of_f64 x hxf
  have hdx := finite_denominator_positive x hxf
  have hd : 0 < x.toRat.2 * x.toRat.2 := Nat.mul_pos hdx hdx
  have hsq_nn : 0 ≤ x.toRat.1 * x.toRat.1 := by
    by_cases h : 0 ≤ x.toRat.1; · exact Int.mul_nonneg h h
    · have := Int.mul_nonneg (show 0 ≤ -x.toRat.1 by omega) (show 0 ≤ -x.toRat.1 by omega)
      simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg] at this; exact this
  have hsq_le : x.toRat.1 * x.toRat.1 ≤ ((x.toRat.2 * x.toRat.2 : Nat) : Int) := by
    have h1 := Int.ofNat_le.mpr (Nat.mul_le_mul hxb hxb)
    rw [← Int.natAbs_mul, Int.natAbs_of_nonneg hsq_nn] at h1
    simpa only [Int.natCast_mul] using h1
  change Box20 0 1048576 (FP.ofD (Float.F64.mul (FP.toD x) (FP.toD x)))
  rw [ofD64]
  simp only [Float.F64.mul, ra.2.1, ra.2.2.1, Bool.false_and, Bool.and_false, Bool.false_or,
    Bool.false_eq_true, bne_self_eq_false, ite_false, ra.2.2.2.2]
  have hb := FloatOperations.raw_round_below (x.toRat.1 * x.toRat.1) (x.toRat.2 * x.toRat.2) hd hsq_nn hsq_le
  have hf := FloatOperations.below_finite .f64 _ hb
  have hnn := (finite_numerator_sign _ hf).1 hb.2.1
  have hrat1 := (UnitValue.le_one_iff .f64 _ hf hb.2.1).mp hb.2.2
  exact ⟨hf, by omega, by omega⟩

theorem coshKernel32_above (x2 : F32) (hx2 : Box32 0 8388608 x2) :
    FloatOperations.AboveOne (coshKernel32 x2) := by
  have hx2_sym : Box32 (-8388608) 8388608 x2 := ⟨hx2.1, by have := hx2.2.1; omega, hx2.2.2⟩
  have h4 : Box32 0 214 (FP.lit .f32 0x37d5e765) := by decide
  have h3 : Box32 11427 11864 (FP.muladd x2 (FP.lit .f32 0x37d5e765) (FP.lit .f32 0x3ab5f6cd)) :=
    horner_box32 8388608 214 11645 11646 11427 11864 x2 _ _ (by decide) hx2_sym h4 (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have h2 : Box32 337659 361396 (FP.muladd x2 _ (FP.lit .f32 0x3d2aaae6)) :=
    horner_box32 8388608 11864 349527 349528 337659 361396 x2 _ _ (by decide) hx2_sym
      ⟨h3.1, by have := h3.2.1; omega, h3.2.2⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : Box32 3832903 4555704 (FP.muladd x2 _ (FP.lit .f32 0x3effffff)) :=
    horner_box32 8388608 361396 4194303 4194304 3832903 4555704 x2 _ _ (by decide) hx2_sym
      ⟨h2.1, by have := h2.2.1; omega, h2.2.2⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  let acc1 := JuliaLean.MathCov.Exp.horner x2
    [FP.lit .f32 0x3effffff, FP.lit .f32 0x3d2aaae6, FP.lit .f32 0x3ab5f6cd, FP.lit .f32 0x37d5e765]
  have h1' : Box32 3832903 4555704 acc1 := h1
  obtain ⟨s, hs⟩ := fma32_eq_roundRat x2 acc1 (FP.lit .f32 0x3f800000) hx2.1 h1'.1 (by decide)
  have h1rat : (FP.lit .f32 0x3f800000).toRat = (8388608, 8388608) := by decide
  have hx2_nn : 0 ≤ x2.toRat.1 := by have := hx2.2.1; omega
  have ha_nn : 0 ≤ acc1.toRat.1 := by
    have := h1'.2.1; have := Int.natCast_pos.mpr (finite_denominator_positive acc1 h1'.1); omega
  have hprod_nn : 0 ≤ x2.toRat.1 * acc1.toRat.1 := Int.mul_nonneg hx2_nn ha_nn
  have hd := Nat.mul_pos (Nat.mul_pos (finite_denominator_positive x2 hx2.1)
    (finite_denominator_positive acc1 h1'.1)) (by decide : 0 < (FP.lit .f32 0x3f800000).toRat.2)
  have hnum_ge : ((x2.toRat.2 * acc1.toRat.2 * (FP.lit .f32 0x3f800000).toRat.2 : Nat) : Int) ≤
      x2.toRat.1 * acc1.toRat.1 * ((FP.lit .f32 0x3f800000).toRat.2 : Int) +
        (FP.lit .f32 0x3f800000).toRat.1 * ((x2.toRat.2 * acc1.toRat.2 : Nat) : Int) := by
    rw [h1rat]; simp only [Int.natCast_mul]; omega
  change FloatOperations.AboveOne (FP.fma x2 acc1 (FP.lit .f32 0x3f800000))
  rw [hs]
  let num := x2.toRat.1 * acc1.toRat.1 * ((FP.lit .f32 0x3f800000).toRat.2 : Int) +
      (FP.lit .f32 0x3f800000).toRat.1 * ((x2.toRat.2 * acc1.toRat.2 : Nat) : Int)
  have hc := RationalRounding.roundRat_class .f32 num
    (x2.toRat.2 * acc1.toRat.2 * (FP.lit .f32 0x3f800000).toRat.2) s hd
  have hpos : 0 < num := by
    have := Int.natCast_pos.mpr hd; dsimp only [num]; omega
  exact ⟨hc.1, hc.2.trans (by simp [show num ≠ 0 by omega, show ¬ num < 0 by omega]),
    RationalOrder.roundRat_at_least_one .f32 num _ s hd hnum_ge⟩

theorem coshKernel64_above (x2 : F64) (hx2 : Box20 0 1048576 x2) :
    FloatOperations.AboveOne (coshKernel64 x2) := by
  have hx_eq : FP.to64 x2 = FP.toD x2 := by rw [toD64]; rfl
  have h7 : Box20 (f := FTy.f64.fmt) 0 1 (Fl.ofF64 (MathFuncs.lit 0x3da9a5ee33f739c4)) := box20_double (by decide)
  have s6 := f64_fma_pos_box20 x2 _ (Fl.ofF64 (MathFuncs.lit 0x3e21ee283256325f)) 1048576 1 1 4
    hx2 h7 (box20_double (by decide)) (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at s6
  have s5 := f64_fma_pos_box20 x2 _ (Fl.ofF64 (MathFuncs.lit 0x3e927e50e2faf774)) 1048576 4 1 7
    hx2 s6 (box20_double (by decide)) (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at s5
  have s4 := f64_fma_pos_box20 x2 _ (Fl.ofF64 (MathFuncs.lit 0x3efa01a017cf8fee)) 1048576 7 27 36
    hx2 s5 (box20_double (by decide)) (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at s4
  have s3 := f64_fma_pos_box20 x2 _ (Fl.ofF64 (MathFuncs.lit 0x3f56c16c16c3a8b9)) 1048576 36 1457 1495
    hx2 s4 (box20_double (by decide)) (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at s3
  have s2 := f64_fma_pos_box20 x2 _ (Fl.ofF64 (MathFuncs.lit 0x3fa5555555555318)) 1048576 1495 43691 45188
    hx2 s3 (box20_double (by decide)) (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at s2
  have s1 := f64_fma_pos_box20 x2 _ (Fl.ofF64 (MathFuncs.lit 0x3fe0000000000002)) 1048576 45188 524289 569479
    hx2 s2 (box20_double (by decide)) (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at s1
  let acc1_raw := MathFuncs.horner (FP.to64 x2) [
    MathFuncs.lit 0x3fe0000000000002, MathFuncs.lit 0x3fa5555555555318,
    MathFuncs.lit 0x3f56c16c16c3a8b9, MathFuncs.lit 0x3efa01a017cf8fee,
    MathFuncs.lit 0x3e927e50e2faf774, MathFuncs.lit 0x3e21ee283256325f,
    MathFuncs.lit 0x3da9a5ee33f739c4]
  let acc1 : F64 := Fl.ofF64 acc1_raw
  have hacc1 : Box20 0 569479 acc1 := by
    simpa only [acc1, acc1_raw, MathFuncs.horner, Float.F64.muladd, hx_eq] using s1
  have ra := raw64_of_f64 x2 hx2.1
  have rb := raw64_of_f64 acc1 hacc1.1
  dsimp only [acc1] at rb; rw [of_to64] at rb
  have h1raw : Float.F64.isnan (MathFuncs.lit 0x3ff0000000000000) = false ∧
      Float.F64.isinf (MathFuncs.lit 0x3ff0000000000000) = false ∧
      Float.F64.toRat (MathFuncs.lit 0x3ff0000000000000) = (4503599627370496, 4503599627370496) := by decide
  have hnn_a : 0 ≤ x2.toRat.1 := by have := hx2.2.1; omega
  have hnn_b : 0 ≤ acc1.toRat.1 := by have := hacc1.2.1; omega
  have hd := Nat.mul_pos (Nat.mul_pos (finite_denominator_positive x2 hx2.1)
    (finite_denominator_positive acc1 hacc1.1)) (by decide : 0 < 4503599627370496)
  change FloatOperations.AboveOne (T := .f64) (Fl.ofF64 (Float.F64.muladd (FP.to64 x2) acc1_raw (MathFuncs.lit 0x3ff0000000000000)))
  rw [hx_eq]
  simp only [Float.F64.muladd, Float.F64.fma, ra.2.1, ra.2.2.1, rb.2.1, rb.2.2.1, h1raw.1, h1raw.2.1,
    Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
    ra.2.2.2.2, rb.2.2.2.2, h1raw.2.2]
  exact FloatOperations.raw_round_above _ _ _ hd (by
    have hprod := Int.mul_nonneg hnn_a hnn_b
    change ((x2.toRat.2 * acc1.toRat.2 * 4503599627370496 : Nat) : Int) ≤
      x2.toRat.1 * acc1.toRat.1 * 4503599627370496 + 4503599627370496 * ((x2.toRat.2 * acc1.toRat.2 : Nat) : Int)
    simp only [Int.natCast_mul]; omega)

private theorem fma32_pos_le (x y z : F32) (X Y Z B : Nat)
    (hx : x.isfinite = true ∧ 0 ≤ x.toRat.1 ∧ x.toRat.1 ≤ (X : Int) * (x.toRat.2 : Int))
    (hy : y.isfinite = true ∧ 0 ≤ y.toRat.1 ∧ y.toRat.1 ≤ (Y : Int) * (y.toRat.2 : Int))
    (hz : z.isfinite = true ∧ 0 < z.toRat.1 ∧ z.toRat.1 ≤ (Z : Int) * (z.toRat.2 : Int))
    (hB : X * Y + Z + 1 ≤ B) (hBcap : B ≤ 4000000) :
    let r := FP.muladd x y z
    r.isfinite = true ∧ r.signbit = false ∧ 0 ≤ r.toRat.1 ∧ r.toRat.1 ≤ (B : Int) * (r.toRat.2 : Int) := by
  obtain ⟨s, hs⟩ := fma32_eq_roundRat x y z hx.1 hy.1 hz.1
  let n := x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int) + z.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int)
  let d := x.toRat.2 * y.toRat.2 * z.toRat.2
  have hdx := finite_denominator_positive x hx.1
  have hdy := finite_denominator_positive y hy.1
  have hdz := finite_denominator_positive z hz.1
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos hdx hdy) hdz
  have hpos : 0 < n := by
    have h1 := Int.mul_nonneg (Int.mul_nonneg hx.2.1 hy.2.1) (Int.natCast_nonneg z.toRat.2)
    have h2 := Int.mul_pos hz.2.1 (Int.natCast_pos.mpr (Nat.mul_pos hdx hdy))
    omega
  have hxy : x.toRat.1 * y.toRat.1 ≤ ((X * Y : Nat) : Int) * ((x.toRat.2 * y.toRat.2 : Nat) : Int) := by
    have h1 := Int.mul_le_mul_of_nonneg_right hx.2.2 hy.2.1
    have h2 := Int.mul_le_mul_of_nonneg_left hy.2.2 (Int.mul_nonneg (Int.natCast_nonneg X) (Int.natCast_nonneg x.toRat.2))
    simp only [Int.natCast_mul]
    calc
      x.toRat.1 * y.toRat.1 ≤ ((X : Int) * (x.toRat.2 : Int)) * y.toRat.1 := h1
      _ ≤ ((X : Int) * (x.toRat.2 : Int)) * ((Y : Int) * (y.toRat.2 : Int)) := h2
      _ = ((X : Int) * (Y : Int)) * ((x.toRat.2 : Int) * (y.toRat.2 : Int)) := by ac_rfl
  have hle : n ≤ ((X * Y + Z : Nat) : Int) * (d : Int) := by
    have h1 := Int.mul_le_mul_of_nonneg_right hxy (Int.natCast_nonneg z.toRat.2)
    have h2 := Int.mul_le_mul_of_nonneg_right hz.2.2 (Int.natCast_nonneg (x.toRat.2 * y.toRat.2))
    simp only [d, Int.natCast_add, Int.natCast_mul] at h1 h2 ⊢
    dsimp only [n]; simp only [Int.natCast_mul]; grind
  have hcap : n.natAbs < d * 2 ^ 22 := by
    have hleC : ((X * Y + Z : Nat) : Int) ≤ 3999999 := by omega
    have := Int.mul_le_mul_of_nonneg_right hleC (Int.natCast_nonneg d)
    omega
  have herr := RoundBound.round_error_below_pow .f32 n d s 22 hd (by decide) hcap
  change (FP.fma x y z).isfinite = true ∧ (FP.fma x y z).signbit = false ∧
    0 ≤ (FP.fma x y z).toRat.1 ∧ (FP.fma x y z).toRat.1 ≤ (B : Int) * ((FP.fma x y z).toRat.2 : Int)
  rw [hs]
  have hrf := herr.1
  have hr_s : (Fl.roundRat n d s : F32).signbit = false := by
    have hcls := RationalRounding.roundRat_class .f32 n d s hd
    exact hcls.2.trans (by simp [show n ≠ 0 by omega, show ¬ n < 0 by omega])
  have hr_nn := (finite_numerator_sign _ hrf).1 hr_s
  refine ⟨hrf, hr_s, hr_nn, ?_⟩
  have heI := Int.ofNat_le.mpr herr.2
  simp only [Int.natCast_mul] at heI
  have hdiff : (Fl.roundRat n d s : F32).toRat.1 * (d : Int) - n * ((Fl.roundRat n d s : F32).toRat.2 : Int) ≤
      (((Fl.roundRat n d s : F32).toRat.1 * (d : Int) - n * ((Fl.roundRat n d s : F32).toRat.2 : Int)).natAbs : Int) := by omega
  have hmul := Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg (Fl.roundRat n d s : F32).toRat.2)
  have hbound : (Fl.roundRat n d s : F32).toRat.1 * (d : Int) ≤ (B : Int) * ((Fl.roundRat n d s : F32).toRat.2 : Int) * (d : Int) := by
    have hB1 : ((X * Y + Z : Nat) : Int) + 1 ≤ (B : Int) := by omega
    have hBmul := Int.mul_le_mul_of_nonneg_right hB1 (Int.mul_nonneg (Int.natCast_nonneg d) (Int.natCast_nonneg (Fl.roundRat n d s : F32).toRat.2))
    have hpow_ge : (1 : Int) ≤ ((2 ^ (25 - 22) : Nat) : Int) := by decide
    have herr1 : (((Fl.roundRat n d s : F32).toRat.1 * (d : Int) - n * ((Fl.roundRat n d s : F32).toRat.2 : Int)).natAbs : Int) ≤
        (d : Int) * ((Fl.roundRat n d s : F32).toRat.2 : Int) := by
      have hmul_p := Int.mul_le_mul_of_nonneg_right hpow_ge
        (Int.natCast_nonneg ((Fl.roundRat n d s : F32).toRat.1 * (d : Int) - n * ((Fl.roundRat n d s : F32).toRat.2 : Int)).natAbs)
      have hpow4 : ((2 ^ (25 - 22) : Nat) : Int) = ((2 ^ (FTy.f32.fmt.sb + 2 - 22) : Nat) : Int) := by decide
      rw [hpow4] at hmul_p
      omega
    grind
  exact Int.le_of_mul_le_mul_right hbound (Int.natCast_pos.mpr hd)

private theorem fma32_pos_ge_one (x y : F32)
    (hx : x.isfinite = true ∧ 0 ≤ x.toRat.1) (hy : y.isfinite = true ∧ 0 ≤ y.toRat.1) :
    FloatOperations.AboveOne (FP.muladd x y (FP.lit .f32 0x3f800000)) := by
  obtain ⟨s, hs⟩ := fma32_eq_roundRat x y (FP.lit .f32 0x3f800000) hx.1 hy.1 (by decide)
  have h1r : (FP.lit .f32 0x3f800000).toRat = (8388608, 8388608) := by decide
  have hd := Nat.mul_pos (Nat.mul_pos (finite_denominator_positive x hx.1)
    (finite_denominator_positive y hy.1)) (by decide : 0 < (FP.lit .f32 0x3f800000).toRat.2)
  have hprod := Int.mul_nonneg hx.2 hy.2
  have hge : ((x.toRat.2 * y.toRat.2 * (FP.lit .f32 0x3f800000).toRat.2 : Nat) : Int) ≤
      x.toRat.1 * y.toRat.1 * ((FP.lit .f32 0x3f800000).toRat.2 : Int) +
        (FP.lit .f32 0x3f800000).toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int) := by
    rw [h1r]; simp only [Int.natCast_mul]; omega
  change FloatOperations.AboveOne (FP.fma x y (FP.lit .f32 0x3f800000))
  rw [hs]
  let num := x.toRat.1 * y.toRat.1 * ((FP.lit .f32 0x3f800000).toRat.2 : Int) +
      (FP.lit .f32 0x3f800000).toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int)
  have hc := RationalRounding.roundRat_class .f32 num
    (x.toRat.2 * y.toRat.2 * (FP.lit .f32 0x3f800000).toRat.2) s hd
  have hpos : 0 < num := by
    have := Int.natCast_pos.mpr hd; dsimp only [num]; omega
  exact ⟨hc.1, hc.2.trans (by simp [show num ≠ 0 by omega, show ¬ num < 0 by omega]),
    RationalOrder.roundRat_at_least_one .f32 num _ s hd hge⟩

private theorem sq32_bound (x : F32) (B : Nat) (hxf : x.isfinite = true)
    (hxb : x.toRat.1.natAbs ≤ B * x.toRat.2) (hB : B ≤ 3) :
    let x2 := FP.mul x x
    x2.isfinite = true ∧ x2.signbit = false ∧ 0 ≤ x2.toRat.1 ∧
      x2.toRat.1 ≤ ((B * B + 1 : Nat) : Int) * (x2.toRat.2 : Int) := by
  have hmul := RoundBound.mul32_eq_roundRat x x hxf hxf
  have hdx := finite_denominator_positive x hxf
  have hd : 0 < x.toRat.2 * x.toRat.2 := Nat.mul_pos hdx hdx
  have hsq_nn : 0 ≤ x.toRat.1 * x.toRat.1 := by
    by_cases h : 0 ≤ x.toRat.1; · exact Int.mul_nonneg h h
    · have := Int.mul_nonneg (show 0 ≤ -x.toRat.1 by omega) (show 0 ≤ -x.toRat.1 by omega)
      simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg] at this; exact this
  have hsq_nat : (x.toRat.1 * x.toRat.1).natAbs ≤ (B * B) * (x.toRat.2 * x.toRat.2) := by
    rw [Int.natAbs_mul]
    calc
      x.toRat.1.natAbs * x.toRat.1.natAbs ≤ (B * x.toRat.2) * (B * x.toRat.2) := Nat.mul_le_mul hxb hxb
      _ = (B * B) * (x.toRat.2 * x.toRat.2) := by ac_rfl
  have hsq_le : x.toRat.1 * x.toRat.1 ≤ ((B * B : Nat) : Int) * ((x.toRat.2 * x.toRat.2 : Nat) : Int) := by
    have h1 := Int.ofNat_le.mpr hsq_nat
    rw [Int.natAbs_of_nonneg hsq_nn] at h1
    simpa only [Int.natCast_mul] using h1
  have hcap : (x.toRat.1 * x.toRat.1).natAbs < (x.toRat.2 * x.toRat.2) * 2 ^ 4 := by
    have hBB : B * B ≤ 9 := by
      cases hB0 : B with
      | zero => decide
      | succ b1 => cases b1 with | zero => decide | succ b2 => cases b2 with | zero => decide | succ b3 => cases b3 with | zero => decide | succ _ => omega
    have := Nat.mul_le_mul_right (x.toRat.2 * x.toRat.2) hBB
    omega
  have herr := RoundBound.round_error_below_pow .f32 (x.toRat.1 * x.toRat.1) (x.toRat.2 * x.toRat.2) false 4 hd (by decide) hcap
  have hcls := RationalRounding.roundRat_class .f32 (x.toRat.1 * x.toRat.1) (x.toRat.2 * x.toRat.2) false hd
  dsimp only; rw [hmul, bne_self_eq_false]
  have hs : (Fl.roundRat (x.toRat.1 * x.toRat.1) (x.toRat.2 * x.toRat.2) false : F32).signbit = false :=
    hcls.2.trans (by by_cases h0 : x.toRat.1 * x.toRat.1 = 0 <;> simp [h0, show ¬ x.toRat.1 * x.toRat.1 < 0 by omega])
  have hnn := (finite_numerator_sign _ herr.1).1 hs
  refine ⟨herr.1, hs, hnn, ?_⟩
  let r : F32 := Fl.roundRat (x.toRat.1 * x.toRat.1) (x.toRat.2 * x.toRat.2) false
  let d := x.toRat.2 * x.toRat.2
  have heI := Int.ofNat_le.mpr herr.2
  simp only [Int.natCast_mul] at heI
  have hpow_ge : (1 : Int) ≤ ((2 ^ (FTy.f32.fmt.sb + 2 - 4) : Nat) : Int) := by decide
  have herr1 : ((r.toRat.1 * (d : Int) - x.toRat.1 * x.toRat.1 * (r.toRat.2 : Int)).natAbs : Int) ≤
      (d : Int) * (r.toRat.2 : Int) := by
    have heI' : ((2 ^ (FTy.f32.fmt.sb + 2 - 4) : Nat) : Int) *
        ((r.toRat.1 * (d : Int) - x.toRat.1 * x.toRat.1 * (r.toRat.2 : Int)).natAbs : Int) ≤
        (d : Int) * (r.toRat.2 : Int) := by
      have h' := Int.ofNat_le.mpr herr.2
      rw [Int.natCast_mul, Int.natCast_mul] at h'
      exact h'
    have hmul_p := Int.mul_le_mul_of_nonneg_right hpow_ge
      (Int.natCast_nonneg (r.toRat.1 * (d : Int) - x.toRat.1 * x.toRat.1 * (r.toRat.2 : Int)).natAbs)
    omega
  have hmul_le := Int.mul_le_mul_of_nonneg_right hsq_le (Int.natCast_nonneg r.toRat.2)
  have hbound : r.toRat.1 * (d : Int) ≤ ((B * B + 1 : Nat) : Int) * (r.toRat.2 : Int) * (d : Int) := by
    simp only [Int.natCast_add]
    have hdiff : r.toRat.1 * (d : Int) - x.toRat.1 * x.toRat.1 * (r.toRat.2 : Int) ≤
        ((r.toRat.1 * (d : Int) - x.toRat.1 * x.toRat.1 * (r.toRat.2 : Int)).natAbs : Int) := by omega
    grind
  exact Int.le_of_mul_le_mul_right hbound (Int.natCast_pos.mpr hd)

private theorem sq32_le_one (x : F32) (hxf : x.isfinite = true) (hxb : x.toRat.1.natAbs ≤ x.toRat.2) :
    Box32 0 8388608 (FP.mul x x) := by
  have hmul := RoundBound.mul32_eq_roundRat x x hxf hxf
  have hdx := finite_denominator_positive x hxf
  have hd : 0 < x.toRat.2 * x.toRat.2 := Nat.mul_pos hdx hdx
  have hsq_nn : 0 ≤ x.toRat.1 * x.toRat.1 := by
    by_cases h : 0 ≤ x.toRat.1; · exact Int.mul_nonneg h h
    · have := Int.mul_nonneg (show 0 ≤ -x.toRat.1 by omega) (show 0 ≤ -x.toRat.1 by omega)
      simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg] at this; exact this
  have hsq_le : x.toRat.1 * x.toRat.1 ≤ ((x.toRat.2 * x.toRat.2 : Nat) : Int) := by
    have h1 := Int.ofNat_le.mpr (Nat.mul_le_mul hxb hxb)
    rw [← Int.natAbs_mul, Int.natAbs_of_nonneg hsq_nn] at h1
    simpa only [Int.natCast_mul] using h1
  rw [hmul, bne_self_eq_false]
  have hle1 := RationalOrder.roundRat_at_most_one .f32 (x.toRat.1 * x.toRat.1) (x.toRat.2 * x.toRat.2) hd hsq_nn hsq_le
  have hcls := RationalRounding.roundRat_class .f32 (x.toRat.1 * x.toRat.1) (x.toRat.2 * x.toRat.2) false hd
  have hs : (Fl.roundRat (x.toRat.1 * x.toRat.1) (x.toRat.2 * x.toRat.2) false : F32).signbit = false :=
    hcls.2.trans (by by_cases h0 : x.toRat.1 * x.toRat.1 = 0 <;> simp [h0, show ¬ x.toRat.1 * x.toRat.1 < 0 by omega])
  have hf := FloatOperations.below_finite .f32 _ ⟨hcls.1, hs, hle1⟩
  have hnn := (finite_numerator_sign _ hf).1 hs
  have hrat1 := (UnitValue.le_one_iff .f32 _ hf hs).mp hle1
  exact ⟨hf, by omega, by omega⟩

theorem sinhKernel16_class (x : F32) (hxf : x.isfinite = true)
    (hxb : x.toRat.1.natAbs ≤ 3 * x.toRat.2) :
    (sinhKernel16 x).isnan = false ∧ (sinhKernel16 x).signbit = x.signbit := by
  have hx2 := sq32_bound x 3 hxf hxb (by decide)
  have h6 : (FP.lit .f32 0x2f32c819).isfinite = true ∧ 0 ≤ (FP.lit .f32 0x2f32c819).toRat.1 ∧
      (FP.lit .f32 0x2f32c819).toRat.1 ≤ (1 : Int) * ((FP.lit .f32 0x2f32c819).toRat.2 : Int) := by decide
  have h5 := fma32_pos_le (FP.mul x x) (FP.lit .f32 0x2f32c819) (FP.lit .f32 0x32d7fae6) 10 1 1 12
    ⟨hx2.1, hx2.2.2.1, hx2.2.2.2⟩ h6 (by decide) (by decide) (by decide)
  have h4 := fma32_pos_le (FP.mul x x) _ (FP.lit .f32 0x3638ec0e) 10 12 1 122
    ⟨hx2.1, hx2.2.2.1, hx2.2.2.2⟩ ⟨h5.1, h5.2.2.1, h5.2.2.2⟩ (by decide) (by decide) (by decide)
  have h3 := fma32_pos_le (FP.mul x x) _ (FP.lit .f32 0x39500c48) 10 122 1 1222
    ⟨hx2.1, hx2.2.2.1, hx2.2.2.2⟩ ⟨h4.1, h4.2.2.1, h4.2.2.2⟩ (by decide) (by decide) (by decide)
  have h2 := fma32_pos_le (FP.mul x x) _ (FP.lit .f32 0x3c08888c) 10 1222 1 12222
    ⟨hx2.1, hx2.2.2.1, hx2.2.2.2⟩ ⟨h3.1, h3.2.2.1, h3.2.2.2⟩ (by decide) (by decide) (by decide)
  have h1 := fma32_pos_le (FP.mul x x) _ (FP.lit .f32 0x3e2aaaab) 10 12222 1 122222
    ⟨hx2.1, hx2.2.2.1, hx2.2.2.2⟩ ⟨h2.1, h2.2.2.1, h2.2.2.2⟩ (by decide) (by decide) (by decide)
  have hres := fma32_pos_le (FP.mul x x) _ (FP.lit .f32 0x3f800000) 10 122222 1 1222222
    ⟨hx2.1, hx2.2.2.1, hx2.2.2.2⟩ ⟨h1.1, h1.2.2.1, h1.2.2.2⟩ (by decide) (by decide) (by decide)
  have hres1 := fma32_pos_ge_one (FP.mul x x) _ ⟨hx2.1, hx2.2.2.1⟩ ⟨h1.1, h1.2.2.1⟩
  let res := JuliaLean.MathCov.Exp.horner (FP.mul x x) [
    FP.lit .f32 0x3f800000, FP.lit .f32 0x3e2aaaab, FP.lit .f32 0x3c08888c,
    FP.lit .f32 0x39500c48, FP.lit .f32 0x3638ec0e, FP.lit .f32 0x32d7fae6,
    FP.lit .f32 0x2f32c819]
  have hres' : res.isfinite = true ∧ res.signbit = false ∧ 0 ≤ res.toRat.1 ∧
      res.toRat.1 ≤ (1222222 : Int) * (res.toRat.2 : Int) := hres
  have hres1' : FloatOperations.AboveOne res := hres1
  have hres_pos : 0 < res.toRat.1 := by
    have h1 := (UnitValue.one_le_iff .f32 res hres'.1 hres'.2.1).mp hres1'.2.2
    have hd := Int.natCast_pos.mpr (finite_denominator_positive res hres'.1)
    omega
  have hmul : (FP.mul res x).isnan = false ∧ (FP.mul res x).signbit = x.signbit := by
    rw [RoundBound.mul32_eq_roundRat res x hres'.1 hxf, hres'.2.1, Bool.false_bne]
    have hd := Nat.mul_pos (finite_denominator_positive res hres'.1) (finite_denominator_positive x hxf)
    have hc := RationalRounding.roundRat_class .f32 (res.toRat.1 * x.toRat.1) (res.toRat.2 * x.toRat.2) x.signbit hd
    refine ⟨hc.1, hc.2.trans ?_⟩
    by_cases hx0 : x.toRat.1 = 0
    · simp [hx0]
    · have hp_ne : res.toRat.1 * x.toRat.1 ≠ 0 := Int.mul_ne_zero (by omega) hx0
      have hsign_eq : decide (res.toRat.1 * x.toRat.1 < 0) = x.signbit := by
        cases hxs : x.signbit
        · have hxnn := (finite_numerator_sign x hxf).1 hxs
          have : 0 ≤ res.toRat.1 * x.toRat.1 := Int.mul_nonneg (by omega) hxnn
          exact decide_eq_false (by omega)
        · have hxnp := (finite_numerator_sign x hxf).2 hxs
          have : res.toRat.1 * x.toRat.1 < 0 := Int.mul_neg_of_pos_of_neg hres_pos (by omega)
          exact decide_eq_true this
      simp [hp_ne, hsign_eq]
  have hconv := RationalRounding.convert_class .f32 .f16 (FP.mul res x) hmul.1
  exact ⟨hconv.1, hconv.2.trans hmul.2⟩

theorem sinhKernel32_class (x : F32) (hxf : x.isfinite = true)
    (hxb : x.toRat.1.natAbs ≤ 3 * x.toRat.2) :
    (sinhKernel32 x).isnan = false ∧ (sinhKernel32 x).signbit = x.signbit := by
  have hwx := RoundBound.widen32_exact x hxf
  have hx64_sign : (FP.toD x).signbit = x.signbit := by
    have hconv := RationalRounding.convert_class .f32 .f64 x (UnitValue.finite_not_nan x hxf)
    exact (Binary64Rounding.toF64_signbit _).trans hconv.2
  let x64F : F64 := Fl.ofF64 (FP.toD x)
  have hx64_f : x64F.isfinite = true := (Binary64Rounding.ofF64_isfinite _).trans hwx.1
  have hx64_rat : x64F.toRat.1.natAbs ≤ 3 * x64F.toRat.2 := by
    have hEq := congrArg Int.natAbs hwx.2
    have htr : x64F.toRat = (FP.toD x).toRat := UnitValue.ofF64_toRat (FP.toD x)
    rw [htr]
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at hEq
    have hxd := finite_denominator_positive x hxf
    apply Nat.le_of_mul_le_mul_right _ hxd
    rw [hEq]
    calc
      x.toRat.1.natAbs * (FP.toD x).toRat.2 ≤ (3 * x.toRat.2) * (FP.toD x).toRat.2 := Nat.mul_le_mul_right _ hxb
      _ = 3 * (FP.toD x).toRat.2 * x.toRat.2 := by ac_rfl
  have hx2_box : Box20 (f := FTy.f64.fmt) 0 9442000 (Fl.ofF64 (Float.F64.mul (FP.toD x) (FP.toD x))) := by
    have r := raw64_of_f64 x64F hx64_f
    rw [of_to64] at r
    have hdx := finite_denominator_positive x64F hx64_f
    have hd : 0 < x64F.toRat.2 * x64F.toRat.2 := Nat.mul_pos hdx hdx
    have hsq_nn : 0 ≤ x64F.toRat.1 * x64F.toRat.1 := by
      by_cases h : 0 ≤ x64F.toRat.1; · exact Int.mul_nonneg h h
      · have := Int.mul_nonneg (show 0 ≤ -x64F.toRat.1 by omega) (show 0 ≤ -x64F.toRat.1 by omega)
        simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg] at this; exact this
    have hsq_le : x64F.toRat.1 * x64F.toRat.1 ≤ 9 * ((x64F.toRat.2 * x64F.toRat.2 : Nat) : Int) := by
      have h2 : (x64F.toRat.1 * x64F.toRat.1).natAbs ≤ 9 * (x64F.toRat.2 * x64F.toRat.2) := by
        rw [Int.natAbs_mul]; calc
          x64F.toRat.1.natAbs * x64F.toRat.1.natAbs ≤ (3 * x64F.toRat.2) * (3 * x64F.toRat.2) := Nat.mul_le_mul hx64_rat hx64_rat
          _ = 9 * (x64F.toRat.2 * x64F.toRat.2) := by grind
      have h3 := Int.ofNat_le.mpr h2; rw [Int.natAbs_of_nonneg hsq_nn] at h3
      simp only [Int.natCast_mul] at h3
      exact h3
    simp only [Float.F64.mul, r.2.1, r.2.2.1, Bool.false_and, Bool.and_false, Bool.false_or,
      Bool.false_eq_true, bne_self_eq_false, ite_false, r.2.2.2.2]
    have hcap : (x64F.toRat.1 * x64F.toRat.1).natAbs < (x64F.toRat.2 * x64F.toRat.2) * 2 ^ 4 := by
      have := Int.natCast_pos.mpr hd; omega
    exact raw64_round_nonneg_box20 (x64F.toRat.1 * x64F.toRat.1) (x64F.toRat.2 * x64F.toRat.2) false
      9442000 hd hsq_nn hcap (by omega)
  let x2 : F64 := Fl.ofF64 (Float.F64.mul (FP.toD x) (FP.toD x))
  have h6 : Box20 (f := FTy.f64.fmt) 0 1 (Fl.ofF64 (MathFuncs.lit 0x3de659031d8501c7)) := box20_double (by decide)
  have s5 := f64_fma_pos_box20 x2 _ (Fl.ofF64 (MathFuncs.lit 0x3e5aff5cc31eed3e)) 9442000 1 1 13
    hx2_box h6 (box20_double (by decide)) (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at s5
  have s4 := f64_fma_pos_box20 x2 _ (Fl.ofF64 (MathFuncs.lit 0x3ec71d81bbc11f40)) 9442000 13 3 123
    hx2_box s5 (box20_double (by decide)) (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at s4
  have s3 := f64_fma_pos_box20 x2 _ (Fl.ofF64 (MathFuncs.lit 0x3f2a01890574351c)) 9442000 123 209 1319
    hx2_box s4 (box20_double (by decide)) (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at s3
  have s2 := f64_fma_pos_box20 x2 _ (Fl.ofF64 (MathFuncs.lit 0x3f81111185a737e4)) 9442000 1319 8739 20619
    hx2_box s3 (box20_double (by decide)) (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at s2
  have s1 := f64_fma_pos_box20 x2 _ (Fl.ofF64 (MathFuncs.lit 0x3fc555556daa2303)) 9442000 20619 174763 360431
    hx2_box s2 (box20_double (by decide)) (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at s1
  have s0 := f64_fma_pos_box20 x2 _ (Fl.ofF64 (MathFuncs.lit 0x3ff0000000000000)) 9442000 360431 1048576 4294967
    hx2_box s1 (box20_double (by decide)) (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at s0
  -- Also `res ≥ 1` (`0 < res.toRat.1` and `res.signbit = false`) via `FloatOperations.raw_round_above`:
  let acc1_raw := MathFuncs.horner (Float.F64.mul (FP.toD x) (FP.toD x)) [
    MathFuncs.lit 0x3fc555556daa2303, MathFuncs.lit 0x3f81111185a737e4,
    MathFuncs.lit 0x3f2a01890574351c, MathFuncs.lit 0x3ec71d81bbc11f40,
    MathFuncs.lit 0x3e5aff5cc31eed3e, MathFuncs.lit 0x3de659031d8501c7]
  let res_raw := Float.F64.muladd (Float.F64.mul (FP.toD x) (FP.toD x)) acc1_raw (MathFuncs.lit 0x3ff0000000000000)
  let acc1 : F64 := Fl.ofF64 acc1_raw
  let res : F64 := Fl.ofF64 res_raw
  have hres_box : Box20 0 4294967 res := by
    simpa only [res, res_raw, acc1_raw, MathFuncs.horner, Float.F64.muladd, of_to64] using s0
  have hacc1_box : Box20 0 360431 acc1 := by
    simpa only [acc1, acc1_raw, MathFuncs.horner, Float.F64.muladd, of_to64] using s1
  have hres_above : FloatOperations.AboveOne res := by
    have ra := raw64_of_f64 x2 hx2_box.1; dsimp only [x2] at ra; rw [of_to64] at ra
    have rb := raw64_of_f64 acc1 hacc1_box.1; dsimp only [acc1] at rb; rw [of_to64] at rb
    have h1r : Float.F64.isnan (MathFuncs.lit 0x3ff0000000000000) = false ∧
        Float.F64.isinf (MathFuncs.lit 0x3ff0000000000000) = false ∧
        Float.F64.toRat (MathFuncs.lit 0x3ff0000000000000) = (4503599627370496, 4503599627370496) := by decide
    have hd := Nat.mul_pos (Nat.mul_pos (finite_denominator_positive x2 hx2_box.1)
      (finite_denominator_positive acc1 hacc1_box.1)) (by decide : 0 < 4503599627370496)
    have hnn_a : 0 ≤ x2.toRat.1 := by
      have h0 : 0 * (x2.toRat.2 : Int) ≤ 1048576 * x2.toRat.1 := hx2_box.2.1; omega
    have hnn_b : 0 ≤ acc1.toRat.1 := by have := hacc1_box.2.1; omega
    dsimp only [res, res_raw]
    simp only [Float.F64.muladd, Float.F64.fma, ra.2.1, ra.2.2.1, rb.2.1, rb.2.2.1, h1r.1, h1r.2.1,
      Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
      ra.2.2.2.2, rb.2.2.2.2, h1r.2.2]
    exact FloatOperations.raw_round_above _ _ _ hd (by
      have := Int.mul_nonneg hnn_a hnn_b
      change ((x2.toRat.2 * acc1.toRat.2 * 4503599627370496 : Nat) : Int) ≤
        x2.toRat.1 * acc1.toRat.1 * 4503599627370496 + 4503599627370496 * ((x2.toRat.2 * acc1.toRat.2 : Nat) : Int)
      simp only [Int.natCast_mul]; omega)
  have hres_pos : 0 < res.toRat.1 := by
    have h1 := (UnitValue.one_le_iff .f64 res hres_box.1 hres_above.2.1).mp hres_above.2.2
    have hd := Int.natCast_pos.mpr (finite_denominator_positive res hres_box.1)
    omega
  -- Now `Float.F64.mul res_raw (FP.toD x)` is non-NaN with `signbit = x.signbit`!
  have rres : res_raw.isfinite = true ∧ res_raw.isnan = false ∧ res_raw.isinf = false ∧
      res_raw.signbit = res.signbit ∧ res_raw.toRat = res.toRat := by
    have h := raw64_of_f64 res hres_box.1; rwa [show FP.toD res = res_raw from of_to64 res_raw] at h
  have rx := raw64_of_f64 x64F hx64_f; rw [of_to64] at rx
  have hmul_class : (Fl.ofF64 (Float.F64.mul res_raw (FP.toD x)) : F64).isnan = false ∧
      (Fl.ofF64 (Float.F64.mul res_raw (FP.toD x)) : F64).signbit = x.signbit := by
    simp only [Float.F64.mul, rres.2.1, rres.2.2.1, rx.2.1, rx.2.2.1,
      Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
      rres.2.2.2.1, rx.2.2.2.1, rres.2.2.2.2, rx.2.2.2.2, hres_above.2.1, Bool.false_bne]
    have hd := Nat.mul_pos (finite_denominator_positive res hres_box.1) (finite_denominator_positive x64F hx64_f)
    have hc := Binary64Rounding.roundRat_class (res.toRat.1 * x64F.toRat.1)
      (res.toRat.2 * x64F.toRat.2) x64F.signbit hd
    have hxs_eq : x64F.signbit = x.signbit := (Binary64Rounding.ofF64_signbit _).trans hx64_sign
    refine ⟨(Binary64Rounding.ofF64_isnan _).trans hc.1, (Binary64Rounding.ofF64_signbit _).trans (hc.2.trans ?_)⟩
    by_cases hx0 : x64F.toRat.1 = 0
    · simp [hx0, hxs_eq]
    · have hp_ne : res.toRat.1 * x64F.toRat.1 ≠ 0 := Int.mul_ne_zero (by omega) hx0
      have hsign_eq : decide (res.toRat.1 * x64F.toRat.1 < 0) = x.signbit := by
        rw [← hxs_eq]
        cases hxs : x64F.signbit
        · have hxnn := (finite_numerator_sign x64F hx64_f).1 hxs
          have := Int.mul_nonneg (show 0 ≤ res.toRat.1 by omega) hxnn
          exact decide_eq_false (by omega)
        · have hxnp := (finite_numerator_sign x64F hx64_f).2 hxs
          have := Int.mul_neg_of_pos_of_neg hres_pos (by omega : x64F.toRat.1 < 0)
          exact decide_eq_true this
      simp [hp_ne, hsign_eq]
  have hconv := RationalRounding.convert_class .f64 .f32 (Fl.ofF64 (Float.F64.mul res_raw (FP.toD x))) hmul_class.1
  exact ⟨hconv.1, hconv.2.trans hmul_class.2⟩

theorem sinhKernel64_parts (x : F64) (hxf : x.isfinite = true) (hxz : x.iszero = false)
    (hxb : 1000 * x.toRat.1.natAbs ≤ 2101 * x.toRat.2) :
    let x_raw := FP.to64 x
    let (x2_raw, x2lo_raw) := MathFuncs.twoMul x_raw x_raw
    let hiOrder_raw := MathFuncs.horner x2_raw [
      MathFuncs.lit 0x3f811111111118e9, MathFuncs.lit 0x3f2a01a019fb687c,
      MathFuncs.lit 0x3ec71de3a78d06bd, MathFuncs.lit 0x3e5ae6449263db64,
      MathFuncs.lit 0x3de61273bb901e1c, MathFuncs.lit 0x3d6adcdabd0f458c,
      MathFuncs.lit 0x3ceabfa6cc2be8d4]
    let (hi_raw, lo_raw) := MathFuncs.exthorner MathFuncs.twoMul x2_raw (JuliaLean.Float.F64.one,
      MathFuncs.lit 0x3fc555555555554a, hiOrder_raw)
    let t0_raw := Float.F64.mul x_raw x2lo_raw
    let t1_raw := Float.F64.mul t0_raw (MathFuncs.lit 0x3fc555555555554a)
    let t2_raw := Float.F64.muladd x_raw lo_raw t1_raw
    (sinhKernel64 x).isnan = false ∧ (sinhKernel64 x).signbit = x.signbit ∧
      Float.F64.isfinite x2_raw = true ∧ Float.F64.isfinite x2lo_raw = true ∧
      Float.F64.isfinite hi_raw = true ∧ Float.F64.isfinite lo_raw = true ∧
      Float.F64.isfinite t0_raw = true ∧ Float.F64.isfinite t1_raw = true ∧
      Float.F64.isfinite t2_raw = true ∧
      x_raw.toRat.1 * hi_raw.toRat.1 * (t2_raw.toRat.2 : Int) +
        t2_raw.toRat.1 * ((x_raw.toRat.2 * hi_raw.toRat.2 : Nat) : Int) ≠ 0 := by
  have hx_eq : FP.to64 x = FP.toD x := by rw [toD64]; rfl
  have rx := raw64_of_f64 x hxf
  have hdx := finite_denominator_positive x hxf
  have hx_box : Box20 (-2203059) 2203059 x := ⟨hxf, by omega, by omega⟩
  -- Step 1: `(x2, x2lo) = twoMul x x`: `x2 ∈ Box20 0 4635000`, `x2lo ∈ Box20 (-1) 1`!
  let x2_raw := Float.F64.mul (FP.to64 x) (FP.to64 x)
  let x2lo_raw := Float.F64.fma (FP.to64 x) (FP.to64 x) (Float.F64.neg x2_raw)
  let x2 : F64 := Fl.ofF64 x2_raw
  let x2lo : F64 := Fl.ofF64 x2lo_raw
  have hx2_box : Box20 0 4635000 x2 := by
    have hd : 0 < x.toRat.2 * x.toRat.2 := Nat.mul_pos hdx hdx
    have hsq_nn : 0 ≤ x.toRat.1 * x.toRat.1 := by
      by_cases h : 0 ≤ x.toRat.1; · exact Int.mul_nonneg h h
      · have := Int.mul_nonneg (show 0 ≤ -x.toRat.1 by omega) (show 0 ≤ -x.toRat.1 by omega)
        simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg] at this; exact this
    have hsq_le : 1000000 * (x.toRat.1 * x.toRat.1) ≤ 4414201 * ((x.toRat.2 * x.toRat.2 : Nat) : Int) := by
      have h1 := Nat.mul_le_mul hxb hxb
      have h2 : 1000000 * (x.toRat.1 * x.toRat.1).natAbs ≤ 4414201 * (x.toRat.2 * x.toRat.2) := by
        rw [Int.natAbs_mul]; grind
      have h3 := Int.ofNat_le.mpr h2
      simp only [Int.natCast_mul] at h3
      rw [Int.natAbs_of_nonneg hsq_nn] at h3
      grind
    dsimp only [x2, x2_raw]; rw [hx_eq]
    simp only [Float.F64.mul, rx.2.1, rx.2.2.1, Bool.false_and, Bool.and_false, Bool.false_or,
      Bool.false_eq_true, bne_self_eq_false, ite_false, rx.2.2.2.2]
    have hcap : (x.toRat.1 * x.toRat.1).natAbs < (x.toRat.2 * x.toRat.2) * 2 ^ 4 := by
      have := Int.natCast_pos.mpr hd; omega
    exact raw64_round_nonneg_box20 (x.toRat.1 * x.toRat.1) (x.toRat.2 * x.toRat.2) false
      4635000 hd hsq_nn hcap (by omega)
  have hx2lo_box : Box20 (-2) 2 x2lo := by
    have h := f64_twoMul_err_box20 x x 2203059 2203059 hx_box hx_box (by decide) (by decide) (by decide)
    simpa only [x2lo, x2lo_raw, x2_raw, hx_eq, of_to64] using h
  -- Step 2: `hiOrder ∈ Box20 0 24977`!
  have h6 : Box20 (f := FTy.f64.fmt) 0 1 (Fl.ofF64 (MathFuncs.lit 0x3ceabfa6cc2be8d4)) := box20_double (by decide)
  have s5 := f64_fma_pos_box20 x2 _ (Fl.ofF64 (MathFuncs.lit 0x3d6adcdabd0f458c)) 4635000 1 1 8
    hx2_box h6 (box20_double (by decide)) (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at s5
  have s4 := f64_fma_pos_box20 x2 _ (Fl.ofF64 (MathFuncs.lit 0x3de61273bb901e1c)) 4635000 8 1 39
    hx2_box s5 (box20_double (by decide)) (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at s4
  have s3 := f64_fma_pos_box20 x2 _ (Fl.ofF64 (MathFuncs.lit 0x3e5ae6449263db64)) 4635000 39 1 176
    hx2_box s4 (box20_double (by decide)) (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at s3
  have s2 := f64_fma_pos_box20 x2 _ (Fl.ofF64 (MathFuncs.lit 0x3ec71de3a78d06bd)) 4635000 176 3 783
    hx2_box s3 (box20_double (by decide)) (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at s2
  have s1 := f64_fma_pos_box20 x2 _ (Fl.ofF64 (MathFuncs.lit 0x3f2a01a019fb687c)) 4635000 783 209 3673
    hx2_box s2 (box20_double (by decide)) (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at s1
  have s0 := f64_fma_pos_box20 x2 _ (Fl.ofF64 (MathFuncs.lit 0x3f811111111118e9)) 4635000 3673 8739 24977
    hx2_box s1 (box20_double (by decide)) (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at s0
  let hiOrder_raw := MathFuncs.horner x2_raw [
    MathFuncs.lit 0x3f811111111118e9, MathFuncs.lit 0x3f2a01a019fb687c,
    MathFuncs.lit 0x3ec71de3a78d06bd, MathFuncs.lit 0x3e5ae6449263db64,
    MathFuncs.lit 0x3de61273bb901e1c, MathFuncs.lit 0x3d6adcdabd0f458c,
    MathFuncs.lit 0x3ceabfa6cc2be8d4]
  let hiOrder : F64 := Fl.ofF64 hiOrder_raw
  have hhiOrder : Box20 0 24977 hiOrder := by
    simpa only [hiOrder, hiOrder_raw, x2, MathFuncs.horner, Float.F64.muladd, of_to64] using s0
  -- Step 3: `exthorner` step 1 (`p2 = c1 = 0x3fc555555555554a`, `x2`, `hiOrder`, `0`):
  let c1_raw := MathFuncs.lit 0x3fc555555555554a
  let c1 : F64 := Fl.ofF64 c1_raw
  have hc1_box : Box20 0 2097152 c1 := box20_double (by decide)
  let prod1_raw := Float.F64.mul hiOrder_raw x2_raw
  let prod1 : F64 := Fl.ofF64 prod1_raw
  let err1_raw := Float.F64.fma hiOrder_raw x2_raw (Float.F64.neg prod1_raw)
  let err1 : F64 := Fl.ofF64 err1_raw
  have hprod1 : Box20 0 110500 prod1 := by
    have h := f64_mul_pos_box20 hiOrder x2 24977 4635000 110500 hhiOrder hx2_box (by decide) (by decide) (by decide) (by decide)
    simpa only [prod1, prod1_raw, hiOrder, x2, of_to64] using h
  have herr1 : Box20 (-2) 2 err1 := by
    have h := f64_twoMul_err_box20 hiOrder x2 24977 4635000
      ⟨hhiOrder.1, by have := hhiOrder.2.1; omega, hhiOrder.2.2⟩
      ⟨hx2_box.1, by have := hx2_box.2.1; omega, hx2_box.2.2⟩
      (by decide) (by decide) (by decide)
    simpa only [err1, err1_raw, prod1_raw, hiOrder, x2, of_to64] using h
  let hi1_raw := Float.F64.add c1_raw prod1_raw
  let hi1 : F64 := Fl.ofF64 hi1_raw
  let sum1 := f64_twoSum_err_box20 c1 prod1 hc1_box
    ⟨hprod1.1, hprod1.2.1, by have := hprod1.2.2; omega⟩
  -- Tighter upper bound on `hi1`: `c1 ≤ 174763`, `prod1 ≤ 110500`, so `hi1 ≤ 285265`!
  have hhi1_box : Box20 0 285265 hi1 := by
    have r1 := raw64_of_f64 c1 hc1_box.1; have r2 := raw64_of_f64 prod1 hprod1.1
    rw [of_to64] at r1 r2
    have hc1_hi : 1048576 * c1.toRat.1 ≤ 174763 * (c1.toRat.2 : Int) := by decide
    have hc1_nn : 0 ≤ c1.toRat.1 := by decide
    have hp1_nn : 0 ≤ prod1.toRat.1 := by have := hprod1.2.1; omega
    have hd := Nat.mul_pos (finite_denominator_positive c1 hc1_box.1) (finite_denominator_positive prod1 hprod1.1)
    dsimp only [hi1, hi1_raw]
    simp only [Float.F64.add, r1.2.1, r1.2.2.1, r2.2.1, r2.2.2.1,
      Bool.false_and, Bool.false_eq_true, ite_false,
      r1.2.2.2.2, r2.2.2.2.2]
    let n := c1.toRat.1 * (prod1.toRat.2 : Int) + prod1.toRat.1 * (c1.toRat.2 : Int)
    have hnn : 0 ≤ n := Int.add_nonneg (Int.mul_nonneg hc1_nn (Int.natCast_nonneg _))
      (Int.mul_nonneg hp1_nn (Int.natCast_nonneg _))
    have hhi : 1048576 * n ≤ 285263 * ((c1.toRat.2 * prod1.toRat.2 : Nat) : Int) := by
      have hA := Int.mul_le_mul_of_nonneg_right hc1_hi (Int.natCast_nonneg prod1.toRat.2)
      have hB := Int.mul_le_mul_of_nonneg_right hprod1.2.2 (Int.natCast_nonneg c1.toRat.2)
      dsimp only [n]; simp only [Int.natCast_mul]; grind
    have hcap : n.natAbs < c1.toRat.2 * prod1.toRat.2 * 2 ^ 4 := by
      have := Int.natCast_pos.mpr hd; omega
    exact raw64_round_nonneg_box20 n (c1.toRat.2 * prod1.toRat.2) (c1_raw.signbit && prod1_raw.signbit)
      285265 hd hnn hcap (by omega)
  let diff1_raw := Float.F64.sub prod1_raw (Float.F64.sub hi1_raw c1_raw)
  let diff1 : F64 := Fl.ofF64 diff1_raw
  have hdiff1 : Box20 (-2) 2 diff1 := by simpa only [diff1, diff1_raw, hi1_raw, c1, prod1, of_to64] using sum1.2
  let a1_raw := Float.F64.add diff1_raw err1_raw
  let a1 : F64 := Fl.ofF64 a1_raw
  have ha1 : Box20 (-6) 6 a1 := by
    have r1 := raw64_of_f64 diff1 hdiff1.1; have r2 := raw64_of_f64 err1 herr1.1
    rw [of_to64] at r1 r2
    have hd := Nat.mul_pos (finite_denominator_positive diff1 hdiff1.1) (finite_denominator_positive err1 herr1.1)
    dsimp only [a1, a1_raw]
    simp only [Float.F64.add, r1.2.1, r1.2.2.1, r2.2.1, r2.2.2.1,
      Bool.false_and, Bool.false_eq_true, ite_false,
      r1.2.2.2.2, r2.2.2.2.2]
    let n := diff1.toRat.1 * (err1.toRat.2 : Int) + err1.toRat.1 * (diff1.toRat.2 : Int)
    have hL : -4 * ((diff1.toRat.2 * err1.toRat.2 : Nat) : Int) ≤ 1048576 * n := by
      have hA := Int.mul_le_mul_of_nonneg_right hdiff1.2.1 (Int.natCast_nonneg err1.toRat.2)
      have hB := Int.mul_le_mul_of_nonneg_right herr1.2.1 (Int.natCast_nonneg diff1.toRat.2)
      dsimp only [n]; simp only [Int.natCast_mul]; grind
    have hU : 1048576 * n ≤ 4 * ((diff1.toRat.2 * err1.toRat.2 : Nat) : Int) := by
      have hA := Int.mul_le_mul_of_nonneg_right hdiff1.2.2 (Int.natCast_nonneg err1.toRat.2)
      have hB := Int.mul_le_mul_of_nonneg_right herr1.2.2 (Int.natCast_nonneg diff1.toRat.2)
      dsimp only [n]; simp only [Int.natCast_mul]; grind
    have hcap : n.natAbs < diff1.toRat.2 * err1.toRat.2 * 2 ^ 4 := by
      have := Int.natCast_pos.mpr hd; omega
    change Box20 (-6) 6 (Fl.ofF64 (Float.F64.roundRat n (diff1.toRat.2 * err1.toRat.2) (diff1_raw.signbit && err1_raw.signbit)))
    exact raw64_round_box20 n (diff1.toRat.2 * err1.toRat.2) (diff1_raw.signbit && err1_raw.signbit)
      (-6) 6 hd hcap (by omega) (by omega)
  let lo1_raw := Float.F64.fma Float.F64.zero x2_raw a1_raw
  let lo1 : F64 := Fl.ofF64 lo1_raw
  have hlo1 : Box20 (-8) 8 lo1 := by
    have r2 := raw64_of_f64 x2 hx2_box.1; have r3 := raw64_of_f64 a1 ha1.1
    rw [of_to64] at r2 r3
    have h0 : Float.F64.isnan Float.F64.zero = false ∧ Float.F64.isinf Float.F64.zero = false ∧
        (Float.F64.toRat Float.F64.zero).1 = 0 ∧ 0 < (Float.F64.toRat Float.F64.zero).2 := by decide
    have hd := Nat.mul_pos (Nat.mul_pos h0.2.2.2 (finite_denominator_positive x2 hx2_box.1))
      (finite_denominator_positive a1 ha1.1)
    dsimp only [lo1, lo1_raw]
    simp only [Float.F64.fma, h0.1, h0.2.1, r2.2.1, r2.2.2.1, r3.2.1, r3.2.2.1,
      Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
      h0.2.2.1, r2.2.2.2, r3.2.2.2.2, Int.zero_mul, Int.zero_add]
    let z0 := (Float.F64.toRat Float.F64.zero).2
    have hL := Int.mul_le_mul_of_nonneg_right ha1.2.1 (Int.natCast_nonneg (z0 * x2.toRat.2))
    have hU := Int.mul_le_mul_of_nonneg_right ha1.2.2 (Int.natCast_nonneg (z0 * x2.toRat.2))
    have hcap : (a1.toRat.1 * ((z0 * x2.toRat.2 : Nat) : Int)).natAbs < z0 * x2.toRat.2 * a1.toRat.2 * 2 ^ 4 := by
      have := Int.natCast_pos.mpr hd
      simp only [Int.natCast_mul] at hL hU ⊢
      grind
    exact raw64_round_box20 (a1.toRat.1 * ((z0 * x2.toRat.2 : Nat) : Int)) (z0 * x2.toRat.2 * a1.toRat.2)
      _ (-8) 8 hd hcap
      (by simp only [Int.natCast_mul] at hL ⊢; grind)
      (by simp only [Int.natCast_mul] at hU ⊢; grind)
  -- Step 4: `exthorner` step 2 (`p1 = 1.0`, `x2`, `hi1`, `lo1`):
  let one_raw := Float.F64.one
  let oneF : F64 := Fl.ofF64 one_raw
  have hone_box : Box20 0 2097152 oneF := box20_double (by decide)
  let prod2_raw := Float.F64.mul hi1_raw x2_raw
  let prod2 : F64 := Fl.ofF64 prod2_raw
  let err2_raw := Float.F64.fma hi1_raw x2_raw (Float.F64.neg prod2_raw)
  let err2 : F64 := Fl.ofF64 err2_raw
  have hprod2 : Box20 0 1261000 prod2 := by
    have h := f64_mul_pos_box20 hi1 x2 285265 4635000 1261000 hhi1_box hx2_box (by decide) (by decide) (by decide) (by decide)
    simpa only [prod2, prod2_raw, hi1, x2, of_to64] using h
  have herr2 : Box20 (-2) 2 err2 := by
    have h := f64_twoMul_err_box20 hi1 x2 285265 4635000
      ⟨hhi1_box.1, by have := hhi1_box.2.1; omega, hhi1_box.2.2⟩
      ⟨hx2_box.1, by have := hx2_box.2.1; omega, hx2_box.2.2⟩
      (by decide) (by decide) (by decide)
    simpa only [err2, err2_raw, prod2_raw, hi1, x2, of_to64] using h
  let hi_raw := Float.F64.add one_raw prod2_raw
  let hi : F64 := Fl.ofF64 hi_raw
  let sum2 := f64_twoSum_err_box20 oneF prod2 hone_box
    ⟨hprod2.1, hprod2.2.1, by have := hprod2.2.2; omega⟩
  have hhi_box : Box20 0 4194306 hi := by simpa only [hi, hi_raw, oneF, prod2, of_to64] using sum2.1
  have hhi_above : FloatOperations.AboveOne hi := by
    have r2 := raw64_of_f64 prod2 hprod2.1; rw [of_to64] at r2
    have hd := Nat.mul_pos (by decide : 0 < 4503599627370496) (finite_denominator_positive prod2 hprod2.1)
    have hp2_nn : 0 ≤ prod2.toRat.1 := by have := hprod2.2.1; omega
    dsimp only [hi, hi_raw, one_raw]
    simp only [Float.F64.add, FloatOperations.raw_one_nan, FloatOperations.raw_one_inf, r2.2.1, r2.2.2.1,
      Bool.false_and, Bool.false_eq_true, ite_false,
      FloatOperations.raw_one_rat, r2.2.2.2]
    exact FloatOperations.raw_round_above _ _ _ hd (by simp only [Int.natCast_mul]; omega)
  have hhi_ge1 : (hi.toRat.2 : Int) ≤ hi.toRat.1 :=
    (UnitValue.one_le_iff .f64 hi hhi_box.1 hhi_above.2.1).mp hhi_above.2.2
  let diff2_raw := Float.F64.sub prod2_raw (Float.F64.sub hi_raw one_raw)
  let diff2 : F64 := Fl.ofF64 diff2_raw
  have hdiff2 : Box20 (-2) 2 diff2 := by simpa only [diff2, diff2_raw, hi_raw, oneF, prod2, of_to64] using sum2.2
  let a2_raw := Float.F64.add diff2_raw err2_raw
  let a2 : F64 := Fl.ofF64 a2_raw
  have ha2 : Box20 (-6) 6 a2 := by
    have r1 := raw64_of_f64 diff2 hdiff2.1; have r2 := raw64_of_f64 err2 herr2.1
    rw [of_to64] at r1 r2
    have hd := Nat.mul_pos (finite_denominator_positive diff2 hdiff2.1) (finite_denominator_positive err2 herr2.1)
    dsimp only [a2, a2_raw]
    simp only [Float.F64.add, r1.2.1, r1.2.2.1, r2.2.1, r2.2.2.1,
      Bool.false_and, Bool.false_eq_true, ite_false,
      r1.2.2.2.2, r2.2.2.2.2]
    let n := diff2.toRat.1 * (err2.toRat.2 : Int) + err2.toRat.1 * (diff2.toRat.2 : Int)
    have hL : -4 * ((diff2.toRat.2 * err2.toRat.2 : Nat) : Int) ≤ 1048576 * n := by
      have hA := Int.mul_le_mul_of_nonneg_right hdiff2.2.1 (Int.natCast_nonneg err2.toRat.2)
      have hB := Int.mul_le_mul_of_nonneg_right herr2.2.1 (Int.natCast_nonneg diff2.toRat.2)
      dsimp only [n]; simp only [Int.natCast_mul]; grind
    have hU : 1048576 * n ≤ 4 * ((diff2.toRat.2 * err2.toRat.2 : Nat) : Int) := by
      have hA := Int.mul_le_mul_of_nonneg_right hdiff2.2.2 (Int.natCast_nonneg err2.toRat.2)
      have hB := Int.mul_le_mul_of_nonneg_right herr2.2.2 (Int.natCast_nonneg diff2.toRat.2)
      dsimp only [n]; simp only [Int.natCast_mul]; grind
    have hcap : n.natAbs < diff2.toRat.2 * err2.toRat.2 * 2 ^ 4 := by have := Int.natCast_pos.mpr hd; omega
    change Box20 (-6) 6 (Fl.ofF64 (Float.F64.roundRat n (diff2.toRat.2 * err2.toRat.2) (diff2_raw.signbit && err2_raw.signbit)))
    exact raw64_round_box20 n (diff2.toRat.2 * err2.toRat.2) (diff2_raw.signbit && err2_raw.signbit)
      (-6) 6 hd hcap (by omega) (by omega)
  let lo_raw := Float.F64.fma lo1_raw x2_raw a2_raw
  let lo : F64 := Fl.ofF64 lo_raw
  have hlo : Box20 (-45) 45 lo := by
    have r1 := raw64_of_f64 lo1 hlo1.1; have r2 := raw64_of_f64 x2 hx2_box.1; have r3 := raw64_of_f64 a2 ha2.1
    rw [of_to64] at r1 r2 r3
    have hd := Nat.mul_pos (Nat.mul_pos (finite_denominator_positive lo1 hlo1.1)
      (finite_denominator_positive x2 hx2_box.1)) (finite_denominator_positive a2 ha2.1)
    dsimp only [lo, lo_raw]
    simp only [Float.F64.fma, r1.2.1, r1.2.2.1, r2.2.1, r2.2.2.1, r3.2.1, r3.2.2.1,
      Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
      r1.2.2.2.2, r2.2.2.2.2, r3.2.2.2.2]
    let n := lo1.toRat.1 * x2.toRat.1 * (a2.toRat.2 : Int) + a2.toRat.1 * ((lo1.toRat.2 * x2.toRat.2 : Nat) : Int)
    let d := lo1.toRat.2 * x2.toRat.2 * a2.toRat.2
    have hlo1_abs : 1048576 * (lo1.toRat.1.natAbs : Int) ≤ 8 * (lo1.toRat.2 : Int) := by
      have := hlo1.2.1; have := hlo1.2.2; omega
    have hx2_abs : 1048576 * (x2.toRat.1.natAbs : Int) ≤ 4635000 * (x2.toRat.2 : Int) := by
      have := hx2_box.2.1; have := hx2_box.2.2; omega
    have hprod_abs : (1048576 * 1048576) * ((lo1.toRat.1 * x2.toRat.1).natAbs : Int) ≤
        (8 * 4635000) * ((lo1.toRat.2 : Int) * (x2.toRat.2 : Int)) := by
      have h1 := Int.mul_le_mul_of_nonneg_right hlo1_abs (by omega : 0 ≤ 1048576 * (x2.toRat.1.natAbs : Int))
      have h2 := Int.mul_le_mul_of_nonneg_left hx2_abs (Int.mul_nonneg (by decide : (0 : Int) ≤ 8) (Int.natCast_nonneg lo1.toRat.2))
      rw [Int.natAbs_mul, Int.natCast_mul]
      calc
        (1048576 * 1048576) * ((lo1.toRat.1.natAbs : Int) * (x2.toRat.1.natAbs : Int)) =
            (1048576 * (lo1.toRat.1.natAbs : Int)) * (1048576 * (x2.toRat.1.natAbs : Int)) := by ac_rfl
        _ ≤ (8 * (lo1.toRat.2 : Int)) * (1048576 * (x2.toRat.1.natAbs : Int)) := h1
        _ ≤ (8 * (lo1.toRat.2 : Int)) * (4635000 * (x2.toRat.2 : Int)) := h2
        _ = (8 * 4635000) * ((lo1.toRat.2 : Int) * (x2.toRat.2 : Int)) := by ac_rfl
    have hprod_bound : 1048576 * ((lo1.toRat.1 * x2.toRat.1).natAbs : Int) ≤
        36 * ((lo1.toRat.2 : Int) * (x2.toRat.2 : Int)) := by
      have : (1048576 * ((lo1.toRat.1 * x2.toRat.1).natAbs : Int)) * 1048576 ≤
          (36 * ((lo1.toRat.2 : Int) * (x2.toRat.2 : Int))) * 1048576 := by
        have hpos := Int.mul_nonneg (Int.natCast_nonneg lo1.toRat.2) (Int.natCast_nonneg x2.toRat.2)
        have h36 : (8 * 4635000 : Int) ≤ 36 * 1048576 := by decide
        have hmul := Int.mul_le_mul_of_nonneg_right h36 hpos
        have hA : (1048576 * ((lo1.toRat.1 * x2.toRat.1).natAbs : Int)) * 1048576 =
            (1048576 * 1048576) * ((lo1.toRat.1 * x2.toRat.1).natAbs : Int) := by ac_rfl
        have hB : (36 * ((lo1.toRat.2 : Int) * (x2.toRat.2 : Int))) * 1048576 =
            36 * 1048576 * ((lo1.toRat.2 : Int) * (x2.toRat.2 : Int)) := by ac_rfl
        omega
      exact Int.le_of_mul_le_mul_right this (by decide)
    have ha2_abs : 1048576 * (a2.toRat.1.natAbs : Int) ≤ 6 * (a2.toRat.2 : Int) := by
      have := ha2.2.1; have := ha2.2.2; omega
    have hn_abs : 1048576 * (n.natAbs : Int) ≤ 42 * (d : Int) := by
      have htri := Int.ofNat_le.mpr (Int.natAbs_add_le
        (lo1.toRat.1 * x2.toRat.1 * (a2.toRat.2 : Int)) (a2.toRat.1 * ((lo1.toRat.2 * x2.toRat.2 : Nat) : Int)))
      simp only [Int.natCast_add, Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul] at htri
      have h1 := Int.mul_le_mul_of_nonneg_right hprod_bound (Int.natCast_nonneg a2.toRat.2)
      have h2 := Int.mul_le_mul_of_nonneg_right ha2_abs (Int.mul_nonneg (Int.natCast_nonneg lo1.toRat.2) (Int.natCast_nonneg x2.toRat.2))
      have hdI : (d : Int) = (lo1.toRat.2 : Int) * (x2.toRat.2 : Int) * (a2.toRat.2 : Int) := by simp only [d, Int.natCast_mul]
      have hA : 1048576 * ((lo1.toRat.1.natAbs : Int) * (x2.toRat.1.natAbs : Int) * (a2.toRat.2 : Int)) ≤ 36 * (d : Int) := by
        rw [Int.natAbs_mul, Int.natCast_mul] at h1
        have hL : 1048576 * ((lo1.toRat.1.natAbs : Int) * (x2.toRat.1.natAbs : Int) * (a2.toRat.2 : Int)) =
            1048576 * ((lo1.toRat.1.natAbs : Int) * (x2.toRat.1.natAbs : Int)) * (a2.toRat.2 : Int) := by ac_rfl
        have hR : 36 * (d : Int) = 36 * ((lo1.toRat.2 : Int) * (x2.toRat.2 : Int)) * (a2.toRat.2 : Int) := by rw [hdI]; ac_rfl
        omega
      have hB : 1048576 * ((a2.toRat.1.natAbs : Int) * ((lo1.toRat.2 : Int) * (x2.toRat.2 : Int))) ≤ 6 * (d : Int) := by
        have hL : 1048576 * ((a2.toRat.1.natAbs : Int) * ((lo1.toRat.2 : Int) * (x2.toRat.2 : Int))) =
            1048576 * (a2.toRat.1.natAbs : Int) * ((lo1.toRat.2 : Int) * (x2.toRat.2 : Int)) := by ac_rfl
        have hR : 6 * (d : Int) = 6 * (a2.toRat.2 : Int) * ((lo1.toRat.2 : Int) * (x2.toRat.2 : Int)) := by rw [hdI]; ac_rfl
        omega
      have hmul_tri := Int.mul_le_mul_of_nonneg_left htri (by decide : (0 : Int) ≤ 1048576)
      rw [Int.mul_add] at hmul_tri
      dsimp only [n]; simp only [Int.natCast_mul]; omega
    have hcap : n.natAbs < d * 2 ^ 4 := by have := Int.natCast_pos.mpr hd; omega
    change Box20 (-45) 45 (Fl.ofF64 (Float.F64.roundRat n d _))
    exact raw64_round_box20 n d _ (-45) 45 hd hcap (by omega) (by omega)
  -- Step 5: Relative tail bound using `raw64_round_abs_le_twice` (works for EVERY nonzero `x`, including subnormals!)
  let t0_raw := Float.F64.mul (FP.to64 x) x2lo_raw
  let t0 : F64 := Fl.ofF64 t0_raw
  have ht0 : t0.isfinite = true ∧ 1048576 * t0.toRat.1.natAbs * x.toRat.2 ≤ 4 * x.toRat.1.natAbs * t0.toRat.2 := by
    have r2 := raw64_of_f64 x2lo hx2lo_box.1; rw [of_to64] at r2
    have hd := Nat.mul_pos hdx (finite_denominator_positive x2lo hx2lo_box.1)
    have hlo_abs : 1048576 * x2lo.toRat.1.natAbs ≤ 2 * x2lo.toRat.2 := by
      have := hx2lo_box.2.1; have := hx2lo_box.2.2; omega
    have hcap : (x.toRat.1 * x2lo.toRat.1).natAbs < x.toRat.2 * x2lo.toRat.2 * 2 ^ 10 := by
      rw [Int.natAbs_mul]
      have h1 := Nat.mul_le_mul hxb hlo_abs
      have hL : (1000 * x.toRat.1.natAbs) * (1048576 * x2lo.toRat.1.natAbs) =
          1048576000 * (x.toRat.1.natAbs * x2lo.toRat.1.natAbs) := by
        calc _ = (1000 * 1048576) * (x.toRat.1.natAbs * x2lo.toRat.1.natAbs) := by ac_rfl
          _ = 1048576000 * (x.toRat.1.natAbs * x2lo.toRat.1.natAbs) := rfl
      have hR : (2101 * x.toRat.2) * (2 * x2lo.toRat.2) = 4202 * (x.toRat.2 * x2lo.toRat.2) := by
        calc _ = (2101 * 2) * (x.toRat.2 * x2lo.toRat.2) := by ac_rfl
          _ = 4202 * (x.toRat.2 * x2lo.toRat.2) := rfl
      omega
    dsimp only [t0, t0_raw]; rw [hx_eq]
    simp only [Float.F64.mul, rx.2.1, rx.2.2.1, r2.2.1, r2.2.2.1,
      Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
      rx.2.2.2.2, r2.2.2.2.2]
    let r : F64 := Fl.ofF64 (Float.F64.roundRat (x.toRat.1 * x2lo.toRat.1) (x.toRat.2 * x2lo.toRat.2) ((FP.toD x).signbit != x2lo_raw.signbit))
    have htw := raw64_round_abs_le_twice (x.toRat.1 * x2lo.toRat.1) (x.toRat.2 * x2lo.toRat.2) ((FP.toD x).signbit != x2lo_raw.signbit) hd hcap
    refine ⟨htw.1, ?_⟩
    have hmul := Nat.mul_le_mul_left 1048576 htw.2
    rw [Int.natAbs_mul] at hmul
    apply Nat.le_of_mul_le_mul_right _ (finite_denominator_positive x2lo hx2lo_box.1)
    have hA : 2 * (x.toRat.1.natAbs * (1048576 * x2lo.toRat.1.natAbs)) * r.toRat.2 ≤
        2 * (x.toRat.1.natAbs * (2 * x2lo.toRat.2)) * r.toRat.2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left x.toRat.1.natAbs hlo_abs))
    have hL : 1048576 * r.toRat.1.natAbs * x.toRat.2 * x2lo.toRat.2 =
        1048576 * (r.toRat.1.natAbs * (x.toRat.2 * x2lo.toRat.2)) := by ac_rfl
    have hM : 1048576 * (2 * (x.toRat.1.natAbs * x2lo.toRat.1.natAbs) * r.toRat.2) =
        2 * (x.toRat.1.natAbs * (1048576 * x2lo.toRat.1.natAbs)) * r.toRat.2 := by ac_rfl
    have hR : 2 * (x.toRat.1.natAbs * (2 * x2lo.toRat.2)) * r.toRat.2 =
        4 * x.toRat.1.natAbs * r.toRat.2 * x2lo.toRat.2 := by
      calc _ = (2 * 2) * (x.toRat.1.natAbs * r.toRat.2 * x2lo.toRat.2) := by ac_rfl
        _ = 4 * (x.toRat.1.natAbs * r.toRat.2 * x2lo.toRat.2) := rfl
        _ = 4 * x.toRat.1.natAbs * r.toRat.2 * x2lo.toRat.2 := by ac_rfl
    change 1048576 * r.toRat.1.natAbs * x.toRat.2 * x2lo.toRat.2 ≤ 4 * x.toRat.1.natAbs * r.toRat.2 * x2lo.toRat.2
    exact Nat.le_trans (by rw [hL]; exact hmul) (by rw [hM, ← hR]; exact hA)
  let t1_raw := Float.F64.mul t0_raw c1_raw
  let t1 : F64 := Fl.ofF64 t1_raw
  have ht1 : t1.isfinite = true ∧ 1048576 * t1.toRat.1.natAbs * x.toRat.2 ≤ 8 * x.toRat.1.natAbs * t1.toRat.2 := by
    have r1 := raw64_of_f64 t0 ht0.1; have r2 := raw64_of_f64 c1 hc1_box.1
    rw [of_to64] at r1 r2
    have hd := Nat.mul_pos (finite_denominator_positive t0 ht0.1) (finite_denominator_positive c1 hc1_box.1)
    have hc1_le : c1.toRat.1.natAbs ≤ c1.toRat.2 := by decide
    have ht0_cap : t0.toRat.1.natAbs ≤ 4 * t0.toRat.2 := by
      have h1 := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right t0.toRat.2 hxb)
      have h2 := Nat.mul_le_mul_left 1000 ht0.2
      have hL : 1000 * (1048576 * t0.toRat.1.natAbs * x.toRat.2) = (1048576000 * t0.toRat.1.natAbs) * x.toRat.2 := by
        calc _ = (1000 * 1048576) * (t0.toRat.1.natAbs * x.toRat.2) := by ac_rfl
          _ = 1048576000 * (t0.toRat.1.natAbs * x.toRat.2) := rfl
          _ = (1048576000 * t0.toRat.1.natAbs) * x.toRat.2 := by ac_rfl
      have hM : 1000 * (4 * x.toRat.1.natAbs * t0.toRat.2) = 4 * (1000 * x.toRat.1.natAbs * t0.toRat.2) := by ac_rfl
      have hR : 4 * (2101 * x.toRat.2 * t0.toRat.2) = (8404 * t0.toRat.2) * x.toRat.2 := by
        calc _ = (4 * 2101) * (t0.toRat.2 * x.toRat.2) := by ac_rfl
          _ = 8404 * (t0.toRat.2 * x.toRat.2) := rfl
          _ = (8404 * t0.toRat.2) * x.toRat.2 := by ac_rfl
      have h3 : (1048576000 * t0.toRat.1.natAbs) * x.toRat.2 ≤ (8404 * t0.toRat.2) * x.toRat.2 :=
        Nat.le_trans (by rw [← hL]; exact h2) (by rw [hM, ← hR]; exact h1)
      have h4 := Nat.le_of_mul_le_mul_right h3 hdx
      omega
    have hcap : (t0.toRat.1 * c1.toRat.1).natAbs < t0.toRat.2 * c1.toRat.2 * 2 ^ 10 := by
      rw [Int.natAbs_mul]
      have hmul := Nat.mul_le_mul ht0_cap hc1_le
      have h4 : (4 * t0.toRat.2) * c1.toRat.2 = 4 * (t0.toRat.2 * c1.toRat.2) := by ac_rfl
      omega
    dsimp only [t1, t1_raw]
    simp only [Float.F64.mul, r1.2.1, r1.2.2.1, r2.2.1, r2.2.2.1,
      Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
      r1.2.2.2.2, r2.2.2.2.2]
    let r : F64 := Fl.ofF64 (Float.F64.roundRat (t0.toRat.1 * c1.toRat.1) (t0.toRat.2 * c1.toRat.2) (t0_raw.signbit != c1_raw.signbit))
    have htw := raw64_round_abs_le_twice (t0.toRat.1 * c1.toRat.1) (t0.toRat.2 * c1.toRat.2) (t0_raw.signbit != c1_raw.signbit) hd hcap
    refine ⟨htw.1, ?_⟩
    rw [Int.natAbs_mul] at htw
    have h1 := Nat.mul_le_mul_right x.toRat.2 (Nat.mul_le_mul_left 1048576 htw.2)
    have h2 := Nat.mul_le_mul_right (c1.toRat.2 * r.toRat.2) (Nat.mul_le_mul_left 2 ht0.2)
    have h3 : t0.toRat.1.natAbs * c1.toRat.1.natAbs ≤ t0.toRat.1.natAbs * c1.toRat.2 := Nat.mul_le_mul_left _ hc1_le
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (finite_denominator_positive t0 ht0.1) (finite_denominator_positive c1 hc1_box.1))
    change 1048576 * r.toRat.1.natAbs * x.toRat.2 * (t0.toRat.2 * c1.toRat.2) ≤ 8 * x.toRat.1.natAbs * r.toRat.2 * (t0.toRat.2 * c1.toRat.2)
    have hstep1 : 1048576 * r.toRat.1.natAbs * x.toRat.2 * (t0.toRat.2 * c1.toRat.2) ≤
        1048576 * (2 * (t0.toRat.1.natAbs * c1.toRat.1.natAbs) * r.toRat.2) * x.toRat.2 := by
      have hA : 1048576 * r.toRat.1.natAbs * x.toRat.2 * (t0.toRat.2 * c1.toRat.2) =
          1048576 * (r.toRat.1.natAbs * (t0.toRat.2 * c1.toRat.2)) * x.toRat.2 := by ac_rfl
      rw [hA]; exact h1
    have hstep2 : 1048576 * (2 * (t0.toRat.1.natAbs * c1.toRat.1.natAbs) * r.toRat.2) * x.toRat.2 ≤
        2 * (1048576 * t0.toRat.1.natAbs * x.toRat.2) * (c1.toRat.2 * r.toRat.2) := by
      have hB : 1048576 * (2 * (t0.toRat.1.natAbs * c1.toRat.1.natAbs) * r.toRat.2) * x.toRat.2 =
          2 * 1048576 * x.toRat.2 * r.toRat.2 * (t0.toRat.1.natAbs * c1.toRat.1.natAbs) := by ac_rfl
      have hC : 2 * (1048576 * t0.toRat.1.natAbs * x.toRat.2) * (c1.toRat.2 * r.toRat.2) =
          2 * 1048576 * x.toRat.2 * r.toRat.2 * (t0.toRat.1.natAbs * c1.toRat.2) := by ac_rfl
      rw [hB, hC]; exact Nat.mul_le_mul_left _ h3
    have hstep3 : 2 * (4 * x.toRat.1.natAbs * t0.toRat.2) * (c1.toRat.2 * r.toRat.2) =
        8 * x.toRat.1.natAbs * r.toRat.2 * (t0.toRat.2 * c1.toRat.2) := by
      calc _ = (2 * 4) * (x.toRat.1.natAbs * r.toRat.2 * (t0.toRat.2 * c1.toRat.2)) := by ac_rfl
        _ = 8 * (x.toRat.1.natAbs * r.toRat.2 * (t0.toRat.2 * c1.toRat.2)) := rfl
        _ = 8 * x.toRat.1.natAbs * r.toRat.2 * (t0.toRat.2 * c1.toRat.2) := by ac_rfl
    exact Nat.le_trans hstep1 (Nat.le_trans hstep2 (by rw [← hstep3]; exact h2))
  let t2_raw := Float.F64.muladd (FP.to64 x) lo_raw t1_raw
  let t2 : F64 := Fl.ofF64 t2_raw
  have ht2 : t2.isfinite = true ∧ 1048576 * t2.toRat.1.natAbs * x.toRat.2 ≤ 106 * x.toRat.1.natAbs * t2.toRat.2 := by
    have r2 := raw64_of_f64 lo hlo.1; have r3 := raw64_of_f64 t1 ht1.1
    rw [of_to64] at r2 r3
    have hd := Nat.mul_pos (Nat.mul_pos hdx (finite_denominator_positive lo hlo.1)) (finite_denominator_positive t1 ht1.1)
    have hlo_abs : 1048576 * lo.toRat.1.natAbs ≤ 45 * lo.toRat.2 := by
      have := hlo.2.1; have := hlo.2.2; omega
    let n := x.toRat.1 * lo.toRat.1 * (t1.toRat.2 : Int) + t1.toRat.1 * ((x.toRat.2 * lo.toRat.2 : Nat) : Int)
    let d := x.toRat.2 * lo.toRat.2 * t1.toRat.2
    have hn_rel : 1048576 * n.natAbs * x.toRat.2 ≤ 53 * x.toRat.1.natAbs * d := by
      have htri := Int.natAbs_add_le (x.toRat.1 * lo.toRat.1 * (t1.toRat.2 : Int))
        (t1.toRat.1 * ((x.toRat.2 * lo.toRat.2 : Nat) : Int))
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
      have hA := Nat.mul_le_mul_left (x.toRat.1.natAbs * t1.toRat.2 * x.toRat.2) hlo_abs
      have hB := Nat.mul_le_mul_left (x.toRat.2 * lo.toRat.2) ht1.2
      have hA' : 1048576 * (x.toRat.1.natAbs * lo.toRat.1.natAbs * t1.toRat.2) * x.toRat.2 ≤
          45 * x.toRat.1.natAbs * d := by
        have h1 : 1048576 * (x.toRat.1.natAbs * lo.toRat.1.natAbs * t1.toRat.2) * x.toRat.2 =
            (x.toRat.1.natAbs * t1.toRat.2 * x.toRat.2) * (1048576 * lo.toRat.1.natAbs) := by ac_rfl
        have h2 : 45 * x.toRat.1.natAbs * d =
            (x.toRat.1.natAbs * t1.toRat.2 * x.toRat.2) * (45 * lo.toRat.2) := by dsimp only [d]; ac_rfl
        rw [h1, h2]; exact hA
      have hB' : 1048576 * (t1.toRat.1.natAbs * (x.toRat.2 * lo.toRat.2)) * x.toRat.2 ≤
          8 * x.toRat.1.natAbs * d := by
        have h1 : 1048576 * (t1.toRat.1.natAbs * (x.toRat.2 * lo.toRat.2)) * x.toRat.2 =
            (x.toRat.2 * lo.toRat.2) * (1048576 * t1.toRat.1.natAbs * x.toRat.2) := by ac_rfl
        have h2 : 8 * x.toRat.1.natAbs * d =
            (x.toRat.2 * lo.toRat.2) * (8 * x.toRat.1.natAbs * t1.toRat.2) := by dsimp only [d]; ac_rfl
        rw [h1, h2]; exact hB
      have hmul_tri := Nat.mul_le_mul_right x.toRat.2 (Nat.mul_le_mul_left 1048576 htri)
      rw [Nat.mul_add, Nat.add_mul] at hmul_tri
      have h53 : 45 * x.toRat.1.natAbs * d + 8 * x.toRat.1.natAbs * d = 53 * x.toRat.1.natAbs * d := by
        rw [Nat.mul_assoc 45, Nat.mul_assoc 8, Nat.mul_assoc 53, ← Nat.add_mul]
      dsimp only [n]; omega
    have hcap : n.natAbs < d * 2 ^ 10 := by
      have h1 := Nat.mul_le_mul_left 53 (Nat.mul_le_mul_right d hxb)
      have h2 := Nat.mul_le_mul_left 1000 hn_rel
      have hL : 1000 * (1048576 * n.natAbs * x.toRat.2) = (1048576000 * n.natAbs) * x.toRat.2 := by
        calc _ = (1000 * 1048576) * (n.natAbs * x.toRat.2) := by ac_rfl
          _ = 1048576000 * (n.natAbs * x.toRat.2) := rfl
          _ = (1048576000 * n.natAbs) * x.toRat.2 := by ac_rfl
      have hM : 1000 * (53 * x.toRat.1.natAbs * d) = 53 * (1000 * x.toRat.1.natAbs * d) := by ac_rfl
      have hR : 53 * (2101 * x.toRat.2 * d) = (111353 * d) * x.toRat.2 := by
        calc _ = (53 * 2101) * (d * x.toRat.2) := by ac_rfl
          _ = 111353 * (d * x.toRat.2) := rfl
          _ = (111353 * d) * x.toRat.2 := by ac_rfl
      have h3 : (1048576000 * n.natAbs) * x.toRat.2 ≤ (111353 * d) * x.toRat.2 :=
        Nat.le_trans (by rw [← hL]; exact h2) (by rw [hM, ← hR]; exact h1)
      have h4 := Nat.le_of_mul_le_mul_right h3 hdx
      omega
    dsimp only [t2, t2_raw]; rw [hx_eq]
    simp only [Float.F64.muladd, Float.F64.fma, rx.2.1, rx.2.2.1, r2.2.1, r2.2.2.1, r3.2.1, r3.2.2.1,
      Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
      rx.2.2.2.2, r2.2.2.2.2, r3.2.2.2.2]
    let r : F64 := Fl.ofF64 (Float.F64.roundRat n d ((FP.toD x).signbit != lo_raw.signbit && t1_raw.signbit))
    have htw := raw64_round_abs_le_twice n d ((FP.toD x).signbit != lo_raw.signbit && t1_raw.signbit) hd hcap
    refine ⟨htw.1, ?_⟩
    apply Nat.le_of_mul_le_mul_right _ hd
    have h1 := Nat.mul_le_mul_right x.toRat.2 (Nat.mul_le_mul_left 1048576 htw.2)
    have h2 := Nat.mul_le_mul_right r.toRat.2 (Nat.mul_le_mul_left 2 hn_rel)
    change 1048576 * r.toRat.1.natAbs * x.toRat.2 * d ≤ 106 * x.toRat.1.natAbs * r.toRat.2 * d
    have hL : 1048576 * r.toRat.1.natAbs * x.toRat.2 * d = 1048576 * (r.toRat.1.natAbs * d) * x.toRat.2 := by ac_rfl
    have hM : 1048576 * (2 * n.natAbs * r.toRat.2) * x.toRat.2 = 2 * (1048576 * n.natAbs * x.toRat.2) * r.toRat.2 := by ac_rfl
    have hR : 2 * (53 * x.toRat.1.natAbs * d) * r.toRat.2 = 106 * x.toRat.1.natAbs * r.toRat.2 * d := by
      calc _ = (2 * 53) * (x.toRat.1.natAbs * r.toRat.2 * d) := by ac_rfl
        _ = 106 * (x.toRat.1.natAbs * r.toRat.2 * d) := rfl
        _ = 106 * x.toRat.1.natAbs * r.toRat.2 * d := by ac_rfl
    exact Nat.le_trans (by rw [hL]; exact h1) (by rw [hM, ← hR]; exact h2)
  -- Step 6: Final `F64.muladd x hi t2` has nonzero numerator of the EXACT same sign as `x`!
  have rhi := raw64_of_f64 hi hhi_box.1; have rt2 := raw64_of_f64 t2 ht2.1
  rw [of_to64] at rhi rt2
  have hd := Nat.mul_pos (Nat.mul_pos hdx (finite_denominator_positive hi hhi_box.1)) (finite_denominator_positive t2 ht2.1)
  have hx_nz : x.toRat.1 ≠ 0 := finite_nonzero_numerator x hxf hxz
  let n_fin := x.toRat.1 * hi.toRat.1 * (t2.toRat.2 : Int) + t2.toRat.1 * ((x.toRat.2 * hi.toRat.2 : Nat) : Int)
  have hmain_gt_tail : (t2.toRat.1 * ((x.toRat.2 * hi.toRat.2 : Nat) : Int)).natAbs <
      (x.toRat.1 * hi.toRat.1 * (t2.toRat.2 : Int)).natAbs := by
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    have hhi_nat : hi.toRat.2 ≤ hi.toRat.1.natAbs := by omega
    have h1 := Nat.mul_le_mul_left (x.toRat.1.natAbs * t2.toRat.2) hhi_nat
    have h2 := Nat.mul_le_mul_left hi.toRat.2 ht2.2
    have hpos : 0 < x.toRat.1.natAbs * hi.toRat.2 * t2.toRat.2 :=
      Nat.mul_pos (Nat.mul_pos (by omega) (finite_denominator_positive hi hhi_box.1)) (finite_denominator_positive t2 ht2.1)
    have hA : 1048576 * (t2.toRat.1.natAbs * (x.toRat.2 * hi.toRat.2)) =
        hi.toRat.2 * (1048576 * t2.toRat.1.natAbs * x.toRat.2) := by ac_rfl
    have hB : hi.toRat.2 * (106 * x.toRat.1.natAbs * t2.toRat.2) =
        106 * (x.toRat.1.natAbs * hi.toRat.2 * t2.toRat.2) := by ac_rfl
    have hC : x.toRat.1.natAbs * hi.toRat.2 * t2.toRat.2 ≤ x.toRat.1.natAbs * hi.toRat.1.natAbs * t2.toRat.2 := by
      have hL : x.toRat.1.natAbs * hi.toRat.2 * t2.toRat.2 = x.toRat.1.natAbs * t2.toRat.2 * hi.toRat.2 := by ac_rfl
      have hR : x.toRat.1.natAbs * hi.toRat.1.natAbs * t2.toRat.2 = x.toRat.1.natAbs * t2.toRat.2 * hi.toRat.1.natAbs := by ac_rfl
      rw [hL, hR]; exact h1
    omega
  have hn_ne : n_fin ≠ 0 ∧ decide (n_fin < 0) = x.signbit := by
    have hhi_pos : 0 < hi.toRat.1 := by
      have := Int.natCast_pos.mpr (finite_denominator_positive hi hhi_box.1); omega
    have hpos_t2d : 0 < (t2.toRat.2 : Int) := Int.natCast_pos.mpr (finite_denominator_positive t2 ht2.1)
    cases hxs : x.signbit
    · have hx_pos : 0 < x.toRat.1 := by have := (finite_numerator_sign x hxf).1 hxs; omega
      have hterm_pos : 0 < x.toRat.1 * hi.toRat.1 * (t2.toRat.2 : Int) :=
        Int.mul_pos (Int.mul_pos hx_pos hhi_pos) hpos_t2d
      have hfin_pos : 0 < n_fin := by dsimp only [n_fin]; omega
      exact ⟨by omega, decide_eq_false (by omega)⟩
    · have hx_neg : x.toRat.1 < 0 := by have := (finite_numerator_sign x hxf).2 hxs; omega
      have hterm_neg : x.toRat.1 * hi.toRat.1 * (t2.toRat.2 : Int) < 0 :=
        Int.mul_neg_of_neg_of_pos (Int.mul_neg_of_neg_of_pos hx_neg hhi_pos) hpos_t2d
      have hfin_neg : n_fin < 0 := by dsimp only [n_fin]; omega
      exact ⟨by omega, decide_eq_true hfin_neg⟩
  have hmain_cls : (sinhKernel64 x).isnan = false ∧ (sinhKernel64 x).signbit = x.signbit := by
    change (Fl.ofF64 (Float.F64.muladd (FP.to64 x) hi_raw t2_raw)).isnan = false ∧
      (Fl.ofF64 (Float.F64.muladd (FP.to64 x) hi_raw t2_raw)).signbit = x.signbit
    rw [hx_eq]
    simp only [Float.F64.muladd, Float.F64.fma, rx.2.1, rx.2.2.1, rhi.2.1, rhi.2.2.1, rt2.2.1, rt2.2.2.1,
      Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
      rx.2.2.2.2, rhi.2.2.2.2, rt2.2.2.2.2]
    have hcls := Binary64Rounding.roundRat_class n_fin (x.toRat.2 * hi.toRat.2 * t2.toRat.2)
      ((FP.toD x).signbit != hi_raw.signbit && t2_raw.signbit) hd
    exact ⟨(Binary64Rounding.ofF64_isnan _).trans hcls.1,
      (Binary64Rounding.ofF64_signbit _).trans (hcls.2.trans (by simp [hn_ne.1, hn_ne.2]))⟩
  have hrx2 := (raw64_of_f64 x2 hx2_box.1).1; rw [of_to64] at hrx2
  have hrx2lo := (raw64_of_f64 x2lo hx2lo_box.1).1; rw [of_to64] at hrx2lo
  have hrlo := (raw64_of_f64 lo hlo.1).1; rw [of_to64] at hrlo
  have hrt0 := (raw64_of_f64 t0 ht0.1).1; rw [of_to64] at hrt0
  have hrt1 := (raw64_of_f64 t1 ht1.1).1; rw [of_to64] at hrt1
  refine ⟨hmain_cls.1, hmain_cls.2, hrx2, hrx2lo, rhi.1, hrlo, hrt0, hrt1, rt2.1, ?_⟩
  change (FP.to64 x).toRat.1 * hi_raw.toRat.1 * (t2_raw.toRat.2 : Int) +
    t2_raw.toRat.1 * (((FP.to64 x).toRat.2 * hi_raw.toRat.2 : Nat) : Int) ≠ 0
  rw [hx_eq, rx.2.2.2.2, rhi.2.2.2.2, rt2.2.2.2.2]
  exact hn_ne.1

theorem sinhKernel64_class (x : F64) (hxf : x.isfinite = true) (hxz : x.iszero = false)
    (hxb : 1000 * x.toRat.1.natAbs ≤ 2101 * x.toRat.2) :
    (sinhKernel64 x).isnan = false ∧ (sinhKernel64 x).signbit = x.signbit :=
  let h := sinhKernel64_parts x hxf hxz hxb
  ⟨h.1, h.2.1⟩

/-! ## `tanhKernel32` and `tanhKernel64` bounds -/

private theorem below_one_abs_of_rat_le (T : FTy) (y : FV T) (hyf : y.isfinite = true)
    (hle : y.toRat.1.natAbs ≤ y.toRat.2) :
    FloatOperations.BelowOne (FP.abs y) := by
  have ha := abs_nonneg T y (UnitValue.finite_not_nan y hyf)
  refine ⟨ha.1, ha.2, ?_⟩
  have hW := Nat.two_pow_pos (T.fmt.eb + T.fmt.sb)
  have hlt : y.magnitude < 2 ^ (T.fmt.eb + T.fmt.sb) := Nat.mod_lt y.toBits hW
  have hw : 2 ^ T.fmt.width = 2 * 2 ^ (T.fmt.eb + T.fmt.sb) := by cases T <;> decide
  have hbits : (FP.abs y).toBits = y.magnitude := by
    unfold FP.abs; change y.magnitude % 2 ^ T.fmt.width = y.magnitude
    exact Nat.mod_eq_of_lt (by omega)
  have hpow : 2 ^ (T.fmt.eb + T.fmt.sb) = 2 ^ T.fmt.eb * 2 ^ T.fmt.sb := Nat.pow_add 2 _ _
  have hexp : (FP.abs y).expField = y.expField := by
    unfold Fl.magnitude at hbits
    unfold Fl.expField
    rw [hbits, hpow, Nat.mul_comm, Nat.mod_mul_right_div_self]
    exact Nat.mod_mod _ _
  have hfrac : (FP.abs y).frac = y.frac := by
    unfold Fl.magnitude at hbits
    unfold Fl.frac
    rw [hbits, hpow, Nat.mul_comm, Nat.mod_mul_right_mod]
  have habs_f : (FP.abs y).isfinite = true := by
    unfold Fl.isfinite; rw [hexp]; exact hyf
  have habs_rat : (FP.abs y).toRat.1 = (y.toRat.1.natAbs : Int) ∧ (FP.abs y).toRat.2 = y.toRat.2 := by
    unfold Fl.toRat
    rw [habs_f, hyf, hexp, hfrac, ha.2]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    by_cases hp : (if y.expField == 0 then 1 - (T.fmt.bias : Int) - T.fmt.sb
        else (y.expField : Int) - T.fmt.bias - T.fmt.sb) ≥ 0
    · simp only [hp, ite_true]
      cases y.signbit
      · simp only [Bool.false_eq_true, ite_false]
        exact ⟨(Int.natAbs_of_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))).symm, trivial⟩
      · simp only [ite_true]
        rw [Int.neg_mul, Int.natAbs_neg]
        exact ⟨(Int.natAbs_of_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))).symm, trivial⟩
    · simp only [hp, ite_false]
      cases y.signbit
      · simp only [Bool.false_eq_true, ite_false]
        exact ⟨(Int.natAbs_of_nonneg (Int.natCast_nonneg _)).symm, trivial⟩
      · simp only [ite_true]
        rw [Int.natAbs_neg]
        exact ⟨(Int.natAbs_of_nonneg (Int.natCast_nonneg _)).symm, trivial⟩
  exact (UnitValue.le_one_iff T (FP.abs y) habs_f ha.2).mpr (by rw [habs_rat.1, habs_rat.2]; exact Int.ofNat_le.mpr hle)

theorem tanhKernel32_class (x : F32) (hxf : x.isfinite = true)
    (hxb : 10 * x.toRat.1.natAbs ≤ 7 * x.toRat.2) :
    let y := FP.mul x (tanhKernel32 (FP.mul x x))
    FloatOperations.BelowOne (FP.abs y) ∧ y.signbit = x.signbit := by
  have hx2_box : Box32 (-4194304) 4194304 (FP.mul x x) := by
    have hmul := RoundBound.mul32_eq_roundRat x x hxf hxf
    have hdx := finite_denominator_positive x hxf
    have hd : 0 < x.toRat.2 * x.toRat.2 := Nat.mul_pos hdx hdx
    have hsq_nn : 0 ≤ x.toRat.1 * x.toRat.1 := by
      by_cases h : 0 ≤ x.toRat.1; · exact Int.mul_nonneg h h
      · have := Int.mul_nonneg (show 0 ≤ -x.toRat.1 by omega) (show 0 ≤ -x.toRat.1 by omega)
        simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg] at this; exact this
    have hsq_le : 100 * (x.toRat.1 * x.toRat.1) ≤ 49 * ((x.toRat.2 * x.toRat.2 : Nat) : Int) := by
      have h1 := Nat.mul_le_mul hxb hxb
      have h2 : 100 * (x.toRat.1 * x.toRat.1).natAbs ≤ 49 * (x.toRat.2 * x.toRat.2) := by
        rw [Int.natAbs_mul]; grind
      have h3 := Int.ofNat_le.mpr h2
      simp only [Int.natCast_mul] at h3
      rw [Int.natAbs_of_nonneg hsq_nn] at h3
      grind
    rw [hmul, bne_self_eq_false]
    have hcap : (x.toRat.1 * x.toRat.1).natAbs < (x.toRat.2 * x.toRat.2) * 2 ^ 2 := by
      have := Int.natCast_pos.mpr hd; omega
    have hpow : ((2 ^ (FTy.f32.fmt.sb + 2 - 2) : Nat) : Int) = 8388608 := by decide
    have hb := round_between .f32 (x.toRat.1 * x.toRat.1) (x.toRat.2 * x.toRat.2) false 2 (-4194304) 4194304
      hd (by decide) hcap (by rw [hpow]; omega) (by rw [hpow]; omega)
    exact hb
  have fma_s : ∀ (a b c : F32) (X Y L U lo hi : Int),
      0 ≤ X → 0 ≤ Y → Box32 (-X) X a → Box32 (-Y) Y b → Box32 L U c →
      (lo + 1) * 8388608 ≤ L * 8388608 - X * Y →
      U * 8388608 + X * Y ≤ (hi - 1) * 8388608 →
      -33554431 ≤ lo + 1 → hi - 1 ≤ 33554431 →
      Box32 lo hi (FP.muladd a b c) := by
    intro a b c X Y L U lo hi hX hY ha hb hc hlo hhi hLcap hUcap
    obtain ⟨s, hs⟩ := fma32_eq_roundRat a b c ha.1 hb.1 hc.1
    have hda := Int.natCast_pos.mpr (finite_denominator_positive a ha.1)
    have hdb := Int.natCast_pos.mpr (finite_denominator_positive b hb.1)
    have hdc := Int.natCast_pos.mpr (finite_denominator_positive c hc.1)
    have hd : 0 < a.toRat.2 * b.toRat.2 * c.toRat.2 :=
      Nat.mul_pos (Nat.mul_pos (finite_denominator_positive a ha.1) (finite_denominator_positive b hb.1))
        (finite_denominator_positive c hc.1)
    let n := a.toRat.1 * b.toRat.1 * (c.toRat.2 : Int) + c.toRat.1 * ((a.toRat.2 * b.toRat.2 : Nat) : Int)
    let d := a.toRat.2 * b.toRat.2 * c.toRat.2
    have ha_abs : 8388608 * (a.toRat.1.natAbs : Int) ≤ X * (a.toRat.2 : Int) := by
      have hL := ha.2.1; have hU := ha.2.2; rw [Int.neg_mul] at hL; omega
    have hb_abs : 8388608 * (b.toRat.1.natAbs : Int) ≤ Y * (b.toRat.2 : Int) := by
      have hL := hb.2.1; have hU := hb.2.2; rw [Int.neg_mul] at hL; omega
    have hab_abs : (8388608 * 8388608) * ((a.toRat.1 * b.toRat.1).natAbs : Int) ≤
        X * Y * ((a.toRat.2 : Int) * (b.toRat.2 : Int)) := by
      have h1 := Int.mul_le_mul_of_nonneg_right ha_abs (by omega : 0 ≤ 8388608 * (b.toRat.1.natAbs : Int))
      have h2 := Int.mul_le_mul_of_nonneg_left hb_abs (Int.mul_nonneg hX (Int.le_of_lt hda))
      rw [Int.natAbs_mul, Int.natCast_mul]
      calc
        (8388608 * 8388608) * ((a.toRat.1.natAbs : Int) * (b.toRat.1.natAbs : Int)) =
            (8388608 * (a.toRat.1.natAbs : Int)) * (8388608 * (b.toRat.1.natAbs : Int)) := by ac_rfl
        _ ≤ (X * (a.toRat.2 : Int)) * (8388608 * (b.toRat.1.natAbs : Int)) := h1
        _ ≤ (X * (a.toRat.2 : Int)) * (Y * (b.toRat.2 : Int)) := h2
        _ = X * Y * ((a.toRat.2 : Int) * (b.toRat.2 : Int)) := by ac_rfl
    have hab_L : -(X * Y * ((a.toRat.2 : Int) * (b.toRat.2 : Int))) ≤ (8388608 * 8388608) * (a.toRat.1 * b.toRat.1) := by
      have : -((a.toRat.1 * b.toRat.1).natAbs : Int) ≤ a.toRat.1 * b.toRat.1 := by omega
      have := Int.mul_le_mul_of_nonneg_left this (by decide : (0 : Int) ≤ 8388608 * 8388608)
      rw [Int.mul_neg] at this; omega
    have hab_U : (8388608 * 8388608) * (a.toRat.1 * b.toRat.1) ≤ X * Y * ((a.toRat.2 : Int) * (b.toRat.2 : Int)) := by
      have : a.toRat.1 * b.toRat.1 ≤ ((a.toRat.1 * b.toRat.1).natAbs : Int) := by omega
      have := Int.mul_le_mul_of_nonneg_left this (by decide : (0 : Int) ≤ 8388608 * 8388608)
      omega
    have hdI : (d : Int) = (a.toRat.2 : Int) * (b.toRat.2 : Int) * (c.toRat.2 : Int) := by simp only [d, Int.natCast_mul]
    have hlow : (lo + 1) * (d : Int) ≤ 8388608 * n := by
      have h1 := Int.mul_le_mul_of_nonneg_right hab_L (Int.le_of_lt hdc)
      have h2 := Int.mul_le_mul_of_nonneg_right hc.2.1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 8388608)
        (Int.mul_nonneg (Int.le_of_lt hda) (Int.le_of_lt hdb)))
      have h3 := Int.mul_le_mul_of_nonneg_right hlo (Int.natCast_nonneg d)
      have hsum : (lo + 1) * (d : Int) * 8388608 ≤ (8388608 * n) * 8388608 := by
        dsimp only [n]; simp only [Int.natCast_mul]; rw [hdI] at h3; grind
      exact Int.le_of_mul_le_mul_right hsum (by decide)
    have hhigh : 8388608 * n ≤ (hi - 1) * (d : Int) := by
      have h1 := Int.mul_le_mul_of_nonneg_right hab_U (Int.le_of_lt hdc)
      have h2 := Int.mul_le_mul_of_nonneg_right hc.2.2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 8388608)
        (Int.mul_nonneg (Int.le_of_lt hda) (Int.le_of_lt hdb)))
      have h3 := Int.mul_le_mul_of_nonneg_right hhi (Int.natCast_nonneg d)
      have hsum : (8388608 * n) * 8388608 ≤ (hi - 1) * (d : Int) * 8388608 := by
        dsimp only [n]; simp only [Int.natCast_mul]; rw [hdI] at h3; grind
      exact Int.le_of_mul_le_mul_right hsum (by decide)
    have hcap : n.natAbs < d * 2 ^ 2 := by
      have hdP : (0 : Int) < (d : Int) := Int.natCast_pos.mpr hd
      have h1 := Int.mul_le_mul_of_nonneg_right hLcap (Int.le_of_lt hdP)
      have h2 := Int.mul_le_mul_of_nonneg_right hUcap (Int.le_of_lt hdP)
      omega
    change Box32 lo hi (FP.fma a b c); rw [hs]
    have hpow : ((2 ^ (FTy.f32.fmt.sb + 2 - 2) : Nat) : Int) = 8388608 := by decide
    exact round_between .f32 n d s 2 lo hi hd (by decide) hcap (by rw [hpow]; exact hlow) (by rw [hpow]; exact hhigh)
  have h5 : Box32 (-42384) 42384 (FP.lit .f32 0xbba58fa2) := by decide
  have h4 := fma_s (FP.mul x x) _ (FP.lit .f32 0x3ca3a310) 4194304 42384 167564 167565 146368 188761
    (by decide) (by decide) hx2_box h5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 := fma_s (FP.mul x x) _ (FP.lit .f32 0xbd5b2657) 4194304 188761 (-448819) (-448818) (-543204) (-354433)
    (by decide) (by decide) hx2_box ⟨h4.1, by have := h4.2.1; omega, h4.2.2⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := fma_s (FP.mul x x) _ (FP.lit .f32 0x3e087aa6) 4194304 543204 1118036 1118037 846430 1389643
    (by decide) (by decide) hx2_box ⟨h3.1, h3.2.1, by have := h3.2.2; omega⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 := fma_s (FP.mul x x) _ (FP.lit .f32 0xbeaaaa63) 4194304 1389643 (-2796185) (-2796184) (-3491011) (-2101358)
    (by decide) (by decide) hx2_box ⟨h2.1, by have := h2.2.1; omega, h2.2.2⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0 := fma_s (FP.mul x x) _ (FP.lit .f32 0x3f800000) 4194304 3491011 8388608 8388608 6643098 10134118
    (by decide) (by decide) hx2_box ⟨h1.1, h1.2.1, by have := h1.2.2; omega⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  let k := tanhKernel32 (FP.mul x x)
  have hk_box : Box32 6643098 10134118 k := h0
  have hk_nn := Box32.nonnegative 6643098 10134118 k hk_box (by decide)
  have hk_pos : 0 < k.toRat.1 := by
    have := hk_box.2.1; have := Int.natCast_pos.mpr (finite_denominator_positive k hk_box.1); omega
  have hmul_eq := RoundBound.mul32_eq_roundRat x k hxf hk_box.1
  have hd := Nat.mul_pos (finite_denominator_positive x hxf) (finite_denominator_positive k hk_box.1)
  have hprod_le : (x.toRat.1 * k.toRat.1).natAbs ≤ x.toRat.2 * k.toRat.2 := by
    have hk_le : 8388608 * k.toRat.1.natAbs ≤ 10134118 * k.toRat.2 := by
      have := hk_box.2.2; omega
    rw [Int.natAbs_mul]
    have := Nat.mul_le_mul hxb hk_le
    grind
  dsimp only
  rw [hmul_eq, hk_nn, Bool.bne_false]
  have hcls := RationalRounding.roundRat_class .f32 (x.toRat.1 * k.toRat.1) (x.toRat.2 * k.toRat.2) x.signbit hd
  have hy_sign : (Fl.roundRat (x.toRat.1 * k.toRat.1) (x.toRat.2 * k.toRat.2) x.signbit : F32).signbit = x.signbit := by
    refine hcls.2.trans ?_
    by_cases hx0 : x.toRat.1 = 0
    · simp [hx0]
    · have hp_ne : x.toRat.1 * k.toRat.1 ≠ 0 := Int.mul_ne_zero hx0 (by omega)
      have hs_eq : decide (x.toRat.1 * k.toRat.1 < 0) = x.signbit := by
        cases hxs : x.signbit
        · have hxnn := (finite_numerator_sign x hxf).1 hxs
          exact decide_eq_false (by have := Int.mul_nonneg hxnn (show 0 ≤ k.toRat.1 by omega); omega)
        · have hxnp := (finite_numerator_sign x hxf).2 hxs
          exact decide_eq_true (Int.mul_neg_of_neg_of_pos (by omega) hk_pos)
      simp [hp_ne, hs_eq]
  have hcap : (x.toRat.1 * k.toRat.1).natAbs < x.toRat.2 * k.toRat.2 * 2 ^ 2 := by omega
  have hpow : ((2 ^ (FTy.f32.fmt.sb + 2 - 2) : Nat) : Int) = 8388608 := by decide
  have hrb := round_between .f32 (x.toRat.1 * k.toRat.1) (x.toRat.2 * k.toRat.2) x.signbit 2 (-8388608) 8388608
    hd (by decide) hcap
    (by
      rw [hpow]
      have h1 : 10 * 8388608 * (x.toRat.1 * k.toRat.1).natAbs ≤ 7 * 10134118 * (x.toRat.2 * k.toRat.2) := by
        have hk_le : 8388608 * k.toRat.1.natAbs ≤ 10134118 * k.toRat.2 := by have := hk_box.2.2; omega
        rw [Int.natAbs_mul]; have := Nat.mul_le_mul hxb hk_le; grind
      omega)
    (by
      rw [hpow]
      have h1 : 10 * 8388608 * (x.toRat.1 * k.toRat.1).natAbs ≤ 7 * 10134118 * (x.toRat.2 * k.toRat.2) := by
        have hk_le : 8388608 * k.toRat.1.natAbs ≤ 10134118 * k.toRat.2 := by have := hk_box.2.2; omega
        rw [Int.natAbs_mul]; have := Nat.mul_le_mul hxb hk_le; grind
      omega)
  have hy_abs1 : (Fl.roundRat (x.toRat.1 * k.toRat.1) (x.toRat.2 * k.toRat.2) x.signbit : F32).toRat.1.natAbs ≤
      (Fl.roundRat (x.toRat.1 * k.toRat.1) (x.toRat.2 * k.toRat.2) x.signbit : F32).toRat.2 := by
    have hL := hrb.2.1; have hU := hrb.2.2; rw [hpow] at hL hU; omega
  exact ⟨below_one_abs_of_rat_le .f32 _ hrb.1 hy_abs1, hy_sign⟩

theorem tanhKernel64_class (x : F64) (hxf : x.isfinite = true)
    (hxb : 2000 * x.toRat.1.natAbs ≤ 1001 * x.toRat.2) :
    let y := FP.mul x (tanhKernel64 (FP.mul x x))
    FloatOperations.BelowOne (FP.abs y) ∧ y.signbit = x.signbit := by
  have hx2_box : Box20 (-262700) 262700 (FP.mul x x) := by
    have ra := raw64_of_f64 x hxf
    have hdx := finite_denominator_positive x hxf
    have hd : 0 < x.toRat.2 * x.toRat.2 := Nat.mul_pos hdx hdx
    have hsq_nn : 0 ≤ x.toRat.1 * x.toRat.1 := by
      by_cases h : 0 ≤ x.toRat.1; · exact Int.mul_nonneg h h
      · have := Int.mul_nonneg (show 0 ≤ -x.toRat.1 by omega) (show 0 ≤ -x.toRat.1 by omega)
        simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg] at this; exact this
    have hsq_le : 4000000 * (x.toRat.1 * x.toRat.1) ≤ 1002001 * ((x.toRat.2 * x.toRat.2 : Nat) : Int) := by
      have h1 := Nat.mul_le_mul hxb hxb
      have h2 : 4000000 * (x.toRat.1 * x.toRat.1).natAbs ≤ 1002001 * (x.toRat.2 * x.toRat.2) := by
        rw [Int.natAbs_mul]; grind
      have h3 := Int.ofNat_le.mpr h2
      simp only [Int.natCast_mul] at h3
      rw [Int.natAbs_of_nonneg hsq_nn] at h3
      grind
    change Box20 (-262700) 262700 (FP.ofD (Float.F64.mul (FP.toD x) (FP.toD x)))
    rw [ofD64]
    simp only [Float.F64.mul, ra.2.1, ra.2.2.1, Bool.false_and, Bool.and_false, Bool.false_or,
      Bool.false_eq_true, bne_self_eq_false, ite_false, ra.2.2.2.2]
    have hcap : (x.toRat.1 * x.toRat.1).natAbs < (x.toRat.2 * x.toRat.2) * 2 ^ 4 := by
      have := Int.natCast_pos.mpr hd; omega
    exact raw64_round_box20 (x.toRat.1 * x.toRat.1) (x.toRat.2 * x.toRat.2) false (-262700) 262700
      hd hcap (by omega) (by omega)
  let x2 := FP.mul x x
  have h10 : Box20 (f := FTy.f64.fmt) (-59) 59 (Fl.ofF64 (MathFuncs.lit 0x3f0d3af7e2c4393e)) := box20_double (by decide)
  have h9 := f64_fma_signed_box20 x2 (Fl.ofF64 (MathFuncs.lit 0x3f0d3af7e2c4393e))
    (Fl.ofF64 (MathFuncs.lit 0xbf2c5fb87466544f)) 262700 59 (-227) (-226) (-244) (-209)
    (by decide) (by decide) hx2_box h10 (box20_double (by decide)) (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at h9
  have h8 := f64_fma_signed_box20 x2 _ (Fl.ofF64 (MathFuncs.lit 0x3f4316cd401e8467))
    262700 244 610 611 546 675
    (by decide) (by decide) hx2_box ⟨h9.1, h9.2.1, by have := h9.2.2; omega⟩ (box20_double (by decide))
    (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at h8
  have h7 := f64_fma_signed_box20 x2 _ (Fl.ofF64 (MathFuncs.lit 0xbf57d39a6fb81983))
    262700 675 (-1525) (-1524) (-1697) (-1352)
    (by decide) (by decide) hx2_box ⟨h8.1, by have := h8.2.1; omega, h8.2.2⟩ (box20_double (by decide))
    (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at h7
  have h6 := f64_fma_signed_box20 x2 _ (Fl.ofF64 (MathFuncs.lit 0x3f6d6cc85ea08b17))
    262700 1697 3766 3767 3338 4195
    (by decide) (by decide) hx2_box ⟨h7.1, h7.2.1, by have := h7.2.2; omega⟩ (box20_double (by decide))
    (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at h6
  have h5 := f64_fma_signed_box20 x2 _ (Fl.ofF64 (MathFuncs.lit 0xbf8226e0b5fe36ab))
    262700 4195 (-9294) (-9293) (-10347) (-8240)
    (by decide) (by decide) hx2_box ⟨h6.1, by have := h6.2.1; omega, h6.2.2⟩ (box20_double (by decide))
    (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at h5
  have h4 := f64_fma_signed_box20 x2 _ (Fl.ofF64 (MathFuncs.lit 0x3f9664f47509d10f))
    262700 10347 22931 22932 20336 25527
    (by decide) (by decide) hx2_box ⟨h5.1, h5.2.1, by have := h5.2.2; omega⟩ (box20_double (by decide))
    (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at h4
  have h3 := f64_fma_signed_box20 x2 _ (Fl.ofF64 (MathFuncs.lit 0xbfaba1ba1b4f12d3))
    262700 25527 (-56590) (-56589) (-62988) (-50191)
    (by decide) (by decide) hx2_box ⟨h4.1, by have := h4.2.1; omega, h4.2.2⟩ (box20_double (by decide))
    (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at h3
  have h2 := f64_fma_signed_box20 x2 _ (Fl.ofF64 (MathFuncs.lit 0x3fc111111110b47e))
    262700 62988 139810 139811 124027 155594
    (by decide) (by decide) hx2_box ⟨h3.1, h3.2.1, by have := h3.2.2; omega⟩ (box20_double (by decide))
    (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at h2
  have h1 := f64_fma_signed_box20 x2 _ (Fl.ofF64 (MathFuncs.lit 0xbfd5555555555508))
    262700 155594 (-349526) (-349525) (-388510) (-310541)
    (by decide) (by decide) hx2_box ⟨h2.1, by have := h2.2.1; omega, h2.2.2⟩ (box20_double (by decide))
    (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at h1
  have h0 := f64_fma_signed_box20 x2 _ (Fl.ofF64 (MathFuncs.lit 0x3ff0000000000000))
    262700 388510 1048576 1048576 951240 1145912
    (by decide) (by decide) hx2_box ⟨h1.1, h1.2.1, by have := h1.2.2; omega⟩ (box20_double (by decide))
    (by decide) (by decide) (by decide) (by decide)
  rw [of_to64, of_to64] at h0
  let k : F64 := tanhKernel64 x2
  have hk_box : Box20 951240 1145912 k := by
    have hto : FP.toD x2 = FP.to64 x2 := toD64 x2
    change Box20 (f := FTy.f64.fmt) 951240 1145912 (Fl.ofF64 (MathFuncs.horner (FP.to64 x2) _))
    rw [← hto]
    simpa only [MathFuncs.horner, Float.F64.muladd] using h0
  have hk_pos : 0 < k.toRat.1 := by
    have := hk_box.2.1; have := Int.natCast_pos.mpr (finite_denominator_positive k hk_box.1); omega
  have hk_sign : k.signbit = false := by
    cases hs : k.signbit
    · rfl
    · have := (finite_numerator_sign k hk_box.1).2 hs; omega
  have rx := raw64_of_f64 x hxf
  have rk := raw64_of_f64 k hk_box.1
  have hd := Nat.mul_pos (finite_denominator_positive x hxf) (finite_denominator_positive k hk_box.1)
  have hprod_bound : 2000 * 1048576 * (x.toRat.1 * k.toRat.1).natAbs ≤
      1001 * 1145912 * (x.toRat.2 * k.toRat.2) := by
    have hk_le : 1048576 * k.toRat.1.natAbs ≤ 1145912 * k.toRat.2 := by
      have := hk_box.2.2; omega
    rw [Int.natAbs_mul]
    have := Nat.mul_le_mul hxb hk_le
    grind
  have hcap : (x.toRat.1 * k.toRat.1).natAbs < (x.toRat.2 * k.toRat.2) * 2 ^ 4 := by
    have := Int.natCast_pos.mpr hd; omega
  have hy_eq : FP.mul x k = Fl.ofF64 (Float.F64.roundRat (x.toRat.1 * k.toRat.1) (x.toRat.2 * k.toRat.2) x.signbit) := by
    change FP.ofD (Float.F64.mul (FP.toD x) (FP.toD k)) = _
    rw [ofD64]
    simp only [Float.F64.mul, rx.2.1, rx.2.2.1, rk.2.1, rk.2.2.1, rx.2.2.2.1, rk.2.2.2.1, hk_sign,
      Bool.bne_false, Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
      rx.2.2.2.2, rk.2.2.2.2]
    rfl
  dsimp only
  change FloatOperations.BelowOne (FP.abs (FP.mul x k)) ∧ (FP.mul x k).signbit = x.signbit
  rw [hy_eq]
  let ry : F64 := Fl.ofF64 (Float.F64.roundRat (x.toRat.1 * k.toRat.1) (x.toRat.2 * k.toRat.2) x.signbit)
  have hcls := Binary64Rounding.roundRat_class (x.toRat.1 * k.toRat.1) (x.toRat.2 * k.toRat.2) x.signbit hd
  have hy_sign : ry.signbit = x.signbit := by
    refine (Binary64Rounding.ofF64_signbit _).trans (hcls.2.trans ?_)
    by_cases hx0 : x.toRat.1 = 0
    · simp [hx0]
    · have hp_ne : x.toRat.1 * k.toRat.1 ≠ 0 := Int.mul_ne_zero hx0 (by omega)
      have hs_eq : decide (x.toRat.1 * k.toRat.1 < 0) = x.signbit := by
        cases hxs : x.signbit
        · have hxnn := (finite_numerator_sign x hxf).1 hxs
          exact decide_eq_false (by have := Int.mul_nonneg hxnn (show 0 ≤ k.toRat.1 by omega); omega)
        · have hxnp := (finite_numerator_sign x hxf).2 hxs
          exact decide_eq_true (Int.mul_neg_of_neg_of_pos (by omega) hk_pos)
      simp [hp_ne, hs_eq]
  have hy_box : Box20 (-1048576) 1048576 ry :=
    raw64_round_box20 (x.toRat.1 * k.toRat.1) (x.toRat.2 * k.toRat.2) x.signbit
      (-1048576) 1048576 hd hcap (by omega) (by omega)
  have hy_le : ry.toRat.1.natAbs ≤ ry.toRat.2 := by
    have hL := hy_box.2.1; have hU := hy_box.2.2; omega
  exact ⟨below_one_abs_of_rat_le .f64 ry hy_box.1 hy_le, hy_sign⟩

/-! ## Uniform arithmetic helpers for forward hyperbolic branches -/

private theorem raw64_neg_props (z : Float.F64)
    (hf : Float.F64.isfinite z = true) (hs : Float.F64.signbit z = false) :
    Float.F64.isfinite (Float.F64.neg z) = true ∧
    Float.F64.isnan (Float.F64.neg z) = false ∧
    Float.F64.isinf (Float.F64.neg z) = false ∧
    Float.F64.signbit (Float.F64.neg z) = true ∧
    (Float.F64.toRat (Float.F64.neg z)).1 = -(Float.F64.toRat z).1 ∧
    (Float.F64.toRat (Float.F64.neg z)).2 = (Float.F64.toRat z).2 := by
  have h := raw64_neg_props_any z
  exact ⟨h.2.2.1.trans hf, h.1.trans (Binary64Zeros.finite_not_nan z hf),
    h.2.1.trans (Binary64Zeros.finite_not_inf z hf),
    h.2.2.2.2.1.trans (by rw [hs]; rfl), h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

private theorem rat_ge_two_local (T : FTy) (e : FV T) (hef : e.isfinite = true)
    (hes : e.signbit = false) (hge2 : FP.le (FP.ofInt T 2) e = true) :
    2 * (e.toRat.2 : Int) ≤ e.toRat.1 := by
  have h2f : (FP.ofInt T 2).isfinite = true ∧ (FP.ofInt T 2).signbit = false ∧
      (FP.ofInt T 2).isnan = false := by cases T <;> decide
  have hb := (FloatOrdering.nonnegative_le_iff (FP.ofInt T 2) e h2f.2.2
    (UnitValue.finite_not_nan e hef) h2f.2.1 hes).mp hge2
  have hmag : (FP.ofInt T 2).magnitude ≤ e.magnitude := by
    unfold Fl.magnitude
    rw [Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits (FP.ofInt T 2) h2f.2.1),
        Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits e hes)]
    exact hb
  have hr := ExpBounds.magnitude_rat_le_fty T (FP.ofInt T 2) e h2f.1 hef hmag
  have h2r : (FP.ofInt T 2).toRat.1.natAbs = 2 * (FP.ofInt T 2).toRat.2 ∧
      0 < (FP.ofInt T 2).toRat.2 := by cases T <;> decide
  rw [h2r.1] at hr
  have hnat : 2 * e.toRat.2 ≤ e.toRat.1.natAbs :=
    Nat.le_of_mul_le_mul_right (by
      calc
        (2 * e.toRat.2) * (FP.ofInt T 2).toRat.2 = (2 * (FP.ofInt T 2).toRat.2) * e.toRat.2 := by ac_rfl
        _ ≤ e.toRat.1.natAbs * (FP.ofInt T 2).toRat.2 := hr) h2r.2
  have henn := (finite_numerator_sign e hef).1 hes
  omega

theorem roundRat_ge_two_any (T : FTy) (n : Int) (d : Nat) (s : Bool) (hd : 0 < d)
    (hge : 2 * (d : Int) ≤ n) :
    let y : FV T := Fl.roundRat n d s
    y.isnan = false ∧ y.signbit = false ∧ FP.le (FP.ofInt T 2) y = true := by
  let y : FV T := Fl.roundRat n d s
  have hc := RationalRounding.roundRat_class T n d s hd
  have hyn : y.isnan = false := hc.1
  have hys : y.signbit = false := hc.2.trans (by simp [show n ≠ 0 by omega, show ¬ n < 0 by omega])
  refine ⟨hyn, hys, ?_⟩
  have hnat : 2 * d ≤ n.natAbs := by omega
  have he1 : 1 ≤ Fl.floorLog2Rat n.natAbs d := by
    have hlg := RationalOrder.floorLog2Rat_nonnegative n.natAbs (2 * d) hnat
    have hrel : Fl.floorLog2Rat n.natAbs d = Fl.floorLog2Rat n.natAbs (2 * d) + 1 := by
      unfold Fl.floorLog2Rat
      have h2d : (2 * d).log2 = d.log2 + 1 := Nat.log2_two_mul (by omega)
      rw [h2d]
      have hle_log : d.log2 + 1 ≤ n.natAbs.log2 :=
        RationalOrder.log2_monotone (2 * d) n.natAbs hnat |> fun h => by rw [h2d] at h; exact h
      have ha1 : (n.natAbs.log2 : Int) - d.log2 ≥ 0 := by omega
      have ha2 : (n.natAbs.log2 : Int) - (d.log2 + 1 : Nat) ≥ 0 := by omega
      simp only [ha1, ha2, ite_true]
      have hpow : 2 ^ ((n.natAbs.log2 : Int) - d.log2).toNat =
          2 * 2 ^ ((n.natAbs.log2 : Int) - (d.log2 + 1 : Nat)).toNat := by
        have heq : ((n.natAbs.log2 : Int) - d.log2).toNat =
            ((n.natAbs.log2 : Int) - (d.log2 + 1 : Nat)).toNat + 1 := by omega
        rw [heq, Nat.pow_succ, Nat.mul_comm]
      rw [hpow, show d * (2 * 2 ^ ((n.natAbs.log2 : Int) - (d.log2 + 1 : Nat)).toNat) =
        2 * d * 2 ^ ((n.natAbs.log2 : Int) - (d.log2 + 1 : Nat)).toNat by ac_rfl]
      split <;> omega
    omega
  have hd0 : d ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hnsign : ¬ n < 0 := by omega
  have hbias_pos : 0 < T.fmt.bias ∧ 0 < T.fmt.sb := by cases T <;> decide
  have huf : ¬ Fl.floorLog2Rat n.natAbs d < -((T.fmt.bias : Int) + T.fmt.sb) - 1 := by omega
  have hyunfold : y = Fl.roundRat n d s := rfl
  simp only [Fl.roundRat, beq_iff_eq, hd0, hn0, ite_false, hnsign, decide_false, huf] at hyunfold
  by_cases hover : Fl.floorLog2Rat n.natAbs d ≥ (T.fmt.emax : Int) - T.fmt.bias
  · simp only [hover, ite_true] at hyunfold
    change FP.le (FP.ofInt T 2) y = true
    rw [hyunfold]; cases T <;> decide
  · simp only [hover, ite_false] at hyunfold
    let e := Fl.floorLog2Rat n.natAbs d
    let k : Int := max (e - T.fmt.sb) (1 - (T.fmt.bias : Int) - T.fmt.sb)
    have hk_eq : k = e - T.fmt.sb := by dsimp only [k, e]; omega
    let scaled := if k ≥ 0 then (n.natAbs, d * 2 ^ k.toNat) else (n.natAbs * 2 ^ (-k).toNat, d)
    have hq_lo : 2 ^ T.fmt.sb ≤ Fl.roundQuotient scaled.1 scaled.2 :=
      RationalScale.scaled_roundQuotient_lower_bound n.natAbs d T.fmt.sb k (by omega) hd (by dsimp only [k, e]; omega)
    have hq_hi : Fl.roundQuotient scaled.1 scaled.2 ≤ 2 ^ (T.fmt.sb + 1) :=
      RationalScale.scaled_roundQuotient_bound n.natAbs d T.fmt.sb k hd (by dsimp only [k, e]; omega)
    let q := Fl.roundQuotient scaled.1 scaled.2
    have hq0 : q ≠ 0 := by have := Nat.two_pow_pos T.fmt.sb; omega
    have h2bits : (FP.ofInt T 2).toBits = (1 + T.fmt.bias) * 2 ^ T.fmt.sb := by cases T <;> decide
    have hwidth : T.fmt.emax * 2 ^ T.fmt.sb < 2 ^ T.fmt.width := by cases T <;> decide
    apply (FloatOrdering.nonnegative_le_iff (FP.ofInt T 2) y (by cases T <;> decide) hyn (by cases T <;> decide) hys).mpr
    rw [hyunfold]
    change (FP.ofInt T 2).toBits ≤ (Fl.packRounded false q k : FV T).toBits
    unfold Fl.packRounded
    simp only [beq_iff_eq, hq0, ite_false]
    by_cases hcar : q ≥ 2 ^ (T.fmt.sb + 1)
    · have hqeq : q = 2 ^ (T.fmt.sb + 1) := by omega
      have hdiv : q / 2 = 2 ^ T.fmt.sb := by rw [hqeq, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
      simp only [hcar, ite_true, hdiv]
      by_cases hex : k + 1 + T.fmt.bias + T.fmt.sb ≥ T.fmt.emax
      · simp only [hex, ite_true]; cases T <;> decide
      · simp only [hex, ite_false, show ¬ (2 ^ T.fmt.sb < 2 ^ T.fmt.sb) by omega, Nat.sub_self, Nat.add_zero,
          Bool.false_eq_true, Nat.zero_add]
        have hlt_em : (k + 1 + T.fmt.bias + T.fmt.sb).toNat < T.fmt.emax := by omega
        have hmag_lt : (k + 1 + T.fmt.bias + T.fmt.sb).toNat * 2 ^ T.fmt.sb < 2 ^ T.fmt.width := by
          have := Nat.mul_le_mul_right (2 ^ T.fmt.sb) (Nat.le_of_lt hlt_em); omega
        change (FP.ofInt T 2).toBits ≤ ((k + 1 + T.fmt.bias + T.fmt.sb).toNat * 2 ^ T.fmt.sb) % 2 ^ T.fmt.width
        rw [Nat.mod_eq_of_lt hmag_lt, h2bits]
        exact Nat.mul_le_mul_right (2 ^ T.fmt.sb) (by omega)
    · simp only [hcar, ite_false, show ¬ (q < 2 ^ T.fmt.sb) by omega]
      by_cases hex : k + T.fmt.bias + T.fmt.sb ≥ T.fmt.emax
      · simp only [hex, ite_true]; cases T <;> decide
      · simp only [hex, ite_false, Bool.false_eq_true, Nat.zero_add]
        have hlt_em : (k + T.fmt.bias + T.fmt.sb).toNat < T.fmt.emax := by omega
        have hq_sub : q - 2 ^ T.fmt.sb < 2 ^ T.fmt.sb := by
          have : 2 ^ (T.fmt.sb + 1) = 2 ^ T.fmt.sb + 2 ^ T.fmt.sb := by rw [Nat.pow_succ]; omega
          omega
        have hmag_lt : (k + T.fmt.bias + T.fmt.sb).toNat * 2 ^ T.fmt.sb + (q - 2 ^ T.fmt.sb) < 2 ^ T.fmt.width := by
          have := Nat.mul_le_mul_right (2 ^ T.fmt.sb) (show (k + T.fmt.bias + T.fmt.sb).toNat + 1 ≤ T.fmt.emax by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        change (FP.ofInt T 2).toBits ≤
          ((k + T.fmt.bias + T.fmt.sb).toNat * 2 ^ T.fmt.sb + (q - 2 ^ T.fmt.sb)) % 2 ^ T.fmt.width
        rw [Nat.mod_eq_of_lt hmag_lt, h2bits]
        have := Nat.mul_le_mul_right (2 ^ T.fmt.sb) (show 1 + T.fmt.bias ≤ (k + T.fmt.bias + T.fmt.sb).toNat by omega)
        omega

private theorem raw_round_ge_two (n : Int) (d : Nat) (s : Bool) (hd : 0 < d) (hge : 2 * (d : Int) ≤ n) :
    let y : F64 := Fl.ofF64 (Float.F64.roundRat n d s)
    y.isnan = false ∧ y.signbit = false ∧ FP.le (FP.ofInt .f64 2) y = true := by
  have he : 0 ≤ Float.F64.floorLog2Rat n.natAbs d :=
    RationalOrder.floorLog2Rat_nonnegative n.natAbs d (by omega)
  dsimp only
  rw [FloatOperations.ofF64_roundRat_above_underflow n d s hd (by omega) (by omega)]
  exact roundRat_ge_two_any .f64 n d s hd hge

private theorem conv_ge_two (S T : FTy) (x : FV S)
    (hn : x.isnan = false) (hs : x.signbit = false) (hge : FP.le (FP.ofInt S 2) x = true) :
    (FP.conv x : FV T).isnan = false ∧ (FP.conv x : FV T).signbit = false ∧
      FP.le (FP.ofInt T 2) (FP.conv x : FV T) = true := by
  by_cases heq : T = S
  · subst T
    have hc : (FP.conv x : FV S) = x := by
      simp only [FP.conv, Fl.convert, BEq.rfl, ite_true, NaNEncoding.ofBits_toBits]
    rw [hc]; exact ⟨hn, hs, hge⟩
  · have hfmt : T.fmt ≠ S.fmt := by cases S <;> cases T <;> simp_all [FTy.fmt, half, single, double]
    simp only [FP.conv, Fl.convert, beq_iff_eq, hfmt, ite_false, hn, Bool.false_eq_true, hs]
    cases hi : x.isinf
    · simp only [Bool.false_eq_true, ite_false]
      have hf := finite_of_not_nan_not_inf_local x hn hi
      exact roundRat_ge_two_any T x.toRat.1 x.toRat.2 false (finite_denominator_positive x hf)
        (rat_ge_two_local S x hf hs hge)
    · simp only [ite_true]; cases T <;> decide

private theorem add_ge_two (T : FTy) (a b : FV T)
    (han : a.isnan = false) (has : a.signbit = false) (hge : FP.le (FP.ofInt T 2) a = true)
    (hbf : b.isfinite = true) (hbs : b.signbit = false) :
    (FP.add a b).isnan = false ∧ (FP.add a b).signbit = false ∧
      FP.le (FP.ofInt T 2) (FP.add a b) = true := by
  have haD := conv_ge_two T .f64 a han has hge
  have haF : (Fl.ofF64 (FP.toD a) : F64).isnan = false ∧ (Fl.ofF64 (FP.toD a) : F64).signbit = false ∧
      FP.le (FP.ofInt .f64 2) (Fl.ofF64 (FP.toD a) : F64) = true := by
    have heq : (Fl.ofF64 (FP.toD a) : F64) = (FP.conv a : F64) := Binary64Rounding.ofF64_toF64 (Fl.convert a : F64)
    rw [heq]; exact haD
  have hbC : (FP.conv b : F64).isfinite = true ∧ (FP.conv b : F64).signbit = false := by
    have hc := RationalRounding.convert_class T .f64 b (UnitValue.finite_not_nan b hbf)
    refine ⟨?_, hc.2.trans hbs⟩
    by_cases heq : T = .f64
    · subst T; simpa only [FP.conv, Fl.convert, BEq.rfl, ite_true, NaNEncoding.ofBits_toBits] using hbf
    · have hfmt : FTy.f64.fmt ≠ T.fmt := by cases T <;> simp_all [FTy.fmt, half, single, double]
      have hbi : b.isinf = false := by
        have he : b.expField ≠ T.fmt.emax := by simpa [Fl.isfinite] using hbf
        simp [Fl.isinf, he]
      simp only [FP.conv, Fl.convert, beq_iff_eq, hfmt, ite_false, UnitValue.finite_not_nan b hbf,
        Bool.false_eq_true, hbi]
      by_cases hb0 : b.toRat.1 = 0
      · have hd0 : b.toRat.2 ≠ 0 := Nat.ne_of_gt (finite_denominator_positive b hbf)
        simp only [Fl.roundRat, beq_iff_eq, hd0, hb0, ite_false, ite_true]
        cases b.signbit <;> decide
      · have hb_le : b.magnitude ≤ (Fl.floatmax : FV T).magnitude := by
          have he : b.expField < T.fmt.emax := by
            have hne : b.expField ≠ T.fmt.emax := by simpa [Fl.isfinite] using hbf
            have hlt : b.expField < 2 ^ T.fmt.eb := Nat.mod_lt _ (Nat.two_pow_pos _)
            unfold Fmt.emax at hne ⊢; omega
          have hfr : b.frac < 2 ^ T.fmt.sb := Nat.mod_lt _ (Nat.two_pow_pos _)
          have hdiv : b.magnitude = b.expField * 2 ^ T.fmt.sb + b.frac := by
            unfold Fl.expField Fl.frac Fl.magnitude
            have h1 : 2 ^ (T.fmt.eb + T.fmt.sb) = 2 ^ T.fmt.eb * 2 ^ T.fmt.sb := Nat.pow_add 2 _ _
            have h2 : b.toBits / 2 ^ T.fmt.sb % 2 ^ T.fmt.eb =
                b.toBits % (2 ^ T.fmt.eb * 2 ^ T.fmt.sb) / 2 ^ T.fmt.sb := by
              rw [Nat.mul_comm, Nat.mod_mul_right_div_self]
            have h3 : b.toBits % (2 ^ T.fmt.eb * 2 ^ T.fmt.sb) % 2 ^ T.fmt.sb = b.toBits % 2 ^ T.fmt.sb :=
              Nat.mod_mul_left_mod _ _ _
            rw [h1, h2, ← h3, Nat.mul_comm (b.toBits % (2 ^ T.fmt.eb * 2 ^ T.fmt.sb) / 2 ^ T.fmt.sb)]
            exact (Nat.div_add_mod _ _).symm
          have hfm : (Fl.floatmax : FV T).magnitude = (T.fmt.emax - 1) * 2 ^ T.fmt.sb + (2 ^ T.fmt.sb - 1) := by
            cases T <;> decide
          rw [hdiv, hfm]
          have := Nat.mul_le_mul_right (2 ^ T.fmt.sb) (show b.expField ≤ T.fmt.emax - 1 by omega)
          omega
        have hmr := ExpBounds.magnitude_rat_le_fty T b Fl.floatmax hbf (by cases T <;> decide) hb_le
        have hfm_lt : (Fl.floatmax : FV T).toRat.1.natAbs < (Fl.floatmax : FV T).toRat.2 * 2 ^ 130 := by
          cases T <;> first | exact absurd rfl heq | decide
        have hb_lt : b.toRat.1.natAbs < b.toRat.2 * 2 ^ 130 := by
          have h1 := Nat.mul_lt_mul_of_pos_right hfm_lt (finite_denominator_positive b hbf)
          have h2 : b.toRat.1.natAbs * (Fl.floatmax : FV T).toRat.2 <
              (b.toRat.2 * 2 ^ 130) * (Fl.floatmax : FV T).toRat.2 :=
            Nat.lt_of_le_of_lt hmr (by simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h1)
          exact Nat.lt_of_mul_lt_mul_right h2
        have hlog : Fl.floorLog2Rat b.toRat.1.natAbs b.toRat.2 < 130 := by
          have hnorm := floorLog2Rat_bounds b.toRat.1.natAbs b.toRat.2 (by omega) (finite_denominator_positive b hbf)
          by_cases h130 : 130 ≤ Fl.floorLog2Rat b.toRat.1.natAbs b.toRat.2
          · have hge0 : Fl.floorLog2Rat b.toRat.1.natAbs b.toRat.2 ≥ 0 := by omega
            simp only [hge0, ite_true] at hnorm
            have hpow := Nat.pow_le_pow_right (by decide : 0 < 2)
              (show 130 ≤ (Fl.floorLog2Rat b.toRat.1.natAbs b.toRat.2).toNat by omega)
            have := Nat.le_trans (Nat.mul_le_mul_left b.toRat.2 hpow) hnorm.1
            omega
          · omega
        exact RationalRounding.roundRat_finite_of_exponent .f64 b.toRat.1 b.toRat.2 b.signbit
          (finite_denominator_positive b hbf) (by change Fl.floorLog2Rat b.toRat.1.natAbs b.toRat.2 + 1 < 2047 - 1023; omega)
  have hbF : Float.F64.isfinite (FP.toD b) = true ∧ Float.F64.signbit (FP.toD b) = false := by
    have heq : (Fl.ofF64 (FP.toD b) : F64) = (FP.conv b : F64) := Binary64Rounding.ofF64_toF64 (Fl.convert b : F64)
    have h1 := (Binary64Rounding.ofF64_isfinite (FP.toD b)).symm; rw [heq] at h1
    have h2 := (Binary64Rounding.ofF64_signbit (FP.toD b)).symm; rw [heq] at h2
    exact ⟨h1.trans hbC.1, h2.trans hbC.2⟩
  have hraw : (Fl.ofF64 (Float.F64.add (FP.toD a) (FP.toD b)) : F64).isnan = false ∧
      (Fl.ofF64 (Float.F64.add (FP.toD a) (FP.toD b)) : F64).signbit = false ∧
      FP.le (FP.ofInt .f64 2) (Fl.ofF64 (Float.F64.add (FP.toD a) (FP.toD b)) : F64) = true := by
    have ha_nan : Float.F64.isnan (FP.toD a) = false := (Binary64Rounding.ofF64_isnan _).symm.trans haF.1
    have ha_sign : Float.F64.signbit (FP.toD a) = false := (Binary64Rounding.ofF64_signbit _).symm.trans haF.2.1
    simp only [Float.F64.add, ha_nan, Binary64Zeros.finite_not_nan _ hbF.1,
      Binary64Zeros.finite_not_inf _ hbF.1, Bool.false_and, Bool.false_eq_true, ite_false]
    cases hi : Float.F64.isinf (FP.toD a)
    · simp only [Bool.false_eq_true, ite_false, ha_sign, hbF.2, Bool.and_false]
      have haf := FloatOperations.raw_finite_of_not_nan_not_inf (FP.toD a) ha_nan hi
      have ha2 : 2 * ((Float.F64.toRat (FP.toD a)).2 : Int) ≤ (Float.F64.toRat (FP.toD a)).1 := by
        rw [← UnitValue.ofF64_toRat]
        exact rat_ge_two_local .f64 (Fl.ofF64 (FP.toD a)) ((Binary64Rounding.ofF64_isfinite _).trans haf) haF.2.1 haF.2.2
      have hbnn := FloatOperations.raw_nonnegative_numerator (FP.toD b) hbF.1 hbF.2
      have hd := Nat.mul_pos (Binary64Zeros.finite_denominator _ haf) (Binary64Zeros.finite_denominator _ hbF.1)
      apply raw_round_ge_two _ _ false hd
      have h1 := Int.mul_le_mul_of_nonneg_right ha2 (Int.natCast_nonneg (Float.F64.toRat (FP.toD b)).2)
      have h2 := Int.mul_nonneg hbnn (Int.natCast_nonneg (Float.F64.toRat (FP.toD a)).2)
      simp only [Int.natCast_mul]; grind
    · simp only [ite_true]; exact haF
  exact conv_ge_two .f64 T (Fl.ofF64 (Float.F64.add (FP.toD a) (FP.toD b))) hraw.1 hraw.2.1 hraw.2.2

private theorem sub_above_one (T : FTy) (e r : FV T)
    (hen : e.isnan = false) (hes : e.signbit = false) (hge : FP.le (FP.ofInt T 2) e = true)
    (hr : FloatOperations.BelowOne r) :
    FloatOperations.AboveOne (FP.sub e r) := by
  have heD := conv_ge_two T .f64 e hen hes hge
  have heF : (Fl.ofF64 (FP.toD e) : F64).isnan = false ∧ (Fl.ofF64 (FP.toD e) : F64).signbit = false ∧
      FP.le (FP.ofInt .f64 2) (Fl.ofF64 (FP.toD e) : F64) = true := by
    have heq : (Fl.ofF64 (FP.toD e) : F64) = (FP.conv e : F64) := Binary64Rounding.ofF64_toF64 (Fl.convert e : F64)
    rw [heq]; exact heD
  have hrD := FloatOperations.toD_below T r hr
  have hr_f : Float.F64.isfinite (FP.toD r) = true :=
    (Binary64Rounding.ofF64_isfinite _).symm.trans (FloatOperations.below_finite .f64 _ hrD)
  have hr_s : Float.F64.signbit (FP.toD r) = false := (Binary64Rounding.ofF64_signbit _).symm.trans hrD.2.1
  have hr_le : (Float.F64.toRat (FP.toD r)).1 ≤ ((Float.F64.toRat (FP.toD r)).2 : Int) :=
    FloatOperations.raw_below_ratio (FP.toD r) hrD
  have hnr := raw64_neg_props (FP.toD r) hr_f hr_s
  have he_nan : Float.F64.isnan (FP.toD e) = false := (Binary64Rounding.ofF64_isnan _).symm.trans heF.1
  have he_sign : Float.F64.signbit (FP.toD e) = false := (Binary64Rounding.ofF64_signbit _).symm.trans heF.2.1
  apply FloatOperations.ofD_above T
  simp only [Float.F64.sub, Float.F64.add, he_nan, Binary64Zeros.finite_not_nan _ hr_f,
    hnr.2.1, hnr.2.2.1, Bool.false_and, Bool.false_eq_true, ite_false]
  cases hi : Float.F64.isinf (FP.toD e)
  · simp only [Bool.false_eq_true, ite_false]
    have hef := FloatOperations.raw_finite_of_not_nan_not_inf (FP.toD e) he_nan hi
    have he2 : 2 * ((Float.F64.toRat (FP.toD e)).2 : Int) ≤ (Float.F64.toRat (FP.toD e)).1 := by
      rw [← UnitValue.ofF64_toRat]
      exact rat_ge_two_local .f64 (Fl.ofF64 (FP.toD e)) ((Binary64Rounding.ofF64_isfinite _).trans hef) heF.2.1 heF.2.2
    rw [hnr.2.2.2.2.1, hnr.2.2.2.2.2]
    have hd := Nat.mul_pos (Binary64Zeros.finite_denominator _ hef) (Binary64Zeros.finite_denominator _ hr_f)
    apply FloatOperations.raw_round_above _ _ _ hd
    have h1 := Int.mul_le_mul_of_nonneg_right he2 (Int.natCast_nonneg (Float.F64.toRat (FP.toD r)).2)
    have h2 := Int.mul_le_mul_of_nonneg_right hr_le (Int.natCast_nonneg (Float.F64.toRat (FP.toD e)).2)
    simp only [Int.natCast_mul, Int.neg_mul]; grind
  · simp only [ite_true]
    exact above_one_of_ge_two .f64 _ heF.1 heF.2.1 heF.2.2

private theorem div_two_below_one (T : FTy) (d : FV T)
    (hdn : d.isnan = false) (hds : d.signbit = false) (hge : FP.le (FP.ofInt T 2) d = true) :
    FloatOperations.BelowOne (FP.div (FP.ofInt T 2) d) := by
  have hdD := conv_ge_two T .f64 d hdn hds hge
  have hdF : (Fl.ofF64 (FP.toD d) : F64).isnan = false ∧ (Fl.ofF64 (FP.toD d) : F64).signbit = false ∧
      FP.le (FP.ofInt .f64 2) (Fl.ofF64 (FP.toD d) : F64) = true := by
    have heq : (Fl.ofF64 (FP.toD d) : F64) = (FP.conv d : F64) := Binary64Rounding.ofF64_toF64 (Fl.convert d : F64)
    rw [heq]; exact hdD
  have hd_above := above_one_of_ge_two .f64 _ hdF.1 hdF.2.1 hdF.2.2
  have hd_nz : Float.F64.iszero (FP.toD d) = false :=
    (UnitValue.ofF64_iszero _).symm.trans (FloatOperations.above_nonzero .f64 _ hd_above)
  have hd_nan : Float.F64.isnan (FP.toD d) = false := (Binary64Rounding.ofF64_isnan _).symm.trans hdF.1
  have hd_sign : Float.F64.signbit (FP.toD d) = false := (Binary64Rounding.ofF64_signbit _).symm.trans hdF.2.1
  have h2_toD : FP.toD (FP.ofInt T 2) = Float.F64.ofBits 0x4000000000000000 := by cases T <;> decide
  have h2_raw : Float.F64.isnan (Float.F64.ofBits 0x4000000000000000) = false ∧
      Float.F64.isinf (Float.F64.ofBits 0x4000000000000000) = false ∧
      Float.F64.iszero (Float.F64.ofBits 0x4000000000000000) = false ∧
      Float.F64.signbit (Float.F64.ofBits 0x4000000000000000) = false ∧
      Float.F64.toRat (Float.F64.ofBits 0x4000000000000000) = (4503599627370496, 2251799813685248) := by decide
  apply FloatOperations.ofD_below T
  rw [h2_toD]
  simp only [Float.F64.div, h2_raw.1, h2_raw.2.1, h2_raw.2.2.1, h2_raw.2.2.2.1,
    hd_nan, hd_sign, hd_nz, bne_self_eq_false, Bool.false_and, Bool.and_false,
    Bool.false_or, Bool.false_eq_true, ite_false]
  cases hi : Float.F64.isinf (FP.toD d)
  · simp only [Bool.false_eq_true, ite_false, h2_raw.2.2.2.2]
    have hdf := FloatOperations.raw_finite_of_not_nan_not_inf (FP.toD d) hd_nan hi
    have hd2 : 2 * ((Float.F64.toRat (FP.toD d)).2 : Int) ≤ (Float.F64.toRat (FP.toD d)).1 := by
      rw [← UnitValue.ofF64_toRat]
      exact rat_ge_two_local .f64 (Fl.ofF64 (FP.toD d)) ((Binary64Rounding.ofF64_isfinite _).trans hdf) hdF.2.1 hdF.2.2
    have hdd := Binary64Zeros.finite_denominator _ hdf
    have hdpos : 0 < (Float.F64.toRat (FP.toD d)).1 := by omega
    have hnotneg : ¬ (Float.F64.toRat (FP.toD d)).1 < 0 := by omega
    simp only [hnotneg, ite_false]
    apply FloatOperations.raw_round_below
    · exact Nat.mul_pos (by decide) (by omega)
    · exact Int.mul_nonneg (by decide) (Int.natCast_nonneg _)
    · simp only [Int.natCast_mul]; omega
  · simp only [ite_true, Binary64Rounding.ofF64_zero]
    exact FloatOperations.zero_below .f64

private theorem one_sub_below_one (T : FTy) (q : FV T) (hq : FloatOperations.BelowOne q) :
    FloatOperations.BelowOne (FP.sub (FP.ofInt T 1) q) := by
  have hqD := FloatOperations.toD_below T q hq
  have hq_f : Float.F64.isfinite (FP.toD q) = true :=
    (Binary64Rounding.ofF64_isfinite _).symm.trans (FloatOperations.below_finite .f64 _ hqD)
  have hq_s : Float.F64.signbit (FP.toD q) = false := (Binary64Rounding.ofF64_signbit _).symm.trans hqD.2.1
  have hq_nn := FloatOperations.raw_nonnegative_numerator (FP.toD q) hq_f hq_s
  have hq_le := FloatOperations.raw_below_ratio (FP.toD q) hqD
  have hnq := raw64_neg_props (FP.toD q) hq_f hq_s
  have h1_toD : FP.toD (FP.ofInt T 1) = Float.F64.ofBits 0x3ff0000000000000 := by cases T <;> decide
  have h1_raw : Float.F64.isnan (Float.F64.ofBits 0x3ff0000000000000) = false ∧
      Float.F64.isinf (Float.F64.ofBits 0x3ff0000000000000) = false ∧
      Float.F64.signbit (Float.F64.ofBits 0x3ff0000000000000) = false ∧
      Float.F64.toRat (Float.F64.ofBits 0x3ff0000000000000) = (4503599627370496, 4503599627370496) := by decide
  apply FloatOperations.ofD_below T
  rw [h1_toD]
  simp only [Float.F64.sub, Float.F64.add, h1_raw.1, h1_raw.2.1, h1_raw.2.2.1,
    Binary64Zeros.finite_not_nan _ hq_f, hnq.2.1, hnq.2.2.1, Bool.false_and,
    Bool.false_eq_true, ite_false, h1_raw.2.2.2]
  rw [hnq.2.2.2.2.1, hnq.2.2.2.2.2]
  apply FloatOperations.raw_round_below
  · exact Nat.mul_pos (by decide) (Binary64Zeros.finite_denominator _ hq_f)
  · simp only [Int.neg_mul]; omega
  · simp only [Int.natCast_mul, Int.neg_mul]; omega

private theorem half_mul_not_nan (T : FTy) (y : FV T) (hy : FloatOperations.AboveOne y) :
    (FP.mul (halfLit T) y).isnan = false := by
  have hyD := FloatOperations.toD_above T y hy
  have hy_nan : Float.F64.isnan (FP.toD y) = false := (Binary64Rounding.ofF64_isnan _).symm.trans hyD.1
  have hy_nz : Float.F64.iszero (FP.toD y) = false :=
    (UnitValue.ofF64_iszero _).symm.trans (FloatOperations.above_nonzero .f64 _ hyD)
  have hh_toD : FP.toD (halfLit T) = Float.F64.ofBits 0x3fe0000000000000 := by cases T <;> decide
  have hh_raw : Float.F64.isnan (Float.F64.ofBits 0x3fe0000000000000) = false ∧
      Float.F64.isinf (Float.F64.ofBits 0x3fe0000000000000) = false ∧
      Float.F64.iszero (Float.F64.ofBits 0x3fe0000000000000) = false := by decide
  have hraw_nan : Float.F64.isnan (Float.F64.mul (FP.toD (halfLit T)) (FP.toD y)) = false := by
    rw [hh_toD]
    simp only [Float.F64.mul, hh_raw.1, hh_raw.2.1, hh_raw.2.2, hy_nan, hy_nz,
      Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false]
    cases hi : Float.F64.isinf (FP.toD y)
    · simp only [Bool.false_eq_true, ite_false]
      have hyf := FloatOperations.raw_finite_of_not_nan_not_inf (FP.toD y) hy_nan hi
      exact (Binary64Rounding.roundRat_class _ _ _
        (Nat.mul_pos (by decide) (Binary64Zeros.finite_denominator _ hyf))).1
    · simp only [ite_true]
      cases ((Float.F64.ofBits 0x3fe0000000000000).signbit != (FP.toD y).signbit) <;> decide
  exact (RationalRounding.convert_class .f64 T _ ((Binary64Rounding.ofF64_isnan _).trans hraw_nan)).1

private theorem mul_two_not_nan (T : FTy) (x : FV T) (hn : x.isnan = false) :
    (FP.mul (FP.ofInt T 2) x).isnan = false := by
  have hxD := RationalRounding.convert_class T .f64 x hn
  have hx_nan : Float.F64.isnan (FP.toD x) = false := by
    have h1 := Binary64Rounding.ofF64_isnan (FP.toD x)
    rw [show Fl.ofF64 (FP.toD x) = (FP.conv x : F64) from Binary64Rounding.ofF64_toF64 _] at h1
    exact h1.symm.trans hxD.1
  have h2_toD : FP.toD (FP.ofInt T 2) = Float.F64.ofBits 0x4000000000000000 := by cases T <;> decide
  have h2_raw : Float.F64.isnan (Float.F64.ofBits 0x4000000000000000) = false ∧
      Float.F64.isinf (Float.F64.ofBits 0x4000000000000000) = false ∧
      Float.F64.iszero (Float.F64.ofBits 0x4000000000000000) = false := by decide
  have hraw_nan : Float.F64.isnan (Float.F64.mul (FP.toD (FP.ofInt T 2)) (FP.toD x)) = false := by
    rw [h2_toD]
    simp only [Float.F64.mul, h2_raw.1, h2_raw.2.1, h2_raw.2.2, hx_nan,
      Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false]
    cases hi : Float.F64.isinf (FP.toD x)
    · simp only [Bool.false_eq_true, ite_false]
      have hxf := FloatOperations.raw_finite_of_not_nan_not_inf (FP.toD x) hx_nan hi
      exact (Binary64Rounding.roundRat_class _ _ _
        (Nat.mul_pos (by decide) (Binary64Zeros.finite_denominator _ hxf))).1
    · simp only [ite_true]
      cases ((Float.F64.ofBits 0x4000000000000000).signbit != (FP.toD x).signbit) <;> decide
  exact (RationalRounding.convert_class .f64 T _ ((Binary64Rounding.ofF64_isnan _).trans hraw_nan)).1

private theorem roundRat_abs_ge_two_any (T : FTy) (n : Int) (d : Nat) (s : Bool) (hd : 0 < d)
    (hge : 2 * d ≤ n.natAbs) :
    (FP.ofInt T 2).toBits ≤ (Fl.roundRat n d s : FV T).magnitude := by
  have hpos := roundRat_ge_two_any T (n.natAbs : Int) d false hd (by omega)
  have hbits_pos := (FloatOrdering.nonnegative_le_iff (FP.ofInt T 2) _ (by cases T <;> decide)
    hpos.1 (by cases T <;> decide) hpos.2.1).mp hpos.2.2
  -- Show `(Fl.roundRat n d s).magnitude = (Fl.roundRat n.natAbs d false).magnitude`!
  have hd0 : d ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hna0 : (n.natAbs : Int) ≠ 0 := by omega
  have hna_abs : (n.natAbs : Int).natAbs = n.natAbs := Int.natAbs_natCast _
  have hmag_eq : (Fl.roundRat n d s : FV T).magnitude = (Fl.roundRat (n.natAbs : Int) d false : FV T).magnitude := by
    unfold Fl.roundRat
    simp only [beq_iff_eq, hd0, hn0, hna0, hna_abs, ite_false]
    split
    · cases decide (n < 0) <;> cases decide ((n.natAbs : Int) < 0) <;> cases T <;> decide
    · split
      · cases decide (n < 0) <;> cases decide ((n.natAbs : Int) < 0) <;> cases T <;> decide
      · -- Both call `Fl.packRounded neg q k` with identical `q` and `k`!
        generalize hq : Fl.roundQuotient _ _ = q
        generalize hk : (max (Fl.floorLog2Rat n.natAbs d - (T.fmt.sb : Int)) (1 - (T.fmt.bias : Int) - T.fmt.sb) : Int) = k
        unfold Fl.packRounded
        by_cases hq0 : q = 0
        · simp only [beq_iff_eq, hq0, ite_true]
          cases decide (n < 0) <;> cases decide ((n.natAbs : Int) < 0) <;> cases T <;> decide
        · simp only [beq_iff_eq, hq0, ite_false]
          generalize hm : (if q ≥ 2 ^ (T.fmt.sb + 1) then q / 2 else q) = m
          generalize hp : (if q ≥ 2 ^ (T.fmt.sb + 1) then k + 1 else k) = p
          by_cases hov : p + (T.fmt.bias : Int) + T.fmt.sb ≥ T.fmt.emax
          · simp only [hov, ite_true]
            cases decide (n < 0) <;> cases decide ((n.natAbs : Int) < 0) <;> cases T <;> decide
          · simp only [hov, ite_false]
            have hw : 2 ^ T.fmt.width = 2 ^ (T.fmt.eb + T.fmt.sb) * 2 := by cases T <;> decide
            have hmod : ∀ (neg : Bool) (u : Nat),
                (Fl.ofBits ((if neg then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) + u) : FV T).magnitude =
                u % 2 ^ (T.fmt.eb + T.fmt.sb) := fun neg u => by
              unfold Fl.magnitude
              change (((if neg then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) + u) % 2 ^ T.fmt.width) %
                2 ^ (T.fmt.eb + T.fmt.sb) = u % 2 ^ (T.fmt.eb + T.fmt.sb)
              rw [hw, Nat.mod_mul_right_mod]
              cases neg
              · simp
              · simp [Nat.add_mod_left]
            rw [hmod, hmod]
  have hmag_pos : (Fl.roundRat (n.natAbs : Int) d false : FV T).magnitude =
      (Fl.roundRat (n.natAbs : Int) d false : FV T).toBits :=
    Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits _ hpos.2.1)
  omega

private theorem mul_two_abs_bound32 (x : F32) (hn : x.isnan = false)
    (hle : FP.le (FP.abs (FP.mul (FP.ofInt .f32 2) x)) tanhSmallX32 = true) :
    x.isfinite = true ∧ 10 * x.toRat.1.natAbs ≤ 7 * x.toRat.2 := by
  have hm_n := mul_two_not_nan .f32 x hn
  have hmr := abs_le_bound_rat .f32 (FP.mul (FP.ofInt .f32 2) x) tanhSmallX32 hm_n (by decide) hle
  have hxf : x.isfinite = true := by
    cases hi : x.isinf
    · exact finite_of_not_nan_not_inf_local x hn hi
    · exfalso
      have h2_toD : FP.toD (FP.ofInt .f32 2) = Float.F64.ofBits 0x4000000000000000 := by decide
      have hx_inf : Float.F64.isinf (FP.toD x) = true := by
        have h1 : (FP.conv x : F64) = Fl.inf x.signbit := by
          simp only [FP.conv, Fl.convert, show (FTy.f64.fmt == FTy.f32.fmt) = false by decide,
            Bool.false_eq_true, ite_false, hn, hi, ite_true]
        have h2 := UnitValue.ofF64_isinf (FP.toD x)
        rw [show Fl.ofF64 (FP.toD x) = (FP.conv x : F64) from Binary64Rounding.ofF64_toF64 _, h1] at h2
        exact h2.symm.trans (by cases x.signbit <;> decide)
      have hmul_inf : (FP.mul (FP.ofInt .f32 2) x).isfinite = false := by
        change (FP.ofD (Float.F64.mul (FP.toD (FP.ofInt .f32 2)) (FP.toD x))).isfinite = false
        rw [h2_toD]
        have hx_nan : Float.F64.isnan (FP.toD x) = false := by
          have h1 : (FP.conv x : F64) = Fl.inf x.signbit := by
            simp only [FP.conv, Fl.convert, show (FTy.f64.fmt == FTy.f32.fmt) = false by decide,
              Bool.false_eq_true, ite_false, hn, hi, ite_true]
          have h2 := Binary64Rounding.ofF64_isnan (FP.toD x)
          rw [show Fl.ofF64 (FP.toD x) = (FP.conv x : F64) from Binary64Rounding.ofF64_toF64 _, h1] at h2
          exact h2.symm.trans (by cases x.signbit <;> decide)
        simp only [Float.F64.mul, show (Float.F64.ofBits 0x4000000000000000).isnan = false by decide,
          show (Float.F64.ofBits 0x4000000000000000).isinf = false by decide,
          show (Float.F64.ofBits 0x4000000000000000).iszero = false by decide,
          hx_nan, hx_inf, Bool.false_and, Bool.and_false, Bool.false_or, Bool.or_true, Bool.false_eq_true,
          ite_false, ite_true]
        cases ((Float.F64.ofBits 0x4000000000000000).signbit != (FP.toD x).signbit) <;> decide
      rw [hmul_inf] at hmr; exact Bool.false_ne_true hmr.1
  refine ⟨hxf, ?_⟩
  by_cases h1 : x.toRat.2 ≤ x.toRat.1.natAbs
  · exfalso
    have hmul_eq := RoundBound.mul32_eq_roundRat (FP.ofInt .f32 2) x (by decide) hxf
    have h2r : (FP.ofInt .f32 2).toRat = (8388608, 4194304) := by decide
    have hge2 : 2 * ((FP.ofInt .f32 2).toRat.2 * x.toRat.2) ≤
        ((FP.ofInt .f32 2).toRat.1 * x.toRat.1).natAbs := by
      rw [h2r, Int.natAbs_mul]; dsimp only
      have h8 : Int.natAbs 8388608 = 8388608 := rfl; rw [h8]; omega
    have hmag := roundRat_abs_ge_two_any .f32 ((FP.ofInt .f32 2).toRat.1 * x.toRat.1)
      ((FP.ofInt .f32 2).toRat.2 * x.toRat.2) ((FP.ofInt .f32 2).signbit != x.signbit)
      (Nat.mul_pos (by decide) (finite_denominator_positive x hxf)) hge2
    rw [← hmul_eq] at hmag
    have hbits_le := (FloatOrdering.nonnegative_le_iff _ tanhSmallX32 (abs_nonneg .f32 _ hm_n).1 (by decide)
      (abs_nonneg .f32 _ hm_n).2 (by decide)).mp hle
    have habs_b : (FP.abs (FP.mul (FP.ofInt .f32 2) x)).toBits = (FP.mul (FP.ofInt .f32 2) x).magnitude := by
      unfold FP.abs; change _ % 2 ^ 32 = _
      have hm_lt : (FP.mul (FP.ofInt .f32 2) x).magnitude < 2 ^ 31 := Nat.mod_lt _ (by decide)
      exact Nat.mod_eq_of_lt (by omega)
    have hlt : tanhSmallX32.toBits < (FP.ofInt .f32 2).toBits := by decide
    omega
  · -- `|x| < 1`, so `|2 * x| < 2`, use `round_error_below_pow .f32 ... 1`!
    have hmul_eq := RoundBound.mul32_eq_roundRat (FP.ofInt .f32 2) x (by decide) hxf
    have h2r : (FP.ofInt .f32 2).toRat = (8388608, 4194304) := by decide
    have hd := Nat.mul_pos (by decide : 0 < 4194304) (finite_denominator_positive x hxf)
    have hcap : (8388608 * x.toRat.1).natAbs < (4194304 * x.toRat.2) * 2 ^ 1 := by
      rw [Int.natAbs_mul]
      have h8 : Int.natAbs 8388608 = 8388608 := rfl; rw [h8]; omega
    have herr := RoundBound.round_error_below_pow .f32 (8388608 * x.toRat.1) (4194304 * x.toRat.2)
      ((FP.ofInt .f32 2).signbit != x.signbit) 1 hd (by decide) hcap
    rw [h2r] at hmul_eq
    have hmr2 := hmr.2
    rw [hmul_eq] at hmr2
    have ht : tanhSmallX32.toRat.1.natAbs = 11629080 ∧ tanhSmallX32.toRat.2 = 8388608 := by decide
    rw [ht.1, ht.2] at hmr2
    let r : F32 := Fl.roundRat (8388608 * x.toRat.1) (4194304 * x.toRat.2) ((FP.ofInt .f32 2).signbit != x.signbit)
    have hmr2' : r.toRat.1.natAbs * 8388608 ≤ 11629080 * r.toRat.2 := hmr2
    have htri : (8388608 * x.toRat.1 * (r.toRat.2 : Int)).natAbs ≤
        (r.toRat.1 * ((4194304 * x.toRat.2 : Nat) : Int) - 8388608 * x.toRat.1 * (r.toRat.2 : Int)).natAbs +
        (r.toRat.1 * ((4194304 * x.toRat.2 : Nat) : Int)).natAbs := by
      have h := Int.natAbs_add_le
        (-(r.toRat.1 * ((4194304 * x.toRat.2 : Nat) : Int) - 8388608 * x.toRat.1 * (r.toRat.2 : Int)))
        (r.toRat.1 * ((4194304 * x.toRat.2 : Nat) : Int))
      rw [Int.natAbs_neg] at h
      simpa only [show -(r.toRat.1 * ((4194304 * x.toRat.2 : Nat) : Int) - 8388608 * x.toRat.1 * (r.toRat.2 : Int)) +
        r.toRat.1 * ((4194304 * x.toRat.2 : Nat) : Int) = 8388608 * x.toRat.1 * (r.toRat.2 : Int) by omega] using h
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
    have h8 : Int.natAbs 8388608 = 8388608 := rfl
    rw [h8] at htri
    have hpow : 2 ^ (FTy.f32.fmt.sb + 2 - 1) = 16777216 := by decide
    have herr2 : (r.toRat.1 * ((4194304 * x.toRat.2 : Nat) : Int) - 8388608 * x.toRat.1 * (r.toRat.2 : Int)).natAbs * 16777216 ≤
        (4194304 * x.toRat.2) * r.toRat.2 := by
      have h' := herr.2; rw [hpow, Nat.mul_comm] at h'; exact h'
    have hrd := finite_denominator_positive r herr.1
    have hmul_r := Nat.mul_le_mul_right (4194304 * x.toRat.2 * 2) hmr2'
    have hmul_tri := Nat.mul_le_mul_right 16777216 htri
    rw [Nat.add_mul] at hmul_tri
    have hL : 8388608 * x.toRat.1.natAbs * r.toRat.2 * 16777216 =
        140737488355328 * (x.toRat.1.natAbs * r.toRat.2) := by
      calc _ = (8388608 * 16777216) * (x.toRat.1.natAbs * r.toRat.2) := by ac_rfl
        _ = 140737488355328 * (x.toRat.1.natAbs * r.toRat.2) := rfl
    have hR1 : 4194304 * x.toRat.2 * r.toRat.2 = 4194304 * (x.toRat.2 * r.toRat.2) := by ac_rfl
    have hR2 : r.toRat.1.natAbs * (4194304 * x.toRat.2) * 16777216 =
        r.toRat.1.natAbs * 8388608 * (4194304 * x.toRat.2 * 2) := by
      calc _ = 16777216 * (r.toRat.1.natAbs * 4194304 * x.toRat.2) := by ac_rfl
        _ = (8388608 * 2) * (r.toRat.1.natAbs * 4194304 * x.toRat.2) := rfl
        _ = r.toRat.1.natAbs * 8388608 * (4194304 * x.toRat.2 * 2) := by ac_rfl
    have hR3 : 11629080 * r.toRat.2 * (4194304 * x.toRat.2 * 2) =
        97551793520640 * (x.toRat.2 * r.toRat.2) := by
      calc _ = (11629080 * 4194304 * 2) * (x.toRat.2 * r.toRat.2) := by ac_rfl
        _ = 97551793520640 * (x.toRat.2 * r.toRat.2) := rfl
    rw [hL, hR2] at hmul_tri; rw [hR1] at herr2; rw [hR3] at hmul_r
    have h10 : 10 * (x.toRat.1.natAbs * r.toRat.2) ≤ 7 * (x.toRat.2 * r.toRat.2) := by omega
    rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h10
    exact Nat.le_of_mul_le_mul_right h10 hrd

private theorem mul_two_abs_bound64 (x : F64) (hn : x.isnan = false)
    (hle : FP.le (FP.abs (FP.mul (FP.ofInt .f64 2) x)) tanhSmallX64 = true) :
    x.isfinite = true ∧ 2000 * x.toRat.1.natAbs ≤ 1001 * x.toRat.2 := by
  have hm_n := mul_two_not_nan .f64 x hn
  have hmr := abs_le_bound_rat .f64 (FP.mul (FP.ofInt .f64 2) x) tanhSmallX64 hm_n (by decide) hle
  have hxf : x.isfinite = true := by
    cases hi : x.isinf
    · exact finite_of_not_nan_not_inf_local x hn hi
    · exfalso
      have h2_toD : FP.toD (FP.ofInt .f64 2) = Float.F64.ofBits 0x4000000000000000 := by decide
      have hx_inf : Float.F64.isinf (FP.toD x) = true := by
        rw [toD64]
        have h1 := UnitValue.ofF64_isinf (Fl.toF64 x)
        rw [Binary64Rounding.ofF64_toF64] at h1; exact h1.symm.trans hi
      have hx_nan : Float.F64.isnan (FP.toD x) = false := by
        rw [toD64]
        have h1 := Binary64Rounding.ofF64_isnan (Fl.toF64 x)
        rw [Binary64Rounding.ofF64_toF64] at h1; exact h1.symm.trans hn
      have hmul_inf : (FP.mul (FP.ofInt .f64 2) x).isfinite = false := by
        change (FP.ofD (Float.F64.mul (FP.toD (FP.ofInt .f64 2)) (FP.toD x))).isfinite = false
        rw [ofD64, h2_toD]
        simp only [Float.F64.mul, show (Float.F64.ofBits 0x4000000000000000).isnan = false by decide,
          show (Float.F64.ofBits 0x4000000000000000).isinf = false by decide,
          show (Float.F64.ofBits 0x4000000000000000).iszero = false by decide,
          hx_nan, hx_inf, Bool.false_and, Bool.false_or, Bool.or_true, Bool.false_eq_true,
          ite_false, ite_true]
        cases ((Float.F64.ofBits 0x4000000000000000).signbit != (FP.toD x).signbit) <;> decide
      rw [hmul_inf] at hmr; exact Bool.false_ne_true hmr.1
  refine ⟨hxf, ?_⟩
  have rx := raw64_of_f64 x hxf
  have h2_toD : FP.toD (FP.ofInt .f64 2) = Float.F64.ofBits 0x4000000000000000 := by decide
  have hmul_raw : FP.mul (FP.ofInt .f64 2) x =
      Fl.ofF64 (Float.F64.roundRat (4503599627370496 * x.toRat.1) (2251799813685248 * x.toRat.2) x.signbit) := by
    change FP.ofD (Float.F64.mul (FP.toD (FP.ofInt .f64 2)) (FP.toD x)) = _
    rw [ofD64, h2_toD]
    simp only [Float.F64.mul, show (Float.F64.ofBits 0x4000000000000000).isnan = false by decide,
      show (Float.F64.ofBits 0x4000000000000000).isinf = false by decide,
      show (Float.F64.ofBits 0x4000000000000000).iszero = false by decide,
      show (Float.F64.ofBits 0x4000000000000000).signbit = false by decide,
      show (Float.F64.ofBits 0x4000000000000000).toRat = (4503599627370496, 2251799813685248) by decide,
      rx.2.1, rx.2.2.1, rx.2.2.2.1, rx.2.2.2.2, Bool.false_bne, Bool.false_and, Bool.and_false,
      Bool.false_or, Bool.false_eq_true, ite_false]
    rfl
  have h45 : Int.natAbs 4503599627370496 = 4503599627370496 := rfl
  by_cases h1 : x.toRat.2 ≤ x.toRat.1.natAbs
  · exfalso
    have hd := Nat.mul_pos (by decide : 0 < 2251799813685248) (finite_denominator_positive x hxf)
    have hge2 : 2 * (2251799813685248 * x.toRat.2) ≤ (4503599627370496 * x.toRat.1).natAbs := by
      rw [Int.natAbs_mul, h45]; omega
    have he : 0 ≤ Float.F64.floorLog2Rat (4503599627370496 * x.toRat.1).natAbs (2251799813685248 * x.toRat.2) :=
      RationalOrder.floorLog2Rat_nonnegative (4503599627370496 * x.toRat.1).natAbs
        (2251799813685248 * x.toRat.2) (by omega)
    have hmul_fl : FP.mul (FP.ofInt .f64 2) x =
        (Fl.roundRat (4503599627370496 * x.toRat.1) (2251799813685248 * x.toRat.2) x.signbit : F64) := by
      rw [hmul_raw]
      exact FloatOperations.ofF64_roundRat_above_underflow _ _ _ hd (by omega) (by omega)
    have hmag := roundRat_abs_ge_two_any .f64 _ _ x.signbit hd hge2
    rw [← hmul_fl] at hmag
    have hbits_le := (FloatOrdering.nonnegative_le_iff _ tanhSmallX64 (abs_nonneg .f64 _ hm_n).1 (by decide)
      (abs_nonneg .f64 _ hm_n).2 (by decide)).mp hle
    have habs_b : (FP.abs (FP.mul (FP.ofInt .f64 2) x)).toBits = (FP.mul (FP.ofInt .f64 2) x).magnitude := by
      unfold FP.abs; change _ % 2 ^ 64 = _
      have hm_lt : (FP.mul (FP.ofInt .f64 2) x).magnitude < 2 ^ 63 := Nat.mod_lt _ (by decide)
      exact Nat.mod_eq_of_lt (by omega)
    have hlt : tanhSmallX64.toBits < (FP.ofInt .f64 2).toBits := by decide
    omega
  · by_cases hbig : 2000 * x.toRat.1.natAbs ≤ 1001 * x.toRat.2
    · exact hbig
    · exfalso
      have hd := Nat.mul_pos (by decide : 0 < 2251799813685248) (finite_denominator_positive x hxf)
      have hge1 : 2251799813685248 * x.toRat.2 ≤ (4503599627370496 * x.toRat.1).natAbs := by
        rw [Int.natAbs_mul, h45]; omega
      have he : 0 ≤ Float.F64.floorLog2Rat (4503599627370496 * x.toRat.1).natAbs (2251799813685248 * x.toRat.2) :=
        RationalOrder.floorLog2Rat_nonnegative (4503599627370496 * x.toRat.1).natAbs
          (2251799813685248 * x.toRat.2) hge1
      have hmul_fl : FP.mul (FP.ofInt .f64 2) x =
          (Fl.roundRat (4503599627370496 * x.toRat.1) (2251799813685248 * x.toRat.2) x.signbit : F64) := by
        rw [hmul_raw]
        exact FloatOperations.ofF64_roundRat_above_underflow _ _ _ hd (by omega) (by omega)
      have hcap : (4503599627370496 * x.toRat.1).natAbs < (2251799813685248 * x.toRat.2) * 2 ^ 1 := by
        rw [Int.natAbs_mul, h45]; omega
      have herr := RoundBound.round_error_below_pow .f64 (4503599627370496 * x.toRat.1)
        (2251799813685248 * x.toRat.2) x.signbit 1 hd (by decide) hcap
      have hmr2 := hmr.2
      rw [hmul_fl] at hmr2
      have ht : tanhSmallX64.toRat.1.natAbs = 4503599627370496 ∧ tanhSmallX64.toRat.2 = 4503599627370496 := by decide
      rw [ht.1, ht.2] at hmr2
      let r : F64 := Fl.roundRat (4503599627370496 * x.toRat.1) (2251799813685248 * x.toRat.2) x.signbit
      have hmr2' : r.toRat.1.natAbs * 4503599627370496 ≤ 4503599627370496 * r.toRat.2 := hmr2
      have htri : (4503599627370496 * x.toRat.1 * (r.toRat.2 : Int)).natAbs ≤
          (r.toRat.1 * ((2251799813685248 * x.toRat.2 : Nat) : Int) - 4503599627370496 * x.toRat.1 * (r.toRat.2 : Int)).natAbs +
          (r.toRat.1 * ((2251799813685248 * x.toRat.2 : Nat) : Int)).natAbs := by
        have h := Int.natAbs_add_le
          (-(r.toRat.1 * ((2251799813685248 * x.toRat.2 : Nat) : Int) - 4503599627370496 * x.toRat.1 * (r.toRat.2 : Int)))
          (r.toRat.1 * ((2251799813685248 * x.toRat.2 : Nat) : Int))
        rw [Int.natAbs_neg] at h
        simpa only [show -(r.toRat.1 * ((2251799813685248 * x.toRat.2 : Nat) : Int) -
          4503599627370496 * x.toRat.1 * (r.toRat.2 : Int)) +
          r.toRat.1 * ((2251799813685248 * x.toRat.2 : Nat) : Int) =
          4503599627370496 * x.toRat.1 * (r.toRat.2 : Int) by omega] using h
      simp only [Int.natAbs_mul, Int.natAbs_natCast, h45] at htri
      have hpow : 2 ^ (FTy.f64.fmt.sb + 2 - 1) = 9007199254740992 := by decide
      have herr2 : (r.toRat.1 * ((2251799813685248 * x.toRat.2 : Nat) : Int) -
          4503599627370496 * x.toRat.1 * (r.toRat.2 : Int)).natAbs * 9007199254740992 ≤
          (2251799813685248 * x.toRat.2) * r.toRat.2 := by
        have h' := herr.2; rw [hpow, Nat.mul_comm] at h'; exact h'
      have hrd := finite_denominator_positive r herr.1
      have hmul_r := Nat.mul_le_mul_right (2251799813685248 * x.toRat.2 * 2) hmr2'
      have hmul_tri := Nat.mul_le_mul_right 9007199254740992 htri
      rw [Nat.add_mul] at hmul_tri
      have hL : 4503599627370496 * x.toRat.1.natAbs * r.toRat.2 * 9007199254740992 =
          40564819207303340847894502572032 * (x.toRat.1.natAbs * r.toRat.2) := by
        calc _ = (4503599627370496 * 9007199254740992) * (x.toRat.1.natAbs * r.toRat.2) := by ac_rfl
          _ = 40564819207303340847894502572032 * (x.toRat.1.natAbs * r.toRat.2) := rfl
      have hR1 : 2251799813685248 * x.toRat.2 * r.toRat.2 = 2251799813685248 * (x.toRat.2 * r.toRat.2) := by ac_rfl
      have hR2 : r.toRat.1.natAbs * (2251799813685248 * x.toRat.2) * 9007199254740992 =
          r.toRat.1.natAbs * 4503599627370496 * (2251799813685248 * x.toRat.2 * 2) := by
        calc _ = 9007199254740992 * (r.toRat.1.natAbs * 2251799813685248 * x.toRat.2) := by ac_rfl
          _ = (4503599627370496 * 2) * (r.toRat.1.natAbs * 2251799813685248 * x.toRat.2) := rfl
          _ = r.toRat.1.natAbs * 4503599627370496 * (2251799813685248 * x.toRat.2 * 2) := by ac_rfl
      have hR3 : 4503599627370496 * r.toRat.2 * (2251799813685248 * x.toRat.2 * 2) =
          20282409603651670423947251286016 * (x.toRat.2 * r.toRat.2) := by
        calc _ = (4503599627370496 * 2251799813685248 * 2) * (x.toRat.2 * r.toRat.2) := by ac_rfl
          _ = 20282409603651670423947251286016 * (x.toRat.2 * r.toRat.2) := rfl
      rw [hL, hR2] at hmul_tri; rw [hR1] at herr2; rw [hR3] at hmul_r
      have h10 : 2000 * (x.toRat.1.natAbs * r.toRat.2) ≤ 1001 * (x.toRat.2 * r.toRat.2) := by omega
      rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h10
      have := Nat.le_of_mul_le_mul_right h10 hrd
      omega

/-! ## Main forward hyperbolic body theorems -/

theorem cosh32Body_above (x : F32) (hn : x.isnan = false) :
    FloatOperations.AboveOne ((hyperConst cosh32Body) x) := by
  have ha := abs_nonneg .f32 x hn
  unfoldHyper cosh32Body
  dsimp only
  by_cases hsm : FP.le (FP.abs x) (coshSmallX .f32) = true
  · simp only [hsm, ite_true]
    have hxb := abs_le_bound_rat .f32 x (coshSmallX .f32) hn (by decide) hsm
    have h1r : (coshSmallX .f32).toRat.1.natAbs = 8388608 ∧ (coshSmallX .f32).toRat.2 = 8388608 := by decide
    have hrat : x.toRat.1.natAbs ≤ x.toRat.2 := by
      have := hxb.2; rw [h1r.1, h1r.2] at this; omega
    exact coshKernel32_above (FP.mul x x) (sq32_le_one x hxb.1 hrat)
  · simp only [Bool.eq_false_iff.mpr hsm, Bool.false_eq_true, ite_false]
    by_cases hlg : FP.le hLargeX32 (FP.abs x) = true
    · simp only [hlg, ite_true]
      have hge2 : FP.le (FP.ofInt .f32 2) (FP.abs x) = true :=
        le_trans_nonneg .f32 (FP.ofInt .f32 2) hLargeX32 (FP.abs x) (by decide) (by decide) ha.1
          (by decide) (by decide) ha.2 (by decide) hlg
      have hhalf_a : FloatOperations.AboveOne (FP.mul (hyperConst half32) (FP.abs x)) :=
        half_mul32_above (FP.abs x) ha.1 ha.2 hge2
      have hexp := exp32_ge_two_of_ge_one _ hhalf_a.2.2
      have hhe := half_mul32_above _ hexp.1 hexp.2.1 hexp.2.2
      have hea := above_one_of_ge_two .f32 _ hexp.1 hexp.2.1 hexp.2.2
      exact FloatOperations.mul_above .f32 _ _ hhe hea
    · simp only [Bool.eq_false_iff.mpr hlg, Bool.false_eq_true, ite_false]
      have hge1 : FP.le (FP.ofInt .f32 1) (FP.abs x) = true :=
        not_le_implies_le .f32 (FP.abs x) (coshSmallX .f32) ha.1 (by decide) (Bool.eq_false_iff.mpr hsm)
      have hexp := exp32_ge_two_of_ge_one (FP.abs x) hge1
      have hea := above_one_of_ge_two .f32 _ hexp.1 hexp.2.1 hexp.2.2
      have hrec := FloatOperations.recip_below_of_above .f32 _ hea
      have hsum := add_ge_two .f32 _ _ hexp.1 hexp.2.1 hexp.2.2 (FloatOperations.below_finite .f32 _ hrec) hrec.2.1
      exact half_mul32_above _ hsum.1 hsum.2.1 hsum.2.2

theorem cosh64Body_above (x : F64) (hn : x.isnan = false) :
    FloatOperations.AboveOne ((hyperConst cosh64Body) x) := by
  have ha := abs_nonneg .f64 x hn
  unfoldHyper cosh64Body
  dsimp only
  by_cases hsm : FP.le (FP.abs x) (coshSmallX .f64) = true
  · simp only [hsm, ite_true]
    have hxb := abs_le_bound_rat .f64 x (coshSmallX .f64) hn (by decide) hsm
    have h1r : (coshSmallX .f64).toRat.1.natAbs = 4503599627370496 ∧ (coshSmallX .f64).toRat.2 = 4503599627370496 := by decide
    have hrat : x.toRat.1.natAbs ≤ x.toRat.2 := by
      have := hxb.2; rw [h1r.1, h1r.2] at this; omega
    exact coshKernel64_above (FP.mul x x) (sq64_le_one_box20 x hxb.1 hrat)
  · simp only [Bool.eq_false_iff.mpr hsm, Bool.false_eq_true, ite_false]
    by_cases hlg : FP.le hLargeX64 (FP.abs x) = true
    · simp only [hlg, ite_true]
      have hge2 : FP.le (FP.ofInt .f64 2) (FP.abs x) = true :=
        le_trans_nonneg .f64 (FP.ofInt .f64 2) hLargeX64 (FP.abs x) (by decide) (by decide) ha.1
          (by decide) (by decide) ha.2 (by decide) hlg
      have hhalf_a : FloatOperations.AboveOne (FP.mul (hyperConst half64) (FP.abs x)) :=
        half_mul64_above (FP.abs x) ha.1 ha.2 hge2
      have hexp := exp64_ge_two_of_ge_one _ hhalf_a.2.2
      have hhe := half_mul64_above _ hexp.1 hexp.2.1 hexp.2.2
      have hea := above_one_of_ge_two .f64 _ hexp.1 hexp.2.1 hexp.2.2
      exact FloatOperations.mul_above .f64 _ _ hhe hea
    · simp only [Bool.eq_false_iff.mpr hlg, Bool.false_eq_true, ite_false]
      have hge1 : FP.le (FP.ofInt .f64 1) (FP.abs x) = true :=
        not_le_implies_le .f64 (FP.abs x) (coshSmallX .f64) ha.1 (by decide) (Bool.eq_false_iff.mpr hsm)
      have hexp := exp64_ge_two_of_ge_one (FP.abs x) hge1
      have hea := above_one_of_ge_two .f64 _ hexp.1 hexp.2.1 hexp.2.2
      have hrec := FloatOperations.recip_below_of_above .f64 _ hea
      have hsum := add_ge_two .f64 _ _ hexp.1 hexp.2.1 hexp.2.2 (FloatOperations.below_finite .f64 _ hrec) hrec.2.1
      exact half_mul64_above _ hsum.1 hsum.2.1 hsum.2.2

theorem sinh32Body_class (x : F32) (hn : x.isnan = false) :
    ((hyperConst sinh32Body) x).isnan = false ∧ ((hyperConst sinh32Body) x).signbit = x.signbit := by
  have ha := abs_nonneg .f32 x hn
  unfoldHyper sinh32Body
  dsimp only
  by_cases hsm : FP.le (FP.abs x) sinhSmallX32 = true
  · simp only [hsm, ite_true]
    have hxb := abs_le_bound_rat .f32 x sinhSmallX32 hn (by decide) hsm
    have h3r : sinhSmallX32.toRat.1.natAbs = 12582912 ∧ sinhSmallX32.toRat.2 = 4194304 := by decide
    have hrat : x.toRat.1.natAbs ≤ 3 * x.toRat.2 := by
      have := hxb.2; rw [h3r.1, h3r.2] at this; omega
    exact sinhKernel32_class x hxb.1 hrat
  · simp only [Bool.eq_false_iff.mpr hsm, Bool.false_eq_true, ite_false]
    by_cases hlg : FP.le hLargeX32 (FP.abs x) = true
    · simp only [hlg, ite_true]
      have hge2 : FP.le (FP.ofInt .f32 2) (FP.abs x) = true :=
        le_trans_nonneg .f32 (FP.ofInt .f32 2) hLargeX32 (FP.abs x) (by decide) (by decide) ha.1
          (by decide) (by decide) ha.2 (by decide) hlg
      have hhalf_a : FloatOperations.AboveOne (FP.mul (hyperConst half32) (FP.abs x)) :=
        half_mul32_above (FP.abs x) ha.1 ha.2 hge2
      have hexp := exp32_ge_two_of_ge_one _ hhalf_a.2.2
      have hprod := FloatOperations.mul_above .f32 _ _ (half_mul32_above _ hexp.1 hexp.2.1 hexp.2.2)
        (above_one_of_ge_two .f32 _ hexp.1 hexp.2.1 hexp.2.2)
      exact copysign_class .f32 _ x hprod.1
    · simp only [Bool.eq_false_iff.mpr hlg, Bool.false_eq_true, ite_false]
      have hge3 := not_le_implies_le .f32 (FP.abs x) sinhSmallX32 ha.1 (by decide) (Bool.eq_false_iff.mpr hsm)
      have hge1 := le_trans_nonneg .f32 (FP.ofInt .f32 1) sinhSmallX32 (FP.abs x) (by decide) (by decide) ha.1
        (by decide) (by decide) ha.2 (by decide) hge3
      have hexp := exp32_ge_two_of_ge_one (FP.abs x) hge1
      have hrec := FloatOperations.recip_below_of_above .f32 _ (above_one_of_ge_two .f32 _ hexp.1 hexp.2.1 hexp.2.2)
      have hdiff := sub_above_one .f32 _ _ hexp.1 hexp.2.1 hexp.2.2 hrec
      exact copysign_class .f32 _ x (half_mul_not_nan .f32 _ hdiff)

theorem sinh64Body_class (x : F64) (hn : x.isnan = false) :
    ((hyperConst sinh64Body) x).isnan = false ∧ ((hyperConst sinh64Body) x).signbit = x.signbit := by
  have ha := abs_nonneg .f64 x hn
  unfoldHyper sinh64Body
  dsimp only
  by_cases hsm : FP.le (FP.abs x) sinhSmallX64 = true
  · simp only [hsm, ite_true]
    by_cases hxz : x.iszero = true
    · have hzero : x = Fl.zero false ∨ x = Fl.zero true := by
        have hm0 : x.magnitude = 0 := by simpa [Fl.iszero] using hxz
        have hW : 2 ^ 64 = 2 * 2 ^ 63 := by decide
        have hlt : x.toBits < 2 ^ 64 := x.bits.isLt
        cases hs : x.signbit
        · left; apply fl_ext
          have hb : x.toBits < 2 ^ 63 := FloatOrdering.nonnegative_bits x hs
          change x.toBits = 0
          have : x.toBits % 2 ^ 63 = 0 := hm0
          rw [Nat.mod_eq_of_lt hb] at this; exact this
        · right; apply fl_ext
          have hb : 2 ^ 63 ≤ x.toBits := of_decide_eq_true hs
          change x.toBits = 2 ^ 63
          have : x.toBits % 2 ^ 63 = 0 := hm0
          rw [Nat.mod_eq_sub_mod hb, Nat.mod_eq_of_lt (by omega)] at this; omega
      rcases hzero with rfl | rfl <;> decide
    · have hxb := abs_le_bound_rat .f64 x sinhSmallX64 hn (by decide) hsm
      have h21r : sinhSmallX64.toRat.1.natAbs = 4728779608739021 ∧ sinhSmallX64.toRat.2 = 2251799813685248 := by decide
      have hrat : 1000 * x.toRat.1.natAbs ≤ 2101 * x.toRat.2 := by
        have := hxb.2; rw [h21r.1, h21r.2] at this; omega
      exact sinhKernel64_class x hxb.1 (Bool.eq_false_iff.mpr hxz) hrat
  · simp only [Bool.eq_false_iff.mpr hsm, Bool.false_eq_true, ite_false]
    by_cases hlg : FP.le hLargeX64 (FP.abs x) = true
    · simp only [hlg, ite_true]
      have hge2 : FP.le (FP.ofInt .f64 2) (FP.abs x) = true :=
        le_trans_nonneg .f64 (FP.ofInt .f64 2) hLargeX64 (FP.abs x) (by decide) (by decide) ha.1
          (by decide) (by decide) ha.2 (by decide) hlg
      have hhalf_a : FloatOperations.AboveOne (FP.mul (hyperConst half64) (FP.abs x)) :=
        half_mul64_above (FP.abs x) ha.1 ha.2 hge2
      have hexp := exp64_ge_two_of_ge_one _ hhalf_a.2.2
      have hprod := FloatOperations.mul_above .f64 _ _ (half_mul64_above _ hexp.1 hexp.2.1 hexp.2.2)
        (above_one_of_ge_two .f64 _ hexp.1 hexp.2.1 hexp.2.2)
      exact copysign_class .f64 _ x hprod.1
    · simp only [Bool.eq_false_iff.mpr hlg, Bool.false_eq_true, ite_false]
      have hge21 := not_le_implies_le .f64 (FP.abs x) sinhSmallX64 ha.1 (by decide) (Bool.eq_false_iff.mpr hsm)
      have hge1 := le_trans_nonneg .f64 (FP.ofInt .f64 1) sinhSmallX64 (FP.abs x) (by decide) (by decide) ha.1
        (by decide) (by decide) ha.2 (by decide) hge21
      have hexp := exp64_ge_two_of_ge_one (FP.abs x) hge1
      have hrec := FloatOperations.recip_below_of_above .f64 _ (above_one_of_ge_two .f64 _ hexp.1 hexp.2.1 hexp.2.2)
      have hdiff := sub_above_one .f64 _ _ hexp.1 hexp.2.1 hexp.2.2 hrec
      exact copysign_class .f64 _ x (half_mul_not_nan .f64 _ hdiff)

theorem sinh16_class (a : F16) (hn : a.isnan = false) :
    (sinh16 a).isnan = false ∧ (sinh16 a).signbit = a.signbit := by
  have hw := RationalRounding.convert_class .f16 .f32 a hn
  let x : F32 := FP.conv a
  have ha := abs_nonneg .f32 x hw.1
  unfold sinh16
  dsimp only [Id.run, Pure.pure]
  by_cases hsm : FP.le (FP.abs x) sinhSmallX32 = true
  · dsimp only [x] at hsm; simp only [hsm, ite_true]
    have hxb := abs_le_bound_rat .f32 x sinhSmallX32 hw.1 (by decide) hsm
    have h3r : sinhSmallX32.toRat.1.natAbs = 12582912 ∧ sinhSmallX32.toRat.2 = 4194304 := by decide
    have hrat : x.toRat.1.natAbs ≤ 3 * x.toRat.2 := by
      have := hxb.2; rw [h3r.1, h3r.2] at this; omega
    have hk := sinhKernel16_class x hxb.1 hrat
    exact ⟨hk.1, hk.2.trans hw.2⟩
  · dsimp only [x] at hsm; simp only [Bool.eq_false_iff.mpr hsm, Bool.false_eq_true, ite_false]
    have hge3 := not_le_implies_le .f32 (FP.abs x) sinhSmallX32 ha.1 (by decide) (Bool.eq_false_iff.mpr hsm)
    have hge1 := le_trans_nonneg .f32 (FP.ofInt .f32 1) sinhSmallX32 (FP.abs x) (by decide) (by decide) ha.1
      (by decide) (by decide) ha.2 (by decide) hge3
    have hexp := exp32_ge_two_of_ge_one (FP.abs x) hge1
    have hrec := FloatOperations.recip_below_of_above .f32 _ (above_one_of_ge_two .f32 _ hexp.1 hexp.2.1 hexp.2.2)
    have hdiff := sub_above_one .f32 _ _ hexp.1 hexp.2.1 hexp.2.2 hrec
    have hcs := copysign_class .f32 _ x (half_mul_not_nan .f32 _ hdiff)
    have hcv := RationalRounding.convert_class .f32 .f16 _ hcs.1
    exact ⟨hcv.1, hcv.2.trans (hcs.2.trans hw.2)⟩

theorem tanh32Body_class (x : F32) (hn : x.isnan = false) :
    FloatOperations.BelowOne (FP.abs ((hyperConst tanh32Body) x)) ∧
      ((hyperConst tanh32Body) x).signbit = x.signbit := by
  have hm_n := mul_two_not_nan .f32 x hn
  have ha := abs_nonneg .f32 (FP.mul (FP.ofInt .f32 2) x) hm_n
  unfoldHyper tanh32Body
  dsimp only [Id.run, Pure.pure]
  by_cases hlg : FP.le tanhLargeX32 (FP.abs (FP.mul (FP.ofInt .f32 2) x)) = true
  · simp only [hlg, ite_true, Id.run, Pure.pure]
    have hcs := copysign_class .f32 (FP.ofInt .f32 1) x (by decide)
    rw [abs_copysign_eq, abs_eq_self_of_nonneg .f32 (FP.ofInt .f32 1) (by decide)]
    exact ⟨FloatOperations.one_below .f32, hcs.2⟩
  · simp only [Bool.eq_false_iff.mpr hlg, Bool.false_eq_true, ite_false]
    by_cases hsm : FP.le (FP.abs (FP.mul (FP.ofInt .f32 2) x)) tanhSmallX32 = true
    · simp only [hsm, ite_true, Id.run, Pure.pure]
      have hxb := mul_two_abs_bound32 x hn hsm
      exact tanhKernel32_class x hxb.1 hxb.2
    · simp only [Bool.eq_false_iff.mpr hsm, Bool.false_eq_true, ite_false, Id.run, Pure.pure]
      have hge_s := not_le_implies_le .f32 _ tanhSmallX32 ha.1 (by decide) (Bool.eq_false_iff.mpr hsm)
      have hge1 := le_trans_nonneg .f32 (FP.ofInt .f32 1) tanhSmallX32 _ (by decide) (by decide) ha.1
        (by decide) (by decide) ha.2 (by decide) hge_s
      have hk := exp32_ge_two_of_ge_one _ hge1
      have hk1 := add_ge_two .f32 _ (FP.ofInt .f32 1) hk.1 hk.2.1 hk.2.2 (by decide) (by decide)
      have hq := div_two_below_one .f32 _ hk1.1 hk1.2.1 hk1.2.2
      have hr := one_sub_below_one .f32 _ hq
      have hcs := copysign_class .f32 _ x hr.1
      rw [abs_copysign_eq, abs_eq_self_of_nonneg .f32 _ hr.2.1]
      exact ⟨hr, hcs.2⟩

theorem tanh64Body_class (x : F64) (hn : x.isnan = false) :
    FloatOperations.BelowOne (FP.abs ((hyperConst tanh64Body) x)) ∧
      ((hyperConst tanh64Body) x).signbit = x.signbit := by
  have hm_n := mul_two_not_nan .f64 x hn
  have ha := abs_nonneg .f64 (FP.mul (FP.ofInt .f64 2) x) hm_n
  unfoldHyper tanh64Body
  dsimp only [Id.run, Pure.pure]
  by_cases hlg : FP.le tanhLargeX64 (FP.abs (FP.mul (FP.ofInt .f64 2) x)) = true
  · simp only [hlg, ite_true, Id.run, Pure.pure]
    have hcs := copysign_class .f64 (FP.ofInt .f64 1) x (by decide)
    rw [abs_copysign_eq, abs_eq_self_of_nonneg .f64 (FP.ofInt .f64 1) (by decide)]
    exact ⟨FloatOperations.one_below .f64, hcs.2⟩
  · simp only [Bool.eq_false_iff.mpr hlg, Bool.false_eq_true, ite_false]
    by_cases hsm : FP.le (FP.abs (FP.mul (FP.ofInt .f64 2) x)) tanhSmallX64 = true
    · simp only [hsm, ite_true, Id.run, Pure.pure]
      have hxb := mul_two_abs_bound64 x hn hsm
      exact tanhKernel64_class x hxb.1 hxb.2
    · simp only [Bool.eq_false_iff.mpr hsm, Bool.false_eq_true, ite_false, Id.run, Pure.pure]
      have hge1 := not_le_implies_le .f64 _ tanhSmallX64 ha.1 (by decide) (Bool.eq_false_iff.mpr hsm)
      have hk := exp64_ge_two_of_ge_one _ hge1
      have hk1 := add_ge_two .f64 _ (FP.ofInt .f64 1) hk.1 hk.2.1 hk.2.2 (by decide) (by decide)
      have hq := div_two_below_one .f64 _ hk1.1 hk1.2.1 hk1.2.2
      have hr := one_sub_below_one .f64 _ hq
      have hcs := copysign_class .f64 _ x hr.1
      rw [abs_copysign_eq, abs_eq_self_of_nonneg .f64 _ hr.2.1]
      exact ⟨hr, hcs.2⟩

end JuliaLean.Proofs.base.special.hyperbolic.Forward