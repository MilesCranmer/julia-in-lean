import JuliaLean.base.special.hyperbolic
import JuliaLean.base.special.log
import JuliaLean.Proofs.base.special.exp.RoundBound
import JuliaLean.Proofs.base.complex.binary64

/-!
# Inverse hyperbolic value-class and finiteness proofs

Proves the interior finite-input classification (finiteness, sign, and nonnegativity)
for `asinh`, `acosh`, and `atanh` in both `Float32` and `Float64`, bound to the
source-mirrored logarithm callbacks `log_32`, `log_64`, `log1p32`, `log1p64`.
-/

namespace JuliaLean.Proofs.base.special.hyperbolic.Inverse

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov
open JuliaLean.base.special.hyperbolic
open JuliaLean.base.special.log hiding F64 F32
open JuliaLean.Proofs.RemainingGaps
open JuliaLean.Proofs.base.special.exp
open JuliaLean.Proofs.base.special.exp.RoundBound

set_option maxRecDepth 262144
set_option maxHeartbeats 800000
set_option exponentiation.threshold 4096

private theorem natCast_ofNat_int (n : Nat) :
    ((OfNat.ofNat n : Nat) : Int) = (OfNat.ofNat n : Int) := rfl

private theorem natCast_1 : ((1 : Nat) : Int) = 1 := rfl
private theorem natCast_2 : ((2 : Nat) : Int) = 2 := rfl
private theorem natCast_4 : ((4 : Nat) : Int) = 4 := rfl
private theorem natCast_8 : ((8 : Nat) : Int) = 8 := rfl
private theorem natCast_16 : ((16 : Nat) : Int) = 16 := rfl
private theorem natCast_2p4 : ((2 ^ 4 : Nat) : Int) = 16 := rfl
private theorem natCast_2p21 : ((2 ^ 21 : Nat) : Int) = 2097152 := rfl
private theorem natCast_2p22 : ((2 ^ 22 : Nat) : Int) = 4194304 := rfl
private theorem natCast_2p50 : ((2 ^ 50 : Nat) : Int) = 1125899906842624 := rfl
private theorem natCast_2p51 : ((2 ^ 51 : Nat) : Int) = 2251799813685248 := rfl
private theorem natCast_2p57 : ((2 ^ 57 : Nat) : Int) = 144115188075855872 := rfl
private theorem natCast_2p58 : ((2 ^ 58 : Nat) : Int) = 288230376151711744 := rfl
private theorem natCast_2p30 : ((2 ^ 30 : Nat) : Int) = 1073741824 := rfl
private theorem natCast_2p31 : ((2 ^ 31 : Nat) : Int) = 2147483648 := rfl
private theorem natCast_128 : ((128 : Nat) : Int) = 128 := rfl
private theorem natCast_256 : ((256 : Nat) : Int) = 256 := rfl
private theorem natCast_65536 : ((65536 : Nat) : Int) = 65536 := rfl
private theorem natCast_35184372088832 : ((35184372088832 : Nat) : Int) = 35184372088832 := rfl
private theorem natCast_549755813888 : ((549755813888 : Nat) : Int) = 549755813888 := rfl
private theorem natCast_158456325028528675187087900672 :
    ((158456325028528675187087900672 : Nat) : Int) = 158456325028528675187087900672 := rfl

private theorem natCast_4194304 : ((4194304 : Nat) : Int) = 4194304 := rfl
private theorem natCast_8388608 : ((8388608 : Nat) : Int) = 8388608 := rfl
private theorem natCast_16777216 : ((16777216 : Nat) : Int) = 16777216 := rfl
private theorem natCast_2251799813685248 : ((2251799813685248 : Nat) : Int) = 2251799813685248 := rfl
private theorem natCast_4503599627370496 : ((4503599627370496 : Nat) : Int) = 4503599627370496 := rfl
private theorem natCast_9007199254740992 : ((9007199254740992 : Nat) : Int) = 9007199254740992 := rfl

local macro "hyperConst " body:ident : term => do
  let ns := Lean.Name.num `_private.JuliaLean.base.special.hyperbolic 0
  pure (Lean.mkIdent (ns.append (Lean.Name.append `JuliaLean.base.special.hyperbolic body.getId)))

local macro "unfoldHyper " body:ident : tactic => do
  let ns := Lean.Name.num `_private.JuliaLean.base.special.hyperbolic 0
  let name := Lean.mkIdent (ns.append (Lean.Name.append `JuliaLean.base.special.hyperbolic body.getId))
  `(tactic| unfold $name:ident)

local macro "logConst " body:ident : term => do
  let ns := Lean.Name.num `_private.JuliaLean.base.special.log 0
  pure (Lean.mkIdent (ns.append (Lean.Name.append `JuliaLean.base.special.log body.getId)))

local macro "unfoldLog " body:ident : tactic => do
  let ns := Lean.Name.num `_private.JuliaLean.base.special.log 0
  let name := Lean.mkIdent (ns.append (Lean.Name.append `JuliaLean.base.special.log body.getId))
  `(tactic| unfold $name:ident)

local macro "sqrtFloorConst" : term => do
  let ns := Lean.Name.num `_private.JuliaLean.Runtime.Float 0
  pure (Lean.mkIdent (ns.append `JuliaLean.Float.F64.sqrtFloor))

local macro "unfoldSqrtFloor" : tactic => do
  let ns := Lean.Name.num `_private.JuliaLean.Runtime.Float 0
  let name := Lean.mkIdent (ns.append `JuliaLean.Float.F64.sqrtFloor)
  `(tactic| unfold $name:ident)

/-! ## Basic `Fl` and `Float.F64` helpers -/

private theorem fl_ext {f : Fmt} {x y : Fl f} (h : x.toBits = y.toBits) : x = y := by
  obtain ⟨⟨a, _⟩⟩ := x; obtain ⟨⟨b, _⟩⟩ := y; cases h; rfl

private theorem iff_not {p q : Prop} (h : p ↔ q) : ¬ p ↔ ¬ q :=
  ⟨fun hp hq => hp (h.mpr hq), fun hq hp => hq (h.mp hp)⟩

private theorem bool_true_ne_false : true ≠ false := by decide

private theorem roundRat_sign_irrel {f : Fmt} (n : Int) (d : Nat) (s1 s2 : Bool)
    (hn : n ≠ 0) (hd : d ≠ 0) :
    (Fl.roundRat n d s1 : Fl f) = Fl.roundRat n d s2 := by
  unfold Fl.roundRat; simp only [beq_iff_eq, hd, hn, ite_false]

private theorem raw64_roundRat_sign_irrel (n : Int) (d : Nat) (s1 s2 : Bool)
    (hn : n ≠ 0) (hd : d ≠ 0) :
    Float.F64.roundRat n d s1 = Float.F64.roundRat n d s2 := by
  unfold Float.F64.roundRat; simp only [beq_iff_eq, hd, hn, ite_false]

private theorem magnitude_rat_le_fty (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hm : x.magnitude ≤ y.magnitude) :
    x.toRat.1.natAbs * y.toRat.2 ≤ y.toRat.1.natAbs * x.toRat.2 := by
  cases T with
  | f16 => exact RoundBound.magnitude_rat_le .f16 x y hx hy hm
  | f32 => exact RoundBound.magnitude_rat_le .f32 x y hx hy hm
  | f64 => exact RoundBound.magnitude_rat_le .f64 x y hx hy hm

private theorem finite_zero_iff {f : Fmt} (x : Fl f) (hf : x.isfinite = true) :
    x.iszero = true ↔ x.toRat.1 = 0 := by
  constructor
  · intro hz
    have hmag : x.magnitude = 0 := by simpa [Fl.iszero] using hz
    have hexp : x.expField = 0 := by
      unfold Fl.expField Fl.magnitude at *; rw [Nat.add_comm f.eb f.sb, Nat.pow_add] at hmag
      have : (x.toBits % (2 ^ f.sb * 2 ^ f.eb)) / 2 ^ f.sb = 0 := by rw [hmag]; simp
      rw [Nat.mod_mul_right_div_self] at this; exact this
    have hfrac : x.frac = 0 := by
      unfold Fl.frac Fl.magnitude at *; rw [Nat.add_comm f.eb f.sb, Nat.pow_add] at hmag
      have : (x.toBits % (2 ^ f.sb * 2 ^ f.eb)) % 2 ^ f.sb = 0 := by rw [hmag]; simp
      rw [Nat.mod_mul_right_mod] at this; exact this
    unfold Fl.toRat
    simp only [hf, Bool.not_true, Bool.false_eq_true, ite_false, hexp, hfrac, beq_self_eq_true, ite_true,
      Nat.add_zero]
    split <;> cases x.signbit <;> simp
  · intro h0
    have hmag_decomp : x.magnitude = x.expField * 2 ^ f.sb + x.frac := by
      unfold Fl.magnitude Fl.expField Fl.frac
      rw [Nat.add_comm f.eb f.sb, Nat.pow_add]
      have hd := (Nat.div_add_mod (x.toBits % (2 ^ f.sb * 2 ^ f.eb)) (2 ^ f.sb)).symm
      rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod] at hd
      rw [Nat.mul_comm _ (2 ^ f.sb)]
      exact hd
    unfold Fl.toRat at h0
    simp only [hf, Bool.not_true, Bool.false_eq_true, ite_false] at h0
    by_cases he : x.expField = 0
    · simp only [he, beq_self_eq_true, ite_true, Nat.add_zero] at h0
      have hfr0 : x.frac = 0 := by
        split at h0
        · have hpow : (0 : Int) < ((2 ^ ((1 : Int) - f.bias - f.sb).toNat : Nat) : Int) :=
            Int.natCast_pos.mpr (Nat.two_pow_pos _)
          cases hs : x.signbit <;> simp only [hs, Bool.false_eq_true, ite_false, ite_true] at h0 <;>
            (rcases Int.mul_eq_zero.mp h0 with hm | hm <;> omega)
        · cases hs : x.signbit <;> simp only [hs, Bool.false_eq_true, ite_false, ite_true] at h0 <;> omega
      unfold Fl.iszero; rw [hmag_decomp, he, hfr0]; simp
    · exfalso
      have hne : (x.expField == 0) = false := beq_eq_false_iff_ne.mpr he
      simp only [hne, Bool.false_eq_true, ite_false] at h0
      have hpos : 0 < x.frac + 2 ^ f.sb := Nat.add_pos_right _ (Nat.two_pow_pos _)
      split at h0
      · have hpow : (0 : Int) < ((2 ^ ((x.expField : Int) - f.bias - f.sb).toNat : Nat) : Int) :=
          Int.natCast_pos.mpr (Nat.two_pow_pos _)
        cases hs : x.signbit <;> simp only [hs, Bool.false_eq_true, ite_false, ite_true] at h0 <;>
          (rcases Int.mul_eq_zero.mp h0 with hm | hm <;> omega)
      · cases hs : x.signbit <;> simp only [hs, Bool.false_eq_true, ite_false, ite_true] at h0 <;> omega

private theorem raw64_zero_props (s : Bool) :
    Float.F64.isfinite (Float.F64.zero s) = true ∧
    (Float.F64.toRat (Float.F64.zero s)).1 = 0 ∧
    0 < (Float.F64.toRat (Float.F64.zero s)).2 ∧
    Float.F64.signbit (Float.F64.zero s) = s := by
  have hfin : Float.F64.isfinite (Float.F64.zero s) = true := by
    rw [← Binary64Rounding.ofF64_isfinite, Binary64Rounding.ofF64_zero]
    exact RationalRounding.zero_finite .f64 s
  have hnum : (Float.F64.toRat (Float.F64.zero s)).1 = 0 := by
    rw [← UnitValue.ofF64_toRat, Binary64Rounding.ofF64_zero]
    exact DecodedPacking.zero_numerator s
  have hden : 0 < (Float.F64.toRat (Float.F64.zero s)).2 :=
    Binary64Zeros.finite_denominator _ hfin
  have hsign : Float.F64.signbit (Float.F64.zero s) = s := by
    rw [← Binary64Rounding.ofF64_signbit, Binary64Rounding.ofF64_zero]
    cases s <;> decide
  exact ⟨hfin, hnum, hden, hsign⟩

private theorem finite_den_pos {T : FTy} (x : FV T) (hf : x.isfinite = true) : 0 < x.toRat.2 :=
  finite_denominator_positive x hf

private theorem toD64 (x : F64) : FP.toD x = Fl.toF64 x :=
  congrArg Fl.toF64 (NaNEncoding.ofBits_toBits x)

private theorem ofD64 (z : Float.F64) : (FP.ofD z : F64) = Fl.ofF64 z := by
  simp only [FP.ofD, Fl.convert, show (FTy.f64.fmt == double) = true by decide, ite_true]
  exact NaNEncoding.ofBits_toBits _

private theorem ofD64_toRat (z : Float.F64) : (FP.ofD z : F64).toRat = z.toRat := by
  rw [ofD64]; exact UnitValue.ofF64_toRat z

private theorem ofD64_isfinite (z : Float.F64) : (FP.ofD z : F64).isfinite = z.isfinite := by
  rw [ofD64]; exact Binary64Rounding.ofF64_isfinite z

private theorem ofD64_signbit (z : Float.F64) : (FP.ofD z : F64).signbit = z.signbit := by
  rw [ofD64]; exact Binary64Rounding.ofF64_signbit z

private theorem int_neg_natAbs_le (a : Int) : -(a.natAbs : Int) ≤ a := by omega

private theorem ofF64_toRat_f64 (z : Float.F64) : (Fl.ofF64 z : F64).toRat = z.toRat :=
  UnitValue.ofF64_toRat z

private theorem ofF64_isfinite_f64 (z : Float.F64) : (Fl.ofF64 z : F64).isfinite = z.isfinite :=
  Binary64Rounding.ofF64_isfinite z

private theorem ofF64_signbit_f64 (z : Float.F64) : (Fl.ofF64 z : F64).signbit = z.signbit :=
  Binary64Rounding.ofF64_signbit z

private theorem ofF64_isnan_f64 (z : Float.F64) : (Fl.ofF64 z : F64).isnan = z.isnan :=
  Binary64Rounding.ofF64_isnan z

private theorem toF64_ofF64 (z : Float.F64) : Fl.toF64 (Fl.ofF64 z) = z := by
  unfold Fl.toF64 Fl.ofF64 Float.F64.ofBits Float.F64.toBits Fl.ofBits Fl.toBits double Fmt.width
  apply BitVec.eq_of_toNat_eq
  change (z.toNat % 2 ^ 64) % 2 ^ 64 = z.toNat
  rw [Nat.mod_eq_of_lt z.isLt, Nat.mod_eq_of_lt z.isLt]

private theorem raw64_finite_zero_iff (z : Float.F64) (hf : Float.F64.isfinite z = true) :
    Float.F64.iszero z = true ↔ (Float.F64.toRat z).1 = 0 := by
  rw [← UnitValue.ofF64_iszero, ← UnitValue.ofF64_toRat]
  exact finite_zero_iff (Fl.ofF64 z) ((Binary64Rounding.ofF64_isfinite z).trans hf)

private theorem raw64_finite_numerator_sign (z : Float.F64) (hf : Float.F64.isfinite z = true) :
    (Float.F64.signbit z = false → 0 ≤ (Float.F64.toRat z).1) ∧
    (Float.F64.signbit z = true → (Float.F64.toRat z).1 ≤ 0) := by
  rw [← Binary64Rounding.ofF64_signbit, ← UnitValue.ofF64_toRat]
  exact finite_numerator_sign (Fl.ofF64 z) ((Binary64Rounding.ofF64_isfinite z).trans hf)

private theorem floorLog2Rat_lt_iff (n d : Nat) (k : Int) (hn : 0 < n) (hd : 0 < d) :
    Fl.floorLog2Rat n d < k ↔ (if k ≥ 0 then n < d * 2 ^ k.toNat else n * 2 ^ (-k).toNat < d) := by
  let e := Fl.floorLog2Rat n d
  have hlt := RationalScale.scaled_numerator_lt n d 0 e hd (by omega)
  have hge := RationalScale.scaled_numerator_ge n d 0 e hn hd (by omega)
  have hpe := Int.toNat_sub_toNat_neg e
  have hpk := Int.toNat_sub_toNat_neg k
  have hiff_gen : e < k ↔ n * 2 ^ (-k).toNat < d * 2 ^ k.toNat := by
    constructor
    · intro h
      have hexp : e.toNat + 1 + (-k).toNat ≤ (-e).toNat + k.toNat := by omega
      have h1 := Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos (-k).toNat)
      have h2 : ((d * 2 ^ e.toNat) * 2 ^ (0 + 1)) * 2 ^ (-k).toNat ≤ (d * 2 ^ k.toNat) * 2 ^ (-e).toNat := by
        have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
        have hA : ((d * 2 ^ e.toNat) * 2 ^ (0 + 1)) * 2 ^ (-k).toNat = d * 2 ^ (e.toNat + 1 + (-k).toNat) := by
          rw [Nat.zero_add, Nat.pow_add, Nat.pow_add]; ac_rfl
        have hB : (d * 2 ^ k.toNat) * 2 ^ (-e).toNat = d * 2 ^ ((-e).toNat + k.toNat) := by
          rw [Nat.pow_add]; ac_rfl
        rw [hA, hB]; exact Nat.mul_le_mul_left d hp
      have h3 := Nat.lt_of_lt_of_le h1 h2
      have hL : (n * 2 ^ (-e).toNat) * 2 ^ (-k).toNat = (n * 2 ^ (-k).toNat) * 2 ^ (-e).toNat := by ac_rfl
      rw [hL] at h3
      exact Nat.lt_of_mul_lt_mul_right h3
    · intro h
      refine Classical.byContradiction (fun hnot => ?_)
      have hexp : k.toNat + (-e).toNat ≤ (-k).toNat + e.toNat := by omega
      have h1 := Nat.mul_le_mul_right (2 ^ (-k).toNat) hge
      have h2 : (d * 2 ^ k.toNat) * 2 ^ (-e).toNat ≤ ((d * 2 ^ e.toNat) * 2 ^ 0) * 2 ^ (-k).toNat := by
        have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
        have hA : (d * 2 ^ k.toNat) * 2 ^ (-e).toNat = d * 2 ^ (k.toNat + (-e).toNat) := by
          rw [Nat.pow_add]; ac_rfl
        have hB : ((d * 2 ^ e.toNat) * 2 ^ 0) * 2 ^ (-k).toNat = d * 2 ^ ((-k).toNat + e.toNat) := by
          rw [Nat.pow_zero, Nat.mul_one, Nat.pow_add]; ac_rfl
        rw [hA, hB]; exact Nat.mul_le_mul_left d hp
      have h3 := Nat.le_trans h2 h1
      have hR : (n * 2 ^ (-e).toNat) * 2 ^ (-k).toNat = (n * 2 ^ (-k).toNat) * 2 ^ (-e).toNat := by ac_rfl
      rw [hR] at h3
      have h4 := Nat.le_of_mul_le_mul_right h3 (Nat.two_pow_pos (-e).toNat)
      omega
  rw [hiff_gen]
  by_cases hk : k ≥ 0
  · have hz : (-k).toNat = 0 := by omega
    simp only [hk, ite_true, hz, Nat.pow_zero, Nat.mul_one]
  · have hz : k.toNat = 0 := by omega
    simp only [hk, ite_false, hz, Nat.pow_zero, Nat.mul_one]

private theorem widen_exact (T : FTy) (hT : T ≠ .f16) (x : FV T) (hf : x.isfinite = true) :
    Float.F64.isfinite (FP.toD x) = true ∧
    Float.F64.signbit (FP.toD x) = x.signbit ∧
    Float.F64.iszero (FP.toD x) = x.iszero ∧
    (Float.F64.toRat (FP.toD x)).1 * (x.toRat.2 : Int) =
      x.toRat.1 * ((Float.F64.toRat (FP.toD x)).2 : Int) := by
  cases T with
  | f16 => exact absurd rfl hT
  | f32 =>
    have hw := RoundBound.widen32_exact x hf
    dsimp only at hw
    have hcl := RationalRounding.convert_class .f32 .f64 x (UnitValue.finite_not_nan x hf)
    have hof : Fl.ofF64 (FP.toD x) = (FP.conv x : F64) := Binary64Rounding.ofF64_toF64 _
    have hs : Float.F64.signbit (FP.toD x) = x.signbit := by
      have h1 := Binary64Rounding.ofF64_signbit (FP.toD x)
      rw [hof] at h1; exact h1.symm.trans hcl.2
    have hz : Float.F64.iszero (FP.toD x) = x.iszero := by
      have hd1 := Int.natCast_pos.mpr (Binary64Zeros.finite_denominator _ hw.1)
      have hd2 := Int.natCast_pos.mpr (finite_den_pos x hf)
      have hz1 := raw64_finite_zero_iff (FP.toD x) hw.1
      have hz2 := finite_zero_iff x hf
      cases hx0 : x.iszero
      · have hne : x.toRat.1 ≠ 0 := by intro h; rw [hz2.mpr h] at hx0; exact bool_true_ne_false hx0
        have hne2 : (Float.F64.toRat (FP.toD x)).1 ≠ 0 := by
          intro h; rw [h, Int.zero_mul] at hw; exact hne (by
            rcases Int.mul_eq_zero.mp hw.2.symm with h0 | h0
            · exact h0
            · omega)
        cases hz' : Float.F64.iszero (FP.toD x)
        · rfl
        · exact absurd (hz1.mp hz') hne2
      · have h0 : x.toRat.1 = 0 := hz2.mp hx0
        have h0' : (Float.F64.toRat (FP.toD x)).1 = 0 := by
          have := hw.2; rw [h0, Int.zero_mul] at this
          rcases Int.mul_eq_zero.mp this with h1 | h1
          · exact h1
          · omega
        exact hz1.mpr h0'
    exact ⟨hw.1, hs, hz, hw.2⟩
  | f64 =>
    rw [toD64]
    have h1 := Binary64Rounding.ofF64_isfinite (Fl.toF64 x)
    have h2 := Binary64Rounding.ofF64_signbit (Fl.toF64 x)
    have h3 := UnitValue.ofF64_iszero (Fl.toF64 x)
    have h4 := UnitValue.ofF64_toRat (Fl.toF64 x)
    rw [Binary64Rounding.ofF64_toF64] at h1 h2 h3 h4
    exact ⟨h1.symm.trans hf, h2.symm, h3.symm, by rw [← h4] ; rfl⟩

private theorem raw64_neg_props (z : Float.F64) (hf : Float.F64.isfinite z = true) :
    Float.F64.isfinite (Float.F64.neg z) = true ∧
    Float.F64.isnan (Float.F64.neg z) = false ∧
    Float.F64.isinf (Float.F64.neg z) = false ∧
    Float.F64.signbit (Float.F64.neg z) = !Float.F64.signbit z ∧
    (Float.F64.toRat (Float.F64.neg z)).1 = -(Float.F64.toRat z).1 ∧
    (Float.F64.toRat (Float.F64.neg z)).2 = (Float.F64.toRat z).2 :=
  ⟨(JuliaLean.Proofs.base.complex.isfinite_neg z).trans hf,
   (JuliaLean.Proofs.base.complex.isnan_neg z).trans (Binary64Zeros.finite_not_nan z hf),
   (JuliaLean.Proofs.base.complex.isinf_neg z).trans (Binary64Zeros.finite_not_inf z hf),
   JuliaLean.Proofs.base.complex.signbit_neg z,
   by rw [JuliaLean.Proofs.base.complex.toRat_neg],
   by rw [JuliaLean.Proofs.base.complex.toRat_neg]⟩

/-! ## Uniform rounding error bounds for `FP.add`, `FP.sub`, `FP.mul`, `FP.div`, `FP.fma` -/

private theorem round_err_pow (T : FTy) (n : Int) (d : Nat) (s : Bool) (e : Nat)
    (hd : 0 < d) (he : e + 1 ≤ T.fmt.emax - T.fmt.bias) (hb : n.natAbs < d * 2 ^ e) :
    let r : FV T := Fl.roundRat n d s
    r.isfinite = true ∧
      Int.natAbs (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)) * 2 ^ (T.fmt.sb + 1) ≤
        d * r.toRat.2 * 2 ^ e := by
  let r : FV T := Fl.roundRat n d s
  change r.isfinite = true ∧
    Int.natAbs (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)) * 2 ^ (T.fmt.sb + 1) ≤
      d * r.toRat.2 * 2 ^ e
  by_cases hzero : n = 0
  · have hround : r = Fl.zero s := by simp [r, Fl.roundRat, hzero, Nat.ne_of_gt hd]
    refine ⟨by rw [hround]; exact RationalRounding.zero_finite T s, ?_⟩
    rw [hround, hzero, DecodedPacking.zero_numerator]; simp
  · have hlog := RationalFinite.floorLog2Rat_lt_of_lt_pow n.natAbs d e (by omega) hd hb
    have hge : T.fmt.bias ≤ T.fmt.emax := by cases T <;> decide
    have hm : Fl.floorLog2Rat n.natAbs d + 1 < (T.fmt.emax : Int) - T.fmt.bias := by omega
    have hfinite : r.isfinite = true := RationalRounding.roundRat_finite_of_exponent T n d s hd hm
    refine ⟨hfinite, ?_⟩
    let k := RationalError.roundingScale T.fmt n d
    have hbias : 2 ≤ T.fmt.bias := by cases T <;> decide
    have hk : k ≤ (e : Int) - T.fmt.sb - 1 := by
      dsimp only [k, RationalError.roundingScale]
      exact Int.max_le.mpr ⟨by omega, by omega⟩
    have herr := RationalError.roundRat_half_spacing_abs T n d s hd hfinite
    change 2 * (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs * 2 ^ (-k).toNat ≤
      d * r.toRat.2 * 2 ^ k.toNat at herr
    have hexp_le : k.toNat + T.fmt.sb ≤ e + (-k).toNat := by omega
    have hpow := Nat.pow_le_pow_right (n := 2) (by decide) hexp_le
    rw [Nat.pow_add, Nat.pow_add] at hpow
    have hmul := Nat.mul_le_mul_right (2 ^ T.fmt.sb) herr
    have hL : Int.natAbs (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)) * 2 ^ (T.fmt.sb + 1) * 2 ^ (-k).toNat =
        2 * Int.natAbs (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)) * 2 ^ (-k).toNat * 2 ^ T.fmt.sb := by
      rw [Nat.pow_succ]; ac_rfl
    have hR : d * r.toRat.2 * 2 ^ k.toNat * 2 ^ T.fmt.sb ≤ d * r.toRat.2 * 2 ^ e * 2 ^ (-k).toNat := by
      have h1 : d * r.toRat.2 * 2 ^ k.toNat * 2 ^ T.fmt.sb = d * r.toRat.2 * (2 ^ k.toNat * 2 ^ T.fmt.sb) := by ac_rfl
      have h2 : d * r.toRat.2 * 2 ^ e * 2 ^ (-k).toNat = d * r.toRat.2 * (2 ^ e * 2 ^ (-k).toNat) := by ac_rfl
      rw [h1, h2]; exact Nat.mul_le_mul_left _ hpow
    exact Nat.le_of_mul_le_mul_right (by rw [hL]; exact Nat.le_trans hmul hR) (Nat.two_pow_pos _)

private theorem raw64_round_err_neg (n : Int) (d : Nat) (s : Bool) (m : Nat)
    (hd : 0 < d) (hm : m ≤ 950) (hcap : n.natAbs * 2 ^ m < d) :
    let z := Float.F64.roundRat n d s
    Float.F64.isfinite z = true ∧
    (0 < n → Float.F64.signbit z = false) ∧
    (0 ≤ n → s = false → Float.F64.signbit z = false) ∧
    Int.natAbs ((Float.F64.toRat z).1 * (d : Int) - n * ((Float.F64.toRat z).2 : Int)) * 2 ^ (m + 53) ≤
      d * (Float.F64.toRat z).2 := by
  by_cases hn0 : n = 0
  · subst n
    have hd0 : d ≠ 0 := by omega
    have hz : Float.F64.roundRat 0 d s = Float.F64.zero s := by
      simp [Float.F64.roundRat, beq_iff_eq, hd0]
    rw [hz]
    have h0 := raw64_zero_props s
    refine ⟨h0.1, by omega, fun _ hs => by subst hs; exact h0.2.2.2, ?_⟩
    rw [h0.2.1]; simp only [Int.zero_mul, Int.sub_self, Int.natAbs_zero, Nat.zero_mul, Nat.zero_le]
  · by_cases huf : Float.F64.floorLog2Rat n.natAbs d < -1075
    · have hd0 : d ≠ 0 := by omega
      have hover : ¬ Float.F64.floorLog2Rat n.natAbs d ≥ 1024 := by omega
      have hz : Float.F64.roundRat n d s = Float.F64.zero (decide (n < 0)) := by
        simp only [Float.F64.roundRat, beq_iff_eq, hd0, hn0, hover, huf, ite_false, ite_true]
      rw [hz]
      have h0 := raw64_zero_props (decide (n < 0))
      have hfl_eq : Float.F64.floorLog2Rat n.natAbs d = Fl.floorLog2Rat n.natAbs d := rfl
      have hlt_small : n.natAbs * 2 ^ 1074 < d := by
        have hfl := floorLog2Rat_lt_iff n.natAbs d (-1074) (by omega) hd
        have hlt := hfl.mp (by omega)
        simp only [show ¬ (-1074 : Int) ≥ 0 by decide, ite_false, show (-(-1074 : Int)).toNat = 1074 by decide] at hlt
        exact hlt
      refine ⟨h0.1, fun hp => by rw [h0.2.2.2, decide_eq_false (by omega)],
        fun hnn _ => by rw [h0.2.2.2, decide_eq_false (by omega)], ?_⟩
      rw [h0.2.1, Int.zero_mul, Int.zero_sub, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
      have hpow : 2 ^ (m + 53) ≤ 2 ^ 1074 := Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : n.natAbs * 2 ^ (m + 53) ≤ d := Nat.le_trans (Nat.mul_le_mul_left _ hpow) (Nat.le_of_lt hlt_small)
      generalize (Float.F64.toRat (Float.F64.zero (decide (n < 0)))).2 = d0
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ h1
    · have hof := FloatOperations.ofF64_roundRat_above_underflow n d s hd hn0 (by omega)
      have hlog : Fl.floorLog2Rat n.natAbs d < -(m : Int) := by
        have hiff := floorLog2Rat_lt_iff n.natAbs d (-(m : Int)) (by omega) hd
        apply hiff.mpr
        by_cases hm0 : m = 0
        · subst hm0; simpa using hcap
        · have hneg : ¬ (-(m : Int) ≥ 0) := by omega
          simp only [hneg, ite_false, show (-(-(m : Int))).toNat = m by omega]; exact hcap
      have hfin_fl : (Fl.roundRat n d s : F64).isfinite = true :=
        RationalRounding.roundRat_finite_of_exponent .f64 n d s hd (by change _ + 1 < 2047 - 1023; omega)
      have hcl := RationalRounding.roundRat_sign .f64 n d s hd
      have hfin : Float.F64.isfinite (Float.F64.roundRat n d s) = true := by
        rw [← Binary64Rounding.ofF64_isfinite, hof]; exact hfin_fl
      have hsign : Float.F64.signbit (Float.F64.roundRat n d s) = decide (n < 0) := by
        rw [← Binary64Rounding.ofF64_signbit, hof]
        exact hcl.trans (by simp [hn0])
      refine ⟨hfin, fun hp => by rw [hsign, decide_eq_false (by omega)],
        fun hnn _ => by rw [hsign, decide_eq_false (by omega)], ?_⟩
      rw [← UnitValue.ofF64_toRat, hof]
      let k := RationalError.roundingScale FTy.f64.fmt n d
      have hk : k ≤ -(m : Int) - 53 := by
        dsimp only [k, RationalError.roundingScale]
        change max (Fl.floorLog2Rat n.natAbs d - 52) (1 - 1023 - 52) ≤ -(m : Int) - 53
        exact Int.max_le.mpr ⟨by omega, by omega⟩
      have herr := RationalError.roundRat_half_spacing_abs .f64 n d s hd hfin_fl
      change 2 * ((Fl.roundRat n d s : F64).toRat.1 * (d : Int) - n * ((Fl.roundRat n d s : F64).toRat.2 : Int)).natAbs *
        2 ^ (-k).toNat ≤ d * (Fl.roundRat n d s : F64).toRat.2 * 2 ^ k.toNat at herr
      have hk0 : k.toNat = 0 := by omega
      have hneg_k : m + 53 ≤ (-k).toNat := by omega
      rw [hk0, Nat.pow_zero, Nat.mul_one] at herr
      have hpow : 2 ^ (m + 53) ≤ 2 * 2 ^ (-k).toNat :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide) hneg_k) (by omega)
      have hmul := Nat.mul_le_mul_left
        ((Fl.roundRat n d s : F64).toRat.1 * (d : Int) - n * ((Fl.roundRat n d s : F64).toRat.2 : Int)).natAbs hpow
      have hL : ((Fl.roundRat n d s : F64).toRat.1 * (d : Int) - n * ((Fl.roundRat n d s : F64).toRat.2 : Int)).natAbs *
          (2 * 2 ^ (-k).toNat) =
          2 * ((Fl.roundRat n d s : F64).toRat.1 * (d : Int) - n * ((Fl.roundRat n d s : F64).toRat.2 : Int)).natAbs *
          2 ^ (-k).toNat := by ac_rfl
      rw [hL] at hmul
      exact Nat.le_trans hmul herr

private theorem raw64_round_err (n : Int) (d : Nat) (s : Bool) (e : Nat)
    (hd : 0 < d) (he : e ≤ 1020) (hcap : n.natAbs < d * 2 ^ e) :
    let z := Float.F64.roundRat n d s
    Float.F64.isfinite z = true ∧
    (0 < n → Float.F64.signbit z = false) ∧
    (0 ≤ n → s = false → Float.F64.signbit z = false) ∧
    Int.natAbs ((Float.F64.toRat z).1 * (d : Int) - n * ((Float.F64.toRat z).2 : Int)) * 2 ^ 53 ≤
      d * (Float.F64.toRat z).2 * 2 ^ e := by
  by_cases hn0 : n = 0
  · subst n
    have hd0 : d ≠ 0 := by omega
    have hz : Float.F64.roundRat 0 d s = Float.F64.zero s := by
      simp [Float.F64.roundRat, beq_iff_eq, hd0]
    rw [hz]
    have h0 := raw64_zero_props s
    refine ⟨h0.1, by omega, fun _ hs => by subst hs; exact h0.2.2.2, ?_⟩
    rw [h0.2.1]; simp only [Int.zero_mul, Int.sub_self, Int.natAbs_zero, Nat.zero_mul, Nat.zero_le]
  · by_cases huf : Float.F64.floorLog2Rat n.natAbs d < -1075
    · have hd0 : d ≠ 0 := by omega
      have hover : ¬ Float.F64.floorLog2Rat n.natAbs d ≥ 1024 := by omega
      have hz : Float.F64.roundRat n d s = Float.F64.zero (decide (n < 0)) := by
        simp only [Float.F64.roundRat, beq_iff_eq, hd0, hn0, hover, huf, ite_false, ite_true]
      rw [hz]
      have h0 := raw64_zero_props (decide (n < 0))
      have hfl_eq : Float.F64.floorLog2Rat n.natAbs d = Fl.floorLog2Rat n.natAbs d := rfl
      have hlt_small : n.natAbs * 2 ^ 1074 < d := by
        have hfl := floorLog2Rat_lt_iff n.natAbs d (-1074) (by omega) hd
        have hlt := hfl.mp (by omega)
        simp only [show ¬ (-1074 : Int) ≥ 0 by decide, ite_false, show (-(-1074 : Int)).toNat = 1074 by decide] at hlt
        exact hlt
      refine ⟨h0.1, fun hp => by rw [h0.2.2.2, decide_eq_false (by omega)],
        fun hnn _ => by rw [h0.2.2.2, decide_eq_false (by omega)], ?_⟩
      rw [h0.2.1, Int.zero_mul, Int.zero_sub, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
      have hpow : 2 ^ 53 ≤ 2 ^ 1074 * 2 ^ e := by
        have h1 : 2 ^ 53 ≤ 2 ^ 1074 := Nat.pow_le_pow_right (by decide) (by decide)
        have h2 := Nat.two_pow_pos e
        exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ h2)
      have h1 : n.natAbs * 2 ^ 53 ≤ d * 2 ^ e := calc
        n.natAbs * 2 ^ 53 ≤ n.natAbs * (2 ^ 1074 * 2 ^ e) := Nat.mul_le_mul_left _ hpow
        _ = (n.natAbs * 2 ^ 1074) * 2 ^ e := by rw [Nat.mul_assoc]
        _ ≤ d * 2 ^ e := Nat.mul_le_mul_right _ (Nat.le_of_lt hlt_small)
      generalize (Float.F64.toRat (Float.F64.zero (decide (n < 0)))).2 = d0
      calc
        n.natAbs * d0 * 2 ^ 53 = (n.natAbs * 2 ^ 53) * d0 := by ac_rfl
        _ ≤ (d * 2 ^ e) * d0 := Nat.mul_le_mul_right _ h1
        _ = d * d0 * 2 ^ e := by ac_rfl
    · have hof := FloatOperations.ofF64_roundRat_above_underflow n d s hd hn0 (by omega)
      have hr := round_err_pow .f64 n d s e hd (by change e + 1 ≤ 2047 - 1023; omega) hcap
      have hcl := RationalRounding.roundRat_sign .f64 n d s hd
      have hfin : Float.F64.isfinite (Float.F64.roundRat n d s) = true := by
        rw [← Binary64Rounding.ofF64_isfinite, hof]; exact hr.1
      have hsign : Float.F64.signbit (Float.F64.roundRat n d s) = decide (n < 0) := by
        rw [← Binary64Rounding.ofF64_signbit, hof]
        exact hcl.trans (by simp [hn0])
      refine ⟨hfin, fun hp => by rw [hsign, decide_eq_false (by omega)],
        fun hnn _ => by rw [hsign, decide_eq_false (by omega)], ?_⟩
      rw [← UnitValue.ofF64_toRat, hof]
      exact hr.2

private theorem ofD_roundRat_err (T : FTy) (hT : T ≠ .f16) (n : Int) (d : Nat) (s : Bool) (e : Nat)
    (hd : 0 < d) (he : e ≤ 120) (hcap : n.natAbs < d * 2 ^ e) :
    let y : FV T := FP.ofD (Float.F64.roundRat n d s)
    y.isfinite = true ∧
    (0 < n → y.signbit = false) ∧
    (0 ≤ n → s = false → y.signbit = false) ∧
    Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * 2 ^ (T.fmt.sb - 1) ≤
      d * y.toRat.2 * 2 ^ e := by
  have hraw := raw64_round_err n d s e hd (by omega) hcap
  let z := Float.F64.roundRat n d s
  cases T with
  | f16 => exact absurd rfl hT
  | f64 =>
    change (FP.ofD z : F64).isfinite = true ∧ _
    have hfin : (FP.ofD z : F64).isfinite = true := (ofD64_isfinite z).trans hraw.1
    have hs1 : 0 < n → (FP.ofD z : F64).signbit = false := fun hp =>
      (ofD64_signbit z).trans (hraw.2.1 hp)
    have hs2 : 0 ≤ n → s = false → (FP.ofD z : F64).signbit = false := fun hnn hs =>
      (ofD64_signbit z).trans (hraw.2.2.1 hnn hs)
    refine ⟨hfin, hs1, hs2, ?_⟩
    rw [ofD64_toRat]
    have hle : 2 ^ (FTy.f64.fmt.sb - 1) ≤ 2 ^ 53 := by decide
    exact Nat.le_trans (Nat.mul_le_mul_left _ hle) hraw.2.2.2
  | f32 =>
    have hdz := Binary64Zeros.finite_denominator z hraw.1
    have hzf : (Fl.ofF64 z).isfinite = true := (Binary64Rounding.ofF64_isfinite z).trans hraw.1
    have hzn : (Fl.ofF64 z).isnan = false := UnitValue.finite_not_nan _ hzf
    have hzi : (Fl.ofF64 z).isinf = false := by
      have := UnitValue.ofF64_isinf z; rw [Binary64Zeros.finite_not_inf z hraw.1] at this; exact this
    have hz_eq : (FP.ofD z : F32) = Fl.roundRat (Float.F64.toRat z).1 (Float.F64.toRat z).2 (Float.F64.signbit z) := by
      unfold FP.ofD Fl.convert
      simp only [show (FTy.f32.fmt == double) = false by decide, Bool.false_eq_true, ite_false,
        hzn, hzi, UnitValue.ofF64_toRat, Binary64Rounding.ofF64_signbit]
    have hcap_z : (Float.F64.toRat z).1.natAbs < (Float.F64.toRat z).2 * 2 ^ (e + 1) := by
      have herr := hraw.2.2.2
      have h1 : (Float.F64.toRat z).1.natAbs * d * 2 ^ 53 ≤
          n.natAbs * (Float.F64.toRat z).2 * 2 ^ 53 + d * (Float.F64.toRat z).2 * 2 ^ e := by
        have htri : (Float.F64.toRat z).1.natAbs * d ≤
            Int.natAbs ((Float.F64.toRat z).1 * (d : Int) - n * ((Float.F64.toRat z).2 : Int)) +
            n.natAbs * (Float.F64.toRat z).2 := by
          have := Int.natAbs_add_le ((Float.F64.toRat z).1 * (d : Int) - n * ((Float.F64.toRat z).2 : Int))
            (n * ((Float.F64.toRat z).2 : Int))
          rw [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
          exact this
        have hmul := Nat.mul_le_mul_right (2 ^ 53) htri
        rw [Nat.add_mul, Nat.add_comm] at hmul
        exact Nat.le_trans hmul (Nat.add_le_add_left herr _)
      have h2 : n.natAbs * (Float.F64.toRat z).2 * 2 ^ 53 < d * 2 ^ e * (Float.F64.toRat z).2 * 2 ^ 53 := by
        apply Nat.mul_lt_mul_of_pos_right _ (by decide)
        exact Nat.mul_lt_mul_of_pos_right hcap hdz
      have h3 : (Float.F64.toRat z).1.natAbs * d * 2 ^ 53 < (Float.F64.toRat z).2 * 2 ^ (e + 1) * d * 2 ^ 53 := by
        have hp : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hp]
        have hlt_pow : d * (Float.F64.toRat z).2 * 2 ^ e ≤ d * 2 ^ e * (Float.F64.toRat z).2 * 2 ^ 53 := by
          have : d * (Float.F64.toRat z).2 * 2 ^ e = d * 2 ^ e * (Float.F64.toRat z).2 * 1 := by ac_rfl
          rw [this]; exact Nat.mul_le_mul_left _ (by decide)
        have heq1 : (Float.F64.toRat z).2 * (2 * 2 ^ e) * d * 2 ^ 53 =
            d * 2 ^ e * (Float.F64.toRat z).2 * 2 ^ 53 + d * 2 ^ e * (Float.F64.toRat z).2 * 2 ^ 53 := by
          have : 2 * 2 ^ e = 2 ^ e + 2 ^ e := by omega
          rw [this, Nat.mul_add, Nat.add_mul, Nat.add_mul]
          have : (Float.F64.toRat z).2 * 2 ^ e * d * 2 ^ 53 = d * 2 ^ e * (Float.F64.toRat z).2 * 2 ^ 53 := by ac_rfl
          rw [this]
        rw [heq1]; exact Nat.lt_of_le_of_lt h1 (Nat.add_lt_add_of_lt_of_le h2 hlt_pow)
      exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right h3)
    have hr32 := round_err_pow .f32 (Float.F64.toRat z).1 (Float.F64.toRat z).2
      (Float.F64.signbit z) (e + 1) hdz (by change e + 1 + 1 ≤ 255 - 127; omega) hcap_z
    have hcl := RationalRounding.convert_class .f64 .f32 (Fl.ofF64 z) hzn
    have hsign_eq : (FP.ofD z : F32).signbit = Float.F64.signbit z :=
      hcl.2.trans (Binary64Rounding.ofF64_signbit z)
    change (FP.ofD z : F32).isfinite = true ∧ _
    refine ⟨by rw [hz_eq]; exact hr32.1,
      fun hp => hsign_eq.trans (hraw.2.1 hp),
      fun hnn hs => hsign_eq.trans (hraw.2.2.1 hnn hs), ?_⟩
    rw [hz_eq]
    let y : F32 := Fl.roundRat (Float.F64.toRat z).1 (Float.F64.toRat z).2 (Float.F64.signbit z)
    -- Triangle inequality: `|y - n/d| ≤ |y - z| + |z - n/d| ≤ 2^(e+1)/2^24 + 2^e/2^53 ≤ 2^e/2^22`!
    have herr1 := hr32.2
    have herr2 := hraw.2.2.2
    have hdy := finite_den_pos y hr32.1
    have hident : (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * ((Float.F64.toRat z).2 : Int) =
        (y.toRat.1 * ((Float.F64.toRat z).2 : Int) - (Float.F64.toRat z).1 * (y.toRat.2 : Int)) * (d : Int) +
        ((Float.F64.toRat z).1 * (d : Int) - n * ((Float.F64.toRat z).2 : Int)) * (y.toRat.2 : Int) := by
      have h1 : (y.toRat.1 * ((Float.F64.toRat z).2 : Int)) * (d : Int) =
          (y.toRat.1 * (d : Int)) * ((Float.F64.toRat z).2 : Int) := by ac_rfl
      have h2 : ((Float.F64.toRat z).1 * (y.toRat.2 : Int)) * (d : Int) =
          ((Float.F64.toRat z).1 * (d : Int)) * (y.toRat.2 : Int) := by ac_rfl
      have h3 : (n * ((Float.F64.toRat z).2 : Int)) * (y.toRat.2 : Int) =
          (n * (y.toRat.2 : Int)) * ((Float.F64.toRat z).2 : Int) := by ac_rfl
      rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, h1, h2, h3]; omega
    have habs : Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * (Float.F64.toRat z).2 ≤
        Int.natAbs (y.toRat.1 * ((Float.F64.toRat z).2 : Int) - (Float.F64.toRat z).1 * (y.toRat.2 : Int)) * d +
        Int.natAbs ((Float.F64.toRat z).1 * (d : Int) - n * ((Float.F64.toRat z).2 : Int)) * y.toRat.2 := by
      have htri := Int.natAbs_add_le
        ((y.toRat.1 * ((Float.F64.toRat z).2 : Int) - (Float.F64.toRat z).1 * (y.toRat.2 : Int)) * (d : Int))
        (((Float.F64.toRat z).1 * (d : Int) - n * ((Float.F64.toRat z).2 : Int)) * (y.toRat.2 : Int))
      rw [← hident] at htri
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using htri
    have hscaled := Nat.mul_le_mul_right (2 ^ 53) habs
    rw [Nat.add_mul] at hscaled
    have ht1 : Int.natAbs (y.toRat.1 * ((Float.F64.toRat z).2 : Int) - (Float.F64.toRat z).1 * (y.toRat.2 : Int)) * d * 2 ^ 53 ≤
        (Float.F64.toRat z).2 * y.toRat.2 * 2 ^ (e + 1) * d * 2 ^ 29 := by
      have : Int.natAbs (y.toRat.1 * ((Float.F64.toRat z).2 : Int) - (Float.F64.toRat z).1 * (y.toRat.2 : Int)) * d * 2 ^ 53 =
          (Int.natAbs (y.toRat.1 * ((Float.F64.toRat z).2 : Int) - (Float.F64.toRat z).1 * (y.toRat.2 : Int)) * 2 ^ 24) * (d * 2 ^ 29) := by
        rw [show (2 ^ 53 : Nat) = 2 ^ 24 * 2 ^ 29 by decide]; ac_rfl
      rw [this]
      calc
        _ ≤ ((Float.F64.toRat z).2 * y.toRat.2 * 2 ^ (e + 1)) * (d * 2 ^ 29) :=
          Nat.mul_le_mul_right _ herr1
        _ = (Float.F64.toRat z).2 * y.toRat.2 * 2 ^ (e + 1) * d * 2 ^ 29 := by ac_rfl
    have ht2 : Int.natAbs ((Float.F64.toRat z).1 * (d : Int) - n * ((Float.F64.toRat z).2 : Int)) * y.toRat.2 * 2 ^ 53 ≤
        d * (Float.F64.toRat z).2 * 2 ^ e * y.toRat.2 := by
      have : Int.natAbs ((Float.F64.toRat z).1 * (d : Int) - n * ((Float.F64.toRat z).2 : Int)) * y.toRat.2 * 2 ^ 53 =
          (Int.natAbs ((Float.F64.toRat z).1 * (d : Int) - n * ((Float.F64.toRat z).2 : Int)) * 2 ^ 53) * y.toRat.2 := by ac_rfl
      rw [this]; exact Nat.mul_le_mul_right _ herr2
    have hcomb : Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * 2 ^ 22 * ((Float.F64.toRat z).2 * 2 ^ 31) ≤
        d * y.toRat.2 * 2 ^ e * ((Float.F64.toRat z).2 * 2 ^ 31) := by
      have hL : Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * 2 ^ 22 * ((Float.F64.toRat z).2 * 2 ^ 31) =
          Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * (Float.F64.toRat z).2 * 2 ^ 53 := by
        rw [show (2 ^ 53 : Nat) = 2 ^ 22 * 2 ^ 31 by decide]; ac_rfl
      have hR1 : (Float.F64.toRat z).2 * y.toRat.2 * 2 ^ (e + 1) * d * 2 ^ 29 =
          (d * y.toRat.2 * 2 ^ e * (Float.F64.toRat z).2) * 2 ^ 30 := by
        rw [Nat.pow_succ]
        calc
          (Float.F64.toRat z).2 * y.toRat.2 * (2 ^ e * 2) * d * 2 ^ 29 =
              (d * y.toRat.2 * 2 ^ e * (Float.F64.toRat z).2) * (2 * 2 ^ 29) := by ac_rfl
          _ = (d * y.toRat.2 * 2 ^ e * (Float.F64.toRat z).2) * 2 ^ 30 := by
            rw [show 2 * 2 ^ 29 = 2 ^ 30 by decide]
      have hR2 : d * (Float.F64.toRat z).2 * 2 ^ e * y.toRat.2 =
          (d * y.toRat.2 * 2 ^ e * (Float.F64.toRat z).2) * 1 := by ac_rfl
      have hR3 : d * y.toRat.2 * 2 ^ e * ((Float.F64.toRat z).2 * 2 ^ 31) =
          (d * y.toRat.2 * 2 ^ e * (Float.F64.toRat z).2) * 2 ^ 31 := by ac_rfl
      rw [hL, hR3]
      rw [hR1] at ht1; rw [hR2] at ht2
      have hsum : (d * y.toRat.2 * 2 ^ e * (Float.F64.toRat z).2) * 2 ^ 30 +
          (d * y.toRat.2 * 2 ^ e * (Float.F64.toRat z).2) * 1 ≤
          (d * y.toRat.2 * 2 ^ e * (Float.F64.toRat z).2) * 2 ^ 31 := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by decide)
      exact Nat.le_trans hscaled (Nat.le_trans (Nat.add_le_add ht1 ht2) hsum)
    exact Nat.le_of_mul_le_mul_right hcomb (Nat.mul_pos hdz (by decide))

private theorem fp_add_err (T : FTy) (hT : T ≠ .f16) (x y : FV T) (e : Nat)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (he : e ≤ 120)
    (hcap : (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int)).natAbs < x.toRat.2 * y.toRat.2 * 2 ^ e) :
    let r := FP.add x y
    r.isfinite = true ∧
    (0 < x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int) → r.signbit = false) ∧
    (0 ≤ x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int) →
      x.signbit = false → y.signbit = false → r.signbit = false) ∧
    Int.natAbs (r.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int) -
      (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int)) * (r.toRat.2 : Int)) * 2 ^ (T.fmt.sb - 1) ≤
      (x.toRat.2 * y.toRat.2) * r.toRat.2 * 2 ^ e := by
  have hwx := widen_exact T hT x hx
  have hwy := widen_exact T hT y hy
  have hdx := finite_den_pos x hx
  have hdy := finite_den_pos y hy
  have hdxD := Binary64Zeros.finite_denominator _ hwx.1
  have hdyD := Binary64Zeros.finite_denominator _ hwy.1
  have hraw_eq : Float.F64.add (FP.toD x) (FP.toD y) =
      Float.F64.roundRat (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int))
        (x.toRat.2 * y.toRat.2) (x.signbit && y.signbit) := by
    simp only [Float.F64.add, Binary64Zeros.finite_not_nan _ hwx.1, Binary64Zeros.finite_not_nan _ hwy.1,
      Binary64Zeros.finite_not_inf _ hwx.1, Binary64Zeros.finite_not_inf _ hwy.1,
      Bool.false_eq_true, ite_false, hwx.2.1, hwy.2.1]
    have hratio : ((Float.F64.toRat (FP.toD x)).1 * ((Float.F64.toRat (FP.toD y)).2 : Int) +
        (Float.F64.toRat (FP.toD y)).1 * ((Float.F64.toRat (FP.toD x)).2 : Int)) *
        ((x.toRat.2 * y.toRat.2 : Nat) : Int) =
        (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int)) *
        (((Float.F64.toRat (FP.toD x)).2 * (Float.F64.toRat (FP.toD y)).2 : Nat) : Int) := by
      simp only [Int.natCast_mul, Int.add_mul]
      have h1 : (Float.F64.toRat (FP.toD x)).1 * ((Float.F64.toRat (FP.toD y)).2 : Int) *
          ((x.toRat.2 : Int) * (y.toRat.2 : Int)) =
          ((Float.F64.toRat (FP.toD x)).1 * (x.toRat.2 : Int)) *
          ((y.toRat.2 : Int) * ((Float.F64.toRat (FP.toD y)).2 : Int)) := by ac_rfl
      have h2 : (Float.F64.toRat (FP.toD y)).1 * ((Float.F64.toRat (FP.toD x)).2 : Int) *
          ((x.toRat.2 : Int) * (y.toRat.2 : Int)) =
          ((Float.F64.toRat (FP.toD y)).1 * (y.toRat.2 : Int)) *
          ((x.toRat.2 : Int) * ((Float.F64.toRat (FP.toD x)).2 : Int)) := by ac_rfl
      rw [h1, h2, hwx.2.2.2, hwy.2.2.2]; congr 1 <;> ac_rfl
    have heq := RoundBound.ratios_round_equal (f := double) (x.signbit && y.signbit)
      (Nat.mul_pos hdxD hdyD) (Nat.mul_pos hdx hdy) hratio
    -- Convert `Fl.roundRat` equality to `Float.F64.roundRat` equality via `toF64`!
    by_cases hn0 : x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int) = 0
    · have hn0' : (Float.F64.toRat (FP.toD x)).1 * ((Float.F64.toRat (FP.toD y)).2 : Int) +
          (Float.F64.toRat (FP.toD y)).1 * ((Float.F64.toRat (FP.toD x)).2 : Int) = 0 := by
        rw [hn0, Int.zero_mul] at hratio
        rcases Int.mul_eq_zero.mp hratio with h | h
        · exact h
        · have := Nat.mul_pos hdx hdy; omega
      have hd1 : (Float.F64.toRat (FP.toD x)).2 * (Float.F64.toRat (FP.toD y)).2 ≠ 0 :=
        Nat.ne_of_gt (Nat.mul_pos hdxD hdyD)
      have hd2 : x.toRat.2 * y.toRat.2 ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hdx hdy)
      simp [Float.F64.roundRat, beq_iff_eq, hd1, hd2, hn0, hn0']
    · have hn0' : (Float.F64.toRat (FP.toD x)).1 * ((Float.F64.toRat (FP.toD y)).2 : Int) +
          (Float.F64.toRat (FP.toD y)).1 * ((Float.F64.toRat (FP.toD x)).2 : Int) ≠ 0 := by
        intro h; rw [h, Int.zero_mul] at hratio
        rcases Int.mul_eq_zero.mp hratio.symm with h' | h'
        · exact hn0 h'
        · have := Nat.mul_pos hdxD hdyD; omega
      -- Compare `floorLog2Rat`!
      have hna : ((Float.F64.toRat (FP.toD x)).1 * ((Float.F64.toRat (FP.toD y)).2 : Int) +
          (Float.F64.toRat (FP.toD y)).1 * ((Float.F64.toRat (FP.toD x)).2 : Int)).natAbs *
          (x.toRat.2 * y.toRat.2) =
          (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int)).natAbs *
          ((Float.F64.toRat (FP.toD x)).2 * (Float.F64.toRat (FP.toD y)).2) := by
        have h := congrArg Int.natAbs hratio
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
      have hfl_eq : Float.F64.floorLog2Rat
          ((Float.F64.toRat (FP.toD x)).1 * ((Float.F64.toRat (FP.toD y)).2 : Int) +
            (Float.F64.toRat (FP.toD y)).1 * ((Float.F64.toRat (FP.toD x)).2 : Int)).natAbs
          ((Float.F64.toRat (FP.toD x)).2 * (Float.F64.toRat (FP.toD y)).2) =
          Float.F64.floorLog2Rat
          (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int)).natAbs
          (x.toRat.2 * y.toRat.2) := by
        -- Prove via `floorLog2Rat_lt_iff` or `ofF64`!
        have hle1 : ∀ k : Int, Float.F64.floorLog2Rat
            ((Float.F64.toRat (FP.toD x)).1 * ((Float.F64.toRat (FP.toD y)).2 : Int) +
              (Float.F64.toRat (FP.toD y)).1 * ((Float.F64.toRat (FP.toD x)).2 : Int)).natAbs
            ((Float.F64.toRat (FP.toD x)).2 * (Float.F64.toRat (FP.toD y)).2) < k ↔
            Float.F64.floorLog2Rat
            (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int)).natAbs
            (x.toRat.2 * y.toRat.2) < k := fun k => by
          change Fl.floorLog2Rat _ _ < k ↔ Fl.floorLog2Rat _ _ < k
          rw [floorLog2Rat_lt_iff _ _ k (by omega) (Nat.mul_pos hdxD hdyD),
              floorLog2Rat_lt_iff _ _ k (by omega) (Nat.mul_pos hdx hdy)]
          split
          · constructor <;> intro h
            · have hm := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos hdx hdy)
              have hL : ((Float.F64.toRat (FP.toD x)).1 * ((Float.F64.toRat (FP.toD y)).2 : Int) +
                  (Float.F64.toRat (FP.toD y)).1 * ((Float.F64.toRat (FP.toD x)).2 : Int)).natAbs *
                  (x.toRat.2 * y.toRat.2) = _ := hna
              rw [hL] at hm
              have hR : ((Float.F64.toRat (FP.toD x)).2 * (Float.F64.toRat (FP.toD y)).2) * 2 ^ k.toNat *
                  (x.toRat.2 * y.toRat.2) = (x.toRat.2 * y.toRat.2 * 2 ^ k.toNat) *
                  ((Float.F64.toRat (FP.toD x)).2 * (Float.F64.toRat (FP.toD y)).2) := by ac_rfl
              rw [hR] at hm; exact Nat.lt_of_mul_lt_mul_right hm
            · have hm := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos hdxD hdyD)
              rw [← hna] at hm
              have hR : (x.toRat.2 * y.toRat.2) * 2 ^ k.toNat *
                  ((Float.F64.toRat (FP.toD x)).2 * (Float.F64.toRat (FP.toD y)).2) =
                  ((Float.F64.toRat (FP.toD x)).2 * (Float.F64.toRat (FP.toD y)).2 * 2 ^ k.toNat) *
                  (x.toRat.2 * y.toRat.2) := by ac_rfl
              rw [hR] at hm; exact Nat.lt_of_mul_lt_mul_right hm
          · constructor <;> intro h
            · have hm := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos hdx hdy)
              have hL : ((Float.F64.toRat (FP.toD x)).1 * ((Float.F64.toRat (FP.toD y)).2 : Int) +
                  (Float.F64.toRat (FP.toD y)).1 * ((Float.F64.toRat (FP.toD x)).2 : Int)).natAbs *
                  2 ^ (-k).toNat * (x.toRat.2 * y.toRat.2) =
                  (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int)).natAbs *
                  2 ^ (-k).toNat * ((Float.F64.toRat (FP.toD x)).2 * (Float.F64.toRat (FP.toD y)).2) := by
                calc
                  _ = (((Float.F64.toRat (FP.toD x)).1 * ((Float.F64.toRat (FP.toD y)).2 : Int) +
                      (Float.F64.toRat (FP.toD y)).1 * ((Float.F64.toRat (FP.toD x)).2 : Int)).natAbs *
                      (x.toRat.2 * y.toRat.2)) * 2 ^ (-k).toNat := by ac_rfl
                  _ = _ := by rw [hna]; ac_rfl
              rw [hL, Nat.mul_comm ((Float.F64.toRat (FP.toD x)).2 * (Float.F64.toRat (FP.toD y)).2)] at hm
              exact Nat.lt_of_mul_lt_mul_right hm
            · have hm := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos hdxD hdyD)
              have hL : (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int)).natAbs *
                  2 ^ (-k).toNat * ((Float.F64.toRat (FP.toD x)).2 * (Float.F64.toRat (FP.toD y)).2) =
                  ((Float.F64.toRat (FP.toD x)).1 * ((Float.F64.toRat (FP.toD y)).2 : Int) +
                  (Float.F64.toRat (FP.toD y)).1 * ((Float.F64.toRat (FP.toD x)).2 : Int)).natAbs *
                  2 ^ (-k).toNat * (x.toRat.2 * y.toRat.2) := by
                calc
                  _ = ((x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int)).natAbs *
                      ((Float.F64.toRat (FP.toD x)).2 * (Float.F64.toRat (FP.toD y)).2)) * 2 ^ (-k).toNat := by ac_rfl
                  _ = _ := by rw [← hna]; ac_rfl
              rw [hL, Nat.mul_comm (x.toRat.2 * y.toRat.2)] at hm
              exact Nat.lt_of_mul_lt_mul_right hm
        have h1 := iff_not (hle1 (Float.F64.floorLog2Rat (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int)).natAbs (x.toRat.2 * y.toRat.2)))
        have h2 := iff_not (hle1 (Float.F64.floorLog2Rat ((Float.F64.toRat (FP.toD x)).1 * ((Float.F64.toRat (FP.toD y)).2 : Int) +
          (Float.F64.toRat (FP.toD y)).1 * ((Float.F64.toRat (FP.toD x)).2 : Int)).natAbs
          ((Float.F64.toRat (FP.toD x)).2 * (Float.F64.toRat (FP.toD y)).2)))
        omega
      by_cases huf : Float.F64.floorLog2Rat (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int)).natAbs (x.toRat.2 * y.toRat.2) < -1075
      · have hd1 : (Float.F64.toRat (FP.toD x)).2 * (Float.F64.toRat (FP.toD y)).2 ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hdxD hdyD)
        have hd2 : x.toRat.2 * y.toRat.2 ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hdx hdy)
        have hsign_eq : decide ((Float.F64.toRat (FP.toD x)).1 * ((Float.F64.toRat (FP.toD y)).2 : Int) +
            (Float.F64.toRat (FP.toD y)).1 * ((Float.F64.toRat (FP.toD x)).2 : Int) < 0) =
            decide (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int) < 0) := by
          have hpos1 : 0 < ((x.toRat.2 * y.toRat.2 : Nat) : Int) := Int.natCast_pos.mpr (Nat.mul_pos hdx hdy)
          have hpos2 : 0 < (((Float.F64.toRat (FP.toD x)).2 * (Float.F64.toRat (FP.toD y)).2 : Nat) : Int) :=
            Int.natCast_pos.mpr (Nat.mul_pos hdxD hdyD)
          by_cases h : x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int) < 0
          · have hR : (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int)) *
                (((Float.F64.toRat (FP.toD x)).2 * (Float.F64.toRat (FP.toD y)).2 : Nat) : Int) < 0 :=
              Int.mul_neg_of_neg_of_pos h hpos2
            rw [← hratio] at hR
            have h' : (Float.F64.toRat (FP.toD x)).1 * ((Float.F64.toRat (FP.toD y)).2 : Int) +
                (Float.F64.toRat (FP.toD y)).1 * ((Float.F64.toRat (FP.toD x)).2 : Int) < 0 := by
              refine Classical.byContradiction (fun hge => ?_)
              exact absurd (Int.mul_nonneg (by omega : 0 ≤ (Float.F64.toRat (FP.toD x)).1 * ((Float.F64.toRat (FP.toD y)).2 : Int) +
                (Float.F64.toRat (FP.toD y)).1 * ((Float.F64.toRat (FP.toD x)).2 : Int)) (Int.le_of_lt hpos1)) (by omega)
            rw [decide_eq_true h, decide_eq_true h']
          · have hR : 0 ≤ (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int)) *
                (((Float.F64.toRat (FP.toD x)).2 * (Float.F64.toRat (FP.toD y)).2 : Nat) : Int) :=
              Int.mul_nonneg (by omega) (Int.le_of_lt hpos2)
            rw [← hratio] at hR
            have h' : ¬ (Float.F64.toRat (FP.toD x)).1 * ((Float.F64.toRat (FP.toD y)).2 : Int) +
                (Float.F64.toRat (FP.toD y)).1 * ((Float.F64.toRat (FP.toD x)).2 : Int) < 0 := by
              intro hlt; exact absurd (Int.mul_neg_of_neg_of_pos hlt hpos1) (by omega)
            rw [decide_eq_false h, decide_eq_false h']
        have hov2 : ¬ Float.F64.floorLog2Rat (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int)).natAbs
            (x.toRat.2 * y.toRat.2) ≥ 1024 := by omega
        simp only [Float.F64.roundRat, beq_iff_eq, hd1, hd2, hn0, hn0', hfl_eq, hov2, huf,
          ite_false, ite_true, hsign_eq]
      · have h1 := FloatOperations.ofF64_roundRat_above_underflow _ _ (x.signbit && y.signbit)
          (Nat.mul_pos hdxD hdyD) hn0' (by omega)
        have h2 := FloatOperations.ofF64_roundRat_above_underflow _ _ (x.signbit && y.signbit)
          (Nat.mul_pos hdx hdy) hn0 (by omega)
        have h3 := congrArg Fl.toF64 (h1.trans (heq.trans h2.symm))
        simpa only [toF64_ofF64] using h3
  have hres := ofD_roundRat_err T hT (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int))
    (x.toRat.2 * y.toRat.2) (x.signbit && y.signbit) e (Nat.mul_pos hdx hdy) he hcap
  change let r : FV T := FP.ofD (Float.F64.add (FP.toD x) (FP.toD y))
    r.isfinite = true ∧
    (0 < x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int) → r.signbit = false) ∧
    (0 ≤ x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int) →
      x.signbit = false → y.signbit = false → r.signbit = false) ∧
    Int.natAbs (r.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int) -
      (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int)) * (r.toRat.2 : Int)) * 2 ^ (T.fmt.sb - 1) ≤
      (x.toRat.2 * y.toRat.2) * r.toRat.2 * 2 ^ e
  dsimp only
  rw [hraw_eq]
  exact ⟨hres.1, hres.2.1, fun hnn hsx hsy => hres.2.2.1 hnn (by rw [hsx, hsy]; rfl), hres.2.2.2⟩

private theorem raw64_ratios_round_equal (s : Bool) {n m : Int} {d e : Nat}
    (hd : 0 < d) (he : 0 < e) (h : n * (e : Int) = m * (d : Int)) :
    Float.F64.roundRat n d s = Float.F64.roundRat m e s := by
  by_cases hn0 : n = 0
  · subst n
    have hm0 : m = 0 := by
      rw [Int.zero_mul] at h
      rcases Int.mul_eq_zero.mp h.symm with h' | h'
      · exact h'
      · omega
    subst m
    simp [Float.F64.roundRat, beq_iff_eq, Nat.ne_of_gt hd, Nat.ne_of_gt he]
  · have hm0 : m ≠ 0 := by
      intro h'; subst m; rw [Int.zero_mul] at h
      rcases Int.mul_eq_zero.mp h with h1 | h1
      · exact hn0 h1
      · omega
    have hna : n.natAbs * e = m.natAbs * d := by
      have := congrArg Int.natAbs h
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
    have hfl : Float.F64.floorLog2Rat n.natAbs d = Float.F64.floorLog2Rat m.natAbs e := by
      have hiff : ∀ k : Int, Float.F64.floorLog2Rat n.natAbs d < k ↔ Float.F64.floorLog2Rat m.natAbs e < k := fun k => by
        change Fl.floorLog2Rat n.natAbs d < k ↔ Fl.floorLog2Rat m.natAbs e < k
        rw [floorLog2Rat_lt_iff _ _ k (by omega) hd,
            floorLog2Rat_lt_iff _ _ k (by omega) he]
        split
        · constructor <;> intro hlt
          · have hm := Nat.mul_lt_mul_of_pos_right hlt he
            rw [hna, show d * 2 ^ k.toNat * e = e * 2 ^ k.toNat * d by ac_rfl] at hm
            exact Nat.lt_of_mul_lt_mul_right hm
          · have hm := Nat.mul_lt_mul_of_pos_right hlt hd
            rw [← hna, show e * 2 ^ k.toNat * d = d * 2 ^ k.toNat * e by ac_rfl] at hm
            exact Nat.lt_of_mul_lt_mul_right hm
        · constructor <;> intro hlt
          · have hm := Nat.mul_lt_mul_of_pos_right hlt he
            rw [show n.natAbs * 2 ^ (-k).toNat * e = (n.natAbs * e) * 2 ^ (-k).toNat by ac_rfl, hna,
                show m.natAbs * d * 2 ^ (-k).toNat = (m.natAbs * 2 ^ (-k).toNat) * d by ac_rfl,
                Nat.mul_comm d e] at hm
            exact Nat.lt_of_mul_lt_mul_right hm
          · have hm := Nat.mul_lt_mul_of_pos_right hlt hd
            rw [show m.natAbs * 2 ^ (-k).toNat * d = (m.natAbs * d) * 2 ^ (-k).toNat by ac_rfl, ← hna,
                show n.natAbs * e * 2 ^ (-k).toNat = (n.natAbs * 2 ^ (-k).toNat) * e by ac_rfl,
                Nat.mul_comm e d] at hm
            exact Nat.lt_of_mul_lt_mul_right hm
      have h1 := iff_not (hiff (Float.F64.floorLog2Rat m.natAbs e))
      have h2 := iff_not (hiff (Float.F64.floorLog2Rat n.natAbs d))
      omega
    by_cases huf : Float.F64.floorLog2Rat n.natAbs d < -1075
    · have hsign : decide (n < 0) = decide (m < 0) := by
        have hdI : 0 < (d : Int) := Int.natCast_pos.mpr hd
        have heI : 0 < (e : Int) := Int.natCast_pos.mpr he
        by_cases hlt : n < 0
        · have hlt' : m < 0 := by
            have := Int.mul_neg_of_neg_of_pos hlt heI
            rw [h] at this; refine Classical.byContradiction (fun hge => ?_)
            exact absurd (Int.mul_nonneg (by omega : 0 ≤ m) (Int.le_of_lt hdI)) (by omega)
          rw [decide_eq_true hlt, decide_eq_true hlt']
        · have hge' : ¬ m < 0 := by
            have := Int.mul_nonneg (by omega : 0 ≤ n) (Int.le_of_lt heI)
            rw [h] at this; intro hlt'; exact absurd (Int.mul_neg_of_neg_of_pos hlt' hdI) (by omega)
          rw [decide_eq_false hlt, decide_eq_false hge']
      have hov : ¬ Float.F64.floorLog2Rat n.natAbs d ≥ 1024 := by omega
      simp only [Float.F64.roundRat, beq_iff_eq, Nat.ne_of_gt hd, Nat.ne_of_gt he, hn0, hm0,
        ← hfl, hov, huf, ite_false, ite_true, hsign]
    · have h1 := FloatOperations.ofF64_roundRat_above_underflow n d s hd hn0 (by omega)
      have h2 := FloatOperations.ofF64_roundRat_above_underflow m e s he hm0 (by omega)
      have heq := RoundBound.ratios_round_equal (f := double) s hd he h
      have h3 := congrArg Fl.toF64 (h1.trans (heq.trans h2.symm))
      simpa only [toF64_ofF64] using h3

private theorem fp_sub_err (T : FTy) (hT : T ≠ .f16) (x y : FV T) (e : Nat)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (he : e ≤ 120)
    (hcap : (x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int)).natAbs < x.toRat.2 * y.toRat.2 * 2 ^ e) :
    let r := FP.sub x y
    r.isfinite = true ∧
    (0 < x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int) → r.signbit = false) ∧
    (0 ≤ x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int) →
      x.signbit = false → y.signbit = false → r.signbit = false) ∧
    Int.natAbs (r.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int) -
      (x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int)) * (r.toRat.2 : Int)) * 2 ^ (T.fmt.sb - 1) ≤
      (x.toRat.2 * y.toRat.2) * r.toRat.2 * 2 ^ e := by
  have hwx := widen_exact T hT x hx
  have hwy := widen_exact T hT y hy
  have hny := raw64_neg_props (FP.toD y) hwy.1
  have hdx := finite_den_pos x hx
  have hdy := finite_den_pos y hy
  have hdxD := Binary64Zeros.finite_denominator _ hwx.1
  have hdyD := Binary64Zeros.finite_denominator _ hwy.1
  have hraw_eq : Float.F64.sub (FP.toD x) (FP.toD y) =
      Float.F64.roundRat (x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int))
        (x.toRat.2 * y.toRat.2) (x.signbit && !y.signbit) := by
    simp only [Float.F64.sub, Float.F64.add, Binary64Zeros.finite_not_nan _ hwx.1,
      Binary64Zeros.finite_not_nan _ hwy.1, Binary64Zeros.finite_not_inf _ hwx.1,
      hny.2.1, hny.2.2.1, Bool.false_eq_true, ite_false, hwx.2.1, hny.2.2.2.1, hwy.2.1,
      hny.2.2.2.2.1, hny.2.2.2.2.2]
    apply raw64_ratios_round_equal (x.signbit && !y.signbit) (Nat.mul_pos hdxD hdyD) (Nat.mul_pos hdx hdy)
    simp only [Int.natCast_mul, Int.add_mul, Int.sub_mul, Int.neg_mul]
    have h1 : (Float.F64.toRat (FP.toD x)).1 * ((Float.F64.toRat (FP.toD y)).2 : Int) *
        ((x.toRat.2 : Int) * (y.toRat.2 : Int)) =
        ((Float.F64.toRat (FP.toD x)).1 * (x.toRat.2 : Int)) *
        ((y.toRat.2 : Int) * ((Float.F64.toRat (FP.toD y)).2 : Int)) := by ac_rfl
    have h2 : -((Float.F64.toRat (FP.toD y)).1 * ((Float.F64.toRat (FP.toD x)).2 : Int) *
        ((x.toRat.2 : Int) * (y.toRat.2 : Int))) =
        -(((Float.F64.toRat (FP.toD y)).1 * (y.toRat.2 : Int)) *
        ((x.toRat.2 : Int) * ((Float.F64.toRat (FP.toD x)).2 : Int))) := by congr 1; ac_rfl
    rw [h1, h2, hwx.2.2.2, hwy.2.2.2]
    have h3 : x.toRat.1 * ((Float.F64.toRat (FP.toD x)).2 : Int) * ((y.toRat.2 : Int) * ((Float.F64.toRat (FP.toD y)).2 : Int)) =
        x.toRat.1 * (y.toRat.2 : Int) * (((Float.F64.toRat (FP.toD x)).2 : Int) * ((Float.F64.toRat (FP.toD y)).2 : Int)) := by ac_rfl
    have h4 : y.toRat.1 * ((Float.F64.toRat (FP.toD y)).2 : Int) * ((x.toRat.2 : Int) * ((Float.F64.toRat (FP.toD x)).2 : Int)) =
        y.toRat.1 * (x.toRat.2 : Int) * (((Float.F64.toRat (FP.toD x)).2 : Int) * ((Float.F64.toRat (FP.toD y)).2 : Int)) := by ac_rfl
    rw [h3, h4, Int.sub_eq_add_neg]
  have hres := ofD_roundRat_err T hT (x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int))
    (x.toRat.2 * y.toRat.2) (x.signbit && !y.signbit) e (Nat.mul_pos hdx hdy) he hcap
  change let r : FV T := FP.ofD (Float.F64.sub (FP.toD x) (FP.toD y))
    r.isfinite = true ∧
    (0 < x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int) → r.signbit = false) ∧
    (0 ≤ x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int) →
      x.signbit = false → y.signbit = false → r.signbit = false) ∧
    Int.natAbs (r.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int) -
      (x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int)) * (r.toRat.2 : Int)) * 2 ^ (T.fmt.sb - 1) ≤
      (x.toRat.2 * y.toRat.2) * r.toRat.2 * 2 ^ e
  dsimp only
  rw [hraw_eq]
  exact ⟨hres.1, hres.2.1, fun hnn hsx _ => hres.2.2.1 hnn (by rw [hsx]; rfl), hres.2.2.2⟩

private theorem fp_mul_err (T : FTy) (hT : T ≠ .f16) (x y : FV T) (e : Nat)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (he : e ≤ 120)
    (hcap : (x.toRat.1 * y.toRat.1).natAbs < x.toRat.2 * y.toRat.2 * 2 ^ e) :
    let r := FP.mul x y
    r.isfinite = true ∧
    (0 < x.toRat.1 * y.toRat.1 → r.signbit = false) ∧
    (0 ≤ x.toRat.1 * y.toRat.1 → x.signbit = false → y.signbit = false → r.signbit = false) ∧
    Int.natAbs (r.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int) -
      (x.toRat.1 * y.toRat.1) * (r.toRat.2 : Int)) * 2 ^ (T.fmt.sb - 1) ≤
      (x.toRat.2 * y.toRat.2) * r.toRat.2 * 2 ^ e := by
  have hwx := widen_exact T hT x hx
  have hwy := widen_exact T hT y hy
  have hdx := finite_den_pos x hx
  have hdy := finite_den_pos y hy
  have hdxD := Binary64Zeros.finite_denominator _ hwx.1
  have hdyD := Binary64Zeros.finite_denominator _ hwy.1
  have hraw_eq : Float.F64.mul (FP.toD x) (FP.toD y) =
      Float.F64.roundRat (x.toRat.1 * y.toRat.1) (x.toRat.2 * y.toRat.2) (x.signbit != y.signbit) := by
    simp only [Float.F64.mul, Binary64Zeros.finite_not_nan _ hwx.1, Binary64Zeros.finite_not_nan _ hwy.1,
      Binary64Zeros.finite_not_inf _ hwx.1, Binary64Zeros.finite_not_inf _ hwy.1,
      Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false, hwx.2.1, hwy.2.1]
    apply raw64_ratios_round_equal (x.signbit != y.signbit) (Nat.mul_pos hdxD hdyD) (Nat.mul_pos hdx hdy)
    simp only [Int.natCast_mul]
    calc
      (Float.F64.toRat (FP.toD x)).1 * (Float.F64.toRat (FP.toD y)).1 * ((x.toRat.2 : Int) * (y.toRat.2 : Int)) =
          ((Float.F64.toRat (FP.toD x)).1 * (x.toRat.2 : Int)) *
          ((Float.F64.toRat (FP.toD y)).1 * (y.toRat.2 : Int)) := by ac_rfl
      _ = (x.toRat.1 * ((Float.F64.toRat (FP.toD x)).2 : Int)) *
          (y.toRat.1 * ((Float.F64.toRat (FP.toD y)).2 : Int)) := by rw [hwx.2.2.2, hwy.2.2.2]
      _ = x.toRat.1 * y.toRat.1 * (((Float.F64.toRat (FP.toD x)).2 : Int) * ((Float.F64.toRat (FP.toD y)).2 : Int)) := by ac_rfl
  have hres := ofD_roundRat_err T hT (x.toRat.1 * y.toRat.1) (x.toRat.2 * y.toRat.2)
    (x.signbit != y.signbit) e (Nat.mul_pos hdx hdy) he hcap
  change let r : FV T := FP.ofD (Float.F64.mul (FP.toD x) (FP.toD y))
    r.isfinite = true ∧
    (0 < x.toRat.1 * y.toRat.1 → r.signbit = false) ∧
    (0 ≤ x.toRat.1 * y.toRat.1 → x.signbit = false → y.signbit = false → r.signbit = false) ∧
    Int.natAbs (r.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int) -
      (x.toRat.1 * y.toRat.1) * (r.toRat.2 : Int)) * 2 ^ (T.fmt.sb - 1) ≤
      (x.toRat.2 * y.toRat.2) * r.toRat.2 * 2 ^ e
  dsimp only
  rw [hraw_eq]
  exact ⟨hres.1, hres.2.1, fun hnn hsx hsy => hres.2.2.1 hnn (by rw [hsx, hsy]; rfl), hres.2.2.2⟩

private theorem fp_div_pos_err (T : FTy) (hT : T ≠ .f16) (x y : FV T) (e : Nat)
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hy_pos : 0 < y.toRat.1) (he : e ≤ 120)
    (hcap : (x.toRat.1 * (y.toRat.2 : Int)).natAbs < x.toRat.2 * y.toRat.1.natAbs * 2 ^ e) :
    let r := FP.div x y
    r.isfinite = true ∧
    (0 < x.toRat.1 → r.signbit = false) ∧
    (0 ≤ x.toRat.1 → x.signbit = false → r.signbit = false) ∧
    Int.natAbs (r.toRat.1 * ((x.toRat.2 * y.toRat.1.natAbs : Nat) : Int) -
      (x.toRat.1 * (y.toRat.2 : Int)) * (r.toRat.2 : Int)) * 2 ^ (T.fmt.sb - 1) ≤
      (x.toRat.2 * y.toRat.1.natAbs) * r.toRat.2 * 2 ^ e := by
  have hwx := widen_exact T hT x hx
  have hwy := widen_exact T hT y hy
  have hdx := finite_den_pos x hx
  have hdy := finite_den_pos y hy
  have hdxD := Binary64Zeros.finite_denominator _ hwx.1
  have hdyD := Binary64Zeros.finite_denominator _ hwy.1
  have hys : y.signbit = false := by
    cases h : y.signbit
    · rfl
    · have := (finite_numerator_sign y hy).2 h; omega
  have hyD_pos : 0 < (Float.F64.toRat (FP.toD y)).1 := by
    have h1 := hwy.2.2.2
    have h2 : 0 < y.toRat.1 * ((Float.F64.toRat (FP.toD y)).2 : Int) := Int.mul_pos hy_pos (Int.natCast_pos.mpr hdyD)
    rw [← h1] at h2
    refine Classical.byContradiction (fun hle => ?_)
    exact absurd (Int.mul_nonpos_of_nonpos_of_nonneg (by omega : (Float.F64.toRat (FP.toD y)).1 ≤ 0) (Int.natCast_nonneg y.toRat.2)) (by omega)
  have hyz : y.iszero = false := by
    cases h : y.iszero
    · rfl
    · have := (finite_zero_iff y hy).mp h; omega
  have hyDz : Float.F64.iszero (FP.toD y) = false := hwy.2.2.1.trans hyz
  have hraw_eq : Float.F64.div (FP.toD x) (FP.toD y) =
      Float.F64.roundRat (x.toRat.1 * (y.toRat.2 : Int)) (x.toRat.2 * y.toRat.1.natAbs) x.signbit := by
    simp only [Float.F64.div, Binary64Zeros.finite_not_nan _ hwx.1, Binary64Zeros.finite_not_nan _ hwy.1,
      Binary64Zeros.finite_not_inf _ hwx.1, Binary64Zeros.finite_not_inf _ hwy.1,
      hyDz, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
      hwx.2.1, hwy.2.1, hys, Bool.bne_false]
    have hnotneg : ¬ (Float.F64.toRat (FP.toD y)).1 < 0 := by omega
    simp only [hnotneg, ite_false]
    apply raw64_ratios_round_equal x.signbit
      (Nat.mul_pos hdxD (by omega : 0 < (Float.F64.toRat (FP.toD y)).1.natAbs))
      (Nat.mul_pos hdx (by omega : 0 < y.toRat.1.natAbs))
    have hy_nat : ((y.toRat.1.natAbs : Nat) : Int) = y.toRat.1 := Int.natAbs_of_nonneg (by omega)
    have hyD_nat : (((Float.F64.toRat (FP.toD y)).1.natAbs : Nat) : Int) = (Float.F64.toRat (FP.toD y)).1 :=
      Int.natAbs_of_nonneg (by omega)
    simp only [Int.natCast_mul, hy_nat, hyD_nat]
    calc
      (Float.F64.toRat (FP.toD x)).1 * ((Float.F64.toRat (FP.toD y)).2 : Int) * ((x.toRat.2 : Int) * y.toRat.1) =
          ((Float.F64.toRat (FP.toD x)).1 * (x.toRat.2 : Int)) *
          (y.toRat.1 * ((Float.F64.toRat (FP.toD y)).2 : Int)) := by ac_rfl
      _ = (x.toRat.1 * ((Float.F64.toRat (FP.toD x)).2 : Int)) *
          ((Float.F64.toRat (FP.toD y)).1 * (y.toRat.2 : Int)) := by rw [hwx.2.2.2, ← hwy.2.2.2]
      _ = x.toRat.1 * (y.toRat.2 : Int) * (((Float.F64.toRat (FP.toD x)).2 : Int) * (Float.F64.toRat (FP.toD y)).1) := by ac_rfl
  have hres := ofD_roundRat_err T hT (x.toRat.1 * (y.toRat.2 : Int)) (x.toRat.2 * y.toRat.1.natAbs)
    x.signbit e (Nat.mul_pos hdx (by omega)) he hcap
  change let r : FV T := FP.ofD (Float.F64.div (FP.toD x) (FP.toD y))
    r.isfinite = true ∧
    (0 < x.toRat.1 → r.signbit = false) ∧
    (0 ≤ x.toRat.1 → x.signbit = false → r.signbit = false) ∧
    Int.natAbs (r.toRat.1 * ((x.toRat.2 * y.toRat.1.natAbs : Nat) : Int) -
      (x.toRat.1 * (y.toRat.2 : Int)) * (r.toRat.2 : Int)) * 2 ^ (T.fmt.sb - 1) ≤
      (x.toRat.2 * y.toRat.1.natAbs) * r.toRat.2 * 2 ^ e
  dsimp only
  rw [hraw_eq]
  refine ⟨hres.1,
    fun hxp => hres.2.1 (Int.mul_pos hxp (Int.natCast_pos.mpr hdy)),
    fun hxnn hsx => hres.2.2.1 (Int.mul_nonneg hxnn (Int.natCast_nonneg _)) hsx,
    hres.2.2.2⟩

private theorem fp_fma64_err (x y z : F64) (e : Nat)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : z.isfinite = true) (he : e ≤ 120)
    (hcap : (x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int) +
      z.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int)).natAbs < x.toRat.2 * y.toRat.2 * z.toRat.2 * 2 ^ e) :
    let r := FP.fma x y z
    r.isfinite = true ∧
    (0 < x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int) +
      z.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int) → r.signbit = false) ∧
    Int.natAbs (r.toRat.1 * ((x.toRat.2 * y.toRat.2 * z.toRat.2 : Nat) : Int) -
      (x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int) +
        z.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int)) * (r.toRat.2 : Int)) * 2 ^ 53 ≤
      (x.toRat.2 * y.toRat.2 * z.toRat.2) * r.toRat.2 * 2 ^ e := by
  have hwx := widen_exact .f64 (by decide) x hx
  have hwy := widen_exact .f64 (by decide) y hy
  have hwz := widen_exact .f64 (by decide) z hz
  have hdx := finite_den_pos x hx
  have hdy := finite_den_pos y hy
  have hdz := finite_den_pos z hz
  have htoR : ∀ w : F64, Float.F64.toRat (FP.toD w) = w.toRat := fun w => by
    rw [toD64, ← UnitValue.ofF64_toRat, Binary64Rounding.ofF64_toF64]; rfl
  have hraw : Float.F64.fma (FP.toD x) (FP.toD y) (FP.toD z) =
      Float.F64.roundRat (x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int) +
        z.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int))
        (x.toRat.2 * y.toRat.2 * z.toRat.2) ((x.signbit != y.signbit) && z.signbit) := by
    simp only [Float.F64.fma, Binary64Zeros.finite_not_nan _ hwx.1, Binary64Zeros.finite_not_nan _ hwy.1,
      Binary64Zeros.finite_not_nan _ hwz.1, Binary64Zeros.finite_not_inf _ hwx.1,
      Binary64Zeros.finite_not_inf _ hwy.1, Binary64Zeros.finite_not_inf _ hwz.1,
      Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
      htoR, hwx.2.1, hwy.2.1, hwz.2.1]
  have hres := raw64_round_err _ (x.toRat.2 * y.toRat.2 * z.toRat.2)
    ((x.signbit != y.signbit) && z.signbit) e (Nat.mul_pos (Nat.mul_pos hdx hdy) hdz) (by omega) hcap
  change let r : F64 := FP.ofD (Float.F64.fma (FP.toD x) (FP.toD y) (FP.toD z))
    r.isfinite = true ∧
    (0 < x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int) +
      z.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int) → r.signbit = false) ∧
    Int.natAbs (r.toRat.1 * ((x.toRat.2 * y.toRat.2 * z.toRat.2 : Nat) : Int) -
      (x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int) +
        z.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int)) * (r.toRat.2 : Int)) * 2 ^ 53 ≤
      (x.toRat.2 * y.toRat.2 * z.toRat.2) * r.toRat.2 * 2 ^ e
  dsimp only
  rw [hraw]
  refine ⟨(ofD64_isfinite _).trans hres.1,
    fun hp => (ofD64_signbit _).trans (hres.2.1 hp), ?_⟩
  rw [ofD64_toRat]
  exact hres.2.2.2

/-! ## Exact bounds for `Float.F64.sqrt` and `FP.sqrtLlvm` -/

private theorem sqrtFloor_invariant (n d : Nat) :
    ∀ fuel lo hi, lo < hi → hi - lo ≤ 2 ^ fuel →
      lo * lo * d ≤ n → n < hi * hi * d →
      let q := sqrtFloorConst n d fuel lo hi
      q * q * d ≤ n ∧ n < (q + 1) * (q + 1) * d := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hlt hle hlo hhi
    have heq : hi = lo + 1 := by omega
    subst heq; unfoldSqrtFloor; exact ⟨hlo, hhi⟩
  | succ fuel ih =>
    intro lo hi hlt hle hlo hhi
    unfoldSqrtFloor
    by_cases h1 : hi ≤ lo + 1
    · have heq : hi = lo + 1 := by omega
      subst heq; simp only [Nat.le_refl, ite_true]; exact ⟨hlo, hhi⟩
    · simp only [h1, ite_false]
      let mid := (lo + hi) / 2
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
      by_cases hm : mid * mid * d ≤ n
      · simp only [mid, hm, ite_true]
        exact ih mid hi (by omega) (by omega) hm hhi
      · simp only [mid, hm, ite_false]
        exact ih lo mid (by omega) (by omega) hlo (by omega)

private theorem raw64_exp_bounds (x : Float.F64) (hf : Float.F64.isfinite x = true)
    (hz : Float.F64.iszero x = false) :
    -1074 ≤ Float.F64.floorLog2Rat (Float.F64.toRat x).1.natAbs (Float.F64.toRat x).2 ∧
    Float.F64.floorLog2Rat (Float.F64.toRat x).1.natAbs (Float.F64.toRat x).2 ≤ 1023 := by
  have hd := Binary64Zeros.finite_denominator x hf
  have hne : (Float.F64.toRat x).1 ≠ 0 := by
    intro h; rw [(raw64_finite_zero_iff x hf).mpr h] at hz; exact bool_true_ne_false hz
  have hna : 0 < (Float.F64.toRat x).1.natAbs := by omega
  have hfl := (Binary64Rounding.ofF64_isfinite x).trans hf
  have hbits : (Fl.ofF64 x).toBits = Float.F64.toBits x := Nat.mod_eq_of_lt x.isLt
  have hlt1024 : (Float.F64.toRat x).1.natAbs < (Float.F64.toRat x).2 * 2 ^ 1024 := by
    rw [← UnitValue.ofF64_toRat]
    unfold Fl.toRat; simp only [hfl, Bool.not_true, Bool.false_eq_true, ite_false]
    have he_lt : (Fl.ofF64 x).expField < 2047 := by
      unfold Fl.isfinite at hfl; have hlt : (Fl.ofF64 x).expField < 2048 := Nat.mod_lt _ (by decide)
      change ((Fl.ofF64 x).expField != 2047) = true at hfl; simp only [bne_iff_ne] at hfl; omega
    have hfr_lt : (Fl.ofF64 x).frac < 2 ^ 52 := Nat.mod_lt _ (by decide)
    by_cases he0 : (Fl.ofF64 x).expField = 0
    · simp only [he0, beq_self_eq_true, ite_true, Nat.add_zero,
        show ¬ (1 - (double.bias : Int) - double.sb ≥ 0) by decide, ite_false]
      have habs : (if (Fl.ofF64 x).signbit then -((Fl.ofF64 x).frac : Int) else ((Fl.ofF64 x).frac : Int)).natAbs =
          (Fl.ofF64 x).frac := by cases (Fl.ofF64 x).signbit <;> simp
      rw [habs]
      have h1 : (Fl.ofF64 x).frac < 2 ^ 1024 :=
        Nat.lt_of_lt_of_le hfr_lt (Nat.pow_le_pow_right (by decide) (by decide))
      exact Nat.lt_of_lt_of_le h1 (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    · have hne0 : ((Fl.ofF64 x).expField == 0) = false := beq_eq_false_iff_ne.mpr he0
      simp only [hne0, Bool.false_eq_true, ite_false]
      by_cases hp : ((Fl.ofF64 x).expField : Int) - double.bias - double.sb ≥ 0
      · simp only [hp, ite_true]
        have hsig : (Fl.ofF64 x).frac + 2 ^ 52 < 2 ^ 53 := by omega
        have he : (((Fl.ofF64 x).expField : Int) - double.bias - double.sb).toNat ≤ 971 := by
          change (((Fl.ofF64 x).expField : Int) - 1023 - 52).toNat ≤ 971; omega
        have habs : (if (Fl.ofF64 x).signbit then -(((Fl.ofF64 x).frac + 2 ^ double.sb : Nat) : Int)
            else (((Fl.ofF64 x).frac + 2 ^ double.sb : Nat) : Int)).natAbs = (Fl.ofF64 x).frac + 2 ^ double.sb := by
          cases (Fl.ofF64 x).signbit <;> simp only [Bool.false_eq_true, ite_false, ite_true, Int.natAbs_neg, Int.natAbs_natCast]
        rw [Int.natAbs_mul, Int.natAbs_natCast, habs, Nat.one_mul]
        calc
          _ < 2 ^ 53 * 2 ^ (((Fl.ofF64 x).expField : Int) - double.bias - double.sb).toNat :=
            Nat.mul_lt_mul_of_pos_right hsig (Nat.two_pow_pos _)
          _ ≤ 2 ^ 53 * 2 ^ 971 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)
          _ = 2 ^ 1024 := by rw [← Nat.pow_add]
      · simp only [hp, ite_false]
        have habs : (if (Fl.ofF64 x).signbit then -(((Fl.ofF64 x).frac + 2 ^ double.sb : Nat) : Int)
            else (((Fl.ofF64 x).frac + 2 ^ double.sb : Nat) : Int)).natAbs = (Fl.ofF64 x).frac + 2 ^ double.sb := by
          cases (Fl.ofF64 x).signbit <;> simp only [Bool.false_eq_true, ite_false, ite_true, Int.natAbs_neg, Int.natAbs_natCast]
        rw [habs]
        have h1 : (Fl.ofF64 x).frac + 2 ^ double.sb < 2 ^ 1024 := by
          have : (Fl.ofF64 x).frac + 2 ^ 52 < 2 ^ 53 := by omega
          exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by decide))
        exact Nat.lt_of_lt_of_le h1 (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have hge_min : (Float.F64.toRat x).2 ≤ (Float.F64.toRat x).1.natAbs * 2 ^ 1074 := by
    have hd_le : (Float.F64.toRat x).2 ≤ 2 ^ 1074 := by
      rw [← UnitValue.ofF64_toRat]
      unfold Fl.toRat; simp only [hfl, Bool.not_true, Bool.false_eq_true, ite_false]
      by_cases he0 : (Fl.ofF64 x).expField = 0
      · simp only [he0, beq_self_eq_true, ite_true,
          show ¬ (1 - (double.bias : Int) - double.sb ≥ 0) by decide, ite_false]
        exact Nat.le_refl _
      · have hne0 : ((Fl.ofF64 x).expField == 0) = false := beq_eq_false_iff_ne.mpr he0
        simp only [hne0, Bool.false_eq_true, ite_false]
        by_cases hp : ((Fl.ofF64 x).expField : Int) - double.bias - double.sb ≥ 0
        · simp only [hp, ite_true]; exact Nat.one_le_two_pow
        · simp only [hp, ite_false]
          have : (-(((Fl.ofF64 x).expField : Int) - double.bias - double.sb)).toNat ≤ 1074 := by
            change (-(((Fl.ofF64 x).expField : Int) - 1023 - 52)).toNat ≤ 1074; omega
          exact Nat.pow_le_pow_right (by decide) this
    calc
      (Float.F64.toRat x).2 ≤ 2 ^ 1074 := hd_le
      _ = 1 * 2 ^ 1074 := (Nat.one_mul _).symm
      _ ≤ (Float.F64.toRat x).1.natAbs * 2 ^ 1074 := Nat.mul_le_mul_right _ hna
  constructor
  · change -1074 ≤ Fl.floorLog2Rat (Float.F64.toRat x).1.natAbs (Float.F64.toRat x).2
    refine Classical.byContradiction (fun hlt => ?_)
    have h1 := (floorLog2Rat_lt_iff (Float.F64.toRat x).1.natAbs (Float.F64.toRat x).2 (-1074) hna hd).mp (by omega)
    simp only [show ¬ (-1074 : Int) ≥ 0 by decide, ite_false, show (-(-1074 : Int)).toNat = 1074 by decide] at h1
    omega
  · change Fl.floorLog2Rat (Float.F64.toRat x).1.natAbs (Float.F64.toRat x).2 ≤ 1023
    have h1 := (floorLog2Rat_lt_iff (Float.F64.toRat x).1.natAbs (Float.F64.toRat x).2 1024 hna hd).mpr (by
      simp only [show (1024 : Int) ≥ 0 by decide, ite_true, show (1024 : Int).toNat = 1024 by decide]; exact hlt1024)
    omega

private theorem normal_ofBits_pos_decode (f : Fmt) (e frac : Nat)
    (hfr : frac < 2 ^ f.sb) (hepos : 0 < e) (he : e < f.emax) :
    (Fl.ofBits (e * 2 ^ f.sb + frac) : Fl f).isfinite = true ∧
    (Fl.ofBits (e * 2 ^ f.sb + frac) : Fl f).signbit = false ∧
    (Fl.ofBits (e * 2 ^ f.sb + frac) : Fl f).toRat =
      DecodedPacking.dyadicPair false (2 ^ f.sb + frac) ((e : Int) - (f.bias : Int) - (f.sb : Int)) := by
  have hdec := DecodedPacking.normal_bits_decode (f := f) false (2 ^ f.sb + frac) e
    (Nat.le_add_right _ _)
    (by rw [Nat.pow_succ, Nat.mul_two]; exact Nat.add_lt_add_left hfr _)
    hepos he
  dsimp only at hdec
  rw [show (if false then 2 ^ (f.eb + f.sb) else 0) = 0 from rfl, Nat.zero_add, Nat.add_sub_cancel_left] at hdec
  exact hdec

private theorem sqrt64_pos_bounds (x : Float.F64) (hf : Float.F64.isfinite x = true)
    (hs : Float.F64.signbit x = false) (hz : Float.F64.iszero x = false) :
    let e := Float.F64.floorLog2Rat (Float.F64.toRat x).1.natAbs (Float.F64.toRat x).2
    let r := FP.sqrt64 x
    Float.F64.isfinite r = true ∧ Float.F64.signbit r = false ∧ Float.F64.iszero r = false ∧
    (0 ≤ e →
      ((2 ^ (e / 2).toNat : Nat) : Int) * ((Float.F64.toRat r).2 : Int) ≤ (Float.F64.toRat r).1 ∧
      (Float.F64.toRat r).1 ≤ ((2 ^ ((e / 2).toNat + 1) : Nat) : Int) * ((Float.F64.toRat r).2 : Int)) ∧
    (e < 0 →
      (Float.F64.toRat r).1 ≤ ((Float.F64.toRat r).2 : Int)) := by
  dsimp only
  let e := Float.F64.floorLog2Rat (Float.F64.toRat x).1.natAbs (Float.F64.toRat x).2
  let r := FP.sqrt64 x
  change Float.F64.isfinite r = true ∧ Float.F64.signbit r = false ∧ Float.F64.iszero r = false ∧
    (0 ≤ e →
      ((2 ^ (e / 2).toNat : Nat) : Int) * ((Float.F64.toRat r).2 : Int) ≤ (Float.F64.toRat r).1 ∧
      (Float.F64.toRat r).1 ≤ ((2 ^ ((e / 2).toNat + 1) : Nat) : Int) * ((Float.F64.toRat r).2 : Int)) ∧
    (e < 0 →
      (Float.F64.toRat r).1 ≤ ((Float.F64.toRat r).2 : Int))
  have hd := Binary64Zeros.finite_denominator x hf
  have hne : (Float.F64.toRat x).1 ≠ 0 := by
    intro h; rw [(raw64_finite_zero_iff x hf).mpr h] at hz; exact bool_true_ne_false hz
  have hna : 0 < (Float.F64.toRat x).1.natAbs := by omega
  have hnot_lt0 : Float.F64.lt x (Float.F64.zero false) = false := by
    simp only [Float.F64.lt, Binary64Zeros.finite_not_nan x hf,
      show Float.F64.isnan (Float.F64.zero false) = false by decide,
      show Float.F64.iszero (Float.F64.zero false) = true by decide,
      show Float.F64.signbit (Float.F64.zero false) = false by decide,
      hs, hz, Bool.false_or, Bool.and_true, Bool.false_and, Bool.false_eq_true, ite_false, bne_self_eq_false]
    exact decide_eq_false (by change ¬ Float.F64.toBits x < 0; omega)
  let a := Float.F64.toRat x
  let k := e / 2 - 52
  let twiceK := 2 * k
  let scaled := if twiceK ≥ 0 then (a.1.natAbs, a.2 * 2 ^ twiceK.toNat)
                else (a.1.natAbs * 2 ^ (-twiceK).toNat, a.2)
  have hsqrt_eq : r =
      let q := sqrtFloorConst scaled.1 scaled.2 54 0 (2 ^ 53 + 1)
      let midpointSquare := (2 * q + 1) * (2 * q + 1) * scaled.2
      let target := 4 * scaled.1
      let rounded := if target > midpointSquare || (target == midpointSquare && q % 2 == 1) then q + 1 else q
      Float.F64.packRounded false rounded k := by
    dsimp only [r]
    unfold FP.sqrt64 Float.F64.sqrt
    simp only [hnot_lt0, Binary64Zeros.finite_not_nan x hf, Binary64Zeros.finite_not_inf x hf,
      hz, Bool.false_or, Bool.false_eq_true, ite_false]
    rfl
  have he_bounds := raw64_exp_bounds x hf hz
  have he_lo : -1074 ≤ e := he_bounds.1
  have he_hi : e ≤ 1023 := he_bounds.2
  -- Show `2^104 * scaled.2 ≤ scaled.1 < 2^106 * scaled.2`!
  have hsc_bounds : 2 ^ 104 * scaled.2 ≤ scaled.1 ∧ scaled.1 < 2 ^ 106 * scaled.2 := by
    have hfl_e : Fl.floorLog2Rat a.1.natAbs a.2 = e := rfl
    have hge_e : ¬ Fl.floorLog2Rat a.1.natAbs a.2 < e := by rw [hfl_e]; omega
    have hlt_e1 : Fl.floorLog2Rat a.1.natAbs a.2 < e + 1 := by rw [hfl_e]; omega
    have hlow := (iff_not (floorLog2Rat_lt_iff a.1.natAbs a.2 e hna hd)).mp hge_e
    have hhigh := (floorLog2Rat_lt_iff a.1.natAbs a.2 (e + 1) hna hd).mp hlt_e1
    -- Note `2 * (e / 2) ≤ e ≤ 2 * (e / 2) + 1`, so `twiceK + 104 ≤ e ≤ twiceK + 105`!
    have hdiv2 : 2 * (e / 2) ≤ e ∧ e ≤ 2 * (e / 2) + 1 := by omega
    dsimp only [scaled]
    split
    · rename_i h2k
      have he_nn : e ≥ 0 := by omega
      have he1_nn : e + 1 ≥ 0 := by omega
      simp only [he_nn, ite_true] at hlow
      simp only [he1_nn, ite_true] at hhigh
      dsimp only
      have hp1 : 104 + twiceK.toNat ≤ e.toNat := by omega
      have hp2 : (e + 1).toNat ≤ 106 + twiceK.toNat := by omega
      constructor
      · calc
          2 ^ 104 * (a.2 * 2 ^ twiceK.toNat) = a.2 * 2 ^ (104 + twiceK.toNat) := by rw [Nat.pow_add]; ac_rfl
          _ ≤ a.2 * 2 ^ e.toNat := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hp1)
          _ ≤ a.1.natAbs := by omega
      · calc
          a.1.natAbs < a.2 * 2 ^ (e + 1).toNat := hhigh
          _ ≤ a.2 * 2 ^ (106 + twiceK.toNat) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hp2)
          _ = 2 ^ 106 * (a.2 * 2 ^ twiceK.toNat) := by rw [Nat.pow_add]; ac_rfl
    · rename_i h2k
      dsimp only
      by_cases he_nn : e ≥ 0
      · have he1_nn : e + 1 ≥ 0 := by omega
        simp only [he_nn, ite_true] at hlow
        simp only [he1_nn, ite_true] at hhigh
        have hp1 : 104 ≤ e.toNat + (-twiceK).toNat := by omega
        have hp2 : (e + 1).toNat + (-twiceK).toNat ≤ 106 := by omega
        constructor
        · calc
            2 ^ 104 * a.2 ≤ 2 ^ (e.toNat + (-twiceK).toNat) * a.2 :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hp1)
            _ = (a.2 * 2 ^ e.toNat) * 2 ^ (-twiceK).toNat := by rw [Nat.pow_add]; ac_rfl
            _ ≤ a.1.natAbs * 2 ^ (-twiceK).toNat := Nat.mul_le_mul_right _ (by omega)
        · calc
            a.1.natAbs * 2 ^ (-twiceK).toNat < (a.2 * 2 ^ (e + 1).toNat) * 2 ^ (-twiceK).toNat :=
              Nat.mul_lt_mul_of_pos_right hhigh (Nat.two_pow_pos _)
            _ = 2 ^ ((e + 1).toNat + (-twiceK).toNat) * a.2 := by rw [Nat.pow_add]; ac_rfl
            _ ≤ 2 ^ 106 * a.2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hp2)
      · -- `e < 0`, so `(-twiceK).toNat ≥ 105`
        simp only [he_nn, ite_false] at hlow
        have hp1 : 104 + (-e).toNat ≤ (-twiceK).toNat := by omega
        constructor
        · calc
            2 ^ 104 * a.2 ≤ 2 ^ 104 * (a.1.natAbs * 2 ^ (-e).toNat) := Nat.mul_le_mul_left _ (by omega)
            _ = a.1.natAbs * 2 ^ (104 + (-e).toNat) := by rw [Nat.pow_add]; ac_rfl
            _ ≤ a.1.natAbs * 2 ^ (-twiceK).toNat := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hp1)
        · by_cases he1_nn : e + 1 ≥ 0
          · -- `e = -1`!
            have he_eq : e = -1 := by omega
            simp only [he1_nn, ite_true] at hhigh
            have htw : (-twiceK).toNat = 106 := by omega
            have h0 : (e + 1).toNat = 0 := by omega
            rw [h0, Nat.pow_zero, Nat.mul_one] at hhigh
            rw [htw, Nat.mul_comm (2 ^ 106)]; exact Nat.mul_lt_mul_of_pos_right hhigh (Nat.two_pow_pos 106)
          · simp only [he1_nn, ite_false] at hhigh
            have hp2 : (-twiceK).toNat ≤ 106 + (-(e + 1)).toNat := by omega
            calc
              a.1.natAbs * 2 ^ (-twiceK).toNat ≤ a.1.natAbs * 2 ^ (106 + (-(e + 1)).toNat) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hp2)
              _ = 2 ^ 106 * (a.1.natAbs * 2 ^ (-(e + 1)).toNat) := by rw [Nat.pow_add]; ac_rfl
              _ < 2 ^ 106 * a.2 := Nat.mul_lt_mul_of_pos_left hhigh (Nat.two_pow_pos 106)
  have hsc_d : 0 < scaled.2 := by
    dsimp only [scaled]; split
    · exact Nat.mul_pos hd (Nat.two_pow_pos _)
    · exact hd
  let q := sqrtFloorConst scaled.1 scaled.2 54 0 (2 ^ 53 + 1)
  have hpow104 : 2 ^ 52 * 2 ^ 52 = 2 ^ 104 := (Nat.pow_add 2 52 52).symm
  have hpow106 : 2 ^ 53 * 2 ^ 53 = 2 ^ 106 := (Nat.pow_add 2 53 53).symm
  have hinv := sqrtFloor_invariant scaled.1 scaled.2 54 0 (2 ^ 53 + 1) (by decide) (by decide) (by omega) (by
    have h1 : 2 ^ 106 < (2 ^ 53 + 1) * (2 ^ 53 + 1) := by
      rw [← hpow106]
      exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_succ_self _) (Nat.lt_succ_self _)
    exact Nat.lt_trans hsc_bounds.2 (Nat.mul_lt_mul_of_pos_right h1 hsc_d))
  change q * q * scaled.2 ≤ scaled.1 ∧ scaled.1 < (q + 1) * (q + 1) * scaled.2 at hinv
  have hq_lo : 2 ^ 52 ≤ q := by
    refine Classical.byContradiction (fun hlt => ?_)
    have hq1 : q + 1 ≤ 2 ^ 52 := by omega
    have hsq : (q + 1) * (q + 1) ≤ 2 ^ 104 := by
      rw [← hpow104]; exact Nat.mul_le_mul hq1 hq1
    have hmul := Nat.mul_le_mul_right scaled.2 hsq
    omega
  have hq_hi : q < 2 ^ 53 := by
    refine Classical.byContradiction (fun hge => ?_)
    have hsq : 2 ^ 106 ≤ q * q := by
      rw [← hpow106]; exact Nat.mul_le_mul (by omega : 2 ^ 53 ≤ q) (by omega : 2 ^ 53 ≤ q)
    have hmul := Nat.mul_le_mul_right scaled.2 hsq
    omega
  let midpointSquare := (2 * q + 1) * (2 * q + 1) * scaled.2
  let target := 4 * scaled.1
  let rounded := if target > midpointSquare || (target == midpointSquare && q % 2 == 1) then q + 1 else q
  have hro_lo : 2 ^ 52 ≤ rounded := by dsimp only [rounded]; split <;> omega
  have hro_hi : rounded ≤ 2 ^ 53 := by dsimp only [rounded]; split <;> omega
  -- Decode `Float.F64.packRounded false rounded k` cleanly via `Binary64Rounding` + `DecodedPacking.packRounded_value`!
  have hfin : Float.F64.isfinite r = true := by
    rw [hsqrt_eq]
    exact Binary64Rounding.packRounded_finite false rounded k hro_hi (by omega) (by omega)
  have hsign : Float.F64.signbit r = false := by
    rw [hsqrt_eq]
    exact (Binary64Rounding.packRounded_class false rounded k hro_hi (by omega)).2
  have hval : (Float.F64.toRat r).1 * ((2 ^ (-k).toNat : Nat) : Int) =
      (rounded : Int) * ((2 ^ k.toNat : Nat) : Int) * ((Float.F64.toRat r).2 : Int) := by
    have hpk := DecodedPacking.packRounded_value (f := FTy.f64.fmt) false rounded k hro_hi
      (by change 1 - 1023 - 52 ≤ k; omega) (by change k + 1 + 1023 + 52 < 2047; omega)
      (Or.inl (by change 2 ^ 52 ≤ rounded; exact hro_lo))
    dsimp only at hpk
    rw [← Binary64Rounding.ofF64_packRounded, ← hsqrt_eq] at hpk
    have htr : (Fl.ofF64 r : FV .f64).toRat = Float.F64.toRat r := UnitValue.ofF64_toRat r
    have hpk' : (Fl.ofF64 r : FV .f64).toRat.1 * ((2 ^ (-k).toNat : Nat) : Int) =
        DecodedPacking.signedMantissa false rounded * ((2 ^ k.toNat : Nat) : Int) * ((Fl.ofF64 r : FV .f64).toRat.2 : Int) := hpk
    rw [htr] at hpk'
    simpa only [DecodedPacking.signedMantissa, Bool.false_eq_true, ite_false] using hpk'
  have hpos_den : (0 : Int) < ((2 ^ (-k).toNat : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have hdr := Binary64Zeros.finite_denominator r hfin
  have hzero : Float.F64.iszero r = false := by
    cases hz_r : Float.F64.iszero r
    · rfl
    · have h0 := (raw64_finite_zero_iff r hfin).mp hz_r
      rw [h0, Int.zero_mul] at hval
      have hpos_rhs : (0 : Int) < (rounded : Int) * ((2 ^ k.toNat : Nat) : Int) * ((Float.F64.toRat r).2 : Int) :=
        Int.mul_pos (Int.mul_pos (Int.natCast_pos.mpr (by omega)) (Int.natCast_pos.mpr (Nat.two_pow_pos _)))
          (Int.natCast_pos.mpr hdr)
      omega
  refine ⟨hfin, hsign, hzero, ?_, ?_⟩
  · intro he_nn
    have hexp_eq : (e / 2).toNat + (-k).toNat = 52 + k.toNat := by dsimp only [k]; omega
    constructor
    · apply Int.le_of_mul_le_mul_right _ hpos_den
      calc
        ((2 ^ (e / 2).toNat : Nat) : Int) * ((Float.F64.toRat r).2 : Int) * ((2 ^ (-k).toNat : Nat) : Int) =
            ((2 ^ ((e / 2).toNat + (-k).toNat) : Nat) : Int) * ((Float.F64.toRat r).2 : Int) := by
          rw [Nat.pow_add, Int.natCast_mul]; ac_rfl
        _ = ((2 ^ 52 : Nat) : Int) * ((2 ^ k.toNat : Nat) : Int) * ((Float.F64.toRat r).2 : Int) := by
          rw [hexp_eq, Nat.pow_add, Int.natCast_mul]
        _ ≤ (rounded : Int) * ((2 ^ k.toNat : Nat) : Int) * ((Float.F64.toRat r).2 : Int) :=
          Int.mul_le_mul_of_nonneg_right
            (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hro_lo) (Int.natCast_nonneg _))
            (Int.natCast_nonneg _)
        _ = (Float.F64.toRat r).1 * ((2 ^ (-k).toNat : Nat) : Int) := hval.symm
    · apply Int.le_of_mul_le_mul_right _ hpos_den
      have hexp_eq1 : (e / 2).toNat + 1 + (-k).toNat = 53 + k.toNat := by omega
      calc
        (Float.F64.toRat r).1 * ((2 ^ (-k).toNat : Nat) : Int) =
            (rounded : Int) * ((2 ^ k.toNat : Nat) : Int) * ((Float.F64.toRat r).2 : Int) := hval
        _ ≤ ((2 ^ 53 : Nat) : Int) * ((2 ^ k.toNat : Nat) : Int) * ((Float.F64.toRat r).2 : Int) :=
          Int.mul_le_mul_of_nonneg_right
            (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hro_hi) (Int.natCast_nonneg _))
            (Int.natCast_nonneg _)
        _ = ((2 ^ ((e / 2).toNat + 1 + (-k).toNat) : Nat) : Int) * ((Float.F64.toRat r).2 : Int) := by
          rw [hexp_eq1, Nat.pow_add, Int.natCast_mul]
        _ = ((2 ^ ((e / 2).toNat + 1) : Nat) : Int) * ((Float.F64.toRat r).2 : Int) * ((2 ^ (-k).toNat : Nat) : Int) := by
          rw [Nat.pow_add, Int.natCast_mul]; ac_rfl
  · intro he_neg
    have hk_to0 : k.toNat = 0 := by dsimp only [k]; omega
    have hnk_ge53 : 53 ≤ (-k).toNat := by dsimp only [k]; omega
    apply Int.le_of_mul_le_mul_right _ hpos_den
    calc
      (Float.F64.toRat r).1 * ((2 ^ (-k).toNat : Nat) : Int) =
          (rounded : Int) * ((2 ^ k.toNat : Nat) : Int) * ((Float.F64.toRat r).2 : Int) := hval
      _ = (rounded : Int) * ((Float.F64.toRat r).2 : Int) := by rw [hk_to0, Nat.pow_zero, natCast_1, Int.mul_one]
      _ ≤ ((2 ^ (-k).toNat : Nat) : Int) * ((Float.F64.toRat r).2 : Int) :=
        Int.mul_le_mul_of_nonneg_right
          (Int.ofNat_le.mpr (Nat.le_trans hro_hi (Nat.pow_le_pow_right (by decide) hnk_ge53)))
          (Int.natCast_nonneg _)
      _ = ((Float.F64.toRat r).2 : Int) * ((2 ^ (-k).toNat : Nat) : Int) := Int.mul_comm _ _

private theorem sqrtLlvm_bounds (T : FTy) (hT : T ≠ .f16) (x : FV T)
    (hx : x.isfinite = true) (hxs : x.signbit = false) :
    let r := FP.sqrtLlvm x
    r.isfinite = true ∧ r.signbit = false ∧
    (∀ k : Nat, k ≤ 30 →
      ((2 ^ (2 * k) : Nat) : Int) * (x.toRat.2 : Int) ≤ x.toRat.1 →
      ((2 ^ k : Nat) : Int) * (r.toRat.2 : Int) ≤ r.toRat.1) ∧
    (∀ k : Nat, k ≤ 30 →
      x.toRat.1 < ((2 ^ (2 * k) : Nat) : Int) * (x.toRat.2 : Int) →
      r.toRat.1 ≤ ((2 ^ k : Nat) : Int) * (r.toRat.2 : Int)) := by
  dsimp only
  have hwx := widen_exact T hT x hx
  have hdx := finite_den_pos x hx
  have hdxD := Binary64Zeros.finite_denominator _ hwx.1
  by_cases hxz : x.iszero = true
  · have hDz : Float.F64.iszero (FP.toD x) = true := hwx.2.2.1.trans hxz
    have hDs : Float.F64.signbit (FP.toD x) = false := hwx.2.1.trans hxs
    have hnot_lt0 : Float.F64.lt (FP.toD x) (Float.F64.zero false) = false := by
      simp [Float.F64.lt, Binary64Zeros.finite_not_nan _ hwx.1, hDz,
        show Float.F64.isnan (Float.F64.zero false) = false by decide,
        show Float.F64.iszero (Float.F64.zero false) = true by decide]
    have hsq : FP.sqrt64 (FP.toD x) = FP.toD x := by
      unfold FP.sqrt64 Float.F64.sqrt
      simp [hnot_lt0, Binary64Zeros.finite_not_nan _ hwx.1, hDz]
    have hconv : (FP.ofD (FP.toD x) : FV T) = x := by
      cases T with
      | f16 => exact absurd rfl hT
      | f64 => rw [ofD64, toD64, Binary64Rounding.ofF64_toF64]
      | f32 =>
        have h0 := (raw64_finite_zero_iff (FP.toD x) hwx.1).mp hDz
        have hx0 := (finite_zero_iff x hx).mp hxz
        have hfl := (Binary64Rounding.ofF64_isfinite _).trans hwx.1
        have hzn := UnitValue.finite_not_nan _ hfl
        have hzi : (Fl.ofF64 (FP.toD x)).isinf = false := by
          have := UnitValue.ofF64_isinf (FP.toD x); rw [Binary64Zeros.finite_not_inf _ hwx.1] at this; exact this
        apply fl_ext
        have hxb : x.toBits = 0 := by
          have hm : x.magnitude = 0 := by simpa [Fl.iszero] using hxz
          have hlt := FloatOrdering.nonnegative_bits x hxs
          unfold Fl.magnitude at hm; rwa [Nat.mod_eq_of_lt hlt] at hm
        unfold FP.ofD Fl.convert
        simp only [show (FTy.f32.fmt == double) = false by decide, Bool.false_eq_true, ite_false,
          hzn, hzi, UnitValue.ofF64_toRat, Binary64Rounding.ofF64_signbit, h0, hDs]
        have hd0 : (Float.F64.toRat (FP.toD x)).2 ≠ 0 := Nat.ne_of_gt hdxD
        simp only [Fl.roundRat, beq_iff_eq, hd0, ite_false, ite_true]
        rw [hxb]; rfl
    dsimp only [FP.sqrtLlvm]
    rw [hsq, hconv]
    have hx0 := (finite_zero_iff x hx).mp hxz
    refine ⟨hx, hxs, fun k _ hge => ?_, fun k _ _ => ?_⟩
    · exfalso; rw [hx0] at hge
      have : 0 < ((2 ^ (2 * k) : Nat) : Int) * (x.toRat.2 : Int) :=
        Int.mul_pos (Int.natCast_pos.mpr (Nat.two_pow_pos _)) (Int.natCast_pos.mpr hdx)
      omega
    · rw [hx0]; exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  · have hDz : Float.F64.iszero (FP.toD x) = false := hwx.2.2.1.trans (Bool.eq_false_iff.mpr hxz)
    have hDs : Float.F64.signbit (FP.toD x) = false := hwx.2.1.trans hxs
    have hsq := sqrt64_pos_bounds (FP.toD x) hwx.1 hDs hDz
    dsimp only at hsq
    let z := FP.sqrt64 (FP.toD x)
    let e := Float.F64.floorLog2Rat (Float.F64.toRat (FP.toD x)).1.natAbs (Float.F64.toRat (FP.toD x)).2
    have he_bounds := raw64_exp_bounds (FP.toD x) hwx.1 hDz
    have hdz := Binary64Zeros.finite_denominator z hsq.1
    have hx_nn := (finite_numerator_sign x hx).1 hxs
    have hx_pos : 0 < x.toRat.1 := by
      have hne : x.toRat.1 ≠ 0 := by intro h; exact hxz ((finite_zero_iff x hx).mpr h)
      omega
    have hxD_pos : 0 < (Float.F64.toRat (FP.toD x)).1 := by
      have h1 := hwx.2.2.2
      have h2 := Int.mul_pos hx_pos (Int.natCast_pos.mpr hdxD)
      rw [← h1] at h2
      refine Classical.byContradiction (fun hle => ?_)
      exact absurd (Int.mul_nonpos_of_nonpos_of_nonneg (by omega : (Float.F64.toRat (FP.toD x)).1 ≤ 0) (Int.natCast_nonneg x.toRat.2)) (by omega)
    have hnaD : (Float.F64.toRat (FP.toD x)).1.natAbs * x.toRat.2 = x.toRat.1.natAbs * (Float.F64.toRat (FP.toD x)).2 := by
      have h := congrArg Int.natAbs hwx.2.2.2
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
    have hfin_r : (FP.ofD z : FV T).isfinite = true ∧ (FP.ofD z : FV T).signbit = false ∧
        (∀ m : Nat, m ≤ 40 → ((2 ^ m : Nat) : Int) * ((Float.F64.toRat z).2 : Int) ≤ (Float.F64.toRat z).1 →
          ((2 ^ m : Nat) : Int) * ((FP.ofD z : FV T).toRat.2 : Int) ≤ (FP.ofD z : FV T).toRat.1) ∧
        (∀ m : Nat, m ≤ 40 → (Float.F64.toRat z).1 ≤ ((2 ^ m : Nat) : Int) * ((Float.F64.toRat z).2 : Int) →
          (FP.ofD z : FV T).toRat.1 ≤ ((2 ^ m : Nat) : Int) * ((FP.ofD z : FV T).toRat.2 : Int)) := by
      cases T with
      | f16 => exact absurd rfl hT
      | f64 =>
        refine ⟨(ofD64_isfinite z).trans hsq.1,
          (ofD64_signbit z).trans hsq.2.1,
          fun m _ h => by rw [ofD64_toRat]; exact h,
          fun m _ h => by rw [ofD64_toRat]; exact h⟩
      | f32 =>
        have he_f32 : e ≤ 127 := by
          have hlt128 : x.toRat.1.natAbs < x.toRat.2 * 2 ^ 128 := by
            unfold Fl.toRat; simp only [hx, Bool.not_true, Bool.false_eq_true, ite_false]
            have he_lt : x.expField < 255 := by
              unfold Fl.isfinite at hx; have hlt : x.expField < 256 := Nat.mod_lt _ (by decide)
              change (x.expField != 255) = true at hx; simp only [bne_iff_ne] at hx; omega
            have hfr_lt : x.frac < 2 ^ 23 := Nat.mod_lt _ (by decide)
            by_cases he0 : x.expField = 0
            · simp only [he0, beq_self_eq_true, ite_true, Nat.add_zero,
                show ¬ (1 - (FTy.f32.fmt.bias : Int) - FTy.f32.fmt.sb ≥ 0) by decide, ite_false]
              have habs : (if x.signbit then -(x.frac : Int) else (x.frac : Int)).natAbs = x.frac := by
                cases x.signbit <;> simp only [Bool.false_eq_true, ite_false, ite_true, Int.natAbs_neg, Int.natAbs_natCast]
              rw [habs]
              have h1 : x.frac < 2 ^ 128 :=
                Nat.lt_of_lt_of_le hfr_lt (Nat.pow_le_pow_right (by decide) (by decide))
              exact Nat.lt_of_lt_of_le h1 (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
            · have hne0 : (x.expField == 0) = false := beq_eq_false_iff_ne.mpr he0
              simp only [hne0, Bool.false_eq_true, ite_false]
              by_cases hp : (x.expField : Int) - FTy.f32.fmt.bias - FTy.f32.fmt.sb ≥ 0
              · simp only [hp, ite_true]
                have habs : (if x.signbit then -((x.frac + 2 ^ FTy.f32.fmt.sb : Nat) : Int)
                    else ((x.frac + 2 ^ FTy.f32.fmt.sb : Nat) : Int)).natAbs = x.frac + 2 ^ FTy.f32.fmt.sb := by
                  cases x.signbit <;> simp only [Bool.false_eq_true, ite_false, ite_true, Int.natAbs_neg, Int.natAbs_natCast]
                rw [Int.natAbs_mul, Int.natAbs_natCast, habs, Nat.one_mul]
                have he' : ((x.expField : Int) - FTy.f32.fmt.bias - FTy.f32.fmt.sb).toNat ≤ 104 := by
                  change ((x.expField : Int) - 127 - 23).toNat ≤ 104; omega
                calc
                  _ < 2 ^ 24 * 2 ^ ((x.expField : Int) - FTy.f32.fmt.bias - FTy.f32.fmt.sb).toNat :=
                    Nat.mul_lt_mul_of_pos_right (by change x.frac + 2 ^ 23 < 2 ^ 24; omega) (Nat.two_pow_pos _)
                  _ ≤ 2 ^ 24 * 2 ^ 104 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he')
                  _ = 2 ^ 128 := by rw [← Nat.pow_add]
              · simp only [hp, ite_false]
                have habs : (if x.signbit then -((x.frac + 2 ^ FTy.f32.fmt.sb : Nat) : Int)
                    else ((x.frac + 2 ^ FTy.f32.fmt.sb : Nat) : Int)).natAbs = x.frac + 2 ^ FTy.f32.fmt.sb := by
                  cases x.signbit <;> simp only [Bool.false_eq_true, ite_false, ite_true, Int.natAbs_neg, Int.natAbs_natCast]
                rw [habs]
                have h1 : x.frac + 2 ^ FTy.f32.fmt.sb < 2 ^ 128 := by
                  have : x.frac + 2 ^ 23 < 2 ^ 24 := by omega
                  exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by decide))
                exact Nat.lt_of_lt_of_le h1 (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
          have hltD : (Float.F64.toRat (FP.toD x)).1.natAbs < (Float.F64.toRat (FP.toD x)).2 * 2 ^ 128 := by
            have hm := Nat.mul_lt_mul_of_pos_right hlt128 hdxD
            rw [← hnaD, show x.toRat.2 * 2 ^ 128 * (Float.F64.toRat (FP.toD x)).2 =
                ((Float.F64.toRat (FP.toD x)).2 * 2 ^ 128) * x.toRat.2 by ac_rfl] at hm
            exact Nat.lt_of_mul_lt_mul_right hm
          have h1 := (floorLog2Rat_lt_iff (Float.F64.toRat (FP.toD x)).1.natAbs (Float.F64.toRat (FP.toD x)).2 128 (by omega) hdxD).mpr (by
            simp only [show (128 : Int) ≥ 0 by decide, ite_true, show (128 : Int).toNat = 128 by decide]; exact hltD)
          change Fl.floorLog2Rat (Float.F64.toRat (FP.toD x)).1.natAbs (Float.F64.toRat (FP.toD x)).2 ≤ 127
          omega
        have hz_nn : 0 ≤ (Float.F64.toRat z).1 := (raw64_finite_numerator_sign z hsq.1).1 hsq.2.1
        have hz_lt : (Float.F64.toRat z).1.natAbs < (Float.F64.toRat z).2 * 2 ^ 65 := by
          by_cases he0 : 0 ≤ e
          · have hu := (hsq.2.2.2.1 he0).2
            have hp : (e / 2).toNat + 1 ≤ 64 := by omega
            have h1 : (Float.F64.toRat z).1 ≤ ((2 ^ 64 : Nat) : Int) * ((Float.F64.toRat z).2 : Int) :=
              Int.le_trans hu (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) hp))
                (Int.natCast_nonneg _))
            have hnat : (Float.F64.toRat z).1.natAbs ≤ 2 ^ 64 * (Float.F64.toRat z).2 := by omega
            calc
              _ ≤ 2 ^ 64 * (Float.F64.toRat z).2 := hnat
              _ < 2 ^ 65 * (Float.F64.toRat z).2 := Nat.mul_lt_mul_of_pos_right (by decide) hdz
              _ = (Float.F64.toRat z).2 * 2 ^ 65 := Nat.mul_comm _ _
          · have hu : (Float.F64.toRat z).1 ≤ ((Float.F64.toRat z).2 : Int) := hsq.2.2.2.2 (by omega)
            have hnat : (Float.F64.toRat z).1.natAbs ≤ (Float.F64.toRat z).2 := by omega
            calc
              _ ≤ (Float.F64.toRat z).2 * 1 := by omega
              _ < (Float.F64.toRat z).2 * 2 ^ 65 := Nat.mul_lt_mul_of_pos_left (by decide) hdz
        have hfl_z := (Binary64Rounding.ofF64_isfinite z).trans hsq.1
        have hz_sign : z.signbit = false := hsq.2.1
        have hz_eq : (FP.ofD z : F32) = Fl.roundRat (Float.F64.toRat z).1 (Float.F64.toRat z).2 false := by
          unfold FP.ofD Fl.convert
          have hzn := UnitValue.finite_not_nan _ hfl_z
          have hzi : (Fl.ofF64 z).isinf = false := by
            have := UnitValue.ofF64_isinf z; rw [Binary64Zeros.finite_not_inf z hsq.1] at this; exact this
          simp only [show (FTy.f32.fmt == double) = false by decide, Bool.false_eq_true, ite_false,
            hzn, hzi, UnitValue.ofF64_toRat, Binary64Rounding.ofF64_signbit, hz_sign]
        have hr_fin := (round_err_pow .f32 (Float.F64.toRat z).1 (Float.F64.toRat z).2
          false 65 hdz (by decide) hz_lt).1
        have hcl := RationalRounding.convert_class .f64 .f32 (Fl.ofF64 z) (UnitValue.finite_not_nan _ hfl_z)
        have hrs : (FP.ofD z : F32).signbit = false :=
          hcl.2.trans ((Binary64Rounding.ofF64_signbit z).trans hsq.2.1)
        have hpow_le : ∀ m : Nat, m ≤ 40 →
            ((2 ^ m : Nat) : Int) * ((Float.F64.toRat z).2 : Int) ≤ (Float.F64.toRat z).1 →
            ((2 ^ m : Nat) : Int) * ((FP.ofD z : F32).toRat.2 : Int) ≤ (FP.ofD z : F32).toRat.1 := fun m hm hge => by
          have hz_pos : 0 < (Float.F64.toRat z).1 :=
            Int.lt_of_lt_of_le (Int.mul_pos (Int.natCast_pos.mpr (Nat.two_pow_pos _)) (Int.natCast_pos.mpr hdz)) hge
          have hge_nat : (Float.F64.toRat z).2 * 2 ^ m ≤ (Float.F64.toRat z).1.natAbs := by
            rw [Nat.mul_comm]; omega
          have hez : (m : Int) ≤ Fl.floorLog2Rat (Float.F64.toRat z).1.natAbs (Float.F64.toRat z).2 := by
            refine Classical.byContradiction (fun hlt => ?_)
            have h1 := (floorLog2Rat_lt_iff (Float.F64.toRat z).1.natAbs (Float.F64.toRat z).2 m (by omega) hdz).mp (by omega)
            simp only [Int.natCast_nonneg, ite_true, Int.toNat_natCast] at h1; omega
          have hez_hi : Fl.floorLog2Rat (Float.F64.toRat z).1.natAbs (Float.F64.toRat z).2 ≤ 64 := by
            have h1 := (floorLog2Rat_lt_iff (Float.F64.toRat z).1.natAbs (Float.F64.toRat z).2 65 (by omega) hdz).mpr (by
              simp only [show (65 : Int) ≥ 0 by decide, ite_true, show (65 : Int).toNat = 65 by decide]; exact hz_lt)
            omega
          let e0 := Fl.floorLog2Rat (Float.F64.toRat z).1.natAbs (Float.F64.toRat z).2
          have he0_lo : (m : Int) ≤ e0 := hez
          have he0_hi : e0 ≤ 64 := hez_hi
          have hz_ge_e0 : (Float.F64.toRat z).2 * 2 ^ e0.toNat ≤ (Float.F64.toRat z).1.natAbs := by
            have h1 := (iff_not (floorLog2Rat_lt_iff (Float.F64.toRat z).1.natAbs (Float.F64.toRat z).2 e0 (by omega) hdz)).mp (by omega)
            have he0_nn : e0 ≥ 0 := by omega
            simp only [he0_nn, ite_true] at h1; omega
          have hz_lt_e01 : (Float.F64.toRat z).1.natAbs < (Float.F64.toRat z).2 * 2 ^ (e0.toNat + 1) := by
            have h1 := (floorLog2Rat_lt_iff (Float.F64.toRat z).1.natAbs (Float.F64.toRat z).2 (e0 + 1) (by omega) hdz).mp (by omega)
            have he01_nn : e0 + 1 ≥ 0 := by omega
            simp only [he01_nn, ite_true, show (e0 + 1).toNat = e0.toNat + 1 by omega] at h1; exact h1
          rw [hz_eq]
          unfold Fl.roundRat
          have hd0 : ((Float.F64.toRat z).2 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
          have hn0 : ((Float.F64.toRat z).1 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
          have hns : decide ((Float.F64.toRat z).1 < 0) = false := decide_eq_false (by omega)
          have hov : ¬ Fl.floorLog2Rat (Float.F64.toRat z).1.natAbs (Float.F64.toRat z).2 ≥ (FTy.f32.fmt.emax : Int) - FTy.f32.fmt.bias := by
            change ¬ e0 ≥ 255 - 127; omega
          have huf : ¬ Fl.floorLog2Rat (Float.F64.toRat z).1.natAbs (Float.F64.toRat z).2 < -((FTy.f32.fmt.bias : Int) + FTy.f32.fmt.sb) - 1 := by
            change ¬ e0 < -(127 + 23) - 1; omega
          have hmax : max (Fl.floorLog2Rat (Float.F64.toRat z).1.natAbs (Float.F64.toRat z).2 - (FTy.f32.fmt.sb : Int))
              (1 - (FTy.f32.fmt.bias : Int) - FTy.f32.fmt.sb) = e0 - 23 := by
            change max (e0 - 23) (1 - 127 - 23) = e0 - 23; omega
          simp only [hd0, hn0, hns, Bool.false_eq_true, ite_false, hov, huf, hmax]
          let k32 : Int := e0 - 23
          let sc := if k32 ≥ 0 then ((Float.F64.toRat z).1.natAbs, (Float.F64.toRat z).2 * 2 ^ k32.toNat)
                    else ((Float.F64.toRat z).1.natAbs * 2 ^ (-k32).toNat, (Float.F64.toRat z).2)
          have hsc_ge : 2 ^ 23 * sc.2 ≤ sc.1 := by
            dsimp only [sc]; split
            · rename_i hk
              dsimp only
              calc
                2 ^ 23 * ((Float.F64.toRat z).2 * 2 ^ k32.toNat) = (Float.F64.toRat z).2 * 2 ^ (23 + k32.toNat) := by
                  rw [Nat.pow_add]; ac_rfl
                _ = (Float.F64.toRat z).2 * 2 ^ e0.toNat := by congr 2; omega
                _ ≤ (Float.F64.toRat z).1.natAbs := hz_ge_e0
            · rename_i hk
              dsimp only
              calc
                2 ^ 23 * (Float.F64.toRat z).2 = 2 ^ (e0.toNat + (-k32).toNat) * (Float.F64.toRat z).2 := by
                  congr 2; omega
                _ = ((Float.F64.toRat z).2 * 2 ^ e0.toNat) * 2 ^ (-k32).toNat := by rw [Nat.pow_add]; ac_rfl
                _ ≤ (Float.F64.toRat z).1.natAbs * 2 ^ (-k32).toNat := Nat.mul_le_mul_right _ hz_ge_e0
          have hsc_d : 0 < sc.2 := by dsimp only [sc]; split; exact Nat.mul_pos hdz (Nat.two_pow_pos _); exact hdz
          have hq_ge : 2 ^ 23 ≤ Fl.roundQuotient sc.1 sc.2 := by
            unfold Fl.roundQuotient
            have hdiv : 2 ^ 23 ≤ sc.1 / sc.2 := (Nat.le_div_iff_mul_le hsc_d).mpr hsc_ge
            dsimp only; split <;> omega
          have hq_le : Fl.roundQuotient sc.1 sc.2 ≤ 2 ^ 24 :=
            RationalScale.scaled_roundQuotient_bound (Float.F64.toRat z).1.natAbs (Float.F64.toRat z).2 23 k32 hdz (by omega)
          let q32 := Fl.roundQuotient sc.1 sc.2
          have hval32 : (Fl.packRounded false q32 k32 : F32).toRat.1 * ((2 ^ (-k32).toNat : Nat) : Int) =
              (q32 : Int) * ((2 ^ k32.toNat : Nat) : Int) * ((Fl.packRounded false q32 k32 : F32).toRat.2 : Int) := by
            have hpk := DecodedPacking.packRounded_value (f := FTy.f32.fmt) false q32 k32
              (by change q32 ≤ 2 ^ 24; exact hq_le)
              (by change 1 - 127 - 23 ≤ k32; omega)
              (by change k32 + 1 + 127 + 23 < 255; omega)
              (Or.inl (by change 2 ^ 23 ≤ q32; exact hq_ge))
            simpa only [DecodedPacking.signedMantissa, Bool.false_eq_true, ite_false] using hpk
          have hexp_le : m + (-k32).toNat ≤ 23 + k32.toNat := by dsimp only [k32]; omega
          have hpos_den : (0 : Int) < ((2 ^ (-k32).toNat : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
          apply Int.le_of_mul_le_mul_right _ hpos_den
          calc
            ((2 ^ m : Nat) : Int) * ((Fl.packRounded false q32 k32 : F32).toRat.2 : Int) * ((2 ^ (-k32).toNat : Nat) : Int) =
                ((2 ^ (m + (-k32).toNat) : Nat) : Int) * ((Fl.packRounded false q32 k32 : F32).toRat.2 : Int) := by
              rw [Nat.pow_add, Int.natCast_mul]; ac_rfl
            _ ≤ ((2 ^ (23 + k32.toNat) : Nat) : Int) * ((Fl.packRounded false q32 k32 : F32).toRat.2 : Int) :=
              Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) hexp_le)) (Int.natCast_nonneg _)
            _ = ((2 ^ 23 : Nat) : Int) * ((2 ^ k32.toNat : Nat) : Int) * ((Fl.packRounded false q32 k32 : F32).toRat.2 : Int) := by
              rw [Nat.pow_add, Int.natCast_mul]
            _ ≤ (q32 : Int) * ((2 ^ k32.toNat : Nat) : Int) * ((Fl.packRounded false q32 k32 : F32).toRat.2 : Int) :=
              Int.mul_le_mul_of_nonneg_right
                (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hq_ge) (Int.natCast_nonneg _))
                (Int.natCast_nonneg _)
            _ = (Fl.packRounded false q32 k32 : F32).toRat.1 * ((2 ^ (-k32).toNat : Nat) : Int) := hval32.symm
        have hpow_ge : ∀ m : Nat, m ≤ 40 →
            (Float.F64.toRat z).1 ≤ ((2 ^ m : Nat) : Int) * ((Float.F64.toRat z).2 : Int) →
            (FP.ofD z : F32).toRat.1 ≤ ((2 ^ m : Nat) : Int) * ((FP.ofD z : F32).toRat.2 : Int) := fun m hm hle => by
          have hz_pos : 0 < (Float.F64.toRat z).1 := by
            have hne : (Float.F64.toRat z).1 ≠ 0 := fun h => by
              have hz0 := (raw64_finite_zero_iff z hsq.1).mpr h
              rw [hsq.2.2.1] at hz0; exact bool_true_ne_false hz0.symm
            omega
          let e0 := Fl.floorLog2Rat (Float.F64.toRat z).1.natAbs (Float.F64.toRat z).2
          have he0_le : e0 ≤ m := by
            have hle_nat : (Float.F64.toRat z).1.natAbs < (Float.F64.toRat z).2 * 2 ^ (m + 1) := by
              have h1 : (Float.F64.toRat z).1.natAbs ≤ 2 ^ m * (Float.F64.toRat z).2 := by omega
              calc
                _ ≤ 2 ^ m * (Float.F64.toRat z).2 := h1
                _ < 2 ^ (m + 1) * (Float.F64.toRat z).2 := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) (by omega)) hdz
                _ = (Float.F64.toRat z).2 * 2 ^ (m + 1) := Nat.mul_comm _ _
            have h1 := (floorLog2Rat_lt_iff (Float.F64.toRat z).1.natAbs (Float.F64.toRat z).2 (m + 1) (by omega) hdz).mpr (by
              simp only [show (m + 1 : Int) ≥ 0 by omega, ite_true, show ((m + 1 : Int)).toNat = m + 1 by omega]; exact hle_nat)
            omega
          by_cases hlt_m : e0 < m
          · by_cases huf : e0 < -151
            · rw [hz_eq]; unfold Fl.roundRat
              have hd0 : ((Float.F64.toRat z).2 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
              have hn0 : ((Float.F64.toRat z).1 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
              have hov : ¬ Fl.floorLog2Rat (Float.F64.toRat z).1.natAbs (Float.F64.toRat z).2 ≥ (FTy.f32.fmt.emax : Int) - FTy.f32.fmt.bias := by
                change ¬ e0 ≥ 255 - 127; omega
              have huf' : Fl.floorLog2Rat (Float.F64.toRat z).1.natAbs (Float.F64.toRat z).2 < -((FTy.f32.fmt.bias : Int) + FTy.f32.fmt.sb) - 1 := by
                change e0 < -((127 : Int) + 23) - 1; omega
              simp only [hd0, hn0, Bool.false_eq_true, ite_false, hov, huf', ite_true]
              have h0 : (Fl.zero (decide ((Float.F64.toRat z).1 < 0)) : F32).toRat.1 = 0 := by
                cases decide ((Float.F64.toRat z).1 < 0) <;> decide
              rw [h0]; exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
            · have hz_lt_m : (Float.F64.toRat z).1.natAbs < (Float.F64.toRat z).2 * 2 ^ m := by
                have h1 := (floorLog2Rat_lt_iff (Float.F64.toRat z).1.natAbs (Float.F64.toRat z).2 m (by omega) hdz).mp hlt_m
                simp only [Int.natCast_nonneg, ite_true, Int.toNat_natCast] at h1; exact h1
              have herr := round_err_pow .f32 (Float.F64.toRat z).1 (Float.F64.toRat z).2
                false m hdz (by change m + 1 ≤ 255 - 127; omega) hz_lt_m
              rw [hz_eq]
              let y : F32 := Fl.roundRat (Float.F64.toRat z).1 (Float.F64.toRat z).2 false
              refine Classical.byContradiction (fun hgt => ?_)
              let c0 : F32 := Fl.ofBits ((127 + m) * 2 ^ 23)
              let c1 : F32 := Fl.ofBits ((127 + m) * 2 ^ 23 + 1)
              have hc0_eq : c0 = Fl.ofBits ((127 + m) * 2 ^ FTy.f32.fmt.sb + 0) := by
                change (Fl.ofBits ((127 + m) * 2 ^ 23) : F32) = Fl.ofBits ((127 + m) * 2 ^ 23 + 0)
                rw [Nat.add_zero]
              have hc1_eq : c1 = Fl.ofBits ((127 + m) * 2 ^ FTy.f32.fmt.sb + 1) := rfl
              have hdec0 := normal_ofBits_pos_decode FTy.f32.fmt (127 + m) 0
                (by decide) (by omega) (by change 127 + m < 255; omega)
              rw [← hc0_eq] at hdec0
              have hdec1 := normal_ofBits_pos_decode FTy.f32.fmt (127 + m) 1
                (by decide) (by omega) (by change 127 + m < 255; omega)
              rw [← hc1_eq] at hdec1
              have h2m_fin : c0.isfinite = true := hdec0.1
              have h2m_next_fin : c1.isfinite = true := hdec1.1
              have hsub_m : ((127 + m : Nat) : Int) - (FTy.f32.fmt.bias : Int) - (FTy.f32.fmt.sb : Int) = (m : Int) - 23 := by
                change ((127 + m : Nat) : Int) - 127 - 23 = (m : Int) - 23; omega
              have h2m_rat : c0.toRat.1 = ((2 ^ m : Nat) : Int) * (c0.toRat.2 : Int) := by
                have hr0 : c0.toRat = DecodedPacking.dyadicPair false (2 ^ 23) ((m : Int) - 23) := by
                  have h := hdec0.2.2
                  rw [hsub_m, Nat.add_zero, show FTy.f32.fmt.sb = 23 from rfl] at h
                  exact h
                rw [hr0]; unfold DecodedPacking.dyadicPair DecodedPacking.signedMantissa
                simp only [Bool.false_eq_true, ite_false]
                by_cases hm23 : (m : Int) - 23 ≥ 0
                · simp only [hm23, ite_true, natCast_1, Int.mul_one]
                  rw [← Int.natCast_mul, ← Nat.pow_add]; congr 2; omega
                · simp only [hm23, ite_false, ← Int.natCast_mul, ← Nat.pow_add]
                  congr 2; omega
              have hnext_rat : ((2 ^ 23 + 1 : Nat) : Int) * ((2 ^ m : Nat) : Int) * (c1.toRat.2 : Int) =
                  ((2 ^ 23 : Nat) : Int) * c1.toRat.1 := by
                have hr1 : c1.toRat = DecodedPacking.dyadicPair false (2 ^ 23 + 1) ((m : Int) - 23) := by
                  have h := hdec1.2.2
                  rw [hsub_m, show FTy.f32.fmt.sb = 23 from rfl] at h
                  exact h
                rw [hr1]; unfold DecodedPacking.dyadicPair DecodedPacking.signedMantissa
                simp only [Bool.false_eq_true, ite_false]
                by_cases hm23 : (m : Int) - 23 ≥ 0
                · simp only [hm23, ite_true, natCast_1, Int.mul_one]
                  rw [← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul]
                  congr 1
                  have hpow : 2 ^ m = 2 ^ 23 * 2 ^ ((m : Int) - 23).toNat := by
                    rw [← Nat.pow_add]; congr 1; omega
                  rw [hpow]; ac_rfl
                · simp only [hm23, ite_false, ← Int.natCast_mul]
                  congr 1
                  have hpow : 2 ^ m * 2 ^ (-((m : Int) - 23)).toNat = 2 ^ 23 := by
                    rw [← Nat.pow_add]; congr 1; omega
                  calc
                    (2 ^ 23 + 1) * 2 ^ m * 2 ^ (-((m : Int) - 23)).toNat =
                        (2 ^ 23 + 1) * (2 ^ m * 2 ^ (-((m : Int) - 23)).toNat) := by ac_rfl
                    _ = 2 ^ 23 * (2 ^ 23 + 1) := by rw [hpow, Nat.mul_comm]
              -- Since `y > 2^m`, `y.magnitude ≥ (127 + m) * 2^23 + 1`!
              have hys_f : y.signbit = false := by dsimp only [y]; rw [← hz_eq]; exact hrs
              have hym_ge : c1.magnitude ≤ y.magnitude := by
                have hc_mag : c1.magnitude = (127 + m) * 2 ^ 23 + 1 := by
                  have hlt_b : (127 + m) * 2 ^ 23 + 1 < 2 ^ 31 := by
                    change (127 + m) * 8388608 + 1 < 2147483648; omega
                  have hb := FloatOrdering.magnitude_bits .f32 ((127 + m) * 2 ^ 23 + 1) (by change _ ≤ 2139095040; omega)
                  have hmag_eq : c1.magnitude = c1.toBits := Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits c1 hdec1.2.1)
                  exact hmag_eq.trans hb
                have hym_eq : y.magnitude = y.toBits := Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits y hys_f)
                rw [hc_mag, hym_eq]
                refine Classical.byContradiction (fun hlt_bits => ?_)
                have hle_m : y.magnitude ≤ c0.magnitude := by
                  have hc0_mag : c0.magnitude = (127 + m) * 2 ^ 23 := by
                    have hb := FloatOrdering.magnitude_bits .f32 ((127 + m) * 2 ^ 23) (by change _ ≤ 2139095040; omega)
                    have hmag_eq : c0.magnitude = c0.toBits := Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits c0 hdec0.2.1)
                    exact hmag_eq.trans hb
                  rw [hym_eq, hc0_mag]; omega
                have hr_le := magnitude_rat_le_fty .f32 y c0 herr.1 h2m_fin hle_m
                have hynn := (finite_numerator_sign y herr.1).1 hys_f
                have hcd_nat := finite_den_pos c0 h2m_fin
                have hcnn : 0 ≤ c0.toRat.1 := by
                  rw [h2m_rat]
                  exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
                have hrI : y.toRat.1 * (c0.toRat.2 : Int) ≤ c0.toRat.1 * (y.toRat.2 : Int) := by
                  have h1 := Int.ofNat_le.mpr hr_le
                  rw [Int.natCast_mul, Int.natCast_mul, Int.natAbs_of_nonneg hynn, Int.natAbs_of_nonneg hcnn] at h1
                  exact h1
                have hcd := Int.natCast_pos.mpr hcd_nat
                rw [h2m_rat] at hrI
                have hmul : y.toRat.1 * (c0.toRat.2 : Int) ≤
                    ((2 ^ m : Nat) : Int) * (y.toRat.2 : Int) * (c0.toRat.2 : Int) := by
                  simpa only [show ((2 ^ m : Nat) : Int) * (c0.toRat.2 : Int) * (y.toRat.2 : Int) =
                    ((2 ^ m : Nat) : Int) * (y.toRat.2 : Int) * (c0.toRat.2 : Int) by ac_rfl] using hrI
                exact hgt (Int.le_of_mul_le_mul_right hmul hcd)
              have hr_ge := magnitude_rat_le_fty .f32 c1 y h2m_next_fin herr.1 hym_ge
              have hynn := (finite_numerator_sign y herr.1).1 hys_f
              have hcd := Int.natCast_pos.mpr (finite_den_pos c1 h2m_next_fin)
              have hcnn : 0 ≤ c1.toRat.1 := (finite_numerator_sign c1 h2m_next_fin).1 hdec1.2.1
              have hrI : c1.toRat.1 * (y.toRat.2 : Int) ≤ y.toRat.1 * (c1.toRat.2 : Int) := by
                have h1 := Int.ofNat_le.mpr hr_ge
                rw [Int.natCast_mul, Int.natCast_mul, Int.natAbs_of_nonneg hynn, Int.natAbs_of_nonneg hcnn] at h1
                exact h1
              -- So `2^23 * y ≥ (2^23 + 1) * 2^m`!
              have hy_ge_next : ((2 ^ 23 + 1 : Nat) : Int) * ((2 ^ m : Nat) : Int) * (y.toRat.2 : Int) ≤
                  ((2 ^ 23 : Nat) : Int) * y.toRat.1 := by
                have hm1 := Int.mul_le_mul_of_nonneg_left hrI (Int.natCast_nonneg (2 ^ 23))
                have hL : ((2 ^ 23 : Nat) : Int) * (c1.toRat.1 * (y.toRat.2 : Int)) =
                    (((2 ^ 23 + 1 : Nat) : Int) * ((2 ^ m : Nat) : Int) * (y.toRat.2 : Int)) * (c1.toRat.2 : Int) := by
                  calc
                    _ = (((2 ^ 23 : Nat) : Int) * c1.toRat.1) * (y.toRat.2 : Int) := by ac_rfl
                    _ = _ := by rw [← hnext_rat]; ac_rfl
                have hR : ((2 ^ 23 : Nat) : Int) * (y.toRat.1 * (c1.toRat.2 : Int)) =
                    (((2 ^ 23 : Nat) : Int) * y.toRat.1) * (c1.toRat.2 : Int) := by ac_rfl
                rw [hL, hR] at hm1
                exact Int.le_of_mul_le_mul_right hm1 hcd
              -- Meanwhile `y - z ≤ 2^m / 2^24` and `z ≤ 2^m`, so `2^24 * y ≤ (2^24 + 1) * 2^m < (2^24 + 2) * 2^m ≤ 2^24 * y`!
              have hdy := finite_den_pos y herr.1
              have hdiff_le : (y.toRat.1 * ((Float.F64.toRat z).2 : Int) - (Float.F64.toRat z).1 * (y.toRat.2 : Int)) * 2 ^ 24 ≤
                  ((Float.F64.toRat z).2 : Int) * (y.toRat.2 : Int) * ((2 ^ m : Nat) : Int) := by
                have h1 := Int.ofNat_le.mpr herr.2
                simp only [Int.natCast_mul] at h1
                have h2 := Int.le_natAbs (a := y.toRat.1 * ((Float.F64.toRat z).2 : Int) - (Float.F64.toRat z).1 * (y.toRat.2 : Int))
                have h3 := Int.mul_le_mul_of_nonneg_right h2 (by decide : (0 : Int) ≤ 2 ^ 24)
                exact Int.le_trans h3 h1
              have hmul_z := Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg (y.toRat.2 * 2 ^ 24))
              have hmul_y := Int.mul_le_mul_of_nonneg_right hy_ge_next (Int.natCast_nonneg ((Float.F64.toRat z).2 * 2))
              have hpos_all : 0 < ((Float.F64.toRat z).2 : Int) * (y.toRat.2 : Int) * ((2 ^ m : Nat) : Int) :=
                Int.mul_pos (Int.mul_pos (Int.natCast_pos.mpr hdz) (Int.natCast_pos.mpr hdy))
                  (Int.natCast_pos.mpr (Nat.two_pow_pos m))
              have hstep1 : y.toRat.1 * ((Float.F64.toRat z).2 : Int) * 2 ^ 24 ≤
                  ((2 ^ 24 + 1 : Nat) : Int) * (((Float.F64.toRat z).2 : Int) * (y.toRat.2 : Int) * ((2 ^ m : Nat) : Int)) := by
                have hL : (Float.F64.toRat z).1 * (y.toRat.2 : Int) * 2 ^ 24 ≤
                    ((2 ^ 24 : Nat) : Int) * (((Float.F64.toRat z).2 : Int) * (y.toRat.2 : Int) * ((2 ^ m : Nat) : Int)) := by
                  simp only [Int.natCast_mul, show ((2 ^ 24 : Nat) : Int) = 2 ^ 24 by decide] at hmul_z ⊢
                  have h1 : (Float.F64.toRat z).1 * ((y.toRat.2 : Int) * (2 ^ 24 : Int)) =
                      (Float.F64.toRat z).1 * (y.toRat.2 : Int) * 2 ^ 24 := by ac_rfl
                  have h2 : ((2 ^ m : Nat) : Int) * ((Float.F64.toRat z).2 : Int) * ((y.toRat.2 : Int) * (2 ^ 24 : Int)) =
                      (2 ^ 24 : Int) * (((Float.F64.toRat z).2 : Int) * (y.toRat.2 : Int) * ((2 ^ m : Nat) : Int)) := by ac_rfl
                  rw [h1, h2] at hmul_z; exact hmul_z
                rw [Int.sub_mul] at hdiff_le
                have hR : ((2 ^ 24 + 1 : Nat) : Int) * (((Float.F64.toRat z).2 : Int) * (y.toRat.2 : Int) * ((2 ^ m : Nat) : Int)) =
                    ((2 ^ 24 : Nat) : Int) * (((Float.F64.toRat z).2 : Int) * (y.toRat.2 : Int) * ((2 ^ m : Nat) : Int)) +
                    (((Float.F64.toRat z).2 : Int) * (y.toRat.2 : Int) * ((2 ^ m : Nat) : Int)) := by
                  rw [show ((2 ^ 24 + 1 : Nat) : Int) = ((2 ^ 24 : Nat) : Int) + 1 by decide, Int.add_mul, Int.one_mul]
                omega
              have hstep2 : ((2 ^ 24 + 2 : Nat) : Int) * (((Float.F64.toRat z).2 : Int) * (y.toRat.2 : Int) * ((2 ^ m : Nat) : Int)) ≤
                  y.toRat.1 * ((Float.F64.toRat z).2 : Int) * 2 ^ 24 := by
                simp only [Int.natCast_mul, natCast_2] at hmul_y
                have h1 : ((2 ^ 23 + 1 : Nat) : Int) * ((2 ^ m : Nat) : Int) * (y.toRat.2 : Int) * (((Float.F64.toRat z).2 : Int) * 2) =
                    ((2 ^ 24 + 2 : Nat) : Int) * (((Float.F64.toRat z).2 : Int) * (y.toRat.2 : Int) * ((2 ^ m : Nat) : Int)) := by
                  rw [show ((2 ^ 24 + 2 : Nat) : Int) = ((2 ^ 23 + 1 : Nat) : Int) * 2 by decide]; ac_rfl
                have h2 : ((2 ^ 23 : Nat) : Int) * y.toRat.1 * (((Float.F64.toRat z).2 : Int) * 2) =
                    y.toRat.1 * ((Float.F64.toRat z).2 : Int) * 2 ^ 24 := by
                  rw [show (2 ^ 24 : Int) = ((2 ^ 23 : Nat) : Int) * 2 by decide]; ac_rfl
                rw [h1, h2] at hmul_y; exact hmul_y
              omega
          · -- `e0 = m`, so `z = 2^m` EXACTLY!
            have he0_eq : e0 = m := by omega
            have hz_ge : (Float.F64.toRat z).2 * 2 ^ m ≤ (Float.F64.toRat z).1.natAbs := by
              have h1 := (iff_not (floorLog2Rat_lt_iff (Float.F64.toRat z).1.natAbs (Float.F64.toRat z).2 m (by omega) hdz)).mp (by omega)
              simp only [Int.natCast_nonneg, ite_true, Int.toNat_natCast] at h1; omega
            have hz_eq_2m : (Float.F64.toRat z).1 = ((2 ^ m : Nat) : Int) * ((Float.F64.toRat z).2 : Int) := by
              rw [Nat.mul_comm] at hz_ge
              have hgeI := Int.ofNat_le.mpr hz_ge
              rw [Int.natCast_mul, Int.natAbs_of_nonneg hz_nn] at hgeI
              omega
            have hy_eq : (FP.ofD z : F32) = Fl.roundRat (2 ^ m : Nat) 1 false := by
              rw [hz_eq]
              exact RoundBound.ratios_round_equal (f := single) false hdz (by decide) (by rw [hz_eq_2m, natCast_1, Int.mul_one, Int.mul_comm])
            rw [hy_eq]
            have hex := RoundBound.round_dyadic_exact .f32 false 1 (m : Int) (by decide)
              (by change 1 - 127 - 23 ≤ (m : Int); omega) (by change (m : Int) + 23 + 1 < 255 - 127; omega)
            have ha1 : (DecodedPacking.dyadicPair false 1 (m : Int)).1 = ((2 ^ m : Nat) : Int) := by
              unfold DecodedPacking.dyadicPair DecodedPacking.signedMantissa
              simp only [Int.natCast_nonneg, ite_true, Int.toNat_natCast, Bool.false_eq_true, ite_false,
                Int.natCast_one, Int.one_mul]
            have ha2 : (DecodedPacking.dyadicPair false 1 (m : Int)).2 = 1 := by
              unfold DecodedPacking.dyadicPair
              simp only [Int.natCast_nonneg, ite_true]
            have h2 := hex.2
            rw [ha1, ha2, natCast_1, Int.mul_one] at h2
            omega
        exact ⟨by rw [hz_eq]; exact hr_fin, hrs, hpow_le, hpow_ge⟩
    refine ⟨hfin_r.1, hfin_r.2.1, fun k hk hge => ?_, fun k hk hlt => ?_⟩
    · have hge_D : (Float.F64.toRat (FP.toD x)).2 * 2 ^ (2 * k) ≤ (Float.F64.toRat (FP.toD x)).1.natAbs := by
        have h1 : x.toRat.2 * 2 ^ (2 * k) ≤ x.toRat.1.natAbs := by rw [Nat.mul_comm]; omega
        have hm := Nat.mul_le_mul_right (Float.F64.toRat (FP.toD x)).2 h1
        rw [← hnaD, show x.toRat.2 * 2 ^ (2 * k) * (Float.F64.toRat (FP.toD x)).2 =
            ((Float.F64.toRat (FP.toD x)).2 * 2 ^ (2 * k)) * x.toRat.2 by ac_rfl] at hm
        exact Nat.le_of_mul_le_mul_right hm hdx
      have he_ge : (2 * k : Int) ≤ e := by
        refine Classical.byContradiction (fun hlt' => ?_)
        have hlt_fl : Fl.floorLog2Rat (Float.F64.toRat (FP.toD x)).1.natAbs (Float.F64.toRat (FP.toD x)).2 < 2 * k := by
          change ¬ (2 * k : Int) ≤ Fl.floorLog2Rat (Float.F64.toRat (FP.toD x)).1.natAbs (Float.F64.toRat (FP.toD x)).2 at hlt'
          omega
        have h1 := (floorLog2Rat_lt_iff (Float.F64.toRat (FP.toD x)).1.natAbs (Float.F64.toRat (FP.toD x)).2 (2 * k) (by omega) hdxD).mp hlt_fl
        simp only [show (2 * k : Int) ≥ 0 by omega, ite_true, show ((2 * k : Int)).toNat = 2 * k by omega] at h1
        omega
      have he_nn : 0 ≤ e := by omega
      have hk_le : k ≤ (e / 2).toNat := by omega
      have hz_ge := (hsq.2.2.2.1 he_nn).1
      have hz_ge_k : ((2 ^ k : Nat) : Int) * ((Float.F64.toRat z).2 : Int) ≤ (Float.F64.toRat z).1 :=
        Int.le_trans (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) hk_le))
          (Int.natCast_nonneg _)) hz_ge
      exact hfin_r.2.2.1 k (by omega) hz_ge_k
    · have hlt_D : (Float.F64.toRat (FP.toD x)).1.natAbs < (Float.F64.toRat (FP.toD x)).2 * 2 ^ (2 * k) := by
        have h1 : x.toRat.1.natAbs < x.toRat.2 * 2 ^ (2 * k) := by rw [Nat.mul_comm]; omega
        have hm := Nat.mul_lt_mul_of_pos_right h1 hdxD
        rw [← hnaD, show x.toRat.2 * 2 ^ (2 * k) * (Float.F64.toRat (FP.toD x)).2 =
            ((Float.F64.toRat (FP.toD x)).2 * 2 ^ (2 * k)) * x.toRat.2 by ac_rfl] at hm
        exact Nat.lt_of_mul_lt_mul_right hm
      have he_lt : e < (2 * k : Int) :=
        (floorLog2Rat_lt_iff (Float.F64.toRat (FP.toD x)).1.natAbs (Float.F64.toRat (FP.toD x)).2 (2 * k) (by omega) hdxD).mpr (by
          simp only [show (2 * k : Int) ≥ 0 by omega, ite_true, show ((2 * k : Int)).toNat = 2 * k by omega]; exact hlt_D)
      have hz_le_k : (Float.F64.toRat z).1 ≤ ((2 ^ k : Nat) : Int) * ((Float.F64.toRat z).2 : Int) := by
        by_cases he_nn : 0 ≤ e
        · have hk_ge : (e / 2).toNat + 1 ≤ k := by omega
          exact Int.le_trans (hsq.2.2.2.1 he_nn).2
            (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) hk_ge))
              (Int.natCast_nonneg _))
        · have hu := hsq.2.2.2.2 (by omega)
          have h1 : (1 : Int) ≤ (2 ^ k : Nat) := Int.ofNat_le.mpr (Nat.two_pow_pos k)
          calc
            (Float.F64.toRat z).1 ≤ ((Float.F64.toRat z).2 : Int) := hu
            _ = 1 * ((Float.F64.toRat z).2 : Int) := (Int.one_mul _).symm
            _ ≤ ((2 ^ k : Nat) : Int) * ((Float.F64.toRat z).2 : Int) :=
              Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg _)
      exact hfin_r.2.2.2 k (by omega) hz_le_k


/-! ## Log table bounds and `bigF = (y + shift) - shift` exactness -/

private def tLog32Check (i : Nat) : Bool :=
  let a := JuliaLean.MathCov.C.tLogFloat32.getD i (FP.lit .f64 0x7ff8000000000000)
  a.isfinite && !a.signbit &&
    decide (0 ≤ a.toRat.1 ∧ 10 * a.toRat.1 ≤ 7 * (a.toRat.2 : Int) ∧
      (8 ≤ i → 6 * (a.toRat.2 : Int) ≤ 100 * a.toRat.1))

private theorem tLog32_check_all : (List.range 129).all tLog32Check = true := by
  decide +kernel

private theorem tLog32_bounds (i : Nat) (hi : i < 129) :
    let a := JuliaLean.MathCov.C.tLogFloat32.getD i (FP.lit .f64 0x7ff8000000000000)
    a.isfinite = true ∧ a.signbit = false ∧ 0 ≤ a.toRat.1 ∧
      10 * a.toRat.1 ≤ 7 * (a.toRat.2 : Int) ∧
      (8 ≤ i → 6 * (a.toRat.2 : Int) ≤ 100 * a.toRat.1) := by
  have h := (List.all_eq_true.mp tLog32_check_all) i (List.mem_range.mpr hi)
  dsimp only [tLog32Check] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2.1, h.2.2.1, h.2.2.2⟩

private def tLog64Check (i : Nat) : Bool :=
  let (hb, lb) := JuliaLean.MathFuncs.tLogFloat64.getD i (0, 0)
  let a : F64 := FP.lit .f64 hb
  let b : F64 := FP.lit .f64 lb
  a.isfinite && !a.signbit && b.isfinite &&
    decide (0 ≤ a.toRat.1 ∧ 10 * a.toRat.1 ≤ 7 * (a.toRat.2 : Int) ∧
      (8 ≤ i → 6 * (a.toRat.2 : Int) ≤ 100 * a.toRat.1) ∧
      100000000000 * b.toRat.1.natAbs ≤ b.toRat.2)

private theorem tLog64_check_all : (List.range 129).all tLog64Check = true := by
  decide +kernel

private theorem tLog64_bounds (i : Nat) (hi : i < 129) :
    let (hb, lb) := JuliaLean.MathFuncs.tLogFloat64.getD i (0, 0)
    let a : F64 := FP.lit .f64 hb
    let b : F64 := FP.lit .f64 lb
    a.isfinite = true ∧ a.signbit = false ∧ 0 ≤ a.toRat.1 ∧
      10 * a.toRat.1 ≤ 7 * (a.toRat.2 : Int) ∧
      (8 ≤ i → 6 * (a.toRat.2 : Int) ≤ 100 * a.toRat.1) ∧
      b.isfinite = true ∧ 100000000000 * b.toRat.1.natAbs ≤ b.toRat.2 := by
  have h := (List.all_eq_true.mp tLog64_check_all) i (List.mem_range.mpr hi)
  dsimp only [tLog64Check] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.2.1, h.2.2.1, h.2.2.2.1, h.1.2, h.2.2.2.2⟩

private theorem roundQuotient_shift_even_local (n d a : Nat) (hd : 0 < d) (ha : a % 2 = 0) :
    Fl.roundQuotient (n + a * d) d = Fl.roundQuotient n d + a := by
  unfold Fl.roundQuotient
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hd]
  have he : (n / d + a) % 2 = (n / d) % 2 := by
    rw [Nat.add_mod, ha, Nat.add_zero, Nat.mod_mod]
  dsimp only
  rw [he]
  split <;> omega

private theorem roundQuotient_log_bounds (n d : Nat) (hd : 0 < d)
    (hl : 128 * d ≤ n) (hu : n < 256 * d) :
    128 ≤ Fl.roundQuotient n d ∧ Fl.roundQuotient n d ≤ 256 ∧
      (136 * d ≤ n → 136 ≤ Fl.roundQuotient n d) := by
  have h := RationalRounding.roundQuotient_adjacent n d
  have hlo := (Nat.le_div_iff_mul_le hd).mpr hl
  have hhi := (Nat.div_lt_iff_lt_mul hd).mpr hu
  refine ⟨by omega, by omega, fun h136 => ?_⟩
  have h136' := (Nat.le_div_iff_mul_le hd).mpr h136
  omega

private theorem norm32_toRat (frac : Nat) (hfr : frac < 2 ^ 23) :
    let y : F32 := FP.lit .f32 (frac + 0x3f800000)
    y.isfinite = true ∧ y.signbit = false ∧ y.toRat = (((8388608 + frac : Nat) : Int), 8388608) := by
  have h127 : 127 * 2 ^ single.sb = 0x3f800000 := by decide
  have hsb : 2 ^ single.sb = 8388608 := by decide
  have heq : (FP.lit .f32 (frac + 0x3f800000) : Fl single) = Fl.ofBits (127 * 2 ^ single.sb + frac) := by
    unfold FP.lit; congr 1; rw [h127, Nat.add_comm]
  have hdec := normal_ofBits_pos_decode single 127 frac
    (by change frac < 2 ^ 23; exact hfr) (by decide) (by decide)
  dsimp only
  rw [heq]
  refine ⟨hdec.1, hdec.2.1, hdec.2.2.trans ?_⟩
  have hp : ((127 : Nat) : Int) - (single.bias : Int) - (single.sb : Int) = -23 := by decide
  rw [hp, hsb]
  unfold DecodedPacking.dyadicPair DecodedPacking.signedMantissa
  simp only [show ¬ (-23 : Int) ≥ 0 by decide, ite_false, Bool.false_eq_true,
    show (-(-23 : Int)).toNat = 23 by decide, show (2 : Nat) ^ 23 = 8388608 by decide]

private theorem norm64_toRat (frac : Nat) (hfr : frac < 2 ^ 52) :
    let y : F64 := FP.lit .f64 (frac + 0x3ff0000000000000)
    y.isfinite = true ∧ y.signbit = false ∧
      y.toRat = (((4503599627370496 + frac : Nat) : Int), 4503599627370496) := by
  have h1023 : 1023 * 2 ^ double.sb = 0x3ff0000000000000 := by decide
  have hsb : 2 ^ double.sb = 4503599627370496 := by decide
  have heq : (FP.lit .f64 (frac + 0x3ff0000000000000) : Fl double) = Fl.ofBits (1023 * 2 ^ double.sb + frac) := by
    unfold FP.lit; congr 1; rw [h1023, Nat.add_comm]
  have hdec := normal_ofBits_pos_decode double 1023 frac
    (by change frac < 2 ^ 52; exact hfr) (by decide) (by decide)
  dsimp only
  rw [heq]
  refine ⟨hdec.1, hdec.2.1, hdec.2.2.trans ?_⟩
  have hp : ((1023 : Nat) : Int) - (double.bias : Int) - (double.sb : Int) = -52 := by decide
  rw [hp, hsb]
  unfold DecodedPacking.dyadicPair DecodedPacking.signedMantissa
  simp only [show ¬ (-52 : Int) ≥ 0 by decide, ite_false, Bool.false_eq_true,
    show (-(-52 : Int)).toNat = 52 by decide, show (2 : Nat) ^ 52 = 4503599627370496 by decide]

private theorem round_dyadic_neg (T : FTy) (q j : Nat) (s : Bool)
    (hq : q < 2 ^ (T.fmt.sb + 1))
    (hj : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ -(j : Int))
    (he : -(j : Int) + T.fmt.sb + 1 < (T.fmt.emax : Int) - T.fmt.bias) :
    let x : FV T := Fl.roundRat (q : Int) (2 ^ j) s
    x.isfinite = true ∧ x.toRat.1 * ((2 ^ j : Nat) : Int) = (q : Int) * (x.toRat.2 : Int) := by
  have ha : DecodedPacking.dyadicPair false q (-(j : Int)) = ((q : Int), 2 ^ j) := by
    cases j with
    | zero => simp [DecodedPacking.dyadicPair, DecodedPacking.signedMantissa]
    | succ j =>
      have hn : ¬ (-(↑(j + 1) : Int)) ≥ 0 := by omega
      simp only [DecodedPacking.dyadicPair, hn, ite_false, DecodedPacking.signedMantissa, Bool.false_eq_true,
        Int.neg_neg, Int.toNat_natCast]
  have h := RoundBound.round_dyadic_exact T false q (-(j : Int)) hq hj he
  dsimp only at h
  rw [ha] at h
  by_cases hq0 : q = 0
  · subst q
    cases s <;> simp only [Fl.roundRat, beq_iff_eq, Nat.ne_of_gt (Nat.two_pow_pos j),
      Int.natCast_zero, ite_false, ite_true, RationalRounding.zero_finite,
      DecodedPacking.zero_numerator, Int.zero_mul, and_self]
  · have hS : (Fl.roundRat (q : Int) (2 ^ j) s : FV T) = Fl.roundRat (q : Int) (2 ^ j) false := by
      simp only [Fl.roundRat, beq_iff_eq, hq0, Int.natCast_eq_zero,
        Nat.ne_of_gt (Nat.two_pow_pos j), ite_false]
    rw [hS]; exact h

private theorem round32_shift_grid_local (n : Nat) (s : Bool) (hL : 8388608 ≤ n) (hU : n < 16777216) :
    (Fl.roundRat ((549755813888 + n : Nat) : Int) 8388608 s : F32) =
      Fl.packRounded false (8388608 + Fl.roundQuotient n 65536) (-7) := by
  let a := 549755813888 + n
  have hn : a ≠ 0 := by dsimp [a]; omega
  have hlog : a.log2 = 39 := by
    have hL' := (Nat.le_log2 hn).mpr (show 2 ^ 39 ≤ a by dsimp [a]; omega)
    have hU' := (Nat.log2_lt hn).mpr (show a < 2 ^ 40 by dsimp [a]; omega)
    omega
  have hE : Fl.floorLog2Rat a 8388608 = 16 := by
    have h : ¬ a < 8388608 * 2 ^ 16 := by dsimp [a]; omega
    simp only [Fl.floorLog2Rat, hlog, show Nat.log2 8388608 = 23 by decide,
      show ((39 : Nat) : Int) - ((23 : Nat) : Int) = 16 by decide,
      show (0 : Int) ≤ 16 by decide, ite_true, show (16 : Int).toNat = 16 by decide, h, ite_false]
  have hq : Fl.roundQuotient (a * 128) 8388608 = Fl.roundQuotient n 65536 + 8388608 := by
    have ha : a * 128 = (n + 8388608 * 65536) * 128 := by dsimp [a]; omega
    have hd : (8388608 : Nat) = 65536 * 128 := by decide
    rw [ha, hd, RoundTrip.roundQuotient_common_factor _ _ _ (by decide),
      roundQuotient_shift_even_local n 65536 8388608 (by decide) (by decide)]
  change (Fl.roundRat (a : Int) 8388608 s : Fl single) = _
  simp only [Fl.roundRat, beq_iff_eq, show (8388608 : Nat) ≠ 0 by decide, ite_false,
    Int.natCast_eq_zero, hn, Int.natCast_nonneg, Int.not_lt.mpr (Int.natCast_nonneg a),
    decide_false, Int.natAbs_natCast, hE,
    show ¬ (16 : Int) ≥ (single.emax : Int) - single.bias by decide,
    show ¬ (16 : Int) < -((single.bias : Int) + single.sb) - 1 by decide,
    show max (16 - (single.sb : Int)) (1 - (single.bias : Int) - single.sb) = -7 by decide,
    show ¬ (0 : Int) ≤ -7 by decide, show (-(-7 : Int)).toNat = 7 by decide,
    show (2 : Nat) ^ 7 = 128 by decide, hq, Nat.add_comm]
  rfl

private theorem round64_shift_grid_local (n : Nat) (s : Bool)
    (hL : 4503599627370496 ≤ n) (hU : n < 9007199254740992) :
    (Fl.roundRat ((158456325028528675187087900672 + n : Nat) : Int) 4503599627370496 s : F64) =
      Fl.packRounded false (4503599627370496 + Fl.roundQuotient n 35184372088832) (-7) := by
  let a := 158456325028528675187087900672 + n
  have hn : a ≠ 0 := by dsimp [a]; omega
  have hlog : a.log2 = 97 := by
    have hL' := (Nat.le_log2 hn).mpr (show 2 ^ 97 ≤ a by dsimp [a]; omega)
    have hU' := (Nat.log2_lt hn).mpr (show a < 2 ^ 98 by dsimp [a]; omega)
    omega
  have hE : Fl.floorLog2Rat a 4503599627370496 = 45 := by
    have h : ¬ a < 4503599627370496 * 2 ^ 45 := by dsimp [a]; omega
    simp only [Fl.floorLog2Rat, hlog, show Nat.log2 4503599627370496 = 52 by decide,
      show ((97 : Nat) : Int) - ((52 : Nat) : Int) = 45 by decide,
      show (0 : Int) ≤ 45 by decide, ite_true, show (45 : Int).toNat = 45 by decide, h, ite_false]
  have hq : Fl.roundQuotient (a * 128) 4503599627370496 =
      Fl.roundQuotient n 35184372088832 + 4503599627370496 := by
    have ha : a * 128 = (n + 4503599627370496 * 35184372088832) * 128 := by dsimp [a]; omega
    have hd : (4503599627370496 : Nat) = 35184372088832 * 128 := by decide
    rw [ha, hd, RoundTrip.roundQuotient_common_factor _ _ _ (by decide),
      roundQuotient_shift_even_local n 35184372088832 4503599627370496 (by decide) (by decide)]
  change (Fl.roundRat (a : Int) 4503599627370496 s : Fl double) = _
  simp only [Fl.roundRat, beq_iff_eq, show (4503599627370496 : Nat) ≠ 0 by decide, ite_false,
    Int.natCast_eq_zero, hn, Int.natCast_nonneg, Int.not_lt.mpr (Int.natCast_nonneg a),
    decide_false, Int.natAbs_natCast, hE,
    show ¬ (45 : Int) ≥ (double.emax : Int) - double.bias by decide,
    show ¬ (45 : Int) < -((double.bias : Int) + double.sb) - 1 by decide,
    show max (45 - (double.sb : Int)) (1 - (double.bias : Int) - double.sb) = -7 by decide,
    show ¬ (0 : Int) ≤ -7 by decide, show (-(-7 : Int)).toNat = 7 by decide,
    show (2 : Nat) ^ 7 = 128 by decide, hq, Nat.add_comm]
  rfl

private theorem shift32_props :
    let shift : F32 := FP.lit .f32 0x47800000
    shift.isfinite = true ∧ shift.signbit = false ∧ shift.toRat = (8388608, 128) := by
  have hdec := DecodedPacking.normal_bits_decode (f := single) false 8388608 143
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨hdec.1, hdec.2.1, hdec.2.2⟩

private theorem lit128_32_props :
    (FP.lit .f32 0x43000000).isfinite = true ∧
    (FP.lit .f32 0x43000000).toRat = (8388608, 65536) ∧
    (FP.lit .f32 0x43000000).signbit = false := by
  have hdec := DecodedPacking.normal_bits_decode (f := single) false 8388608 134
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨hdec.1, hdec.2.2, hdec.2.1⟩

private theorem bigF32_props_aux (frac : Nat) (hfr : frac < 2 ^ 23) (y shift : F32)
    (hy : y.isfinite = true ∧ y.signbit = false ∧ y.toRat = (((8388608 + frac : Nat) : Int), 8388608))
    (hs : shift.isfinite = true ∧ shift.signbit = false ∧ shift.toRat = (8388608, 128)) :
    let bigF := FP.sub (FP.add y shift) shift
    let q := Fl.roundQuotient (8388608 + frac) 65536
    bigF.isfinite = true ∧ bigF.signbit = false ∧
      128 * bigF.toRat.1 = (q : Int) * (bigF.toRat.2 : Int) ∧
      (FP.unsafeTrunc .i64 (FP.mul (FP.lit .f32 0x43000000) bigF)).val = (q : Int) ∧
      128 ≤ q ∧ q ≤ 256 ∧ (136 * 65536 ≤ 8388608 + frac → 136 ≤ q) ∧
      256 * (y.toRat.1 * (bigF.toRat.2 : Int) - bigF.toRat.1 * (y.toRat.2 : Int)).natAbs ≤
        y.toRat.2 * bigF.toRat.2 := by
  let z := FP.add y shift
  let bigF := FP.sub z shift
  let n : Nat := 8388608 + frac
  let q := Fl.roundQuotient n 65536
  have hq := roundQuotient_log_bounds n 65536 (by decide) (by dsimp [n]; omega) (by dsimp [n]; omega)
  -- `z = y + shift = Fl.packRounded false (8388608 + q) (-7)` via exact F64 add + F32 round!
  have hz_eq : z = Fl.packRounded false (8388608 + q) (-7) := by
    have hwy := widen_exact .f32 (by decide) y hy.1
    have hws := widen_exact .f32 (by decide) shift hs.1
    have hdyD := Binary64Zeros.finite_denominator _ hwy.1
    have hdsD := Binary64Zeros.finite_denominator _ hws.1
    have hraw : Float.F64.add (FP.toD y) (FP.toD shift) =
        Float.F64.roundRat ((549755813888 + n : Nat) : Int) 8388608 false := by
      simp only [Float.F64.add, Binary64Zeros.finite_not_nan _ hwy.1, Binary64Zeros.finite_not_nan _ hws.1,
        Binary64Zeros.finite_not_inf _ hwy.1, Binary64Zeros.finite_not_inf _ hws.1, Bool.false_eq_true,
        ite_false, hwy.2.1, hws.2.1, hy.2.1, hs.2.1, Bool.and_self]
      apply raw64_ratios_round_equal false (Nat.mul_pos hdyD hdsD) (by decide : 0 < 8388608)
      have h1 : ((Float.F64.toRat (FP.toD y)).1 * ((Float.F64.toRat (FP.toD shift)).2 : Int) +
          (Float.F64.toRat (FP.toD shift)).1 * ((Float.F64.toRat (FP.toD y)).2 : Int)) * ((8388608 : Nat) : Int) =
          ((Float.F64.toRat (FP.toD y)).1 * (y.toRat.2 : Int)) * ((Float.F64.toRat (FP.toD shift)).2 : Int) +
          ((Float.F64.toRat (FP.toD shift)).1 * (shift.toRat.2 : Int)) * ((Float.F64.toRat (FP.toD y)).2 : Int) * 65536 := by
        rw [hy.2.2, hs.2.2]; dsimp only
        rw [Int.add_mul]
        congr 1
        · ac_rfl
        · rw [natCast_8388608, natCast_128, show (8388608 : Int) = 128 * 65536 by decide]; ac_rfl
      rw [h1, hwy.2.2.2, hws.2.2.2, hy.2.2, hs.2.2]; dsimp only
      simp only [Int.natCast_mul, Int.natCast_add, natCast_8388608, natCast_549755813888, n]
      have : ((8388608 + (frac : Int)) * ((Float.F64.toRat (FP.toD y)).2 : Int) * ((Float.F64.toRat (FP.toD shift)).2 : Int) +
          8388608 * ((Float.F64.toRat (FP.toD shift)).2 : Int) * ((Float.F64.toRat (FP.toD y)).2 : Int) * 65536) =
          (549755813888 + (8388608 + (frac : Int))) * (((Float.F64.toRat (FP.toD y)).2 : Int) * ((Float.F64.toRat (FP.toD shift)).2 : Int)) := by
        have hA : (8388608 + (frac : Int)) * ((Float.F64.toRat (FP.toD y)).2 : Int) * ((Float.F64.toRat (FP.toD shift)).2 : Int) =
            (8388608 + (frac : Int)) * (((Float.F64.toRat (FP.toD y)).2 : Int) * ((Float.F64.toRat (FP.toD shift)).2 : Int)) := by ac_rfl
        have hB : 8388608 * ((Float.F64.toRat (FP.toD shift)).2 : Int) * ((Float.F64.toRat (FP.toD y)).2 : Int) * 65536 =
            549755813888 * (((Float.F64.toRat (FP.toD y)).2 : Int) * ((Float.F64.toRat (FP.toD shift)).2 : Int)) := by
          rw [show (549755813888 : Int) = 8388608 * 65536 by decide]; ac_rfl
        rw [hA, hB, ← Int.add_mul]; congr 1; omega
      exact this
    have hex64 := round_dyadic_neg .f64 (549755813888 + n) 23 false
      (by change 549755813888 + n < 9007199254740992; dsimp [n]; omega) (by decide) (by decide)
    rw [show (2 ^ 23 : Nat) = 8388608 from rfl] at hex64
    have hof : Fl.ofF64 (Float.F64.roundRat ((549755813888 + n : Nat) : Int) 8388608 false) =
        Fl.roundRat ((549755813888 + n : Nat) : Int) 8388608 false := by
      apply FloatOperations.ofF64_roundRat_above_underflow _ _ _ (by decide) (by dsimp [n]; omega)
      have hge := RationalOrder.floorLog2Rat_nonnegative (549755813888 + n) 8388608 (by dsimp [n]; omega)
      change -1075 ≤ Fl.floorLog2Rat (549755813888 + n) 8388608; omega
    have hfl_fin : (Fl.ofF64 (Float.F64.add (FP.toD y) (FP.toD shift))).isfinite = true := by
      rw [hraw, hof]; exact hex64.1
    have hz_conv : z = Fl.roundRat (Fl.ofF64 (Float.F64.add (FP.toD y) (FP.toD shift))).toRat.1
        (Fl.ofF64 (Float.F64.add (FP.toD y) (FP.toD shift))).toRat.2
        (Fl.ofF64 (Float.F64.add (FP.toD y) (FP.toD shift))).signbit := by
      change FP.ofD (Float.F64.add (FP.toD y) (FP.toD shift)) = _
      unfold FP.ofD Fl.convert
      simp only [show (FTy.f32.fmt == double) = false by decide, Bool.false_eq_true, ite_false,
        UnitValue.finite_not_nan _ hfl_fin, DivisionZero.finite_not_inf _ hfl_fin]
    rw [hz_conv, hraw, hof]
    have hrat_eq := RoundBound.ratios_round_equal (f := single)
      (Fl.roundRat ((549755813888 + n : Nat) : Int) 8388608 false : F64).signbit
      (finite_den_pos _ hex64.1) (by decide) hex64.2
    exact hrat_eq.trans (round32_shift_grid_local n _ (by dsimp [n]; omega) (by dsimp [n]; omega))
  have hz_fin : z.isfinite = true := by
    rw [hz_eq]
    exact RationalFinite.packRounded_finite_no_carry .f32 false (8388608 + q) (-7)
      (by change 8388608 + q < 16777216; omega) (by decide) (by decide)
  have hz_rat : z.toRat = (((8388608 + q : Nat) : Int), 128) := by
    rw [hz_eq]
    exact DecodedPacking.packRounded_toRat_no_carry (f := single) false (8388608 + q) (-7)
      (by omega) (by change 8388608 + q < 16777216; omega) (by decide) (by decide)
      (Or.inl (by change 8388608 ≤ 8388608 + q; omega))
  -- Now `bigF = FP.sub z shift = Fl.roundRat q 128 _` is EXACT!
  have hbigF_eq : bigF = Fl.roundRat (q : Int) 128 false := by
    have hwz := widen_exact .f32 (by decide) z hz_fin
    have hws := widen_exact .f32 (by decide) shift hs.1
    have hns := raw64_neg_props (FP.toD shift) hws.1
    have hdzD := Binary64Zeros.finite_denominator _ hwz.1
    have hdsD := Binary64Zeros.finite_denominator _ hws.1
    have hraw : Float.F64.sub (FP.toD z) (FP.toD shift) = Float.F64.roundRat (q : Int) 128 (z.signbit && !shift.signbit) := by
      simp only [Float.F64.sub, Float.F64.add, Binary64Zeros.finite_not_nan _ hwz.1,
        Binary64Zeros.finite_not_nan _ hws.1, Binary64Zeros.finite_not_inf _ hwz.1,
        hns.2.1, hns.2.2.1, Bool.false_eq_true, ite_false, hwz.2.1, hns.2.2.2.1, hws.2.1,
        hns.2.2.2.2.1, hns.2.2.2.2.2]
      apply raw64_ratios_round_equal _ (Nat.mul_pos hdzD hdsD) (by decide : 0 < 128)
      have h1 : ((Float.F64.toRat (FP.toD z)).1 * ((Float.F64.toRat (FP.toD shift)).2 : Int) +
          -(Float.F64.toRat (FP.toD shift)).1 * ((Float.F64.toRat (FP.toD z)).2 : Int)) * ((128 : Nat) : Int) =
          ((Float.F64.toRat (FP.toD z)).1 * (z.toRat.2 : Int)) * ((Float.F64.toRat (FP.toD shift)).2 : Int) -
          ((Float.F64.toRat (FP.toD shift)).1 * (shift.toRat.2 : Int)) * ((Float.F64.toRat (FP.toD z)).2 : Int) := by
        rw [hz_rat, hs.2.2]; dsimp only
        rw [Int.add_mul, Int.neg_mul, Int.neg_mul, ← Int.sub_eq_add_neg]; congr 1 <;> ac_rfl
      rw [h1, hwz.2.2.2, hws.2.2.2, hz_rat, hs.2.2]; dsimp only
      simp only [Int.natCast_mul, Int.natCast_add, natCast_8388608]
      have hA : (8388608 + (q : Int)) * ((Float.F64.toRat (FP.toD z)).2 : Int) * ((Float.F64.toRat (FP.toD shift)).2 : Int) =
          (8388608 + (q : Int)) * (((Float.F64.toRat (FP.toD z)).2 : Int) * ((Float.F64.toRat (FP.toD shift)).2 : Int)) := by ac_rfl
      have hB : 8388608 * ((Float.F64.toRat (FP.toD shift)).2 : Int) * ((Float.F64.toRat (FP.toD z)).2 : Int) =
          8388608 * (((Float.F64.toRat (FP.toD z)).2 : Int) * ((Float.F64.toRat (FP.toD shift)).2 : Int)) := by ac_rfl
      rw [hA, hB, ← Int.sub_mul]; congr 1; omega
    have hex64 := round_dyadic_neg .f64 q 7 (z.signbit && !shift.signbit)
      (by change q < 9007199254740992; omega) (by decide) (by decide)
    rw [show (2 ^ 7 : Nat) = 128 from rfl] at hex64
    have hof : Fl.ofF64 (Float.F64.roundRat (q : Int) 128 (z.signbit && !shift.signbit)) =
        Fl.roundRat (q : Int) 128 (z.signbit && !shift.signbit) := by
      apply FloatOperations.ofF64_roundRat_above_underflow _ _ _ (by decide) (by omega)
      have hge := RationalOrder.floorLog2Rat_nonnegative q 128 (by omega)
      change -1075 ≤ Fl.floorLog2Rat q 128; omega
    have hfl_fin : (Fl.ofF64 (Float.F64.sub (FP.toD z) (FP.toD shift))).isfinite = true := by
      rw [hraw, hof]; exact hex64.1
    have hb_conv : bigF = Fl.roundRat (Fl.ofF64 (Float.F64.sub (FP.toD z) (FP.toD shift))).toRat.1
        (Fl.ofF64 (Float.F64.sub (FP.toD z) (FP.toD shift))).toRat.2
        (Fl.ofF64 (Float.F64.sub (FP.toD z) (FP.toD shift))).signbit := by
      change FP.ofD (Float.F64.sub (FP.toD z) (FP.toD shift)) = _
      unfold FP.ofD Fl.convert
      simp only [show (FTy.f32.fmt == double) = false by decide, Bool.false_eq_true, ite_false,
        UnitValue.finite_not_nan _ hfl_fin, DivisionZero.finite_not_inf _ hfl_fin]
    rw [hb_conv, hraw, hof]
    have hrat_eq := RoundBound.ratios_round_equal (f := single)
      (Fl.roundRat (q : Int) 128 (z.signbit && !shift.signbit) : F64).signbit
      (finite_den_pos _ hex64.1) (by decide) hex64.2
    exact hrat_eq.trans (roundRat_sign_irrel (f := single) (q : Int) 128 _ false (by omega) (by decide))
  have hF_ex := round_dyadic_neg .f32 q 7 false (by change q < 16777216; omega) (by decide) (by decide)
  rw [show (2 ^ 7 : Nat) = 128 from rfl] at hF_ex
  have hF_fin : bigF.isfinite = true := by rw [hbigF_eq]; exact hF_ex.1
  have hF_rat : 128 * bigF.toRat.1 = (q : Int) * (bigF.toRat.2 : Int) := by
    rw [hbigF_eq]; simpa only [Int.mul_comm, natCast_128] using hF_ex.2
  have hF_sign : bigF.signbit = false := by
    rw [hbigF_eq]
    have hc := RationalRounding.roundRat_class .f32 (q : Int) 128 false (by decide)
    exact hc.2.trans (by simp [show ¬ (q : Int) < 0 by omega])
  have htrunc : (FP.unsafeTrunc .i64 (FP.mul (FP.lit .f32 0x43000000) bigF)).val = (q : Int) := by
    have h128 := lit128_32_props
    have hmul_eq : FP.mul (FP.lit .f32 0x43000000) bigF = Fl.roundRat (q : Int) 1 false := by
      rw [RoundBound.mul32_eq_roundRat _ _ h128.1 hF_fin, h128.2.2, hF_sign, bne_self_eq_false]
      apply RoundBound.ratios_round_equal (f := single) false
        (Nat.mul_pos (by decide) (finite_den_pos bigF hF_fin)) (by decide)
      rw [h128.2.1]; dsimp only; simp only [Int.natCast_mul, natCast_65536, natCast_1, Int.mul_one]
      have : 8388608 * bigF.toRat.1 = 65536 * (128 * bigF.toRat.1) := by omega
      rw [this, hF_rat]; ac_rfl
    have hr := IntegerRounding.roundRat_integer .f32 (q : Int) false (by change q ≤ 16777216; omega)
    rw [← hmul_eq] at hr
    have hd := Int.natCast_pos.mpr (finite_den_pos _ hr.1)
    change wrapInt .i64 ((FP.mul (FP.lit .f32 0x43000000) bigF).toRat.1.tdiv
      ((FP.mul (FP.lit .f32 0x43000000) bigF).toRat.2 : Int)) = q
    rw [hr.2, Int.mul_tdiv_cancel _ (Int.ne_of_gt hd)]
    exact wrapInt_of_inRange .i64 q (by change -9223372036854775808 ≤ (q : Int) ∧ (q : Int) ≤ 9223372036854775807; omega)
  have hdiff : 256 * (y.toRat.1 * (bigF.toRat.2 : Int) - bigF.toRat.1 * (y.toRat.2 : Int)).natAbs ≤
      y.toRat.2 * bigF.toRat.2 := by
    have he := RationalRounding.roundQuotient_half_error n 65536 (by decide)
    rw [hy.2.2]; dsimp only
    have hmul : 256 * ((((8388608 + frac : Nat) : Int) * (bigF.toRat.2 : Int) - bigF.toRat.1 * 8388608)) =
        (2 * (n : Int) - 2 * (q : Int) * 65536) * 128 * (bigF.toRat.2 : Int) := by
      have h1 : 256 * (bigF.toRat.1 * 8388608) = (128 * bigF.toRat.1) * 16777216 := by omega
      rw [Int.mul_sub, h1, hF_rat]
      have hL1 : 256 * (((8388608 + frac : Nat) : Int) * (bigF.toRat.2 : Int)) =
          (256 * (n : Int)) * (bigF.toRat.2 : Int) := by dsimp only [n]; ac_rfl
      have hL2 : (q : Int) * (bigF.toRat.2 : Int) * 16777216 = ((q : Int) * 16777216) * (bigF.toRat.2 : Int) := by ac_rfl
      rw [hL1, hL2, ← Int.sub_mul]; congr 1; omega
    have hbd : ((2 * (n : Int) - 2 * (q : Int) * 65536).natAbs : Int) ≤ 65536 := by omega
    have h2 : (256 * ((((8388608 + frac : Nat) : Int) * (bigF.toRat.2 : Int) - bigF.toRat.1 * 8388608).natAbs) : Int) =
        ((2 * (n : Int) - 2 * (q : Int) * 65536).natAbs : Int) * 128 * (bigF.toRat.2 : Int) := by
      have habs := congrArg Int.natAbs hmul
      simp only [Int.natAbs_mul, Int.natAbs_natCast, show (256 : Int).natAbs = 256 by decide,
        show (128 : Int).natAbs = 128 by decide] at habs
      have hI := congrArg (fun k : Nat => (k : Int)) habs
      simpa only [Int.natCast_mul, natCast_256, natCast_128] using hI
    have h3 : (256 * ((((8388608 + frac : Nat) : Int) * (bigF.toRat.2 : Int) - bigF.toRat.1 * 8388608).natAbs) : Int) ≤
        8388608 * (bigF.toRat.2 : Int) := by
      rw [h2]
      have hstep := Int.mul_le_mul_of_nonneg_right
        (Int.mul_le_mul_of_nonneg_right hbd (by decide : (0 : Int) ≤ 128)) (Int.natCast_nonneg bigF.toRat.2)
      simpa only [show (65536 : Int) * 128 = 8388608 by decide] using hstep
    rw [← natCast_256, ← Int.natCast_mul, ← natCast_8388608, ← Int.natCast_mul] at h3
    exact Int.ofNat_le.mp h3
  exact ⟨hF_fin, hF_sign, hF_rat, htrunc, hq.1, hq.2.1, hq.2.2, hdiff⟩

private theorem bigF32_props (frac : Nat) (hfr : frac < 2 ^ 23) :
    let y : F32 := FP.lit .f32 (frac + 0x3f800000)
    let shift : F32 := FP.lit .f32 0x47800000
    let bigF := FP.sub (FP.add y shift) shift
    let q := Fl.roundQuotient (8388608 + frac) 65536
    bigF.isfinite = true ∧ bigF.signbit = false ∧
      128 * bigF.toRat.1 = (q : Int) * (bigF.toRat.2 : Int) ∧
      (FP.unsafeTrunc .i64 (FP.mul (FP.lit .f32 0x43000000) bigF)).val = (q : Int) ∧
      128 ≤ q ∧ q ≤ 256 ∧ (136 * 65536 ≤ 8388608 + frac → 136 ≤ q) ∧
      256 * (y.toRat.1 * (bigF.toRat.2 : Int) - bigF.toRat.1 * (y.toRat.2 : Int)).natAbs ≤
        y.toRat.2 * bigF.toRat.2 :=
  bigF32_props_aux frac hfr (FP.lit .f32 (frac + 0x3f800000)) (FP.lit .f32 0x47800000)
    (norm32_toRat frac hfr) shift32_props

private theorem shift64_props :
    let shift : F64 := FP.lit .f64 0x42c0000000000000
    shift.isfinite = true ∧ shift.signbit = false ∧ shift.toRat = (4503599627370496, 128) := by
  have hdec := DecodedPacking.normal_bits_decode (f := double) false 4503599627370496 1068
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨hdec.1, hdec.2.1, hdec.2.2⟩

private theorem lit128_64_props :
    (FP.lit .f64 0x4060000000000000).isfinite = true ∧
    (FP.lit .f64 0x4060000000000000).toRat = (4503599627370496, 35184372088832) ∧
    (FP.lit .f64 0x4060000000000000).signbit = false := by
  have hdec := DecodedPacking.normal_bits_decode (f := double) false 4503599627370496 1030
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨hdec.1, hdec.2.2, hdec.2.1⟩

private theorem bigF64_props_aux (frac : Nat) (hfr : frac < 2 ^ 52) (y shift : F64)
    (hy : y.isfinite = true ∧ y.signbit = false ∧
      y.toRat = (((4503599627370496 + frac : Nat) : Int), 4503599627370496))
    (hs : shift.isfinite = true ∧ shift.signbit = false ∧ shift.toRat = (4503599627370496, 128)) :
    let bigF := FP.sub (FP.add y shift) shift
    let q := Fl.roundQuotient (4503599627370496 + frac) 35184372088832
    bigF.isfinite = true ∧ bigF.signbit = false ∧
      128 * bigF.toRat.1 = (q : Int) * (bigF.toRat.2 : Int) ∧
      (FP.unsafeTrunc .i64 (FP.mul (FP.lit .f64 0x4060000000000000) bigF)).val = (q : Int) ∧
      128 ≤ q ∧ q ≤ 256 ∧ (136 * 35184372088832 ≤ 4503599627370496 + frac → 136 ≤ q) ∧
      256 * (y.toRat.1 * (bigF.toRat.2 : Int) - bigF.toRat.1 * (y.toRat.2 : Int)).natAbs ≤
        y.toRat.2 * bigF.toRat.2 := by
  let z := FP.add y shift
  let bigF := FP.sub z shift
  let n : Nat := 4503599627370496 + frac
  let q := Fl.roundQuotient n 35184372088832
  have hq := roundQuotient_log_bounds n 35184372088832 (by decide) (by dsimp [n]; omega) (by dsimp [n]; omega)
  have hz_eq : z = Fl.packRounded false (4503599627370496 + q) (-7) := by
    have hwy := widen_exact .f64 (by decide) y hy.1
    have hws := widen_exact .f64 (by decide) shift hs.1
    have hdyD := Binary64Zeros.finite_denominator _ hwy.1
    have hdsD := Binary64Zeros.finite_denominator _ hws.1
    have hraw : Float.F64.add (FP.toD y) (FP.toD shift) =
        Float.F64.roundRat ((158456325028528675187087900672 + n : Nat) : Int) 4503599627370496 false := by
      simp only [Float.F64.add, Binary64Zeros.finite_not_nan _ hwy.1, Binary64Zeros.finite_not_nan _ hws.1,
        Binary64Zeros.finite_not_inf _ hwy.1, Binary64Zeros.finite_not_inf _ hws.1, Bool.false_eq_true,
        ite_false, hwy.2.1, hws.2.1, hy.2.1, hs.2.1, Bool.and_self]
      apply raw64_ratios_round_equal false (Nat.mul_pos hdyD hdsD) (by decide : 0 < 4503599627370496)
      have h1 : ((Float.F64.toRat (FP.toD y)).1 * ((Float.F64.toRat (FP.toD shift)).2 : Int) +
          (Float.F64.toRat (FP.toD shift)).1 * ((Float.F64.toRat (FP.toD y)).2 : Int)) * ((4503599627370496 : Nat) : Int) =
          ((Float.F64.toRat (FP.toD y)).1 * (y.toRat.2 : Int)) * ((Float.F64.toRat (FP.toD shift)).2 : Int) +
          ((Float.F64.toRat (FP.toD shift)).1 * (shift.toRat.2 : Int)) * ((Float.F64.toRat (FP.toD y)).2 : Int) * 35184372088832 := by
        rw [hy.2.2, hs.2.2]; dsimp only; rw [Int.add_mul]
        congr 1
        · ac_rfl
        · rw [natCast_4503599627370496, natCast_128, show (4503599627370496 : Int) = 128 * 35184372088832 by decide]; ac_rfl
      rw [h1, hwy.2.2.2, hws.2.2.2, hy.2.2, hs.2.2]; dsimp only
      simp only [Int.natCast_mul, Int.natCast_add, natCast_4503599627370496, natCast_158456325028528675187087900672, n]
      have hA : (4503599627370496 + (frac : Int)) * ((Float.F64.toRat (FP.toD y)).2 : Int) *
          ((Float.F64.toRat (FP.toD shift)).2 : Int) =
          (4503599627370496 + (frac : Int)) *
          (((Float.F64.toRat (FP.toD y)).2 : Int) * ((Float.F64.toRat (FP.toD shift)).2 : Int)) := by ac_rfl
      have hB : 4503599627370496 * ((Float.F64.toRat (FP.toD shift)).2 : Int) *
          ((Float.F64.toRat (FP.toD y)).2 : Int) * 35184372088832 =
          158456325028528675187087900672 *
          (((Float.F64.toRat (FP.toD y)).2 : Int) * ((Float.F64.toRat (FP.toD shift)).2 : Int)) := by
        rw [show (158456325028528675187087900672 : Int) = 4503599627370496 * 35184372088832 by decide]; ac_rfl
      rw [hA, hB, ← Int.add_mul]; congr 1; omega
    change FP.ofD (Float.F64.add (FP.toD y) (FP.toD shift)) = _
    rw [ofD64, hraw]
    have hof : Fl.ofF64 (Float.F64.roundRat ((158456325028528675187087900672 + n : Nat) : Int) 4503599627370496 false) =
        Fl.roundRat ((158456325028528675187087900672 + n : Nat) : Int) 4503599627370496 false := by
      apply FloatOperations.ofF64_roundRat_above_underflow _ _ _ (by decide) (by dsimp [n]; omega)
      have hge := RationalOrder.floorLog2Rat_nonnegative (158456325028528675187087900672 + n) 4503599627370496
        (by dsimp [n]; omega)
      change -1075 ≤ Fl.floorLog2Rat (158456325028528675187087900672 + n) 4503599627370496; omega
    exact hof.trans (round64_shift_grid_local n false (by dsimp [n]; omega) (by dsimp [n]; omega))
  have hz_fin : z.isfinite = true := by
    rw [hz_eq]
    exact RationalFinite.packRounded_finite_no_carry .f64 false (4503599627370496 + q) (-7)
      (by change 4503599627370496 + q < 9007199254740992; omega) (by decide) (by decide)
  have hz_rat : z.toRat = (((4503599627370496 + q : Nat) : Int), 128) := by
    rw [hz_eq]
    exact DecodedPacking.packRounded_toRat_no_carry (f := double) false (4503599627370496 + q) (-7)
      (by omega) (by change 4503599627370496 + q < 9007199254740992; omega) (by decide) (by decide)
      (Or.inl (by change 4503599627370496 ≤ 4503599627370496 + q; omega))
  have hbigF_eq : bigF = Fl.roundRat (q : Int) 128 false := by
    have hwz := widen_exact .f64 (by decide) z hz_fin
    have hws := widen_exact .f64 (by decide) shift hs.1
    have hns := raw64_neg_props (FP.toD shift) hws.1
    have hdzD := Binary64Zeros.finite_denominator _ hwz.1
    have hdsD := Binary64Zeros.finite_denominator _ hws.1
    have hraw : Float.F64.sub (FP.toD z) (FP.toD shift) = Float.F64.roundRat (q : Int) 128 (z.signbit && !shift.signbit) := by
      simp only [Float.F64.sub, Float.F64.add, Binary64Zeros.finite_not_nan _ hwz.1,
        Binary64Zeros.finite_not_nan _ hws.1, Binary64Zeros.finite_not_inf _ hwz.1,
        hns.2.1, hns.2.2.1, Bool.false_eq_true, ite_false, hwz.2.1, hns.2.2.2.1, hws.2.1,
        hns.2.2.2.2.1, hns.2.2.2.2.2]
      apply raw64_ratios_round_equal _ (Nat.mul_pos hdzD hdsD) (by decide : 0 < 128)
      have h1 : ((Float.F64.toRat (FP.toD z)).1 * ((Float.F64.toRat (FP.toD shift)).2 : Int) +
          -(Float.F64.toRat (FP.toD shift)).1 * ((Float.F64.toRat (FP.toD z)).2 : Int)) * ((128 : Nat) : Int) =
          ((Float.F64.toRat (FP.toD z)).1 * (z.toRat.2 : Int)) * ((Float.F64.toRat (FP.toD shift)).2 : Int) -
          ((Float.F64.toRat (FP.toD shift)).1 * (shift.toRat.2 : Int)) * ((Float.F64.toRat (FP.toD z)).2 : Int) := by
        rw [hz_rat, hs.2.2]; dsimp only
        rw [Int.add_mul, Int.neg_mul, Int.neg_mul, ← Int.sub_eq_add_neg]; congr 1 <;> ac_rfl
      rw [h1, hwz.2.2.2, hws.2.2.2, hz_rat, hs.2.2]; dsimp only
      simp only [Int.natCast_mul, Int.natCast_add, natCast_4503599627370496]
      have hA : (4503599627370496 + (q : Int)) * ((Float.F64.toRat (FP.toD z)).2 : Int) *
          ((Float.F64.toRat (FP.toD shift)).2 : Int) =
          (4503599627370496 + (q : Int)) * (((Float.F64.toRat (FP.toD z)).2 : Int) *
          ((Float.F64.toRat (FP.toD shift)).2 : Int)) := by ac_rfl
      have hB : 4503599627370496 * ((Float.F64.toRat (FP.toD shift)).2 : Int) *
          ((Float.F64.toRat (FP.toD z)).2 : Int) =
          4503599627370496 * (((Float.F64.toRat (FP.toD z)).2 : Int) *
          ((Float.F64.toRat (FP.toD shift)).2 : Int)) := by ac_rfl
      rw [hA, hB, ← Int.sub_mul]; congr 1; omega
    have hsame : Float.F64.roundRat (q : Int) 128 (z.signbit && !shift.signbit) =
        Float.F64.roundRat (q : Int) 128 false :=
      raw64_roundRat_sign_irrel (q : Int) 128 _ false (by omega) (by decide)
    change FP.ofD (Float.F64.sub (FP.toD z) (FP.toD shift)) = _
    rw [ofD64, hraw, hsame]
    apply FloatOperations.ofF64_roundRat_above_underflow _ _ _ (by decide) (by omega)
    have hge := RationalOrder.floorLog2Rat_nonnegative q 128 (by omega)
    change -1075 ≤ Fl.floorLog2Rat q 128; omega
  have hF_ex := round_dyadic_neg .f64 q 7 false (by change q < 9007199254740992; omega) (by decide) (by decide)
  rw [show (2 ^ 7 : Nat) = 128 from rfl] at hF_ex
  have hF_fin : bigF.isfinite = true := by rw [hbigF_eq]; exact hF_ex.1
  have hF_rat : 128 * bigF.toRat.1 = (q : Int) * (bigF.toRat.2 : Int) := by
    rw [hbigF_eq]; simpa only [Int.mul_comm, natCast_128] using hF_ex.2
  have hF_sign : bigF.signbit = false := by
    rw [hbigF_eq]
    have hc := RationalRounding.roundRat_class .f64 (q : Int) 128 false (by decide)
    exact hc.2.trans (by simp [show ¬ (q : Int) < 0 by omega])
  have htrunc : (FP.unsafeTrunc .i64 (FP.mul (FP.lit .f64 0x4060000000000000) bigF)).val = (q : Int) := by
    have h128 := lit128_64_props
    have hmul_eq : FP.mul (FP.lit .f64 0x4060000000000000) bigF = Fl.roundRat (q : Int) 1 false := by
      have hw128 := widen_exact .f64 (by decide) (FP.lit .f64 0x4060000000000000) h128.1
      have hwf := widen_exact .f64 (by decide) bigF hF_fin
      have hd1 := Binary64Zeros.finite_denominator _ hw128.1
      have hd2 := Binary64Zeros.finite_denominator _ hwf.1
      change FP.ofD (Float.F64.mul (FP.toD (FP.lit .f64 0x4060000000000000)) (FP.toD bigF)) = _
      rw [ofD64]
      have hraw : Float.F64.mul (FP.toD (FP.lit .f64 0x4060000000000000)) (FP.toD bigF) =
          Float.F64.roundRat (q : Int) 1 false := by
        simp only [Float.F64.mul, Binary64Zeros.finite_not_nan _ hw128.1, Binary64Zeros.finite_not_nan _ hwf.1,
          Binary64Zeros.finite_not_inf _ hw128.1, Binary64Zeros.finite_not_inf _ hwf.1, Bool.false_eq_true,
          ite_false, hw128.2.1, hwf.2.1, h128.2.2, hF_sign, bne_self_eq_false]
        apply raw64_ratios_round_equal false (Nat.mul_pos hd1 hd2) (by decide : 0 < 1)
        have h1 : (Float.F64.toRat (FP.toD (FP.lit .f64 0x4060000000000000))).1 *
            (Float.F64.toRat (FP.toD bigF)).1 * ((1 : Nat) : Int) * (35184372088832 * (bigF.toRat.2 : Int)) =
            ((Float.F64.toRat (FP.toD (FP.lit .f64 0x4060000000000000))).1 * ((FP.lit .f64 0x4060000000000000).toRat.2 : Int)) *
            ((Float.F64.toRat (FP.toD bigF)).1 * (bigF.toRat.2 : Int)) := by
          rw [h128.2.1]; dsimp only; rw [natCast_1, Int.mul_one, natCast_35184372088832]; ac_rfl
        have hpos_scale : (35184372088832 * (bigF.toRat.2 : Int)) ≠ 0 := by
          have := finite_den_pos bigF hF_fin; omega
        apply Int.eq_of_mul_eq_mul_right hpos_scale
        rw [h1, hw128.2.2.2, hwf.2.2.2, h128.2.1]; dsimp only
        simp only [Int.natCast_mul]
        have h2 : 4503599627370496 * ((Float.F64.toRat (FP.toD (FP.lit .f64 0x4060000000000000))).2 : Int) *
            (bigF.toRat.1 * ((Float.F64.toRat (FP.toD bigF)).2 : Int)) =
            (128 * bigF.toRat.1) * (35184372088832 *
            (((Float.F64.toRat (FP.toD (FP.lit .f64 0x4060000000000000))).2 : Int) *
              ((Float.F64.toRat (FP.toD bigF)).2 : Int))) := by
          rw [show (4503599627370496 : Int) = 128 * 35184372088832 by decide]; ac_rfl
        rw [h2, hF_rat]; ac_rfl
      rw [hraw]
      apply FloatOperations.ofF64_roundRat_above_underflow _ _ _ (by decide) (by omega)
      have hge := RationalOrder.floorLog2Rat_nonnegative q 1 (by omega)
      change -1075 ≤ Fl.floorLog2Rat q 1; omega
    have hr := IntegerRounding.roundRat_integer .f64 (q : Int) false (by change q ≤ 9007199254740992; omega)
    rw [← hmul_eq] at hr
    have hd := Int.natCast_pos.mpr (finite_den_pos _ hr.1)
    change wrapInt .i64 ((FP.mul (FP.lit .f64 0x4060000000000000) bigF).toRat.1.tdiv
      ((FP.mul (FP.lit .f64 0x4060000000000000) bigF).toRat.2 : Int)) = q
    rw [hr.2, Int.mul_tdiv_cancel _ (Int.ne_of_gt hd)]
    exact wrapInt_of_inRange .i64 q (by change -9223372036854775808 ≤ (q : Int) ∧ (q : Int) ≤ 9223372036854775807; omega)
  have hdiff : 256 * (y.toRat.1 * (bigF.toRat.2 : Int) - bigF.toRat.1 * (y.toRat.2 : Int)).natAbs ≤
      y.toRat.2 * bigF.toRat.2 := by
    have he := RationalRounding.roundQuotient_half_error n 35184372088832 (by decide)
    rw [hy.2.2]; dsimp only
    have hmul : 256 * ((((4503599627370496 + frac : Nat) : Int) * (bigF.toRat.2 : Int) -
        bigF.toRat.1 * 4503599627370496)) =
        (2 * (n : Int) - 2 * (q : Int) * 35184372088832) * 128 * (bigF.toRat.2 : Int) := by
      have h1 : 256 * (bigF.toRat.1 * 4503599627370496) = (128 * bigF.toRat.1) * 9007199254740992 := by omega
      rw [Int.mul_sub, h1, hF_rat]
      have hL1 : 256 * (((4503599627370496 + frac : Nat) : Int) * (bigF.toRat.2 : Int)) =
          (256 * (n : Int)) * (bigF.toRat.2 : Int) := by dsimp only [n]; ac_rfl
      have hL2 : (q : Int) * (bigF.toRat.2 : Int) * 9007199254740992 =
          ((q : Int) * 9007199254740992) * (bigF.toRat.2 : Int) := by ac_rfl
      rw [hL1, hL2, ← Int.sub_mul]; congr 1; omega
    have hbd : ((2 * (n : Int) - 2 * (q : Int) * 35184372088832).natAbs : Int) ≤ 35184372088832 := by omega
    have h2 : (256 * ((((4503599627370496 + frac : Nat) : Int) * (bigF.toRat.2 : Int) -
        bigF.toRat.1 * 4503599627370496).natAbs) : Int) =
        ((2 * (n : Int) - 2 * (q : Int) * 35184372088832).natAbs : Int) * 128 * (bigF.toRat.2 : Int) := by
      have habs := congrArg Int.natAbs hmul
      simp only [Int.natAbs_mul, Int.natAbs_natCast, show (256 : Int).natAbs = 256 by decide,
        show (128 : Int).natAbs = 128 by decide] at habs
      have hI := congrArg (fun k : Nat => (k : Int)) habs
      simpa only [Int.natCast_mul, natCast_256, natCast_128] using hI
    have h3 : (256 * ((((4503599627370496 + frac : Nat) : Int) * (bigF.toRat.2 : Int) -
        bigF.toRat.1 * 4503599627370496).natAbs) : Int) ≤ 4503599627370496 * (bigF.toRat.2 : Int) := by
      rw [h2]
      have hstep := Int.mul_le_mul_of_nonneg_right
        (Int.mul_le_mul_of_nonneg_right hbd (by decide : (0 : Int) ≤ 128)) (Int.natCast_nonneg bigF.toRat.2)
      simpa only [show (35184372088832 : Int) * 128 = 4503599627370496 by decide] using hstep
    rw [← natCast_256, ← Int.natCast_mul, ← natCast_4503599627370496, ← Int.natCast_mul] at h3
    exact Int.ofNat_le.mp h3
  exact ⟨hF_fin, hF_sign, hF_rat, htrunc, hq.1, hq.2.1, hq.2.2, hdiff⟩

private theorem bigF64_props (frac : Nat) (hfr : frac < 2 ^ 52) :
    let y : F64 := FP.lit .f64 (frac + 0x3ff0000000000000)
    let shift : F64 := FP.lit .f64 0x42c0000000000000
    let bigF := FP.sub (FP.add y shift) shift
    let q := Fl.roundQuotient (4503599627370496 + frac) 35184372088832
    bigF.isfinite = true ∧ bigF.signbit = false ∧
      128 * bigF.toRat.1 = (q : Int) * (bigF.toRat.2 : Int) ∧
      (FP.unsafeTrunc .i64 (FP.mul (FP.lit .f64 0x4060000000000000) bigF)).val = (q : Int) ∧
      128 ≤ q ∧ q ≤ 256 ∧ (136 * 35184372088832 ≤ 4503599627370496 + frac → 136 ≤ q) ∧
      256 * (y.toRat.1 * (bigF.toRat.2 : Int) - bigF.toRat.1 * (y.toRat.2 : Int)).natAbs ≤
        y.toRat.2 * bigF.toRat.2 :=
  bigF64_props_aux frac hfr (FP.lit .f64 (frac + 0x3ff0000000000000)) (FP.lit .f64 0x42c0000000000000)
    (norm64_toRat frac hfr) shift64_props


/-! ## Interval arithmetic helpers for `log` and `log1p` -/

private def InBand {T : FTy} (lo hi : Int) (D : Nat) (x : FV T) : Prop :=
  x.isfinite = true ∧ lo * (x.toRat.2 : Int) ≤ (D : Int) * x.toRat.1 ∧
    (D : Int) * x.toRat.1 ≤ hi * (x.toRat.2 : Int)

private instance {T : FTy} (lo hi : Int) (D : Nat) (x : FV T) : Decidable (InBand lo hi D x) := by
  unfold InBand; infer_instance

private theorem InBand.signbit_false {T : FTy} {lo hi : Int} {D : Nat} {x : FV T}
    (hx : InBand lo hi D x) (hD : 0 < D) (hlo : 0 < lo) : x.signbit = false := by
  have hd := Int.natCast_pos.mpr (finite_den_pos x hx.1)
  have hpos : 0 < x.toRat.1 := by
    have h1 := Int.mul_pos hlo hd
    have h2 := hx.2.1
    refine Classical.byContradiction (fun hle => ?_)
    have h3 : (D : Int) * x.toRat.1 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    omega
  cases hs : x.signbit
  · rfl
  · have := (finite_numerator_sign x hx.1).2 hs; omega

private theorem InBand.weaken {T : FTy} {lo hi lo' hi' : Int} {D : Nat} {x : FV T}
    (hx : InBand lo hi D x) (hL : lo' ≤ lo) (hU : hi ≤ hi') : InBand lo' hi' D x := by
  have hd := Int.natCast_nonneg x.toRat.2
  exact ⟨hx.1, Int.le_trans (Int.mul_le_mul_of_nonneg_right hL hd) hx.2.1,
    Int.le_trans hx.2.2 (Int.mul_le_mul_of_nonneg_right hU hd)⟩

private theorem InBand.widen32 {lo hi : Int} {D : Nat} {x : F32} (hx : InBand lo hi D x) :
    InBand lo hi D (FP.conv x : F64) := by
  have hw := RoundBound.widen32_exact x hx.1
  dsimp only at hw
  have hof : Fl.ofF64 (FP.toD x) = (FP.conv x : F64) := Binary64Rounding.ofF64_toF64 _
  have hfin : (FP.conv x : F64).isfinite = true := by
    rw [← hof]; exact (ofF64_isfinite_f64 _).trans hw.1
  have hrat : (FP.conv x : F64).toRat.1 * (x.toRat.2 : Int) = x.toRat.1 * ((FP.conv x : F64).toRat.2 : Int) := by
    have htr : (FP.conv x : F64).toRat = Float.F64.toRat (FP.toD x) := by
      rw [← hof]; exact ofF64_toRat_f64 _
    rw [htr]; exact hw.2
  refine ⟨hfin, ?_, ?_⟩
  · have hd := Int.natCast_pos.mpr (finite_den_pos x hx.1)
    have h1 := Int.mul_le_mul_of_nonneg_right hx.2.1 (Int.natCast_nonneg (FP.conv x : F64).toRat.2)
    have h2 : (D : Int) * x.toRat.1 * ((FP.conv x : F64).toRat.2 : Int) =
        ((D : Int) * (FP.conv x : F64).toRat.1) * (x.toRat.2 : Int) := by
      calc
        _ = (D : Int) * (x.toRat.1 * ((FP.conv x : F64).toRat.2 : Int)) := by ac_rfl
        _ = (D : Int) * ((FP.conv x : F64).toRat.1 * (x.toRat.2 : Int)) := by rw [hrat]
        _ = _ := by ac_rfl
    have h3 : lo * (x.toRat.2 : Int) * ((FP.conv x : F64).toRat.2 : Int) =
        (lo * ((FP.conv x : F64).toRat.2 : Int)) * (x.toRat.2 : Int) := by ac_rfl
    rw [h2, h3] at h1
    exact Int.le_of_mul_le_mul_right h1 hd
  · have hd := Int.natCast_pos.mpr (finite_den_pos x hx.1)
    have h1 := Int.mul_le_mul_of_nonneg_right hx.2.2 (Int.natCast_nonneg (FP.conv x : F64).toRat.2)
    have h2 : (D : Int) * x.toRat.1 * ((FP.conv x : F64).toRat.2 : Int) =
        ((D : Int) * (FP.conv x : F64).toRat.1) * (x.toRat.2 : Int) := by
      calc
        _ = (D : Int) * (x.toRat.1 * ((FP.conv x : F64).toRat.2 : Int)) := by ac_rfl
        _ = (D : Int) * ((FP.conv x : F64).toRat.1 * (x.toRat.2 : Int)) := by rw [hrat]
        _ = _ := by ac_rfl
    have h3 : hi * (x.toRat.2 : Int) * ((FP.conv x : F64).toRat.2 : Int) =
        (hi * ((FP.conv x : F64).toRat.2 : Int)) * (x.toRat.2 : Int) := by ac_rfl
    rw [h2, h3] at h1
    exact Int.le_of_mul_le_mul_right h1 hd

private theorem InBand.narrow32 {lo hi : Int} {D : Nat} {x : F64} (e : Nat)
    (hx : InBand lo hi D x) (hD : 0 < D) (he : e ≤ 100)
    (hcap : x.toRat.1.natAbs < x.toRat.2 * 2 ^ e) (herr_ok : D * 2 ^ e ≤ 2 ^ 24) :
    InBand (lo - 1) (hi + 1) D (FP.conv x : F32) := by
  have hdx := finite_den_pos x hx.1
  have hconv : (FP.conv x : F32) = Fl.roundRat x.toRat.1 x.toRat.2 x.signbit := by
    unfold FP.conv Fl.convert
    simp only [show (FTy.f32.fmt == FTy.f64.fmt) = false by decide, Bool.false_eq_true, ite_false,
      UnitValue.finite_not_nan x hx.1, DivisionZero.finite_not_inf x hx.1]
  have hr := round_err_pow .f32 x.toRat.1 x.toRat.2 x.signbit e hdx
    (by change e + 1 ≤ 255 - 127; omega) hcap
  rw [← hconv] at hr
  let y : F32 := FP.conv x
  have hdy := finite_den_pos y hr.1
  have herrI : Int.natAbs (y.toRat.1 * (x.toRat.2 : Int) - x.toRat.1 * (y.toRat.2 : Int)) * 2 ^ 24 ≤
      x.toRat.2 * y.toRat.2 * 2 ^ e := hr.2
  have herrD : ((D : Int) * Int.natAbs (y.toRat.1 * (x.toRat.2 : Int) - x.toRat.1 * (y.toRat.2 : Int))) ≤
      (x.toRat.2 : Int) * (y.toRat.2 : Int) := by
    have h1 := Nat.mul_le_mul_left D herrI
    have h2 : D * (Int.natAbs (y.toRat.1 * (x.toRat.2 : Int) - x.toRat.1 * (y.toRat.2 : Int)) * 2 ^ 24) =
        (D * Int.natAbs (y.toRat.1 * (x.toRat.2 : Int) - x.toRat.1 * (y.toRat.2 : Int))) * 2 ^ 24 := by ac_rfl
    have h3 : D * (x.toRat.2 * y.toRat.2 * 2 ^ e) ≤ (x.toRat.2 * y.toRat.2) * 2 ^ 24 := by
      have : D * (x.toRat.2 * y.toRat.2 * 2 ^ e) = (x.toRat.2 * y.toRat.2) * (D * 2 ^ e) := by ac_rfl
      rw [this]; exact Nat.mul_le_mul_left _ herr_ok
    have h4 := Nat.le_of_mul_le_mul_right (Nat.le_trans (by rw [← h2]; exact h1) h3) (by decide : 0 < 2 ^ 24)
    simpa only [Int.natCast_mul] using Int.ofNat_le.mpr h4
  have hdiff_le : (D : Int) * (y.toRat.1 * (x.toRat.2 : Int) - x.toRat.1 * (y.toRat.2 : Int)) ≤
      (x.toRat.2 : Int) * (y.toRat.2 : Int) ∧
      -((x.toRat.2 : Int) * (y.toRat.2 : Int)) ≤
        (D : Int) * (y.toRat.1 * (x.toRat.2 : Int) - x.toRat.1 * (y.toRat.2 : Int)) := by
    have ha := Int.le_natAbs (a := y.toRat.1 * (x.toRat.2 : Int) - x.toRat.1 * (y.toRat.2 : Int))
    have hb := int_neg_natAbs_le (a := y.toRat.1 * (x.toRat.2 : Int) - x.toRat.1 * (y.toRat.2 : Int))
    have h1 := Int.mul_le_mul_of_nonneg_left ha (Int.natCast_nonneg D)
    have h2 := Int.mul_le_mul_of_nonneg_left hb (Int.natCast_nonneg D)
    rw [Int.mul_neg] at h2
    exact ⟨Int.le_trans h1 herrD, Int.le_trans (Int.neg_le_neg herrD) h2⟩
  refine ⟨hr.1, ?_, ?_⟩
  · have hL := Int.mul_le_mul_of_nonneg_right hx.2.1 (Int.natCast_nonneg y.toRat.2)
    have hsum : (lo - 1) * (y.toRat.2 : Int) * (x.toRat.2 : Int) ≤
        ((D : Int) * y.toRat.1) * (x.toRat.2 : Int) := by
      have hA : (D : Int) * (y.toRat.1 * (x.toRat.2 : Int) - x.toRat.1 * (y.toRat.2 : Int)) =
          ((D : Int) * y.toRat.1) * (x.toRat.2 : Int) - ((D : Int) * x.toRat.1) * (y.toRat.2 : Int) := by
        rw [Int.mul_sub]; congr 1 <;> ac_rfl
      have hB : (lo - 1) * (y.toRat.2 : Int) * (x.toRat.2 : Int) =
          lo * (x.toRat.2 : Int) * (y.toRat.2 : Int) - (x.toRat.2 : Int) * (y.toRat.2 : Int) := by
        rw [Int.sub_mul, Int.sub_mul, Int.one_mul]; congr 1 <;> ac_rfl
      rw [hA] at hdiff_le; rw [hB]; omega
    exact Int.le_of_mul_le_mul_right hsum (Int.natCast_pos.mpr hdx)
  · have hU := Int.mul_le_mul_of_nonneg_right hx.2.2 (Int.natCast_nonneg y.toRat.2)
    have hsum : ((D : Int) * y.toRat.1) * (x.toRat.2 : Int) ≤
        (hi + 1) * (y.toRat.2 : Int) * (x.toRat.2 : Int) := by
      have hA : (D : Int) * (y.toRat.1 * (x.toRat.2 : Int) - x.toRat.1 * (y.toRat.2 : Int)) =
          ((D : Int) * y.toRat.1) * (x.toRat.2 : Int) - ((D : Int) * x.toRat.1) * (y.toRat.2 : Int) := by
        rw [Int.mul_sub]; congr 1 <;> ac_rfl
      have hB : (hi + 1) * (y.toRat.2 : Int) * (x.toRat.2 : Int) =
          hi * (x.toRat.2 : Int) * (y.toRat.2 : Int) + (x.toRat.2 : Int) * (y.toRat.2 : Int) := by
        rw [Int.add_mul, Int.add_mul, Int.one_mul]; congr 1 <;> ac_rfl
      rw [hA] at hdiff_le; rw [hB]; omega
    exact Int.le_of_mul_le_mul_right hsum (Int.natCast_pos.mpr hdx)

private theorem inBand_from_err {T : FTy} (n : Int) (d : Nat) (D : Nat) (e : Nat) (lo hi : Int)
    (r : FV T) (hr : r.isfinite = true) (hd : 0 < d) (hD : 0 < D)
    (herr : Int.natAbs (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)) * 2 ^ (T.fmt.sb - 1) ≤
      d * r.toRat.2 * 2 ^ e)
    (herr_ok : D * 2 ^ e ≤ 2 ^ (T.fmt.sb - 1))
    (hnL : lo * (d : Int) ≤ (D : Int) * n) (hnU : (D : Int) * n ≤ hi * (d : Int)) :
    InBand (lo - 1) (hi + 1) D r := by
  have h1 := Nat.mul_le_mul_left D herr
  have h2 : D * (Int.natAbs (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)) * 2 ^ (T.fmt.sb - 1)) =
      (D * Int.natAbs (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int))) * 2 ^ (T.fmt.sb - 1) := by ac_rfl
  have h3 : D * (d * r.toRat.2 * 2 ^ e) ≤ (d * r.toRat.2) * 2 ^ (T.fmt.sb - 1) := by
    have : D * (d * r.toRat.2 * 2 ^ e) = (d * r.toRat.2) * (D * 2 ^ e) := by ac_rfl
    rw [this]; exact Nat.mul_le_mul_left _ herr_ok
  have h4 := Nat.le_of_mul_le_mul_right (Nat.le_trans (by rw [← h2]; exact h1) h3) (Nat.two_pow_pos _)
  have herrD : (D : Int) * Int.natAbs (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)) ≤ (d : Int) * (r.toRat.2 : Int) := by
    simpa only [Int.natCast_mul] using Int.ofNat_le.mpr h4
  have hdiff : (D : Int) * (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)) ≤ (d : Int) * (r.toRat.2 : Int) ∧
      -((d : Int) * (r.toRat.2 : Int)) ≤ (D : Int) * (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)) := by
    have ha := Int.mul_le_mul_of_nonneg_left (Int.le_natAbs (a := r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)))
      (Int.natCast_nonneg D)
    have hb := Int.mul_le_mul_of_nonneg_left (int_neg_natAbs_le (a := r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)))
      (Int.natCast_nonneg D)
    rw [Int.mul_neg] at hb
    exact ⟨Int.le_trans ha herrD, Int.le_trans (Int.neg_le_neg herrD) hb⟩
  have hA : (D : Int) * (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)) =
      ((D : Int) * r.toRat.1) * (d : Int) - ((D : Int) * n) * (r.toRat.2 : Int) := by
    rw [Int.mul_sub]; congr 1 <;> ac_rfl
  rw [hA] at hdiff
  have hdI := Int.natCast_pos.mpr hd
  refine ⟨hr, ?_, ?_⟩
  · have hL := Int.mul_le_mul_of_nonneg_right hnL (Int.natCast_nonneg r.toRat.2)
    have hB : (lo - 1) * (r.toRat.2 : Int) * (d : Int) =
        lo * (d : Int) * (r.toRat.2 : Int) - (d : Int) * (r.toRat.2 : Int) := by
      rw [Int.sub_mul, Int.sub_mul, Int.one_mul]; congr 1 <;> ac_rfl
    exact Int.le_of_mul_le_mul_right (by rw [hB]; omega) hdI
  · have hU := Int.mul_le_mul_of_nonneg_right hnU (Int.natCast_nonneg r.toRat.2)
    have hB : (hi + 1) * (r.toRat.2 : Int) * (d : Int) =
        hi * (d : Int) * (r.toRat.2 : Int) + (d : Int) * (r.toRat.2 : Int) := by
      rw [Int.add_mul, Int.add_mul, Int.one_mul]; congr 1 <;> ac_rfl
    exact Int.le_of_mul_le_mul_right (by rw [hB]; omega) hdI

private theorem inBand_add (T : FTy) (hT : T ≠ .f16) (aL aU bL bU : Int) (D e : Nat) (x y : FV T)
    (hx : InBand aL aU D x) (hy : InBand bL bU D y) (hD : 0 < D) (he : e ≤ 120)
    (hcap_lo : -(D : Int) * 2 ^ e < aL + bL) (hcap_hi : aU + bU < (D : Int) * 2 ^ e)
    (herr_ok : D * 2 ^ e ≤ 2 ^ (T.fmt.sb - 1)) :
    InBand (aL + bL - 1) (aU + bU + 1) D (FP.add x y) := by
  have hdx := finite_den_pos x hx.1
  have hdy := finite_den_pos y hy.1
  have h1L := Int.mul_le_mul_of_nonneg_right hx.2.1 (Int.natCast_nonneg y.toRat.2)
  have h1U := Int.mul_le_mul_of_nonneg_right hx.2.2 (Int.natCast_nonneg y.toRat.2)
  have h2L := Int.mul_le_mul_of_nonneg_right hy.2.1 (Int.natCast_nonneg x.toRat.2)
  have h2U := Int.mul_le_mul_of_nonneg_right hy.2.2 (Int.natCast_nonneg x.toRat.2)
  let N := x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int)
  let d := x.toRat.2 * y.toRat.2
  have hnL : (aL + bL) * (d : Int) ≤ (D : Int) * N := by
    have hA : (D : Int) * N = (D : Int) * x.toRat.1 * (y.toRat.2 : Int) + (D : Int) * y.toRat.1 * (x.toRat.2 : Int) := by
      dsimp only [N]; rw [Int.mul_add]; congr 1 <;> ac_rfl
    have hB : (aL + bL) * (d : Int) = aL * (x.toRat.2 : Int) * (y.toRat.2 : Int) + bL * (y.toRat.2 : Int) * (x.toRat.2 : Int) := by
      dsimp only [d]; rw [Int.add_mul, Int.natCast_mul]; congr 1 <;> ac_rfl
    rw [hA, hB]; omega
  have hnU : (D : Int) * N ≤ (aU + bU) * (d : Int) := by
    have hA : (D : Int) * N = (D : Int) * x.toRat.1 * (y.toRat.2 : Int) + (D : Int) * y.toRat.1 * (x.toRat.2 : Int) := by
      dsimp only [N]; rw [Int.mul_add]; congr 1 <;> ac_rfl
    have hB : (aU + bU) * (d : Int) = aU * (x.toRat.2 : Int) * (y.toRat.2 : Int) + bU * (y.toRat.2 : Int) * (x.toRat.2 : Int) := by
      dsimp only [d]; rw [Int.add_mul, Int.natCast_mul]; congr 1 <;> ac_rfl
    rw [hA, hB]; omega
  have hcap : N.natAbs < d * 2 ^ e := by
    have hdI : (0 : Int) < (d : Int) := Int.natCast_pos.mpr (Nat.mul_pos hdx hdy)
    have hDI := Int.natCast_pos.mpr hD
    have hlt1 := Int.mul_lt_mul_of_pos_right hcap_lo hdI
    have hlt2 := Int.mul_lt_mul_of_pos_right hcap_hi hdI
    have habs : (D : Int) * (N.natAbs : Int) < (D : Int) * ((d * 2 ^ e : Nat) : Int) := by
      have hcast : ((d * 2 ^ e : Nat) : Int) = (d : Int) * ((2 ^ e : Nat) : Int) := Int.natCast_mul d (2 ^ e)
      rw [hcast]
      have hL1 : (-(D : Int) * 2 ^ e) * (d : Int) = -((D : Int) * ((d : Int) * ((2 ^ e : Nat) : Int))) := by
        rw [Int.neg_mul, Int.neg_mul]; congr 1; simp only [Int.natCast_pow, natCast_2]; ac_rfl
      have hR1 : ((D : Int) * 2 ^ e) * (d : Int) = (D : Int) * ((d : Int) * ((2 ^ e : Nat) : Int)) := by
        simp only [Int.natCast_pow, natCast_2]; ac_rfl
      rw [hL1] at hlt1; rw [hR1] at hlt2
      by_cases hN : 0 ≤ N
      · rw [Int.natAbs_of_nonneg hN]; omega
      · have : (N.natAbs : Int) = -N := by omega
        rw [this, Int.mul_neg]; omega
    exact Int.ofNat_lt.mp (Int.lt_of_mul_lt_mul_left habs (Int.le_of_lt hDI))
  have herr := fp_add_err T hT x y e hx.1 hy.1 he hcap
  exact inBand_from_err N d D e (aL + bL) (aU + bU) (FP.add x y) herr.1 (Nat.mul_pos hdx hdy) hD
    herr.2.2.2 herr_ok hnL hnU

private theorem inBand_sub (T : FTy) (hT : T ≠ .f16) (aL aU bL bU : Int) (D e : Nat) (x y : FV T)
    (hx : InBand aL aU D x) (hy : InBand bL bU D y) (hD : 0 < D) (he : e ≤ 120)
    (hcap_lo : -(D : Int) * 2 ^ e < aL - bU) (hcap_hi : aU - bL < (D : Int) * 2 ^ e)
    (herr_ok : D * 2 ^ e ≤ 2 ^ (T.fmt.sb - 1)) :
    InBand (aL - bU - 1) (aU - bL + 1) D (FP.sub x y) := by
  have hdx := finite_den_pos x hx.1
  have hdy := finite_den_pos y hy.1
  have h1L := Int.mul_le_mul_of_nonneg_right hx.2.1 (Int.natCast_nonneg y.toRat.2)
  have h1U := Int.mul_le_mul_of_nonneg_right hx.2.2 (Int.natCast_nonneg y.toRat.2)
  have h2L := Int.mul_le_mul_of_nonneg_right hy.2.1 (Int.natCast_nonneg x.toRat.2)
  have h2U := Int.mul_le_mul_of_nonneg_right hy.2.2 (Int.natCast_nonneg x.toRat.2)
  let N := x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int)
  let d := x.toRat.2 * y.toRat.2
  have hnL : (aL - bU) * (d : Int) ≤ (D : Int) * N := by
    have hA : (D : Int) * N = (D : Int) * x.toRat.1 * (y.toRat.2 : Int) - (D : Int) * y.toRat.1 * (x.toRat.2 : Int) := by
      dsimp only [N]; rw [Int.mul_sub]; congr 1 <;> ac_rfl
    have hB : (aL - bU) * (d : Int) = aL * (x.toRat.2 : Int) * (y.toRat.2 : Int) - bU * (y.toRat.2 : Int) * (x.toRat.2 : Int) := by
      dsimp only [d]; rw [Int.sub_mul, Int.natCast_mul]; congr 1 <;> ac_rfl
    rw [hA, hB]; omega
  have hnU : (D : Int) * N ≤ (aU - bL) * (d : Int) := by
    have hA : (D : Int) * N = (D : Int) * x.toRat.1 * (y.toRat.2 : Int) - (D : Int) * y.toRat.1 * (x.toRat.2 : Int) := by
      dsimp only [N]; rw [Int.mul_sub]; congr 1 <;> ac_rfl
    have hB : (aU - bL) * (d : Int) = aU * (x.toRat.2 : Int) * (y.toRat.2 : Int) - bL * (y.toRat.2 : Int) * (x.toRat.2 : Int) := by
      dsimp only [d]; rw [Int.sub_mul, Int.natCast_mul]; congr 1 <;> ac_rfl
    rw [hA, hB]; omega
  have hcap : N.natAbs < d * 2 ^ e := by
    have hdI : (0 : Int) < (d : Int) := Int.natCast_pos.mpr (Nat.mul_pos hdx hdy)
    have hDI := Int.natCast_pos.mpr hD
    have hlt1 := Int.mul_lt_mul_of_pos_right hcap_lo hdI
    have hlt2 := Int.mul_lt_mul_of_pos_right hcap_hi hdI
    have habs : (D : Int) * (N.natAbs : Int) < (D : Int) * ((d * 2 ^ e : Nat) : Int) := by
      have hcast : ((d * 2 ^ e : Nat) : Int) = (d : Int) * ((2 ^ e : Nat) : Int) := Int.natCast_mul d (2 ^ e)
      rw [hcast]
      have hL1 : (-(D : Int) * 2 ^ e) * (d : Int) = -((D : Int) * ((d : Int) * ((2 ^ e : Nat) : Int))) := by
        rw [Int.neg_mul, Int.neg_mul]; congr 1; simp only [Int.natCast_pow, natCast_2]; ac_rfl
      have hR1 : ((D : Int) * 2 ^ e) * (d : Int) = (D : Int) * ((d : Int) * ((2 ^ e : Nat) : Int)) := by
        simp only [Int.natCast_pow, natCast_2]; ac_rfl
      rw [hL1] at hlt1; rw [hR1] at hlt2
      by_cases hN : 0 ≤ N
      · rw [Int.natAbs_of_nonneg hN]; omega
      · have : (N.natAbs : Int) = -N := by omega
        rw [this, Int.mul_neg]; omega
    exact Int.ofNat_lt.mp (Int.lt_of_mul_lt_mul_left habs (Int.le_of_lt hDI))
  have herr := fp_sub_err T hT x y e hx.1 hy.1 he hcap
  exact inBand_from_err N d D e (aL - bU) (aU - bL) (FP.sub x y) herr.1 (Nat.mul_pos hdx hdy) hD
    herr.2.2.2 herr_ok hnL hnU

private theorem inBand_mul_nonneg (T : FTy) (hT : T ≠ .f16) (aL aU bL bU cL cU : Int) (D e : Nat) (x y : FV T)
    (hx : InBand aL aU D x) (hy : InBand bL bU D y) (hD : 0 < D) (he : e ≤ 120)
    (ha0 : 0 ≤ aL) (hb0 : 0 ≤ bL)
    (hcL : cL * (D : Int) ≤ aL * bL) (hcU : aU * bU ≤ cU * (D : Int))
    (hcap_hi : cU < (D : Int) * 2 ^ e)
    (herr_ok : D * 2 ^ e ≤ 2 ^ (T.fmt.sb - 1)) :
    InBand (cL - 1) (cU + 1) D (FP.mul x y) := by
  have hdx := finite_den_pos x hx.1
  have hdy := finite_den_pos y hy.1
  have hxnn : 0 ≤ (D : Int) * x.toRat.1 := Int.le_trans (Int.mul_nonneg ha0 (Int.natCast_nonneg _)) hx.2.1
  have hynn : 0 ≤ (D : Int) * y.toRat.1 := Int.le_trans (Int.mul_nonneg hb0 (Int.natCast_nonneg _)) hy.2.1
  have hL1 := Int.mul_le_mul hx.2.1 hy.2.1 (Int.mul_nonneg hb0 (Int.natCast_nonneg _)) hxnn
  have hU1 := Int.mul_le_mul hx.2.2 hy.2.2 hynn (Int.le_trans hxnn hx.2.2)
  let N := x.toRat.1 * y.toRat.1
  let d := x.toRat.2 * y.toRat.2
  have hDI := Int.natCast_pos.mpr hD
  have hnL : cL * (d : Int) ≤ (D : Int) * N := by
    have h1 := Int.mul_le_mul_of_nonneg_right hcL (Int.natCast_nonneg d)
    have h2 : aL * bL * (d : Int) = aL * (x.toRat.2 : Int) * (bL * (y.toRat.2 : Int)) := by
      dsimp only [d]; rw [Int.natCast_mul]; ac_rfl
    have h3 : (D : Int) * x.toRat.1 * ((D : Int) * y.toRat.1) = ((D : Int) * N) * (D : Int) := by
      dsimp only [N]; ac_rfl
    have h4 : cL * (D : Int) * (d : Int) = (cL * (d : Int)) * (D : Int) := by ac_rfl
    rw [h2] at h1; rw [h4] at h1; rw [h3] at hL1
    exact Int.le_of_mul_le_mul_right (Int.le_trans h1 hL1) hDI
  have hnU : (D : Int) * N ≤ cU * (d : Int) := by
    have h1 := Int.mul_le_mul_of_nonneg_right hcU (Int.natCast_nonneg d)
    have h2 : aU * bU * (d : Int) = aU * (x.toRat.2 : Int) * (bU * (y.toRat.2 : Int)) := by
      dsimp only [d]; rw [Int.natCast_mul]; ac_rfl
    have h3 : (D : Int) * x.toRat.1 * ((D : Int) * y.toRat.1) = ((D : Int) * N) * (D : Int) := by
      dsimp only [N]; ac_rfl
    have h4 : cU * (D : Int) * (d : Int) = (cU * (d : Int)) * (D : Int) := by ac_rfl
    rw [h2] at h1; rw [h4] at h1; rw [h3] at hU1
    exact Int.le_of_mul_le_mul_right (Int.le_trans hU1 h1) hDI
  have hN_nn : 0 ≤ N := by
    have h1 := Int.mul_nonneg hxnn hynn
    have h2 : (D : Int) * x.toRat.1 * ((D : Int) * y.toRat.1) = N * ((D : Int) * (D : Int)) := by dsimp [N]; ac_rfl
    rw [h2] at h1
    refine Classical.byContradiction (fun hlt => ?_)
    exact absurd (Int.mul_neg_of_neg_of_pos (by omega : N < 0) (Int.mul_pos hDI hDI)) (by omega)
  have hcap : N.natAbs < d * 2 ^ e := by
    have hdI : (0 : Int) < (d : Int) := Int.natCast_pos.mpr (Nat.mul_pos hdx hdy)
    have hlt := Int.mul_lt_mul_of_pos_right hcap_hi hdI
    have hR : ((D : Int) * 2 ^ e) * (d : Int) = (D : Int) * ((d * 2 ^ e : Nat) : Int) := by
      dsimp only [d]; simp only [Int.natCast_mul, Int.natCast_pow, natCast_2]; ac_rfl
    rw [hR] at hlt
    have h3 : (D : Int) * (N.natAbs : Int) < (D : Int) * ((d * 2 ^ e : Nat) : Int) := by
      rw [Int.natAbs_of_nonneg hN_nn]; exact Int.lt_of_le_of_lt hnU hlt
    exact Int.ofNat_lt.mp (Int.lt_of_mul_lt_mul_left h3 (Int.le_of_lt hDI))
  have herr := fp_mul_err T hT x y e hx.1 hy.1 he hcap
  exact inBand_from_err N d D e cL cU (FP.mul x y) herr.1 (Nat.mul_pos hdx hdy) hD
    herr.2.2.2 herr_ok hnL hnU

private theorem inBand_mul_sym (T : FTy) (hT : T ≠ .f16) (A B C : Int) (D e : Nat) (x y : FV T)
    (hx : InBand (-A) A D x) (hy : InBand (-B) B D y) (hD : 0 < D) (he : e ≤ 120)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : A * B ≤ C * (D : Int))
    (hcap_hi : C < (D : Int) * 2 ^ e)
    (herr_ok : D * 2 ^ e ≤ 2 ^ (T.fmt.sb - 1)) :
    InBand (-C - 1) (C + 1) D (FP.mul x y) := by
  have hdx := finite_den_pos x hx.1
  have hdy := finite_den_pos y hy.1
  have hDI := Int.natCast_pos.mpr hD
  have hxA : (D : Int) * (x.toRat.1.natAbs : Int) ≤ A * (x.toRat.2 : Int) := by
    by_cases h : 0 ≤ x.toRat.1
    · rw [Int.natAbs_of_nonneg h]; exact hx.2.2
    · have : (x.toRat.1.natAbs : Int) = -x.toRat.1 := by omega
      rw [this, Int.mul_neg]; have := hx.2.1; rw [Int.neg_mul] at this; omega
  have hyB : (D : Int) * (y.toRat.1.natAbs : Int) ≤ B * (y.toRat.2 : Int) := by
    by_cases h : 0 ≤ y.toRat.1
    · rw [Int.natAbs_of_nonneg h]; exact hy.2.2
    · have : (y.toRat.1.natAbs : Int) = -y.toRat.1 := by omega
      rw [this, Int.mul_neg]; have := hy.2.1; rw [Int.neg_mul] at this; omega
  let N := x.toRat.1 * y.toRat.1
  let d := x.toRat.2 * y.toRat.2
  have hprod := Int.mul_le_mul hxA hyB (Int.mul_nonneg (Int.natCast_nonneg D) (Int.natCast_nonneg _))
    (Int.mul_nonneg hA (Int.natCast_nonneg _))
  have hN_abs : (D : Int) * (N.natAbs : Int) ≤ C * (d : Int) := by
    have h1 := Int.mul_le_mul_of_nonneg_right hC (Int.natCast_nonneg d)
    have h2 : A * B * (d : Int) = A * (x.toRat.2 : Int) * (B * (y.toRat.2 : Int)) := by
      dsimp only [d]; rw [Int.natCast_mul]; ac_rfl
    have h3 : (D : Int) * (x.toRat.1.natAbs : Int) * ((D : Int) * (y.toRat.1.natAbs : Int)) =
        ((D : Int) * (N.natAbs : Int)) * (D : Int) := by
      dsimp only [N]; rw [Int.natAbs_mul, Int.natCast_mul]; ac_rfl
    have h4 : C * (D : Int) * (d : Int) = (C * (d : Int)) * (D : Int) := by ac_rfl
    rw [h2] at h1; rw [h4] at h1; rw [h3] at hprod
    exact Int.le_of_mul_le_mul_right (Int.le_trans hprod h1) hDI
  have hnL : (-C) * (d : Int) ≤ (D : Int) * N := by
    have h := Int.mul_le_mul_of_nonneg_left (int_neg_natAbs_le (a := N)) (Int.natCast_nonneg D)
    rw [Int.mul_neg] at h; rw [Int.neg_mul]; omega
  have hnU : (D : Int) * N ≤ C * (d : Int) := by
    have h := Int.mul_le_mul_of_nonneg_left (Int.le_natAbs (a := N)) (Int.natCast_nonneg D)
    omega
  have hcap : N.natAbs < d * 2 ^ e := by
    have hdI : (0 : Int) < (d : Int) := Int.natCast_pos.mpr (Nat.mul_pos hdx hdy)
    have hlt := Int.mul_lt_mul_of_pos_right hcap_hi hdI
    have hR : ((D : Int) * 2 ^ e) * (d : Int) = (D : Int) * ((d * 2 ^ e : Nat) : Int) := by
      dsimp only [d]; simp only [Int.natCast_mul, Int.natCast_pow, natCast_2]; ac_rfl
    rw [hR] at hlt
    exact Int.ofNat_lt.mp (Int.lt_of_mul_lt_mul_left (Int.lt_of_le_of_lt hN_abs hlt) (Int.le_of_lt hDI))
  have herr := fp_mul_err T hT x y e hx.1 hy.1 he hcap
  exact inBand_from_err N d D e (-C) C (FP.mul x y) herr.1 (Nat.mul_pos hdx hdy) hD
    herr.2.2.2 herr_ok hnL hnU

private theorem inBand_div_sym (T : FTy) (hT : T ≠ .f16) (A B C : Int) (D e : Nat) (x y : FV T)
    (hx : InBand (-A) A D x) (hy : InBand B (D * 2 ^ 30) D y) (hD : 0 < D) (he : e ≤ 120)
    (hA : 0 ≤ A) (hB : 0 < B) (hC : A * (D : Int) ≤ C * B)
    (hcap_hi : C < (D : Int) * 2 ^ e)
    (herr_ok : D * 2 ^ e ≤ 2 ^ (T.fmt.sb - 1)) :
    InBand (-C - 1) (C + 1) D (FP.div x y) := by
  have hdx := finite_den_pos x hx.1
  have hdy := finite_den_pos y hy.1
  have hDI := Int.natCast_pos.mpr hD
  have hy_pos : 0 < y.toRat.1 := by
    have h1 := Int.mul_pos hB (Int.natCast_pos.mpr hdy)
    refine Classical.byContradiction (fun hle => ?_)
    have h2 : (D : Int) * y.toRat.1 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    have := hy.2.1; omega
  have hxA : (D : Int) * (x.toRat.1.natAbs : Int) ≤ A * (x.toRat.2 : Int) := by
    by_cases h : 0 ≤ x.toRat.1
    · rw [Int.natAbs_of_nonneg h]; exact hx.2.2
    · have : (x.toRat.1.natAbs : Int) = -x.toRat.1 := by omega
      rw [this, Int.mul_neg]; have := hx.2.1; rw [Int.neg_mul] at this; omega
  let N := x.toRat.1 * (y.toRat.2 : Int)
  let d := x.toRat.2 * y.toRat.1.natAbs
  have hd_pos : 0 < d := Nat.mul_pos hdx (by omega)
  have hd_cast : (d : Int) = (x.toRat.2 : Int) * y.toRat.1 := by
    dsimp only [d]; rw [Int.natCast_mul, Int.natAbs_of_nonneg (Int.le_of_lt hy_pos)]
  have hN_abs : (D : Int) * (N.natAbs : Int) ≤ C * (d : Int) := by
    have h1 := Int.mul_le_mul_of_nonneg_right hxA (Int.mul_nonneg (Int.le_of_lt hB) (Int.natCast_nonneg y.toRat.2))
    have h2 := Int.mul_le_mul_of_nonneg_left hC (Int.mul_nonneg (Int.natCast_nonneg x.toRat.2) (Int.natCast_nonneg y.toRat.2))
    have hC_nn : 0 ≤ C := by
      have hAD : 0 ≤ A * (D : Int) := Int.mul_nonneg hA (Int.natCast_nonneg D)
      refine Classical.byContradiction (fun hlt => ?_)
      have := Int.mul_neg_of_neg_of_pos (by omega : C < 0) hB
      omega
    have h3 := Int.mul_le_mul_of_nonneg_left hy.2.1 (Int.mul_nonneg hC_nn (Int.natCast_nonneg x.toRat.2))
    have hL : (D : Int) * (x.toRat.1.natAbs : Int) * (B * (y.toRat.2 : Int)) =
        ((D : Int) * (N.natAbs : Int)) * B := by
      dsimp only [N]; rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]; ac_rfl
    have hM1 : A * (x.toRat.2 : Int) * (B * (y.toRat.2 : Int)) * (D : Int) =
        ((x.toRat.2 : Int) * (y.toRat.2 : Int)) * (A * (D : Int)) * B := by ac_rfl
    have hM2 : ((x.toRat.2 : Int) * (y.toRat.2 : Int)) * (C * B) =
        C * (x.toRat.2 : Int) * (B * (y.toRat.2 : Int)) := by ac_rfl
    have hR : C * (x.toRat.2 : Int) * ((D : Int) * y.toRat.1) = (C * (d : Int)) * (D : Int) := by
      rw [hd_cast]; ac_rfl
    have hcomb : ((D : Int) * (N.natAbs : Int)) * (B * (D : Int)) ≤ (C * (d : Int)) * (B * (D : Int)) := by
      calc
        ((D : Int) * (N.natAbs : Int)) * (B * (D : Int)) =
            ((D : Int) * (x.toRat.1.natAbs : Int) * (B * (y.toRat.2 : Int))) * (D : Int) := by rw [hL]; ac_rfl
        _ ≤ (A * (x.toRat.2 : Int) * (B * (y.toRat.2 : Int))) * (D : Int) :=
            Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg D)
        _ = ((x.toRat.2 : Int) * (y.toRat.2 : Int)) * (A * (D : Int)) * B := hM1
        _ ≤ ((x.toRat.2 : Int) * (y.toRat.2 : Int)) * (C * B) * B :=
            Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hB)
        _ = (C * (x.toRat.2 : Int) * (B * (y.toRat.2 : Int))) * B := by rw [hM2]
        _ ≤ (C * (x.toRat.2 : Int) * ((D : Int) * y.toRat.1)) * B :=
            Int.mul_le_mul_of_nonneg_right h3 (Int.le_of_lt hB)
        _ = (C * (d : Int)) * (B * (D : Int)) := by rw [hR]; ac_rfl
    exact Int.le_of_mul_le_mul_right hcomb (Int.mul_pos hB hDI)
  have hnL : (-C) * (d : Int) ≤ (D : Int) * N := by
    have h := Int.mul_le_mul_of_nonneg_left (int_neg_natAbs_le (a := N)) (Int.natCast_nonneg D)
    rw [Int.mul_neg] at h; rw [Int.neg_mul]; omega
  have hnU : (D : Int) * N ≤ C * (d : Int) := by
    have h := Int.mul_le_mul_of_nonneg_left (Int.le_natAbs (a := N)) (Int.natCast_nonneg D)
    omega
  have hcap : N.natAbs < d * 2 ^ e := by
    have hdI := Int.natCast_pos.mpr hd_pos
    have hlt := Int.mul_lt_mul_of_pos_right hcap_hi hdI
    have hR : ((D : Int) * 2 ^ e) * (d : Int) = (D : Int) * ((d * 2 ^ e : Nat) : Int) := by
      dsimp only [d]; simp only [Int.natCast_mul, Int.natCast_pow, natCast_2]; ac_rfl
    rw [hR] at hlt
    exact Int.ofNat_lt.mp (Int.lt_of_mul_lt_mul_left (Int.lt_of_le_of_lt hN_abs hlt) (Int.le_of_lt hDI))
  have herr := fp_div_pos_err T hT x y e hx.1 hy.1 hy_pos he hcap
  exact inBand_from_err N d D e (-C) C (FP.div x y) herr.1 hd_pos hD herr.2.2.2 herr_ok hnL hnU

private theorem inBand_fma64_unit (x z : F64) (aL aU bL bU : Int) (D e : Nat)
    (hx : InBand aL aU D x) (hz : InBand bL bU D z) (hD : 0 < D) (he : e ≤ 120)
    (hcap_lo : -(D : Int) * 2 ^ e < aL + bL) (hcap_hi : aU + bU < (D : Int) * 2 ^ e)
    (herr_ok : D * 2 ^ e ≤ 2 ^ 51) :
    InBand (aL + bL - 1) (aU + bU + 1) D (FP.fma (FP.lit .f64 0x3ff0000000000000) x z) := by
  have h1 : (FP.lit .f64 0x3ff0000000000000).isfinite = true ∧
      (FP.lit .f64 0x3ff0000000000000).toRat = (4503599627370496, 4503599627370496) := by decide
  have hdx := finite_den_pos x hx.1
  have hdz := finite_den_pos z hz.1
  let c : F64 := FP.lit .f64 0x3ff0000000000000
  let N := c.toRat.1 * x.toRat.1 * (z.toRat.2 : Int) + z.toRat.1 * ((c.toRat.2 * x.toRat.2 : Nat) : Int)
  let d := c.toRat.2 * x.toRat.2 * z.toRat.2
  have hN_eq : N = 4503599627370496 * (x.toRat.1 * (z.toRat.2 : Int) + z.toRat.1 * (x.toRat.2 : Int)) := by
    dsimp only [N, c]; rw [h1.2]; dsimp only; simp only [Int.natCast_mul, natCast_4503599627370496]
    rw [Int.mul_add]; congr 1 <;> ac_rfl
  have hd_eq : (d : Int) = 4503599627370496 * ((x.toRat.2 : Int) * (z.toRat.2 : Int)) := by
    dsimp only [d, c]; rw [h1.2]; dsimp only; simp only [Int.natCast_mul, natCast_4503599627370496]; ac_rfl
  have h1L := Int.mul_le_mul_of_nonneg_right hx.2.1 (Int.natCast_nonneg z.toRat.2)
  have h1U := Int.mul_le_mul_of_nonneg_right hx.2.2 (Int.natCast_nonneg z.toRat.2)
  have h2L := Int.mul_le_mul_of_nonneg_right hz.2.1 (Int.natCast_nonneg x.toRat.2)
  have h2U := Int.mul_le_mul_of_nonneg_right hz.2.2 (Int.natCast_nonneg x.toRat.2)
  have hsumL : (aL + bL) * ((x.toRat.2 : Int) * (z.toRat.2 : Int)) ≤
      (D : Int) * (x.toRat.1 * (z.toRat.2 : Int) + z.toRat.1 * (x.toRat.2 : Int)) := by
    have hA : (D : Int) * (x.toRat.1 * (z.toRat.2 : Int) + z.toRat.1 * (x.toRat.2 : Int)) =
        (D : Int) * x.toRat.1 * (z.toRat.2 : Int) + (D : Int) * z.toRat.1 * (x.toRat.2 : Int) := by
      rw [Int.mul_add]; congr 1 <;> ac_rfl
    have hB : (aL + bL) * ((x.toRat.2 : Int) * (z.toRat.2 : Int)) =
        aL * (x.toRat.2 : Int) * (z.toRat.2 : Int) + bL * (z.toRat.2 : Int) * (x.toRat.2 : Int) := by
      rw [Int.add_mul]; congr 1 <;> ac_rfl
    rw [hA, hB]; omega
  have hsumU : (D : Int) * (x.toRat.1 * (z.toRat.2 : Int) + z.toRat.1 * (x.toRat.2 : Int)) ≤
      (aU + bU) * ((x.toRat.2 : Int) * (z.toRat.2 : Int)) := by
    have hA : (D : Int) * (x.toRat.1 * (z.toRat.2 : Int) + z.toRat.1 * (x.toRat.2 : Int)) =
        (D : Int) * x.toRat.1 * (z.toRat.2 : Int) + (D : Int) * z.toRat.1 * (x.toRat.2 : Int) := by
      rw [Int.mul_add]; congr 1 <;> ac_rfl
    have hB : (aU + bU) * ((x.toRat.2 : Int) * (z.toRat.2 : Int)) =
        aU * (x.toRat.2 : Int) * (z.toRat.2 : Int) + bU * (z.toRat.2 : Int) * (x.toRat.2 : Int) := by
      rw [Int.add_mul]; congr 1 <;> ac_rfl
    rw [hA, hB]; omega
  have hnL : (aL + bL) * (d : Int) ≤ (D : Int) * N := by
    rw [hd_eq, hN_eq]
    have hmul := Int.mul_le_mul_of_nonneg_left hsumL (by decide : (0 : Int) ≤ 4503599627370496)
    have hA : (aL + bL) * (4503599627370496 * ((x.toRat.2 : Int) * (z.toRat.2 : Int))) =
        4503599627370496 * ((aL + bL) * ((x.toRat.2 : Int) * (z.toRat.2 : Int))) := by ac_rfl
    have hB : (D : Int) * (4503599627370496 * (x.toRat.1 * (z.toRat.2 : Int) + z.toRat.1 * (x.toRat.2 : Int))) =
        4503599627370496 * ((D : Int) * (x.toRat.1 * (z.toRat.2 : Int) + z.toRat.1 * (x.toRat.2 : Int))) := by ac_rfl
    rw [hA, hB]; exact hmul
  have hnU : (D : Int) * N ≤ (aU + bU) * (d : Int) := by
    rw [hd_eq, hN_eq]
    have hmul := Int.mul_le_mul_of_nonneg_left hsumU (by decide : (0 : Int) ≤ 4503599627370496)
    have hA : (aU + bU) * (4503599627370496 * ((x.toRat.2 : Int) * (z.toRat.2 : Int))) =
        4503599627370496 * ((aU + bU) * ((x.toRat.2 : Int) * (z.toRat.2 : Int))) := by ac_rfl
    have hB : (D : Int) * (4503599627370496 * (x.toRat.1 * (z.toRat.2 : Int) + z.toRat.1 * (x.toRat.2 : Int))) =
        4503599627370496 * ((D : Int) * (x.toRat.1 * (z.toRat.2 : Int) + z.toRat.1 * (x.toRat.2 : Int))) := by ac_rfl
    rw [hA, hB]; exact hmul
  have hd_pos : 0 < d := Nat.mul_pos (Nat.mul_pos (by decide) hdx) hdz
  have hcap : N.natAbs < d * 2 ^ e := by
    have hdI := Int.natCast_pos.mpr hd_pos
    have hDI := Int.natCast_pos.mpr hD
    have hlt1 := Int.mul_lt_mul_of_pos_right hcap_lo hdI
    have hlt2 := Int.mul_lt_mul_of_pos_right hcap_hi hdI
    have habs : (D : Int) * (N.natAbs : Int) < (D : Int) * ((d * 2 ^ e : Nat) : Int) := by
      have hcast : ((d * 2 ^ e : Nat) : Int) = (d : Int) * ((2 ^ e : Nat) : Int) := Int.natCast_mul d (2 ^ e)
      rw [hcast]
      have hL1 : (-(D : Int) * 2 ^ e) * (d : Int) = -((D : Int) * ((d : Int) * ((2 ^ e : Nat) : Int))) := by
        rw [Int.neg_mul, Int.neg_mul]; congr 1; simp only [Int.natCast_pow, natCast_2]; ac_rfl
      have hR1 : ((D : Int) * 2 ^ e) * (d : Int) = (D : Int) * ((d : Int) * ((2 ^ e : Nat) : Int)) := by
        simp only [Int.natCast_pow, natCast_2]; ac_rfl
      rw [hL1] at hlt1; rw [hR1] at hlt2
      by_cases hN : 0 ≤ N
      · rw [Int.natAbs_of_nonneg hN]; omega
      · have : (N.natAbs : Int) = -N := by omega
        rw [this, Int.mul_neg]; omega
    exact Int.ofNat_lt.mp (Int.lt_of_mul_lt_mul_left habs (Int.le_of_lt hDI))
  have herr := fp_fma64_err c x z e h1.1 hx.1 hz.1 he hcap
  exact inBand_from_err N d D e (aL + bL) (aU + bU) (FP.fma c x z) herr.1 hd_pos hD
    (by change _ * 2 ^ 51 ≤ _; exact Nat.le_trans (Nat.mul_le_mul_left _ (by decide : 2 ^ 51 ≤ 2 ^ 53)) herr.2.2) herr_ok hnL hnU

private theorem logProc1_32_pos_bounds (y mf bigF f : F32) (m : Int) (q : Nat)
    (hy : InBand 1000 2000 1000 y)
    (hmf : mf.isfinite = true ∧ mf.toRat.1 = m * (mf.toRat.2 : Int))
    (hmL : 0 ≤ m) (hmU : m ≤ 127)
    (hF : InBand 1000 2000 1000 bigF)
    (htrunc : (FP.unsafeTrunc .i64 (FP.mul (FP.lit .f32 0x43000000) bigF)).val = (q : Int))
    (hqL : 128 ≤ q) (hqU : q ≤ 256)
    (hf : InBand (-10) 10 1000 f)
    (hpos : 1 ≤ m ∨ 136 ≤ q) :
    let r := logProc1_32 y mf bigF f .e
    r.isfinite = true ∧ r.signbit = false ∧ r.toRat.1 ≤ (m + 1) * (r.toRat.2 : Int) := by
  unfold logProc1_32
  unfoldLog ln2For32; unfoldLog tLog32; unfoldLog lit32; unfoldLog lit64
  rw [htrunc]; dsimp only
  have hidx_eq : ((q : Int) - 127 - 1).toNat = q - 128 := by omega
  rw [hidx_eq]
  have htab := tLog32_bounds (q - 128) (by omega)
  have hhi_band : InBand (if 136 ≤ q then 60 else 0) 700 1000
      (JuliaLean.MathCov.C.tLogFloat32.getD (q - 128) (FP.lit .f64 0x7ff8000000000000)) := by
    refine ⟨htab.1, ?_, by have := htab.2.2.2.1; omega⟩
    split
    · have := htab.2.2.2.2 (by omega); omega
    · have := htab.2.2.1; omega
  have hmf_band : InBand (1000 * m) (1000 * m) 1000 mf := by
    refine ⟨hmf.1, ?_, ?_⟩
    · rw [hmf.2]; have : 1000 * m * (mf.toRat.2 : Int) = 1000 * (m * (mf.toRat.2 : Int)) := by ac_rfl
      omega
    · rw [hmf.2]; have : 1000 * m * (mf.toRat.2 : Int) = 1000 * (m * (mf.toRat.2 : Int)) := by ac_rfl
      omega
  have hmf64 := hmf_band.widen32
  have hln2 : InBand 693 694 1000 (FP.lit .f64 0x3fe62e42fefa39ef) := by decide
  have hmln2 := inBand_mul_nonneg .f64 (by decide) (1000 * m) (1000 * m) 693 694 (693 * m) (694 * m) 1000 10
    (FP.conv mf : F64) (FP.lit .f64 0x3fe62e42fefa39ef) hmf64 hln2 (by decide) (by decide)
    (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
  have hl := inBand_add .f64 (by decide) (693 * m - 1) (694 * m + 1) (if 136 ≤ q then 60 else 0) 700 1000 10
    _ _ hmln2 hhi_band (by decide) (by decide)
    (by split <;> omega) (by omega) (by decide)
  have h2 : InBand 2000 2000 1000 (FP.ofInt .f32 2) := by decide
  have h2f := inBand_mul_sym .f32 (by decide) 2000 10 20 1000 4 (FP.ofInt .f32 2) f
    (h2.weaken (by decide) (by decide)) hf (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hyd := inBand_add .f32 (by decide) 1000 2000 1000 2000 1000 4 y bigF hy hF
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hu := inBand_div_sym .f32 (by decide) 21 1999 11 1000 4 _ _ h2f
    (hyd.weaken (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hv := inBand_mul_sym .f32 (by decide) 12 12 1 1000 4 _ _ hu hu
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have huv := inBand_mul_sym .f32 (by decide) 12 2 1 1000 4 _ _ hu hv
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc3 : InBand (-100) 100 1000 (FP.lit .f32 0x3daaaac2) := by decide
  have hq_band := inBand_mul_sym .f32 (by decide) 2 100 1 1000 4 _ _ huv hc3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have huq := inBand_add .f32 (by decide) (-12) 12 (-2) 2 1000 4 _ _
    (hu.weaken (by decide) (by decide)) (hq_band.weaken (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have huq64 := huq.widen32.weaken (lo' := -15) (hi' := 15) (by decide) (by decide)
  have hsum := inBand_add .f64 (by decide) (693 * m - 1 + (if 136 ≤ q then 60 else 0) - 1)
    (694 * m + 1 + 700 + 1) (-15) 15 1000 10 _ _ hl huq64
    (by decide) (by decide) (by split <;> omega) (by omega) (by decide)
  have hlogb : InBand 1000 1000 1000 (logb32 .e) := by decide
  have hlo_pos : 0 < 693 * m - 1 + (if 136 ≤ q then 60 else 0) - 1 + -15 - 1 := by
    rcases hpos with h1 | h2
    · split <;> omega
    · simp only [h2, ite_true]; omega
  have hmul64 := inBand_mul_nonneg .f64 (by decide) 1000 1000
    (693 * m - 1 + (if 136 ≤ q then 60 else 0) - 1 + -15 - 1)
    (694 * m + 1 + 700 + 1 + 15 + 1)
    (693 * m - 1 + (if 136 ≤ q then 60 else 0) - 1 + -15 - 1)
    (694 * m + 1 + 700 + 1 + 15 + 1) 1000 10
    (logb32 .e) _ hlogb hsum (by decide) (by decide) (by decide) (by omega)
    (by omega) (by omega) (by omega) (by decide)
  let res64 : F64 := FP.mul (logb32 .e) (FP.add (FP.add (FP.mul (FP.conv mf : F64) (FP.lit .f64 0x3fe62e42fefa39ef))
      (JuliaLean.MathCov.C.tLogFloat32.getD (q - 128) (FP.lit .f64 0x7ff8000000000000)))
      (FP.conv (FP.add (FP.div (FP.mul (FP.ofInt .f32 2) f) (FP.add y bigF))
        (FP.mul (FP.mul (FP.div (FP.mul (FP.ofInt .f32 2) f) (FP.add y bigF))
          (FP.mul (FP.div (FP.mul (FP.ofInt .f32 2) f) (FP.add y bigF))
            (FP.div (FP.mul (FP.ofInt .f32 2) f) (FP.add y bigF)))) (FP.lit .f32 0x3daaaac2))) : F64))
  have hcap64 : res64.toRat.1.natAbs < res64.toRat.2 * 2 ^ 10 := by
    have hL := hmul64.2.1; have hU := hmul64.2.2
    have h1 := finite_den_pos res64 hmul64.1
    have hlo_nn : 0 ≤ (693 * m - 1 + (if 136 ≤ q then 60 else 0) - 1 + -15 - 1 - 1) * (res64.toRat.2 : Int) :=
      Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
    have hhi_lt : (694 * m + 1 + 700 + 1 + 15 + 1 + 1) * (res64.toRat.2 : Int) < 1000 * 1024 * (res64.toRat.2 : Int) :=
      Int.mul_lt_mul_of_pos_right (by omega) (Int.natCast_pos.mpr h1)
    change (693 * m - 1 + (if 136 ≤ q then 60 else 0) - 1 + -15 - 1 - 1) * (res64.toRat.2 : Int) ≤ 1000 * res64.toRat.1 at hL
    change 1000 * res64.toRat.1 ≤ (694 * m + 1 + 700 + 1 + 15 + 1 + 1) * (res64.toRat.2 : Int) at hU
    omega
  have hres := hmul64.narrow32 10 (by decide) (by decide) hcap64 (by decide)
  refine ⟨hres.1, hres.signbit_false (by decide) (by omega), ?_⟩
  have hU := hres.2.2
  have hpos_d := Int.natCast_nonneg (FP.conv res64 : F32).toRat.2
  have hbd : 694 * m + 1 + 700 + 1 + 15 + 1 + 1 + 1 ≤ 1000 * (m + 1) := by omega
  have hmul_bd := Int.mul_le_mul_of_nonneg_right hbd hpos_d
  have hmul_eq : 1000 * (m + 1) * ((FP.conv res64 : F32).toRat.2 : Int) = 1000 * ((m + 1) * ((FP.conv res64 : F32).toRat.2 : Int)) := by ac_rfl
  change (FP.conv res64 : F32).toRat.1 ≤ (m + 1) * ((FP.conv res64 : F32).toRat.2 : Int)
  change 1000 * (FP.conv res64 : F32).toRat.1 ≤ (694 * m + 1 + 700 + 1 + 15 + 1 + 1 + 1) * ((FP.conv res64 : F32).toRat.2 : Int) at hU
  omega

private theorem logProc1_64_pos_bounds (y mf bigF f : F64) (m : Int) (q : Nat)
    (hy : InBand 1000 2000 1000 y)
    (hmf : mf.isfinite = true ∧ mf.toRat.1 = m * (mf.toRat.2 : Int))
    (hmL : 0 ≤ m) (hmU : m ≤ 1023)
    (hF : InBand 1000 2000 1000 bigF)
    (htrunc : (FP.unsafeTrunc .i64 (FP.mul (FP.lit .f64 0x4060000000000000) bigF)).val = (q : Int))
    (hqL : 128 ≤ q) (hqU : q ≤ 256)
    (hf : InBand (-10) 10 1000 f)
    (hpos : 1 ≤ m ∨ 136 ≤ q) :
    let r := logProc1_64 y mf bigF f .e
    r.isfinite = true ∧ r.signbit = false ∧ r.toRat.1 ≤ (m + 1) * (r.toRat.2 : Int) := by
  unfold logProc1_64
  unfoldLog ln2Hi64; unfoldLog ln2Lo64; unfoldLog tLog64; unfoldLog lit64
  rw [htrunc]; dsimp only
  have hidx_eq : ((q : Int) - 127 - 1).toNat = q - 128 := by omega
  rw [hidx_eq]
  have htab := tLog64_bounds (q - 128) (by omega)
  rcases hpair : JuliaLean.MathFuncs.tLogFloat64.getD (q - 128) (0, 0) with ⟨hb, lb⟩
  rw [hpair] at htab
  dsimp only at htab ⊢
  let hi : F64 := FP.lit .f64 hb
  let lo : F64 := FP.lit .f64 lb
  have hhi_band : InBand (if 136 ≤ q then 60 else 0) 700 1000 hi := by
    refine ⟨htab.1, ?_, by dsimp only [hi]; have := htab.2.2.2.1; omega⟩
    split
    · dsimp only [hi]; have := htab.2.2.2.2.1 (by omega); omega
    · dsimp only [hi]; have := htab.2.2.1; omega
  have hlo_band : InBand (-1) 1 1000 lo := by
    have h := htab.2.2.2.2.2.2
    exact ⟨htab.2.2.2.2.2.1, by dsimp only [lo]; omega, by dsimp only [lo]; omega⟩
  have hmf_band : InBand (1000 * m) (1000 * m) 1000 mf := by
    refine ⟨hmf.1, ?_, ?_⟩
    · rw [hmf.2]; change (1000 * m) * (mf.toRat.2 : Int) ≤ 1000 * (m * (mf.toRat.2 : Int)); rw [Int.mul_assoc]; exact Int.le_refl _
    · rw [hmf.2]; change 1000 * (m * (mf.toRat.2 : Int)) ≤ (1000 * m) * (mf.toRat.2 : Int); rw [Int.mul_assoc]; exact Int.le_refl _
  have hln2hi : InBand 693 694 1000 (FP.lit .f64 0x3fe62e42fefa4000) := by decide
  have hln2lo : InBand (-1) 1 1000 (FP.lit .f64 0xbd48432a1b0e2634) := by decide
  have hmln2hi := inBand_mul_nonneg .f64 (by decide) (1000 * m) (1000 * m) 693 694 (693 * m) (694 * m) 1000 12
    mf (FP.lit .f64 0x3fe62e42fefa4000) hmf_band hln2hi (by decide) (by decide)
    (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
  have hlHi := inBand_add .f64 (by decide) (693 * m - 1) (694 * m + 1) (if 136 ≤ q then 60 else 0) 700 1000 12
    _ hi hmln2hi hhi_band (by decide) (by decide) (by split <;> omega) (by omega) (by decide)
  have hln2lo_tight : (FP.lit .f64 0xbd48432a1b0e2634).isfinite = true ∧
      1000000000 * (FP.lit .f64 0xbd48432a1b0e2634).toRat.1.natAbs ≤ (FP.lit .f64 0xbd48432a1b0e2634).toRat.2 := by decide
  have hmln2lo : InBand (-1) 1 1000 (FP.mul mf (FP.lit .f64 0xbd48432a1b0e2634)) := by
    have hmul_err := fp_mul_err .f64 (by decide) mf (FP.lit .f64 0xbd48432a1b0e2634) 1 hmf.1 hln2lo_tight.1 (by decide) (by
      have hm1 : mf.toRat.1.natAbs ≤ 1023 * mf.toRat.2 := by
        rw [hmf.2, Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_right mf.toRat.2 (by omega)
      have hk1 := hln2lo_tight.2
      rw [Int.natAbs_mul]
      have hprod := Nat.mul_le_mul hm1 hk1
      have hpos := Nat.mul_pos (finite_den_pos mf hmf.1) (finite_den_pos _ hln2lo_tight.1)
      have : 1000000000 * (mf.toRat.1.natAbs * (FP.lit .f64 0xbd48432a1b0e2634).toRat.1.natAbs) ≤
          1023 * (mf.toRat.2 * (FP.lit .f64 0xbd48432a1b0e2634).toRat.2) := by
        calc
          _ = mf.toRat.1.natAbs * (1000000000 * (FP.lit .f64 0xbd48432a1b0e2634).toRat.1.natAbs) := by ac_rfl
          _ ≤ (1023 * mf.toRat.2) * (FP.lit .f64 0xbd48432a1b0e2634).toRat.2 := hprod
          _ = _ := by ac_rfl
      omega)
    have hprod_le : (100000 * (mf.toRat.1 * (FP.lit .f64 0xbd48432a1b0e2634).toRat.1).natAbs) ≤
        mf.toRat.2 * (FP.lit .f64 0xbd48432a1b0e2634).toRat.2 := by
      have hm1 : mf.toRat.1.natAbs ≤ 1023 * mf.toRat.2 := by
        rw [hmf.2, Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_right mf.toRat.2 (by omega)
      have hprod := Nat.mul_le_mul hm1 hln2lo_tight.2
      rw [Int.natAbs_mul]
      have : 1000000000 * (mf.toRat.1.natAbs * (FP.lit .f64 0xbd48432a1b0e2634).toRat.1.natAbs) ≤
          1023 * (mf.toRat.2 * (FP.lit .f64 0xbd48432a1b0e2634).toRat.2) := by
        calc
          _ = mf.toRat.1.natAbs * (1000000000 * (FP.lit .f64 0xbd48432a1b0e2634).toRat.1.natAbs) := by ac_rfl
          _ ≤ (1023 * mf.toRat.2) * (FP.lit .f64 0xbd48432a1b0e2634).toRat.2 := hprod
          _ = _ := by ac_rfl
      omega
    have hprodI := Int.ofNat_le.mpr hprod_le
    simp only [Int.natCast_mul] at hprodI
    have hmul_b := inBand_from_err _ _ 100000 1 (-1) 1 _ hmul_err.1
      (Nat.mul_pos (finite_den_pos mf hmf.1) (finite_den_pos _ hln2lo_tight.1)) (by decide)
      hmul_err.2.2.2 (by decide)
      (by change (-1) * ((mf.toRat.2 * (FP.lit .f64 0xbd48432a1b0e2634).toRat.2 : Nat) : Int) ≤ 100000 * _; rw [Int.natCast_mul]; omega)
      (by change 100000 * _ ≤ 1 * ((mf.toRat.2 * (FP.lit .f64 0xbd48432a1b0e2634).toRat.2 : Nat) : Int); rw [Int.natCast_mul]; omega)
    exact ⟨hmul_b.1, by have := hmul_b.2.1; omega, by have := hmul_b.2.2; omega⟩
  have hlLo := inBand_add .f64 (by decide) (-1) 1 (-1) 1 1000 4 _ lo hmln2lo hlo_band
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : InBand 2000 2000 1000 (FP.ofInt .f64 2) := by decide
  have h2f := inBand_mul_sym .f64 (by decide) 2000 10 20 1000 4 (FP.ofInt .f64 2) f
    (h2.weaken (by decide) (by decide)) hf (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hyd := inBand_add .f64 (by decide) 1000 2000 1000 2000 1000 4 y bigF hy hF
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hu := inBand_div_sym .f64 (by decide) 21 1999 11 1000 4 _ _ h2f
    (hyd.weaken (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hv := inBand_mul_sym .f64 (by decide) 12 12 1 1000 4 _ _ hu hu
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have huv := inBand_mul_sym .f64 (by decide) 12 2 1 1000 4 _ _ hu hv
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let u64 : F64 := FP.div (FP.mul (FP.ofInt .f64 2) f) (FP.add y bigF)
  let v64 : F64 := FP.mul u64 u64
  have hhor : InBand (-200) 200 1000
      ((logConst horner64) v64 [FP.lit .f64 0x3fb5555555550286, FP.lit .f64 0x3f8999a0bc712416]) := by
    change InBand (-200) 200 1000 (FP.fma v64 (FP.lit .f64 0x3f8999a0bc712416) (FP.lit .f64 0x3fb5555555550286))
    have hc0 : InBand 80 90 1000 (FP.lit .f64 0x3fb5555555550286) := by decide
    have hc1 : InBand 10 20 1000 (FP.lit .f64 0x3f8999a0bc712416) := by decide
    have hdv := finite_den_pos v64 hv.1
    have hprod_le : Int.natAbs (v64.toRat.1 * (FP.lit .f64 0x3f8999a0bc712416).toRat.1 * (FP.lit .f64 0x3fb5555555550286).toRat.2 +
        (FP.lit .f64 0x3fb5555555550286).toRat.1 * ((v64.toRat.2 * (FP.lit .f64 0x3f8999a0bc712416).toRat.2 : Nat) : Int)) <
        v64.toRat.2 * (FP.lit .f64 0x3f8999a0bc712416).toRat.2 * (FP.lit .f64 0x3fb5555555550286).toRat.2 * 2 ^ 4 := by
      have hv1 := hv.2.1; have hv2 := hv.2.2
      have hcr : (FP.lit .f64 0x3f8999a0bc712416).toRat = (7205790053114902, 576460752303423488) ∧
          (FP.lit .f64 0x3fb5555555550286).toRat = (6004799503139462, 72057594037927936) := by decide
      rw [hcr.1, hcr.2]; dsimp only
      simp only [Int.natCast_mul, natCast_ofNat_int]
      change (-2) * (v64.toRat.2 : Int) ≤ 1000 * v64.toRat.1 at hv1
      change 1000 * v64.toRat.1 ≤ 2 * (v64.toRat.2 : Int) at hv2
      omega
    have herr := fp_fma64_err v64 (FP.lit .f64 0x3f8999a0bc712416) (FP.lit .f64 0x3fb5555555550286) 4
      hv.1 hc1.1 hc0.1 (by decide) hprod_le
    have hcr : (FP.lit .f64 0x3f8999a0bc712416).toRat = (7205790053114902, 576460752303423488) ∧
        (FP.lit .f64 0x3fb5555555550286).toRat = (6004799503139462, 72057594037927936) := by decide
    exact (inBand_from_err _ _ 1000 4 (-190) 190 _ herr.1
      (Nat.mul_pos (Nat.mul_pos hdv (by decide)) (by decide)) (by decide)
      (Nat.le_trans (Nat.mul_le_mul_left _ (by decide : 2 ^ 51 ≤ 2 ^ 53)) herr.2.2) (by decide)
      (by rw [hcr.1, hcr.2]; dsimp only; simp only [Int.natCast_mul, natCast_ofNat_int]; have hv1 := hv.2.1; have hv2 := hv.2.2; change (-2) * (v64.toRat.2 : Int) ≤ 1000 * v64.toRat.1 at hv1; change 1000 * v64.toRat.1 ≤ 2 * (v64.toRat.2 : Int) at hv2; omega)
      (by rw [hcr.1, hcr.2]; dsimp only; simp only [Int.natCast_mul, natCast_ofNat_int]; have hv1 := hv.2.1; have hv2 := hv.2.2; change (-2) * (v64.toRat.2 : Int) ≤ 1000 * v64.toRat.1 at hv1; change 1000 * v64.toRat.1 ≤ 2 * (v64.toRat.2 : Int) at hv2; omega)).weaken
      (by decide) (by decide)
  have hq_band := inBand_mul_sym .f64 (by decide) 2 200 1 1000 4 _ _ huv hhor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hql := inBand_add .f64 (by decide) (-2) 2 (-3) 3 1000 4 _ _
    (hq_band.weaken (by decide) (by decide)) (hlLo.weaken (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have huql := inBand_add .f64 (by decide) (-12) 12 (-6) 6 1000 4 _ _
    (hu.weaken (by decide) (by decide)) (hql.weaken (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  let lHi64 : F64 := FP.add (FP.mul mf (FP.lit .f64 0x3fe62e42fefa4000)) hi
  have hzero_mul : InBand (-1) 1 1000 (FP.mul (logbL64 .e) lHi64) := by
    have h0 : InBand 0 0 1000 (logbL64 .e) := by decide
    exact inBand_mul_sym .f64 (by decide) 0 1000000 0 1000 4 (logbL64 .e) lHi64
      (h0.weaken (by decide) (by decide)) (hlHi.weaken (by split <;> omega) (by omega))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hinner := inBand_fma64_unit _ _ (-19) 19 (-1) 1 1000 4 huql hzero_mul
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hres := inBand_fma64_unit _ _ (693 * m - 1 + (if 136 ≤ q then 60 else 0) - 1)
    (694 * m + 1 + 700 + 1) (-21) 21 1000 12 hlHi (hinner.weaken (by decide) (by decide))
    (by decide) (by decide) (by split <;> omega) (by omega) (by decide)
  have hlo_pos : 0 < 693 * m - 1 + (if 136 ≤ q then 60 else 0) - 1 + -21 - 1 := by
    rcases hpos with h1 | h2
    · split <;> omega
    · simp only [h2, ite_true]; omega
  have hfin_final (r : F64)
      (hr : InBand (693 * m - 1 + (if 136 ≤ q then 60 else 0) - 1 + -21 - 1)
        (694 * m + 1 + 700 + 1 + 21 + 1) 1000 r) :
      r.isfinite = true ∧ r.signbit = false ∧ r.toRat.1 ≤ (m + 1) * (r.toRat.2 : Int) := by
    refine ⟨hr.1, hr.signbit_false (by decide) hlo_pos, ?_⟩
    have hU := hr.2.2
    have hbd : 694 * m + 1 + 700 + 1 + 21 + 1 ≤ 1000 * (m + 1) := by omega
    have hmul_bd := Int.mul_le_mul_of_nonneg_right hbd (Int.natCast_nonneg r.toRat.2)
    have hmul_eq : 1000 * (m + 1) * (r.toRat.2 : Int) = 1000 * ((m + 1) * (r.toRat.2 : Int)) := by ac_rfl
    omega
  have hlogbU : logbU64 .e = FP.lit .f64 0x3ff0000000000000 := rfl
  rw [hlogbU]
  exact hfin_final _ hres


/-! ## `logProc2` bounds (nonnegative small inputs) -/

private theorem logProc2_32_pos_bounds (f : F32) (hf : f.isfinite = true) (hfs : f.signbit = false)
    (hfU : 10 * f.toRat.1 ≤ (f.toRat.2 : Int)) :
    let r := logProc2_32 f .e
    r.isfinite = true ∧ r.signbit = false ∧ r.toRat.1 ≤ (r.toRat.2 : Int) := by
  unfold logProc2_32
  unfoldLog lit32
  have hf_nn := (finite_numerator_sign f hf).1 hfs
  have hfb : InBand 0 100 1000 f := ⟨hf, by omega, by omega⟩
  have h2_32 : InBand 2000 2000 1000 (FP.ofInt .f32 2) := by decide
  have h2f_b := inBand_mul_nonneg .f32 (by decide) 2000 2000 0 100 0 200 1000 4
    (FP.ofInt .f32 2) f h2_32 hfb (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have h2f_s : (FP.mul (FP.ofInt .f32 2) f).signbit = false := by
    have h2r : (FP.ofInt .f32 2).isfinite = true ∧ (FP.ofInt .f32 2).signbit = false ∧
        0 ≤ (FP.ofInt .f32 2).toRat.1 := by decide
    have herr := fp_mul_err .f32 (by decide) (FP.ofInt .f32 2) f 4 h2r.1 hf (by decide) (by
      have hfd := finite_den_pos f hf
      have h2v : (FP.ofInt .f32 2).toRat = (8388608, 4194304) := by decide
      rw [h2v]; dsimp only; omega)
    exact herr.2.2.1 (Int.mul_nonneg h2r.2.2 hf_nn) h2r.2.1 hfs
  have h2f_nn := (finite_numerator_sign _ h2f_b.1).1 h2f_s
  have h2f_64 := (InBand.widen32 (lo := 0) (hi := 201) (D := 1000) ⟨h2f_b.1, by omega, h2f_b.2.2⟩)
  have h2f_64s : (FP.conv (FP.mul (FP.ofInt .f32 2) f) : F64).signbit = false :=
    (RationalRounding.convert_class .f32 .f64 _ (UnitValue.finite_not_nan _ h2f_b.1)).2.trans h2f_s
  have h2f_64nn := (finite_numerator_sign _ h2f_64.1).1 h2f_64s
  have hf64 := hfb.widen32
  have h2_64 : InBand 2000 2000 1000 (FP.ofInt .f64 2) := by decide
  have hden := inBand_add .f64 (by decide) 2000 2000 0 100 1000 4 (FP.ofInt .f64 2) (FP.conv f : F64)
    h2_64 hf64 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hden_s : (FP.add (FP.ofInt .f64 2) (FP.conv f : F64)).signbit = false :=
    hden.signbit_false (by decide) (by decide)
  have hden_pos : 0 < (FP.add (FP.ofInt .f64 2) (FP.conv f : F64)).toRat.1 := by
    have hd := Int.natCast_pos.mpr (finite_den_pos _ hden.1); have := hden.2.1; omega
  let u64 := FP.div (FP.conv (FP.mul (FP.ofInt .f32 2) f) : F64) (FP.add (FP.ofInt .f64 2) (FP.conv f : F64))
  have hu64_b := inBand_div_sym .f64 (by decide) 201 1999 101 1000 4 _ _
    (h2f_64.weaken (by decide) (by decide)) (hden.weaken (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hu64_s : u64.signbit = false := by
    have herr := fp_div_pos_err .f64 (by decide) _ _ 4 h2f_64.1 hden.1 hden_pos (by decide) (by
      have h1 := h2f_64.2.2; have h2 := hden.2.1
      have hdx := Int.natCast_pos.mpr (finite_den_pos _ h2f_64.1)
      have hdy := Int.natCast_pos.mpr (finite_den_pos _ hden.1)
      have hEq1 : (FP.conv (FP.mul (FP.ofInt .f32 2) f) : F64).toRat.1.natAbs *
          (FP.add (FP.ofInt .f64 2) (FP.conv f : F64)).toRat.2 =
          ((FP.conv (FP.mul (FP.ofInt .f32 2) f) : F64).toRat.1 *
            ((FP.add (FP.ofInt .f64 2) (FP.conv f : F64)).toRat.2 : Int)).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      have hA : ((FP.conv (FP.mul (FP.ofInt .f32 2) f) : F64).toRat.1 *
          ((FP.add (FP.ofInt .f64 2) (FP.conv f : F64)).toRat.2 : Int)) * 1000 * 1999 ≤
          201 * ((FP.conv (FP.mul (FP.ofInt .f32 2) f) : F64).toRat.2 : Int) *
            (1000 * (FP.add (FP.ofInt .f64 2) (FP.conv f : F64)).toRat.1) := by
        have hm1 := Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (Int.natCast_nonneg (FP.add (FP.ofInt .f64 2) (FP.conv f : F64)).toRat.2) (by decide : (0 : Int) ≤ 1999))
        have hm2 := Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 201) (Int.natCast_nonneg (FP.conv (FP.mul (FP.ofInt .f32 2) f) : F64).toRat.2))
        change 1000 * _ * _ ≤ _ at hm1
        change _ ≤ _ * (1000 * _) at hm2
        have hL1 : 1000 * (FP.conv (FP.mul (FP.ofInt .f32 2) f) : F64).toRat.1 *
            (((FP.add (FP.ofInt .f64 2) (FP.conv f : F64)).toRat.2 : Int) * 1999) =
            (FP.conv (FP.mul (FP.ofInt .f32 2) f) : F64).toRat.1 *
            ((FP.add (FP.ofInt .f64 2) (FP.conv f : F64)).toRat.2 : Int) * 1000 * 1999 := by ac_rfl
        have hM : 201 * ((FP.conv (FP.mul (FP.ofInt .f32 2) f) : F64).toRat.2 : Int) *
            (((FP.add (FP.ofInt .f64 2) (FP.conv f : F64)).toRat.2 : Int) * 1999) =
            201 * ((FP.conv (FP.mul (FP.ofInt .f32 2) f) : F64).toRat.2 : Int) *
            (1999 * ((FP.add (FP.ofInt .f64 2) (FP.conv f : F64)).toRat.2 : Int)) := by ac_rfl
        rw [hL1, hM] at hm1
        exact Int.le_trans hm1 hm2
      have hB : 0 ≤ (FP.conv (FP.mul (FP.ofInt .f32 2) f) : F64).toRat.1 *
          ((FP.add (FP.ofInt .f64 2) (FP.conv f : F64)).toRat.2 : Int) :=
        Int.mul_nonneg h2f_64nn (Int.natCast_nonneg _)
      have hC : 0 < ((FP.conv (FP.mul (FP.ofInt .f32 2) f) : F64).toRat.2 : Int) *
          (FP.add (FP.ofInt .f64 2) (FP.conv f : F64)).toRat.1 := Int.mul_pos hdx hden_pos
      have hcast : (((FP.conv (FP.mul (FP.ofInt .f32 2) f) : F64).toRat.2 *
          (FP.add (FP.ofInt .f64 2) (FP.conv f : F64)).toRat.1.natAbs : Nat) : Int) =
          ((FP.conv (FP.mul (FP.ofInt .f32 2) f) : F64).toRat.2 : Int) *
          (FP.add (FP.ofInt .f64 2) (FP.conv f : F64)).toRat.1 := by
        rw [Int.natCast_mul, Int.natAbs_of_nonneg (Int.le_of_lt hden_pos)]
      have hA1 : (FP.conv (FP.mul (FP.ofInt .f32 2) f) : F64).toRat.1 *
          ((FP.add (FP.ofInt .f64 2) (FP.conv f : F64)).toRat.2 : Int) * 1000 * 1999 =
          1999000 * ((FP.conv (FP.mul (FP.ofInt .f32 2) f) : F64).toRat.1 *
            ((FP.add (FP.ofInt .f64 2) (FP.conv f : F64)).toRat.2 : Int)) := by
        rw [show (1999000 : Int) = 1000 * 1999 by decide]; ac_rfl
      have hA2 : 201 * ((FP.conv (FP.mul (FP.ofInt .f32 2) f) : F64).toRat.2 : Int) *
          (1000 * (FP.add (FP.ofInt .f64 2) (FP.conv f : F64)).toRat.1) =
          201000 * (((FP.conv (FP.mul (FP.ofInt .f32 2) f) : F64).toRat.2 : Int) *
            (FP.add (FP.ofInt .f64 2) (FP.conv f : F64)).toRat.1) := by
        rw [show (201000 : Int) = 201 * 1000 by decide]; ac_rfl
      rw [hA1, hA2] at hA
      have hI : (((FP.conv (FP.mul (FP.ofInt .f32 2) f) : F64).toRat.1 *
          ((FP.add (FP.ofInt .f64 2) (FP.conv f : F64)).toRat.2 : Int)).natAbs : Int) <
          (((FP.conv (FP.mul (FP.ofInt .f32 2) f) : F64).toRat.2 *
            (FP.add (FP.ofInt .f64 2) (FP.conv f : F64)).toRat.1.natAbs * 2 ^ 4 : Nat) : Int) := by
        rw [Int.natAbs_of_nonneg hB, Int.natCast_mul, hcast, natCast_2p4]
        omega
      exact Int.ofNat_lt.mp hI)
    exact herr.2.2.1 h2f_64nn h2f_64s
  have hu64_nn := (finite_numerator_sign u64 hu64_b.1).1 hu64_s
  have hu64_b0 : InBand 0 102 1000 u64 := ⟨hu64_b.1, by omega, hu64_b.2.2⟩
  let u : F32 := FP.conv u64
  have hu_b := hu64_b0.narrow32 4 (by decide) (by decide) (by have := hu64_b0.2.2; have := finite_den_pos u64 hu64_b.1; omega) (by decide)
  have hu_s : u.signbit = false :=
    (RationalRounding.convert_class .f64 .f32 u64 (UnitValue.finite_not_nan u64 hu64_b.1)).2.trans hu64_s
  have hu_nn := (finite_numerator_sign u hu_b.1).1 hu_s
  have hu_b0 : InBand 0 103 1000 u := ⟨hu_b.1, by omega, hu_b.2.2⟩
  let v := FP.mul u u
  have hv_b := inBand_mul_nonneg .f32 (by decide) 0 103 0 103 0 11 1000 4 u u hu_b0 hu_b0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hv_s : v.signbit = false :=
    (fp_mul_err .f32 (by decide) u u 4 hu_b.1 hu_b.1 (by decide) (by
      have h1 : 1000 * u.toRat.1 ≤ 103 * (u.toRat.2 : Int) := hu_b0.2.2
      have h2 := Int.mul_le_mul h1 h1 (by omega) (by omega)
      have hL : 1000 * u.toRat.1 * (1000 * u.toRat.1) = 1000000 * (u.toRat.1 * u.toRat.1) := by
        rw [show (1000000 : Int) = 1000 * 1000 by decide]; ac_rfl
      have hR : 103 * (u.toRat.2 : Int) * (103 * (u.toRat.2 : Int)) = 10609 * ((u.toRat.2 : Int) * (u.toRat.2 : Int)) := by
        rw [show (10609 : Int) = 103 * 103 by decide]; ac_rfl
      rw [hL, hR] at h2
      have hpos := Int.mul_pos (Int.natCast_pos.mpr (finite_den_pos u hu_b.1)) (Int.natCast_pos.mpr (finite_den_pos u hu_b.1))
      have hnn := Int.mul_nonneg hu_nn hu_nn
      have hcast : ((u.toRat.2 * u.toRat.2 * 2 ^ 4 : Nat) : Int) = 16 * ((u.toRat.2 : Int) * (u.toRat.2 : Int)) := by
        simp only [Int.natCast_mul, natCast_2p4]; ac_rfl
      exact Int.ofNat_lt.mp (by rw [hcast, Int.natAbs_of_nonneg hnn]; omega))).2.2.1 (Int.mul_nonneg hu_nn hu_nn) hu_s hu_s
  have hv_nn := (finite_numerator_sign v hv_b.1).1 hv_s
  have hv_b0 : InBand 0 12 1000 v := ⟨hv_b.1, by omega, hv_b.2.2⟩
  let uv := FP.mul u v
  have huv_b := inBand_mul_nonneg .f32 (by decide) 0 103 0 12 0 2 1000 4 u v hu_b0 hv_b0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have huv_s : uv.signbit = false :=
    (fp_mul_err .f32 (by decide) u v 4 hu_b.1 hv_b.1 (by decide) (by
      have h1 : 1000 * u.toRat.1 ≤ 103 * (u.toRat.2 : Int) := hu_b0.2.2
      have h2 : 1000 * v.toRat.1 ≤ 12 * (v.toRat.2 : Int) := hv_b0.2.2
      have hp := Int.mul_le_mul h1 h2 (by omega) (by omega)
      have hL : 1000 * u.toRat.1 * (1000 * v.toRat.1) = 1000000 * (u.toRat.1 * v.toRat.1) := by
        rw [show (1000000 : Int) = 1000 * 1000 by decide]; ac_rfl
      have hR : 103 * (u.toRat.2 : Int) * (12 * (v.toRat.2 : Int)) = 1236 * ((u.toRat.2 : Int) * (v.toRat.2 : Int)) := by
        rw [show (1236 : Int) = 103 * 12 by decide]; ac_rfl
      rw [hL, hR] at hp
      have hpos := Int.mul_pos (Int.natCast_pos.mpr (finite_den_pos u hu_b.1)) (Int.natCast_pos.mpr (finite_den_pos v hv_b.1))
      have hnn := Int.mul_nonneg hu_nn hv_nn
      have hcast : ((u.toRat.2 * v.toRat.2 * 2 ^ 4 : Nat) : Int) = 16 * ((u.toRat.2 : Int) * (v.toRat.2 : Int)) := by
        simp only [Int.natCast_mul, natCast_2p4]; ac_rfl
      exact Int.ofNat_lt.mp (by rw [hcast, Int.natAbs_of_nonneg hnn]; omega))).2.2.1 (Int.mul_nonneg hu_nn hv_nn) hu_s hv_s
  have huv_nn := (finite_numerator_sign uv huv_b.1).1 huv_s
  have huv_b0 : InBand 0 3 1000 uv := ⟨huv_b.1, by omega, huv_b.2.2⟩
  let h := JuliaLean.MathCov.Exp.horner v [FP.lit .f32 0x3daaaaa9, FP.lit .f32 0x3c4d0095]
  have hh_b : InBand 50 150 1000 h := by
    change InBand 50 150 1000 (FP.fma v (FP.lit .f32 0x3c4d0095) (FP.lit .f32 0x3daaaaa9))
    obtain ⟨sf, hsf⟩ := RoundBound.fma32_eq_roundRat v (FP.lit .f32 0x3c4d0095) (FP.lit .f32 0x3daaaaa9)
      hv_b.1 (by decide) (by decide)
    have hcr : (FP.lit .f32 0x3c4d0095).toRat = (13435029, 1073741824) ∧
        (FP.lit .f32 0x3daaaaa9).toRat = (11184809, 134217728) := by decide
    have hdv := finite_den_pos v hv_b.1
    have hdn : 0 < v.toRat.2 * (FP.lit .f32 0x3c4d0095).toRat.2 * (FP.lit .f32 0x3daaaaa9).toRat.2 :=
      Nat.mul_pos (Nat.mul_pos hdv (by decide)) (by decide)
    have hcap : Int.natAbs (v.toRat.1 * (FP.lit .f32 0x3c4d0095).toRat.1 * (FP.lit .f32 0x3daaaaa9).toRat.2 +
        (FP.lit .f32 0x3daaaaa9).toRat.1 * ((v.toRat.2 * (FP.lit .f32 0x3c4d0095).toRat.2 : Nat) : Int)) <
        v.toRat.2 * (FP.lit .f32 0x3c4d0095).toRat.2 * (FP.lit .f32 0x3daaaaa9).toRat.2 * 2 ^ 4 := by
      rw [hcr.1, hcr.2]; dsimp only; simp only [Int.natCast_mul, natCast_ofNat_int]
      have := hv_b0.2.1; have := hv_b0.2.2; omega
    have hrr := round_err_pow .f32 _ _ sf 4 hdn (by decide) hcap
    rw [← hsf] at hrr
    have herr2 : Int.natAbs ((FP.fma v (FP.lit .f32 0x3c4d0095) (FP.lit .f32 0x3daaaaa9)).toRat.1 *
        ((v.toRat.2 * (FP.lit .f32 0x3c4d0095).toRat.2 * (FP.lit .f32 0x3daaaaa9).toRat.2 : Nat) : Int) -
        (v.toRat.1 * (FP.lit .f32 0x3c4d0095).toRat.1 * (FP.lit .f32 0x3daaaaa9).toRat.2 +
          (FP.lit .f32 0x3daaaaa9).toRat.1 * ((v.toRat.2 * (FP.lit .f32 0x3c4d0095).toRat.2 : Nat) : Int)) *
        ((FP.fma v (FP.lit .f32 0x3c4d0095) (FP.lit .f32 0x3daaaaa9)).toRat.2 : Int)) * 2 ^ (FTy.f32.fmt.sb - 1) ≤
        v.toRat.2 * (FP.lit .f32 0x3c4d0095).toRat.2 * (FP.lit .f32 0x3daaaaa9).toRat.2 *
        (FP.fma v (FP.lit .f32 0x3c4d0095) (FP.lit .f32 0x3daaaaa9)).toRat.2 * 2 ^ 4 :=
      Nat.le_trans (Nat.mul_le_mul_left _ (by decide : 2 ^ (FTy.f32.fmt.sb - 1) ≤ 2 ^ (FTy.f32.fmt.sb + 1))) hrr.2
    exact (inBand_from_err _ _ 1000 4 60 140 _ hrr.1 hdn (by decide) herr2 (by decide)
      (by rw [hcr.1, hcr.2]; dsimp only; simp only [Int.natCast_mul, natCast_ofNat_int]; have := hv_b0.2.1; have := hv_b0.2.2; omega)
      (by rw [hcr.1, hcr.2]; dsimp only; simp only [Int.natCast_mul, natCast_ofNat_int]; have := hv_b0.2.1; have := hv_b0.2.2; omega)).weaken
      (by decide) (by decide)
  have hh_s : h.signbit = false := hh_b.signbit_false (by decide) (by decide)
  have hh_nn := (finite_numerator_sign h hh_b.1).1 hh_s
  let q := FP.mul uv h
  have hq_b := inBand_mul_nonneg .f32 (by decide) 0 3 50 150 0 1 1000 4 uv h huv_b0 hh_b
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq_s : q.signbit = false :=
    (fp_mul_err .f32 (by decide) uv h 4 huv_b.1 hh_b.1 (by decide) (by
      have h1 : 1000 * uv.toRat.1 ≤ 3 * (uv.toRat.2 : Int) := huv_b0.2.2
      have h2 : 1000 * h.toRat.1 ≤ 150 * (h.toRat.2 : Int) := hh_b.2.2
      have hp := Int.mul_le_mul h1 h2 (by omega) (by omega)
      have hL : 1000 * uv.toRat.1 * (1000 * h.toRat.1) = 1000000 * (uv.toRat.1 * h.toRat.1) := by
        rw [show (1000000 : Int) = 1000 * 1000 by decide]; ac_rfl
      have hR : 3 * (uv.toRat.2 : Int) * (150 * (h.toRat.2 : Int)) = 450 * ((uv.toRat.2 : Int) * (h.toRat.2 : Int)) := by
        rw [show (450 : Int) = 3 * 150 by decide]; ac_rfl
      rw [hL, hR] at hp
      have hpos := Int.mul_pos (Int.natCast_pos.mpr (finite_den_pos uv huv_b.1)) (Int.natCast_pos.mpr (finite_den_pos h hh_b.1))
      have hnn := Int.mul_nonneg huv_nn hh_nn
      have hcast : ((uv.toRat.2 * h.toRat.2 * 2 ^ 4 : Nat) : Int) = 16 * ((uv.toRat.2 : Int) * (h.toRat.2 : Int)) := by
        simp only [Int.natCast_mul, natCast_2p4]; ac_rfl
      exact Int.ofNat_lt.mp (by rw [hcast, Int.natAbs_of_nonneg hnn]; omega))).2.2.1 (Int.mul_nonneg huv_nn hh_nn) huv_s hh_s
  have hq_nn := (finite_numerator_sign q hq_b.1).1 hq_s
  have hq64 := (InBand.widen32 (lo := 0) (hi := 2) (D := 1000) ⟨hq_b.1, by dsimp only [q] at hq_nn; omega, hq_b.2.2⟩)
  have hq64_s : (FP.conv q : F64).signbit = false :=
    (RationalRounding.convert_class .f32 .f64 q (UnitValue.finite_not_nan q hq_b.1)).2.trans hq_s
  have hq64_nn := (finite_numerator_sign _ hq64.1).1 hq64_s
  let sum64 := FP.add u64 (FP.conv q : F64)
  have hsum_b := inBand_add .f64 (by decide) 0 102 0 2 1000 4 u64 (FP.conv q : F64) hu64_b0 hq64
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsum_s : sum64.signbit = false :=
    (fp_add_err .f64 (by decide) u64 (FP.conv q : F64) 4 hu64_b.1 hq64.1 (by decide) (by
      have h1 : 1000 * u64.toRat.1 ≤ 102 * (u64.toRat.2 : Int) := hu64_b0.2.2
      have h2 : 1000 * (FP.conv q : F64).toRat.1 ≤ 2 * ((FP.conv q : F64).toRat.2 : Int) := hq64.2.2
      have hd1 := Int.natCast_pos.mpr (finite_den_pos u64 hu64_b.1)
      have hd2 : (0 : Int) < ((FP.conv q : F64).toRat.2 : Int) := Int.natCast_pos.mpr (finite_den_pos _ hq64.1)
      have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hd2)
      have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hd1)
      have hnn : 0 ≤ u64.toRat.1 * ((FP.conv q : F64).toRat.2 : Int) + (FP.conv q : F64).toRat.1 * (u64.toRat.2 : Int) :=
        Int.add_nonneg (Int.mul_nonneg hu64_nn (Int.le_of_lt hd2)) (Int.mul_nonneg hq64_nn (Int.le_of_lt hd1))
      have hL1 : 1000 * u64.toRat.1 * ((FP.conv q : F64).toRat.2 : Int) = 1000 * (u64.toRat.1 * ((FP.conv q : F64).toRat.2 : Int)) := by ac_rfl
      have hL2 : 1000 * (FP.conv q : F64).toRat.1 * (u64.toRat.2 : Int) = 1000 * ((FP.conv q : F64).toRat.1 * (u64.toRat.2 : Int)) := by ac_rfl
      have hR1 : 102 * (u64.toRat.2 : Int) * ((FP.conv q : F64).toRat.2 : Int) = 102 * ((u64.toRat.2 : Int) * ((FP.conv q : F64).toRat.2 : Int)) := by ac_rfl
      have hR2 : 2 * ((FP.conv q : F64).toRat.2 : Int) * (u64.toRat.2 : Int) = 2 * ((u64.toRat.2 : Int) * ((FP.conv q : F64).toRat.2 : Int)) := by ac_rfl
      rw [hL1, hR1] at h1'; rw [hL2, hR2] at h2'
      have hcast : ((u64.toRat.2 * (FP.conv q : F64).toRat.2 * 2 ^ 4 : Nat) : Int) =
          16 * ((u64.toRat.2 : Int) * ((FP.conv q : F64).toRat.2 : Int)) := by
        simp only [Int.natCast_mul, natCast_2p4]; ac_rfl
      have hpos := Int.mul_pos hd1 hd2
      exact Int.ofNat_lt.mp (by rw [hcast, Int.natAbs_of_nonneg hnn]; omega))).2.2.1
      (Int.add_nonneg (Int.mul_nonneg hu64_nn (Int.natCast_nonneg _)) (Int.mul_nonneg hq64_nn (Int.natCast_nonneg _))) hu64_s hq64_s
  have hsum_nn := (finite_numerator_sign sum64 hsum_b.1).1 hsum_s
  have hsum_b0 : InBand 0 105 1000 sum64 := ⟨hsum_b.1, by omega, hsum_b.2.2⟩
  have hlogb : InBand 1000 1000 1000 (logb32 .e) := by decide
  have hlogb_s : (logb32 .e).signbit = false ∧ 0 ≤ (logb32 .e).toRat.1 := by decide
  let prod64 := FP.mul (logb32 .e) sum64
  have hprod_b := inBand_mul_nonneg .f64 (by decide) 1000 1000 0 105 0 105 1000 4 (logb32 .e) sum64
    hlogb hsum_b0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hprod_s : prod64.signbit = false :=
    (fp_mul_err .f64 (by decide) (logb32 .e) sum64 4 hlogb.1 hsum_b.1 (by decide) (by
      have h1r : (logb32 .e).toRat = (4503599627370496, 4503599627370496) := by decide
      rw [h1r]; dsimp only; have := hsum_b0.2.2; have := finite_den_pos sum64 hsum_b.1; omega)).2.2.1
      (Int.mul_nonneg hlogb_s.2 hsum_nn) hlogb_s.1 hsum_s
  have hprod_nn := (finite_numerator_sign prod64 hprod_b.1).1 hprod_s
  have hpbU : 1000 * prod64.toRat.1 ≤ 106 * (prod64.toRat.2 : Int) := hprod_b.2.2
  have hprod_b0 : InBand 0 106 1000 prod64 := ⟨hprod_b.1, by omega, hpbU⟩
  have hres_b := hprod_b0.narrow32 4 (by decide) (by decide) (by have := finite_den_pos prod64 hprod_b.1; omega) (by decide)
  have hres_s : (FP.conv prod64 : F32).signbit = false :=
    (RationalRounding.convert_class .f64 .f32 prod64 (UnitValue.finite_not_nan prod64 hprod_b.1)).2.trans hprod_s
  change (FP.conv prod64 : F32).isfinite = true ∧ (FP.conv prod64 : F32).signbit = false ∧
    (FP.conv prod64 : F32).toRat.1 ≤ ((FP.conv prod64 : F32).toRat.2 : Int)
  exact ⟨hres_b.1, hres_s, by have := hres_b.2.2; omega⟩

/-! ## Relative-to-`f` error tracking for `logProc2_64` -/

private def RelBand (a b : Int) (f y : F64) : Prop :=
  y.isfinite = true ∧
    a * (f.toRat.1 * (y.toRat.2 : Int)) ≤ 100 * (y.toRat.1 * (f.toRat.2 : Int)) ∧
    100 * (y.toRat.1 * (f.toRat.2 : Int)) ≤ b * (f.toRat.1 * (y.toRat.2 : Int))

private theorem raw64_rel_err (f : F64) (hf : f.isfinite = true)
    (hf_lo : (f.toRat.2 : Int) ≤ f.toRat.1 * 2 ^ 53) (hf_hi : f.toRat.1 ≤ (f.toRat.2 : Int))
    (n : Int) (d : Nat) (s : Bool) (hd : 0 < d)
    (hcap : n.natAbs * f.toRat.2 ≤ 4 * f.toRat.1.natAbs * d) :
    let y : F64 := Fl.ofF64 (Float.F64.roundRat n d s)
    y.isfinite = true ∧
      1000 * Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * f.toRat.2 ≤
        d * y.toRat.2 * f.toRat.1.natAbs := by
  have hdf := finite_den_pos f hf
  have hf_pos : 0 < f.toRat.1 := by omega
  have hf_abs : f.toRat.1.natAbs = f.toRat.1.toNat ∧ (f.toRat.1.natAbs : Int) = f.toRat.1 := by omega
  let e : Int := Fl.floorLog2Rat f.toRat.1.natAbs f.toRat.2
  have he_lo : -53 ≤ e := by
    refine Classical.byContradiction (fun hlt => ?_)
    have h1 := (floorLog2Rat_lt_iff f.toRat.1.natAbs f.toRat.2 (-53) (by omega) hdf).mp (by omega)
    simp only [show ¬ (-53 : Int) ≥ 0 by decide, ite_false, show (-(-53 : Int)).toNat = 53 by decide] at h1
    omega
  have he_hi : e ≤ 0 := by
    have h1 : f.toRat.1.natAbs < f.toRat.2 * 2 ^ 1 := by omega
    have h2 := RationalFinite.floorLog2Rat_lt_of_lt_pow f.toRat.1.natAbs f.toRat.2 1 (by omega) hdf h1
    omega
  by_cases he_small : e ≤ -3
  · let m : Nat := (-e - 3).toNat
    have hm_le : m ≤ 50 := by dsimp [m]; omega
    have hf_lt : f.toRat.1.natAbs * 2 ^ (m + 2) < f.toRat.2 := by
      have h1 := (floorLog2Rat_lt_iff f.toRat.1.natAbs f.toRat.2 (e + 1) (by omega) hdf).mp (by omega)
      have hneg : ¬ (e + 1 ≥ 0) := by omega
      have hto : (-(e + 1)).toNat = m + 2 := by dsimp [m]; omega
      simpa only [hneg, ite_false, hto] using h1
    have hf_ge : f.toRat.2 ≤ f.toRat.1.natAbs * 2 ^ (m + 3) := by
      have h1 := (iff_not (floorLog2Rat_lt_iff f.toRat.1.natAbs f.toRat.2 e (by omega) hdf)).mp (by omega)
      have hneg : ¬ (e ≥ 0) := by omega
      have hto : (-e).toNat = m + 3 := by dsimp [m]; omega
      simp only [hneg, ite_false, hto] at h1; omega
    have hn_cap : n.natAbs * 2 ^ m < d := by
      have h1 := Nat.mul_le_mul_right (2 ^ m) hcap
      have hL : n.natAbs * f.toRat.2 * 2 ^ m = (n.natAbs * 2 ^ m) * f.toRat.2 := by ac_rfl
      have hR : 4 * f.toRat.1.natAbs * d * 2 ^ m = (f.toRat.1.natAbs * 2 ^ (m + 2)) * d := by
        rw [Nat.pow_add]; change _ = f.toRat.1.natAbs * (2 ^ m * 4) * d; ac_rfl
      rw [hL, hR] at h1
      have h2 : (f.toRat.1.natAbs * 2 ^ (m + 2)) * d < f.toRat.2 * d := Nat.mul_lt_mul_of_pos_right hf_lt hd
      rw [Nat.mul_comm f.toRat.2 d] at h2
      exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 h2)
    have hraw := raw64_round_err_neg n d s m hd (by omega) hn_cap
    let y : F64 := Fl.ofF64 (Float.F64.roundRat n d s)
    have hyf : y.isfinite = true := (ofF64_isfinite_f64 _).trans hraw.1
    refine ⟨hyf, ?_⟩
    have herr : Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * 2 ^ (m + 53) ≤ d * y.toRat.2 := by
      have hyr : y.toRat = (Float.F64.roundRat n d s).toRat := ofF64_toRat_f64 _
      rw [hyr]; exact hraw.2.2.2
    have hpow : 1000 * 2 ^ (m + 3) ≤ 2 ^ (m + 53) := by
      rw [show m + 53 = (m + 3) + 50 by omega, Nat.pow_add 2 (m + 3) 50, Nat.mul_comm (2 ^ (m + 3))]
      exact Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 1000 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 10 ≤ 50)))
    have hstep1 := Nat.mul_le_mul_right f.toRat.2 (Nat.mul_le_mul_left (Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int))) hpow)
    have hstep2 := Nat.mul_le_mul_right (f.toRat.1.natAbs * 2 ^ (m + 3)) herr
    have hstep3 := Nat.mul_le_mul_left (Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * 2 ^ (m + 53)) hf_ge
    have hcomb : 1000 * Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * f.toRat.2 * 2 ^ (m + 3) ≤
        d * y.toRat.2 * f.toRat.1.natAbs * 2 ^ (m + 3) := by
      calc
        1000 * Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * f.toRat.2 * 2 ^ (m + 3) =
            Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * (1000 * 2 ^ (m + 3)) * f.toRat.2 := by ac_rfl
        _ ≤ Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * 2 ^ (m + 53) * f.toRat.2 := hstep1
        _ ≤ Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * 2 ^ (m + 53) * (f.toRat.1.natAbs * 2 ^ (m + 3)) := hstep3
        _ ≤ d * y.toRat.2 * (f.toRat.1.natAbs * 2 ^ (m + 3)) := hstep2
        _ = d * y.toRat.2 * f.toRat.1.natAbs * 2 ^ (m + 3) := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hcomb (Nat.two_pow_pos _)
  · -- `-2 ≤ e ≤ 0`: `1/4 ≤ f ≤ 1`, `|n/d| ≤ 4 < 8`, so `raw64_round_err` at `e = 3` gives error `≤ 2^-50 << f / 1000`!
    have hf_ge : f.toRat.2 ≤ 4 * f.toRat.1.natAbs := by
      have h1 := (iff_not (floorLog2Rat_lt_iff f.toRat.1.natAbs f.toRat.2 (-2) (by omega) hdf)).mp (by omega)
      simp only [show ¬ (-2 : Int) ≥ 0 by decide, ite_false, show (-(-2 : Int)).toNat = 2 by decide] at h1; omega
    have hn_cap : n.natAbs < d * 2 ^ 3 := by
      have h1 : n.natAbs * f.toRat.2 ≤ 4 * f.toRat.2 * d := by
        have := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 4 (show f.toRat.1.natAbs ≤ f.toRat.2 by omega))
        exact Nat.le_trans hcap this
      have h2 : n.natAbs * f.toRat.2 < d * 8 * f.toRat.2 := by
        have hpos := Nat.mul_pos hd hdf
        have hL : 4 * f.toRat.2 * d = d * 4 * f.toRat.2 := by ac_rfl
        have hlt48 : d * 4 * f.toRat.2 < d * 8 * f.toRat.2 := by
          have := Nat.mul_lt_mul_of_pos_right (by decide : 4 < 8) hpos
          simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
        rw [hL] at h1
        exact Nat.lt_of_le_of_lt h1 hlt48
      exact Nat.lt_of_mul_lt_mul_right h2
    have hraw := raw64_round_err n d s 3 hd (by decide) hn_cap
    let y : F64 := Fl.ofF64 (Float.F64.roundRat n d s)
    have hyf : y.isfinite = true := (ofF64_isfinite_f64 _).trans hraw.1
    refine ⟨hyf, ?_⟩
    have herr : Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * 2 ^ 53 ≤ d * y.toRat.2 * 8 := by
      have hyr : y.toRat = (Float.F64.roundRat n d s).toRat := ofF64_toRat_f64 _
      rw [hyr]; exact hraw.2.2.2
    have hstep1 := Nat.mul_le_mul_right f.toRat.2 (Nat.mul_le_mul_left (Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)))
      (Nat.le_trans (by decide : 32000 ≤ 2 ^ 15) (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 15 ≤ 53))))
    have hstep2 := Nat.mul_le_mul_right (4 * f.toRat.1.natAbs) herr
    have hstep3 := Nat.mul_le_mul_left (Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * 2 ^ 53) hf_ge
    have hcomb : 1000 * Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * f.toRat.2 * 32 ≤
        d * y.toRat.2 * f.toRat.1.natAbs * 32 := by
      calc
        1000 * Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * f.toRat.2 * 32 =
            Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * 32000 * f.toRat.2 := by
          rw [show (32000 : Nat) = 1000 * 32 by decide]; ac_rfl
        _ ≤ Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * 2 ^ 53 * f.toRat.2 := hstep1
        _ ≤ Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * 2 ^ 53 * (4 * f.toRat.1.natAbs) := hstep3
        _ ≤ d * y.toRat.2 * 8 * (4 * f.toRat.1.natAbs) := hstep2
        _ = d * y.toRat.2 * f.toRat.1.natAbs * 32 := by
          rw [show (32 : Nat) = 8 * 4 by decide]; ac_rfl
    exact Nat.le_of_mul_le_mul_right hcomb (by decide)

private theorem relBand_from_raw (f : F64) (hf : f.isfinite = true)
    (hf_lo : (f.toRat.2 : Int) ≤ f.toRat.1 * 2 ^ 53) (hf_hi : f.toRat.1 ≤ (f.toRat.2 : Int))
    (n : Int) (d : Nat) (s : Bool) (a b : Int) (hd : 0 < d)
    (ha : -400 ≤ a) (hb : b ≤ 400)
    (hnL : a * (f.toRat.1 * (d : Int)) ≤ 100 * (n * (f.toRat.2 : Int)))
    (hnU : 100 * (n * (f.toRat.2 : Int)) ≤ b * (f.toRat.1 * (d : Int))) :
    RelBand (a - 1) (b + 1) f (Fl.ofF64 (Float.F64.roundRat n d s)) := by
  have hdf := finite_den_pos f hf
  have hf_pos : 0 < f.toRat.1 := by omega
  have hcap : n.natAbs * f.toRat.2 ≤ 4 * f.toRat.1.natAbs * d := by
    have h1 : 100 * ((n.natAbs : Int) * (f.toRat.2 : Int)) ≤ 400 * (f.toRat.1 * (d : Int)) := by
      have hfd_nn : 0 ≤ f.toRat.1 * (d : Int) := Int.mul_nonneg (Int.le_of_lt hf_pos) (Int.natCast_nonneg d)
      have ha1 := Int.mul_le_mul_of_nonneg_right ha hfd_nn
      have hb1 := Int.mul_le_mul_of_nonneg_right hb hfd_nn
      by_cases h : 0 ≤ n
      · rw [Int.natAbs_of_nonneg h]; omega
      · have : (n.natAbs : Int) = -n := by omega
        rw [this, Int.neg_mul, Int.mul_neg]; omega
    have h2 : (n.natAbs * f.toRat.2 : Int) ≤ (4 * f.toRat.1.natAbs * d : Int) := by
      have hEq : (f.toRat.1.natAbs : Int) = f.toRat.1 := Int.natAbs_of_nonneg (Int.le_of_lt hf_pos)
      simp only [Int.natCast_mul, natCast_ofNat_int, hEq, Int.mul_assoc]; omega
    exact Int.ofNat_le.mp h2
  have hrel := raw64_rel_err f hf hf_lo hf_hi n d s hd hcap
  let y : F64 := Fl.ofF64 (Float.F64.roundRat n d s)
  have herrI : 1000 * Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * (f.toRat.2 : Int) ≤
      (d : Int) * (y.toRat.2 : Int) * f.toRat.1 := by
    have h1 := Int.ofNat_le.mpr hrel.2
    have hEq : (f.toRat.1.natAbs : Int) = f.toRat.1 := Int.natAbs_of_nonneg (Int.le_of_lt hf_pos)
    simp only [Int.natCast_mul, show ((1000 : Nat) : Int) = 1000 from rfl, hEq] at h1
    exact h1
  have hdiff : 100 * (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * (f.toRat.2 : Int) ≤
      (d : Int) * (y.toRat.2 : Int) * f.toRat.1 ∧
      -((d : Int) * (y.toRat.2 : Int) * f.toRat.1) ≤
        100 * (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * (f.toRat.2 : Int) := by
    have hfd_nn : 0 ≤ (d : Int) * (y.toRat.2 : Int) * f.toRat.1 :=
      Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg d) (Int.natCast_nonneg _)) (Int.le_of_lt hf_pos)
    have h1 : 100 * Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * (f.toRat.2 : Int) ≤
        (d : Int) * (y.toRat.2 : Int) * f.toRat.1 := by
      have hA1 : 100 * (Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) : Int) * (f.toRat.2 : Int) =
          100 * ((Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) : Int) * (f.toRat.2 : Int)) := by ac_rfl
      have hB1 : 1000 * (Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) : Int) * (f.toRat.2 : Int) =
          1000 * ((Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) : Int) * (f.toRat.2 : Int)) := by ac_rfl
      have hnn := Int.mul_nonneg (Int.natCast_nonneg (Int.natAbs (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)))) (Int.natCast_nonneg f.toRat.2)
      rw [hB1] at herrI; rw [hA1]; omega
    have ha' := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left
      (Int.le_natAbs (a := y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int))) (by decide : (0 : Int) ≤ 100))
      (Int.natCast_nonneg f.toRat.2)
    have hb' := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left
      (int_neg_natAbs_le (a := y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int))) (by decide : (0 : Int) ≤ 100))
      (Int.natCast_nonneg f.toRat.2)
    rw [Int.mul_neg, Int.neg_mul] at hb'
    exact ⟨Int.le_trans ha' h1, Int.le_trans (Int.neg_le_neg h1) hb'⟩
  have hA : 100 * (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * (f.toRat.2 : Int) =
      100 * (y.toRat.1 * (f.toRat.2 : Int)) * (d : Int) - 100 * (n * (f.toRat.2 : Int)) * (y.toRat.2 : Int) := by
    rw [Int.mul_sub, Int.sub_mul]; congr 1 <;> ac_rfl
  rw [hA] at hdiff
  have hdI := Int.natCast_pos.mpr hd
  change RelBand (a - 1) (b + 1) f y
  refine ⟨hrel.1, ?_, ?_⟩
  · have hL := Int.mul_le_mul_of_nonneg_right hnL (Int.natCast_nonneg y.toRat.2)
    have hB : (a - 1) * (f.toRat.1 * (y.toRat.2 : Int)) * (d : Int) =
        a * (f.toRat.1 * (d : Int)) * (y.toRat.2 : Int) - (d : Int) * (y.toRat.2 : Int) * f.toRat.1 := by
      rw [Int.sub_mul, Int.sub_mul, Int.one_mul]; congr 1 <;> ac_rfl
    exact Int.le_of_mul_le_mul_right (by rw [hB]; omega) hdI
  · have hU := Int.mul_le_mul_of_nonneg_right hnU (Int.natCast_nonneg y.toRat.2)
    have hB : (b + 1) * (f.toRat.1 * (y.toRat.2 : Int)) * (d : Int) =
        b * (f.toRat.1 * (d : Int)) * (y.toRat.2 : Int) + (d : Int) * (y.toRat.2 : Int) * f.toRat.1 := by
      rw [Int.add_mul, Int.add_mul, Int.one_mul]; congr 1 <;> ac_rfl
    exact Int.le_of_mul_le_mul_right (by rw [hB]; omega) hdI

private theorem logProc2_64_pos_bounds (f : F64) (hf : f.isfinite = true) (hfs : f.signbit = false)
    (hf_lo : (f.toRat.2 : Int) ≤ f.toRat.1 * 2 ^ 53)
    (hf_hi : 10 * f.toRat.1 ≤ (f.toRat.2 : Int)) :
    let r := logProc2_64 f .e
    r.isfinite = true ∧ r.signbit = false ∧ r.toRat.1 ≤ (r.toRat.2 : Int) := by
  unfold logProc2_64
  unfoldLog lit64
  have hdf := finite_den_pos f hf
  have hf_pos : 0 < f.toRat.1 := by omega
  have hf_le1 : f.toRat.1 ≤ (f.toRat.2 : Int) := by omega
  have hfb : InBand 0 100 1000 f := ⟨hf, by omega, by omega⟩
  have h2 : InBand 2000 2000 1000 (FP.ofInt .f64 2) := by decide
  have hden := inBand_add .f64 (by decide) 2000 2000 0 100 1000 4 (FP.ofInt .f64 2) f
    h2 hfb (by decide) (by decide) (by decide) (by decide) (by decide)
  have hden_pos : 0 < (FP.add (FP.ofInt .f64 2) f).toRat.1 := by
    have := Int.natCast_pos.mpr (finite_den_pos _ hden.1); have := hden.2.1; omega
  -- `g = 1 / (2 + f)` satisfies `47/100 ≤ g ≤ 51/100` (`InBand 47 51 100 g`)!
  let g := FP.div (FP.ofInt .f64 1) (FP.add (FP.ofInt .f64 2) f)
  have hg_b : InBand 47 51 100 g := by
    have h1r : (FP.ofInt .f64 1).isfinite = true ∧ (FP.ofInt .f64 1).toRat = (4503599627370496, 4503599627370496) := by decide
    have hd_den := finite_den_pos _ hden.1
    have hden_L := hden.2.1; have hden_U := hden.2.2
    have herr := fp_div_pos_err .f64 (by decide) (FP.ofInt .f64 1) (FP.add (FP.ofInt .f64 2) f) 4 h1r.1 hden.1 hden_pos (by decide) (by
      rw [h1r.2]; dsimp only
      have hEq : ((FP.add (FP.ofInt .f64 2) f).toRat.1.natAbs : Int) = (FP.add (FP.ofInt .f64 2) f).toRat.1 :=
        Int.natAbs_of_nonneg (Int.le_of_lt hden_pos)
      omega)
    have hbd := inBand_from_err _ _ 1000 4 475 501 g herr.1 (Nat.mul_pos (by decide) (by omega)) (by decide)
      herr.2.2.2 (by decide)
      (by rw [h1r.2]; dsimp only; simp only [Int.natCast_mul, natCast_ofNat_int, Int.natAbs_of_nonneg (Int.le_of_lt hden_pos)]; omega)
      (by rw [h1r.2]; dsimp only; simp only [Int.natCast_mul, natCast_ofNat_int, Int.natAbs_of_nonneg (Int.le_of_lt hden_pos)]; omega)
    have hdg := Int.natCast_nonneg g.toRat.2
    exact ⟨hbd.1, by have := hbd.2.1; omega, by have := hbd.2.2; omega⟩
  -- Helper: convert `FP.mul` / `FP.sub` / `FP.fma` on `F64` into `Fl.ofF64 (Float.F64.roundRat ...)`!
  have mul64_rel : ∀ (x y : F64) (a b : Int), x.isfinite = true → y.isfinite = true →
      -400 ≤ a → b ≤ 400 →
      a * (f.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int)) ≤ 100 * (x.toRat.1 * y.toRat.1 * (f.toRat.2 : Int)) →
      100 * (x.toRat.1 * y.toRat.1 * (f.toRat.2 : Int)) ≤ b * (f.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int)) →
      RelBand (a - 1) (b + 1) f (FP.mul x y) := fun x y a b hx hy ha hb hL hU => by
    have hwx := widen_exact .f64 (by decide) x hx
    have hwy := widen_exact .f64 (by decide) y hy
    have hdx := finite_den_pos x hx; have hdy := finite_den_pos y hy
    have hdxD := Binary64Zeros.finite_denominator _ hwx.1; have hdyD := Binary64Zeros.finite_denominator _ hwy.1
    have hraw : Float.F64.mul (FP.toD x) (FP.toD y) =
        Float.F64.roundRat (x.toRat.1 * y.toRat.1) (x.toRat.2 * y.toRat.2) (x.signbit != y.signbit) := by
      simp only [Float.F64.mul, Binary64Zeros.finite_not_nan _ hwx.1, Binary64Zeros.finite_not_nan _ hwy.1,
        Binary64Zeros.finite_not_inf _ hwx.1, Binary64Zeros.finite_not_inf _ hwy.1,
        Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false, hwx.2.1, hwy.2.1]
      apply raw64_ratios_round_equal _ (Nat.mul_pos hdxD hdyD) (Nat.mul_pos hdx hdy)
      simp only [Int.natCast_mul]
      have : (Float.F64.toRat (FP.toD x)).1 * (Float.F64.toRat (FP.toD y)).1 * ((x.toRat.2 : Int) * (y.toRat.2 : Int)) =
          ((Float.F64.toRat (FP.toD x)).1 * (x.toRat.2 : Int)) * ((Float.F64.toRat (FP.toD y)).1 * (y.toRat.2 : Int)) := by ac_rfl
      rw [this, hwx.2.2.2, hwy.2.2.2]; ac_rfl
    change RelBand (a - 1) (b + 1) f (FP.ofD (Float.F64.mul (FP.toD x) (FP.toD y)))
    rw [ofD64, hraw]
    exact relBand_from_raw f hf hf_lo hf_le1 _ _ _ a b (Nat.mul_pos hdx hdy) ha hb hL hU
  have sub64_rel : ∀ (x y : F64) (a b : Int), x.isfinite = true → y.isfinite = true →
      -400 ≤ a → b ≤ 400 →
      a * (f.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int)) ≤
        100 * ((x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int)) * (f.toRat.2 : Int)) →
      100 * ((x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int)) * (f.toRat.2 : Int)) ≤
        b * (f.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int)) →
      RelBand (a - 1) (b + 1) f (FP.sub x y) := fun x y a b hx hy ha hb hL hU => by
    have hwx := widen_exact .f64 (by decide) x hx
    have hwy := widen_exact .f64 (by decide) y hy
    have hny := raw64_neg_props (FP.toD y) hwy.1
    have hdx := finite_den_pos x hx; have hdy := finite_den_pos y hy
    have hdxD := Binary64Zeros.finite_denominator _ hwx.1; have hdyD := Binary64Zeros.finite_denominator _ hwy.1
    have hraw : Float.F64.sub (FP.toD x) (FP.toD y) =
        Float.F64.roundRat (x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int))
          (x.toRat.2 * y.toRat.2) (x.signbit && !y.signbit) := by
      simp only [Float.F64.sub, Float.F64.add, Binary64Zeros.finite_not_nan _ hwx.1,
        Binary64Zeros.finite_not_nan _ hwy.1, Binary64Zeros.finite_not_inf _ hwx.1,
        hny.2.1, hny.2.2.1, Bool.false_eq_true, ite_false, hwx.2.1, hny.2.2.2.1, hwy.2.1,
        hny.2.2.2.2.1, hny.2.2.2.2.2]
      apply raw64_ratios_round_equal _ (Nat.mul_pos hdxD hdyD) (Nat.mul_pos hdx hdy)
      simp only [Int.natCast_mul, Int.add_mul, Int.sub_mul, Int.neg_mul]
      have h1 : (Float.F64.toRat (FP.toD x)).1 * ((Float.F64.toRat (FP.toD y)).2 : Int) *
          ((x.toRat.2 : Int) * (y.toRat.2 : Int)) =
          ((Float.F64.toRat (FP.toD x)).1 * (x.toRat.2 : Int)) *
          ((y.toRat.2 : Int) * ((Float.F64.toRat (FP.toD y)).2 : Int)) := by ac_rfl
      have h2 : -((Float.F64.toRat (FP.toD y)).1 * ((Float.F64.toRat (FP.toD x)).2 : Int) *
          ((x.toRat.2 : Int) * (y.toRat.2 : Int))) =
          -(((Float.F64.toRat (FP.toD y)).1 * (y.toRat.2 : Int)) *
          ((x.toRat.2 : Int) * ((Float.F64.toRat (FP.toD x)).2 : Int))) := by congr 1; ac_rfl
      rw [h1, h2, hwx.2.2.2, hwy.2.2.2, Int.sub_eq_add_neg]; congr 1
      · ac_rfl
      · congr 1; ac_rfl
    change RelBand (a - 1) (b + 1) f (FP.ofD (Float.F64.sub (FP.toD x) (FP.toD y)))
    rw [ofD64, hraw]
    exact relBand_from_raw f hf hf_lo hf_le1 _ _ _ a b (Nat.mul_pos hdx hdy) ha hb hL hU
  have fma64_rel : ∀ (x y z : F64) (a b : Int), x.isfinite = true → y.isfinite = true → z.isfinite = true →
      -400 ≤ a → b ≤ 400 →
      a * (f.toRat.1 * ((x.toRat.2 * y.toRat.2 * z.toRat.2 : Nat) : Int)) ≤
        100 * ((x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int) + z.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int)) * (f.toRat.2 : Int)) →
      100 * ((x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int) + z.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int)) * (f.toRat.2 : Int)) ≤
        b * (f.toRat.1 * ((x.toRat.2 * y.toRat.2 * z.toRat.2 : Nat) : Int)) →
      RelBand (a - 1) (b + 1) f (FP.fma x y z) := fun x y z a b hx hy hz ha hb hL hU => by
    have hwx := widen_exact .f64 (by decide) x hx
    have hwy := widen_exact .f64 (by decide) y hy
    have hwz := widen_exact .f64 (by decide) z hz
    have hdx := finite_den_pos x hx; have hdy := finite_den_pos y hy; have hdz := finite_den_pos z hz
    have hdxD := Binary64Zeros.finite_denominator _ hwx.1
    have hdyD := Binary64Zeros.finite_denominator _ hwy.1
    have hdzD := Binary64Zeros.finite_denominator _ hwz.1
    have hraw : Float.F64.fma (FP.toD x) (FP.toD y) (FP.toD z) =
        Float.F64.roundRat
          (x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int) + z.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int))
          (x.toRat.2 * y.toRat.2 * z.toRat.2) ((x.signbit != y.signbit) && z.signbit) := by
      simp only [Float.F64.fma, Binary64Zeros.finite_not_nan _ hwx.1, Binary64Zeros.finite_not_nan _ hwy.1,
        Binary64Zeros.finite_not_nan _ hwz.1, Binary64Zeros.finite_not_inf _ hwx.1,
        Binary64Zeros.finite_not_inf _ hwy.1, Binary64Zeros.finite_not_inf _ hwz.1,
        Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
        hwx.2.1, hwy.2.1, hwz.2.1]
      apply raw64_ratios_round_equal _ (Nat.mul_pos (Nat.mul_pos hdxD hdyD) hdzD) (Nat.mul_pos (Nat.mul_pos hdx hdy) hdz)
      simp only [Int.natCast_mul, Int.add_mul]
      have h1 : (Float.F64.toRat (FP.toD x)).1 * (Float.F64.toRat (FP.toD y)).1 * ((Float.F64.toRat (FP.toD z)).2 : Int) *
          ((x.toRat.2 : Int) * (y.toRat.2 : Int) * (z.toRat.2 : Int)) =
          ((Float.F64.toRat (FP.toD x)).1 * (x.toRat.2 : Int)) *
          ((Float.F64.toRat (FP.toD y)).1 * (y.toRat.2 : Int)) *
          (((Float.F64.toRat (FP.toD z)).2 : Int) * (z.toRat.2 : Int)) := by ac_rfl
      have h2 : (Float.F64.toRat (FP.toD z)).1 * (((Float.F64.toRat (FP.toD x)).2 : Int) * ((Float.F64.toRat (FP.toD y)).2 : Int)) *
          ((x.toRat.2 : Int) * (y.toRat.2 : Int) * (z.toRat.2 : Int)) =
          ((Float.F64.toRat (FP.toD z)).1 * (z.toRat.2 : Int)) *
          (((Float.F64.toRat (FP.toD x)).2 : Int) * ((Float.F64.toRat (FP.toD y)).2 : Int) *
            ((x.toRat.2 : Int) * (y.toRat.2 : Int))) := by ac_rfl
      rw [h1, h2, hwx.2.2.2, hwy.2.2.2, hwz.2.2.2]; congr 1 <;> ac_rfl
    change RelBand (a - 1) (b + 1) f (FP.ofD (Float.F64.fma (FP.toD x) (FP.toD y) (FP.toD z)))
    rw [ofD64, hraw]
    exact relBand_from_raw f hf hf_lo hf_le1 _ _ _ a b (Nat.mul_pos (Nat.mul_pos hdx hdy) hdz) ha hb hL hU
  -- Now trace `logProc2_64 f .e` step by step in `RelBand`!
  let twof := FP.mul (FP.ofInt .f64 2) f
  have h2r : (FP.ofInt .f64 2).isfinite = true ∧ (FP.ofInt .f64 2).toRat = (4503599627370496, 2251799813685248) := by decide
  have htwof : RelBand 199 201 f twof :=
    mul64_rel (FP.ofInt .f64 2) f 200 200 h2r.1 hf (by decide) (by decide)
      (by rw [h2r.2]; dsimp only; simp only [Int.natCast_mul, natCast_2251799813685248]
          have hEq : 200 * (f.toRat.1 * (2251799813685248 * (f.toRat.2 : Int))) =
              100 * (4503599627370496 * f.toRat.1 * (f.toRat.2 : Int)) := by
            rw [show (4503599627370496 : Int) = 2 * 2251799813685248 by decide,
                show (200 : Int) = 100 * 2 by decide]; ac_rfl
          exact Int.le_of_eq hEq)
      (by rw [h2r.2]; dsimp only; simp only [Int.natCast_mul, natCast_2251799813685248]
          have hEq : 100 * (4503599627370496 * f.toRat.1 * (f.toRat.2 : Int)) =
              200 * (f.toRat.1 * (2251799813685248 * (f.toRat.2 : Int))) := by
            rw [show (4503599627370496 : Int) = 2 * 2251799813685248 by decide,
                show (200 : Int) = 100 * 2 by decide]; ac_rfl
          exact Int.le_of_eq hEq)
  let u := FP.mul twof g
  have hu : RelBand 92 104 f u := by
    have h1 := mul64_rel twof g 93 103 htwof.1 hg_b.1 (by decide) (by decide)
      (by
        have hA := htwof.2.1; have hB : 47 * (g.toRat.2 : Int) ≤ 100 * g.toRat.1 := hg_b.2.1
        have hpos_t : 0 ≤ 100 * (twof.toRat.1 * (f.toRat.2 : Int)) :=
          Int.le_trans (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt hf_pos) (Int.natCast_nonneg _))) hA
        have hprod := Int.mul_le_mul hA hB (Int.mul_nonneg (by decide) (Int.natCast_nonneg _)) hpos_t
        have hL : 199 * (f.toRat.1 * (twof.toRat.2 : Int)) * (47 * (g.toRat.2 : Int)) =
            9353 * (f.toRat.1 * ((twof.toRat.2 * g.toRat.2 : Nat) : Int)) := by
          rw [Int.natCast_mul]; rw [show (9353 : Int) = 199 * 47 by decide]; ac_rfl
        have hR : 100 * (twof.toRat.1 * (f.toRat.2 : Int)) * (100 * g.toRat.1) =
            100 * (100 * (twof.toRat.1 * g.toRat.1 * (f.toRat.2 : Int))) := by ac_rfl
        rw [hL, hR] at hprod
        have hnn : 0 ≤ f.toRat.1 * ((twof.toRat.2 * g.toRat.2 : Nat) : Int) :=
          Int.mul_nonneg (Int.le_of_lt hf_pos) (Int.natCast_nonneg _)
        omega)
      (by
        have hA := htwof.2.2; have hB : 100 * g.toRat.1 ≤ 51 * (g.toRat.2 : Int) := hg_b.2.2
        have hpos_g : 0 ≤ 100 * g.toRat.1 :=
          Int.le_trans (Int.mul_nonneg (by decide) (Int.natCast_nonneg _)) hg_b.2.1
        have hpos_t : 0 ≤ 201 * (f.toRat.1 * (twof.toRat.2 : Int)) :=
          Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt hf_pos) (Int.natCast_nonneg _))
        have hprod := Int.mul_le_mul hA hB hpos_g hpos_t
        have hL : 100 * (twof.toRat.1 * (f.toRat.2 : Int)) * (100 * g.toRat.1) =
            100 * (100 * (twof.toRat.1 * g.toRat.1 * (f.toRat.2 : Int))) := by ac_rfl
        have hR : 201 * (f.toRat.1 * (twof.toRat.2 : Int)) * (51 * (g.toRat.2 : Int)) =
            10251 * (f.toRat.1 * ((twof.toRat.2 * g.toRat.2 : Nat) : Int)) := by
          rw [Int.natCast_mul]; rw [show (10251 : Int) = 201 * 51 by decide]; ac_rfl
        rw [hL, hR] at hprod
        have hnn : 0 ≤ f.toRat.1 * ((twof.toRat.2 * g.toRat.2 : Nat) : Int) :=
          Int.mul_nonneg (Int.le_of_lt hf_pos) (Int.natCast_nonneg _)
        omega)
    exact h1
  let fmu := FP.sub f u
  have hfmu : RelBand (-5) 9 f fmu := by
    have h0 := sub64_rel f u (-4) 8 hf hu.1 (by decide) (by decide)
      (by
        have hA := hu.2.2
        have h1 : 100 * ((f.toRat.1 * (u.toRat.2 : Int) - u.toRat.1 * (f.toRat.2 : Int)) * (f.toRat.2 : Int)) =
            (100 * (f.toRat.1 * (u.toRat.2 : Int)) - 100 * (u.toRat.1 * (f.toRat.2 : Int))) * (f.toRat.2 : Int) := by
          simp only [Int.sub_mul, Int.mul_sub]; congr 1 <;> ac_rfl
        have h2 : (-4) * (f.toRat.1 * ((f.toRat.2 * u.toRat.2 : Nat) : Int)) =
            (-4) * (f.toRat.1 * (u.toRat.2 : Int)) * (f.toRat.2 : Int) := by rw [Int.natCast_mul]; ac_rfl
        rw [h1, h2]
        exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg f.toRat.2))
      (by
        have hA := hu.2.1
        have h1 : 100 * ((f.toRat.1 * (u.toRat.2 : Int) - u.toRat.1 * (f.toRat.2 : Int)) * (f.toRat.2 : Int)) =
            (100 * (f.toRat.1 * (u.toRat.2 : Int)) - 100 * (u.toRat.1 * (f.toRat.2 : Int))) * (f.toRat.2 : Int) := by
          simp only [Int.sub_mul, Int.mul_sub]; congr 1 <;> ac_rfl
        have h2 : 8 * (f.toRat.1 * ((f.toRat.2 * u.toRat.2 : Nat) : Int)) =
            8 * (f.toRat.1 * (u.toRat.2 : Int)) * (f.toRat.2 : Int) := by rw [Int.natCast_mul]; ac_rfl
        rw [h1, h2]
        exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg f.toRat.2))
    exact h0
  let t2 := FP.mul (FP.ofInt .f64 2) fmu
  have ht2 : RelBand (-11) 19 f t2 := by
    have h0 := mul64_rel (FP.ofInt .f64 2) fmu (-10) 18 h2r.1 hfmu.1 (by decide) (by decide)
      (by
        rw [h2r.2]; dsimp only; simp only [Int.natCast_mul, natCast_2251799813685248]
        have h1 := Int.mul_le_mul_of_nonneg_left hfmu.2.1 (by decide : (0 : Int) ≤ 4503599627370496)
        have hL : (-10) * (f.toRat.1 * (2251799813685248 * (fmu.toRat.2 : Int))) =
            4503599627370496 * ((-5) * (f.toRat.1 * (fmu.toRat.2 : Int))) := by
          have hc : (4503599627370496 : Int) * (-5) = (-10) * 2251799813685248 := by decide
          calc (-10) * (f.toRat.1 * (2251799813685248 * (fmu.toRat.2 : Int))) =
                ((-10) * 2251799813685248) * (f.toRat.1 * (fmu.toRat.2 : Int)) := by ac_rfl
            _ = ((4503599627370496 : Int) * (-5)) * (f.toRat.1 * (fmu.toRat.2 : Int)) := by rw [← hc]
            _ = _ := by ac_rfl
        have hR : 100 * (4503599627370496 * fmu.toRat.1 * (f.toRat.2 : Int)) =
            4503599627370496 * (100 * (fmu.toRat.1 * (f.toRat.2 : Int))) := by ac_rfl
        rw [hL, hR]; exact h1)
      (by
        rw [h2r.2]; dsimp only; simp only [Int.natCast_mul, natCast_2251799813685248]
        have h1 := Int.mul_le_mul_of_nonneg_left hfmu.2.2 (by decide : (0 : Int) ≤ 4503599627370496)
        have hL : 100 * (4503599627370496 * fmu.toRat.1 * (f.toRat.2 : Int)) =
            4503599627370496 * (100 * (fmu.toRat.1 * (f.toRat.2 : Int))) := by ac_rfl
        have hR : 18 * (f.toRat.1 * (2251799813685248 * (fmu.toRat.2 : Int))) =
            4503599627370496 * (9 * (f.toRat.1 * (fmu.toRat.2 : Int))) := by
          have hc : (4503599627370496 : Int) * 9 = 18 * 2251799813685248 := by decide
          calc 18 * (f.toRat.1 * (2251799813685248 * (fmu.toRat.2 : Int))) =
                (18 * 2251799813685248) * (f.toRat.1 * (fmu.toRat.2 : Int)) := by ac_rfl
            _ = ((4503599627370496 : Int) * 9) * (f.toRat.1 * (fmu.toRat.2 : Int)) := by rw [← hc]
            _ = _ := by ac_rfl
        rw [hL, hR]; exact h1)
    exact h0
  -- `(-u) * f + t2`
  have hnu_fin : (FP.neg u).isfinite = true ∧ (FP.neg u).toRat.1 = -u.toRat.1 ∧ (FP.neg u).toRat.2 = u.toRat.2 := by
    have hr := raw64_neg_props (FP.toD u) (widen_exact .f64 (by decide) u hu.1).1
    have hof : FP.neg u = Fl.ofF64 (Float.F64.neg (FP.toD u)) := by
      unfold FP.neg; rw [toD64]
      have hbits : ∀ n : Nat, Fl.toF64 (Fl.ofBits n : F64) = Float.F64.ofBits n := fun n => by
        apply BitVec.eq_of_toNat_eq; change n % 2 ^ 64 % 2 ^ 64 = n % 2 ^ 64; exact Nat.mod_mod _ _
      have bits : Float.F64.toBits (Fl.toF64 u) = u.toBits := Nat.mod_eq_of_lt u.bits.isLt
      have sign : Float.F64.signbit (Fl.toF64 u) = u.signbit :=
        congrArg (fun b : Nat => decide (b ≥ 2 ^ 63)) bits
      have hto : Fl.toF64 u.neg = Float.F64.neg (Fl.toF64 u) := by
        have left : Fl.toF64 u.neg =
            if u.signbit then Float.F64.ofBits (u.toBits - 2 ^ 63)
            else Float.F64.ofBits (u.toBits + 2 ^ 63) := by
          unfold Fl.neg; split <;> exact hbits _
        have right : Float.F64.neg (Fl.toF64 u) =
            if u.signbit then Float.F64.ofBits (u.toBits - 2 ^ 63)
            else Float.F64.ofBits (u.toBits + 2 ^ 63) := by
          unfold Float.F64.neg; rw [sign, bits]
        exact left.trans right.symm
      have h1 := congrArg Fl.ofF64 hto
      rwa [Binary64Rounding.ofF64_toF64] at h1
    rw [hof]
    have h1 := (ofF64_isfinite_f64 _).trans hr.1
    have h2 : (Fl.ofF64 (Float.F64.neg (FP.toD u)) : FV .f64).toRat = Float.F64.toRat (Float.F64.neg (FP.toD u)) :=
      UnitValue.ofF64_toRat _
    have h3 : Float.F64.toRat (FP.toD u) = u.toRat := by
      rw [toD64, ← ofF64_toRat_f64, Binary64Rounding.ofF64_toF64]; rfl
    exact ⟨h1,
      (congrArg Prod.fst h2).trans (hr.2.2.2.2.1.trans (congrArg (fun p => -p.1) h3)),
      (congrArg Prod.snd h2).trans (hr.2.2.2.2.2.trans (congrArg Prod.snd h3))⟩
  let t := FP.fma (FP.neg u) f t2
  have ht : RelBand (-23) 20 f t := by
    have h0 := fma64_rel (FP.neg u) f t2 (-22) 19 hnu_fin.1 hf ht2.1 (by decide) (by decide)
      (by
        rw [hnu_fin.2.1, hnu_fin.2.2]
        have huU := hu.2.2; have ht2L := ht2.2.1
        have huf_le : 100 * (u.toRat.1 * f.toRat.1 * (t2.toRat.2 : Int) * (f.toRat.2 : Int)) ≤
            11 * (f.toRat.1 * ((u.toRat.2 * f.toRat.2 * t2.toRat.2 : Nat) : Int)) := by
          have h1 := Int.mul_le_mul_of_nonneg_right huU (Int.mul_nonneg (Int.le_of_lt hf_pos) (Int.natCast_nonneg t2.toRat.2))
          have h2 := Int.mul_le_mul_of_nonneg_left hf_hi (Int.mul_nonneg (by decide : (0 : Int) ≤ 104)
            (Int.mul_nonneg (Int.le_of_lt hf_pos) (Int.mul_nonneg (Int.natCast_nonneg u.toRat.2) (Int.natCast_nonneg t2.toRat.2))))
          have hA : 100 * (u.toRat.1 * (f.toRat.2 : Int)) * (f.toRat.1 * (t2.toRat.2 : Int)) =
              100 * (u.toRat.1 * f.toRat.1 * (t2.toRat.2 : Int) * (f.toRat.2 : Int)) := by ac_rfl
          have hB : 104 * (f.toRat.1 * (u.toRat.2 : Int)) * (f.toRat.1 * (t2.toRat.2 : Int)) * 10 =
              104 * (f.toRat.1 * ((u.toRat.2 : Int) * (t2.toRat.2 : Int))) * (10 * f.toRat.1) := by ac_rfl
          have hC : 104 * (f.toRat.1 * ((u.toRat.2 : Int) * (t2.toRat.2 : Int))) * (f.toRat.2 : Int) =
              104 * (f.toRat.1 * ((u.toRat.2 * f.toRat.2 * t2.toRat.2 : Nat) : Int)) := by
            simp only [Int.natCast_mul]; ac_rfl
          have hnn : 0 ≤ f.toRat.1 * ((u.toRat.2 * f.toRat.2 * t2.toRat.2 : Nat) : Int) :=
            Int.mul_nonneg (Int.le_of_lt hf_pos) (Int.natCast_nonneg _)
          have hm1 := Int.mul_le_mul_of_nonneg_right h1 (by decide : (0 : Int) ≤ 10)
          rw [hA] at hm1; rw [hB] at hm1; rw [hC] at h2
          omega
        have ht2_sc := Int.mul_le_mul_of_nonneg_right ht2L (Int.mul_nonneg (Int.natCast_nonneg u.toRat.2) (Int.natCast_nonneg f.toRat.2))
        have hT1 : (-11) * (f.toRat.1 * (t2.toRat.2 : Int)) * ((u.toRat.2 : Int) * (f.toRat.2 : Int)) =
            (-11) * (f.toRat.1 * ((u.toRat.2 * f.toRat.2 * t2.toRat.2 : Nat) : Int)) := by
          simp only [Int.natCast_mul]; ac_rfl
        have hT2 : 100 * (t2.toRat.1 * (f.toRat.2 : Int)) * ((u.toRat.2 : Int) * (f.toRat.2 : Int)) =
            100 * (t2.toRat.1 * ((u.toRat.2 * f.toRat.2 : Nat) : Int) * (f.toRat.2 : Int)) := by
          simp only [Int.natCast_mul]; ac_rfl
        rw [hT1, hT2] at ht2_sc
        have hsum : 100 * ((-u.toRat.1 * f.toRat.1 * (t2.toRat.2 : Int) + t2.toRat.1 * ((u.toRat.2 * f.toRat.2 : Nat) : Int)) * (f.toRat.2 : Int)) =
            -(100 * (u.toRat.1 * f.toRat.1 * (t2.toRat.2 : Int) * (f.toRat.2 : Int))) +
            100 * (t2.toRat.1 * ((u.toRat.2 * f.toRat.2 : Nat) : Int) * (f.toRat.2 : Int)) := by
          rw [Int.add_mul, Int.mul_add, Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.mul_neg]
        rw [hsum]; omega)
      (by
        rw [hnu_fin.2.1, hnu_fin.2.2]
        have hu_nn : 0 ≤ u.toRat.1 := by
          have h1 := hu.2.1
          have h2 : 0 ≤ 92 * (f.toRat.1 * (u.toRat.2 : Int)) :=
            Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt hf_pos) (Int.natCast_nonneg _))
          refine Classical.byContradiction (fun hlt => ?_)
          have := Int.mul_neg_of_neg_of_pos (by omega : u.toRat.1 < 0) (Int.natCast_pos.mpr hdf)
          omega
        have huf_nn : 0 ≤ 100 * (u.toRat.1 * f.toRat.1 * (t2.toRat.2 : Int) * (f.toRat.2 : Int)) :=
          Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hu_nn (Int.le_of_lt hf_pos))
            (Int.natCast_nonneg _)) (Int.natCast_nonneg _))
        have ht2_sc := Int.mul_le_mul_of_nonneg_right ht2.2.2 (Int.mul_nonneg (Int.natCast_nonneg u.toRat.2) (Int.natCast_nonneg f.toRat.2))
        have hT1 : 19 * (f.toRat.1 * (t2.toRat.2 : Int)) * ((u.toRat.2 : Int) * (f.toRat.2 : Int)) =
            19 * (f.toRat.1 * ((u.toRat.2 * f.toRat.2 * t2.toRat.2 : Nat) : Int)) := by
          simp only [Int.natCast_mul]; ac_rfl
        have hT2 : 100 * (t2.toRat.1 * (f.toRat.2 : Int)) * ((u.toRat.2 : Int) * (f.toRat.2 : Int)) =
            100 * (t2.toRat.1 * ((u.toRat.2 * f.toRat.2 : Nat) : Int) * (f.toRat.2 : Int)) := by
          simp only [Int.natCast_mul]; ac_rfl
        rw [hT1, hT2] at ht2_sc
        have hsum : 100 * ((-u.toRat.1 * f.toRat.1 * (t2.toRat.2 : Int) + t2.toRat.1 * ((u.toRat.2 * f.toRat.2 : Nat) : Int)) * (f.toRat.2 : Int)) =
            -(100 * (u.toRat.1 * f.toRat.1 * (t2.toRat.2 : Int) * (f.toRat.2 : Int))) +
            100 * (t2.toRat.1 * ((u.toRat.2 * f.toRat.2 : Nat) : Int) * (f.toRat.2 : Int)) := by
          rw [Int.add_mul, Int.mul_add, Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.mul_neg]
        rw [hsum]; omega)
    exact h0
  -- Now bound `v = u*u`, `horner64 v [...]`, `q = (u*v)*horner64`:
  have hu_band : InBand 0 110 1000 u := by
    refine ⟨hu.1, ?_, ?_⟩
    · have h1 := hu.2.1
      have h2 : 0 ≤ 92 * (f.toRat.1 * (u.toRat.2 : Int)) :=
        Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt hf_pos) (Int.natCast_nonneg _))
      refine Classical.byContradiction (fun hlt => ?_)
      have := Int.mul_neg_of_neg_of_pos (by omega : u.toRat.1 < 0) (Int.natCast_pos.mpr hdf)
      omega
    · have h1 := Int.mul_le_mul_of_nonneg_right hu.2.2 (by decide : (0 : Int) ≤ 10)
      have h2 := Int.mul_le_mul_of_nonneg_right hf_hi (Int.mul_nonneg (by decide : (0 : Int) ≤ 104) (Int.natCast_nonneg u.toRat.2))
      have hL : 100 * (u.toRat.1 * (f.toRat.2 : Int)) * 10 = (1000 * u.toRat.1) * (f.toRat.2 : Int) := by
        rw [show (1000 : Int) = 100 * 10 by decide]; ac_rfl
      have hM : 104 * (f.toRat.1 * (u.toRat.2 : Int)) * 10 = 10 * f.toRat.1 * (104 * (u.toRat.2 : Int)) := by ac_rfl
      have hR : (f.toRat.2 : Int) * (104 * (u.toRat.2 : Int)) = (104 * (u.toRat.2 : Int)) * (f.toRat.2 : Int) := by ac_rfl
      rw [hL, hM] at h1; rw [hR] at h2
      have h3 := Int.le_of_mul_le_mul_right (Int.le_trans h1 h2) (Int.natCast_pos.mpr hdf)
      omega
  let v := FP.mul u u
  have hv_band := inBand_mul_nonneg .f64 (by decide) 0 110 0 110 0 13 1000 4 u u hu_band hu_band
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hv_b0 : InBand (-14) 14 1000 v := hv_band.weaken (by decide) (by decide)
  let hpoly := (logConst horner64) v
    [FP.lit .f64 0x3fb55555555554e6, FP.lit .f64 0x3f89999999bac6d4,
     FP.lit .f64 0x3f62492307f1519f, FP.lit .f64 0x3f3c8034c85dfff0]
  have fma64_horner_step : ∀ (x c : F64) (M cU : Int),
      InBand (-M) M 1000 x → InBand (-cU) cU 1000 c →
      0 ≤ M → M ≤ 500 → 0 ≤ cU → cU ≤ 200 →
      InBand (-(cU + 20)) (cU + 20) 1000 (FP.fma v x c) := fun x c M cU hx hc hM hM5 hc0 hc2 => by
    have hdv := finite_den_pos v hv_b0.1; have hdx := finite_den_pos x hx.1; have hdc := finite_den_pos c hc.1
    have hv_abs : 1000 * (v.toRat.1.natAbs : Int) ≤ 14 * (v.toRat.2 : Int) := by
      have h1 := hv_b0.2.1; have h2 := hv_b0.2.2
      by_cases h : 0 ≤ v.toRat.1
      · rw [Int.natAbs_of_nonneg h]; omega
      · have : (v.toRat.1.natAbs : Int) = -v.toRat.1 := by omega
        rw [this, Int.mul_neg]; omega
    have hx_abs : 1000 * (x.toRat.1.natAbs : Int) ≤ M * (x.toRat.2 : Int) := by
      have h1 := hx.2.1; have h2 := hx.2.2
      rw [Int.neg_mul] at h1
      by_cases h : 0 ≤ x.toRat.1
      · rw [Int.natAbs_of_nonneg h]; omega
      · have hna : (x.toRat.1.natAbs : Int) = -x.toRat.1 := by omega
        rw [hna, Int.mul_neg]; omega
    have hvx_abs : 1000 * ((v.toRat.1 * x.toRat.1).natAbs : Int) ≤ 15 * ((v.toRat.2 : Int) * (x.toRat.2 : Int)) := by
      have hp := Int.mul_le_mul hv_abs hx_abs (Int.mul_nonneg (by decide) (Int.natCast_nonneg _))
        (Int.mul_nonneg (by decide) (Int.natCast_nonneg _))
      have hL : 1000 * (v.toRat.1.natAbs : Int) * (1000 * (x.toRat.1.natAbs : Int)) =
          1000 * (1000 * ((v.toRat.1 * x.toRat.1).natAbs : Int)) := by rw [Int.natAbs_mul, Int.natCast_mul]; ac_rfl
      have hR : 14 * (v.toRat.2 : Int) * (M * (x.toRat.2 : Int)) = (14 * M) * ((v.toRat.2 : Int) * (x.toRat.2 : Int)) := by ac_rfl
      rw [hL, hR] at hp
      have h14M : 14 * M ≤ 15000 := by omega
      have hnn := Int.mul_nonneg (Int.natCast_nonneg v.toRat.2) (Int.natCast_nonneg x.toRat.2)
      have hbd := Int.mul_le_mul_of_nonneg_right h14M hnn
      omega
    let N := v.toRat.1 * x.toRat.1 * (c.toRat.2 : Int) + c.toRat.1 * ((v.toRat.2 * x.toRat.2 : Nat) : Int)
    let d := v.toRat.2 * x.toRat.2 * c.toRat.2
    have hN_bd : 1000 * N ≤ (cU + 15) * (d : Int) ∧ -(cU + 15) * (d : Int) ≤ 1000 * N := by
      have h1 := Int.mul_le_mul_of_nonneg_right hvx_abs (Int.natCast_nonneg c.toRat.2)
      have h2L := Int.mul_le_mul_of_nonneg_right hc.2.1 (Int.mul_nonneg (Int.natCast_nonneg v.toRat.2) (Int.natCast_nonneg x.toRat.2))
      have h2U := Int.mul_le_mul_of_nonneg_right hc.2.2 (Int.mul_nonneg (Int.natCast_nonneg v.toRat.2) (Int.natCast_nonneg x.toRat.2))
      have ha1 := Int.le_natAbs (a := v.toRat.1 * x.toRat.1)
      have ha2 := int_neg_natAbs_le (a := v.toRat.1 * x.toRat.1)
      have h3U := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left ha1 (by decide : (0 : Int) ≤ 1000)) (Int.natCast_nonneg c.toRat.2)
      have h3L := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left ha2 (by decide : (0 : Int) ≤ 1000)) (Int.natCast_nonneg c.toRat.2)
      rw [Int.mul_neg, Int.neg_mul] at h3L
      have hA : 1000 * N = 1000 * (v.toRat.1 * x.toRat.1) * (c.toRat.2 : Int) +
          1000 * c.toRat.1 * ((v.toRat.2 : Int) * (x.toRat.2 : Int)) := by
        dsimp only [N]; rw [Int.mul_add, Int.natCast_mul]; congr 1 <;> ac_rfl
      have hD : (d : Int) = (v.toRat.2 : Int) * (x.toRat.2 : Int) * (c.toRat.2 : Int) := by
        dsimp only [d]; simp only [Int.natCast_mul]
      have hC1 : cU * (c.toRat.2 : Int) * ((v.toRat.2 : Int) * (x.toRat.2 : Int)) = cU * (d : Int) := by rw [hD]; ac_rfl
      have hC2 : (-cU) * (c.toRat.2 : Int) * ((v.toRat.2 : Int) * (x.toRat.2 : Int)) = (-cU) * (d : Int) := by rw [hD]; ac_rfl
      have hC3 : 15 * ((v.toRat.2 : Int) * (x.toRat.2 : Int)) * (c.toRat.2 : Int) = 15 * (d : Int) := by rw [hD]; ac_rfl
      rw [hC1] at h2U; rw [hC2] at h2L; rw [hC3] at h1
      change (-cU) * (d : Int) ≤ 1000 * c.toRat.1 * ((v.toRat.2 : Int) * (x.toRat.2 : Int)) at h2L
      change 1000 * c.toRat.1 * ((v.toRat.2 : Int) * (x.toRat.2 : Int)) ≤ cU * (d : Int) at h2U
      rw [Int.neg_mul] at h2L
      rw [hA]
      constructor
      · rw [Int.add_mul]; omega
      · rw [Int.neg_mul, Int.add_mul]; omega
    have hd_pos : 0 < d := Nat.mul_pos (Nat.mul_pos hdv hdx) hdc
    have hcap : N.natAbs < d * 2 ^ 4 := by
      have hdI := Int.natCast_pos.mpr hd_pos
      have hbd1 : (cU + 15) * (d : Int) < 16000 * (d : Int) := Int.mul_lt_mul_of_pos_right (by omega) hdI
      have hcast : ((d * 2 ^ 4 : Nat) : Int) = 16 * (d : Int) := by simp only [Int.natCast_mul, natCast_2p4]; ac_rfl
      have hL := hN_bd.2; rw [Int.neg_mul] at hL; have hU := hN_bd.1
      exact Int.ofNat_lt.mp (by rw [hcast]; omega)
    have herr := fp_fma64_err v x c 4 hv_b0.1 hx.1 hc.1 (by decide) hcap
    exact (inBand_from_err N d 1000 4 (-(cU + 15)) (cU + 15) _ herr.1 hd_pos (by decide)
      (Nat.le_trans (Nat.mul_le_mul_left _ (by decide : 2 ^ 51 ≤ 2 ^ 53)) herr.2.2) (by decide)
      hN_bd.2 hN_bd.1).weaken (by omega) (by omega)
  have hpoly_b : InBand (-200) 200 1000 hpoly := by
    have hc3 : InBand (-10) 10 1000 (FP.lit .f64 0x3f3c8034c85dfff0) := by decide
    have hc2 : InBand (-10) 10 1000 (FP.lit .f64 0x3f62492307f1519f) := by decide
    have hc1 : InBand (-20) 20 1000 (FP.lit .f64 0x3f89999999bac6d4) := by decide
    have hc0 : InBand (-100) 100 1000 (FP.lit .f64 0x3fb55555555554e6) := by decide
    have hs1 := fma64_horner_step _ _ 10 10 hc3 hc2 (by decide) (by decide) (by decide) (by decide)
    have hs2 := fma64_horner_step _ _ 30 20 hs1 hc1 (by decide) (by decide) (by decide) (by decide)
    have hs3 := fma64_horner_step _ _ 40 100 hs2 hc0 (by decide) (by decide) (by decide) (by decide)
    exact hs3.weaken (by decide) (by decide)
  let uv := FP.mul u v
  have huv_rel : RelBand (-3) 3 f uv := by
    have h0 := mul64_rel u v (-2) 2 hu.1 hv_b0.1 (by decide) (by decide)
      (by
        have h1 := hu.2.2; have h2 := hv_b0.2.1; have h3 := hv_b0.2.2
        have hu_nn : 0 ≤ 100 * (u.toRat.1 * (f.toRat.2 : Int)) :=
          Int.le_trans (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt hf_pos) (Int.natCast_nonneg _))) hu.2.1
        have hv_abs : 1000 * (v.toRat.1.natAbs : Int) ≤ 14 * (v.toRat.2 : Int) := by
          by_cases h : 0 ≤ v.toRat.1
          · rw [Int.natAbs_of_nonneg h]; omega
          · have hna : (v.toRat.1.natAbs : Int) = -v.toRat.1 := by omega
            rw [hna, Int.mul_neg]; omega
        have hp := Int.mul_le_mul h1 hv_abs (Int.mul_nonneg (by decide) (Int.natCast_nonneg _))
          (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt hf_pos) (Int.natCast_nonneg _)))
        have hL : 100 * (u.toRat.1 * (f.toRat.2 : Int)) * (1000 * (v.toRat.1.natAbs : Int)) =
            1000 * (100 * (u.toRat.1 * (v.toRat.1.natAbs : Int) * (f.toRat.2 : Int))) := by ac_rfl
        have hR : 104 * (f.toRat.1 * (u.toRat.2 : Int)) * (14 * (v.toRat.2 : Int)) =
            1456 * (f.toRat.1 * ((u.toRat.2 * v.toRat.2 : Nat) : Int)) := by
          rw [Int.natCast_mul, show (1456 : Int) = 104 * 14 by decide]; ac_rfl
        rw [hL, hR] at hp
        have hnn : 0 ≤ f.toRat.1 * ((u.toRat.2 * v.toRat.2 : Nat) : Int) :=
          Int.mul_nonneg (Int.le_of_lt hf_pos) (Int.natCast_nonneg _)
        have hu0 : 0 ≤ u.toRat.1 := by
          refine Classical.byContradiction (fun hlt => ?_); have := Int.mul_neg_of_neg_of_pos (by omega : u.toRat.1 < 0) (Int.natCast_pos.mpr hdf); omega
        have hv_l := Int.mul_le_mul_of_nonneg_left (int_neg_natAbs_le (a := v.toRat.1)) (Int.mul_nonneg (by decide : (0 : Int) ≤ 100) (Int.mul_nonneg hu0 (Int.natCast_nonneg f.toRat.2)))
        have hEq1 : 100 * (u.toRat.1 * (f.toRat.2 : Int)) * -(v.toRat.1.natAbs : Int) =
            -(100 * (u.toRat.1 * (v.toRat.1.natAbs : Int) * (f.toRat.2 : Int))) := by rw [Int.mul_neg]; congr 1; ac_rfl
        have hEq2 : 100 * (u.toRat.1 * (f.toRat.2 : Int)) * v.toRat.1 = 100 * (u.toRat.1 * v.toRat.1 * (f.toRat.2 : Int)) := by ac_rfl
        rw [hEq1, hEq2] at hv_l; omega)
      (by
        have h1 := hu.2.2
        have hv_abs : 1000 * (v.toRat.1.natAbs : Int) ≤ 14 * (v.toRat.2 : Int) := by
          have := hv_b0.2.1; have := hv_b0.2.2
          by_cases h : 0 ≤ v.toRat.1
          · rw [Int.natAbs_of_nonneg h]; omega
          · have hna : (v.toRat.1.natAbs : Int) = -v.toRat.1 := by omega
            rw [hna, Int.mul_neg]; omega
        have hp := Int.mul_le_mul h1 hv_abs (Int.mul_nonneg (by decide) (Int.natCast_nonneg _))
          (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt hf_pos) (Int.natCast_nonneg _)))
        have hL : 100 * (u.toRat.1 * (f.toRat.2 : Int)) * (1000 * (v.toRat.1.natAbs : Int)) =
            1000 * (100 * (u.toRat.1 * (v.toRat.1.natAbs : Int) * (f.toRat.2 : Int))) := by ac_rfl
        have hR : 104 * (f.toRat.1 * (u.toRat.2 : Int)) * (14 * (v.toRat.2 : Int)) =
            1456 * (f.toRat.1 * ((u.toRat.2 * v.toRat.2 : Nat) : Int)) := by
          rw [Int.natCast_mul, show (1456 : Int) = 104 * 14 by decide]; ac_rfl
        rw [hL, hR] at hp
        have hnn : 0 ≤ f.toRat.1 * ((u.toRat.2 * v.toRat.2 : Nat) : Int) :=
          Int.mul_nonneg (Int.le_of_lt hf_pos) (Int.natCast_nonneg _)
        have hu0 : 0 ≤ u.toRat.1 := by
          have := hu.2.1
          have h2 : 0 ≤ 92 * (f.toRat.1 * (u.toRat.2 : Int)) :=
            Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt hf_pos) (Int.natCast_nonneg _))
          refine Classical.byContradiction (fun hlt => ?_); have := Int.mul_neg_of_neg_of_pos (by omega : u.toRat.1 < 0) (Int.natCast_pos.mpr hdf); omega
        have hv_u := Int.mul_le_mul_of_nonneg_left (Int.le_natAbs (a := v.toRat.1)) (Int.mul_nonneg (by decide : (0 : Int) ≤ 100) (Int.mul_nonneg hu0 (Int.natCast_nonneg f.toRat.2)))
        have hEq1 : 100 * (u.toRat.1 * (f.toRat.2 : Int)) * (v.toRat.1.natAbs : Int) =
            100 * (u.toRat.1 * (v.toRat.1.natAbs : Int) * (f.toRat.2 : Int)) := by ac_rfl
        have hEq2 : 100 * (u.toRat.1 * (f.toRat.2 : Int)) * v.toRat.1 = 100 * (u.toRat.1 * v.toRat.1 * (f.toRat.2 : Int)) := by ac_rfl
        rw [hEq1, hEq2] at hv_u; omega)
    exact h0
  let q := FP.mul uv hpoly
  have hq_rel : RelBand (-2) 2 f q := by
    have h0 := mul64_rel uv hpoly (-1) 1 huv_rel.1 hpoly_b.1 (by decide) (by decide)
      (by
        have huv_abs : 100 * ((uv.toRat.1.natAbs : Int) * (f.toRat.2 : Int)) ≤ 3 * (f.toRat.1 * (uv.toRat.2 : Int)) := by
          have h1 := huv_rel.2.1; have h2 := huv_rel.2.2
          by_cases h : 0 ≤ uv.toRat.1
          · rw [Int.natAbs_of_nonneg h]; omega
          · have hna : (uv.toRat.1.natAbs : Int) = -uv.toRat.1 := by omega
            rw [hna, Int.neg_mul, Int.mul_neg]; omega
        have hp_abs : 1000 * (hpoly.toRat.1.natAbs : Int) ≤ 200 * (hpoly.toRat.2 : Int) := by
          have h1 := hpoly_b.2.1; have h2 := hpoly_b.2.2
          by_cases h : 0 ≤ hpoly.toRat.1
          · rw [Int.natAbs_of_nonneg h]; omega
          · have hna : (hpoly.toRat.1.natAbs : Int) = -hpoly.toRat.1 := by omega
            rw [hna, Int.mul_neg]; omega
        have hprod := Int.mul_le_mul huv_abs hp_abs (Int.mul_nonneg (by decide) (Int.natCast_nonneg _))
          (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt hf_pos) (Int.natCast_nonneg _)))
        have hL : 100 * ((uv.toRat.1.natAbs : Int) * (f.toRat.2 : Int)) * (1000 * (hpoly.toRat.1.natAbs : Int)) =
            1000 * (100 * ((uv.toRat.1 * hpoly.toRat.1).natAbs : Int) * (f.toRat.2 : Int)) := by
          rw [Int.natAbs_mul, Int.natCast_mul]; ac_rfl
        have hR : 3 * (f.toRat.1 * (uv.toRat.2 : Int)) * (200 * (hpoly.toRat.2 : Int)) =
            600 * (f.toRat.1 * ((uv.toRat.2 * hpoly.toRat.2 : Nat) : Int)) := by
          rw [Int.natCast_mul, show (600 : Int) = 3 * 200 by decide]; ac_rfl
        rw [hL, hR] at hprod
        have hnn : 0 ≤ f.toRat.1 * ((uv.toRat.2 * hpoly.toRat.2 : Nat) : Int) :=
          Int.mul_nonneg (Int.le_of_lt hf_pos) (Int.natCast_nonneg _)
        have h1 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left (int_neg_natAbs_le (a := uv.toRat.1 * hpoly.toRat.1)) (by decide : (0 : Int) ≤ 100)) (Int.natCast_nonneg f.toRat.2)
        rw [Int.mul_neg, Int.neg_mul] at h1
        have hEq : 100 * (uv.toRat.1 * hpoly.toRat.1) * (f.toRat.2 : Int) = 100 * (uv.toRat.1 * hpoly.toRat.1 * (f.toRat.2 : Int)) := by ac_rfl
        rw [hEq] at h1; omega)
      (by
        have huv_abs : 100 * ((uv.toRat.1.natAbs : Int) * (f.toRat.2 : Int)) ≤ 3 * (f.toRat.1 * (uv.toRat.2 : Int)) := by
          have h1 := huv_rel.2.1; have h2 := huv_rel.2.2
          by_cases h : 0 ≤ uv.toRat.1
          · rw [Int.natAbs_of_nonneg h]; omega
          · have hna : (uv.toRat.1.natAbs : Int) = -uv.toRat.1 := by omega
            rw [hna, Int.neg_mul, Int.mul_neg]; omega
        have hp_abs : 1000 * (hpoly.toRat.1.natAbs : Int) ≤ 200 * (hpoly.toRat.2 : Int) := by
          have h1 := hpoly_b.2.1; have h2 := hpoly_b.2.2
          by_cases h : 0 ≤ hpoly.toRat.1
          · rw [Int.natAbs_of_nonneg h]; omega
          · have hna : (hpoly.toRat.1.natAbs : Int) = -hpoly.toRat.1 := by omega
            rw [hna, Int.mul_neg]; omega
        have hprod := Int.mul_le_mul huv_abs hp_abs (Int.mul_nonneg (by decide) (Int.natCast_nonneg _))
          (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt hf_pos) (Int.natCast_nonneg _)))
        have hL : 100 * ((uv.toRat.1.natAbs : Int) * (f.toRat.2 : Int)) * (1000 * (hpoly.toRat.1.natAbs : Int)) =
            1000 * (100 * ((uv.toRat.1 * hpoly.toRat.1).natAbs : Int) * (f.toRat.2 : Int)) := by
          rw [Int.natAbs_mul, Int.natCast_mul]; ac_rfl
        have hR : 3 * (f.toRat.1 * (uv.toRat.2 : Int)) * (200 * (hpoly.toRat.2 : Int)) =
            600 * (f.toRat.1 * ((uv.toRat.2 * hpoly.toRat.2 : Nat) : Int)) := by
          rw [Int.natCast_mul, show (600 : Int) = 3 * 200 by decide]; ac_rfl
        rw [hL, hR] at hprod
        have hnn : 0 ≤ f.toRat.1 * ((uv.toRat.2 * hpoly.toRat.2 : Nat) : Int) :=
          Int.mul_nonneg (Int.le_of_lt hf_pos) (Int.natCast_nonneg _)
        have h1 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left (Int.le_natAbs (a := uv.toRat.1 * hpoly.toRat.1)) (by decide : (0 : Int) ≤ 100)) (Int.natCast_nonneg f.toRat.2)
        have hEq : 100 * (uv.toRat.1 * hpoly.toRat.1) * (f.toRat.2 : Int) = 100 * (uv.toRat.1 * hpoly.toRat.1 * (f.toRat.2 : Int)) := by ac_rfl
        rw [hEq] at h1; omega)
    exact h0
  let w := FP.fma t g q
  have hw_rel : RelBand (-15) 15 f w := by
    have h0 := fma64_rel t g q (-14) 14 ht.1 hg_b.1 hq_rel.1 (by decide) (by decide)
      (by
        have ht_abs : 100 * ((t.toRat.1.natAbs : Int) * (f.toRat.2 : Int)) ≤ 23 * (f.toRat.1 * (t.toRat.2 : Int)) := by
          have h1 := ht.2.1; have h2 := ht.2.2
          by_cases h : 0 ≤ t.toRat.1
          · rw [Int.natAbs_of_nonneg h]; omega
          · have hna : (t.toRat.1.natAbs : Int) = -t.toRat.1 := by omega
            rw [hna, Int.neg_mul, Int.mul_neg]; omega
        have hg_pos : 0 ≤ 100 * g.toRat.1 := Int.le_trans (Int.mul_nonneg (by decide) (Int.natCast_nonneg _)) hg_b.2.1
        have hg_u : 100 * g.toRat.1 ≤ 51 * (g.toRat.2 : Int) := hg_b.2.2
        have hprod := Int.mul_le_mul ht_abs hg_u hg_pos
          (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt hf_pos) (Int.natCast_nonneg _)))
        have hL : 100 * ((t.toRat.1.natAbs : Int) * (f.toRat.2 : Int)) * (100 * g.toRat.1) =
            100 * (100 * ((t.toRat.1.natAbs : Int) * g.toRat.1 * (f.toRat.2 : Int))) := by ac_rfl
        have hR : 23 * (f.toRat.1 * (t.toRat.2 : Int)) * (51 * (g.toRat.2 : Int)) =
            1173 * (f.toRat.1 * ((t.toRat.2 * g.toRat.2 : Nat) : Int)) := by
          rw [Int.natCast_mul, show (1173 : Int) = 23 * 51 by decide]; ac_rfl
        rw [hL, hR] at hprod
        have hnn1 : 0 ≤ f.toRat.1 * ((t.toRat.2 * g.toRat.2 : Nat) : Int) :=
          Int.mul_nonneg (Int.le_of_lt hf_pos) (Int.natCast_nonneg _)
        have htg : 100 * ((t.toRat.1.natAbs : Int) * g.toRat.1 * (f.toRat.2 : Int)) ≤
            12 * (f.toRat.1 * ((t.toRat.2 * g.toRat.2 : Nat) : Int)) := by omega
        have htg_sc := Int.mul_le_mul_of_nonneg_right htg (Int.natCast_nonneg q.toRat.2)
        have hq_sc := Int.mul_le_mul_of_nonneg_right hq_rel.2.1 (Int.natCast_nonneg (t.toRat.2 * g.toRat.2))
        have hg0 : 0 ≤ g.toRat.1 := by omega
        have hneg := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left (int_neg_natAbs_le (a := t.toRat.1)) (by decide : (0 : Int) ≤ 100))
          (Int.mul_nonneg (Int.mul_nonneg hg0 (Int.natCast_nonneg q.toRat.2)) (Int.natCast_nonneg f.toRat.2))
        rw [Int.mul_neg, Int.neg_mul] at hneg
        have hEq1 : 100 * (t.toRat.1.natAbs : Int) * (g.toRat.1 * (q.toRat.2 : Int) * (f.toRat.2 : Int)) =
            100 * ((t.toRat.1.natAbs : Int) * g.toRat.1 * (f.toRat.2 : Int)) * (q.toRat.2 : Int) := by ac_rfl
        have hEq2 : 100 * t.toRat.1 * (g.toRat.1 * (q.toRat.2 : Int) * (f.toRat.2 : Int)) =
            100 * (t.toRat.1 * g.toRat.1 * (q.toRat.2 : Int) * (f.toRat.2 : Int)) := by ac_rfl
        have hEq3 : 12 * (f.toRat.1 * ((t.toRat.2 * g.toRat.2 : Nat) : Int)) * (q.toRat.2 : Int) =
            12 * (f.toRat.1 * ((t.toRat.2 * g.toRat.2 * q.toRat.2 : Nat) : Int)) := by
          simp only [Int.natCast_mul]; ac_rfl
        have hEq4 : (-2) * (f.toRat.1 * (q.toRat.2 : Int)) * ((t.toRat.2 * g.toRat.2 : Nat) : Int) =
            (-2) * (f.toRat.1 * ((t.toRat.2 * g.toRat.2 * q.toRat.2 : Nat) : Int)) := by
          simp only [Int.natCast_mul]; ac_rfl
        have hEq5 : 100 * (q.toRat.1 * (f.toRat.2 : Int)) * ((t.toRat.2 * g.toRat.2 : Nat) : Int) =
            100 * (q.toRat.1 * ((t.toRat.2 * g.toRat.2 : Nat) : Int) * (f.toRat.2 : Int)) := by ac_rfl
        rw [hEq1, hEq2] at hneg; rw [hEq3] at htg_sc; rw [hEq4, hEq5] at hq_sc
        rw [Int.add_mul, Int.mul_add]; omega)
      (by
        have ht_abs : 100 * ((t.toRat.1.natAbs : Int) * (f.toRat.2 : Int)) ≤ 23 * (f.toRat.1 * (t.toRat.2 : Int)) := by
          have h1 := ht.2.1; have h2 := ht.2.2
          by_cases h : 0 ≤ t.toRat.1
          · rw [Int.natAbs_of_nonneg h]; omega
          · have hna : (t.toRat.1.natAbs : Int) = -t.toRat.1 := by omega
            rw [hna, Int.neg_mul, Int.mul_neg]; omega
        have hg_pos : 0 ≤ 100 * g.toRat.1 := Int.le_trans (Int.mul_nonneg (by decide) (Int.natCast_nonneg _)) hg_b.2.1
        have hg_u : 100 * g.toRat.1 ≤ 51 * (g.toRat.2 : Int) := hg_b.2.2
        have hprod := Int.mul_le_mul ht_abs hg_u hg_pos
          (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt hf_pos) (Int.natCast_nonneg _)))
        have hL : 100 * ((t.toRat.1.natAbs : Int) * (f.toRat.2 : Int)) * (100 * g.toRat.1) =
            100 * (100 * ((t.toRat.1.natAbs : Int) * g.toRat.1 * (f.toRat.2 : Int))) := by ac_rfl
        have hR : 23 * (f.toRat.1 * (t.toRat.2 : Int)) * (51 * (g.toRat.2 : Int)) =
            1173 * (f.toRat.1 * ((t.toRat.2 * g.toRat.2 : Nat) : Int)) := by
          rw [Int.natCast_mul, show (1173 : Int) = 23 * 51 by decide]; ac_rfl
        rw [hL, hR] at hprod
        have hnn1 : 0 ≤ f.toRat.1 * ((t.toRat.2 * g.toRat.2 : Nat) : Int) :=
          Int.mul_nonneg (Int.le_of_lt hf_pos) (Int.natCast_nonneg _)
        have htg : 100 * ((t.toRat.1.natAbs : Int) * g.toRat.1 * (f.toRat.2 : Int)) ≤
            12 * (f.toRat.1 * ((t.toRat.2 * g.toRat.2 : Nat) : Int)) := by omega
        have htg_sc := Int.mul_le_mul_of_nonneg_right htg (Int.natCast_nonneg q.toRat.2)
        have hq_sc := Int.mul_le_mul_of_nonneg_right hq_rel.2.2 (Int.natCast_nonneg (t.toRat.2 * g.toRat.2))
        have hg0 : 0 ≤ g.toRat.1 := by omega
        have hpos := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left (Int.le_natAbs (a := t.toRat.1)) (by decide : (0 : Int) ≤ 100))
          (Int.mul_nonneg (Int.mul_nonneg hg0 (Int.natCast_nonneg q.toRat.2)) (Int.natCast_nonneg f.toRat.2))
        have hEq1 : 100 * (t.toRat.1.natAbs : Int) * (g.toRat.1 * (q.toRat.2 : Int) * (f.toRat.2 : Int)) =
            100 * ((t.toRat.1.natAbs : Int) * g.toRat.1 * (f.toRat.2 : Int)) * (q.toRat.2 : Int) := by ac_rfl
        have hEq2 : 100 * t.toRat.1 * (g.toRat.1 * (q.toRat.2 : Int) * (f.toRat.2 : Int)) =
            100 * (t.toRat.1 * g.toRat.1 * (q.toRat.2 : Int) * (f.toRat.2 : Int)) := by ac_rfl
        have hEq3 : 12 * (f.toRat.1 * ((t.toRat.2 * g.toRat.2 : Nat) : Int)) * (q.toRat.2 : Int) =
            12 * (f.toRat.1 * ((t.toRat.2 * g.toRat.2 * q.toRat.2 : Nat) : Int)) := by
          simp only [Int.natCast_mul]; ac_rfl
        have hEq4 : 2 * (f.toRat.1 * (q.toRat.2 : Int)) * ((t.toRat.2 * g.toRat.2 : Nat) : Int) =
            2 * (f.toRat.1 * ((t.toRat.2 * g.toRat.2 * q.toRat.2 : Nat) : Int)) := by
          simp only [Int.natCast_mul]; ac_rfl
        have hEq5 : 100 * (q.toRat.1 * (f.toRat.2 : Int)) * ((t.toRat.2 * g.toRat.2 : Nat) : Int) =
            100 * (q.toRat.1 * ((t.toRat.2 * g.toRat.2 : Nat) : Int) * (f.toRat.2 : Int)) := by ac_rfl
        rw [hEq1, hEq2] at hpos; rw [hEq3] at htg_sc; rw [hEq4, hEq5] at hq_sc
        rw [Int.add_mul, Int.mul_add]; omega)
    exact h0
  have h1r : (logbU64 .e).isfinite = true ∧ (logbU64 .e).toRat = (4503599627370496, 4503599627370496) := by decide
  have h0r : (logbL64 .e).isfinite = true ∧ (logbL64 .e).toRat.1 = 0 := by decide
  let mw := FP.mul (logbU64 .e) w
  have hmw : RelBand (-16) 16 f mw := by
    have h0 := mul64_rel (logbU64 .e) w (-15) 15 h1r.1 hw_rel.1 (by decide) (by decide)
      (by
        rw [h1r.2]; dsimp only; simp only [Int.natCast_mul, natCast_4503599627370496]
        have h1 := Int.mul_le_mul_of_nonneg_left hw_rel.2.1 (by decide : (0 : Int) ≤ 4503599627370496)
        have hL : (-15) * (f.toRat.1 * (4503599627370496 * (w.toRat.2 : Int))) =
            4503599627370496 * ((-15) * (f.toRat.1 * (w.toRat.2 : Int))) := by ac_rfl
        have hR : 100 * (4503599627370496 * w.toRat.1 * (f.toRat.2 : Int)) =
            4503599627370496 * (100 * (w.toRat.1 * (f.toRat.2 : Int))) := by ac_rfl
        rw [hL, hR]; exact h1)
      (by
        rw [h1r.2]; dsimp only; simp only [Int.natCast_mul, natCast_4503599627370496]
        have h1 := Int.mul_le_mul_of_nonneg_left hw_rel.2.2 (by decide : (0 : Int) ≤ 4503599627370496)
        have hL : 100 * (4503599627370496 * w.toRat.1 * (f.toRat.2 : Int)) =
            4503599627370496 * (100 * (w.toRat.1 * (f.toRat.2 : Int))) := by ac_rfl
        have hR : 15 * (f.toRat.1 * (4503599627370496 * (w.toRat.2 : Int))) =
            4503599627370496 * (15 * (f.toRat.1 * (w.toRat.2 : Int))) := by ac_rfl
        rw [hL, hR]; exact h1)
    exact h0
  let inner := FP.fma (logbL64 .e) u mw
  have hinner : RelBand (-17) 17 f inner := by
    have h0 := fma64_rel (logbL64 .e) u mw (-16) 16 h0r.1 hu.1 hmw.1 (by decide) (by decide)
      (by
        rw [h0r.2]; simp only [Int.zero_mul, Int.zero_add, Int.natCast_mul]
        have h1 := Int.mul_le_mul_of_nonneg_left hmw.2.1 (Int.mul_nonneg (Int.natCast_nonneg (logbL64 .e).toRat.2) (Int.natCast_nonneg u.toRat.2))
        have hL : (-16) * (f.toRat.1 * (((logbL64 .e).toRat.2 : Int) * (u.toRat.2 : Int) * (mw.toRat.2 : Int))) =
            (((logbL64 .e).toRat.2 : Int) * (u.toRat.2 : Int)) * ((-16) * (f.toRat.1 * (mw.toRat.2 : Int))) := by ac_rfl
        have hR : 100 * (mw.toRat.1 * (((logbL64 .e).toRat.2 : Int) * (u.toRat.2 : Int)) * (f.toRat.2 : Int)) =
            (((logbL64 .e).toRat.2 : Int) * (u.toRat.2 : Int)) * (100 * (mw.toRat.1 * (f.toRat.2 : Int))) := by ac_rfl
        rw [hL, hR]; exact h1)
      (by
        rw [h0r.2]; simp only [Int.zero_mul, Int.zero_add, Int.natCast_mul]
        have h1 := Int.mul_le_mul_of_nonneg_left hmw.2.2 (Int.mul_nonneg (Int.natCast_nonneg (logbL64 .e).toRat.2) (Int.natCast_nonneg u.toRat.2))
        have hL : 100 * (mw.toRat.1 * (((logbL64 .e).toRat.2 : Int) * (u.toRat.2 : Int)) * (f.toRat.2 : Int)) =
            (((logbL64 .e).toRat.2 : Int) * (u.toRat.2 : Int)) * (100 * (mw.toRat.1 * (f.toRat.2 : Int))) := by ac_rfl
        have hR : 16 * (f.toRat.1 * (((logbL64 .e).toRat.2 : Int) * (u.toRat.2 : Int) * (mw.toRat.2 : Int))) =
            (((logbL64 .e).toRat.2 : Int) * (u.toRat.2 : Int)) * (16 * (f.toRat.1 * (mw.toRat.2 : Int))) := by ac_rfl
        rw [hL, hR]; exact h1)
    exact h0
  let res := FP.fma (logbU64 .e) u inner
  have hres : RelBand 74 122 f res := by
    have h0 := fma64_rel (logbU64 .e) u inner 75 121 h1r.1 hu.1 hinner.1 (by decide) (by decide)
      (by
        rw [h1r.2]; dsimp only; simp only [Int.natCast_mul, natCast_4503599627370496]
        have h1 := Int.mul_le_mul_of_nonneg_right hu.2.1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4503599627370496) (Int.natCast_nonneg inner.toRat.2))
        have h2 := Int.mul_le_mul_of_nonneg_right hinner.2.1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4503599627370496) (Int.natCast_nonneg u.toRat.2))
        have hL1 : 92 * (f.toRat.1 * (u.toRat.2 : Int)) * (4503599627370496 * (inner.toRat.2 : Int)) =
            92 * (f.toRat.1 * (4503599627370496 * (u.toRat.2 : Int) * (inner.toRat.2 : Int))) := by ac_rfl
        have hR1 : 100 * (u.toRat.1 * (f.toRat.2 : Int)) * (4503599627370496 * (inner.toRat.2 : Int)) =
            100 * (4503599627370496 * u.toRat.1 * (inner.toRat.2 : Int) * (f.toRat.2 : Int)) := by ac_rfl
        have hL2 : (-17) * (f.toRat.1 * (inner.toRat.2 : Int)) * (4503599627370496 * (u.toRat.2 : Int)) =
            (-17) * (f.toRat.1 * (4503599627370496 * (u.toRat.2 : Int) * (inner.toRat.2 : Int))) := by ac_rfl
        have hR2 : 100 * (inner.toRat.1 * (f.toRat.2 : Int)) * (4503599627370496 * (u.toRat.2 : Int)) =
            100 * (inner.toRat.1 * (4503599627370496 * (u.toRat.2 : Int)) * (f.toRat.2 : Int)) := by ac_rfl
        rw [hL1, hR1] at h1; rw [hL2, hR2] at h2
        rw [Int.add_mul, Int.mul_add]; omega)
      (by
        rw [h1r.2]; dsimp only; simp only [Int.natCast_mul, natCast_4503599627370496]
        have h1 := Int.mul_le_mul_of_nonneg_right hu.2.2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4503599627370496) (Int.natCast_nonneg inner.toRat.2))
        have h2 := Int.mul_le_mul_of_nonneg_right hinner.2.2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4503599627370496) (Int.natCast_nonneg u.toRat.2))
        have hL1 : 104 * (f.toRat.1 * (u.toRat.2 : Int)) * (4503599627370496 * (inner.toRat.2 : Int)) =
            104 * (f.toRat.1 * (4503599627370496 * (u.toRat.2 : Int) * (inner.toRat.2 : Int))) := by ac_rfl
        have hR1 : 100 * (u.toRat.1 * (f.toRat.2 : Int)) * (4503599627370496 * (inner.toRat.2 : Int)) =
            100 * (4503599627370496 * u.toRat.1 * (inner.toRat.2 : Int) * (f.toRat.2 : Int)) := by ac_rfl
        have hL2 : 17 * (f.toRat.1 * (inner.toRat.2 : Int)) * (4503599627370496 * (u.toRat.2 : Int)) =
            17 * (f.toRat.1 * (4503599627370496 * (u.toRat.2 : Int) * (inner.toRat.2 : Int))) := by ac_rfl
        have hR2 : 100 * (inner.toRat.1 * (f.toRat.2 : Int)) * (4503599627370496 * (u.toRat.2 : Int)) =
            100 * (inner.toRat.1 * (4503599627370496 * (u.toRat.2 : Int)) * (f.toRat.2 : Int)) := by ac_rfl
        rw [hL1, hR1] at h1; rw [hL2, hR2] at h2
        rw [Int.add_mul, Int.mul_add]; omega)
    exact h0
  have hres_pos : 0 < res.toRat.1 := by
    have h1 := hres.2.1
    have h2 : 0 < 74 * (f.toRat.1 * (res.toRat.2 : Int)) :=
      Int.mul_pos (by decide) (Int.mul_pos hf_pos (Int.natCast_pos.mpr (finite_den_pos res hres.1)))
    refine Classical.byContradiction (fun hle => ?_)
    have := Int.mul_nonpos_of_nonpos_of_nonneg (by omega : res.toRat.1 ≤ 0) (Int.natCast_nonneg f.toRat.2)
    omega
  have hres_s : res.signbit = false := by
    cases hs : res.signbit
    · rfl
    · have := (finite_numerator_sign res hres.1).2 hs; omega
  have hres_le1 : res.toRat.1 ≤ (res.toRat.2 : Int) := by
    have h1 := Int.mul_le_mul_of_nonneg_right hres.2.2 (by decide : (0 : Int) ≤ 10)
    have h2 := Int.mul_le_mul_of_nonneg_right hf_hi (Int.mul_nonneg (by decide : (0 : Int) ≤ 122) (Int.natCast_nonneg res.toRat.2))
    have hA : 100 * (res.toRat.1 * (f.toRat.2 : Int)) * 10 = (1000 * res.toRat.1) * (f.toRat.2 : Int) := by
      rw [show (1000 : Int) = 100 * 10 by decide]; ac_rfl
    have hB : 122 * (f.toRat.1 * (res.toRat.2 : Int)) * 10 = 10 * f.toRat.1 * (122 * (res.toRat.2 : Int)) := by ac_rfl
    have hC : (f.toRat.2 : Int) * (122 * (res.toRat.2 : Int)) = (122 * (res.toRat.2 : Int)) * (f.toRat.2 : Int) := by ac_rfl
    rw [hA, hB] at h1; rw [hC] at h2
    have h3 := Int.le_of_mul_le_mul_right (Int.le_trans h1 h2) (Int.natCast_pos.mpr hdf)
    omega
  exact ⟨hres.1, hres_s, hres_le1⟩


/-! ## Exact power-of-two lower bounds, bit helpers, and `log`/`log1p` wrappers -/

private theorem roundRat_ge_pow2 (T : FTy) (hT : T ≠ .f16) (m : Int)
    (hmL : 1 - (T.fmt.bias : Int) ≤ m) (hmU : m < (T.fmt.emax : Int) - T.fmt.bias)
    (n : Int) (d : Nat) (s : Bool) (hd : 0 < d)
    (hfin : (Fl.roundRat n d s : FV T).isfinite = true)
    (hge : if 0 ≤ m then ((2 ^ m.toNat : Nat) : Int) * (d : Int) ≤ n
           else (d : Int) ≤ n * ((2 ^ (-m).toNat : Nat) : Int)) :
    let y : FV T := Fl.roundRat n d s
    y.signbit = false ∧
    (if 0 ≤ m then ((2 ^ m.toNat : Nat) : Int) * (y.toRat.2 : Int) ≤ y.toRat.1
     else (y.toRat.2 : Int) ≤ y.toRat.1 * ((2 ^ (-m).toNat : Nat) : Int)) := by
  dsimp only
  let y : FV T := Fl.roundRat n d s
  change y.signbit = false ∧ _
  have hpos : 0 < n := by
    by_cases hm0 : 0 ≤ m
    · simp only [hm0, ite_true] at hge
      have h1 : 0 < ((2 ^ m.toNat : Nat) : Int) * (d : Int) :=
        Int.mul_pos (Int.natCast_pos.mpr (Nat.pow_pos (by decide))) (Int.natCast_pos.mpr hd)
      omega
    · simp only [hm0, ite_false] at hge
      have hp : 0 < ((2 ^ (-m).toNat : Nat) : Int) := Int.natCast_pos.mpr (Nat.pow_pos (by decide))
      refine Classical.byContradiction (fun hle => ?_)
      have := Int.mul_nonpos_of_nonpos_of_nonneg (by omega : n ≤ 0) (Int.le_of_lt hp)
      omega
  have hc := RationalRounding.roundRat_class T n d s hd
  have hys : y.signbit = false := hc.2.trans (by simp [show n ≠ 0 by omega, show ¬ n < 0 by omega])
  refine ⟨hys, ?_⟩
  have he_ge : m ≤ Fl.floorLog2Rat n.natAbs d := by
    refine Classical.byContradiction (fun hlt => ?_)
    have hle : Fl.floorLog2Rat n.natAbs d ≤ (m - 1) + 0 := by omega
    have hsc := RationalScale.scaled_numerator_lt n.natAbs d 0 (m - 1) hd hle
    have hnat_n : (n.natAbs : Int) = n := Int.natAbs_of_nonneg (Int.le_of_lt hpos)
    by_cases hm1 : 1 ≤ m
    · have hm0 : 0 ≤ m := by omega
      simp only [hm0, ite_true] at hge
      have h1 : (-(m - 1)).toNat = 0 := by omega
      have h2 : (m - 1).toNat + 1 = m.toNat := by omega
      rw [h1, Nat.pow_zero, Nat.mul_one, Nat.pow_one, Nat.mul_assoc, ← Nat.pow_succ, Nat.succ_eq_add_one, h2] at hsc
      have hI := Int.ofNat_lt.mpr hsc
      rw [Int.natCast_mul, hnat_n, Int.mul_comm] at hI
      omega
    · by_cases hm0 : m = 0
      · subst hm0
        simp only [Int.le_refl, ite_true, Int.toNat_zero, Nat.pow_zero, natCast_1, Int.one_mul] at hge
        have h1 : (-(0 - 1 : Int)).toNat = 1 := by decide
        have h2 : (0 - 1 : Int).toNat = 0 := by decide
        rw [h1, h2, Nat.pow_zero, Nat.mul_one, Nat.pow_one] at hsc
        have hI := Int.ofNat_lt.mpr hsc
        rw [Int.natCast_mul, Int.natCast_mul, hnat_n, natCast_2] at hI
        omega
      · have hneg : ¬ 0 ≤ m := by omega
        simp only [hneg, ite_false] at hge
        have h1 : (-(m - 1)).toNat = (-m).toNat + 1 := by omega
        have h2 : (m - 1).toNat = 0 := by omega
        rw [h1, h2, Nat.pow_zero, Nat.mul_one, Nat.pow_one, Nat.pow_succ, ← Nat.mul_assoc] at hsc
        have hI := Int.ofNat_lt.mpr hsc
        simp only [Int.natCast_mul, natCast_ofNat_int] at hI
        rw [hnat_n] at hI
        omega
  have hd0 : d ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hns : ¬ n < 0 := by omega
  have huf : ¬ Fl.floorLog2Rat n.natAbs d < -((T.fmt.bias : Int) + T.fmt.sb) - 1 := by
    cases T with
    | f16 => exact absurd rfl hT
    | f32 => change ¬ Fl.floorLog2Rat n.natAbs d < -151; change 1 - 127 ≤ m at hmL; omega
    | f64 => change ¬ Fl.floorLog2Rat n.natAbs d < -1076; change 1 - 1023 ≤ m at hmL; omega
  have hy_eq : y = Fl.roundRat n d s := rfl
  simp only [Fl.roundRat, beq_iff_eq, hd0, hn0, ite_false, hns, decide_false, huf] at hy_eq
  by_cases hov : Fl.floorLog2Rat n.natAbs d ≥ (T.fmt.emax : Int) - T.fmt.bias
  · simp only [hov, ite_true] at hy_eq
    change y.isfinite = true at hfin
    rw [hy_eq, DecodedPacking.inf_nonfinite] at hfin
    exact absurd hfin (by decide)
  · simp only [hov, ite_false] at hy_eq
    let e := Fl.floorLog2Rat n.natAbs d
    let k : Int := max (e - T.fmt.sb) (1 - (T.fmt.bias : Int) - T.fmt.sb)
    have hk_eq : k = e - T.fmt.sb := by dsimp only [k, e]; omega
    let scaled := if k ≥ 0 then (n.natAbs, d * 2 ^ k.toNat) else (n.natAbs * 2 ^ (-k).toNat, d)
    let q := Fl.roundQuotient scaled.1 scaled.2
    have hq_lo : 2 ^ T.fmt.sb ≤ q :=
      RationalScale.scaled_roundQuotient_lower_bound n.natAbs d T.fmt.sb k (by omega) hd (by omega)
    have hq_hi : q ≤ 2 ^ (T.fmt.sb + 1) :=
      RationalScale.scaled_roundQuotient_bound n.natAbs d T.fmt.sb k hd (by omega)
    have hfin_p : (Fl.packRounded false q k : FV T).isfinite = true := by
      rw [← hy_eq]; exact hfin
    have hval := DecodedPacking.packRounded_value_of_finite (f := T.fmt) false q k hq_hi
      (by omega) (Or.inl hq_lo) hfin_p
    rw [← hy_eq] at hval
    simp only [DecodedPacking.signedMantissa, Bool.false_eq_true, ite_false] at hval
    have hdy := Int.natCast_nonneg y.toRat.2
    have hpow_neg_pos : (0 : Int) < (2 ^ (-k).toNat : Nat) := Int.natCast_pos.mpr (Nat.pow_pos (by decide))
    have hpow_k_pos : (0 : Int) ≤ (2 ^ k.toNat : Nat) := Int.natCast_nonneg _
    have hq_le_val : ((2 ^ T.fmt.sb : Nat) : Int) * ((2 ^ k.toNat : Nat) : Int) * (y.toRat.2 : Int) ≤
        y.toRat.1 * ((2 ^ (-k).toNat : Nat) : Int) := by
      rw [hval]
      exact Int.mul_le_mul_of_nonneg_right
        (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hq_lo) hpow_k_pos) hdy
    have hsb_k : (T.fmt.sb : Int) + (k.toNat : Int) - ((-k).toNat : Int) = e := by omega
    by_cases hm0 : 0 ≤ m
    · simp only [hm0, ite_true]
      have hexp : m.toNat + (-k).toNat ≤ T.fmt.sb + k.toNat := by omega
      have hpow_le : 2 ^ (m.toNat + (-k).toNat) ≤ 2 ^ (T.fmt.sb + k.toNat) :=
        Nat.pow_le_pow_right (by decide) hexp
      rw [Nat.pow_add, Nat.pow_add] at hpow_le
      have h1 := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hpow_le) hdy
      simp only [Int.natCast_mul] at h1
      have h2 : ((2 ^ m.toNat : Nat) : Int) * (y.toRat.2 : Int) * ((2 ^ (-k).toNat : Nat) : Int) ≤
          y.toRat.1 * ((2 ^ (-k).toNat : Nat) : Int) := by
        calc
          ((2 ^ m.toNat : Nat) : Int) * (y.toRat.2 : Int) * ((2 ^ (-k).toNat : Nat) : Int) =
              ((2 ^ m.toNat : Nat) : Int) * ((2 ^ (-k).toNat : Nat) : Int) * (y.toRat.2 : Int) := by ac_rfl
          _ ≤ ((2 ^ T.fmt.sb : Nat) : Int) * ((2 ^ k.toNat : Nat) : Int) * (y.toRat.2 : Int) := h1
          _ ≤ y.toRat.1 * ((2 ^ (-k).toNat : Nat) : Int) := hq_le_val
      exact Int.le_of_mul_le_mul_right h2 hpow_neg_pos
    · simp only [hm0, ite_false]
      have hexp : (-k).toNat ≤ T.fmt.sb + k.toNat + (-m).toNat := by omega
      have hpow_le : 2 ^ (-k).toNat ≤ 2 ^ (T.fmt.sb + k.toNat + (-m).toNat) :=
        Nat.pow_le_pow_right (by decide) hexp
      rw [Nat.pow_add, Nat.pow_add] at hpow_le
      have h1 := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hpow_le) hdy
      simp only [Int.natCast_mul] at h1
      have hq2 := Int.mul_le_mul_of_nonneg_right hq_le_val (Int.natCast_nonneg (2 ^ (-m).toNat))
      have h2 : (y.toRat.2 : Int) * ((2 ^ (-k).toNat : Nat) : Int) ≤
          (y.toRat.1 * ((2 ^ (-m).toNat : Nat) : Int)) * ((2 ^ (-k).toNat : Nat) : Int) := by
        calc
          (y.toRat.2 : Int) * ((2 ^ (-k).toNat : Nat) : Int) =
              ((2 ^ (-k).toNat : Nat) : Int) * (y.toRat.2 : Int) := by ac_rfl
          _ ≤ ((2 ^ T.fmt.sb : Nat) : Int) * ((2 ^ k.toNat : Nat) : Int) * ((2 ^ (-m).toNat : Nat) : Int) *
              (y.toRat.2 : Int) := h1
          _ = ((2 ^ T.fmt.sb : Nat) : Int) * ((2 ^ k.toNat : Nat) : Int) * (y.toRat.2 : Int) *
              ((2 ^ (-m).toNat : Nat) : Int) := by ac_rfl
          _ ≤ y.toRat.1 * ((2 ^ (-k).toNat : Nat) : Int) * ((2 ^ (-m).toNat : Nat) : Int) := hq2
          _ = (y.toRat.1 * ((2 ^ (-m).toNat : Nat) : Int)) * ((2 ^ (-k).toNat : Nat) : Int) := by ac_rfl
      exact Int.le_of_mul_le_mul_right h2 hpow_neg_pos

private theorem ofD_roundRat_ge_pow2 (T : FTy) (hT : T ≠ .f16) (m : Int)
    (hmL : 1 - (T.fmt.bias : Int) ≤ m) (hmU : m < (T.fmt.emax : Int) - T.fmt.bias)
    (n : Int) (d : Nat) (s : Bool) (hd : 0 < d)
    (hfin64 : Float.F64.isfinite (Float.F64.roundRat n d s) = true)
    (hfin : (FP.ofD (Float.F64.roundRat n d s) : FV T).isfinite = true)
    (hge : if 0 ≤ m then ((2 ^ m.toNat : Nat) : Int) * (d : Int) ≤ n
           else (d : Int) ≤ n * ((2 ^ (-m).toNat : Nat) : Int)) :
    let y : FV T := FP.ofD (Float.F64.roundRat n d s)
    y.signbit = false ∧
    (if 0 ≤ m then ((2 ^ m.toNat : Nat) : Int) * (y.toRat.2 : Int) ≤ y.toRat.1
     else (y.toRat.2 : Int) ≤ y.toRat.1 * ((2 ^ (-m).toNat : Nat) : Int)) := by
  have hmL64 : 1 - (FTy.f64.fmt.bias : Int) ≤ m := by
    cases T with
    | f16 => exact absurd rfl hT
    | f32 => change 1 - 127 ≤ m at hmL; change 1 - 1023 ≤ m; omega
    | f64 => exact hmL
  have hmU64 : m < (FTy.f64.fmt.emax : Int) - FTy.f64.fmt.bias := by
    cases T with
    | f16 => exact absurd rfl hT
    | f32 => change m < 255 - 127 at hmU; change m < 2047 - 1023; omega
    | f64 => exact hmU
  have hn_pos : 0 < n := by
    have hdI : 0 < (d : Int) := Int.natCast_pos.mpr hd
    by_cases hm0 : 0 ≤ m
    · simp only [hm0, ite_true] at hge
      have hp : (0 : Int) < ((2 ^ m.toNat : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
      have := Int.mul_pos hp hdI; omega
    · simp only [hm0, ite_false] at hge
      have hp : (0 : Int) < ((2 ^ (-m).toNat : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
      refine Classical.byContradiction (fun hle => ?_); have := Int.mul_nonpos_of_nonpos_of_nonneg (show n ≤ 0 by omega) (Int.le_of_lt hp); omega
  have hlog_ge : m ≤ Float.F64.floorLog2Rat n.natAbs d := by
    refine Classical.byContradiction (fun hlt => ?_)
    change ¬ m ≤ Fl.floorLog2Rat n.natAbs d at hlt
    have h1 := (floorLog2Rat_lt_iff n.natAbs d m (by omega) hd).mp (by omega)
    by_cases hm0 : 0 ≤ m
    · have hm0' : m ≥ 0 := hm0
      simp only [hm0, ite_true] at hge; simp only [hm0', ite_true] at h1
      have hgeN : 2 ^ m.toNat * d ≤ n.natAbs := by
        have := Int.ofNat_le.mp (show ((2 ^ m.toNat * d : Nat) : Int) ≤ (n.natAbs : Int) by
          rw [Int.natCast_mul, Int.natAbs_of_nonneg (by omega)]; exact hge)
        exact this
      rw [Nat.mul_comm] at hgeN; omega
    · have hm0' : ¬ m ≥ 0 := hm0
      simp only [hm0, ite_false] at hge; simp only [hm0', ite_false] at h1
      have hgeN : d ≤ n.natAbs * 2 ^ (-m).toNat := by
        have := Int.ofNat_le.mp (show (d : Int) ≤ ((n.natAbs * 2 ^ (-m).toNat : Nat) : Int) by
          rw [Int.natCast_mul, Int.natAbs_of_nonneg (by omega)]; exact hge)
        exact this
      omega
  have hof64 : Fl.ofF64 (Float.F64.roundRat n d s) = (Fl.roundRat n d s : F64) :=
    FloatOperations.ofF64_roundRat_above_underflow n d s hd (by omega) (by change 1 - 1023 ≤ m at hmL64; omega)
  have hfin_f64 : (Fl.roundRat n d s : F64).isfinite = true := by
    rw [← hof64]; exact (Binary64Rounding.ofF64_isfinite _).trans hfin64
  have h64 := roundRat_ge_pow2 .f64 (by decide) m hmL64 hmU64 n d s hd hfin_f64 hge
  cases T with
  | f16 => exact absurd rfl hT
  | f64 =>
    dsimp only
    rw [ofD64, hof64]
    exact h64
  | f32 =>
    dsimp only
    have hconv : (FP.ofD (Float.F64.roundRat n d s) : F32) =
        Fl.roundRat (Fl.roundRat n d s : F64).toRat.1 (Fl.roundRat n d s : F64).toRat.2
          (Fl.roundRat n d s : F64).signbit := by
      have hf_d : (Fl.roundRat n d s : Fl double).isfinite = true := hfin_f64
      change Fl.convert (Fl.ofF64 (Float.F64.roundRat n d s)) = _
      rw [hof64]
      change Fl.convert (Fl.roundRat n d s : Fl double) = _
      simp only [Fl.convert, show (FTy.f32.fmt == double) = false by decide,
        UnitValue.finite_not_nan _ hf_d, DivisionZero.finite_not_inf _ hf_d,
        Bool.false_eq_true, ite_false]
      rfl
    rw [hconv] at hfin ⊢
    exact roundRat_ge_pow2 .f32 (by decide) m hmL hmU _ _ _
      (finite_den_pos _ hfin_f64) hfin h64.2

private theorem fp_add_ge_pow2 (T : FTy) (hT : T ≠ .f16) (m : Int) (x y : FV T) (e : Nat)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (he : e ≤ 120)
    (hmL : 1 - (T.fmt.bias : Int) ≤ m) (hmU : m < (T.fmt.emax : Int) - T.fmt.bias)
    (hcap : (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int)).natAbs < x.toRat.2 * y.toRat.2 * 2 ^ e)
    (hge : if 0 ≤ m then ((2 ^ m.toNat : Nat) : Int) * ((x.toRat.2 * y.toRat.2 : Nat) : Int) ≤
              x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int)
           else ((x.toRat.2 * y.toRat.2 : Nat) : Int) ≤
              (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int)) * ((2 ^ (-m).toNat : Nat) : Int)) :
    let r := FP.add x y
    r.isfinite = true ∧ r.signbit = false ∧
    (if 0 ≤ m then ((2 ^ m.toNat : Nat) : Int) * (r.toRat.2 : Int) ≤ r.toRat.1
     else (r.toRat.2 : Int) ≤ r.toRat.1 * ((2 ^ (-m).toNat : Nat) : Int)) := by
  have hwx := widen_exact T hT x hx
  have hwy := widen_exact T hT y hy
  have hdx := finite_den_pos x hx
  have hdy := finite_den_pos y hy
  have hdxD := Binary64Zeros.finite_denominator _ hwx.1
  have hdyD := Binary64Zeros.finite_denominator _ hwy.1
  have hraw_eq : Float.F64.add (FP.toD x) (FP.toD y) =
      Float.F64.roundRat (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int))
        (x.toRat.2 * y.toRat.2) (x.signbit && y.signbit) := by
    simp only [Float.F64.add, Binary64Zeros.finite_not_nan _ hwx.1, Binary64Zeros.finite_not_nan _ hwy.1,
      Binary64Zeros.finite_not_inf _ hwx.1, Binary64Zeros.finite_not_inf _ hwy.1,
      Bool.false_eq_true, ite_false, hwx.2.1, hwy.2.1]
    apply raw64_ratios_round_equal (x.signbit && y.signbit) (Nat.mul_pos hdxD hdyD) (Nat.mul_pos hdx hdy)
    simp only [Int.natCast_mul, Int.add_mul]
    have h1 : (Float.F64.toRat (FP.toD x)).1 * ((Float.F64.toRat (FP.toD y)).2 : Int) *
        ((x.toRat.2 : Int) * (y.toRat.2 : Int)) =
        ((Float.F64.toRat (FP.toD x)).1 * (x.toRat.2 : Int)) *
        ((y.toRat.2 : Int) * ((Float.F64.toRat (FP.toD y)).2 : Int)) := by ac_rfl
    have h2 : (Float.F64.toRat (FP.toD y)).1 * ((Float.F64.toRat (FP.toD x)).2 : Int) *
        ((x.toRat.2 : Int) * (y.toRat.2 : Int)) =
        ((Float.F64.toRat (FP.toD y)).1 * (y.toRat.2 : Int)) *
        ((x.toRat.2 : Int) * ((Float.F64.toRat (FP.toD x)).2 : Int)) := by ac_rfl
    rw [h1, h2, hwx.2.2.2, hwy.2.2.2]
    have h3 : x.toRat.1 * ((Float.F64.toRat (FP.toD x)).2 : Int) *
        ((y.toRat.2 : Int) * ((Float.F64.toRat (FP.toD y)).2 : Int)) =
        x.toRat.1 * (y.toRat.2 : Int) *
        (((Float.F64.toRat (FP.toD x)).2 : Int) * ((Float.F64.toRat (FP.toD y)).2 : Int)) := by ac_rfl
    have h4 : y.toRat.1 * ((Float.F64.toRat (FP.toD y)).2 : Int) *
        ((x.toRat.2 : Int) * ((Float.F64.toRat (FP.toD x)).2 : Int)) =
        y.toRat.1 * (x.toRat.2 : Int) *
        (((Float.F64.toRat (FP.toD x)).2 : Int) * ((Float.F64.toRat (FP.toD y)).2 : Int)) := by ac_rfl
    rw [h3, h4]
  have hfin64 := (raw64_round_err _ _ (x.signbit && y.signbit) e (Nat.mul_pos hdx hdy) (by omega) hcap).1
  have hfin := (ofD_roundRat_err T hT _ _ (x.signbit && y.signbit) e (Nat.mul_pos hdx hdy) he hcap).1
  have hres := ofD_roundRat_ge_pow2 T hT m hmL hmU _ _ (x.signbit && y.signbit) (Nat.mul_pos hdx hdy)
    hfin64 hfin hge
  dsimp only
  unfold FP.add
  rw [hraw_eq]
  exact ⟨hfin, hres.1, hres.2⟩

private theorem fp_sub_ge_pow2 (T : FTy) (hT : T ≠ .f16) (m : Int) (x y : FV T) (e : Nat)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (he : e ≤ 120)
    (hmL : 1 - (T.fmt.bias : Int) ≤ m) (hmU : m < (T.fmt.emax : Int) - T.fmt.bias)
    (hcap : (x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int)).natAbs < x.toRat.2 * y.toRat.2 * 2 ^ e)
    (hge : if 0 ≤ m then ((2 ^ m.toNat : Nat) : Int) * ((x.toRat.2 * y.toRat.2 : Nat) : Int) ≤
              x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int)
           else ((x.toRat.2 * y.toRat.2 : Nat) : Int) ≤
              (x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int)) * ((2 ^ (-m).toNat : Nat) : Int)) :
    let r := FP.sub x y
    r.isfinite = true ∧ r.signbit = false ∧
    (if 0 ≤ m then ((2 ^ m.toNat : Nat) : Int) * (r.toRat.2 : Int) ≤ r.toRat.1
     else (r.toRat.2 : Int) ≤ r.toRat.1 * ((2 ^ (-m).toNat : Nat) : Int)) := by
  have hwx := widen_exact T hT x hx
  have hwy := widen_exact T hT y hy
  have hny := raw64_neg_props (FP.toD y) hwy.1
  have hdx := finite_den_pos x hx
  have hdy := finite_den_pos y hy
  have hdxD := Binary64Zeros.finite_denominator _ hwx.1
  have hdyD := Binary64Zeros.finite_denominator _ hwy.1
  have hraw_eq : Float.F64.sub (FP.toD x) (FP.toD y) =
      Float.F64.roundRat (x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int))
        (x.toRat.2 * y.toRat.2) (x.signbit && !y.signbit) := by
    simp only [Float.F64.sub, Float.F64.add, Binary64Zeros.finite_not_nan _ hwx.1,
      Binary64Zeros.finite_not_nan _ hwy.1, Binary64Zeros.finite_not_inf _ hwx.1,
      hny.2.1, hny.2.2.1, Bool.false_eq_true, ite_false, hwx.2.1, hny.2.2.2.1, hwy.2.1,
      hny.2.2.2.2.1, hny.2.2.2.2.2]
    apply raw64_ratios_round_equal (x.signbit && !y.signbit) (Nat.mul_pos hdxD hdyD) (Nat.mul_pos hdx hdy)
    simp only [Int.natCast_mul, Int.add_mul, Int.sub_mul, Int.neg_mul]
    have h1 : (Float.F64.toRat (FP.toD x)).1 * ((Float.F64.toRat (FP.toD y)).2 : Int) *
        ((x.toRat.2 : Int) * (y.toRat.2 : Int)) =
        ((Float.F64.toRat (FP.toD x)).1 * (x.toRat.2 : Int)) *
        ((y.toRat.2 : Int) * ((Float.F64.toRat (FP.toD y)).2 : Int)) := by ac_rfl
    have h2 : -((Float.F64.toRat (FP.toD y)).1 * ((Float.F64.toRat (FP.toD x)).2 : Int) *
        ((x.toRat.2 : Int) * (y.toRat.2 : Int))) =
        -(((Float.F64.toRat (FP.toD y)).1 * (y.toRat.2 : Int)) *
        ((x.toRat.2 : Int) * ((Float.F64.toRat (FP.toD x)).2 : Int))) := by congr 1; ac_rfl
    rw [h1, h2, hwx.2.2.2, hwy.2.2.2]
    have h3 : x.toRat.1 * ((Float.F64.toRat (FP.toD x)).2 : Int) *
        ((y.toRat.2 : Int) * ((Float.F64.toRat (FP.toD y)).2 : Int)) =
        x.toRat.1 * (y.toRat.2 : Int) *
        (((Float.F64.toRat (FP.toD x)).2 : Int) * ((Float.F64.toRat (FP.toD y)).2 : Int)) := by ac_rfl
    have h4 : y.toRat.1 * ((Float.F64.toRat (FP.toD y)).2 : Int) *
        ((x.toRat.2 : Int) * ((Float.F64.toRat (FP.toD x)).2 : Int)) =
        y.toRat.1 * (x.toRat.2 : Int) *
        (((Float.F64.toRat (FP.toD x)).2 : Int) * ((Float.F64.toRat (FP.toD y)).2 : Int)) := by ac_rfl
    rw [h3, h4, Int.sub_eq_add_neg]
  have hfin64 := (raw64_round_err _ _ (x.signbit && !y.signbit) e (Nat.mul_pos hdx hdy) (by omega) hcap).1
  have hfin := (ofD_roundRat_err T hT _ _ (x.signbit && !y.signbit) e (Nat.mul_pos hdx hdy) he hcap).1
  have hres := ofD_roundRat_ge_pow2 T hT m hmL hmU _ _ (x.signbit && !y.signbit) (Nat.mul_pos hdx hdy)
    hfin64 hfin hge
  dsimp only
  unfold FP.sub
  rw [hraw_eq]
  exact ⟨hfin, hres.1, hres.2⟩

private theorem fp_mul_ge_pow2 (T : FTy) (hT : T ≠ .f16) (m : Int) (x y : FV T) (e : Nat)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (he : e ≤ 120)
    (hmL : 1 - (T.fmt.bias : Int) ≤ m) (hmU : m < (T.fmt.emax : Int) - T.fmt.bias)
    (hcap : (x.toRat.1 * y.toRat.1).natAbs < x.toRat.2 * y.toRat.2 * 2 ^ e)
    (hge : if 0 ≤ m then ((2 ^ m.toNat : Nat) : Int) * ((x.toRat.2 * y.toRat.2 : Nat) : Int) ≤
              x.toRat.1 * y.toRat.1
           else ((x.toRat.2 * y.toRat.2 : Nat) : Int) ≤
              (x.toRat.1 * y.toRat.1) * ((2 ^ (-m).toNat : Nat) : Int)) :
    let r := FP.mul x y
    r.isfinite = true ∧ r.signbit = false ∧
    (if 0 ≤ m then ((2 ^ m.toNat : Nat) : Int) * (r.toRat.2 : Int) ≤ r.toRat.1
     else (r.toRat.2 : Int) ≤ r.toRat.1 * ((2 ^ (-m).toNat : Nat) : Int)) := by
  have hwx := widen_exact T hT x hx
  have hwy := widen_exact T hT y hy
  have hdx := finite_den_pos x hx
  have hdy := finite_den_pos y hy
  have hdxD := Binary64Zeros.finite_denominator _ hwx.1
  have hdyD := Binary64Zeros.finite_denominator _ hwy.1
  have hraw_eq : Float.F64.mul (FP.toD x) (FP.toD y) =
      Float.F64.roundRat (x.toRat.1 * y.toRat.1) (x.toRat.2 * y.toRat.2) (x.signbit != y.signbit) := by
    simp only [Float.F64.mul, Binary64Zeros.finite_not_nan _ hwx.1, Binary64Zeros.finite_not_nan _ hwy.1,
      Binary64Zeros.finite_not_inf _ hwx.1, Binary64Zeros.finite_not_inf _ hwy.1,
      Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false, hwx.2.1, hwy.2.1]
    apply raw64_ratios_round_equal (x.signbit != y.signbit) (Nat.mul_pos hdxD hdyD) (Nat.mul_pos hdx hdy)
    simp only [Int.natCast_mul]
    calc
      (Float.F64.toRat (FP.toD x)).1 * (Float.F64.toRat (FP.toD y)).1 * ((x.toRat.2 : Int) * (y.toRat.2 : Int)) =
          ((Float.F64.toRat (FP.toD x)).1 * (x.toRat.2 : Int)) *
          ((Float.F64.toRat (FP.toD y)).1 * (y.toRat.2 : Int)) := by ac_rfl
      _ = (x.toRat.1 * ((Float.F64.toRat (FP.toD x)).2 : Int)) *
          (y.toRat.1 * ((Float.F64.toRat (FP.toD y)).2 : Int)) := by rw [hwx.2.2.2, hwy.2.2.2]
      _ = x.toRat.1 * y.toRat.1 * (((Float.F64.toRat (FP.toD x)).2 : Int) * ((Float.F64.toRat (FP.toD y)).2 : Int)) := by ac_rfl
  have hfin64 := (raw64_round_err _ _ (x.signbit != y.signbit) e (Nat.mul_pos hdx hdy) (by omega) hcap).1
  have hfin := (ofD_roundRat_err T hT _ _ (x.signbit != y.signbit) e (Nat.mul_pos hdx hdy) he hcap).1
  have hres := ofD_roundRat_ge_pow2 T hT m hmL hmU _ _ (x.signbit != y.signbit) (Nat.mul_pos hdx hdy)
    hfin64 hfin hge
  dsimp only
  unfold FP.mul
  rw [hraw_eq]
  exact ⟨hfin, hres.1, hres.2⟩

private theorem fp_div_ge_pow2 (T : FTy) (hT : T ≠ .f16) (m : Int) (x y : FV T) (e : Nat)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hy_pos : 0 < y.toRat.1) (he : e ≤ 120)
    (hmL : 1 - (T.fmt.bias : Int) ≤ m) (hmU : m < (T.fmt.emax : Int) - T.fmt.bias)
    (hcap : (x.toRat.1 * (y.toRat.2 : Int)).natAbs < x.toRat.2 * y.toRat.1.natAbs * 2 ^ e)
    (hge : if 0 ≤ m then ((2 ^ m.toNat : Nat) : Int) * ((x.toRat.2 * y.toRat.1.natAbs : Nat) : Int) ≤
              x.toRat.1 * (y.toRat.2 : Int)
           else ((x.toRat.2 * y.toRat.1.natAbs : Nat) : Int) ≤
              (x.toRat.1 * (y.toRat.2 : Int)) * ((2 ^ (-m).toNat : Nat) : Int)) :
    let r := FP.div x y
    r.isfinite = true ∧ r.signbit = false ∧
    (if 0 ≤ m then ((2 ^ m.toNat : Nat) : Int) * (r.toRat.2 : Int) ≤ r.toRat.1
     else (r.toRat.2 : Int) ≤ r.toRat.1 * ((2 ^ (-m).toNat : Nat) : Int)) := by
  have hwx := widen_exact T hT x hx
  have hwy := widen_exact T hT y hy
  have hdx := finite_den_pos x hx
  have hdy := finite_den_pos y hy
  have hdxD := Binary64Zeros.finite_denominator _ hwx.1
  have hdyD := Binary64Zeros.finite_denominator _ hwy.1
  have hys : y.signbit = false := by
    cases h : y.signbit
    · rfl
    · have := (finite_numerator_sign y hy).2 h; omega
  have hyD_pos : 0 < (Float.F64.toRat (FP.toD y)).1 := by
    have h1 := hwy.2.2.2
    have h2 : 0 < y.toRat.1 * ((Float.F64.toRat (FP.toD y)).2 : Int) := Int.mul_pos hy_pos (Int.natCast_pos.mpr hdyD)
    rw [← h1] at h2
    refine Classical.byContradiction (fun hle => ?_)
    exact absurd (Int.mul_nonpos_of_nonpos_of_nonneg (by omega : (Float.F64.toRat (FP.toD y)).1 ≤ 0) (Int.natCast_nonneg y.toRat.2)) (by omega)
  have hyDz : Float.F64.iszero (FP.toD y) = false := by
    cases hz : Float.F64.iszero (FP.toD y)
    · rfl
    · have := (raw64_finite_zero_iff (FP.toD y) hwy.1).mp hz; omega
  have hyAbs : (y.toRat.1.natAbs : Int) = y.toRat.1 := Int.natAbs_of_nonneg (Int.le_of_lt hy_pos)
  have hyDAbs : ((Float.F64.toRat (FP.toD y)).1.natAbs : Int) = (Float.F64.toRat (FP.toD y)).1 :=
    Int.natAbs_of_nonneg (Int.le_of_lt hyD_pos)
  have hy_nat_pos : 0 < y.toRat.1.natAbs := by omega
  have hyD_nat_pos : 0 < (Float.F64.toRat (FP.toD y)).1.natAbs := by omega
  have hraw_eq : Float.F64.div (FP.toD x) (FP.toD y) =
      Float.F64.roundRat (x.toRat.1 * (y.toRat.2 : Int)) (x.toRat.2 * y.toRat.1.natAbs) (x.signbit != y.signbit) := by
    simp only [Float.F64.div, Binary64Zeros.finite_not_nan _ hwx.1, Binary64Zeros.finite_not_nan _ hwy.1,
      Binary64Zeros.finite_not_inf _ hwx.1, Binary64Zeros.finite_not_inf _ hwy.1,
      hyDz, Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
      hwx.2.1, hwy.2.1]
    have hsign_y : ¬ (Float.F64.toRat (FP.toD y)).1 < 0 := by omega
    simp only [hsign_y, ite_false]
    apply raw64_ratios_round_equal (x.signbit != y.signbit)
      (Nat.mul_pos hdxD hyD_nat_pos) (Nat.mul_pos hdx hy_nat_pos)
    simp only [Int.natCast_mul, hyAbs, hyDAbs]
    calc
      (Float.F64.toRat (FP.toD x)).1 * ((Float.F64.toRat (FP.toD y)).2 : Int) * ((x.toRat.2 : Int) * y.toRat.1) =
          ((Float.F64.toRat (FP.toD x)).1 * (x.toRat.2 : Int)) *
          (y.toRat.1 * ((Float.F64.toRat (FP.toD y)).2 : Int)) := by ac_rfl
      _ = (x.toRat.1 * ((Float.F64.toRat (FP.toD x)).2 : Int)) *
          ((Float.F64.toRat (FP.toD y)).1 * (y.toRat.2 : Int)) := by rw [hwx.2.2.2, ← hwy.2.2.2]
      _ = x.toRat.1 * (y.toRat.2 : Int) * (((Float.F64.toRat (FP.toD x)).2 : Int) * (Float.F64.toRat (FP.toD y)).1) := by ac_rfl
  have hfin64 := (raw64_round_err _ _ (x.signbit != y.signbit) e (Nat.mul_pos hdx hy_nat_pos) (by omega) hcap).1
  have hfin := (ofD_roundRat_err T hT _ _ (x.signbit != y.signbit) e (Nat.mul_pos hdx hy_nat_pos) he hcap).1
  have hres := ofD_roundRat_ge_pow2 T hT m hmL hmU _ _ (x.signbit != y.signbit) (Nat.mul_pos hdx hy_nat_pos)
    hfin64 hfin hge
  dsimp only
  unfold FP.div
  rw [hraw_eq]
  exact ⟨hfin, hres.1, hres.2⟩

private theorem abs_props (T : FTy) (hT : T ≠ .f16) (x : FV T) (hx : x.isfinite = true) :
    (FP.abs x).isfinite = true ∧ (FP.abs x).signbit = false ∧
    (FP.abs x).toRat.1 = (x.toRat.1.natAbs : Int) ∧ (FP.abs x).toRat.2 = x.toRat.2 := by
  have hmag : x.magnitude < T.fmt.emax * 2 ^ T.fmt.sb := by
    have hlt := x.bits.isLt
    cases T with
    | f16 => exact absurd rfl hT
    | f32 =>
      change x.toBits % 2147483648 < 2139095040
      change (x.toBits / 8388608 % 256 != 255) = true at hx
      change x.toBits < 4294967296 at hlt
      have hne : x.toBits / 8388608 % 256 ≠ 255 := by simpa using hx
      omega
    | f64 =>
      change x.toBits % 9223372036854775808 < 9218868437227405312
      change (x.toBits / 4503599627370496 % 2048 != 2047) = true at hx
      change x.toBits < 18446744073709551616 at hlt
      have hne : x.toBits / 4503599627370496 % 2048 ≠ 2047 := by simpa using hx
      omega
  have hf := FloatPacking.magnitude_finite T false x.magnitude hmag
  have hc := FloatPacking.magnitude_class T false x.magnitude (Nat.le_of_lt hmag)
  simp only [Bool.false_eq_true, ite_false, Nat.zero_add] at hf hc
  have habs_eq : FP.abs x = Fl.ofBits x.magnitude := rfl
  rw [← habs_eq] at hf hc
  have hbits_a : (FP.abs x).toBits = x.magnitude := FloatOrdering.magnitude_bits T x.magnitude (Nat.le_of_lt hmag)
  have hfields : (FP.abs x).expField = x.expField ∧ (FP.abs x).frac = x.frac := by
    cases T with
    | f16 => exact absurd rfl hT
    | f32 =>
      have hlt : x.toBits < 4294967296 := x.bits.isLt
      change (FP.abs x).toBits / 8388608 % 256 = x.toBits / 8388608 % 256 ∧
        (FP.abs x).toBits % 8388608 = x.toBits % 8388608
      rw [hbits_a]; change x.toBits % 2147483648 / 8388608 % 256 = _ ∧ x.toBits % 2147483648 % 8388608 = _
      constructor <;> omega
    | f64 =>
      have hlt : x.toBits < 18446744073709551616 := x.bits.isLt
      change (FP.abs x).toBits / 4503599627370496 % 2048 = x.toBits / 4503599627370496 % 2048 ∧
        (FP.abs x).toBits % 4503599627370496 = x.toBits % 4503599627370496
      rw [hbits_a]; change x.toBits % 9223372036854775808 / 4503599627370496 % 2048 = _ ∧
        x.toBits % 9223372036854775808 % 4503599627370496 = _
      constructor <;> omega
  refine ⟨hf, hc.2, ?_, ?_⟩
  · unfold Fl.toRat
    simp only [hf, hx, Bool.not_true, Bool.false_eq_true, ite_false, hc.2, hfields.1, hfields.2]
    have hna_m : ((((x.frac : Int) + 2 ^ T.fmt.sb).natAbs : Nat) : Int) = (x.frac : Int) + 2 ^ T.fmt.sb :=
      Int.natAbs_of_nonneg (Int.add_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (by decide)))
    cases hs : x.signbit <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      split <;> split <;> simp [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, hna_m]
  · unfold Fl.toRat
    simp only [hf, hx, Bool.not_true, Bool.false_eq_true, ite_false, hfields.1, hfields.2]
    split <;> split <;> rfl

private theorem copysign_props (T : FTy) (hT : T ≠ .f16) (w x : FV T) (hw : w.isfinite = true) :
    (FP.copysign w x).isfinite = true ∧ (FP.copysign w x).signbit = x.signbit ∧
    (FP.copysign w x).toRat.1.natAbs = w.toRat.1.natAbs ∧ (FP.copysign w x).toRat.2 = w.toRat.2 := by
  have hmag : w.magnitude < T.fmt.emax * 2 ^ T.fmt.sb := by
    have hlt := w.bits.isLt
    cases T with
    | f16 => exact absurd rfl hT
    | f32 =>
      change w.toBits % 2147483648 < 2139095040
      change (w.toBits / 8388608 % 256 != 255) = true at hw
      change w.toBits < 4294967296 at hlt
      have hne : w.toBits / 8388608 % 256 ≠ 255 := by simpa using hw
      omega
    | f64 =>
      change w.toBits % 9223372036854775808 < 9218868437227405312
      change (w.toBits / 4503599627370496 % 2048 != 2047) = true at hw
      change w.toBits < 18446744073709551616 at hlt
      have hne : w.toBits / 4503599627370496 % 2048 ≠ 2047 := by simpa using hw
      omega
  have hcs_eq : FP.copysign w x = Fl.ofBits ((if x.signbit then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) + w.magnitude) := by
    unfold FP.copysign; rw [Nat.add_comm]
  have hf := FloatPacking.magnitude_finite T x.signbit w.magnitude hmag
  have hc := FloatPacking.magnitude_class T x.signbit w.magnitude (Nat.le_of_lt hmag)
  rw [← hcs_eq] at hf hc
  have hbits_cs : (FP.copysign w x).toBits = (if x.signbit then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) + w.magnitude := by
    rw [hcs_eq]
    apply Nat.mod_eq_of_lt
    cases T with
    | f16 => exact absurd rfl hT
    | f32 =>
      have hpow : (2 ^ (FTy.f32.fmt.eb + FTy.f32.fmt.sb) : Nat) = 2147483648 := by decide
      rw [hpow]; change _ < 4294967296; change w.magnitude < 2139095040 at hmag
      cases x.signbit <;> simp <;> omega
    | f64 =>
      have hpow : (2 ^ (FTy.f64.fmt.eb + FTy.f64.fmt.sb) : Nat) = 9223372036854775808 := by decide
      rw [hpow]; change _ < 18446744073709551616; change w.magnitude < 9218868437227405312 at hmag
      cases x.signbit <;> simp <;> omega
  have hfields : (FP.copysign w x).expField = w.expField ∧ (FP.copysign w x).frac = w.frac := by
    cases T with
    | f16 => exact absurd rfl hT
    | f32 =>
      have hlt : w.toBits < 4294967296 := w.bits.isLt
      have hpow : (2 ^ (FTy.f32.fmt.eb + FTy.f32.fmt.sb) : Nat) = 2147483648 := by decide
      have hmag_eq : w.magnitude = w.toBits % 2147483648 := rfl
      change (FP.copysign w x).toBits / 8388608 % 256 = w.toBits / 8388608 % 256 ∧
        (FP.copysign w x).toBits % 8388608 = w.toBits % 8388608
      rw [hbits_cs, hpow, hmag_eq]
      cases x.signbit <;> (simp only [Bool.false_eq_true, ite_true, ite_false]; constructor <;> omega)
    | f64 =>
      have hlt : w.toBits < 18446744073709551616 := w.bits.isLt
      have hpow : (2 ^ (FTy.f64.fmt.eb + FTy.f64.fmt.sb) : Nat) = 9223372036854775808 := by decide
      have hmag_eq : w.magnitude = w.toBits % 9223372036854775808 := rfl
      change (FP.copysign w x).toBits / 4503599627370496 % 2048 = w.toBits / 4503599627370496 % 2048 ∧
        (FP.copysign w x).toBits % 4503599627370496 = w.toBits % 4503599627370496
      rw [hbits_cs, hpow, hmag_eq]
      cases x.signbit <;> (simp only [Bool.false_eq_true, ite_true, ite_false]; constructor <;> omega)
  refine ⟨hf, hc.2, ?_, ?_⟩
  · unfold Fl.toRat
    simp only [hf, hw, Bool.not_true, Bool.false_eq_true, ite_false, hc.2, hfields.1, hfields.2]
    cases x.signbit <;> cases w.signbit <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      split <;> split <;> simp [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  · unfold Fl.toRat
    simp only [hf, hw, Bool.not_true, Bool.false_eq_true, ite_false, hfields.1, hfields.2]
    split <;> split <;> rfl

private theorem fp_mul_sign_exact (T : FTy) (hT : T ≠ .f16) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) :
    (FP.mul x y).signbit = (x.signbit != y.signbit) := by
  have hwx := widen_exact T hT x hx
  have hwy := widen_exact T hT y hy
  have hdx := finite_den_pos x hx
  have hdy := finite_den_pos y hy
  have hdxD := Binary64Zeros.finite_denominator _ hwx.1
  have hdyD := Binary64Zeros.finite_denominator _ hwy.1
  have hraw_eq : Float.F64.mul (FP.toD x) (FP.toD y) =
      Float.F64.roundRat (x.toRat.1 * y.toRat.1) (x.toRat.2 * y.toRat.2) (x.signbit != y.signbit) := by
    simp only [Float.F64.mul, Binary64Zeros.finite_not_nan _ hwx.1, Binary64Zeros.finite_not_nan _ hwy.1,
      Binary64Zeros.finite_not_inf _ hwx.1, Binary64Zeros.finite_not_inf _ hwy.1,
      Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false, hwx.2.1, hwy.2.1]
    apply raw64_ratios_round_equal (x.signbit != y.signbit) (Nat.mul_pos hdxD hdyD) (Nat.mul_pos hdx hdy)
    simp only [Int.natCast_mul]
    calc
      (Float.F64.toRat (FP.toD x)).1 * (Float.F64.toRat (FP.toD y)).1 * ((x.toRat.2 : Int) * (y.toRat.2 : Int)) =
          ((Float.F64.toRat (FP.toD x)).1 * (x.toRat.2 : Int)) *
          ((Float.F64.toRat (FP.toD y)).1 * (y.toRat.2 : Int)) := by ac_rfl
      _ = (x.toRat.1 * ((Float.F64.toRat (FP.toD x)).2 : Int)) *
          (y.toRat.1 * ((Float.F64.toRat (FP.toD y)).2 : Int)) := by rw [hwx.2.2.2, hwy.2.2.2]
      _ = x.toRat.1 * y.toRat.1 * (((Float.F64.toRat (FP.toD x)).2 : Int) * ((Float.F64.toRat (FP.toD y)).2 : Int)) := by ac_rfl
  have hc := Binary64Rounding.roundRat_class (x.toRat.1 * y.toRat.1)
    (x.toRat.2 * y.toRat.2) (x.signbit != y.signbit) (Nat.mul_pos hdx hdy)
  have hnan64 : (Fl.ofF64 (Float.F64.mul (FP.toD x) (FP.toD y)) : F64).isnan = false := by
    rw [hraw_eq]; exact (ofF64_isnan_f64 _).trans hc.1
  have hs64 : (Fl.ofF64 (Float.F64.mul (FP.toD x) (FP.toD y)) : F64).signbit =
      (x.signbit != y.signbit) := by
    rw [hraw_eq, ofF64_signbit_f64, hc.2]
    by_cases h0 : x.toRat.1 * y.toRat.1 = 0
    · simp [h0]
    · simp only [h0, ite_false]
      have hx0 : x.toRat.1 ≠ 0 := fun h => h0 (by rw [h, Int.zero_mul])
      have hy0 : y.toRat.1 ≠ 0 := fun h => h0 (by rw [h, Int.mul_zero])
      cases hsx : x.signbit <;> cases hsy : y.signbit
      · have h1 := (finite_numerator_sign x hx).1 hsx
        have h2 := (finite_numerator_sign y hy).1 hsy
        have hpos := Int.mul_pos (by omega : 0 < x.toRat.1) (by omega : 0 < y.toRat.1)
        exact decide_eq_false (by omega)
      · have h1 := (finite_numerator_sign x hx).1 hsx
        have h2 := (finite_numerator_sign y hy).2 hsy
        have hneg : x.toRat.1 * y.toRat.1 < 0 := by
          have := Int.mul_pos (by omega : 0 < x.toRat.1) (by omega : 0 < -y.toRat.1)
          rw [Int.mul_neg] at this; omega
        exact decide_eq_true hneg
      · have h1 := (finite_numerator_sign x hx).2 hsx
        have h2 := (finite_numerator_sign y hy).1 hsy
        have hneg : x.toRat.1 * y.toRat.1 < 0 := by
          have := Int.mul_pos (by omega : 0 < -x.toRat.1) (by omega : 0 < y.toRat.1)
          rw [Int.neg_mul] at this; omega
        exact decide_eq_true hneg
      · have h1 := (finite_numerator_sign x hx).2 hsx
        have h2 := (finite_numerator_sign y hy).2 hsy
        have hpos : 0 < x.toRat.1 * y.toRat.1 := by
          have := Int.mul_pos (by omega : 0 < -x.toRat.1) (by omega : 0 < -y.toRat.1)
          rw [Int.neg_mul_neg] at this; exact this
        exact decide_eq_false (by omega)
  cases T with
  | f16 => exact absurd rfl hT
  | f64 =>
    change (FP.ofD (Float.F64.mul (FP.toD x) (FP.toD y)) : F64).signbit = _
    rw [ofD64]
    exact hs64
  | f32 =>
    change (Fl.convert (Fl.ofF64 (Float.F64.mul (FP.toD x) (FP.toD y))) : F32).signbit = _
    exact (RationalRounding.convert_class .f64 .f32 _ hnan64).2.trans hs64

private theorem ofInt_small_exact (T : FTy) (hT : T ≠ .f16) (m : Int) (hmL : 0 ≤ m) (hmU : m ≤ 1024) :
    (FP.ofInt T m).isfinite = true ∧ (FP.ofInt T m).toRat.1 = m * ((FP.ofInt T m).toRat.2 : Int) := by
  have hm_lt : m.toNat < 2 ^ (T.fmt.sb + 1) := by
    cases T with
    | f16 => exact absurd rfl hT
    | f32 => change m.toNat < 16777216; omega
    | f64 => change m.toNat < 9007199254740992; omega
  have hkL : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ 0 := by cases T <;> decide
  have heU : (0 : Int) + T.fmt.sb + 1 < (T.fmt.emax : Int) - T.fmt.bias := by
    cases T with
    | f16 => exact absurd rfl hT
    | f32 => decide
    | f64 => decide
  have hr := RoundBound.round_dyadic_exact T false m.toNat 0 hm_lt hkL heU
  have hd_eq : DecodedPacking.dyadicPair false m.toNat 0 = (m, 1) := by
    simp only [DecodedPacking.dyadicPair, show (0 : Int) ≥ 0 by decide, ite_true,
      Int.toNat_zero, Nat.pow_zero, Nat.mul_one, DecodedPacking.signedMantissa, Bool.false_eq_true, ite_false]
    ext
    · omega
    · rfl
  rw [hd_eq] at hr
  dsimp only at hr
  simp only [natCast_1, Int.mul_one] at hr
  exact hr

private theorem land_high_bits32 (zu : Nat) (hzu : zu < 2 ^ 31) :
    Nat.land zu 0xff800000 = zu / 2 ^ 23 * 2 ^ 23 := by
  have hlow : ∀ i : Fin 23, (0xff800000 : Nat).testBit i.1 = false := by decide
  have hmid : ∀ i : Fin 8, (0xff800000 : Nat).testBit (23 + i.1) = true := by decide
  apply Nat.eq_of_testBit_eq
  intro i
  change (zu &&& 0xff800000).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
  by_cases h1 : i < 23
  · rw [hlow ⟨i, h1⟩, Bool.and_false, decide_eq_false (by omega), Bool.false_and]
  · by_cases h2 : i < 31
    · have hi : i - 23 < 8 := by omega
      have heq : 23 + (i - 23) = i := by omega
      have heq' : i - 23 + 23 = i := by omega
      have hm := hmid ⟨i - 23, hi⟩
      rw [heq] at hm
      rw [hm, Bool.and_true, decide_eq_true (by omega), Bool.true_and, heq']
    · have hzu_i : zu.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hzu (Nat.pow_le_pow_right (by decide) (by omega)))
      have heq' : i - 23 + 23 = i := by omega
      rw [hzu_i, heq', hzu_i, Bool.false_and, Bool.and_false]

private theorem land_high_bits64 (zu : Nat) (hzu : zu < 2 ^ 63) :
    Nat.land zu 0xfff0000000000000 = zu / 2 ^ 52 * 2 ^ 52 := by
  have hlow : ∀ i : Fin 52, (0xfff0000000000000 : Nat).testBit i.1 = false := by decide
  have hmid : ∀ i : Fin 11, (0xfff0000000000000 : Nat).testBit (52 + i.1) = true := by decide
  apply Nat.eq_of_testBit_eq
  intro i
  change (zu &&& 0xfff0000000000000).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
  by_cases h1 : i < 52
  · rw [hlow ⟨i, h1⟩, Bool.and_false, decide_eq_false (by omega), Bool.false_and]
  · by_cases h2 : i < 63
    · have hi : i - 52 < 11 := by omega
      have heq : 52 + (i - 52) = i := by omega
      have heq' : i - 52 + 52 = i := by omega
      have hm := hmid ⟨i - 52, hi⟩
      rw [heq] at hm
      rw [hm, Bool.and_true, decide_eq_true (by omega), Bool.true_and, heq']
    · have hzu_i : zu.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hzu (Nat.pow_le_pow_right (by decide) (by omega)))
      have heq' : i - 52 + 52 = i := by omega
      rw [hzu_i, heq', hzu_i, Bool.false_and, Bool.and_false]

private theorem nonneg_bits_ge_const (T : FTy) (hT : T ≠ .f16) (x c cPrev : FV T)
    (hx : x.isfinite = true) (hxs : x.signbit = false)
    (hcPrev : cPrev.isfinite = true) (hcPrevS : cPrev.signbit = false)
    (hstep : cPrev.toBits + 1 = c.toBits)
    (hgt : cPrev.toRat.1 * (x.toRat.2 : Int) < x.toRat.1 * (cPrev.toRat.2 : Int)) :
    c.toBits ≤ x.toBits := by
  refine Classical.byContradiction (fun hlt => ?_)
  have hxb : x.magnitude = x.toBits := Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits x hxs)
  have hcb : cPrev.magnitude = cPrev.toBits := Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits cPrev hcPrevS)
  have hle_m : x.magnitude ≤ cPrev.magnitude := by rw [hxb, hcb]; omega
  have hr := magnitude_rat_le_fty T x cPrev hx hcPrev hle_m
  have hxn := (finite_numerator_sign x hx).1 hxs
  have hcn := (finite_numerator_sign cPrev hcPrev).1 hcPrevS
  have hI := Int.ofNat_le.mpr hr
  simp only [Int.natCast_mul, Int.natAbs_of_nonneg hxn, Int.natAbs_of_nonneg hcn] at hI
  omega

private theorem nonneg_rat_le_of_bits_le (T : FTy) (x c : FV T)
    (hx : x.isfinite = true) (hxs : x.signbit = false)
    (hc : c.isfinite = true) (hcs : c.signbit = false)
    (hle : x.toBits ≤ c.toBits) :
    x.toRat.1 * (c.toRat.2 : Int) ≤ c.toRat.1 * (x.toRat.2 : Int) := by
  have hxb : x.magnitude = x.toBits := Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits x hxs)
  have hcb : c.magnitude = c.toBits := Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits c hcs)
  have hr := magnitude_rat_le_fty T x c hx hc (by rw [hxb, hcb]; exact hle)
  have hxn := (finite_numerator_sign x hx).1 hxs
  have hcn := (finite_numerator_sign c hc).1 hcs
  have hI := Int.ofNat_le.mpr hr
  simpa only [Int.natCast_mul, Int.natAbs_of_nonneg hxn, Int.natAbs_of_nonneg hcn] using hI

private theorem nonneg_rat_ge_of_bits_ge (T : FTy) (x c : FV T)
    (hx : x.isfinite = true) (hxs : x.signbit = false)
    (hc : c.isfinite = true) (hcs : c.signbit = false)
    (hge : c.toBits ≤ x.toBits) :
    c.toRat.1 * (x.toRat.2 : Int) ≤ x.toRat.1 * (c.toRat.2 : Int) :=
  nonneg_rat_le_of_bits_le T c x hc hcs hx hxs hge

private theorem bigF_inBand {T : FTy} (bigF : FV T) (q : Nat)
    (hfin : bigF.isfinite = true)
    (hFr : 128 * bigF.toRat.1 = (q : Int) * (bigF.toRat.2 : Int))
    (hqL : 128 ≤ q) (hqU : q ≤ 256) :
    InBand 1000 2000 1000 bigF := by
  have hdF := Int.natCast_pos.mpr (finite_den_pos bigF hfin)
  refine ⟨hfin, ?_, ?_⟩
  · have h1 := Int.mul_le_mul_of_nonneg_right (by omega : (128 : Int) ≤ (q : Int)) (Int.le_of_lt hdF)
    omega
  · have h1 := Int.mul_le_mul_of_nonneg_right (by omega : (q : Int) ≤ (256 : Int)) (Int.le_of_lt hdF)
    omega

private theorem sub_y_bigF32_inBand (y bigF : F32) (hy : y.isfinite = true) (hF : bigF.isfinite = true)
    (hdiff : 256 * (y.toRat.1 * (bigF.toRat.2 : Int) - bigF.toRat.1 * (y.toRat.2 : Int)).natAbs ≤
      y.toRat.2 * bigF.toRat.2) :
    InBand (-5) 5 1000 (FP.sub y bigF) := by
  have hd_pos := Nat.mul_pos (finite_den_pos y hy) (finite_den_pos bigF hF)
  have hcap : (y.toRat.1 * (bigF.toRat.2 : Int) - bigF.toRat.1 * (y.toRat.2 : Int)).natAbs <
      y.toRat.2 * bigF.toRat.2 * 2 ^ 2 := by omega
  have herr := fp_sub_err .f32 (by decide) y bigF 2 hy hF (by decide) hcap
  have hdiffI := Int.ofNat_le.mpr hdiff
  simp only [Int.natCast_mul, natCast_ofNat_int] at hdiffI
  exact (inBand_from_err _ _ 1000 2 (-4) 4 (FP.sub y bigF) herr.1 hd_pos (by decide)
    (by change _ * 2 ^ 22 ≤ _; exact herr.2.2.2) (by decide)
    (by simp only [Int.natCast_mul]; omega) (by simp only [Int.natCast_mul]; omega)).weaken
    (by decide) (by decide)

private theorem sub_y_bigF64_inBand (y bigF : F64) (hy : y.isfinite = true) (hF : bigF.isfinite = true)
    (hdiff : 256 * (y.toRat.1 * (bigF.toRat.2 : Int) - bigF.toRat.1 * (y.toRat.2 : Int)).natAbs ≤
      y.toRat.2 * bigF.toRat.2) :
    InBand (-5) 5 1000 (FP.sub y bigF) := by
  have hd_pos := Nat.mul_pos (finite_den_pos y hy) (finite_den_pos bigF hF)
  have hcap : (y.toRat.1 * (bigF.toRat.2 : Int) - bigF.toRat.1 * (y.toRat.2 : Int)).natAbs <
      y.toRat.2 * bigF.toRat.2 * 2 ^ 2 := by omega
  have herr := fp_sub_err .f64 (by decide) y bigF 2 hy hF (by decide) hcap
  have hdiffI := Int.ofNat_le.mpr hdiff
  simp only [Int.natCast_mul, natCast_ofNat_int] at hdiffI
  exact (inBand_from_err _ _ 1000 2 (-4) 4 (FP.sub y bigF) herr.1 hd_pos (by decide)
    (by change _ * 2 ^ 51 ≤ _; exact herr.2.2.2) (by decide)
    (by simp only [Int.natCast_mul]; omega) (by simp only [Int.natCast_mul]; omega)).weaken
    (by decide) (by decide)

private theorem log32_ge_two (x : F32) (hx : x.isfinite = true) (hxs : x.signbit = false)
    (hx2 : 2 * (x.toRat.2 : Int) ≤ x.toRat.1) :
    ∃ y, log_32 x = .ok y ∧ y.isfinite = true ∧ y.signbit = false ∧
      y.toRat.1 ≤ 128 * (y.toRat.2 : Int) := by
  have hdx := Int.natCast_pos.mpr (finite_den_pos x hx)
  have hxn := UnitValue.finite_not_nan x hx
  have hxb_ge : 0x40000000 ≤ x.toBits := by
    have hcp : (FP.lit .f32 0x3fffffff).isfinite = true ∧ (FP.lit .f32 0x3fffffff).signbit = false ∧
        (FP.lit .f32 0x3fffffff).toBits + 1 = (FP.ofInt .f32 2).toBits ∧
        (FP.lit .f32 0x3fffffff).toRat = (16777215, 8388608) := by decide
    have hgt : (FP.lit .f32 0x3fffffff).toRat.1 * (x.toRat.2 : Int) <
        x.toRat.1 * ((FP.lit .f32 0x3fffffff).toRat.2 : Int) := by
      rw [hcp.2.2.2]; dsimp only; omega
    have hb := nonneg_bits_ge_const .f32 (by decide) x (FP.ofInt .f32 2) (FP.lit .f32 0x3fffffff)
      hx hxs hcp.1 hcp.2.1 hcp.2.2.1 hgt
    simpa only [show (FP.ofInt .f32 2).toBits = 0x40000000 by decide] using hb
  have hxb_lt : x.toBits < 0x7f800000 := by
    have hlt := FloatOrdering.nonnegative_bits x hxs
    change x.toBits < 2147483648 at hlt
    change (x.toBits / 8388608 % 256 != 255) = true at hx
    have hne : x.toBits / 8388608 % 256 ≠ 255 := by simpa using hx
    omega
  have hgt0 : FP.lt (FP.zero .f32) x = true :=
    (FloatOrdering.nonnegative_lt_iff (FP.zero .f32) x (by decide) hxn (by decide) hxs).mpr
      (by change 0 < x.toBits; omega)
  have hne_inf : FP.eq x (FP.inf .f32) = false := by
    cases h : FP.eq x (FP.inf .f32)
    · rfl
    · have hbits : x.toBits = (FP.inf .f32).toBits := by
        unfold FP.eq Fl.eq at h
        have hnz : x.iszero = false := by
          cases hz : x.iszero
          · rfl
          · have := (finite_zero_iff x hx).mp hz; omega
        simp [hxn, show (FP.inf .f32).isnan = false by decide, hnz] at h
        exact h
      have hinfb : (FP.inf .f32).toBits = 0x7f800000 := by decide
      omega
  have hnot_lt_hi : FP.lt x ((logConst lit32) 0x3f88415b) = false := by
    cases h : FP.lt x ((logConst lit32) 0x3f88415b)
    · rfl
    · have hlt := (FloatOrdering.nonnegative_lt_iff x ((logConst lit32) 0x3f88415b) hxn (by decide) hxs (by decide)).mp h
      have hcb : ((logConst lit32) 0x3f88415b).toBits = 0x3f88415b := by decide
      omega
  have hm0_bounds : 128 ≤ x.toBits / 2 ^ 23 % 256 ∧ x.toBits / 2 ^ 23 % 256 ≤ 254 := by omega
  have hm0_ne0 : (x.toBits / 2 ^ 23 % 256 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  let m : Int := ((x.toBits / 2 ^ 23 % 256 : Nat) : Int) - 127
  have hm_bounds : 1 ≤ m ∧ m ≤ 127 := by dsimp only [m]; omega
  let frac := x.toBits % 2 ^ 23
  have hfr : frac < 2 ^ 23 := Nat.mod_lt _ (by decide)
  let y : F32 := FP.lit .f32 (frac + 0x3f800000)
  have hy_rat := norm32_toRat frac hfr
  have hy_band : InBand 1000 2000 1000 y := by
    refine ⟨hy_rat.1, ?_, ?_⟩
    · rw [hy_rat.2.2]; dsimp only; omega
    · rw [hy_rat.2.2]; dsimp only; omega
  let shift : F32 := FP.lit .f32 0x47800000
  let bigF := FP.sub (FP.add y shift) shift
  let q := Fl.roundQuotient (8388608 + frac) 65536
  have hF := bigF32_props frac hfr
  have hF_band : InBand 1000 2000 1000 bigF :=
    bigF_inBand bigF q hF.1 hF.2.2.1 hF.2.2.2.2.1 hF.2.2.2.2.2.1
  have hf_band : InBand (-10) 10 1000 (FP.sub y bigF) :=
    (sub_y_bigF32_inBand y bigF hy_rat.1 hF.1 hF.2.2.2.2.2.2.2).weaken (by decide) (by decide)
  have hmf := ofInt_small_exact .f32 (by decide) m (by omega) (by omega)
  have hproc := logProc1_32_pos_bounds y (FP.ofInt .f32 m) bigF (FP.sub y bigF) m q
    hy_band hmf (by omega) (by omega) hF_band hF.2.2.2.1 hF.2.2.2.2.1 hF.2.2.2.2.2.1
    hf_band (Or.inl hm_bounds.1)
  refine ⟨_, ?_, hproc.1, hproc.2.1, ?_⟩
  · unfold log_32 logImpl32
    simp only [hgt0, ite_true, hne_inf, Bool.false_eq_true, ite_false, hnot_lt_hi, Bool.and_false, hm0_ne0]
    rfl
  · have h1 := hproc.2.2
    have h2 := Int.mul_le_mul_of_nonneg_right (by omega : m + 1 ≤ 128)
      (Int.natCast_nonneg (logProc1_32 y (FP.ofInt .f32 m) bigF (FP.sub y bigF) .e).toRat.2)
    omega

private theorem log64_ge_two (x : F64) (hx : x.isfinite = true) (hxs : x.signbit = false)
    (hx2 : 2 * (x.toRat.2 : Int) ≤ x.toRat.1) :
    ∃ y, log_64 x = .ok y ∧ y.isfinite = true ∧ y.signbit = false ∧
      y.toRat.1 ≤ 1024 * (y.toRat.2 : Int) := by
  have hdx := Int.natCast_pos.mpr (finite_den_pos x hx)
  have hxn := UnitValue.finite_not_nan x hx
  have hxb_ge : 0x4000000000000000 ≤ x.toBits := by
    have hcp : (FP.lit .f64 0x3fffffffffffffff).isfinite = true ∧ (FP.lit .f64 0x3fffffffffffffff).signbit = false ∧
        (FP.lit .f64 0x3fffffffffffffff).toBits + 1 = (FP.ofInt .f64 2).toBits ∧
        (FP.lit .f64 0x3fffffffffffffff).toRat = (9007199254740991, 4503599627370496) := by decide
    have hgt : (FP.lit .f64 0x3fffffffffffffff).toRat.1 * (x.toRat.2 : Int) <
        x.toRat.1 * ((FP.lit .f64 0x3fffffffffffffff).toRat.2 : Int) := by
      rw [hcp.2.2.2]; dsimp only; omega
    have hb := nonneg_bits_ge_const .f64 (by decide) x (FP.ofInt .f64 2) (FP.lit .f64 0x3fffffffffffffff)
      hx hxs hcp.1 hcp.2.1 hcp.2.2.1 hgt
    simpa only [show (FP.ofInt .f64 2).toBits = 0x4000000000000000 by decide] using hb
  have hxb_lt : x.toBits < 0x7ff0000000000000 := by
    have hlt := FloatOrdering.nonnegative_bits x hxs
    change x.toBits < 9223372036854775808 at hlt
    change (x.toBits / 4503599627370496 % 2048 != 2047) = true at hx
    have hne : x.toBits / 4503599627370496 % 2048 ≠ 2047 := by simpa using hx
    omega
  have hgt0 : FP.lt (FP.zero .f64) x = true :=
    (FloatOrdering.nonnegative_lt_iff (FP.zero .f64) x (by decide) hxn (by decide) hxs).mpr
      (by change 0 < x.toBits; omega)
  have hne_inf : FP.eq x (FP.inf .f64) = false := by
    cases h : FP.eq x (FP.inf .f64)
    · rfl
    · have hbits : x.toBits = (FP.inf .f64).toBits := by
        unfold FP.eq Fl.eq at h
        have hnz : x.iszero = false := by
          cases hz : x.iszero
          · rfl
          · have := (finite_zero_iff x hx).mp hz; omega
        simp [hxn, show (FP.inf .f64).isnan = false by decide, hnz] at h
        exact h
      have hinfb : (FP.inf .f64).toBits = 0x7ff0000000000000 := by decide
      omega
  have hnot_lt_hi : FP.lt x (FP.lit .f64 0x3ff1082b577d34ee) = false := by
    cases h : FP.lt x (FP.lit .f64 0x3ff1082b577d34ee)
    · rfl
    · have hlt := (FloatOrdering.nonnegative_lt_iff x (FP.lit .f64 0x3ff1082b577d34ee) hxn (by decide) hxs (by decide)).mp h
      have hcb : (FP.lit .f64 0x3ff1082b577d34ee).toBits = 0x3ff1082b577d34ee := by decide
      omega
  have hm0_bounds : 1024 ≤ x.toBits / 2 ^ 52 % 2048 ∧ x.toBits / 2 ^ 52 % 2048 ≤ 2046 := by omega
  have hm0_ne0 : (x.toBits / 2 ^ 52 % 2048 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  let m : Int := ((x.toBits / 2 ^ 52 % 2048 : Nat) : Int) - 1023
  have hm_bounds : 1 ≤ m ∧ m ≤ 1023 := by dsimp only [m]; omega
  let frac := x.toBits % 2 ^ 52
  have hfr : frac < 2 ^ 52 := Nat.mod_lt _ (by decide)
  let y : F64 := FP.lit .f64 (frac + 0x3ff0000000000000)
  have hy_rat := norm64_toRat frac hfr
  have hy_band : InBand 1000 2000 1000 y := by
    refine ⟨hy_rat.1, ?_, ?_⟩
    · rw [hy_rat.2.2]; dsimp only; omega
    · rw [hy_rat.2.2]; dsimp only; omega
  let shift : F64 := FP.lit .f64 0x42c0000000000000
  let bigF := FP.sub (FP.add y shift) shift
  let q := Fl.roundQuotient (4503599627370496 + frac) 35184372088832
  have hF := bigF64_props frac hfr
  have hF_band : InBand 1000 2000 1000 bigF :=
    bigF_inBand bigF q hF.1 hF.2.2.1 hF.2.2.2.2.1 hF.2.2.2.2.2.1
  have hf_band : InBand (-10) 10 1000 (FP.sub y bigF) :=
    (sub_y_bigF64_inBand y bigF hy_rat.1 hF.1 hF.2.2.2.2.2.2.2).weaken (by decide) (by decide)
  have hmf := ofInt_small_exact .f64 (by decide) m (by omega) (by omega)
  have hproc := logProc1_64_pos_bounds y (FP.ofInt .f64 m) bigF (FP.sub y bigF) m q
    hy_band hmf (by omega) (by omega) hF_band hF.2.2.2.1 hF.2.2.2.2.1 hF.2.2.2.2.2.1
    hf_band (Or.inl hm_bounds.1)
  refine ⟨logProc1_64 y (FP.ofInt .f64 m) bigF (FP.sub y bigF) .e, ?_, hproc.1, hproc.2.1,
    Int.le_trans hproc.2.2 (Int.mul_le_mul_of_nonneg_right (by omega : m + 1 ≤ 1024) (Int.natCast_nonneg _))⟩
  · unfold log_64 logImpl64
    unfoldLog lit64
    simp only [hgt0, ite_true, hne_inf, Bool.false_eq_true, ite_false, hnot_lt_hi, Bool.and_false, hm0_ne0]
    rfl

private theorem mod_ge_of_div_1023 (a : Nat) (hlo : 0x3ff1000000000000 ≤ a) (hd : a / 2 ^ 52 = 1023) :
    136 * 35184372088832 ≤ 4503599627370496 + a % 2 ^ 52 := by
  have hdm := Nat.div_add_mod a (2 ^ 52)
  rw [hd] at hdm; omega

private theorem log1p32_nonneg_le_eight (x : F32) (hx : x.isfinite = true) (hxs : x.signbit = false)
    (hx8 : x.toRat.1 ≤ 8 * (x.toRat.2 : Int)) :
    ∃ y, log1p32 x = .ok y ∧ y.isfinite = true ∧ y.signbit = false ∧
      y.toRat.1 ≤ 5 * (y.toRat.2 : Int) := by
  have hdx := Int.natCast_pos.mpr (finite_den_pos x hx)
  have hxn := UnitValue.finite_not_nan x hx
  have hx_nn := (finite_numerator_sign x hx).1 hxs
  have hgt_m1 : FP.lt ((logConst lit32) 0xbf800000) x = true := by
    unfold FP.lt Fl.lt
    simp [show ((logConst lit32) 0xbf800000).isnan = false by decide, hxn,
      show ((logConst lit32) 0xbf800000).iszero = false by decide,
      show ((logConst lit32) 0xbf800000).signbit = true by decide, hxs]
  have hne_inf : FP.eq x (FP.inf .f32) = false := by
    cases h : FP.eq x (FP.inf .f32)
    · rfl
    · have hlt := FloatOrdering.nonnegative_bits x hxs
      change (x.toBits / 8388608 % 256 != 255) = true at hx
      have hne_e : x.toBits / 8388608 % 256 ≠ 255 := by simpa using hx
      have hxb_lt : x.toBits < 0x7f800000 := by change x.toBits < 2147483648 at hlt; omega
      unfold FP.eq Fl.eq at h
      simp [hxn, show (FP.inf .f32).isnan = false by decide,
        show (FP.inf .f32).iszero = false by decide] at h
      have hinfb : (FP.inf .f32).toBits = 0x7f800000 := by decide
      omega
  unfold log1p32
  simp only [hgt_m1, ite_true, hne_inf, Bool.false_eq_true, ite_false]
  by_cases htiny : (FP.lt (FP.neg ((logConst lit32) 0x33800000)) x && FP.lt x ((logConst lit32) 0x33800000)) = true
  · simp only [htiny, ite_true]
    have hlt_t := (Bool.and_eq_true _ _).mp htiny |>.2
    have htb := (FloatOrdering.nonnegative_lt_iff x ((logConst lit32) 0x33800000) hxn (by decide) hxs (by decide)).mp hlt_t
    have hr := nonneg_rat_le_of_bits_le .f32 x ((logConst lit32) 0x33800000) hx hxs (by decide) (by decide) (Nat.le_of_lt htb)
    have hcr : ((logConst lit32) 0x33800000).toRat = (8388608, 140737488355328) := by decide
    rw [hcr] at hr; dsimp only at hr
    exact ⟨x, rfl, hx, hxs, by omega⟩
  · simp only [Bool.eq_false_iff.mpr htiny, Bool.false_eq_true, ite_false]
    by_cases hmid : (FP.lt ((logConst lit32) 0xbd782a03) x && FP.lt x ((logConst lit32) 0x3d8415ac)) = true
    · simp only [hmid, ite_true]
      have hlt_m := (Bool.and_eq_true _ _).mp hmid |>.2
      have hmb := (FloatOrdering.nonnegative_lt_iff x ((logConst lit32) 0x3d8415ac) hxn (by decide) hxs (by decide)).mp hlt_m
      have hr := nonneg_rat_le_of_bits_le .f32 x ((logConst lit32) 0x3d8415ac) hx hxs (by decide) (by decide) (Nat.le_of_lt hmb)
      have hcr : ((logConst lit32) 0x3d8415ac).toRat = (8656300, 134217728) := by decide
      rw [hcr] at hr; dsimp only at hr
      have hp := logProc2_32_pos_bounds x hx hxs (by omega)
      exact ⟨_, rfl, hp.1, hp.2.1, by omega⟩
    · simp only [Bool.eq_false_iff.mpr hmid, Bool.false_eq_true, ite_false]
      have hgt_lo : FP.lt ((logConst lit32) 0xbd782a03) x = true := by
        unfold FP.lt Fl.lt
        simp [show ((logConst lit32) 0xbd782a03).isnan = false by decide, hxn,
          show ((logConst lit32) 0xbd782a03).iszero = false by decide,
          show ((logConst lit32) 0xbd782a03).signbit = true by decide, hxs]
      have hnot_lt_hi : FP.lt x ((logConst lit32) 0x3d8415ac) = false := by
        cases h : FP.lt x ((logConst lit32) 0x3d8415ac)
        · rfl
        · exact absurd (by simp [hgt_lo, h]) hmid
      have hx_bits_ge : 0x3d8415ac ≤ x.toBits := by
        refine Classical.byContradiction (fun hlt => ?_)
        have hlt_f := (FloatOrdering.nonnegative_lt_iff x ((logConst lit32) 0x3d8415ac) hxn (by decide) hxs (by decide)).mpr
          (by change x.toBits < 0x3d8415ac; omega)
        change Fl.lt x ((logConst lit32) 0x3d8415ac) = false at hnot_lt_hi
        rw [hlt_f] at hnot_lt_hi; exact bool_true_ne_false hnot_lt_hi
      have hx_rat_ge : 8656300 * (x.toRat.2 : Int) ≤ x.toRat.1 * 134217728 := by
        have hr := nonneg_rat_ge_of_bits_ge .f32 x ((logConst lit32) 0x3d8415ac) hx hxs (by decide) (by decide) hx_bits_ge
        have hcr : ((logConst lit32) 0x3d8415ac).toRat = (8656300, 134217728) := by decide
        rw [hcr] at hr; exact hr
      let z := FP.add (FP.ofInt .f32 1) x
      have h1_band : InBand 1000 1000 1000 (FP.ofInt .f32 1) := by decide
      have hx_band : InBand 64 8000 1000 x := ⟨hx, by omega, by omega⟩
      have hz_band := inBand_add .f32 (by decide) 1000 1000 64 8000 1000 4 (FP.ofInt .f32 1) x
        h1_band hx_band (by decide) (by decide) (by decide) (by decide) (by decide)
      have hzs : z.signbit = false := hz_band.signbit_false (by decide) (by decide)
      have hz_ge : 1063 * (z.toRat.2 : Int) ≤ 1000 * z.toRat.1 := hz_band.2.1
      have hz_le : 1000 * z.toRat.1 ≤ 9001 * (z.toRat.2 : Int) := hz_band.2.2
      have hdz := Int.natCast_pos.mpr (finite_den_pos z hz_band.1)
      have hzb_ge : 0x3f880000 ≤ z.toBits := by
        have hcp : (FP.lit .f32 0x3f87ffff).isfinite = true ∧ (FP.lit .f32 0x3f87ffff).signbit = false ∧
            (FP.lit .f32 0x3f87ffff).toBits + 1 = (FP.lit .f32 0x3f880000).toBits ∧
            (FP.lit .f32 0x3f87ffff).toRat = (8912895, 8388608) := by decide
        have hgt : (FP.lit .f32 0x3f87ffff).toRat.1 * (z.toRat.2 : Int) <
            z.toRat.1 * ((FP.lit .f32 0x3f87ffff).toRat.2 : Int) := by
          rw [hcp.2.2.2]; dsimp only; omega
        have hb := nonneg_bits_ge_const .f32 (by decide) z (FP.lit .f32 0x3f880000) (FP.lit .f32 0x3f87ffff)
          hz_band.1 hzs hcp.1 hcp.2.1 hcp.2.2.1 hgt
        simpa only [show (FP.lit .f32 0x3f880000).toBits = 0x3f880000 by decide] using hb
      have hzb_le : z.toBits < 0x41800000 := by
        refine Classical.byContradiction (fun hge => ?_)
        have hr := nonneg_rat_ge_of_bits_ge .f32 z (FP.lit .f32 0x41800000) hz_band.1 hzs (by decide) (by decide) (by change 0x41800000 ≤ z.toBits; omega)
        have hcr : (FP.lit .f32 0x41800000).toRat = (8388608, 524288) := by decide
        rw [hcr] at hr; dsimp only at hr; omega
      let zu := z.toBits
      let e := zu / 2 ^ 23 % 256
      have he_bounds : 127 ≤ e ∧ e ≤ 130 := by dsimp only [e, zu]; omega
      let m : Int := (e : Int) - 127
      have hm_bounds : 0 ≤ m ∧ m ≤ 3 := by dsimp only [m]; omega
      have hmask : Nat.land zu 0xff800000 = e * 2 ^ 23 := by
        have h1 := land_high_bits32 zu (by dsimp only [zu]; omega)
        have h2 : zu / 2 ^ 23 = e := by dsimp only [e, zu]; omega
        rw [h1, h2]
      let s : F32 := FP.lit .f32 ((0x7f000000 + 2 ^ 32 - Nat.land zu 0xff800000) % 2 ^ 32)
      have hs_band : InBand (-1000) 1000 1000 s := by
        dsimp only [s]; rw [hmask]
        rcases (by omega : e = 127 ∨ e = 128 ∨ e = 129 ∨ e = 130) with he | he | he | he <;>
          (rw [he]; decide)
      -- Bound `c = if m > 0 then 1 - (z - x) else x - (z - 1)` within `[-1/1000, 1/1000]`!
      have h1r : (FP.ofInt .f32 1).isfinite = true ∧ (FP.ofInt .f32 1).toRat = (8388608, 8388608) := by decide
      have hz_err : Int.natAbs (z.toRat.1 * (x.toRat.2 : Int) - (x.toRat.1 + (x.toRat.2 : Int)) * (z.toRat.2 : Int)) * 2 ^ 22 ≤
          x.toRat.2 * z.toRat.2 * 2 ^ 4 := by
        have hcap : ((FP.ofInt .f32 1).toRat.1 * (x.toRat.2 : Int) + x.toRat.1 * ((FP.ofInt .f32 1).toRat.2 : Int)).natAbs <
            (FP.ofInt .f32 1).toRat.2 * x.toRat.2 * 2 ^ 4 := by
          rw [h1r.2]; dsimp only; omega
        have herr := fp_add_err .f32 (by decide) (FP.ofInt .f32 1) x 4 h1r.1 hx (by decide) hcap
        have h4 := herr.2.2.2
        rw [h1r.2] at h4; dsimp only at h4
        change Int.natAbs (z.toRat.1 * ((8388608 * x.toRat.2 : Nat) : Int) -
          (8388608 * (x.toRat.2 : Int) + x.toRat.1 * 8388608) * (z.toRat.2 : Int)) * 2 ^ 22 ≤
          8388608 * x.toRat.2 * z.toRat.2 * 2 ^ 4 at h4
        have hfac2 : z.toRat.1 * ((8388608 * x.toRat.2 : Nat) : Int) -
            (8388608 * (x.toRat.2 : Int) + x.toRat.1 * 8388608) * (z.toRat.2 : Int) =
            (8388608 : Int) * (z.toRat.1 * (x.toRat.2 : Int) - (x.toRat.1 + (x.toRat.2 : Int)) * (z.toRat.2 : Int)) := by
          simp only [Int.natCast_mul, natCast_8388608, natCast_4503599627370496, Int.mul_sub, Int.add_mul, Int.mul_add]
          have ha : z.toRat.1 * (8388608 * (x.toRat.2 : Int)) = 8388608 * (z.toRat.1 * (x.toRat.2 : Int)) := by ac_rfl
          have hb : 8388608 * (x.toRat.2 : Int) * (z.toRat.2 : Int) + x.toRat.1 * 8388608 * (z.toRat.2 : Int) =
              8388608 * (x.toRat.1 * (z.toRat.2 : Int)) + 8388608 * ((x.toRat.2 : Int) * (z.toRat.2 : Int)) := by
            rw [Int.add_comm]; congr 1 <;> ac_rfl
          rw [ha, hb]
        rw [hfac2, Int.natAbs_mul, show (8388608 : Int).natAbs = 8388608 by decide] at h4
        have h5 : 8388608 * (Int.natAbs (z.toRat.1 * (x.toRat.2 : Int) -
            (x.toRat.1 + (x.toRat.2 : Int)) * (z.toRat.2 : Int)) * 2 ^ 22) ≤
            8388608 * (x.toRat.2 * z.toRat.2 * 2 ^ 4) := by
          calc
            _ = 8388608 * Int.natAbs (z.toRat.1 * (x.toRat.2 : Int) -
                (x.toRat.1 + (x.toRat.2 : Int)) * (z.toRat.2 : Int)) * 2 ^ 22 := by ac_rfl
            _ ≤ 8388608 * x.toRat.2 * z.toRat.2 * 2 ^ 4 := h4
            _ = _ := by ac_rfl
        exact Nat.le_of_mul_le_mul_left h5 (by decide)
      let c := if m > 0 then FP.sub (FP.ofInt .f32 1) (FP.sub z x)
               else FP.sub x (FP.sub z (FP.ofInt .f32 1))
      have hc_band : InBand (-1) 1 1000 c := by
        dsimp only [c]
        have hz_errI := Int.ofNat_le.mpr hz_err
        simp only [Int.natCast_mul, natCast_2p4, natCast_2p22, natCast_2p51] at hz_errI
        have hcomm_xz : (x.toRat.2 : Int) * (z.toRat.2 : Int) = (z.toRat.2 : Int) * (x.toRat.2 : Int) := Int.mul_comm _ _
        by_cases hm_gt : m > 0
        · simp only [hm_gt, ite_true]
          -- `z - x` is in `[9998/10000, 10002/10000]`
          have hzx_cap : (z.toRat.1 * (x.toRat.2 : Int) - x.toRat.1 * (z.toRat.2 : Int)).natAbs <
              z.toRat.2 * x.toRat.2 * 2 ^ 2 := by
            have h1 : (z.toRat.1 * (x.toRat.2 : Int) - x.toRat.1 * (z.toRat.2 : Int)) =
                (z.toRat.1 * (x.toRat.2 : Int) - (x.toRat.1 + (x.toRat.2 : Int)) * (z.toRat.2 : Int)) +
                (x.toRat.2 : Int) * (z.toRat.2 : Int) := by rw [Int.add_mul]; omega
            have h2 : ((z.toRat.1 * (x.toRat.2 : Int) - x.toRat.1 * (z.toRat.2 : Int)).natAbs : Int) <
                ((z.toRat.2 * x.toRat.2 * 4 : Nat) : Int) := by
              have hpos := Int.mul_pos hdx hdz
              simp only [Int.natCast_mul, natCast_ofNat_int]; rw [h1]; omega
            exact Int.ofNat_lt.mp h2
          have hzx_err := fp_sub_err .f32 (by decide) z x 2 hz_band.1 hx (by decide) hzx_cap
          have hzx_b : InBand 9998 10002 10000 (FP.sub z x) := by
            have hd_pos := Nat.mul_pos (finite_den_pos z hz_band.1) (finite_den_pos x hx)
            have h1 : z.toRat.1 * (x.toRat.2 : Int) - x.toRat.1 * (z.toRat.2 : Int) =
                (z.toRat.1 * (x.toRat.2 : Int) - (x.toRat.1 + (x.toRat.2 : Int)) * (z.toRat.2 : Int)) +
                (x.toRat.2 : Int) * (z.toRat.2 : Int) := by rw [Int.add_mul]; omega
            exact (inBand_from_err _ _ 10000 2 9999 10001 (FP.sub z x) hzx_err.1 hd_pos (by decide)
              (by change _ * 2 ^ 22 ≤ _; exact hzx_err.2.2.2) (by decide)
              (by simp only [Int.natCast_mul]; rw [h1]; omega)
              (by simp only [Int.natCast_mul]; rw [h1]; omega)).weaken (by decide) (by decide)
          have h1_b10 : InBand 10000 10000 10000 (FP.ofInt .f32 1) := by decide
          have hc10 := inBand_sub .f32 (by decide) 10000 10000 9998 10002 10000 1 (FP.ofInt .f32 1) (FP.sub z x)
            h1_b10 hzx_b (by decide) (by decide) (by decide) (by decide) (by decide)
          exact ⟨hc10.1, by have := hc10.2.1; omega, by have := hc10.2.2; omega⟩
        · simp only [hm_gt, ite_false]
          -- `z - 1` is within `2^-18` of `x`
          have hz1_cap : (z.toRat.1 * ((FP.ofInt .f32 1).toRat.2 : Int) -
              (FP.ofInt .f32 1).toRat.1 * (z.toRat.2 : Int)).natAbs <
              z.toRat.2 * (FP.ofInt .f32 1).toRat.2 * 2 ^ 4 := by
            rw [h1r.2]; dsimp only; omega
          have hz1_err := fp_sub_err .f32 (by decide) z (FP.ofInt .f32 1) 4 hz_band.1 h1r.1 (by decide) hz1_cap
          have hz1_diff : Int.natAbs ((FP.sub z (FP.ofInt .f32 1)).toRat.1 * (z.toRat.2 : Int) -
              (z.toRat.1 - (z.toRat.2 : Int)) * ((FP.sub z (FP.ofInt .f32 1)).toRat.2 : Int)) * 2 ^ 22 ≤
              z.toRat.2 * (FP.sub z (FP.ofInt .f32 1)).toRat.2 * 2 ^ 4 := by
            have h4 := hz1_err.2.2.2
            rw [h1r.2] at h4; dsimp only at h4
            change Int.natAbs ((FP.sub z (FP.ofInt .f32 1)).toRat.1 * ((z.toRat.2 * 8388608 : Nat) : Int) -
              (z.toRat.1 * 8388608 - 8388608 * (z.toRat.2 : Int)) * ((FP.sub z (FP.ofInt .f32 1)).toRat.2 : Int)) * 2 ^ 22 ≤
              z.toRat.2 * 8388608 * (FP.sub z (FP.ofInt .f32 1)).toRat.2 * 2 ^ 4 at h4
            have hfac : (FP.sub z (FP.ofInt .f32 1)).toRat.1 * ((z.toRat.2 * 8388608 : Nat) : Int) -
                (z.toRat.1 * 8388608 - 8388608 * (z.toRat.2 : Int)) * ((FP.sub z (FP.ofInt .f32 1)).toRat.2 : Int) =
                (8388608 : Int) * ((FP.sub z (FP.ofInt .f32 1)).toRat.1 * (z.toRat.2 : Int) -
                (z.toRat.1 - (z.toRat.2 : Int)) * ((FP.sub z (FP.ofInt .f32 1)).toRat.2 : Int)) := by
              simp only [Int.natCast_mul, natCast_8388608, natCast_4503599627370496, Int.mul_sub, Int.sub_mul]
              congr 1
              · ac_rfl
              · congr 1 <;> ac_rfl
            rw [hfac, Int.natAbs_mul, show (8388608 : Int).natAbs = 8388608 by decide] at h4
            have h5 : 8388608 * (Int.natAbs ((FP.sub z (FP.ofInt .f32 1)).toRat.1 * (z.toRat.2 : Int) -
                (z.toRat.1 - (z.toRat.2 : Int)) * ((FP.sub z (FP.ofInt .f32 1)).toRat.2 : Int)) * 2 ^ 22) ≤
                8388608 * (z.toRat.2 * (FP.sub z (FP.ofInt .f32 1)).toRat.2 * 2 ^ 4) := by
              calc
                _ = 8388608 * Int.natAbs ((FP.sub z (FP.ofInt .f32 1)).toRat.1 * (z.toRat.2 : Int) -
                    (z.toRat.1 - (z.toRat.2 : Int)) * ((FP.sub z (FP.ofInt .f32 1)).toRat.2 : Int)) * 2 ^ 22 := by ac_rfl
                _ ≤ z.toRat.2 * 8388608 * (FP.sub z (FP.ofInt .f32 1)).toRat.2 * 2 ^ 4 := h4
                _ = _ := by ac_rfl
            exact Nat.le_of_mul_le_mul_left h5 (by decide)
          let z1 := FP.sub z (FP.ofInt .f32 1)
          have hdz1 := finite_den_pos z1 hz1_err.1
          -- Combine `|z1 - (z - 1)| ≤ 2^-18` and `|z - (1 + x)| ≤ 2^-18` -> `|x - z1| ≤ 2^-17`
          have hx_z1 : Int.natAbs (x.toRat.1 * (z1.toRat.2 : Int) - z1.toRat.1 * (x.toRat.2 : Int)) * 2 ^ 21 ≤
              x.toRat.2 * z1.toRat.2 * 2 ^ 4 := by
            have hz1I := Int.ofNat_le.mpr hz1_diff
            simp only [Int.natCast_mul, natCast_2p4, natCast_2p22, natCast_2p51] at hz1I
            have hident : (x.toRat.1 * (z1.toRat.2 : Int) - z1.toRat.1 * (x.toRat.2 : Int)) * (z.toRat.2 : Int) =
                -((z1.toRat.1 * (z.toRat.2 : Int) - (z.toRat.1 - (z.toRat.2 : Int)) * (z1.toRat.2 : Int)) * (x.toRat.2 : Int)) -
                (z.toRat.1 * (x.toRat.2 : Int) - (x.toRat.1 + (x.toRat.2 : Int)) * (z.toRat.2 : Int)) * (z1.toRat.2 : Int) := by
              simp only [Int.sub_mul, Int.add_mul, Int.neg_sub]
              have hA : x.toRat.1 * (z1.toRat.2 : Int) * (z.toRat.2 : Int) = x.toRat.1 * (z.toRat.2 : Int) * (z1.toRat.2 : Int) := by ac_rfl
              have hB : z1.toRat.1 * (x.toRat.2 : Int) * (z.toRat.2 : Int) = z1.toRat.1 * (z.toRat.2 : Int) * (x.toRat.2 : Int) := by ac_rfl
              have hC : z.toRat.1 * (z1.toRat.2 : Int) * (x.toRat.2 : Int) = z.toRat.1 * (x.toRat.2 : Int) * (z1.toRat.2 : Int) := by ac_rfl
              have hD : (z.toRat.2 : Int) * (z1.toRat.2 : Int) * (x.toRat.2 : Int) = (x.toRat.2 : Int) * (z.toRat.2 : Int) * (z1.toRat.2 : Int) := by ac_rfl
              omega
            have h1 := Int.mul_le_mul_of_nonneg_right hz1I (Int.natCast_nonneg x.toRat.2)
            have h2 := Int.mul_le_mul_of_nonneg_right hz_errI (Int.natCast_nonneg z1.toRat.2)
            have htri : (Int.natAbs (x.toRat.1 * (z1.toRat.2 : Int) - z1.toRat.1 * (x.toRat.2 : Int)) : Int) * 2 ^ 21 * (z.toRat.2 : Int) ≤
                ((x.toRat.2 * z1.toRat.2 * 2 ^ 4 : Nat) : Int) * (z.toRat.2 : Int) := by
              have hlhs : (Int.natAbs (x.toRat.1 * (z1.toRat.2 : Int) - z1.toRat.1 * (x.toRat.2 : Int)) : Int) * (z.toRat.2 : Int) =
                  (Int.natAbs ((x.toRat.1 * (z1.toRat.2 : Int) - z1.toRat.1 * (x.toRat.2 : Int)) * (z.toRat.2 : Int)) : Int) := by
                rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]
              have hstep : (Int.natAbs ((x.toRat.1 * (z1.toRat.2 : Int) - z1.toRat.1 * (x.toRat.2 : Int)) * (z.toRat.2 : Int)) : Int) * 2 ^ 21 ≤
                  ((x.toRat.2 * z1.toRat.2 * 2 ^ 4 : Nat) : Int) * (z.toRat.2 : Int) := by
                have hA : (z.toRat.2 : Int) * (z1.toRat.2 : Int) * 16 * (x.toRat.2 : Int) =
                    (x.toRat.2 : Int) * (z1.toRat.2 : Int) * 16 * (z.toRat.2 : Int) := by ac_rfl
                have hB : (x.toRat.2 : Int) * (z.toRat.2 : Int) * 16 * (z1.toRat.2 : Int) =
                    (x.toRat.2 : Int) * (z1.toRat.2 : Int) * 16 * (z.toRat.2 : Int) := by ac_rfl
                simp only [Int.natCast_mul, natCast_2p4, natCast_2p22, natCast_2p51, natCast_2p21, natCast_2p50] at h1 h2 ⊢
                rw [hA] at h1; rw [hB] at h2
                -- bound by triangle inequality
                have hle1 : Int.natAbs (z1.toRat.1 * (z.toRat.2 : Int) - (z.toRat.1 - (z.toRat.2 : Int)) * (z1.toRat.2 : Int)) * (x.toRat.2 : Int) * 4194304 ≤
                    (x.toRat.2 : Int) * (z1.toRat.2 : Int) * 16 * (z.toRat.2 : Int) := by
                  have : (Int.natAbs (z1.toRat.1 * (z.toRat.2 : Int) - (z.toRat.1 - (z.toRat.2 : Int)) * (z1.toRat.2 : Int)) : Int) * (x.toRat.2 : Int) * 4194304 =
                      (Int.natAbs (z1.toRat.1 * (z.toRat.2 : Int) - (z.toRat.1 - (z.toRat.2 : Int)) * (z1.toRat.2 : Int)) : Int) * 4194304 * (x.toRat.2 : Int) := by ac_rfl
                  rw [this]; exact h1
                have hle2 : Int.natAbs (z.toRat.1 * (x.toRat.2 : Int) - (x.toRat.1 + (x.toRat.2 : Int)) * (z.toRat.2 : Int)) * (z1.toRat.2 : Int) * 4194304 ≤
                    (x.toRat.2 : Int) * (z1.toRat.2 : Int) * 16 * (z.toRat.2 : Int) := by
                  have : (Int.natAbs (z.toRat.1 * (x.toRat.2 : Int) - (x.toRat.1 + (x.toRat.2 : Int)) * (z.toRat.2 : Int)) : Int) * (z1.toRat.2 : Int) * 4194304 =
                      (Int.natAbs (z.toRat.1 * (x.toRat.2 : Int) - (x.toRat.1 + (x.toRat.2 : Int)) * (z.toRat.2 : Int)) : Int) * 4194304 * (z1.toRat.2 : Int) := by ac_rfl
                  rw [this]; exact h2
                have hT1 : ((z1.toRat.1 * (z.toRat.2 : Int) - (z.toRat.1 - (z.toRat.2 : Int)) * (z1.toRat.2 : Int)) * (x.toRat.2 : Int)).natAbs =
                    Int.natAbs (z1.toRat.1 * (z.toRat.2 : Int) - (z.toRat.1 - (z.toRat.2 : Int)) * (z1.toRat.2 : Int)) * x.toRat.2 := by
                  rw [Int.natAbs_mul, Int.natAbs_natCast]
                have hT2 : ((z.toRat.1 * (x.toRat.2 : Int) - (x.toRat.1 + (x.toRat.2 : Int)) * (z.toRat.2 : Int)) * (z1.toRat.2 : Int)).natAbs =
                    Int.natAbs (z.toRat.1 * (x.toRat.2 : Int) - (x.toRat.1 + (x.toRat.2 : Int)) * (z.toRat.2 : Int)) * z1.toRat.2 := by
                  rw [Int.natAbs_mul, Int.natAbs_natCast]
                rw [hident]
                have htri0 := Int.natAbs_add_le
                  (-((z1.toRat.1 * (z.toRat.2 : Int) - (z.toRat.1 - (z.toRat.2 : Int)) * (z1.toRat.2 : Int)) * (x.toRat.2 : Int)))
                  (-((z.toRat.1 * (x.toRat.2 : Int) - (x.toRat.1 + (x.toRat.2 : Int)) * (z.toRat.2 : Int)) * (z1.toRat.2 : Int)))
                rw [Int.natAbs_neg, Int.natAbs_neg, hT1, hT2] at htri0
                have htriI := Int.ofNat_le.mpr htri0
                simp only [Int.natCast_add, Int.natCast_mul] at htriI
                change _ * 2097152 ≤ _
                rw [Int.sub_eq_add_neg]; omega
              calc
                (Int.natAbs (x.toRat.1 * (z1.toRat.2 : Int) - z1.toRat.1 * (x.toRat.2 : Int)) : Int) * 2 ^ 21 * (z.toRat.2 : Int) =
                    ((Int.natAbs (x.toRat.1 * (z1.toRat.2 : Int) - z1.toRat.1 * (x.toRat.2 : Int)) : Int) * (z.toRat.2 : Int)) * 2 ^ 21 := by ac_rfl
                _ = (Int.natAbs ((x.toRat.1 * (z1.toRat.2 : Int) - z1.toRat.1 * (x.toRat.2 : Int)) * (z.toRat.2 : Int)) : Int) * 2 ^ 21 := by rw [hlhs]
                _ ≤ ((x.toRat.2 * z1.toRat.2 * 2 ^ 4 : Nat) : Int) * (z.toRat.2 : Int) := hstep
            have hcancel := Int.le_of_mul_le_mul_right htri hdz
            exact Int.ofNat_le.mp (by rw [Int.natCast_mul, Int.natCast_pow]; exact hcancel)
          have hc_cap : (x.toRat.1 * (z1.toRat.2 : Int) - z1.toRat.1 * (x.toRat.2 : Int)).natAbs <
              x.toRat.2 * z1.toRat.2 * 2 ^ 1 := by
            have hpos := Nat.mul_pos (finite_den_pos x hx) hdz1; omega
          have hc_err := fp_sub_err .f32 (by decide) x z1 1 hx hz1_err.1 (by decide) hc_cap
          have hx_z1I := Int.ofNat_le.mpr hx_z1
          simp only [Int.natCast_mul, natCast_2p4, natCast_2p21, natCast_2p50] at hx_z1I
          have hc10 := inBand_from_err _ _ 10000 1 (-1) 1 (FP.sub x z1) hc_err.1
            (Nat.mul_pos (finite_den_pos x hx) hdz1) (by decide)
            (by change _ * 2 ^ 22 ≤ _; exact hc_err.2.2.2) (by decide)
            (by simp only [Int.natCast_mul]; omega)
            (by simp only [Int.natCast_mul]; omega)
          dsimp only [z1] at hc10
          have hc_lo : (-2 : Int) * ((FP.sub x (FP.sub z (FP.ofInt .f32 1))).toRat.2 : Int) ≤
              10000 * (FP.sub x (FP.sub z (FP.ofInt .f32 1))).toRat.1 := hc10.2.1
          have hc_hi : 10000 * (FP.sub x (FP.sub z (FP.ofInt .f32 1))).toRat.1 ≤
              2 * ((FP.sub x (FP.sub z (FP.ofInt .f32 1))).toRat.2 : Int) := hc10.2.2
          exact ⟨hc10.1, by omega, by omega⟩
      let frac := zu % 2 ^ 23
      have hfr : frac < 2 ^ 23 := Nat.mod_lt _ (by decide)
      let y : F32 := FP.lit .f32 (frac + 0x3f800000)
      have hy_rat := norm32_toRat frac hfr
      have hy_band : InBand 1000 2000 1000 y := by
        refine ⟨hy_rat.1, ?_, ?_⟩
        · rw [hy_rat.2.2]; dsimp only; omega
        · rw [hy_rat.2.2]; dsimp only; omega
      let shift : F32 := FP.lit .f32 0x47800000
      let bigF := FP.sub (FP.add y shift) shift
      let q := Fl.roundQuotient (8388608 + frac) 65536
      have hF := bigF32_props frac hfr
      have hF_band : InBand 1000 2000 1000 bigF :=
        bigF_inBand bigF q hF.1 hF.2.2.1 hF.2.2.2.2.1 hF.2.2.2.2.2.1
      have hyF_band : InBand (-5) 5 1000 (FP.sub y bigF) :=
        sub_y_bigF32_inBand y bigF hy_rat.1 hF.1 hF.2.2.2.2.2.2.2
      have hsc_band := (inBand_mul_sym .f32 (by decide) 1000 1 1 1000 2 s c hs_band hc_band
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).weaken
        (lo' := -2) (hi' := 2) (by decide) (by decide)
      have hf_band : InBand (-10) 10 1000 (FP.add (FP.sub y bigF) (FP.mul s c)) :=
        (inBand_add .f32 (by decide) (-5) 5 (-2) 2 1000 2 (FP.sub y bigF) (FP.mul s c)
          hyF_band hsc_band (by decide) (by decide) (by decide) (by decide) (by decide)).weaken
          (by decide) (by decide)
      have hmf := ofInt_small_exact .f32 (by decide) m (by omega) (by omega)
      have hpos : 1 ≤ m ∨ 136 ≤ q := by
        by_cases hm1 : 1 ≤ m
        · exact Or.inl hm1
        · right
          have he127 : e = 127 := by omega
          have hzu_lo : 0x3f880000 ≤ zu := hzb_ge
          have hzu_hi : zu < 0x41800000 := hzb_le
          have hdiv : zu / 2 ^ 23 = 127 := by dsimp only [e] at he127; omega
          have hdm := Nat.div_add_mod zu (2 ^ 23)
          have hfr_ge : 8 * 65536 ≤ frac := by dsimp only [frac]; rw [hdiv] at hdm; omega
          exact hF.2.2.2.2.2.2.1 (by omega)
      have hproc := logProc1_32_pos_bounds y (FP.ofInt .f32 m) bigF (FP.add (FP.sub y bigF) (FP.mul s c)) m q
        hy_band hmf (by omega) (by omega) hF_band hF.2.2.2.1 hF.2.2.2.2.1 hF.2.2.2.2.2.1
        hf_band hpos
      refine ⟨logProc1_32 y (FP.ofInt .f32 m) bigF (FP.add (FP.sub y bigF) (FP.mul s c)) .e,
        rfl, hproc.1, hproc.2.1,
        Int.le_trans hproc.2.2 (Int.mul_le_mul_of_nonneg_right (by omega : m + 1 ≤ 5) (Int.natCast_nonneg _))⟩

private theorem log1p64_nonneg_le_eight (x : F64) (hx : x.isfinite = true) (hxs : x.signbit = false)
    (hx8 : x.toRat.1 ≤ 8 * (x.toRat.2 : Int)) :
    ∃ y, log1p64 x = .ok y ∧ y.isfinite = true ∧ y.signbit = false ∧
      y.toRat.1 ≤ 5 * (y.toRat.2 : Int) := by
  have hdx := Int.natCast_pos.mpr (finite_den_pos x hx)
  have hxn := UnitValue.finite_not_nan x hx
  have hx_nn := (finite_numerator_sign x hx).1 hxs
  have hgt_m1 : FP.lt ((logConst lit64) 0xbff0000000000000) x = true := by
    unfold FP.lt Fl.lt
    simp [show ((logConst lit64) 0xbff0000000000000).isnan = false by decide, hxn,
      show ((logConst lit64) 0xbff0000000000000).iszero = false by decide,
      show ((logConst lit64) 0xbff0000000000000).signbit = true by decide, hxs]
  have hne_inf : FP.eq x (FP.inf .f64) = false := by
    cases h : FP.eq x (FP.inf .f64)
    · rfl
    · have hlt := FloatOrdering.nonnegative_bits x hxs
      change (x.toBits / 4503599627370496 % 2048 != 2047) = true at hx
      have hne_e : x.toBits / 4503599627370496 % 2048 ≠ 2047 := by simpa using hx
      have hxb_lt : x.toBits < 0x7ff0000000000000 := by change x.toBits < 9223372036854775808 at hlt; omega
      unfold FP.eq Fl.eq at h
      simp [hxn, show (FP.inf .f64).isnan = false by decide,
        show (FP.inf .f64).iszero = false by decide] at h
      have hinfb : (FP.inf .f64).toBits = 0x7ff0000000000000 := by decide
      omega
  unfold log1p64
  simp only [hgt_m1, ite_true, hne_inf, Bool.false_eq_true, ite_false]
  by_cases htiny : (FP.lt ((logConst lit64) 0xbca0000000000000) x && FP.lt x ((logConst lit64) 0x3ca0000000000000)) = true
  · simp only [htiny, ite_true]
    have hlt_t := (Bool.and_eq_true _ _).mp htiny |>.2
    have htb := (FloatOrdering.nonnegative_lt_iff x ((logConst lit64) 0x3ca0000000000000) hxn (by decide) hxs (by decide)).mp hlt_t
    have hr := nonneg_rat_le_of_bits_le .f64 x ((logConst lit64) 0x3ca0000000000000) hx hxs (by decide) (by decide) (Nat.le_of_lt htb)
    have hcr : ((logConst lit64) 0x3ca0000000000000).toRat = (4503599627370496, 40564819207303340847894502572032) := by decide
    rw [hcr] at hr; dsimp only at hr
    exact ⟨x, rfl, hx, hxs, by omega⟩
  · simp only [Bool.eq_false_iff.mpr htiny, Bool.false_eq_true, ite_false]
    have hgt_tlo : FP.lt ((logConst lit64) 0xbca0000000000000) x = true := by
      unfold FP.lt Fl.lt
      simp [show ((logConst lit64) 0xbca0000000000000).isnan = false by decide, hxn,
        show ((logConst lit64) 0xbca0000000000000).iszero = false by decide,
        show ((logConst lit64) 0xbca0000000000000).signbit = true by decide, hxs]
    have hnot_lt_thi : FP.lt x ((logConst lit64) 0x3ca0000000000000) = false := by
      cases h : FP.lt x ((logConst lit64) 0x3ca0000000000000)
      · rfl
      · exact absurd (by simp [hgt_tlo, h]) htiny
    have hx_ge_t : 0x3ca0000000000000 ≤ x.toBits := by
      refine Classical.byContradiction (fun hlt => ?_)
      have hlt_f := (FloatOrdering.nonnegative_lt_iff x ((logConst lit64) 0x3ca0000000000000) hxn (by decide) hxs (by decide)).mpr
        (by change x.toBits < 0x3ca0000000000000; omega)
      change Fl.lt x ((logConst lit64) 0x3ca0000000000000) = false at hnot_lt_thi
      rw [hlt_f] at hnot_lt_thi; exact bool_true_ne_false hnot_lt_thi
    have hx_lo_53 : (x.toRat.2 : Int) ≤ x.toRat.1 * 2 ^ 53 := by
      have hr := nonneg_rat_ge_of_bits_ge .f64 x ((logConst lit64) 0x3ca0000000000000) hx hxs (by decide) (by decide) hx_ge_t
      have hcr : ((logConst lit64) 0x3ca0000000000000).toRat = (4503599627370496, 40564819207303340847894502572032) := by decide
      rw [hcr] at hr; dsimp only at hr; omega
    by_cases hmid : (FP.lt ((logConst lit64) 0xbfaf0540438fd5c4) x && FP.lt x ((logConst lit64) 0x3fb082b577d34ed8)) = true
    · simp only [hmid, ite_true]
      have hlt_m := (Bool.and_eq_true _ _).mp hmid |>.2
      have hmb := (FloatOrdering.nonnegative_lt_iff x ((logConst lit64) 0x3fb082b577d34ed8) hxn (by decide) hxs (by decide)).mp hlt_m
      have hr := nonneg_rat_le_of_bits_le .f64 x ((logConst lit64) 0x3fb082b577d34ed8) hx hxs (by decide) (by decide) (Nat.le_of_lt hmb)
      have hcr : ((logConst lit64) 0x3fb082b577d34ed8).toRat = (4647315538398936, 72057594037927936) := by decide
      rw [hcr] at hr; dsimp only at hr
      have hp := logProc2_64_pos_bounds x hx hxs hx_lo_53 (by omega)
      exact ⟨_, rfl, hp.1, hp.2.1, by omega⟩
    · simp only [Bool.eq_false_iff.mpr hmid, Bool.false_eq_true, ite_false]
      have hgt_lo : FP.lt ((logConst lit64) 0xbfaf0540438fd5c4) x = true := by
        unfold FP.lt Fl.lt
        simp [show ((logConst lit64) 0xbfaf0540438fd5c4).isnan = false by decide, hxn,
          show ((logConst lit64) 0xbfaf0540438fd5c4).iszero = false by decide,
          show ((logConst lit64) 0xbfaf0540438fd5c4).signbit = true by decide, hxs]
      have hnot_lt_hi : FP.lt x ((logConst lit64) 0x3fb082b577d34ed8) = false := by
        cases h : FP.lt x ((logConst lit64) 0x3fb082b577d34ed8)
        · rfl
        · exact absurd (by simp [hgt_lo, h]) hmid
      have hx_bits_ge : 0x3fb082b577d34ed8 ≤ x.toBits := by
        refine Classical.byContradiction (fun hlt => ?_)
        have hlt_f := (FloatOrdering.nonnegative_lt_iff x ((logConst lit64) 0x3fb082b577d34ed8) hxn (by decide) hxs (by decide)).mpr
          (by change x.toBits < 0x3fb082b577d34ed8; omega)
        change Fl.lt x ((logConst lit64) 0x3fb082b577d34ed8) = false at hnot_lt_hi
        rw [hlt_f] at hnot_lt_hi; exact bool_true_ne_false hnot_lt_hi
      have hx_rat_ge : 4647315538398936 * (x.toRat.2 : Int) ≤ x.toRat.1 * 72057594037927936 := by
        have hr := nonneg_rat_ge_of_bits_ge .f64 x ((logConst lit64) 0x3fb082b577d34ed8) hx hxs (by decide) (by decide) hx_bits_ge
        have hcr : ((logConst lit64) 0x3fb082b577d34ed8).toRat = (4647315538398936, 72057594037927936) := by decide
        rw [hcr] at hr; exact hr
      let z := FP.add (FP.ofInt .f64 1) x
      have h1_band : InBand 1000 1000 1000 (FP.ofInt .f64 1) := by decide
      have hx_band : InBand 64 8000 1000 x := ⟨hx, by omega, by omega⟩
      have hz_band := inBand_add .f64 (by decide) 1000 1000 64 8000 1000 4 (FP.ofInt .f64 1) x
        h1_band hx_band (by decide) (by decide) (by decide) (by decide) (by decide)
      have hzs : z.signbit = false := hz_band.signbit_false (by decide) (by decide)
      have hz_ge : 1063 * (z.toRat.2 : Int) ≤ 1000 * z.toRat.1 := hz_band.2.1
      have hz_le : 1000 * z.toRat.1 ≤ 9001 * (z.toRat.2 : Int) := hz_band.2.2
      have hdz := Int.natCast_pos.mpr (finite_den_pos z hz_band.1)
      have hzb_ge : 0x3ff1000000000000 ≤ z.toBits := by
        have hcp : (FP.lit .f64 0x3ff0ffffffffffff).isfinite = true ∧ (FP.lit .f64 0x3ff0ffffffffffff).signbit = false ∧
            (FP.lit .f64 0x3ff0ffffffffffff).toBits + 1 = (FP.lit .f64 0x3ff1000000000000).toBits ∧
            (FP.lit .f64 0x3ff0ffffffffffff).toRat = (4785074604081151, 4503599627370496) := by decide
        have hgt : (FP.lit .f64 0x3ff0ffffffffffff).toRat.1 * (z.toRat.2 : Int) <
            z.toRat.1 * ((FP.lit .f64 0x3ff0ffffffffffff).toRat.2 : Int) := by
          rw [hcp.2.2.2]; dsimp only; omega
        have hb := nonneg_bits_ge_const .f64 (by decide) z (FP.lit .f64 0x3ff1000000000000) (FP.lit .f64 0x3ff0ffffffffffff)
          hz_band.1 hzs hcp.1 hcp.2.1 hcp.2.2.1 hgt
        simpa only [show (FP.lit .f64 0x3ff1000000000000).toBits = 0x3ff1000000000000 by decide] using hb
      have hzb_le : z.toBits < 0x4030000000000000 := by
        refine Classical.byContradiction (fun hge => ?_)
        have hr := nonneg_rat_ge_of_bits_ge .f64 z (FP.lit .f64 0x4030000000000000) hz_band.1 hzs (by decide) (by decide) (by change 0x4030000000000000 ≤ z.toBits; omega)
        have hcr : (FP.lit .f64 0x4030000000000000).toRat = (4503599627370496, 281474976710656) := by decide
        rw [hcr] at hr; dsimp only at hr; omega
      let zu := z.toBits
      let e := zu / 2 ^ 52 % 2048
      have he_bounds : 1023 ≤ e ∧ e ≤ 1026 := by dsimp only [e, zu]; omega
      let m : Int := (e : Int) - 1023
      have hm_bounds : 0 ≤ m ∧ m ≤ 3 := by dsimp only [m]; omega
      have hmask : Nat.land zu 0xfff0000000000000 = e * 2 ^ 52 := by
        have h1 := land_high_bits64 zu (by dsimp only [zu]; omega)
        have h2 : zu / 2 ^ 52 = e := by dsimp only [e, zu]; omega
        rw [h1, h2]
      let s : F64 := FP.lit .f64 ((0x7fe0000000000000 + 2 ^ 64 - Nat.land zu 0xfff0000000000000) % 2 ^ 64)
      have hs_band : InBand (-1000) 1000 1000 s := by
        dsimp only [s]; rw [hmask]
        rcases (by omega : e = 1023 ∨ e = 1024 ∨ e = 1025 ∨ e = 1026) with he | he | he | he <;>
          (rw [he]; decide)
      have h1r : (FP.ofInt .f64 1).isfinite = true ∧ (FP.ofInt .f64 1).toRat = (4503599627370496, 4503599627370496) := by decide
      have hz_err : Int.natAbs (z.toRat.1 * (x.toRat.2 : Int) - (x.toRat.1 + (x.toRat.2 : Int)) * (z.toRat.2 : Int)) * 2 ^ 51 ≤
          x.toRat.2 * z.toRat.2 * 2 ^ 4 := by
        have hcap : ((FP.ofInt .f64 1).toRat.1 * (x.toRat.2 : Int) + x.toRat.1 * ((FP.ofInt .f64 1).toRat.2 : Int)).natAbs <
            (FP.ofInt .f64 1).toRat.2 * x.toRat.2 * 2 ^ 4 := by
          rw [h1r.2]; dsimp only; omega
        have herr := fp_add_err .f64 (by decide) (FP.ofInt .f64 1) x 4 h1r.1 hx (by decide) hcap
        have h4 := herr.2.2.2
        rw [h1r.2] at h4; dsimp only at h4
        change Int.natAbs (z.toRat.1 * ((4503599627370496 * x.toRat.2 : Nat) : Int) -
          (4503599627370496 * (x.toRat.2 : Int) + x.toRat.1 * 4503599627370496) * (z.toRat.2 : Int)) * 2 ^ 51 ≤
          4503599627370496 * x.toRat.2 * z.toRat.2 * 2 ^ 4 at h4
        have hfac2 : z.toRat.1 * ((4503599627370496 * x.toRat.2 : Nat) : Int) -
            (4503599627370496 * (x.toRat.2 : Int) + x.toRat.1 * 4503599627370496) * (z.toRat.2 : Int) =
            (4503599627370496 : Int) * (z.toRat.1 * (x.toRat.2 : Int) - (x.toRat.1 + (x.toRat.2 : Int)) * (z.toRat.2 : Int)) := by
          simp only [Int.natCast_mul, natCast_8388608, natCast_4503599627370496, Int.mul_sub, Int.add_mul, Int.mul_add]
          have ha : z.toRat.1 * (4503599627370496 * (x.toRat.2 : Int)) = 4503599627370496 * (z.toRat.1 * (x.toRat.2 : Int)) := by ac_rfl
          have hb : 4503599627370496 * (x.toRat.2 : Int) * (z.toRat.2 : Int) + x.toRat.1 * 4503599627370496 * (z.toRat.2 : Int) =
              4503599627370496 * (x.toRat.1 * (z.toRat.2 : Int)) + 4503599627370496 * ((x.toRat.2 : Int) * (z.toRat.2 : Int)) := by
            rw [Int.add_comm]; congr 1 <;> ac_rfl
          rw [ha, hb]
        rw [hfac2, Int.natAbs_mul, show (4503599627370496 : Int).natAbs = 4503599627370496 by decide] at h4
        have h5 : 4503599627370496 * (Int.natAbs (z.toRat.1 * (x.toRat.2 : Int) -
            (x.toRat.1 + (x.toRat.2 : Int)) * (z.toRat.2 : Int)) * 2 ^ 51) ≤
            4503599627370496 * (x.toRat.2 * z.toRat.2 * 2 ^ 4) := by
          calc
            _ = 4503599627370496 * Int.natAbs (z.toRat.1 * (x.toRat.2 : Int) -
                (x.toRat.1 + (x.toRat.2 : Int)) * (z.toRat.2 : Int)) * 2 ^ 51 := by ac_rfl
            _ ≤ 4503599627370496 * x.toRat.2 * z.toRat.2 * 2 ^ 4 := h4
            _ = _ := by ac_rfl
        exact Nat.le_of_mul_le_mul_left h5 (by decide)
      let c := if m > 0 then FP.sub (FP.ofInt .f64 1) (FP.sub z x)
               else FP.sub x (FP.sub z (FP.ofInt .f64 1))
      have hc_band : InBand (-1) 1 1000 c := by
        dsimp only [c]
        have hz_errI := Int.ofNat_le.mpr hz_err
        simp only [Int.natCast_mul, natCast_2p4, natCast_2p22, natCast_2p51] at hz_errI
        by_cases hm_gt : m > 0
        · simp only [hm_gt, ite_true]
          have hzx_cap : (z.toRat.1 * (x.toRat.2 : Int) - x.toRat.1 * (z.toRat.2 : Int)).natAbs <
              z.toRat.2 * x.toRat.2 * 2 ^ 2 := by
            have h1 : (z.toRat.1 * (x.toRat.2 : Int) - x.toRat.1 * (z.toRat.2 : Int)) =
                (z.toRat.1 * (x.toRat.2 : Int) - (x.toRat.1 + (x.toRat.2 : Int)) * (z.toRat.2 : Int)) +
                (x.toRat.2 : Int) * (z.toRat.2 : Int) := by rw [Int.add_mul]; omega
            have hcomm_xz : (x.toRat.2 : Int) * (z.toRat.2 : Int) = (z.toRat.2 : Int) * (x.toRat.2 : Int) := by ac_rfl
            have hpos := Int.mul_pos hdx hdz
            have h2 : ((z.toRat.1 * (x.toRat.2 : Int) - x.toRat.1 * (z.toRat.2 : Int)).natAbs : Int) <
                ((z.toRat.2 * x.toRat.2 * 4 : Nat) : Int) := by
              simp only [Int.natCast_mul, natCast_ofNat_int]; rw [h1]; omega
            exact Int.ofNat_lt.mp h2
          have hzx_err := fp_sub_err .f64 (by decide) z x 2 hz_band.1 hx (by decide) hzx_cap
          have hzx_b : InBand 9998 10002 10000 (FP.sub z x) := by
            have hd_pos := Nat.mul_pos (finite_den_pos z hz_band.1) (finite_den_pos x hx)
            have h1 : z.toRat.1 * (x.toRat.2 : Int) - x.toRat.1 * (z.toRat.2 : Int) =
                (z.toRat.1 * (x.toRat.2 : Int) - (x.toRat.1 + (x.toRat.2 : Int)) * (z.toRat.2 : Int)) +
                (x.toRat.2 : Int) * (z.toRat.2 : Int) := by rw [Int.add_mul]; omega
            have hcomm_xz : (x.toRat.2 : Int) * (z.toRat.2 : Int) = (z.toRat.2 : Int) * (x.toRat.2 : Int) := by ac_rfl
            exact (inBand_from_err _ _ 10000 2 9999 10001 (FP.sub z x) hzx_err.1 hd_pos (by decide)
              (by change _ * 2 ^ 51 ≤ _; exact hzx_err.2.2.2) (by decide)
              (by simp only [Int.natCast_mul]; rw [h1]; omega)
              (by simp only [Int.natCast_mul]; rw [h1]; omega)).weaken (by decide) (by decide)
          have h1_b10 : InBand 10000 10000 10000 (FP.ofInt .f64 1) := by decide
          have hc10 := inBand_sub .f64 (by decide) 10000 10000 9998 10002 10000 1 (FP.ofInt .f64 1) (FP.sub z x)
            h1_b10 hzx_b (by decide) (by decide) (by decide) (by decide) (by decide)
          exact ⟨hc10.1, by have := hc10.2.1; omega, by have := hc10.2.2; omega⟩
        · simp only [hm_gt, ite_false]
          have hz1_cap : (z.toRat.1 * ((FP.ofInt .f64 1).toRat.2 : Int) -
              (FP.ofInt .f64 1).toRat.1 * (z.toRat.2 : Int)).natAbs <
              z.toRat.2 * (FP.ofInt .f64 1).toRat.2 * 2 ^ 4 := by
            rw [h1r.2]; dsimp only; omega
          have hz1_err := fp_sub_err .f64 (by decide) z (FP.ofInt .f64 1) 4 hz_band.1 h1r.1 (by decide) hz1_cap
          have hz1_diff : Int.natAbs ((FP.sub z (FP.ofInt .f64 1)).toRat.1 * (z.toRat.2 : Int) -
              (z.toRat.1 - (z.toRat.2 : Int)) * ((FP.sub z (FP.ofInt .f64 1)).toRat.2 : Int)) * 2 ^ 51 ≤
              z.toRat.2 * (FP.sub z (FP.ofInt .f64 1)).toRat.2 * 2 ^ 4 := by
            have h4 := hz1_err.2.2.2
            rw [h1r.2] at h4; dsimp only at h4
            change Int.natAbs ((FP.sub z (FP.ofInt .f64 1)).toRat.1 * ((z.toRat.2 * 4503599627370496 : Nat) : Int) -
              (z.toRat.1 * 4503599627370496 - 4503599627370496 * (z.toRat.2 : Int)) * ((FP.sub z (FP.ofInt .f64 1)).toRat.2 : Int)) * 2 ^ 51 ≤
              z.toRat.2 * 4503599627370496 * (FP.sub z (FP.ofInt .f64 1)).toRat.2 * 2 ^ 4 at h4
            have hfac : (FP.sub z (FP.ofInt .f64 1)).toRat.1 * ((z.toRat.2 * 4503599627370496 : Nat) : Int) -
                (z.toRat.1 * 4503599627370496 - 4503599627370496 * (z.toRat.2 : Int)) * ((FP.sub z (FP.ofInt .f64 1)).toRat.2 : Int) =
                (4503599627370496 : Int) * ((FP.sub z (FP.ofInt .f64 1)).toRat.1 * (z.toRat.2 : Int) -
                (z.toRat.1 - (z.toRat.2 : Int)) * ((FP.sub z (FP.ofInt .f64 1)).toRat.2 : Int)) := by
              simp only [Int.natCast_mul, natCast_8388608, natCast_4503599627370496, Int.mul_sub, Int.sub_mul]
              congr 1
              · ac_rfl
              · congr 1 <;> ac_rfl
            rw [hfac, Int.natAbs_mul, show (4503599627370496 : Int).natAbs = 4503599627370496 by decide] at h4
            have h5 : 4503599627370496 * (Int.natAbs ((FP.sub z (FP.ofInt .f64 1)).toRat.1 * (z.toRat.2 : Int) -
                (z.toRat.1 - (z.toRat.2 : Int)) * ((FP.sub z (FP.ofInt .f64 1)).toRat.2 : Int)) * 2 ^ 51) ≤
                4503599627370496 * (z.toRat.2 * (FP.sub z (FP.ofInt .f64 1)).toRat.2 * 2 ^ 4) := by
              calc
                _ = 4503599627370496 * Int.natAbs ((FP.sub z (FP.ofInt .f64 1)).toRat.1 * (z.toRat.2 : Int) -
                    (z.toRat.1 - (z.toRat.2 : Int)) * ((FP.sub z (FP.ofInt .f64 1)).toRat.2 : Int)) * 2 ^ 51 := by ac_rfl
                _ ≤ z.toRat.2 * 4503599627370496 * (FP.sub z (FP.ofInt .f64 1)).toRat.2 * 2 ^ 4 := h4
                _ = _ := by ac_rfl
            exact Nat.le_of_mul_le_mul_left h5 (by decide)
          let z1 := FP.sub z (FP.ofInt .f64 1)
          have hdz1 := finite_den_pos z1 hz1_err.1
          have hx_z1 : Int.natAbs (x.toRat.1 * (z1.toRat.2 : Int) - z1.toRat.1 * (x.toRat.2 : Int)) * 2 ^ 50 ≤
              x.toRat.2 * z1.toRat.2 * 2 ^ 4 := by
            have hz1I := Int.ofNat_le.mpr hz1_diff
            simp only [Int.natCast_mul, natCast_2p4, natCast_2p22, natCast_2p51] at hz1I
            have hident : (x.toRat.1 * (z1.toRat.2 : Int) - z1.toRat.1 * (x.toRat.2 : Int)) * (z.toRat.2 : Int) =
                -((z1.toRat.1 * (z.toRat.2 : Int) - (z.toRat.1 - (z.toRat.2 : Int)) * (z1.toRat.2 : Int)) * (x.toRat.2 : Int)) -
                (z.toRat.1 * (x.toRat.2 : Int) - (x.toRat.1 + (x.toRat.2 : Int)) * (z.toRat.2 : Int)) * (z1.toRat.2 : Int) := by
              simp only [Int.sub_mul, Int.add_mul, Int.neg_sub]
              have hA : x.toRat.1 * (z1.toRat.2 : Int) * (z.toRat.2 : Int) = x.toRat.1 * (z.toRat.2 : Int) * (z1.toRat.2 : Int) := by ac_rfl
              have hB : z1.toRat.1 * (x.toRat.2 : Int) * (z.toRat.2 : Int) = z1.toRat.1 * (z.toRat.2 : Int) * (x.toRat.2 : Int) := by ac_rfl
              have hC : z.toRat.1 * (z1.toRat.2 : Int) * (x.toRat.2 : Int) = z.toRat.1 * (x.toRat.2 : Int) * (z1.toRat.2 : Int) := by ac_rfl
              have hD : (z.toRat.2 : Int) * (z1.toRat.2 : Int) * (x.toRat.2 : Int) = (x.toRat.2 : Int) * (z.toRat.2 : Int) * (z1.toRat.2 : Int) := by ac_rfl
              omega
            have h1 := Int.mul_le_mul_of_nonneg_right hz1I (Int.natCast_nonneg x.toRat.2)
            have h2 := Int.mul_le_mul_of_nonneg_right hz_errI (Int.natCast_nonneg z1.toRat.2)
            have htri : (Int.natAbs (x.toRat.1 * (z1.toRat.2 : Int) - z1.toRat.1 * (x.toRat.2 : Int)) : Int) * 2 ^ 50 * (z.toRat.2 : Int) ≤
                ((x.toRat.2 * z1.toRat.2 * 2 ^ 4 : Nat) : Int) * (z.toRat.2 : Int) := by
              have hlhs : (Int.natAbs (x.toRat.1 * (z1.toRat.2 : Int) - z1.toRat.1 * (x.toRat.2 : Int)) : Int) * (z.toRat.2 : Int) =
                  (Int.natAbs ((x.toRat.1 * (z1.toRat.2 : Int) - z1.toRat.1 * (x.toRat.2 : Int)) * (z.toRat.2 : Int)) : Int) := by
                rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]
              have hstep : (Int.natAbs ((x.toRat.1 * (z1.toRat.2 : Int) - z1.toRat.1 * (x.toRat.2 : Int)) * (z.toRat.2 : Int)) : Int) * 2 ^ 50 ≤
                  ((x.toRat.2 * z1.toRat.2 * 2 ^ 4 : Nat) : Int) * (z.toRat.2 : Int) := by
                have hA : (z.toRat.2 : Int) * (z1.toRat.2 : Int) * 16 * (x.toRat.2 : Int) =
                    (x.toRat.2 : Int) * (z1.toRat.2 : Int) * 16 * (z.toRat.2 : Int) := by ac_rfl
                have hB : (x.toRat.2 : Int) * (z.toRat.2 : Int) * 16 * (z1.toRat.2 : Int) =
                    (x.toRat.2 : Int) * (z1.toRat.2 : Int) * 16 * (z.toRat.2 : Int) := by ac_rfl
                simp only [Int.natCast_mul, natCast_2p4, natCast_2p22, natCast_2p51, natCast_2p21, natCast_2p50] at h1 h2 ⊢
                rw [hA] at h1; rw [hB] at h2
                have hle1 : Int.natAbs (z1.toRat.1 * (z.toRat.2 : Int) - (z.toRat.1 - (z.toRat.2 : Int)) * (z1.toRat.2 : Int)) * (x.toRat.2 : Int) * 2251799813685248 ≤
                    (x.toRat.2 : Int) * (z1.toRat.2 : Int) * 16 * (z.toRat.2 : Int) := by
                  have : (Int.natAbs (z1.toRat.1 * (z.toRat.2 : Int) - (z.toRat.1 - (z.toRat.2 : Int)) * (z1.toRat.2 : Int)) : Int) * (x.toRat.2 : Int) * 2251799813685248 =
                      (Int.natAbs (z1.toRat.1 * (z.toRat.2 : Int) - (z.toRat.1 - (z.toRat.2 : Int)) * (z1.toRat.2 : Int)) : Int) * 2251799813685248 * (x.toRat.2 : Int) := by ac_rfl
                  rw [this]; exact h1
                have hle2 : Int.natAbs (z.toRat.1 * (x.toRat.2 : Int) - (x.toRat.1 + (x.toRat.2 : Int)) * (z.toRat.2 : Int)) * (z1.toRat.2 : Int) * 2251799813685248 ≤
                    (x.toRat.2 : Int) * (z1.toRat.2 : Int) * 16 * (z.toRat.2 : Int) := by
                  have : (Int.natAbs (z.toRat.1 * (x.toRat.2 : Int) - (x.toRat.1 + (x.toRat.2 : Int)) * (z.toRat.2 : Int)) : Int) * (z1.toRat.2 : Int) * 2251799813685248 =
                      (Int.natAbs (z.toRat.1 * (x.toRat.2 : Int) - (x.toRat.1 + (x.toRat.2 : Int)) * (z.toRat.2 : Int)) : Int) * 2251799813685248 * (z1.toRat.2 : Int) := by ac_rfl
                  rw [this]; exact h2
                have hT1 : ((z1.toRat.1 * (z.toRat.2 : Int) - (z.toRat.1 - (z.toRat.2 : Int)) * (z1.toRat.2 : Int)) * (x.toRat.2 : Int)).natAbs =
                    Int.natAbs (z1.toRat.1 * (z.toRat.2 : Int) - (z.toRat.1 - (z.toRat.2 : Int)) * (z1.toRat.2 : Int)) * x.toRat.2 := by
                  rw [Int.natAbs_mul, Int.natAbs_natCast]
                have hT2 : ((z.toRat.1 * (x.toRat.2 : Int) - (x.toRat.1 + (x.toRat.2 : Int)) * (z.toRat.2 : Int)) * (z1.toRat.2 : Int)).natAbs =
                    Int.natAbs (z.toRat.1 * (x.toRat.2 : Int) - (x.toRat.1 + (x.toRat.2 : Int)) * (z.toRat.2 : Int)) * z1.toRat.2 := by
                  rw [Int.natAbs_mul, Int.natAbs_natCast]
                rw [hident]
                have htri0 := Int.natAbs_add_le
                  (-((z1.toRat.1 * (z.toRat.2 : Int) - (z.toRat.1 - (z.toRat.2 : Int)) * (z1.toRat.2 : Int)) * (x.toRat.2 : Int)))
                  (-((z.toRat.1 * (x.toRat.2 : Int) - (x.toRat.1 + (x.toRat.2 : Int)) * (z.toRat.2 : Int)) * (z1.toRat.2 : Int)))
                rw [Int.natAbs_neg, Int.natAbs_neg, hT1, hT2] at htri0
                have htriI := Int.ofNat_le.mpr htri0
                simp only [Int.natCast_add, Int.natCast_mul] at htriI
                change _ * 1125899906842624 ≤ _
                rw [Int.sub_eq_add_neg]; omega
              calc
                (Int.natAbs (x.toRat.1 * (z1.toRat.2 : Int) - z1.toRat.1 * (x.toRat.2 : Int)) : Int) * 2 ^ 50 * (z.toRat.2 : Int) =
                    ((Int.natAbs (x.toRat.1 * (z1.toRat.2 : Int) - z1.toRat.1 * (x.toRat.2 : Int)) : Int) * (z.toRat.2 : Int)) * 2 ^ 50 := by ac_rfl
                _ = (Int.natAbs ((x.toRat.1 * (z1.toRat.2 : Int) - z1.toRat.1 * (x.toRat.2 : Int)) * (z.toRat.2 : Int)) : Int) * 2 ^ 50 := by rw [hlhs]
                _ ≤ ((x.toRat.2 * z1.toRat.2 * 2 ^ 4 : Nat) : Int) * (z.toRat.2 : Int) := hstep
            have hcancel := Int.le_of_mul_le_mul_right htri hdz
            exact Int.ofNat_le.mp (by rw [Int.natCast_mul, Int.natCast_pow]; exact hcancel)
          have hc_cap : (x.toRat.1 * (z1.toRat.2 : Int) - z1.toRat.1 * (x.toRat.2 : Int)).natAbs <
              x.toRat.2 * z1.toRat.2 * 2 ^ 1 := by
            have hpos := Nat.mul_pos (finite_den_pos x hx) hdz1; omega
          have hc_err := fp_sub_err .f64 (by decide) x z1 1 hx hz1_err.1 (by decide) hc_cap
          have hx_z1I := Int.ofNat_le.mpr hx_z1
          simp only [Int.natCast_mul, natCast_2p4, natCast_2p21, natCast_2p50] at hx_z1I
          have hc10 := inBand_from_err _ _ 10000 1 (-1) 1 (FP.sub x z1) hc_err.1
            (Nat.mul_pos (finite_den_pos x hx) hdz1) (by decide)
            (by change _ * 2 ^ 51 ≤ _; exact hc_err.2.2.2) (by decide)
            (by simp only [Int.natCast_mul]; omega)
            (by simp only [Int.natCast_mul]; omega)
          dsimp only [z1] at hc10
          have hc_lo : (-2 : Int) * ((FP.sub x (FP.sub z (FP.ofInt .f64 1))).toRat.2 : Int) ≤
              10000 * (FP.sub x (FP.sub z (FP.ofInt .f64 1))).toRat.1 := hc10.2.1
          have hc_hi : 10000 * (FP.sub x (FP.sub z (FP.ofInt .f64 1))).toRat.1 ≤
              2 * ((FP.sub x (FP.sub z (FP.ofInt .f64 1))).toRat.2 : Int) := hc10.2.2
          exact ⟨hc10.1, by omega, by omega⟩
      let frac := zu % 2 ^ 52
      have hfr : frac < 2 ^ 52 := Nat.mod_lt _ (by decide)
      let y : F64 := FP.lit .f64 (frac + 0x3ff0000000000000)
      have hy_rat := norm64_toRat frac hfr
      have hy_band : InBand 1000 2000 1000 y := by
        refine ⟨hy_rat.1, ?_, ?_⟩
        · rw [hy_rat.2.2]; dsimp only; omega
        · rw [hy_rat.2.2]; dsimp only; omega
      let shift : F64 := FP.lit .f64 0x42c0000000000000
      let bigF := FP.sub (FP.add y shift) shift
      let q := Fl.roundQuotient (4503599627370496 + frac) 35184372088832
      have hF := bigF64_props frac hfr
      have hF_band : InBand 1000 2000 1000 bigF :=
        bigF_inBand bigF q hF.1 hF.2.2.1 hF.2.2.2.2.1 hF.2.2.2.2.2.1
      have hyF_band : InBand (-5) 5 1000 (FP.sub y bigF) :=
        sub_y_bigF64_inBand y bigF hy_rat.1 hF.1 hF.2.2.2.2.2.2.2
      have hcs_band := (inBand_mul_sym .f64 (by decide) 1 1000 1 1000 2 c s hc_band hs_band
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).weaken
        (lo' := -2) (hi' := 2) (by decide) (by decide)
      have hf_band : InBand (-10) 10 1000 (FP.add (FP.sub y bigF) (FP.mul c s)) :=
        (inBand_add .f64 (by decide) (-5) 5 (-2) 2 1000 2 (FP.sub y bigF) (FP.mul c s)
          hyF_band hcs_band (by decide) (by decide) (by decide) (by decide) (by decide)).weaken
          (by decide) (by decide)
      have hmf := ofInt_small_exact .f64 (by decide) m (by omega) (by omega)
      have hpos : 1 ≤ m ∨ 136 ≤ q := by
        by_cases hm1 : 1 ≤ m
        · exact Or.inl hm1
        · right
          have he1023 : e = 1023 := by omega
          have hdiv : zu / 2 ^ 52 = 1023 := by dsimp only [e] at he1023; omega
          exact hF.2.2.2.2.2.2.1 (mod_ge_of_div_1023 zu hzb_ge hdiv)
      have hproc := logProc1_64_pos_bounds y (FP.ofInt .f64 m) bigF (FP.add (FP.sub y bigF) (FP.mul c s)) m q
        hy_band hmf (by omega) (by omega) hF_band hF.2.2.2.1 hF.2.2.2.2.1 hF.2.2.2.2.2.1
        hf_band hpos
      refine ⟨logProc1_64 y (FP.ofInt .f64 m) bigF (FP.add (FP.sub y bigF) (FP.mul c s)) .e,
        rfl, hproc.1, hproc.2.1,
        Int.le_trans hproc.2.2 (Int.mul_le_mul_of_nonneg_right (by omega : m + 1 ≤ 5) (Int.natCast_nonneg _))⟩


/-! ## Interior inverse-hyperbolic theorems (`asinh`, `acosh`, `atanh`) -/

def inverseSourceLogCalls : HyperbolicCalls :=
  { log32 := JuliaLean.base.special.log.log_32, log64 := JuliaLean.base.special.log.log_64,
    log1p32 := JuliaLean.base.special.log.log1p32, log1p64 := JuliaLean.base.special.log.log1p64 }

private theorem sq_eq_natAbs_sq (a : Int) : a * a = (a.natAbs : Int) * (a.natAbs : Int) := by
  by_cases h : 0 ≤ a
  · rw [Int.natAbs_of_nonneg h]
  · have h1 : (a.natAbs : Int) = -a := by omega
    rw [h1, Int.neg_mul_neg]

private theorem asinh32_body_finite (x : F32) (hx : x.isfinite = true) :
    ∃ y, (hyperConst asinh32Body) inverseSourceLogCalls x = .ok y ∧
      y.isfinite = true ∧ y.signbit = x.signbit := by
  unfoldHyper asinh32Body
  have habs := abs_props .f32 (by decide) x hx
  have habs_n := UnitValue.finite_not_nan _ habs.1
  have habs_nn := (finite_numerator_sign _ habs.1).1 habs.2.1
  have hda := Int.natCast_pos.mpr (finite_den_pos _ habs.1)
  have hdx := Int.natCast_pos.mpr (finite_den_pos x hx)
  simp only [FP.isfinite, hx, Bool.not_true, Bool.false_eq_true, ite_false, Bind.bind, Except.bind, Pure.pure, Except.pure]
  by_cases hlt2 : FP.lt (FP.abs x) (FP.ofInt .f32 2) = true
  · simp only [hlt2, ite_true]
    by_cases htiny : FP.lt (FP.abs x) hSmallX32 = true
    · simp only [htiny, ite_true]
      exact ⟨x, rfl, hx, rfl⟩
    · simp only [Bool.eq_false_iff.mpr htiny, Bool.false_eq_true, ite_false]
      have hlt2b := (FloatOrdering.nonnegative_lt_iff (FP.abs x) (FP.ofInt .f32 2) habs_n (by decide) habs.2.1 (by decide)).mp hlt2
      have ha_le2 : (FP.abs x).toRat.1 ≤ 2 * ((FP.abs x).toRat.2 : Int) := by
        have hr := nonneg_rat_le_of_bits_le .f32 (FP.abs x) (FP.ofInt .f32 2) habs.1 habs.2.1 (by decide) (by decide) (Nat.le_of_lt hlt2b)
        have h2r : (FP.ofInt .f32 2).toRat = (8388608, 4194304) := by decide
        rw [h2r] at hr; dsimp only at hr; omega
      have hx_abs_le2 : (x.toRat.1.natAbs : Int) ≤ 2 * (x.toRat.2 : Int) := by
        rw [← habs.2.2.1, ← habs.2.2.2]; exact ha_le2
      have hsq_le4 : x.toRat.1 * x.toRat.1 ≤ 4 * ((x.toRat.2 * x.toRat.2 : Nat) : Int) := by
        rw [sq_eq_natAbs_sq, Int.natCast_mul]
        have h1 := Int.mul_le_mul hx_abs_le2 hx_abs_le2 (Int.natCast_nonneg _) (by omega)
        have h2 : 2 * (x.toRat.2 : Int) * (2 * (x.toRat.2 : Int)) = 4 * ((x.toRat.2 : Int) * (x.toRat.2 : Int)) := by
          rw [show (4 : Int) = 2 * 2 by decide]; ac_rfl
        omega
      let t := FP.mul x x
      have ht_cap : (x.toRat.1 * x.toRat.1).natAbs < x.toRat.2 * x.toRat.2 * 2 ^ 3 := by
        have hnn : 0 ≤ x.toRat.1 * x.toRat.1 := by rw [sq_eq_natAbs_sq]; exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        have h1 : ((x.toRat.1 * x.toRat.1).natAbs : Int) < ((x.toRat.2 * x.toRat.2 * 8 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg hnn, Int.natCast_mul, natCast_ofNat_int]
          have hpos := Int.mul_pos hdx hdx
          rw [Int.natCast_mul] at hsq_le4; omega
        exact Int.ofNat_lt.mp h1
      have ht_err := fp_mul_err .f32 (by decide) x x 3 hx hx (by decide) ht_cap
      have ht_s : t.signbit = false := (fp_mul_sign_exact .f32 (by decide) x x hx hx).trans (by cases x.signbit <;> rfl)
      have ht_band : InBand 0 4001 1000 t := by
        have hnn := (finite_numerator_sign t ht_err.1).1 ht_s
        have hdt := Int.natCast_pos.mpr (finite_den_pos t ht_err.1)
        have hpos := Nat.mul_pos (finite_den_pos x hx) (finite_den_pos x hx)
        have hb := inBand_from_err (x.toRat.1 * x.toRat.1) (x.toRat.2 * x.toRat.2) 1000 3 0 4000 t ht_err.1 hpos (by decide)
          (by dsimp only [t]; change _ * 2 ^ 22 ≤ _; exact ht_err.2.2.2) (by decide)
          (by have h0 : 0 ≤ x.toRat.1 * x.toRat.1 := by rw [sq_eq_natAbs_sq]; exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
              have := Int.natCast_nonneg (x.toRat.2 * x.toRat.2); omega)
          (by omega)
        exact ⟨ht_err.1, by omega, by have := hb.2.2; omega⟩
      have h1_band : InBand 1000 1000 1000 (FP.ofInt .f32 1) := by decide
      let u := FP.add (FP.ofInt .f32 1) t
      have hu_band := inBand_add .f32 (by decide) 1000 1000 0 4001 1000 4 (FP.ofInt .f32 1) t
        h1_band ht_band (by decide) (by decide) (by decide) (by decide) (by decide)
      have hu_s : u.signbit = false := hu_band.signbit_false (by decide) (by decide)
      have hu_lt16 : u.toRat.1 < ((2 ^ (2 * 2) : Nat) : Int) * (u.toRat.2 : Int) := by
        have hdu := Int.natCast_pos.mpr (finite_den_pos u hu_band.1)
        have hu_hi : 1000 * u.toRat.1 ≤ 5002 * (u.toRat.2 : Int) := hu_band.2.2
        change u.toRat.1 < 16 * (u.toRat.2 : Int); omega
      let s := FP.sqrtLlvm u
      have hs := sqrtLlvm_bounds .f32 (by decide) u hu_band.1 hu_s
      have hs_le4 : s.toRat.1 ≤ 4 * (s.toRat.2 : Int) := by
        have h := hs.2.2.2 2 (by decide) hu_lt16
        simpa only [show ((2 ^ 2 : Nat) : Int) = 4 by decide] using h
      have hs_band : InBand 0 4000 1000 s :=
        ⟨hs.1, by have := (finite_numerator_sign s hs.1).1 hs.2.1; omega, by omega⟩
      let d := FP.add (FP.ofInt .f32 1) s
      have hd_band := inBand_add .f32 (by decide) 1000 1000 0 4000 1000 4 (FP.ofInt .f32 1) s
        h1_band hs_band (by decide) (by decide) (by decide) (by decide) (by decide)
      have hd_pos : 0 < d.toRat.1 := by
        have hdd := Int.natCast_pos.mpr (finite_den_pos d hd_band.1)
        have hd_lo : 999 * (d.toRat.2 : Int) ≤ 1000 * d.toRat.1 := hd_band.2.1; omega
      let q := FP.div t d
      have hq_band : InBand 0 4500 1000 q := by
        have hdt := finite_den_pos t ht_err.1
        have hdd := finite_den_pos d hd_band.1
        have ht_nn := (finite_numerator_sign t ht_err.1).1 ht_s
        have hd_ge : 999 * (d.toRat.2 : Int) ≤ 1000 * d.toRat.1 := hd_band.2.1
        have ht_le : 1000 * t.toRat.1 ≤ 4001 * (t.toRat.2 : Int) := ht_band.2.2
        have hdAbs : (d.toRat.1.natAbs : Int) = d.toRat.1 := Int.natAbs_of_nonneg (Int.le_of_lt hd_pos)
        have hmul1 := Int.mul_le_mul_of_nonneg_right ht_le (Int.natCast_nonneg d.toRat.2)
        have hmul2 := Int.mul_le_mul_of_nonneg_left hd_ge (Int.natCast_nonneg t.toRat.2)
        have hratio : 999 * (t.toRat.1 * (d.toRat.2 : Int)) ≤ 4001 * ((t.toRat.2 * d.toRat.1.natAbs : Nat) : Int) := by
          rw [Int.natCast_mul, hdAbs]
          have hA : 999 * (1000 * t.toRat.1 * (d.toRat.2 : Int)) = 1000 * (999 * (t.toRat.1 * (d.toRat.2 : Int))) := by ac_rfl
          have hB : 4001 * ((t.toRat.2 : Int) * (1000 * d.toRat.1)) = 1000 * (4001 * ((t.toRat.2 : Int) * d.toRat.1)) := by ac_rfl
          have hC : 999 * (4001 * (t.toRat.2 : Int) * (d.toRat.2 : Int)) = 4001 * ((t.toRat.2 : Int) * (999 * (d.toRat.2 : Int))) := by ac_rfl
          have h1 := Int.mul_le_mul_of_nonneg_left hmul1 (by decide : (0 : Int) ≤ 999)
          have h2 := Int.mul_le_mul_of_nonneg_left hmul2 (by decide : (0 : Int) ≤ 4001)
          rw [hA, hC] at h1; rw [hB] at h2; omega
        have hcap : (t.toRat.1 * (d.toRat.2 : Int)).natAbs < t.toRat.2 * d.toRat.1.natAbs * 2 ^ 3 := by
          have hnn : 0 ≤ t.toRat.1 * (d.toRat.2 : Int) := Int.mul_nonneg ht_nn (Int.natCast_nonneg _)
          have hpos_d : 0 < ((t.toRat.2 * d.toRat.1.natAbs : Nat) : Int) := Int.natCast_pos.mpr (Nat.mul_pos hdt (by omega))
          have h1 : ((t.toRat.1 * (d.toRat.2 : Int)).natAbs : Int) < ((t.toRat.2 * d.toRat.1.natAbs * 8 : Nat) : Int) := by
            rw [Int.natAbs_of_nonneg hnn, Int.natCast_mul, natCast_ofNat_int]; omega
          exact Int.ofNat_lt.mp h1
        have herr := fp_div_pos_err .f32 (by decide) t d 3 ht_err.1 hd_band.1 hd_pos (by decide) hcap
        have hqs := herr.2.2.1 ht_nn ht_s
        have hqnn := (finite_numerator_sign q herr.1).1 hqs
        have hb := inBand_from_err (t.toRat.1 * (d.toRat.2 : Int)) (t.toRat.2 * d.toRat.1.natAbs) 1000 3 0 4499 q herr.1 (Nat.mul_pos hdt (by omega)) (by decide)
          (by dsimp only [q]; change _ * 2 ^ 22 ≤ _; exact herr.2.2.2) (by decide)
          (by have := Int.mul_nonneg ht_nn (Int.natCast_nonneg d.toRat.2)
              have := Int.natCast_nonneg (t.toRat.2 * d.toRat.1.natAbs); omega)
          (by omega)
        exact ⟨herr.1, by omega, by have := hb.2.2; omega⟩
      have habs_band : InBand 0 2000 1000 (FP.abs x) := ⟨habs.1, by omega, by omega⟩
      let arg := FP.add (FP.abs x) q
      have harg_band := inBand_add .f32 (by decide) 0 2000 0 4500 1000 4 (FP.abs x) q
        habs_band hq_band (by decide) (by decide) (by decide) (by decide) (by decide)
      have harg_s : arg.signbit = false := by
        have hnot := Bool.eq_false_iff.mpr htiny
        have hsm_bits : hSmallX32.toBits ≤ (FP.abs x).toBits := by
          refine Classical.byContradiction (fun hlt => ?_)
          have hlt_f := (FloatOrdering.nonnegative_lt_iff (FP.abs x) hSmallX32 habs_n (by decide) habs.2.1 (by decide)).mpr (by omega)
          change Fl.lt (FP.abs x) hSmallX32 = false at hnot
          rw [hlt_f] at hnot; exact bool_true_ne_false hnot
        have hr := nonneg_rat_ge_of_bits_ge .f32 (FP.abs x) hSmallX32 habs.1 habs.2.1 (by decide) (by decide) hsm_bits
        have hcr : hSmallX32.toRat = (8388608, 34359738368) := by decide
        rw [hcr] at hr; dsimp only at hr
        have hgt0 : 0 < (FP.abs x).toRat.1 := by omega
        have hq_nn : 0 ≤ q.toRat.1 := by have := hq_band.2.1; omega
        have hpos_sum : 0 < (FP.abs x).toRat.1 * (q.toRat.2 : Int) + q.toRat.1 * ((FP.abs x).toRat.2 : Int) :=
          Int.add_pos_of_pos_of_nonneg (Int.mul_pos hgt0 (Int.natCast_pos.mpr (finite_den_pos q hq_band.1)))
            (Int.mul_nonneg hq_nn (Int.natCast_nonneg _))
        have hcap_arg : ((FP.abs x).toRat.1 * (q.toRat.2 : Int) + q.toRat.1 * ((FP.abs x).toRat.2 : Int)).natAbs <
            (FP.abs x).toRat.2 * q.toRat.2 * 2 ^ 4 := by
          have habs_hi : 1000 * (FP.abs x).toRat.1 ≤ 2000 * ((FP.abs x).toRat.2 : Int) := habs_band.2.2
          have hq_hi : 1000 * q.toRat.1 ≤ 4500 * (q.toRat.2 : Int) := hq_band.2.2
          have h1 := Int.mul_le_mul_of_nonneg_right habs_hi (Int.natCast_nonneg q.toRat.2)
          have h2 := Int.mul_le_mul_of_nonneg_right hq_hi (Int.natCast_nonneg (FP.abs x).toRat.2)
          have hI : (((FP.abs x).toRat.1 * (q.toRat.2 : Int) + q.toRat.1 * ((FP.abs x).toRat.2 : Int)).natAbs : Int) <
              (((FP.abs x).toRat.2 * q.toRat.2 * 16 : Nat) : Int) := by
            rw [Int.natAbs_of_nonneg (Int.le_of_lt hpos_sum), Int.natCast_mul, Int.natCast_mul, natCast_ofNat_int]
            have hA : 2000 * ((FP.abs x).toRat.2 : Int) * (q.toRat.2 : Int) = 2000 * (((FP.abs x).toRat.2 : Int) * (q.toRat.2 : Int)) := by ac_rfl
            have hB : 4500 * (q.toRat.2 : Int) * ((FP.abs x).toRat.2 : Int) = 4500 * (((FP.abs x).toRat.2 : Int) * (q.toRat.2 : Int)) := by ac_rfl
            have hC : 1000 * (FP.abs x).toRat.1 * (q.toRat.2 : Int) = 1000 * ((FP.abs x).toRat.1 * (q.toRat.2 : Int)) := by ac_rfl
            have hD : 1000 * q.toRat.1 * ((FP.abs x).toRat.2 : Int) = 1000 * (q.toRat.1 * ((FP.abs x).toRat.2 : Int)) := by ac_rfl
            have hpos_p := Int.mul_pos hda (Int.natCast_pos.mpr (finite_den_pos q hq_band.1))
            rw [hA, hC] at h1; rw [hB, hD] at h2; omega
          exact Int.ofNat_lt.mp hI
        exact (fp_add_err .f32 (by decide) (FP.abs x) q 4 habs.1 hq_band.1 (by decide) hcap_arg).2.1 hpos_sum
      have harg_le8 : arg.toRat.1 ≤ 8 * (arg.toRat.2 : Int) := by
        have harg_hi : 1000 * arg.toRat.1 ≤ 6501 * (arg.toRat.2 : Int) := harg_band.2.2; omega
      obtain ⟨w, hw_eq, hw_fin, _, _⟩ := log1p32_nonneg_le_eight arg harg_band.1 harg_s harg_le8
      dsimp only [inverseSourceLogCalls]
      dsimp only [arg] at hw_eq
      rw [hw_eq]
      have hcs := copysign_props .f32 (by decide) w x hw_fin
      exact ⟨FP.copysign w x, rfl, hcs.1, hcs.2.1⟩
  · simp only [Bool.eq_false_iff.mpr hlt2, Bool.false_eq_true, ite_false]
    have ha_ge2 : 2 * ((FP.abs x).toRat.2 : Int) ≤ (FP.abs x).toRat.1 := by
      have h2b : (FP.ofInt .f32 2).toBits ≤ (FP.abs x).toBits := by
        refine Classical.byContradiction (fun hlt => ?_)
        have hlt_f := (FloatOrdering.nonnegative_lt_iff (FP.abs x) (FP.ofInt .f32 2) habs_n (by decide) habs.2.1 (by decide)).mpr (by omega)
        exact hlt2 hlt_f
      have hr := nonneg_rat_ge_of_bits_ge .f32 (FP.abs x) (FP.ofInt .f32 2) habs.1 habs.2.1 (by decide) (by decide) h2b
      have h2r : (FP.ofInt .f32 2).toRat = (8388608, 4194304) := by decide
      rw [h2r] at hr; dsimp only at hr; omega
    by_cases hlt28 : FP.lt (FP.abs x) (FP.ofInt .f32 268435456) = true
    · simp only [hlt28, ite_true]
      have hlt28b := (FloatOrdering.nonnegative_lt_iff (FP.abs x) (FP.ofInt .f32 268435456) habs_n (by decide) habs.2.1 (by decide)).mp hlt28
      have ha_lt28 : (FP.abs x).toRat.1 ≤ 268435456 * ((FP.abs x).toRat.2 : Int) := by
        have hr := nonneg_rat_le_of_bits_le .f32 (FP.abs x) (FP.ofInt .f32 268435456) habs.1 habs.2.1 (by decide) (by decide) (Nat.le_of_lt hlt28b)
        have h28r : (FP.ofInt .f32 268435456).toRat = (268435456, 1) := by decide
        rw [h28r] at hr; dsimp only at hr; omega
      have hx_abs_le28 : (x.toRat.1.natAbs : Int) ≤ 268435456 * (x.toRat.2 : Int) := by
        rw [← habs.2.2.1, ← habs.2.2.2]; exact ha_lt28
      have hsq_le56 : x.toRat.1 * x.toRat.1 ≤ 72057594037927936 * ((x.toRat.2 * x.toRat.2 : Nat) : Int) := by
        rw [sq_eq_natAbs_sq, Int.natCast_mul]
        have h1 := Int.mul_le_mul hx_abs_le28 hx_abs_le28 (Int.natCast_nonneg _) (by omega)
        have h2 : 268435456 * (x.toRat.2 : Int) * (268435456 * (x.toRat.2 : Int)) =
            72057594037927936 * ((x.toRat.2 : Int) * (x.toRat.2 : Int)) := by
          rw [show (72057594037927936 : Int) = 268435456 * 268435456 by decide]; ac_rfl
        omega
      let xsq := FP.mul x x
      have hxsq_cap : (x.toRat.1 * x.toRat.1).natAbs < x.toRat.2 * x.toRat.2 * 2 ^ 57 := by
        have hnn : 0 ≤ x.toRat.1 * x.toRat.1 := by rw [sq_eq_natAbs_sq]; exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        have hpos := Int.mul_pos hdx hdx
        have h1 : ((x.toRat.1 * x.toRat.1).natAbs : Int) < ((x.toRat.2 * x.toRat.2 * 2 ^ 57 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg hnn, Int.natCast_mul, Int.natCast_mul]
          rw [Int.natCast_mul] at hsq_le56
          change _ < _ * 144115188075855872; omega
        exact Int.ofNat_lt.mp h1
      have hxsq_err := fp_mul_err .f32 (by decide) x x 57 hx hx (by decide) hxsq_cap
      have hxsq_s : xsq.signbit = false := (fp_mul_sign_exact .f32 (by decide) x x hx hx).trans (by cases x.signbit <;> rfl)
      have hxsq_le : xsq.toRat.1 ≤ 144115188075855872 * (xsq.toRat.2 : Int) := by
        have h4 : ((Int.natAbs (xsq.toRat.1 * ((x.toRat.2 * x.toRat.2 : Nat) : Int) -
            (x.toRat.1 * x.toRat.1) * (xsq.toRat.2 : Int)) * 2 ^ 22 : Nat) : Int) ≤
            (((x.toRat.2 * x.toRat.2) * xsq.toRat.2 * 2 ^ 57 : Nat) : Int) := Int.ofNat_le.mpr hxsq_err.2.2.2
        rw [Int.natCast_mul] at h4
        have h5 := Int.mul_le_mul_of_nonneg_right hsq_le56 (Int.natCast_nonneg xsq.toRat.2)
        have hle := Int.le_natAbs (a := xsq.toRat.1 * ((x.toRat.2 * x.toRat.2 : Nat) : Int) -
          (x.toRat.1 * x.toRat.1) * (xsq.toRat.2 : Int))
        have hmul := Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg (2 ^ 22))
        have h6 := Int.le_trans hmul h4
        simp only [Int.natCast_mul, show ((2 ^ 22 : Nat) : Int) = 4194304 by decide,
          show ((2 ^ 57 : Nat) : Int) = 144115188075855872 by decide] at h6
        rw [Int.natCast_mul] at h5
        have hcomb : xsq.toRat.1 * ((x.toRat.2 : Int) * (x.toRat.2 : Int)) ≤
            144115188075855872 * (xsq.toRat.2 : Int) * ((x.toRat.2 : Int) * (x.toRat.2 : Int)) := by
          have hA : 72057594037927936 * ((x.toRat.2 : Int) * (x.toRat.2 : Int)) * (xsq.toRat.2 : Int) =
              (x.toRat.2 : Int) * (x.toRat.2 : Int) * (xsq.toRat.2 : Int) * 72057594037927936 := by ac_rfl
          have hB : 144115188075855872 * (xsq.toRat.2 : Int) * ((x.toRat.2 : Int) * (x.toRat.2 : Int)) =
              (x.toRat.2 : Int) * (x.toRat.2 : Int) * (xsq.toRat.2 : Int) * 144115188075855872 := by ac_rfl
          have hnn_p : 0 ≤ (x.toRat.2 : Int) * (x.toRat.2 : Int) * (xsq.toRat.2 : Int) :=
            Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
          rw [hA] at h5; rw [Int.sub_mul] at h6; rw [hB]; omega
        exact Int.le_of_mul_le_mul_right hcomb (Int.mul_pos hdx hdx)
      have h1r : (FP.ofInt .f32 1).isfinite = true ∧ (FP.ofInt .f32 1).signbit = false ∧
          (FP.ofInt .f32 1).toRat = (8388608, 8388608) := by decide
      let u := FP.add xsq (FP.ofInt .f32 1)
      have hxsq_nn := (finite_numerator_sign xsq hxsq_err.1).1 hxsq_s
      have hu_cap : (xsq.toRat.1 * ((FP.ofInt .f32 1).toRat.2 : Int) +
          (FP.ofInt .f32 1).toRat.1 * (xsq.toRat.2 : Int)).natAbs <
          xsq.toRat.2 * (FP.ofInt .f32 1).toRat.2 * 2 ^ 58 := by
        rw [h1r.2.2]; dsimp only
        have hpos := Int.natCast_pos.mpr (finite_den_pos xsq hxsq_err.1)
        have h1 : ((xsq.toRat.1 * 8388608 + 8388608 * (xsq.toRat.2 : Int)).natAbs : Int) <
            ((xsq.toRat.2 * 8388608 * 2 ^ 58 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg (by omega), Int.natCast_mul, Int.natCast_mul, natCast_ofNat_int]
          change _ < (xsq.toRat.2 : Int) * 8388608 * 288230376151711744; omega
        exact Int.ofNat_lt.mp h1
      have hu_err := fp_add_err .f32 (by decide) xsq (FP.ofInt .f32 1) 58 hxsq_err.1 h1r.1 (by decide) hu_cap
      have hu_s : u.signbit = false := hu_err.2.1 (by rw [h1r.2.2]; dsimp only; have := Int.natCast_pos.mpr (finite_den_pos xsq hxsq_err.1); omega)
      have hu_lt58 : u.toRat.1 < ((2 ^ (2 * 29) : Nat) : Int) * (u.toRat.2 : Int) := by
        have h4_raw := hu_err.2.2.2
        rw [h1r.2.2] at h4_raw; dsimp only at h4_raw
        have h4 : ((Int.natAbs (u.toRat.1 * ((xsq.toRat.2 * 8388608 : Nat) : Int) -
            (xsq.toRat.1 * 8388608 + 8388608 * (xsq.toRat.2 : Int)) * (u.toRat.2 : Int)) * 2 ^ 22 : Nat) : Int) ≤
            ((xsq.toRat.2 * 8388608 * u.toRat.2 * 2 ^ 58 : Nat) : Int) := Int.ofNat_le.mpr h4_raw
        rw [Int.natCast_mul] at h4
        have hle := Int.le_natAbs (a := u.toRat.1 * ((xsq.toRat.2 * 8388608 : Nat) : Int) -
          (xsq.toRat.1 * 8388608 + 8388608 * (xsq.toRat.2 : Int)) * (u.toRat.2 : Int))
        have hmul := Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg (2 ^ 22))
        have h6 := Int.le_trans hmul h4
        simp only [Int.natCast_mul, show ((2 ^ 22 : Nat) : Int) = 4194304 by decide,
          show ((2 ^ 58 : Nat) : Int) = 288230376151711744 by decide, natCast_8388608, natCast_ofNat_int] at h6
        have h5 := Int.mul_le_mul_of_nonneg_right hxsq_le (Int.mul_nonneg (by decide : (0 : Int) ≤ 8388608) (Int.natCast_nonneg u.toRat.2))
        have hpos_xsq := Int.natCast_pos.mpr (finite_den_pos xsq hxsq_err.1)
        have hpos_u := Int.natCast_pos.mpr (finite_den_pos u hu_err.1)
        have hlt : u.toRat.1 * ((xsq.toRat.2 : Int) * 8388608) <
            288230376151711744 * (u.toRat.2 : Int) * ((xsq.toRat.2 : Int) * 8388608) := by
          have hA : xsq.toRat.1 * (8388608 * (u.toRat.2 : Int)) = xsq.toRat.1 * 8388608 * (u.toRat.2 : Int) := by ac_rfl
          have hB : 144115188075855872 * (xsq.toRat.2 : Int) * (8388608 * (u.toRat.2 : Int)) =
              144115188075855872 * ((xsq.toRat.2 : Int) * 8388608 * (u.toRat.2 : Int)) := by ac_rfl
          have hC : 8388608 * (xsq.toRat.2 : Int) * (u.toRat.2 : Int) = (xsq.toRat.2 : Int) * 8388608 * (u.toRat.2 : Int) := by ac_rfl
          have hD : 288230376151711744 * (u.toRat.2 : Int) * ((xsq.toRat.2 : Int) * 8388608) =
              288230376151711744 * ((xsq.toRat.2 : Int) * 8388608 * (u.toRat.2 : Int)) := by ac_rfl
          have hpos_p : 0 < (xsq.toRat.2 : Int) * 8388608 * (u.toRat.2 : Int) :=
            Int.mul_pos (Int.mul_pos hpos_xsq (by decide)) hpos_u
          rw [hA, hB] at h5; simp only [Int.sub_mul, Int.add_mul] at h6; rw [hC] at h6; rw [hD]; omega
        change u.toRat.1 < 288230376151711744 * (u.toRat.2 : Int)
        exact Int.lt_of_mul_lt_mul_right hlt (Int.mul_nonneg (Int.le_of_lt hpos_xsq) (by decide))
      let s := FP.sqrtLlvm u
      have hs := sqrtLlvm_bounds .f32 (by decide) u hu_err.1 hu_s
      have hs_le29 : s.toRat.1 ≤ 536870912 * (s.toRat.2 : Int) := by
        have h := hs.2.2.2 29 (by decide) hu_lt58
        simpa only [show ((2 ^ 29 : Nat) : Int) = 536870912 by decide] using h
      have hs_nn := (finite_numerator_sign s hs.1).1 hs.2.1
      let d := FP.add s (FP.abs x)
      have hd_cap : (s.toRat.1 * ((FP.abs x).toRat.2 : Int) + (FP.abs x).toRat.1 * (s.toRat.2 : Int)).natAbs <
          s.toRat.2 * (FP.abs x).toRat.2 * 2 ^ 30 := by
        have h1 := Int.mul_le_mul_of_nonneg_right hs_le29 (Int.natCast_nonneg (FP.abs x).toRat.2)
        have h2 := Int.mul_le_mul_of_nonneg_right ha_lt28 (Int.natCast_nonneg s.toRat.2)
        have hpos := Int.mul_pos (Int.natCast_pos.mpr (finite_den_pos s hs.1)) hda
        have hnn : 0 ≤ s.toRat.1 * ((FP.abs x).toRat.2 : Int) + (FP.abs x).toRat.1 * (s.toRat.2 : Int) :=
          Int.add_nonneg (Int.mul_nonneg hs_nn (Int.natCast_nonneg _)) (Int.mul_nonneg habs_nn (Int.natCast_nonneg _))
        have hI : ((s.toRat.1 * ((FP.abs x).toRat.2 : Int) + (FP.abs x).toRat.1 * (s.toRat.2 : Int)).natAbs : Int) <
            ((s.toRat.2 * (FP.abs x).toRat.2 * 2 ^ 30 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg hnn, Int.natCast_mul, Int.natCast_mul]
          have hA : 536870912 * (s.toRat.2 : Int) * ((FP.abs x).toRat.2 : Int) = 536870912 * ((s.toRat.2 : Int) * ((FP.abs x).toRat.2 : Int)) := by ac_rfl
          have hB : 268435456 * ((FP.abs x).toRat.2 : Int) * (s.toRat.2 : Int) = 268435456 * ((s.toRat.2 : Int) * ((FP.abs x).toRat.2 : Int)) := by ac_rfl
          change _ < _ * 1073741824; omega
        exact Int.ofNat_lt.mp hI
      have hd_ge2 := fp_add_ge_pow2 .f32 (by decide) 1 s (FP.abs x) 30 hs.1 habs.1 (by decide) (by decide) (by decide) hd_cap
        (by
          simp only [show (0 : Int) ≤ 1 by decide, ite_true, Int.natCast_mul]
          have h1 := Int.mul_le_mul_of_nonneg_right ha_ge2 (Int.natCast_nonneg s.toRat.2)
          have h2 := Int.mul_nonneg hs_nn (Int.natCast_nonneg (FP.abs x).toRat.2)
          have hA : 2 * ((FP.abs x).toRat.2 : Int) * (s.toRat.2 : Int) = 2 * ((s.toRat.2 : Int) * ((FP.abs x).toRat.2 : Int)) := by ac_rfl
          change 2 * ((s.toRat.2 : Int) * ((FP.abs x).toRat.2 : Int)) ≤ _; omega)
      simp only [show (0 : Int) ≤ 1 by decide, ite_true] at hd_ge2
      have hd_pos : 0 < d.toRat.1 := by
        have := Int.natCast_pos.mpr (finite_den_pos d hd_ge2.1)
        have h2d : 2 * (d.toRat.2 : Int) ≤ d.toRat.1 := hd_ge2.2.2; omega
      let invd := FP.div (FP.ofInt .f32 1) d
      have hinvd_cap : ((FP.ofInt .f32 1).toRat.1 * (d.toRat.2 : Int)).natAbs <
          (FP.ofInt .f32 1).toRat.2 * d.toRat.1.natAbs * 2 ^ 1 := by
        rw [h1r.2.2]; dsimp only
        have hdAbs : (d.toRat.1.natAbs : Int) = d.toRat.1 := Int.natAbs_of_nonneg (Int.le_of_lt hd_pos)
        have hdd := Int.natCast_pos.mpr (finite_den_pos d hd_ge2.1)
        have h1 : ((8388608 * (d.toRat.2 : Int)).natAbs : Int) < ((8388608 * d.toRat.1.natAbs * 2 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg (by omega), Int.natCast_mul, Int.natCast_mul, hdAbs, natCast_ofNat_int]
          have := hd_ge2.2.2; change 2 * (d.toRat.2 : Int) ≤ d.toRat.1 at this; omega
        exact Int.ofNat_lt.mp h1
      have hinvd_err := fp_div_pos_err .f32 (by decide) (FP.ofInt .f32 1) d 1 h1r.1 hd_ge2.1 hd_pos (by decide) hinvd_cap
      have hinvd_s : invd.signbit = false := hinvd_err.2.1 (by rw [h1r.2.2]; decide)
      have hinvd_nn := (finite_numerator_sign invd hinvd_err.1).1 hinvd_s
      have hinvd_le1 : invd.toRat.1 ≤ (invd.toRat.2 : Int) := by
        have h4_raw := hinvd_err.2.2.2
        rw [h1r.2.2] at h4_raw; dsimp only at h4_raw
        have h4 : ((Int.natAbs (invd.toRat.1 * ((8388608 * d.toRat.1.natAbs : Nat) : Int) -
            8388608 * (d.toRat.2 : Int) * (invd.toRat.2 : Int)) * 2 ^ 22 : Nat) : Int) ≤
            ((8388608 * d.toRat.1.natAbs * invd.toRat.2 * 2 ^ 1 : Nat) : Int) := Int.ofNat_le.mpr h4_raw
        rw [Int.natCast_mul] at h4
        have hdAbs : (d.toRat.1.natAbs : Int) = d.toRat.1 := Int.natAbs_of_nonneg (Int.le_of_lt hd_pos)
        have hle := Int.le_natAbs (a := invd.toRat.1 * ((8388608 * d.toRat.1.natAbs : Nat) : Int) -
          8388608 * (d.toRat.2 : Int) * (invd.toRat.2 : Int))
        have hmul := Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg (2 ^ 22))
        have h6 := Int.le_trans hmul h4
        simp only [Int.natCast_mul, hdAbs, show ((2 ^ 22 : Nat) : Int) = 4194304 by decide,
          show ((2 ^ 1 : Nat) : Int) = 2 by decide, natCast_8388608, natCast_ofNat_int] at h6
        have h2d : 2 * (d.toRat.2 : Int) ≤ d.toRat.1 := hd_ge2.2.2
        have h5 := Int.mul_le_mul_of_nonneg_right h2d (Int.mul_nonneg (by decide : (0 : Int) ≤ 8388608) (Int.natCast_nonneg invd.toRat.2))
        have hcomb : invd.toRat.1 * (8388608 * d.toRat.1) ≤ (invd.toRat.2 : Int) * (8388608 * d.toRat.1) := by
          have hA : 2 * (d.toRat.2 : Int) * (8388608 * (invd.toRat.2 : Int)) = 2 * (8388608 * (d.toRat.2 : Int) * (invd.toRat.2 : Int)) := by ac_rfl
          have hB : d.toRat.1 * (8388608 * (invd.toRat.2 : Int)) = (invd.toRat.2 : Int) * (8388608 * d.toRat.1) := by ac_rfl
          have hC : 8388608 * d.toRat.1 * (invd.toRat.2 : Int) = (invd.toRat.2 : Int) * (8388608 * d.toRat.1) := by ac_rfl
          have hnn_p : 0 ≤ (invd.toRat.2 : Int) * (8388608 * d.toRat.1) :=
            Int.mul_nonneg (Int.natCast_nonneg _) (Int.mul_nonneg (by decide) (Int.le_of_lt hd_pos))
          rw [hA, hB] at h5; rw [hC, Int.sub_mul] at h6; omega
        exact Int.le_of_mul_le_mul_right hcomb (Int.mul_pos (by decide) hd_pos)
      have h2r : (FP.ofInt .f32 2).isfinite = true ∧ (FP.ofInt .f32 2).signbit = false ∧
          (FP.ofInt .f32 2).toRat = (8388608, 4194304) := by decide
      let twoT := FP.mul (FP.ofInt .f32 2) (FP.abs x)
      have h2t_cap : ((FP.ofInt .f32 2).toRat.1 * (FP.abs x).toRat.1).natAbs <
          (FP.ofInt .f32 2).toRat.2 * (FP.abs x).toRat.2 * 2 ^ 30 := by
        rw [h2r.2.2]; dsimp only
        have h1 : ((8388608 * (FP.abs x).toRat.1).natAbs : Int) < ((4194304 * (FP.abs x).toRat.2 * 2 ^ 30 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg (by omega), Int.natCast_mul, Int.natCast_mul, natCast_ofNat_int]
          change _ < 4194304 * ((FP.abs x).toRat.2 : Int) * 1073741824; omega
        exact Int.ofNat_lt.mp h1
      have h2t_ge4 := fp_mul_ge_pow2 .f32 (by decide) 2 (FP.ofInt .f32 2) (FP.abs x) 30 h2r.1 habs.1 (by decide)
        (by decide) (by decide) h2t_cap
        (by rw [h2r.2.2]; dsimp only; simp only [show (0 : Int) ≤ 2 by decide, ite_true, Int.natCast_mul, natCast_ofNat_int]
            change 4 * (4194304 * ((FP.abs x).toRat.2 : Int)) ≤ _; omega)
      simp only [show (0 : Int) ≤ 2 by decide, ite_true] at h2t_ge4
      have h2t_err := fp_mul_err .f32 (by decide) (FP.ofInt .f32 2) (FP.abs x) 30 h2r.1 habs.1 (by decide) h2t_cap
      have h2t_le30 : twoT.toRat.1 ≤ 1073741824 * (twoT.toRat.2 : Int) := by
        have h4_raw := h2t_err.2.2.2
        rw [h2r.2.2] at h4_raw; dsimp only at h4_raw
        have h4 : ((Int.natAbs (twoT.toRat.1 * ((4194304 * (FP.abs x).toRat.2 : Nat) : Int) -
            8388608 * (FP.abs x).toRat.1 * (twoT.toRat.2 : Int)) * 2 ^ 22 : Nat) : Int) ≤
            ((4194304 * (FP.abs x).toRat.2 * twoT.toRat.2 * 2 ^ 30 : Nat) : Int) := Int.ofNat_le.mpr h4_raw
        rw [Int.natCast_mul] at h4
        have hle := Int.le_natAbs (a := twoT.toRat.1 * ((4194304 * (FP.abs x).toRat.2 : Nat) : Int) -
          8388608 * (FP.abs x).toRat.1 * (twoT.toRat.2 : Int))
        have hmul := Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg (2 ^ 22))
        have h6 := Int.le_trans hmul h4
        simp only [Int.natCast_mul, show ((2 ^ 22 : Nat) : Int) = 4194304 by decide,
          show ((2 ^ 30 : Nat) : Int) = 1073741824 by decide, natCast_4194304, natCast_ofNat_int] at h6
        have h5 := Int.mul_le_mul_of_nonneg_right ha_lt28 (Int.mul_nonneg (by decide : (0 : Int) ≤ 8388608) (Int.natCast_nonneg twoT.toRat.2))
        have hcomb : twoT.toRat.1 * (4194304 * ((FP.abs x).toRat.2 : Int)) ≤
            1073741824 * (twoT.toRat.2 : Int) * (4194304 * ((FP.abs x).toRat.2 : Int)) := by
          have hA : (FP.abs x).toRat.1 * (8388608 * (twoT.toRat.2 : Int)) = 8388608 * (FP.abs x).toRat.1 * (twoT.toRat.2 : Int) := by ac_rfl
          have hB : 268435456 * ((FP.abs x).toRat.2 : Int) * (8388608 * (twoT.toRat.2 : Int)) =
              536870912 * (4194304 * ((FP.abs x).toRat.2 : Int) * (twoT.toRat.2 : Int)) := by
            calc 268435456 * ((FP.abs x).toRat.2 : Int) * (8388608 * (twoT.toRat.2 : Int))
                = (268435456 * 8388608) * (((FP.abs x).toRat.2 : Int) * (twoT.toRat.2 : Int)) := by ac_rfl
              _ = (536870912 * 4194304) * (((FP.abs x).toRat.2 : Int) * (twoT.toRat.2 : Int)) := by
                  rw [show (268435456 : Int) * 8388608 = 536870912 * 4194304 by decide]
              _ = 536870912 * (4194304 * ((FP.abs x).toRat.2 : Int) * (twoT.toRat.2 : Int)) := by ac_rfl
          have hC : 1073741824 * (twoT.toRat.2 : Int) * (4194304 * ((FP.abs x).toRat.2 : Int)) =
              1073741824 * (4194304 * ((FP.abs x).toRat.2 : Int) * (twoT.toRat.2 : Int)) := by ac_rfl
          have hnn_p : 0 ≤ 4194304 * ((FP.abs x).toRat.2 : Int) * (twoT.toRat.2 : Int) :=
            Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
          rw [hA, hB] at h5; rw [Int.sub_mul] at h6; rw [hC]; omega
        exact Int.le_of_mul_le_mul_right hcomb (Int.mul_pos (by decide) hda)
      let arg := FP.add twoT invd
      have harg_cap : (twoT.toRat.1 * (invd.toRat.2 : Int) + invd.toRat.1 * (twoT.toRat.2 : Int)).natAbs <
          twoT.toRat.2 * invd.toRat.2 * 2 ^ 31 := by
        have h1 := Int.mul_le_mul_of_nonneg_right h2t_le30 (Int.natCast_nonneg invd.toRat.2)
        have h2 := Int.mul_le_mul_of_nonneg_right hinvd_le1 (Int.natCast_nonneg twoT.toRat.2)
        have hnn : 0 ≤ twoT.toRat.1 * (invd.toRat.2 : Int) + invd.toRat.1 * (twoT.toRat.2 : Int) :=
          Int.add_nonneg (Int.mul_nonneg ((finite_numerator_sign twoT h2t_ge4.1).1 h2t_ge4.2.1) (Int.natCast_nonneg _))
            (Int.mul_nonneg hinvd_nn (Int.natCast_nonneg _))
        have hpos := Int.mul_pos (Int.natCast_pos.mpr (finite_den_pos twoT h2t_ge4.1)) (Int.natCast_pos.mpr (finite_den_pos invd hinvd_err.1))
        have hI : ((twoT.toRat.1 * (invd.toRat.2 : Int) + invd.toRat.1 * (twoT.toRat.2 : Int)).natAbs : Int) <
            ((twoT.toRat.2 * invd.toRat.2 * 2 ^ 31 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg hnn, Int.natCast_mul, Int.natCast_mul]
          have hA : 1073741824 * (twoT.toRat.2 : Int) * (invd.toRat.2 : Int) = 1073741824 * ((twoT.toRat.2 : Int) * (invd.toRat.2 : Int)) := by ac_rfl
          have hB : (invd.toRat.2 : Int) * (twoT.toRat.2 : Int) = (twoT.toRat.2 : Int) * (invd.toRat.2 : Int) := by ac_rfl
          change _ < _ * 2147483648; omega
        exact Int.ofNat_lt.mp hI
      have harg_ge2 := fp_add_ge_pow2 .f32 (by decide) 1 twoT invd 31 h2t_ge4.1 hinvd_err.1 (by decide)
        (by decide) (by decide) harg_cap
        (by
          simp only [show (0 : Int) ≤ 1 by decide, ite_true, Int.natCast_mul]
          have h4t : 4 * (twoT.toRat.2 : Int) ≤ twoT.toRat.1 := h2t_ge4.2.2
          have h1 := Int.mul_le_mul_of_nonneg_right h4t (Int.natCast_nonneg invd.toRat.2)
          have h2 := Int.mul_nonneg hinvd_nn (Int.natCast_nonneg twoT.toRat.2)
          have hA : 4 * (twoT.toRat.2 : Int) * (invd.toRat.2 : Int) = 4 * ((twoT.toRat.2 : Int) * (invd.toRat.2 : Int)) := by ac_rfl
          change 2 * ((twoT.toRat.2 : Int) * (invd.toRat.2 : Int)) ≤ _; omega)
      simp only [show (0 : Int) ≤ 1 by decide, ite_true] at harg_ge2
      obtain ⟨w, hw_eq, hw_fin, _, _⟩ := log32_ge_two arg harg_ge2.1 harg_ge2.2.1 harg_ge2.2.2
      dsimp only [inverseSourceLogCalls]
      dsimp only [arg] at hw_eq
      rw [hw_eq]
      have hcs := copysign_props .f32 (by decide) w x hw_fin
      exact ⟨FP.copysign w x, rfl, hcs.1, hcs.2.1⟩
    · simp only [Bool.eq_false_iff.mpr hlt28, Bool.false_eq_true, ite_false]
      obtain ⟨w, hw_eq, hw_fin, hw_s, hw_le⟩ := log32_ge_two (FP.abs x) habs.1 habs.2.1 ha_ge2
      have hln2 : InBand 693 694 1000 ahLn232 := by decide
      have hw_nn := (finite_numerator_sign w hw_fin).1 hw_s
      have hw_band : InBand 0 128000 1000 w := ⟨hw_fin, by omega, by omega⟩
      have hsum := inBand_add .f32 (by decide) 0 128000 693 694 1000 8 w ahLn232
        hw_band hln2 (by decide) (by decide) (by decide) (by decide) (by decide)
      dsimp only [inverseSourceLogCalls]
      rw [hw_eq]
      have hcs := copysign_props .f32 (by decide) (FP.add w ahLn232) x hsum.1
      exact ⟨FP.copysign (FP.add w ahLn232) x, rfl, hcs.1, hcs.2.1⟩

private theorem asinh64_body_finite (x : F64) (hx : x.isfinite = true) :
    ∃ y, (hyperConst asinh64Body) inverseSourceLogCalls x = .ok y ∧
      y.isfinite = true ∧ y.signbit = x.signbit := by
  unfoldHyper asinh64Body
  have habs := abs_props .f64 (by decide) x hx
  have habs_n := UnitValue.finite_not_nan _ habs.1
  have habs_nn := (finite_numerator_sign _ habs.1).1 habs.2.1
  have hda := Int.natCast_pos.mpr (finite_den_pos _ habs.1)
  have hdx := Int.natCast_pos.mpr (finite_den_pos x hx)
  simp only [FP.isfinite, hx, Bool.not_true, Bool.false_eq_true, ite_false, Bind.bind, Except.bind, Pure.pure, Except.pure]
  by_cases hlt2 : FP.lt (FP.abs x) (FP.ofInt .f64 2) = true
  · simp only [hlt2, ite_true]
    by_cases htiny : FP.lt (FP.abs x) hSmallX64 = true
    · simp only [htiny, ite_true]
      exact ⟨x, rfl, hx, rfl⟩
    · simp only [Bool.eq_false_iff.mpr htiny, Bool.false_eq_true, ite_false]
      have hlt2b := (FloatOrdering.nonnegative_lt_iff (FP.abs x) (FP.ofInt .f64 2) habs_n (by decide) habs.2.1 (by decide)).mp hlt2
      have ha_le2 : (FP.abs x).toRat.1 ≤ 2 * ((FP.abs x).toRat.2 : Int) := by
        have hr := nonneg_rat_le_of_bits_le .f64 (FP.abs x) (FP.ofInt .f64 2) habs.1 habs.2.1 (by decide) (by decide) (Nat.le_of_lt hlt2b)
        have h2r : (FP.ofInt .f64 2).toRat = (4503599627370496, 2251799813685248) := by decide
        rw [h2r] at hr; dsimp only at hr; omega
      have hx_abs_le2 : (x.toRat.1.natAbs : Int) ≤ 2 * (x.toRat.2 : Int) := by
        rw [← habs.2.2.1, ← habs.2.2.2]; exact ha_le2
      have hsq_le4 : x.toRat.1 * x.toRat.1 ≤ 4 * ((x.toRat.2 * x.toRat.2 : Nat) : Int) := by
        rw [sq_eq_natAbs_sq, Int.natCast_mul]
        have h1 := Int.mul_le_mul hx_abs_le2 hx_abs_le2 (Int.natCast_nonneg _) (by omega)
        have h2 : 2 * (x.toRat.2 : Int) * (2 * (x.toRat.2 : Int)) = 4 * ((x.toRat.2 : Int) * (x.toRat.2 : Int)) := by
          rw [show (4 : Int) = 2 * 2 by decide]; ac_rfl
        omega
      let t := FP.mul x x
      have ht_cap : (x.toRat.1 * x.toRat.1).natAbs < x.toRat.2 * x.toRat.2 * 2 ^ 3 := by
        have hnn : 0 ≤ x.toRat.1 * x.toRat.1 := by rw [sq_eq_natAbs_sq]; exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        have h1 : ((x.toRat.1 * x.toRat.1).natAbs : Int) < ((x.toRat.2 * x.toRat.2 * 8 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg hnn, Int.natCast_mul, natCast_ofNat_int]
          have hpos := Int.mul_pos hdx hdx
          rw [Int.natCast_mul] at hsq_le4; omega
        exact Int.ofNat_lt.mp h1
      have ht_err := fp_mul_err .f64 (by decide) x x 3 hx hx (by decide) ht_cap
      have ht_s : t.signbit = false := (fp_mul_sign_exact .f64 (by decide) x x hx hx).trans (by cases x.signbit <;> rfl)
      have ht_band : InBand 0 4001 1000 t := by
        have hnn := (finite_numerator_sign t ht_err.1).1 ht_s
        have hpos := Nat.mul_pos (finite_den_pos x hx) (finite_den_pos x hx)
        have hb := inBand_from_err (x.toRat.1 * x.toRat.1) (x.toRat.2 * x.toRat.2) 1000 3 0 4000 t ht_err.1 hpos (by decide)
          (by dsimp only [t]; change _ * 2 ^ 51 ≤ _; exact ht_err.2.2.2) (by decide)
          (by have h0 : 0 ≤ x.toRat.1 * x.toRat.1 := by rw [sq_eq_natAbs_sq]; exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
              have := Int.natCast_nonneg (x.toRat.2 * x.toRat.2); omega)
          (by omega)
        exact ⟨ht_err.1, by omega, by have := hb.2.2; omega⟩
      have h1_band : InBand 1000 1000 1000 (FP.ofInt .f64 1) := by decide
      let u := FP.add (FP.ofInt .f64 1) t
      have hu_band := inBand_add .f64 (by decide) 1000 1000 0 4001 1000 4 (FP.ofInt .f64 1) t
        h1_band ht_band (by decide) (by decide) (by decide) (by decide) (by decide)
      have hu_s : u.signbit = false := hu_band.signbit_false (by decide) (by decide)
      have hu_lt16 : u.toRat.1 < ((2 ^ (2 * 2) : Nat) : Int) * (u.toRat.2 : Int) := by
        have hdu := Int.natCast_pos.mpr (finite_den_pos u hu_band.1)
        have hu_hi : 1000 * u.toRat.1 ≤ 5002 * (u.toRat.2 : Int) := hu_band.2.2
        change u.toRat.1 < 16 * (u.toRat.2 : Int); omega
      let s := FP.sqrtLlvm u
      have hs := sqrtLlvm_bounds .f64 (by decide) u hu_band.1 hu_s
      have hs_le4 : s.toRat.1 ≤ 4 * (s.toRat.2 : Int) := by
        have h := hs.2.2.2 2 (by decide) hu_lt16
        simpa only [show ((2 ^ 2 : Nat) : Int) = 4 by decide] using h
      have hs_band : InBand 0 4000 1000 s :=
        ⟨hs.1, by have := (finite_numerator_sign s hs.1).1 hs.2.1; omega, by omega⟩
      let d := FP.add (FP.ofInt .f64 1) s
      have hd_band := inBand_add .f64 (by decide) 1000 1000 0 4000 1000 4 (FP.ofInt .f64 1) s
        h1_band hs_band (by decide) (by decide) (by decide) (by decide) (by decide)
      have hd_pos : 0 < d.toRat.1 := by
        have hdd := Int.natCast_pos.mpr (finite_den_pos d hd_band.1)
        have hd_lo : 999 * (d.toRat.2 : Int) ≤ 1000 * d.toRat.1 := hd_band.2.1; omega
      let q := FP.div t d
      have hq_band : InBand 0 4500 1000 q := by
        have hdt := finite_den_pos t ht_err.1
        have ht_nn := (finite_numerator_sign t ht_err.1).1 ht_s
        have hd_ge : 999 * (d.toRat.2 : Int) ≤ 1000 * d.toRat.1 := hd_band.2.1
        have ht_le : 1000 * t.toRat.1 ≤ 4001 * (t.toRat.2 : Int) := ht_band.2.2
        have hdAbs : (d.toRat.1.natAbs : Int) = d.toRat.1 := Int.natAbs_of_nonneg (Int.le_of_lt hd_pos)
        have hmul1 := Int.mul_le_mul_of_nonneg_right ht_le (Int.natCast_nonneg d.toRat.2)
        have hmul2 := Int.mul_le_mul_of_nonneg_left hd_ge (Int.natCast_nonneg t.toRat.2)
        have hratio : 999 * (t.toRat.1 * (d.toRat.2 : Int)) ≤ 4001 * ((t.toRat.2 * d.toRat.1.natAbs : Nat) : Int) := by
          rw [Int.natCast_mul, hdAbs]
          have hA : 999 * (1000 * t.toRat.1 * (d.toRat.2 : Int)) = 1000 * (999 * (t.toRat.1 * (d.toRat.2 : Int))) := by ac_rfl
          have hB : 4001 * ((t.toRat.2 : Int) * (1000 * d.toRat.1)) = 1000 * (4001 * ((t.toRat.2 : Int) * d.toRat.1)) := by ac_rfl
          have hC : 999 * (4001 * (t.toRat.2 : Int) * (d.toRat.2 : Int)) = 4001 * ((t.toRat.2 : Int) * (999 * (d.toRat.2 : Int))) := by ac_rfl
          have h1 := Int.mul_le_mul_of_nonneg_left hmul1 (by decide : (0 : Int) ≤ 999)
          have h2 := Int.mul_le_mul_of_nonneg_left hmul2 (by decide : (0 : Int) ≤ 4001)
          rw [hA, hC] at h1; rw [hB] at h2; omega
        have hcap : (t.toRat.1 * (d.toRat.2 : Int)).natAbs < t.toRat.2 * d.toRat.1.natAbs * 2 ^ 3 := by
          have hnn : 0 ≤ t.toRat.1 * (d.toRat.2 : Int) := Int.mul_nonneg ht_nn (Int.natCast_nonneg _)
          have hpos_d : 0 < ((t.toRat.2 * d.toRat.1.natAbs : Nat) : Int) := Int.natCast_pos.mpr (Nat.mul_pos hdt (by omega))
          have h1 : ((t.toRat.1 * (d.toRat.2 : Int)).natAbs : Int) < ((t.toRat.2 * d.toRat.1.natAbs * 8 : Nat) : Int) := by
            rw [Int.natAbs_of_nonneg hnn, Int.natCast_mul, natCast_ofNat_int]; omega
          exact Int.ofNat_lt.mp h1
        have herr := fp_div_pos_err .f64 (by decide) t d 3 ht_err.1 hd_band.1 hd_pos (by decide) hcap
        have hqs := herr.2.2.1 ht_nn ht_s
        have hqnn := (finite_numerator_sign q herr.1).1 hqs
        have hb := inBand_from_err (t.toRat.1 * (d.toRat.2 : Int)) (t.toRat.2 * d.toRat.1.natAbs) 1000 3 0 4499 q herr.1 (Nat.mul_pos hdt (by omega)) (by decide)
          (by dsimp only [q]; change _ * 2 ^ 51 ≤ _; exact herr.2.2.2) (by decide)
          (by have := Int.mul_nonneg ht_nn (Int.natCast_nonneg d.toRat.2)
              have := Int.natCast_nonneg (t.toRat.2 * d.toRat.1.natAbs); omega)
          (by omega)
        exact ⟨herr.1, by omega, by have := hb.2.2; omega⟩
      have habs_band : InBand 0 2000 1000 (FP.abs x) := ⟨habs.1, by omega, by omega⟩
      let arg := FP.add (FP.abs x) q
      have harg_band := inBand_add .f64 (by decide) 0 2000 0 4500 1000 4 (FP.abs x) q
        habs_band hq_band (by decide) (by decide) (by decide) (by decide) (by decide)
      have harg_s : arg.signbit = false := by
        have hnot := Bool.eq_false_iff.mpr htiny
        have hsm_bits : hSmallX64.toBits ≤ (FP.abs x).toBits := by
          refine Classical.byContradiction (fun hlt => ?_)
          have hlt_f := (FloatOrdering.nonnegative_lt_iff (FP.abs x) hSmallX64 habs_n (by decide) habs.2.1 (by decide)).mpr (by omega)
          change Fl.lt (FP.abs x) hSmallX64 = false at hnot
          rw [hlt_f] at hnot; exact bool_true_ne_false hnot
        have hr := nonneg_rat_ge_of_bits_ge .f64 (FP.abs x) hSmallX64 habs.1 habs.2.1 (by decide) (by decide) hsm_bits
        have hcr : hSmallX64.toRat = (4503599627370496, 1208925819614629174706176) := by decide
        rw [hcr] at hr; dsimp only at hr
        have hgt0 : 0 < (FP.abs x).toRat.1 := by omega
        have hq_nn : 0 ≤ q.toRat.1 := by have := hq_band.2.1; omega
        have hpos_sum : 0 < (FP.abs x).toRat.1 * (q.toRat.2 : Int) + q.toRat.1 * ((FP.abs x).toRat.2 : Int) :=
          Int.add_pos_of_pos_of_nonneg (Int.mul_pos hgt0 (Int.natCast_pos.mpr (finite_den_pos q hq_band.1)))
            (Int.mul_nonneg hq_nn (Int.natCast_nonneg _))
        have hcap_arg : ((FP.abs x).toRat.1 * (q.toRat.2 : Int) + q.toRat.1 * ((FP.abs x).toRat.2 : Int)).natAbs <
            (FP.abs x).toRat.2 * q.toRat.2 * 2 ^ 4 := by
          have habs_hi : 1000 * (FP.abs x).toRat.1 ≤ 2000 * ((FP.abs x).toRat.2 : Int) := habs_band.2.2
          have hq_hi : 1000 * q.toRat.1 ≤ 4500 * (q.toRat.2 : Int) := hq_band.2.2
          have h1 := Int.mul_le_mul_of_nonneg_right habs_hi (Int.natCast_nonneg q.toRat.2)
          have h2 := Int.mul_le_mul_of_nonneg_right hq_hi (Int.natCast_nonneg (FP.abs x).toRat.2)
          have hI : (((FP.abs x).toRat.1 * (q.toRat.2 : Int) + q.toRat.1 * ((FP.abs x).toRat.2 : Int)).natAbs : Int) <
              (((FP.abs x).toRat.2 * q.toRat.2 * 16 : Nat) : Int) := by
            rw [Int.natAbs_of_nonneg (Int.le_of_lt hpos_sum), Int.natCast_mul, Int.natCast_mul, natCast_ofNat_int]
            have hA : 2000 * ((FP.abs x).toRat.2 : Int) * (q.toRat.2 : Int) = 2000 * (((FP.abs x).toRat.2 : Int) * (q.toRat.2 : Int)) := by ac_rfl
            have hB : 4500 * (q.toRat.2 : Int) * ((FP.abs x).toRat.2 : Int) = 4500 * (((FP.abs x).toRat.2 : Int) * (q.toRat.2 : Int)) := by ac_rfl
            have hC : 1000 * (FP.abs x).toRat.1 * (q.toRat.2 : Int) = 1000 * ((FP.abs x).toRat.1 * (q.toRat.2 : Int)) := by ac_rfl
            have hD : 1000 * q.toRat.1 * ((FP.abs x).toRat.2 : Int) = 1000 * (q.toRat.1 * ((FP.abs x).toRat.2 : Int)) := by ac_rfl
            have hpos_p := Int.mul_pos hda (Int.natCast_pos.mpr (finite_den_pos q hq_band.1))
            rw [hA, hC] at h1; rw [hB, hD] at h2; omega
          exact Int.ofNat_lt.mp hI
        exact (fp_add_err .f64 (by decide) (FP.abs x) q 4 habs.1 hq_band.1 (by decide) hcap_arg).2.1 hpos_sum
      have harg_le8 : arg.toRat.1 ≤ 8 * (arg.toRat.2 : Int) := by
        have harg_hi : 1000 * arg.toRat.1 ≤ 6501 * (arg.toRat.2 : Int) := harg_band.2.2; omega
      obtain ⟨w, hw_eq, hw_fin, _, _⟩ := log1p64_nonneg_le_eight arg harg_band.1 harg_s harg_le8
      dsimp only [inverseSourceLogCalls]
      dsimp only [arg] at hw_eq
      rw [hw_eq]
      have hcs := copysign_props .f64 (by decide) w x hw_fin
      exact ⟨FP.copysign w x, rfl, hcs.1, hcs.2.1⟩
  · simp only [Bool.eq_false_iff.mpr hlt2, Bool.false_eq_true, ite_false]
    have ha_ge2 : 2 * ((FP.abs x).toRat.2 : Int) ≤ (FP.abs x).toRat.1 := by
      have h2b : (FP.ofInt .f64 2).toBits ≤ (FP.abs x).toBits := by
        refine Classical.byContradiction (fun hlt => ?_)
        have hlt_f := (FloatOrdering.nonnegative_lt_iff (FP.abs x) (FP.ofInt .f64 2) habs_n (by decide) habs.2.1 (by decide)).mpr (by omega)
        exact hlt2 hlt_f
      have hr := nonneg_rat_ge_of_bits_ge .f64 (FP.abs x) (FP.ofInt .f64 2) habs.1 habs.2.1 (by decide) (by decide) h2b
      have h2r : (FP.ofInt .f64 2).toRat = (4503599627370496, 2251799813685248) := by decide
      rw [h2r] at hr; dsimp only at hr; omega
    by_cases hlt28 : FP.lt (FP.abs x) (FP.ofInt .f64 268435456) = true
    · simp only [hlt28, ite_true]
      have hlt28b := (FloatOrdering.nonnegative_lt_iff (FP.abs x) (FP.ofInt .f64 268435456) habs_n (by decide) habs.2.1 (by decide)).mp hlt28
      have ha_lt28 : (FP.abs x).toRat.1 ≤ 268435456 * ((FP.abs x).toRat.2 : Int) := by
        have hr := nonneg_rat_le_of_bits_le .f64 (FP.abs x) (FP.ofInt .f64 268435456) habs.1 habs.2.1 (by decide) (by decide) (Nat.le_of_lt hlt28b)
        have h28r : (FP.ofInt .f64 268435456).toRat = (4503599627370496, 16777216) := by decide
        rw [h28r] at hr; dsimp only at hr; omega
      have hx_abs_le28 : (x.toRat.1.natAbs : Int) ≤ 268435456 * (x.toRat.2 : Int) := by
        rw [← habs.2.2.1, ← habs.2.2.2]; exact ha_lt28
      have hsq_le56 : x.toRat.1 * x.toRat.1 ≤ 72057594037927936 * ((x.toRat.2 * x.toRat.2 : Nat) : Int) := by
        rw [sq_eq_natAbs_sq, Int.natCast_mul]
        have h1 := Int.mul_le_mul hx_abs_le28 hx_abs_le28 (Int.natCast_nonneg _) (by omega)
        have h2 : 268435456 * (x.toRat.2 : Int) * (268435456 * (x.toRat.2 : Int)) =
            72057594037927936 * ((x.toRat.2 : Int) * (x.toRat.2 : Int)) := by
          rw [show (72057594037927936 : Int) = 268435456 * 268435456 by decide]; ac_rfl
        omega
      let xsq := FP.mul x x
      have hxsq_cap : (x.toRat.1 * x.toRat.1).natAbs < x.toRat.2 * x.toRat.2 * 2 ^ 57 := by
        have hnn : 0 ≤ x.toRat.1 * x.toRat.1 := by rw [sq_eq_natAbs_sq]; exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        have hpos := Int.mul_pos hdx hdx
        have h1 : ((x.toRat.1 * x.toRat.1).natAbs : Int) < ((x.toRat.2 * x.toRat.2 * 2 ^ 57 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg hnn, Int.natCast_mul, Int.natCast_mul]
          rw [Int.natCast_mul] at hsq_le56
          change _ < _ * 144115188075855872; omega
        exact Int.ofNat_lt.mp h1
      have hxsq_err := fp_mul_err .f64 (by decide) x x 57 hx hx (by decide) hxsq_cap
      have hxsq_s : xsq.signbit = false := (fp_mul_sign_exact .f64 (by decide) x x hx hx).trans (by cases x.signbit <;> rfl)
      have hxsq_le : xsq.toRat.1 ≤ 144115188075855872 * (xsq.toRat.2 : Int) := by
        have h4 : ((Int.natAbs (xsq.toRat.1 * ((x.toRat.2 * x.toRat.2 : Nat) : Int) -
            (x.toRat.1 * x.toRat.1) * (xsq.toRat.2 : Int)) * 2 ^ 51 : Nat) : Int) ≤
            (((x.toRat.2 * x.toRat.2) * xsq.toRat.2 * 2 ^ 57 : Nat) : Int) := Int.ofNat_le.mpr hxsq_err.2.2.2
        rw [Int.natCast_mul] at h4
        have h5 := Int.mul_le_mul_of_nonneg_right hsq_le56 (Int.natCast_nonneg xsq.toRat.2)
        have hle := Int.le_natAbs (a := xsq.toRat.1 * ((x.toRat.2 * x.toRat.2 : Nat) : Int) -
          (x.toRat.1 * x.toRat.1) * (xsq.toRat.2 : Int))
        have hmul := Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg (2 ^ 51))
        have h6 := Int.le_trans hmul h4
        simp only [Int.natCast_mul, show ((2 ^ 51 : Nat) : Int) = 2251799813685248 by decide,
          show ((2 ^ 57 : Nat) : Int) = 144115188075855872 by decide] at h6
        rw [Int.natCast_mul] at h5
        have hcomb : xsq.toRat.1 * ((x.toRat.2 : Int) * (x.toRat.2 : Int)) ≤
            144115188075855872 * (xsq.toRat.2 : Int) * ((x.toRat.2 : Int) * (x.toRat.2 : Int)) := by
          have hA : 72057594037927936 * ((x.toRat.2 : Int) * (x.toRat.2 : Int)) * (xsq.toRat.2 : Int) =
              (x.toRat.2 : Int) * (x.toRat.2 : Int) * (xsq.toRat.2 : Int) * 72057594037927936 := by ac_rfl
          have hB : 144115188075855872 * (xsq.toRat.2 : Int) * ((x.toRat.2 : Int) * (x.toRat.2 : Int)) =
              (x.toRat.2 : Int) * (x.toRat.2 : Int) * (xsq.toRat.2 : Int) * 144115188075855872 := by ac_rfl
          have hnn_p : 0 ≤ (x.toRat.2 : Int) * (x.toRat.2 : Int) * (xsq.toRat.2 : Int) :=
            Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
          rw [hA] at h5; rw [Int.sub_mul] at h6; rw [hB]; omega
        exact Int.le_of_mul_le_mul_right hcomb (Int.mul_pos hdx hdx)
      have h1r : (FP.ofInt .f64 1).isfinite = true ∧ (FP.ofInt .f64 1).signbit = false ∧
          (FP.ofInt .f64 1).toRat = (4503599627370496, 4503599627370496) := by decide
      let u := FP.add xsq (FP.ofInt .f64 1)
      have hxsq_nn := (finite_numerator_sign xsq hxsq_err.1).1 hxsq_s
      have hu_cap : (xsq.toRat.1 * ((FP.ofInt .f64 1).toRat.2 : Int) +
          (FP.ofInt .f64 1).toRat.1 * (xsq.toRat.2 : Int)).natAbs <
          xsq.toRat.2 * (FP.ofInt .f64 1).toRat.2 * 2 ^ 58 := by
        rw [h1r.2.2]; dsimp only
        have hpos := Int.natCast_pos.mpr (finite_den_pos xsq hxsq_err.1)
        have h1 : ((xsq.toRat.1 * 4503599627370496 + 4503599627370496 * (xsq.toRat.2 : Int)).natAbs : Int) <
            ((xsq.toRat.2 * 4503599627370496 * 2 ^ 58 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg (by omega), Int.natCast_mul, Int.natCast_mul, natCast_ofNat_int]
          change _ < (xsq.toRat.2 : Int) * 4503599627370496 * 288230376151711744; omega
        exact Int.ofNat_lt.mp h1
      have hu_err := fp_add_err .f64 (by decide) xsq (FP.ofInt .f64 1) 58 hxsq_err.1 h1r.1 (by decide) hu_cap
      have hu_s : u.signbit = false := hu_err.2.1 (by rw [h1r.2.2]; dsimp only; have := Int.natCast_pos.mpr (finite_den_pos xsq hxsq_err.1); omega)
      have hu_lt58 : u.toRat.1 < ((2 ^ (2 * 29) : Nat) : Int) * (u.toRat.2 : Int) := by
        have h4_raw := hu_err.2.2.2
        rw [h1r.2.2] at h4_raw; dsimp only at h4_raw
        have h4 : ((Int.natAbs (u.toRat.1 * ((xsq.toRat.2 * 4503599627370496 : Nat) : Int) -
            (xsq.toRat.1 * 4503599627370496 + 4503599627370496 * (xsq.toRat.2 : Int)) * (u.toRat.2 : Int)) * 2 ^ 51 : Nat) : Int) ≤
            ((xsq.toRat.2 * 4503599627370496 * u.toRat.2 * 2 ^ 58 : Nat) : Int) := Int.ofNat_le.mpr h4_raw
        rw [Int.natCast_mul] at h4
        have hle := Int.le_natAbs (a := u.toRat.1 * ((xsq.toRat.2 * 4503599627370496 : Nat) : Int) -
          (xsq.toRat.1 * 4503599627370496 + 4503599627370496 * (xsq.toRat.2 : Int)) * (u.toRat.2 : Int))
        have hmul := Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg (2 ^ 51))
        have h6 := Int.le_trans hmul h4
        simp only [Int.natCast_mul, show ((2 ^ 51 : Nat) : Int) = 2251799813685248 by decide,
          show ((2 ^ 58 : Nat) : Int) = 288230376151711744 by decide, natCast_4503599627370496, natCast_ofNat_int] at h6
        have h5 := Int.mul_le_mul_of_nonneg_right hxsq_le (Int.mul_nonneg (by decide : (0 : Int) ≤ 4503599627370496) (Int.natCast_nonneg u.toRat.2))
        have hpos_xsq := Int.natCast_pos.mpr (finite_den_pos xsq hxsq_err.1)
        have hpos_u := Int.natCast_pos.mpr (finite_den_pos u hu_err.1)
        have hlt : u.toRat.1 * ((xsq.toRat.2 : Int) * 4503599627370496) <
            288230376151711744 * (u.toRat.2 : Int) * ((xsq.toRat.2 : Int) * 4503599627370496) := by
          have hA : xsq.toRat.1 * (4503599627370496 * (u.toRat.2 : Int)) = xsq.toRat.1 * 4503599627370496 * (u.toRat.2 : Int) := by ac_rfl
          have hB : 144115188075855872 * (xsq.toRat.2 : Int) * (4503599627370496 * (u.toRat.2 : Int)) =
              144115188075855872 * ((xsq.toRat.2 : Int) * 4503599627370496 * (u.toRat.2 : Int)) := by ac_rfl
          have hC : 4503599627370496 * (xsq.toRat.2 : Int) * (u.toRat.2 : Int) = (xsq.toRat.2 : Int) * 4503599627370496 * (u.toRat.2 : Int) := by ac_rfl
          have hD : 288230376151711744 * (u.toRat.2 : Int) * ((xsq.toRat.2 : Int) * 4503599627370496) =
              288230376151711744 * ((xsq.toRat.2 : Int) * 4503599627370496 * (u.toRat.2 : Int)) := by ac_rfl
          have hpos_p : 0 < (xsq.toRat.2 : Int) * 4503599627370496 * (u.toRat.2 : Int) :=
            Int.mul_pos (Int.mul_pos hpos_xsq (by decide)) hpos_u
          rw [hA, hB] at h5; simp only [Int.sub_mul, Int.add_mul] at h6; rw [hC] at h6; rw [hD]; omega
        change u.toRat.1 < 288230376151711744 * (u.toRat.2 : Int)
        exact Int.lt_of_mul_lt_mul_right hlt (Int.mul_nonneg (Int.le_of_lt hpos_xsq) (by decide))
      let s := FP.sqrtLlvm u
      have hs := sqrtLlvm_bounds .f64 (by decide) u hu_err.1 hu_s
      have hs_le29 : s.toRat.1 ≤ 536870912 * (s.toRat.2 : Int) := by
        have h := hs.2.2.2 29 (by decide) hu_lt58
        simpa only [show ((2 ^ 29 : Nat) : Int) = 536870912 by decide] using h
      have hs_nn := (finite_numerator_sign s hs.1).1 hs.2.1
      let d := FP.add s (FP.abs x)
      have hd_cap : (s.toRat.1 * ((FP.abs x).toRat.2 : Int) + (FP.abs x).toRat.1 * (s.toRat.2 : Int)).natAbs <
          s.toRat.2 * (FP.abs x).toRat.2 * 2 ^ 30 := by
        have h1 := Int.mul_le_mul_of_nonneg_right hs_le29 (Int.natCast_nonneg (FP.abs x).toRat.2)
        have h2 := Int.mul_le_mul_of_nonneg_right ha_lt28 (Int.natCast_nonneg s.toRat.2)
        have hpos := Int.mul_pos (Int.natCast_pos.mpr (finite_den_pos s hs.1)) hda
        have hnn : 0 ≤ s.toRat.1 * ((FP.abs x).toRat.2 : Int) + (FP.abs x).toRat.1 * (s.toRat.2 : Int) :=
          Int.add_nonneg (Int.mul_nonneg hs_nn (Int.natCast_nonneg _)) (Int.mul_nonneg habs_nn (Int.natCast_nonneg _))
        have hI : ((s.toRat.1 * ((FP.abs x).toRat.2 : Int) + (FP.abs x).toRat.1 * (s.toRat.2 : Int)).natAbs : Int) <
            ((s.toRat.2 * (FP.abs x).toRat.2 * 2 ^ 30 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg hnn, Int.natCast_mul, Int.natCast_mul]
          have hA : 536870912 * (s.toRat.2 : Int) * ((FP.abs x).toRat.2 : Int) = 536870912 * ((s.toRat.2 : Int) * ((FP.abs x).toRat.2 : Int)) := by ac_rfl
          have hB : 268435456 * ((FP.abs x).toRat.2 : Int) * (s.toRat.2 : Int) = 268435456 * ((s.toRat.2 : Int) * ((FP.abs x).toRat.2 : Int)) := by ac_rfl
          change _ < _ * 1073741824; omega
        exact Int.ofNat_lt.mp hI
      have hd_ge2 := fp_add_ge_pow2 .f64 (by decide) 1 s (FP.abs x) 30 hs.1 habs.1 (by decide) (by decide) (by decide) hd_cap
        (by
          simp only [show (0 : Int) ≤ 1 by decide, ite_true, Int.natCast_mul]
          have h1 := Int.mul_le_mul_of_nonneg_right ha_ge2 (Int.natCast_nonneg s.toRat.2)
          have h2 := Int.mul_nonneg hs_nn (Int.natCast_nonneg (FP.abs x).toRat.2)
          have hA : 2 * ((FP.abs x).toRat.2 : Int) * (s.toRat.2 : Int) = 2 * ((s.toRat.2 : Int) * ((FP.abs x).toRat.2 : Int)) := by ac_rfl
          change 2 * ((s.toRat.2 : Int) * ((FP.abs x).toRat.2 : Int)) ≤ _; omega)
      simp only [show (0 : Int) ≤ 1 by decide, ite_true] at hd_ge2
      have hd_pos : 0 < d.toRat.1 := by
        have := Int.natCast_pos.mpr (finite_den_pos d hd_ge2.1)
        have h2d : 2 * (d.toRat.2 : Int) ≤ d.toRat.1 := hd_ge2.2.2; omega
      let invd := FP.div (FP.ofInt .f64 1) d
      have hinvd_cap : ((FP.ofInt .f64 1).toRat.1 * (d.toRat.2 : Int)).natAbs <
          (FP.ofInt .f64 1).toRat.2 * d.toRat.1.natAbs * 2 ^ 1 := by
        rw [h1r.2.2]; dsimp only
        have hdAbs : (d.toRat.1.natAbs : Int) = d.toRat.1 := Int.natAbs_of_nonneg (Int.le_of_lt hd_pos)
        have hdd := Int.natCast_pos.mpr (finite_den_pos d hd_ge2.1)
        have h1 : ((4503599627370496 * (d.toRat.2 : Int)).natAbs : Int) < ((4503599627370496 * d.toRat.1.natAbs * 2 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg (by omega), Int.natCast_mul, Int.natCast_mul, hdAbs, natCast_ofNat_int]
          have := hd_ge2.2.2; change 2 * (d.toRat.2 : Int) ≤ d.toRat.1 at this; omega
        exact Int.ofNat_lt.mp h1
      have hinvd_err := fp_div_pos_err .f64 (by decide) (FP.ofInt .f64 1) d 1 h1r.1 hd_ge2.1 hd_pos (by decide) hinvd_cap
      have hinvd_s : invd.signbit = false := hinvd_err.2.1 (by rw [h1r.2.2]; decide)
      have hinvd_nn := (finite_numerator_sign invd hinvd_err.1).1 hinvd_s
      have hinvd_le1 : invd.toRat.1 ≤ (invd.toRat.2 : Int) := by
        have h4_raw := hinvd_err.2.2.2
        rw [h1r.2.2] at h4_raw; dsimp only at h4_raw
        have h4 : ((Int.natAbs (invd.toRat.1 * ((4503599627370496 * d.toRat.1.natAbs : Nat) : Int) -
            4503599627370496 * (d.toRat.2 : Int) * (invd.toRat.2 : Int)) * 2 ^ 51 : Nat) : Int) ≤
            ((4503599627370496 * d.toRat.1.natAbs * invd.toRat.2 * 2 ^ 1 : Nat) : Int) := Int.ofNat_le.mpr h4_raw
        rw [Int.natCast_mul] at h4
        have hdAbs : (d.toRat.1.natAbs : Int) = d.toRat.1 := Int.natAbs_of_nonneg (Int.le_of_lt hd_pos)
        have hle := Int.le_natAbs (a := invd.toRat.1 * ((4503599627370496 * d.toRat.1.natAbs : Nat) : Int) -
          4503599627370496 * (d.toRat.2 : Int) * (invd.toRat.2 : Int))
        have hmul := Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg (2 ^ 51))
        have h6 := Int.le_trans hmul h4
        simp only [Int.natCast_mul, hdAbs, show ((2 ^ 51 : Nat) : Int) = 2251799813685248 by decide,
          show ((2 ^ 1 : Nat) : Int) = 2 by decide, natCast_4503599627370496, natCast_ofNat_int] at h6
        have h2d : 2 * (d.toRat.2 : Int) ≤ d.toRat.1 := hd_ge2.2.2
        have h5 := Int.mul_le_mul_of_nonneg_right h2d (Int.mul_nonneg (by decide : (0 : Int) ≤ 4503599627370496) (Int.natCast_nonneg invd.toRat.2))
        have hcomb : invd.toRat.1 * (4503599627370496 * d.toRat.1) ≤ (invd.toRat.2 : Int) * (4503599627370496 * d.toRat.1) := by
          have hA : 2 * (d.toRat.2 : Int) * (4503599627370496 * (invd.toRat.2 : Int)) = 2 * (4503599627370496 * (d.toRat.2 : Int) * (invd.toRat.2 : Int)) := by ac_rfl
          have hB : d.toRat.1 * (4503599627370496 * (invd.toRat.2 : Int)) = (invd.toRat.2 : Int) * (4503599627370496 * d.toRat.1) := by ac_rfl
          have hC : 4503599627370496 * d.toRat.1 * (invd.toRat.2 : Int) = (invd.toRat.2 : Int) * (4503599627370496 * d.toRat.1) := by ac_rfl
          have hnn_p : 0 ≤ (invd.toRat.2 : Int) * (4503599627370496 * d.toRat.1) :=
            Int.mul_nonneg (Int.natCast_nonneg _) (Int.mul_nonneg (by decide) (Int.le_of_lt hd_pos))
          rw [hA, hB] at h5; rw [hC, Int.sub_mul] at h6; omega
        exact Int.le_of_mul_le_mul_right hcomb (Int.mul_pos (by decide) hd_pos)
      have h2r : (FP.ofInt .f64 2).isfinite = true ∧ (FP.ofInt .f64 2).signbit = false ∧
          (FP.ofInt .f64 2).toRat = (4503599627370496, 2251799813685248) := by decide
      let twoT := FP.mul (FP.ofInt .f64 2) (FP.abs x)
      have h2t_cap : ((FP.ofInt .f64 2).toRat.1 * (FP.abs x).toRat.1).natAbs <
          (FP.ofInt .f64 2).toRat.2 * (FP.abs x).toRat.2 * 2 ^ 30 := by
        rw [h2r.2.2]; dsimp only
        have h1 : ((4503599627370496 * (FP.abs x).toRat.1).natAbs : Int) < ((2251799813685248 * (FP.abs x).toRat.2 * 2 ^ 30 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg (by omega), Int.natCast_mul, Int.natCast_mul, natCast_ofNat_int]
          change _ < 2251799813685248 * ((FP.abs x).toRat.2 : Int) * 1073741824; omega
        exact Int.ofNat_lt.mp h1
      have h2t_ge4 := fp_mul_ge_pow2 .f64 (by decide) 2 (FP.ofInt .f64 2) (FP.abs x) 30 h2r.1 habs.1 (by decide)
        (by decide) (by decide) h2t_cap
        (by rw [h2r.2.2]; dsimp only; simp only [show (0 : Int) ≤ 2 by decide, ite_true, Int.natCast_mul, natCast_ofNat_int]
            change 4 * (2251799813685248 * ((FP.abs x).toRat.2 : Int)) ≤ _; omega)
      simp only [show (0 : Int) ≤ 2 by decide, ite_true] at h2t_ge4
      have h2t_err := fp_mul_err .f64 (by decide) (FP.ofInt .f64 2) (FP.abs x) 30 h2r.1 habs.1 (by decide) h2t_cap
      have h2t_le30 : twoT.toRat.1 ≤ 1073741824 * (twoT.toRat.2 : Int) := by
        have h4_raw := h2t_err.2.2.2
        rw [h2r.2.2] at h4_raw; dsimp only at h4_raw
        have h4 : ((Int.natAbs (twoT.toRat.1 * ((2251799813685248 * (FP.abs x).toRat.2 : Nat) : Int) -
            4503599627370496 * (FP.abs x).toRat.1 * (twoT.toRat.2 : Int)) * 2 ^ 51 : Nat) : Int) ≤
            ((2251799813685248 * (FP.abs x).toRat.2 * twoT.toRat.2 * 2 ^ 30 : Nat) : Int) := Int.ofNat_le.mpr h4_raw
        rw [Int.natCast_mul] at h4
        have hle := Int.le_natAbs (a := twoT.toRat.1 * ((2251799813685248 * (FP.abs x).toRat.2 : Nat) : Int) -
          4503599627370496 * (FP.abs x).toRat.1 * (twoT.toRat.2 : Int))
        have hmul := Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg (2 ^ 51))
        have h6 := Int.le_trans hmul h4
        simp only [Int.natCast_mul, show ((2 ^ 51 : Nat) : Int) = 2251799813685248 by decide,
          show ((2 ^ 30 : Nat) : Int) = 1073741824 by decide, natCast_2251799813685248, natCast_ofNat_int] at h6
        have h5 := Int.mul_le_mul_of_nonneg_right ha_lt28 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4503599627370496) (Int.natCast_nonneg twoT.toRat.2))
        have hcomb : twoT.toRat.1 * (2251799813685248 * ((FP.abs x).toRat.2 : Int)) ≤
            1073741824 * (twoT.toRat.2 : Int) * (2251799813685248 * ((FP.abs x).toRat.2 : Int)) := by
          have hA : (FP.abs x).toRat.1 * (4503599627370496 * (twoT.toRat.2 : Int)) = 4503599627370496 * (FP.abs x).toRat.1 * (twoT.toRat.2 : Int) := by ac_rfl
          have hB : 268435456 * ((FP.abs x).toRat.2 : Int) * (4503599627370496 * (twoT.toRat.2 : Int)) =
              536870912 * (2251799813685248 * ((FP.abs x).toRat.2 : Int) * (twoT.toRat.2 : Int)) := by
            calc 268435456 * ((FP.abs x).toRat.2 : Int) * (4503599627370496 * (twoT.toRat.2 : Int))
                = (268435456 * 4503599627370496) * (((FP.abs x).toRat.2 : Int) * (twoT.toRat.2 : Int)) := by ac_rfl
              _ = (536870912 * 2251799813685248) * (((FP.abs x).toRat.2 : Int) * (twoT.toRat.2 : Int)) := by
                  rw [show (268435456 : Int) * 4503599627370496 = 536870912 * 2251799813685248 by decide]
              _ = 536870912 * (2251799813685248 * ((FP.abs x).toRat.2 : Int) * (twoT.toRat.2 : Int)) := by ac_rfl
          have hC : 1073741824 * (twoT.toRat.2 : Int) * (2251799813685248 * ((FP.abs x).toRat.2 : Int)) =
              1073741824 * (2251799813685248 * ((FP.abs x).toRat.2 : Int) * (twoT.toRat.2 : Int)) := by ac_rfl
          have hnn_p : 0 ≤ 2251799813685248 * ((FP.abs x).toRat.2 : Int) * (twoT.toRat.2 : Int) :=
            Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
          rw [hA, hB] at h5; rw [Int.sub_mul] at h6; rw [hC]; omega
        exact Int.le_of_mul_le_mul_right hcomb (Int.mul_pos (by decide) hda)
      let arg := FP.add twoT invd
      have harg_cap : (twoT.toRat.1 * (invd.toRat.2 : Int) + invd.toRat.1 * (twoT.toRat.2 : Int)).natAbs <
          twoT.toRat.2 * invd.toRat.2 * 2 ^ 31 := by
        have h1 := Int.mul_le_mul_of_nonneg_right h2t_le30 (Int.natCast_nonneg invd.toRat.2)
        have h2 := Int.mul_le_mul_of_nonneg_right hinvd_le1 (Int.natCast_nonneg twoT.toRat.2)
        have hnn : 0 ≤ twoT.toRat.1 * (invd.toRat.2 : Int) + invd.toRat.1 * (twoT.toRat.2 : Int) :=
          Int.add_nonneg (Int.mul_nonneg ((finite_numerator_sign twoT h2t_ge4.1).1 h2t_ge4.2.1) (Int.natCast_nonneg _))
            (Int.mul_nonneg hinvd_nn (Int.natCast_nonneg _))
        have hpos := Int.mul_pos (Int.natCast_pos.mpr (finite_den_pos twoT h2t_ge4.1)) (Int.natCast_pos.mpr (finite_den_pos invd hinvd_err.1))
        have hI : ((twoT.toRat.1 * (invd.toRat.2 : Int) + invd.toRat.1 * (twoT.toRat.2 : Int)).natAbs : Int) <
            ((twoT.toRat.2 * invd.toRat.2 * 2 ^ 31 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg hnn, Int.natCast_mul, Int.natCast_mul]
          have hA : 1073741824 * (twoT.toRat.2 : Int) * (invd.toRat.2 : Int) = 1073741824 * ((twoT.toRat.2 : Int) * (invd.toRat.2 : Int)) := by ac_rfl
          have hB : (invd.toRat.2 : Int) * (twoT.toRat.2 : Int) = (twoT.toRat.2 : Int) * (invd.toRat.2 : Int) := by ac_rfl
          change _ < _ * 2147483648; omega
        exact Int.ofNat_lt.mp hI
      have harg_ge2 := fp_add_ge_pow2 .f64 (by decide) 1 twoT invd 31 h2t_ge4.1 hinvd_err.1 (by decide)
        (by decide) (by decide) harg_cap
        (by
          simp only [show (0 : Int) ≤ 1 by decide, ite_true, Int.natCast_mul]
          have h4t : 4 * (twoT.toRat.2 : Int) ≤ twoT.toRat.1 := h2t_ge4.2.2
          have h1 := Int.mul_le_mul_of_nonneg_right h4t (Int.natCast_nonneg invd.toRat.2)
          have h2 := Int.mul_nonneg hinvd_nn (Int.natCast_nonneg twoT.toRat.2)
          have hA : 4 * (twoT.toRat.2 : Int) * (invd.toRat.2 : Int) = 4 * ((twoT.toRat.2 : Int) * (invd.toRat.2 : Int)) := by ac_rfl
          change 2 * ((twoT.toRat.2 : Int) * (invd.toRat.2 : Int)) ≤ _; omega)
      simp only [show (0 : Int) ≤ 1 by decide, ite_true] at harg_ge2
      obtain ⟨w, hw_eq, hw_fin, _, _⟩ := log64_ge_two arg harg_ge2.1 harg_ge2.2.1 harg_ge2.2.2
      dsimp only [inverseSourceLogCalls]
      dsimp only [arg] at hw_eq
      rw [hw_eq]
      have hcs := copysign_props .f64 (by decide) w x hw_fin
      exact ⟨FP.copysign w x, rfl, hcs.1, hcs.2.1⟩
    · simp only [Bool.eq_false_iff.mpr hlt28, Bool.false_eq_true, ite_false]
      obtain ⟨w, hw_eq, hw_fin, hw_s, hw_le⟩ := log64_ge_two (FP.abs x) habs.1 habs.2.1 ha_ge2
      have hln2 : InBand 693 694 1000 ahLn264 := by decide
      have hw_nn := (finite_numerator_sign w hw_fin).1 hw_s
      have hw_band : InBand 0 1024000 1000 w := ⟨hw_fin, by omega, by omega⟩
      have hsum := inBand_add .f64 (by decide) 0 1024000 693 694 1000 11 w ahLn264
        hw_band hln2 (by decide) (by decide) (by decide) (by decide) (by decide)
      dsimp only [inverseSourceLogCalls]
      rw [hw_eq]
      have hcs := copysign_props .f64 (by decide) (FP.add w ahLn264) x hsum.1
      exact ⟨FP.copysign (FP.add w ahLn264) x, rfl, hcs.1, hcs.2.1⟩

theorem asinh32_finite (x : F32) (hx : x.isfinite = true) :
    ∃ y, JuliaLean.base.special.hyperbolic.asinh inverseSourceLogCalls (.f32 x) = .ok (.f32 y) ∧
      y.isfinite = true ∧ y.signbit = x.signbit := by
  obtain ⟨y, hy, hfin, hs⟩ := asinh32_body_finite x hx
  exact ⟨y, by unfold JuliaLean.base.special.hyperbolic.asinh; simp [Bind.bind, Except.bind, Pure.pure, Except.pure, hy], hfin, hs⟩

theorem asinh64_finite (x : F64) (hx : x.isfinite = true) :
    ∃ y, JuliaLean.base.special.hyperbolic.asinh inverseSourceLogCalls (.f64 x) = .ok (.f64 y) ∧
      y.isfinite = true ∧ y.signbit = x.signbit := by
  obtain ⟨y, hy, hfin, hs⟩ := asinh64_body_finite x hx
  exact ⟨y, by unfold JuliaLean.base.special.hyperbolic.asinh; simp [Bind.bind, Except.bind, Pure.pure, Except.pure, hy], hfin, hs⟩

private theorem acosh32_body_gt_one (x : F32) (hx : x.isfinite = true)
    (hgt : FP.lt (FP.ofInt .f32 1) x = true) :
    ∃ y, (hyperConst acosh32Body) inverseSourceLogCalls x = .ok y ∧
      y.isfinite = true ∧ y.signbit = false := by
  have hxn := UnitValue.finite_not_nan x hx
  have hdx := Int.natCast_pos.mpr (finite_den_pos x hx)
  have hxs : x.signbit = false := by
    cases hs : x.signbit
    · rfl
    · unfold FP.lt Fl.lt at hgt
      simp [show (FP.ofInt .f32 1).isnan = false by decide, hxn,
        show (FP.ofInt .f32 1).signbit = false by decide, hs] at hgt
  have h1b_lt : (FP.ofInt .f32 1).toBits < x.toBits :=
    (FloatOrdering.nonnegative_lt_iff (FP.ofInt .f32 1) x (by decide) hxn (by decide) hxs).mp hgt
  have hlt1_f : FP.lt x (FP.ofInt .f32 1) = false := by
    cases h : FP.lt x (FP.ofInt .f32 1)
    · rfl
    · have := (FloatOrdering.nonnegative_lt_iff x (FP.ofInt .f32 1) hxn (by decide) hxs (by decide)).mp h; omega
  have heq1_f : FP.eq x (FP.ofInt .f32 1) = false := by
    cases h : FP.eq x (FP.ofInt .f32 1)
    · rfl
    · unfold FP.eq Fl.eq at h
      simp [hxn, show (FP.ofInt .f32 1).isnan = false by decide,
        show (FP.ofInt .f32 1).iszero = false by decide] at h
      omega
  have hx_gt1 : (x.toRat.2 : Int) < x.toRat.1 := by
    have hnext : (FP.lit .f32 0x3f800001).toBits ≤ x.toBits := by
      have h1b : (FP.ofInt .f32 1).toBits = 0x3f800000 := by decide
      change 0x3f800001 ≤ x.toBits; omega
    have hr := nonneg_rat_ge_of_bits_ge .f32 x (FP.lit .f32 0x3f800001) hx hxs (by decide) (by decide) hnext
    have hcr : (FP.lit .f32 0x3f800001).toRat = (8388609, 8388608) := by decide
    rw [hcr] at hr; dsimp only at hr; omega
  have h1r : (FP.ofInt .f32 1).isfinite = true ∧ (FP.ofInt .f32 1).signbit = false ∧
      (FP.ofInt .f32 1).toRat = (8388608, 8388608) := by decide
  have h2r : (FP.ofInt .f32 2).isfinite = true ∧ (FP.ofInt .f32 2).signbit = false ∧
      (FP.ofInt .f32 2).toRat = (8388608, 4194304) := by decide
  unfoldHyper acosh32Body
  simp only [FP.isnan, hxn, hlt1_f, heq1_f, Bool.false_eq_true, ite_false, Bind.bind, Except.bind, Pure.pure, Except.pure]
  by_cases hlt2 : FP.lt x (FP.ofInt .f32 2) = true
  · simp only [hlt2, ite_true]
    have hlt2b := (FloatOrdering.nonnegative_lt_iff x (FP.ofInt .f32 2) hxn (by decide) hxs (by decide)).mp hlt2
    have hx_le2 : x.toRat.1 ≤ 2 * (x.toRat.2 : Int) := by
      have hr := nonneg_rat_le_of_bits_le .f32 x (FP.ofInt .f32 2) hx hxs (by decide) (by decide) (Nat.le_of_lt hlt2b)
      rw [h2r.2.2] at hr; dsimp only at hr; omega
    let t := FP.sub x (FP.ofInt .f32 1)
    have ht_cap : (x.toRat.1 * ((FP.ofInt .f32 1).toRat.2 : Int) -
        (FP.ofInt .f32 1).toRat.1 * (x.toRat.2 : Int)).natAbs <
        x.toRat.2 * (FP.ofInt .f32 1).toRat.2 * 2 ^ 1 := by
      rw [h1r.2.2]; dsimp only
      have h1 : ((x.toRat.1 * 8388608 - 8388608 * (x.toRat.2 : Int)).natAbs : Int) <
          ((x.toRat.2 * 8388608 * 2 : Nat) : Int) := by
        rw [Int.natAbs_of_nonneg (by omega), Int.natCast_mul, Int.natCast_mul, natCast_ofNat_int]; omega
      exact Int.ofNat_lt.mp h1
    have ht_err := fp_sub_err .f32 (by decide) x (FP.ofInt .f32 1) 1 hx h1r.1 (by decide) ht_cap
    have ht_s : t.signbit = false := ht_err.2.1 (by rw [h1r.2.2]; dsimp only; omega)
    have ht_nn := (finite_numerator_sign t ht_err.1).1 ht_s
    have ht_band : InBand 0 1001 1000 t := by
      have hb := inBand_from_err (x.toRat.1 * ((FP.ofInt .f32 1).toRat.2 : Int) -
          (FP.ofInt .f32 1).toRat.1 * (x.toRat.2 : Int)) (x.toRat.2 * (FP.ofInt .f32 1).toRat.2)
          1000 1 0 1000 t ht_err.1 (Nat.mul_pos (finite_den_pos x hx) (by rw [h1r.2.2]; decide)) (by decide)
        (by dsimp only [t]; change _ * 2 ^ 22 ≤ _; exact ht_err.2.2.2) (by decide)
        (by rw [h1r.2.2]; dsimp only; simp only [Int.natCast_mul, natCast_ofNat_int]; omega)
        (by rw [h1r.2.2]; dsimp only; simp only [Int.natCast_mul, natCast_ofNat_int]; omega)
      exact ⟨ht_err.1, by omega, by have := hb.2.2; omega⟩
    have h2_band : InBand 2000 2000 1000 (FP.ofInt .f32 2) := by decide
    have h2t := (inBand_mul_nonneg .f32 (by decide) 2000 2000 0 1001 0 2002 1000 3 (FP.ofInt .f32 2) t
      h2_band ht_band (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).weaken
      (lo' := -1) (hi' := 2003) (by decide) (by decide)
    have h2t_s : (FP.mul (FP.ofInt .f32 2) t).signbit = false :=
      (fp_mul_sign_exact .f32 (by decide) (FP.ofInt .f32 2) t h2r.1 ht_err.1).trans (by rw [h2r.2.1, ht_s]; rfl)
    have ht2 := (inBand_mul_nonneg .f32 (by decide) 0 1001 0 1001 0 1003 1000 3 t t
      ht_band ht_band (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).weaken
      (lo' := -1) (hi' := 1004) (by decide) (by decide)
    have ht2_s : (FP.mul t t).signbit = false :=
      (fp_mul_sign_exact .f32 (by decide) t t ht_err.1 ht_err.1).trans (by rw [ht_s]; rfl)
    let u := FP.add (FP.mul (FP.ofInt .f32 2) t) (FP.mul t t)
    have hu_band := inBand_add .f32 (by decide) (-1) 2003 (-1) 1004 1000 4 _ _ h2t ht2
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu_s : u.signbit = false := by
      have h2tnn := (finite_numerator_sign _ h2t.1).1 h2t_s
      have ht2nn := (finite_numerator_sign _ ht2.1).1 ht2_s
      have hcap : ((FP.mul (FP.ofInt .f32 2) t).toRat.1 * ((FP.mul t t).toRat.2 : Int) +
          (FP.mul t t).toRat.1 * ((FP.mul (FP.ofInt .f32 2) t).toRat.2 : Int)).natAbs <
          (FP.mul (FP.ofInt .f32 2) t).toRat.2 * (FP.mul t t).toRat.2 * 2 ^ 4 := by
        have h2t_hi : 1000 * (FP.mul (FP.ofInt .f32 2) t).toRat.1 ≤ 2003 * ((FP.mul (FP.ofInt .f32 2) t).toRat.2 : Int) := h2t.2.2
        have ht2_hi : 1000 * (FP.mul t t).toRat.1 ≤ 1004 * ((FP.mul t t).toRat.2 : Int) := ht2.2.2
        have h1 := Int.mul_le_mul_of_nonneg_right h2t_hi (Int.natCast_nonneg (FP.mul t t).toRat.2)
        have h2 := Int.mul_le_mul_of_nonneg_right ht2_hi (Int.natCast_nonneg (FP.mul (FP.ofInt .f32 2) t).toRat.2)
        have hnn : 0 ≤ (FP.mul (FP.ofInt .f32 2) t).toRat.1 * ((FP.mul t t).toRat.2 : Int) +
            (FP.mul t t).toRat.1 * ((FP.mul (FP.ofInt .f32 2) t).toRat.2 : Int) :=
          Int.add_nonneg (Int.mul_nonneg h2tnn (Int.natCast_nonneg _)) (Int.mul_nonneg ht2nn (Int.natCast_nonneg _))
        have hpos := Int.mul_pos (Int.natCast_pos.mpr (finite_den_pos _ h2t.1)) (Int.natCast_pos.mpr (finite_den_pos _ ht2.1))
        have hI : (((FP.mul (FP.ofInt .f32 2) t).toRat.1 * ((FP.mul t t).toRat.2 : Int) +
            (FP.mul t t).toRat.1 * ((FP.mul (FP.ofInt .f32 2) t).toRat.2 : Int)).natAbs : Int) <
            (((FP.mul (FP.ofInt .f32 2) t).toRat.2 * (FP.mul t t).toRat.2 * 16 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg hnn, Int.natCast_mul, Int.natCast_mul, natCast_ofNat_int]
          have hA : 2003 * ((FP.mul (FP.ofInt .f32 2) t).toRat.2 : Int) * ((FP.mul t t).toRat.2 : Int) = 2003 * (((FP.mul (FP.ofInt .f32 2) t).toRat.2 : Int) * ((FP.mul t t).toRat.2 : Int)) := by ac_rfl
          have hB : 1004 * ((FP.mul t t).toRat.2 : Int) * ((FP.mul (FP.ofInt .f32 2) t).toRat.2 : Int) = 1004 * (((FP.mul (FP.ofInt .f32 2) t).toRat.2 : Int) * ((FP.mul t t).toRat.2 : Int)) := by ac_rfl
          have hC : 1000 * (FP.mul (FP.ofInt .f32 2) t).toRat.1 * ((FP.mul t t).toRat.2 : Int) = 1000 * ((FP.mul (FP.ofInt .f32 2) t).toRat.1 * ((FP.mul t t).toRat.2 : Int)) := by ac_rfl
          have hD : 1000 * (FP.mul t t).toRat.1 * ((FP.mul (FP.ofInt .f32 2) t).toRat.2 : Int) = 1000 * ((FP.mul t t).toRat.1 * ((FP.mul (FP.ofInt .f32 2) t).toRat.2 : Int)) := by ac_rfl
          rw [hA, hC] at h1; rw [hB, hD] at h2; omega
        exact Int.ofNat_lt.mp hI
      exact (fp_add_err .f32 (by decide) _ _ 4 h2t.1 ht2.1 (by decide) hcap).2.2.1
        (Int.add_nonneg (Int.mul_nonneg h2tnn (Int.natCast_nonneg _)) (Int.mul_nonneg ht2nn (Int.natCast_nonneg _)))
        h2t_s ht2_s
    have hu_lt16 : u.toRat.1 < ((2 ^ (2 * 2) : Nat) : Int) * (u.toRat.2 : Int) := by
      have := Int.natCast_pos.mpr (finite_den_pos u hu_band.1)
      have hu_hi : 1000 * u.toRat.1 ≤ 3008 * (u.toRat.2 : Int) := hu_band.2.2
      change u.toRat.1 < 16 * (u.toRat.2 : Int); omega
    let s := FP.sqrtLlvm u
    have hs := sqrtLlvm_bounds .f32 (by decide) u hu_band.1 hu_s
    have hs_le4 : s.toRat.1 ≤ 4 * (s.toRat.2 : Int) := by
      have h := hs.2.2.2 2 (by decide) hu_lt16
      simpa only [show ((2 ^ 2 : Nat) : Int) = 4 by decide] using h
    have hs_nn := (finite_numerator_sign s hs.1).1 hs.2.1
    have hs_band : InBand 0 4000 1000 s := ⟨hs.1, by omega, by omega⟩
    let arg := FP.add t s
    have harg_band := inBand_add .f32 (by decide) 0 1001 0 4000 1000 4 t s ht_band hs_band
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have harg_s : arg.signbit = false := by
      have hcap : (t.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (t.toRat.2 : Int)).natAbs < t.toRat.2 * s.toRat.2 * 2 ^ 4 := by
        have ht_hi : 1000 * t.toRat.1 ≤ 1001 * (t.toRat.2 : Int) := ht_band.2.2
        have hs_hi : 1000 * s.toRat.1 ≤ 4000 * (s.toRat.2 : Int) := hs_band.2.2
        have h1 := Int.mul_le_mul_of_nonneg_right ht_hi (Int.natCast_nonneg s.toRat.2)
        have h2 := Int.mul_le_mul_of_nonneg_right hs_hi (Int.natCast_nonneg t.toRat.2)
        have hnn : 0 ≤ t.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (t.toRat.2 : Int) :=
          Int.add_nonneg (Int.mul_nonneg ht_nn (Int.natCast_nonneg _)) (Int.mul_nonneg hs_nn (Int.natCast_nonneg _))
        have hpos := Int.mul_pos (Int.natCast_pos.mpr (finite_den_pos t ht_err.1)) (Int.natCast_pos.mpr (finite_den_pos s hs.1))
        have hI : ((t.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (t.toRat.2 : Int)).natAbs : Int) < ((t.toRat.2 * s.toRat.2 * 16 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg hnn, Int.natCast_mul, Int.natCast_mul, natCast_ofNat_int]
          have hA : 1001 * (t.toRat.2 : Int) * (s.toRat.2 : Int) = 1001 * ((t.toRat.2 : Int) * (s.toRat.2 : Int)) := by ac_rfl
          have hB : 4000 * (s.toRat.2 : Int) * (t.toRat.2 : Int) = 4000 * ((t.toRat.2 : Int) * (s.toRat.2 : Int)) := by ac_rfl
          have hC : 1000 * t.toRat.1 * (s.toRat.2 : Int) = 1000 * (t.toRat.1 * (s.toRat.2 : Int)) := by ac_rfl
          have hD : 1000 * s.toRat.1 * (t.toRat.2 : Int) = 1000 * (s.toRat.1 * (t.toRat.2 : Int)) := by ac_rfl
          rw [hA, hC] at h1; rw [hB, hD] at h2; omega
        exact Int.ofNat_lt.mp hI
      exact (fp_add_err .f32 (by decide) t s 4 ht_err.1 hs.1 (by decide) hcap).2.2.1
        (Int.add_nonneg (Int.mul_nonneg ht_nn (Int.natCast_nonneg _)) (Int.mul_nonneg hs_nn (Int.natCast_nonneg _)))
        ht_s hs.2.1
    obtain ⟨y, hy_eq, hy_fin, hy_s, _⟩ := log1p32_nonneg_le_eight arg harg_band.1 harg_s
      (by have harg_hi : 1000 * arg.toRat.1 ≤ 5002 * (arg.toRat.2 : Int) := harg_band.2.2; omega)
    exact ⟨y, hy_eq, hy_fin, hy_s⟩
  · simp only [Bool.eq_false_iff.mpr hlt2, Bool.false_eq_true, ite_false]
    have hx_ge2 : 2 * (x.toRat.2 : Int) ≤ x.toRat.1 := by
      have h2b : (FP.ofInt .f32 2).toBits ≤ x.toBits := by
        refine Classical.byContradiction (fun hlt => ?_)
        exact hlt2 ((FloatOrdering.nonnegative_lt_iff x (FP.ofInt .f32 2) hxn (by decide) hxs (by decide)).mpr (by omega))
      have hr := nonneg_rat_ge_of_bits_ge .f32 x (FP.ofInt .f32 2) hx hxs (by decide) (by decide) h2b
      rw [h2r.2.2] at hr; dsimp only at hr; omega
    by_cases hlt28 : FP.lt x (FP.ofInt .f32 268435456) = true
    · simp only [hlt28, ite_true]
      have hlt28b := (FloatOrdering.nonnegative_lt_iff x (FP.ofInt .f32 268435456) hxn (by decide) hxs (by decide)).mp hlt28
      have hx_le28 : x.toRat.1 ≤ 268435456 * (x.toRat.2 : Int) := by
        have hr := nonneg_rat_le_of_bits_le .f32 x (FP.ofInt .f32 268435456) hx hxs (by decide) (by decide) (Nat.le_of_lt hlt28b)
        have h28r : (FP.ofInt .f32 268435456).toRat = (268435456, 1) := by decide
        rw [h28r] at hr; dsimp only at hr; omega
      have hsq_ge4 : 4 * ((x.toRat.2 * x.toRat.2 : Nat) : Int) ≤ x.toRat.1 * x.toRat.1 := by
        rw [Int.natCast_mul]
        have h1 := Int.mul_le_mul hx_ge2 hx_ge2 (by omega) (by omega)
        have h2 : 2 * (x.toRat.2 : Int) * (2 * (x.toRat.2 : Int)) = 4 * ((x.toRat.2 : Int) * (x.toRat.2 : Int)) := by
          rw [show (4 : Int) = 2 * 2 by decide]; ac_rfl
        omega
      have hsq_le56 : x.toRat.1 * x.toRat.1 ≤ 72057594037927936 * ((x.toRat.2 * x.toRat.2 : Nat) : Int) := by
        rw [Int.natCast_mul]
        have h1 := Int.mul_le_mul hx_le28 hx_le28 (by omega) (by omega)
        have h2 : 268435456 * (x.toRat.2 : Int) * (268435456 * (x.toRat.2 : Int)) =
            72057594037927936 * ((x.toRat.2 : Int) * (x.toRat.2 : Int)) := by
          rw [show (72057594037927936 : Int) = 268435456 * 268435456 by decide]; ac_rfl
        omega
      let t := FP.mul x x
      have ht_cap : (x.toRat.1 * x.toRat.1).natAbs < x.toRat.2 * x.toRat.2 * 2 ^ 57 := by
        have hpos := Int.mul_pos hdx hdx
        have h1 : ((x.toRat.1 * x.toRat.1).natAbs : Int) < ((x.toRat.2 * x.toRat.2 * 2 ^ 57 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg (by omega), Int.natCast_mul, Int.natCast_mul]
          rw [Int.natCast_mul] at hsq_le56; change _ < _ * 144115188075855872; omega
        exact Int.ofNat_lt.mp h1
      have ht_ge4 := fp_mul_ge_pow2 .f32 (by decide) 2 x x 57 hx hx (by decide) (by decide) (by decide) ht_cap
        (by simp only [show (0 : Int) ≤ 2 by decide, ite_true]; exact hsq_ge4)
      simp only [show (0 : Int) ≤ 2 by decide, ite_true] at ht_ge4
      have ht_err := fp_mul_err .f32 (by decide) x x 57 hx hx (by decide) ht_cap
      have ht_le57 : t.toRat.1 ≤ 144115188075855872 * (t.toRat.2 : Int) := by
        have h4 : ((Int.natAbs (t.toRat.1 * ((x.toRat.2 * x.toRat.2 : Nat) : Int) -
            (x.toRat.1 * x.toRat.1) * (t.toRat.2 : Int)) * 2 ^ 22 : Nat) : Int) ≤
            (((x.toRat.2 * x.toRat.2) * t.toRat.2 * 2 ^ 57 : Nat) : Int) := Int.ofNat_le.mpr ht_err.2.2.2
        rw [Int.natCast_mul] at h4
        have h5 := Int.mul_le_mul_of_nonneg_right hsq_le56 (Int.natCast_nonneg t.toRat.2)
        have hle := Int.le_natAbs (a := t.toRat.1 * ((x.toRat.2 * x.toRat.2 : Nat) : Int) -
          (x.toRat.1 * x.toRat.1) * (t.toRat.2 : Int))
        have hmul := Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg (2 ^ 22))
        have h6 := Int.le_trans hmul h4
        simp only [Int.natCast_mul, show ((2 ^ 22 : Nat) : Int) = 4194304 by decide,
          show ((2 ^ 57 : Nat) : Int) = 144115188075855872 by decide] at h6
        rw [Int.natCast_mul] at h5
        have hcomb : t.toRat.1 * ((x.toRat.2 : Int) * (x.toRat.2 : Int)) ≤
            144115188075855872 * (t.toRat.2 : Int) * ((x.toRat.2 : Int) * (x.toRat.2 : Int)) := by
          have hA : 72057594037927936 * ((x.toRat.2 : Int) * (x.toRat.2 : Int)) * (t.toRat.2 : Int) =
              (x.toRat.2 : Int) * (x.toRat.2 : Int) * (t.toRat.2 : Int) * 72057594037927936 := by ac_rfl
          have hB : 144115188075855872 * (t.toRat.2 : Int) * ((x.toRat.2 : Int) * (x.toRat.2 : Int)) =
              (x.toRat.2 : Int) * (x.toRat.2 : Int) * (t.toRat.2 : Int) * 144115188075855872 := by ac_rfl
          have hnn_p : 0 ≤ (x.toRat.2 : Int) * (x.toRat.2 : Int) * (t.toRat.2 : Int) :=
            Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
          rw [hA] at h5; rw [Int.sub_mul] at h6; rw [hB]; omega
        exact Int.le_of_mul_le_mul_right hcomb (Int.mul_pos hdx hdx)
      let u := FP.sub t (FP.ofInt .f32 1)
      have hu_cap : (t.toRat.1 * ((FP.ofInt .f32 1).toRat.2 : Int) -
          (FP.ofInt .f32 1).toRat.1 * (t.toRat.2 : Int)).natAbs <
          t.toRat.2 * (FP.ofInt .f32 1).toRat.2 * 2 ^ 58 := by
        rw [h1r.2.2]; dsimp only
        have hpos := Int.natCast_pos.mpr (finite_den_pos t ht_ge4.1)
        have h4t : 4 * (t.toRat.2 : Int) ≤ t.toRat.1 := ht_ge4.2.2
        have h1 : ((t.toRat.1 * 8388608 - 8388608 * (t.toRat.2 : Int)).natAbs : Int) <
            ((t.toRat.2 * 8388608 * 2 ^ 58 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg (by omega), Int.natCast_mul, Int.natCast_mul, natCast_ofNat_int]
          change _ < (t.toRat.2 : Int) * 8388608 * 288230376151711744; omega
        exact Int.ofNat_lt.mp h1
      have hu_err := fp_sub_err .f32 (by decide) t (FP.ofInt .f32 1) 58 ht_ge4.1 h1r.1 (by decide) hu_cap
      have hu_s : u.signbit = false := hu_err.2.1 (by rw [h1r.2.2]; dsimp only; have := Int.natCast_pos.mpr (finite_den_pos t ht_ge4.1); have : 4 * (t.toRat.2 : Int) ≤ t.toRat.1 := ht_ge4.2.2; omega)
      have hu_lt58 : u.toRat.1 < ((2 ^ (2 * 29) : Nat) : Int) * (u.toRat.2 : Int) := by
        have h4_raw := hu_err.2.2.2
        rw [h1r.2.2] at h4_raw; dsimp only at h4_raw
        have h4 : ((Int.natAbs (u.toRat.1 * ((t.toRat.2 * 8388608 : Nat) : Int) -
            (t.toRat.1 * 8388608 - 8388608 * (t.toRat.2 : Int)) * (u.toRat.2 : Int)) * 2 ^ 22 : Nat) : Int) ≤
            ((t.toRat.2 * 8388608 * u.toRat.2 * 2 ^ 58 : Nat) : Int) := Int.ofNat_le.mpr h4_raw
        rw [Int.natCast_mul] at h4
        have hle := Int.le_natAbs (a := u.toRat.1 * ((t.toRat.2 * 8388608 : Nat) : Int) -
          (t.toRat.1 * 8388608 - 8388608 * (t.toRat.2 : Int)) * (u.toRat.2 : Int))
        have hmul := Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg (2 ^ 22))
        have h6 := Int.le_trans hmul h4
        simp only [Int.natCast_mul, show ((2 ^ 22 : Nat) : Int) = 4194304 by decide,
          show ((2 ^ 58 : Nat) : Int) = 288230376151711744 by decide, natCast_8388608, natCast_ofNat_int] at h6
        have h5 := Int.mul_le_mul_of_nonneg_right ht_le57 (Int.mul_nonneg (by decide : (0 : Int) ≤ 8388608) (Int.natCast_nonneg u.toRat.2))
        have hpos_t := Int.natCast_pos.mpr (finite_den_pos t ht_ge4.1)
        have hpos_u := Int.natCast_pos.mpr (finite_den_pos u hu_err.1)
        have hlt : u.toRat.1 * ((t.toRat.2 : Int) * 8388608) <
            288230376151711744 * (u.toRat.2 : Int) * ((t.toRat.2 : Int) * 8388608) := by
          have hA : t.toRat.1 * (8388608 * (u.toRat.2 : Int)) = t.toRat.1 * 8388608 * (u.toRat.2 : Int) := by ac_rfl
          have hB : 144115188075855872 * (t.toRat.2 : Int) * (8388608 * (u.toRat.2 : Int)) =
              144115188075855872 * ((t.toRat.2 : Int) * 8388608 * (u.toRat.2 : Int)) := by ac_rfl
          have hC : 8388608 * (t.toRat.2 : Int) * (u.toRat.2 : Int) = (t.toRat.2 : Int) * 8388608 * (u.toRat.2 : Int) := by ac_rfl
          have hD : 288230376151711744 * (u.toRat.2 : Int) * ((t.toRat.2 : Int) * 8388608) =
              288230376151711744 * ((t.toRat.2 : Int) * 8388608 * (u.toRat.2 : Int)) := by ac_rfl
          have hpos_p : 0 < (t.toRat.2 : Int) * 8388608 * (u.toRat.2 : Int) :=
            Int.mul_pos (Int.mul_pos hpos_t (by decide)) hpos_u
          rw [hA, hB] at h5; simp only [Int.sub_mul] at h6; rw [hC] at h6; rw [hD]; omega
        change u.toRat.1 < 288230376151711744 * (u.toRat.2 : Int)
        exact Int.lt_of_mul_lt_mul_right hlt (Int.mul_nonneg (Int.le_of_lt hpos_t) (by decide))
      let s := FP.sqrtLlvm u
      have hs := sqrtLlvm_bounds .f32 (by decide) u hu_err.1 hu_s
      have hs_le29 : s.toRat.1 ≤ 536870912 * (s.toRat.2 : Int) := by
        have h := hs.2.2.2 29 (by decide) hu_lt58
        simpa only [show ((2 ^ 29 : Nat) : Int) = 536870912 by decide] using h
      have hs_nn := (finite_numerator_sign s hs.1).1 hs.2.1
      let d := FP.add x s
      have hd_cap : (x.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (x.toRat.2 : Int)).natAbs < x.toRat.2 * s.toRat.2 * 2 ^ 30 := by
        have h1 := Int.mul_le_mul_of_nonneg_right hx_le28 (Int.natCast_nonneg s.toRat.2)
        have h2 := Int.mul_le_mul_of_nonneg_right hs_le29 (Int.natCast_nonneg x.toRat.2)
        have hnn : 0 ≤ x.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (x.toRat.2 : Int) :=
          Int.add_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg _)) (Int.mul_nonneg hs_nn (Int.natCast_nonneg _))
        have hpos := Int.mul_pos hdx (Int.natCast_pos.mpr (finite_den_pos s hs.1))
        have hI : ((x.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (x.toRat.2 : Int)).natAbs : Int) < ((x.toRat.2 * s.toRat.2 * 2 ^ 30 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg hnn, Int.natCast_mul, Int.natCast_mul]
          have hA : 268435456 * (x.toRat.2 : Int) * (s.toRat.2 : Int) = 268435456 * ((x.toRat.2 : Int) * (s.toRat.2 : Int)) := by ac_rfl
          have hB : 536870912 * (s.toRat.2 : Int) * (x.toRat.2 : Int) = 536870912 * ((x.toRat.2 : Int) * (s.toRat.2 : Int)) := by ac_rfl
          change _ < _ * 1073741824; omega
        exact Int.ofNat_lt.mp hI
      have hd_ge2 := fp_add_ge_pow2 .f32 (by decide) 1 x s 30 hx hs.1 (by decide) (by decide) (by decide) hd_cap
        (by
          simp only [show (0 : Int) ≤ 1 by decide, ite_true, Int.natCast_mul]
          have h1 := Int.mul_le_mul_of_nonneg_right hx_ge2 (Int.natCast_nonneg s.toRat.2)
          have h2 := Int.mul_nonneg hs_nn (Int.natCast_nonneg x.toRat.2)
          have hA : 2 * (x.toRat.2 : Int) * (s.toRat.2 : Int) = 2 * ((x.toRat.2 : Int) * (s.toRat.2 : Int)) := by ac_rfl
          change 2 * ((x.toRat.2 : Int) * (s.toRat.2 : Int)) ≤ _; omega)
      simp only [show (0 : Int) ≤ 1 by decide, ite_true] at hd_ge2
      have hd_pos : 0 < d.toRat.1 := by
        have := Int.natCast_pos.mpr (finite_den_pos d hd_ge2.1)
        have h2d : 2 * (d.toRat.2 : Int) ≤ d.toRat.1 := hd_ge2.2.2; omega
      let invd := FP.div (FP.ofInt .f32 1) d
      have hinvd_cap : ((FP.ofInt .f32 1).toRat.1 * (d.toRat.2 : Int)).natAbs <
          (FP.ofInt .f32 1).toRat.2 * d.toRat.1.natAbs * 2 ^ 1 := by
        rw [h1r.2.2]; dsimp only
        have hdAbs : (d.toRat.1.natAbs : Int) = d.toRat.1 := Int.natAbs_of_nonneg (Int.le_of_lt hd_pos)
        have hdd := Int.natCast_pos.mpr (finite_den_pos d hd_ge2.1)
        have h1 : ((8388608 * (d.toRat.2 : Int)).natAbs : Int) < ((8388608 * d.toRat.1.natAbs * 2 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg (by omega), Int.natCast_mul, Int.natCast_mul, hdAbs, natCast_ofNat_int]
          have := hd_ge2.2.2; change 2 * (d.toRat.2 : Int) ≤ d.toRat.1 at this; omega
        exact Int.ofNat_lt.mp h1
      have hinvd_err := fp_div_pos_err .f32 (by decide) (FP.ofInt .f32 1) d 1 h1r.1 hd_ge2.1 hd_pos (by decide) hinvd_cap
      have hinvd_s : invd.signbit = false := hinvd_err.2.1 (by rw [h1r.2.2]; decide)
      have hinvd_nn := (finite_numerator_sign invd hinvd_err.1).1 hinvd_s
      have hinvd_le1 : invd.toRat.1 ≤ (invd.toRat.2 : Int) := by
        have h4_raw := hinvd_err.2.2.2
        rw [h1r.2.2] at h4_raw; dsimp only at h4_raw
        have h4 : ((Int.natAbs (invd.toRat.1 * ((8388608 * d.toRat.1.natAbs : Nat) : Int) -
            8388608 * (d.toRat.2 : Int) * (invd.toRat.2 : Int)) * 2 ^ 22 : Nat) : Int) ≤
            ((8388608 * d.toRat.1.natAbs * invd.toRat.2 * 2 ^ 1 : Nat) : Int) := Int.ofNat_le.mpr h4_raw
        rw [Int.natCast_mul] at h4
        have hdAbs : (d.toRat.1.natAbs : Int) = d.toRat.1 := Int.natAbs_of_nonneg (Int.le_of_lt hd_pos)
        have hle := Int.le_natAbs (a := invd.toRat.1 * ((8388608 * d.toRat.1.natAbs : Nat) : Int) -
          8388608 * (d.toRat.2 : Int) * (invd.toRat.2 : Int))
        have hmul := Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg (2 ^ 22))
        have h6 := Int.le_trans hmul h4
        simp only [Int.natCast_mul, hdAbs, show ((2 ^ 22 : Nat) : Int) = 4194304 by decide,
          show ((2 ^ 1 : Nat) : Int) = 2 by decide, natCast_8388608, natCast_ofNat_int] at h6
        have h2d : 2 * (d.toRat.2 : Int) ≤ d.toRat.1 := hd_ge2.2.2
        have h5 := Int.mul_le_mul_of_nonneg_right h2d (Int.mul_nonneg (by decide : (0 : Int) ≤ 8388608) (Int.natCast_nonneg invd.toRat.2))
        have hcomb : invd.toRat.1 * (8388608 * d.toRat.1) ≤ (invd.toRat.2 : Int) * (8388608 * d.toRat.1) := by
          have hA : 2 * (d.toRat.2 : Int) * (8388608 * (invd.toRat.2 : Int)) = 2 * (8388608 * (d.toRat.2 : Int) * (invd.toRat.2 : Int)) := by ac_rfl
          have hB : d.toRat.1 * (8388608 * (invd.toRat.2 : Int)) = (invd.toRat.2 : Int) * (8388608 * d.toRat.1) := by ac_rfl
          have hC : 8388608 * d.toRat.1 * (invd.toRat.2 : Int) = (invd.toRat.2 : Int) * (8388608 * d.toRat.1) := by ac_rfl
          have hnn_p : 0 ≤ (invd.toRat.2 : Int) * (8388608 * d.toRat.1) :=
            Int.mul_nonneg (Int.natCast_nonneg _) (Int.mul_nonneg (by decide) (Int.le_of_lt hd_pos))
          rw [hA, hB] at h5; rw [hC, Int.sub_mul] at h6; omega
        exact Int.le_of_mul_le_mul_right hcomb (Int.mul_pos (by decide) hd_pos)
      let twoX := FP.mul (FP.ofInt .f32 2) x
      have h2x_cap : ((FP.ofInt .f32 2).toRat.1 * x.toRat.1).natAbs < (FP.ofInt .f32 2).toRat.2 * x.toRat.2 * 2 ^ 30 := by
        rw [h2r.2.2]; dsimp only
        have h1 : ((8388608 * x.toRat.1).natAbs : Int) < ((4194304 * x.toRat.2 * 2 ^ 30 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg (by omega), Int.natCast_mul, Int.natCast_mul, natCast_ofNat_int]
          change _ < 4194304 * (x.toRat.2 : Int) * 1073741824; omega
        exact Int.ofNat_lt.mp h1
      have h2x_ge4 := fp_mul_ge_pow2 .f32 (by decide) 2 (FP.ofInt .f32 2) x 30 h2r.1 hx (by decide) (by decide) (by decide) h2x_cap
        (by rw [h2r.2.2]; dsimp only; simp only [show (0 : Int) ≤ 2 by decide, ite_true, Int.natCast_mul, natCast_ofNat_int]
            change 4 * (4194304 * (x.toRat.2 : Int)) ≤ _; omega)
      simp only [show (0 : Int) ≤ 2 by decide, ite_true] at h2x_ge4
      have h2x_err := fp_mul_err .f32 (by decide) (FP.ofInt .f32 2) x 30 h2r.1 hx (by decide) h2x_cap
      have h2x_le30 : twoX.toRat.1 ≤ 1073741824 * (twoX.toRat.2 : Int) := by
        have h4_raw := h2x_err.2.2.2
        rw [h2r.2.2] at h4_raw; dsimp only at h4_raw
        have h4 : ((Int.natAbs (twoX.toRat.1 * ((4194304 * x.toRat.2 : Nat) : Int) -
            8388608 * x.toRat.1 * (twoX.toRat.2 : Int)) * 2 ^ 22 : Nat) : Int) ≤
            ((4194304 * x.toRat.2 * twoX.toRat.2 * 2 ^ 30 : Nat) : Int) := Int.ofNat_le.mpr h4_raw
        rw [Int.natCast_mul] at h4
        have hle := Int.le_natAbs (a := twoX.toRat.1 * ((4194304 * x.toRat.2 : Nat) : Int) - 8388608 * x.toRat.1 * (twoX.toRat.2 : Int))
        have hmul := Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg (2 ^ 22))
        have h6 := Int.le_trans hmul h4
        simp only [Int.natCast_mul, show ((2 ^ 22 : Nat) : Int) = 4194304 by decide,
          show ((2 ^ 30 : Nat) : Int) = 1073741824 by decide, natCast_4194304, natCast_ofNat_int] at h6
        have h5 := Int.mul_le_mul_of_nonneg_right hx_le28 (Int.mul_nonneg (by decide : (0 : Int) ≤ 8388608) (Int.natCast_nonneg twoX.toRat.2))
        have hcomb : twoX.toRat.1 * (4194304 * (x.toRat.2 : Int)) ≤ 1073741824 * (twoX.toRat.2 : Int) * (4194304 * (x.toRat.2 : Int)) := by
          have hA : x.toRat.1 * (8388608 * (twoX.toRat.2 : Int)) = 8388608 * x.toRat.1 * (twoX.toRat.2 : Int) := by ac_rfl
          have hB : 268435456 * (x.toRat.2 : Int) * (8388608 * (twoX.toRat.2 : Int)) =
              536870912 * (4194304 * (x.toRat.2 : Int) * (twoX.toRat.2 : Int)) := by
            calc 268435456 * (x.toRat.2 : Int) * (8388608 * (twoX.toRat.2 : Int))
                = (268435456 * 8388608) * ((x.toRat.2 : Int) * (twoX.toRat.2 : Int)) := by ac_rfl
              _ = (536870912 * 4194304) * ((x.toRat.2 : Int) * (twoX.toRat.2 : Int)) := by
                  rw [show (268435456 : Int) * 8388608 = 536870912 * 4194304 by decide]
              _ = 536870912 * (4194304 * (x.toRat.2 : Int) * (twoX.toRat.2 : Int)) := by ac_rfl
          have hC : 1073741824 * (twoX.toRat.2 : Int) * (4194304 * (x.toRat.2 : Int)) =
              1073741824 * (4194304 * (x.toRat.2 : Int) * (twoX.toRat.2 : Int)) := by ac_rfl
          have hnn_p : 0 ≤ 4194304 * (x.toRat.2 : Int) * (twoX.toRat.2 : Int) :=
            Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
          rw [hA, hB] at h5; rw [Int.sub_mul] at h6; rw [hC]; omega
        exact Int.le_of_mul_le_mul_right hcomb (Int.mul_pos (by decide) hdx)
      let arg := FP.sub twoX invd
      have harg_cap : (twoX.toRat.1 * (invd.toRat.2 : Int) - invd.toRat.1 * (twoX.toRat.2 : Int)).natAbs <
          twoX.toRat.2 * invd.toRat.2 * 2 ^ 31 := by
        have h4t : 4 * (twoX.toRat.2 : Int) ≤ twoX.toRat.1 := h2x_ge4.2.2
        have h1 := Int.mul_le_mul_of_nonneg_right h2x_le30 (Int.natCast_nonneg invd.toRat.2)
        have h2 := Int.mul_le_mul_of_nonneg_right h4t (Int.natCast_nonneg invd.toRat.2)
        have h3 := Int.mul_le_mul_of_nonneg_right hinvd_le1 (Int.natCast_nonneg twoX.toRat.2)
        have hpos := Int.mul_pos (Int.natCast_pos.mpr (finite_den_pos twoX h2x_ge4.1)) (Int.natCast_pos.mpr (finite_den_pos invd hinvd_err.1))
        have hnn : 0 ≤ twoX.toRat.1 * (invd.toRat.2 : Int) - invd.toRat.1 * (twoX.toRat.2 : Int) := by
          have hA : 4 * (twoX.toRat.2 : Int) * (invd.toRat.2 : Int) = 4 * ((twoX.toRat.2 : Int) * (invd.toRat.2 : Int)) := by ac_rfl
          have hB : (invd.toRat.2 : Int) * (twoX.toRat.2 : Int) = (twoX.toRat.2 : Int) * (invd.toRat.2 : Int) := by ac_rfl
          omega
        have hI : ((twoX.toRat.1 * (invd.toRat.2 : Int) - invd.toRat.1 * (twoX.toRat.2 : Int)).natAbs : Int) <
            ((twoX.toRat.2 * invd.toRat.2 * 2 ^ 31 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg hnn, Int.natCast_mul, Int.natCast_mul]
          have hA : 1073741824 * (twoX.toRat.2 : Int) * (invd.toRat.2 : Int) = 1073741824 * ((twoX.toRat.2 : Int) * (invd.toRat.2 : Int)) := by ac_rfl
          have hC := Int.mul_nonneg hinvd_nn (Int.natCast_nonneg twoX.toRat.2)
          change _ < _ * 2147483648; omega
        exact Int.ofNat_lt.mp hI
      have harg_ge2 := fp_sub_ge_pow2 .f32 (by decide) 1 twoX invd 31 h2x_ge4.1 hinvd_err.1 (by decide)
        (by decide) (by decide) harg_cap
        (by
          simp only [show (0 : Int) ≤ 1 by decide, ite_true, Int.natCast_mul]
          have h4t : 4 * (twoX.toRat.2 : Int) ≤ twoX.toRat.1 := h2x_ge4.2.2
          have h1 := Int.mul_le_mul_of_nonneg_right h4t (Int.natCast_nonneg invd.toRat.2)
          have h2 := Int.mul_le_mul_of_nonneg_right hinvd_le1 (Int.natCast_nonneg twoX.toRat.2)
          have hA : 4 * (twoX.toRat.2 : Int) * (invd.toRat.2 : Int) = 4 * ((twoX.toRat.2 : Int) * (invd.toRat.2 : Int)) := by ac_rfl
          have hB : (invd.toRat.2 : Int) * (twoX.toRat.2 : Int) = (twoX.toRat.2 : Int) * (invd.toRat.2 : Int) := by ac_rfl
          change 2 * ((twoX.toRat.2 : Int) * (invd.toRat.2 : Int)) ≤ _; omega)
      simp only [show (0 : Int) ≤ 1 by decide, ite_true] at harg_ge2
      obtain ⟨y, hy_eq, hy_fin, hy_s, _⟩ := log32_ge_two arg harg_ge2.1 harg_ge2.2.1 harg_ge2.2.2
      exact ⟨y, hy_eq, hy_fin, hy_s⟩
    · simp only [Bool.eq_false_iff.mpr hlt28, Bool.false_eq_true, ite_false]
      obtain ⟨w, hw_eq, hw_fin, hw_s, hw_le⟩ := log32_ge_two x hx hxs hx_ge2
      have hln2 : InBand 693 694 1000 ahLn232 := by decide
      have hw_nn := (finite_numerator_sign w hw_fin).1 hw_s
      have hw_band : InBand 0 128000 1000 w := ⟨hw_fin, by omega, by omega⟩
      have hsum := inBand_add .f32 (by decide) 0 128000 693 694 1000 8 w ahLn232
        hw_band hln2 (by decide) (by decide) (by decide) (by decide) (by decide)
      dsimp only [inverseSourceLogCalls]
      rw [hw_eq]
      exact ⟨FP.add w ahLn232, rfl, hsum.1, hsum.signbit_false (by decide) (by decide)⟩

private theorem acosh64_body_gt_one (x : F64) (hx : x.isfinite = true)
    (hgt : FP.lt (FP.ofInt .f64 1) x = true) :
    ∃ y, (hyperConst acosh64Body) inverseSourceLogCalls x = .ok y ∧
      y.isfinite = true ∧ y.signbit = false := by
  have hxn := UnitValue.finite_not_nan x hx
  have hdx := Int.natCast_pos.mpr (finite_den_pos x hx)
  have hxs : x.signbit = false := by
    cases hs : x.signbit
    · rfl
    · unfold FP.lt Fl.lt at hgt
      simp [show (FP.ofInt .f64 1).isnan = false by decide, hxn,
        show (FP.ofInt .f64 1).signbit = false by decide, hs] at hgt
  have h1b_lt : (FP.ofInt .f64 1).toBits < x.toBits :=
    (FloatOrdering.nonnegative_lt_iff (FP.ofInt .f64 1) x (by decide) hxn (by decide) hxs).mp hgt
  have hlt1_f : FP.lt x (FP.ofInt .f64 1) = false := by
    cases h : FP.lt x (FP.ofInt .f64 1)
    · rfl
    · have := (FloatOrdering.nonnegative_lt_iff x (FP.ofInt .f64 1) hxn (by decide) hxs (by decide)).mp h; omega
  have heq1_f : FP.eq x (FP.ofInt .f64 1) = false := by
    cases h : FP.eq x (FP.ofInt .f64 1)
    · rfl
    · unfold FP.eq Fl.eq at h
      simp [hxn, show (FP.ofInt .f64 1).isnan = false by decide,
        show (FP.ofInt .f64 1).iszero = false by decide] at h
      omega
  have hx_gt1 : (x.toRat.2 : Int) < x.toRat.1 := by
    have hnext : (FP.lit .f64 0x3ff0000000000001).toBits ≤ x.toBits := by
      have h1b : (FP.ofInt .f64 1).toBits = 0x3ff0000000000000 := by decide
      change 0x3ff0000000000001 ≤ x.toBits; omega
    have hr := nonneg_rat_ge_of_bits_ge .f64 x (FP.lit .f64 0x3ff0000000000001) hx hxs (by decide) (by decide) hnext
    have hcr : (FP.lit .f64 0x3ff0000000000001).toRat = (4503599627370497, 4503599627370496) := by decide
    rw [hcr] at hr; dsimp only at hr; omega
  have h1r : (FP.ofInt .f64 1).isfinite = true ∧ (FP.ofInt .f64 1).signbit = false ∧
      (FP.ofInt .f64 1).toRat = (4503599627370496, 4503599627370496) := by decide
  have h2r : (FP.ofInt .f64 2).isfinite = true ∧ (FP.ofInt .f64 2).signbit = false ∧
      (FP.ofInt .f64 2).toRat = (4503599627370496, 2251799813685248) := by decide
  unfoldHyper acosh64Body
  simp only [FP.isnan, hxn, hlt1_f, heq1_f, Bool.false_eq_true, ite_false, Bind.bind, Except.bind, Pure.pure, Except.pure]
  by_cases hlt2 : FP.lt x (FP.ofInt .f64 2) = true
  · simp only [hlt2, ite_true]
    have hlt2b := (FloatOrdering.nonnegative_lt_iff x (FP.ofInt .f64 2) hxn (by decide) hxs (by decide)).mp hlt2
    have hx_le2 : x.toRat.1 ≤ 2 * (x.toRat.2 : Int) := by
      have hr := nonneg_rat_le_of_bits_le .f64 x (FP.ofInt .f64 2) hx hxs (by decide) (by decide) (Nat.le_of_lt hlt2b)
      rw [h2r.2.2] at hr; dsimp only at hr; omega
    let t := FP.sub x (FP.ofInt .f64 1)
    have ht_cap : (x.toRat.1 * ((FP.ofInt .f64 1).toRat.2 : Int) -
        (FP.ofInt .f64 1).toRat.1 * (x.toRat.2 : Int)).natAbs <
        x.toRat.2 * (FP.ofInt .f64 1).toRat.2 * 2 ^ 1 := by
      rw [h1r.2.2]; dsimp only
      have h1 : ((x.toRat.1 * 4503599627370496 - 4503599627370496 * (x.toRat.2 : Int)).natAbs : Int) <
          ((x.toRat.2 * 4503599627370496 * 2 : Nat) : Int) := by
        rw [Int.natAbs_of_nonneg (by omega), Int.natCast_mul, Int.natCast_mul, natCast_ofNat_int]; omega
      exact Int.ofNat_lt.mp h1
    have ht_err := fp_sub_err .f64 (by decide) x (FP.ofInt .f64 1) 1 hx h1r.1 (by decide) ht_cap
    have ht_s : t.signbit = false := ht_err.2.1 (by rw [h1r.2.2]; dsimp only; omega)
    have ht_nn := (finite_numerator_sign t ht_err.1).1 ht_s
    have ht_band : InBand 0 1001 1000 t := by
      have hb := inBand_from_err (x.toRat.1 * ((FP.ofInt .f64 1).toRat.2 : Int) -
          (FP.ofInt .f64 1).toRat.1 * (x.toRat.2 : Int)) (x.toRat.2 * (FP.ofInt .f64 1).toRat.2)
          1000 1 0 1000 t ht_err.1 (Nat.mul_pos (finite_den_pos x hx) (by rw [h1r.2.2]; decide)) (by decide)
        (by dsimp only [t]; change _ * 2 ^ 51 ≤ _; exact ht_err.2.2.2) (by decide)
        (by rw [h1r.2.2]; dsimp only; simp only [Int.natCast_mul, natCast_ofNat_int]; omega)
        (by rw [h1r.2.2]; dsimp only; simp only [Int.natCast_mul, natCast_ofNat_int]; omega)
      exact ⟨ht_err.1, by omega, by have := hb.2.2; omega⟩
    have h2_band : InBand 2000 2000 1000 (FP.ofInt .f64 2) := by decide
    have h2t := (inBand_mul_nonneg .f64 (by decide) 2000 2000 0 1001 0 2002 1000 3 (FP.ofInt .f64 2) t
      h2_band ht_band (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).weaken
      (lo' := -1) (hi' := 2003) (by decide) (by decide)
    have h2t_s : (FP.mul (FP.ofInt .f64 2) t).signbit = false :=
      (fp_mul_sign_exact .f64 (by decide) (FP.ofInt .f64 2) t h2r.1 ht_err.1).trans (by rw [h2r.2.1, ht_s]; rfl)
    have ht2 := (inBand_mul_nonneg .f64 (by decide) 0 1001 0 1001 0 1003 1000 3 t t
      ht_band ht_band (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).weaken
      (lo' := -1) (hi' := 1004) (by decide) (by decide)
    have ht2_s : (FP.mul t t).signbit = false :=
      (fp_mul_sign_exact .f64 (by decide) t t ht_err.1 ht_err.1).trans (by rw [ht_s]; rfl)
    let u := FP.add (FP.mul (FP.ofInt .f64 2) t) (FP.mul t t)
    have hu_band := inBand_add .f64 (by decide) (-1) 2003 (-1) 1004 1000 4 _ _ h2t ht2
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu_s : u.signbit = false := by
      have h2tnn := (finite_numerator_sign _ h2t.1).1 h2t_s
      have ht2nn := (finite_numerator_sign _ ht2.1).1 ht2_s
      have hcap : ((FP.mul (FP.ofInt .f64 2) t).toRat.1 * ((FP.mul t t).toRat.2 : Int) +
          (FP.mul t t).toRat.1 * ((FP.mul (FP.ofInt .f64 2) t).toRat.2 : Int)).natAbs <
          (FP.mul (FP.ofInt .f64 2) t).toRat.2 * (FP.mul t t).toRat.2 * 2 ^ 4 := by
        have h2t_hi : 1000 * (FP.mul (FP.ofInt .f64 2) t).toRat.1 ≤ 2003 * ((FP.mul (FP.ofInt .f64 2) t).toRat.2 : Int) := h2t.2.2
        have ht2_hi : 1000 * (FP.mul t t).toRat.1 ≤ 1004 * ((FP.mul t t).toRat.2 : Int) := ht2.2.2
        have h1 := Int.mul_le_mul_of_nonneg_right h2t_hi (Int.natCast_nonneg (FP.mul t t).toRat.2)
        have h2 := Int.mul_le_mul_of_nonneg_right ht2_hi (Int.natCast_nonneg (FP.mul (FP.ofInt .f64 2) t).toRat.2)
        have hnn : 0 ≤ (FP.mul (FP.ofInt .f64 2) t).toRat.1 * ((FP.mul t t).toRat.2 : Int) +
            (FP.mul t t).toRat.1 * ((FP.mul (FP.ofInt .f64 2) t).toRat.2 : Int) :=
          Int.add_nonneg (Int.mul_nonneg h2tnn (Int.natCast_nonneg _)) (Int.mul_nonneg ht2nn (Int.natCast_nonneg _))
        have hpos := Int.mul_pos (Int.natCast_pos.mpr (finite_den_pos _ h2t.1)) (Int.natCast_pos.mpr (finite_den_pos _ ht2.1))
        have hI : (((FP.mul (FP.ofInt .f64 2) t).toRat.1 * ((FP.mul t t).toRat.2 : Int) +
            (FP.mul t t).toRat.1 * ((FP.mul (FP.ofInt .f64 2) t).toRat.2 : Int)).natAbs : Int) <
            (((FP.mul (FP.ofInt .f64 2) t).toRat.2 * (FP.mul t t).toRat.2 * 16 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg hnn, Int.natCast_mul, Int.natCast_mul, natCast_ofNat_int]
          have hA : 2003 * ((FP.mul (FP.ofInt .f64 2) t).toRat.2 : Int) * ((FP.mul t t).toRat.2 : Int) = 2003 * (((FP.mul (FP.ofInt .f64 2) t).toRat.2 : Int) * ((FP.mul t t).toRat.2 : Int)) := by ac_rfl
          have hB : 1004 * ((FP.mul t t).toRat.2 : Int) * ((FP.mul (FP.ofInt .f64 2) t).toRat.2 : Int) = 1004 * (((FP.mul (FP.ofInt .f64 2) t).toRat.2 : Int) * ((FP.mul t t).toRat.2 : Int)) := by ac_rfl
          have hC : 1000 * (FP.mul (FP.ofInt .f64 2) t).toRat.1 * ((FP.mul t t).toRat.2 : Int) = 1000 * ((FP.mul (FP.ofInt .f64 2) t).toRat.1 * ((FP.mul t t).toRat.2 : Int)) := by ac_rfl
          have hD : 1000 * (FP.mul t t).toRat.1 * ((FP.mul (FP.ofInt .f64 2) t).toRat.2 : Int) = 1000 * ((FP.mul t t).toRat.1 * ((FP.mul (FP.ofInt .f64 2) t).toRat.2 : Int)) := by ac_rfl
          rw [hA, hC] at h1; rw [hB, hD] at h2; omega
        exact Int.ofNat_lt.mp hI
      exact (fp_add_err .f64 (by decide) _ _ 4 h2t.1 ht2.1 (by decide) hcap).2.2.1
        (Int.add_nonneg (Int.mul_nonneg h2tnn (Int.natCast_nonneg _)) (Int.mul_nonneg ht2nn (Int.natCast_nonneg _)))
        h2t_s ht2_s
    have hu_lt16 : u.toRat.1 < ((2 ^ (2 * 2) : Nat) : Int) * (u.toRat.2 : Int) := by
      have := Int.natCast_pos.mpr (finite_den_pos u hu_band.1)
      have hu_hi : 1000 * u.toRat.1 ≤ 3008 * (u.toRat.2 : Int) := hu_band.2.2
      change u.toRat.1 < 16 * (u.toRat.2 : Int); omega
    let s := FP.sqrtLlvm u
    have hs := sqrtLlvm_bounds .f64 (by decide) u hu_band.1 hu_s
    have hs_le4 : s.toRat.1 ≤ 4 * (s.toRat.2 : Int) := by
      have h := hs.2.2.2 2 (by decide) hu_lt16
      simpa only [show ((2 ^ 2 : Nat) : Int) = 4 by decide] using h
    have hs_nn := (finite_numerator_sign s hs.1).1 hs.2.1
    have hs_band : InBand 0 4000 1000 s := ⟨hs.1, by omega, by omega⟩
    let arg := FP.add t s
    have harg_band := inBand_add .f64 (by decide) 0 1001 0 4000 1000 4 t s ht_band hs_band
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have harg_s : arg.signbit = false := by
      have hcap : (t.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (t.toRat.2 : Int)).natAbs < t.toRat.2 * s.toRat.2 * 2 ^ 4 := by
        have ht_hi : 1000 * t.toRat.1 ≤ 1001 * (t.toRat.2 : Int) := ht_band.2.2
        have hs_hi : 1000 * s.toRat.1 ≤ 4000 * (s.toRat.2 : Int) := hs_band.2.2
        have h1 := Int.mul_le_mul_of_nonneg_right ht_hi (Int.natCast_nonneg s.toRat.2)
        have h2 := Int.mul_le_mul_of_nonneg_right hs_hi (Int.natCast_nonneg t.toRat.2)
        have hnn : 0 ≤ t.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (t.toRat.2 : Int) :=
          Int.add_nonneg (Int.mul_nonneg ht_nn (Int.natCast_nonneg _)) (Int.mul_nonneg hs_nn (Int.natCast_nonneg _))
        have hpos := Int.mul_pos (Int.natCast_pos.mpr (finite_den_pos t ht_err.1)) (Int.natCast_pos.mpr (finite_den_pos s hs.1))
        have hI : ((t.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (t.toRat.2 : Int)).natAbs : Int) < ((t.toRat.2 * s.toRat.2 * 16 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg hnn, Int.natCast_mul, Int.natCast_mul, natCast_ofNat_int]
          have hA : 1001 * (t.toRat.2 : Int) * (s.toRat.2 : Int) = 1001 * ((t.toRat.2 : Int) * (s.toRat.2 : Int)) := by ac_rfl
          have hB : 4000 * (s.toRat.2 : Int) * (t.toRat.2 : Int) = 4000 * ((t.toRat.2 : Int) * (s.toRat.2 : Int)) := by ac_rfl
          have hC : 1000 * t.toRat.1 * (s.toRat.2 : Int) = 1000 * (t.toRat.1 * (s.toRat.2 : Int)) := by ac_rfl
          have hD : 1000 * s.toRat.1 * (t.toRat.2 : Int) = 1000 * (s.toRat.1 * (t.toRat.2 : Int)) := by ac_rfl
          rw [hA, hC] at h1; rw [hB, hD] at h2; omega
        exact Int.ofNat_lt.mp hI
      exact (fp_add_err .f64 (by decide) t s 4 ht_err.1 hs.1 (by decide) hcap).2.2.1
        (Int.add_nonneg (Int.mul_nonneg ht_nn (Int.natCast_nonneg _)) (Int.mul_nonneg hs_nn (Int.natCast_nonneg _)))
        ht_s hs.2.1
    obtain ⟨y, hy_eq, hy_fin, hy_s, _⟩ := log1p64_nonneg_le_eight arg harg_band.1 harg_s
      (by have harg_hi : 1000 * arg.toRat.1 ≤ 5002 * (arg.toRat.2 : Int) := harg_band.2.2; omega)
    exact ⟨y, hy_eq, hy_fin, hy_s⟩
  · simp only [Bool.eq_false_iff.mpr hlt2, Bool.false_eq_true, ite_false]
    have hx_ge2 : 2 * (x.toRat.2 : Int) ≤ x.toRat.1 := by
      have h2b : (FP.ofInt .f64 2).toBits ≤ x.toBits := by
        refine Classical.byContradiction (fun hlt => ?_)
        exact hlt2 ((FloatOrdering.nonnegative_lt_iff x (FP.ofInt .f64 2) hxn (by decide) hxs (by decide)).mpr (by omega))
      have hr := nonneg_rat_ge_of_bits_ge .f64 x (FP.ofInt .f64 2) hx hxs (by decide) (by decide) h2b
      rw [h2r.2.2] at hr; dsimp only at hr; omega
    by_cases hlt28 : FP.lt x (FP.ofInt .f64 268435456) = true
    · simp only [hlt28, ite_true]
      have hlt28b := (FloatOrdering.nonnegative_lt_iff x (FP.ofInt .f64 268435456) hxn (by decide) hxs (by decide)).mp hlt28
      have hx_le28 : x.toRat.1 ≤ 268435456 * (x.toRat.2 : Int) := by
        have hr := nonneg_rat_le_of_bits_le .f64 x (FP.ofInt .f64 268435456) hx hxs (by decide) (by decide) (Nat.le_of_lt hlt28b)
        have h28r : (FP.ofInt .f64 268435456).toRat = (4503599627370496, 16777216) := by decide
        rw [h28r] at hr; dsimp only at hr; omega
      have hsq_ge4 : 4 * ((x.toRat.2 * x.toRat.2 : Nat) : Int) ≤ x.toRat.1 * x.toRat.1 := by
        rw [Int.natCast_mul]
        have h1 := Int.mul_le_mul hx_ge2 hx_ge2 (by omega) (by omega)
        have h2 : 2 * (x.toRat.2 : Int) * (2 * (x.toRat.2 : Int)) = 4 * ((x.toRat.2 : Int) * (x.toRat.2 : Int)) := by
          rw [show (4 : Int) = 2 * 2 by decide]; ac_rfl
        omega
      have hsq_le56 : x.toRat.1 * x.toRat.1 ≤ 72057594037927936 * ((x.toRat.2 * x.toRat.2 : Nat) : Int) := by
        rw [Int.natCast_mul]
        have h1 := Int.mul_le_mul hx_le28 hx_le28 (by omega) (by omega)
        have h2 : 268435456 * (x.toRat.2 : Int) * (268435456 * (x.toRat.2 : Int)) =
            72057594037927936 * ((x.toRat.2 : Int) * (x.toRat.2 : Int)) := by
          rw [show (72057594037927936 : Int) = 268435456 * 268435456 by decide]; ac_rfl
        omega
      let t := FP.mul x x
      have ht_cap : (x.toRat.1 * x.toRat.1).natAbs < x.toRat.2 * x.toRat.2 * 2 ^ 57 := by
        have hpos := Int.mul_pos hdx hdx
        have h1 : ((x.toRat.1 * x.toRat.1).natAbs : Int) < ((x.toRat.2 * x.toRat.2 * 2 ^ 57 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg (by omega), Int.natCast_mul, Int.natCast_mul]
          rw [Int.natCast_mul] at hsq_le56; change _ < _ * 144115188075855872; omega
        exact Int.ofNat_lt.mp h1
      have ht_ge4 := fp_mul_ge_pow2 .f64 (by decide) 2 x x 57 hx hx (by decide) (by decide) (by decide) ht_cap
        (by simp only [show (0 : Int) ≤ 2 by decide, ite_true]; exact hsq_ge4)
      simp only [show (0 : Int) ≤ 2 by decide, ite_true] at ht_ge4
      have ht_err := fp_mul_err .f64 (by decide) x x 57 hx hx (by decide) ht_cap
      have ht_le57 : t.toRat.1 ≤ 144115188075855872 * (t.toRat.2 : Int) := by
        have h4 : ((Int.natAbs (t.toRat.1 * ((x.toRat.2 * x.toRat.2 : Nat) : Int) -
            (x.toRat.1 * x.toRat.1) * (t.toRat.2 : Int)) * 2 ^ 51 : Nat) : Int) ≤
            (((x.toRat.2 * x.toRat.2) * t.toRat.2 * 2 ^ 57 : Nat) : Int) := Int.ofNat_le.mpr ht_err.2.2.2
        rw [Int.natCast_mul] at h4
        have h5 := Int.mul_le_mul_of_nonneg_right hsq_le56 (Int.natCast_nonneg t.toRat.2)
        have hle := Int.le_natAbs (a := t.toRat.1 * ((x.toRat.2 * x.toRat.2 : Nat) : Int) -
          (x.toRat.1 * x.toRat.1) * (t.toRat.2 : Int))
        have hmul := Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg (2 ^ 51))
        have h6 := Int.le_trans hmul h4
        simp only [Int.natCast_mul, show ((2 ^ 51 : Nat) : Int) = 2251799813685248 by decide,
          show ((2 ^ 57 : Nat) : Int) = 144115188075855872 by decide] at h6
        rw [Int.natCast_mul] at h5
        have hcomb : t.toRat.1 * ((x.toRat.2 : Int) * (x.toRat.2 : Int)) ≤
            144115188075855872 * (t.toRat.2 : Int) * ((x.toRat.2 : Int) * (x.toRat.2 : Int)) := by
          have hA : 72057594037927936 * ((x.toRat.2 : Int) * (x.toRat.2 : Int)) * (t.toRat.2 : Int) =
              (x.toRat.2 : Int) * (x.toRat.2 : Int) * (t.toRat.2 : Int) * 72057594037927936 := by ac_rfl
          have hB : 144115188075855872 * (t.toRat.2 : Int) * ((x.toRat.2 : Int) * (x.toRat.2 : Int)) =
              (x.toRat.2 : Int) * (x.toRat.2 : Int) * (t.toRat.2 : Int) * 144115188075855872 := by ac_rfl
          have hnn_p : 0 ≤ (x.toRat.2 : Int) * (x.toRat.2 : Int) * (t.toRat.2 : Int) :=
            Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
          rw [hA] at h5; rw [Int.sub_mul] at h6; rw [hB]; omega
        exact Int.le_of_mul_le_mul_right hcomb (Int.mul_pos hdx hdx)
      let u := FP.sub t (FP.ofInt .f64 1)
      have hu_cap : (t.toRat.1 * ((FP.ofInt .f64 1).toRat.2 : Int) -
          (FP.ofInt .f64 1).toRat.1 * (t.toRat.2 : Int)).natAbs <
          t.toRat.2 * (FP.ofInt .f64 1).toRat.2 * 2 ^ 58 := by
        rw [h1r.2.2]; dsimp only
        have hpos := Int.natCast_pos.mpr (finite_den_pos t ht_ge4.1)
        have h4t : 4 * (t.toRat.2 : Int) ≤ t.toRat.1 := ht_ge4.2.2
        have h1 : ((t.toRat.1 * 4503599627370496 - 4503599627370496 * (t.toRat.2 : Int)).natAbs : Int) <
            ((t.toRat.2 * 4503599627370496 * 2 ^ 58 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg (by omega), Int.natCast_mul, Int.natCast_mul, natCast_ofNat_int]
          change _ < (t.toRat.2 : Int) * 4503599627370496 * 288230376151711744; omega
        exact Int.ofNat_lt.mp h1
      have hu_err := fp_sub_err .f64 (by decide) t (FP.ofInt .f64 1) 58 ht_ge4.1 h1r.1 (by decide) hu_cap
      have hu_s : u.signbit = false := hu_err.2.1 (by rw [h1r.2.2]; dsimp only; have := Int.natCast_pos.mpr (finite_den_pos t ht_ge4.1); have : 4 * (t.toRat.2 : Int) ≤ t.toRat.1 := ht_ge4.2.2; omega)
      have hu_lt58 : u.toRat.1 < ((2 ^ (2 * 29) : Nat) : Int) * (u.toRat.2 : Int) := by
        have h4_raw := hu_err.2.2.2
        rw [h1r.2.2] at h4_raw; dsimp only at h4_raw
        have h4 : ((Int.natAbs (u.toRat.1 * ((t.toRat.2 * 4503599627370496 : Nat) : Int) -
            (t.toRat.1 * 4503599627370496 - 4503599627370496 * (t.toRat.2 : Int)) * (u.toRat.2 : Int)) * 2 ^ 51 : Nat) : Int) ≤
            ((t.toRat.2 * 4503599627370496 * u.toRat.2 * 2 ^ 58 : Nat) : Int) := Int.ofNat_le.mpr h4_raw
        rw [Int.natCast_mul] at h4
        have hle := Int.le_natAbs (a := u.toRat.1 * ((t.toRat.2 * 4503599627370496 : Nat) : Int) -
          (t.toRat.1 * 4503599627370496 - 4503599627370496 * (t.toRat.2 : Int)) * (u.toRat.2 : Int))
        have hmul := Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg (2 ^ 51))
        have h6 := Int.le_trans hmul h4
        simp only [Int.natCast_mul, show ((2 ^ 51 : Nat) : Int) = 2251799813685248 by decide,
          show ((2 ^ 58 : Nat) : Int) = 288230376151711744 by decide, natCast_4503599627370496, natCast_ofNat_int] at h6
        have h5 := Int.mul_le_mul_of_nonneg_right ht_le57 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4503599627370496) (Int.natCast_nonneg u.toRat.2))
        have hpos_t := Int.natCast_pos.mpr (finite_den_pos t ht_ge4.1)
        have hpos_u := Int.natCast_pos.mpr (finite_den_pos u hu_err.1)
        have hlt : u.toRat.1 * ((t.toRat.2 : Int) * 4503599627370496) <
            288230376151711744 * (u.toRat.2 : Int) * ((t.toRat.2 : Int) * 4503599627370496) := by
          have hA : t.toRat.1 * (4503599627370496 * (u.toRat.2 : Int)) = t.toRat.1 * 4503599627370496 * (u.toRat.2 : Int) := by ac_rfl
          have hB : 144115188075855872 * (t.toRat.2 : Int) * (4503599627370496 * (u.toRat.2 : Int)) =
              144115188075855872 * ((t.toRat.2 : Int) * 4503599627370496 * (u.toRat.2 : Int)) := by ac_rfl
          have hC : 4503599627370496 * (t.toRat.2 : Int) * (u.toRat.2 : Int) = (t.toRat.2 : Int) * 4503599627370496 * (u.toRat.2 : Int) := by ac_rfl
          have hD : 288230376151711744 * (u.toRat.2 : Int) * ((t.toRat.2 : Int) * 4503599627370496) =
              288230376151711744 * ((t.toRat.2 : Int) * 4503599627370496 * (u.toRat.2 : Int)) := by ac_rfl
          have hpos_p : 0 < (t.toRat.2 : Int) * 4503599627370496 * (u.toRat.2 : Int) :=
            Int.mul_pos (Int.mul_pos hpos_t (by decide)) hpos_u
          rw [hA, hB] at h5; simp only [Int.sub_mul] at h6; rw [hC] at h6; rw [hD]; omega
        change u.toRat.1 < 288230376151711744 * (u.toRat.2 : Int)
        exact Int.lt_of_mul_lt_mul_right hlt (Int.mul_nonneg (Int.le_of_lt hpos_t) (by decide))
      let s := FP.sqrtLlvm u
      have hs := sqrtLlvm_bounds .f64 (by decide) u hu_err.1 hu_s
      have hs_le29 : s.toRat.1 ≤ 536870912 * (s.toRat.2 : Int) := by
        have h := hs.2.2.2 29 (by decide) hu_lt58
        simpa only [show ((2 ^ 29 : Nat) : Int) = 536870912 by decide] using h
      have hs_nn := (finite_numerator_sign s hs.1).1 hs.2.1
      let d := FP.add x s
      have hd_cap : (x.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (x.toRat.2 : Int)).natAbs < x.toRat.2 * s.toRat.2 * 2 ^ 30 := by
        have h1 := Int.mul_le_mul_of_nonneg_right hx_le28 (Int.natCast_nonneg s.toRat.2)
        have h2 := Int.mul_le_mul_of_nonneg_right hs_le29 (Int.natCast_nonneg x.toRat.2)
        have hnn : 0 ≤ x.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (x.toRat.2 : Int) :=
          Int.add_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg _)) (Int.mul_nonneg hs_nn (Int.natCast_nonneg _))
        have hpos := Int.mul_pos hdx (Int.natCast_pos.mpr (finite_den_pos s hs.1))
        have hI : ((x.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (x.toRat.2 : Int)).natAbs : Int) < ((x.toRat.2 * s.toRat.2 * 2 ^ 30 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg hnn, Int.natCast_mul, Int.natCast_mul]
          have hA : 268435456 * (x.toRat.2 : Int) * (s.toRat.2 : Int) = 268435456 * ((x.toRat.2 : Int) * (s.toRat.2 : Int)) := by ac_rfl
          have hB : 536870912 * (s.toRat.2 : Int) * (x.toRat.2 : Int) = 536870912 * ((x.toRat.2 : Int) * (s.toRat.2 : Int)) := by ac_rfl
          change _ < _ * 1073741824; omega
        exact Int.ofNat_lt.mp hI
      have hd_ge2 := fp_add_ge_pow2 .f64 (by decide) 1 x s 30 hx hs.1 (by decide) (by decide) (by decide) hd_cap
        (by
          simp only [show (0 : Int) ≤ 1 by decide, ite_true, Int.natCast_mul]
          have h1 := Int.mul_le_mul_of_nonneg_right hx_ge2 (Int.natCast_nonneg s.toRat.2)
          have h2 := Int.mul_nonneg hs_nn (Int.natCast_nonneg x.toRat.2)
          have hA : 2 * (x.toRat.2 : Int) * (s.toRat.2 : Int) = 2 * ((x.toRat.2 : Int) * (s.toRat.2 : Int)) := by ac_rfl
          change 2 * ((x.toRat.2 : Int) * (s.toRat.2 : Int)) ≤ _; omega)
      simp only [show (0 : Int) ≤ 1 by decide, ite_true] at hd_ge2
      have hd_pos : 0 < d.toRat.1 := by
        have := Int.natCast_pos.mpr (finite_den_pos d hd_ge2.1)
        have h2d : 2 * (d.toRat.2 : Int) ≤ d.toRat.1 := hd_ge2.2.2; omega
      let invd := FP.div (FP.ofInt .f64 1) d
      have hinvd_cap : ((FP.ofInt .f64 1).toRat.1 * (d.toRat.2 : Int)).natAbs <
          (FP.ofInt .f64 1).toRat.2 * d.toRat.1.natAbs * 2 ^ 1 := by
        rw [h1r.2.2]; dsimp only
        have hdAbs : (d.toRat.1.natAbs : Int) = d.toRat.1 := Int.natAbs_of_nonneg (Int.le_of_lt hd_pos)
        have hdd := Int.natCast_pos.mpr (finite_den_pos d hd_ge2.1)
        have h1 : ((4503599627370496 * (d.toRat.2 : Int)).natAbs : Int) < ((4503599627370496 * d.toRat.1.natAbs * 2 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg (by omega), Int.natCast_mul, Int.natCast_mul, hdAbs, natCast_ofNat_int]
          have := hd_ge2.2.2; change 2 * (d.toRat.2 : Int) ≤ d.toRat.1 at this; omega
        exact Int.ofNat_lt.mp h1
      have hinvd_err := fp_div_pos_err .f64 (by decide) (FP.ofInt .f64 1) d 1 h1r.1 hd_ge2.1 hd_pos (by decide) hinvd_cap
      have hinvd_s : invd.signbit = false := hinvd_err.2.1 (by rw [h1r.2.2]; decide)
      have hinvd_nn := (finite_numerator_sign invd hinvd_err.1).1 hinvd_s
      have hinvd_le1 : invd.toRat.1 ≤ (invd.toRat.2 : Int) := by
        have h4_raw := hinvd_err.2.2.2
        rw [h1r.2.2] at h4_raw; dsimp only at h4_raw
        have h4 : ((Int.natAbs (invd.toRat.1 * ((4503599627370496 * d.toRat.1.natAbs : Nat) : Int) -
            4503599627370496 * (d.toRat.2 : Int) * (invd.toRat.2 : Int)) * 2 ^ 51 : Nat) : Int) ≤
            ((4503599627370496 * d.toRat.1.natAbs * invd.toRat.2 * 2 ^ 1 : Nat) : Int) := Int.ofNat_le.mpr h4_raw
        rw [Int.natCast_mul] at h4
        have hdAbs : (d.toRat.1.natAbs : Int) = d.toRat.1 := Int.natAbs_of_nonneg (Int.le_of_lt hd_pos)
        have hle := Int.le_natAbs (a := invd.toRat.1 * ((4503599627370496 * d.toRat.1.natAbs : Nat) : Int) -
          4503599627370496 * (d.toRat.2 : Int) * (invd.toRat.2 : Int))
        have hmul := Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg (2 ^ 51))
        have h6 := Int.le_trans hmul h4
        simp only [Int.natCast_mul, hdAbs, show ((2 ^ 51 : Nat) : Int) = 2251799813685248 by decide,
          show ((2 ^ 1 : Nat) : Int) = 2 by decide, natCast_4503599627370496, natCast_ofNat_int] at h6
        have h2d : 2 * (d.toRat.2 : Int) ≤ d.toRat.1 := hd_ge2.2.2
        have h5 := Int.mul_le_mul_of_nonneg_right h2d (Int.mul_nonneg (by decide : (0 : Int) ≤ 4503599627370496) (Int.natCast_nonneg invd.toRat.2))
        have hcomb : invd.toRat.1 * (4503599627370496 * d.toRat.1) ≤ (invd.toRat.2 : Int) * (4503599627370496 * d.toRat.1) := by
          have hA : 2 * (d.toRat.2 : Int) * (4503599627370496 * (invd.toRat.2 : Int)) = 2 * (4503599627370496 * (d.toRat.2 : Int) * (invd.toRat.2 : Int)) := by ac_rfl
          have hB : d.toRat.1 * (4503599627370496 * (invd.toRat.2 : Int)) = (invd.toRat.2 : Int) * (4503599627370496 * d.toRat.1) := by ac_rfl
          have hC : 4503599627370496 * d.toRat.1 * (invd.toRat.2 : Int) = (invd.toRat.2 : Int) * (4503599627370496 * d.toRat.1) := by ac_rfl
          have hnn_p : 0 ≤ (invd.toRat.2 : Int) * (4503599627370496 * d.toRat.1) :=
            Int.mul_nonneg (Int.natCast_nonneg _) (Int.mul_nonneg (by decide) (Int.le_of_lt hd_pos))
          rw [hA, hB] at h5; rw [hC, Int.sub_mul] at h6; omega
        exact Int.le_of_mul_le_mul_right hcomb (Int.mul_pos (by decide) hd_pos)
      let twoX := FP.mul (FP.ofInt .f64 2) x
      have h2x_cap : ((FP.ofInt .f64 2).toRat.1 * x.toRat.1).natAbs < (FP.ofInt .f64 2).toRat.2 * x.toRat.2 * 2 ^ 30 := by
        rw [h2r.2.2]; dsimp only
        have h1 : ((4503599627370496 * x.toRat.1).natAbs : Int) < ((2251799813685248 * x.toRat.2 * 2 ^ 30 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg (by omega), Int.natCast_mul, Int.natCast_mul, natCast_ofNat_int]
          change _ < 2251799813685248 * (x.toRat.2 : Int) * 1073741824; omega
        exact Int.ofNat_lt.mp h1
      have h2x_ge4 := fp_mul_ge_pow2 .f64 (by decide) 2 (FP.ofInt .f64 2) x 30 h2r.1 hx (by decide) (by decide) (by decide) h2x_cap
        (by rw [h2r.2.2]; dsimp only; simp only [show (0 : Int) ≤ 2 by decide, ite_true, Int.natCast_mul, natCast_ofNat_int]
            change 4 * (2251799813685248 * (x.toRat.2 : Int)) ≤ _; omega)
      simp only [show (0 : Int) ≤ 2 by decide, ite_true] at h2x_ge4
      have h2x_err := fp_mul_err .f64 (by decide) (FP.ofInt .f64 2) x 30 h2r.1 hx (by decide) h2x_cap
      have h2x_le30 : twoX.toRat.1 ≤ 1073741824 * (twoX.toRat.2 : Int) := by
        have h4_raw := h2x_err.2.2.2
        rw [h2r.2.2] at h4_raw; dsimp only at h4_raw
        have h4 : ((Int.natAbs (twoX.toRat.1 * ((2251799813685248 * x.toRat.2 : Nat) : Int) -
            4503599627370496 * x.toRat.1 * (twoX.toRat.2 : Int)) * 2 ^ 51 : Nat) : Int) ≤
            ((2251799813685248 * x.toRat.2 * twoX.toRat.2 * 2 ^ 30 : Nat) : Int) := Int.ofNat_le.mpr h4_raw
        rw [Int.natCast_mul] at h4
        have hle := Int.le_natAbs (a := twoX.toRat.1 * ((2251799813685248 * x.toRat.2 : Nat) : Int) - 4503599627370496 * x.toRat.1 * (twoX.toRat.2 : Int))
        have hmul := Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg (2 ^ 51))
        have h6 := Int.le_trans hmul h4
        simp only [Int.natCast_mul, show ((2 ^ 51 : Nat) : Int) = 2251799813685248 by decide,
          show ((2 ^ 30 : Nat) : Int) = 1073741824 by decide, natCast_2251799813685248, natCast_ofNat_int] at h6
        have h5 := Int.mul_le_mul_of_nonneg_right hx_le28 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4503599627370496) (Int.natCast_nonneg twoX.toRat.2))
        have hcomb : twoX.toRat.1 * (2251799813685248 * (x.toRat.2 : Int)) ≤ 1073741824 * (twoX.toRat.2 : Int) * (2251799813685248 * (x.toRat.2 : Int)) := by
          have hA : x.toRat.1 * (4503599627370496 * (twoX.toRat.2 : Int)) = 4503599627370496 * x.toRat.1 * (twoX.toRat.2 : Int) := by ac_rfl
          have hB : 268435456 * (x.toRat.2 : Int) * (4503599627370496 * (twoX.toRat.2 : Int)) =
              536870912 * (2251799813685248 * (x.toRat.2 : Int) * (twoX.toRat.2 : Int)) := by
            calc 268435456 * (x.toRat.2 : Int) * (4503599627370496 * (twoX.toRat.2 : Int))
                = (268435456 * 4503599627370496) * ((x.toRat.2 : Int) * (twoX.toRat.2 : Int)) := by ac_rfl
              _ = (536870912 * 2251799813685248) * ((x.toRat.2 : Int) * (twoX.toRat.2 : Int)) := by
                  rw [show (268435456 : Int) * 4503599627370496 = 536870912 * 2251799813685248 by decide]
              _ = 536870912 * (2251799813685248 * (x.toRat.2 : Int) * (twoX.toRat.2 : Int)) := by ac_rfl
          have hC : 1073741824 * (twoX.toRat.2 : Int) * (2251799813685248 * (x.toRat.2 : Int)) =
              1073741824 * (2251799813685248 * (x.toRat.2 : Int) * (twoX.toRat.2 : Int)) := by ac_rfl
          have hnn_p : 0 ≤ 2251799813685248 * (x.toRat.2 : Int) * (twoX.toRat.2 : Int) :=
            Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
          rw [hA, hB] at h5; rw [Int.sub_mul] at h6; rw [hC]; omega
        exact Int.le_of_mul_le_mul_right hcomb (Int.mul_pos (by decide) hdx)
      let arg := FP.sub twoX invd
      have harg_cap : (twoX.toRat.1 * (invd.toRat.2 : Int) - invd.toRat.1 * (twoX.toRat.2 : Int)).natAbs <
          twoX.toRat.2 * invd.toRat.2 * 2 ^ 31 := by
        have h4t : 4 * (twoX.toRat.2 : Int) ≤ twoX.toRat.1 := h2x_ge4.2.2
        have h1 := Int.mul_le_mul_of_nonneg_right h2x_le30 (Int.natCast_nonneg invd.toRat.2)
        have h2 := Int.mul_le_mul_of_nonneg_right h4t (Int.natCast_nonneg invd.toRat.2)
        have h3 := Int.mul_le_mul_of_nonneg_right hinvd_le1 (Int.natCast_nonneg twoX.toRat.2)
        have hpos := Int.mul_pos (Int.natCast_pos.mpr (finite_den_pos twoX h2x_ge4.1)) (Int.natCast_pos.mpr (finite_den_pos invd hinvd_err.1))
        have hnn : 0 ≤ twoX.toRat.1 * (invd.toRat.2 : Int) - invd.toRat.1 * (twoX.toRat.2 : Int) := by
          have hA : 4 * (twoX.toRat.2 : Int) * (invd.toRat.2 : Int) = 4 * ((twoX.toRat.2 : Int) * (invd.toRat.2 : Int)) := by ac_rfl
          have hB : (invd.toRat.2 : Int) * (twoX.toRat.2 : Int) = (twoX.toRat.2 : Int) * (invd.toRat.2 : Int) := by ac_rfl
          omega
        have hI : ((twoX.toRat.1 * (invd.toRat.2 : Int) - invd.toRat.1 * (twoX.toRat.2 : Int)).natAbs : Int) <
            ((twoX.toRat.2 * invd.toRat.2 * 2 ^ 31 : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg hnn, Int.natCast_mul, Int.natCast_mul]
          have hA : 1073741824 * (twoX.toRat.2 : Int) * (invd.toRat.2 : Int) = 1073741824 * ((twoX.toRat.2 : Int) * (invd.toRat.2 : Int)) := by ac_rfl
          have hC := Int.mul_nonneg hinvd_nn (Int.natCast_nonneg twoX.toRat.2)
          change _ < _ * 2147483648; omega
        exact Int.ofNat_lt.mp hI
      have harg_ge2 := fp_sub_ge_pow2 .f64 (by decide) 1 twoX invd 31 h2x_ge4.1 hinvd_err.1 (by decide)
        (by decide) (by decide) harg_cap
        (by
          simp only [show (0 : Int) ≤ 1 by decide, ite_true, Int.natCast_mul]
          have h4t : 4 * (twoX.toRat.2 : Int) ≤ twoX.toRat.1 := h2x_ge4.2.2
          have h1 := Int.mul_le_mul_of_nonneg_right h4t (Int.natCast_nonneg invd.toRat.2)
          have h2 := Int.mul_le_mul_of_nonneg_right hinvd_le1 (Int.natCast_nonneg twoX.toRat.2)
          have hA : 4 * (twoX.toRat.2 : Int) * (invd.toRat.2 : Int) = 4 * ((twoX.toRat.2 : Int) * (invd.toRat.2 : Int)) := by ac_rfl
          have hB : (invd.toRat.2 : Int) * (twoX.toRat.2 : Int) = (twoX.toRat.2 : Int) * (invd.toRat.2 : Int) := by ac_rfl
          change 2 * ((twoX.toRat.2 : Int) * (invd.toRat.2 : Int)) ≤ _; omega)
      simp only [show (0 : Int) ≤ 1 by decide, ite_true] at harg_ge2
      obtain ⟨y, hy_eq, hy_fin, hy_s, _⟩ := log64_ge_two arg harg_ge2.1 harg_ge2.2.1 harg_ge2.2.2
      exact ⟨y, hy_eq, hy_fin, hy_s⟩
    · simp only [Bool.eq_false_iff.mpr hlt28, Bool.false_eq_true, ite_false]
      obtain ⟨w, hw_eq, hw_fin, hw_s, hw_le⟩ := log64_ge_two x hx hxs hx_ge2
      have hln2 : InBand 693 694 1000 ahLn264 := by decide
      have hw_nn := (finite_numerator_sign w hw_fin).1 hw_s
      have hw_band : InBand 0 1024000 1000 w := ⟨hw_fin, by omega, by omega⟩
      have hsum := inBand_add .f64 (by decide) 0 1024000 693 694 1000 11 w ahLn264
        hw_band hln2 (by decide) (by decide) (by decide) (by decide) (by decide)
      dsimp only [inverseSourceLogCalls]
      rw [hw_eq]
      exact ⟨FP.add w ahLn264, rfl, hsum.1, hsum.signbit_false (by decide) (by decide)⟩

theorem acosh32_gt_one (x : F32) (hx : x.isfinite = true) (hgt : FP.lt (FP.ofInt .f32 1) x = true) :
    ∃ y, JuliaLean.base.special.hyperbolic.acosh inverseSourceLogCalls (.f32 x) = .ok (.f32 y) ∧
      y.isfinite = true ∧ y.signbit = false := by
  obtain ⟨y, hy, hfin, hs⟩ := acosh32_body_gt_one x hx hgt
  exact ⟨y, by unfold JuliaLean.base.special.hyperbolic.acosh; simp [Bind.bind, Except.bind, Pure.pure, Except.pure, hy], hfin, hs⟩

theorem acosh64_gt_one (x : F64) (hx : x.isfinite = true) (hgt : FP.lt (FP.ofInt .f64 1) x = true) :
    ∃ y, JuliaLean.base.special.hyperbolic.acosh inverseSourceLogCalls (.f64 x) = .ok (.f64 y) ∧
      y.isfinite = true ∧ y.signbit = false := by
  obtain ⟨y, hy, hfin, hs⟩ := acosh64_body_gt_one x hx hgt
  exact ⟨y, by unfold JuliaLean.base.special.hyperbolic.acosh; simp [Bind.bind, Except.bind, Pure.pure, Except.pure, hy], hfin, hs⟩

private theorem atanh32_body_interior (x : F32) (hx : x.isfinite = true)
    (hlt : FP.lt (FP.abs x) (FP.ofInt .f32 1) = true) :
    ∃ y, (hyperConst atanh32Body) inverseSourceLogCalls x = .ok y ∧
      y.isfinite = true ∧ y.signbit = x.signbit := by
  have hxn := UnitValue.finite_not_nan x hx
  have habs := abs_props .f32 (by decide) x hx
  have habs_n := UnitValue.finite_not_nan _ habs.1
  have habs_nn := (finite_numerator_sign _ habs.1).1 habs.2.1
  have hda := Int.natCast_pos.mpr (finite_den_pos _ habs.1)
  have hlt1b := (FloatOrdering.nonnegative_lt_iff (FP.abs x) (FP.ofInt .f32 1) habs_n (by decide) habs.2.1 (by decide)).mp hlt
  have hnot_gt1 : FP.lt (FP.ofInt .f32 1) (FP.abs x) = false := by
    cases h : FP.lt (FP.ofInt .f32 1) (FP.abs x)
    · rfl
    · have := (FloatOrdering.nonnegative_lt_iff (FP.ofInt .f32 1) (FP.abs x) (by decide) habs_n (by decide) habs.2.1).mp h; omega
  have h1r : (FP.ofInt .f32 1).isfinite = true ∧ (FP.ofInt .f32 1).signbit = false ∧
      (FP.ofInt .f32 1).toRat = (8388608, 8388608) := by decide
  have h2r : (FP.ofInt .f32 2).isfinite = true ∧ (FP.ofInt .f32 2).signbit = false ∧
      (FP.ofInt .f32 2).toRat = (8388608, 4194304) := by decide
  let half32 : F32 := FP.lit .f32 0x3f000000
  have hhalf : half32.isfinite = true ∧ half32.signbit = false ∧ half32.toRat = (8388608, 16777216) := by decide
  unfoldHyper atanh32Body; unfoldHyper half32
  simp only [FP.isnan, hxn, hnot_gt1, Bool.false_eq_true, ite_false, Bind.bind, Except.bind, Pure.pure, Except.pure]
  by_cases hlt_half : FP.lt (FP.abs x) half32 = true
  · simp only [show FP.lt (FP.abs x) (FP.lit .f32 0x3f000000) = true from hlt_half, ite_true]
    have hlt_hb := (FloatOrdering.nonnegative_lt_iff (FP.abs x) half32 habs_n (by decide) habs.2.1 (by decide)).mp hlt_half
    have ha_le_half : 2 * (FP.abs x).toRat.1 ≤ ((FP.abs x).toRat.2 : Int) := by
      have hr := nonneg_rat_le_of_bits_le .f32 (FP.abs x) half32 habs.1 habs.2.1 (by decide) (by decide) (Nat.le_of_lt hlt_hb)
      rw [hhalf.2.2] at hr; dsimp only at hr; omega
    have habs_b : InBand 0 500 1000 (FP.abs x) := ⟨habs.1, by omega, by omega⟩
    have h1_b : InBand 1000 1000 1000 (FP.ofInt .f32 1) := by decide
    have h2_b : InBand 2000 2000 1000 (FP.ofInt .f32 2) := by decide
    let num := FP.mul (FP.ofInt .f32 2) (FP.abs x)
    have hnum_b := (inBand_mul_nonneg .f32 (by decide) 2000 2000 0 500 0 1000 1000 2 (FP.ofInt .f32 2) (FP.abs x)
      h2_b habs_b (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).weaken
      (lo' := -1) (hi' := 1001) (by decide) (by decide)
    have hnum_s : num.signbit = false :=
      (fp_mul_sign_exact .f32 (by decide) (FP.ofInt .f32 2) (FP.abs x) h2r.1 habs.1).trans (by rw [h2r.2.1, habs.2.1]; rfl)
    have hnum_nn := (finite_numerator_sign num hnum_b.1).1 hnum_s
    let den := FP.sub (FP.ofInt .f32 1) (FP.abs x)
    have hden_b := (inBand_sub .f32 (by decide) 1000 1000 0 500 1000 2 (FP.ofInt .f32 1) (FP.abs x)
      h1_b habs_b (by decide) (by decide) (by decide) (by decide) (by decide)).weaken
      (lo' := 499) (hi' := 1001) (by decide) (by decide)
    have hden_pos : 0 < den.toRat.1 := by
      have := Int.natCast_pos.mpr (finite_den_pos den hden_b.1)
      have hden_lo : 499 * (den.toRat.2 : Int) ≤ 1000 * den.toRat.1 := hden_b.2.1; omega
    let arg := FP.div num den
    have harg_cap : (num.toRat.1 * (den.toRat.2 : Int)).natAbs < num.toRat.2 * den.toRat.1.natAbs * 2 ^ 3 := by
      have hdAbs : (den.toRat.1.natAbs : Int) = den.toRat.1 := Int.natAbs_of_nonneg (Int.le_of_lt hden_pos)
      have hnum_hi : 1000 * num.toRat.1 ≤ 1001 * (num.toRat.2 : Int) := hnum_b.2.2
      have hden_lo : 499 * (den.toRat.2 : Int) ≤ 1000 * den.toRat.1 := hden_b.2.1
      have h1 := Int.mul_le_mul_of_nonneg_right hnum_hi (Int.natCast_nonneg den.toRat.2)
      have h2 := Int.mul_le_mul_of_nonneg_left hden_lo (Int.natCast_nonneg num.toRat.2)
      have hnn := Int.mul_nonneg hnum_nn (Int.natCast_nonneg den.toRat.2)
      have hpos := Int.mul_pos (Int.natCast_pos.mpr (finite_den_pos num hnum_b.1)) hden_pos
      have hI : ((num.toRat.1 * (den.toRat.2 : Int)).natAbs : Int) < ((num.toRat.2 * den.toRat.1.natAbs * 8 : Nat) : Int) := by
        rw [Int.natAbs_of_nonneg hnn, Int.natCast_mul, Int.natCast_mul, hdAbs, natCast_ofNat_int]
        have hA : 499 * (1000 * num.toRat.1 * (den.toRat.2 : Int)) = 499000 * (num.toRat.1 * (den.toRat.2 : Int)) := by
          rw [show (499000 : Int) = 499 * 1000 by decide]; ac_rfl
        have hB : 1001 * ((num.toRat.2 : Int) * (1000 * den.toRat.1)) = 1001000 * ((num.toRat.2 : Int) * den.toRat.1) := by
          rw [show (1001000 : Int) = 1001 * 1000 by decide]; ac_rfl
        have hC : 499 * (1001 * (num.toRat.2 : Int) * (den.toRat.2 : Int)) = 1001 * ((num.toRat.2 : Int) * (499 * (den.toRat.2 : Int))) := by ac_rfl
        have hm1 := Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ 499)
        have hm2 := Int.mul_le_mul_of_nonneg_left h2 (by decide : (0 : Int) ≤ 1001)
        rw [hA, hC] at hm1; rw [hB] at hm2; omega
      exact Int.ofNat_lt.mp hI
    have harg_err := fp_div_pos_err .f32 (by decide) num den 3 hnum_b.1 hden_b.1 hden_pos (by decide) harg_cap
    have harg_s : arg.signbit = false := harg_err.2.2.1 hnum_nn hnum_s
    have harg_le8 : arg.toRat.1 ≤ 8 * (arg.toRat.2 : Int) := by
      have h4 : ((Int.natAbs (arg.toRat.1 * ((num.toRat.2 * den.toRat.1.natAbs : Nat) : Int) -
          (num.toRat.1 * (den.toRat.2 : Int)) * (arg.toRat.2 : Int)) * 2 ^ 22 : Nat) : Int) ≤
          ((num.toRat.2 * den.toRat.1.natAbs * arg.toRat.2 * 2 ^ 3 : Nat) : Int) := Int.ofNat_le.mpr harg_err.2.2.2
      rw [Int.natCast_mul] at h4
      have hle := Int.le_natAbs (a := arg.toRat.1 * ((num.toRat.2 * den.toRat.1.natAbs : Nat) : Int) -
        (num.toRat.1 * (den.toRat.2 : Int)) * (arg.toRat.2 : Int))
      have hmul := Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg (2 ^ 22))
      have h6 := Int.le_trans hmul h4
      have hpos := Int.natCast_pos.mpr (Nat.mul_pos (finite_den_pos num hnum_b.1) (by omega : 0 < den.toRat.1.natAbs))
      have hdAbs : (den.toRat.1.natAbs : Int) = den.toRat.1 := Int.natAbs_of_nonneg (Int.le_of_lt hden_pos)
      have hratio : 499 * (num.toRat.1 * (den.toRat.2 : Int)) ≤ 1001 * ((num.toRat.2 * den.toRat.1.natAbs : Nat) : Int) := by
        have hnum_hi : 1000 * num.toRat.1 ≤ 1001 * (num.toRat.2 : Int) := hnum_b.2.2
        have hden_lo : 499 * (den.toRat.2 : Int) ≤ 1000 * den.toRat.1 := hden_b.2.1
        have h1 := Int.mul_le_mul_of_nonneg_right hnum_hi (Int.natCast_nonneg den.toRat.2)
        have h2 := Int.mul_le_mul_of_nonneg_left hden_lo (Int.natCast_nonneg num.toRat.2)
        rw [Int.natCast_mul, hdAbs]
        have hm1 := Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ 499)
        have hm2 := Int.mul_le_mul_of_nonneg_left h2 (by decide : (0 : Int) ≤ 1001)
        have hA : 499 * (1000 * num.toRat.1 * (den.toRat.2 : Int)) = 1000 * (499 * (num.toRat.1 * (den.toRat.2 : Int))) := by ac_rfl
        have hB : 1001 * ((num.toRat.2 : Int) * (1000 * den.toRat.1)) = 1000 * (1001 * ((num.toRat.2 : Int) * den.toRat.1)) := by ac_rfl
        have hC : 499 * (1001 * (num.toRat.2 : Int) * (den.toRat.2 : Int)) = 1001 * ((num.toRat.2 : Int) * (499 * (den.toRat.2 : Int))) := by ac_rfl
        rw [hA, hC] at hm1; rw [hB] at hm2; omega
      have h5 := Int.mul_le_mul_of_nonneg_right hratio (Int.natCast_nonneg arg.toRat.2)
      simp only [Int.natCast_mul, show ((2 ^ 22 : Nat) : Int) = 4194304 by decide,
        show ((2 ^ 3 : Nat) : Int) = 8 by decide, natCast_ofNat_int] at h6
      have hcomb : arg.toRat.1 * ((num.toRat.2 * den.toRat.1.natAbs : Nat) : Int) ≤
          8 * (arg.toRat.2 : Int) * ((num.toRat.2 * den.toRat.1.natAbs : Nat) : Int) := by
        have hA : 499 * (num.toRat.1 * (den.toRat.2 : Int)) * (arg.toRat.2 : Int) = 499 * ((num.toRat.1 * (den.toRat.2 : Int)) * (arg.toRat.2 : Int)) := by ac_rfl
        have hB : 1001 * ((num.toRat.2 * den.toRat.1.natAbs : Nat) : Int) * (arg.toRat.2 : Int) = 1001 * (((num.toRat.2 * den.toRat.1.natAbs : Nat) : Int) * (arg.toRat.2 : Int)) := by ac_rfl
        have hC : 8 * (arg.toRat.2 : Int) * ((num.toRat.2 * den.toRat.1.natAbs : Nat) : Int) = 8 * (((num.toRat.2 * den.toRat.1.natAbs : Nat) : Int) * (arg.toRat.2 : Int)) := by ac_rfl
        have hD : (num.toRat.2 : Int) * (den.toRat.1.natAbs : Int) = ((num.toRat.2 * den.toRat.1.natAbs : Nat) : Int) := by rw [Int.natCast_mul]
        rw [hD] at h6; rw [hA, hB] at h5; rw [hC]; omega
      exact Int.le_of_mul_le_mul_right hcomb hpos
    obtain ⟨t, ht_eq, ht_fin, ht_s, ht_le5⟩ := log1p32_nonneg_le_eight arg harg_err.1 harg_s harg_le8
    dsimp only [inverseSourceLogCalls]
    dsimp only [arg] at ht_eq
    rw [ht_eq]
    have hcs := copysign_props .f32 (by decide) t x ht_fin
    have hmul_cap : (half32.toRat.1 * (FP.copysign t x).toRat.1).natAbs < half32.toRat.2 * (FP.copysign t x).toRat.2 * 2 ^ 3 := by
      rw [hhalf.2.2]; dsimp only
      have ht_nn := (finite_numerator_sign t ht_fin).1 ht_s
      have htabs : ((FP.copysign t x).toRat.1.natAbs : Int) ≤ 5 * ((FP.copysign t x).toRat.2 : Int) := by
        rw [hcs.2.2.1, hcs.2.2.2, Int.natAbs_of_nonneg ht_nn]; exact ht_le5
      have hdcs := Int.natCast_pos.mpr (finite_den_pos _ hcs.1)
      have h1 : ((8388608 * (FP.copysign t x).toRat.1).natAbs : Int) < ((16777216 * (FP.copysign t x).toRat.2 * 8 : Nat) : Int) := by
        rw [Int.natAbs_mul, show (8388608 : Int).natAbs = 8388608 by decide]
        simp only [Int.natCast_mul, natCast_ofNat_int]; omega
      exact Int.ofNat_lt.mp h1
    have hmul_err := fp_mul_err .f32 (by decide) half32 (FP.copysign t x) 3 hhalf.1 hcs.1 (by decide) hmul_cap
    have hmul_s : (FP.mul half32 (FP.copysign t x)).signbit = x.signbit := by
      rw [fp_mul_sign_exact .f32 (by decide) half32 (FP.copysign t x) hhalf.1 hcs.1, hhalf.2.1, hcs.2.1]
      cases x.signbit <;> rfl
    exact ⟨FP.mul half32 (FP.copysign t x), rfl, hmul_err.1, hmul_s⟩
  · simp only [show FP.lt (FP.abs x) (FP.lit .f32 0x3f000000) = false from Bool.eq_false_iff.mpr hlt_half, Bool.false_eq_true, ite_false]
    have ha_ge_half : ((FP.abs x).toRat.2 : Int) ≤ 2 * (FP.abs x).toRat.1 := by
      have hhb : half32.toBits ≤ (FP.abs x).toBits := by
        refine Classical.byContradiction (fun hlt' => ?_)
        exact hlt_half ((FloatOrdering.nonnegative_lt_iff (FP.abs x) half32 habs_n (by decide) habs.2.1 (by decide)).mpr (by omega))
      have hr := nonneg_rat_ge_of_bits_ge .f32 (FP.abs x) half32 habs.1 habs.2.1 (by decide) (by decide) hhb
      rw [hhalf.2.2] at hr; dsimp only at hr; omega
    have ha_le_prev : (FP.abs x).toBits ≤ (FP.lit .f32 0x3f7fffff).toBits := by
      have h1b : (FP.ofInt .f32 1).toBits = 0x3f800000 := by decide
      have hpb : (FP.lit .f32 0x3f7fffff).toBits = 0x3f7fffff := by decide
      omega
    have ha_le_1m : 16777216 * (FP.abs x).toRat.1 ≤ 16777215 * ((FP.abs x).toRat.2 : Int) := by
      have hr := nonneg_rat_le_of_bits_le .f32 (FP.abs x) (FP.lit .f32 0x3f7fffff) habs.1 habs.2.1 (by decide) (by decide) ha_le_prev
      have hpr : (FP.lit .f32 0x3f7fffff).toRat = (16777215, 16777216) := by decide
      rw [hpr] at hr; dsimp only at hr; omega
    have habs_b : InBand 50 100 100 (FP.abs x) := ⟨habs.1, by omega, by omega⟩
    have h1_b : InBand 100 100 100 (FP.ofInt .f32 1) := by decide
    let num := FP.add (FP.ofInt .f32 1) (FP.abs x)
    have hnum_b := (inBand_add .f32 (by decide) 100 100 50 100 100 2 (FP.ofInt .f32 1) (FP.abs x)
      h1_b habs_b (by decide) (by decide) (by decide) (by decide) (by decide)).weaken
      (lo' := 149) (hi' := 201) (by decide) (by decide)
    let den := FP.sub (FP.ofInt .f32 1) (FP.abs x)
    have hden_b := (inBand_sub .f32 (by decide) 100 100 50 100 100 1 (FP.ofInt .f32 1) (FP.abs x)
      h1_b habs_b (by decide) (by decide) (by decide) (by decide) (by decide)).weaken
      (lo' := -1) (hi' := 51) (by decide) (by decide)
    have hden_cap : ((FP.ofInt .f32 1).toRat.1 * ((FP.abs x).toRat.2 : Int) -
        (FP.abs x).toRat.1 * ((FP.ofInt .f32 1).toRat.2 : Int)).natAbs <
        (FP.ofInt .f32 1).toRat.2 * (FP.abs x).toRat.2 * 2 ^ 1 := by
      rw [h1r.2.2]; dsimp only
      have h1 : ((8388608 * ((FP.abs x).toRat.2 : Int) - (FP.abs x).toRat.1 * 8388608).natAbs : Int) <
          ((8388608 * (FP.abs x).toRat.2 * 2 : Nat) : Int) := by
        rw [Int.natAbs_of_nonneg (by omega), Int.natCast_mul, Int.natCast_mul, natCast_ofNat_int]; omega
      exact Int.ofNat_lt.mp h1
    have hden_ge := fp_sub_ge_pow2 .f32 (by decide) (-24) (FP.ofInt .f32 1) (FP.abs x) 1 h1r.1 habs.1
      (by decide) (by decide) (by decide) hden_cap
      (by rw [h1r.2.2]; dsimp only
          simp only [show ¬ (0 : Int) ≤ -24 by decide, ite_false, Int.natCast_mul, natCast_ofNat_int]
          change 8388608 * ((FP.abs x).toRat.2 : Int) ≤ (8388608 * ((FP.abs x).toRat.2 : Int) - (FP.abs x).toRat.1 * 8388608) * 16777216
          omega)
    simp only [show ¬ (0 : Int) ≤ -24 by decide, ite_false] at hden_ge
    have hden_pos : 0 < den.toRat.1 := by
      have hdd := Int.natCast_pos.mpr (finite_den_pos den hden_ge.1)
      have h1 : (den.toRat.2 : Int) ≤ den.toRat.1 * 16777216 := hden_ge.2.2
      omega
    let arg := FP.div num den
    have harg_cap : (num.toRat.1 * (den.toRat.2 : Int)).natAbs < num.toRat.2 * den.toRat.1.natAbs * 2 ^ 26 := by
      have hdAbs : (den.toRat.1.natAbs : Int) = den.toRat.1 := Int.natAbs_of_nonneg (Int.le_of_lt hden_pos)
      have hnum_lo : 149 * (num.toRat.2 : Int) ≤ 100 * num.toRat.1 := hnum_b.2.1
      have hnum_hi : 100 * num.toRat.1 ≤ 201 * (num.toRat.2 : Int) := hnum_b.2.2
      have hnum_nn : 0 ≤ num.toRat.1 := by have := Int.natCast_nonneg num.toRat.2; omega
      have h1 := Int.mul_le_mul_of_nonneg_right hnum_hi (Int.natCast_nonneg den.toRat.2)
      have h2 : (den.toRat.2 : Int) ≤ den.toRat.1 * 16777216 := hden_ge.2.2
      have h3 := Int.mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg num.toRat.2)
      have hpos := Int.mul_pos (Int.natCast_pos.mpr (finite_den_pos num hnum_b.1)) hden_pos
      have hI : ((num.toRat.1 * (den.toRat.2 : Int)).natAbs : Int) < ((num.toRat.2 * den.toRat.1.natAbs * 2 ^ 26 : Nat) : Int) := by
        rw [Int.natAbs_of_nonneg (Int.mul_nonneg hnum_nn (Int.natCast_nonneg _)), Int.natCast_mul, Int.natCast_mul, hdAbs]
        have hA : 201 * (num.toRat.2 : Int) * (den.toRat.2 : Int) = 201 * ((num.toRat.2 : Int) * (den.toRat.2 : Int)) := by ac_rfl
        have hB : 100 * num.toRat.1 * (den.toRat.2 : Int) = 100 * (num.toRat.1 * (den.toRat.2 : Int)) := by ac_rfl
        have hC : (num.toRat.2 : Int) * (den.toRat.1 * 16777216) = 16777216 * ((num.toRat.2 : Int) * den.toRat.1) := by ac_rfl
        rw [hC] at h3
        have h3' := Int.mul_le_mul_of_nonneg_left h3 (by decide : (0 : Int) ≤ 201)
        rw [hA, hB] at h1
        change _ < (num.toRat.2 : Int) * den.toRat.1 * 67108864
        omega
      exact Int.ofNat_lt.mp hI
    have harg_ge2 := fp_div_ge_pow2 .f32 (by decide) 1 num den 26 hnum_b.1 hden_ge.1 hden_pos (by decide)
      (by decide) (by decide) harg_cap
      (by
        simp only [show (0 : Int) ≤ 1 by decide, ite_true, Int.natCast_mul]
        have hdAbs : (den.toRat.1.natAbs : Int) = den.toRat.1 := Int.natAbs_of_nonneg (Int.le_of_lt hden_pos)
        rw [hdAbs]
        have hnum_lo : 149 * (num.toRat.2 : Int) ≤ 100 * num.toRat.1 := hnum_b.2.1
        have hden_hi : 100 * den.toRat.1 ≤ 51 * (den.toRat.2 : Int) := hden_b.2.2
        have h1 := Int.mul_le_mul_of_nonneg_right hnum_lo (Int.natCast_nonneg den.toRat.2)
        have h2 := Int.mul_le_mul_of_nonneg_left hden_hi (Int.natCast_nonneg num.toRat.2)
        have hA : 149 * (num.toRat.2 : Int) * (den.toRat.2 : Int) = 149 * ((num.toRat.2 : Int) * (den.toRat.2 : Int)) := by ac_rfl
        have hB : 100 * num.toRat.1 * (den.toRat.2 : Int) = 100 * (num.toRat.1 * (den.toRat.2 : Int)) := by ac_rfl
        have hC : (num.toRat.2 : Int) * (100 * den.toRat.1) = 100 * ((num.toRat.2 : Int) * den.toRat.1) := by ac_rfl
        have hD : (num.toRat.2 : Int) * (51 * (den.toRat.2 : Int)) = 51 * ((num.toRat.2 : Int) * (den.toRat.2 : Int)) := by ac_rfl
        rw [hA, hB] at h1; rw [hC, hD] at h2
        have hnn_nd : (0 : Int) ≤ (num.toRat.2 : Int) * (den.toRat.2 : Int) :=
          Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        change 2 * ((num.toRat.2 : Int) * den.toRat.1) ≤ _; omega)
    simp only [show (0 : Int) ≤ 1 by decide, ite_true] at harg_ge2
    obtain ⟨t, ht_eq, ht_fin, ht_s, ht_le128⟩ := log32_ge_two arg harg_ge2.1 harg_ge2.2.1 harg_ge2.2.2
    dsimp only [inverseSourceLogCalls]
    dsimp only [arg] at ht_eq
    rw [ht_eq]
    have hcs := copysign_props .f32 (by decide) t x ht_fin
    have hmul_cap : (half32.toRat.1 * (FP.copysign t x).toRat.1).natAbs < half32.toRat.2 * (FP.copysign t x).toRat.2 * 2 ^ 8 := by
      rw [hhalf.2.2]; dsimp only
      have ht_nn := (finite_numerator_sign t ht_fin).1 ht_s
      have htabs : ((FP.copysign t x).toRat.1.natAbs : Int) ≤ 128 * ((FP.copysign t x).toRat.2 : Int) := by
        rw [hcs.2.2.1, hcs.2.2.2, Int.natAbs_of_nonneg ht_nn]; exact ht_le128
      have hdcs := Int.natCast_pos.mpr (finite_den_pos _ hcs.1)
      have h1 : ((8388608 * (FP.copysign t x).toRat.1).natAbs : Int) < ((16777216 * (FP.copysign t x).toRat.2 * 256 : Nat) : Int) := by
        rw [Int.natAbs_mul, show (8388608 : Int).natAbs = 8388608 by decide]
        simp only [Int.natCast_mul, natCast_ofNat_int]; omega
      exact Int.ofNat_lt.mp h1
    have hmul_err := fp_mul_err .f32 (by decide) half32 (FP.copysign t x) 8 hhalf.1 hcs.1 (by decide) hmul_cap
    have hmul_s : (FP.mul half32 (FP.copysign t x)).signbit = x.signbit := by
      rw [fp_mul_sign_exact .f32 (by decide) half32 (FP.copysign t x) hhalf.1 hcs.1, hhalf.2.1, hcs.2.1]
      cases x.signbit <;> rfl
    exact ⟨FP.mul half32 (FP.copysign t x), rfl, hmul_err.1, hmul_s⟩

private theorem atanh64_body_interior (x : F64) (hx : x.isfinite = true)
    (hlt : FP.lt (FP.abs x) (FP.ofInt .f64 1) = true) :
    ∃ y, (hyperConst atanh64Body) inverseSourceLogCalls x = .ok y ∧
      y.isfinite = true ∧ y.signbit = x.signbit := by
  have hxn := UnitValue.finite_not_nan x hx
  have habs := abs_props .f64 (by decide) x hx
  have habs_n := UnitValue.finite_not_nan _ habs.1
  have habs_nn := (finite_numerator_sign _ habs.1).1 habs.2.1
  have hda := Int.natCast_pos.mpr (finite_den_pos _ habs.1)
  have hlt1b := (FloatOrdering.nonnegative_lt_iff (FP.abs x) (FP.ofInt .f64 1) habs_n (by decide) habs.2.1 (by decide)).mp hlt
  have hnot_gt1 : FP.lt (FP.ofInt .f64 1) (FP.abs x) = false := by
    cases h : FP.lt (FP.ofInt .f64 1) (FP.abs x)
    · rfl
    · have := (FloatOrdering.nonnegative_lt_iff (FP.ofInt .f64 1) (FP.abs x) (by decide) habs_n (by decide) habs.2.1).mp h; omega
  have h1r : (FP.ofInt .f64 1).isfinite = true ∧ (FP.ofInt .f64 1).signbit = false ∧
      (FP.ofInt .f64 1).toRat = (4503599627370496, 4503599627370496) := by decide
  have h2r : (FP.ofInt .f64 2).isfinite = true ∧ (FP.ofInt .f64 2).signbit = false ∧
      (FP.ofInt .f64 2).toRat = (4503599627370496, 2251799813685248) := by decide
  let half64 : F64 := FP.lit .f64 0x3fe0000000000000
  have hhalf : half64.isfinite = true ∧ half64.signbit = false ∧ half64.toRat = (4503599627370496, 9007199254740992) := by decide
  unfoldHyper atanh64Body; unfoldHyper half64
  simp only [FP.isnan, hxn, hnot_gt1, Bool.false_eq_true, ite_false, Bind.bind, Except.bind, Pure.pure, Except.pure]
  by_cases hlt_half : FP.lt (FP.abs x) half64 = true
  · simp only [show FP.lt (FP.abs x) (FP.lit .f64 0x3fe0000000000000) = true from hlt_half, ite_true]
    have hlt_hb := (FloatOrdering.nonnegative_lt_iff (FP.abs x) half64 habs_n (by decide) habs.2.1 (by decide)).mp hlt_half
    have ha_le_half : 2 * (FP.abs x).toRat.1 ≤ ((FP.abs x).toRat.2 : Int) := by
      have hr := nonneg_rat_le_of_bits_le .f64 (FP.abs x) half64 habs.1 habs.2.1 (by decide) (by decide) (Nat.le_of_lt hlt_hb)
      rw [hhalf.2.2] at hr; dsimp only at hr; omega
    have habs_b : InBand 0 500 1000 (FP.abs x) := ⟨habs.1, by omega, by omega⟩
    have h1_b : InBand 1000 1000 1000 (FP.ofInt .f64 1) := by decide
    have h2_b : InBand 2000 2000 1000 (FP.ofInt .f64 2) := by decide
    let num := FP.mul (FP.ofInt .f64 2) (FP.abs x)
    have hnum_b := (inBand_mul_nonneg .f64 (by decide) 2000 2000 0 500 0 1000 1000 2 (FP.ofInt .f64 2) (FP.abs x)
      h2_b habs_b (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).weaken
      (lo' := -1) (hi' := 1001) (by decide) (by decide)
    have hnum_s : num.signbit = false :=
      (fp_mul_sign_exact .f64 (by decide) (FP.ofInt .f64 2) (FP.abs x) h2r.1 habs.1).trans (by rw [h2r.2.1, habs.2.1]; rfl)
    have hnum_nn := (finite_numerator_sign num hnum_b.1).1 hnum_s
    let den := FP.sub (FP.ofInt .f64 1) (FP.abs x)
    have hden_b := (inBand_sub .f64 (by decide) 1000 1000 0 500 1000 2 (FP.ofInt .f64 1) (FP.abs x)
      h1_b habs_b (by decide) (by decide) (by decide) (by decide) (by decide)).weaken
      (lo' := 499) (hi' := 1001) (by decide) (by decide)
    have hden_pos : 0 < den.toRat.1 := by
      have := Int.natCast_pos.mpr (finite_den_pos den hden_b.1)
      have hden_lo : 499 * (den.toRat.2 : Int) ≤ 1000 * den.toRat.1 := hden_b.2.1; omega
    let arg := FP.div num den
    have harg_cap : (num.toRat.1 * (den.toRat.2 : Int)).natAbs < num.toRat.2 * den.toRat.1.natAbs * 2 ^ 3 := by
      have hdAbs : (den.toRat.1.natAbs : Int) = den.toRat.1 := Int.natAbs_of_nonneg (Int.le_of_lt hden_pos)
      have hnum_hi : 1000 * num.toRat.1 ≤ 1001 * (num.toRat.2 : Int) := hnum_b.2.2
      have hden_lo : 499 * (den.toRat.2 : Int) ≤ 1000 * den.toRat.1 := hden_b.2.1
      have h1 := Int.mul_le_mul_of_nonneg_right hnum_hi (Int.natCast_nonneg den.toRat.2)
      have h2 := Int.mul_le_mul_of_nonneg_left hden_lo (Int.natCast_nonneg num.toRat.2)
      have hnn := Int.mul_nonneg hnum_nn (Int.natCast_nonneg den.toRat.2)
      have hpos := Int.mul_pos (Int.natCast_pos.mpr (finite_den_pos num hnum_b.1)) hden_pos
      have hI : ((num.toRat.1 * (den.toRat.2 : Int)).natAbs : Int) < ((num.toRat.2 * den.toRat.1.natAbs * 8 : Nat) : Int) := by
        rw [Int.natAbs_of_nonneg hnn, Int.natCast_mul, Int.natCast_mul, hdAbs, natCast_ofNat_int]
        have hA : 499 * (1000 * num.toRat.1 * (den.toRat.2 : Int)) = 499000 * (num.toRat.1 * (den.toRat.2 : Int)) := by
          rw [show (499000 : Int) = 499 * 1000 by decide]; ac_rfl
        have hB : 1001 * ((num.toRat.2 : Int) * (1000 * den.toRat.1)) = 1001000 * ((num.toRat.2 : Int) * den.toRat.1) := by
          rw [show (1001000 : Int) = 1001 * 1000 by decide]; ac_rfl
        have hC : 499 * (1001 * (num.toRat.2 : Int) * (den.toRat.2 : Int)) = 1001 * ((num.toRat.2 : Int) * (499 * (den.toRat.2 : Int))) := by ac_rfl
        have hm1 := Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ 499)
        have hm2 := Int.mul_le_mul_of_nonneg_left h2 (by decide : (0 : Int) ≤ 1001)
        rw [hA, hC] at hm1; rw [hB] at hm2; omega
      exact Int.ofNat_lt.mp hI
    have harg_err := fp_div_pos_err .f64 (by decide) num den 3 hnum_b.1 hden_b.1 hden_pos (by decide) harg_cap
    have harg_s : arg.signbit = false := harg_err.2.2.1 hnum_nn hnum_s
    have harg_le8 : arg.toRat.1 ≤ 8 * (arg.toRat.2 : Int) := by
      have h4 : ((Int.natAbs (arg.toRat.1 * ((num.toRat.2 * den.toRat.1.natAbs : Nat) : Int) -
          (num.toRat.1 * (den.toRat.2 : Int)) * (arg.toRat.2 : Int)) * 2 ^ 51 : Nat) : Int) ≤
          ((num.toRat.2 * den.toRat.1.natAbs * arg.toRat.2 * 2 ^ 3 : Nat) : Int) := Int.ofNat_le.mpr harg_err.2.2.2
      rw [Int.natCast_mul] at h4
      have hle := Int.le_natAbs (a := arg.toRat.1 * ((num.toRat.2 * den.toRat.1.natAbs : Nat) : Int) -
        (num.toRat.1 * (den.toRat.2 : Int)) * (arg.toRat.2 : Int))
      have hmul := Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg (2 ^ 51))
      have h6 := Int.le_trans hmul h4
      have hpos := Int.natCast_pos.mpr (Nat.mul_pos (finite_den_pos num hnum_b.1) (by omega : 0 < den.toRat.1.natAbs))
      have hdAbs : (den.toRat.1.natAbs : Int) = den.toRat.1 := Int.natAbs_of_nonneg (Int.le_of_lt hden_pos)
      have hratio : 499 * (num.toRat.1 * (den.toRat.2 : Int)) ≤ 1001 * ((num.toRat.2 * den.toRat.1.natAbs : Nat) : Int) := by
        have hnum_hi : 1000 * num.toRat.1 ≤ 1001 * (num.toRat.2 : Int) := hnum_b.2.2
        have hden_lo : 499 * (den.toRat.2 : Int) ≤ 1000 * den.toRat.1 := hden_b.2.1
        have h1 := Int.mul_le_mul_of_nonneg_right hnum_hi (Int.natCast_nonneg den.toRat.2)
        have h2 := Int.mul_le_mul_of_nonneg_left hden_lo (Int.natCast_nonneg num.toRat.2)
        rw [Int.natCast_mul, hdAbs]
        have hm1 := Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ 499)
        have hm2 := Int.mul_le_mul_of_nonneg_left h2 (by decide : (0 : Int) ≤ 1001)
        have hA : 499 * (1000 * num.toRat.1 * (den.toRat.2 : Int)) = 1000 * (499 * (num.toRat.1 * (den.toRat.2 : Int))) := by ac_rfl
        have hB : 1001 * ((num.toRat.2 : Int) * (1000 * den.toRat.1)) = 1000 * (1001 * ((num.toRat.2 : Int) * den.toRat.1)) := by ac_rfl
        have hC : 499 * (1001 * (num.toRat.2 : Int) * (den.toRat.2 : Int)) = 1001 * ((num.toRat.2 : Int) * (499 * (den.toRat.2 : Int))) := by ac_rfl
        rw [hA, hC] at hm1; rw [hB] at hm2; omega
      have h5 := Int.mul_le_mul_of_nonneg_right hratio (Int.natCast_nonneg arg.toRat.2)
      simp only [Int.natCast_mul, show ((2 ^ 51 : Nat) : Int) = 2251799813685248 by decide,
        show ((2 ^ 3 : Nat) : Int) = 8 by decide, natCast_ofNat_int] at h6
      have hcomb : arg.toRat.1 * ((num.toRat.2 * den.toRat.1.natAbs : Nat) : Int) ≤
          8 * (arg.toRat.2 : Int) * ((num.toRat.2 * den.toRat.1.natAbs : Nat) : Int) := by
        have hA : 499 * (num.toRat.1 * (den.toRat.2 : Int)) * (arg.toRat.2 : Int) = 499 * ((num.toRat.1 * (den.toRat.2 : Int)) * (arg.toRat.2 : Int)) := by ac_rfl
        have hB : 1001 * ((num.toRat.2 * den.toRat.1.natAbs : Nat) : Int) * (arg.toRat.2 : Int) = 1001 * (((num.toRat.2 * den.toRat.1.natAbs : Nat) : Int) * (arg.toRat.2 : Int)) := by ac_rfl
        have hC : 8 * (arg.toRat.2 : Int) * ((num.toRat.2 * den.toRat.1.natAbs : Nat) : Int) = 8 * (((num.toRat.2 * den.toRat.1.natAbs : Nat) : Int) * (arg.toRat.2 : Int)) := by ac_rfl
        have hD : (num.toRat.2 : Int) * (den.toRat.1.natAbs : Int) = ((num.toRat.2 * den.toRat.1.natAbs : Nat) : Int) := by rw [Int.natCast_mul]
        rw [hD] at h6; rw [hA, hB] at h5; rw [hC]; omega
      exact Int.le_of_mul_le_mul_right hcomb hpos
    obtain ⟨t, ht_eq, ht_fin, ht_s, ht_le5⟩ := log1p64_nonneg_le_eight arg harg_err.1 harg_s harg_le8
    dsimp only [inverseSourceLogCalls]
    dsimp only [arg] at ht_eq
    rw [ht_eq]
    have hcs := copysign_props .f64 (by decide) t x ht_fin
    have hmul_cap : (half64.toRat.1 * (FP.copysign t x).toRat.1).natAbs < half64.toRat.2 * (FP.copysign t x).toRat.2 * 2 ^ 3 := by
      rw [hhalf.2.2]; dsimp only
      have ht_nn := (finite_numerator_sign t ht_fin).1 ht_s
      have htabs : ((FP.copysign t x).toRat.1.natAbs : Int) ≤ 5 * ((FP.copysign t x).toRat.2 : Int) := by
        rw [hcs.2.2.1, hcs.2.2.2, Int.natAbs_of_nonneg ht_nn]; exact ht_le5
      have hdcs := Int.natCast_pos.mpr (finite_den_pos _ hcs.1)
      have h1 : ((4503599627370496 * (FP.copysign t x).toRat.1).natAbs : Int) < ((9007199254740992 * (FP.copysign t x).toRat.2 * 8 : Nat) : Int) := by
        rw [Int.natAbs_mul, show (4503599627370496 : Int).natAbs = 4503599627370496 by decide]
        simp only [Int.natCast_mul, natCast_ofNat_int]; omega
      exact Int.ofNat_lt.mp h1
    have hmul_err := fp_mul_err .f64 (by decide) half64 (FP.copysign t x) 3 hhalf.1 hcs.1 (by decide) hmul_cap
    have hmul_s : (FP.mul half64 (FP.copysign t x)).signbit = x.signbit := by
      rw [fp_mul_sign_exact .f64 (by decide) half64 (FP.copysign t x) hhalf.1 hcs.1, hhalf.2.1, hcs.2.1]
      cases x.signbit <;> rfl
    exact ⟨FP.mul half64 (FP.copysign t x), rfl, hmul_err.1, hmul_s⟩
  · simp only [show FP.lt (FP.abs x) (FP.lit .f64 0x3fe0000000000000) = false from Bool.eq_false_iff.mpr hlt_half, Bool.false_eq_true, ite_false]
    have ha_ge_half : ((FP.abs x).toRat.2 : Int) ≤ 2 * (FP.abs x).toRat.1 := by
      have hhb : half64.toBits ≤ (FP.abs x).toBits := by
        refine Classical.byContradiction (fun hlt' => ?_)
        exact hlt_half ((FloatOrdering.nonnegative_lt_iff (FP.abs x) half64 habs_n (by decide) habs.2.1 (by decide)).mpr (by omega))
      have hr := nonneg_rat_ge_of_bits_ge .f64 (FP.abs x) half64 habs.1 habs.2.1 (by decide) (by decide) hhb
      rw [hhalf.2.2] at hr; dsimp only at hr; omega
    have ha_le_prev : (FP.abs x).toBits ≤ (FP.lit .f64 0x3fefffffffffffff).toBits := by
      have h1b : (FP.ofInt .f64 1).toBits = 0x3ff0000000000000 := by decide
      have hpb : (FP.lit .f64 0x3fefffffffffffff).toBits = 0x3fefffffffffffff := by decide
      omega
    have ha_le_1m : 9007199254740992 * (FP.abs x).toRat.1 ≤ 9007199254740991 * ((FP.abs x).toRat.2 : Int) := by
      have hr := nonneg_rat_le_of_bits_le .f64 (FP.abs x) (FP.lit .f64 0x3fefffffffffffff) habs.1 habs.2.1 (by decide) (by decide) ha_le_prev
      have hpr : (FP.lit .f64 0x3fefffffffffffff).toRat = (9007199254740991, 9007199254740992) := by decide
      rw [hpr] at hr; dsimp only at hr; omega
    have habs_b : InBand 50 100 100 (FP.abs x) := ⟨habs.1, by omega, by omega⟩
    have h1_b : InBand 100 100 100 (FP.ofInt .f64 1) := by decide
    let num := FP.add (FP.ofInt .f64 1) (FP.abs x)
    have hnum_b := (inBand_add .f64 (by decide) 100 100 50 100 100 2 (FP.ofInt .f64 1) (FP.abs x)
      h1_b habs_b (by decide) (by decide) (by decide) (by decide) (by decide)).weaken
      (lo' := 149) (hi' := 201) (by decide) (by decide)
    let den := FP.sub (FP.ofInt .f64 1) (FP.abs x)
    have hden_b := (inBand_sub .f64 (by decide) 100 100 50 100 100 1 (FP.ofInt .f64 1) (FP.abs x)
      h1_b habs_b (by decide) (by decide) (by decide) (by decide) (by decide)).weaken
      (lo' := -1) (hi' := 51) (by decide) (by decide)
    have hden_cap : ((FP.ofInt .f64 1).toRat.1 * ((FP.abs x).toRat.2 : Int) -
        (FP.abs x).toRat.1 * ((FP.ofInt .f64 1).toRat.2 : Int)).natAbs <
        (FP.ofInt .f64 1).toRat.2 * (FP.abs x).toRat.2 * 2 ^ 1 := by
      rw [h1r.2.2]; dsimp only
      have h1 : ((4503599627370496 * ((FP.abs x).toRat.2 : Int) - (FP.abs x).toRat.1 * 4503599627370496).natAbs : Int) <
          ((4503599627370496 * (FP.abs x).toRat.2 * 2 : Nat) : Int) := by
        rw [Int.natAbs_of_nonneg (by omega), Int.natCast_mul, Int.natCast_mul, natCast_ofNat_int]; omega
      exact Int.ofNat_lt.mp h1
    have hden_ge := fp_sub_ge_pow2 .f64 (by decide) (-53) (FP.ofInt .f64 1) (FP.abs x) 1 h1r.1 habs.1
      (by decide) (by decide) (by decide) hden_cap
      (by rw [h1r.2.2]; dsimp only
          simp only [show ¬ (0 : Int) ≤ -53 by decide, ite_false, Int.natCast_mul, natCast_ofNat_int]
          change 4503599627370496 * ((FP.abs x).toRat.2 : Int) ≤
            (4503599627370496 * ((FP.abs x).toRat.2 : Int) - (FP.abs x).toRat.1 * 4503599627370496) * 9007199254740992
          omega)
    simp only [show ¬ (0 : Int) ≤ -53 by decide, ite_false] at hden_ge
    have hden_pos : 0 < den.toRat.1 := by
      have hdd := Int.natCast_pos.mpr (finite_den_pos den hden_ge.1)
      have h1 : (den.toRat.2 : Int) ≤ den.toRat.1 * 9007199254740992 := hden_ge.2.2
      omega
    let arg := FP.div num den
    have harg_cap : (num.toRat.1 * (den.toRat.2 : Int)).natAbs < num.toRat.2 * den.toRat.1.natAbs * 2 ^ 55 := by
      have hdAbs : (den.toRat.1.natAbs : Int) = den.toRat.1 := Int.natAbs_of_nonneg (Int.le_of_lt hden_pos)
      have hnum_lo : 149 * (num.toRat.2 : Int) ≤ 100 * num.toRat.1 := hnum_b.2.1
      have hnum_hi : 100 * num.toRat.1 ≤ 201 * (num.toRat.2 : Int) := hnum_b.2.2
      have hnum_nn : 0 ≤ num.toRat.1 := by have := Int.natCast_nonneg num.toRat.2; omega
      have h1 := Int.mul_le_mul_of_nonneg_right hnum_hi (Int.natCast_nonneg den.toRat.2)
      have h2 : (den.toRat.2 : Int) ≤ den.toRat.1 * 9007199254740992 := hden_ge.2.2
      have h3 := Int.mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg num.toRat.2)
      have hpos := Int.mul_pos (Int.natCast_pos.mpr (finite_den_pos num hnum_b.1)) hden_pos
      have hI : ((num.toRat.1 * (den.toRat.2 : Int)).natAbs : Int) < ((num.toRat.2 * den.toRat.1.natAbs * 2 ^ 55 : Nat) : Int) := by
        rw [Int.natAbs_of_nonneg (Int.mul_nonneg hnum_nn (Int.natCast_nonneg _)), Int.natCast_mul, Int.natCast_mul, hdAbs]
        have hA : 201 * (num.toRat.2 : Int) * (den.toRat.2 : Int) = 201 * ((num.toRat.2 : Int) * (den.toRat.2 : Int)) := by ac_rfl
        have hB : 100 * num.toRat.1 * (den.toRat.2 : Int) = 100 * (num.toRat.1 * (den.toRat.2 : Int)) := by ac_rfl
        have hC : (num.toRat.2 : Int) * (den.toRat.1 * 9007199254740992) = 9007199254740992 * ((num.toRat.2 : Int) * den.toRat.1) := by ac_rfl
        rw [hC] at h3
        have h3' := Int.mul_le_mul_of_nonneg_left h3 (by decide : (0 : Int) ≤ 201)
        rw [hA, hB] at h1
        change _ < (num.toRat.2 : Int) * den.toRat.1 * 36028797018963968
        omega
      exact Int.ofNat_lt.mp hI
    have harg_ge2 := fp_div_ge_pow2 .f64 (by decide) 1 num den 55 hnum_b.1 hden_ge.1 hden_pos (by decide)
      (by decide) (by decide) harg_cap
      (by
        simp only [show (0 : Int) ≤ 1 by decide, ite_true, Int.natCast_mul]
        have hdAbs : (den.toRat.1.natAbs : Int) = den.toRat.1 := Int.natAbs_of_nonneg (Int.le_of_lt hden_pos)
        rw [hdAbs]
        have hnum_lo : 149 * (num.toRat.2 : Int) ≤ 100 * num.toRat.1 := hnum_b.2.1
        have hden_hi : 100 * den.toRat.1 ≤ 51 * (den.toRat.2 : Int) := hden_b.2.2
        have h1 := Int.mul_le_mul_of_nonneg_right hnum_lo (Int.natCast_nonneg den.toRat.2)
        have h2 := Int.mul_le_mul_of_nonneg_left hden_hi (Int.natCast_nonneg num.toRat.2)
        have hA : 149 * (num.toRat.2 : Int) * (den.toRat.2 : Int) = 149 * ((num.toRat.2 : Int) * (den.toRat.2 : Int)) := by ac_rfl
        have hB : 100 * num.toRat.1 * (den.toRat.2 : Int) = 100 * (num.toRat.1 * (den.toRat.2 : Int)) := by ac_rfl
        have hC : (num.toRat.2 : Int) * (100 * den.toRat.1) = 100 * ((num.toRat.2 : Int) * den.toRat.1) := by ac_rfl
        have hD : (num.toRat.2 : Int) * (51 * (den.toRat.2 : Int)) = 51 * ((num.toRat.2 : Int) * (den.toRat.2 : Int)) := by ac_rfl
        rw [hA, hB] at h1; rw [hC, hD] at h2
        have hnn_nd : (0 : Int) ≤ (num.toRat.2 : Int) * (den.toRat.2 : Int) :=
          Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        change 2 * ((num.toRat.2 : Int) * den.toRat.1) ≤ _; omega)
    simp only [show (0 : Int) ≤ 1 by decide, ite_true] at harg_ge2
    obtain ⟨t, ht_eq, ht_fin, ht_s, ht_le1024⟩ := log64_ge_two arg harg_ge2.1 harg_ge2.2.1 harg_ge2.2.2
    dsimp only [inverseSourceLogCalls]
    dsimp only [arg] at ht_eq
    rw [ht_eq]
    have hcs := copysign_props .f64 (by decide) t x ht_fin
    have hmul_cap : (half64.toRat.1 * (FP.copysign t x).toRat.1).natAbs < half64.toRat.2 * (FP.copysign t x).toRat.2 * 2 ^ 11 := by
      rw [hhalf.2.2]; dsimp only
      have ht_nn := (finite_numerator_sign t ht_fin).1 ht_s
      have htabs : ((FP.copysign t x).toRat.1.natAbs : Int) ≤ 1024 * ((FP.copysign t x).toRat.2 : Int) := by
        rw [hcs.2.2.1, hcs.2.2.2, Int.natAbs_of_nonneg ht_nn]; exact ht_le1024
      have hdcs := Int.natCast_pos.mpr (finite_den_pos _ hcs.1)
      have h1 : ((4503599627370496 * (FP.copysign t x).toRat.1).natAbs : Int) < ((9007199254740992 * (FP.copysign t x).toRat.2 * 2048 : Nat) : Int) := by
        rw [Int.natAbs_mul, show (4503599627370496 : Int).natAbs = 4503599627370496 by decide]
        simp only [Int.natCast_mul, natCast_ofNat_int]; omega
      exact Int.ofNat_lt.mp h1
    have hmul_err := fp_mul_err .f64 (by decide) half64 (FP.copysign t x) 11 hhalf.1 hcs.1 (by decide) hmul_cap
    have hmul_s : (FP.mul half64 (FP.copysign t x)).signbit = x.signbit := by
      rw [fp_mul_sign_exact .f64 (by decide) half64 (FP.copysign t x) hhalf.1 hcs.1, hhalf.2.1, hcs.2.1]
      cases x.signbit <;> rfl
    exact ⟨FP.mul half64 (FP.copysign t x), rfl, hmul_err.1, hmul_s⟩

theorem atanh32_interior (x : F32) (hx : x.isfinite = true)
    (hlt : FP.lt (FP.abs x) (FP.ofInt .f32 1) = true) :
    ∃ y, JuliaLean.base.special.hyperbolic.atanh inverseSourceLogCalls (.f32 x) = .ok (.f32 y) ∧
      y.isfinite = true ∧ y.signbit = x.signbit := by
  obtain ⟨y, hy, hfin, hs⟩ := atanh32_body_interior x hx hlt
  exact ⟨y, by unfold JuliaLean.base.special.hyperbolic.atanh; simp [Bind.bind, Except.bind, Pure.pure, Except.pure, hy], hfin, hs⟩

theorem atanh64_interior (x : F64) (hx : x.isfinite = true)
    (hlt : FP.lt (FP.abs x) (FP.ofInt .f64 1) = true) :
    ∃ y, JuliaLean.base.special.hyperbolic.atanh inverseSourceLogCalls (.f64 x) = .ok (.f64 y) ∧
      y.isfinite = true ∧ y.signbit = x.signbit := by
  obtain ⟨y, hy, hfin, hs⟩ := atanh64_body_interior x hx hlt
  exact ⟨y, by unfold JuliaLean.base.special.hyperbolic.atanh; simp [Bind.bind, Except.bind, Pure.pure, Except.pure, hy], hfin, hs⟩

end JuliaLean.Proofs.base.special.hyperbolic.Inverse
