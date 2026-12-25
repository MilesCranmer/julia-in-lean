import JuliaLean.base.special.exp
import JuliaLean.Proofs.base.special.exp.RoundBound
import JuliaLean.Proofs.base.special.exp.Float32Reduction
import JuliaLean.Proofs.base.special.exp.Float64Reduction
import JuliaLean.Proofs.base.special.exp.Float64Nonnegative

/-!
# Exponential threshold bounds for hyperbolic functions

Proves the two threshold properties of `JuliaLean.base.special.exp.exp` needed by
`sinh`, `cosh`, `tanh`, `sech`, and `csch` in `Float32` and `Float64`:
1. `1 ≤ x → 2 ≤ exp x` (non-NaN, nonnegative, possibly `+Inf`),
2. `x ≤ -2 → 0 ≤ exp x ≤ 0.5` (finite, nonnegative).
-/

namespace JuliaLean.Proofs.base.special.hyperbolic.ExpBounds

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov
open JuliaLean.MathFuncs (ExpBase)
open JuliaLean.base.special.exp
open JuliaLean.Proofs.RemainingGaps
open JuliaLean.Proofs.base.special.exp
open JuliaLean.Proofs.base.special.exp.RoundBound
open JuliaLean.Proofs.base.special.exp.Float64Reduction

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096

private theorem natCast_ofNat_int (n : Nat) :
    ((OfNat.ofNat n : Nat) : Int) = (OfNat.ofNat n : Int) := rfl

local macro "expConst " body:ident : term => do
  let ns := Lean.Name.num `_private.JuliaLean.base.special.exp 0
  pure (Lean.mkIdent (ns.append (Lean.Name.append `JuliaLean.base.special.exp body.getId)))

local macro "unfoldExp " body:ident : tactic => do
  let ns := Lean.Name.num `_private.JuliaLean.base.special.exp 0
  let name := Lean.mkIdent (ns.append (Lean.Name.append `JuliaLean.base.special.exp body.getId))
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

theorem magnitude_rat_le_fty (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hm : x.magnitude ≤ y.magnitude) :
    x.toRat.1.natAbs * y.toRat.2 ≤ y.toRat.1.natAbs * x.toRat.2 := by
  cases T with
  | f16 => exact RoundBound.magnitude_rat_le .f16 x y hx hy hm
  | f32 => exact RoundBound.magnitude_rat_le .f32 x y hx hy hm
  | f64 => exact RoundBound.magnitude_rat_le .f64 x y hx hy hm

/-! ## Generic bit-order and rational comparison helpers -/

theorem nonneg_bits_of_le (T : FTy) (c x : FV T)
    (hcn : c.isnan = false) (hcs : c.signbit = false) (hcz : c.iszero = false)
    (hle : FP.le c x = true) :
    x.isnan = false ∧ x.signbit = false ∧ c.toBits ≤ x.toBits := by
  change Fl.le c x = true at hle
  have hxn : x.isnan = false := by
    cases hn : x.isnan
    · rfl
    · simp [Fl.le, Fl.lt, Fl.eq, hcn, hn] at hle
  have hxs : x.signbit = false := by
    cases hs : x.signbit
    · rfl
    · have hne : c.toBits ≠ x.toBits := by
        have hcb := FloatOrdering.nonnegative_bits c hcs
        have hxb : 2 ^ (T.fmt.eb + T.fmt.sb) ≤ x.toBits := of_decide_eq_true hs
        omega
      simp [Fl.le, Fl.lt, Fl.eq, hcn, hxn, hcs, hs, hcz, hne] at hle
  have hb := (FloatOrdering.nonnegative_le_iff c x hcn hxn hcs hxs).mp hle
  exact ⟨hxn, hxs, hb⟩

theorem neg_bits_of_le (T : FTy) (x c : FV T)
    (hcn : c.isnan = false) (hcs : c.signbit = true) (hcz : c.iszero = false)
    (hle : FP.le x c = true) :
    x.isnan = false ∧ x.signbit = true ∧ c.toBits ≤ x.toBits := by
  change Fl.le x c = true at hle
  have hxn : x.isnan = false := by
    cases hn : x.isnan
    · rfl
    · simp [Fl.le, Fl.lt, Fl.eq, hcn, hn] at hle
  have hxs : x.signbit = true := by
    cases hs : x.signbit
    · have hne : x.toBits ≠ c.toBits := by
        have hxb := FloatOrdering.nonnegative_bits x hs
        have hcb : 2 ^ (T.fmt.eb + T.fmt.sb) ≤ c.toBits := of_decide_eq_true hcs
        omega
      simp [Fl.le, Fl.lt, Fl.eq, hcn, hxn, hcs, hs, hcz, hne] at hle
    · rfl
  have hb : c.toBits ≤ x.toBits := by
    simp [Fl.le, Fl.lt, Fl.eq, hxn, hcn, hxs, hcs, hcz] at hle
    omega
  exact ⟨hxn, hxs, hb⟩

theorem rat_ge_one (T : FTy) (x : FV T) (hf : x.isfinite = true)
    (hle : FP.le (FP.ofInt T 1) x = true) :
    (x.toRat.2 : Int) ≤ x.toRat.1 := by
  have h1 : (FP.ofInt T 1).isnan = false ∧ (FP.ofInt T 1).signbit = false ∧
      (FP.ofInt T 1).iszero = false := by cases T <;> decide
  have ⟨_, hxs, _⟩ := nonneg_bits_of_le T (FP.ofInt T 1) x h1.1 h1.2.1 h1.2.2 hle
  have h1eq : FP.ofInt T 1 = Promotion.one T := by cases T <;> decide
  rw [h1eq] at hle
  exact (UnitValue.one_le_iff T x hf hxs).mp hle

theorem rat_le_neg_two (T : FTy) (x : FV T) (hf : x.isfinite = true)
    (hle : FP.le x (FP.ofInt T (-2)) = true) :
    x.toRat.1 ≤ -2 * (x.toRat.2 : Int) := by
  have hc : (FP.ofInt T (-2)).isnan = false ∧ (FP.ofInt T (-2)).signbit = true ∧
      (FP.ofInt T (-2)).iszero = false ∧ (FP.ofInt T (-2)).isfinite = true := by
    cases T <;> decide
  have ⟨_, hxs, hb⟩ := neg_bits_of_le T x (FP.ofInt T (-2)) hc.1 hc.2.1 hc.2.2.1 hle
  have hmag : (FP.ofInt T (-2)).magnitude ≤ x.magnitude := by
    have hW := Nat.two_pow_pos (T.fmt.eb + T.fmt.sb)
    have hxlt : x.toBits < 2 * 2 ^ (T.fmt.eb + T.fmt.sb) := by
      have h : x.toBits < 2 ^ T.fmt.width := x.bits.isLt
      cases T <;> simp [FTy.fmt, half, single, double, Fmt.width] at h ⊢ <;> omega
    have hclt : (FP.ofInt T (-2)).toBits < 2 * 2 ^ (T.fmt.eb + T.fmt.sb) := by
      have h : (FP.ofInt T (-2)).toBits < 2 ^ T.fmt.width := (FP.ofInt T (-2)).bits.isLt
      cases T <;> simp [FTy.fmt, half, single, double, Fmt.width] at h ⊢ <;> omega
    have hxb : 2 ^ (T.fmt.eb + T.fmt.sb) ≤ x.toBits := of_decide_eq_true hxs
    have hcb : 2 ^ (T.fmt.eb + T.fmt.sb) ≤ (FP.ofInt T (-2)).toBits := of_decide_eq_true hc.2.1
    unfold Fl.magnitude
    rw [Nat.mod_eq_sub_mod hcb, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod hxb, Nat.mod_eq_of_lt (by omega)]
    omega
  have hr := magnitude_rat_le_fty T (FP.ofInt T (-2)) x hc.2.2.2 hf hmag
  have hcrat : (FP.ofInt T (-2)).toRat.1.natAbs = 2 * (FP.ofInt T (-2)).toRat.2 ∧
      0 < (FP.ofInt T (-2)).toRat.2 := by cases T <;> decide
  rw [hcrat.1] at hr
  have hnat : 2 * x.toRat.2 ≤ x.toRat.1.natAbs :=
    Nat.le_of_mul_le_mul_right (by
      calc
        (2 * x.toRat.2) * (FP.ofInt T (-2)).toRat.2 =
            (2 * (FP.ofInt T (-2)).toRat.2) * x.toRat.2 := by ac_rfl
        _ ≤ x.toRat.1.natAbs * (FP.ofInt T (-2)).toRat.2 := hr) hcrat.2
  have hneg := (finite_numerator_sign x hf).2 hxs
  omega

theorem lt_neg_of_nonneg (T : FTy) (x c : FV T)
    (hxn : x.isnan = false) (hxs : x.signbit = false)
    (hcn : c.isnan = false) (hcs : c.signbit = true) (hcz : c.iszero = false) :
    FP.lt x c = false ∧ FP.le x c = false := by
  have hne : x.toBits ≠ c.toBits := by
    have hxb := FloatOrdering.nonnegative_bits x hxs
    have hcb : 2 ^ (T.fmt.eb + T.fmt.sb) ≤ c.toBits := of_decide_eq_true hcs
    omega
  constructor
  · change Fl.lt x c = false
    simp [Fl.lt, hxn, hcn, hxs, hcs, hcz]
  · change Fl.le x c = false
    simp [Fl.le, Fl.lt, Fl.eq, hxn, hcn, hxs, hcs, hcz, hne]

theorem lt_pos_of_neg (T : FTy) (c x : FV T)
    (hcn : c.isnan = false) (hcs : c.signbit = false) (hcz : c.iszero = false)
    (hxn : x.isnan = false) (hxs : x.signbit = true) :
    FP.lt c x = false ∧ FP.le c x = false := by
  have hne : c.toBits ≠ x.toBits := by
    have hcb := FloatOrdering.nonnegative_bits c hcs
    have hxb : 2 ^ (T.fmt.eb + T.fmt.sb) ≤ x.toBits := of_decide_eq_true hxs
    omega
  constructor
  · change Fl.lt c x = false
    simp [Fl.lt, hcn, hxn, hcs, hxs, hcz]
  · change Fl.le c x = false
    simp [Fl.le, Fl.lt, Fl.eq, hcn, hxn, hcs, hxs, hcz, hne]

/-! ## `Float32` `exp` bounds -/

private theorem expbKernel32E_acc1_box (x : F32) (hx : Box32 (-2919236) 2919236 x) :
    let acc1 := JuliaLean.MathCov.Exp.horner x [
      FP.lit .f32 0x3f800000, FP.lit .f32 0x3f000000, FP.lit .f32 0x3e2aaaab,
      FP.lit .f32 0x3d2aaa32, FP.lit .f32 0x3c08882e, FP.lit .f32 0x3ab6d3ab,
      FP.lit .f32 0x3950eb8a]
    Box32 6743849 10033367 acc1 := by
  have h7 : Box32 0 1672 (FP.lit .f32 0x3950eb8a) := by decide
  have h6 : Box32 11114 12287 (FP.muladd x (FP.lit .f32 0x3950eb8a) (FP.lit .f32 0x3ab6d3ab)) :=
    horner_box32 2919236 1672 11700 11701 11114 12287 x _ _ (by decide) hx h7 (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have h5 : Box32 65624 74185
      (FP.muladd x (FP.muladd x (FP.lit .f32 0x3950eb8a) (FP.lit .f32 0x3ab6d3ab)) (FP.lit .f32 0x3c08882e)) :=
    horner_box32 2919236 12287 69904 69905 65624 74185 x _ _ (by decide) hx
      ⟨h6.1, by have := h6.2.1; omega, h6.2.2⟩ (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have h4 : Box32 323700 375343
      (FP.muladd x _ (FP.lit .f32 0x3d2aaa32)) :=
    horner_box32 2919236 74185 349521 349522 323700 375343 x _ _ (by decide) hx
      ⟨h5.1, by have := h5.2.1; omega, h5.2.2⟩ (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have h3 : Box32 1267477 1528726
      (FP.muladd x _ (FP.lit .f32 0x3e2aaaab)) :=
    horner_box32 2919236 375343 1398101 1398102 1267477 1528726 x _ _ (by decide) hx
      ⟨h4.1, by have := h4.2.1; omega, h4.2.2⟩ (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have h2 : Box32 3662303 4726305
      (FP.muladd x _ (FP.lit .f32 0x3f000000)) :=
    horner_box32 2919236 1528726 4194304 4194304 3662303 4726305 x _ _ (by decide) hx
      ⟨h3.1, by have := h3.2.1; omega, h3.2.2⟩ (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have h1 : Box32 6743849 10033367
      (FP.muladd x _ (FP.lit .f32 0x3f800000)) :=
    horner_box32 2919236 4726305 8388608 8388608 6743849 10033367 x _ _ (by decide) hx
      ⟨h2.1, by have := h2.2.1; omega, h2.2.2⟩ (by decide)
      (by decide) (by decide) (by decide) (by decide)
  exact h1

theorem expbKernel32E_box (x : F32) (hx : Box32 (-2919236) 2919236 x) :
    Box32 4896991 11880225 (expbKernel32 .e x) := by
  have h1 := expbKernel32E_acc1_box x hx
  exact horner_box32 2919236 10033367 8388608 8388608 4896991 11880225 x _ _ (by decide) hx
    ⟨h1.1, by have := h1.2.1; omega, h1.2.2⟩ (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem expbKernel32E_ge_one (x : F32) (hx : Box32 (-2919236) 2919236 x)
    (hpos : 0 ≤ x.toRat.1) :
    Box32 8388608 11880225 (expbKernel32 .e x) := by
  have h1 := expbKernel32E_acc1_box x hx
  have hbox := expbKernel32E_box x hx
  refine ⟨hbox.1, ?_, hbox.2.2⟩
  let acc1 := JuliaLean.MathCov.Exp.horner x [
    FP.lit .f32 0x3f800000, FP.lit .f32 0x3f000000, FP.lit .f32 0x3e2aaaab,
    FP.lit .f32 0x3d2aaa32, FP.lit .f32 0x3c08882e, FP.lit .f32 0x3ab6d3ab,
    FP.lit .f32 0x3950eb8a]
  have hfma := fma32_eq_roundRat x acc1 (FP.lit .f32 0x3f800000) hx.1 h1.1 (by decide)
  rcases hfma with ⟨s, hs⟩
  have h1rat : (FP.lit .f32 0x3f800000).toRat = (8388608, 8388608) := by decide
  have hdx := finite_denominator_positive x hx.1
  have hda := finite_denominator_positive acc1 h1.1
  have ha_nn : 0 ≤ acc1.toRat.1 := by
    have h1L : 6743849 * (acc1.toRat.2 : Int) ≤ 8388608 * acc1.toRat.1 := h1.2.1
    have := Int.natCast_pos.mpr hda; omega
  have hprod_nn : 0 ≤ x.toRat.1 * acc1.toRat.1 := Int.mul_nonneg hpos ha_nn
  have hnum_ge : ((x.toRat.2 * acc1.toRat.2 * (FP.lit .f32 0x3f800000).toRat.2 : Nat) : Int) ≤
      x.toRat.1 * acc1.toRat.1 * ((FP.lit .f32 0x3f800000).toRat.2 : Int) +
        (FP.lit .f32 0x3f800000).toRat.1 * ((x.toRat.2 * acc1.toRat.2 : Nat) : Int) := by
    rw [h1rat]; simp only [Int.natCast_mul]; omega
  have hge1 := RationalOrder.roundRat_at_least_one .f32 _ _ s
    (Nat.mul_pos (Nat.mul_pos hdx hda) (by decide)) hnum_ge
  have hle1 : Fl.le (Promotion.one .f32) (expbKernel32 .e x) = true := by
    change Fl.le (Promotion.one .f32) (FP.muladd x acc1 (FP.lit .f32 0x3f800000)) = true
    change Fl.le (Promotion.one .f32) (FP.fma x acc1 (FP.lit .f32 0x3f800000)) = true
    rw [hs]; exact hge1
  have hs0 : (expbKernel32 .e x).signbit = false :=
    Box32.nonnegative 4896991 11880225 _ hbox (by decide)
  have hrat1 := (UnitValue.one_le_iff .f32 _ hbox.1 hs0).mp hle1
  omega

private theorem pow2Bits32_eq (p : Int) (hL : 1 ≤ p) (hU : p ≤ 254) :
    (expConst pow2Bits32) p =
      Fl.ofBits (p.toNat * 2 ^ 23) := by
  unfoldExp pow2Bits32
  have hp : (JInt.wrap .i32 p).val = p :=
    wrapInt_of_inRange .i32 p (by change -2147483648 ≤ p ∧ p ≤ 2147483647; omega)
  have hmul : (JInt.wrap .u32 (p * 2 ^ 23)).val = p * 2 ^ 23 :=
    wrapInt_of_inRange .u32 (p * 2 ^ 23) (by change 0 ≤ p * 8388608 ∧ p * 8388608 ≤ 4294967295; omega)
  simp only [hp, hmul, JuliaLean.base.float.bitcast_to_float, JuliaLean.C.jlBitcast,
    JuliaLean.C.fromJInt, BitVec.toNat_ofInt]
  have hmod : (p * 2 ^ 23) % (2 ^ 32 : Int) = p * 2 ^ 23 :=
    Int.emod_eq_of_lt (by omega) (by change p * 8388608 < 4294967296; omega)
  have htoNat : (p * 2 ^ 23).toNat = p.toNat * 2 ^ 23 := by omega
  change (Fl.ofBits (((p * 2 ^ 23) % (2 ^ 32 : Int)).toNat) : F32) = _
  rw [hmod, htoNat]

private theorem pow2Bits32_class (p : Int) (hL : 1 ≤ p) (hU : p ≤ 254) :
    let q := (expConst pow2Bits32) p
    q.isfinite = true ∧ q.signbit = false ∧ q.toBits = p.toNat * 2 ^ 23 := by
  dsimp only
  rw [pow2Bits32_eq p hL hU]
  let m : Nat := p.toNat * 8388608
  have hb : m < FTy.f32.fmt.emax * 2 ^ FTy.f32.fmt.sb := by
    change p.toNat * 8388608 < 2139095040; omega
  have hf := FloatPacking.magnitude_finite .f32 false m hb
  have hc := FloatPacking.magnitude_class .f32 false m (Nat.le_of_lt hb)
  simp only [Bool.false_eq_true, ite_false, Nat.zero_add] at hf hc
  have hbits : (Fl.ofBits m : F32).toBits = m :=
    FloatOrdering.magnitude_bits .f32 m (Nat.le_of_lt hb)
  exact ⟨hf, hc.2, hbits⟩

private theorem roundRat32_ge_two (n : Int) (d : Nat) (s : Bool) (hd : 0 < d)
    (hge : 2 * (d : Int) ≤ n) :
    let y : F32 := Fl.roundRat n d s
    y.isnan = false ∧ y.signbit = false ∧ FP.le (FP.ofInt .f32 2) y = true := by
  let y : F32 := Fl.roundRat n d s
  have hc := RationalRounding.roundRat_class .f32 n d s hd
  have hyn : y.isnan = false := hc.1
  have hys : y.signbit = false := hc.2.trans (by simp [show n ≠ 0 by omega, show ¬ n < 0 by omega])
  refine ⟨hyn, hys, ?_⟩
  by_cases hinf : y.isinf = true
  · have hyinf : y = Fl.inf false := inf_eq_of_isinf_nonneg .f32 y hinf hys
    change FP.le (FP.ofInt .f32 2) y = true
    rw [hyinf]; decide
  · have hyf := finite_of_not_nan_not_inf_local y hyn (Bool.eq_false_iff.mpr hinf)
    by_cases hle : (FP.ofInt .f32 2).toBits ≤ y.toBits
    · exact (FloatOrdering.nonnegative_le_iff _ y (by decide) hyn (by decide) hys).mpr hle
    · exfalso
      have hpos : 0 < n := by omega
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
      have huf : ¬ Fl.floorLog2Rat n.natAbs d < -((FTy.f32.fmt.bias : Int) + FTy.f32.fmt.sb) - 1 := by
        change ¬ Fl.floorLog2Rat n.natAbs d < -151; omega
      have hyunfold : y = Fl.roundRat n d s := rfl
      simp only [Fl.roundRat, beq_iff_eq, hd0, hn0, ite_false, hnsign, decide_false, huf] at hyunfold
      by_cases hover : Fl.floorLog2Rat n.natAbs d ≥ (FTy.f32.fmt.emax : Int) - FTy.f32.fmt.bias
      · simp only [hover, ite_true] at hyunfold
        rw [hyunfold] at hinf; exact hinf (by decide)
      · simp only [hover, ite_false] at hyunfold
        let e := Fl.floorLog2Rat n.natAbs d
        let k : Int := max (e - FTy.f32.fmt.sb) (1 - (FTy.f32.fmt.bias : Int) - FTy.f32.fmt.sb)
        have hk_eq : k = e - 23 := by
          dsimp only [k, e]; change max (Fl.floorLog2Rat n.natAbs d - 23) (-149) = _; omega
        let scaled := if k ≥ 0 then (n.natAbs, d * 2 ^ k.toNat) else (n.natAbs * 2 ^ (-k).toNat, d)
        let q := Fl.roundQuotient scaled.1 scaled.2
        have hq_lo : 2 ^ 23 ≤ q :=
          RationalScale.scaled_roundQuotient_lower_bound n.natAbs d 23 k (by omega) hd (by omega)
        have hq_hi : q ≤ 2 ^ 24 :=
          RationalScale.scaled_roundQuotient_bound n.natAbs d 23 k hd (by omega)
        have hq0 : q ≠ 0 := by omega
        have hybits : 0x40000000 ≤ y.toBits := by
          rw [hyunfold]
          change 0x40000000 ≤ (Fl.packRounded false q k : F32).toBits
          unfold Fl.packRounded
          simp only [beq_iff_eq, hq0, ite_false]
          by_cases hcarry : q ≥ 2 ^ (FTy.f32.fmt.sb + 1)
          · simp only [hcarry, ite_true]
            have hcarry' : q ≥ 16777216 := hcarry
            by_cases hov2 : k + 1 + (FTy.f32.fmt.bias : Int) + FTy.f32.fmt.sb ≥ FTy.f32.fmt.emax
            · simp only [hov2, ite_true]; decide
            · simp only [hov2, ite_false]
              have hq2_ge : ¬ q / 2 < 2 ^ FTy.f32.fmt.sb := by
                change ¬ q / 2 < 8388608; omega
              simp only [hq2_ge, ite_false, Bool.false_eq_true, Nat.zero_add]
              have hraw : 129 ≤ (k + 1 + (FTy.f32.fmt.bias : Int) + FTy.f32.fmt.sb).toNat ∧
                  (k + 1 + (FTy.f32.fmt.bias : Int) + FTy.f32.fmt.sb).toNat < 255 := by
                change 129 ≤ (k + 1 + 127 + 23).toNat ∧ (k + 1 + 127 + 23).toNat < 255
                change ¬ k + 1 + 127 + 23 ≥ 255 at hov2
                omega
              have hle_m : (k + 1 + (FTy.f32.fmt.bias : Int) + FTy.f32.fmt.sb).toNat * 2 ^ FTy.f32.fmt.sb +
                  (q / 2 - 2 ^ FTy.f32.fmt.sb) ≤ FTy.f32.fmt.emax * 2 ^ FTy.f32.fmt.sb := by
                change _ * 8388608 + (q / 2 - 8388608) ≤ 2139095040; omega
              rw [FloatOrdering.magnitude_bits .f32 _ hle_m]
              change 1073741824 ≤ _ * 8388608 + (q / 2 - 8388608)
              omega
          · simp only [hcarry, ite_false]
            by_cases hov2 : k + (FTy.f32.fmt.bias : Int) + FTy.f32.fmt.sb ≥ FTy.f32.fmt.emax
            · simp only [hov2, ite_true]; decide
            · simp only [hov2, ite_false]
              have hq_ge : ¬ q < 2 ^ FTy.f32.fmt.sb := by change ¬ q < 8388608; omega
              simp only [hq_ge, ite_false, Bool.false_eq_true, Nat.zero_add]
              have hraw : 128 ≤ (k + (FTy.f32.fmt.bias : Int) + FTy.f32.fmt.sb).toNat ∧
                  (k + (FTy.f32.fmt.bias : Int) + FTy.f32.fmt.sb).toNat < 255 := by
                change 128 ≤ (k + 127 + 23).toNat ∧ (k + 127 + 23).toNat < 255
                change ¬ k + 127 + 23 ≥ 255 at hov2
                omega
              have hle_m : (k + (FTy.f32.fmt.bias : Int) + FTy.f32.fmt.sb).toNat * 2 ^ FTy.f32.fmt.sb +
                  (q - 2 ^ FTy.f32.fmt.sb) ≤ FTy.f32.fmt.emax * 2 ^ FTy.f32.fmt.sb := by
                change _ * 8388608 + (q - 8388608) ≤ 2139095040; omega
              rw [FloatOrdering.magnitude_bits .f32 _ hle_m]
              change 1073741824 ≤ _ * 8388608 + (q - 8388608)
              omega
        have h2b : (FP.ofInt .f32 2).toBits = 0x40000000 := by decide
        omega

private theorem le_half_of_box32 (y : F32) (hy : Box32 0 4194304 y) (hys : y.signbit = false) :
    y.isfinite = true ∧ y.signbit = false ∧ FP.le y (FP.lit .f32 0x3f000000) = true := by
  refine ⟨hy.1, hys, ?_⟩
  have hyn := UnitValue.finite_not_nan y hy.1
  by_cases hb : y.toBits ≤ 0x3f000000
  · exact (FloatOrdering.nonnegative_le_iff y (FP.lit .f32 0x3f000000) hyn (by decide) hys (by decide)).mpr hb
  · exfalso
    have hmag_y : y.magnitude = y.toBits := Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits y hys)
    have hyn_nn := (finite_numerator_sign y hy.1).1 hys
    have hEq : (y.toRat.1.natAbs : Int) = y.toRat.1 := Int.natAbs_of_nonneg hyn_nn
    let c1 : F32 := FP.lit .f32 0x3f000001
    have hmag_c1 : c1.magnitude = 0x3f000001 := by decide
    have hle_m1 : c1.magnitude ≤ y.magnitude := by rw [hmag_y, hmag_c1]; omega
    have hr1 := RoundBound.magnitude_rat_le .f32 c1 y (by decide) hy.1 hle_m1
    have hc1r : c1.toRat = (8388609, 16777216) := by decide
    change c1.toRat.1.natAbs * y.toRat.2 ≤ y.toRat.1.natAbs * c1.toRat.2 at hr1
    rw [hc1r] at hr1; dsimp only at hr1
    rw [show (8388609 : Int).natAbs = 8388609 by decide] at hr1
    have hhr1 := Int.ofNat_le.mpr hr1
    simp only [Int.natCast_mul, natCast_ofNat_int, hEq] at hhr1
    have hbox := hy.2.2
    have hyd := Int.natCast_pos.mpr (finite_denominator_positive y hy.1)
    omega

private theorem roundRat32_le_half_of_quarter (n : Int) (d : Nat) (hd : 0 < d)
    (hnn : 0 ≤ n) (hle : 4 * n ≤ (d : Int)) :
    let y : F32 := Fl.roundRat n d false
    y.isfinite = true ∧ y.signbit = false ∧ FP.le y (FP.lit .f32 0x3f000000) = true := by
  let y : F32 := Fl.roundRat n d false
  have hcap : n.natAbs < d * 2 ^ 2 := by omega
  have hpow : ((2 ^ (FTy.f32.fmt.sb + 2 - 2) : Nat) : Int) = 8388608 := by decide
  have hrb := round_between .f32 n d false 2 (-1) 4194304 hd (by decide) hcap
    (by rw [hpow]; omega) (by rw [hpow]; omega)
  have hc := RationalRounding.roundRat_class .f32 n d false hd
  have hys : y.signbit = false := hc.2.trans (by
    by_cases hn0 : n = 0 <;> simp [hn0, show ¬ n < 0 by omega])
  have hy_nn := (finite_numerator_sign y hrb.1).1 hys
  exact le_half_of_box32 y ⟨hrb.1, by omega, hrb.2.2⟩ hys

private theorem mul32_ge_two (a b : F32) (ha : a.isfinite = true) (hb : b.isfinite = true)
    (hsa : a.signbit = false) (hsb : b.signbit = false)
    (hge : 2 * ((a.toRat.2 * b.toRat.2 : Nat) : Int) ≤ a.toRat.1 * b.toRat.1) :
    let y := FP.mul a b
    y.isnan = false ∧ y.signbit = false ∧ FP.le (FP.ofInt .f32 2) y = true := by
  rw [RoundBound.mul32_eq_roundRat a b ha hb]
  simp only [hsa, hsb, bne_self_eq_false]
  exact roundRat32_ge_two (a.toRat.1 * b.toRat.1) (a.toRat.2 * b.toRat.2) false
    (Nat.mul_pos (finite_denominator_positive a ha) (finite_denominator_positive b hb)) hge

private theorem mul32_le_half_of_quarter (a b : F32) (ha : a.isfinite = true) (hb : b.isfinite = true)
    (hsa : a.signbit = false) (hsb : b.signbit = false)
    (hle : 4 * (a.toRat.1 * b.toRat.1) ≤ ((a.toRat.2 * b.toRat.2 : Nat) : Int)) :
    let y := FP.mul a b
    y.isfinite = true ∧ y.signbit = false ∧ FP.le y (FP.lit .f32 0x3f000000) = true := by
  rw [RoundBound.mul32_eq_roundRat a b ha hb]
  simp only [hsa, hsb, bne_self_eq_false]
  have hna := (finite_numerator_sign a ha).1 hsa
  have hnb := (finite_numerator_sign b hb).1 hsb
  exact roundRat32_le_half_of_quarter (a.toRat.1 * b.toRat.1) (a.toRat.2 * b.toRat.2)
    (Nat.mul_pos (finite_denominator_positive a ha) (finite_denominator_positive b hb))
    (Int.mul_nonneg hna hnb) hle

private theorem f32_index_bounds (x : F32) (hx : x.isfinite = true)
    (hcap : x.toRat.1.natAbs ≤ 104 * x.toRat.2) :
    let c := logBInv32 .e
    let n := FP.roundI (FP.mul x c)
    let j := (FP.unsafeTrunc .i32 n).val
    let D : Int := (x.toRat.2 * c.toRat.2 : Nat)
    let N := x.toRat.1 * c.toRat.1
    n.isfinite = true ∧ n.toRat.1 = j * (n.toRat.2 : Int) ∧
      -65537 * D ≤ 131072 * (j * D - N) ∧ 131072 * (j * D - N) ≤ 65537 * D := by
  let c := logBInv32 .e
  have hc : c.isfinite = true ∧ c.toRat = (12102203, 8388608) := by decide
  have hprod : (x.toRat.1 * c.toRat.1).natAbs ≤ (x.toRat.2 * c.toRat.2) * 152 := by
    rw [Int.natAbs_mul, hc.2]
    dsimp only
    rw [show (12102203 : Int).natAbs = 12102203 by decide]
    have hmul := Nat.mul_le_mul_right 12102203 hcap
    omega
  dsimp only
  rw [RoundBound.mul32_eq_roundRat x c hx hc.1]
  let prod : F32 := Fl.roundRat (x.toRat.1 * c.toRat.1)
    (x.toRat.2 * c.toRat.2) (x.signbit != c.signbit)
  obtain ⟨j, hj, hnf, hnv, hL, hU⟩ := RoundBound.roundThenInt32 (x.toRat.1 * c.toRat.1)
    (x.toRat.2 * c.toRat.2) (x.signbit != c.signbit)
    (Nat.mul_pos (finite_denominator_positive x hx) (finite_denominator_positive c hc.1)) hprod
  have htr : (FP.unsafeTrunc .i32 (FP.roundI prod)).val = j := by
    have hdn := Int.natCast_pos.mpr (finite_denominator_positive _ hnf)
    change wrapInt .i32 ((FP.roundI prod).toRat.1.tdiv ((FP.roundI prod).toRat.2 : Int)) = j
    rw [hnv, Int.mul_tdiv_cancel _ (Int.ne_of_gt hdn)]
    exact wrapInt_of_inRange .i32 j (by change -2147483648 ≤ j ∧ j ≤ 2147483647; omega)
  change (FP.roundI prod).isfinite = true ∧
    (FP.roundI prod).toRat.1 = (FP.unsafeTrunc .i32 (FP.roundI prod)).val * ((FP.roundI prod).toRat.2 : Int) ∧ _
  rw [htr]
  exact ⟨hnf, hnv, hL, hU⟩

private theorem f32_j_ge_one (xn xd j : Int) (hxd : 0 < xd) (hx1 : xd ≤ xn)
    (hnearL : -65537 * (xd * 8388608) ≤ 131072 * (j * (xd * 8388608) - xn * 12102203)) :
    1 ≤ j := by
  have hmul : xd * 12102203 ≤ xn * 12102203 := Int.mul_le_mul_of_nonneg_right hx1 (by decide)
  by_cases h : 1 ≤ j
  · exact h
  · have hj0 : j ≤ 0 := by omega
    have hjm : j * (xd * 8388608) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hj0 (by omega)
    omega

private theorem f32_j_le_neg_three (xn xd j : Int) (hxd : 0 < xd) (hx2 : xn ≤ -2 * xd)
    (hnearU : 131072 * (j * (xd * 8388608) - xn * 12102203) ≤ 65537 * (xd * 8388608)) :
    j ≤ -3 := by
  have hmul : xn * 12102203 ≤ (-2 * xd) * 12102203 := Int.mul_le_mul_of_nonneg_right hx2 (by decide)
  by_cases h : j ≤ -3
  · exact h
  · have hj2 : -2 ≤ j := by omega
    have hjm : -2 * (xd * 8388608) ≤ j * (xd * 8388608) := Int.mul_le_mul_of_nonneg_right hj2 (by omega)
    omega

private theorem f32_j_le_neg_125 (xn xd j : Int) (hxd : 0 < xd) (hx87 : xn ≤ -87 * xd)
    (hnearU : 131072 * (j * (xd * 8388608) - xn * 12102203) ≤ 65537 * (xd * 8388608)) :
    j ≤ -125 := by
  have hmul : xn * 12102203 ≤ (-87 * xd) * 12102203 := Int.mul_le_mul_of_nonneg_right hx87 (by decide)
  by_cases h : j ≤ -125
  · exact h
  · have hj124 : -124 ≤ j := by omega
    have hjm : -124 * (xd * 8388608) ≤ j * (xd * 8388608) := Int.mul_le_mul_of_nonneg_right hj124 (by omega)
    omega

private theorem exp32_j1_sp_ge_one (x nFloat : F32) (hxf : x.isfinite = true) (hnf : nFloat.isfinite = true)
    (hx1 : (x.toRat.2 : Int) ≤ x.toRat.1)
    (hnv : nFloat.toRat.1 = 1 * (nFloat.toRat.2 : Int))
    (hx_hi : 100 * x.toRat.1 ≤ 105 * (x.toRat.2 : Int))
    (hrbox : Box32 (-2919236) 2919236 (FP.muladd nFloat (logBL32 .e) (FP.muladd nFloat (logBU32 .e) x))) :
    Box32 8388608 11880225 (expbKernel32 .e (FP.muladd nFloat (logBL32 .e) (FP.muladd nFloat (logBU32 .e) x))) := by
  let r1 := FP.muladd nFloat (logBU32 .e) x
  let r := FP.muladd nFloat (logBL32 .e) r1
  have hxd := Int.natCast_pos.mpr (finite_denominator_positive x hxf)
  have hpow32 : ((2 ^ (FTy.f32.fmt.sb + 2 - 2) : Nat) : Int) = 8388608 := by decide
  have hr1_box : Box32 2574000 3000000 r1 := by
    obtain ⟨s1, hs1⟩ := RoundBound.fma32_eq_roundRat nFloat (logBU32 .e) x hnf (by decide) hxf
    change r1 = Fl.roundRat _ _ s1 at hs1
    rw [hs1]
    have hu : (logBU32 .e).toRat = (-11629056, 16777216) := by decide
    have hnd := finite_denominator_positive nFloat hnf
    rw [hnv, hu]
    simp only [Int.one_mul, Int.natCast_mul, natCast_ofNat_int]
    have hnf_pos : 0 < (nFloat.toRat.2 : Int) := Int.natCast_pos.mpr hnd
    let P : Int := (nFloat.toRat.2 : Int) * (x.toRat.2 : Int)
    have hP_pos : 0 < P := Int.mul_pos hnf_pos hxd
    have hterm1 : (nFloat.toRat.2 : Int) * (-11629056) * (x.toRat.2 : Int) = -11629056 * P := by
      dsimp only [P]; ac_rfl
    have hmul_lo := Int.mul_le_mul_of_nonneg_left hx1 (Int.le_of_lt hnf_pos)
    have hmul_hi := Int.mul_le_mul_of_nonneg_left hx_hi (Int.le_of_lt hnf_pos)
    have hterm2_lo : 16777216 * P ≤ x.toRat.1 * ((nFloat.toRat.2 : Int) * 16777216) := by
      calc
        16777216 * P = (nFloat.toRat.2 : Int) * (x.toRat.2 : Int) * 16777216 := by dsimp only [P]; ac_rfl
        _ ≤ (nFloat.toRat.2 : Int) * x.toRat.1 * 16777216 := Int.mul_le_mul_of_nonneg_right hmul_lo (by decide)
        _ = x.toRat.1 * ((nFloat.toRat.2 : Int) * 16777216) := by ac_rfl
    have hterm2_hi : 100 * (x.toRat.1 * ((nFloat.toRat.2 : Int) * 16777216)) ≤ 105 * (16777216 * P) := by
      calc
        100 * (x.toRat.1 * ((nFloat.toRat.2 : Int) * 16777216)) =
            (nFloat.toRat.2 : Int) * (100 * x.toRat.1) * 16777216 := by ac_rfl
        _ ≤ (nFloat.toRat.2 : Int) * (105 * (x.toRat.2 : Int)) * 16777216 :=
          Int.mul_le_mul_of_nonneg_right hmul_hi (by decide)
        _ = 105 * (16777216 * P) := by dsimp only [P]; ac_rfl
    let num1 : Int := (nFloat.toRat.2 : Int) * (-11629056) * (x.toRat.2 : Int) +
      x.toRat.1 * ((nFloat.toRat.2 : Int) * 16777216)
    have hnum_bounds : 5148160 * P ≤ num1 ∧ num1 ≤ 5987021 * P := by
      dsimp only [num1]; rw [hterm1]; omega
    have hden_cast : ((nFloat.toRat.2 * 16777216 * x.toRat.2 : Nat) : Int) = 16777216 * P := by
      simp only [Int.natCast_mul, P]
      rw [show ((16777216 : Nat) : Int) = 16777216 from rfl]
      ac_rfl
    have hcap : num1.natAbs < nFloat.toRat.2 * 16777216 * x.toRat.2 * 2 ^ 2 := by
      have hnn1 : 0 ≤ num1 := by omega
      have h1 : (num1.natAbs : Int) < ((nFloat.toRat.2 * 16777216 * x.toRat.2 * 4 : Nat) : Int) := by
        rw [Int.natAbs_of_nonneg hnn1, Int.natCast_mul, hden_cast, show ((4 : Nat) : Int) = 4 from rfl]; omega
      exact Int.ofNat_lt.mp h1
    exact round_between .f32 num1 (nFloat.toRat.2 * 16777216 * x.toRat.2) s1 2 2574000 3000000
      (Nat.mul_pos (Nat.mul_pos hnd (by decide)) (finite_denominator_positive x hxf))
      (by decide) hcap
      (by rw [hpow32, hden_cast]; omega)
      (by rw [hpow32, hden_cast]; omega)
  have hr_nn : 0 ≤ r.toRat.1 := by
    obtain ⟨s2, hs2⟩ := RoundBound.fma32_eq_roundRat nFloat (logBL32 .e) r1 hnf (by decide) hr1_box.1
    have hl : (logBL32 .e).toRat = (-12566158, 8796093022208) := by decide
    have hnd := finite_denominator_positive nFloat hnf
    have hrd := finite_denominator_positive r1 hr1_box.1
    have hdn : 0 < nFloat.toRat.2 * (logBL32 .e).toRat.2 * r1.toRat.2 :=
      Nat.mul_pos (Nat.mul_pos hnd (by decide)) hrd
    have hnum_pos : 0 < nFloat.toRat.1 * (logBL32 .e).toRat.1 * (r1.toRat.2 : Int) +
        r1.toRat.1 * ((nFloat.toRat.2 * (logBL32 .e).toRat.2 : Nat) : Int) := by
      rw [hnv, hl]; simp only [Int.one_mul, Int.natCast_mul]
      rw [show ((8796093022208 : Nat) : Int) = 8796093022208 from rfl]
      let Q : Int := (nFloat.toRat.2 : Int) * (r1.toRat.2 : Int)
      have hQ_pos : 0 < Q := Int.mul_pos (Int.natCast_pos.mpr hnd) (Int.natCast_pos.mpr hrd)
      have ht1 : (nFloat.toRat.2 : Int) * (-12566158) * (r1.toRat.2 : Int) = -12566158 * Q := by
        dsimp only [Q]; ac_rfl
      have hr1L := hr1_box.2.1
      have hmul := Int.mul_le_mul_of_nonneg_left hr1L (Int.natCast_nonneg nFloat.toRat.2)
      have hscale : 2574000 * Q * 1048576 ≤ r1.toRat.1 * ((nFloat.toRat.2 : Int) * 8796093022208) := by
        calc
          2574000 * Q * 1048576 = (nFloat.toRat.2 : Int) * (2574000 * (r1.toRat.2 : Int)) * 1048576 := by
            dsimp only [Q]; ac_rfl
          _ ≤ (nFloat.toRat.2 : Int) * (8388608 * r1.toRat.1) * 1048576 :=
            Int.mul_le_mul_of_nonneg_right hmul (by decide)
          _ = r1.toRat.1 * ((nFloat.toRat.2 : Int) * 8796093022208) := by
            rw [show (8796093022208 : Int) = 8388608 * 1048576 by decide]; ac_rfl
      rw [ht1]; omega
    have hrs : r.signbit = false := by
      change (FP.fma nFloat (logBL32 .e) r1).signbit = false
      rw [hs2, RationalRounding.roundRat_sign .f32 _ _ s2 hdn]
      have hne : nFloat.toRat.1 * (logBL32 .e).toRat.1 * (r1.toRat.2 : Int) +
          r1.toRat.1 * ((nFloat.toRat.2 * (logBL32 .e).toRat.2 : Nat) : Int) ≠ 0 := by omega
      have hge0 : ¬ nFloat.toRat.1 * (logBL32 .e).toRat.1 * (r1.toRat.2 : Int) +
          r1.toRat.1 * ((nFloat.toRat.2 * (logBL32 .e).toRat.2 : Nat) : Int) < 0 := by omega
      simp only [hne, ite_false, hge0, decide_false]
    exact (finite_numerator_sign r hrbox.1).1 hrs
  exact expbKernel32E_ge_one r hrbox hr_nn

private theorem exp32_ge_two_post (j : Int) (sp : F32)
    (hj1 : 1 ≤ j) (hjU : j ≤ 128) (hsp_box : Box32 4896991 11880225 sp)
    (hsp1 : j = 1 → Box32 8388608 11880225 sp) :
    let power := JInt.wrap .i32 (j + 127)
    let (power, smallPart) :=
      if j == 128 then (JInt.wrap .i32 (power.val - 1), FP.mul sp (FP.ofInt .f32 2))
      else (power, sp)
    let y := FP.mul smallPart ((expConst pow2Bits32) power.val)
    y.isnan = false ∧ y.signbit = false ∧ FP.le (FP.ofInt .f32 2) y = true := by
  dsimp only
  have hsp_s : sp.signbit = false := Box32.nonnegative 4896991 11880225 sp hsp_box (by decide)
  have hpw : (JInt.wrap .i32 (j + 127)).val = j + 127 :=
    wrapInt_of_inRange .i32 (j + 127) (by change -2147483648 ≤ j + 127 ∧ j + 127 ≤ 2147483647; omega)
  by_cases hj128 : j = 128
  · have hbe : (j == 128) = true := beq_iff_eq.mpr hj128
    simp only [hbe, ite_true, hpw]
    have hpw2 : (JInt.wrap .i32 (j + 127 - 1)).val = 254 := by rw [hj128]; decide
    rw [hpw2]
    have hq := pow2Bits32_class 254 (by decide) (by decide)
    have hq_ge : 4 * (((expConst pow2Bits32) 254).toRat.2 : Int) ≤ ((expConst pow2Bits32) 254).toRat.1 := by
      rw [pow2Bits32_eq 254 (by decide) (by decide)]; decide
    let sp2 := FP.mul sp (FP.ofInt .f32 2)
    have hsp2_box : Box32 8388608 25000000 sp2 := by
      have hsp2_eq := RoundBound.mul32_eq_roundRat sp (FP.ofInt .f32 2) hsp_box.1 (by decide)
      have h2rat : (FP.ofInt .f32 2).toRat = (8388608, 4194304) ∧ (FP.ofInt .f32 2).signbit = false := by decide
      dsimp only [sp2]; rw [hsp2_eq, hsp_s, h2rat.2, bne_self_eq_false, h2rat.1]; dsimp only
      have hspL := hsp_box.2.1; have hspU := hsp_box.2.2
      have hsn := (finite_numerator_sign sp hsp_box.1).1 hsp_s
      have hpow32 : ((2 ^ (FTy.f32.fmt.sb + 2 - 2) : Nat) : Int) = 8388608 := by decide
      have hsd := Int.natCast_pos.mpr (finite_denominator_positive sp hsp_box.1)
      have hcap : (sp.toRat.1 * 8388608).natAbs < (sp.toRat.2 * 4194304) * 2 ^ 2 := by
        have h1 : ((sp.toRat.1 * 8388608).natAbs : Int) < (((sp.toRat.2 * 4194304) * 4 : Nat) : Int) := by
          simp only [Int.natCast_mul, natCast_ofNat_int]; omega
        exact Int.ofNat_lt.mp h1
      exact round_between .f32 _ _ false 2 8388608 25000000
        (Nat.mul_pos (finite_denominator_positive sp hsp_box.1) (by decide))
        (by decide) hcap
        (by rw [hpow32]; simp only [Int.natCast_mul, natCast_ofNat_int]; omega)
        (by rw [hpow32]; simp only [Int.natCast_mul, natCast_ofNat_int]; omega)
    have hsp2_s : sp2.signbit = false := Box32.nonnegative 8388608 25000000 sp2 hsp2_box (by decide)
    apply mul32_ge_two sp2 _ hsp2_box.1 hq.1 hsp2_s hq.2.1
    have hsp2_ge : (sp2.toRat.2 : Int) ≤ sp2.toRat.1 := by have := hsp2_box.2.1; omega
    have hq_nn : 0 ≤ ((expConst pow2Bits32) 254).toRat.1 := by omega
    simp only [Int.natCast_mul]
    have h1 := Int.mul_le_mul_of_nonneg_right hsp2_ge hq_nn
    have h2 := Int.mul_le_mul_of_nonneg_left hq_ge (Int.natCast_nonneg sp2.toRat.2)
    have hh_nn : 0 ≤ (sp2.toRat.2 : Int) * (((expConst pow2Bits32) 254).toRat.2 : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have h3 : 4 * ((sp2.toRat.2 : Int) * ((expConst pow2Bits32) 254).toRat.2) ≤
        sp2.toRat.1 * ((expConst pow2Bits32) 254).toRat.1 := by
      calc
        4 * ((sp2.toRat.2 : Int) * _) = (sp2.toRat.2 : Int) * (4 * _) := by ac_rfl
        _ ≤ (sp2.toRat.2 : Int) * _ := h2
        _ ≤ sp2.toRat.1 * _ := h1
    omega
  · have hbe : (j == 128) = false := beq_eq_false_iff_ne.mpr hj128
    simp only [hbe, Bool.false_eq_true, ite_false, hpw]
    by_cases hj2 : 2 ≤ j
    · have hq := pow2Bits32_class (j + 127) (by omega) (by omega)
      let q := (expConst pow2Bits32) (j + 127)
      have hq_ge4 : 4 * (q.toRat.2 : Int) ≤ q.toRat.1 := by
        have h4 : (FP.ofInt .f32 4).isfinite = true ∧ (FP.ofInt .f32 4).magnitude = 0x40800000 ∧
            (FP.ofInt .f32 4).toRat = (8388608, 2097152) := by decide
        have hqmag : q.magnitude = q.toBits := Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits q hq.2.1)
        have hle_m : (FP.ofInt .f32 4).magnitude ≤ q.magnitude := by
          rw [h4.2.1, hqmag, hq.2.2]; change 129 * 8388608 ≤ (j + 127).toNat * 8388608; omega
        have hr := magnitude_rat_le_fty .f32 (FP.ofInt .f32 4) q h4.1 hq.1 hle_m
        rw [h4.2.2] at hr; dsimp only at hr
        rw [show (8388608 : Int).natAbs = 8388608 by decide] at hr
        have hqnn := (finite_numerator_sign q hq.1).1 hq.2.1
        have hEq : (q.toRat.1.natAbs : Int) = q.toRat.1 := Int.natAbs_of_nonneg hqnn
        have hrI := Int.ofNat_le.mpr hr
        simp only [Int.natCast_mul, natCast_ofNat_int, hEq] at hrI
        omega
      apply mul32_ge_two sp q hsp_box.1 hq.1 hsp_s hq.2.1
      have hsp_half : (sp.toRat.2 : Int) ≤ 2 * sp.toRat.1 := by have := hsp_box.2.1; omega
      have hq_nn : 0 ≤ q.toRat.1 := by omega
      have h1 := Int.mul_le_mul_of_nonneg_right hsp_half hq_nn
      have h2 := Int.mul_le_mul_of_nonneg_left hq_ge4 (Int.natCast_nonneg sp.toRat.2)
      simp only [Int.natCast_mul]
      have h3 : 4 * ((sp.toRat.2 : Int) * (q.toRat.2 : Int)) ≤ 2 * (sp.toRat.1 * q.toRat.1) := by
        calc
          4 * ((sp.toRat.2 : Int) * (q.toRat.2 : Int)) = (sp.toRat.2 : Int) * (4 * (q.toRat.2 : Int)) := by ac_rfl
          _ ≤ (sp.toRat.2 : Int) * q.toRat.1 := h2
          _ ≤ (2 * sp.toRat.1) * q.toRat.1 := h1
          _ = 2 * (sp.toRat.1 * q.toRat.1) := by ac_rfl
      omega
    · have hj_eq : j = 1 := by omega
      have hsp_ge1 := hsp1 hj_eq
      have h128 : (expConst pow2Bits32) (1 + 127) = FP.ofInt .f32 2 := by decide
      rw [hj_eq, h128]
      apply mul32_ge_two sp (FP.ofInt .f32 2) hsp_ge1.1 (by decide) hsp_s (by decide)
      have h2r : (FP.ofInt .f32 2).toRat = (8388608, 4194304) := by decide
      rw [h2r]; simp only [Int.natCast_mul, natCast_ofNat_int]
      have := hsp_ge1.2.1
      omega

theorem exp32_ge_two_of_ge_one (x : F32) (hx : FP.le (FP.ofInt .f32 1) x = true) :
    (exp x).isnan = false ∧ (exp x).signbit = false ∧
      FP.le (FP.ofInt .f32 2) (exp x) = true := by
  have ⟨hxn, hxs, _⟩ := nonneg_bits_of_le .f32 (FP.ofInt .f32 1) x (by decide) (by decide) (by decide) hx
  change (expImpl32 x .e).isnan = false ∧ (expImpl32 x .e).signbit = false ∧
    FP.le (FP.ofInt .f32 2) (expImpl32 x .e) = true
  unfold expImpl32
  dsimp only
  by_cases hhi : FP.lt (maxExp32 .e) x = true
  · simp only [hhi, ite_true]; decide
  have hhiF : FP.lt (maxExp32 .e) x = false := Bool.eq_false_iff.mpr hhi
  have hminF : FP.lt x (minExp32 .e) = false :=
    (lt_neg_of_nonneg .f32 x (minExp32 .e) hxn hxs (by decide) (by decide) (by decide)).1
  have hsubF : FP.le x (FP.neg (subnormExp32 .e)) = false :=
    (lt_neg_of_nonneg .f32 x (FP.neg (subnormExp32 .e)) hxn hxs (by decide) (by decide) (by decide)).2
  simp only [hhiF, hminF, hsubF, Bool.false_eq_true, ite_false]
  obtain ⟨hxf, hxcap, _, _, _⟩ := Float32Reduction.reduction_input .e x hxn hhiF hminF
  obtain ⟨⟨_, hjU⟩, _, _, hrbox⟩ := Float32Reduction.reduce .e x hxn hhiF hminF
  obtain ⟨hnf, hnv, hnearL, _⟩ := f32_index_bounds x hxf hxcap
  have hx1 := rat_ge_one .f32 x hxf hx
  have hcrat : (logBInv32 .e).toRat = (12102203, 8388608) := by decide
  have hxd := Int.natCast_pos.mpr (finite_denominator_positive x hxf)
  rw [hcrat] at hnearL; dsimp only at hnearL; simp only [Int.natCast_mul, natCast_ofNat_int] at hnearL
  have hj1 : 1 ≤ (FP.unsafeTrunc .i32 (FP.roundI (FP.mul x (logBInv32 .e)))).val :=
    f32_j_ge_one x.toRat.1 (x.toRat.2 : Int) _ hxd hx1 hnearL
  have hsp_box := expbKernel32E_box _ hrbox
  change Box32 (-2919236) 2919236 _ at hrbox
  exact exp32_ge_two_post _ _ hj1 hjU hsp_box (fun hj_eq => by
    rw [hj_eq] at hnv hnearL
    have hx_hi : 100 * x.toRat.1 ≤ 105 * (x.toRat.2 : Int) := by omega
    exact exp32_j1_sp_ge_one x _ hxf hnf hx1 hnv hx_hi hrbox)

private theorem exp32_le_half_q_aux (a : F32) (k : Int)
    (ha_fin : a.isfinite = true) (ha_s : a.signbit = false)
    (ha_le2 : a.toRat.1 ≤ 2 * (a.toRat.2 : Int)) (hk_lo : 1 ≤ k) (hk_hi : k ≤ 124) :
    let y := FP.mul a ((expConst pow2Bits32) k)
    y.isfinite = true ∧ y.signbit = false ∧ FP.le y (FP.lit .f32 0x3f000000) = true := by
  have hq := pow2Bits32_class k hk_lo (by omega)
  let q := (expConst pow2Bits32) k
  have hq_le : 8 * q.toRat.1 ≤ (q.toRat.2 : Int) := by
    have hc : (FP.lit .f32 0x3e000000).isfinite = true ∧
        (FP.lit .f32 0x3e000000).magnitude = 0x3e000000 ∧
        (FP.lit .f32 0x3e000000).toRat = (8388608, 67108864) := by decide
    have hqmag : q.magnitude = q.toBits := Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits q hq.2.1)
    have hle_m : q.magnitude ≤ (FP.lit .f32 0x3e000000).magnitude := by
      rw [hqmag, hq.2.2, hc.2.1]; change k.toNat * 8388608 ≤ 124 * 8388608; omega
    have hr := magnitude_rat_le_fty .f32 q (FP.lit .f32 0x3e000000) hq.1 hc.1 hle_m
    rw [hc.2.2] at hr; dsimp only at hr
    rw [show (8388608 : Int).natAbs = 8388608 by decide] at hr
    have hqnn := (finite_numerator_sign q hq.1).1 hq.2.1
    have hEq : (q.toRat.1.natAbs : Int) = q.toRat.1 := Int.natAbs_of_nonneg hqnn
    have hrI := Int.ofNat_le.mpr hr
    simp only [Int.natCast_mul, natCast_ofNat_int, hEq] at hrI
    omega
  apply mul32_le_half_of_quarter a q ha_fin hq.1 ha_s hq.2.1
  have hqnn := (finite_numerator_sign q hq.1).1 hq.2.1
  have h1 := Int.mul_le_mul_of_nonneg_right ha_le2 hqnn
  have h2 := Int.mul_le_mul_of_nonneg_left hq_le (Int.natCast_nonneg a.toRat.2)
  simp only [Int.natCast_mul]
  have h3 : 8 * (a.toRat.1 * q.toRat.1) ≤ 2 * ((a.toRat.2 : Int) * (q.toRat.2 : Int)) := by
    calc
      8 * (a.toRat.1 * q.toRat.1) ≤ 8 * ((2 * (a.toRat.2 : Int)) * q.toRat.1) :=
        Int.mul_le_mul_of_nonneg_left h1 (by decide)
      _ = 2 * ((a.toRat.2 : Int) * (8 * q.toRat.1)) := by ac_rfl
      _ ≤ 2 * ((a.toRat.2 : Int) * (q.toRat.2 : Int)) :=
        Int.mul_le_mul_of_nonneg_left h2 (by decide)
  omega

private theorem exp32_sp_scale24_aux (sp : F32) (hsp_box : Box32 4896991 11880225 sp) :
    let a := FP.mul sp (FP.lit .f32 0x33800000)
    a.isfinite = true ∧ a.signbit = false ∧ a.toRat.1 ≤ 2 * (a.toRat.2 : Int) := by
  have hsp_s : sp.signbit = false := Box32.nonnegative 4896991 11880225 sp hsp_box (by decide)
  have hsp_nn1 := (finite_numerator_sign sp hsp_box.1).1 hsp_s
  have hsp_le2 : sp.toRat.1 ≤ 2 * (sp.toRat.2 : Int) := by have := hsp_box.2.2; omega
  have hspS_eq := RoundBound.mul32_eq_roundRat sp (FP.lit .f32 0x33800000) hsp_box.1 (by decide)
  have hc24 : (FP.lit .f32 0x33800000).toRat = (8388608, 140737488355328) ∧
      (FP.lit .f32 0x33800000).signbit = false := by decide
  have hd := Nat.mul_pos (finite_denominator_positive sp hsp_box.1) (by decide : 0 < 140737488355328)
  have hpow32 : ((2 ^ (FTy.f32.fmt.sb + 2 - 2) : Nat) : Int) = 8388608 := by decide
  have hsd := Int.natCast_pos.mpr (finite_denominator_positive sp hsp_box.1)
  have hcap : (sp.toRat.1 * 8388608).natAbs < (sp.toRat.2 * 140737488355328) * 2 ^ 2 := by
    have h1 : ((sp.toRat.1 * 8388608).natAbs : Int) < (((sp.toRat.2 * 140737488355328) * 4 : Nat) : Int) := by
      simp only [Int.natCast_mul, natCast_ofNat_int]; omega
    exact Int.ofNat_lt.mp h1
  dsimp only; rw [hspS_eq, hsp_s, hc24.2, bne_self_eq_false, hc24.1]; dsimp only
  have hrb := round_between .f32 (sp.toRat.1 * 8388608) (sp.toRat.2 * 140737488355328) false 2
    (-1) 1000 hd (by decide) hcap
    (by rw [hpow32]; simp only [Int.natCast_mul, natCast_ofNat_int]; omega)
    (by rw [hpow32]; simp only [Int.natCast_mul, natCast_ofNat_int]; omega)
  have hsc := RationalRounding.roundRat_class .f32 (sp.toRat.1 * 8388608) (sp.toRat.2 * 140737488355328) false hd
  have hss : (Fl.roundRat (sp.toRat.1 * 8388608) (sp.toRat.2 * 140737488355328) false : F32).signbit = false :=
    hsc.2.trans (by by_cases h0 : sp.toRat.1 * 8388608 = 0 <;> simp [h0, show ¬ sp.toRat.1 * 8388608 < 0 by omega])
  have hU := hrb.2.2
  rw [hpow32] at hU
  exact ⟨hrb.1, hss, by omega⟩

private theorem exp32_le_half_sub_post (j : Int) (sp : F32)
    (hjL : -150 ≤ j) (hj_sub : j ≤ -125) (hsp_box : Box32 4896991 11880225 sp) :
    let power := JInt.wrap .i32 ((JInt.wrap .i32 (j + 127)).val + 24)
    let smallPart := FP.mul sp (FP.lit .f32 0x33800000)
    let (power, smallPart) :=
      if j == 128 then (JInt.wrap .i32 (power.val - 1), FP.mul smallPart (FP.ofInt .f32 2))
      else (power, smallPart)
    let y := FP.mul smallPart ((expConst pow2Bits32) power.val)
    y.isfinite = true ∧ y.signbit = false ∧ FP.le y (FP.lit .f32 0x3f000000) = true := by
  dsimp only
  have hne128 : (j == 128) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hpw : (JInt.wrap .i32 (j + 127)).val = j + 127 :=
    wrapInt_of_inRange .i32 (j + 127) (by change -2147483648 ≤ j + 127 ∧ j + 127 ≤ 2147483647; omega)
  simp only [hne128, Bool.false_eq_true, ite_false, hpw]
  have hpw2 : (JInt.wrap .i32 (j + 127 + 24)).val = j + 151 :=
    (wrapInt_of_inRange .i32 (j + 127 + 24)
      (by change -2147483648 ≤ j + 127 + 24 ∧ j + 127 + 24 ≤ 2147483647; omega)).trans (by omega)
  rw [hpw2]
  have hspS := exp32_sp_scale24_aux sp hsp_box
  exact exp32_le_half_q_aux _ (j + 151) hspS.1 hspS.2.1 hspS.2.2 (by omega) (by omega)

private theorem exp32_le_half_norm_post (j : Int) (sp : F32)
    (hj_lo : -126 ≤ j) (hj_le : j ≤ -3) (hsp_box : Box32 4896991 11880225 sp) :
    let power := JInt.wrap .i32 (j + 127)
    let (power, smallPart) :=
      if j == 128 then (JInt.wrap .i32 (power.val - 1), FP.mul sp (FP.ofInt .f32 2))
      else (power, sp)
    let y := FP.mul smallPart ((expConst pow2Bits32) power.val)
    y.isfinite = true ∧ y.signbit = false ∧ FP.le y (FP.lit .f32 0x3f000000) = true := by
  dsimp only
  have hne128 : (j == 128) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hpw : (JInt.wrap .i32 (j + 127)).val = j + 127 :=
    wrapInt_of_inRange .i32 (j + 127) (by change -2147483648 ≤ j + 127 ∧ j + 127 ≤ 2147483647; omega)
  simp only [hne128, Bool.false_eq_true, ite_false, hpw]
  have hsp_s : sp.signbit = false := Box32.nonnegative 4896991 11880225 sp hsp_box (by decide)
  have hsp_le2 : sp.toRat.1 ≤ 2 * (sp.toRat.2 : Int) := by have := hsp_box.2.2; omega
  exact exp32_le_half_q_aux sp (j + 127) hsp_box.1 hsp_s hsp_le2 (by omega) (by omega)

theorem exp32_le_half_of_le_neg_two (x : F32) (hx : FP.le x (FP.ofInt .f32 (-2)) = true) :
    (exp x).isfinite = true ∧ (exp x).signbit = false ∧
      FP.le (exp x) (FP.lit .f32 0x3f000000) = true := by
  have ⟨hxn, hxs, _⟩ := neg_bits_of_le .f32 x (FP.ofInt .f32 (-2)) (by decide) (by decide) (by decide) hx
  change (expImpl32 x .e).isfinite = true ∧ (expImpl32 x .e).signbit = false ∧
    FP.le (expImpl32 x .e) (FP.lit .f32 0x3f000000) = true
  unfold expImpl32
  dsimp only
  have hhiF : FP.lt (maxExp32 .e) x = false :=
    (lt_pos_of_neg .f32 (maxExp32 .e) x (by decide) (by decide) (by decide) hxn hxs).1
  simp only [hhiF, Bool.false_eq_true, ite_false]
  by_cases hlo : FP.lt x (minExp32 .e) = true
  · simp only [hlo, ite_true]; decide
  have hloF : FP.lt x (minExp32 .e) = false := Bool.eq_false_iff.mpr hlo
  simp only [hloF, Bool.false_eq_true, ite_false]
  obtain ⟨hxf, hxcap, _, _, _⟩ := Float32Reduction.reduction_input .e x hxn hhiF hloF
  obtain ⟨⟨hjL, _⟩, hjNorm, _, hrbox⟩ := Float32Reduction.reduce .e x hxn hhiF hloF
  obtain ⟨_, _, _, hnearU⟩ := f32_index_bounds x hxf hxcap
  have hx2 := rat_le_neg_two .f32 x hxf hx
  have hcrat : (logBInv32 .e).toRat = (12102203, 8388608) := by decide
  have hxd := Int.natCast_pos.mpr (finite_denominator_positive x hxf)
  rw [hcrat] at hnearU; dsimp only at hnearU; simp only [Int.natCast_mul, natCast_ofNat_int] at hnearU
  have hj_le : (FP.unsafeTrunc .i32 (FP.roundI (FP.mul x (logBInv32 .e)))).val ≤ -3 :=
    f32_j_le_neg_three x.toRat.1 (x.toRat.2 : Int) _ hxd hx2 hnearU
  have hsp_box := expbKernel32E_box _ hrbox
  by_cases hsub : FP.le x (FP.neg (subnormExp32 .e)) = true
  · simp only [hsub, ite_true]
    have hx_sub : x.toRat.1 ≤ -87 * (x.toRat.2 : Int) := by
      have hsub_c : (FP.neg (subnormExp32 .e)).isnan = false ∧ (FP.neg (subnormExp32 .e)).signbit = true ∧
          (FP.neg (subnormExp32 .e)).iszero = false ∧ (FP.neg (subnormExp32 .e)).isfinite = true := by decide
      have ⟨_, _, hb⟩ := neg_bits_of_le .f32 x (FP.neg (subnormExp32 .e)) hsub_c.1 hsub_c.2.1 hsub_c.2.2.1 hsub
      have hmag : (FP.neg (subnormExp32 .e)).magnitude ≤ x.magnitude := by
        have hxlt : x.toBits < 2 * 2 ^ 31 := x.bits.isLt
        have hxb : 2 ^ 31 ≤ x.toBits := of_decide_eq_true hxs
        have hcb : (FP.neg (subnormExp32 .e)).toBits = 0xc2aeac50 ∧
            (FP.neg (subnormExp32 .e)).magnitude = 0x42aeac50 := by decide
        have hxmag : x.magnitude = x.toBits - 2 ^ 31 := by
          change x.toBits % 2 ^ 31 = x.toBits - 2 ^ 31
          rw [Nat.mod_eq_sub_mod hxb, Nat.mod_eq_of_lt (by omega)]
        rw [hcb.2, hxmag]
        omega
      have hr := magnitude_rat_le_fty .f32 (FP.neg (subnormExp32 .e)) x hsub_c.2.2.2 hxf hmag
      have hc87 : 87 * (FP.neg (subnormExp32 .e)).toRat.2 ≤ (FP.neg (subnormExp32 .e)).toRat.1.natAbs ∧
          0 < (FP.neg (subnormExp32 .e)).toRat.2 := by decide
      have hnat : 87 * x.toRat.2 ≤ x.toRat.1.natAbs :=
        Nat.le_of_mul_le_mul_right (Nat.le_trans
          (by
            calc
              (87 * x.toRat.2) * (FP.neg (subnormExp32 .e)).toRat.2 =
                  (87 * (FP.neg (subnormExp32 .e)).toRat.2) * x.toRat.2 := by ac_rfl
              _ ≤ (FP.neg (subnormExp32 .e)).toRat.1.natAbs * x.toRat.2 := Nat.mul_le_mul_right _ hc87.1)
          hr) hc87.2
      have hneg := (finite_numerator_sign x hxf).2 hxs
      omega
    have hj_sub : (FP.unsafeTrunc .i32 (FP.roundI (FP.mul x (logBInv32 .e)))).val ≤ -125 :=
      f32_j_le_neg_125 x.toRat.1 (x.toRat.2 : Int) _ hxd hx_sub hnearU
    exact exp32_le_half_sub_post _ _ hjL hj_sub hsp_box
  · have hsubF : FP.le x (FP.neg (subnormExp32 .e)) = false := Bool.eq_false_iff.mpr hsub
    simp only [hsubF, Bool.false_eq_true, ite_false]
    exact exp32_le_half_norm_post _ _ (hjNorm hsubF) hj_le hsp_box

/-! ## `Float64` `exp` bounds -/

private def tableGe113WordCheck (i : Nat) : Bool :=
  let j := JuliaLean.MathFuncs.jTable.getD (i + 113) 0
  decide (Box64 6115000000000000 8982844293129177
    (FP.lit .f64 (Nat.lor 0x3ff0000000000000 (Nat.land j (2 ^ 52 - 1)))))

private theorem table_ge_113_check : (List.range 143).all tableGe113WordCheck = true := by
  decide +kernel

private theorem table_ge_113 (n : JInt .i32) (hidx : 113 ≤ n.val % 256) :
    Box64 6115000000000000 8982844293129177 (tableUnpack n).1 := by
  have hmod_lt : n.val % 256 < 256 := Int.emod_lt_of_pos n.val (by decide)
  have hi : (n.val % 256 - 113).toNat < 143 := by omega
  have h := (List.all_eq_true.mp table_ge_113_check) (n.val % 256 - 113).toNat
    (List.mem_range.mpr hi)
  dsimp only [tableGe113WordCheck] at h
  have hbox := of_decide_eq_true h
  have hidx_eq : (n.val % 256 - 113).toNat + 113 = (n.val % 256).toNat := by omega
  rw [hidx_eq] at hbox
  exact hbox

private theorem toD64_local (x : F64) : FP.toD x = Fl.toF64 x :=
  congrArg Fl.toF64 (NaNEncoding.ofBits_toBits x)

private theorem ordinary_part_ge_one_of_idx (n : JInt .i32) (p : F64)
    (hidx : 113 ≤ n.val % 256)
    (hp : Box64 (-6305039478320) 6305039478320 p) :
    Box64 6100000000000000 9000859691630592
      (FP.add (FP.muladd (tableUnpack n).1 p (tableUnpack n).2) (tableUnpack n).1) := by
  have hu : Box64 6115000000000000 8982844293129177 (tableUnpack n).1 := table_ge_113 n hidx
  have hl : Box64 0 1 (tableUnpack n).2 := (table_boxes n).2
  have hcomm : FP.muladd (tableUnpack n).1 p (tableUnpack n).2 =
      FP.muladd p (tableUnpack n).1 (tableUnpack n).2 := by
    have h1 := (table_boxes n).1.1; have h2 := hp.1; have h3 := hl.1
    have hraw1 : Float.F64.isfinite (FP.toD (tableUnpack n).1) = true := by
      rw [toD64_local, ← Binary64Rounding.ofF64_isfinite, Binary64Rounding.ofF64_toF64]; exact h1
    have hraw2 : Float.F64.isfinite (FP.toD p) = true := by
      rw [toD64_local, ← Binary64Rounding.ofF64_isfinite, Binary64Rounding.ofF64_toF64]; exact h2
    have hraw3 : Float.F64.isfinite (FP.toD (tableUnpack n).2) = true := by
      rw [toD64_local, ← Binary64Rounding.ofF64_isfinite, Binary64Rounding.ofF64_toF64]; exact h3
    change (FP.ofD (Float.F64.fma (FP.toD (tableUnpack n).1) (FP.toD p) (FP.toD (tableUnpack n).2)) : F64) =
      FP.ofD (Float.F64.fma (FP.toD p) (FP.toD (tableUnpack n).1) (FP.toD (tableUnpack n).2))
    congr 1
    simp only [Float.F64.fma, Binary64Zeros.finite_not_nan _ hraw1, Binary64Zeros.finite_not_nan _ hraw2,
      Binary64Zeros.finite_not_nan _ hraw3, Binary64Zeros.finite_not_inf _ hraw1,
      Binary64Zeros.finite_not_inf _ hraw2, Binary64Zeros.finite_not_inf _ hraw3,
      Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false]
    rw [Int.mul_comm (FP.toD (tableUnpack n).1).toRat.1, Nat.mul_comm (FP.toD (tableUnpack n).1).toRat.2,
      show ((FP.toD (tableUnpack n).1).signbit != (FP.toD p).signbit) =
        ((FP.toD p).signbit != (FP.toD (tableUnpack n).1).signbit) by
          cases (FP.toD (tableUnpack n).1).signbit <;> cases (FP.toD p).signbit <;> rfl]
  rw [hcomm]
  have hb := fma_box64 6305039478320 8982844293129177 0 1 (-13000000000000) 13000000000000
    p (tableUnpack n).1 (tableUnpack n).2 (by decide) hp
    (hu.weaken (by decide) (by decide)) hl (by decide) (by decide) (by decide) (by decide)
  exact add_box64 (-13000000000000) 13000000000000 6115000000000000 8982844293129177
    6100000000000000 9000859691630592 _ _ hb hu (by decide) (by decide) (by decide) (by decide)

private theorem part_bits_ge_one (x : F64) (h : Box64 6100000000000000 9000859691630592 x) :
    0x3ff0000000000000 ≤ x.toBits ∧ x.toBits < 0x4000000000000000 := by
  have hb := part_bits x (h.weaken (by decide) (by decide))
  refine ⟨?_, hb.2⟩
  have hnn : 0 < x.toRat.1 := by
    have hd := Int.natCast_pos.mpr (finite_denominator_positive x h.1)
    have hL := h.2.1; omega
  have hs : x.signbit = false := by
    cases hs' : x.signbit
    · rfl
    · have := (finite_numerator_sign x h.1).2 hs'; omega
  have h1 : Fl.le (Promotion.one .f64) x = true :=
    (UnitValue.one_le_iff .f64 x h.1 hs).mpr (by have := h.2.1; omega)
  have hle := (FloatOrdering.nonnegative_le_iff (Promotion.one .f64) x (by decide)
    (UnitValue.finite_not_nan x h.1) (by decide) hs).mp h1
  simpa only [show (Promotion.one .f64).toBits = 0x3ff0000000000000 by decide] using hle

private theorem scaled64_word (k : Int) (x : F64) (hx : x.toBits < 2 ^ 63)
    (hL : 0 ≤ k * 4503599627370496 + (x.toBits : Int))
    (hU : k * 4503599627370496 + (x.toBits : Int) < 9218868437227405312) :
    let s := JuliaLean.base.float.reinterpret_Signed_Float64 x
    let y := JuliaLean.base.float.bitcast_to_float .f64 (JInt.wrap .i64 (k * 2 ^ 52 + s.val))
    y = Fl.ofBits (k * 4503599627370496 + (x.toBits : Int)).toNat ∧
      y.isfinite = true ∧ y.signbit = false ∧
      y.toBits = (k * 4503599627370496 + (x.toBits : Int)).toNat := by
  let v : Int := k * 4503599627370496 + (x.toBits : Int)
  have hxb : x.toBits < 18446744073709551616 := x.bits.isLt
  have hs_val : (JuliaLean.base.float.reinterpret_Signed_Float64 x).val = x.toBits := by
    let w := BitVec.ofNat 64 x.toBits
    have hw : w.toNat = x.toBits := Nat.mod_eq_of_lt hxb
    have hi : w.toInt = (x.toBits : Int) := by
      rw [BitVec.toInt_eq_toNat_of_lt (by rw [hw]; change 2 * x.toBits < 18446744073709551616; omega), hw]
    change wrapInt .i64 w.toInt = _
    rw [hi]
    exact wrapInt_of_inRange .i64 _ (by change -9223372036854775808 ≤ (x.toBits : Int) ∧
      (x.toBits : Int) ≤ 9223372036854775807; omega)
  have hv : (JInt.wrap .i64 v).val = v := wrapInt_of_inRange .i64 v
    (by change -9223372036854775808 ≤ v ∧ v ≤ 9223372036854775807; omega)
  dsimp only
  have heq : JuliaLean.base.float.bitcast_to_float .f64
      (JInt.wrap .i64 (k * 2 ^ 52 + (JuliaLean.base.float.reinterpret_Signed_Float64 x).val)) =
      Fl.ofBits v.toNat := by
    rw [hs_val]
    change JuliaLean.base.float.bitcast_to_float .f64 (JInt.wrap .i64 v) = Fl.ofBits v.toNat
    simp only [JuliaLean.base.float.bitcast_to_float, JuliaLean.C.jlBitcast,
      JuliaLean.C.fromJInt, BitVec.toNat_ofInt, hv]
    have hm : v % 18446744073709551616 = v := Int.emod_eq_of_lt hL (by omega)
    change (Fl.ofBits (v % 18446744073709551616).toNat : F64) = _
    rw [hm]
    rfl
  have hfin := packed64_finite k x hx hL hU
  have hbits : (Fl.ofBits v.toNat : F64).toBits = v.toNat :=
    Nat.mod_eq_of_lt (by change v.toNat < 18446744073709551616; omega)
  exact ⟨heq, hfin.1, hfin.2, by rw [heq]; exact hbits⟩

private theorem f64_j_ge_369 (xn xd j : Int) (hxd : 0 < xd) (hx1 : xd ≤ xn)
    (hnearL : -(xd * 17592186044416) ≤ 2 * (j * (xd * 17592186044416) - xn * 6497320848556798)) :
    369 ≤ j := by
  have hmul : xd * 6497320848556798 ≤ xn * 6497320848556798 := Int.mul_le_mul_of_nonneg_right hx1 (by decide)
  by_cases h : 369 ≤ j
  · exact h
  · have hj368 : j ≤ 368 := by omega
    have hjm : j * (xd * 17592186044416) ≤ 368 * (xd * 17592186044416) :=
      Int.mul_le_mul_of_nonneg_right hj368 (by omega)
    omega

private theorem f64_j_le_neg_738 (xn xd j : Int) (hxd : 0 < xd) (hx2 : xn ≤ -2 * xd)
    (hnearU : 2 * (j * (xd * 17592186044416) - xn * 6497320848556798) ≤ xd * 17592186044416) :
    j ≤ -738 := by
  have hmul : xn * 6497320848556798 ≤ (-2 * xd) * 6497320848556798 := Int.mul_le_mul_of_nonneg_right hx2 (by decide)
  by_cases h : j ≤ -738
  · exact h
  · have hj737 : -737 ≤ j := by omega
    have hjm : -737 * (xd * 17592186044416) ≤ j * (xd * 17592186044416) :=
      Int.mul_le_mul_of_nonneg_right hj737 (by omega)
    omega

private theorem scaled64_ge_two_aux (k : Int) (sp : F64)
    (hsp_bits : 0x3fe0000000000000 ≤ sp.toBits ∧ sp.toBits < 0x4000000000000000)
    (hk_ge1 : 1 ≤ k) (hk_le : k ≤ 1024)
    (htop : k = 1024 → sp.toBits < 0x3ff0000000000000)
    (hk1_sp : k = 1 → 0x3ff0000000000000 ≤ sp.toBits) :
    let y := (expConst scaled64) k sp
    y.isnan = false ∧ y.signbit = false ∧ FP.le (FP.ofInt .f64 2) y = true := by
  have hlo : 0 ≤ k * 4503599627370496 + (sp.toBits : Int) := by omega
  have hhi_v : k * 4503599627370496 + (sp.toBits : Int) < 9218868437227405312 := by
    by_cases hk1024 : k = 1024
    · have := htop hk1024; omega
    · omega
  have hsw := scaled64_word k sp (by change sp.toBits < 9223372036854775808; omega) hlo hhi_v
  dsimp only
  unfoldExp scaled64
  dsimp only
  refine ⟨UnitValue.finite_not_nan _ hsw.2.1, hsw.2.2.1, ?_⟩
  apply (FloatOrdering.nonnegative_le_iff (FP.ofInt .f64 2) _ (by decide)
    (UnitValue.finite_not_nan _ hsw.2.1) (by decide) hsw.2.2.1).mpr
  refine Nat.le_trans ?_ (Nat.le_of_eq hsw.2.2.2.symm)
  change 0x4000000000000000 ≤ (k * 4503599627370496 + (sp.toBits : Int)).toNat
  by_cases hk2 : 2 ≤ k
  · omega
  · have := hk1_sp (by omega); omega

private theorem scaled64_le_half_aux (k : Int) (sp : F64)
    (hsp_bits : 0x3fe0000000000000 ≤ sp.toBits ∧ sp.toBits < 0x4000000000000000)
    (hkN : -1022 ≤ k) (hk_le3 : k ≤ -3) :
    let y := (expConst scaled64) k sp
    y.isfinite = true ∧ y.signbit = false ∧ FP.le y (FP.lit .f64 0x3fe0000000000000) = true := by
  have hlo_v : 0 ≤ k * 4503599627370496 + (sp.toBits : Int) := by omega
  have hhi_v : k * 4503599627370496 + (sp.toBits : Int) < 9218868437227405312 := by omega
  have hsw := scaled64_word k sp (by change sp.toBits < 9223372036854775808; omega) hlo_v hhi_v
  dsimp only
  unfoldExp scaled64
  dsimp only
  refine ⟨hsw.2.1, hsw.2.2.1, ?_⟩
  apply (FloatOrdering.nonnegative_le_iff _ (FP.lit .f64 0x3fe0000000000000)
    (UnitValue.finite_not_nan _ hsw.2.1) (by decide) hsw.2.2.1 (by decide)).mpr
  refine Nat.le_trans (Nat.le_of_eq hsw.2.2.2) ?_
  change (k * 4503599627370496 + (sp.toBits : Int)).toNat ≤ 0x3fe0000000000000
  omega

private theorem subnormal64_le_half_aux (k : Int) (sp : F64)
    (hsp_box : Box64 4485585228861014 9000859691630592 sp)
    (hsp_bits : 0x3fe0000000000000 ≤ sp.toBits ∧ sp.toBits < 0x4000000000000000)
    (hk_lo : -1075 ≤ k) (hksub : k ≤ -53) :
    let y := (expConst subnormalScale64) k sp
    y.isfinite = true ∧ y.signbit = false ∧ FP.le y (FP.lit .f64 0x3fe0000000000000) = true := by
  let v : Int := (k + 53) * 4503599627370496 + (sp.toBits : Int)
  have hv : 0 ≤ v ∧ v < 0x4000000000000000 := by dsimp only [v]; omega
  have hmx : (JuliaLean.base.float.reinterpret_Unsigned_Float64 sp).val = sp.toBits := by
    have hxw : sp.toBits < 18446744073709551616 := sp.bits.isLt
    change wrapInt .u64 (↑(sp.toBits % 18446744073709551616) : Int) = _
    rw [Nat.mod_eq_of_lt hxw]
    exact wrapInt_of_inRange .u64 _ (by change 0 ≤ (sp.toBits : Int) ∧ (sp.toBits : Int) ≤ 18446744073709551615; omega)
  have hw_val : (JInt.wrap .u64 ((JInt.wrap .u64 ((JInt.wrap .u64 (k + 53)).val * 2 ^ 52)).val +
      (JuliaLean.base.float.reinterpret_Unsigned_Float64 sp).val)).val = v := by
    rw [hmx]
    change ((((k + 53) % 18446744073709551616) * 4503599627370496) % 18446744073709551616 +
      (sp.toBits : Int)) % 18446744073709551616 = v
    rw [Int.emod_add_emod]
    have he : ((k + 53) % 18446744073709551616 * 4503599627370496) % 18446744073709551616 =
        ((k + 53) * 4503599627370496) % 18446744073709551616 := by
      rw [Int.mul_emod (k + 53) 4503599627370496,
        show (4503599627370496 : Int) % 18446744073709551616 = 4503599627370496 by decide]
    rw [← Int.emod_add_emod, he, Int.emod_add_emod]
    exact Int.emod_eq_of_lt hv.1 (by omega)
  let w : F64 := JuliaLean.base.float.bitcast_to_float .f64
    (JInt.wrap .u64 ((JInt.wrap .u64 ((JInt.wrap .u64 (k + 53)).val * 2 ^ 52)).val +
      (JuliaLean.base.float.reinterpret_Unsigned_Float64 sp).val))
  have hw_eq : w = Fl.ofBits v.toNat := by
    dsimp only [w]
    simp only [JuliaLean.base.float.bitcast_to_float, JuliaLean.C.jlBitcast,
      JuliaLean.C.fromJInt, BitVec.toNat_ofInt, hw_val]
    have hm : v % 18446744073709551616 = v := Int.emod_eq_of_lt hv.1 (by omega)
    change (Fl.ofBits (v % 18446744073709551616).toNat : F64) = _
    rw [hm]
  have hw_fin : w.isfinite = true ∧ w.signbit = false ∧ w.toBits = v.toNat := by
    rw [hw_eq]
    have hb : v.toNat < 2047 * 2 ^ 52 := by change v.toNat < 9218868437227405312; omega
    have h1 := FloatPacking.magnitude_finite .f64 false v.toNat hb
    have h2 := FloatPacking.magnitude_class .f64 false v.toNat (Nat.le_of_lt hb)
    simp only [Bool.false_eq_true, ite_false, Nat.zero_add] at h1 h2
    have h3 : (Fl.ofBits v.toNat : F64).toBits = v.toNat :=
      Nat.mod_eq_of_lt (by change v.toNat < 18446744073709551616; omega)
    exact ⟨h1, h2.2, h3⟩
  have hw_le2 : w.toRat.1 ≤ 2 * (w.toRat.2 : Int) := by
    have hmag_w : w.magnitude = w.toBits := Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits w hw_fin.2.1)
    have hle_m : w.magnitude ≤ (FP.ofInt .f64 2).magnitude := by
      rw [hmag_w, hw_fin.2.2]; change v.toNat ≤ 0x4000000000000000; omega
    have hr := magnitude_rat_le_fty .f64 w (FP.ofInt .f64 2) hw_fin.1 (by decide) hle_m
    have h2r : (FP.ofInt .f64 2).toRat = (4503599627370496, 2251799813685248) := by decide
    rw [h2r] at hr; dsimp only at hr
    rw [show (4503599627370496 : Int).natAbs = 4503599627370496 by decide] at hr
    have hwnn := (finite_numerator_sign w hw_fin.1).1 hw_fin.2.1
    have hEq : (w.toRat.1.natAbs : Int) = w.toRat.1 := Int.natAbs_of_nonneg hwnn
    have hrI := Int.ofNat_le.mpr hr; simp only [Int.natCast_mul, natCast_ofNat_int, hEq] at hrI; omega
  have hw_box : Box64 0 9007199254740992 w :=
    ⟨hw_fin.1, by have := (finite_numerator_sign w hw_fin.1).1 hw_fin.2.1; omega, by omega⟩
  have hc53_box : Box64 0 1 (FP.lit .f64 0x3ca0000000000000) := by decide
  have hmul_box := mul_box64 9007199254740992 1 3 w (FP.lit .f64 0x3ca0000000000000)
    (by decide) (hw_box.weaken (by decide) (by decide)) hc53_box (by decide) (by decide)
  have hmul_shape := subnormal_shape k sp hsp_box hk_lo hksub
  dsimp only
  unfoldExp subnormalScale64
  dsimp only
  change (FP.mul w (FP.lit .f64 0x3ca0000000000000)).isfinite = true ∧
    (FP.mul w (FP.lit .f64 0x3ca0000000000000)).signbit = false ∧
    FP.le (FP.mul w (FP.lit .f64 0x3ca0000000000000)) (FP.lit .f64 0x3fe0000000000000) = true
  refine ⟨hmul_box.1, hmul_shape.2, ?_⟩
  let y := FP.mul w (FP.lit .f64 0x3ca0000000000000)
  change Box64 (-3) 3 y at hmul_box
  by_cases hle : y.toBits ≤ 0x3fe0000000000000
  · exact (FloatOrdering.nonnegative_le_iff y (FP.lit .f64 0x3fe0000000000000)
      (UnitValue.finite_not_nan y hmul_box.1) (by decide) hmul_shape.2 (by decide)).mpr hle
  · exfalso
    have hmag_y : y.magnitude = y.toBits := Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits y hmul_shape.2)
    have hle_m : (FP.lit .f64 0x3fe0000000000000).magnitude ≤ y.magnitude := by
      rw [hmag_y]; change 0x3fe0000000000000 ≤ y.toBits; omega
    have hr := magnitude_rat_le_fty .f64 (FP.lit .f64 0x3fe0000000000000) y (by decide) hmul_box.1 hle_m
    have hc : (FP.lit .f64 0x3fe0000000000000).toRat = (4503599627370496, 9007199254740992) := by decide
    rw [hc] at hr; dsimp only at hr
    rw [show (4503599627370496 : Int).natAbs = 4503599627370496 by decide] at hr
    have hynn := (finite_numerator_sign y hmul_box.1).1 hmul_shape.2
    have hEq : (y.toRat.1.natAbs : Int) = y.toRat.1 := Int.natAbs_of_nonneg hynn
    have hrI := Int.ofNat_le.mpr hr; simp only [Int.natCast_mul, natCast_ofNat_int, hEq] at hrI
    have hU := hmul_box.2.2
    have hyd := Int.natCast_pos.mpr (finite_denominator_positive y hmul_box.1)
    omega

private theorem exp64_ge_two_dispatch (isBand : Bool) (x sp : F64) (k : Int)
    (hxn : x.isnan = false)
    (hhiF : FP.le (maxExp64 .e) x = false)
    (hminF : FP.le x (minExp64 .e) = false)
    (hsp_bits : 0x3fe0000000000000 ≤ sp.toBits ∧ sp.toBits < 0x4000000000000000)
    (hk_ge1 : 1 ≤ k) (hk_le : k ≤ 1024)
    (htop : k = 1024 → sp.toBits < 0x3ff0000000000000)
    (hk1_sp : k = 1 → 0x3ff0000000000000 ≤ sp.toBits) :
    let y := if !isBand then
      if FP.isnan x then x
      else if FP.le (maxExp64 .e) x then FP.inf .f64
      else if FP.le x (minExp64 .e) then FP.zero .f64
      else if k ≤ -53 then (expConst subnormalScale64) k sp
      else (expConst scaled64) k sp
    else (expConst scaled64) k sp
    y.isnan = false ∧ y.signbit = false ∧ FP.le (FP.ofInt .f64 2) y = true := by
  have hk_not_sub : ¬ (k ≤ -53) := by omega
  cases isBand
  · simp only [Bool.not_false, ite_true, FP.isnan, hxn, Bool.false_eq_true, ite_false,
      hhiF, hminF, hk_not_sub]
    exact scaled64_ge_two_aux k sp hsp_bits hk_ge1 hk_le htop hk1_sp
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    exact scaled64_ge_two_aux k sp hsp_bits hk_ge1 hk_le htop hk1_sp

private theorem exp64_le_half_dispatch (isBand : Bool) (x sp : F64) (k : Int)
    (hxn : x.isnan = false)
    (hhiF : FP.le (maxExp64 .e) x = false)
    (hloF : FP.le x (minExp64 .e) = false)
    (hsp_box : Box64 4485585228861014 9000859691630592 sp)
    (hsp_bits : 0x3fe0000000000000 ≤ sp.toBits ∧ sp.toBits < 0x4000000000000000)
    (hk_lo : -1075 ≤ k) (hk_le3 : k ≤ -3)
    (hband_k : isBand = true → -1022 ≤ k) :
    let y := if !isBand then
      if FP.isnan x then x
      else if FP.le (maxExp64 .e) x then FP.inf .f64
      else if FP.le x (minExp64 .e) then FP.zero .f64
      else if k ≤ -53 then (expConst subnormalScale64) k sp
      else (expConst scaled64) k sp
    else (expConst scaled64) k sp
    y.isfinite = true ∧ y.signbit = false ∧ FP.le y (FP.lit .f64 0x3fe0000000000000) = true := by
  cases isBand
  · simp only [Bool.not_false, ite_true, FP.isnan, hxn, Bool.false_eq_true, ite_false, hhiF, hloF]
    by_cases hksub : k ≤ -53
    · simp only [hksub, ite_true]
      exact subnormal64_le_half_aux k sp hsp_box hsp_bits hk_lo hksub
    · simp only [hksub, ite_false]
      exact scaled64_le_half_aux k sp hsp_bits (by omega) hk_le3
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    exact scaled64_le_half_aux k sp hsp_bits (hband_k rfl) hk_le3

private theorem f64_div_256_ge_bounds (j : Int) (h1 : 369 ≤ j) (h2 : j ≤ 262144) :
    1 ≤ j.fdiv 256 ∧ j.fdiv 256 ≤ 1024 ∧
    (j.fdiv 256 = 1024 → j = 262144) ∧ (j.fdiv 256 = 1 → 113 ≤ j % 256) := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide : (0 : Int) ≤ 256)]
  omega

private theorem f64_div_256_le_bounds (j : Int) (hL : -275200 ≤ j) (hU : j ≤ -738) :
    -1075 ≤ j.fdiv 256 ∧ j.fdiv 256 ≤ -3 ∧ (-261632 ≤ j → -1022 ≤ j.fdiv 256) := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide : (0 : Int) ≤ 256)]
  omega

theorem exp64_ge_two_of_ge_one (x : F64) (hx : FP.le (FP.ofInt .f64 1) x = true) :
    (exp x).isnan = false ∧ (exp x).signbit = false ∧
      FP.le (FP.ofInt .f64 2) (exp x) = true := by
  have ⟨hxn, hxs, _⟩ := nonneg_bits_of_le .f64 (FP.ofInt .f64 1) x (by decide) (by decide) (by decide) hx
  change (expImpl64 x .e).isnan = false ∧ (expImpl64 x .e).signbit = false ∧
    FP.le (FP.ofInt .f64 2) (expImpl64 x .e) = true
  have hminF : FP.le x (minExp64 .e) = false :=
    (lt_neg_of_nonneg .f64 x (minExp64 .e) hxn hxs (by decide) (by decide) (by decide)).2
  have hminLtF : FP.lt x (minExp64 .e) = false :=
    (lt_neg_of_nonneg .f64 x (minExp64 .e) hxn hxs (by decide) (by decide) (by decide)).1
  by_cases hhi : FP.le (maxExp64 .e) x = true
  · have hhi_bits := (nonneg_bits_of_le .f64 (maxExp64 .e) x (by decide) (by decide) (by decide) hhi).2.2
    have habs_eq : FP.abs x = x := by
      have hlt : x.toBits < 2 ^ 63 := FloatOrdering.nonnegative_bits x hxs
      apply fl_ext
      change x.toBits % 2 ^ 63 % 2 ^ 64 = x.toBits
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
    have hbandF : FP.le (FP.abs x) (subnormExp64 .e) = false := by
      rw [habs_eq]
      cases hb : FP.le x (subnormExp64 .e)
      · rfl
      · have hle := (FloatOrdering.nonnegative_le_iff x (subnormExp64 .e) hxn (by decide) hxs (by decide)).mp hb
        have hlt : (subnormExp64 .e).toBits < (maxExp64 .e).toBits := by decide
        omega
    unfold expImpl64
    simp only [hbandF, Bool.not_false, ite_true, FP.isnan, hxn, Bool.false_eq_true, ite_false, hhi]
    decide
  · have hhiF : FP.le (maxExp64 .e) x = false := Bool.eq_false_iff.mpr hhi
    have hhiLtF : FP.lt (maxExp64 .e) x = false := (Bool.or_eq_false_iff.mp hhiF).1
    obtain ⟨hxf, _, _, _, _, hjU, _, hnearL, _⟩ := reduce_index_with .e false x hxn hhiLtF hminLtF
    have hres := reduce_residual_with .e false x hxn hhiLtF hminLtF
    have hkern := kernel_box .e _ hres
    have hsp_box := ordinary_part_box ((expConst expReduce64) x .e).1 _ hkern.1
    have hsp_bits := part_bits _ hsp_box
    have hx1 := rat_ge_one .f64 x hxf hx
    have hcrat : (logBo256Inv .e).toRat = (6497320848556798, 17592186044416) := by decide
    have hxd := Int.natCast_pos.mpr (finite_denominator_positive x hxf)
    rw [hcrat] at hnearL; dsimp only at hnearL; simp only [Int.natCast_mul] at hnearL
    rw [show ((17592186044416 : Nat) : Int) = 17592186044416 from rfl] at hnearL
    have hj_ge := f64_j_ge_369 x.toRat.1 (x.toRat.2 : Int) _ hxd hx1 hnearL
    have ⟨hk_ge1, hk_le, hk_top, hk_mod⟩ := f64_div_256_ge_bounds _ hj_ge hjU
    have htop : ((expConst expReduce64) x .e).1.val.fdiv 256 = 1024 →
        (FP.add (FP.muladd (tableUnpack ((expConst expReduce64) x .e).1).1 (expm1bKernel .e ((expConst expReduce64) x .e).2)
          (tableUnpack ((expConst expReduce64) x .e).1).2) (tableUnpack ((expConst expReduce64) x .e).1).1).toBits < 0x3ff0000000000000 := by
      intro hk1024
      have hjTop := hk_top hk1024
      have hcut := lt_of_not_reverse_le x (maxExp64 .e) hxn (by decide) hhiF
      exact (top_parts _ hjTop _ (hkern.2 (top_residual .e x hxn hhiLtF hminLtF hcut hjTop))).2
    have hk1_sp : ((expConst expReduce64) x .e).1.val.fdiv 256 = 1 →
        0x3ff0000000000000 ≤ (FP.add (FP.muladd (tableUnpack ((expConst expReduce64) x .e).1).1
          (expm1bKernel .e ((expConst expReduce64) x .e).2) (tableUnpack ((expConst expReduce64) x .e).1).2)
          (tableUnpack ((expConst expReduce64) x .e).1).1).toBits := by
      intro hk1
      exact (part_bits_ge_one _ (ordinary_part_ge_one_of_idx _ _ (hk_mod hk1) hkern.1)).1
    unfold expImpl64
    exact exp64_ge_two_dispatch (FP.le (FP.abs x) (subnormExp64 .e)) x _ _
      hxn hhiF hminF hsp_bits hk_ge1 hk_le htop hk1_sp

theorem exp64_le_half_of_le_neg_two (x : F64) (hx : FP.le x (FP.ofInt .f64 (-2)) = true) :
    (exp x).isfinite = true ∧ (exp x).signbit = false ∧
      FP.le (exp x) (FP.lit .f64 0x3fe0000000000000) = true := by
  have ⟨hxn, hxs, _⟩ := neg_bits_of_le .f64 x (FP.ofInt .f64 (-2)) (by decide) (by decide) (by decide) hx
  change (expImpl64 x .e).isfinite = true ∧ (expImpl64 x .e).signbit = false ∧
    FP.le (expImpl64 x .e) (FP.lit .f64 0x3fe0000000000000) = true
  have hhiF : FP.le (maxExp64 .e) x = false :=
    (lt_pos_of_neg .f64 (maxExp64 .e) x (by decide) (by decide) (by decide) hxn hxs).2
  have hhiLtF : FP.lt (maxExp64 .e) x = false := (Bool.or_eq_false_iff.mp hhiF).1
  by_cases hlo : FP.le x (minExp64 .e) = true
  · have hlo_bits := (neg_bits_of_le .f64 x (minExp64 .e) (by decide) (by decide) (by decide) hlo).2.2
    have hbandF : FP.le (FP.abs x) (subnormExp64 .e) = false := by
      have habs_b : (FP.abs x).toBits = x.toBits - 2 ^ 63 := by
        have hge : 2 ^ 63 ≤ x.toBits := of_decide_eq_true hxs
        have hlt : x.toBits < 2 ^ 64 := x.bits.isLt
        change x.toBits % 2 ^ 63 % 2 ^ 64 = x.toBits - 2 ^ 63
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have habs_s : (FP.abs x).signbit = false := by
        change decide (2 ^ 63 ≤ (FP.abs x).toBits) = false
        rw [habs_b]; have hlt : x.toBits < 2 ^ 64 := x.bits.isLt; exact decide_eq_false (by omega)
      have habs_n : (FP.abs x).isnan = false := abs_not_nan_local .f64 x hxn
      cases hb : FP.le (FP.abs x) (subnormExp64 .e)
      · rfl
      · have hle := (FloatOrdering.nonnegative_le_iff (FP.abs x) (subnormExp64 .e) habs_n (by decide) habs_s (by decide)).mp hb
        have hmin_b : (minExp64 .e).toBits = 0xc0874910d52d3052 := by decide
        have hsub_b : (subnormExp64 .e).toBits = 0x4086232bdd7abcd2 := by decide
        omega
    unfold expImpl64
    simp only [hbandF, Bool.not_false, ite_true, FP.isnan, hxn, Bool.false_eq_true, ite_false, hhiF, hlo]
    decide
  · have hloF : FP.le x (minExp64 .e) = false := Bool.eq_false_iff.mpr hlo
    have hloLtF : FP.lt x (minExp64 .e) = false := (Bool.or_eq_false_iff.mp hloF).1
    obtain ⟨hxf, _, _, _, hjL, _, hjN, _, hnearU⟩ := reduce_index_with .e false x hxn hhiLtF hloLtF
    have hres := reduce_residual_with .e false x hxn hhiLtF hloLtF
    have hkern := kernel_box .e _ hres
    have hsp_box := ordinary_part_box ((expConst expReduce64) x .e).1 _ hkern.1
    have hsp_bits := part_bits _ hsp_box
    have hx2 := rat_le_neg_two .f64 x hxf hx
    have hcrat : (logBo256Inv .e).toRat = (6497320848556798, 17592186044416) := by decide
    have hxd := Int.natCast_pos.mpr (finite_denominator_positive x hxf)
    rw [hcrat] at hnearU; dsimp only at hnearU; simp only [Int.natCast_mul] at hnearU
    rw [show ((17592186044416 : Nat) : Int) = 17592186044416 from rfl] at hnearU
    have hj_le := f64_j_le_neg_738 x.toRat.1 (x.toRat.2 : Int) _ hxd hx2 hnearU
    have ⟨hk_lo, hk_le3, hk_band_fn⟩ := f64_div_256_le_bounds _ hjL hj_le
    have hband_k : FP.le (FP.abs x) (subnormExp64 .e) = true →
        -1022 ≤ ((expConst expReduce64) x .e).1.val.fdiv 256 := fun hband => by
      have hsubLtF : FP.lt x (FP.neg (subnormExp64 .e)) = false := by
        have habs_b : (FP.abs x).toBits = x.toBits - 2 ^ 63 := by
          have hge : 2 ^ 63 ≤ x.toBits := of_decide_eq_true hxs
          have hlt : x.toBits < 2 ^ 64 := x.bits.isLt
          change x.toBits % 2 ^ 63 % 2 ^ 64 = x.toBits - 2 ^ 63
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have habs_s : (FP.abs x).signbit = false := by
          change decide (2 ^ 63 ≤ (FP.abs x).toBits) = false
          rw [habs_b]; have hlt : x.toBits < 2 ^ 64 := x.bits.isLt; exact decide_eq_false (by omega)
        have habs_n : (FP.abs x).isnan = false := abs_not_nan_local .f64 x hxn
        have hle := (FloatOrdering.nonnegative_le_iff (FP.abs x) (subnormExp64 .e) habs_n (by decide) habs_s (by decide)).mp hband
        have hneg_b : (FP.neg (subnormExp64 .e)).toBits = (subnormExp64 .e).toBits + 2 ^ 63 := by decide
        have hneg_s : (FP.neg (subnormExp64 .e)).signbit = true := by decide
        have hneg_n : (FP.neg (subnormExp64 .e)).isnan = false := by decide
        have hneg_z : (FP.neg (subnormExp64 .e)).iszero = false := by decide
        have hxb : x.toBits ≤ (FP.neg (subnormExp64 .e)).toBits := by omega
        change Fl.lt x (FP.neg (subnormExp64 .e)) = false
        simp [Fl.lt, hxn, hneg_n, hxs, hneg_s, hneg_z, Nat.not_lt_of_ge hxb]
      exact hk_band_fn (hjN hsubLtF)
    unfold expImpl64
    exact exp64_le_half_dispatch (FP.le (FP.abs x) (subnormExp64 .e)) x _ _
      hxn hhiF hloF hsp_box hsp_bits hk_lo hk_le3 hband_k

/-! ## Convenience `AboveOne` / `BelowOne` corollaries for hyperbolic formulas -/

theorem above_one_of_ge_two (T : FTy) (e : FV T)
    (hen : e.isnan = false) (hes : e.signbit = false)
    (hge2 : FP.le (FP.ofInt T 2) e = true) :
    FloatOperations.AboveOne e := by
  refine ⟨hen, hes, ?_⟩
  have h2 : (FP.ofInt T 2).isnan = false ∧ (FP.ofInt T 2).signbit = false ∧
      (Promotion.one T).toBits ≤ (FP.ofInt T 2).toBits := by cases T <;> decide
  have hb := (FloatOrdering.nonnegative_le_iff (FP.ofInt T 2) e h2.1 hen h2.2.1 hes).mp hge2
  exact (FloatOrdering.nonnegative_le_iff (Promotion.one T) e (by cases T <;> decide) hen
    (by cases T <;> decide) hes).mpr (Nat.le_trans h2.2.2 hb)

def halfLit : (T : FTy) → FV T
  | .f16 => FP.lit .f16 0x3800
  | .f32 => FP.lit .f32 0x3f000000
  | .f64 => FP.lit .f64 0x3fe0000000000000

theorem below_one_of_le_half (T : FTy) (e : FV T)
    (hen : e.isnan = false) (hes : e.signbit = false)
    (hle : FP.le e (halfLit T) = true) :
    FloatOperations.BelowOne e := by
  have hh : (halfLit T).isnan = false ∧ (halfLit T).signbit = false ∧
      (halfLit T).toBits ≤ (Promotion.one T).toBits := by
    cases T <;> decide
  have hb := (FloatOrdering.nonnegative_le_iff e (halfLit T) hen hh.1 hes hh.2.1).mp hle
  exact ⟨hen, hes, (FloatOrdering.nonnegative_le_iff e (Promotion.one T) hen
    (by cases T <;> decide) hes (by cases T <;> decide)).mpr (Nat.le_trans hb hh.2.2)⟩

private theorem rat_ge_two_of_le (T : FTy) (e : FV T) (hef : e.isfinite = true)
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
  have hr := magnitude_rat_le_fty T (FP.ofInt T 2) e h2f.1 hef hmag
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

private theorem rat_le_half_of_le (T : FTy) (e : FV T) (hef : e.isfinite = true)
    (hes : e.signbit = false)
    (hle : FP.le e (halfLit T) = true) :
    2 * e.toRat.1 ≤ (e.toRat.2 : Int) := by
  have hh : (halfLit T).isfinite = true ∧ (halfLit T).signbit = false ∧
      (halfLit T).isnan = false := by cases T <;> decide
  have hb := (FloatOrdering.nonnegative_le_iff e (halfLit T) (UnitValue.finite_not_nan e hef) hh.2.2 hes hh.2.1).mp hle
  have hmag : e.magnitude ≤ (halfLit T).magnitude := by
    unfold Fl.magnitude
    rw [Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits e hes),
        Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits (halfLit T) hh.2.1)]
    exact hb
  have hr := magnitude_rat_le_fty T e (halfLit T) hef hh.1 hmag
  have hhr : (halfLit T).toRat.2 = 2 * (halfLit T).toRat.1.natAbs ∧
      0 < (halfLit T).toRat.1.natAbs := by cases T <;> decide
  rw [hhr.1] at hr
  have hnat : 2 * e.toRat.1.natAbs ≤ e.toRat.2 :=
    Nat.le_of_mul_le_mul_right (by
      calc
        (2 * e.toRat.1.natAbs) * (halfLit T).toRat.1.natAbs = e.toRat.1.natAbs * (2 * (halfLit T).toRat.1.natAbs) := by ac_rfl
        _ ≤ (halfLit T).toRat.1.natAbs * e.toRat.2 := hr
        _ = e.toRat.2 * (halfLit T).toRat.1.natAbs := Nat.mul_comm _ _) hhr.2
  have henn := (finite_numerator_sign e hef).1 hes
  omega

theorem half_mul32_above (e : F32) (hen : e.isnan = false) (hes : e.signbit = false)
    (hge2 : FP.le (FP.ofInt .f32 2) e = true) :
    FloatOperations.AboveOne (FP.mul (FP.lit .f32 0x3f000000) e) := by
  by_cases hinf : e.isinf = true
  · have heinf : e = Fl.inf false := inf_eq_of_isinf_nonneg .f32 e hinf hes
    rw [heinf]; unfold FloatOperations.AboveOne; decide
  · have hef := finite_of_not_nan_not_inf_local e hen (Bool.eq_false_iff.mpr hinf)
    have he2 := rat_ge_two_of_le .f32 e hef hes hge2
    rw [RoundBound.mul32_eq_roundRat (FP.lit .f32 0x3f000000) e (by decide) hef]
    have hh : (FP.lit .f32 0x3f000000).toRat = (8388608, 16777216) ∧
        (FP.lit .f32 0x3f000000).signbit = false := by decide
    rw [hh.1, hh.2, hes, bne_self_eq_false]
    have hd := Nat.mul_pos (by decide : 0 < 16777216) (finite_denominator_positive e hef)
    have hge : ((16777216 * e.toRat.2 : Nat) : Int) ≤ 8388608 * e.toRat.1 := by
      simp only [Int.natCast_mul]; omega
    have hc := RationalRounding.roundRat_class .f32 (8388608 * e.toRat.1) (16777216 * e.toRat.2) false hd
    have hpos : 0 < 8388608 * e.toRat.1 := by
      have := Int.natCast_pos.mpr (finite_denominator_positive e hef); omega
    exact ⟨hc.1, hc.2.trans (by simp [show 8388608 * e.toRat.1 ≠ 0 by omega,
      show ¬ 8388608 * e.toRat.1 < 0 by omega]),
      RationalOrder.roundRat_at_least_one .f32 _ _ false hd hge⟩

theorem half_mul64_above (e : F64) (hen : e.isnan = false) (hes : e.signbit = false)
    (hge2 : FP.le (FP.ofInt .f64 2) e = true) :
    FloatOperations.AboveOne (FP.mul (FP.lit .f64 0x3fe0000000000000) e) := by
  by_cases hinf : e.isinf = true
  · have heinf : e = Fl.inf false := inf_eq_of_isinf_nonneg .f64 e hinf hes
    rw [heinf]; unfold FloatOperations.AboveOne; decide
  · have hef := finite_of_not_nan_not_inf_local e hen (Bool.eq_false_iff.mpr hinf)
    have he2 := rat_ge_two_of_le .f64 e hef hes hge2
    have htoD : FP.toD e = Fl.toF64 e := congrArg Fl.toF64 (NaNEncoding.ofBits_toBits e)
    have hraw_f : Float.F64.isfinite (Fl.toF64 e) = true :=
      (Binary64Rounding.ofF64_isfinite _).symm.trans (by rw [Binary64Rounding.ofF64_toF64]; exact hef)
    have hraw_s : Float.F64.signbit (Fl.toF64 e) = false := (Binary64Rounding.toF64_signbit e).trans hes
    have hraw_r : Float.F64.toRat (Fl.toF64 e) = e.toRat := by
      rw [← UnitValue.ofF64_toRat, Binary64Rounding.ofF64_toF64]; rfl
    have hh_toD : FP.toD (FP.lit .f64 0x3fe0000000000000) = Float.F64.ofBits 0x3fe0000000000000 := by decide
    have hh_raw : Float.F64.isnan (Float.F64.ofBits 0x3fe0000000000000) = false ∧
        Float.F64.isinf (Float.F64.ofBits 0x3fe0000000000000) = false ∧
        Float.F64.signbit (Float.F64.ofBits 0x3fe0000000000000) = false ∧
        Float.F64.toRat (Float.F64.ofBits 0x3fe0000000000000) = (4503599627370496, 9007199254740992) := by decide
    have hofD : ∀ z : Float.F64, (FP.ofD z : F64) = Fl.ofF64 z := fun z => by
      simp only [FP.ofD, FP.conv, Fl.convert, show (FTy.f64.fmt == double) = true by decide, ite_true]
      exact NaNEncoding.ofBits_toBits _
    change FloatOperations.AboveOne (FP.ofD (Float.F64.mul (FP.toD (FP.lit .f64 0x3fe0000000000000)) (FP.toD e)))
    rw [hofD, hh_toD, htoD]
    simp only [Float.F64.mul, hh_raw.1, hh_raw.2.1, hh_raw.2.2.1,
      Binary64Zeros.finite_not_nan _ hraw_f, Binary64Zeros.finite_not_inf _ hraw_f, hraw_s,
      Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, bne_self_eq_false, ite_false]
    rw [hh_raw.2.2.2, hraw_r]
    exact FloatOperations.raw_round_above (4503599627370496 * e.toRat.1) (9007199254740992 * e.toRat.2) false
      (Nat.mul_pos (by decide) (finite_denominator_positive e hef))
      (by simp only [Int.natCast_mul]; omega)

theorem two_mul32_below (e : F32) (hef : e.isfinite = true) (hes : e.signbit = false)
    (hle : FP.le e (FP.lit .f32 0x3f000000) = true) :
    FloatOperations.BelowOne (FP.mul (FP.ofInt .f32 2) e) := by
  have he2 := rat_le_half_of_le .f32 e hef hes hle
  rw [RoundBound.mul32_eq_roundRat (FP.ofInt .f32 2) e (by decide) hef]
  have h2 : (FP.ofInt .f32 2).toRat = (8388608, 4194304) ∧ (FP.ofInt .f32 2).signbit = false := by decide
  rw [h2.1, h2.2, hes, bne_self_eq_false]
  have hd := Nat.mul_pos (by decide : 0 < 4194304) (finite_denominator_positive e hef)
  have henn := (finite_numerator_sign e hef).1 hes
  have hle' : 8388608 * e.toRat.1 ≤ ((4194304 * e.toRat.2 : Nat) : Int) := by
    simp only [Int.natCast_mul]; omega
  have hc := RationalRounding.roundRat_class .f32 (8388608 * e.toRat.1) (4194304 * e.toRat.2) false hd
  exact ⟨hc.1, hc.2.trans (by by_cases h0 : 8388608 * e.toRat.1 = 0 <;>
    simp [h0, show ¬ 8388608 * e.toRat.1 < 0 by omega]),
    RationalOrder.roundRat_at_most_one .f32 _ _ hd (by omega) hle'⟩

theorem two_mul64_below (e : F64) (hef : e.isfinite = true) (hes : e.signbit = false)
    (hle : FP.le e (FP.lit .f64 0x3fe0000000000000) = true) :
    FloatOperations.BelowOne (FP.mul (FP.ofInt .f64 2) e) := by
  have he2 := rat_le_half_of_le .f64 e hef hes hle
  have htoD : FP.toD e = Fl.toF64 e := congrArg Fl.toF64 (NaNEncoding.ofBits_toBits e)
  have hraw_f : Float.F64.isfinite (Fl.toF64 e) = true :=
    (Binary64Rounding.ofF64_isfinite _).symm.trans (by rw [Binary64Rounding.ofF64_toF64]; exact hef)
  have hraw_s : Float.F64.signbit (Fl.toF64 e) = false := (Binary64Rounding.toF64_signbit e).trans hes
  have hraw_r : Float.F64.toRat (Fl.toF64 e) = e.toRat := by
    rw [← UnitValue.ofF64_toRat, Binary64Rounding.ofF64_toF64]; rfl
  have h2_toD : FP.toD (FP.ofInt .f64 2) = Float.F64.ofBits 0x4000000000000000 := by decide
  have h2_raw : Float.F64.isnan (Float.F64.ofBits 0x4000000000000000) = false ∧
      Float.F64.isinf (Float.F64.ofBits 0x4000000000000000) = false ∧
      Float.F64.signbit (Float.F64.ofBits 0x4000000000000000) = false ∧
      Float.F64.toRat (Float.F64.ofBits 0x4000000000000000) = (4503599627370496, 2251799813685248) := by decide
  have hofD : ∀ z : Float.F64, (FP.ofD z : F64) = Fl.ofF64 z := fun z => by
    simp only [FP.ofD, FP.conv, Fl.convert, show (FTy.f64.fmt == double) = true by decide, ite_true]
    exact NaNEncoding.ofBits_toBits _
  change FloatOperations.BelowOne (FP.ofD (Float.F64.mul (FP.toD (FP.ofInt .f64 2)) (FP.toD e)))
  rw [hofD, h2_toD, htoD]
  simp only [Float.F64.mul, h2_raw.1, h2_raw.2.1, h2_raw.2.2.1,
    Binary64Zeros.finite_not_nan _ hraw_f, Binary64Zeros.finite_not_inf _ hraw_f, hraw_s,
    Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, bne_self_eq_false, ite_false]
  rw [h2_raw.2.2.2, hraw_r]
  have henn := (finite_numerator_sign e hef).1 hes
  exact FloatOperations.raw_round_below (4503599627370496 * e.toRat.1) (2251799813685248 * e.toRat.2)
    (Nat.mul_pos (by decide) (finite_denominator_positive e hef))
    (by omega) (by simp only [Int.natCast_mul]; omega)

end JuliaLean.Proofs.base.special.hyperbolic.ExpBounds
