import JuliaLean.Proofs.base.rational.IntegerReduction

namespace JuliaLean.Proofs.base.rational

open JuliaLean JuliaLean.Promotion
open JuliaLean.base.rational
attribute [local instance] instDecidableEqExceptTJlErrorOption

namespace DivGcdCtorLemmas

open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
open JuliaLean.Proofs.base.int
open JuliaLean.Proofs.base.rational.CoreLemmas

set_option maxRecDepth 4096

/-! ## `unsignedDivide`, `divideByUnsigned`, and `dg` (`divgcdSource`) -/

@[simp] theorem unsafeRationalTypeSource_id {T : Type} (n d : T) :
    unsafeRationalTypeSource T (m := Id) id id n d = ⟨n, d⟩ := rfl

@[simp] theorem unsafeRationalSameSource_pair {T : Type} (n d : T) :
    unsafeRationalSameSource n d = ⟨n, d⟩ := rfl

def unsignedDivide : JuliaLean.base.int.BinOpJl := fun x y =>
  let (a, b) := JuliaLean.base.int.promoteSameSign x y
  JuliaLean.base.int.divSame a b
def divideByUnsigned {t u : IntTy} (x : JInt t) (g : Jl (JInt u)) : Jl (JInt t) := do
  let g ← g
  if t.signed then
    let q ← JuliaLean.base.int.div_BitSigned_Unsigned unsignedDivide x g
    JInt.convert (t.name) t q.val
  else
    let q ← unsignedDivide x g
    JInt.convert (t.name) t q.val

theorem unsignedDivide_spec : UnsignedDivSpec unsignedDivide := by
  intro a b ha hb x y
  unfold unsignedDivide
  dsimp only [JuliaLean.base.int.promoteSameSign]
  have hp_u : (a.promote b).signed = false := promote_unsigned ha hb
  have hx_val : (JuliaLean.base.int.widenTo (a.promote b) x).val = x.val := by
    rw [widenTo_val, widen_promote_left (ha.trans hb.symm)]
  have hy_val : (JuliaLean.base.int.widenTo (a.promote b) y).val = y.val := by
    rw [widenTo_val, widen_promote_right (ha.trans hb.symm)]
  rw [divSame_eq, hx_val, hy_val]
  have hnot_signed : ¬ ((a.promote b).signed = true ∧ x.val = (a.promote b).min ∧ y.val = -1) := by
    simp [hp_u]
  have hx0 : 0 ≤ x.val := nonneg_of_unsigned ha x
  rw [Int.tdiv_eq_ediv_of_nonneg hx0]
  by_cases hy0 : y.val = 0 <;> simp [hy0, hnot_signed]

theorem divideByUnsigned_ok_spec {t u : IntTy} (hu : u.signed = false)
    (x : JInt t) (g : JInt u) :
    (g.val = 0 → divideByUnsigned x (.ok g) = .error .divideError) ∧
    (g.val ≠ 0 → ∃ q : JInt t, divideByUnsigned x (.ok g) = .ok q ∧
      q.val = x.val.tdiv g.val) := by
  unfold divideByUnsigned
  dsimp only [Bind.bind, Except.bind]
  have hg_nonneg : 0 ≤ g.val := nonneg_of_unsigned hu g
  by_cases hs : t.signed = true
  · simp only [hs, ↓reduceIte]
    obtain ⟨z, hform, hz_val⟩ := div_BitSigned_Unsigned_form unsignedDivide unsignedDivide_spec hs hu x g
    rw [hform]
    refine ⟨fun hg0 => by simp [hg0], fun hg0 => ?_⟩
    simp only [if_neg hg0]
    have hzv : z.val = x.val.tdiv g.val := hz_val hg0
    have hg_pos : 0 < g.val := by omega
    have hfit : t.min ≤ x.val.tdiv g.val ∧ x.val.tdiv g.val ≤ t.max :=
      fits_between x (tdiv_between x.val g.val hg_pos)
    rw [hzv, convert_of_fits hfit]
    exact ⟨⟨x.val.tdiv g.val, hfit⟩, rfl, rfl⟩
  · have ht_u : t.signed = false := Bool.eq_false_iff.mpr hs
    simp only [ht_u, Bool.false_eq_true, ↓reduceIte]
    have hud : unsignedDivide x g = _ := unsignedDivide_spec t u ht_u hu x g
    rw [hud]
    refine ⟨fun hg0 => by simp [hg0], fun hg0 => ?_⟩
    simp only [if_neg hg0]
    have hg_pos : 0 < g.val := by omega
    have hx0 : 0 ≤ x.val := nonneg_of_unsigned ht_u x
    have hfit_p : fits (t.promote u) (x.val / g.val) := by
      have hp_u : (t.promote u).signed = false := promote_unsigned ht_u hu
      have hmin0 : (t.promote u).min = 0 := min_eq_zero_of_unsigned hp_u
      have hmax_le : t.max ≤ (t.promote u).max := max_le_promote_left t u
      have hx_prop := x.property
      have hdiv_le : x.val / g.val ≤ x.val := Int.ediv_le_self g.val hx0
      have hdiv_nn : 0 ≤ x.val / g.val := Int.ediv_nonneg hx0 hg_nonneg
      exact ⟨by omega, by omega⟩
    have hlit_val : (JuliaLean.base.int.lit (t.promote u) (x.val / g.val)).val = x.val.tdiv g.val := by
      rw [lit_of_fits hfit_p, Int.tdiv_eq_ediv_of_nonneg hx0]
    have hfit_t : t.min ≤ x.val.tdiv g.val ∧ x.val.tdiv g.val ≤ t.max :=
      fits_between x (tdiv_between x.val g.val hg_pos)
    rw [hlit_val, convert_of_fits hfit_t]
    exact ⟨⟨x.val.tdiv g.val, hfit_t⟩, rfl, rfl⟩

def dgBits {t s : IntTy} : JInt t → JInt s → Jl (JInt t × JInt s) :=
  divgcdSource JuliaLean.base.float.uabs JuliaLean.base.float.uabs
    (fun a b => let (a, b) := JuliaLean.base.int.promoteSameSign a b
                JuliaLean.base.intfuncs.gcd_BitInteger a b)
    divideByUnsigned divideByUnsigned

private theorem tdiv_natAbs_of_dvd (x : Int) (g : Nat) (_hdvd : g ∣ x.natAbs) :
    (x.tdiv (g : Int)).natAbs = x.natAbs / g := by
  rw [Int.natAbs_tdiv, Int.natAbs_natCast]
  rfl

theorem tdiv_mul_cancel_of_dvd (x : Int) (g : Nat) (hdvd : g ∣ x.natAbs) :
    x.tdiv (g : Int) * (g : Int) = x := by
  have hmod_abs : (x.tmod (g : Int)).natAbs = 0 := by
    rw [Int.natAbs_tmod, Int.natAbs_natCast]
    exact Nat.mod_eq_zero_of_dvd hdvd
  have hmod0 : x.tmod (g : Int) = 0 := Int.natAbs_eq_zero.mp hmod_abs
  have h := Int.mul_tdiv_add_tmod x (g : Int)
  rw [Int.mul_comm, hmod0, Int.add_zero] at h
  exact h
theorem intSign_tdiv_pos (x : Int) (g : Nat) (hg : 0 < g) (hdvd : g ∣ x.natAbs) :
    intSign (x.tdiv (g : Int)) = intSign x := by
  have hmul := tdiv_mul_cancel_of_dvd x g hdvd
  have hg_int : (0 : Int) < (g : Int) := Int.natCast_pos.mpr hg
  unfold intSign
  by_cases h1 : x.tdiv (g : Int) < 0
  · have hx_neg : x < 0 := by
      rw [← hmul]
      exact Int.mul_neg_of_neg_of_pos h1 hg_int
    simp [h1, hx_neg]
  · by_cases h2 : x.tdiv (g : Int) > 0
    · have hx_pos : x > 0 := by
        rw [← hmul]
        exact Int.mul_pos h2 hg_int
      simp [h1, h2, hx_pos, show ¬ x < 0 by omega]
    · have hq0 : x.tdiv (g : Int) = 0 := by omega
      have hx0 : x = 0 := by rw [← hmul, hq0, Int.zero_mul]
      simp [hx0]
theorem dgBits_spec {t s : IntTy} (x : JInt t) (y : JInt s) :
    let gNat := Nat.gcd x.val.natAbs y.val.natAbs
    let g : Int := gNat
    (g = 0 → dgBits x y = .error .divideError) ∧
    (g ≠ 0 → ∃ a b, dgBits x y = .ok (a, b) ∧
      a.val = x.val.tdiv g ∧
      b.val = y.val.tdiv g ∧
      a.val.natAbs = x.val.natAbs / gNat ∧
      b.val.natAbs = y.val.natAbs / gNat ∧
      Nat.gcd a.val.natAbs b.val.natAbs = 1 ∧
      a.val * g = x.val ∧
      b.val * g = y.val ∧
      a.val * y.val = x.val * b.val ∧
      intSign a.val = intSign x.val ∧
      intSign b.val = intSign y.val) := by
  intro gNat g
  unfold dgBits divgcdSource
  dsimp only [JuliaLean.base.int.promoteSameSign]
  let u := t.toUnsigned.promote s.toUnsigned
  have htu : t.toUnsigned.signed = false := toUnsigned_signed t
  have hsu : s.toUnsigned.signed = false := toUnsigned_signed s
  have hu : u.signed = false := promote_unsigned htu hsu
  generalize hax_eq : JuliaLean.base.int.widenTo u (JuliaLean.base.float.uabs x) = ax
  generalize hby_eq : JuliaLean.base.int.widenTo u (JuliaLean.base.float.uabs y) = by_
  have hax_val : ax.val = (x.val.natAbs : Int) := by
    rw [← hax_eq, widenTo_val, widen_promote_left (htu.trans hsu.symm), uabs_val]
  have hby_val : by_.val = (y.val.natAbs : Int) := by
    rw [← hby_eq, widenTo_val, widen_promote_right (htu.trans hsu.symm), uabs_val]
  have hax_abs : ax.val.natAbs = x.val.natAbs := by omega
  have hby_abs : by_.val.natAbs = y.val.natAbs := by omega
  have hgcd_eq : Nat.gcd ax.val.natAbs by_.val.natAbs = gNat := by
    rw [hax_abs, hby_abs]
  have hg_fit : u.min ≤ g ∧ g ≤ u.max := by
    refine ⟨Int.le_trans (min_le_zero u) (Int.natCast_nonneg _), ?_⟩
    by_cases hx0 : x.val.natAbs = 0
    · have hg_eq : gNat = y.val.natAbs := by dsimp [gNat]; rw [hx0, Nat.gcd_zero_left]
      have hy_prop := by_.property.2
      dsimp [g]
      omega
    · have hdvd : gNat ≤ x.val.natAbs := Nat.gcd_le_left y.val.natAbs (Nat.pos_of_ne_zero hx0)
      have hx_prop := ax.property.2
      dsimp [g]
      omega
  have hgcd_spec := (gcd_BitInteger_exact ax by_).1 (by rw [hgcd_eq]; exact hg_fit)
  obtain ⟨gJ, hgJ_ok, hgJ_val⟩ := hgcd_spec
  rw [hgcd_eq] at hgJ_val
  have hdiv_x := divideByUnsigned_ok_spec hu x gJ
  have hdiv_y := divideByUnsigned_ok_spec hu y gJ
  rw [hgJ_ok]
  refine ⟨fun hg0 => ?_, fun hg0 => ?_⟩
  · have hgJ0 : gJ.val = 0 := hgJ_val.trans hg0
    simp only [hdiv_x.1 hgJ0, Bind.bind, Except.bind]
  · have hgJ_nz : gJ.val ≠ 0 := by rw [hgJ_val]; exact hg0
    obtain ⟨qx, hqx_ok, hqx_val⟩ := hdiv_x.2 hgJ_nz
    obtain ⟨qy, hqy_ok, hqy_val⟩ := hdiv_y.2 hgJ_nz
    clear hdiv_x hdiv_y
    rw [hgJ_val] at hqx_val hqy_val
    simp only [hqx_ok, hqy_ok, Bind.bind, Except.bind, Pure.pure, Except.pure]
    have hgNat_pos : 0 < gNat := Decidable.byContradiction fun hle => by
      apply hg0
      dsimp [g]
      omega
    have hdvd_x : gNat ∣ x.val.natAbs := Nat.gcd_dvd_left x.val.natAbs y.val.natAbs
    have hdvd_y : gNat ∣ y.val.natAbs := Nat.gcd_dvd_right x.val.natAbs y.val.natAbs
    have hqx_abs : qx.val.natAbs = x.val.natAbs / gNat := by
      rw [hqx_val]; exact tdiv_natAbs_of_dvd x.val gNat hdvd_x
    have hqy_abs : qy.val.natAbs = y.val.natAbs / gNat := by
      rw [hqy_val]; exact tdiv_natAbs_of_dvd y.val gNat hdvd_y
    have hcoprime : Nat.gcd qx.val.natAbs qy.val.natAbs = 1 := by
      rw [hqx_abs, hqy_abs]
      by_cases hx_pos : 0 < x.val.natAbs
      · exact Nat.gcd_div_gcd_div_gcd_of_pos_left hx_pos
      · have hx0 : x.val.natAbs = 0 := by omega
        have hy_pos : 0 < y.val.natAbs := Decidable.byContradiction fun hy0 => by
          have hy0' : y.val.natAbs = 0 := by omega
          have : gNat = 0 := by dsimp [gNat]; rw [hx0, hy0']; rfl
          omega
        exact Nat.gcd_div_gcd_div_gcd_of_pos_right hy_pos
    have hmul_x : qx.val * g = x.val := by
      rw [hqx_val]; exact tdiv_mul_cancel_of_dvd x.val gNat hdvd_x
    have hmul_y : qy.val * g = y.val := by
      rw [hqy_val]; exact tdiv_mul_cancel_of_dvd y.val gNat hdvd_y
    have hcross : qx.val * y.val = x.val * qy.val := by
      calc qx.val * y.val = qx.val * (qy.val * g) := by rw [hmul_y]
        _ = (qx.val * g) * qy.val := by rw [← Int.mul_assoc, Int.mul_right_comm qx.val qy.val g]
        _ = x.val * qy.val := by rw [hmul_x]
    have hsign_x : intSign qx.val = intSign x.val := by
      rw [hqx_val]; exact intSign_tdiv_pos x.val gNat hgNat_pos hdvd_x
    have hsign_y : intSign qy.val = intSign y.val := by
      rw [hqy_val]; exact intSign_tdiv_pos y.val gNat hgNat_pos hdvd_y
    exact ⟨qx, qy, rfl, hqx_val, hqy_val, hqx_abs, hqy_abs, hcoprime,
      hmul_x, hmul_y, hcross, hsign_x, hsign_y⟩

/-! ## `checkedDenTypeSource` Specification -/

theorem checkedDenBits_spec {t : IntTy} (ops : RatIntOps (JInt t))
    (hsign : ops.signbit = (jintOps t).signbit)
    (hneg : ops.checkedNeg = (jintOps t).checkedNeg)
    (n d : JInt t) :
    (0 ≤ d.val →
      checkedDenTypeSource (JInt t) ops n d = .ok ⟨n, d⟩) ∧
    (d.val < 0 → (t.min ≤ -d.val ∧ -d.val ≤ t.max) → (t.min ≤ -n.val ∧ -n.val ≤ t.max) →
      ∃ q, checkedDenTypeSource (JInt t) ops n d = .ok q ∧
        0 < q.den.val ∧ q.num.val = -n.val ∧ q.den.val = -d.val) ∧
    (d.val < 0 → (¬ (t.min ≤ -d.val ∧ -d.val ≤ t.max) ∨ ¬ (t.min ≤ -n.val ∧ -n.val ≤ t.max)) →
      ∃ msg, checkedDenTypeSource (JInt t) ops n d = .error (.overflowError msg)) := by
  unfold checkedDenTypeSource
  rw [hsign, hneg]
  dsimp only [jintOps, JuliaLean.base.rational.checkedNeg]
  refine ⟨fun hd0 => ?_, fun hdn hfit_d hfit_n => ?_, fun hdn hnot_fit => ?_⟩
  · have hsb : decide (d.val < 0) = false := decide_eq_false (by omega)
    simp [hsb, Pure.pure, Except.pure]
  · have hsb : decide (d.val < 0) = true := decide_eq_true hdn
    simp only [hsb, ↓reduceIte]
    have hneg_d := JuliaLean.Proofs.base.checked.negExact t d
    have hneg_n := JuliaLean.Proofs.base.checked.negExact t n
    unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at hneg_d hneg_n
    simp only [if_pos hfit_d] at hneg_d
    simp only [if_pos hfit_n] at hneg_n
    obtain ⟨d', hd'_ok, hd'_val⟩ := hneg_d
    obtain ⟨n', hn'_ok, hn'_val⟩ := hneg_n
    simp only [hd'_ok, hn'_ok, Bind.bind, Except.bind, Pure.pure, Except.pure,
      unsafeRationalTypeSource_id]
    exact ⟨⟨n', d'⟩, rfl, by dsimp; omega, hn'_val, hd'_val⟩
  · have hsb : decide (d.val < 0) = true := decide_eq_true hdn
    simp only [hsb, ↓reduceIte]
    have hneg_d := JuliaLean.Proofs.base.checked.negExact t d
    unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at hneg_d
    by_cases hfit_d : t.min ≤ -d.val ∧ -d.val ≤ t.max
    · simp only [if_pos hfit_d] at hneg_d
      obtain ⟨d', hd'_ok, _⟩ := hneg_d
      simp only [hd'_ok, Bind.bind, Except.bind]
      have hnot_n : ¬ (t.min ≤ -n.val ∧ -n.val ≤ t.max) := by
        rcases hnot_fit with hd_bad | hn_bad
        · exact absurd hfit_d hd_bad
        · exact hn_bad
      have hneg_n := JuliaLean.Proofs.base.checked.negExact t n
      unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at hneg_n
      simp only [if_neg hnot_n] at hneg_n
      cases hcall : JuliaLean.base.checked.checkedNegBits n with
      | ok _ => rw [hcall] at hneg_n; contradiction
      | error e =>
        rw [hcall] at hneg_n
        cases e <;> first | contradiction | exact ⟨_, rfl⟩
    · simp only [if_neg hfit_d] at hneg_d
      cases hcall : JuliaLean.base.checked.checkedNegBits d with
      | ok _ => rw [hcall] at hneg_d; contradiction
      | error e =>
        rw [hcall] at hneg_d
        cases e <;> first | contradiction | exact ⟨_, rfl⟩

/-! ## `constructSource` and `rationalSameSource` Specifications -/

def ctorBits (t n d : IntTy) : JInt n → JInt d → (Type → (JInt n × JInt d) → JlError) → Jl (Rat t) :=
  constructSource (JInt t) (jintOps t)
    (jintOps n).iszero (jintOps d).iszero (jintOps n).signbit (jintOps d).signbit
    JuliaLean.base.float.uabs JuliaLean.base.float.uabs
    dgBits
    (fun x => JInt.convert (t.name) t x.val) (fun x => JInt.convert (t.name) t x.val)
    dgBits
    (fun x => JInt.convert (t.name) t x.val) (fun x => JInt.convert (t.name) t x.val) Prod.mk

def rationalBits (t : IntTy) : JInt t → JInt t → Jl (Rat t) :=
  rationalSameSource (jintOps t) JuliaLean.base.float.uabs
    dgBits (fun x => JInt.convert (t.name) t x.val) dgBits Prod.mk

theorem rationalBits_eq_ctorBits (t : IntTy) (num den : JInt t) :
    rationalBits t num den = ctorBits t t t num den (inexactErrorCore "Rational") := by
  unfold rationalBits rationalSameSource ctorBits
  have hconv : (fun x : JInt t => (Except.ok x : Jl (JInt t))) = (fun x => JInt.convert (t.name) t x.val) := by
    funext x
    exact (convert_val_self x).symm
  rw [hconv]

theorem ctorBits_zero_zero (t n d : IntTy) (num : JInt n) (den : JInt d)
    (hn : num.val = 0) (hd : den.val = 0)
    (inexactErr : Type → (JInt n × JInt d) → JlError) :
    ctorBits t n d num den inexactErr =
      .error (.argumentError ("invalid rational: zero(" ++ t.name ++ ")//zero(" ++ t.name ++ ")")) := by
  unfold ctorBits constructSource
  have hdz : (jintOps d).iszero den = true := by simp [jintOps, hd]
  have hnz : (jintOps n).iszero num = true := by simp [jintOps, hn]
  rw [hdz, hnz]
  rfl
theorem ctorBits_spec (t n d : IntTy) (num : JInt n) (den : JInt d) :
    let run := ctorBits t n d num den (inexactErrorCore "Rational")
    let gNat := Nat.gcd num.val.natAbs den.val.natAbs
    let g : Int := gNat
    let r1 := num.val.tdiv g
    let r2 := den.val.tdiv g
    let a := if !t.signed then (r1.natAbs : Int) else r1
    let b := if !t.signed then (r2.natAbs : Int) else r2
    let negativeUnsigned := (!t.signed) = true ∧ num.val ≠ 0 ∧ ((num.val < 0) ≠ (den.val < 0))
    let converted := (t.min ≤ a ∧ a ≤ t.max) ∧ (t.min ≤ b ∧ b ≤ t.max)
    let normalized := b < 0 → (t.min ≤ -a ∧ -a ≤ t.max) ∧ (t.min ≤ -b ∧ -b ≤ t.max)
    (g = 0 → run = .error (.argumentError ("invalid rational: zero(" ++ t.name ++ ")//zero(" ++ t.name ++ ")"))) ∧
    (g ≠ 0 → negativeUnsigned → run = .error (.inexactError "Rational")) ∧
    (g ≠ 0 → ¬ negativeUnsigned → ¬ converted → run = .error (.inexactError t.name)) ∧
    (g ≠ 0 → ¬ negativeUnsigned → converted →
      (normalized → ∃ q, run = .ok q ∧ Normalized q ∧
        q.num.val = (if b < 0 then -a else a) ∧
        q.den.val = (if b < 0 then -b else b) ∧
        q.num.val * den.val = num.val * q.den.val ∧
        (den.val ≠ 0 → 0 < q.den.val) ∧
        (den.val = 0 → q.den.val = 0 ∧ intSign q.num.val = intSign num.val)) ∧
      (¬ normalized → ∃ msg, run = .error (.overflowError msg))) := by
  intro run gNat g r1 r2 a b negativeUnsigned converted normalized
  have hzero_iff : ((jintOps d).iszero den && (jintOps n).iszero num) = true ↔ g = 0 := by
    simp only [jintOps, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨hd0, hn0⟩
      dsimp [g, gNat]
      rw [hn0, hd0, Int.natAbs_zero, Nat.gcd_zero_left]
      rfl
    · intro hg0
      have hgNat0 : gNat = 0 := by dsimp [g] at hg0; omega
      have ⟨hn_abs, hd_abs⟩ := Nat.gcd_eq_zero_iff.mp hgNat0
      exact ⟨by omega, by omega⟩
  refine ⟨fun hg0 => ?_, fun hg0 hnegU => ?_, fun hg0 hnot_negU hnot_conv => ?_,
    fun hg0 hnot_negU hconv => ?_⟩
  · have ⟨hd0, hn0⟩ : den.val = 0 ∧ num.val = 0 := by
      have hgNat0 : gNat = 0 := by dsimp [g] at hg0; omega
      have ⟨hn_abs, hd_abs⟩ := Nat.gcd_eq_zero_iff.mp hgNat0
      exact ⟨by omega, by omega⟩
    exact ctorBits_zero_zero t n d num den hn0 hd0 (inexactErrorCore "Rational")
  · have hnot_zero : ((jintOps d).iszero den && (jintOps n).iszero num) = false :=
      Bool.eq_false_iff.mpr (fun h => hg0 (hzero_iff.mp h))
    rcases hnegU with ⟨hu, hnum_nz, hsign_ne⟩
    unfold run ctorBits constructSource
    have hu_ops : (jintOps t).isUnsignedOrBool = true := hu
    have hxor : (!((jintOps n).iszero num) && xor ((jintOps d).signbit den) ((jintOps n).signbit num)) = true := by
      simp only [jintOps, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
      refine ⟨hnum_nz, ?_⟩
      by_cases h1 : den.val < 0 <;> by_cases h2 : num.val < 0 <;> simp_all
    rw [hnot_zero, if_neg Bool.false_ne_true, hu_ops, if_pos rfl, hxor, if_pos rfl]
    rfl
  · have hnot_zero : ((jintOps d).iszero den && (jintOps n).iszero num) = false :=
      Bool.eq_false_iff.mpr (fun h => hg0 (hzero_iff.mp h))
    unfold run ctorBits constructSource
    simp only [hnot_zero, Bool.false_eq_true, ↓reduceIte]
    by_cases hu : (jintOps t).isUnsignedOrBool = true
    · have hts : (!t.signed) = true := hu
      simp only [hu, ↓reduceIte]
      have hxor : (!((jintOps n).iszero num) && xor ((jintOps d).signbit den) ((jintOps n).signbit num)) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        apply hnot_negU
        simp only [jintOps, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h
        refine ⟨hts, h.1, ?_⟩
        rcases h with ⟨_, h2⟩
        by_cases hd_lt : den.val < 0 <;> by_cases hn_lt : num.val < 0 <;> simp_all
      simp only [hxor, Bool.false_eq_true, ↓reduceIte]
      generalize hunum_eq : JuliaLean.base.float.uabs num = unum
      generalize huden_eq : JuliaLean.base.float.uabs den = uden
      have hunum_val : unum.val = (num.val.natAbs : Int) := by rw [← hunum_eq, uabs_val]
      have huden_val : uden.val = (den.val.natAbs : Int) := by rw [← huden_eq, uabs_val]
      have hunum_abs : unum.val.natAbs = num.val.natAbs := by rw [hunum_val, Int.natAbs_natCast]
      have huden_abs : uden.val.natAbs = den.val.natAbs := by rw [huden_val, Int.natAbs_natCast]
      have hdgU := dgBits_spec unum uden
      have hgU_eq : (Nat.gcd unum.val.natAbs uden.val.natAbs : Int) = g := by
        dsimp [g, gNat]; rw [hunum_abs, huden_abs]
      obtain ⟨rUnum, rUden, hdgu_ok, hrUnum_val, hrUden_val, _, _, _, _, _, _, _, _⟩ :=
        hdgU.2 (by dsimp; rw [hgU_eq]; exact hg0)
      rw [hgU_eq] at hrUnum_val hrUden_val
      have ha_eq : rUnum.val = a := by
        dsimp [a, r1]
        rw [if_pos hts, hrUnum_val, hunum_val]
        have hnn : 0 ≤ (num.val.natAbs : Int) := Int.natCast_nonneg _
        have hg_nn : 0 ≤ g := Int.natCast_nonneg _
        have hq_nn : 0 ≤ (num.val.natAbs : Int).tdiv g := Int.tdiv_nonneg hnn hg_nn
        rw [← Int.natAbs_of_nonneg hq_nn, Int.natAbs_tdiv, Int.natAbs_natCast,
          Int.natAbs_tdiv, Int.natAbs_natCast]
      have hb_eq : rUden.val = b := by
        dsimp [b, r2]
        rw [if_pos hts, hrUden_val, huden_val]
        have hnn : 0 ≤ (den.val.natAbs : Int) := Int.natCast_nonneg _
        have hg_nn : 0 ≤ g := Int.natCast_nonneg _
        have hq_nn : 0 ≤ (den.val.natAbs : Int).tdiv g := Int.tdiv_nonneg hnn hg_nn
        rw [← Int.natAbs_of_nonneg hq_nn, Int.natAbs_tdiv, Int.natAbs_natCast,
          Int.natAbs_tdiv, Int.natAbs_natCast]
      rw [hdgu_ok]; dsimp only [Bind.bind, Except.bind, Functor.map, Except.map]
      rw [ha_eq, hb_eq]
      by_cases hfit_a : t.min ≤ a ∧ a ≤ t.max
      · have hnot_fit_b : ¬ (t.min ≤ b ∧ b ≤ t.max) := fun hfit_b => hnot_conv ⟨hfit_a, hfit_b⟩
        rw [convert_of_fits hfit_a, convert_of_not_fits hnot_fit_b]
      · rw [convert_of_not_fits hfit_a]
    · have hts_false : (!t.signed) = false := Bool.eq_false_iff.mpr hu
      simp only [hu, Bool.false_eq_true, ↓reduceIte]
      have hdgS := dgBits_spec num den
      obtain ⟨rNum, rDen, hdgs_ok, hrNum_val, hrDen_val, _, _, _, _, _, _, _, _⟩ := hdgS.2 hg0
      have ha_eq : rNum.val = a := by dsimp [a, r1]; rw [if_neg (by simp [hts_false]), hrNum_val]
      have hb_eq : rDen.val = b := by dsimp [b, r2]; rw [if_neg (by simp [hts_false]), hrDen_val]
      rw [hdgs_ok]; dsimp only [Bind.bind, Except.bind]
      rw [ha_eq, hb_eq]
      by_cases hfit_a : t.min ≤ a ∧ a ≤ t.max
      · have hnot_fit_b : ¬ (t.min ≤ b ∧ b ≤ t.max) := fun hfit_b => hnot_conv ⟨hfit_a, hfit_b⟩
        rw [convert_of_fits hfit_a, convert_of_not_fits hnot_fit_b]
      · rw [convert_of_not_fits hfit_a]
  · have hnot_zero : ((jintOps d).iszero den && (jintOps n).iszero num) = false :=
      Bool.eq_false_iff.mpr (fun h => hg0 (hzero_iff.mp h))
    rcases hconv with ⟨hfit_a, hfit_b⟩
    unfold run ctorBits constructSource
    simp only [hnot_zero, Bool.false_eq_true, ↓reduceIte]
    by_cases hu : (jintOps t).isUnsignedOrBool = true
    · have hts : (!t.signed) = true := hu
      simp only [hu, ↓reduceIte]
      have hxor : (!((jintOps n).iszero num) && xor ((jintOps d).signbit den) ((jintOps n).signbit num)) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        apply hnot_negU
        simp only [jintOps, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h
        refine ⟨hts, h.1, ?_⟩
        rcases h with ⟨_, h2⟩
        by_cases hd_lt : den.val < 0 <;> by_cases hn_lt : num.val < 0 <;> simp_all
      simp only [hxor, Bool.false_eq_true, ↓reduceIte]
      generalize hunum_eq : JuliaLean.base.float.uabs num = unum
      generalize huden_eq : JuliaLean.base.float.uabs den = uden
      have hunum_val : unum.val = (num.val.natAbs : Int) := by rw [← hunum_eq, uabs_val]
      have huden_val : uden.val = (den.val.natAbs : Int) := by rw [← huden_eq, uabs_val]
      have hunum_abs : unum.val.natAbs = num.val.natAbs := by rw [hunum_val, Int.natAbs_natCast]
      have huden_abs : uden.val.natAbs = den.val.natAbs := by rw [huden_val, Int.natAbs_natCast]
      have hdgU := dgBits_spec unum uden
      have hgU_eq : (Nat.gcd unum.val.natAbs uden.val.natAbs : Int) = g := by
        dsimp [g, gNat]; rw [hunum_abs, huden_abs]
      obtain ⟨rUnum, rUden, hdgu_ok, hrUnum_val, hrUden_val, hrUnum_abs, hrUden_abs, hcop,
        hmul_u, hmul_d, _, _, _⟩ := hdgU.2 (by dsimp; rw [hgU_eq]; exact hg0)
      rw [hgU_eq] at hrUnum_val hrUden_val hmul_u hmul_d
      have ha_eq : rUnum.val = a := by
        dsimp [a, r1]
        rw [if_pos hts, hrUnum_val, hunum_val]
        have hnn : 0 ≤ (num.val.natAbs : Int) := Int.natCast_nonneg _
        have hg_nn : 0 ≤ g := Int.natCast_nonneg _
        have hq_nn : 0 ≤ (num.val.natAbs : Int).tdiv g := Int.tdiv_nonneg hnn hg_nn
        rw [← Int.natAbs_of_nonneg hq_nn, Int.natAbs_tdiv, Int.natAbs_natCast,
          Int.natAbs_tdiv, Int.natAbs_natCast]
      have hb_eq : rUden.val = b := by
        dsimp [b, r2]
        rw [if_pos hts, hrUden_val, huden_val]
        have hnn : 0 ≤ (den.val.natAbs : Int) := Int.natCast_nonneg _
        have hg_nn : 0 ≤ g := Int.natCast_nonneg _
        have hq_nn : 0 ≤ (den.val.natAbs : Int).tdiv g := Int.tdiv_nonneg hnn hg_nn
        rw [← Int.natAbs_of_nonneg hq_nn, Int.natAbs_tdiv, Int.natAbs_natCast,
          Int.natAbs_tdiv, Int.natAbs_natCast]
      have hb_nn : 0 ≤ b := by
        dsimp [b]; rw [if_pos hts]; exact Int.natCast_nonneg _
      have hnorm_true : normalized := fun hlt => absurd hlt (by omega)
      rw [hdgu_ok]; dsimp only [Bind.bind, Except.bind, Functor.map, Except.map]
      rw [ha_eq, hb_eq, convert_of_fits hfit_a, convert_of_fits hfit_b]
      dsimp only [unsafeRationalTypeSource_id]
      refine ⟨fun _ => ?_, fun h => absurd hnorm_true h⟩
      let q : Rat t := ⟨⟨a, hfit_a⟩, ⟨b, hfit_b⟩⟩
      have hq_norm : Normalized q := by
        refine ⟨hb_nn, ?_⟩
        change Nat.gcd a.natAbs b.natAbs = 1
        rw [← ha_eq, ← hb_eq]
        exact hcop
      have hsame_sign : num.val = 0 ∨ ((num.val < 0) = (den.val < 0)) := by
        by_cases hnz : num.val = 0
        · exact Or.inl hnz
        · right
          exact Decidable.byContradiction fun hne => hnot_negU ⟨hts, hnz, hne⟩
      have hcross : a * den.val = num.val * b := by
        have ha_abs : a = (r1.natAbs : Int) := by dsimp [a]; rw [if_pos hts]
        have hb_abs : b = (r2.natAbs : Int) := by dsimp [b]; rw [if_pos hts]
        have hdvd_n : gNat ∣ num.val.natAbs := Nat.gcd_dvd_left num.val.natAbs den.val.natAbs
        have hdvd_d : gNat ∣ den.val.natAbs := Nat.gcd_dvd_right num.val.natAbs den.val.natAbs
        have hr1_mul : r1 * g = num.val := tdiv_mul_cancel_of_dvd num.val gNat hdvd_n
        have hr2_mul : r2 * g = den.val := tdiv_mul_cancel_of_dvd den.val gNat hdvd_d
        have hr1_sign : intSign r1 = intSign num.val :=
          intSign_tdiv_pos num.val gNat (Decidable.byContradiction fun h => hg0 (by dsimp [g]; omega)) hdvd_n
        have hr2_sign : intSign r2 = intSign den.val :=
          intSign_tdiv_pos den.val gNat (Decidable.byContradiction fun h => hg0 (by dsimp [g]; omega)) hdvd_d
        have hab_r : a * r2 = r1 * b := by
          rw [ha_abs, hb_abs]
          rcases hsame_sign with hnz | hss
          · have hr10 : r1 = 0 := by dsimp [r1]; rw [hnz, Int.zero_tdiv]
            simp [hr10]
          · by_cases hn_lt : num.val < 0
            · have hd_lt : den.val < 0 := by rw [← hss]; exact hn_lt
              have hr1_le : r1 ≤ 0 := by
                by_cases hr1_pos : 0 < r1
                · have : intSign r1 = 1 := by unfold intSign; simp [hr1_pos, show ¬ r1 < 0 by omega]
                  have : intSign num.val = -1 := by unfold intSign; simp [hn_lt]
                  omega
                · omega
              have hr2_le : r2 ≤ 0 := by
                by_cases hr2_pos : 0 < r2
                · have : intSign r2 = 1 := by unfold intSign; simp [hr2_pos, show ¬ r2 < 0 by omega]
                  have : intSign den.val = -1 := by unfold intSign; simp [hd_lt]
                  omega
                · omega
              rw [Int.ofNat_natAbs_of_nonpos hr1_le, Int.ofNat_natAbs_of_nonpos hr2_le,
                Int.neg_mul, Int.mul_neg]
            · have hd_ge : 0 ≤ den.val := by
                by_cases hd_lt : den.val < 0
                · rw [← hss] at hd_lt; exact absurd hd_lt hn_lt
                · omega
              have hg_nn : 0 ≤ g := Int.natCast_nonneg _
              have hr1_ge : 0 ≤ r1 := Int.tdiv_nonneg (by omega) hg_nn
              have hr2_ge : 0 ≤ r2 := Int.tdiv_nonneg hd_ge hg_nn
              rw [Int.natAbs_of_nonneg hr1_ge, Int.natAbs_of_nonneg hr2_ge]
        calc a * den.val = a * (r2 * g) := by rw [hr2_mul]
          _ = (a * r2) * g := by rw [← Int.mul_assoc]
          _ = (r1 * b) * g := by rw [hab_r]
          _ = (r1 * g) * b := by rw [Int.mul_right_comm r1 b g]
          _ = num.val * b := by rw [hr1_mul]
      refine ⟨q, rfl, hq_norm, by simp [q, show ¬ b < 0 by omega],
        by simp [q, show ¬ b < 0 by omega], hcross, fun hden_nz => ?_, fun hden0 => ?_⟩
      · change 0 < b
        have hr2_nz : r2 ≠ 0 := by
          intro hr20
          have hdvd_d : gNat ∣ den.val.natAbs := Nat.gcd_dvd_right num.val.natAbs den.val.natAbs
          have hr2_mul : r2 * g = den.val := tdiv_mul_cancel_of_dvd den.val gNat hdvd_d
          rw [hr20, Int.zero_mul] at hr2_mul
          exact hden_nz hr2_mul.symm
        dsimp [b]
        rw [if_pos hts]
        exact Int.natCast_pos.mpr (Int.natAbs_pos.mpr hr2_nz)
      · have hr20 : r2 = 0 := by dsimp [r2]; rw [hden0, Int.zero_tdiv]
        have hb0 : b = 0 := by dsimp [b]; rw [if_pos hts, hr20]; rfl
        refine ⟨hb0, ?_⟩
        change intSign a = intSign num.val
        have hnum_pos : 0 < num.val := by
          have hnum_nz : num.val ≠ 0 := by
            intro hn0
            apply hg0
            dsimp [g, gNat]; rw [hn0, hden0]; rfl
          have hnot_neg : ¬ num.val < 0 := fun hn_lt =>
            hnot_negU ⟨hts, hnum_nz, by simp [hn_lt, hden0]⟩
          omega
        have hr1_pos : 0 < r1 := by
          have hdvd_n : gNat ∣ num.val.natAbs := Nat.gcd_dvd_left num.val.natAbs den.val.natAbs
          have hr1_sign := intSign_tdiv_pos num.val gNat
            (Decidable.byContradiction fun h => hg0 (by dsimp [g]; omega)) hdvd_n
          unfold intSign at hr1_sign
          split at hr1_sign <;> split at hr1_sign <;> omega
        have ha_pos : 0 < a := by dsimp [a]; rw [if_pos hts]; omega
        unfold intSign
        simp [ha_pos, hnum_pos, show ¬ a < 0 by omega, show ¬ num.val < 0 by omega]
    · have hts_false : (!t.signed) = false := Bool.eq_false_iff.mpr hu
      simp only [hu, Bool.false_eq_true, ↓reduceIte]
      have hdgS := dgBits_spec num den
      obtain ⟨rNum, rDen, hdgs_ok, hrNum_val, hrDen_val, _, _, hcop,
        hmul_n, hmul_d, hcross, hsign_n, _⟩ := hdgS.2 hg0
      have ha_eq : a = rNum.val := by dsimp [a, r1]; rw [if_neg (by simp [hts_false]), hrNum_val]
      have hb_eq : b = rDen.val := by dsimp [b, r2]; rw [if_neg (by simp [hts_false]), hrDen_val]
      have hconv_a : JInt.convert (t.name) t rNum.val = .ok ⟨a, hfit_a⟩ := by
        rw [← ha_eq]; exact convert_of_fits hfit_a
      have hconv_b : JInt.convert (t.name) t rDen.val = .ok ⟨b, hfit_b⟩ := by
        rw [← hb_eq]; exact convert_of_fits hfit_b
      simp only [hdgs_ok, Bind.bind, Except.bind, hconv_a, hconv_b]
      have hcd := checkedDenBits_spec (jintOps t) rfl rfl ⟨a, hfit_a⟩ ⟨b, hfit_b⟩
      by_cases hb_lt : b < 0
      · refine ⟨fun hnorm => ?_, fun hnot_norm => ?_⟩
        · obtain ⟨hfit_na, hfit_nb⟩ := hnorm hb_lt
          obtain ⟨q, hq_ok, hq_den_pos, hq_num, hq_den⟩ := hcd.2.1 hb_lt hfit_nb hfit_na
          dsimp only at hq_num hq_den
          refine ⟨q, hq_ok, ?_, by simp [hb_lt, hq_num], by simp [hb_lt, hq_den], ?_,
            fun _ => hq_den_pos, fun hden0 => ?_⟩
          · refine ⟨by omega, ?_⟩
            have h1 : q.num.val.natAbs = rNum.val.natAbs := by rw [hq_num, ha_eq, Int.natAbs_neg]
            have h2 : q.den.val.natAbs = rDen.val.natAbs := by rw [hq_den, hb_eq, Int.natAbs_neg]
            rw [h1, h2]
            exact hcop
          · rw [hq_num, hq_den, ha_eq, hb_eq]
            calc (-rNum.val) * den.val = -(rNum.val * den.val) := by rw [Int.neg_mul]
              _ = -(num.val * rDen.val) := by rw [hcross]
              _ = num.val * (-rDen.val) := by rw [Int.mul_neg]
          · have hb0 : b = 0 := by rw [hb_eq, hrDen_val, hden0, Int.zero_tdiv]
            omega
        · apply hcd.2.2 hb_lt
          by_cases hna : t.min ≤ -a ∧ -a ≤ t.max
          · exact Or.inl (fun hnb => hnot_norm fun _ => ⟨hna, hnb⟩)
          · exact Or.inr hna
      · have hb_nn : 0 ≤ b := by omega
        have hnorm_true : normalized := fun hlt => absurd hlt hb_lt
        have hq_ok := hcd.1 hb_nn
        refine ⟨fun _ => ?_, fun h => absurd hnorm_true h⟩
        let q : Rat t := ⟨⟨a, hfit_a⟩, ⟨b, hfit_b⟩⟩
        have hq_norm : Normalized q := by
          refine ⟨hb_nn, ?_⟩
          change Nat.gcd a.natAbs b.natAbs = 1
          rw [ha_eq, hb_eq]
          exact hcop
        refine ⟨q, hq_ok, hq_norm, by simp [q, hb_lt], by simp [q, hb_lt], ?_,
          fun hden_nz => ?_, fun hden0 => ?_⟩
        · change a * den.val = num.val * b
          rw [ha_eq, hb_eq]
          exact hcross
        · change 0 < b
          have hrDen_nz : rDen.val ≠ 0 := by
            intro hr0
            rw [hr0, Int.zero_mul] at hmul_d
            exact hden_nz hmul_d.symm
          omega
        · have hb0 : b = 0 := by rw [hb_eq, hrDen_val, hden0, Int.zero_tdiv]
          refine ⟨hb0, ?_⟩
          change intSign a = intSign num.val
          rw [ha_eq]
          exact hsign_n

end DivGcdCtorLemmas

end JuliaLean.Proofs.base.rational
