import JuliaLean.Reasonable
import JuliaLean.Core
import JuliaLean.Registry.Types
import JuliaLean.base.floatfuncs
import JuliaLean.Proofs.base.floatfuncs.Refuted
import JuliaLean.Proofs.base.floatfuncs.Props
import JuliaLean.Proofs.base.float.Next
import JuliaLean.Proofs.base.floatfuncs.Misc
import JuliaLean.Proofs.base.float.Trunc
import JuliaLean.Proofs.base.floatfuncs.Round
import JuliaLean.Proofs.base.float.RoundInt

/-!
`base/floatfuncs.jl`, `base/rounding.jl` and the float methods of `base/div.jl`
(master `bbfa0ce4150`): `round` with every `RoundingMode`, `digits`/`sigdigits`,
rounding to integer and floating-point types, `isapprox`, `nextfloat`/`prevfloat`,
`isinteger`, `maxintfloat`.

* `Round`: `round(x, r)` for the seven modes, `_round_digits`, `hidigit`,
  `round(Float32, x)`.
* `Isapprox`: Float64 and Int64 `isapprox`.
* `Refuted`: failing properties with their counterexamples.
* `Props`: statements proven in `ProofNext`, `ProofMisc`, `ProofTrunc`, `ProofRound`,
  `ProofRoundInt`.
-/

namespace JuliaLean.FloatFuncs

open JuliaLean.Registry

/-- `round(T, x, r)` for integer `T` and every mode other than RoundToZero. -/
theorem roundIntExact_proven : RoundIntExact := roundIntExact_of roundModesExact_proven

open JuliaLean JuliaLean.Float JuliaLean.MathFuncs JuliaLean.Reasonable



def FloorSigdigitsNonzeroReasonable : Prop :=
  ∀ x v : F64, ReasonableF64 x →
    F64.le F64.one x = true → F64.lt x (F64.ofInt (10^22)) = true →
    roundSigdigits powFI powFF log10 x .Down (JInt.wrap .i64 1) = .ok v →
    F64.iszero v = false

theorem FloorSigdigitsNonzeroReasonable_weaken :
    FloorSigdigitsNonzero → FloorSigdigitsNonzeroReasonable := by
  intro h x v _
  apply h x v

theorem FloorSigdigitsNonzeroReasonable_refuted :
    ¬ FloorSigdigitsNonzeroReasonable := by
  intro h
  have bad := h (F64.ofBits 0x408f3fffffffffff) (F64.zero false)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert bad
  decide

def CeilDigitsAboveReasonable : Prop :=
  ∀ (x v : F64) (k : Nat), ReasonableF64 x → ReasonableInt (k : Int) →
    1 ≤ k → k ≤ 22 → F64.isfinite x = true →
    F64.lt (F64.zero false) x = true →
    roundDigitsKw powFI powFF x .Up (JInt.wrap .i64 (-(k : Int))) = .ok v →
    F64.le (powFI (F64.ofInt 10) k) v = true

theorem CeilDigitsAboveReasonable_weaken :
    CeilDigitsAbove → CeilDigitsAboveReasonable := by
  intro h x v k _ _
  apply h x v k

section CeilDigitsAboveReasonableProof

private theorem pow10_spec_all :
    ∀ k : Fin 22,
      let n := k.val + 1
      let s := powFI (F64.ofInt 10) (n : Int)
      F64.isfinite s = true ∧ F64.signbit s = false ∧ F64.iszero s = false ∧
      F64.isnan s = false ∧ F64.isinf s = false ∧
      (F64.toRat s).1 = ((10 ^ n : Nat) : Int) * ((F64.toRat s).2 : Int) ∧
      0 < (F64.toRat s).2 := by
  decide +kernel

private theorem pow10_spec (k : Nat) (h1 : 1 ≤ k) (h22 : k ≤ 22) :
    let s := powFI (F64.ofInt 10) (k : Int)
    F64.isfinite s = true ∧ F64.signbit s = false ∧ F64.iszero s = false ∧
    F64.isnan s = false ∧ F64.isinf s = false ∧
    (F64.toRat s).1 = ((10 ^ k : Nat) : Int) * ((F64.toRat s).2 : Int) ∧
    0 < (F64.toRat s).2 := by
  have h := pow10_spec_all ⟨k - 1, by omega⟩
  have hk : k - 1 + 1 = k := by omega
  simpa only [hk] using h

private theorem floorLog2Rat_spec (n d : Nat) (hn : 0 < n) (hd : 0 < d) :
    let fl := F64.floorLog2Rat n d
    (fl ≥ 0 → d * 2 ^ fl.toNat ≤ n ∧ n < d * 2 ^ (fl.toNat + 1)) ∧
    (fl < 0 → d ≤ n * 2 ^ (-fl).toNat ∧ n * 2 ^ (-fl).toNat < 2 * d) := by
  have hn1 : 2 ^ n.log2 ≤ n := Nat.log2_self_le (Nat.ne_of_gt hn)
  have hn2 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have hd1 : 2 ^ d.log2 ≤ d := Nat.log2_self_le (Nat.ne_of_gt hd)
  have hd2 : d < 2 ^ (d.log2 + 1) := Nat.lt_log2_self
  unfold F64.floorLog2Rat
  dsimp only
  let e : Int := (n.log2 : Int) - (d.log2 : Int)
  change (let fl := if (if e ≥ 0 then n < d * 2 ^ e.toNat else n * 2 ^ (-e).toNat < d) then e - 1 else e
    (fl ≥ 0 → d * 2 ^ fl.toNat ≤ n ∧ n < d * 2 ^ (fl.toNat + 1)) ∧
    (fl < 0 → d ≤ n * 2 ^ (-fl).toNat ∧ n * 2 ^ (-fl).toNat < 2 * d))
  dsimp only
  by_cases he : e ≥ 0
  · simp only [he, ite_true]
    have hle : d.log2 ≤ n.log2 := by omega
    have hj : d.log2 + e.toNat = n.log2 := by omega
    by_cases hbel : n < d * 2 ^ e.toNat
    · simp only [hbel, ite_true]
      by_cases hj0 : e.toNat = 0
      · have hem : e - 1 = -1 := by omega
        rw [hem]
        refine ⟨fun h => by omega, fun _ => ?_⟩
        have hnd : n.log2 = d.log2 := by omega
        have h1 : n < d := by simpa [hj0] using hbel
        have h2 : d < 2 * n := by
          have : 2 ^ (d.log2 + 1) = 2 * 2 ^ n.log2 := by rw [hnd, Nat.pow_succ, Nat.mul_comm]
          omega
        have h11 : 2 ^ (- (-1 : Int)).toNat = 2 := by decide
        rw [h11]
        exact ⟨by omega, by omega⟩
      · have hge : e - 1 ≥ 0 := by omega
        refine ⟨fun _ => ?_, fun h => by omega⟩
        have hto : (e - 1).toNat = e.toNat - 1 := by omega
        have hto1 : (e - 1).toNat + 1 = e.toNat := by omega
        rw [hto1]
        refine ⟨?_, hbel⟩
        have hmul : d * 2 ^ (e - 1).toNat < 2 ^ (d.log2 + 1) * 2 ^ (e.toNat - 1) := by
          rw [hto]
          exact Nat.mul_lt_mul_of_pos_right hd2 (Nat.two_pow_pos _)
        have hpow : 2 ^ (d.log2 + 1) * 2 ^ (e.toNat - 1) = 2 ^ n.log2 := by
          rw [← Nat.pow_add, show d.log2 + 1 + (e.toNat - 1) = n.log2 by omega]
        omega
    · simp only [hbel, ite_false]
      refine ⟨fun _ => ⟨by omega, ?_⟩, fun h => by omega⟩
      have hpow : 2 ^ (n.log2 + 1) = 2 ^ d.log2 * 2 ^ (e.toNat + 1) := by
        rw [← Nat.pow_add, show d.log2 + (e.toNat + 1) = n.log2 + 1 by omega]
      have hmul : 2 ^ d.log2 * 2 ^ (e.toNat + 1) ≤ d * 2 ^ (e.toNat + 1) :=
        Nat.mul_le_mul_right _ hd1
      omega
  · simp only [he, ite_false]
    have hlt : n.log2 < d.log2 := by omega
    have hj : n.log2 + (-e).toNat = d.log2 := by omega
    by_cases hbel : n * 2 ^ (-e).toNat < d
    · simp only [hbel, ite_true]
      refine ⟨fun h => by omega, fun _ => ?_⟩
      have hto : (-(e - 1)).toNat = (-e).toNat + 1 := by omega
      rw [hto, Nat.pow_succ, ← Nat.mul_assoc]
      have hlo : d < 2 ^ (d.log2 + 1) := hd2
      have hpow : 2 ^ (d.log2 + 1) = 2 ^ n.log2 * 2 ^ (-e).toNat * 2 := by
        rw [← Nat.pow_add, hj, Nat.pow_succ]
      have hmul : 2 ^ n.log2 * 2 ^ (-e).toNat * 2 ≤ n * 2 ^ (-e).toNat * 2 := by
        have := Nat.mul_le_mul_right (2 ^ ((-e).toNat + 1)) hn1
        simpa only [Nat.pow_succ, ← Nat.mul_assoc] using this
      omega
    · simp only [hbel, ite_false]
      refine ⟨fun h => by omega, fun _ => ⟨by omega, ?_⟩⟩
      have hmul : n * 2 ^ (-e).toNat < 2 ^ (n.log2 + 1) * 2 ^ (-e).toNat :=
        Nat.mul_lt_mul_of_pos_right hn2 (Nat.two_pow_pos _)
      have hpow : 2 ^ (n.log2 + 1) * 2 ^ (-e).toNat = 2 * 2 ^ d.log2 := by
        rw [← Nat.pow_add, show n.log2 + 1 + (-e).toNat = d.log2 + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      omega

private theorem floorLog2Rat_ge_of_le (n d : Nat) (hn : 0 < n) (hd : 0 < d)
    (b : Nat) (hlo : d ≤ n * 2 ^ b) : -(b : Int) ≤ F64.floorLog2Rat n d := by
  by_cases h : -(b : Int) ≤ F64.floorLog2Rat n d
  · exact h
  · exfalso
    have hneg : F64.floorLog2Rat n d < 0 := by omega
    have hspec := (floorLog2Rat_spec n d hn hd).2 hneg
    have hge : b + 1 ≤ (-F64.floorLog2Rat n d).toNat := by omega
    have hpow : 2 ^ (b + 1) ≤ 2 ^ (-F64.floorLog2Rat n d).toNat :=
      Nat.pow_le_pow_right (by decide) hge
    have hmul : n * 2 ^ (b + 1) ≤ n * 2 ^ (-F64.floorLog2Rat n d).toNat :=
      Nat.mul_le_mul_left n hpow
    rw [Nat.pow_succ, ← Nat.mul_assoc] at hmul
    omega

private theorem floorLog2Rat_lt_of_lt (n d : Nat) (hn : 0 < n) (hd : 0 < d)
    (b : Nat) (hhi : n < d * 2 ^ b) : F64.floorLog2Rat n d < (b : Int) := by
  by_cases h : F64.floorLog2Rat n d < (b : Int)
  · exact h
  · exfalso
    have hnn : F64.floorLog2Rat n d ≥ 0 := by omega
    have hspec := (floorLog2Rat_spec n d hn hd).1 hnn
    have hb : b ≤ (F64.floorLog2Rat n d).toNat := by omega
    have hpow : 2 ^ b ≤ 2 ^ (F64.floorLog2Rat n d).toNat :=
      Nat.pow_le_pow_right (by decide) hb
    have hmul : d * 2 ^ b ≤ d * 2 ^ (F64.floorLog2Rat n d).toNat :=
      Nat.mul_le_mul_left d hpow
    omega

private theorem floorLog2Rat_mono (n₁ d₁ n₂ d₂ : Nat)
    (hn₁ : 0 < n₁) (hd₁ : 0 < d₁) (hn₂ : 0 < n₂) (hd₂ : 0 < d₂)
    (hle : n₁ * d₂ ≤ n₂ * d₁) :
    F64.floorLog2Rat n₁ d₁ ≤ F64.floorLog2Rat n₂ d₂ := by
  by_cases hle' : F64.floorLog2Rat n₁ d₁ ≤ F64.floorLog2Rat n₂ d₂
  · exact hle'
  · exfalso
    let e₁ := F64.floorLog2Rat n₁ d₁
    let e₂ := F64.floorLog2Rat n₂ d₂
    have hgt : ¬ (e₁ ≤ e₂) := hle'
    have hs₁ : (e₁ ≥ 0 → d₁ * 2 ^ e₁.toNat ≤ n₁ ∧ n₁ < d₁ * 2 ^ (e₁.toNat + 1)) ∧
        (e₁ < 0 → d₁ ≤ n₁ * 2 ^ (-e₁).toNat ∧ n₁ * 2 ^ (-e₁).toNat < 2 * d₁) :=
      floorLog2Rat_spec n₁ d₁ hn₁ hd₁
    have hs₂ : (e₂ ≥ 0 → d₂ * 2 ^ e₂.toNat ≤ n₂ ∧ n₂ < d₂ * 2 ^ (e₂.toNat + 1)) ∧
        (e₂ < 0 → d₂ ≤ n₂ * 2 ^ (-e₂).toNat ∧ n₂ * 2 ^ (-e₂).toNat < 2 * d₂) :=
      floorLog2Rat_spec n₂ d₂ hn₂ hd₂
    by_cases h2 : e₂ ≥ 0
    · have h1 : e₁ ≥ 0 := by omega
      have hlow := (hs₁.1 h1).1
      have hupp := (hs₂.1 h2).2
      have hpow : 2 ^ (e₂.toNat + 1) ≤ 2 ^ e₁.toNat :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h1' : n₂ * d₁ < d₂ * 2 ^ (e₂.toNat + 1) * d₁ :=
        Nat.mul_lt_mul_of_pos_right hupp hd₁
      have h2' : d₂ * 2 ^ (e₂.toNat + 1) * d₁ ≤ d₂ * 2 ^ e₁.toNat * d₁ :=
        Nat.mul_le_mul_right d₁ (Nat.mul_le_mul_left d₂ hpow)
      have h3' : d₂ * 2 ^ e₁.toNat * d₁ = d₁ * 2 ^ e₁.toNat * d₂ := by
        simp only [Nat.mul_comm, Nat.mul_left_comm]
      have h4' : d₁ * 2 ^ e₁.toNat * d₂ ≤ n₁ * d₂ := Nat.mul_le_mul_right d₂ hlow
      omega
    · by_cases h1 : e₁ ≥ 0
      · have hlow := (hs₁.1 h1).1
        have hupp := (hs₂.2 (by omega)).2
        have hpow1 : 1 ≤ 2 ^ e₁.toNat := Nat.two_pow_pos _
        have hpow2 : 2 ≤ 2 ^ (-e₂).toNat := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ (-e₂).toNat by omega)
          simpa using this
        have h1' : d₁ ≤ n₁ := by
          have := Nat.mul_le_mul_left d₁ hpow1
          omega
        have h2' : n₂ * 2 ≤ n₂ * 2 ^ (-e₂).toNat := Nat.mul_le_mul_left n₂ hpow2
        have h3' : n₂ < d₂ := by omega
        have h4' : n₂ * d₁ < d₂ * d₁ := Nat.mul_lt_mul_of_pos_right h3' hd₁
        have h5' : d₂ * d₁ ≤ d₂ * n₁ := Nat.mul_le_mul_left d₂ h1'
        rw [Nat.mul_comm d₂ n₁] at h5'
        omega
      · have hlow := (hs₁.2 (by omega)).1
        have hupp := (hs₂.2 (by omega)).2
        have hpow : 2 ^ ((-e₁).toNat + 1) ≤ 2 ^ (-e₂).toNat :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have h1' : 2 * (n₂ * 2 ^ (-e₁).toNat) ≤ n₂ * 2 ^ (-e₂).toNat := by
          have := Nat.mul_le_mul_left n₂ hpow
          rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (n₂ * 2 ^ (-e₁).toNat) 2] at this
          exact this
        have h2' : n₂ * 2 ^ (-e₁).toNat < d₂ := by omega
        have h3' : n₂ * 2 ^ (-e₁).toNat * d₁ < d₂ * d₁ :=
          Nat.mul_lt_mul_of_pos_right h2' hd₁
        have h4' : d₂ * d₁ ≤ d₂ * (n₁ * 2 ^ (-e₁).toNat) :=
          Nat.mul_le_mul_left d₂ hlow
        have h5' : n₂ * 2 ^ (-e₁).toNat * d₁ = (n₂ * d₁) * 2 ^ (-e₁).toNat := by
          rw [Nat.mul_right_comm]
        have h6' : d₂ * (n₁ * 2 ^ (-e₁).toNat) = (n₁ * d₂) * 2 ^ (-e₁).toNat := by
          rw [← Nat.mul_assoc, Nat.mul_comm d₂ n₁]
        rw [h5'] at h3'
        rw [h6'] at h4'
        have h7' : (n₂ * d₁) * 2 ^ (-e₁).toNat < (n₁ * d₂) * 2 ^ (-e₁).toNat := by omega
        have h8' := Nat.lt_of_mul_lt_mul_right h7'
        omega

private theorem scaled_bounds (n d : Nat) (hn : 0 < n) (hd : 0 < d)
    (he : -1022 ≤ F64.floorLog2Rat n d) :
    let e := F64.floorLog2Rat n d
    let k := e - 52
    let sc := if k ≥ 0 then (n, d * 2 ^ k.toNat) else (n * 2 ^ (-k).toNat, d)
    0 < sc.2 ∧ sc.2 * 2 ^ 52 ≤ sc.1 ∧ sc.1 < sc.2 * 2 ^ 53 := by
  let e := F64.floorLog2Rat n d
  let k := e - 52
  change (let sc := if k ≥ 0 then (n, d * 2 ^ k.toNat) else (n * 2 ^ (-k).toNat, d)
    0 < sc.2 ∧ sc.2 * 2 ^ 52 ≤ sc.1 ∧ sc.1 < sc.2 * 2 ^ 53)
  dsimp only
  have hspec : (e ≥ 0 → d * 2 ^ e.toNat ≤ n ∧ n < d * 2 ^ (e.toNat + 1)) ∧
      (e < 0 → d ≤ n * 2 ^ (-e).toNat ∧ n * 2 ^ (-e).toNat < 2 * d) :=
    floorLog2Rat_spec n d hn hd
  by_cases hk : k ≥ 0
  · simp only [hk, ite_true]
    have hnn : e ≥ 0 := by omega
    obtain ⟨hlo, hhi⟩ := hspec.1 hnn
    refine ⟨Nat.mul_pos hd (Nat.two_pow_pos _), ?_, ?_⟩
    · rw [Nat.mul_assoc, ← Nat.pow_add, show k.toNat + 52 = e.toNat by omega]
      exact hlo
    · rw [Nat.mul_assoc, ← Nat.pow_add, show k.toNat + 53 = e.toNat + 1 by omega]
      exact hhi
  · simp only [hk, ite_false]
    refine ⟨hd, ?_, ?_⟩
    · by_cases hnn : e ≥ 0
      · obtain ⟨hlo, _⟩ := hspec.1 hnn
        have hmul := Nat.mul_le_mul_right (2 ^ (-k).toNat) hlo
        rw [Nat.mul_assoc, ← Nat.pow_add, show e.toNat + (-k).toNat = 52 by omega] at hmul
        exact hmul
      · obtain ⟨hlo, _⟩ := hspec.2 (by omega)
        have hmul := Nat.mul_le_mul_right (2 ^ 52) hlo
        rw [Nat.mul_assoc, ← Nat.pow_add, show (-e).toNat + 52 = (-k).toNat by omega] at hmul
        exact hmul
    · by_cases hnn : e ≥ 0
      · obtain ⟨_, hhi⟩ := hspec.1 hnn
        have hmul := Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos (-k).toNat)
        rw [Nat.mul_assoc, ← Nat.pow_add, show e.toNat + 1 + (-k).toNat = 53 by omega] at hmul
        exact hmul
      · obtain ⟨_, hhi⟩ := hspec.2 (by omega)
        have hmul := Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos 52)
        rw [Nat.mul_assoc, ← Nat.pow_add, show (-e).toNat + 52 = (-k).toNat by omega] at hmul
        have hrhs : 2 * d * 2 ^ 52 = d * 2 ^ 53 := by
          rw [Nat.mul_comm 2 d, Nat.mul_assoc, ← Nat.pow_succ']
        rw [hrhs] at hmul
        exact hmul

private theorem roundQuotient_range (a b : Nat) (hb : 0 < b)
    (hlo : b * 2 ^ 52 ≤ a) (hhi : a < b * 2 ^ 53) :
    2 ^ 52 ≤ F64.roundQuotient a b ∧ F64.roundQuotient a b ≤ 2 ^ 53 := by
  have hq1 : 2 ^ 52 ≤ a / b := (Nat.le_div_iff_mul_le hb).mpr (by rw [Nat.mul_comm]; exact hlo)
  have hq2 : a / b < 2 ^ 53 := (Nat.div_lt_iff_lt_mul hb).mpr (by rw [Nat.mul_comm]; exact hhi)
  unfold F64.roundQuotient
  dsimp only
  split <;> omega

private theorem packRounded_normal_props (q : Nat) (e : Int)
    (he : -1022 ≤ e) (hq1 : 2 ^ 52 ≤ q) (hq2 : q ≤ 2 ^ 53)
    (hfin : F64.isfinite (F64.packRounded false q (e - 52)) = true) :
    F64.toBits (F64.packRounded false q (e - 52)) = (e + 1022).toNat * 2 ^ 52 + q ∧
    F64.signbit (F64.packRounded false q (e - 52)) = false ∧
    F64.isnan (F64.packRounded false q (e - 52)) = false ∧
    F64.iszero (F64.packRounded false q (e - 52)) = false := by
  have hqne : (q == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  unfold F64.packRounded at hfin ⊢
  simp only [hqne, Bool.false_eq_true, ite_false] at hfin ⊢
  by_cases hcarry : q ≥ 2 ^ 53
  · have hqeq : q = 2 ^ 53 := by omega
    simp only [hcarry, ite_true] at hfin ⊢
    by_cases hovf : e - 52 + 1 + 1075 ≥ 2047
    · simp only [hovf, ite_true] at hfin
      have : F64.isfinite (F64.inf false) = false := by decide
      rw [this] at hfin
      cases hfin
    · simp only [hovf, ite_false] at hfin ⊢
      have hm : ¬ (q / 2 < 2 ^ 52) := by omega
      simp only [hm, ite_false, Nat.zero_add] at hfin ⊢
      have hmag : (e - 52 + 1 + 1075).toNat * 2 ^ 52 + (q / 2 - 2 ^ 52) =
          (e + 1022).toNat * 2 ^ 52 + q := by
        have h1 : (e - 52 + 1 + 1075).toNat = (e + 1022).toNat + 2 := by omega
        rw [h1, hqeq]
        omega
      have hlt63 : (e + 1022).toNat * 2 ^ 52 + q < 2 ^ 63 := by omega
      have htb : F64.toBits (F64.ofBits ((e - 52 + 1 + 1075).toNat * 2 ^ 52 + (q / 2 - 2 ^ 52))) =
          (e + 1022).toNat * 2 ^ 52 + q := by
        rw [hmag]
        simp only [F64.toBits, F64.ofBits, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨htb, ?_, ?_, ?_⟩
      · simp only [F64.signbit, htb, decide_eq_false_iff_not]; omega
      · simp only [F64.isnan, F64.exponentField, htb, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        left; omega
      · simp only [F64.iszero, F64.abs, htb, beq_eq_false_iff_ne]
        rw [Nat.mod_eq_of_lt hlt63]
        simp only [F64.toBits, F64.ofBits, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
  · simp only [hcarry, ite_false] at hfin ⊢
    by_cases hovf : e - 52 + 1075 ≥ 2047
    · simp only [hovf, ite_true] at hfin
      have : F64.isfinite (F64.inf false) = false := by decide
      rw [this] at hfin
      cases hfin
    · simp only [hovf, ite_false] at hfin ⊢
      have hm : ¬ (q < 2 ^ 52) := by omega
      simp only [hm, ite_false, Nat.zero_add] at hfin ⊢
      have hmag : (e - 52 + 1075).toNat * 2 ^ 52 + (q - 2 ^ 52) =
          (e + 1022).toNat * 2 ^ 52 + q := by
        have h1 : (e - 52 + 1075).toNat = (e + 1022).toNat + 1 := by omega
        rw [h1]
        omega
      have hlt63 : (e + 1022).toNat * 2 ^ 52 + q < 2 ^ 63 := by omega
      have htb : F64.toBits (F64.ofBits ((e - 52 + 1075).toNat * 2 ^ 52 + (q - 2 ^ 52))) =
          (e + 1022).toNat * 2 ^ 52 + q := by
        rw [hmag]
        simp only [F64.toBits, F64.ofBits, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨htb, ?_, ?_, ?_⟩
      · simp only [F64.signbit, htb, decide_eq_false_iff_not]; omega
      · simp only [F64.isnan, F64.exponentField, htb, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        left; omega
      · simp only [F64.iszero, F64.abs, htb, beq_eq_false_iff_ne]
        rw [Nat.mod_eq_of_lt hlt63]
        simp only [F64.toBits, F64.ofBits, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega

private theorem roundRat_pos_normal_unfold (n d : Nat) (hn : 0 < n) (hd : 0 < d)
    (he : -1022 ≤ F64.floorLog2Rat n d)
    (hfin : F64.isfinite (F64.roundRat (n : Int) d false) = true) :
    F64.floorLog2Rat n d < 1024 ∧
    F64.roundRat (n : Int) d false =
      let e := F64.floorLog2Rat n d
      let k := e - 52
      let sc := if k ≥ 0 then (n, d * 2 ^ k.toNat) else (n * 2 ^ (-k).toNat, d)
      F64.packRounded false (F64.roundQuotient sc.1 sc.2) k := by
  have hd0 : (d == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  have hn0 : ((n : Int) == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  have hneg : decide ((n : Int) < 0) = false := by simp only [decide_eq_false_iff_not]; omega
  have habs : (n : Int).natAbs = n := Int.natAbs_natCast n
  have hsmall : ¬ (F64.floorLog2Rat n d < -1075) := by omega
  have hmax : max (F64.floorLog2Rat n d - 52) (-1074) = F64.floorLog2Rat n d - 52 := by omega
  unfold F64.roundRat at hfin ⊢
  simp only [hd0, hn0, Bool.false_eq_true, ite_false, hneg, habs] at hfin ⊢
  by_cases hovf : F64.floorLog2Rat n d ≥ 1024
  · simp only [hovf, ite_true] at hfin
    have : F64.isfinite (F64.inf false) = false := by decide
    rw [this] at hfin
    cases hfin
  · simp only [hovf, ite_false, hsmall, hmax]
    exact ⟨by omega, True.intro⟩

private theorem roundQuotient_eq_rq (a b : Nat) :
    F64.roundQuotient a b = JuliaLean.MathFuncs.ProofsBits.rq a b := rfl

private theorem roundRat_normal_le (n₁ d₁ n₂ d₂ : Nat)
    (hn₁ : 0 < n₁) (hd₁ : 0 < d₁) (hn₂ : 0 < n₂) (hd₂ : 0 < d₂)
    (hle : n₁ * d₂ ≤ n₂ * d₁) (he₁ : -1022 ≤ F64.floorLog2Rat n₁ d₁)
    (hfin₁ : F64.isfinite (F64.roundRat (n₁ : Int) d₁ false) = true)
    (hfin₂ : F64.isfinite (F64.roundRat (n₂ : Int) d₂ false) = true) :
    F64.le (F64.roundRat (n₁ : Int) d₁ false) (F64.roundRat (n₂ : Int) d₂ false) = true := by
  let e₁ := F64.floorLog2Rat n₁ d₁
  let e₂ := F64.floorLog2Rat n₂ d₂
  let k₁ := e₁ - 52
  let k₂ := e₂ - 52
  let sc₁ := if k₁ ≥ 0 then (n₁, d₁ * 2 ^ k₁.toNat) else (n₁ * 2 ^ (-k₁).toNat, d₁)
  let sc₂ := if k₂ ≥ 0 then (n₂, d₂ * 2 ^ k₂.toNat) else (n₂ * 2 ^ (-k₂).toNat, d₂)
  have heMono : e₁ ≤ e₂ :=
    floorLog2Rat_mono n₁ d₁ n₂ d₂ hn₁ hd₁ hn₂ hd₂ hle
  have he₂ : -1022 ≤ e₂ := by omega
  obtain ⟨_, hu₁⟩ := roundRat_pos_normal_unfold n₁ d₁ hn₁ hd₁ he₁ hfin₁
  obtain ⟨_, hu₂⟩ := roundRat_pos_normal_unfold n₂ d₂ hn₂ hd₂ he₂ hfin₂
  change F64.roundRat (n₁ : Int) d₁ false = F64.packRounded false (F64.roundQuotient sc₁.1 sc₁.2) k₁ at hu₁
  change F64.roundRat (n₂ : Int) d₂ false = F64.packRounded false (F64.roundQuotient sc₂.1 sc₂.2) k₂ at hu₂
  obtain ⟨hb₁, hlo₁, hhi₁⟩ := scaled_bounds n₁ d₁ hn₁ hd₁ he₁
  obtain ⟨hb₂, hlo₂, hhi₂⟩ := scaled_bounds n₂ d₂ hn₂ hd₂ he₂
  obtain ⟨hq1₁, hq2₁⟩ := roundQuotient_range sc₁.1 sc₁.2 hb₁ hlo₁ hhi₁
  obtain ⟨hq1₂, hq2₂⟩ := roundQuotient_range sc₂.1 sc₂.2 hb₂ hlo₂ hhi₂
  have hp₁ := packRounded_normal_props (F64.roundQuotient sc₁.1 sc₁.2) e₁ he₁ hq1₁ hq2₁
    (by rw [← hu₁]; exact hfin₁)
  have hp₂ := packRounded_normal_props (F64.roundQuotient sc₂.1 sc₂.2) e₂ he₂ hq1₂ hq2₂
    (by rw [← hu₂]; exact hfin₂)
  rw [← hu₁] at hp₁
  rw [← hu₂] at hp₂
  have hbits : F64.toBits (F64.roundRat (n₁ : Int) d₁ false) ≤
      F64.toBits (F64.roundRat (n₂ : Int) d₂ false) := by
    rw [hp₁.1, hp₂.1]
    by_cases heq : e₁ = e₂
    · have hqle : F64.roundQuotient sc₁.1 sc₁.2 ≤ F64.roundQuotient sc₂.1 sc₂.2 := by
        rw [roundQuotient_eq_rq, roundQuotient_eq_rq]
        apply ProofRound.rq_rational_monotone sc₁.1 sc₁.2 sc₂.1 sc₂.2 hb₁ hb₂
        have hk : k₁ = k₂ := by omega
        by_cases hk0 : k₁ ≥ 0
        · have hk0' : k₂ ≥ 0 := by omega
          simp only [sc₁, sc₂, hk0, hk0', ite_true, hk]
          have := Nat.mul_le_mul_right (2 ^ k₂.toNat) hle
          simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using this
        · have hk0' : ¬ k₂ ≥ 0 := by omega
          simp only [sc₁, sc₂, hk0, hk0', ite_false, hk]
          have := Nat.mul_le_mul_right (2 ^ (-k₂).toNat) hle
          simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using this
      rw [heq]
      exact Nat.add_le_add_left hqle _
    · have hlt : (e₁ + 1022).toNat + 1 ≤ (e₂ + 1022).toNat := by omega
      have hmul : ((e₁ + 1022).toNat + 1) * 2 ^ 52 ≤ (e₂ + 1022).toNat * 2 ^ 52 :=
        Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      have h53 : 2 ^ 53 = 2 ^ 52 + 2 ^ 52 := by decide
      calc (e₁ + 1022).toNat * 2 ^ 52 + F64.roundQuotient sc₁.1 sc₁.2
          ≤ (e₁ + 1022).toNat * 2 ^ 52 + 2 ^ 53 := Nat.add_le_add_left hq2₁ _
        _ = ((e₁ + 1022).toNat * 2 ^ 52 + 2 ^ 52) + 2 ^ 52 := by rw [h53, Nat.add_assoc]
        _ ≤ (e₂ + 1022).toNat * 2 ^ 52 + F64.roundQuotient sc₂.1 sc₂.2 :=
          Nat.add_le_add hmul hq1₂
  unfold F64.le F64.lt F64.eq
  simp only [hp₁.2.1, hp₂.2.1, hp₁.2.2.1, hp₂.2.2.1, hp₁.2.2.2, Bool.false_or, Bool.false_and,
    Bool.not_false, Bool.true_and, bne_self_eq_false, Bool.false_eq_true, ite_false]
  by_cases hbe : F64.toBits (F64.roundRat (n₁ : Int) d₁ false) =
      F64.toBits (F64.roundRat (n₂ : Int) d₂ false)
  · simp only [hbe, beq_self_eq_true, Bool.true_or, Bool.or_true]
  · have hltBits : F64.toBits (F64.roundRat (n₁ : Int) d₁ false) <
        F64.toBits (F64.roundRat (n₂ : Int) d₂ false) := Nat.lt_of_le_of_ne hbits hbe
    simp only [hltBits, decide_true, Bool.true_or, Bool.or_true]

private theorem toRat_den_pos (x : F64) (hfin : F64.isfinite x = true) :
    0 < (F64.toRat x).2 := by
  unfold F64.toRat
  simp only [hfin, Bool.not_true, Bool.false_eq_true, ite_false]
  by_cases hp : (if F64.exponentField x == 0 then (-1074 : Int) else (F64.exponentField x : Int) - 1075) ≥ 0
  · simp only [hp, ite_true]; decide
  · simp only [hp, ite_false]; exact Nat.two_pow_pos _

private theorem roundRat_div_pos_finite (N D : Nat) (hN : 0 < N) (hD : 0 < D)
    (hlo : D ≤ N * 2 ^ 584) (hhi : N < D * 2 ^ 511) :
    let q := F64.roundRat (N : Int) D false
    F64.isfinite q = true ∧ F64.signbit q = false ∧
    0 < (F64.toRat q).1 ∧ 0 < (F64.toRat q).2 := by
  dsimp only
  let e := F64.floorLog2Rat N D
  let k := e - 52
  let sc := if k ≥ 0 then (N, D * 2 ^ k.toNat) else (N * 2 ^ (-k).toNat, D)
  have hflLo : -584 ≤ e := floorLog2Rat_ge_of_le N D hN hD 584 hlo
  have hflHi : e < 511 := floorLog2Rat_lt_of_lt N D hN hD 511 hhi
  have hN0 : ((N : Int) == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  have hD0 : (D == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  have hneg : decide ((N : Int) < 0) = false := by simp only [decide_eq_false_iff_not]; omega
  have habs : (N : Int).natAbs = N := Int.natAbs_natCast N
  have hru : F64.roundRat (N : Int) D false =
      F64.packRounded false (F64.roundQuotient sc.1 sc.2) k := by
    unfold F64.roundRat
    simp only [hD0, hN0, Bool.false_eq_true, ite_false, hneg, habs]
    change (if e ≥ 1024 then F64.inf false
      else if e < -1075 then F64.zero false
      else
        let k' := max (e - 52) (-1074)
        let scaled := if k' ≥ 0 then (N, D * 2 ^ k'.toNat) else (N * 2 ^ (-k').toNat, D)
        F64.packRounded false (F64.roundQuotient scaled.1 scaled.2) k') = _
    simp only [show ¬ e ≥ 1024 by omega, show ¬ e < -1075 by omega, ite_false,
      show max (e - 52) (-1074) = k by omega]
    rfl
  obtain ⟨hb, hs1, hs2⟩ := scaled_bounds N D hN hD (by omega)
  obtain ⟨hq1, hq2⟩ := roundQuotient_range sc.1 sc.2 hb hs1 hs2
  have hfin : F64.isfinite (F64.packRounded false (F64.roundQuotient sc.1 sc.2) k) = true := by
    have hqne : (F64.roundQuotient sc.1 sc.2 == 0) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    unfold F64.packRounded
    simp only [hqne, Bool.false_eq_true, ite_false]
    by_cases hc : F64.roundQuotient sc.1 sc.2 ≥ 2 ^ 53
    · have hqeq : F64.roundQuotient sc.1 sc.2 = 2 ^ 53 := by omega
      simp only [hc, ite_true, show ¬ (k + 1 + 1075 ≥ 2047) by omega, ite_false,
        show ¬ (F64.roundQuotient sc.1 sc.2 / 2 < 2 ^ 52) by omega, Nat.zero_add]
      have htb : F64.toBits (F64.ofBits ((k + 1 + 1075).toNat * 2 ^ 52 +
          (F64.roundQuotient sc.1 sc.2 / 2 - 2 ^ 52))) =
          (k + 1 + 1075).toNat * 2 ^ 52 := by
        rw [hqeq]; simp only [F64.toBits, F64.ofBits, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp only [F64.isfinite, F64.exponentField, htb, bne_iff_ne]
      omega
    · simp only [hc, ite_false, show ¬ (k + 1075 ≥ 2047) by omega,
        show ¬ (F64.roundQuotient sc.1 sc.2 < 2 ^ 52) by omega, Nat.zero_add]
      have htb : F64.toBits (F64.ofBits ((k + 1075).toNat * 2 ^ 52 +
          (F64.roundQuotient sc.1 sc.2 - 2 ^ 52))) =
          (k + 1075).toNat * 2 ^ 52 + (F64.roundQuotient sc.1 sc.2 - 2 ^ 52) := by
        simp only [F64.toBits, F64.ofBits, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      simp only [F64.isfinite, F64.exponentField, htb, bne_iff_ne]
      omega
  have hp : F64.toBits (F64.packRounded false (F64.roundQuotient sc.1 sc.2) k) =
      (e + 1022).toNat * 2 ^ 52 + F64.roundQuotient sc.1 sc.2 ∧
      F64.signbit (F64.packRounded false (F64.roundQuotient sc.1 sc.2) k) = false ∧
      F64.isnan (F64.packRounded false (F64.roundQuotient sc.1 sc.2) k) = false ∧
      F64.iszero (F64.packRounded false (F64.roundQuotient sc.1 sc.2) k) = false :=
    packRounded_normal_props (F64.roundQuotient sc.1 sc.2) e (by omega) hq1 hq2 hfin
  rw [hru]
  refine ⟨hfin, hp.2.1, ?_, toRat_den_pos _ hfin⟩
  unfold F64.toRat
  have hexp : F64.exponentField (F64.packRounded false (F64.roundQuotient sc.1 sc.2) k) ≠ 0 := by
    simp only [F64.exponentField, hp.1]; omega
  have hexpB : (F64.exponentField (F64.packRounded false (F64.roundQuotient sc.1 sc.2) k) == 0) = false := by
    simpa using hexp
  simp only [hfin, Bool.not_true, Bool.false_eq_true, ite_false, hp.2.1, hexpB]
  by_cases hge : (F64.exponentField (F64.packRounded false (F64.roundQuotient sc.1 sc.2) k) : Int) - 1075 ≥ 0
  · simp only [hge, ite_true]
    have h2p : 0 < 2 ^ ((F64.exponentField (F64.packRounded false (F64.roundQuotient sc.1 sc.2) k) : Int) - 1075).toNat :=
      Nat.two_pow_pos _
    exact Int.mul_pos (by omega) (by omega)
  · simp only [hge, ite_false]
    omega

private theorem pos_reasonable_toRat (x : F64) (hxR : ReasonableF64 x)
    (hfin : F64.isfinite x = true) (hpos : F64.lt (F64.zero false) x = true) :
    F64.isnan x = false ∧ F64.isinf x = false ∧ F64.iszero x = false ∧ F64.signbit x = false ∧
    0 < (F64.toRat x).1 ∧ 0 < (F64.toRat x).2 ∧
    (F64.toRat x).2 ≤ (F64.toRat x).1.natAbs * 2 ^ 510 ∧
    (F64.toRat x).1.natAbs < (F64.toRat x).2 * 2 ^ 511 := by
  have hnan : F64.isnan x = false := ProofRound.finite_not_nan hfin
  have hinf : F64.isinf x = false := ProofRound.finite_not_inf hfin
  have hz0 : F64.iszero (F64.zero false) = true := by decide
  have hs0 : F64.signbit (F64.zero false) = false := by decide
  have hnan0 : F64.isnan (F64.zero false) = false := by decide
  have hzero : F64.iszero x = false := by
    cases hz : F64.iszero x
    · rfl
    · simp only [F64.lt, hnan0, hnan, hz0, hz, Bool.and_self, Bool.or_true, ite_true] at hpos
      cases hpos
  have hsign : F64.signbit x = false := by
    cases hs : F64.signbit x
    · rfl
    · simp only [F64.lt, hnan0, hnan, hz0, hzero, Bool.and_false, Bool.or_false,
        hs0, hs, bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true] at hpos
      cases hpos
  have hexpR : ReasonableExp (F64.exponentField x) 1023 := by
    rcases hxR with h | h | h
    · rw [hfin] at h; cases h
    · rw [hzero] at h; cases h
    · exact h
  have hexpB : 513 ≤ F64.exponentField x ∧ F64.exponentField x ≤ 1533 := by
    change 2 * ((F64.exponentField x : Int) - 1023).natAbs + 2 ≤ 1023 at hexpR
    omega
  have hexp0 : (F64.exponentField x == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  have hfrac : F64.fraction x < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hratEq : F64.toRat x =
      if (F64.exponentField x : Int) - 1075 ≥ 0 then
        (((F64.fraction x + 2 ^ 52 : Nat) : Int) * (2 ^ ((F64.exponentField x : Int) - 1075).toNat : Nat), 1)
      else
        (((F64.fraction x + 2 ^ 52 : Nat) : Int), 2 ^ (-((F64.exponentField x : Int) - 1075)).toNat) := by
    unfold F64.toRat
    simp only [hfin, Bool.not_true, Bool.false_eq_true, ite_false, hexp0, hsign]
  refine ⟨hnan, hinf, hzero, hsign, ?_⟩
  rw [hratEq]
  by_cases hp : (F64.exponentField x : Int) - 1075 ≥ 0
  · simp only [hp, ite_true]
    have hpB : ((F64.exponentField x : Int) - 1075).toNat ≤ 458 := by omega
    have hpow1 : 1 ≤ 2 ^ ((F64.exponentField x : Int) - 1075).toNat := Nat.two_pow_pos _
    have hpow2 : 2 ^ ((F64.exponentField x : Int) - 1075).toNat ≤ 2 ^ 458 :=
      Nat.pow_le_pow_right (by decide) hpB
    refine ⟨Int.mul_pos (by omega) (by omega), by decide, ?_, ?_⟩
    · simp only [Int.natAbs_mul, Int.natAbs_natCast]
      have hprod : 1 ≤ (F64.fraction x + 2 ^ 52) * 2 ^ ((F64.exponentField x : Int) - 1075).toNat :=
        Nat.mul_pos (by omega) hpow1
      exact Nat.mul_pos hprod (Nat.two_pow_pos 510)
    · simp only [Int.natAbs_mul, Int.natAbs_natCast]
      have h1 : (F64.fraction x + 2 ^ 52) * 2 ^ ((F64.exponentField x : Int) - 1075).toNat <
          2 ^ 53 * 2 ^ 458 := by
        calc (F64.fraction x + 2 ^ 52) * 2 ^ ((F64.exponentField x : Int) - 1075).toNat
            < 2 ^ 53 * 2 ^ ((F64.exponentField x : Int) - 1075).toNat :=
              Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
          _ ≤ 2 ^ 53 * 2 ^ 458 := Nat.mul_le_mul_left _ hpow2
      simpa only [Nat.one_mul, ← Nat.pow_add] using h1
  · simp only [hp, ite_false]
    have hpB : (-((F64.exponentField x : Int) - 1075)).toNat ≤ 562 := by omega
    have hpow1 : 2 ^ (-((F64.exponentField x : Int) - 1075)).toNat ≤ 2 ^ 562 :=
      Nat.pow_le_pow_right (by decide) hpB
    refine ⟨by omega, Nat.two_pow_pos _, ?_, ?_⟩
    · simp only [Int.natAbs_natCast]
      have h1 : 2 ^ 562 ≤ (F64.fraction x + 2 ^ 52) * 2 ^ 510 := by
        have : 2 ^ 52 * 2 ^ 510 ≤ (F64.fraction x + 2 ^ 52) * 2 ^ 510 :=
          Nat.mul_le_mul_right _ (by omega)
        simpa only [← Nat.pow_add] using this
      exact Nat.le_trans hpow1 h1
    · simp only [Int.natAbs_natCast]
      have h2 : 1 ≤ 2 ^ (-((F64.exponentField x : Int) - 1075)).toNat := Nat.two_pow_pos _
      have h3 : 2 ^ 53 ≤ 2 ^ 511 := Nat.pow_le_pow_right (by decide) (by decide)
      have h4 : 2 ^ 511 ≤ 2 ^ (-((F64.exponentField x : Int) - 1075)).toNat * 2 ^ 511 := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2 ^ 511) h2
      exact Nat.lt_of_lt_of_le (by omega) (Nat.le_trans h3 h4)

theorem CeilDigitsAboveReasonable_proven : CeilDigitsAboveReasonable := by
  intro x v k hxR _ hk1 hk22 hfin hpos hrun
  have hnegVal : (JInt.wrap .i64 (-(k : Int))).val = -(k : Int) := by
    unfold JInt.wrap
    exact wrapInt_of_inRange .i64 (-(k : Int)) (by
      change -9223372036854775808 ≤ -(k : Int) ∧ -(k : Int) ≤ 9223372036854775807; omega)
  have hposVal : (-JInt.wrap .i64 (-(k : Int))).val = (k : Int) := by
    change wrapInt .i64 (-(JInt.wrap .i64 (-(k : Int))).val) = (k : Int)
    rw [hnegVal, Int.neg_neg]
    exact wrapInt_of_inRange .i64 (k : Int) (by
      change -9223372036854775808 ≤ (k : Int) ∧ (k : Int) ≤ 9223372036854775807; omega)
  have hv : v = roundStep x (powFI (F64.ofInt 10) (k : Int)) .Up := by
    unfold roundDigitsKw roundDigits at hrun
    simp only [hfin, Bool.not_true, Bool.false_eq_true, ite_false, hnegVal,
      show ¬ (-(k : Int) ≥ 0) by omega, hposVal] at hrun
    exact (Except.ok.inj hrun).symm
  rw [hv]
  let s := powFI (F64.ofInt 10) (k : Int)
  change F64.le s (roundStep x s .Up) = true
  have hsSpec : F64.isfinite s = true ∧ F64.signbit s = false ∧ F64.iszero s = false ∧
      F64.isnan s = false ∧ F64.isinf s = false ∧
      (F64.toRat s).1 = ((10 ^ k : Nat) : Int) * ((F64.toRat s).2 : Int) ∧
      0 < (F64.toRat s).2 := pow10_spec k hk1 hk22
  obtain ⟨hsFin, hsSign, hsZero, hsNan, hsInf, hsRat, hsDen⟩ := hsSpec
  obtain ⟨hxNan, hxInf, hxZero, hxSign, hxNum, hxDen, hxLo, hxHi⟩ :=
    pos_reasonable_toRat x hxR hfin hpos
  have h10pos : 0 < 10 ^ k := Nat.pow_pos (by decide)
  have hsNumPos : 0 < (F64.toRat s).1 := by
    rw [hsRat]
    exact Int.mul_pos (by omega) (by omega)
  have hdivEq : F64.div x s =
      F64.roundRat (((F64.toRat x).1.natAbs * (F64.toRat s).2 : Nat) : Int)
        ((F64.toRat x).2 * (F64.toRat s).1.natAbs) false := by
    unfold F64.div
    simp only [hxSign, hsSign, bne_self_eq_false, hxNan, hsNan, hxInf, hsInf, hxZero, hsZero,
      Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false,
      show ¬ (F64.toRat s).1 < 0 by omega]
    congr 1
    have hxn : ((F64.toRat x).1.natAbs : Int) = (F64.toRat x).1 := Int.natAbs_of_nonneg (by omega)
    rw [Int.natCast_mul, hxn]
  have hsAbs : (F64.toRat s).1.natAbs = 10 ^ k * (F64.toRat s).2 := by
    have := congrArg Int.natAbs hsRat
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
  have hNpos : 0 < (F64.toRat x).1.natAbs * (F64.toRat s).2 :=
    Nat.mul_pos (by omega) hsDen
  have hDpos : 0 < (F64.toRat x).2 * (F64.toRat s).1.natAbs := by
    rw [hsAbs]; exact Nat.mul_pos hxDen (Nat.mul_pos h10pos hsDen)
  have h10bound : 10 ^ k ≤ 2 ^ 74 := by
    have h1 : 10 ^ k ≤ 10 ^ 22 := Nat.pow_le_pow_right (by decide) hk22
    have h2 : 10 ^ 22 ≤ 2 ^ 74 := by decide
    omega
  have hdivLo : (F64.toRat x).2 * (F64.toRat s).1.natAbs ≤
      ((F64.toRat x).1.natAbs * (F64.toRat s).2) * 2 ^ 584 := by
    rw [hsAbs]
    calc (F64.toRat x).2 * (10 ^ k * (F64.toRat s).2)
        ≤ ((F64.toRat x).1.natAbs * 2 ^ 510) * (2 ^ 74 * (F64.toRat s).2) :=
          Nat.mul_le_mul hxLo (Nat.mul_le_mul_right _ h10bound)
      _ = ((F64.toRat x).1.natAbs * (F64.toRat s).2) * (2 ^ 510 * 2 ^ 74) := by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = ((F64.toRat x).1.natAbs * (F64.toRat s).2) * 2 ^ 584 := by
          rw [← Nat.pow_add]
  have hdivHi : (F64.toRat x).1.natAbs * (F64.toRat s).2 <
      ((F64.toRat x).2 * (F64.toRat s).1.natAbs) * 2 ^ 511 := by
    rw [hsAbs]
    have h10ge : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by decide)
    calc (F64.toRat x).1.natAbs * (F64.toRat s).2
        < ((F64.toRat x).2 * 2 ^ 511) * (F64.toRat s).2 :=
          Nat.mul_lt_mul_of_pos_right hxHi hsDen
      _ = ((F64.toRat x).2 * (1 * (F64.toRat s).2)) * 2 ^ 511 := by
          simp only [Nat.one_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ ((F64.toRat x).2 * (10 ^ k * (F64.toRat s).2)) * 2 ^ 511 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h10ge))
  obtain ⟨hqFin, hqSign, hqNum, hqDen⟩ :=
    roundRat_div_pos_finite _ _ hNpos hDpos hdivLo hdivHi
  rw [← hdivEq] at hqFin hqSign hqNum hqDen
  let r := roundF (F64.div x s) .Up
  let y := F64.mul r s
  obtain ⟨hrFin, hrSign, hrEq⟩ := roundModesExact_proven (F64.div x s) .Up hqFin
  change F64.isfinite r = true at hrFin
  change F64.signbit r = F64.signbit (F64.div x s) at hrSign
  change (F64.toRat r).1 = exactRound (F64.toRat (F64.div x s)).1 (F64.toRat (F64.div x s)).2 .Up *
      ((F64.toRat r).2 : Int) at hrEq
  have hrGe1 : 1 ≤ exactRound (F64.toRat (F64.div x s)).1 (F64.toRat (F64.div x s)).2 .Up := by
    unfold exactRound
    dsimp only
    have hdPos : (0 : Int) < ((F64.toRat (F64.div x s)).2 : Int) := by omega
    have hmod := Int.mul_ediv_add_emod (F64.toRat (F64.div x s)).1 ((F64.toRat (F64.div x s)).2 : Int)
    have hremNN := Int.emod_nonneg (F64.toRat (F64.div x s)).1 (by omega : ((F64.toRat (F64.div x s)).2 : Int) ≠ 0)
    have hdivNN : 0 ≤ (F64.toRat (F64.div x s)).1 / ((F64.toRat (F64.div x s)).2 : Int) :=
      Int.ediv_nonneg (by omega) (by omega)
    split
    · rename_i hrem0
      rw [hrem0, Int.add_zero] at hmod
      by_cases h1 : 1 ≤ (F64.toRat (F64.div x s)).1 / ((F64.toRat (F64.div x s)).2 : Int)
      · exact h1
      · have hd0 : (F64.toRat (F64.div x s)).1 / ((F64.toRat (F64.div x s)).2 : Int) = 0 := by omega
        rw [hd0, Int.mul_zero] at hmod
        omega
    · omega
  have hrDenPos : 0 < (F64.toRat r).2 := toRat_den_pos r hrFin
  have hrNumGe : ((F64.toRat r).2 : Int) ≤ (F64.toRat r).1 := by
    rw [hrEq]
    have := Int.mul_le_mul_of_nonneg_right hrGe1 (by omega : (0 : Int) ≤ (F64.toRat r).2)
    simpa only [Int.one_mul] using this
  unfold roundStep
  change F64.le s (if !F64.isfinite y then
    if F64.lt (F64.zero false) x then (if Mode.Up = .Up then F64.inf false else F64.zero false)
    else if F64.lt x (F64.zero false) then (if Mode.Up = .Down then F64.inf true else F64.zero true)
    else x else y) = true
  by_cases hyFin : F64.isfinite y = true
  · simp only [hyFin, Bool.not_true, Bool.false_eq_true, ite_false]
    have hrNan : F64.isnan r = false := ProofRound.finite_not_nan hrFin
    have hrInf : F64.isinf r = false := ProofRound.finite_not_inf hrFin
    have hyEq : y = F64.roundRat (((F64.toRat r).1.natAbs * (F64.toRat s).1.natAbs : Nat) : Int)
        ((F64.toRat r).2 * (F64.toRat s).2) false := by
      change F64.mul r s = _
      unfold F64.mul
      simp only [hrSign, hqSign, hsSign, bne_self_eq_false, hrNan, hsNan, hrInf, hsInf,
        Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false]
      congr 1
      have h1 : ((F64.toRat r).1.natAbs : Int) = (F64.toRat r).1 := Int.natAbs_of_nonneg (by omega)
      have h2 : ((F64.toRat s).1.natAbs : Int) = (F64.toRat s).1 :=
        Int.natAbs_of_nonneg (by omega)
      rw [Int.natCast_mul, h1, h2]
    have hsEq : s = F64.roundRat (((F64.toRat s).1.natAbs : Nat) : Int) (F64.toRat s).2 false := by
      have hrt := ProofRound.roundRat_toRat s hsFin
      rw [hsSign] at hrt
      have h2 : ((F64.toRat s).1.natAbs : Int) = (F64.toRat s).1 :=
        Int.natAbs_of_nonneg (by omega)
      rw [h2]
      exact hrt.symm
    have hsFl : -1022 ≤ F64.floorLog2Rat (F64.toRat s).1.natAbs (F64.toRat s).2 := by
      apply floorLog2Rat_ge_of_le _ _ (by rw [hsAbs]; exact Nat.mul_pos h10pos hsDen) hsDen 1022
      rw [hsAbs]
      have h10ge : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by decide)
      have h2ge : 1 ≤ 2 ^ 1022 := Nat.two_pow_pos _
      calc (F64.toRat s).2 = 1 * (F64.toRat s).2 * 1 := by omega
        _ ≤ 10 ^ k * (F64.toRat s).2 * 2 ^ 1022 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ h10ge) h2ge
    have hprodLe : (F64.toRat s).1.natAbs * ((F64.toRat r).2 * (F64.toRat s).2) ≤
        ((F64.toRat r).1.natAbs * (F64.toRat s).1.natAbs) * (F64.toRat s).2 := by
      have hrLeNat : (F64.toRat r).2 ≤ (F64.toRat r).1.natAbs := by omega
      calc (F64.toRat s).1.natAbs * ((F64.toRat r).2 * (F64.toRat s).2)
          = ((F64.toRat r).2 * (F64.toRat s).1.natAbs) * (F64.toRat s).2 := by
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ ≤ ((F64.toRat r).1.natAbs * (F64.toRat s).1.natAbs) * (F64.toRat s).2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hrLeNat)
    rw [hsEq, hyEq]
    apply roundRat_normal_le _ _ _ _
      (by rw [hsAbs]; exact Nat.mul_pos h10pos hsDen) hsDen
      (Nat.mul_pos (by omega) (by rw [hsAbs]; exact Nat.mul_pos h10pos hsDen))
      (Nat.mul_pos hrDenPos hsDen)
      hprodLe hsFl (by rw [← hsEq]; exact hsFin) (by rw [← hyEq]; exact hyFin)
  · have hyNot : F64.isfinite y = false := by
      cases h : F64.isfinite y <;> simp_all
    simp only [hyNot, Bool.not_false, ite_true, hpos, ↓reduceIte]
    have hinfNan : F64.isnan (F64.inf false) = false := by decide
    have hinfSign : F64.signbit (F64.inf false) = false := by decide
    have hinfZero : F64.iszero (F64.inf false) = false := by decide
    have hinfBits : F64.toBits (F64.inf false) = 0x7ff0000000000000 := by decide
    have hsLt : F64.toBits s < 0x7ff0000000000000 := by
      simp only [F64.isfinite, F64.exponentField, bne_iff_ne] at hsFin
      simp only [F64.signbit, decide_eq_false_iff_not] at hsSign
      omega
    unfold F64.le F64.lt
    simp only [hsNan, hinfNan, hsZero, hinfZero, hsSign, hinfSign, hinfBits, hsLt,
      Bool.false_or, Bool.and_false, bne_self_eq_false, Bool.false_eq_true, ite_false,
      decide_true, Bool.true_or]

end CeilDigitsAboveReasonableProof

def IntIsapproxFormulaReasonable : Prop :=
  ∀ x y atol rtol : JInt .i64,
    ReasonableJInt x → ReasonableJInt y →
    ReasonableJInt atol → ReasonableJInt rtol →
    isapproxI64 x y atol rtol =
      .ok (decide (x.val = y.val ∨
        ((x.val - y.val).natAbs : Int) ≤
          max atol.val
            (rtol.val * ((max x.val.natAbs y.val.natAbs : Nat) : Int))))

theorem IntIsapproxFormulaReasonable_weaken :
    IntIsapproxFormula → IntIsapproxFormulaReasonable := by
  intro h x y atol rtol _ _ _ _
  apply h x y atol rtol

theorem IntIsapproxFormulaReasonable_refuted : ¬ IntIsapproxFormulaReasonable := by
  intro h
  have bad := h (JInt.wrap .i64 1) (JInt.wrap .i64 2)
    (JInt.wrap .i64 0) (JInt.wrap .i64 (-1))
    (by decide) (by decide) (by decide) (by decide)
  have mismatch :
      isapproxI64 (JInt.wrap .i64 1) (JInt.wrap .i64 2)
        (JInt.wrap .i64 0) (JInt.wrap .i64 (-1)) ≠ .ok false := by
    decide
  exact mismatch bad

def SigdigitsIdempotentReasonable : Prop :=
  ∀ (x y : F64) (s : Nat), ReasonableF64 x → ReasonableInt (s : Int) →
    1 ≤ s → s ≤ 17 → F64.isfinite x = true →
    roundSigdigits powFI powFF log10 x .Nearest (JInt.wrap .i64 s) = .ok y →
    roundSigdigits powFI powFF log10 y .Nearest (JInt.wrap .i64 s) = .ok y

theorem SigdigitsIdempotentReasonable_weaken :
    SigdigitsIdempotent → SigdigitsIdempotentReasonable := by
  intro h x y s _ _
  apply h x y s

theorem SigdigitsIdempotentReasonable_refuted : ¬ SigdigitsIdempotentReasonable := by
  intro h
  have bad := h (F64.ofBits 0x2207cab23592d675) (F64.ofBits 0x2208f9574dcf8a70) 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  revert bad
  decide +kernel


def entries : List Entry := [
  { id := "floatfuncs-isapprox-symmetric", juliaFile := "base/floatfuncs.jl",
    juliaFns := ["isapprox(::Float64, ::Float64; atol, rtol, nans)"],
    statement := "isapprox(x, y; atol, rtol, nans) == isapprox(y, x; atol, rtol, nans) for all Float64 x, y, atol, rtol.",
    source := "base/floatfuncs.jl:166-170 (symmetric criterion)", status := .proven,
    prop := ``IsapproxSymmetric, thm := some ``isapproxSymmetric_proven },
  { id := "floatfuncs-isinteger-exact", juliaFile := "base/floatfuncs.jl",
    juliaFns := ["isinteger(::Float64)"],
    statement := "isinteger(x) holds exactly for finite integer-valued Float64 x.",
    source := "base/number.jl isinteger docstring; base/floatfuncs.jl:51", status := .proven,
    prop := ``IsintegerExact, thm := some ``isintegerExact_proven },
  { id := "floatfuncs-round-modes-exact", juliaFile := "base/floatfuncs.jl",
    juliaFns := ["round(::Float64, ::RoundingMode) for all seven modes"],
    statement := "round(x, r) of a finite Float64 equals the exact integer rounding of x under r, keeps the sign of x, and is finite, for RoundNearest, RoundNearestTiesAway, RoundNearestTiesUp, RoundToZero, RoundFromZero, RoundUp and RoundDown.",
    source := "base/rounding.jl:51-110 (mode docstrings), base/rounding.jl:337", status := .proven,
    prop := ``RoundModesExact, thm := some ``roundModesExact_proven },
  { id := "floatfuncs-sigdigits-hidigit", juliaFile := "base/floatfuncs.jl",
    juliaFns := ["round(::Float64, ::RoundingMode; sigdigits)", "Base.hidigit"],
    statement := "floor(x; sigdigits=1) is nonzero for every Float64 1 <= x < 1e22.",
    source := "base/rounding.jl:344-345,451-452", status := .refuted,
    rprop := some ``JuliaLean.FloatFuncs.FloorSigdigitsNonzeroReasonable,
    rweaken := some ``JuliaLean.FloatFuncs.FloorSigdigitsNonzeroReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.FloatFuncs.FloorSigdigitsNonzeroReasonable_refuted,
    prop := ``FloorSigdigitsNonzero, thm := some ``floorSigdigitsNonzero_refuted,
    issue := "none found; related #46596 and #33428 (inexact powers of ten, different cause). Searched issues: sigdigits; hidigit; sigdigits log10; floor sigdigits; floor sigdigits zero; sigdigits power of 10; PRs: hidigit; sigdigits",
    notes := "hidigit(x) = 1 + floor(Int, log10(abs(x))) and log10(prevfloat(1000.0)) == 3.0, so hidigit is 4 and floor(prevfloat(1000.0); sigdigits=1) == 0.0 (also prevfloat(100.0)). round(prevfloat(1000.0); sigdigits=16) == 1000.0. Same in both versions." },
  { id := "floatfuncs-digits-step-underflow", juliaFile := "base/floatfuncs.jl",
    juliaFns := ["round(::Float64, ::RoundingMode; digits)", "Base._round_step"],
    statement := "ceil(x; digits=-k) of a positive finite x is at least 10.0^k (1 <= k <= 22).",
    source := "base/rounding.jl:341-342,468-474", status := .refuted,
    rprop := some ``JuliaLean.FloatFuncs.CeilDigitsAboveReasonable,
    rweaken := some ``JuliaLean.FloatFuncs.CeilDigitsAboveReasonable_weaken,
    rstatus := .proven,
    rthm := some ``JuliaLean.FloatFuncs.CeilDigitsAboveReasonable_proven,
    prop := ``CeilDigitsAbove, thm := some ``ceilDigitsAbove_refuted,
    issue := "none found; related #64142 (overflow branch of _round_step) and #63040; open PR #63105 would fix it. Searched issues: ceil digits; round digits subnormal; _round_step; round digits overflow zero; PRs: _round_step; round digits",
    notes := "ceil(5.0e-324; digits=-1) == 0.0: x/10 underflows to 0.0 before RoundUp is applied. Also floor(-5.0e-324; digits=-1) == -0.0 and ceil(1.0e-30; digits=-300) == 0.0. Same in both versions." },
  { id := "floatfuncs-isapprox-int-negative-rtol", juliaFile := "base/floatfuncs.jl",
    juliaFns := ["isapprox(::Int64, ::Int64; atol, rtol)", "Base._scaled_rtol"],
    statement := "isapprox on Int64 arguments with Int64 atol and rtol returns the documented formula, computed exactly, and never throws.",
    source := "base/floatfuncs.jl:166-170 (isapprox docstring)", status := .refuted,
    rprop := some ``JuliaLean.FloatFuncs.IntIsapproxFormulaReasonable,
    rweaken := some ``JuliaLean.FloatFuncs.IntIsapproxFormulaReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.FloatFuncs.IntIsapproxFormulaReasonable_refuted,
    prop := ``IntIsapproxFormula, thm := some ``intIsapproxFormula_refuted,
    issue := "none found; introduced by #63022 (Exact integer calculation in isapprox). Searched issues: isapprox; isapprox rtol; isapprox InexactError; isapprox integer; PRs: isapprox integer",
    notes := "Master only: isapprox(1, 2; rtol=-1) throws InexactError(:convert, (UInt64, -1)) because _scaled_rtol promotes rtol to UInt64. Julia 1.13.2 returns false." },
  { id := "floatfuncs-sigdigits-idempotent", juliaFile := "base/floatfuncs.jl",
    juliaFns := ["round(::Float64; sigdigits)", "Base._round_digits"],
    statement := "round(round(x; sigdigits=s); sigdigits=s) == round(x; sigdigits=s) for finite x and 1 <= s <= 17.",
    source := "base/rounding.jl:344-345", status := .refuted,
    rprop := some ``JuliaLean.FloatFuncs.SigdigitsIdempotentReasonable,
    rweaken := some ``JuliaLean.FloatFuncs.SigdigitsIdempotentReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.FloatFuncs.SigdigitsIdempotentReasonable_refuted,
    prop := ``SigdigitsIdempotent, thm := some ``sigdigitsIdempotent_refuted,
    issue := "#46596 (same root cause: 10.0^k is inexact for k > 22). Searched issues: sigdigits; round sigdigits idempotent; Rounding to 3 sigdigits",
    notes := "round(9.526624812270413e-145; sigdigits=1) == 1.0e-144, and round(1.0e-144; sigdigits=1) == 1.0000000000000001e-144: the division by the inexact 10.0^144 moves the result by one ulp. Same in both versions." }
]

end JuliaLean.FloatFuncs
