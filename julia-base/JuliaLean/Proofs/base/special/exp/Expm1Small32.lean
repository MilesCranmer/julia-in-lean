import JuliaLean.Proofs.base.special.exp.Expm1Intervals

namespace JuliaLean.Proofs.base.special.exp.Expm1Small32

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov
open Expm1Intervals
open scoped Rat

set_option maxRecDepth 4096
set_option maxHeartbeats 500000

private abbrev δ : Rat := 1 /. 1024

private def step (p x lo q e : FV .f32) : FV .f32 × FV .f32 :=
  let h := FP.add p q
  (h, FP.fma lo x (FP.add (FP.sub q (FP.sub h p)) e))

private theorem step_bounds (p x lo q e : FV .f32)
    (hp : p.isfinite = true) (hx : x.isfinite = true) (hl : lo.isfinite = true)
    (hq : q.isfinite = true) (he : e.isfinite = true)
    (hpL : 1 /. 2 ≤ value p) (hpU : value p ≤ 1)
    (hxL : -(31 /. 100) ≤ value x) (hxU : value x ≤ 31 /. 100)
    (hlL : -(1 /. 128) ≤ value lo) (hlU : value lo ≤ 1 /. 128)
    (hqL : -(1 /. 5) ≤ value q) (hqU : value q ≤ 1 /. 5)
    (heL : -δ ≤ value e) (heU : value e ≤ δ) :
    let out := step p x lo q e
    Near out.1 (value p + value q) (eps32 + eps64) ∧
      out.2.isfinite = true ∧ -(1 /. 128) ≤ value out.2 ∧ value out.2 ≤ 1 /. 128 := by
  let h := FP.add p q
  let b := FP.sub h p
  let c := FP.sub q b
  let d := FP.add c e
  have hδ : eps32 + eps64 ≤ 1 /. 65536 := by decide +kernel
  have hδ' : eps32 ≤ 1 /. 65536 := by decide
  have hh : Near h (value p + value q) (eps32 + eps64) := add32_near _ _ hp hq (by interval) (by interval)
  have hb : Near b (value h - value p) (eps32 + eps64) := by
    obtain ⟨hf, hL, hU⟩ := hh
    exact sub32_near _ _ hf hp (by interval) (by interval)
  have hbc : -(2 /. 65536) ≤ value b - value q ∧ value b - value q ≤ 2 /. 65536 := by
    obtain ⟨_, hL, hU⟩ := hh
    obtain ⟨_, bL, bU⟩ := hb
    exact ⟨by interval, by interval⟩
  have hc : Near c (value q - value b) (eps32 + eps64) := sub32_near _ _ hq hb.1 (by interval) (by interval)
  have hcc : -(3 /. 65536) ≤ value c ∧ value c ≤ 3 /. 65536 := by
    obtain ⟨_, cL, cU⟩ := hc
    exact ⟨by interval, by interval⟩
  have hd : Near d (value c + value e) (eps32 + eps64) := add32_near _ _ hc.1 he (by interval) (by interval)
  have hdc : -(1 /. 512) ≤ value d ∧ value d ≤ 1 /. 512 := by
    obtain ⟨_, dL, dU⟩ := hd
    exact ⟨by interval, by interval⟩
  have hprod := mul_bound (value lo) (value x) (1 /. 128) (31 /. 100) hlL hlU hxL hxU
  obtain ⟨hf, hL, hU⟩ := fma32_near lo x d hl hx hd.1 (by interval) (by interval)
  change Near h (value p + value q) (eps32 + eps64) ∧
    (FP.fma lo x d).isfinite = true ∧ -(1 /. 128) ≤ value (FP.fma lo x d) ∧
    value (FP.fma lo x d) ≤ 1 /. 128
  exact ⟨hh, hf, by interval, by interval⟩

private def pair (fused : Bool) (y x : FV .f32) : FV .f32 × FV .f32 :=
  JuliaLean.base.floatfuncs.two_mul_Small (T := .f32) (Or.inr rfl)
    { haveFma := fused, widen := JuliaLean.base.float.convertFloat .f64,
      narrow := JuliaLean.base.float.convertFloat .f32 }
    (FP.fma (T := .f32)) y x

open Expm1Arithmetic in
private theorem pair_bounds (fused : Bool) (y x : FV .f32)
    (hy : y.isfinite = true) (hx : x.isfinite = true)
    (hyL : -(3 /. 5) ≤ value y) (hyU : value y ≤ 3 /. 5)
    (hxL : -(31 /. 100) ≤ value x) (hxU : value x ≤ 31 /. 100) :
    let out := pair fused y x
    Near out.1 (value y * value x) (eps32+eps64) ∧
      out.2.isfinite = true ∧ -δ ≤ value out.2 ∧ value out.2 ≤ δ := by
  have hp := mul_bound (value y) (value x) (3 /. 5) (31 /. 100) hyL hyU hxL hxU
  have hε : eps32 + eps64 ≤ 1 /. 65536 := by decide +kernel
  have hε32 : eps32 ≤ 1 /. 65536 := by decide
  have hε64 : eps64 ≤ 1 /. 65536 := by decide
  have heps : 0 ≤ eps64 := by decide
  cases fused
  · let Y : FV .f64 := FP.conv y
    let X : FV .f64 := FP.conv x
    let A := FP.mul Y X
    let B : FV .f32 := FP.conv A
    let BB : FV .f64 := FP.conv B
    let C := FP.sub A BB
    have hY := widen32_value y hy
    have hX := widen32_value x hx
    have hA : Near A (value y * value x) eps64 := by
      rw [← hY.2, ← hX.2]
      exact mul64_near Y X hY.1 hX.1 (by rw [hY.2, hX.2]; interval)
        (by rw [hY.2, hX.2]; interval)
    have hB : Near B (value A) eps32 := by
      obtain ⟨hf, hL, hU⟩ := hA
      exact narrow32_near A hf (by interval) (by interval)
    have hBB := widen32_value B hB.1
    have hC : Near C (value A - value B) eps64 := by
      rw [← hBB.2]
      obtain ⟨hf, hL, hU⟩ := hB
      exact sub64_near A BB hA.1 hBB.1 (by rw [hBB.2]; interval) (by rw [hBB.2]; interval)
    have hD : Near (FP.conv C : FV .f32) (value C) eps32 := by
      obtain ⟨_, bL, bU⟩ := hB
      obtain ⟨hf, cL, cU⟩ := hC
      exact narrow32_near C hf (by interval) (by interval)
    have heq : pair false y x = (B, FP.conv C) := by
      let raw : FV .f64 := JuliaLean.base.float.mul_float (T := .f64) Y X
      let nar : FV .f32 := FP.conv raw
      change (nar, FP.conv (T := .f64) (S := .f32)
        (JuliaLean.base.float.sub_float (T := .f64) raw (FP.conv (S := .f64) nar))) = _
      have ha : raw = A := source_mul64 Y X hY.1 hX.1
      dsimp only [nar]
      rw [ha]
      change (B, FP.conv (T := .f64) (S := .f32)
        (JuliaLean.base.float.sub_float (T := .f64) A BB)) = _
      rw [source_sub64 A BB hA.1 hBB.1]
    rw [heq]
    obtain ⟨_, aL, aU⟩ := hA
    obtain ⟨hf, bL, bU⟩ := hB
    obtain ⟨_, cL, cU⟩ := hC
    obtain ⟨hf', dL, dU⟩ := hD
    exact ⟨⟨hf, by interval, by interval⟩, hf', by interval, by interval⟩
  · let A := FP.mul y x
    have hA : Near A (value y * value x) eps32 := mul32_near y x hy hx (by interval) (by interval)
    have hN := neg_value .f32 A hA.1
    have hB : Near (FP.fma y x (FP.neg A)) (value y * value x - value A) eps32 := by
      have heq : value y * value x + value (FP.neg A) = value y * value x - value A := by
        rw [hN.2, Rat.sub_eq_add_neg]
      rw [← heq]
      obtain ⟨_, aL, aU⟩ := hA
      exact fma32_near y x _ hy hx hN.1 (by rw [heq]; interval) (by rw [heq]; interval)
    have heq : pair true y x = (A, FP.fma y x (FP.neg A)) := by
      unfold pair JuliaLean.base.floatfuncs.two_mul_Small
      simp only [ite_true, source_mul32 _ _ hy hx, source_neg32]
      rfl
    rw [heq]
    obtain ⟨hf, aL, aU⟩ := hA
    obtain ⟨hf', bL, bU⟩ := hB
    exact ⟨⟨hf, by interval, by interval⟩, hf', by interval, by interval⟩

private def exthornerStep (fused : Bool) (p x y lo : FV .f32) : FV .f32 × FV .f32 :=
  let q := pair fused y x
  step p x lo q.1 q.2

private theorem exthornerStep_bounds (fused : Bool) (p x y lo : FV .f32)
    (hp : p.isfinite = true) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hlo : lo.isfinite = true) (hpL : 1 /. 2 ≤ value p) (hpU : value p ≤ 1)
    (hxL : -(31 /. 100) ≤ value x) (hxU : value x ≤ 31 /. 100)
    (hyL : -(3 /. 5) ≤ value y) (hyU : value y ≤ 3 /. 5)
    (hlL : -(1 /. 128) ≤ value lo) (hlU : value lo ≤ 1 /. 128) :
    let out := exthornerStep fused p x y lo
    out.1.isfinite = true ∧
      value p + value y*value x - 2 /. 65536 ≤ value out.1 ∧
      value out.1 ≤ value p + value y*value x + 2 /. 65536 ∧
      out.2.isfinite = true ∧ -(1 /. 128) ≤ value out.2 ∧ value out.2 ≤ 1 /. 128 := by
  let q := pair fused y x
  have h := pair_bounds fused y x hy hx hyL hyU hxL hxU
  have hprod := mul_bound (value y) (value x) (3 /. 5) (31 /. 100) hyL hyU hxL hxU
  have hδ : eps32 + eps64 ≤ 1 /. 65536 := by decide +kernel
  obtain ⟨⟨hq, hqL, hqU⟩, he, heL, heU⟩ := h
  have hqL' : -(1 /. 5) ≤ value q.1 := by interval
  have hqU' : value q.1 ≤ 1 /. 5 := by interval
  obtain ⟨⟨hf, hhL, hhU⟩, hl, hL, hU⟩ :=
    step_bounds p x lo q.1 q.2 hp hx hlo hq he hpL hpU hxL hxU hlL hlU hqL' hqU' heL heU
  change (step p x lo q.1 q.2).1.isfinite = true ∧
    value p + value y*value x - 2 /. 65536 ≤ value (step p x lo q.1 q.2).1 ∧
    value (step p x lo q.1 q.2).1 ≤ value p + value y*value x + 2 /. 65536 ∧ _
  exact ⟨hf, by interval, by interval, hl, hL, hU⟩

open JuliaLean.base.special.exp JuliaLean.Proofs.RemainingGaps in
private theorem small_properties (haveFma : FTy → Bool) (x : FV .f32)
    (hxL : FP.le (Fl.ofBits 0xbe934b11) x = true)
    (hxU : FP.le x (Fl.ofBits 0x3e647fbe) = true) :
    (expm1Small32With haveFma x).isfinite = true ∧
      (expm1Small32With haveFma x).signbit = x.signbit ∧
      (-1 : Rat) ≤ value (expm1Small32With haveFma x) := by
  by_cases hz : x.iszero = true
  · rw [DivisionZero.iszero_encoding x hz]
    change (expm1Small32With (fun _ => haveFma .f32) (FP.zero .f32 x.signbit)).isfinite = true ∧
      (expm1Small32With (fun _ => haveFma .f32) (FP.zero .f32 x.signbit)).signbit =
        (FP.zero .f32 x.signbit).signbit ∧
      (-1 : Rat) ≤ value (expm1Small32With (fun _ => haveFma .f32) (FP.zero .f32 x.signbit))
    cases x.signbit <;> cases haveFma .f32 <;> decide +kernel
  let p := JuliaLean.MathCov.Exp.horner x JuliaLean.MathCov.C.expm1SmallP32
  let half32 := FP.lit .f32 0x3f000000
  let one32 := FP.ofInt .f32 1
  let zero32 := FP.zero .f32
  let a := exthornerStep (haveFma .f32) half32 x p zero32
  let b := exthornerStep (haveFma .f32) one32 x a.1 a.2
  have hx := Expm1Bounds.input32 x hxL hxU
  have hp := Expm1Bounds.polynomial32 x hx
  have hxv := box32_value hx
  have hpv := box32_value hp
  have hxL : -(31 /. 100) ≤ value x := by interval
  have hxU : value x ≤ 31 /. 100 := by interval
  have ha := exthornerStep_bounds (haveFma .f32) half32 x p zero32 (by decide) hx.1 hp.1
    (by decide) (by decide) (by decide) hxL hxU (by interval) (by interval) (by decide) (by decide)
  change a.1.isfinite = true ∧ _ at ha
  have hv : value half32 = 1 /. 2 := by decide
  rw [hv] at ha
  obtain ⟨haF, haL, haU, hbF, hbL, hbU⟩ := ha
  have haP := mul_bound (value p) (value x) (1 /. 4) (31 /. 100)
    (by interval) (by interval) hxL hxU
  have hb := exthornerStep_bounds (haveFma .f32) one32 x a.1 a.2 (by decide) hx.1 haF
    hbF (by decide) (by decide) hxL hxU (by interval) (by interval) hbL hbU
  change b.1.isfinite = true ∧ _ at hb
  have hv : value one32 = 1 := by decide
  rw [hv] at hb
  obtain ⟨hhi, hhiL, hhiU, hlo, hloL, hloU⟩ := hb
  have hbP := mul_bound (value a.1) (value x) (3 /. 5) (31 /. 100)
    (by interval) (by interval) hxL hxU
  have hn := finite_nonzero_numerator x hx.1 (Bool.eq_false_iff.mpr hz)
  change (FP.fma x b.1 (FP.mul x b.2)).isfinite = true ∧
    (FP.fma x b.1 (FP.mul x b.2)).signbit = x.signbit ∧
    (-1 : Rat) ≤ value (FP.fma x b.1 (FP.mul x b.2))
  have hs := finish32_value x b.1 b.2 hx.1 hhi hlo hn
    (by interval) (by interval) (by interval) (by interval) (by interval) (by interval)
  have hprod := mul_bound (value x) (value b.2) (31 /. 100) (1 /. 128)
    hxL hxU hloL hloU
  obtain ⟨hf, hl, hu⟩ := mul32_near x b.2 hx.1 hlo (by interval) (by interval)
  have hmain := mul_bound (value x) (value b.1) (31 /. 100) (2 : Rat)
    hxL hxU (by interval) (by interval)
  obtain ⟨_, hL, _⟩ := fma32_near x b.1 (FP.mul x b.2) hx.1 hhi hf
    (by interval) (by interval)
  exact ⟨hs.1, hs.2, by interval⟩

open JuliaLean.base.special.exp in
theorem small_sign (haveFma : FTy → Bool) (x : FV .f32)
    (hxL : FP.le (Fl.ofBits 0xbe934b11) x = true)
    (hxU : FP.le x (Fl.ofBits 0x3e647fbe) = true) :
    (expm1Small32With haveFma x).isfinite = true ∧
      (expm1Small32With haveFma x).signbit = x.signbit :=
  let h := small_properties haveFma x hxL hxU
  ⟨h.1, h.2.1⟩

open JuliaLean.base.special.exp in
theorem small_range (haveFma : FTy → Bool) (x : FV .f32)
    (hxL : FP.le (Fl.ofBits 0xbe934b11) x = true)
    (hxU : FP.le x (Fl.ofBits 0x3e647fbe) = true) :
    (expm1Small32With haveFma x).isnan = false ∧
      FP.le (FP.ofInt .f32 (-1)) (expm1Small32With haveFma x) = true :=
  let h := small_properties haveFma x hxL hxU
  ⟨JuliaLean.Proofs.RemainingGaps.UnitValue.finite_not_nan _ h.1,
    finite_at_least_neg_one .f32 _ h.1 h.2.2⟩

end JuliaLean.Proofs.base.special.exp.Expm1Small32
