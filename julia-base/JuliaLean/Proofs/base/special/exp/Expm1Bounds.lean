import JuliaLean.Proofs.base.special.exp.Float64Reduction

namespace JuliaLean.Proofs.base.special.exp.Expm1Bounds

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov
open JuliaLean.Proofs.RemainingGaps
open RoundBound Float64Reduction

set_option maxRecDepth 4096
set_option exponentiation.threshold 4096

private theorem interval_magnitude (T : FTy) (x l u : FV T)
    (hl : l.signbit = true) (hu : u.signbit = false)
    (hlz : l.iszero = false) (huz : u.iszero = false)
    (hln : l.isnan = false) (hun : u.isnan = false)
    (hxl : FP.le l x = true) (hxu : FP.le x u = true) :
    x.magnitude ≤ max l.magnitude u.magnitude := by
  have hn : x.isnan = false := by
    cases hn : x.isnan
    · rfl
    · have hf := NaNEncoding.nan_le_false x u hn
      change Fl.le x u = true at hxu
      rw [hf] at hxu
      contradiction
  cases hs : x.signbit
  · have h := (FloatOrdering.nonnegative_le_iff x u hn hun hs hu).mp hxu
    have hx := FloatOrdering.nonnegative_bits x hs
    have hb := FloatOrdering.nonnegative_bits u hu
    apply Nat.le_trans _ (Nat.le_max_right _ _)
    simpa only [Fl.magnitude, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hb] using h
  · have h : x.toBits ≤ l.toBits := by
      have hh : x.toBits < l.toBits ∨ l.toBits = x.toBits := by
        simpa [FP.le, Fl.le, Fl.lt, Fl.eq, hs, hl, hlz, hln, hn] using hxl
      omega
    have hx : 2^(T.fmt.eb+T.fmt.sb) ≤ x.toBits := of_decide_eq_true hs
    have hb : 2^(T.fmt.eb+T.fmt.sb) ≤ l.toBits := of_decide_eq_true hl
    have hx' : x.toBits < 2^T.fmt.width := x.bits.isLt
    have hb' : l.toBits < 2^T.fmt.width := l.bits.isLt
    have hw : 2^T.fmt.width = 2^(T.fmt.eb+T.fmt.sb) + 2^(T.fmt.eb+T.fmt.sb) :=
      by cases T <;> decide
    rw [hw] at hx' hb'
    apply Nat.le_trans _ (Nat.le_max_left _ _)
    unfold Fl.magnitude
    have hxmod : (x.toBits - 2^(T.fmt.eb+T.fmt.sb)) % 2^(T.fmt.eb+T.fmt.sb) =
        x.toBits - 2^(T.fmt.eb+T.fmt.sb) := Nat.mod_eq_of_lt (by omega)
    have hbmod : (l.toBits - 2^(T.fmt.eb+T.fmt.sb)) % 2^(T.fmt.eb+T.fmt.sb) =
        l.toBits - 2^(T.fmt.eb+T.fmt.sb) := Nat.mod_eq_of_lt (by omega)
    rw [Nat.mod_eq_sub_mod hx, Nat.mod_eq_sub_mod hb, hxmod, hbmod]
    omega

private theorem magnitude_finite (T : FTy) (x : FV T)
    (h : x.magnitude < T.fmt.emax * 2^T.fmt.sb) : x.isfinite = true := by
  have he : x.expField ≠ T.fmt.emax := by
    intro he
    rw [NaNEncoding.magnitude_parts, he, Nat.mul_comm (2^T.fmt.sb)] at h
    omega
  simp [Fl.isfinite, he]

private theorem small_rat (T : FTy) (x a : FV T) (ha : a.isfinite = true)
    (ham : a.magnitude < T.fmt.emax * 2^T.fmt.sb)
    (h : x.magnitude ≤ a.magnitude) (s b : Nat) (hb : s*a.toRat.1.natAbs ≤ b*a.toRat.2) :
    x.isfinite = true ∧ s*x.toRat.1.natAbs ≤ b*x.toRat.2 := by
  have hx := magnitude_finite T x (Nat.lt_of_le_of_lt h ham)
  refine ⟨hx, Nat.le_of_mul_le_mul_right ?_ (finite_denominator_positive a ha)⟩
  calc
    _ = s*(x.toRat.1.natAbs*a.toRat.2) := by ac_rfl
    _ ≤ s*(a.toRat.1.natAbs*x.toRat.2) := by
      apply Nat.mul_le_mul_left
      cases T
      · exact magnitude_rat_le .f16 x a hx ha h
      · exact magnitude_rat_le .f32 x a hx ha h
      · exact magnitude_rat_le .f64 x a hx ha h
    _ = (s*a.toRat.1.natAbs)*x.toRat.2 := by ac_rfl
    _ ≤ (b*a.toRat.2)*x.toRat.2 := Nat.mul_le_mul_right _ hb
    _ = _ := by ac_rfl

theorem cutoff_magnitude (T : FTy) (x l u a : FV T)
    (hl : l.signbit = true) (hu : u.signbit = false)
    (hlz : l.iszero = false) (huz : u.iszero = false)
    (hln : l.isnan = false) (hun : u.isnan = false)
    (hxn : x.isnan = false) (hxl : FP.lt x l = false) (hxu : FP.lt u x = false)
    (ha : a.isfinite = true) (ham : a.magnitude < T.fmt.emax * 2^T.fmt.sb)
    (haM : max l.magnitude u.magnitude ≤ a.magnitude)
    (s b : Nat) (hb : s*a.toRat.1.natAbs ≤ b*a.toRat.2) :
    x.isfinite = true ∧ s*x.toRat.1.natAbs ≤ b*x.toRat.2 := by
  have order (v w : FV T) (hv : v.isnan = false) (hw : w.isnan = false)
      (h : FP.lt w v = false) : FP.le v w = true := by
    unfold FP.le Fl.le
    by_cases hz : v.iszero && w.iszero
    · simp [Fl.eq, hv, hw, hz]
    · cases hvs : v.signbit <;> cases hws : w.signbit <;>
        simp [FP.lt, Fl.lt, Fl.eq, hv, hw, hvs, hws, hz, Bool.and_comm] at h ⊢ <;> omega
  have h := interval_magnitude T x l u hl hu hlz huz hln hun
    (order l x hln hxn hxl) (order x u hxn hun hxu)
  exact small_rat T x a ha ham (Nat.le_trans h haM) s b hb

theorem input32 (x : FV .f32) (hl : FP.le (Fl.ofBits 0xbe934b11) x = true)
    (hu : FP.le x (Fl.ofBits 0x3e647fbe) = true) : Box32 (-2516583) 2516583 x := by
  have hm := interval_magnitude .f32 x _ _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hl hu
  obtain ⟨hf, h⟩ := small_rat .f32 x (Fl.ofBits 0x3e934b11) (by decide) (by decide)
    hm 8388608 2516583 (by decide)
  exact ⟨hf, by omega, by omega⟩

theorem input64 (x : FV .f64) (hl : FP.le (Fl.ofBits 0xbfd269621134db92) x = true)
    (hu : FP.le x (Fl.ofBits 0x3fcc8ff7c79a9a22) = true) :
    Box64 (-1351079888211149) 1351079888211149 x := by
  have hm := interval_magnitude .f64 x _ _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hl hu
  obtain ⟨hf, h⟩ := small_rat .f64 x (Fl.ofBits 0x3fd269621134db92) (by decide) (by decide)
    hm 4503599627370496 1351079888211149 (by decide)
  exact ⟨hf, by omega, by omega⟩

theorem polynomial32 (x : FV .f32) (hx : Box32 (-2516583) 2516583 x) :
    Box32 0 1677722 (JuliaLean.MathCov.Exp.horner x JuliaLean.MathCov.C.expm1SmallP32) := by
  have step := horner_box32 2516583
  have h₁ := step 2048 11264 12288 0 13312 x _ (FP.lit .f32 0x3ab64de5)
    (by decide) hx (by decide : Box32 0 2048 (FP.lit .f32 0x394ab327))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₂ := step 13312 69632 70656 0 76800 x _ (FP.lit .f32 0x3c0889ff)
    (by decide) hx h₁ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₃ := step 76800 348160 350208 0 376832 x _ (FP.lit .f32 0x3d2aaaa0)
    (by decide) hx h₂ (by decide) (by decide) (by decide) (by decide) (by decide)
  exact step 376832 1396736 1398784 0 1677722 x _ (FP.lit .f32 0x3e2aaaaa)
    (by decide) hx h₃ (by decide) (by decide) (by decide) (by decide) (by decide)

open RationalError RationalScale in
/-- A rounded correction smaller than one eighth of a nonzero floating input
stays below five eighths of that input, including at the subnormal boundary. -/
theorem round_small_relative (T : FTy) (x : FV T) (hx : x.isfinite = true)
    (hx0 : x.toRat.1 ≠ 0) (n : Int) (d : Nat) (s : Bool) (hd : 0 < d)
    (hs : 8*n.natAbs*x.toRat.2 ≤ x.toRat.1.natAbs*d)
    (hf : (Fl.roundRat n d s : FV T).isfinite = true) :
    let r : FV T := Fl.roundRat n d s
    8*r.toRat.1.natAbs*x.toRat.2 ≤ 5*x.toRat.1.natAbs*r.toRat.2 := by
  let r : FV T := Fl.roundRat n d s
  change 8*r.toRat.1.natAbs*x.toRat.2 ≤ 5*x.toRat.1.natAbs*r.toRat.2
  by_cases hn : n = 0
  · have hr : r = Fl.zero s := by simp [r, Fl.roundRat, hn, Nat.ne_of_gt hd]
    rw [hr, DecodedPacking.zero_numerator]
    simp
  let k := roundingScale T.fmt n d
  let p := 2^k.toNat
  let q := 2^(-k).toNat
  let D := x.toRat.2
  let X := x.toRat.1.natAbs
  let R := r.toRat.2
  let e := (r.toRat.1*(d : Int)-n*R).natAbs
  have hD : 0 < D := finite_denominator_positive x hx
  have hX : 0 < X := Int.natAbs_pos.mpr hx0
  have hspacing : D*p ≤ X*q := by
    change x.toRat.2*2^k.toNat ≤ x.toRat.1.natAbs*2^(-k).toNat
    by_cases hk : k ≤ Fl.floorLog2Rat x.toRat.1.natAbs x.toRat.2
    · simpa only [Nat.pow_zero, Nat.mul_one] using
        scaled_numerator_ge X D 0 k hX hD (by simpa using hk)
    · have he := RoundTrip.finite_nonzero_exponent_lower T x hx hx0
      let m : Int := 1 - (T.fmt.bias : Int) - T.fmt.sb
      let E := Fl.floorLog2Rat n.natAbs d
      have hkm : m < k := by change m ≤ Fl.floorLog2Rat x.toRat.1.natAbs x.toRat.2 at he; omega
      have hE : k ≤ E := by
        have h : k = max (E - T.fmt.sb) m := rfl
        by_cases hle : E - (T.fmt.sb : Int) ≤ m
        · rw [Int.max_eq_right hle] at h
          omega
        · rw [Int.max_eq_left (by omega : m ≤ E - (T.fmt.sb : Int))] at h
          omega
      have h := scaled_numerator_ge n.natAbs d 0 k (Int.natAbs_pos.mpr hn) hd (by simpa using hE)
      have h' : d*p ≤ n.natAbs*q := by simpa only [p, q, Nat.pow_zero, Nat.mul_one] using h
      have hb : n.natAbs*D ≤ X*d :=
        Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 8))
          (by simpa only [Nat.mul_assoc] using hs)
      change D*p ≤ X*q
      apply Nat.le_of_mul_le_mul_right _ hd
      calc
        D*p*d = (d*p)*D := by ac_rfl
        _ ≤ (n.natAbs*q)*D := Nat.mul_le_mul_right _ h'
        _ = (n.natAbs*D)*q := by ac_rfl
        _ ≤ (X*d)*q := Nat.mul_le_mul_right _ hb
        _ = X*q*d := by ac_rfl
  have herr : 2*e*q ≤ d*R*p := roundRat_half_spacing_abs T n d s hd hf
  have hscaled : 2*e*D ≤ X*d*R := by
    have hq : 0 < q := Nat.two_pow_pos (-k).toNat
    apply Nat.le_of_mul_le_mul_right _ hq
    calc
      _ = (2*e*q)*D := by ac_rfl
      _ ≤ (d*R*p)*D := Nat.mul_le_mul_right _ herr
      _ = (D*p)*(d*R) := by ac_rfl
      _ ≤ (X*q)*(d*R) := Nat.mul_le_mul_right _ hspacing
      _ = _ := by ac_rfl
  have htri := Int.natAbs_add_le (r.toRat.1*(d : Int)-n*R) (n*R)
  rw [Int.sub_add_cancel] at htri
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
  change r.toRat.1.natAbs*d ≤ e+n.natAbs*R at htri
  have hs' : 8*(n.natAbs*D) ≤ X*d := by
    simpa only [← Nat.mul_assoc] using hs
  have hsum : 8*(r.toRat.1.natAbs*D*d) ≤ 8*(e*D) + 8*(n.natAbs*D*R) := by
    simpa only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right D htri)
  have hb : 8*(n.natAbs*D*R) ≤ X*d*R := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right R hs'
  have he : 8*(e*D) ≤ 4*(X*d*R) := by
    have hh := Nat.mul_le_mul_left 4 hscaled
    simpa only [← Nat.mul_assoc, show (4 : Nat)*2 = 8 by decide] using hh
  apply Nat.le_of_mul_le_mul_right _ hd
  have hfinal : 8*(r.toRat.1.natAbs*D*d) ≤ 5*(X*d*R) := by omega
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hfinal

theorem compensated_numerator_sign {f : Fmt} (x h z : Fl f)
    (hx : x.isfinite = true) (hh : h.isfinite = true) (hz : z.isfinite = true)
    (hx0 : x.toRat.1 ≠ 0) (hhigh : 3*(h.toRat.2 : Int) ≤ 4*h.toRat.1)
    (hlow : 8*z.toRat.1.natAbs*x.toRat.2 ≤ 5*x.toRat.1.natAbs*z.toRat.2) :
    let n := x.toRat.1*h.toRat.1*(z.toRat.2 : Int) + z.toRat.1*((x.toRat.2*h.toRat.2 : Nat) : Int)
    n ≠ 0 ∧ decide (n < 0) = x.signbit := by
  let A := x.toRat.1
  let B := h.toRat.1
  let C := z.toRat.1
  let D : Int := x.toRat.2
  let E : Int := h.toRat.2
  let F : Int := z.toRat.2
  let n := A*B*F + C*(D*E)
  have hD : 0 < D := Int.natCast_pos.mpr (finite_denominator_positive x hx)
  have hE : 0 < E := Int.natCast_pos.mpr (finite_denominator_positive h hh)
  have hF : 0 < F := Int.natCast_pos.mpr (finite_denominator_positive z hz)
  have hAEF : 0 < (A.natAbs : Int)*E*F :=
    Int.mul_pos (Int.mul_pos (by omega) hE) hF
  change 3*E ≤ 4*B at hhigh
  have hH := Int.mul_le_mul_of_nonneg_right hhigh
    (Int.mul_nonneg (Int.natCast_nonneg A.natAbs) (Int.le_of_lt hF))
  have hH' : 6*((A.natAbs : Int)*E*F) ≤ 8*((A.natAbs : Int)*B*F) := by
    have hH := Int.mul_le_mul_of_nonneg_left hH (by decide : (0 : Int) ≤ 2)
    simpa only [E, B, ← Int.mul_assoc, show (2 : Int)*3 = 6 by decide,
      show (2 : Int)*4 = 8 by decide, Int.mul_right_comm] using hH
  have hL : 8*(C.natAbs : Int)*D ≤ 5*(A.natAbs : Int)*F := Int.ofNat_le.mpr hlow
  have hL := Int.mul_le_mul_of_nonneg_right hL (Int.le_of_lt hE)
  have hU := Int.mul_le_mul_of_nonneg_right (show C ≤ (C.natAbs : Int) by omega)
    (Int.mul_nonneg (Int.le_of_lt hD) (Int.le_of_lt hE))
  have hV := Int.mul_le_mul_of_nonneg_right (show -(C.natAbs : Int) ≤ C by omega)
    (Int.mul_nonneg (Int.le_of_lt hD) (Int.le_of_lt hE))
  have hL' : 8*((C.natAbs : Int)*(D*E)) ≤ 5*((A.natAbs : Int)*E*F) := by
    simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using hL
  rw [Int.neg_mul] at hV
  have hn : n ≠ 0 ∧ decide (n < 0) = x.signbit := by
    cases hs : x.signbit
    · have hA : 0 ≤ A := (finite_numerator_sign x hx).1 hs
      rw [Int.ofNat_natAbs_of_nonneg hA] at hH' hL' hAEF
      have hn' : 0 < n := by
        change 0 < A*B*F + C*(D*E)
        omega
      exact ⟨by omega, decide_eq_false (by omega)⟩
    · have hA : A ≤ 0 := (finite_numerator_sign x hx).2 hs
      rw [Int.ofNat_natAbs_of_nonpos hA, Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.neg_mul] at hH'
      rw [Int.ofNat_natAbs_of_nonpos hA, Int.neg_mul, Int.neg_mul] at hL' hAEF
      have hn' : n < 0 := by
        change A*B*F + C*(D*E) < 0
        omega
      exact ⟨by omega, decide_eq_true hn'⟩
  simpa only [n, A, B, C, D, E, F, Int.natCast_mul] using hn

theorem finish (T : FTy)
    (mul_exact : ∀ x y : FV T, x.isfinite = true → y.isfinite = true →
      FP.mul x y = Fl.roundRat (x.toRat.1*y.toRat.1) (x.toRat.2*y.toRat.2)
        (x.signbit != y.signbit))
    (fma_exact : ∀ x y z : FV T, x.isfinite = true → y.isfinite = true → z.isfinite = true →
      ∃ s : Bool, FP.fma x y z = Fl.roundRat
        (x.toRat.1*y.toRat.1*(z.toRat.2 : Int) + z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int))
        (x.toRat.2*y.toRat.2*z.toRat.2) s)
    (x hi lo : FV T) (hx : x.isfinite = true)
    (hh : hi.isfinite = true) (hl : lo.isfinite = true)
    (hx0 : x.toRat.1 ≠ 0) (hxb : x.toRat.1.natAbs ≤ x.toRat.2)
    (hhL : 3*(hi.toRat.2 : Int) ≤ 4*hi.toRat.1)
    (hhU : hi.toRat.1.natAbs ≤ 2*hi.toRat.2)
    (hlb : 8*lo.toRat.1.natAbs ≤ lo.toRat.2) :
    (FP.fma x hi (FP.mul x lo)).isfinite = true ∧
      (FP.fma x hi (FP.mul x lo)).signbit = x.signbit := by
  have hprec : 2 ≤ T.fmt.sb := by cases T <;> decide
  let z := FP.mul x lo
  let a := x.toRat.1
  let b := hi.toRat.1
  let D := x.toRat.2
  let E := hi.toRat.2
  let F := z.toRat.2
  let p := a*lo.toRat.1
  let q := D*lo.toRat.2
  let s := x.signbit != lo.signbit
  have hd := finite_denominator_positive x hx
  have he := finite_denominator_positive hi hh
  have hq := Nat.mul_pos hd (finite_denominator_positive lo hl)
  have hzb : 8*p.natAbs ≤ q := by
    change 8*(a*lo.toRat.1).natAbs ≤ q
    rw [Int.natAbs_mul, Nat.mul_left_comm 8]
    exact Nat.mul_le_mul hxb hlb
  have hz : z.isfinite = true := by
    rw [show z = Fl.roundRat p q s from mul_exact x lo hx hl]
    have hcap : p.natAbs < q*2^2 := by
      change 0 < q at hq
      change p.natAbs < q*4
      omega
    exact (round_error_below_pow T p q s 2 hq hprec hcap).1
  have hzRel : 8*z.toRat.1.natAbs*D ≤ 5*a.natAbs*F := by
    change (8*z.toRat.1.natAbs*D ≤ 5*a.natAbs*z.toRat.2)
    rw [show z = Fl.roundRat p q s from mul_exact x lo hx hl]
    apply round_small_relative T x hx hx0 p q s hq _ (by
      simpa only [← show z = Fl.roundRat p q s from mul_exact x lo hx hl] using hz)
    change 8*(a*lo.toRat.1).natAbs*D ≤ a.natAbs*q
    rw [Int.natAbs_mul, show 8*(a.natAbs*lo.toRat.1.natAbs)*D =
      (8*lo.toRat.1.natAbs)*(a.natAbs*D) by ac_rfl]
    simpa only [q, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      Nat.mul_le_mul_right (a.natAbs*D) hlb
  have hf := finite_denominator_positive z hz
  have hzB : z.toRat.1.natAbs ≤ F := by
    have h := Nat.le_trans hzRel (Nat.mul_le_mul_right F (Nat.mul_le_mul_left 5 hxb))
    have hb : z.toRat.1.natAbs*D ≤ F*D := by
      change 8*z.toRat.1.natAbs*D ≤ 5*D*F at h
      simp only [Nat.mul_assoc, Nat.mul_comm D F] at h
      omega
    exact Nat.le_of_mul_le_mul_right hb hd
  let N := a*b*(F : Int) + z.toRat.1*((D*E : Nat) : Int)
  let Q := D*E*F
  have hn := compensated_numerator_sign x hi z hx hh hz hx0 hhL hzRel
  change N ≠ 0 ∧ decide (N < 0) = x.signbit at hn
  have hcap : N.natAbs < Q*2^2 := by
    have h := Int.natAbs_add_le (a*b*(F : Int)) (z.toRat.1*((D*E : Nat) : Int))
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
    have h₁ : a.natAbs*b.natAbs*F ≤ 2*Q := by
      simpa only [Q, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        Nat.mul_le_mul_right F (Nat.mul_le_mul hxb hhU)
    have h₂ : z.toRat.1.natAbs*(D*E) ≤ Q := by
      simpa only [Q, Nat.mul_comm] using Nat.mul_le_mul_right (D*E) hzB
    have hq : 0 < Q := Nat.mul_pos (Nat.mul_pos hd he) hf
    change N.natAbs ≤ a.natAbs*b.natAbs*F + z.toRat.1.natAbs*(D*E) at h
    omega
  obtain ⟨t, ht⟩ := fma_exact x hi z hx hh hz
  change FP.fma x hi z = Fl.roundRat N Q t at ht
  change (FP.fma x hi z).isfinite = true ∧ (FP.fma x hi z).signbit = x.signbit
  rw [ht]
  have hQ := Nat.mul_pos (Nat.mul_pos hd he) hf
  refine ⟨(round_error_below_pow T N Q t 2 hQ hprec hcap).1, ?_⟩
  rw [RationalRounding.roundRat_sign T N Q t hQ, ite_eq_right hn.1]
  exact hn.2

end JuliaLean.Proofs.base.special.exp.Expm1Bounds
