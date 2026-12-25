import JuliaLean.Proofs.Search.roundints.SandwichPart2
import JuliaLean.Proofs.RemainingGaps.Arithmetic.RoundTrip

namespace JuliaLean.Proofs.Search.roundints.Rounding

open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.MathCov.FP
open JuliaLean.FloatFuncs (Mode)
open JuliaLean.MathCov.FloatFuncs

open SandwichPart2 in
open JuliaLean.Proofs.base.float (good_fty) in
open JuliaLean.Proofs.base.float.FloatRoundDirections in
private theorem exactRound_representable
    (T : JuliaLean.base.float.FTy) (x : JuliaLean.base.float.FV T) (mode : Mode)
    (hx : x.isfinite = true) :
    ∃ y : JuliaLean.base.float.FV T, y.isfinite = true ∧
      y.key = JuliaLean.FloatFuncs.exactRound x.toRat.1 x.toRat.2 mode * (T.fmt.den : Int) := by
  let n := x.toRat.1
  let d := x.toRat.2
  let z := JuliaLean.FloatFuncs.exactRound n d mode
  have hd := (Fl.toRat_key (good_fty T) x hx).1
  have hdI : 0 < (d : Int) := Int.natCast_pos.mpr hd
  have he := Int.mul_ediv_add_emod n (d : Int)
  have hrem := Int.emod_lt_of_pos n hdI
  have hrem0 := Int.emod_nonneg n (Int.ne_of_gt hdI)
  have hceil : -((-n) / (d : Int)) =
      JuliaLean.FloatFuncs.exactRound n d .Up := by
    change -((-n) / (d : Int)) =
      (if n % (d : Int) = 0 then n / (d : Int) else n / (d : Int) + 1)
    by_cases h : n % (d : Int) = 0
    · rw [if_pos h]
      have heq : -n = -(n / (d : Int)) * (d : Int) := by
        rw [Int.neg_mul, Int.mul_comm]
        omega
      rw [heq, Int.mul_ediv_cancel _ (Int.ne_of_gt hdI), Int.neg_neg]
    · rw [if_neg h]
      have hlo : (-(n / (d : Int)) - 1) * (d : Int) ≤ -n := by
        rw [Int.sub_mul, Int.neg_mul, Int.one_mul, Int.mul_comm (n / (d : Int))]
        omega
      have hhi : -n < -(n / (d : Int)) * (d : Int) := by
        rw [Int.neg_mul, Int.mul_comm]
        omega
      have hlo' := (Int.le_ediv_iff_mul_le hdI).mpr hlo
      have hhi' := (Int.ediv_lt_iff_lt_mul hdI).mpr hhi
      omega
  have hfloor : JuliaLean.FloatFuncs.exactRound n d .Down = n / (d : Int) := by
    change (if n % (d : Int) = 0 then n / (d : Int) else n / (d : Int)) = n / (d : Int)
    exact ite_self _
  have hupper : JuliaLean.FloatFuncs.exactRound n d .Up ≤ n / (d : Int) + 1 := by
    change (if n % (d : Int) = 0 then n / (d : Int) else n / (d : Int) + 1) ≤ _
    split <;> omega
  obtain ⟨hl, hh⟩ := sw_exactRound_sandwich n d mode
  rw [hfloor] at hl
  by_cases h : z = n / (d : Int)
  · exact ⟨JuliaLean.base.float.round_Down_llvm x, (roundDown_finite_key x hx).1,
      (roundDown_finite_key x hx).2.trans (congrArg (· * (T.fmt.den : Int)) h.symm)⟩
  · have hz : z = JuliaLean.FloatFuncs.exactRound n d .Up := by
      change n / (d : Int) ≤ z at hl
      change z ≤ JuliaLean.FloatFuncs.exactRound n d .Up at hh
      omega
    exact ⟨JuliaLean.base.float.round_Up_llvm x, (roundUp_finite_key x hx).1,
      (roundUp_finite_key x hx).2.trans (congrArg (· * (T.fmt.den : Int)) (hceil.trans hz.symm))⟩

open SandwichPart2 in
open JuliaLean.Proofs.base.float (convertFloat_eq roundRat_zeroSign_irrel good_fty) in
open JuliaLean.Proofs.base.float.FloatRoundDirections in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem roundI_exact_of_backend (T : JuliaLean.base.float.FTy)
    (x : JuliaLean.base.float.FV T) (mode : Mode) (backend : Rounding)
    (hx : x.isfinite = true)
    (hb : ∀ X, Float.F64.round X backend = JuliaLean.FloatFuncs.roundF X mode) :
    let y : JuliaLean.base.float.FV T :=
      Fl.convert (Fl.ofF64 (Float.F64.round (Fl.toF64 (Fl.convert x)) backend))
    y.isfinite = true ∧
      y.toRat.1 = JuliaLean.FloatFuncs.exactRound x.toRat.1 x.toRat.2 mode * (y.toRat.2 : Int) := by
  let w : FV .f64 := JuliaLean.base.float.convertFloat .f64 x
  have hw := widen64_finite_key x hx
  let z := JuliaLean.FloatFuncs.exactRound x.toRat.1 x.toRat.2 mode
  obtain ⟨target, ht, htk⟩ := exactRound_representable T x mode hx
  have hround : JuliaLean.FloatFuncs.exactRound w.toRat.1 w.toRat.2 mode = z := by
    obtain ⟨hdx, hkx⟩ := Fl.toRat_key (good_fty T) x hx
    obtain ⟨hdw, hkw⟩ := Fl.toRat_key (sw_good .f64) w hw.1
    have hd1 := Int.natCast_pos.mpr hdx
    have hd2 := Int.natCast_pos.mpr hdw
    let D := T.fmt.den
    let E := (FTy.fmt .f64).den
    have hd3 : 0 < (D : Int) := Int.natCast_pos.mpr T.fmt.den_pos
    have hd4 : 0 < (E : Int) := Int.natCast_pos.mpr (FTy.fmt .f64).den_pos
    have ha : (x.key * E) * (x.toRat.2 : Int) = x.toRat.1 * ((D : Int) * E) := by
      rw [Int.mul_right_comm, ← hkx, Int.mul_assoc]
    have hb' : (w.key * D) * (w.toRat.2 : Int) = w.toRat.1 * ((D : Int) * E) := by
      rw [Int.mul_right_comm, ← hkw, Int.mul_assoc, Int.mul_comm (E : Int)]
    have he := (rational_order_scale _ _ _ _ _ _ _
      hd1 hd2 (Int.mul_pos hd3 hd4) ha hb').mp (Int.le_of_eq hw.2.symm)
    have he' := (rational_order_scale _ _ _ _ _ _ _
      hd2 hd1 (Int.mul_pos hd3 hd4) hb' ha).mp (Int.le_of_eq hw.2)
    exact Int.le_antisymm (sw_exactRound_cross_mono _ _ _ _ hdw hdx he' mode)
      (sw_exactRound_cross_mono _ _ _ _ hdx hdw he mode)
  let u : JuliaLean.base.float.FV .f64 := Fl.ofF64 (Float.F64.round (Fl.toF64 w) backend)
  have hu : u.isfinite = true ∧ u.toRat.1 = z * (u.toRat.2 : Int) := by
    dsimp only [u]
    rw [hb, ← sw_roundM, sw_ofF64_toF64, ← hround]
    exact sw_roundM_exact w mode hw.1
  have hnarrow : (Fl.convert (Fl.ofF64 (Float.F64.round (Fl.toF64 (Fl.convert x)) backend)) :
      JuliaLean.base.float.FV T) = JuliaLean.base.float.convertFloat T
        (S := JuliaLean.base.float.FTy.f64) u := by
    have hwiden : w = (Fl.convert x : Fl double) :=
      convertFloat_eq .f64 x
    dsimp only [u]
    rw [hwiden]
    exact (convertFloat_eq T (S := .f64) _).symm
  dsimp only
  rw [hnarrow]
  by_cases hT : T = .f64
  · subst T
    rw [convertFloat_eq, sw_convert_same]
    exact hu
  · have hfmt : T.fmt ≠ (JuliaLean.base.float.FTy.fmt .f64) := by
      cases T <;> first | decide | contradiction
    rw [convert_integral_ne (S := JuliaLean.base.float.FTy.f64) (T := T)
      u hu.1 hfmt z (sw_key_of_integral (T := .f64) u hu.1 z hu.2)]
    obtain ⟨m, i, j, hr, _, _, _⟩ := Fl.toRat_cases (good_fty T) target ht
    have hd := congrArg Prod.snd hr
    have hz := integral_rat target ht z htk
    have rep (sign : Bool) : (Fl.roundRat z 1 sign : JuliaLean.base.float.FV T).isfinite = true ∧
        (Fl.roundRat z 1 sign : JuliaLean.base.float.FV T).key = z * (T.fmt.den : Int) := by
      by_cases hz0 : z = 0
      · rw [hz0]
        simpa only [Fl.roundRat, beq_iff_eq, show (1 : Nat) ≠ 0 by decide, ite_false,
          ite_true, Int.zero_mul] using Fl.zero_spec (good_fty T) sign
      · have hrep := JuliaLean.Proofs.RemainingGaps.RoundTrip.roundRat_toRat_base T target ht
        rw [hz, hd, roundRat_int_scale] at hrep
        rw [roundRat_zeroSign_irrel z 1 sign target.signbit hz0, hrep]
        exact ⟨ht, htk⟩
    exact ⟨(rep u.signbit).1, integral_rat _ (rep u.signbit).1 z (rep u.signbit).2⟩

theorem roundM_exact_intrinsic (T : FTy) (x : FV T) (m : Mode)
    (hx : x.isfinite = true) (hm : m = .Nearest ∨ m = .ToZero ∨ m = .Up ∨ m = .Down) :
    (roundM x m).isfinite = true ∧
      (roundM x m).toRat.1 = JuliaLean.FloatFuncs.exactRound x.toRat.1 x.toRat.2 m *
        ((roundM x m).toRat.2 : Int) := by
  rcases hm with rfl | rfl | rfl | rfl
  · cases T <;> first
      | exact roundI_exact_of_backend .f16 x .Nearest .RoundNearest hx (fun _ => rfl)
      | exact roundI_exact_of_backend .f32 x .Nearest .RoundNearest hx (fun _ => rfl)
      | exact roundI_exact_of_backend .f64 x .Nearest .RoundNearest hx (fun _ => rfl)
  · cases T <;> first
      | exact roundI_exact_of_backend .f16 x .ToZero .RoundToZero hx (fun _ => rfl)
      | exact roundI_exact_of_backend .f32 x .ToZero .RoundToZero hx (fun _ => rfl)
      | exact roundI_exact_of_backend .f64 x .ToZero .RoundToZero hx (fun _ => rfl)
  · cases T <;> first
      | exact roundI_exact_of_backend .f16 x .Up .RoundUp hx (fun _ => rfl)
      | exact roundI_exact_of_backend .f32 x .Up .RoundUp hx (fun _ => rfl)
      | exact roundI_exact_of_backend .f64 x .Up .RoundUp hx (fun _ => rfl)
  · cases T <;> first
      | exact roundI_exact_of_backend .f16 x .Down .RoundDown hx (fun _ => rfl)
      | exact roundI_exact_of_backend .f32 x .Down .RoundDown hx (fun _ => rfl)
      | exact roundI_exact_of_backend .f64 x .Down .RoundDown hx (fun _ => rfl)

open SandwichPart2 in
theorem roundM_exact_fromZero (T : FTy) (x : FV T) (hx : x.isfinite = true) :
    (roundM x .FromZero).isfinite = true ∧
      (roundM x .FromZero).toRat.1 =
        JuliaLean.FloatFuncs.exactRound x.toRat.1 x.toRat.2 .FromZero *
          ((roundM x .FromZero).toRat.2 : Int) := by
  obtain ⟨m, i, j, hr, _, _, _⟩ := Fl.toRat_cases (sw_good T) x hx
  cases hs : x.signbit
  · have hs' : ¬ x.toRat.1 < 0 := by
      rw [hr, hs]
      exact Int.not_lt.mpr (Int.natCast_nonneg _)
    have he : JuliaLean.FloatFuncs.exactRound x.toRat.1 x.toRat.2 .FromZero =
        JuliaLean.FloatFuncs.exactRound x.toRat.1 x.toRat.2 .Up := by
      simp only [JuliaLean.FloatFuncs.exactRound, hs', ite_false]
    rw [he]
    simpa only [roundM, hs, Bool.false_eq_true, ite_false] using
      roundM_exact_intrinsic T x .Up hx (Or.inr (Or.inr (Or.inl rfl)))
  · have hs' : x.toRat.1 ≤ 0 := by
      rw [hr, hs]
      exact Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)
    have he : JuliaLean.FloatFuncs.exactRound x.toRat.1 x.toRat.2 .FromZero =
        JuliaLean.FloatFuncs.exactRound x.toRat.1 x.toRat.2 .Down := by
      rcases Int.lt_or_eq_of_le hs' with hn | hn
      · simp only [JuliaLean.FloatFuncs.exactRound, hn, ite_true]
      · simp only [JuliaLean.FloatFuncs.exactRound, hn, Int.zero_emod, ite_true]
    rw [he]
    simpa only [roundM, hs, ite_true] using
      roundM_exact_intrinsic T x .Down hx (Or.inr (Or.inr (Or.inr rfl)))

open SandwichPart2 in
theorem roundM_exact_tiesAway_of_integral (T : FTy) (x : FV T)
    (hx : x.isfinite = true) (hint : x.toRat.1 % (x.toRat.2 : Int) = 0) :
    (roundM x .NearestTiesAway).isfinite = true ∧
      (roundM x .NearestTiesAway).toRat.1 =
        JuliaLean.FloatFuncs.exactRound x.toRat.1 x.toRat.2 .NearestTiesAway *
          ((roundM x .NearestTiesAway).toRat.2 : Int) := by
  let z := x.toRat.1 / (x.toRat.2 : Int)
  let y := roundM x .ToZero
  have hxz : x.toRat.1 = z * (x.toRat.2 : Int) :=
    (Int.ediv_mul_cancel_of_emod_eq_zero hint).symm
  have hy : y.isfinite = true ∧ y.toRat.1 = z * (y.toRat.2 : Int) := by
    simpa only [JuliaLean.FloatFuncs.exactRound, hint, ite_true] using
      roundM_exact_intrinsic T x .ToZero hx (Or.inr (Or.inl rfl))
  have he : eq x y = true := by
    change Fl.eq x y = true
    rw [Fl.eq_key (Fl.isnan_of_finite hx) (Fl.isnan_of_finite hy.1),
      sw_key_of_integral (T := T) x hx z hxz, sw_key_of_integral (T := T) y hy.1 z hy.2]
    exact decide_eq_true rfl
  simp only [roundM, show eq x (trunc x) = true from he, ite_true,
    JuliaLean.FloatFuncs.exactRound, hint]
  exact hy

end JuliaLean.Proofs.Search.roundints.Rounding
