import JuliaLean.Proofs.RemainingGaps.Arithmetic.RatError

namespace JuliaLean.Proofs.base.twiceprecision

open JuliaLean.Promotion (Fl)
open JuliaLean.base.float JuliaLean.Proofs.RemainingGaps

/-- Rounding a rational in the normal range to Float64 incurs a relative
error of at most `2⁻⁵³`. -/
theorem round64_relativeError (n : Int) (d : Nat) (s : Bool)
    (hn : n ≠ 0) (hd : 0 < d)
    (he : -1022 ≤ Fl.floorLog2Rat n.natAbs d)
    (hf : (Fl.roundRat n d s : FV .f64).isfinite = true) :
    let r := (Fl.roundRat n d s : FV .f64).toRat
    2^53 * (r.1 * (d : Int) - n * r.2).natAbs ≤ n.natAbs * r.2 := by
  let k := RationalError.roundingScale FTy.f64.fmt n d
  let r := (Fl.roundRat n d s : FV .f64).toRat
  let Δ := (r.1 * (d : Int) - n * r.2).natAbs
  let A := 2 ^ (-k).toNat
  let B := 2 ^ k.toNat
  have hk : k + 52 ≤ Fl.floorLog2Rat n.natAbs d := by
    change max (Fl.floorLog2Rat n.natAbs d - 52) (-1074) + 52 ≤ _
    rw [Int.max_def]
    split <;> omega
  have hmag : (d * B) * 2^52 ≤ n.natAbs * A :=
    RationalScale.scaled_numerator_ge n.natAbs d 52 k (by omega) hd hk
  have herr : 2 * Δ * A ≤ d * r.2 * B :=
    RationalError.roundRat_half_spacing_abs .f64 n d s hd hf
  have h₁ : (2^53 * Δ) * A ≤ ((d * B) * 2^52) * r.2 := by
    have hp : 2^52 * 2 = (2^53 : Nat) := by decide
    have hL : 2^52 * (2 * Δ * A) = (2^53 * Δ) * A := by
      simp only [← Nat.mul_assoc, hp]
    have hR : 2^52 * (d * r.2 * B) = ((d * B) * 2^52) * r.2 := by ac_rfl
    have hmul := Nat.mul_le_mul_left (2^52) herr
    change 2^52 * (2 * Δ * A) ≤ 2^52 * (d * r.2 * B) at hmul
    rwa [hL, hR] at hmul
  have h₂ : ((d * B) * 2^52) * r.2 ≤ (n.natAbs * r.2) * A := by
    rw [Nat.mul_right_comm n.natAbs r.2 A]
    exact Nat.mul_le_mul_right r.2 hmag
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans h₁ h₂) (Nat.two_pow_pos _)

theorem round64_magnitudeError (n : Int) (d : Nat) (s : Bool)
    (hn : n ≠ 0) (hd : 0 < d) (he : -1022 ≤ Fl.floorLog2Rat n.natAbs d)
    (hf : (Fl.roundRat n d s : FV .f64).isfinite = true) :
    let r := (Fl.roundRat n d s : FV .f64).toRat
    2^53 * (r.1.natAbs * d - n.natAbs * r.2) ≤ n.natAbs * r.2 := by
  let r := (Fl.roundRat n d s : FV .f64).toRat
  have h := round64_relativeError n d s hn hd he hf
  change 2^53 * (r.1 * (d : Int) - n * r.2).natAbs ≤ n.natAbs * r.2 at h
  have ht := Int.natAbs_add_le (r.1 * (d : Int) - n * r.2) (n * (r.2 : Int))
  rw [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at ht
  change 2^53 * (r.1.natAbs * d - n.natAbs * r.2) ≤ n.natAbs * r.2
  exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) h

end JuliaLean.Proofs.base.twiceprecision
