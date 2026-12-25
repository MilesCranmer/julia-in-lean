import JuliaLean.Proofs.RemainingGaps.Division.ToFloat.Units
import JuliaLean.Proofs.RemainingGaps.Division.PhaseBasics

namespace JuliaLean.Proofs.RemainingGaps

open JuliaLean JuliaLean.base.float
open JuliaLean.Promotion (Fl Fmt)

namespace RemainderLoop

/-- A finite encoding is strictly below the next power of two above the top
finite binade, when measured in minimum-subnormal units. -/
theorem finite_units_bound (T : FTy) (x : FV T) (hf : x.isfinite = true) :
    dyadicUnits x < 2 ^ (T.fmt.emax + T.fmt.sb - 1) := by
  have hraw : x.expField < 2 ^ T.fmt.eb := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hne : x.expField ≠ T.fmt.emax := by simpa only [Fl.isfinite, bne_iff_ne] using hf
  have hemp : 1 < T.fmt.emax := by cases T <;> decide
  have hfinite : x.expField < T.fmt.emax := by
    have hp := Nat.two_pow_pos T.fmt.eb
    unfold JuliaLean.Promotion.Fmt.emax at hne ⊢
    omega
  have hfrac : x.frac < 2 ^ T.fmt.sb := Nat.mod_lt _ (Nat.two_pow_pos _)
  unfold dyadicUnits
  by_cases he : x.expField = 0
  · simp only [he, ite_true, Nat.add_zero, Nat.zero_sub, Nat.pow_zero, Nat.mul_one]
    exact Nat.lt_of_lt_of_le hfrac (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [ite_eq_right he]
    have hm : x.frac + 2 ^ T.fmt.sb < 2 ^ (T.fmt.sb + 1) := by rw [Nat.pow_succ]; omega
    have hp := Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos (x.expField - 1))
    rw [← Nat.pow_add] at hp
    exact Nat.lt_of_lt_of_le hp (Nat.pow_le_pow_right (by decide) (by omega))

theorem reconstruction_bound_of_units (T : FTy) (n e : Nat) (hn : 0 < n)
    (hb : n * 2 ^ e < 2 ^ (T.fmt.emax + T.fmt.sb - 1)) :
    e + n.log2 + 1 < T.fmt.emax + T.fmt.sb := by
  have hnlo : 2 ^ n.log2 ≤ n := (Nat.le_log2 (by omega)).mp (Nat.le_refl _)
  have hp := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (2 ^ e) hnlo) hb
  rw [← Nat.pow_add] at hp
  have hh := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hp
  omega

/-- Any positive significand whose intended units lie below a finite input's
units reconstructs without overflow. -/
theorem to_float_units_below (T : FTy) {s : IntTy} (n : JInt T.uintTy) (ep : JInt s)
    (hn : 0 < n.val.toNat) (hbits : n.val.toNat < 2 ^ (T.fmt.sb + 1))
    (hep : 0 ≤ ep.val) (y : FV T) (hy : y.isfinite = true)
    (hbelow : n.val.toNat * 2 ^ ep.val.toNat < dyadicUnits y) :
    let r := _to_float n ep
    r.isfinite = true ∧ r.signbit = false ∧
      dyadicUnits r = n.val.toNat * 2 ^ ep.val.toNat := by
  apply to_float_units T n ep hn hbits hep
  exact reconstruction_bound_of_units T _ _ hn
    (Nat.lt_trans hbelow (finite_units_bound T y hy))

/-- The zero exit and positive reconstruction share one exact unit contract. -/
theorem finish_remainder_units (T : FTy) {s : IntTy} (n : JInt T.uintTy) (ep : JInt s)
    (hbits : n.val.toNat < 2 ^ (T.fmt.sb + 1))
    (hep : 0 ≤ ep.val) (y : FV T) (hy : y.isfinite = true)
    (hbelow : n.val.toNat * 2 ^ ep.val.toNat < dyadicUnits y) :
    let r := if JuliaLean.base.int.eq n (JuliaLean.base.int.lit T.uintTy 0)
      then zero_float T else _to_float n ep
    r.isfinite = true ∧ r.signbit = false ∧
      dyadicUnits r = n.val.toNat * 2 ^ ep.val.toNat := by
  dsimp only
  rw [unsigned_eq (float_unsigned T), unsigned_zero_nat (float_unsigned T)]
  by_cases hz : n.val.toNat = 0
  · simp only [hz, decide_true, ite_true, Nat.zero_mul]
    exact zero_float_units T
  · simp only [hz, decide_false, Bool.false_eq_true, ite_false]
    exact to_float_units_below T n ep (by omega) hbits hep y hy hbelow

end RemainderLoop
end JuliaLean.Proofs.RemainingGaps
