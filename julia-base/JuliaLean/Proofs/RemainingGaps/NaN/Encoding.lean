import JuliaLean.Runtime.Float

namespace JuliaLean.Proofs.RemainingGaps.NaNEncoding

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov

set_option maxRecDepth 4096

theorem payload_bounds {f : Fmt} (x : Fl f) (h : x.isnan = true) :
    x.expField = f.emax ∧ 0 < x.frac ∧ x.frac < 2 ^ f.sb := by
  have hh : x.expField = f.emax ∧ x.frac ≠ 0 := by simpa [Fl.isnan] using h
  exact ⟨hh.1, by have := hh.2; omega, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

theorem abs_nan (T : FTy) (x : FV T) (h : x.isnan = true) :
    (FP.abs x).isnan = true := by
  have hb := x.bits.isLt
  cases T <;>
    simp [FP.abs, Fl.isnan, Fl.expField, Fl.frac, Fl.ofBits, Fl.toBits,
      Fl.magnitude, FTy.fmt, Fmt.width, Fmt.emax, half, single, double] at * <;> omega

theorem nan_eq_false {f : Fmt} (x y : Fl f) (h : x.isnan = true) :
    Fl.eq x y = false := by simp [Fl.eq, h]

theorem nan_lt_false {f : Fmt} (x y : Fl f) (h : x.isnan = true) :
    Fl.lt x y = false := by simp [Fl.lt, h]

theorem lt_nan_false {f : Fmt} (x y : Fl f) (h : y.isnan = true) :
    Fl.lt x y = false := by simp [Fl.lt, h]

theorem nan_le_false {f : Fmt} (x y : Fl f) (h : x.isnan = true) :
    Fl.le x y = false := by simp [Fl.le, Fl.lt, Fl.eq, h]

theorem le_nan_false {f : Fmt} (x y : Fl f) (h : y.isnan = true) :
    Fl.le x y = false := by simp [Fl.le, Fl.lt, Fl.eq, h]

theorem ofBits_toBits {f : Fmt} (x : Fl f) : Fl.ofBits x.toBits = x := by
  cases x with
  | mk b =>
    apply congrArg Fl.mk
    apply Fin.ext
    exact Nat.mod_eq_of_lt b.isLt

theorem nan_of_payload (T : FTy) (s : Bool) (p : Nat)
    (hp : 0 < p) (hbound : p < 2 ^ T.fmt.sb) :
    (Fl.ofBits ((if s then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) +
      T.fmt.emax * 2 ^ T.fmt.sb + p) : FV T).isnan = true := by
  cases T <;> cases s <;>
    simp [Fl.isnan, Fl.expField, Fl.frac, Fl.ofBits, Fl.toBits,
      FTy.fmt, Fmt.width, Fmt.emax, half, single, double] at * <;> omega

/-- Every supported widening or narrowing preserves NaN classification, including
signaling encodings and payloads truncated to zero before setting the quiet bit. -/
theorem convert_nan (S T : FTy) (x : FV S) (h : x.isnan = true) :
    (Fl.convert x : FV T).isnan = true := by
  by_cases heq : T = S
  · subst T
    simpa only [Fl.convert, BEq.rfl, ite_true, ofBits_toBits] using h
  · have hfmt : T.fmt ≠ S.fmt := by
      cases S <;> cases T <;> simp_all [FTy.fmt, half, single, double]
    let p := if T.fmt.sb ≥ S.fmt.sb then x.frac * 2 ^ (T.fmt.sb - S.fmt.sb)
      else x.frac / 2 ^ (S.fmt.sb - T.fmt.sb)
    have hfrac := (payload_bounds x h).2.2
    have hp : p < 2 ^ T.fmt.sb := by
      cases S <;> cases T <;>
        simp [p, FTy.fmt, half, single, double] at * <;> omega
    have hquiet : 2 ^ (T.fmt.sb - 1) < 2 ^ T.fmt.sb := by
      cases T <;> decide
    have hnonzero : 0 < p ||| 2 ^ (T.fmt.sb - 1) :=
      Nat.or_pos_iff.mpr (Or.inr (Nat.pow_pos (by decide)))
    have hmax : p ||| 2 ^ (T.fmt.sb - 1) < 2 ^ T.fmt.sb :=
      Nat.or_lt_two_pow hp hquiet
    simp only [Fl.convert, beq_iff_eq, hfmt, ite_false, h, ite_true]
    exact nan_of_payload T x.signbit _ hnonzero hmax

theorem magnitude_parts {f : Fmt} (x : Fl f) :
    x.magnitude = x.frac + 2 ^ f.sb * x.expField := by
  change x.toBits % 2 ^ (f.eb + f.sb) =
    x.toBits % 2 ^ f.sb + 2 ^ f.sb * (x.toBits / 2 ^ f.sb % 2 ^ f.eb)
  rw [Nat.add_comm f.eb f.sb, Nat.pow_add, Nat.mod_mul]

theorem copysign_nan (T : FTy) (x y : FV T) (h : x.isnan = true) :
    (FP.copysign x y).isnan = true := by
  have hp := payload_bounds x h
  simp only [FP.copysign, magnitude_parts, hp.1]
  simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, Nat.mul_comm] using
    nan_of_payload T y.signbit x.frac hp.2.1 hp.2.2

end JuliaLean.Proofs.RemainingGaps.NaNEncoding
