import JuliaLean.Proofs.base.div.gaps

namespace JuliaLean.Proofs.RemainingGaps

open JuliaLean JuliaLean.Promotion

/-! General rational representation lemmas for the directed-division obligation. -/

theorem finite_denominator_positive {f : Fmt} (x : Fl f)
    (h : x.isfinite = true) : 0 < x.toRat.2 := by
  simp only [Fl.toRat, h, Bool.not_true, Bool.false_eq_true, ite_false]
  split <;> split <;> dsimp
  all_goals first | exact Nat.zero_lt_succ _ | exact Nat.pow_pos (by decide)

theorem finite_numerator_sign {f : Fmt} (x : Fl f)
    (h : x.isfinite = true) :
    (x.signbit = false → 0 ≤ x.toRat.1) ∧
    (x.signbit = true → x.toRat.1 ≤ 0) := by
  constructor
  · intro hs
    simp only [Fl.toRat, h, Bool.not_true, Bool.false_eq_true, ite_false,
      hs]
    split <;> split <;> dsimp
    all_goals first
      | exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      | exact Int.natCast_nonneg _
  · intro hs
    simp only [Fl.toRat, h, Bool.not_true, Bool.false_eq_true, ite_false,
      hs, ite_true]
    split <;> split <;> dsimp
    all_goals first
      | exact Int.mul_nonpos_of_nonpos_of_nonneg
          (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
      | exact Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)

theorem zero_exponent_zero_fraction_is_zero {f : Fmt} (x : Fl f)
    (he : x.expField = 0) (hm : x.frac = 0) : x.iszero = true := by
  apply beq_iff_eq.mpr
  change x.toBits % 2 ^ (f.eb + f.sb) = 0
  rw [Nat.add_comm f.eb f.sb, Nat.pow_add, Nat.mod_mul]
  change x.frac + 2 ^ f.sb * x.expField = 0
  simp [he, hm]

theorem nonzero_significand {f : Fmt} (x : Fl f) (hz : x.iszero = false) :
    0 < x.frac + (if x.expField = 0 then 0 else 2 ^ f.sb) := by
  split
  · rename_i he
    have hf : x.frac ≠ 0 := by
      intro hm
      have := zero_exponent_zero_fraction_is_zero x he hm
      simp [hz] at this
    omega
  · exact Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (Nat.le_add_left _ _)

theorem finite_nonzero_numerator {f : Fmt} (x : Fl f)
    (hf : x.isfinite = true) (hz : x.iszero = false) : x.toRat.1 ≠ 0 := by
  let m := x.frac + (if x.expField == 0 then 0 else 2 ^ f.sb)
  let p : Int := if x.expField == 0 then 1 - (f.bias : Int) - f.sb
    else (x.expField : Int) - f.bias - f.sb
  have hm : (m : Int) ≠ 0 :=
    Int.natCast_ne_zero_iff_pos.mpr (by
      simpa only [m, beq_iff_eq] using nonzero_significand x hz)
  have hs : (if x.signbit then -(m : Int) else (m : Int)) ≠ 0 := by
    split
    · exact Int.neg_ne_zero.mpr hm
    · exact hm
  change (if !x.isfinite then (0, 0) else
    if p ≥ 0 then ((if x.signbit then -(m : Int) else (m : Int)) *
      (2 ^ p.toNat : Nat), 1)
    else (if x.signbit then -(m : Int) else (m : Int), 2 ^ (-p).toNat)).1 ≠ 0
  simp only [hf, Bool.not_true, Bool.false_eq_true, ite_false]
  by_cases hp : p ≥ 0
  · rw [ite_eq_left hp]
    exact Int.mul_ne_zero hs
      (Int.natCast_ne_zero_iff_pos.mpr (Nat.pow_pos (by decide)))
  · rw [ite_eq_right hp]
    exact hs

open JuliaLean.Proofs.base.div.gaps

theorem quotient_denominator_positive (T : JuliaLean.base.float.FTy)
    (x y : JuliaLean.base.float.FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : y.iszero = false) :
    0 < (quotParts x y).2 := by
  have hxd : (0 : Int) < x.toRat.2 := by
    exact Int.natCast_pos.mpr (finite_denominator_positive x hx)
  have hyn := finite_nonzero_numerator y hy hz
  have hd : (x.toRat.2 : Int) * y.toRat.1 ≠ 0 :=
    Int.mul_ne_zero (by omega) hyn
  simp only [quotParts]
  split <;> dsimp <;> omega

/-- The normalized pair denotes the original quotient by cross multiplication. -/
theorem quotient_cross_product (T : JuliaLean.base.float.FTy)
    (x y : JuliaLean.base.float.FV T) :
    (quotParts x y).1 * ((x.toRat.2 : Int) * y.toRat.1) =
      (x.toRat.1 * (y.toRat.2 : Int)) * (quotParts x y).2 := by
  simp only [quotParts]
  split <;> dsimp <;> simp [Int.neg_mul, Int.mul_neg]

/-- Independent interval characterization of the floor used by the contract. -/
theorem floor_quotient_bounds (n d : Int) (hd : 0 < d) :
    n.fdiv d * d ≤ n ∧ n < (n.fdiv d + 1) * d := by
  constructor
  · simpa only [Int.mul_comm] using (Int.mul_fdiv_self_le (x := n) hd)
  · exact Int.lt_fdiv_add_one_mul_self n hd

/-- Independent interval characterization of the ceiling used by the contract. -/
theorem ceiling_quotient_bounds (n d : Int) (hd : 0 < d) :
    (ratCeil n d - 1) * d < n ∧ n ≤ ratCeil n d * d := by
  obtain ⟨hlo, hhi⟩ := floor_quotient_bounds (-n) d hd
  simp only [ratCeil, Int.sub_mul, Int.add_mul, Int.neg_mul, Int.one_mul] at *
  constructor <;> omega

end JuliaLean.Proofs.RemainingGaps
