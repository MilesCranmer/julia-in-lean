import JuliaLean.Proofs.RemainingGaps.Arithmetic

namespace JuliaLean.Proofs.RemainingGaps.RationalRounding

open JuliaLean JuliaLean.Promotion

/-- The two IEEE models use the same exact nearest-integer primitive. -/
theorem roundQuotient_models_agree (n d : Nat) :
    Float.F64.roundQuotient n d = Fl.roundQuotient n d := rfl

/-- Nearest-integer rounding selects one of the two adjacent integral bounds. -/
theorem roundQuotient_adjacent (n d : Nat) :
    Fl.roundQuotient n d = n / d ∨ Fl.roundQuotient n d = n / d + 1 := by
  simp only [Fl.roundQuotient]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Multiples of a positive denominator are represented without rounding. -/
theorem roundQuotient_exact (q d : Nat) (hd : 0 < d) :
    Fl.roundQuotient (q * d) d = q := by
  simp [Fl.roundQuotient, Nat.mul_div_cancel q hd, Nat.ne_of_lt hd]

/-- Rounding error is at most half the denominator; this uses integer
inequalities and is valid independently of any floating-point format. -/
theorem roundQuotient_half_error (n d : Nat) (hd : 0 < d) :
    2 * n ≤ (2 * Fl.roundQuotient n d + 1) * d ∧
    2 * Fl.roundQuotient n d * d ≤ 2 * n + d := by
  have hr : n % d < d := Nat.mod_lt n hd
  have he : n = n / d * d + n % d := (Nat.div_add_mod' n d).symm
  simp only [Fl.roundQuotient]
  split
  · rename_i h
    have hhalf : d ≤ 2 * (n % d) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
        beq_iff_eq] at h
      omega
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.one_mul]
    have he2 : 2 * n = 2 * (n / d * d) + 2 * (n % d) := by
      exact (congrArg (Nat.mul 2) he).trans (Nat.mul_add 2 _ _)
    omega
  · rename_i h
    have hhalf : 2 * (n % d) ≤ d := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
        beq_iff_eq] at h
      omega
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
    have he2 : 2 * n = 2 * (n / d * d) + 2 * (n % d) := by
      exact (congrArg (Nat.mul 2) he).trans (Nat.mul_add 2 _ _)
    omega

/-- Exactly halfway cases choose an even result. -/
theorem roundQuotient_tie_even (n d : Nat)
    (htie : 2 * (n % d) = d) : Fl.roundQuotient n d % 2 = 0 := by
  simp only [Fl.roundQuotient, htie, Nat.lt_irrefl, decide_false, beq_self_eq_true,
    Bool.true_and, Bool.false_or]
  split
  · rename_i h
    have hh : n / d % 2 = 1 := by simpa only [beq_iff_eq] using h
    omega
  · rename_i h
    have hh : n / d % 2 ≠ 1 := by simpa only [beq_iff_eq] using h
    omega

end JuliaLean.Proofs.RemainingGaps.RationalRounding
