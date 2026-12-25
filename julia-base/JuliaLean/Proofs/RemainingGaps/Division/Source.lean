import JuliaLean.Proofs.RemainingGaps.Division.Preparation
import JuliaLean.Proofs.RemainingGaps.Arithmetic.RemainderFast

namespace JuliaLean.Proofs.RemainingGaps

open JuliaLean JuliaLean.base.float

namespace RemainderLoop

/-- All branches of the actual source remainder routine compute exact remainder
in minimum-subnormal units on positive finite nonzero inputs. -/
theorem rem_internal_units (T : FTy) (x y : FV T)
    (hxf : x.isfinite = true) (hyf : y.isfinite = true)
    (hxz : x.iszero = false) (hyz : y.iszero = false)
    (hsx : x.signbit = false) (hsy : y.signbit = false) :
    let r := rem_internal x y
    r.isfinite = true ∧ r.signbit = false ∧ dyadicUnits r = dyadicUnits x % dyadicUnits y := by
  let P : FV T → Prop := fun r =>
    r.isfinite = true ∧ r.signbit = false ∧ dyadicUnits r = dyadicUnits x % dyadicUnits y
  change P (rem_internal x y)
  unfold rem_internal
  dsimp only
  split
  · rename_i hle
    have hleNat : x.toBits ≤ y.toBits := by
      simpa only [unsigned_le (float_unsigned T), reinterpret_unsigned_nat,
        decide_eq_true_eq] using hle
    split
    · rename_i hlt
      have hltNat : x.toBits < y.toBits := by
        simpa only [unsigned_lt (float_unsigned T), reinterpret_unsigned_nat,
          decide_eq_true_eq] using hlt
      exact ⟨hxf, hsx, (Nat.mod_eq_of_lt (dyadicUnits_strict x y hsx hsy hltNat)).symm⟩
    · rename_i hnlt
      have hnotlt : ¬x.toBits < y.toBits := by
        simpa only [unsigned_lt (float_unsigned T), reinterpret_unsigned_nat,
          decide_eq_true_eq] using hnlt
      have heq : dyadicUnits x = dyadicUnits y := dyadicUnits_eq_of_bits x y (by omega)
      have hz := zero_float_units T
      exact ⟨hz.1, hz.2.1, by rw [hz.2.2, heq, Nat.mod_self]⟩
  · rename_i hnle
    have hbitlt : y.toBits < x.toBits := by
      have hh : ¬x.toBits ≤ y.toBits := by
        simpa only [unsigned_le (float_unsigned T), reinterpret_unsigned_nat,
          decide_eq_true_eq] using hnle
      omega
    have heorder : y.expField ≤ x.expField := by
      rw [nonnegative_exponent_quotient x hsx, nonnegative_exponent_quotient y hsy]
      exact Nat.div_le_div_right (Nat.le_of_lt hbitlt)
    have hdiff : (JuliaLean.base.int.sub (unbiased_exponent x) (unbiased_exponent y)).val.toNat =
        x.expField - y.expField := by
      rw [unsigned_sub_toNat (float_unsigned T), unbiased_exponent_nat, unbiased_exponent_nat]
      rwa [unbiased_exponent_nat, unbiased_exponent_nat]
    split
    · rename_i hfast
      have hfastNat : T.fmt.sb < y.expField ∧ x.expField - y.expField ≤ T.fmt.eb := by
        simpa only [IntegerComparisons.significand_lt_unsigned, IntegerComparisons.unsigned_le_exponent_bits,
          unbiased_exponent_nat, hdiff, Bool.and_eq_true, decide_eq_true_eq] using hfast
      exact RemainderFast.fast_branch_units T x y hxz hyz hyf (by omega) heorder hfastNat.2
    · split
      · rename_i hsub
        have hsubNat : x.expField = 0 ∧ y.expField = 0 := by
          simpa only [IntegerComparisons.unsigned_eq_zero, unbiased_exponent_nat,
            Bool.and_eq_true, decide_eq_true_eq] using hsub
        exact rem_subnormal_units T x y hsx hsy hyz hsubNat.1 hsubNat.2
      · rename_i hnsub
        have hnsubNat : ¬(x.expField = 0 ∧ y.expField = 0) := by
          simpa only [IntegerComparisons.unsigned_eq_zero, unbiased_exponent_nat,
            Bool.and_eq_true, decide_eq_true_eq] using hnsub
        have hexpos : 0 < x.expField := by omega
        exact prepared_general_units T x y hxz hyz hyf hexpos heorder

end RemainderLoop
end JuliaLean.Proofs.RemainingGaps
