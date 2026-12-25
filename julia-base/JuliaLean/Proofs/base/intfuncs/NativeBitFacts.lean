import JuliaLean.Proofs.base.intfuncs

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

open JuliaLean JuliaLean.base.intfuncs

theorem batch_power_lit (z : Int) (hz : -2 ≤ z ∧ z ≤ 130) :
    (JuliaLean.base.int.lit .i64 z).val = z := by
  refine wrapInt_of_inRange .i64 z ?_
  change -9223372036854775808 ≤ z ∧ z ≤ 9223372036854775807
  omega

theorem batch_power_trailing {e : IntTy} (p : JInt e) :
    JuliaLean.base.int.trailing_zeros p =
      JuliaLean.base.int.lit .i64 ((bitsOps e).trailingZeros p : Int) ∧
      (bitsOps e).trailingZeros p ≤ 128 := by
  have hv := opusBinGcd.cttz_val p
  have hh := (JuliaLean.Proofs.base.int.trailing_spec p).1
  have hb := opusBinGcd.bits_le_128 e
  have hc := JuliaLean.Proofs.base.intfuncs.cttz_int_val p
  have hn : 0 ≤ (JuliaLean.base.int.cttz_int p).val := by rw [hv]; omega
  have hz : (bitsOps e).trailingZeros p ≤ 128 := by
    change (JuliaLean.base.int.cttz_int p).val.toNat ≤ 128
    rw [hv, Int.toNat_natCast]
    omega
  refine ⟨?_, hz⟩
  apply Subtype.ext
  rw [batch_power_lit _ (by omega)]
  change (JuliaLean.base.int.trailing_zeros p).val =
    ((JuliaLean.base.int.cttz_int p).val.toNat : Int)
  rw [← hc, Int.toNat_of_nonneg hn]

end JuliaLean.Proofs.base.intfuncs.Models2Group16
