import JuliaLean.Proofs.RemainingGaps.Division.ToFloat.Source
import JuliaLean.Proofs.RemainingGaps.Arithmetic.DecodedPacking

namespace JuliaLean.Proofs.RemainingGaps

open JuliaLean JuliaLean.base.float
open JuliaLean.Promotion (Fl)
open DecodedPacking

namespace RemainderLoop

/-- Moving any number of binary digits into a significand preserves the value
expressed with a fixed minimum-scale denominator. -/
theorem dyadic_shift_value (n left e base : Nat) :
    let p := dyadicPair false (n * 2 ^ left) ((e : Int) - left - base)
    p.1 * (2 ^ base : Nat) = (n * 2 ^ e : Nat) * p.2 := by
  dsimp only
  by_cases hk : (e : Int) - left - base ≥ 0
  · have hp : left + ((e : Int) - left - base).toNat + base = e := by omega
    have hn : (n * 2 ^ left * 2 ^ ((e : Int) - left - base).toNat) * 2 ^ base = n * 2 ^ e := by
      simp only [Nat.mul_assoc, ← Nat.pow_add, hp]
    simpa only [dyadicPair, hk, ite_true, signedMantissa, Bool.false_eq_true, ite_false,
      Int.natCast_one, Int.mul_one, Int.natCast_mul] using congrArg (fun x : Nat => (x : Int)) hn
  · have hp : e + (-((e : Int) - left - base)).toNat = left + base := by omega
    have hn : n * 2 ^ left * 2 ^ base = (n * 2 ^ e) * 2 ^ (-((e : Int) - left - base)).toNat := by
      simp only [Nat.mul_assoc, ← Nat.pow_add, hp]
    simpa only [dyadicPair, hk, ite_false, signedMantissa, Bool.false_eq_true,
      Int.natCast_mul] using congrArg (fun x : Nat => (x : Int)) hn

/-- The actual source reconstruction is finite, positive-sign, and represents
exactly the dyadic value supplied by the integer remainder phase. The rational
claim is a cross-product identity with the format's minimum-scale denominator. -/
theorem to_float_value (T : FTy) {s : IntTy} (n : JInt T.uintTy) (ep : JInt s)
    (hn : 0 < n.val.toNat) (hbits : n.val.toNat < 2 ^ (T.fmt.sb + 1))
    (hep : 0 ≤ ep.val)
    (hemax : ep.val.toNat + n.val.toNat.log2 + 1 < T.fmt.emax + T.fmt.sb) :
    let r := _to_float n ep
    r.isfinite = true ∧ r.signbit = false ∧
      r.toRat.1 * (2 ^ (T.fmt.bias + T.fmt.sb - 1) : Nat) =
        (n.val.toNat * 2 ^ ep.val.toNat : Nat) * r.toRat.2 := by
  dsimp only
  rw [to_float_encoding T n ep hn hbits hep hemax]
  have hbase : 1 ≤ T.fmt.bias + T.fmt.sb := by cases T <;> decide
  have hemp : 0 < T.fmt.emax := by cases T <;> decide
  have hnorm := normalized_number_bounds T.fmt.sb n.val.toNat hn hbits
  by_cases hsub : ep.val.toNat + n.val.toNat.log2 < T.fmt.sb
  · rw [ite_eq_left hsub]
    have hd := subnormal_bits_decode (f := T.fmt) false
      (n.val.toNat * 2 ^ ep.val.toNat) (subnormal_scaled_bound _ _ _ hsub) hemp
    simp only [Bool.false_eq_true, ite_false, Nat.zero_add] at hd
    refine ⟨hd.1, hd.2.1, ?_⟩
    rw [hd.2.2]
    have hk : 1 - (T.fmt.bias : Int) - T.fmt.sb =
        (ep.val.toNat : Int) - ep.val.toNat - (T.fmt.bias + T.fmt.sb - 1 : Nat) := by omega
    rw [hk]
    exact dyadic_shift_value n.val.toNat ep.val.toNat ep.val.toNat _
  · rw [ite_eq_right hsub]
    have hd := normal_bits_decode (f := T.fmt) false
      (n.val.toNat * 2 ^ (T.fmt.sb - n.val.toNat.log2))
      (ep.val.toNat + n.val.toNat.log2 - T.fmt.sb + 1)
      hnorm.2.1 hnorm.2.2 (by omega) (by omega)
    simp only [Bool.false_eq_true, ite_false, Nat.zero_add] at hd
    refine ⟨hd.1, hd.2.1, ?_⟩
    rw [hd.2.2]
    have hk : ((ep.val.toNat + n.val.toNat.log2 - T.fmt.sb + 1 : Nat) : Int) -
        T.fmt.bias - T.fmt.sb = (ep.val.toNat : Int) - (T.fmt.sb - n.val.toNat.log2 : Nat) -
        (T.fmt.bias + T.fmt.sb - 1 : Nat) := by omega
    rw [hk]
    exact dyadic_shift_value n.val.toNat (T.fmt.sb - n.val.toNat.log2) ep.val.toNat _

end RemainderLoop
end JuliaLean.Proofs.RemainingGaps
