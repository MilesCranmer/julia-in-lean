import JuliaLean.Proofs.base.div
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.intfuncs.RTierHelpers

open JuliaLean JuliaLean.base.div JuliaLean.Reasonable
open JuliaLean.base.int
open JuliaLean.Proofs.base.int

private theorem fitsSmallSigned (t : IntTy) (h : t = .i64 ∨ t = .i128) (z : Int)
    (hz : ReasonableInt z) : t.min ≤ z ∧ z ≤ t.max := by
  change z.natAbs ≤ 2147483648 at hz
  rcases h with rfl | rfl
  · change -9223372036854775808 ≤ z ∧ z ≤ 9223372036854775807
    omega
  · change -170141183460469231731687303715884105728 ≤ z ∧ z ≤ 170141183460469231731687303715884105727
    omega

/-- The signed ceiling quotient used by negative-radix digit counting. -/
theorem nativeDigitCeiling {t : IntTy} (ht : t.signed = true) (z : Int) (b : JInt64)
    (hz : t.min ≤ z ∧ z ≤ t.max) (hb : b.val ≤ -2) :
    (let (x, y) := promoteSameSign (lit t z) b
     (divBitIntegerMode x y .Up).map Subtype.val) = .ok (-(z / (-b.val))) := by
  let T := t.promote .i64
  let x := widenTo T (lit t z)
  let y := widenTo T b
  have hs : t.signed = IntTy.i64.signed := ht
  have hx : x.val = z := by
    rw [widenTo_val, widen_promote_left hs, lit_of_fits hz]
  have hy : y.val = b.val := by rw [widenTo_val, widen_promote_right hs]
  obtain ⟨q, hrun, hv⟩ := (JuliaLean.Proofs.base.div.BitIntegerDivisionCorrect_proven T x y .Up).2 (by
    change ¬ (y.val = 0 ∨ (T.signed = true ∧ x.val = T.min ∧ y.val = -1))
    rw [hy]
    omega)
  change (divBitIntegerMode x y .Up).map Subtype.val = _
  simp only [hrun, Except.map, hv, hx, hy, JuliaLean.Proofs.base.div.roundedIntegerQuotient,
    show b.val ≠ 0 by omega, ite_false]
  have hf := Int.neg_fdiv_neg z (-b.val)
  rw [Int.neg_neg, Int.fdiv_eq_ediv_of_nonneg z (show 0 ≤ -b.val by omega)] at hf
  rw [hf]

private theorem divremUnsignedPositive {t : IntTy} (h : t.signed = false) (a b : JInt t)
    (hb : 0 < b.val) :
    divremBitIntegerToZero a b = .ok (lit t (a.val / b.val), lit t (a.val % b.val)) := by
  have ha := nonneg_of_unsigned h a
  let q := a.val / b.val
  have hq : 0 ≤ q := Int.ediv_nonneg ha (by omega : 0 ≤ b.val)
  have hqA : q ≤ a.val := Int.ediv_le_self b.val ha
  have hprod := Int.ediv_mul_le a.val (by omega : b.val ≠ 0)
  have h0 := Int.emod_nonneg a.val (by omega : b.val ≠ 0)
  have hrem := Int.emod_add_mul_ediv a.val b.val
  rw [Int.mul_comm b.val (a.val / b.val)] at hrem
  change q * b.val ≤ a.val at hprod
  change a.val % b.val + q * b.val = a.val at hrem
  have hmax := a.property.2
  have hmin : t.min = 0 := by cases t <;> simp_all [IntTy.min, IntTy.signed]
  have hdiv : divSame a b = .ok (lit t q) := by
    rw [divSame_eq, ite_eq_right (by omega), Int.tdiv_eq_ediv_of_nonneg ha]
  have hqVal : (lit t q).val = q := lit_of_fits ⟨by omega, by omega⟩
  have hm : (bitMul (lit t q) b).val = q * b.val := by
    rw [bitMul, mulSame_val, hqVal]
    have hp : 0 ≤ q * b.val := Int.mul_nonneg hq (by omega)
    exact wrapInt_of_inRange _ _ ⟨by omega, by omega⟩
  have hsub : bitSub a (bitMul (lit t q) b) = lit t (a.val % b.val) := by
    apply Subtype.ext
    change wrapInt t (a.val - (bitMul (lit t q) b).val) = _
    rw [hm, show a.val - q * b.val = a.val % b.val by omega]
    rfl
  simp [divremBitIntegerToZero, h, divrem_Integer_Directed, divBitIntegerToZero, div_BitInteger_ToZero,
    hdiv, hsub, q, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- When the signed divisor is positive, the unsigned floor quotient is ordinary division. -/
theorem nativeDigitFloor {t : IntTy} (ht : t.signed = false) (a : JInt t) (b : JInt64)
    (ha : ReasonableJInt a) (hb : 0 < b.val) :
    (fldmodMixedUnsignedSigned a b).map (fun qr => qr.1.val) = .ok (a.val / b.val) := by
  let U := t.promote .u64
  let u := widenTo U a
  let v := widenTo U (unsigned (abs b))
  let q := a.val / b.val
  let d := lit U q
  have hu : u.val = a.val := by rw [widenTo_val, widen_promote_left (show t.signed = IntTy.u64.signed from ht)]
  have hv : v.val = b.val := by
    have h := widen_promote_right (s := t) (t := .u64) ht (unsigned (abs b))
    change wrapInt U (unsigned (abs b)).val = _
    exact h.trans ((unsigned_abs_val rfl b).trans (Int.natAbs_of_nonneg (by omega)))
  have hU : U.signed = false := by cases t <;> first | contradiction | decide
  have hUT : U.toSigned = .i64 ∨ U.toSigned = .i128 := by
    cases t <;> decide
  have hUU : U.toSigned.toUnsigned = U := by
    cases t <;> first | contradiction | decide
  have hdiv : sameSignTruncDivrem a (unsigned (abs b)) = .ok (d, lit U (a.val % b.val)) := by
    change divremBitIntegerToZero u v = _
    rw [divremUnsignedPositive hU u v (by omega), hu, hv]
    rfl
  have ha0 := nonneg_of_unsigned ht a
  have hq0 : 0 ≤ q := Int.ediv_nonneg ha0 (by omega)
  have hqa : q ≤ a.val := Int.ediv_le_self b.val ha0
  have habs : ReasonableInt q := by
    change a.val.natAbs ≤ 2147483648 at ha
    change q.natAbs ≤ 2147483648
    omega
  have hdVal : d.val = q := by
    have hmax := u.property.2
    have hmin : U.min = 0 := by cases t <;> first | contradiction | decide
    apply lit_of_fits
    exact ⟨by omega, by omega⟩
  have hsignVal : (signed d).val = q := by
    rw [signed_val, hdVal, wrapInt_of_inRange _ _ (fitsSmallSigned _ hUT _ habs)]
  have hflip : (flipsign (signed d) b).val = q := by
    have hS : U.toSigned.signed = true := by cases t <;> rfl
    rw [flipsign_val hS rfl, ite_eq_right (by omega), hsignVal,
      wrapInt_of_inRange _ _ (fitsSmallSigned _ hUT _ habs)]
  have hout : (unsigned (flipsign (signed d) b)).val = q := by
    rw [unsigned_val, hflip]
    change wrapInt U.toSigned.toUnsigned q = q
    rw [hUU, ← hdVal]
    exact wrapInt_val d
  have hbit : signbit b = false := by
    change ltPromote b (lit .i64 0) = false
    rw [ltPromote_eq rfl, show (lit .i64 0).val = 0 from rfl, decide_eq_false (by omega)]
  change ((do
    let q ← mixedDivUnsignedSigned a b .Down
    pure (q, JuliaLean.base.int.binop sub_int a (JuliaLean.base.int.binop mul_int q b))) : Jl _).map
    (fun qr => qr.1.val) = _
  change ((do
    let q ← div_Unsigned_Signed_Down (divrem_Unsigned_BitSigned sameSignTruncDivrem)
      signbit (fun r => decide (r.val = 0)) (fun q bit => q - ofBool _ bit) a b
    pure (q, JuliaLean.base.int.binop sub_int a (JuliaLean.base.int.binop mul_int q b))) : Jl _).map
    (fun qr => qr.1.val) = _
  simp [div_Unsigned_Signed_Down, divrem_Unsigned_BitSigned, Generic.divrem_Unsigned_BitSigned,
    hdiv, hbit, hout, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map, ofBool]
  let T := U.toSigned.toUnsigned
  let r := unsigned (flipsign (signed d) b)
  have hzero : (lit T 0).val = 0 := by cases T <;> decide
  change wrapInt T (r.val - (lit T 0).val) = _
  rw [hzero, Int.sub_zero, wrapInt_val, show r.val = q from hout]

end JuliaLean.Proofs.base.intfuncs.RTierHelpers
