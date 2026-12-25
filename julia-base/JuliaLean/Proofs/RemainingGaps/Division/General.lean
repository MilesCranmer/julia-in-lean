import JuliaLean.Proofs.RemainingGaps.Division.Tail
import JuliaLean.Proofs.RemainingGaps.Division.Phase

namespace JuliaLean.Proofs.RemainingGaps

open JuliaLean JuliaLean.base.float

namespace RemainderLoop

/-- The final source block, with its preceding significand/exponent preparation
passed as arguments. Julia source: base/float.jl:524-589
@ f755f49a9e41380d7da126b3c1db9fe7f83dd027.
```julia
    tz_m_y = Core.Intrinsics.cttz_int(m_y)
    sides_zeroes_cnt = lz_m_y + tz_m_y

    # n>0
    exp_diff = e_x - e_y
    # Shift hy right until the end or n = 0
    right_shift = min(exp_diff, tz_m_y)
    m_y >>= right_shift
    exp_diff -= right_shift
    e_y += right_shift
    # Shift hx left until the end or n = 0
    left_shift = min(exp_diff, uinttype(T)(exponent_bits(T)))
    m_x <<= left_shift
    exp_diff -= left_shift

    m_x = urem_int(m_x, m_y)
    iszero(m_x) && return zero(T)
    iszero(exp_diff) && return _to_float(m_x, e_y)

    while exp_diff > sides_zeroes_cnt
        exp_diff -= sides_zeroes_cnt
        m_x <<= sides_zeroes_cnt
        m_x = urem_int(m_x, m_y)
    end
    m_x <<= exp_diff
    m_x = urem_int(m_x, m_y)
    return _to_float(m_x, e_y)
```
-/
def generalBranch (T : FTy) (ex ey mx my lz : JInt T.uintTy) : FV T :=
  let tz := JuliaLean.base.int.cttz_int my
  let sides := JuliaLean.base.int.add lz tz
  let diff := JuliaLean.base.int.sub ex ey
  let right := JuliaLean.base.int.ifelse (JuliaLean.base.int.lt_BitUnsigned tz diff) tz diff
  let d := JuliaLean.base.int.shr_BitUnsigned_BitUnsigned my right
  let er := JuliaLean.base.int.sub diff right
  let ep := JuliaLean.base.int.add ey right
  let cap := JuliaLean.base.int.remT T.uintTy (exponent_bits T)
  let left := JuliaLean.base.int.ifelse (JuliaLean.base.int.lt_BitUnsigned cap er) cap er
  let shifted := JuliaLean.base.int.shl_BitInteger_BitUnsigned mx left
  let remaining := JuliaLean.base.int.sub er left
  let residue := urem_int shifted d
  if JuliaLean.base.int.eq residue (JuliaLean.base.int.lit T.uintTy 0) then zero_float T
  else if JuliaLean.base.int.eq remaining (JuliaLean.base.int.lit T.uintTy 0) then _to_float residue ep
  else
    let out := rem_internal_loop remaining.val.toNat remaining sides residue d
    _to_float (urem_int (JuliaLean.base.int.shl_BitInteger_BitUnsigned out.2 out.1) d) ep

/-- The source's full general branch, including exponent restoration and final
float reconstruction, implements exact integer remainder in subnormal units. -/
theorem generalBranch_units (T : FTy) (ex ey mx my lz : JInt T.uintTy)
    (he : ey.val.toNat ≤ ex.val.toNat)
    (hmx : mx.val.toNat < 2 ^ (T.fmt.sb + 1))
    (hmypos : 0 < my.val.toNat) (hmy : my.val.toNat < 2 ^ (T.fmt.sb + 1))
    (hlz : lz = JuliaLean.base.int.ctlz_int my)
    (y : FV T) (hy : y.isfinite = true)
    (hyunits : dyadicUnits y = my.val.toNat * 2 ^ ey.val.toNat) :
    let r := generalBranch T ex ey mx my lz
    r.isfinite = true ∧ r.signbit = false ∧
      dyadicUnits r = (mx.val.toNat * 2 ^ ex.val.toNat) % dyadicUnits y := by
  subst lz
  let tz := JuliaLean.base.int.cttz_int my
  let sides := JuliaLean.base.int.add (JuliaLean.base.int.ctlz_int my) tz
  let diff := JuliaLean.base.int.sub ex ey
  let right := JuliaLean.base.int.ifelse (JuliaLean.base.int.lt_BitUnsigned tz diff) tz diff
  let d := JuliaLean.base.int.shr_BitUnsigned_BitUnsigned my right
  let er := JuliaLean.base.int.sub diff right
  let ep := JuliaLean.base.int.add ey right
  let cap := JuliaLean.base.int.remT T.uintTy (exponent_bits T)
  let left := JuliaLean.base.int.ifelse (JuliaLean.base.int.lt_BitUnsigned cap er) cap er
  let shifted := JuliaLean.base.int.shl_BitInteger_BitUnsigned mx left
  let remaining := JuliaLean.base.int.sub er left
  let residue := urem_int shifted d
  have ht := float_unsigned T
  have hdiff : diff.val.toNat = ex.val.toNat - ey.val.toNat := unsigned_sub_toNat ht ex ey he
  have hright : right.val.toNat = min diff.val.toNat tz.val.toNat := source_min_toNat ht diff tz
  have hrightE : right.val.toNat ≤ diff.val.toNat := by rw [hright]; exact Nat.min_le_left _ _
  have hrightT : right.val.toNat ≤ tz.val.toNat := by rw [hright]; exact Nat.min_le_right _ _
  have hd := source_partial_divisor T my right hmypos hrightT
  change 0 < d.val.toNat ∧ my.val.toNat = d.val.toNat * 2 ^ right.val.toNat at hd
  have hdbits : d.val.toNat ≤ 2 ^ (T.fmt.sb + 1) := by
    have hp := Nat.le_mul_of_pos_right d.val.toNat (Nat.two_pow_pos right.val.toNat)
    omega
  have her : er.val.toNat = diff.val.toNat - right.val.toNat := unsigned_sub_toNat ht diff right hrightE
  have hep : ep.val.toNat = ey.val.toNat + right.val.toNat := by
    apply unsigned_add_toNat ht ey right
    have := (unsigned_bounds ht ex).2
    omega
  have hcap : cap.val.toNat = T.fmt.eb := exponent_bits_unsigned_nat T
  have hcapwidth : cap.val.toNat < T.uintTy.bits := by rw [hcap]; cases T <;> decide
  have hleft : left.val.toNat = min er.val.toNat cap.val.toNat := source_min_toNat ht er cap
  have hleftE : left.val.toNat ≤ er.val.toNat := by rw [hleft]; exact Nat.min_le_left _ _
  have hleftC : left.val.toNat ≤ cap.val.toNat := by rw [hleft]; exact Nat.min_le_right _ _
  have hremaining : remaining.val.toNat = er.val.toNat - left.val.toNat := unsigned_sub_toNat ht er left hleftE
  have hfit : mx.val.toNat * 2 ^ cap.val.toNat < 2 ^ T.uintTy.bits := by
    rw [hcap]
    have hh := Nat.mul_lt_mul_of_pos_right hmx (Nat.two_pow_pos T.fmt.eb)
    rw [← Nat.pow_add] at hh
    have hw : T.fmt.sb + 1 + T.fmt.eb = T.uintTy.bits := by cases T <;> rfl
    rwa [hw] at hh
  have hshift : shifted.val.toNat = mx.val.toNat * 2 ^ left.val.toNat := by
    apply unsigned_shift_toNat ht ht mx left (Nat.lt_of_le_of_lt hleftC hcapwidth)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hleftC)) hfit
  have hres : residue.val.toNat = shifted.val.toNat % d.val.toNat := unsigned_rem_toNat ht shifted d hd.1
  have hreslt : residue.val.toNat < d.val.toNat := by rw [hres]; exact Nat.mod_lt _ hd.1
  have hlead : 0 < T.uintTy.bits - my.val.toNat.log2 - 1 := by
    have hh := (Nat.log2_lt (by omega)).mpr hmy
    cases T <;> change 0 < _ - _ - 1 <;>
      simp only [FTy.uintTy, IntTy.bits, FTy.fmt, JuliaLean.Promotion.half,
        JuliaLean.Promotion.single, JuliaLean.Promotion.double] at hh ⊢ <;> omega
  have hsafe : 0 < remaining.val.toNat → 0 < sides.val.toNat ∧ sides.val.toNat < T.uintTy.bits ∧
      (d.val.toNat - 1) * 2 ^ sides.val.toNat < 2 ^ T.uintTy.bits ∧ d.val.toNat % 2 = 1 := by
    intro hrpos
    have herpos : 0 < er.val.toNat := by omega
    have hp := source_truncated_preprocessing ht diff my hmypos hlead herpos
    refine ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, ?_⟩
    change (JuliaLean.base.int.shr_BitUnsigned_BitUnsigned my right).val.toNat % 2 = 1
    have hr : right = tz := source_min_eq_right_of_remaining ht diff tz herpos
    rw [hr]
    exact source_stripped_divisor_odd ht my hmypos
  have hphase : (((residue.val.toNat * 2 ^ remaining.val.toNat) % d.val.toNat) *
      2 ^ right.val.toNat) = (mx.val.toNat * 2 ^ diff.val.toNat) % my.val.toNat := by
    rw [hres, hshift, hremaining, shift_mod_invariant _ _ _ _ hleftE, her,
      scale_modulus _ _ _ _ hrightE, ← hd.2]
  have hvalue : ((residue.val.toNat * 2 ^ remaining.val.toNat) % d.val.toNat) *
      2 ^ ep.val.toNat = (mx.val.toNat * 2 ^ ex.val.toNat) % dyadicUnits y := by
    rw [hep, Nat.add_comm ey.val.toNat right.val.toNat, Nat.pow_add, ← Nat.mul_assoc,
      hphase, hyunits, ← Nat.mul_mod_mul_right, Nat.mul_assoc, ← Nat.pow_add, hdiff,
      Nat.sub_add_cancel he]
  have hypos : 0 < dyadicUnits y := by rw [hyunits]; exact Nat.mul_pos hmypos (Nat.two_pow_pos _)
  have hv := source_remainder_tail_units T remaining sides residue d ep hd.1 hreslt hdbits hsafe
    y hy (by rw [hvalue]; exact Nat.mod_lt _ hypos)
  exact ⟨hv.1, hv.2.1, hv.2.2.trans hvalue⟩

end RemainderLoop
end JuliaLean.Proofs.RemainingGaps
