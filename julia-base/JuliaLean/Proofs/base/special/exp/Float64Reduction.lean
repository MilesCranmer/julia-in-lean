import JuliaLean.base.special.exp
import JuliaLean.Proofs.base.special.exp.RoundBound
import JuliaLean.Proofs.RemainingGaps.Arithmetic.RoundTrip64

namespace JuliaLean.Proofs.base.special.exp.Float64Reduction

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov
open JuliaLean.base.special.exp
open JuliaLean.Proofs.RemainingGaps
open RationalScale RationalFinite RationalRounding

set_option maxRecDepth 4096
set_option exponentiation.threshold 4096

private theorem round_magic_word (a d : Nat) (hd : 0 < d)
    (hl : 6755399440007168*d ≤ a) (hu : a ≤ 6755399442104320*d) :
    let q := Fl.roundQuotient a d
    (6755399440007168 ≤ q ∧ q ≤ 6755399442104320) ∧
      Float.F64.roundRat (a : Int) d false = Float.F64.ofBits (4836865999795912704 + q) := by
  let q := Fl.roundQuotient a d
  have hqL : 6755399440007168 ≤ q := roundQuotient_ge_of_le _ _ _ hd (by simpa [Nat.mul_comm] using hl)
  have hqU : q ≤ 6755399442104320 := roundQuotient_le_of_le _ _ _ hd (by simpa [Nat.mul_comm] using hu)
  have hpos : 0 < a := by omega
  have hE : Fl.floorLog2Rat a d = 52 := by
    have hU := floorLog2Rat_lt_of_lt_pow a d 53 hpos hd (by
      change a < d*9007199254740992
      rw [Nat.mul_comm d]
      omega)
    by_cases hL : 52 ≤ Fl.floorLog2Rat a d
    · omega
    · have h := scaled_numerator_lt a d 51 0 hd (by omega)
      change a*1 < (d*1)*4503599627370496 at h
      omega
  have hE' : Float.F64.floorLog2Rat a d = 52 := hE
  have hcarry : ¬ q ≥ 2^53 := by change ¬ q ≥ 9007199254740992; omega
  have hnarrow : ¬ q < 2^52 := by change ¬ q < 4503599627370496; omega
  have hq0 : q ≠ 0 := by omega
  refine ⟨⟨hqL, hqU⟩, ?_⟩
  unfold Float.F64.roundRat
  simp only [beq_iff_eq, Nat.ne_of_gt hd, ite_false, Int.ofNat_eq_zero, Nat.ne_of_gt hpos,
    Int.natAbs_natCast, hE']
  simp only [show ¬ (52 : Int) ≥ 1024 by decide, show ¬ (52 : Int) < -1075 by decide,
    show ¬ (a : Int) < 0 by omega, decide_false, ite_false,
    show max ((52 : Int)-52) (-1074) = 0 by decide, show (0 : Int) ≥ 0 by decide, ite_true,
    Int.toNat_zero, Nat.pow_zero, Nat.mul_one]
  change Float.F64.packRounded false q 0 = _
  unfold Float.F64.packRounded
  simp only [beq_iff_eq, hq0, ite_false, hcarry, hnarrow, Bool.false_eq_true, Nat.zero_add,
    show ¬ (0 : Int) + 1075 ≥ 2047 by decide]
  apply congrArg Float.F64.ofBits
  change 4841369599423283200 + (q - 4503599627370496) = _
  omega

/-- Within the binade of the magic offset, the stored significand is an integer
and the offset addition incurs at most half a unit of error. -/
theorem round_magic (n : Int) (d : Nat) (hd : 0 < d)
    (hl : -(1048576 : Int)*(d : Int) ≤ n) (hu : n ≤ 1048576*(d : Int)) :
    let y := Float.F64.roundRat (n+6755399441055744*(d : Int)) d false
    ∃ j : Int, -1048576 ≤ j ∧ j ≤ 1048576 ∧
      y = Float.F64.ofBits (0x4338000000000000 + j).toNat ∧
      -(d : Int) ≤ 2*(j*(d : Int)-n) ∧ 2*(j*(d : Int)-n) ≤ (d : Int) := by
  let A := n+6755399441055744*(d : Int)
  let a := A.toNat
  let q := Fl.roundQuotient a d
  have ha : (a : Int) = A := Int.toNat_of_nonneg (by dsimp only [A]; omega)
  have hL : 6755399440007168*d ≤ a := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_mul, ha]
    dsimp only [A]
    omega
  have hU : a ≤ 6755399442104320*d := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_mul, ha]
    dsimp only [A]
    omega
  have hh := round_magic_word a d hd hL hU
  change (6755399440007168 ≤ q ∧ q ≤ 6755399442104320) ∧ _ at hh
  let j := (q : Int) - 6755399441055744
  have hjL : -1048576 ≤ j := by dsimp only [j]; omega
  have hjU : j ≤ 1048576 := by dsimp only [j]; omega
  refine ⟨j, hjL, hjU, ?_, ?_, ?_⟩
  · change Float.F64.roundRat A d false = _
    rw [← ha, hh.2]
    congr 1
    dsimp only [j]
    omega
  · have he := Int.ofNat_le.mpr (roundQuotient_half_error a d hd).1
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one] at he
    change 2*(a : Int) ≤ (2*(q : Int)+1)*(d : Int) at he
    rw [ha, Int.add_mul, Int.one_mul, Int.mul_assoc] at he
    simp only [j, A, Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc] at he ⊢
    omega
  · have he := Int.ofNat_le.mpr (roundQuotient_half_error a d hd).2
    simp only [Int.natCast_add, Int.natCast_mul] at he
    change (2*(q : Int))*(d : Int) ≤ 2*(a : Int)+(d : Int) at he
    rw [ha, Int.mul_assoc] at he
    simp only [j, A, Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc] at he ⊢
    omega

private theorem toD64 (x : F64) : FP.toD x = Fl.toF64 x := by
  change Fl.toF64 (Fl.ofBits x.toBits : F64) = _
  rw [NaNEncoding.ofBits_toBits]

private theorem ofD64 (x : Float.F64) : (FP.ofD x : F64) = Fl.ofF64 x := by
  change (Fl.ofBits (Fl.ofF64 x).toBits : F64) = _
  exact NaNEncoding.ofBits_toBits _

private theorem raw_decode (x : F64) :
    (Fl.toF64 x).isfinite = x.isfinite ∧ (Fl.toF64 x).toRat = x.toRat := by
  refine ⟨Binary64Rounding.toF64_isfinite x, ?_⟩
  rw [← UnitValue.ofF64_toRat, Binary64Rounding.ofF64_toF64]
  rfl

/-- The integer encoded by the magic-offset FMA is an approximation to the
exact product, with an error no larger than half an integer step. -/
theorem magic_fma (x c : F64) (hx : x.isfinite = true) (hc : c.isfinite = true)
    (hl : -(1048576 : Int)*((x.toRat.2*c.toRat.2 : Nat) : Int) ≤ x.toRat.1*c.toRat.1)
    (hu : x.toRat.1*c.toRat.1 ≤ 1048576*((x.toRat.2*c.toRat.2 : Nat) : Int)) :
    let y := FP.muladd x c magicRoundConst64
    let d : Int := (x.toRat.2*c.toRat.2 : Nat)
    let n := x.toRat.1*c.toRat.1
    ∃ j : Int, -1048576 ≤ j ∧ j ≤ 1048576 ∧
      y = Fl.ofBits (0x4338000000000000 + j).toNat ∧
      -d ≤ 2*(j*d-n) ∧ 2*(j*d-n) ≤ d := by
  have hd := Nat.mul_pos (finite_denominator_positive x hx) (finite_denominator_positive c hc)
  obtain ⟨j, hL, hU, hy, heL, heU⟩ := round_magic (x.toRat.1*c.toRat.1)
    (x.toRat.2*c.toRat.2) hd hl hu
  have ha := (raw_decode x).1.trans hx
  have hb := (raw_decode c).1.trans hc
  let m := Fl.toF64 magicRoundConst64
  have hm : m.toRat = (6755399441055744, 1) := by decide
  have hmf : m.isfinite = true := by decide
  have hms : m.signbit = false := by decide
  have hF : Float.F64.fma (Fl.toF64 x) (Fl.toF64 c) m =
      Float.F64.roundRat (x.toRat.1*c.toRat.1 + 6755399441055744*(↑(x.toRat.2*c.toRat.2) : Int))
        (x.toRat.2*c.toRat.2) false := by
    simp only [Float.F64.fma, Binary64Zeros.finite_not_nan _ ha,
      Binary64Zeros.finite_not_nan _ hb, Binary64Zeros.finite_not_nan _ hmf,
      Binary64Zeros.finite_not_inf _ ha, Binary64Zeros.finite_not_inf _ hb,
      Binary64Zeros.finite_not_inf _ hmf, Bool.false_and, Bool.and_false, Bool.false_or,
      Bool.false_eq_true, ite_false, (raw_decode x).2, (raw_decode c).2, hm, hms, Int.mul_one,
      Nat.mul_one, Int.natCast_one]
  refine ⟨j, hL, hU, ?_, heL, heU⟩
  change (FP.ofD (Float.F64.fma (FP.toD x) (FP.toD c) (FP.toD magicRoundConst64)) : F64) = _
  rw [ofD64, toD64, toD64, toD64, hF, hy, Binary64Rounding.ofF64_ofBits]

open DecodedPacking in
private theorem magic_decode (j : Int) (hjL : -1048576 ≤ j) (hjU : j ≤ 1048576) :
    let y : F64 := Fl.ofBits (0x4338000000000000 + j).toNat
    y.isfinite = true ∧ y.toRat = (6755399441055744+j, 1) := by
  let m := (6755399441055744+j).toNat
  have hml : 4503599627370496 ≤ m := by dsimp only [m]; omega
  have hmu : m < 9007199254740992 := by dsimp only [m]; omega
  have heq : (0x4338000000000000 + j).toNat =
      4841369599423283200 + (m-4503599627370496) := by dsimp only [m]; omega
  have h := normal_bits_decode (f := double) false m 1075 hml hmu (by decide) (by decide)
  change (Fl.ofBits (0x4338000000000000 + j).toNat : F64).isfinite = true ∧
    (Fl.ofBits (0x4338000000000000 + j).toNat : F64).toRat = _
  rw [heq]
  have hm : (m : Int) = 6755399441055744+j := by dsimp only [m]; omega
  refine ⟨h.1, h.2.2.trans ?_⟩
  change ((m : Int)*1, 1) = _
  rw [Int.mul_one, hm]

/-- The bitcast and the floating subtraction recover the same signed integer. -/
theorem recover_magic (j : Int) (hjL : -1048576 ≤ j) (hjU : j ≤ 1048576) :
    let y : F64 := Fl.ofBits (0x4338000000000000 + j).toNat
    let w := JuliaLean.base.float.reinterpret_Unsigned_Float64 y
    let q := FP.sub y magicRoundConst64
    (JInt.wrap .i32 w.val).val = j ∧ q.isfinite = true ∧ q.toRat.1 = j*(q.toRat.2 : Int) := by
  let W : Int := 0x4338000000000000+j
  let y : F64 := Fl.ofBits W.toNat
  have hW : 0 ≤ W ∧ W < 18446744073709551616 := by dsimp only [W]; omega
  have hbits : y.toBits = W.toNat := by
    change W.toNat % 18446744073709551616 = _
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_⟩
  · change wrapInt .i32 (wrapInt .u64 (↑(y.toBits % 18446744073709551616) : Int)) = j
    have hw := Nat.mod_eq_of_lt (show y.toBits < 18446744073709551616 from y.bits.isLt)
    rw [hw, hbits, Int.toNat_of_nonneg hW.1]
    rw [wrapInt_of_inRange .u64 W (by change 0 ≤ W ∧ W ≤ 18446744073709551615; omega)]
    change (W+2147483648)%4294967296-2147483648 = j
    dsimp only [W]
    omega
  · obtain ⟨hyf, hyv⟩ := magic_decode j hjL hjU
    let a := Fl.toF64 y
    let b := Fl.toF64 magicRoundConst64
    have ha : a.isfinite = true := (raw_decode y).1.trans hyf
    have hb : b.isnan = false := by decide
    have hnb : (Float.F64.neg b).isfinite = true := by decide
    have hns : (Float.F64.neg b).signbit = true := by decide
    have hnv : (Float.F64.neg b).toRat = (-6755399441055744, 1) := by decide
    have hav : a.toRat = (6755399441055744+j, 1) := (raw_decode y).2.trans hyv
    have hsub : Float.F64.sub a b = Float.F64.roundRat j 1 a.signbit := by
      simp only [Float.F64.sub, Float.F64.add, Binary64Zeros.finite_not_nan _ ha, hb,
        Binary64Zeros.finite_not_nan _ hnb, Binary64Zeros.finite_not_inf _ ha,
        Binary64Zeros.finite_not_inf _ hnb, Bool.false_eq_true, ite_false, hav, hnv,
        hns, Bool.and_true, Int.natCast_one, Int.mul_one, Nat.mul_one]
      rw [show 6755399441055744+j+(-6755399441055744) = j by omega]
    have he : Fl.ofF64 (Float.F64.roundRat j 1 a.signbit) = (Fl.roundRat j 1 a.signbit : F64) := by
      by_cases hj : j = 0
      · simp [hj, Float.F64.roundRat, Fl.roundRat, Binary64Rounding.ofF64_zero]
        rfl
      · apply FloatOperations.ofF64_roundRat_above_underflow _ _ _ (by decide) hj
        change -1075 ≤ Fl.floorLog2Rat j.natAbs 1
        by_cases hb : -1 ≤ Fl.floorLog2Rat j.natAbs 1
        · omega
        · have hi := scaled_numerator_lt j.natAbs 1 0 (-1) (by decide) (by omega)
          change j.natAbs*2 < 2 at hi
          omega
    have hi := IntegerRounding.roundRat_integer .f64 j a.signbit (by
      change j.natAbs ≤ 9007199254740992
      omega)
    change let q : F64 := FP.ofD (Float.F64.sub (FP.toD y) (FP.toD magicRoundConst64))
      q.isfinite = true ∧ q.toRat.1 = j*(q.toRat.2 : Int)
    simp only [ofD64, toD64]
    change let q : F64 := Fl.ofF64 (Float.F64.sub a b)
      q.isfinite = true ∧ q.toRat.1 = j*(q.toRat.2 : Int)
    rw [hsub, he]
    exact hi

open JuliaLean.MathFuncs (ExpBase)

private theorem magnitude_cut (x y : F64) (hn : x.isnan = false) (hy : y.isfinite = true)
    (hs : x.signbit = y.signbit) (hyz : y.iszero = false)
    (h : (if y.signbit then FP.lt x y else FP.lt y x) = false) :
    x.magnitude ≤ y.magnitude := by
  have hny := UnitValue.finite_not_nan y hy
  have hxb : x.toBits < 18446744073709551616 := x.bits.isLt
  have hyb : y.toBits < 18446744073709551616 := y.bits.isLt
  cases hys : y.signbit
  · have hxs : x.signbit = false := hs.trans hys
    have hnlt : FP.lt y x = false := by simpa only [hys, Bool.false_eq_true, ite_false] using h
    have hle : x.toBits ≤ y.toBits := Nat.le_of_not_gt fun hh =>
      Bool.false_ne_true (hnlt.symm.trans ((FloatOrdering.nonnegative_lt_iff y x hny hn hys hxs).mpr hh))
    have hx := FloatOrdering.nonnegative_bits x hxs
    have hy := FloatOrdering.nonnegative_bits y hys
    change x.toBits % 9223372036854775808 ≤ y.toBits % 9223372036854775808
    change x.toBits < 9223372036854775808 at hx
    change y.toBits < 9223372036854775808 at hy
    rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  · have hxs : x.signbit = true := hs.trans hys
    have hx : 9223372036854775808 ≤ x.toBits := of_decide_eq_true hxs
    have hy : 9223372036854775808 ≤ y.toBits := of_decide_eq_true hys
    have hnlt : FP.lt x y = false := by simpa only [hys, ite_true] using h
    have hle : x.toBits ≤ y.toBits := by simpa [FP.lt, Fl.lt, hxs, hys, hn, hny, hyz] using hnlt
    change x.toBits % 9223372036854775808 ≤ y.toBits % 9223372036854775808
    omega

private theorem rational_cut (x y c : F64) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hm : x.magnitude ≤ y.magnitude) (a b : Nat)
    (h : a*(y.toRat.1.natAbs*c.toRat.1.natAbs) ≤ b*(y.toRat.2*c.toRat.2)) :
    a*(x.toRat.1*c.toRat.1).natAbs ≤ b*(x.toRat.2*c.toRat.2) := by
  have hxy := RoundBound.magnitude_rat_le .f64 x y hx hy hm
  rw [Int.natAbs_mul]
  apply Nat.le_of_mul_le_mul_right _ (finite_denominator_positive y hy)
  calc
    _ = (x.toRat.1.natAbs*y.toRat.2)*(a*c.toRat.1.natAbs) := by ac_rfl
    _ ≤ (y.toRat.1.natAbs*x.toRat.2)*(a*c.toRat.1.natAbs) := Nat.mul_le_mul_right _ hxy
    _ = (a*(y.toRat.1.natAbs*c.toRat.1.natAbs))*x.toRat.2 := by ac_rfl
    _ ≤ (b*(y.toRat.2*c.toRat.2))*x.toRat.2 := Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl

private theorem finite_of_cut (x y : F64) (h : x.magnitude ≤ y.magnitude)
    (hy : y.magnitude < 0x7ff0000000000000) : x.isfinite = true := by
  have hx := Nat.lt_of_le_of_lt h hy
  change x.toBits % 9223372036854775808 < 9218868437227405312 at hx
  change (x.toBits / 4503599627370496 % 2048 != 2047) = true
  simp [show x.toBits / 4503599627370496 % 2048 ≠ 2047 by omega]

def reductionUpper64 (b : ExpBase) : Bool → F64
  | false => maxExp64 b
  | true => match b with
    | .e => expm1Limits.max64
    | _ => maxExp64 b

/-- The three source cutoffs constrain the exact product before the magic FMA. -/
private theorem cutoff_products_with (b : ExpBase) (minusOne : Bool) (x : F64) (hn : x.isnan = false)
    (hh : FP.lt (reductionUpper64 b minusOne) x = false) (hl : FP.lt x (minExp64 b) = false) :
    let c := logBo256Inv b
    let D : Int := (x.toRat.2*c.toRat.2 : Nat)
    let N := x.toRat.1*c.toRat.1
    x.isfinite = true ∧ x.toRat.1.natAbs ≤ 1075*x.toRat.2 ∧
      -1100801*D ≤ 4*N ∧ 4*N ≤ 1048577*D ∧
      (FP.lt x (FP.neg (subnormExp64 b)) = false → -1046529*D ≤ 4*N) := by
  let c := logBo256Inv b
  let D : Int := (x.toRat.2*c.toRat.2 : Nat)
  let N := x.toRat.1*c.toRat.1
  have hc : c.isfinite = true ∧ c.signbit = false := by cases b <;> decide
  have hnC := (finite_numerator_sign c hc.1).1 hc.2
  have hD : 0 ≤ D := Int.natCast_nonneg _
  have caps (y : F64) (hy : y.isfinite = true) (hx : x.isfinite = true)
      (hm : x.magnitude ≤ y.magnitude) (h : y.toRat.1.natAbs ≤ 1075*y.toRat.2) :
      x.toRat.1.natAbs ≤ 1075*x.toRat.2 := by
    apply Nat.le_of_mul_le_mul_right _ (finite_denominator_positive y hy)
    calc
      _ ≤ y.toRat.1.natAbs*x.toRat.2 := RoundBound.magnitude_rat_le .f64 x y hx hy hm
      _ ≤ (1075*y.toRat.2)*x.toRat.2 := Nat.mul_le_mul_right _ h
      _ = _ := by ac_rfl
  change x.isfinite = true ∧ x.toRat.1.natAbs ≤ 1075*x.toRat.2 ∧ -1100801*D ≤ 4*N ∧
    4*N ≤ 1048577*D ∧ (FP.lt x (FP.neg (subnormExp64 b)) = false → -1046529*D ≤ 4*N)
  cases hs : x.signbit
  · let y := reductionUpper64 b minusOne
    have hy : y.isfinite = true ∧ y.signbit = false ∧ y.iszero = false ∧
        y.magnitude < 0x7ff0000000000000 := by cases b <;> cases minusOne <;> decide
    have hm := magnitude_cut x y hn hy.1 (hs.trans hy.2.1.symm) hy.2.2.1
      (by simpa only [hy.2.1, Bool.false_eq_true, ite_false] using hh)
    have hx := finite_of_cut x y hm hy.2.2.2
    have hp := rational_cut x y c hx hy.1 hm 4 1048577 (by cases b <;> cases minusOne <;> decide)
    have hN : 0 ≤ N := Int.mul_nonneg ((finite_numerator_sign x hx).1 hs) hnC
    have hp' : 4*(N.natAbs : Int) ≤ 1048577*D := Int.ofNat_le.mpr hp
    rw [Int.ofNat_natAbs_of_nonneg hN] at hp'
    exact ⟨hx, caps y hy.1 hx hm (by cases b <;> cases minusOne <;> decide), by omega, hp', fun _ => by omega⟩
  · let y := minExp64 b
    have hy : y.isfinite = true ∧ y.signbit = true ∧ y.iszero = false ∧
        y.magnitude < 0x7ff0000000000000 := by cases b <;> decide
    have hm := magnitude_cut x y hn hy.1 (hs.trans hy.2.1.symm) hy.2.2.1
      (by simpa only [hy.2.1, ite_true] using hl)
    have hx := finite_of_cut x y hm hy.2.2.2
    have hp := rational_cut x y c hx hy.1 hm 4 1100801 (by cases b <;> decide)
    have hN : N ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg ((finite_numerator_sign x hx).2 hs) hnC
    have hp' : 4*(N.natAbs : Int) ≤ 1100801*D := Int.ofNat_le.mpr hp
    rw [Int.ofNat_natAbs_of_nonpos hN] at hp'
    refine ⟨hx, caps y hy.1 hx hm (by cases b <;> decide), by omega, by omega, ?_⟩
    intro hsub
    let t := FP.neg (subnormExp64 b)
    have ht : t.isfinite = true ∧ t.signbit = true ∧ t.iszero = false := by cases b <;> decide
    have hmt := magnitude_cut x t hn ht.1 (hs.trans ht.2.1.symm) ht.2.2
      (by simpa only [ht.2.1, ite_true] using hsub)
    have hp := rational_cut x t c hx ht.1 hmt 4 1046529 (by cases b <;> decide)
    have hp' : 4*(N.natAbs : Int) ≤ 1046529*D := Int.ofNat_le.mpr hp
    rw [Int.ofNat_natAbs_of_nonpos hN] at hp'
    omega

abbrev cutoff_products (b : ExpBase) := cutoff_products_with b false

/-- The source bitcast selects the same integer as the subtraction, with
the index bounds needed by normal and subnormal rescaling. -/
theorem reduce_index_with (b : ExpBase) (minusOne : Bool) (x : F64) (hn : x.isnan = false)
    (hh : FP.lt (reductionUpper64 b minusOne) x = false) (hl : FP.lt x (minExp64 b) = false) :
    let c := logBo256Inv b
    let y := FP.muladd x c magicRoundConst64
    let j := (JInt.wrap .i32 (JuliaLean.base.float.reinterpret_Unsigned_Float64 y).val).val
    let q := FP.sub y magicRoundConst64
    let D : Int := (x.toRat.2*c.toRat.2 : Nat)
    let N := x.toRat.1*c.toRat.1
    x.isfinite = true ∧ x.toRat.1.natAbs ≤ 1075*x.toRat.2 ∧
      q.isfinite = true ∧ q.toRat.1 = j*(q.toRat.2 : Int) ∧
      -275200 ≤ j ∧ j ≤ 262144 ∧
      (FP.lt x (FP.neg (subnormExp64 b)) = false → -261632 ≤ j) ∧
      -D ≤ 2*(j*D-N) ∧ 2*(j*D-N) ≤ D := by
  let c := logBo256Inv b
  let D : Int := (x.toRat.2*c.toRat.2 : Nat)
  let N := x.toRat.1*c.toRat.1
  obtain ⟨hx, hxcap, hL, hU, hS⟩ := cutoff_products_with b minusOne x hn hh hl
  change -1100801*D ≤ 4*N at hL
  change 4*N ≤ 1048577*D at hU
  have hc : c.isfinite = true := by cases b <;> decide
  have hD : 0 < D := Int.natCast_pos.mpr (Nat.mul_pos
    (finite_denominator_positive x hx) (finite_denominator_positive c hc))
  obtain ⟨j, hjL, hjU, hy, heL, heU⟩ := magic_fma x c hx hc (by change -1048576*D ≤ N; omega)
    (by change N ≤ 1048576*D; omega)
  change -D ≤ 2*(j*D-N) at heL
  change 2*(j*D-N) ≤ D at heU
  have hres := recover_magic j hjL hjU
  dsimp only
  rw [hy]
  rw [hres.1]
  refine ⟨hx, hxcap, hres.2.1, hres.2.2, ?_, ?_, ?_, heL, heU⟩
  · by_cases hz : -275200 ≤ j
    · exact hz
    · have := Int.mul_le_mul_of_nonneg_right (show j ≤ -275201 by omega) (Int.le_of_lt hD)
      omega
  · by_cases hz : j ≤ 262144
    · exact hz
    · have := Int.mul_le_mul_of_nonneg_right (show 262145 ≤ j by omega) (Int.le_of_lt hD)
      omega
  · intro h
    have hS' : -1046529*D ≤ 4*N := hS h
    by_cases hz : -261632 ≤ j
    · exact hz
    · have := Int.mul_le_mul_of_nonneg_right (show j ≤ -261633 by omega) (Int.le_of_lt hD)
      omega

abbrev reduce_index (b : ExpBase) := reduce_index_with b false

theorem reduce_index_inside_upper (b : ExpBase) (x : F64) (hn : x.isnan = false)
    (hh : FP.lt (maxExp64 b) x = false) (hl : FP.lt x (minExp64 b) = false)
    (hb : FP.lt (subnormExp64 b) x = false) :
    let y := FP.muladd x (logBo256Inv b) magicRoundConst64
    (JInt.wrap .i32 (JuliaLean.base.float.reinterpret_Unsigned_Float64 y).val).val ≤ 261632 := by
  let c := logBo256Inv b
  let y := FP.muladd x c magicRoundConst64
  let j := (JInt.wrap .i32 (JuliaLean.base.float.reinterpret_Unsigned_Float64 y).val).val
  let D : Int := (x.toRat.2*c.toRat.2 : Nat)
  let N := x.toRat.1*c.toRat.1
  obtain ⟨hx, _, _, _, _, _, _, _, hE⟩ := reduce_index b x hn hh hl
  change 2*(j*D-N) ≤ D at hE
  have hc : c.isfinite = true ∧ c.signbit = false := by cases b <;> decide
  have hd : 0 < D := Int.natCast_pos.mpr (Nat.mul_pos
    (finite_denominator_positive x hx) (finite_denominator_positive c hc.1))
  have hU : 4*N ≤ 1046529*D := by
    cases hs : x.signbit
    · let a := subnormExp64 b
      have ha : a.isfinite = true ∧ a.signbit = false ∧ a.iszero = false := by cases b <;> decide
      have hm := magnitude_cut x a hn ha.1 (hs.trans ha.2.1.symm) ha.2.2
        (by simpa only [ha.2.1, Bool.false_eq_true, ite_false] using hb)
      have hp := rational_cut x a c hx ha.1 hm 4 1046529 (by cases b <;> decide)
      have hN : 0 ≤ N := Int.mul_nonneg ((finite_numerator_sign x hx).1 hs)
        ((finite_numerator_sign c hc.1).1 hc.2)
      have hp' : 4*(N.natAbs : Int) ≤ 1046529*D := Int.ofNat_le.mpr hp
      rw [Int.ofNat_natAbs_of_nonneg hN] at hp'
      exact hp'
    · have hN : N ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg ((finite_numerator_sign x hx).2 hs)
        ((finite_numerator_sign c hc.1).1 hc.2)
      omega
  have upper (j D N : Int) (hd : 0 < D) (he : 2*(j*D-N) ≤ D)
      (hu : 4*N ≤ 1046529*D) : j ≤ 261632 := by
    by_cases h : j ≤ 261632
    · exact h
    · have h' := Int.mul_le_mul_of_nonneg_right (show 261633 ≤ j by omega) (Int.le_of_lt hd)
      omega
  exact upper j D N hd hE hU

private theorem index_sign_of_error (j D N : Int) (hd : 0 < D)
    (hL : -D ≤ 2*(j*D-N)) (hU : 2*(j*D-N) ≤ D) :
    (N ≤ 0 → j ≤ 0) ∧ (0 ≤ N → 0 ≤ j) := by
  constructor
  · intro hn
    by_cases h : j ≤ 0
    · exact h
    have hb : 1 ≤ j := by omega
    have hj : D ≤ j*D := by
      simpa only [Int.one_mul] using Int.mul_le_mul_of_nonneg_right hb (Int.le_of_lt hd)
    omega
  · intro hn
    by_cases h : 0 ≤ j
    · exact h
    have hb : j ≤ -1 := by omega
    have hj : j*D ≤ -D := by
      simpa only [Int.neg_mul, Int.one_mul] using Int.mul_le_mul_of_nonneg_right hb (Int.le_of_lt hd)
    omega

theorem reduce_index_sign (b : ExpBase) (minusOne : Bool) (x : F64) (hn : x.isnan = false)
    (hh : FP.lt (reductionUpper64 b minusOne) x = false) (hl : FP.lt x (minExp64 b) = false) :
    let y := FP.muladd x (logBo256Inv b) magicRoundConst64
    let j := (JInt.wrap .i32 (JuliaLean.base.float.reinterpret_Unsigned_Float64 y).val).val
    (x.toRat.1 ≤ 0 → j ≤ 0) ∧ (0 ≤ x.toRat.1 → 0 ≤ j) := by
  let c := logBo256Inv b
  let y := FP.muladd x c magicRoundConst64
  let j := (JInt.wrap .i32 (JuliaLean.base.float.reinterpret_Unsigned_Float64 y).val).val
  let D : Int := (x.toRat.2*c.toRat.2 : Nat)
  let N := x.toRat.1*c.toRat.1
  obtain ⟨hx, _, _, _, _, _, _, hL, hU⟩ := reduce_index_with b minusOne x hn hh hl
  change -D ≤ 2*(j*D-N) at hL
  change 2*(j*D-N) ≤ D at hU
  have hc : c.isfinite = true := by cases b <;> decide
  have hD : 0 < D := Int.natCast_pos.mpr (Nat.mul_pos
    (finite_denominator_positive x hx) (finite_denominator_positive c hc))
  have hc' : 0 ≤ c.toRat.1 := by cases b <;> decide
  change (x.toRat.1 ≤ 0 → j ≤ 0) ∧ (0 ≤ x.toRat.1 → 0 ≤ j)
  have hs := index_sign_of_error j D N hD hL hU
  exact ⟨fun h => hs.1 (Int.mul_nonpos_of_nonpos_of_nonneg h hc'),
    fun h => hs.2 (Int.mul_nonneg h hc')⟩

/-- Rational bounds with endpoints in units of `2^-52`. -/
def Box64 (lo hi : Int) (x : F64) : Prop :=
  x.isfinite = true ∧ lo*(x.toRat.2 : Int) ≤ 4503599627370496*x.toRat.1 ∧
    4503599627370496*x.toRat.1 ≤ hi*(x.toRat.2 : Int)

instance (lo hi : Int) (x : F64) : Decidable (Box64 lo hi x) := by
  unfold Box64
  infer_instance

private theorem raw_box (n : Int) (d : Nat) (s : Bool) (lo hi : Int)
    (hd : 0 < d) (hb : n.natAbs < d*4)
    (hzL : lo ≤ 0) (hzU : 0 ≤ hi)
    (hL : (lo+1)*(d : Int) ≤ 4503599627370496*n)
    (hU : 4503599627370496*n ≤ (hi-1)*(d : Int)) :
    Box64 lo hi (Fl.ofF64 (Float.F64.roundRat n d s)) := by
  have hz (sign : Bool) : Box64 lo hi (Fl.zero sign) := by
    unfold Box64
    rw [DecodedPacking.zero_numerator, Int.mul_zero]
    exact ⟨zero_finite .f64 sign,
      Int.mul_nonpos_of_nonpos_of_nonneg hzL (Int.natCast_nonneg _),
      Int.mul_nonneg hzU (Int.natCast_nonneg _)⟩
  by_cases hn : n = 0
  · rw [hn]
    simpa only [Float.F64.roundRat, beq_iff_eq, Nat.ne_of_gt hd, ite_false, ite_true,
      Binary64Rounding.ofF64_zero] using hz s
  by_cases he : -1075 ≤ Float.F64.floorLog2Rat n.natAbs d
  · rw [FloatOperations.ofF64_roundRat_above_underflow _ _ _ hd hn he]
    exact RoundBound.round_between .f64 n d s 2 lo hi hd (by decide) hb hL hU
  · have he' : Float.F64.floorLog2Rat n.natAbs d < -1075 := by omega
    have ho : ¬ Float.F64.floorLog2Rat n.natAbs d ≥ 1024 := by omega
    simpa only [Float.F64.roundRat, beq_iff_eq, Nat.ne_of_gt hd, hn, ho, he', ite_false, ite_true,
      Binary64Rounding.ofF64_zero] using hz (decide (n < 0))

private theorem fma64_exact (x y z : F64) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) :
    ∃ s : Bool, FP.muladd x y z = Fl.ofF64 (Float.F64.roundRat
      (x.toRat.1*y.toRat.1*(z.toRat.2 : Int)+z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int))
      (x.toRat.2*y.toRat.2*z.toRat.2) s) := by
  let a := Fl.toF64 x
  let b := Fl.toF64 y
  let c := Fl.toF64 z
  have ha : a.isfinite = true := (raw_decode x).1.trans hx
  have hb : b.isfinite = true := (raw_decode y).1.trans hy
  have hc : c.isfinite = true := (raw_decode z).1.trans hz
  refine ⟨(a.signbit != b.signbit) && c.signbit, ?_⟩
  change (FP.ofD (Float.F64.fma (FP.toD x) (FP.toD y) (FP.toD z)) : F64) = _
  rw [ofD64, toD64, toD64, toD64]
  change Fl.ofF64 (Float.F64.fma a b c) = _
  simp only [Float.F64.fma, Binary64Zeros.finite_not_nan _ ha, Binary64Zeros.finite_not_nan _ hb,
    Binary64Zeros.finite_not_nan _ hc, Binary64Zeros.finite_not_inf _ ha,
    Binary64Zeros.finite_not_inf _ hb, Binary64Zeros.finite_not_inf _ hc,
    Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false]
  have hA : a.toRat = x.toRat := (raw_decode x).2
  have hB : b.toRat = y.toRat := (raw_decode y).2
  have hC : c.toRat = z.toRat := (raw_decode z).2
  rw [hA, hB, hC]

private theorem fma_integer_box (q u x : F64) (j m : Int) (hq : q.isfinite = true)
    (hu : u.isfinite = true) (hx : x.isfinite = true) (hqr : q.toRat.1 = j*(q.toRat.2 : Int))
    (hm : 0 ≤ m ∧ m ≤ 4503599627370496)
    (hL : (-m+1)*((u.toRat.2 : Int)*(x.toRat.2 : Int)) ≤
      4503599627370496*(j*u.toRat.1*(x.toRat.2 : Int)+x.toRat.1*(u.toRat.2 : Int)))
    (hU : 4503599627370496*(j*u.toRat.1*(x.toRat.2 : Int)+x.toRat.1*(u.toRat.2 : Int)) ≤
      (m-1)*((u.toRat.2 : Int)*(x.toRat.2 : Int))) :
    Box64 (-m) m (FP.muladd q u x) := by
  let d := u.toRat.2*x.toRat.2
  let n := j*u.toRat.1*(x.toRat.2 : Int)+x.toRat.1*(u.toRat.2 : Int)
  let a := q.toRat.2
  have hd := Nat.mul_pos (finite_denominator_positive u hu) (finite_denominator_positive x hx)
  have ha := finite_denominator_positive q hq
  have hD : (0 : Int) < d := Int.natCast_pos.mpr hd
  have hL' : (-m+1)*(d : Int) ≤ 4503599627370496*n := by
    simpa only [d, Int.natCast_mul] using hL
  have hU' : 4503599627370496*n ≤ (m-1)*(d : Int) := by
    simpa only [d, Int.natCast_mul] using hU
  have hcap : n.natAbs < d*4 := by
    have h := Int.mul_le_mul_of_nonneg_right (show m-1 ≤ 4503599627370496 by omega) (Int.le_of_lt hD)
    have h' := Int.mul_le_mul_of_nonneg_right (show -4503599627370496 ≤ -m+1 by omega) (Int.le_of_lt hD)
    omega
  obtain ⟨s, hs⟩ := fma64_exact q u x hq hu hx
  have he : FP.muladd q u x = Fl.ofF64 (Float.F64.roundRat (n*(a : Int)) (d*a) s) := by
    rw [hs, hqr]
    congr 2
    · simp only [n, a, Int.natCast_mul, Int.add_mul]; ac_rfl
    · dsimp only [d, a]; ac_rfl
  rw [he]
  have hL'' := Int.mul_le_mul_of_nonneg_right hL' (Int.natCast_nonneg a)
  have hU'' := Int.mul_le_mul_of_nonneg_right hU' (Int.natCast_nonneg a)
  have hcap' : (n*(a : Int)).natAbs < d*a*4 := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_right_comm d a 4]
    exact Nat.mul_lt_mul_of_pos_right hcap ha
  apply raw_box _ _ _ _ _ (Nat.mul_pos hd ha) hcap' (by omega) hm.1
  · simpa only [d, a, Int.natCast_mul, Int.mul_assoc] using hL''
  · simpa only [d, a, Int.natCast_mul, Int.mul_assoc] using hU''

private def firstCap : ExpBase → Int
  | .two => 8827055269646
  | .e => 6169931489498
  | .ten => 2657123780149

def residualCap : ExpBase → Int
  | .two => 8872091265920
  | .e => 6214967485771
  | .ten => 2702159776422

private theorem first_residual (b : ExpBase) (x jd d : Int)
    (hl : -1075*d ≤ x) (hu : x ≤ 1075*d)
    (heL : -(d*(logBo256Inv b).toRat.2) ≤
      2*(jd*(logBo256Inv b).toRat.2-x*(logBo256Inv b).toRat.1))
    (heU : 2*(jd*(logBo256Inv b).toRat.2-x*(logBo256Inv b).toRat.1) ≤
      d*(logBo256Inv b).toRat.2) :
    let u := (logBo256U b).toRat
    let m := firstCap b
    (-m+1)*((u.2 : Int)*d) ≤ 4503599627370496*(jd*u.1+x*u.2) ∧
      4503599627370496*(jd*u.1+x*u.2) ≤ (m-1)*((u.2 : Int)*d) := by
  have hC (b : ExpBase) : (logBo256Inv b).toRat = (match b with
      | .two => (4503599627370496, 17592186044416)
      | .e => (6497320848556798, 17592186044416)
      | .ten => (7480317065143153, 8796093022208)) := by cases b <;> decide
  have hU (b : ExpBase) : (logBo256U b).toRat = (match b with
      | .two => (-4503599627370496, 1152921504606846976)
      | .e => (-6243314768019456, 2305843009213693952)
      | .ten => (-5422874304708608, 4611686018427387904)) := by cases b <;> decide
  rw [hC] at heL heU
  rw [hU]
  cases b <;> dsimp only [firstCap] at heL heU ⊢ <;> constructor <;> omega

private theorem correction_residual (b : ExpBase) (j : Int) (hjL : -275200 ≤ j) (hjU : j ≤ 262144) :
    let l := (logBo256L b).toRat
    let m := residualCap b - firstCap b - 1;
    (-m)*(l.2 : Int) ≤ 4503599627370496*(j*l.1) ∧
      4503599627370496*(j*l.1) ≤ m*(l.2 : Int) := by
  have hL (b : ExpBase) : (logBo256L b).toRat = (match b with
      | .two => (0, 2^1074)
      | .e => (-5013196084208564, 79228162514264337593543950336)
      | .ten => (-8417842974672045, 79228162514264337593543950336)) := by cases b <;> decide
  rw [hL]
  cases b <;> dsimp only [residualCap, firstCap] <;> constructor <;> omega

private theorem add_correction (M K D P Q : Int)
    (hpL : -((M-K-1)*D) ≤ P) (hpU : P ≤ (M-K-1)*D)
    (hqL : -(K*D) ≤ Q) (hqU : Q ≤ K*D) :
    (-M+1)*D ≤ P+Q ∧ P+Q ≤ (M-1)*D := by
  simp only [Int.add_mul, Int.neg_mul, Int.sub_mul, Int.one_mul] at hpL hpU ⊢
  omega

/-- Both source FMAs leave the reduced argument in a base-specific interval. -/
theorem reduce_residual_with (b : ExpBase) (minusOne : Bool) (x : F64) (hn : x.isnan = false)
    (hh : FP.lt (reductionUpper64 b minusOne) x = false) (hl : FP.lt x (minExp64 b) = false) :
    let y := FP.muladd x (logBo256Inv b) magicRoundConst64
    let q := FP.sub y magicRoundConst64
    let r := FP.muladd q (logBo256U b) x
    Box64 (-residualCap b) (residualCap b) (FP.muladd q (logBo256L b) r) := by
  let c := logBo256Inv b
  let u := logBo256U b
  let l := logBo256L b
  let y := FP.muladd x c magicRoundConst64
  let j := (JInt.wrap .i32 (JuliaLean.base.float.reinterpret_Unsigned_Float64 y).val).val
  let q := FP.sub y magicRoundConst64
  let r := FP.muladd q u x
  let dx : Int := x.toRat.2
  let a := x.toRat.1
  obtain ⟨hx, hcap, hq, hqr, hjL, hjU, _, heL, heU⟩ := reduce_index_with b minusOne x hn hh hl
  have hcap' : (a.natAbs : Int) ≤ 1075*dx := Int.ofNat_le.mpr hcap
  have hLu : -1075*dx ≤ a := by omega
  have hUu : a ≤ 1075*dx := by omega
  have hF := first_residual b a (j*dx) dx hLu hUu
    (by simpa only [dx, Int.natCast_mul, Int.mul_assoc] using heL)
    (by simpa only [dx, Int.natCast_mul, Int.mul_assoc] using heU)
  have hu : u.isfinite = true := by cases b <;> decide
  have hl : l.isfinite = true := by cases b <;> decide
  have hr : Box64 (-firstCap b) (firstCap b) r := by
    apply fma_integer_box q u x j (firstCap b) hq hu hx hqr (by cases b <;> decide)
    · simpa only [Int.mul_right_comm j] using hF.1
    · simpa only [Int.mul_right_comm j] using hF.2
  have hcc := correction_residual b j hjL hjU
  let A : Int := r.toRat.2
  let B : Int := l.toRat.2
  let J := j*l.toRat.1
  let R := r.toRat.1
  let M := residualCap b
  let K := firstCap b
  change -(M-K-1)*B ≤ 4503599627370496*J ∧ 4503599627370496*J ≤ (M-K-1)*B at hcc
  have hrL : -K*A ≤ 4503599627370496*R := hr.2.1
  have hrU : 4503599627370496*R ≤ K*A := hr.2.2
  have hcL := Int.mul_le_mul_of_nonneg_right hcc.1 (Int.natCast_nonneg r.toRat.2)
  have hcU := Int.mul_le_mul_of_nonneg_right hcc.2 (Int.natCast_nonneg r.toRat.2)
  have hrcL := Int.mul_le_mul_of_nonneg_right hrL (Int.natCast_nonneg l.toRat.2)
  have hrcU := Int.mul_le_mul_of_nonneg_right hrU (Int.natCast_nonneg l.toRat.2)
  change -(M-K-1)*B*A ≤ (4503599627370496*J)*A at hcL
  change (4503599627370496*J)*A ≤ (M-K-1)*B*A at hcU
  change -K*A*B ≤ (4503599627370496*R)*B at hrcL
  change (4503599627370496*R)*B ≤ K*A*B at hrcU
  simp only [Int.mul_assoc, Int.neg_mul] at hcL hcU hrcL hrcU
  rw [Int.mul_comm B A] at hcL hcU
  have hsum := add_correction M K (A*B) (4503599627370496*(J*A)) (4503599627370496*(R*B))
    hcL hcU hrcL hrcU
  apply fma_integer_box q l r j M hq hl hr.1 hqr (by cases b <;> decide)
  · change (-M+1)*(B*A) ≤ 4503599627370496*(J*A+R*B)
    rw [Int.mul_comm B A, Int.mul_add]
    exact hsum.1
  · change 4503599627370496*(J*A+R*B) ≤ (M-1)*(B*A)
    rw [Int.mul_comm B A, Int.mul_add]
    exact hsum.2

abbrev reduce_residual (b : ExpBase) := reduce_residual_with b false

private theorem fma_zero_numerator (q u x : F64) (hq : q.isfinite = true)
    (hu : u.isfinite = true) (hx : x.isfinite = true) (hz : q.toRat.1 = 0) :
    (FP.muladd q u x).isfinite = true ∧ (FP.muladd q u x).toRat = x.toRat := by
  let a := Fl.toF64 x
  let c := q.toRat.2*u.toRat.2
  have ha := (raw_decode x).1.trans hx
  have hd := Binary64Zeros.finite_denominator a ha
  have hc : 0 < c := Nat.mul_pos (finite_denominator_positive q hq) (finite_denominator_positive u hu)
  obtain ⟨s, hs⟩ := fma64_exact q u x hq hu hx
  rw [hz, Int.zero_mul, Int.zero_mul, Int.zero_add] at hs
  have hr : FP.muladd q u x =
      Fl.ofF64 (Float.F64.roundRat (a.toRat.1*(c : Int)) (a.toRat.2*c) s) := by
    have hA : a.toRat = x.toRat := (raw_decode x).2
    rw [hs, hA]
    congr 2
    exact Nat.mul_comm _ _
  rw [hr]
  by_cases hn : a.toRat.1 = 0
  · have hAz : x.toRat.1 = 0 := (congrArg Prod.fst (raw_decode x).2).symm.trans hn
    have hZ : x.iszero = true :=
      match h : x.iszero with
      | true => rfl
      | false => False.elim (finite_nonzero_numerator x hx h hAz)
    have hzero : Float.F64.roundRat (a.toRat.1*(c : Int)) (a.toRat.2*c) s = Float.F64.zero s := by
      rw [hn, Int.zero_mul]
      exact Binary64Zeros.round_zero _ _ (Nat.mul_pos hd hc)
    rw [hzero, Binary64Rounding.ofF64_zero, DivisionZero.iszero_encoding x hZ]
    generalize x.signbit = r
    cases s <;> cases r <;> decide
  · have hp : a.toRat.1*(c : Int) ≠ 0 := Int.mul_ne_zero hn (Int.ne_of_gt (Int.natCast_pos.mpr hc))
    have hR : Float.F64.roundRat (a.toRat.1*(c : Int)) (a.toRat.2*c) s = a := by
      calc
        _ = Float.F64.roundRat (a.toRat.1*(c : Int)) (a.toRat.2*c) a.signbit := by
          simp only [Float.F64.roundRat, beq_iff_eq, hp, ite_false]
        _ = a := RoundTrip64.roundRat_toRat_common_factor a c ha hc
    rw [hR, show Fl.ofF64 a = x from Binary64Rounding.ofF64_toF64 x]
    exact ⟨hx, rfl⟩

theorem reduce_residual_zero_index (b : ExpBase) (minusOne : Bool) (x : F64)
    (hn : x.isnan = false) (hh : FP.lt (reductionUpper64 b minusOne) x = false)
    (hl : FP.lt x (minExp64 b) = false) :
    let y := FP.muladd x (logBo256Inv b) magicRoundConst64
    let j := (JInt.wrap .i32 (JuliaLean.base.float.reinterpret_Unsigned_Float64 y).val).val
    let q := FP.sub y magicRoundConst64
    let r := FP.muladd q (logBo256L b) (FP.muladd q (logBo256U b) x)
    j = 0 → r.toRat = x.toRat := by
  intro y j q r hj
  obtain ⟨hx, _, hq, hqr, _, _, _, _, _⟩ := reduce_index_with b minusOne x hn hh hl
  change q.isfinite = true at hq
  change q.toRat.1 = j*(q.toRat.2 : Int) at hqr
  rw [hj, Int.zero_mul] at hqr
  have hu : (logBo256U b).isfinite = true := by cases b <;> decide
  have hl' : (logBo256L b).isfinite = true := by cases b <;> decide
  obtain ⟨hf, he⟩ := fma_zero_numerator q (logBo256U b) x hq hu hx hqr
  exact (fma_zero_numerator q (logBo256L b) _ hq hl' hf hqr).2.trans he

private theorem raw_box_between (n : Int) (d : Nat) (s : Bool) (lo hi : Int)
    (hd : 0 < d) (hlo : -18014398509481984 ≤ lo) (hhi : hi ≤ 18014398509481984)
    (hL : (lo+1)*(d : Int) ≤ 4503599627370496*n)
    (hU : 4503599627370496*n ≤ (hi-1)*(d : Int)) :
    Box64 lo hi (Fl.ofF64 (Float.F64.roundRat n d s)) := by
  have hD : (0 : Int) < d := Int.natCast_pos.mpr hd
  have hcap : n.natAbs < d*4 := by
    have h1 := Int.mul_le_mul_of_nonneg_right
      (show -18014398509481983 ≤ lo+1 by omega) (Int.le_of_lt hD)
    have h2 := Int.mul_le_mul_of_nonneg_right
      (show hi-1 ≤ 18014398509481983 by omega) (Int.le_of_lt hD)
    omega
  by_cases hn : n = 0
  · have h1 : lo ≤ 0 := by
      by_cases h : lo ≤ 0
      · exact h
      · have := Int.mul_pos (show 0 < lo+1 by omega) hD
        omega
    have h2 : 0 ≤ hi := by
      by_cases h : 0 ≤ hi
      · exact h
      · have := Int.mul_neg_of_neg_of_pos (show hi-1 < 0 by omega) hD
        omega
    exact raw_box n d s lo hi hd hcap h1 h2 hL hU
  by_cases he : -1075 ≤ Float.F64.floorLog2Rat n.natAbs d
  · rw [FloatOperations.ofF64_roundRat_above_underflow _ _ _ hd hn he]
    exact RoundBound.round_between .f64 n d s 2 lo hi hd (by decide) hcap hL hU
  · have hs := scaled_numerator_lt n.natAbs d 0 (-53) hd (by
      change ¬ -1075 ≤ Fl.floorLog2Rat n.natAbs d at he
      omega)
    change n.natAbs*9007199254740992 < d*1*2 at hs
    have ha : ((n.natAbs : Nat) : Int)*9007199254740992 < (d : Int)*2 := by
      have h := Int.ofNat_lt.mpr hs
      simp only [Nat.mul_one, Int.natCast_mul] at h
      exact h
    have h1 : lo ≤ 0 := by
      by_cases h : lo ≤ 0
      · exact h
      · have hp := Int.mul_le_mul_of_nonneg_right (show 1 ≤ lo+1 by omega) (Int.le_of_lt hD)
        rw [Int.one_mul] at hp
        omega
    have h2 : 0 ≤ hi := by
      by_cases h : 0 ≤ hi
      · exact h
      · have hp := Int.mul_le_mul_of_nonneg_right (show hi-1 ≤ -1 by omega) (Int.le_of_lt hD)
        rw [Int.neg_mul, Int.one_mul] at hp
        omega
    exact raw_box n d s lo hi hd hcap h1 h2 hL hU

private theorem product_symmetric (a b d e X Y : Int) (hX : 0 ≤ X) (hd : 0 ≤ d)
    (haL : -X*d ≤ 4503599627370496*a) (haU : 4503599627370496*a ≤ X*d)
    (hbL : 0 ≤ 4503599627370496*b) (hbU : 4503599627370496*b ≤ Y*e) :
    -(X*Y*(d*e)) ≤ (4503599627370496*4503599627370496)*(a*b) ∧
      (4503599627370496*4503599627370496)*(a*b) ≤ X*Y*(d*e) := by
  have h1 := Int.mul_le_mul_of_nonneg_right haL hbL
  have h2 := Int.mul_le_mul_of_nonneg_right haU hbL
  have h3 := Int.mul_le_mul_of_nonneg_left hbU (Int.mul_nonneg hX hd)
  rw [Int.neg_mul, Int.neg_mul] at h1
  rw [show (X*d)*(Y*e) = X*Y*(d*e) by ac_rfl] at h3
  rw [show (4503599627370496*a)*(4503599627370496*b) =
      (4503599627370496*4503599627370496)*(a*b) by ac_rfl] at h1 h2
  omega

/-- A rounded fused operation with a symmetric argument and a nonnegative multiplier. -/
theorem fma_box64 (X Y L U lo hi : Int) (x y z : F64) (hX : 0 ≤ X)
    (hx : Box64 (-X) X x) (hy : Box64 0 Y y) (hz : Box64 L U z)
    (hl : (lo+1)*4503599627370496 ≤ L*4503599627370496-X*Y)
    (hu : U*4503599627370496+X*Y ≤ (hi-1)*4503599627370496)
    (hlo : -18014398509481984 ≤ lo) (hhi : hi ≤ 18014398509481984) :
    Box64 lo hi (FP.muladd x y z) := by
  let S : Int := 4503599627370496
  let dx : Int := x.toRat.2
  let dy : Int := y.toRat.2
  let dz : Int := z.toRat.2
  let d := x.toRat.2*y.toRat.2*z.toRat.2
  let p := x.toRat.1*y.toRat.1
  let zt := z.toRat.1*(dx*dy)
  let n := p*dz+zt
  have hd := Nat.mul_pos (Nat.mul_pos (finite_denominator_positive x hx.1)
    (finite_denominator_positive y hy.1)) (finite_denominator_positive z hz.1)
  have hc : (d : Int) = dx*dy*dz := by simp only [d, dx, dy, dz, Int.natCast_mul]
  have hD : (0 : Int) ≤ d := Int.natCast_nonneg _
  have ht : 0 ≤ S*(dx*dy) := Int.mul_nonneg (by decide)
    (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  have hy0 : 0 ≤ S*y.toRat.1 := by simpa only [Int.zero_mul] using hy.2.1
  obtain ⟨hpL, hpU⟩ := product_symmetric x.toRat.1 y.toRat.1 dx dy X Y hX
    (Int.natCast_nonneg _) hx.2.1 hx.2.2 hy0 hy.2.2
  change -(X*Y*(dx*dy)) ≤ (S*S)*p at hpL
  change (S*S)*p ≤ X*Y*(dx*dy) at hpU
  have hpL' := Int.mul_le_mul_of_nonneg_right hpL (Int.natCast_nonneg z.toRat.2)
  have hpU' := Int.mul_le_mul_of_nonneg_right hpU (Int.natCast_nonneg z.toRat.2)
  change -(X*Y*(dx*dy))*dz ≤ (S*S)*p*dz at hpL'
  change (S*S)*p*dz ≤ X*Y*(dx*dy)*dz at hpU'
  rw [Int.neg_mul, Int.mul_assoc (X*Y), Int.mul_assoc (S*S), ← hc] at hpL'
  rw [Int.mul_assoc (X*Y), Int.mul_assoc (S*S), ← hc] at hpU'
  have hzL : (L*S)*(d : Int) ≤ (S*S)*zt := by
    have h := Int.mul_le_mul_of_nonneg_right hz.2.1 ht
    change (L*dz)*(S*(dx*dy)) ≤ (S*z.toRat.1)*(S*(dx*dy)) at h
    rw [hc]
    simpa only [zt, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using h
  have hzU : (S*S)*zt ≤ (U*S)*(d : Int) := by
    have h := Int.mul_le_mul_of_nonneg_right hz.2.2 ht
    change (S*z.toRat.1)*(S*(dx*dy)) ≤ (U*dz)*(S*(dx*dy)) at h
    rw [hc]
    simpa only [zt, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using h
  have hl' := Int.mul_le_mul_of_nonneg_right hl hD
  have hu' := Int.mul_le_mul_of_nonneg_right hu hD
  change ((lo+1)*S)*(d : Int) ≤ (L*S-X*Y)*(d : Int) at hl'
  change (U*S+X*Y)*(d : Int) ≤ ((hi-1)*S)*(d : Int) at hu'
  rw [Int.sub_mul] at hl'
  rw [Int.add_mul] at hu'
  obtain ⟨s, hs⟩ := fma64_exact x y z hx.1 hy.1 hz.1
  rw [hs]
  change Box64 lo hi (Fl.ofF64 (Float.F64.roundRat n d s))
  apply raw_box_between n d s lo hi hd hlo hhi
  · have h : ((lo+1)*(d : Int))*S ≤ (S*n)*S := by
      rw [Int.mul_right_comm (lo+1), Int.mul_right_comm S n S, Int.mul_assoc S S,
        show n = p*dz+zt from rfl, Int.mul_add]
      omega
    exact Int.le_of_mul_le_mul_right h (show 0 < S by decide)
  · have h : (S*n)*S ≤ ((hi-1)*(d : Int))*S := by
      rw [Int.mul_right_comm (hi-1), Int.mul_right_comm S n S, Int.mul_assoc S S,
        show n = p*dz+zt from rfl, Int.mul_add]
      omega
    exact Int.le_of_mul_le_mul_right h (show 0 < S by decide)

/-- Rounded multiplication with a symmetric argument and a nonnegative multiplier. -/
private theorem mul_box64_core (X Y M hi : Int) (x y : F64) (hX : 0 ≤ X)
    (hx : Box64 (-X) X x) (hy : Box64 0 Y y)
    (hm : X*Y ≤ (M-1)*4503599627370496) (hM : M ≤ 18014398509481984)
    (hhi : hi ≤ 18014398509481984)
    (hu : (4503599627370496*4503599627370496)*(x.toRat.1*y.toRat.1) ≤
      ((hi-1)*4503599627370496)*((x.toRat.2*y.toRat.2 : Nat) : Int)) :
    Box64 (-M) hi (FP.mul x y) := by
  let S : Int := 4503599627370496
  let a := Fl.toF64 x
  let b := Fl.toF64 y
  let p := x.toRat.1*y.toRat.1
  let d := x.toRat.2*y.toRat.2
  have hd := Nat.mul_pos (finite_denominator_positive x hx.1) (finite_denominator_positive y hy.1)
  have hD : (0 : Int) ≤ d := Int.natCast_nonneg _
  have hy0 : 0 ≤ S*y.toRat.1 := by simpa only [Int.zero_mul] using hy.2.1
  have hp := product_symmetric x.toRat.1 y.toRat.1 x.toRat.2 y.toRat.2 X Y hX
    (Int.natCast_nonneg _) hx.2.1 hx.2.2 hy0 hy.2.2
  change -(X*Y*((x.toRat.2 : Int)*(y.toRat.2 : Int))) ≤ (S*S)*p ∧
    (S*S)*p ≤ X*Y*((x.toRat.2 : Int)*(y.toRat.2 : Int)) at hp
  change -(X*Y*(d : Int)) ≤ (S*S)*p ∧ (S*S)*p ≤ X*Y*(d : Int) at hp
  have h := Int.mul_le_mul_of_nonneg_right hm hD
  change (X*Y)*(d : Int) ≤ ((M-1)*S)*(d : Int) at h
  have hx' : a.isfinite = true := (raw_decode x).1.trans hx.1
  have hy' : b.isfinite = true := (raw_decode y).1.trans hy.1
  have hr : Float.F64.mul a b = Float.F64.roundRat p d (a.signbit != b.signbit) := by
    simp only [Float.F64.mul, Binary64Zeros.finite_not_nan _ hx', Binary64Zeros.finite_not_nan _ hy',
      Binary64Zeros.finite_not_inf _ hx', Binary64Zeros.finite_not_inf _ hy', Bool.false_and,
      Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false]
    have hA : a.toRat = x.toRat := (raw_decode x).2
    have hB : b.toRat = y.toRat := (raw_decode y).2
    rw [hA, hB]
  change Box64 (-M) hi (FP.ofD (Float.F64.mul (FP.toD x) (FP.toD y)))
  rw [ofD64, toD64, toD64, hr]
  apply raw_box_between p d _ _ _ hd (by omega) hhi
  · have hL : ((-M+1)*(d : Int))*S ≤ (S*p)*S := by
      rw [show -M+1 = -(M-1) by omega, Int.mul_right_comm (-(M-1)),
        Int.mul_right_comm S p S, Int.neg_mul, Int.neg_mul]
      have hL := hp.1
      omega
    exact Int.le_of_mul_le_mul_right hL (show 0 < S by decide)
  · have hU : (S*p)*S ≤ ((hi-1)*(d : Int))*S := by
      rw [Int.mul_right_comm S p S, Int.mul_right_comm (hi-1)]
      exact hu
    exact Int.le_of_mul_le_mul_right hU (show 0 < S by decide)

theorem mul_box64 (X Y M : Int) (x y : F64) (hX : 0 ≤ X)
    (hx : Box64 (-X) X x) (hy : Box64 0 Y y)
    (hm : X*Y ≤ (M-1)*4503599627370496) (hM : M ≤ 18014398509481984) :
    Box64 (-M) M (FP.mul x y) := by
  apply mul_box64_core X Y M M x y hX hx hy hm hM hM
  have hy0 : 0 ≤ 4503599627370496*y.toRat.1 := by simpa only [Int.zero_mul] using hy.2.1
  have h := (product_symmetric x.toRat.1 y.toRat.1 x.toRat.2 y.toRat.2 X Y hX
    (Int.natCast_nonneg _) hx.2.1 hx.2.2 hy0 hy.2.2).2
  rw [← Int.natCast_mul] at h
  exact Int.le_trans h (Int.mul_le_mul_of_nonneg_right hm (Int.natCast_nonneg _))

theorem Box64.weaken {lo hi lo' hi' : Int} {x : F64}
    (h : Box64 lo hi x) (hl : lo' ≤ lo) (hu : hi ≤ hi') : Box64 lo' hi' x :=
  ⟨h.1, Int.le_trans (Int.mul_le_mul_of_nonneg_right hl (Int.natCast_nonneg _)) h.2.1,
    Int.le_trans h.2.2 (Int.mul_le_mul_of_nonneg_right hu (Int.natCast_nonneg _))⟩

private theorem mul_kernel_box (X L U : Int) (x y : F64) (hX : 0 ≤ X)
    (hx : Box64 (-X) X x) (hy : Box64 L U y) (hL : 2251799813685248 ≤ L)
    (hm : X*U ≤ (6305039478320-1)*4503599627370496) :
    Box64 (-6305039478320) 6305039478320 (FP.mul x y) ∧
      (Box64 (-X) (-100) x → Box64 (-6305039478320) (-49) (FP.mul x y)) := by
  have hy0 := hy.weaken (show 0 ≤ L by omega) (Int.le_refl _)
  refine ⟨mul_box64 X U _ x y hX hx hy0 hm (by decide), ?_⟩
  intro hxn
  apply mul_box64_core X U _ _ x y hX hx hy0 hm (by decide) (by decide)
  let dx : Int := x.toRat.2
  let dy : Int := y.toRat.2
  let S : Int := 4503599627370496
  have hy' : 2251799813685248*dy ≤ S*y.toRat.1 :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right hL (Int.natCast_nonneg _)) hy.2.1
  have hy0' : 0 ≤ S*y.toRat.1 := by simpa only [Int.zero_mul] using hy0.2.1
  have h1 := Int.mul_le_mul_of_nonneg_right hxn.2.2 hy0'
  have h2 := Int.mul_le_mul_of_nonneg_left hy' (show 0 ≤ 100*dx from Int.mul_nonneg (by decide) (Int.natCast_nonneg _))
  change (S*x.toRat.1)*(S*y.toRat.1) ≤ (-100*dx)*(S*y.toRat.1) at h1
  rw [show (-100*dx)*(S*y.toRat.1) = -((100*dx)*(S*y.toRat.1)) by simp only [Int.neg_mul]] at h1
  have h := Int.le_trans h1 (Int.neg_le_neg h2)
  rw [show (S*x.toRat.1)*(S*y.toRat.1) = (S*S)*(x.toRat.1*y.toRat.1) by ac_rfl] at h
  have he : -((100*dx)*(2251799813685248*dy)) =
      ((-49-1)*4503599627370496)*((x.toRat.2*y.toRat.2 : Nat) : Int) := by
    change -((100*dx)*(2251799813685248*dy)) = _ 
    rw [Int.natCast_mul]
    calc
      _ = -(100*2251799813685248)*(dx*dy) := by rw [Int.neg_mul]; congr 1; ac_rfl
      _ = _ := rfl
  exact he ▸ h

theorem kernel_two_factor (x : F64) (hx : Box64 (-residualCap .two) (residualCap .two) x) :
    ∃ p : F64, Box64 3119525102155227 3123789666010078 p ∧
      expm1bKernel .two x = FP.mul x p := by
  have h1 := fma_box64 8872091265920 43316204650026 249968311736605 249968311736606
    249882978813443 250053644659768 x (FP.lit .f64 0x3f83b2ab7edf14f2)
    (FP.lit .f64 0x3fac6b090da323ac) (by decide) hx (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have h2 := fma_box64 8872091265920 250053644659768 1081884007225521 1081884007225522
    1081391401545540 1082376612905503 x _ (FP.lit .f64 0x3fcebfbdff82c58a)
    (by decide) hx (h1.weaken (by decide) (by decide)) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have h3 := fma_box64 8872091265920 1082376612905503 3121657384082652 3121657384082653
    3119525102155227 3123789666010078 x _ (FP.lit .f64 0x3fe62e42fefa39b9)
    (by decide) hx (h2.weaken (by decide) (by decide)) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨_,h3,rfl⟩

theorem kernel_e_factor (x : F64) (hx : Box64 (-residualCap .e) (residualCap .e) x) :
    ∃ p : F64, Box64 4500490713691726 4506708541049187 p ∧
      expm1bKernel .e x = FP.mul x p := by
  have h1 := fma_box64 6214967485771 187649993072589 750600023883261 750600023883262
    750341066892819 750858980873704 x (FP.lit .f64 0x3fa5555565bbf98f)
    (FP.lit .f64 0x3fc555557e55efed) (by decide) hx (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have h2 := fma_box64 6214967485771 750858980873704 2251799813685246 2251799813685247
    2250763628291639 2252835999078854 x _ (FP.lit .f64 0x3fdffffffffffffb)
    (by decide) hx (h1.weaken (by decide) (by decide)) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have h3 := fma_box64 6214967485771 2252835999078854 4503599627370456 4503599627370457
    4500490713691726 4506708541049187 x _ (FP.lit .f64 0x3fefffffffffffb1)
    (by decide) hx (h2.weaken (by decide) (by decide)) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨_,h3,rfl⟩

/-- On the reduced interval, the exponential correction is within 0.0014 of zero. -/
theorem kernel_box (b : ExpBase) (x : F64)
    (hx : Box64 (-residualCap b) (residualCap b) x) :
    Box64 (-6305039478320) 6305039478320 (expm1bKernel b x) ∧
      (Box64 (-residualCap b) (-100) x → Box64 (-6305039478320) (-49) (expm1bKernel b x)) := by
  cases b with
  | two =>
    obtain ⟨p, hp, he⟩ := kernel_two_factor x hx
    rw [he]
    exact mul_kernel_box 8872091265920 3119525102155227 3123789666010078 x p (by decide) hx
      hp (by decide) (by decide)
  | e =>
    obtain ⟨p, hp, he⟩ := kernel_e_factor x hx
    rw [he]
    exact mul_kernel_box 6214967485771 4500490713691726 4506708541049187 x p (by decide) hx
      hp (by decide) (by decide)
  | ten =>
    have h1 := fma_box64 2702159776422 5274864493910892 9163378799821466 9163378799821466
      9160213881125118 9166543718517814 x (FP.lit .f64 0x3ff2bd761865db6c)
      (FP.lit .f64 0x40004705b127214d) (by decide) hx (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have h2 := fma_box64 2702159776422 9166543718517814 11938813177353418 11938813177353418
      11933313251122306 11944313103584530 x _ (FP.lit .f64 0x40053524c73cea65)
      (by decide) hx (h1.weaken (by decide) (by decide)) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have h3 := fma_box64 2702159776422 11944313103584530 10369921366796752 10369921366796752
      10362754778934601 10377087954658903 x _ (FP.lit .f64 0x40026bb1bbb554e8)
      (by decide) hx (h2.weaken (by decide) (by decide)) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    exact mul_kernel_box 2702159776422 10362754778934601 10377087954658903 x _ (by decide) hx
      h3 (by decide) (by decide)

/-- Add two values when the output interval allows one rounding error. -/
theorem add_box64 (L U l u lo hi : Int) (x y : F64)
    (hx : Box64 L U x) (hy : Box64 l u y) (hL : lo+1 ≤ L+l) (hU : U+u ≤ hi-1)
    (hlo : -18014398509481984 ≤ lo) (hhi : hi ≤ 18014398509481984) :
    Box64 lo hi (FP.add x y) := by
  let S : Int := 4503599627370496
  let a := Fl.toF64 x
  let b := Fl.toF64 y
  let p := x.toRat.1*(y.toRat.2 : Int)
  let q := y.toRat.1*(x.toRat.2 : Int)
  let d := x.toRat.2*y.toRat.2
  have hd := Nat.mul_pos (finite_denominator_positive x hx.1) (finite_denominator_positive y hy.1)
  have hD : (0 : Int) ≤ d := Int.natCast_nonneg _
  have hx' : a.isfinite = true := (raw_decode x).1.trans hx.1
  have hy' : b.isfinite = true := (raw_decode y).1.trans hy.1
  have hr : Float.F64.add a b = Float.F64.roundRat (p+q) d (a.signbit && b.signbit) := by
    simp only [Float.F64.add, Binary64Zeros.finite_not_nan _ hx', Binary64Zeros.finite_not_nan _ hy',
      Binary64Zeros.finite_not_inf _ hx', Binary64Zeros.finite_not_inf _ hy', Bool.false_eq_true, ite_false]
    have hA : a.toRat = x.toRat := (raw_decode x).2
    have hB : b.toRat = y.toRat := (raw_decode y).2
    rw [hA, hB]
  have h1 : L*(d : Int) ≤ S*p := by
    have h := Int.mul_le_mul_of_nonneg_right hx.2.1 (Int.natCast_nonneg y.toRat.2)
    simpa only [d, p, Int.natCast_mul, Int.mul_assoc] using h
  have h2 : S*p ≤ U*(d : Int) := by
    have h := Int.mul_le_mul_of_nonneg_right hx.2.2 (Int.natCast_nonneg y.toRat.2)
    simpa only [d, p, Int.natCast_mul, Int.mul_assoc] using h
  have h3 : l*(d : Int) ≤ S*q := by
    have h := Int.mul_le_mul_of_nonneg_right hy.2.1 (Int.natCast_nonneg x.toRat.2)
    simpa only [d, q, Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h
  have h4 : S*q ≤ u*(d : Int) := by
    have h := Int.mul_le_mul_of_nonneg_right hy.2.2 (Int.natCast_nonneg x.toRat.2)
    simpa only [d, q, Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h
  have hlo' := Int.mul_le_mul_of_nonneg_right hL hD
  have hhi' := Int.mul_le_mul_of_nonneg_right hU hD
  rw [Int.add_mul L l] at hlo'
  rw [Int.add_mul U u] at hhi'
  change Box64 lo hi (FP.ofD (Float.F64.add (FP.toD x) (FP.toD y)))
  rw [ofD64, toD64, toD64, hr]
  apply raw_box_between _ _ _ _ _ hd hlo hhi
  · change (lo+1)*(d : Int) ≤ S*(p+q)
    rw [Int.mul_add]
    omega
  · change S*(p+q) ≤ (hi-1)*(d : Int)
    rw [Int.mul_add]
    omega

private def tableWordCheck (i : Nat) : Bool :=
  let j := JuliaLean.MathFuncs.jTable.getD i 0
  decide (Box64 4503599627370496 8982844293129177
    (FP.lit .f64 (Nat.lor 0x3ff0000000000000 (Nat.land j (2^52-1)))) ∧
    Box64 0 1 (FP.lit .f64 (Nat.lor 0x3c00000000000000 (j/256))))

private theorem table_check : (List.range 256).all tableWordCheck = true := by
  decide +kernel

theorem table_boxes (j : JInt .i32) :
    Box64 4503599627370496 8982844293129177 (tableUnpack j).1 ∧
      Box64 0 1 (tableUnpack j).2 := by
  have h := (List.all_eq_true.mp table_check) ((j.val%256).toNat)
    (List.mem_range.mpr (by omega))
  exact of_decide_eq_true h

private theorem fma_comm_finite (x y z : F64) (hx : x.isfinite = true)
    (hy : y.isfinite = true) (hz : z.isfinite = true) : FP.muladd x y z = FP.muladd y x z := by
  let a := FP.toD x
  let b := FP.toD y
  let c := FP.toD z
  have ha : a.isfinite = true := by dsimp only [a]; rw [toD64]; exact (raw_decode x).1.trans hx
  have hb : b.isfinite = true := by dsimp only [b]; rw [toD64]; exact (raw_decode y).1.trans hy
  have hc : c.isfinite = true := by dsimp only [c]; rw [toD64]; exact (raw_decode z).1.trans hz
  change (FP.ofD (Float.F64.fma a b c) : F64) = FP.ofD (Float.F64.fma b a c)
  congr 1
  simp only [Float.F64.fma, Binary64Zeros.finite_not_nan _ ha, Binary64Zeros.finite_not_nan _ hb,
    Binary64Zeros.finite_not_nan _ hc, Binary64Zeros.finite_not_inf _ ha, Binary64Zeros.finite_not_inf _ hb,
    Binary64Zeros.finite_not_inf _ hc, Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false]
  rw [Int.mul_comm a.toRat.1 b.toRat.1, Nat.mul_comm a.toRat.2 b.toRat.2,
    show (a.signbit != b.signbit) = (b.signbit != a.signbit) from bne_comm]

theorem fast_part_box (j : JInt .i32) (p : F64) (hp : Box64 (-6305039478320) 6305039478320 p) :
    Box64 4485585228861014 9000859691630592 (FP.muladd (tableUnpack j).1 p (tableUnpack j).1) := by
  obtain ⟨h, _⟩ := table_boxes j
  rw [fma_comm_finite _ p _ h.1 hp.1 h.1]
  exact fma_box64 6305039478320 8982844293129177 4503599627370496 8982844293129177
    4485585228861014 9000859691630592 p _ _ (by decide) hp (h.weaken (by decide) (by decide)) h
    (by decide) (by decide) (by decide) (by decide)

theorem ordinary_part_box (j : JInt .i32) (p : F64) (hp : Box64 (-6305039478320) 6305039478320 p) :
    Box64 4485585228861014 9000859691630592
      (FP.add (FP.muladd (tableUnpack j).1 p (tableUnpack j).2) (tableUnpack j).1) := by
  obtain ⟨h, hl⟩ := table_boxes j
  rw [fma_comm_finite _ p _ h.1 hp.1 hl.1]
  have hb := fma_box64 6305039478320 8982844293129177 0 1
    (-13000000000000) 13000000000000 p _ _ (by decide) hp (h.weaken (by decide) (by decide)) hl
    (by decide) (by decide) (by decide) (by decide)
  exact add_box64 (-13000000000000) 13000000000000 4503599627370496 8982844293129177
    4485585228861014 9000859691630592 _ _ hb h (by decide) (by decide) (by decide) (by decide)

private def tableAboveCheck (i : Nat) : Bool :=
  let j := JuliaLean.MathFuncs.jTable.getD i 0
  let u := FP.lit .f64 (Nat.lor 0x3ff0000000000000 (Nat.land j (2^52-1)))
  if i = 0 then true
  else if i = 1 then decide (Box64 4515599627370496 4516599627370496 u)
  else decide (Box64 4527599627370496 8982844293129177 u)

private theorem table_above_check : (List.range 256).all tableAboveCheck = true := by
  decide +kernel

theorem table_nonzero_lower (j : JInt .i32) (hj : j.val % 256 ≠ 0) :
    Box64 4515599627370496 8982844293129177 (tableUnpack j).1 := by
  let i := (j.val%256).toNat
  have hi : i < 256 := by dsimp only [i]; omega
  have hz : i ≠ 0 := by dsimp only [i]; omega
  have hc := (List.all_eq_true.mp table_above_check) i (List.mem_range.mpr hi)
  by_cases h : i = 1
  · simp only [tableAboveCheck, if_neg hz, if_pos h] at hc
    exact (of_decide_eq_true (p := Box64 4515599627370496 4516599627370496 (tableUnpack j).1) hc).weaken
      (by decide) (by decide)
  · simp only [tableAboveCheck, if_neg hz, if_neg h] at hc
    exact (of_decide_eq_true (p := Box64 4527599627370496 8982844293129177 (tableUnpack j).1) hc).weaken
      (by decide) (by decide)

theorem ordinary_part_above_nonzero_table (j : JInt .i32) (p : F64)
    (hj : j.val % 256 ≠ 0) (hp : Box64 (-6305039478320) 6305039478320 p) :
    Box64 4503599627370496 9000859691630592
      (FP.add (FP.muladd (tableUnpack j).1 p (tableUnpack j).2) (tableUnpack j).1) := by
  let i := (j.val%256).toNat
  have hi : i < 256 := by dsimp only [i]; omega
  have hz : i ≠ 0 := by dsimp only [i]; omega
  have hc := (List.all_eq_true.mp table_above_check) i (List.mem_range.mpr hi)
  obtain ⟨h, hl⟩ := table_boxes j
  rw [fma_comm_finite _ p _ h.1 hp.1 hl.1]
  by_cases h1 : i = 1
  · simp only [tableAboveCheck, if_neg hz, if_pos h1] at hc
    have hu : Box64 4515599627370496 4516599627370496 (tableUnpack j).1 := of_decide_eq_true hc
    have hb := fma_box64 6305039478320 4516599627370496 0 1
      (-7000000000000) 7000000000000 p _ _ (by decide) hp (hu.weaken (by decide) (by decide)) hl
      (by decide) (by decide) (by decide) (by decide)
    exact add_box64 (-7000000000000) 7000000000000 4515599627370496 4516599627370496
      4503599627370496 9000859691630592 _ _ hb hu (by decide) (by decide) (by decide) (by decide)
  · simp only [tableAboveCheck, if_neg hz, if_neg h1] at hc
    have hu : Box64 4527599627370496 8982844293129177 (tableUnpack j).1 := of_decide_eq_true hc
    have hb := fma_box64 6305039478320 8982844293129177 0 1
      (-13000000000000) 13000000000000 p _ _ (by decide) hp (hu.weaken (by decide) (by decide)) hl
      (by decide) (by decide) (by decide) (by decide)
    exact add_box64 (-13000000000000) 13000000000000 4527599627370496 8982844293129177
      4503599627370496 9000859691630592 _ _ hb hu (by decide) (by decide) (by decide) (by decide)

/-- The reconstructed fraction has a clear sign and lies between one half and two. -/
theorem part_bits (x : F64) (h : Box64 4485585228861014 9000859691630592 x) :
    0x3fe0000000000000 ≤ x.toBits ∧ x.toBits < 0x4000000000000000 := by
  have hd : (0 : Int) < x.toRat.2 := Int.natCast_pos.mpr (finite_denominator_positive x h.1)
  have hn : 0 < x.toRat.1 := by
    have hp := Int.mul_pos (show (0 : Int) < 4485585228861014 by decide) hd
    have hb := h.2.1
    omega
  have hs : x.signbit = false := by
    cases he : x.signbit
    · rfl
    · have := (finite_numerator_sign x h.1).2 he
      omega
  have hmag : x.magnitude = x.toBits := by
    change x.toBits % 9223372036854775808 = _
    exact Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits x hs)
  constructor
  · by_cases hl : 0x3fe0000000000000 ≤ x.toBits
    · exact hl
    · let y : F64 := FP.lit .f64 0x3fe0000000000000
      have hm : x.magnitude ≤ y.magnitude := by rw [hmag]; change x.toBits ≤ 0x3fe0000000000000; omega
      have hb := RoundBound.magnitude_rat_le .f64 x y h.1 (by decide) hm
      have hy : y.toRat = (4503599627370496, 9007199254740992) := by decide
      change x.toRat.1.natAbs*y.toRat.2 ≤ y.toRat.1.natAbs*x.toRat.2 at hb
      rw [hy] at hb
      have hh : x.toRat.1.natAbs*9007199254740992 ≤ 4503599627370496*x.toRat.2 := hb
      have hh' : (x.toRat.1.natAbs : Int)*9007199254740992 ≤ 4503599627370496*(x.toRat.2 : Int) :=
        Int.ofNat_le.mpr hh
      rw [Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hn)] at hh'
      have hb' := h.2.1
      omega
  · by_cases hu : x.toBits < 0x4000000000000000
    · exact hu
    · let y : F64 := FP.lit .f64 0x4000000000000000
      have hm : y.magnitude ≤ x.magnitude := by rw [hmag]; change 0x4000000000000000 ≤ x.toBits; omega
      have hb := RoundBound.magnitude_rat_le .f64 y x (by decide) h.1 hm
      have hy : y.toRat = (4503599627370496, 2251799813685248) := by decide
      change y.toRat.1.natAbs*x.toRat.2 ≤ x.toRat.1.natAbs*y.toRat.2 at hb
      rw [hy] at hb
      have hh : 4503599627370496*x.toRat.2 ≤ x.toRat.1.natAbs*2251799813685248 := hb
      have hh' : 4503599627370496*(x.toRat.2 : Int) ≤ (x.toRat.1.natAbs : Int)*2251799813685248 :=
        Int.ofNat_le.mpr hh
      rw [Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hn)] at hh'
      have hb' := h.2.2
      omega

private theorem signed_word64 (x : F64) (hx : x.toBits < 2^63) :
    (JuliaLean.base.float.reinterpret_Signed_Float64 x).val = x.toBits := by
  have hb : x.toBits < 18446744073709551616 := x.bits.isLt
  let w := BitVec.ofNat 64 x.toBits
  have hw : w.toNat = x.toBits := by
    change x.toBits % 18446744073709551616 = _
    exact Nat.mod_eq_of_lt hb
  have hi : w.toInt = (x.toBits : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [hw]; change 2*x.toBits < 18446744073709551616; omega), hw]
  change wrapInt .i64 w.toInt = _
  rw [hi]
  exact wrapInt_of_inRange .i64 _ (by change -9223372036854775808 ≤ (x.toBits : Int) ∧
    (x.toBits : Int) ≤ 9223372036854775807; omega)

theorem packed64_word (k : Int) (x : F64) (hx : x.toBits < 2^63)
    (hL : 0 ≤ k*4503599627370496+(x.toBits : Int))
    (hU : k*4503599627370496+(x.toBits : Int) < 9218868437227405312) :
    let s := JuliaLean.base.float.reinterpret_Signed_Float64 x
    let y := JuliaLean.base.float.bitcast_to_float .f64 (JInt.wrap .i64 (k*2^52+s.val))
    y = Fl.ofBits (k*4503599627370496+(x.toBits : Int)).toNat := by
  let v : Int := k*4503599627370496+(x.toBits : Int)
  have hv : (JInt.wrap .i64 v).val = v := wrapInt_of_inRange .i64 v
    (by change -9223372036854775808 ≤ v ∧ v ≤ 9223372036854775807; omega)
  dsimp only
  rw [signed_word64 x hx]
  change JuliaLean.base.float.bitcast_to_float .f64 (JInt.wrap .i64 v) = Fl.ofBits v.toNat
  simp only [JuliaLean.base.float.bitcast_to_float, JuliaLean.C.jlBitcast,
    JuliaLean.C.fromJInt, BitVec.toNat_ofInt, hv]
  have hm : v % 18446744073709551616 = v := Int.emod_eq_of_lt hL (by omega)
  change (Fl.ofBits (v%18446744073709551616).toNat : F64) = _
  rw [hm] <;> rfl

theorem packed64_finite (k : Int) (x : F64) (hx : x.toBits < 2^63)
    (hL : 0 ≤ k*4503599627370496+(x.toBits : Int))
    (hU : k*4503599627370496+(x.toBits : Int) < 9218868437227405312) :
    let s := JuliaLean.base.float.reinterpret_Signed_Float64 x
    let y := JuliaLean.base.float.bitcast_to_float .f64 (JInt.wrap .i64 (k*2^52+s.val))
    y.isfinite = true ∧ y.signbit = false := by
  let v : Int := k*4503599627370496+(x.toBits : Int)
  dsimp only
  rw [packed64_word k x hx hL hU]
  have hb : v.toNat < 2047*2^52 := by change v.toNat < 9218868437227405312; omega
  change (Fl.ofBits v.toNat : F64).isfinite = true ∧ (Fl.ofBits v.toNat : F64).signbit = false
  simpa only [Bool.false_eq_true, ite_false, Nat.zero_add] using
    And.intro (FloatPacking.magnitude_finite .f64 false _ hb)
      (FloatPacking.magnitude_class .f64 false _ (Nat.le_of_lt hb)).2

theorem packed64_normal (k : Int) (x : F64) (h : Box64 4485585228861014 9000859691630592 x)
    (hL : -1022 ≤ k) (hU : k ≤ 1023) :
    let s := JuliaLean.base.float.reinterpret_Signed_Float64 x
    let y := JuliaLean.base.float.bitcast_to_float .f64 (JInt.wrap .i64 (k*2^52+s.val))
    y.isfinite = true ∧ y.signbit = false := by
  obtain ⟨hl, hu⟩ := part_bits x h
  exact packed64_finite k x (by change x.toBits < 9223372036854775808; omega)
    (by omega) (by omega)

theorem packed64_unit (k : Int) (x : F64)
    (h : Box64 4485585228861014 9000859691630592 x)
    (hL : -1022 ≤ k) (hU : k ≤ 1024) (hTop : k = 1024 → x.toBits < 0x3ff0000000000000) :
    let s := JuliaLean.base.float.reinterpret_Signed_Float64 x
    let y := JuliaLean.base.float.bitcast_to_float .f64 (JInt.wrap .i64 (k*2^52+s.val))
    ((k < 0 ∨ k = 0 ∧ x.toBits ≤ 0x3ff0000000000000) → Fl.le y (Promotion.one .f64) = true) ∧
      ((0 < k ∨ k = 0 ∧ 0x3ff0000000000000 ≤ x.toBits) → Fl.le (Promotion.one .f64) y = true) := by
  dsimp only
  obtain ⟨hl, hu⟩ := part_bits x h
  let v : Int := k*4503599627370496+(x.toBits : Int)
  have hv : 0 ≤ v := by dsimp only [v]; omega
  have hv' : v < 9218868437227405312 := by
    dsimp only [v]
    by_cases hk : k = 1024
    · have := hTop hk
      omega
    · omega
  rw [packed64_word k x (by change x.toBits < 9223372036854775808; omega) hv hv']
  have hm : v.toNat ≤ (.f64 : FTy).fmt.emax*2^(.f64 : FTy).fmt.sb := by
    change v.toNat ≤ 9218868437227405312
    omega
  have ha := FloatOrdering.magnitude_at_most_one .f64 v.toNat hm
  have hb := FloatOrdering.magnitude_at_least_one .f64 v.toNat hm
  change (Fl.le (Fl.ofBits v.toNat : F64) (Promotion.one .f64) = true ↔
      v.toNat ≤ 4607182418800017408) at ha
  change (Fl.le (Promotion.one .f64) (Fl.ofBits v.toNat : F64) = true ↔
      4607182418800017408 ≤ v.toNat) at hb
  exact ⟨fun h => ha.mpr (by dsimp only [v]; omega),
    fun h => hb.mpr (by dsimp only [v]; omega)⟩

private def topInput : ExpBase → F64
  | .two => FP.lit .f64 0x408fffffffffffff
  | .e => FP.lit .f64 0x40862e42fefa39ef
  | .ten => FP.lit .f64 0x40734413509f79fe

private def topInputCap : ExpBase → Int
  | .two => 4611686018427387392
  | .e => 3196577161300663808
  | .ten => 1388255822130839040

private theorem top_input (b : ExpBase) (x : F64) (hx : x.isfinite = true)
    (h : FP.lt x (maxExp64 b) = true) :
    4503599627370496*x.toRat.1 ≤ topInputCap b*(x.toRat.2 : Int) := by
  cases hs : x.signbit
  · let y := topInput b
    let m := maxExp64 b
    have hm : m.isnan = false ∧ m.signbit = false ∧ m.toBits = y.toBits+1 := by cases b <;> decide
    have hxm := (FloatOrdering.nonnegative_lt_iff x m (UnitValue.finite_not_nan x hx)
      hm.1 hs hm.2.1).mp h
    have hs' : y.signbit = false := by cases b <;> decide
    have hy : y.isfinite = true := by cases b <;> decide
    have hbits : x.toBits ≤ y.toBits := by omega
    have hmag : x.magnitude ≤ y.magnitude := by
      simp only [Fl.magnitude, Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits x hs),
        Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits y hs')]
      exact hbits
    have he := RoundBound.magnitude_rat_le .f64 x y hx hy hmag
    have he' : (x.toRat.1.natAbs : Int)*(y.toRat.2 : Int) ≤
        (y.toRat.1.natAbs : Int)*(x.toRat.2 : Int) := Int.ofNat_le.mpr he
    rw [Int.ofNat_natAbs_of_nonneg ((finite_numerator_sign x hx).1 hs)] at he'
    rw [Int.ofNat_natAbs_of_nonneg ((finite_numerator_sign y hy).1 hs')] at he'
    have hc : 4503599627370496*y.toRat.1 = topInputCap b*(y.toRat.2 : Int) := by cases b <;> decide
    apply Int.le_of_mul_le_mul_right _ (Int.natCast_pos.mpr (finite_denominator_positive y hy))
    calc
      _ = 4503599627370496*(x.toRat.1*(y.toRat.2 : Int)) := by ac_rfl
      _ ≤ 4503599627370496*(y.toRat.1*(x.toRat.2 : Int)) :=
        Int.mul_le_mul_of_nonneg_left he' (by decide)
      _ = _ := by rw [← Int.mul_assoc, hc]; ac_rfl
  · exact Int.le_trans
      (Int.mul_nonpos_of_nonneg_of_nonpos (by decide) ((finite_numerator_sign x hx).2 hs))
      (Int.mul_nonneg (by cases b <;> decide) (Int.natCast_nonneg _))

private theorem affine_box (q u x : F64) (j lo hi : Int)
    (hq : q.isfinite = true) (hu : u.isfinite = true) (hx : x.isfinite = true)
    (hqr : q.toRat.1 = j*(q.toRat.2 : Int))
    (hlo : -18014398509481984 ≤ lo) (hhi : hi ≤ 18014398509481984)
    (hL : (lo+1)*((u.toRat.2 : Int)*(x.toRat.2 : Int)) ≤
      4503599627370496*(j*u.toRat.1*(x.toRat.2 : Int)+x.toRat.1*(u.toRat.2 : Int)))
    (hU : 4503599627370496*(j*u.toRat.1*(x.toRat.2 : Int)+x.toRat.1*(u.toRat.2 : Int)) ≤
      (hi-1)*((u.toRat.2 : Int)*(x.toRat.2 : Int))) :
    Box64 lo hi (FP.muladd q u x) := by
  let d := u.toRat.2*x.toRat.2
  let n := j*u.toRat.1*(x.toRat.2 : Int)+x.toRat.1*(u.toRat.2 : Int)
  let a := q.toRat.2
  have hd := Nat.mul_pos (finite_denominator_positive u hu) (finite_denominator_positive x hx)
  have ha := finite_denominator_positive q hq
  obtain ⟨s, hs⟩ := fma64_exact q u x hq hu hx
  have he : FP.muladd q u x = Fl.ofF64 (Float.F64.roundRat (n*(a : Int)) (d*a) s) := by
    rw [hs, hqr]
    congr 2
    · simp only [n, a, Int.natCast_mul, Int.add_mul]; ac_rfl
    · dsimp only [d, a]; ac_rfl
  rw [he]
  apply raw_box_between _ _ _ _ _ (Nat.mul_pos hd ha) hlo hhi
  · have h := Int.mul_le_mul_of_nonneg_right hL (Int.natCast_nonneg a)
    simpa only [d, n, Int.natCast_mul, Int.mul_assoc] using h
  · have h := Int.mul_le_mul_of_nonneg_right hU (Int.natCast_nonneg a)
    simpa only [d, n, Int.natCast_mul, Int.mul_assoc] using h

private theorem affine_side (j bound tgt a d c e : Int) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hx : 4503599627370496*a ≤ bound*d)
    (hc : 4503599627370496*(j*c)+bound*e ≤ tgt*e) :
    4503599627370496*(j*c*d+a*e) ≤ tgt*(e*d) := by
  have hx' := Int.mul_le_mul_of_nonneg_right hx he
  have hc' := Int.mul_le_mul_of_nonneg_right hc hd
  rw [Int.mul_right_comm bound d e, Int.mul_assoc, Int.mul_assoc] at hx'
  rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc bound, Int.mul_assoc tgt] at hc'
  rw [Int.mul_add, ← Int.mul_assoc 4503599627370496 (j*c) d]
  rw [← Int.mul_assoc 4503599627370496 (j*c) d] at hc'
  omega

private def topFirstUpper : ExpBase → Int
  | .two => -511
  | .e => 74702337
  | .ten => 125435393

private theorem top_upper_U (b : ExpBase) :
    let u := (logBo256U b).toRat
    4503599627370496*(262144*u.1)+topInputCap b*u.2 ≤ (topFirstUpper b-1)*u.2 := by
  cases b <;> decide

private theorem top_upper_L (b : ExpBase) :
    let l := (logBo256L b).toRat
    4503599627370496*(262144*l.1)+topFirstUpper b*l.2 ≤ (-101 : Int)*l.2 := by
  cases b <;> decide

/-- At the upper reconstruction boundary the reduced residual stays below
zero by at least one hundred units of `2^-52`. -/
theorem top_residual (b : ExpBase) (x : F64) (hn : x.isnan = false)
    (hh : FP.lt (maxExp64 b) x = false) (hmin : FP.lt x (minExp64 b) = false)
    (hcut : FP.lt x (maxExp64 b) = true)
    (hj : let y := FP.muladd x (logBo256Inv b) magicRoundConst64
      (JInt.wrap .i32 (JuliaLean.base.float.reinterpret_Unsigned_Float64 y).val).val = 262144) :
    let y := FP.muladd x (logBo256Inv b) magicRoundConst64
    let q := FP.sub y magicRoundConst64
    let r := FP.muladd q (logBo256U b) x
    Box64 (-residualCap b) (-100) (FP.muladd q (logBo256L b) r) := by
  let u := logBo256U b
  let l := logBo256L b
  let y := FP.muladd x (logBo256Inv b) magicRoundConst64
  let q := FP.sub y magicRoundConst64
  let r := FP.muladd q u x
  let d : Int := x.toRat.2
  let a := x.toRat.1
  obtain ⟨hx, hcap, hq, hqr, _, _, _, heL, heU⟩ := reduce_index b x hn hh hmin
  dsimp only at hj
  rw [hj] at hqr heL heU
  have hcap' : (a.natAbs : Int) ≤ 1075*d := Int.ofNat_le.mpr hcap
  have hF := first_residual b a (262144*d) d (by omega) (by omega)
    (by simpa only [d, Int.natCast_mul, Int.mul_assoc] using heL)
    (by simpa only [d, Int.natCast_mul, Int.mul_assoc] using heU)
  have hu : u.isfinite = true := by cases b <;> decide
  have hl : l.isfinite = true := by cases b <;> decide
  have hr : Box64 (-firstCap b) (topFirstUpper b) r := by
    apply affine_box q u x 262144 _ _ hq hu hx hqr (by cases b <;> decide) (by cases b <;> decide)
    · simpa only [Int.mul_right_comm (262144 : Int)] using hF.1
    · exact affine_side 262144 (topInputCap b) (topFirstUpper b-1) a d u.toRat.1 u.toRat.2
        (Int.natCast_nonneg _) (Int.natCast_nonneg _) (top_input b x hx hcut) (top_upper_U b)
  have he : Box64 (-(residualCap b+1)) (-100) (FP.muladd q l r) := by
    apply affine_box q l r 262144 _ _ hq hl hr.1 hqr (by cases b <;> decide) (by decide)
    · let D : Int := r.toRat.2
      let E : Int := l.toRat.2
      let j : Int := 262144*l.toRat.1
      let R := r.toRat.1
      let K := firstCap b
      let M := residualCap b
      have hc := (correction_residual b 262144 (by decide) (by decide)).1
      change -(M-K-1)*E ≤ 4503599627370496*j at hc
      have hp := Int.mul_le_mul_of_nonneg_right hc (Int.natCast_nonneg r.toRat.2)
      have hh := Int.mul_le_mul_of_nonneg_right hr.2.1 (Int.natCast_nonneg l.toRat.2)
      change -(M-K-1)*E*D ≤ (4503599627370496*j)*D at hp
      change -K*D*E ≤ (4503599627370496*R)*E at hh
      simp only [Int.mul_assoc, Int.neg_mul] at hp hh
      rw [Int.mul_comm D E] at hh
      change (-(M+1)+1)*(E*D) ≤ 4503599627370496*(j*D+R*E)
      rw [Int.mul_add]
      have hsum (m k d p q : Int) (hd : 0 ≤ d) (hp : -((m-k-1)*d) ≤ p)
          (hq : -(k*d) ≤ q) : (-(m+1)+1)*d ≤ p+q := by
        simp only [Int.neg_add, Int.add_mul, Int.sub_mul, Int.neg_mul, Int.one_mul] at hp ⊢
        omega
      exact hsum M K (E*D) _ _ (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) hp hh
    · exact affine_side 262144 (topFirstUpper b) (-101) r.toRat.1 r.toRat.2 l.toRat.1 l.toRat.2
        (Int.natCast_nonneg _) (Int.natCast_nonneg _) hr.2.2 (top_upper_L b)
  exact ⟨he.1, (reduce_residual b x hn hh hmin).2.1, he.2.2⟩

private theorem raw_common_factor (n : Int) (d c : Nat) (s : Bool) (hd : 0 < d) (hc : 0 < c) :
    Float.F64.roundRat (n*(c : Int)) (d*c) s = Float.F64.roundRat n d s := by
  have hdc := Nat.mul_pos hd hc
  by_cases hn : n = 0
  · simp only [hn, Int.zero_mul, Float.F64.roundRat, beq_iff_eq, Nat.ne_of_gt hdc,
      Nat.ne_of_gt hd, ite_false, ite_true]
  have hc' : (0 : Int) < c := Int.natCast_pos.mpr hc
  have hnc : n*(c : Int) ≠ 0 := Int.mul_ne_zero hn (by omega)
  have hs : n*(c : Int) < 0 ↔ n < 0 := by
    simpa only [Int.zero_mul] using (Int.mul_lt_mul_right (b := n) (c := 0) hc')
  have hlog : Float.F64.floorLog2Rat (n.natAbs*c) (d*c) = Float.F64.floorLog2Rat n.natAbs d :=
    RoundTrip.floorLog2Rat_common_factor _ _ _ (by omega) hd hc
  simp only [Float.F64.roundRat, beq_iff_eq, Nat.ne_of_gt hdc, Nat.ne_of_gt hd, hn, hnc,
    ite_false, Int.natAbs_mul, Int.natAbs_natCast, hlog, hs]
  split
  · rfl
  split
  · rfl
  change Float.F64.packRounded _ (RationalError.roundedPayload (n.natAbs*c) (d*c) _) _ =
    Float.F64.packRounded _ (RationalError.roundedPayload n.natAbs d _) _
  rw [RoundTrip.roundedPayload_common_factor _ _ _ _ hc]

private theorem fma_one (x y : F64) (hx : x.isfinite = true) (hy : y.isfinite = true) :
    FP.muladd (FP.ofInt .f64 1) x y = FP.add x y := by
  let a := FP.toD x
  let b := FP.toD y
  let o := FP.toD (FP.ofInt .f64 1)
  have ha : a.isfinite = true := by dsimp only [a]; rw [toD64]; exact (raw_decode x).1.trans hx
  have hb : b.isfinite = true := by dsimp only [b]; rw [toD64]; exact (raw_decode y).1.trans hy
  have ho : o.isfinite = true := by decide
  have hr : o.toRat = (4503599627370496, 4503599627370496) := by decide
  have hs : o.signbit = false := by decide
  change (FP.ofD (Float.F64.fma o a b) : F64) = FP.ofD (Float.F64.add a b)
  apply congrArg FP.ofD
  simp only [Float.F64.fma, Float.F64.add, Binary64Zeros.finite_not_nan _ ho, Binary64Zeros.finite_not_nan _ ha,
    Binary64Zeros.finite_not_nan _ hb, Binary64Zeros.finite_not_inf _ ho, Binary64Zeros.finite_not_inf _ ha,
    Binary64Zeros.finite_not_inf _ hb, Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false]
  rw [hr, hs]
  have hsign : (false != a.signbit) = a.signbit := by cases a.signbit <;> rfl
  rw [hsign]
  let n := a.toRat.1*(b.toRat.2 : Int)+b.toRat.1*(a.toRat.2 : Int)
  let d := a.toRat.2*b.toRat.2
  have hn : (4503599627370496 : Int)*a.toRat.1*(b.toRat.2 : Int) +
      b.toRat.1*((4503599627370496*a.toRat.2 : Nat) : Int) = n*4503599627370496 := by
    simp only [n, Int.natCast_mul, Int.add_mul, show ((4503599627370496 : Nat) : Int) = 4503599627370496 by rfl]
    ac_rfl
  change Float.F64.roundRat _ (4503599627370496*a.toRat.2*b.toRat.2) _ = Float.F64.roundRat n d _
  rw [hn, show (4503599627370496 : Nat)*a.toRat.2*b.toRat.2 = d*4503599627370496 by dsimp only [d]; ac_rfl]
  exact raw_common_factor _ _ _ _
    (Nat.mul_pos (Binary64Zeros.finite_denominator _ ha) (Binary64Zeros.finite_denominator _ hb)) (by decide)

/-- At index 262144 the table selects its first entry and the negative
correction keeps both reconstructed fractions strictly below one. -/
theorem top_parts (j : JInt .i32) (hj : j.val = 262144) (p : F64)
    (hp : Box64 (-6305039478320) (-49) p) :
    (FP.muladd (tableUnpack j).1 p (tableUnpack j).1).toBits < 0x3ff0000000000000 ∧
    (FP.add (FP.muladd (tableUnpack j).1 p (tableUnpack j).2) (tableUnpack j).1).toBits < 0x3ff0000000000000 := by
  let o := FP.ofInt .f64 1
  let l : F64 := FP.lit .f64 0x3c00000000000000
  have hj' : j = JInt.wrap .i32 262144 := Subtype.ext (by rw [hj]; rfl)
  have ht : tableUnpack j = (o,l) := by rw [hj']; rfl
  have ho : Box64 4503599627370496 4503599627370496 o := by decide
  have hl : Box64 0 1 l := by decide
  have hfast := add_box64 _ _ _ _ 4485585228861014 4503599627370495 p o hp ho (by decide)
    (by decide) (by decide) (by decide)
  have hc := add_box64 _ _ _ _ (-6305039478321) (-47) p l hp hl (by decide)
    (by decide) (by decide) (by decide)
  have hord := add_box64 _ _ _ _ 4485585228861014 4503599627370495 _ o hc ho (by decide)
    (by decide) (by decide) (by decide)
  have bit_lt (x : F64) (hx : Box64 4485585228861014 4503599627370495 x) :
      x.toBits < 0x3ff0000000000000 := by
    have hpart := part_bits x (hx.weaken (by decide) (by decide))
    have hs : x.signbit = false := by
      change decide (9223372036854775808 ≤ x.toBits) = false
      exact decide_eq_false (by omega)
    have hr : x.toRat.1 < (x.toRat.2 : Int) := by
      have hb := hx.2.2
      have hd : (0 : Int) < x.toRat.2 := Int.natCast_pos.mpr (finite_denominator_positive x hx.1)
      omega
    have ht := (UnitValue.lt_one_iff .f64 x hx.1 hs).mpr hr
    exact (FloatOrdering.nonnegative_lt_iff x o (UnitValue.finite_not_nan x hx.1)
      (by decide) hs (by decide)).mp ht
  rw [ht]
  change (FP.muladd o p o).toBits < _ ∧ (FP.add (FP.muladd o p l) o).toBits < _
  rw [show FP.muladd o p o = FP.add p o from fma_one p o hp.1 ho.1,
    show FP.muladd o p l = FP.add p l from fma_one p l hp.1 hl.1]
  exact ⟨bit_lt _ hfast, bit_lt _ hord⟩

theorem lt_of_not_reverse_le (x y : F64) (hx : x.isnan = false) (hy : y.isnan = false)
    (h : FP.le y x = false) : FP.lt x y = true := by
  cases hs : x.signbit <;> cases ht : y.signbit <;>
    cases hz : x.iszero <;> cases hw : y.iszero <;>
    simp [FP.le, FP.lt, Fl.le, Fl.lt, Fl.eq, hx, hy, hs, ht, hz, hw] at h ⊢ <;> omega

theorem fast_min_cut (b : ExpBase) (x : F64) (hn : x.isnan = false)
    (h : FP.lt x (FP.neg (subnormExp64 b)) = false) : FP.lt x (minExp64 b) = false := by
  let t := FP.neg (subnormExp64 b)
  have ht : t.isnan = false ∧ t.signbit = true ∧ t.iszero = false ∧
      t.toBits < (minExp64 b).toBits := by cases b <;> decide
  have hm : (minExp64 b).isnan = false ∧ (minExp64 b).signbit = true ∧
      (minExp64 b).iszero = false := by cases b <;> decide
  change Fl.lt x t = false at h
  cases hs : x.signbit
  · simp [FP.lt, Fl.lt, hn, hs, hm.1, hm.2.1, hm.2.2]
  · have hb : x.toBits ≤ t.toBits := by
      simpa [Fl.lt, hn, hs, ht.1, ht.2.1, ht.2.2.1] using h
    simp [FP.lt, Fl.lt, hn, hs, hm.1, hm.2.1, hm.2.2,
      Nat.not_lt_of_ge (Nat.le_trans hb (Nat.le_of_lt ht.2.2.2))]

theorem packed_shape (k : Int) (x : F64) (h : Box64 4485585228861014 9000859691630592 x)
    (hL : -1022 ≤ k) (hU : k ≤ 1024) (hTop : k = 1024 → x.toBits < 0x3ff0000000000000) :
    let s := JuliaLean.base.float.reinterpret_Signed_Float64 x
    let y := JuliaLean.base.float.bitcast_to_float .f64 (JInt.wrap .i64 (k*2^52+s.val))
    y.isnan = false ∧ y.signbit = false := by
  obtain ⟨hl, hu⟩ := part_bits x h
  have h' := packed64_finite k x (by change x.toBits < 9223372036854775808; omega)
    (by omega) (by
      by_cases he : k = 1024
      · have := hTop he
        omega
      · omega)
  exact ⟨UnitValue.finite_not_nan _ h'.1, h'.2⟩

private theorem finite_mul_shape (x y : F64) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hsx : x.signbit = false) (hsy : y.signbit = false) :
    (FP.mul x y).isnan = false ∧ (FP.mul x y).signbit = false := by
  let a := Fl.toF64 x
  let b := Fl.toF64 y
  have hfa : a.isfinite = true := (raw_decode x).1.trans hx
  have hfb : b.isfinite = true := (raw_decode y).1.trans hy
  have hsa : a.signbit = false := (Binary64Rounding.toF64_signbit x).trans hsx
  have hsb : b.signbit = false := (Binary64Rounding.toF64_signbit y).trans hsy
  let n := a.toRat.1*b.toRat.1
  let d := a.toRat.2*b.toRat.2
  have hN : 0 ≤ n := Int.mul_nonneg (FloatOperations.raw_nonnegative_numerator a hfa hsa)
    (FloatOperations.raw_nonnegative_numerator b hfb hsb)
  have hD := Nat.mul_pos (Binary64Zeros.finite_denominator a hfa) (Binary64Zeros.finite_denominator b hfb)
  have hmul : Float.F64.mul a b = Float.F64.roundRat n d false := by
    simp only [Float.F64.mul, Binary64Zeros.finite_not_nan _ hfa, Binary64Zeros.finite_not_nan _ hfb,
      Binary64Zeros.finite_not_inf _ hfa, Binary64Zeros.finite_not_inf _ hfb, hsa, hsb,
      Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, bne_self_eq_false, ite_false]
    rfl
  change let r : F64 := FP.ofD (Float.F64.mul (FP.toD x) (FP.toD y))
    r.isnan = false ∧ r.signbit = false
  simp only [ofD64, toD64]
  change (Fl.ofF64 (Float.F64.mul a b)).isnan = false ∧
    (Fl.ofF64 (Float.F64.mul a b)).signbit = false
  rw [hmul, Binary64Rounding.ofF64_isnan, Binary64Rounding.ofF64_signbit]
  obtain ⟨hn, hs⟩ := Binary64Rounding.roundRat_class n d false hD
  exact ⟨hn, hs.trans (by simp [show ¬ n < 0 by omega])⟩

theorem subnormal_word (k : Int) (x : F64) (h : Box64 4485585228861014 9000859691630592 x)
    (hL : -1075 ≤ k) (hU : k ≤ -53) :
    let twopk := JInt.wrap .u64 ((JInt.wrap .u64 (k+53)).val*2^52)
    let mx := JuliaLean.base.float.reinterpret_Unsigned_Float64 x
    let w : F64 := JuliaLean.base.float.bitcast_to_float .f64 (JInt.wrap .u64 (twopk.val+mx.val))
    w = Fl.ofBits ((k+53)*4503599627370496+(x.toBits : Int)).toNat := by
  obtain ⟨hxL, hxU⟩ := part_bits x h
  let v : Int := (k+53)*4503599627370496+(x.toBits : Int)
  have hv : 0 ≤ v ∧ v < 9218868437227405312 := by dsimp only [v]; omega
  have hxw : x.toBits < 18446744073709551616 := x.bits.isLt
  have hmx : (JuliaLean.base.float.reinterpret_Unsigned_Float64 x).val = x.toBits := by
    change wrapInt .u64 (↑(x.toBits % 18446744073709551616) : Int) = _
    rw [Nat.mod_eq_of_lt hxw]
    exact wrapInt_of_inRange .u64 _ (by change 0 ≤ (x.toBits : Int) ∧
      (x.toBits : Int) ≤ 18446744073709551615; omega)
  have hw : (JInt.wrap .u64 ((JInt.wrap .u64 ((JInt.wrap .u64 (k+53)).val*2^52)).val+
        (JuliaLean.base.float.reinterpret_Unsigned_Float64 x).val)).val = v := by
    rw [hmx]
    change ((((k+53)%18446744073709551616)*4503599627370496)%18446744073709551616+
      (x.toBits : Int))%18446744073709551616 = v
    rw [Int.emod_add_emod]
    have he : ((k+53)%18446744073709551616*4503599627370496)%18446744073709551616 =
        ((k+53)*4503599627370496)%18446744073709551616 := by
      rw [Int.mul_emod (k+53) 4503599627370496, show (4503599627370496 : Int)%18446744073709551616 =
        4503599627370496 by decide]
    rw [← Int.emod_add_emod, he, Int.emod_add_emod]
    exact Int.emod_eq_of_lt hv.1 (by omega)
  let w : F64 := JuliaLean.base.float.bitcast_to_float .f64
    (JInt.wrap .u64 ((JInt.wrap .u64 ((JInt.wrap .u64 (k+53)).val*2^52)).val+
      (JuliaLean.base.float.reinterpret_Unsigned_Float64 x).val))
  change w = Fl.ofBits v.toNat
  dsimp only [w]
  simp only [JuliaLean.base.float.bitcast_to_float, JuliaLean.C.jlBitcast,
    JuliaLean.C.fromJInt, BitVec.toNat_ofInt, hw]
  change (Fl.ofBits (v%18446744073709551616).toNat : F64) = _
  rw [Int.emod_eq_of_lt hv.1 (by omega : v < 18446744073709551616)] <;> rfl

theorem subnormal_shape (k : Int) (x : F64) (h : Box64 4485585228861014 9000859691630592 x)
    (hL : -1075 ≤ k) (hU : k ≤ -53) :
    let twopk := JInt.wrap .u64 ((JInt.wrap .u64 (k+53)).val*2^52)
    let mx := JuliaLean.base.float.reinterpret_Unsigned_Float64 x
    let w : F64 := JuliaLean.base.float.bitcast_to_float .f64 (JInt.wrap .u64 (twopk.val+mx.val))
    let y := FP.mul w (FP.lit .f64 0x3ca0000000000000)
    y.isnan = false ∧ y.signbit = false := by
  intro twopk mx w y
  change (FP.mul w (FP.lit .f64 0x3ca0000000000000)).isnan = false ∧
    (FP.mul w (FP.lit .f64 0x3ca0000000000000)).signbit = false
  obtain ⟨hxL, hxU⟩ := part_bits x h
  let v : Int := (k+53)*4503599627370496+(x.toBits : Int)
  have hword : w = Fl.ofBits v.toNat := subnormal_word k x h hL hU
  have hv : 0 ≤ v ∧ v < 9218868437227405312 := by dsimp only [v]; omega
  have hv' : v.toNat < 2047*2^52 := by change v.toNat < 9218868437227405312; omega
  have hws : w.isfinite = true ∧ w.signbit = false := by
    rw [hword]
    simpa only [Bool.false_eq_true, ite_false, Nat.zero_add] using
      And.intro (FloatPacking.magnitude_finite .f64 false _ hv')
        (FloatPacking.magnitude_class .f64 false _ (Nat.le_of_lt hv')).2
  exact finite_mul_shape w _ hws.1 (by decide) hws.2 (by decide)

end JuliaLean.Proofs.base.special.exp.Float64Reduction
