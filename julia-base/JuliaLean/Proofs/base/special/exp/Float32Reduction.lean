import JuliaLean.base.special.exp
import JuliaLean.Proofs.base.special.exp.RoundBound

namespace JuliaLean.Proofs.base.special.exp.Float32Reduction

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov
open JuliaLean.MathFuncs (ExpBase)
open JuliaLean.base.special.exp
open JuliaLean.Proofs.RemainingGaps
open RoundBound

private theorem finite_of_magnitude (x : F32) (h : x.magnitude < 0x7f800000) :
    x.isfinite = true := by
  change x.toBits % 2147483648 < 2139095040 at h
  change (x.toBits / 8388608 % 256 != 255) = true
  simp [show x.toBits / 8388608 % 256 ≠ 255 by omega]

private theorem positive_cut (x y : F32) (hn : x.isnan = false) (hyn : y.isnan = false)
    (hs : x.signbit = false) (hys : y.signbit = false) (h : FP.lt y x = false) :
    x.magnitude ≤ y.magnitude := by
  have hbits : x.toBits ≤ y.toBits := Nat.le_of_not_gt fun h' =>
    Bool.false_ne_true (h.symm.trans ((FloatOrdering.nonnegative_lt_iff y x hyn hn hys hs).mpr h'))
  simp only [Fl.magnitude, Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits x hs),
    Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits y hys)]
  exact hbits

private theorem negative_cut (x y : F32) (hn : x.isnan = false) (hyn : y.isnan = false)
    (hs : x.signbit = true) (hys : y.signbit = true) (hyz : y.iszero = false)
    (h : FP.lt x y = false) : x.magnitude ≤ y.magnitude := by
  have hx : 2147483648 ≤ x.toBits := of_decide_eq_true hs
  have hy : 2147483648 ≤ y.toBits := of_decide_eq_true hys
  have hxw : x.toBits < 4294967296 := x.bits.isLt
  have hyw : y.toBits < 4294967296 := y.bits.isLt
  have hb : x.toBits ≤ y.toBits := by simpa [FP.lt, Fl.lt, hn, hyn, hs, hys, hyz] using h
  change x.toBits % 2147483648 ≤ y.toBits % 2147483648
  omega

private theorem scaled_magnitude_cut (x y c : F32) (K : Nat)
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (h : x.magnitude ≤ y.magnitude) (hc : 4*(y.toRat.1.natAbs*c.toRat.1.natAbs) ≤
      K*(y.toRat.2*c.toRat.2)) :
    4*(x.toRat.1*c.toRat.1).natAbs ≤ K*(x.toRat.2*c.toRat.2) := by
  have hyd := finite_denominator_positive y hy
  have hxy := magnitude_rat_le .f32 x y hx hy h
  rw [Int.natAbs_mul]
  apply Nat.le_of_mul_le_mul_right _ hyd
  calc
    _ = (x.toRat.1.natAbs*y.toRat.2)*(4*c.toRat.1.natAbs) := by ac_rfl
    _ ≤ (y.toRat.1.natAbs*x.toRat.2)*(4*c.toRat.1.natAbs) := Nat.mul_le_mul_right _ hxy
    _ = (4*(y.toRat.1.natAbs*c.toRat.1.natAbs))*x.toRat.2 := by ac_rfl
    _ ≤ (K*(y.toRat.2*c.toRat.2))*x.toRat.2 := Nat.mul_le_mul_right _ hc
    _ = _ := by ac_rfl

private def inputCap : ExpBase → Nat
  | .two => 150
  | .e => 104
  | .ten => 46

/-- In the ordinary Float32 exponential's middle branch, the exact product
has the tighter bound from the cutoff on its own side of zero. -/
theorem reduction_input (b : ExpBase) (x : F32) (hn : x.isnan = false)
    (hhi : FP.lt (maxExp32 b) x = false) (hlo : FP.lt x (minExp32 b) = false) :
    let c := logBInv32 b
    let N := x.toRat.1*c.toRat.1
    let D : Int := (x.toRat.2*c.toRat.2 : Nat)
    x.isfinite = true ∧ x.toRat.1.natAbs ≤ inputCap b*x.toRat.2 ∧
      -601*D ≤ 4*N ∧ 4*N ≤ 513*D ∧
      (FP.le x (FP.neg (subnormExp32 b)) = false → -505*D ≤ 4*N) := by
  let c := logBInv32 b
  let N := x.toRat.1*c.toRat.1
  let D : Int := (x.toRat.2*c.toRat.2 : Nat)
  have hc : c.isfinite = true ∧ c.signbit = false := by cases b <;> decide
  have hnc := (finite_numerator_sign c hc.1).1 hc.2
  have pos : (maxExp32 b).isfinite = true ∧ (maxExp32 b).signbit = false ∧
      (maxExp32 b).magnitude < 0x7f800000 := by cases b <;> decide
  have neg : (minExp32 b).isfinite = true ∧ (minExp32 b).signbit = true ∧
      (minExp32 b).iszero = false ∧ (minExp32 b).magnitude < 0x7f800000 := by cases b <;> decide
  let t := FP.neg (subnormExp32 b)
  have ht : t.isfinite = true ∧ t.signbit = true ∧ t.iszero = false := by cases b <;> decide
  have cap (y : F32) (hy : y.isfinite = true) (hxy : x.magnitude ≤ y.magnitude)
      (hx : x.isfinite = true) (hyb : y.toRat.1.natAbs ≤ inputCap b*y.toRat.2) :
      x.toRat.1.natAbs ≤ inputCap b*x.toRat.2 := by
    apply Nat.le_of_mul_le_mul_right _ (finite_denominator_positive y hy)
    calc
      _ ≤ y.toRat.1.natAbs*x.toRat.2 := magnitude_rat_le .f32 x y hx hy hxy
      _ ≤ (inputCap b*y.toRat.2)*x.toRat.2 := Nat.mul_le_mul_right _ hyb
      _ = _ := by ac_rfl
  change x.isfinite = true ∧ x.toRat.1.natAbs ≤ inputCap b*x.toRat.2 ∧
    -601*D ≤ 4*N ∧ 4*N ≤ 513*D ∧ (FP.le x t = false → -505*D ≤ 4*N)
  cases hs : x.signbit
  · have hm := positive_cut x (maxExp32 b) hn (UnitValue.finite_not_nan _ pos.1) hs pos.2.1 hhi
    have hx := finite_of_magnitude x (Nat.lt_of_le_of_lt hm pos.2.2)
    have hxcap := cap _ pos.1 hm hx (by cases b <;> decide)
    have hN : 0 ≤ N := Int.mul_nonneg ((finite_numerator_sign x hx).1 hs) hnc
    have hD : 0 ≤ D := Int.natCast_nonneg _
    have hb := scaled_magnitude_cut x (maxExp32 b) c 513 hx pos.1 hm (by cases b <;> decide)
    change 4*N.natAbs ≤ 513*(x.toRat.2*c.toRat.2) at hb
    have hb' : 4*(N.natAbs : Int) ≤ 513*D := by
      exact Int.ofNat_le.mpr hb
    rw [Int.ofNat_natAbs_of_nonneg hN] at hb'
    exact ⟨hx, hxcap, by omega, by omega, fun _ => by omega⟩
  · have hm := negative_cut x (minExp32 b) hn (UnitValue.finite_not_nan _ neg.1) hs neg.2.1 neg.2.2.1 hlo
    have hx := finite_of_magnitude x (Nat.lt_of_le_of_lt hm neg.2.2.2)
    have hxcap := cap _ neg.1 hm hx (by cases b <;> decide)
    have hN : N ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg ((finite_numerator_sign x hx).2 hs) hnc
    have hD : 0 ≤ D := Int.natCast_nonneg _
    have hb := scaled_magnitude_cut x (minExp32 b) c 601 hx neg.1 hm (by cases b <;> decide)
    change 4*N.natAbs ≤ 601*(x.toRat.2*c.toRat.2) at hb
    have hb' : 4*(N.natAbs : Int) ≤ 601*D := by
      exact Int.ofNat_le.mpr hb
    rw [Int.ofNat_natAbs_of_nonpos hN] at hb'
    refine ⟨hx, hxcap, by omega, by omega, ?_⟩
    intro hsub
    have hlt : FP.lt x t = false := by
      change Fl.le x t = false at hsub
      exact (Bool.or_eq_false_iff.mp hsub).1
    have hm' := negative_cut x t hn (UnitValue.finite_not_nan _ ht.1) hs ht.2.1 ht.2.2 hlt
    have hc' := scaled_magnitude_cut x t c 505 hx ht.1 hm' (by cases b <;> decide)
    change 4*N.natAbs ≤ 505*(x.toRat.2*c.toRat.2) at hc'
    have hc'' : 4*(N.natAbs : Int) ≤ 505*D := by
      exact Int.ofNat_le.mpr hc'
    rw [Int.ofNat_natAbs_of_nonpos hN] at hc''
    omega

private theorem integer_reduces (x c : F32) (hx : x.isfinite = true) (hc : c.isfinite = true)
    (hprod : (x.toRat.1*c.toRat.1).natAbs ≤ (x.toRat.2*c.toRat.2)*152) :
    let n := FP.roundI (FP.mul x c)
    let d : Int := (x.toRat.2*c.toRat.2 : Nat)
    let u := x.toRat.1*c.toRat.1
    ∃ j : Int, n.isfinite = true ∧ n.toRat.1 = j*(n.toRat.2 : Int) ∧
      (FP.unsafeTrunc .i32 n).val = j ∧
      -65537*d ≤ 131072*(j*d-u) ∧ 131072*(j*d-u) ≤ 65537*d := by
  let n := FP.roundI (FP.mul x c)
  let d := x.toRat.2*c.toRat.2
  let u := x.toRat.1*c.toRat.1
  have hd := Nat.mul_pos (finite_denominator_positive x hx) (finite_denominator_positive c hc)
  have hr := roundThenInt32 u d (x.signbit != c.signbit) hd hprod
  dsimp only at hr
  rw [← mul32_eq_roundRat x c hx hc] at hr
  obtain ⟨j, hj, hf, hnum, hL, hU⟩ := hr
  refine ⟨j, hf, hnum, ?_, hL, hU⟩
  change wrapInt .i32 (n.toRat.1.tdiv (n.toRat.2 : Int)) = j
  change n.toRat.1 = j*(n.toRat.2 : Int) at hnum
  rw [hnum]
  have hd' := finite_denominator_positive n hf
  rw [Int.tdiv_eq_ediv_of_dvd (show (n.toRat.2 : Int) ∣ j*(n.toRat.2 : Int) from
    ⟨j, Int.mul_comm _ _⟩), Int.mul_ediv_cancel _ (by omega)]
  exact wrapInt_of_inRange .i32 j (by change -2147483648 ≤ j ∧ j ≤ 2147483647; omega)

private theorem fma_integer (n y x : F32) (j : Int)
    (hn : n.isfinite = true) (hy : y.isfinite = true) (hx : x.isfinite = true)
    (hv : n.toRat.1 = j*(n.toRat.2 : Int)) :
    ∃ s : Bool, FP.muladd n y x = Fl.roundRat
      (j*y.toRat.1*(x.toRat.2 : Int) + x.toRat.1*(y.toRat.2 : Int))
      (x.toRat.2*y.toRat.2) s := by
  obtain ⟨s, hs⟩ := fma32_eq_roundRat n y x hn hy hx
  refine ⟨s, ?_⟩
  change FP.fma n y x = _
  rw [hs, hv]
  have hxD := finite_denominator_positive x hx
  have hyD := finite_denominator_positive y hy
  have hnD := finite_denominator_positive n hn
  apply ratios_round_equal s (Nat.mul_pos (Nat.mul_pos hnD hyD) hxD) (Nat.mul_pos hxD hyD)
  simp only [Int.natCast_mul, Int.add_mul]
  congr 1 <;> ac_rfl

private def firstCap : ExpBase → Int
  | .two => 4194400
  | .e => 2912000
  | .ten => 1268700

def residualCap : ExpBase → Int
  | .two => 4202693
  | .e => 2919236
  | .ten => 1275069

private theorem first_residual_arith (b : ExpBase) (u J d : Int)
    (_hd : 0 < d) (huL : -(inputCap b : Int)*d ≤ u) (huU : u ≤ (inputCap b : Int)*d)
    (hL : -65537*(d*(logBInv32 b).toRat.2) ≤
      131072*(J*(logBInv32 b).toRat.2 - u*(logBInv32 b).toRat.1))
    (hU : 131072*(J*(logBInv32 b).toRat.2 - u*(logBInv32 b).toRat.1) ≤
      65537*(d*(logBInv32 b).toRat.2)) :
    let l := (logBU32 b).toRat
    (-firstCap b+1)*(d*(l.2 : Int)) ≤ 8388608*(J*l.1+u*l.2) ∧
      8388608*(J*l.1+u*l.2) ≤ (firstCap b-1)*(d*(l.2 : Int)) := by
  have hc (b : ExpBase) : (logBInv32 b).toRat =
      (match b with
       | .two => (8388608, 8388608)
       | .e => (12102203, 8388608)
       | .ten => (13933176, 4194304)) := by cases b <;> decide
  have hl (b : ExpBase) : (logBU32 b).toRat =
      (match b with
       | .two => (-8388608, 8388608)
       | .e => (-11629056, 16777216)
       | .ten => (-10100736, 33554432)) := by cases b <;> decide
  rw [hc] at hL hU
  rw [hl]
  cases b <;> dsimp only [inputCap, firstCap] at huL huU hL hU ⊢ <;> constructor <;> omega

private theorem round_residual (x k : F32) (j m : Int) (hx : x.isfinite = true)
    (hk : k.isfinite = true) (hmc : 0 ≤ m ∧ m ≤ 8388608)
    (hL : (-m+1)*((x.toRat.2 : Int)*(k.toRat.2 : Int)) ≤
      8388608*(j*k.toRat.1*(x.toRat.2 : Int)+x.toRat.1*(k.toRat.2 : Int)))
    (hU : 8388608*(j*k.toRat.1*(x.toRat.2 : Int)+x.toRat.1*(k.toRat.2 : Int)) ≤
      (m-1)*((x.toRat.2 : Int)*(k.toRat.2 : Int))) (s : Bool) :
    Box32 (-m) m (Fl.roundRat (j*k.toRat.1*(x.toRat.2 : Int)+x.toRat.1*(k.toRat.2 : Int))
      (x.toRat.2*k.toRat.2) s) := by
  let d := x.toRat.2*k.toRat.2
  let u := j*k.toRat.1*(x.toRat.2 : Int)+x.toRat.1*(k.toRat.2 : Int)
  have hd := Nat.mul_pos (finite_denominator_positive x hx) (finite_denominator_positive k hk)
  have hD : (0 : Int) < d := Int.natCast_pos.mpr hd
  have hLo : (-m+1)*(d : Int) ≤ 8388608*u := by simpa only [d, Int.natCast_mul] using hL
  have hHi : 8388608*u ≤ (m-1)*(d : Int) := by simpa only [d, Int.natCast_mul] using hU
  have huL := Int.mul_le_mul_of_nonneg_right (show -8388607 ≤ -m+1 by omega) (Int.le_of_lt hD)
  have huU := Int.mul_le_mul_of_nonneg_right (show m-1 ≤ 8388607 by omega) (Int.le_of_lt hD)
  exact round_between .f32 u d s 2 (-m) m hd (by decide) (by omega) hLo hHi

private theorem integer_limits (j N D : Int) (hd : 0 < D)
    (hl : -601*D ≤ 4*N) (hu : 4*N ≤ 513*D)
    (hnearL : -65537*D ≤ 131072*(j*D-N))
    (hnearU : 131072*(j*D-N) ≤ 65537*D) :
    (-150 ≤ j ∧ j ≤ 128) ∧ (-505*D ≤ 4*N → -126 ≤ j) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_cases hj : -150 ≤ j
    · exact hj
    · have := Int.mul_le_mul_of_nonneg_right (show j ≤ -151 by omega) (Int.le_of_lt hd)
      omega
  · by_cases hj : j ≤ 128
    · exact hj
    · have := Int.mul_le_mul_of_nonneg_right (show 129 ≤ j by omega) (Int.le_of_lt hd)
      omega
  · intro hn
    by_cases hj : -126 ≤ j
    · exact hj
    · have := Int.mul_le_mul_of_nonneg_right (show j ≤ -127 by omega) (Int.le_of_lt hd)
      omega

private theorem correction_bound (b : ExpBase) (j : Int) (h : -150 ≤ j ∧ j ≤ 128) :
    let l := (logBL32 b).toRat
    let m := residualCap b - firstCap b - 1;
    (-m)*(l.2 : Int) ≤ 8388608*(j*l.1) ∧ 8388608*(j*l.1) ≤ m*(l.2 : Int) := by
  have hl (b : ExpBase) : (logBL32 b).toRat =
      (match b with
       | .two => (0, 2^149)
       | .e => (-12566158, 8796093022208)
       | .ten => (-10126588, 2199023255552)) := by cases b <;> decide
  rw [hl]
  cases b <;> dsimp only [residualCap, firstCap] <;> constructor <;> omega

/-- Both fused reduction stages keep the residual in the corresponding
polynomial interval. The three exponent bounds cover all scaling branches. -/
theorem reduce (b : ExpBase) (x : F32) (hnan : x.isnan = false)
    (hhi : FP.lt (maxExp32 b) x = false) (hlo : FP.lt x (minExp32 b) = false) :
    let n := FP.roundI (FP.mul x (logBInv32 b))
    let j := (FP.unsafeTrunc .i32 n).val
    let r := FP.muladd n (logBU32 b) x
    (-150 ≤ j ∧ j ≤ 128) ∧ (FP.le x (FP.neg (subnormExp32 b)) = false → -126 ≤ j) ∧
      (FP.le x (FP.neg (subnormExp32 b)) = true → j ≤ 0) ∧
      Box32 (-residualCap b) (residualCap b) (FP.muladd n (logBL32 b) r) := by
  let c := logBInv32 b
  let u := logBU32 b
  let l := logBL32 b
  let n := FP.roundI (FP.mul x c)
  let D : Int := (x.toRat.2*c.toRat.2 : Nat)
  let N := x.toRat.1*c.toRat.1
  obtain ⟨hx, hxcap, hL, hU, hsub⟩ := reduction_input b x hnan hhi hlo
  change -601*D ≤ 4*N at hL
  change 4*N ≤ 513*D at hU
  have hc : c.isfinite = true := by cases b <;> decide
  have hD : 0 < D := Int.natCast_pos.mpr (Nat.mul_pos
    (finite_denominator_positive x hx) (finite_denominator_positive c hc))
  have hprod : N.natAbs ≤ (x.toRat.2*c.toRat.2)*152 := by
    have h : N.natAbs ≤ 152*D := by omega
    exact Nat.le_trans (show N.natAbs ≤ 152*(x.toRat.2*c.toRat.2) by exact Int.ofNat_le.mp h)
      (Nat.le_of_eq (Nat.mul_comm ..))
  obtain ⟨j, hnf, hnv, hj, hnearL, hnearU⟩ := integer_reduces x c hx hc hprod
  change -65537*D ≤ 131072*(j*D-N) at hnearL
  change 131072*(j*D-N) ≤ 65537*D at hnearU
  have hlim := integer_limits j N D hD hL hU hnearL hnearU
  have hsmall : FP.le x (FP.neg (subnormExp32 b)) = true → j ≤ 0 := by
    intro h
    let t := FP.neg (subnormExp32 b)
    have ht : t.isnan = false ∧ t.signbit = true ∧ t.iszero = false := by cases b <;> decide
    change Fl.le x t = true at h
    have hxs : x.signbit = true := by
      cases hs : x.signbit
      · have hne : x.toBits ≠ t.toBits := by
          have hxb := FloatOrdering.nonnegative_bits x hs
          have htb : 2^31 ≤ t.toBits := of_decide_eq_true ht.2.1
          change x.toBits < 2^31 at hxb
          omega
        simp [Fl.le, Fl.lt, Fl.eq, hnan, ht.1, ht.2.1, ht.2.2, hs, hne] at h
      · rfl
    have hcs : c.signbit = false := by cases b <;> decide
    have hN : N ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg
      ((finite_numerator_sign x hx).2 hxs) ((finite_numerator_sign c hc).1 hcs)
    by_cases hj : j ≤ 0
    · exact hj
    · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ j by omega) (Int.le_of_lt hD)
      simp only [Int.one_mul] at this
      omega
  change (-150 ≤ (FP.unsafeTrunc .i32 n).val ∧ (FP.unsafeTrunc .i32 n).val ≤ 128) ∧
    (FP.le x (FP.neg (subnormExp32 b)) = false → -126 ≤ (FP.unsafeTrunc .i32 n).val) ∧
    (FP.le x (FP.neg (subnormExp32 b)) = true → (FP.unsafeTrunc .i32 n).val ≤ 0) ∧ _
  change (FP.unsafeTrunc .i32 n).val = j at hj
  refine ⟨hj ▸ hlim.1, fun h => hj ▸ hlim.2 (hsub h), fun h => hj ▸ hsmall h, ?_⟩
  change x.toRat.1.natAbs ≤ inputCap b*x.toRat.2 at hxcap
  have hxv : -(inputCap b : Int)*(x.toRat.2 : Int) ≤ x.toRat.1 ∧
      x.toRat.1 ≤ (inputCap b : Int)*(x.toRat.2 : Int) := by
    have hh : (x.toRat.1.natAbs : Int) ≤ (inputCap b : Int)*(x.toRat.2 : Int) :=
      Int.ofNat_le.mpr hxcap
    rw [Int.neg_mul]
    omega
  have hfirst := first_residual_arith b x.toRat.1 (j*(x.toRat.2 : Int)) x.toRat.2
    (Int.natCast_pos.mpr (finite_denominator_positive x hx)) hxv.1 hxv.2
    (by simpa only [D, N, Int.natCast_mul, Int.mul_assoc] using hnearL)
    (by simpa only [D, N, Int.natCast_mul, Int.mul_assoc] using hnearU)
  have hu : u.isfinite = true := by cases b <;> decide
  have hl : l.isfinite = true := by cases b <;> decide
  let r := FP.muladd n u x
  have hr : Box32 (-firstCap b) (firstCap b) r := by
    obtain ⟨s, hs⟩ := fma_integer n u x j hnf hu hx hnv
    change Box32 (-firstCap b) (firstCap b) (FP.muladd n u x)
    rw [hs]
    apply round_residual x u j (firstCap b) hx hu (by cases b <;> decide)
    · simpa only [Int.mul_right_comm j] using hfirst.1
    · simpa only [Int.mul_right_comm j] using hfirst.2
  have hcc := correction_bound b j hlim.1
  let A : Int := r.toRat.2
  let B : Int := l.toRat.2
  let J := j*l.toRat.1
  let R := r.toRat.1
  let M := residualCap b
  let K := firstCap b
  change -(M-K-1)*B ≤ 8388608*J ∧ 8388608*J ≤ (M-K-1)*B at hcc
  have hrL : -K*A ≤ 8388608*R := hr.2.1
  have hrU : 8388608*R ≤ K*A := hr.2.2
  have hcL := Int.mul_le_mul_of_nonneg_right hcc.1 (Int.natCast_nonneg r.toRat.2)
  have hcU := Int.mul_le_mul_of_nonneg_right hcc.2 (Int.natCast_nonneg r.toRat.2)
  have hrcL := Int.mul_le_mul_of_nonneg_right hrL (Int.natCast_nonneg l.toRat.2)
  have hrcU := Int.mul_le_mul_of_nonneg_right hrU (Int.natCast_nonneg l.toRat.2)
  change -(M-K-1)*B*A ≤ (8388608*J)*A at hcL
  change (8388608*J)*A ≤ (M-K-1)*B*A at hcU
  change -K*A*B ≤ (8388608*R)*B at hrcL
  change (8388608*R)*B ≤ K*A*B at hrcU
  simp only [Int.mul_assoc, Int.neg_mul] at hcL hcU hrcL hrcU
  rw [Int.mul_comm B A] at hcL hcU
  have hxL : (-M+1)*(A*B) ≤ 8388608*(J*A+R*B) := by
    simp only [Int.add_mul, Int.neg_mul, Int.sub_mul, Int.one_mul, Int.mul_add] at *
    omega
  have hxU : 8388608*(J*A+R*B) ≤ (M-1)*(A*B) := by
    simp only [Int.add_mul, Int.neg_mul, Int.sub_mul, Int.one_mul, Int.mul_add] at *
    omega
  obtain ⟨s, hs⟩ := fma_integer n l r j hnf hl hr.1 hnv
  change Box32 (-M) M (FP.muladd n l r)
  rw [hs]
  exact round_residual r l j M hr.1 hl (by cases b <;> decide) hxL hxU s

/-- For base two the signed nearest index cannot cross zero, and a zero
index preserves the argument's rational value through both fused reductions. -/
theorem reduce_two_order (x : F32) (hn : x.isnan = false)
    (hhi : FP.lt (maxExp32 .two) x = false) (hlo : FP.lt x (minExp32 .two) = false) :
    let n := FP.roundI (FP.mul x (logBInv32 .two))
    let j := (FP.unsafeTrunc .i32 n).val
    let r := FP.muladd n (logBL32 .two) (FP.muladd n (logBU32 .two) x)
    (x.toRat.1 ≤ 0 → j ≤ 0) ∧ (0 ≤ x.toRat.1 → 0 ≤ j) ∧
      (j = 0 → r.toRat = x.toRat) := by
  let c := logBInv32 .two
  let n := FP.roundI (FP.mul x c)
  let u := logBU32 .two
  let l := logBL32 .two
  let D : Int := (x.toRat.2*c.toRat.2 : Nat)
  let N := x.toRat.1*c.toRat.1
  obtain ⟨hx, hcap, _, _, _⟩ := reduction_input .two x hn hhi hlo
  have hc : c.isfinite = true := by decide
  have hcp : 0 < c.toRat.1 := by decide
  have hcd : c.toRat.2 = c.toRat.1.natAbs := by decide
  have hD : 0 < D := Int.natCast_pos.mpr (Nat.mul_pos (finite_denominator_positive x hx)
    (finite_denominator_positive c hc))
  have hm : N.natAbs ≤ (x.toRat.2*c.toRat.2)*152 := by
    change x.toRat.1.natAbs ≤ 150*x.toRat.2 at hcap
    simp only [N, Int.natAbs_mul, ← hcd]
    calc
      _ ≤ (150*x.toRat.2)*c.toRat.2 := Nat.mul_le_mul_right _ hcap
      _ = (x.toRat.2*c.toRat.2)*150 := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (by decide)
  obtain ⟨j, hnf, hnv, hj, hL, hU⟩ := integer_reduces x c hx hc hm
  change (FP.unsafeTrunc .i32 n).val = j at hj
  change -65537*D ≤ 131072*(j*D-N) at hL
  change 131072*(j*D-N) ≤ 65537*D at hU
  change (_ → (FP.unsafeTrunc .i32 n).val ≤ 0) ∧ (_ → 0 ≤ (FP.unsafeTrunc .i32 n).val) ∧
    ((FP.unsafeTrunc .i32 n).val = 0 → (FP.muladd n l (FP.muladd n u x)).toRat = x.toRat)
  rw [hj]
  refine ⟨?_, ?_, ?_⟩
  · intro hn
    by_cases h : j ≤ 0
    · exact h
    have hf := Int.mul_le_mul_of_nonneg_right (show 1 ≤ j by omega) (Int.le_of_lt hD)
    have hN : N ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hn (Int.le_of_lt hcp)
    simp only [Int.one_mul] at hf
    omega
  · intro hn
    by_cases h : 0 ≤ j
    · exact h
    have hf := Int.mul_le_mul_of_nonneg_right (show j ≤ -1 by omega) (Int.le_of_lt hD)
    have hN : 0 ≤ N := Int.mul_nonneg hn (Int.le_of_lt hcp)
    simp only [Int.neg_mul, Int.one_mul] at hf
    omega
  · intro hz
    rw [hz] at hnv
    have hv (y z : F32) (hy : y.isfinite = true) (hz : z.isfinite = true) :
        (FP.muladd n y z).isfinite = true ∧ (FP.muladd n y z).toRat = z.toRat := by
      obtain ⟨s, hs⟩ := fma_integer n y z 0 hnf hy hz hnv
      rw [hs]
      simp only [Int.zero_mul, Int.zero_add, RoundTrip.roundRat_common_factor _
        _ _ _ (finite_denominator_positive z hz) (finite_denominator_positive y hy)]
      by_cases h : z.toRat.1 = 0
      · have h0 : z.iszero = true :=
          match he : z.iszero with
          | true => rfl
          | false => False.elim (finite_nonzero_numerator z hz he h)
        have hR : (Fl.roundRat z.toRat.1 z.toRat.2 s : F32) = Fl.zero s := by
          simp only [h, Fl.roundRat, beq_iff_eq, Nat.ne_of_gt (finite_denominator_positive z hz),
            ite_false, ite_true]
        rw [hR, DivisionZero.iszero_encoding z h0]
        generalize z.signbit = b
        cases s <;> cases b <;> decide
      · have hR : (Fl.roundRat z.toRat.1 z.toRat.2 s : F32) = z := by
          calc
            _ = (Fl.roundRat z.toRat.1 z.toRat.2 z.signbit : F32) := by
              simp only [Fl.roundRat, beq_iff_eq, h, ite_false]
            _ = z := RoundTrip.roundRat_toRat .f32 z hz
        rw [hR]
        exact ⟨hz, rfl⟩
    have h₁ := hv u x (by decide) hx
    exact (hv l _ (by decide) h₁.1).2.trans h₁.2

end JuliaLean.Proofs.base.special.exp.Float32Reduction
