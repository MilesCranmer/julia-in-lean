import JuliaLean.Proofs.RemainingGaps.Arithmetic.RatError
import JuliaLean.Proofs.RemainingGaps.Arithmetic.RatFinite
import JuliaLean.Proofs.RemainingGaps.Arithmetic.RoundTrip
import JuliaLean.Proofs.RemainingGaps.Arithmetic.Operations
import JuliaLean.Proofs.RemainingGaps.Arithmetic.IntegerRounding
import JuliaLean.Proofs.RemainingGaps.Arithmetic.RemainderSigned
import JuliaLean.Proofs.RemainingGaps.Division.UnitOrder

namespace JuliaLean.Proofs.base.special.exp.RoundBound

open JuliaLean JuliaLean.Promotion
open JuliaLean.Proofs.RemainingGaps
open RationalError RationalFinite

set_option maxRecDepth 4096
set_option exponentiation.threshold 4096

/-- If the exact magnitude is below `2^e`, the absolute rounding error is at most
`2^(e - sb - 2)`. The cap also leaves room for a significand carry. -/
theorem round_error_below_pow (T : FTy) (n : Int) (d : Nat) (s : Bool) (e : Nat)
    (hd : 0 < d) (he : e ≤ T.fmt.sb) (hb : n.natAbs < d * 2^e) :
    let r : FV T := Fl.roundRat n d s
    r.isfinite = true ∧
      2^(T.fmt.sb + 2 - e) * (r.toRat.1 * (d : Int) - n * r.toRat.2).natAbs ≤
        d * r.toRat.2 := by
  let r : FV T := Fl.roundRat n d s
  have hlimit : 2^T.fmt.sb ≤ maxFiniteMagnitude T := by cases T <;> decide
  have hfinite : r.isfinite = true := roundRat_finite_of_maxFiniteBound T n d s hd
    (Nat.le_trans (Nat.le_of_lt hb) (Nat.mul_le_mul_left d
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) he) hlimit)))
  refine ⟨hfinite, ?_⟩
  change 2^(T.fmt.sb + 2 - e) * (r.toRat.1 * (d : Int) - n * r.toRat.2).natAbs ≤
    d * r.toRat.2
  by_cases hzero : n = 0
  · have hround : r = Fl.zero s := by
      simp [r, Fl.roundRat, hzero, Nat.ne_of_gt hd]
    rw [hround, hzero, DecodedPacking.zero_numerator]
    simp
  have hlog := floorLog2Rat_lt_of_lt_pow n.natAbs d e (by omega) hd hb
  let k := roundingScale T.fmt n d
  have hbias : 2 ≤ T.fmt.bias := by cases T <;> decide
  have hk : k ≤ (e : Int) - T.fmt.sb - 1 := by
    dsimp only [k, roundingScale]
    exact Int.max_le.mpr ⟨by omega, by omega⟩
  have hk0 : k.toNat = 0 := by omega
  have hneg : T.fmt.sb + 1 - e ≤ (-k).toNat := by omega
  have herr := roundRat_half_spacing_abs T n d s hd hfinite
  change 2 * (r.toRat.1 * (d : Int) - n * r.toRat.2).natAbs * 2^(-k).toNat ≤
    d * r.toRat.2 * 2^k.toNat at herr
  rw [hk0, Nat.pow_zero, Nat.mul_one] at herr
  have hpow := Nat.pow_le_pow_right (n := 2) (by decide) hneg
  have hprod := Nat.mul_le_mul_left
    (2 * (r.toRat.1 * (d : Int) - n * r.toRat.2).natAbs) hpow
  have hexp : T.fmt.sb + 2 - e = (T.fmt.sb + 1 - e) + 1 := by omega
  rw [hexp, Nat.pow_succ]
  calc
    _ = 2 * (r.toRat.1 * (d : Int) - n * r.toRat.2).natAbs * 2^(T.fmt.sb + 1 - e) := by ac_rfl
    _ ≤ _ := Nat.le_trans hprod herr

/-- Clear the positive denominators in an interval whose two ends allow one
rounding error. All endpoints use the supplied dyadic error denominator. -/
theorem round_between (T : FTy) (n : Int) (d : Nat) (s : Bool) (e : Nat) (lo hi : Int)
    (hd : 0 < d) (he : e ≤ T.fmt.sb) (hb : n.natAbs < d * 2^e)
    (hlo : (lo + 1) * (d : Int) ≤ (2^(T.fmt.sb + 2 - e) : Nat) * n)
    (hhi : (2^(T.fmt.sb + 2 - e) : Nat) * (n : Int) ≤ (hi - 1) * (d : Int)) :
    let r : FV T := Fl.roundRat n d s
    r.isfinite = true ∧
      lo * (r.toRat.2 : Int) ≤ (2^(T.fmt.sb + 2 - e) : Nat) * r.toRat.1 ∧
      (2^(T.fmt.sb + 2 - e) : Nat) * (r.toRat.1 : Int) ≤ hi * (r.toRat.2 : Int) := by
  let r : FV T := Fl.roundRat n d s
  let D : Int := d
  let R : Int := r.toRat.2
  let S : Int := (2^(T.fmt.sb + 2 - e) : Nat)
  obtain ⟨hr, herr⟩ := round_error_below_pow T n d s e hd he hb
  have hD : 0 < D := by omega
  have hR : 0 ≤ R := by omega
  have hS : 0 ≤ S := Int.natCast_nonneg _
  change (lo + 1) * D ≤ S * n at hlo
  change S * n ≤ (hi - 1) * D at hhi
  change r.isfinite = true ∧ lo * R ≤ S * r.toRat.1 ∧ S * r.toRat.1 ≤ hi * R
  refine ⟨hr, ?_⟩
  let err := r.toRat.1*D - n*R
  change (2^(T.fmt.sb + 2 - e) : Nat) * err.natAbs ≤ d * r.toRat.2 at herr
  have habs : S * (err.natAbs : Int) ≤ D*R := by
    change ((2^(T.fmt.sb + 2 - e) : Nat) : Int) * (err.natAbs : Int) ≤
      (d : Int) * (r.toRat.2 : Int)
    rw [← Int.natCast_mul, ← Int.natCast_mul]
    exact Int.ofNat_le.mpr herr
  have hb₁ := Int.mul_le_mul_of_nonneg_left (show -((err.natAbs : Nat) : Int) ≤ err by omega) hS
  have hb₂ := Int.mul_le_mul_of_nonneg_left (show err ≤ (err.natAbs : Int) by omega) hS
  have hl := Int.mul_le_mul_of_nonneg_right hlo hR
  have hu := Int.mul_le_mul_of_nonneg_right hhi hR
  rw [Int.mul_neg] at hb₁
  rw [show S * err = (S*r.toRat.1)*D - (S*n)*R by
    simp only [err, Int.mul_sub, Int.mul_assoc]] at hb₁ hb₂
  simp only [Int.add_mul, Int.one_mul] at hl
  simp only [Int.sub_mul, Int.one_mul] at hu
  have hlo' : (lo*R)*D ≤ (S*r.toRat.1)*D := by
    rw [Int.mul_right_comm lo R D]
    omega
  have hhi' : (S*r.toRat.1)*D ≤ (hi*R)*D := by
    rw [Int.mul_right_comm hi R D]
    omega
  exact ⟨Int.le_of_mul_le_mul_right hlo' hD, Int.le_of_mul_le_mul_right hhi' hD⟩

open JuliaLean.MathCov

/-- A finite binary32 value in an interval with endpoints in units of `2^-23`. -/
def Box32 (lo hi : Int) (x : FV .f32) : Prop :=
  x.isfinite = true ∧ lo * (x.toRat.2 : Int) ≤ 8388608 * x.toRat.1 ∧
    8388608 * x.toRat.1 ≤ hi * (x.toRat.2 : Int)

instance (lo hi : Int) (x : FV .f32) : Decidable (Box32 lo hi x) := by
  unfold Box32
  infer_instance

/-- Bound one Horner step. The argument can have either sign; the tail is
nonnegative. The integer certificates include a rounding error at both ends. -/
theorem horner_box32 (X Y L U lo hi : Int) (x y z : FV .f32)
    (hX : 0 ≤ X) (hx : Box32 (-X) X x) (hy : Box32 0 Y y) (hz : Box32 L U z)
    (hl : (lo+1)*8388608 ≤ L*8388608-X*Y)
    (hu : U*8388608+X*Y ≤ (hi-1)*8388608)
    (hlo : 0 ≤ lo) (hhi : hi ≤ 33554432) :
    Box32 lo hi (FP.muladd x y z) := by
  let S : Int := 8388608
  let dx : Int := x.toRat.2
  let dy : Int := y.toRat.2
  let dz : Int := z.toRat.2
  let d := x.toRat.2 * y.toRat.2 * z.toRat.2
  let n := x.toRat.1*y.toRat.1*dz + z.toRat.1*(dx*dy)
  have hdx : 0 < dx := Int.natCast_pos.mpr (finite_denominator_positive x hx.1)
  have hdy : 0 < dy := Int.natCast_pos.mpr (finite_denominator_positive y hy.1)
  have hdz : 0 < dz := Int.natCast_pos.mpr (finite_denominator_positive z hz.1)
  have hxy : 0 < dx*dy := Int.mul_pos hdx hdy
  have hdI : (d : Int) = dx*dy*dz := by simp only [d, dx, dy, dz, Int.natCast_mul]
  have hdP : 0 < (d : Int) := by rw [hdI]; exact Int.mul_pos hxy hdz
  have hd : 0 < d := by omega
  have hsY : 0 ≤ S*y.toRat.1 := by have h := hy.2.1; change 0*dy ≤ S*y.toRat.1 at h; omega
  have hsy : S*y.toRat.1 ≤ Y*dy := hy.2.2
  have hXdx : 0 ≤ X*dx := Int.mul_nonneg hX (by omega)
  have hbound := Int.mul_le_mul_of_nonneg_left hsy hXdx
  have hleft := Int.mul_le_mul_of_nonneg_right hx.2.1 hsY
  have hright := Int.mul_le_mul_of_nonneg_right hx.2.2 hsY
  change ((-X)*dx)*(S*y.toRat.1) ≤ (S*x.toRat.1)*(S*y.toRat.1) at hleft
  change (S*x.toRat.1)*(S*y.toRat.1) ≤ (X*dx)*(S*y.toRat.1) at hright
  rw [Int.neg_mul, Int.neg_mul] at hleft
  have hlxy : -(X*Y*(dx*dy)) ≤ (S*S)*(x.toRat.1*y.toRat.1) := by
    have hb : (X*dx)*(Y*dy) = X*Y*(dx*dy) := by ac_rfl
    have hc : (S*x.toRat.1)*(S*y.toRat.1) = (S*S)*(x.toRat.1*y.toRat.1) := by ac_rfl
    rw [hb] at hbound
    rw [hc] at hleft
    omega
  have huxy : (S*S)*(x.toRat.1*y.toRat.1) ≤ X*Y*(dx*dy) := by
    have hb : (X*dx)*(Y*dy) = X*Y*(dx*dy) := by ac_rfl
    have hc : (S*x.toRat.1)*(S*y.toRat.1) = (S*S)*(x.toRat.1*y.toRat.1) := by ac_rfl
    rw [hb] at hbound
    rw [hc] at hright
    omega
  have hlp := Int.mul_le_mul_of_nonneg_right hlxy (Int.le_of_lt hdz)
  have hup := Int.mul_le_mul_of_nonneg_right huxy (Int.le_of_lt hdz)
  rw [Int.neg_mul, Int.mul_assoc (X*Y), Int.mul_assoc (S*S), ← hdI] at hlp
  rw [Int.mul_assoc (X*Y), Int.mul_assoc (S*S), ← hdI] at hup
  have hzlo := Int.mul_le_mul_of_nonneg_right hz.2.1
    (Int.mul_nonneg (show 0 ≤ S by decide) (Int.le_of_lt hxy))
  have hzhi := Int.mul_le_mul_of_nonneg_right hz.2.2
    (Int.mul_nonneg (show 0 ≤ S by decide) (Int.le_of_lt hxy))
  change (L*dz)*(S*(dx*dy)) ≤ (S*z.toRat.1)*(S*(dx*dy)) at hzlo
  change (S*z.toRat.1)*(S*(dx*dy)) ≤ (U*dz)*(S*(dx*dy)) at hzhi
  have hzlo' : (L*S)*(d : Int) ≤ (S*S)*(z.toRat.1*(dx*dy)) := by
    rw [hdI]
    simpa only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using hzlo
  have hzhi' : (S*S)*(z.toRat.1*(dx*dy)) ≤ (U*S)*(d : Int) := by
    rw [hdI]
    simpa only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using hzhi
  have hll := Int.mul_le_mul_of_nonneg_right hl (Int.le_of_lt hdP)
  have huu := Int.mul_le_mul_of_nonneg_right hu (Int.le_of_lt hdP)
  change ((lo+1)*S)*(d : Int) ≤ (L*S-X*Y)*(d : Int) at hll
  change (U*S+X*Y)*(d : Int) ≤ ((hi-1)*S)*(d : Int) at huu
  rw [Int.sub_mul, Int.mul_right_comm (lo+1) S] at hll
  rw [Int.add_mul, Int.mul_right_comm (hi-1) S] at huu
  have hlow : (lo+1)*(d : Int) ≤ S*n := by
    have h : ((lo + 1) * (d : Int))*S ≤ (S*S)*n := by
      simp only [n, Int.mul_add]
      omega
    apply Int.le_of_mul_le_mul_left _ (show 0 < S by decide)
    simpa only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using h
  have hhigh : S*n ≤ (hi-1)*(d : Int) := by
    have h : (S*S)*n ≤ ((hi-1)*(d : Int))*S := by
      simp only [n, Int.mul_add]
      omega
    apply Int.le_of_mul_le_mul_left _ (show 0 < S by decide)
    simpa only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using h
  have hn : 0 < n := by
    have hpos := Int.mul_pos (show 0 < lo+1 by omega) hdP
    change (lo+1)*(d : Int) ≤ 8388608*n at hlow
    omega
  have hcap : n.natAbs < d*2^2 := by
    have h := Int.mul_le_mul_of_nonneg_right (show hi-1 ≤ 33554431 by omega)
      (Int.le_of_lt hdP)
    change 8388608*n ≤ (hi-1)*(d : Int) at hhigh
    omega
  have hfma : FP.muladd x y z = Fl.roundRat n d false := by
    have hT : FTy.f32 ≠ .f64 := by decide
    have hn0 : (n == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    change FP.fma x y z = _
    simp only [FP.fma, hT, ite_false, hx.1, hy.1, hz.1, Bool.true_and, ite_true]
    change (if n == 0 then _ else Fl.roundRat n d false) = _
    simp only [hn0, Bool.false_eq_true, ite_false]
  rw [hfma]
  exact round_between .f32 n d false 2 lo hi hd (by decide) hcap hlow hhigh

open RoundTrip DecodedPacking

/-- A dyadic significand fits exactly when the target has enough fraction bits
and its scale is outside both underflow and overflow. -/
theorem round_dyadic_exact (T : FTy) (s : Bool) (m : Nat) (k : Int)
    (hm : m < 2^(T.fmt.sb+1))
    (hk : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ k)
    (he : k + T.fmt.sb + 1 < (T.fmt.emax : Int) - T.fmt.bias) :
    let a := dyadicPair s m k
    let r : FV T := Fl.roundRat a.1 a.2 s
    r.isfinite = true ∧ r.toRat.1 * (a.2 : Int) = a.1 * (r.toRat.2 : Int) := by
  let a := dyadicPair s m k
  let r : FV T := Fl.roundRat a.1 a.2 s
  have hparts := dyadicPair_parts s m k
  change a.1.natAbs = _ ∧ a.2 = _ at hparts
  have hd : 0 < a.2 := by rw [hparts.2]; exact Nat.pow_pos (by decide)
  have hd0 : a.2 ≠ 0 := by omega
  by_cases hm0 : m = 0
  · have hz : a.1 = 0 := by have hh := hparts.1; rw [hm0, Nat.zero_mul] at hh; omega
    have hr : r = Fl.zero s := by
      change (Fl.roundRat a.1 a.2 s : FV T) = _
      simp only [Fl.roundRat, beq_iff_eq, hd0, hz, ite_false, ite_true]
    change r.isfinite = true ∧ r.toRat.1 * (a.2 : Int) = a.1 * (r.toRat.2 : Int)
    rw [hr, hz, zero_numerator, Int.zero_mul, Int.zero_mul]
    exact ⟨RationalRounding.zero_finite T s, rfl⟩
  let E := Fl.floorLog2Rat a.1.natAbs a.2
  let K := roundingScale T.fmt a.1 a.2
  have hElo : k ≤ E := by
    change k ≤ Fl.floorLog2Rat a.1.natAbs a.2
    rw [hparts.1, hparts.2]
    simpa using dyadic_exponent_ge m 0 k (by simp; omega)
  have hEhi : E < k + T.fmt.sb + 1 := by
    change Fl.floorLog2Rat a.1.natAbs a.2 < k + T.fmt.sb + 1
    rw [hparts.1, hparts.2]
    simpa only [Int.natCast_add, Int.natCast_one, Int.add_assoc] using
      dyadic_exponent_lt m (T.fmt.sb+1) k (by omega) hm
  have hK : K ≤ k := by
    change max (E - T.fmt.sb) (1 - (T.fmt.bias : Int) - T.fmt.sb) ≤ k
    exact Int.max_le.mpr ⟨by omega, hk⟩
  have hK' : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ K := Int.le_max_right _ _
  have ha : a.1 ≠ 0 := by
    have hmpos : 0 < m := by omega
    have habs : 0 < a.1.natAbs := by
      rw [hparts.1]
      exact Nat.mul_pos hmpos (Nat.pow_pos (by decide))
    omega
  have hf : r.isfinite = true := RationalRounding.roundRat_finite_of_exponent T _ _ _ hd
    (show E + 1 < (T.fmt.emax : Int) - T.fmt.bias by omega)
  let q := roundedPayload a.1.natAbs a.2 K
  have hr : r = Fl.packRounded (decide (a.1 < 0)) q K := by
    change (Fl.roundRat a.1 a.2 s : FV T) = _
    simp only [Fl.roundRat, beq_iff_eq, hd0, ha, ite_false]
    change (if E ≥ (T.fmt.emax : Int) - T.fmt.bias then _
      else if E < -((T.fmt.bias : Int) + T.fmt.sb) - 1 then _
      else Fl.packRounded (decide (a.1 < 0)) q K) = _
    rw [ite_eq_right (by omega : ¬ E ≥ (T.fmt.emax : Int) - T.fmt.bias),
      ite_eq_right (by omega : ¬ E < -((T.fmt.bias : Int) + T.fmt.sb) - 1)]
  have hq : q ≤ 2^(T.fmt.sb+1) := by
    apply RationalScale.scaled_roundQuotient_bound _ _ _ _ hd
    have hmax : E - T.fmt.sb ≤ K := Int.le_max_left _ _
    omega
  have hnorm : 2^T.fmt.sb ≤ q ∨ K = 1 - (T.fmt.bias : Int) - T.fmt.sb :=
    roundedPayload_normalized _ _ _ _ (by omega) hd
  have hval := packRounded_value_of_finite (decide (a.1 < 0)) q K hq hK' hnorm
    (hr ▸ hf)
  dsimp only at hval
  rw [← hr] at hval
  have hqeq : q = m * 2^(k-K).toNat := by
    change roundedPayload a.1.natAbs a.2 K = _
    rw [hparts.1, hparts.2]
    exact roundedPayload_dyadic m k K hK
  have hprodN : a.1.natAbs * 2^(-K).toNat = q * (a.2 * 2^K.toNat) := by
    rw [hparts.1, hparts.2, hqeq]
    have hk0 := Int.toNat_sub_toNat_neg k
    have hK0 := Int.toNat_sub_toNat_neg K
    have hsum : k.toNat+(-K).toNat = (k-K).toNat + ((-k).toNat+K.toNat) := by omega
    simp only [Nat.mul_assoc, ← Nat.pow_add, hsum]
  have hprod := congrArg (signedMantissa (decide (a.1 < 0))) hprodN
  rw [signedMantissa_mul, signedMantissa_natAbs, signedMantissa_mul] at hprod
  rw [Int.natCast_mul] at hprod
  change r.isfinite = true ∧ r.toRat.1 * (a.2 : Int) = a.1 * (r.toRat.2 : Int)
  refine ⟨hf, ?_⟩
  have hscale : (0 : Int) < (2^(-K).toNat : Nat) :=
    Int.natCast_pos.mpr (Nat.pow_pos (by decide))
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hscale)
  calc
    (r.toRat.1*(a.2 : Int))*(2^(-K).toNat : Nat) =
        (r.toRat.1*(2^(-K).toNat : Nat))*(a.2 : Int) := by ac_rfl
    _ = (a.1*(2^(-K).toNat : Nat))*(r.toRat.2 : Int) := by rw [hval, hprod]; ac_rfl
    _ = (a.1*(r.toRat.2 : Int))*(2^(-K).toNat : Nat) := by ac_rfl

theorem widen32_exact (x : FV .f32) (hf : x.isfinite = true) :
    let r := FP.toD x
    Float.F64.isfinite r = true ∧
      (Float.F64.toRat r).1 * (x.toRat.2 : Int) =
        x.toRat.1 * ((Float.F64.toRat r).2 : Int) := by
  have hn := UnitValue.finite_not_nan x hf
  have hne : x.expField ≠ FTy.f32.fmt.emax := by
    simpa only [Fl.isfinite, bne_iff_ne] using hf
  have hi : x.isinf = false := by simp [Fl.isinf, hne]
  have hm := (decodedSignificand_bounds x).1
  have hk := decodedScale_bounds .f32 x hf
  change decodedSignificand x < 2^24 at hm
  change -149 ≤ decodedScale x ∧ decodedScale x + 127 + 23 < 255 at hk
  have h := round_dyadic_exact .f64 x.signbit (decodedSignificand x) (decodedScale x)
    (by change decodedSignificand x < 2^53; omega)
    (by change -1074 ≤ decodedScale x; omega)
    (by change decodedScale x + 52 + 1 < 1024; omega)
  simp only [← toRat_dyadic x hf] at h
  let y : FV .f64 := Fl.convert x
  have hy : y = Fl.roundRat x.toRat.1 x.toRat.2 x.signbit := by
    have hd : FTy.f64.fmt ≠ FTy.f32.fmt := by decide
    simp only [y, Fl.convert, beq_iff_eq, hd, hn, hi, Bool.false_eq_true, ite_false]
  change Float.F64.isfinite (Fl.toF64 y) = true ∧
    (Float.F64.toRat (Fl.toF64 y)).1 * (x.toRat.2 : Int) =
      x.toRat.1 * ((Float.F64.toRat (Fl.toF64 y)).2 : Int)
  rw [Binary64Rounding.toF64_isfinite, ← UnitValue.ofF64_toRat,
    Binary64Rounding.ofF64_toF64, hy]
  exact h

/-- Widened binary32 multiplication of two finite nonnegative operands cannot
produce a NaN, and rounding the product preserves its clear sign bit. -/
theorem mul32_nonnegative (x y : FV .f32) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hxs : x.signbit = false) (hys : y.signbit = false) :
    (FP.mul x y).isnan = false ∧ (FP.mul x y).signbit = false := by
  let a := FP.toD x
  let b := FP.toD y
  have ha : Float.F64.isfinite a = true := (widen32_exact x hx).1
  have hb : Float.F64.isfinite b = true := (widen32_exact y hy).1
  have hs (z : FV .f32) (hz : z.isfinite = true) (hsz : z.signbit = false) :
      Float.F64.signbit (FP.toD z) = false := by
    change Float.F64.signbit (Fl.toF64 (Fl.convert z : FV .f64)) = false
    rw [Binary64Rounding.toF64_signbit,
      RationalRounding.convert_sign .f32 .f64 z (UnitValue.finite_not_nan z hz), hsz]
  have hsa : Float.F64.signbit a = false := hs x hx hxs
  have hsb : Float.F64.signbit b = false := hs y hy hys
  let n := (Float.F64.toRat a).1 * (Float.F64.toRat b).1
  let d := (Float.F64.toRat a).2 * (Float.F64.toRat b).2
  have hd : 0 < d := Nat.mul_pos (Binary64Zeros.finite_denominator a ha)
    (Binary64Zeros.finite_denominator b hb)
  have hn : 0 ≤ n := Int.mul_nonneg (FloatOperations.raw_nonnegative_numerator a ha hsa)
    (FloatOperations.raw_nonnegative_numerator b hb hsb)
  have hp : Float.F64.mul a b = Float.F64.roundRat n d false := by
    simp only [Float.F64.mul, Binary64Zeros.finite_not_nan a ha, Binary64Zeros.finite_not_nan b hb,
      Binary64Zeros.finite_not_inf a ha, Binary64Zeros.finite_not_inf b hb, hsa, hsb,
      bne_self_eq_false, Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false]
    rfl
  have hc := Binary64Rounding.roundRat_class n d false hd
  have hs' : Float.F64.signbit (Float.F64.roundRat n d false) = false := by
    rw [hc.2]
    split <;> simp [show ¬ n < 0 by omega]
  let v := Fl.ofF64 (Float.F64.mul a b)
  have hv : v.isnan = false := by
    change (Fl.ofF64 (Float.F64.mul a b)).isnan = false
    rw [Binary64Rounding.ofF64_isnan, hp, hc.1]
  have hvs : v.signbit = false := by
    change (Fl.ofF64 (Float.F64.mul a b)).signbit = false
    rw [Binary64Rounding.ofF64_signbit, hp, hs']
  change (Fl.convert v : FV .f32).isnan = false ∧ (Fl.convert v : FV .f32).signbit = false
  exact ⟨(RationalRounding.convert_class .f64 .f32 v hv).1,
    (RationalRounding.convert_class .f64 .f32 v hv).2.trans hvs⟩

theorem Box32.nonnegative (lo hi : Int) (x : FV .f32)
    (h : Box32 lo hi x) (hl : 0 < lo) : x.signbit = false := by
  cases hs : x.signbit
  · rfl
  · have hn := (finite_numerator_sign x h.1).2 hs
    have hd : (0 : Int) < (x.toRat.2 : Int) :=
      Int.natCast_pos.mpr (finite_denominator_positive x h.1)
    have hp := Int.mul_pos hl hd
    have hb := h.2.1
    omega

theorem ratios_round_equal {f : Fmt} {n m : Int} {d e : Nat} (s : Bool)
    (hd : 0 < d) (he : 0 < e) (h : n * (e : Int) = m * (d : Int)) :
    (Fl.roundRat n d s : Fl f) = Fl.roundRat m e s := by
  rw [← roundRat_common_factor n d e s hd he, h, Nat.mul_comm,
    roundRat_common_factor m e d s he hd]

private theorem ratios_exponent_equal {a b d e : Nat} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (he : 0 < e) (h : a * e = b * d) :
    Fl.floorLog2Rat a d = Fl.floorLog2Rat b e := by
  rw [← floorLog2Rat_common_factor a d e ha hd he, h, Nat.mul_comm d e,
    floorLog2Rat_common_factor b e d hb he hd]

private theorem dyadic_num (s : Bool) (m : Nat) (k : Int) :
    (dyadicPair s m k).1 = signedMantissa s m * (2^k.toNat : Nat) := by
  unfold dyadicPair
  split
  · rfl
  · rename_i hk
    simp [show k.toNat = 0 by omega]

private theorem dyadic_product (s t : Bool) (a b : Nat) (k l : Int) :
    let u := dyadicPair s a k
    let v := dyadicPair t b l
    let w := dyadicPair (s != t) (a*b) (k+l)
    (u.1*v.1)*(w.2 : Int) = w.1*((u.2*v.2 : Nat) : Int) := by
  dsimp only
  rw [dyadic_num, dyadic_num, dyadic_num,
    (dyadicPair_parts s a k).2, (dyadicPair_parts t b l).2,
    (dyadicPair_parts (s != t) (a*b) (k+l)).2]
  have h := Int.toNat_sub_toNat_neg k
  have h' := Int.toNat_sub_toNat_neg l
  have h'' := Int.toNat_sub_toNat_neg (k+l)
  have he : k.toNat + l.toNat + (-(k+l)).toNat =
      (k+l).toNat + (-k).toNat + (-l).toNat := by omega
  have hp : (2^k.toNat)*(2^l.toNat)*(2^(-(k+l)).toNat) =
      (2^(k+l).toNat)*(2^(-k).toNat)*(2^(-l).toNat) := by
    simp only [← Nat.pow_add, he]
  have hsign : signedMantissa s a * signedMantissa t b =
      signedMantissa (s != t) (a*b) := by
    cases s <;> cases t <;> simp [signedMantissa, Int.natCast_mul, Int.mul_neg, Int.neg_mul]
  calc
    _ = (signedMantissa s a * signedMantissa t b) *
        (((2^k.toNat)*(2^l.toNat)*(2^(-(k+l)).toNat) : Nat) : Int) := by
        simp only [Int.natCast_mul]; ac_rfl
    _ = _ := by rw [hp, hsign]; simp only [Int.natCast_mul, Int.mul_assoc]

private theorem cross_mul_rat (a b u v : Int × Nat)
    (ha : a.1 * (u.2 : Int) = u.1 * (a.2 : Int))
    (hb : b.1 * (v.2 : Int) = v.1 * (b.2 : Int)) :
    (a.1*b.1) * ((u.2*v.2 : Nat) : Int) =
      (u.1*v.1) * ((a.2*b.2 : Nat) : Int) := by
  simp only [Int.natCast_mul]
  calc
    _ = (a.1 * (u.2 : Int))*(b.1 * (v.2 : Int)) := by ac_rfl
    _ = _ := by rw [ha, hb]; ac_rfl

private theorem cross_rat_trans (a b c : Int × Nat) (hd : 0 < b.2)
    (hab : a.1*(b.2 : Int) = b.1*(a.2 : Int))
    (hbc : b.1*(c.2 : Int) = c.1*(b.2 : Int)) :
    a.1*(c.2 : Int) = c.1*(a.2 : Int) := by
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr hd))
  calc
    _ = (a.1*(b.2 : Int))*(c.2 : Int) := by ac_rfl
    _ = (b.1*(c.2 : Int))*(a.2 : Int) := by rw [hab]; ac_rfl
    _ = _ := by rw [hbc]; ac_rfl

/-- Binary32 multiplication widens the two operands, takes an exact binary64
product, then rounds once to binary32. -/
theorem mul32_eq_roundRat (x y : FV .f32) (hx : x.isfinite = true) (hy : y.isfinite = true) :
    FP.mul x y = Fl.roundRat (x.toRat.1*y.toRat.1) (x.toRat.2*y.toRat.2)
      (x.signbit != y.signbit) := by
  let a := FP.toD x
  let b := FP.toD y
  let s := x.signbit != y.signbit
  let p := ((Float.F64.toRat a).1 * (Float.F64.toRat b).1,
    (Float.F64.toRat a).2 * (Float.F64.toRat b).2)
  let q := (x.toRat.1*y.toRat.1, x.toRat.2*y.toRat.2)
  let m := decodedSignificand x * decodedSignificand y
  let k := decodedScale x + decodedScale y
  let w := dyadicPair s m k
  have hA := widen32_exact x hx
  have hB := widen32_exact y hy
  have ha : a.isfinite = true := hA.1
  have hb : b.isfinite = true := hB.1
  have hq : 0 < q.2 := Nat.mul_pos (finite_denominator_positive x hx)
    (finite_denominator_positive y hy)
  have hp : 0 < p.2 := Nat.mul_pos (Binary64Zeros.finite_denominator a ha)
    (Binary64Zeros.finite_denominator b hb)
  have hpq : p.1*(q.2 : Int) = q.1*(p.2 : Int) :=
    cross_mul_rat _ _ _ _ hA.2 hB.2
  have hqw : q.1*(w.2 : Int) = w.1*(q.2 : Int) := by
    change (x.toRat.1*y.toRat.1)*(w.2 : Int) = w.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
    rw [toRat_dyadic x hx, toRat_dyadic y hy]
    exact dyadic_product _ _ _ _ _ _
  have hpw := cross_rat_trans p q w hq hpq hqw
  have hw : 0 < w.2 := by
    change 0 < (dyadicPair s m k).2
    rw [(dyadicPair_parts _ _ _).2]
    exact Nat.pow_pos (by decide)
  have hkx := decodedScale_bounds .f32 x hx
  have hky := decodedScale_bounds .f32 y hy
  change -149 ≤ decodedScale x ∧ decodedScale x + 127 + 23 < 255 at hkx
  change -149 ≤ decodedScale y ∧ decodedScale y + 127 + 23 < 255 at hky
  have hm : m < 2^53 := by
    have hmx : decodedSignificand x < 2^24 := (decodedSignificand_bounds x).1
    have hmy : decodedSignificand y < 2^24 := (decodedSignificand_bounds y).1
    have h := Nat.mul_le_mul (Nat.le_of_lt hmx) (Nat.le_of_lt hmy)
    change m ≤ 2^24 * 2^24 at h
    omega
  have hwround := round_dyadic_exact .f64 s m k hm
    (by change -1074 ≤ k; dsimp only [k]; omega)
    (by change k + 52 + 1 < 1024; dsimp only [k]; omega)
  have rawSign (z : FV .f32) (hf : z.isfinite = true) : (FP.toD z).signbit = z.signbit := by
    change (Fl.toF64 (Fl.convert z : FV .f64)).signbit = _
    rw [Binary64Rounding.toF64_signbit,
      RationalRounding.convert_sign .f32 .f64 z (UnitValue.finite_not_nan z hf)]
  have hsa : a.signbit = x.signbit := rawSign x hx
  have hsb : b.signbit = y.signbit := rawSign y hy
  have hraw : Float.F64.mul a b = Float.F64.roundRat p.1 p.2 s := by
    simp only [Float.F64.mul, Binary64Zeros.finite_not_nan a ha,
      Binary64Zeros.finite_not_nan b hb, Binary64Zeros.finite_not_inf a ha,
      Binary64Zeros.finite_not_inf b hb, Bool.false_and, Bool.and_false, Bool.false_or,
      Bool.false_eq_true, ite_false, hsa, hsb]
    rfl
  have hround : Fl.ofF64 (Float.F64.roundRat p.1 p.2 s) = Fl.roundRat p.1 p.2 s := by
    by_cases hzero : p.1 = 0
    · have hd0 : p.2 ≠ 0 := Nat.ne_of_gt hp
      simp only [Float.F64.roundRat, Fl.roundRat, beq_iff_eq, hd0, hzero, ite_false,
        ite_true, Binary64Rounding.ofF64_zero]
      rfl
    · have hwne : w.1 ≠ 0 := by
        intro hw0
        have hwpos : (w.2 : Int) ≠ 0 := by omega
        have h := hpw
        rw [hw0, Int.zero_mul] at h
        exact hzero ((Int.mul_eq_zero.mp h).resolve_right hwpos)
      have hwparts := dyadicPair_parts s m k
      change w.1.natAbs = _ ∧ w.2 = _ at hwparts
      have hm0 : 2^0 ≤ m := by
        have hpos : 0 < w.1.natAbs := by omega
        by_cases hs : m = 0
        · rw [hwparts.1, hs, Nat.zero_mul] at hpos
          omega
        · simp; omega
      have heq := congrArg Int.natAbs hpw
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at heq
      apply FloatOperations.ofF64_roundRat_above_underflow _ _ _ hp hzero
      change -1075 ≤ Fl.floorLog2Rat p.1.natAbs p.2
      rw [ratios_exponent_equal (by omega) (by omega) hp hw heq,
        hwparts.1, hwparts.2]
      have hl := dyadic_exponent_ge m 0 k hm0
      have hkmin : -298 ≤ k := by dsimp only [k]; omega
      omega
  let u := Fl.ofF64 (Float.F64.mul a b)
  have hu : u = Fl.roundRat w.1 w.2 s := by
    change Fl.ofF64 (Float.F64.mul a b) = _
    rw [hraw, hround, ratios_round_equal s hp hw hpw]
  have huf : u.isfinite = true := hu ▸ hwround.1
  have hud := finite_denominator_positive u huf
  have hnum : u.toRat.1 * (w.2 : Int) = w.1 * (u.toRat.2 : Int) := hu ▸ hwround.2
  have huq := cross_rat_trans u.toRat w q hw hnum hqw.symm
  have hus : u.signbit = s := by
    rw [hu]
    change (Fl.roundRat w.1 w.2 s : FV .f64).signbit = s
    rw [RationalRounding.roundRat_sign .f64 w.1 w.2 s hw, dyadic_num]
    have hp : (0 : Int) < (2^k.toNat : Nat) := Int.natCast_pos.mpr (Nat.pow_pos (by decide))
    have hnon : 0 ≤ (m : Int) * (2^k.toNat : Nat) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.le_of_lt hp)
    cases hs : s
    · simp only [signedMantissa, Bool.false_eq_true, ite_false]
      split
      · rfl
      · exact decide_eq_false (Int.not_lt.mpr hnon)
    · rw [show signedMantissa true m * (2^k.toNat : Nat) = -((m : Int) * (2^k.toNat : Nat)) by
        simp only [signedMantissa, ite_true, Int.neg_mul]]
      split
      · rfl
      · exact decide_eq_true (by omega)
  have hun := UnitValue.finite_not_nan u huf
  have hui : u.isinf = false := by
    have hne : u.expField ≠ double.emax := by simpa only [Fl.isfinite, bne_iff_ne] using huf
    simp [Fl.isinf, hne]
  change (Fl.convert u : FV .f32) = Fl.roundRat q.1 q.2 s
  simp only [Fl.convert, beq_iff_eq, hun, hui, Bool.false_eq_true, ite_false, hus]
  exact ratios_round_equal s hud hq huq

/-- Integer reduction of a finite binary32 argument with magnitude at most 160.
The returned integer is exactly representable and within half a unit. -/
theorem roundI32_integer (x : FV .f32) (hf : x.isfinite = true)
    (hbound : x.toRat.1.natAbs ≤ 160*x.toRat.2) :
    ∃ j : Int, j.natAbs ≤ 160 ∧
      (FP.roundI x).isfinite = true ∧
      (FP.roundI x).toRat.1 = j*((FP.roundI x).toRat.2 : Int) ∧
      2*(j*(x.toRat.2 : Int)-x.toRat.1) ≤ x.toRat.2 ∧
      2*(x.toRat.1-j*(x.toRat.2 : Int)) ≤ x.toRat.2 := by
  let a := FP.toD x
  let n := (Float.F64.toRat a).1
  let d := (Float.F64.toRat a).2
  let q := Fl.roundQuotient n.natAbs d
  let j := signedMantissa a.signbit q
  let u : FV .f64 := Fl.ofF64 a
  have h := widen32_exact x hf
  have ha : a.isfinite = true := h.1
  have heq : n*(x.toRat.2 : Int) = x.toRat.1*(d : Int) := h.2
  have hDx := finite_denominator_positive x hf
  have hd := Binary64Zeros.finite_denominator a ha
  have hprod := congrArg Int.natAbs heq
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hprod
  have hab : n.natAbs ≤ d*160 := by
    apply Nat.le_of_mul_le_mul_right _ hDx
    rw [hprod, Nat.mul_right_comm]
    simpa only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using Nat.mul_le_mul_right d hbound
  have hjv : j.natAbs = q := by
    change (signedMantissa a.signbit q).natAbs = q
    cases a.signbit <;> simp [signedMantissa]
  have hj : j.natAbs ≤ 160 := by
    rw [hjv]
    exact roundQuotient_le_of_le n.natAbs d 160 hd hab
  have hu : u.isfinite = true := (Binary64Rounding.ofF64_isfinite a).trans ha
  have hs : u.signbit = a.signbit := Binary64Rounding.ofF64_signbit a
  have hn : u.toRat.1 = n := congrArg Prod.fst (UnitValue.ofF64_toRat a)
  have hsign : signedMantissa a.signbit n.natAbs = n := by
    have hg := finite_numerator_sign u hu
    rw [hs, hn] at hg
    cases hs' : a.signbit
    · simpa only [signedMantissa, Bool.false_eq_true, ite_false] using
        Int.ofNat_natAbs_of_nonneg (hg.1 hs')
    · simp only [signedMantissa, ite_true, Int.ofNat_natAbs_of_nonpos (hg.2 hs'), Int.neg_neg]
  have hhalf := signed_half_error a.signbit n.natAbs d q
    (RationalRounding.roundQuotient_half_error n.natAbs d hd)
  rw [hsign] at hhalf
  change 2*(j*(d : Int)-n) ≤ d ∧ 2*(n-j*(d : Int)) ≤ d at hhalf
  have htransfer (v w : Int) (ha : v ≤ d)
      (hw : v*(x.toRat.2 : Int) = w*(d : Int)) : w ≤ (x.toRat.2 : Int) := by
    have hb := Int.mul_le_mul_of_nonneg_right ha (Int.natCast_nonneg x.toRat.2)
    rw [hw, Int.mul_comm (d : Int)] at hb
    exact Int.le_of_mul_le_mul_right hb (Int.natCast_pos.mpr hd)
  have hL : 2*(j*(x.toRat.2 : Int)-x.toRat.1) ≤ x.toRat.2 := by
    apply htransfer (2*(j*(d : Int)-n)) _ hhalf.1
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc, ← Int.mul_right_comm n, heq]
    ac_rfl
  have hU : 2*(x.toRat.1-j*(x.toRat.2 : Int)) ≤ x.toRat.2 := by
    apply htransfer (2*(n-j*(d : Int))) _ hhalf.2
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc]
    calc
      _ = 2*(n*(x.toRat.2 : Int)) - 2*(j*((x.toRat.2 : Int)*(d : Int))) := by ac_rfl
      _ = _ := by rw [heq]
  have hr : Float.F64.round a .RoundNearest = Float.F64.roundRat j 1 a.signbit := by
    have hnan := Binary64Zeros.finite_not_nan a ha
    have hinf := Binary64Zeros.finite_not_inf a ha
    change (if a.isnan then _ else if a.isinf then a else _) = _
    simp only [hnan, hinf, Bool.false_eq_true, ite_false]
    have hq : (n.natAbs / d + if (2*(n.natAbs%d) > d ||
        (2*(n.natAbs%d) == d && n.natAbs/d%2 == 1)) then 1 else 0) = q := by
      by_cases hh : (2*(n.natAbs%d) > d ||
          (2*(n.natAbs%d) == d && n.natAbs/d%2 == 1)) = true <;>
        simp only [q, Fl.roundQuotient, hh, Bool.false_eq_true, ite_true, ite_false, Nat.add_zero]
    change (if (n.natAbs / d + if (2*(n.natAbs%d) > d ||
      (2*(n.natAbs%d) == d && n.natAbs/d%2 == 1)) then 1 else 0) == 0 then
      Float.F64.zero a.signbit else _) = _
    rw [hq]
    by_cases hzero : q = 0
    · have hj0 : j = 0 := by omega
      simp only [hzero, beq_self_eq_true, ite_true, hj0]
      rfl
    · have hj0 : j ≠ 0 := by omega
      simp only [beq_iff_eq, hzero, ite_false]
      change Float.F64.roundRat j 1 false = _
      simp only [Float.F64.roundRat, beq_iff_eq, hj0, ite_false]
  let v : FV .f64 := Fl.roundRat j 1 a.signbit
  have hbridge : Fl.ofF64 (Float.F64.roundRat j 1 a.signbit) = v := by
    by_cases hj0 : j = 0
    · change Fl.ofF64 (Float.F64.roundRat j 1 a.signbit) = Fl.roundRat j 1 a.signbit
      rw [hj0]
      change Fl.ofF64 (Float.F64.zero a.signbit) = Fl.zero a.signbit
      exact Binary64Rounding.ofF64_zero _
    · exact FloatOperations.ofF64_roundRat_above_underflow _ _ _ (by decide) hj0
        (Int.le_trans (by decide) (RationalOrder.floorLog2Rat_nonnegative _ _ (by omega)))
  have hv := IntegerRounding.roundRat_integer .f64 j a.signbit
    (Nat.le_trans hj (by decide))
  have hvn := UnitValue.finite_not_nan v hv.1
  have hvi : v.isinf = false := by
    have hne : v.expField ≠ FTy.f64.fmt.emax := by simpa only [Fl.isfinite, bne_iff_ne] using hv.1
    simp [Fl.isinf, hne]
  have hvd := finite_denominator_positive v hv.1
  have hc : FP.roundI x = (Fl.roundRat j 1 v.signbit : FV .f32) := by
    change (Fl.convert (Fl.ofF64 (Float.F64.round a .RoundNearest)) : FV .f32) = _
    rw [hr, hbridge]
    have hfmt : FTy.f32.fmt ≠ double := by decide
    change (if FTy.f32.fmt == double then Fl.ofBits v.toBits
      else if v.isnan then _ else if v.isinf then Fl.inf v.signbit
      else Fl.roundRat v.toRat.1 v.toRat.2 v.signbit) = _
    simp only [beq_iff_eq, hfmt, hvn, hvi, Bool.false_eq_true, ite_false]
    apply ratios_round_equal v.signbit hvd (by decide : 0 < (1 : Nat))
    simpa only [Int.natCast_one, Int.mul_one] using hv.2
  have h32 := IntegerRounding.roundRat_integer .f32 j v.signbit (Nat.le_trans hj (by decide))
  exact ⟨j, hj, hc ▸ h32.1, hc ▸ h32.2, hL, hU⟩

/-- Compose binary32 rounding with integer rounding while retaining an error
bound against the original exact rational. -/
theorem roundThenInt32 (n : Int) (d : Nat) (s : Bool)
    (hd : 0 < d) (hn : n.natAbs ≤ d*152) :
    let r : FV .f32 := FP.roundI (Fl.roundRat n d s)
    ∃ j : Int, j.natAbs ≤ 160 ∧ r.isfinite = true ∧
      r.toRat.1 = j*(r.toRat.2 : Int) ∧
      -65537*(d : Int) ≤ 131072*(j*(d : Int)-n) ∧
      131072*(j*(d : Int)-n) ≤ 65537*(d : Int) := by
  let p : FV .f32 := Fl.roundRat n d s
  let D : Int := d
  let P : Int := p.toRat.2
  let a := p.toRat.1
  have hD : 0 < D := Int.natCast_pos.mpr hd
  have hcap : n.natAbs < d * 2^8 := by omega
  obtain ⟨hf, he⟩ := round_error_below_pow .f32 n d s 8 hd (by decide) hcap
  change p.isfinite = true at hf
  let err := a*D-n*P
  change 131072*err.natAbs ≤ d*p.toRat.2 at he
  have hP' := finite_denominator_positive p hf
  have hP : 0 < P := Int.natCast_pos.mpr hP'
  have heI : 131072*(err.natAbs : Int) ≤ D*P := by
    change ((131072*err.natAbs : Nat) : Int) ≤ ((d*p.toRat.2 : Nat) : Int)
    exact Int.ofNat_le.mpr he
  have heU := Int.mul_le_mul_of_nonneg_left (show err ≤ (err.natAbs : Int) by omega)
    (by decide : 0 ≤ (131072 : Int))
  have heL := Int.mul_le_mul_of_nonneg_left (show -((err.natAbs : Nat) : Int) ≤ err by omega)
    (by decide : 0 ≤ (131072 : Int))
  rw [Int.mul_neg] at heL
  have errL : -D*P ≤ 131072*(a*D-n*P) := by rw [Int.neg_mul]; omega
  have errU : 131072*(a*D-n*P) ≤ D*P := by omega
  have hDP : 0 ≤ D*P := Int.mul_nonneg (Int.le_of_lt hD) (Int.le_of_lt hP)
  have hnp := Int.mul_le_mul_of_nonneg_right (show n ≤ 152*D by omega) (Int.le_of_lt hP)
  have hnn := Int.mul_le_mul_of_nonneg_right (show -152*D ≤ n by omega) (Int.le_of_lt hP)
  rw [Int.mul_assoc] at hnp hnn
  have hap : (a ≤ 160*P) := by
    have h : a*D ≤ (160*P)*D := by
      rw [Int.mul_right_comm 160 P D, Int.mul_assoc]
      omega
    exact Int.le_of_mul_le_mul_right h hD
  have han : -160*P ≤ a := by
    have h : (-160*P)*D ≤ a*D := by
      rw [Int.mul_right_comm (-160) P D, Int.mul_assoc]
      omega
    exact Int.le_of_mul_le_mul_right h hD
  obtain ⟨j, hj, hrf, hra, hrlo, hrhi⟩ := roundI32_integer p hf (by change a.natAbs ≤ _; omega)
  refine ⟨j, hj, hrf, hra, ?_⟩
  change 2*(j*P-a) ≤ P at hrlo
  change 2*(a-j*P) ≤ P at hrhi
  have hlo := Int.mul_le_mul_of_nonneg_right hrlo (Int.le_of_lt hD)
  have hhi := Int.mul_le_mul_of_nonneg_right hrhi (Int.le_of_lt hD)
  simp only [Int.mul_assoc, Int.sub_mul, Int.mul_right_comm j P D] at hlo hhi
  rw [Int.mul_comm P D] at hlo hhi
  have heq : 131072*(j*D-n)*P =
      131072*(j*(D*P) - n*P) := by simp only [Int.mul_assoc, Int.sub_mul]
  constructor
  · change -65537*D ≤ 131072*(j*D-n)
    apply Int.le_of_mul_le_mul_right _ hP
    rw [heq, Int.mul_assoc (-65537)]
    omega
  · change 131072*(j*D-n) ≤ 65537*D
    apply Int.le_of_mul_le_mul_right _ hP
    rw [heq, Int.mul_assoc 65537]
    omega

private def fusedRat (a b c : Int × Nat) : Int × Nat :=
  (a.1*b.1*(c.2 : Int) + c.1*((a.2*b.2 : Nat) : Int), a.2*b.2*c.2)

private theorem fusedRat_congr (a b c x y z : Int × Nat)
    (ha : a.1*(x.2 : Int) = x.1*(a.2 : Int))
    (hb : b.1*(y.2 : Int) = y.1*(b.2 : Int))
    (hc : c.1*(z.2 : Int) = z.1*(c.2 : Int)) :
    (fusedRat a b c).1*((fusedRat x y z).2 : Int) =
      (fusedRat x y z).1*((fusedRat a b c).2 : Int) := by
  simp only [fusedRat, Int.natCast_mul, Int.add_mul]
  calc
    _ = ((a.1*(x.2 : Int))*(b.1*(y.2 : Int)))*((c.2 : Int)*(z.2 : Int)) +
        (c.1*(z.2 : Int))*(((a.2 : Int)*(b.2 : Int))*((x.2 : Int)*(y.2 : Int))) := by
          congr 1 <;> ac_rfl
    _ = _ := by rw [ha, hb, hc]; congr 1 <;> ac_rfl

/-- A finite Float32 fused operation rounds the exact rational sum. Only an
exact zero needs the zero sign chosen by the widening path. -/
theorem fma32_eq_roundRat (x y z : FV .f32) (hx : x.isfinite = true)
    (hy : y.isfinite = true) (hz : z.isfinite = true) :
    ∃ s : Bool, FP.fma x y z = Fl.roundRat
      (x.toRat.1*y.toRat.1*(z.toRat.2 : Int) + z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int))
      (x.toRat.2*y.toRat.2*z.toRat.2) s := by
  let q := fusedRat x.toRat y.toRat z.toRat
  have hfmt : FTy.f32 ≠ .f64 := by decide
  have hd : 0 < q.2 := Nat.mul_pos (Nat.mul_pos (finite_denominator_positive x hx)
    (finite_denominator_positive y hy)) (finite_denominator_positive z hz)
  by_cases hn : q.1 = 0
  · let a := FP.toD x
    let b := FP.toD y
    let c := FP.toD z
    let p := fusedRat a.toRat b.toRat c.toRat
    have ha := widen32_exact x hx
    have hb := widen32_exact y hy
    have hc := widen32_exact z hz
    have hqa : p.1*(q.2 : Int) = q.1*(p.2 : Int) :=
      fusedRat_congr _ _ _ _ _ _ ha.2 hb.2 hc.2
    have hq0 : (q.2 : Int) ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr hd)
    have hp : p.1 = 0 := by
      rw [hn, Int.zero_mul] at hqa
      exact (Int.mul_eq_zero.mp hqa).resolve_right hq0
    have hpd : p.2 ≠ 0 := Nat.ne_of_gt (Nat.mul_pos
      (Nat.mul_pos (Binary64Zeros.finite_denominator a ha.1) (Binary64Zeros.finite_denominator b hb.1))
      (Binary64Zeros.finite_denominator c hc.1))
    let s := (a.signbit != b.signbit) && c.signbit
    have hv : Float.F64.fma a b c = Float.F64.zero s := by
      simp only [Float.F64.fma, Binary64Zeros.finite_not_nan a ha.1,
        Binary64Zeros.finite_not_nan b hb.1, Binary64Zeros.finite_not_nan c hc.1,
        Binary64Zeros.finite_not_inf a ha.1, Binary64Zeros.finite_not_inf b hb.1,
        Binary64Zeros.finite_not_inf c hc.1, Bool.false_and, Bool.and_false, Bool.false_or,
        Bool.false_eq_true, ite_false]
      change Float.F64.roundRat p.1 p.2 s = _
      simp only [Float.F64.roundRat, beq_iff_eq, hpd, hn, hp, ite_false, ite_true]
    refine ⟨s, ?_⟩
    change FP.fma x y z = Fl.roundRat q.1 q.2 s
    unfold FP.fma
    change (if FTy.f32 = .f64 then FP.ofD (Float.F64.fma a b c)
      else if x.isfinite && y.isfinite && z.isfinite then
        if q.1 == 0 then FP.ofD (Float.F64.fma a b c) else Fl.roundRat q.1 q.2 false
      else FP.ofD (Float.F64.fma a b c)) = _
    simp only [hfmt, ite_false, hx, hy, hz, Bool.true_and, ite_true, hn,
      beq_self_eq_true, hv]
    have hd0 := Nat.ne_of_gt hd
    simp only [Fl.roundRat, beq_iff_eq, hd0, ite_false, ite_true]
    cases s <;> decide
  · refine ⟨false, ?_⟩
    change FP.fma x y z = Fl.roundRat q.1 q.2 false
    unfold FP.fma
    change (if FTy.f32 = .f64 then _
      else if x.isfinite && y.isfinite && z.isfinite then
        if q.1 == 0 then _ else Fl.roundRat q.1 q.2 false
      else _) = _
    simp only [hfmt, ite_false, hx, hy, hz, Bool.true_and, ite_true, beq_iff_eq, hn]

/-- Magnitude-word order for finite IEEE values is their exact rational
magnitude order, after clearing the two denominators. -/
theorem magnitude_rat_le (T : JuliaLean.base.float.FTy)
    (x y : JuliaLean.base.float.FV T) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (h : x.magnitude ≤ y.magnitude) :
    x.toRat.1.natAbs*y.toRat.2 ≤ y.toRat.1.natAbs*x.toRat.2 := by
  let a := JuliaLean.base.float.abs_float x
  let b := JuliaLean.base.float.abs_float y
  have hb (z : JuliaLean.base.float.FV T) (hf : z.isfinite = true) :
      (JuliaLean.base.float.abs_float z).toBits = z.magnitude := by
    rw [RemainderSigned.abs_source T z hf]
    apply Nat.mod_eq_of_lt
    have hp := Nat.mod_lt z.toBits (Nat.two_pow_pos (T.fmt.eb+T.fmt.sb))
    cases T <;>
      simp only [JuliaLean.base.float.FTy.fmt, Fl.magnitude, Fmt.width, half, single, double] at hp ⊢ <;>
      omega
  have hu := RemainderLoop.dyadicUnits_le a b (RemainderSigned.abs_fields T x hx).2.2
    (RemainderSigned.abs_fields T y hy).2.2 (by
      change (JuliaLean.base.float.abs_float x).toBits ≤ (JuliaLean.base.float.abs_float y).toBits
      rwa [hb x hx, hb y hy])
  rw [RemainderSigned.abs_units T x hx, RemainderSigned.abs_units T y hy] at hu
  let s := 2^(T.fmt.bias+T.fmt.sb-1)
  have hs : 0 < s := Nat.two_pow_pos _
  have hv (z : JuliaLean.base.float.FV T) (hf : z.isfinite = true) :
      z.toRat.1.natAbs*s = RemainderLoop.dyadicUnits z*z.toRat.2 := by
    have hq := congrArg Int.natAbs (RemainderSigned.signed_units_value T z hf)
    cases hs' : z.signbit <;>
      simpa only [Int.natAbs_mul, Int.natAbs_natCast, signedMantissa, hs',
        ite_true, ite_false, Bool.false_eq_true, Int.natAbs_neg] using hq
  have huv := Nat.mul_le_mul_right (x.toRat.2*y.toRat.2) hu
  apply Nat.le_of_mul_le_mul_right _ hs
  calc
    _ = (x.toRat.1.natAbs*s)*y.toRat.2 := by ac_rfl
    _ = RemainderLoop.dyadicUnits x*(x.toRat.2*y.toRat.2) := by rw [hv x hx, Nat.mul_assoc]
    _ ≤ _ := huv
    _ = (y.toRat.1.natAbs*s)*x.toRat.2 := by rw [hv y hy]; ac_rfl
    _ = _ := by ac_rfl

end JuliaLean.Proofs.base.special.exp.RoundBound
