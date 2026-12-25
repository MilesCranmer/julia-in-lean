import JuliaLean.Proofs.base.complex.square_root
import JuliaLean.Proofs.base.complex.counterexamples

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex

open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.Registry JuliaLean.base.complex

/-- Trigonometric, hyperbolic, inverse-trigonometric, inverse-hyperbolic, `cis`, and `cispi` laws on `ComplexF64` (using `f64Ops tr`, `sqrt_ComplexF64_tr tr`, and `inv_Complex_F64` from `JuliaLean.base.complex`):
1. For all `theta, zr, zi : F64` and `tr : F64Transcendentals` with odd `sin`/`sinpi` and even `cos`/`cospi`:
   - `cis_Real(-theta) = conj(cis_Real(theta))` and `cispi_Real(-theta) = conj(cispi_Real(theta))`
   - `(cis_Complex(-zr + zi*im)).re = (cis_Complex(zr + zi*im)).re` and `(cispi_Complex(-zr + zi*im)).re = (cispi_Complex(zr + zi*im)).re`
   - On the real axis `⟨theta, +0.0⟩` (when `exp(-0.0) = 1.0`), `cis_Complex` and `cispi_Complex` have modulus squared `abs2 = cos^2 + sin^2`.
2. For all `zr, zi : F64`:
   - `sinh(zr + zi*im) = -i * sin(zi + zr*im)` and `cosh(zr + zi*im) = cos(zi - zr*im)`
   - On the imaginary axis `⟨±0.0, zi⟩` (non-NaN `zi`), `sin(±0.0 + zi*im) = ±0.0 + sinh(zi)*im` (`sin(-z) = -sin(z)`, `sin(conj z) = conj(sin z)`) and `cos(±0.0 + zi*im) = cosh(zi) - flipsign(±0.0, zi)*im` (`cos(-z) = cos(z)`, `cos(conj z) = conj(cos z)`), and on the real axis `⟨zr, ±0.0⟩` (non-NaN `zr`), `sinh(zr ± 0.0im) = sinh(zr) ± 0.0im` and `cosh(zr ± 0.0im) = cosh(zr) - flipsign(±0.0, -zr)*im`
   - On the general finite branch (`zr != 0 && isfinite(zr)`), `(sin(conj z)).re = (sin z).re`, `(cos(conj z)).re = (cos z).re`, and `(cosh(conj z)).re = (cosh z).re`
   - On the C99 Annex G infinite classes `⟨±Inf, ±0.0⟩` and `⟨±Inf, ±Inf⟩`, `sin` and `cos` return their exact IEEE 754 limits.
3. In `tanh_Complex` and `tan_Complex`:
   - Across all non-NaN inputs, the projected real component of `tanh` and imaginary component of `tan` obey the stated reflection symmetries, including matching exceptions.
   - The claimed unconditional signed-zero return in the overflow branch is refuted when scalar sine of the doubled phase throws.
4. In `asin_Complex`, `asinh_Complex`, `acos_Complex`, `acosh_Complex`, `atanh_Complex`, and `atan_Complex` (instantiated with the real `sqrt_ComplexF64_tr tr` and `inv_Complex_F64`):
   - Along the entire imaginary axis `⟨±0.0, zi⟩` (for non-infinite `zi`), `(asin(±0.0 + zi*im)).re = ±0.0`, and along the entire real axis `⟨zr, ±0.0⟩` (for non-infinite `zr`), `(asinh(zr ± 0.0im)).im = ±0.0`
   - Along the infinite lines `⟨±Inf, zi⟩` (finite `zi`) and `⟨±Inf, ±Inf⟩`, `asin` and `asinh` return `±pi/2` and `±pi/4`
   - `acos` and `acosh` satisfy all C99 Annex G special-value rules on `⟨±0.0, ±0.0⟩`, `⟨+Inf, +0.0⟩`, `⟨-Inf, -0.0⟩`, and `NaN`/`Inf` combinations
   - `atanh` and `atan` preserve the exact signed zero `±0.0` along the entire imaginary axis `|y| <= θ` (for `atanh`) and real axis `|x| <= θ` (for `atan`), take `⟨±Inf, ±0.0⟩` / `⟨±0.0, ±Inf⟩` at the poles `(±1.0, ±0.0)` and `(±0.0, ±1.0)`, and in the overflow regime `|x| > θ || |y| > θ` call `inv_Complex_F64` for `re` with `im = copysign(pi/2, y)`. -/
def TrigHyperbolicIdentities : Prop :=
  ∀ (tr : F64Transcendentals),
    (∀ x : F64, F64.isnan x = false →
      tr.sincos (F64.neg x) = (F64.neg (tr.sincos x).1, (tr.sincos x).2) ∧
      tr.sincospi (F64.neg x) = (F64.neg (tr.sincospi x).1, (tr.sincospi x).2) ∧
      tr.sinh (F64.neg x) = F64.neg (tr.sinh x) ∧
      tr.cosh (F64.neg x) = tr.cosh x ∧
      tr.tan (F64.neg x) = F64.neg (tr.tan x) ∧
      F64.isnan (tr.tan x) = false) →
    let o := f64Ops tr
    let sq := sqrt_ComplexF64_tr tr
    let θ := F64.div (tr.sqrt F64.floatmax) (F64.ofInt 4)
    F64.lt θ F64.one = false →
    (∀ s : Bool, F64.lt θ (F64.abs (F64.zero s)) = false) →
    (∀ (theta zr zi : F64), F64.isnan theta = false → F64.isnan zr = false →
      cis_Real o.sincosResult (F64.neg theta) = (cis_Real o.sincosResult theta).map (conj_Complex F64.neg) ∧
      cispi_Real o.sincospiResult (F64.neg theta) = (cispi_Real o.sincospiResult theta).map (conj_Complex F64.neg) ∧
      (cis_Complex F64.neg o.exp o.sincosResult F64.mul ⟨F64.neg zr, zi⟩).map Complex.re =
        (cis_Complex F64.neg o.exp o.sincosResult F64.mul ⟨zr, zi⟩).map Complex.re ∧
      (cispi_Complex Fl64.pi F64.mul F64.neg o.exp o.sincospiResult F64.mul ⟨F64.neg zr, zi⟩).map Complex.re =
        (cispi_Complex Fl64.pi F64.mul F64.neg o.exp o.sincospiResult F64.mul ⟨zr, zi⟩).map Complex.re) ∧
    (∀ (zr zi : F64),
      sinh_Complex o id ⟨zr, zi⟩ = ⟨(sin_Complex o id ⟨zi, zr⟩).im, (sin_Complex o id ⟨zi, zr⟩).re⟩ ∧
      cosh_Complex o F64.neg id ⟨zr, zi⟩ = cos_Complex o id ⟨zi, F64.neg zr⟩) ∧
    (∀ (s : Bool) (zi : F64), F64.isnan zi = false →
      let zr := F64.zero s
      sin_Complex o id ⟨zr, zi⟩ = ⟨zr, tr.sinh zi⟩ ∧
      sin_Complex o id (neg_Complex F64.neg ⟨zr, zi⟩) = neg_Complex F64.neg (sin_Complex o id ⟨zr, zi⟩) ∧
      sin_Complex o id (conj_Complex F64.neg ⟨zr, zi⟩) = conj_Complex F64.neg (sin_Complex o id ⟨zr, zi⟩) ∧
      cos_Complex o id ⟨zr, zi⟩ = ⟨tr.cosh zi, F64.neg (Fl64.flipsign zr zi)⟩ ∧
      cos_Complex o id (neg_Complex F64.neg ⟨zr, zi⟩) = cos_Complex o id ⟨zr, zi⟩ ∧
      cos_Complex o id (conj_Complex F64.neg ⟨zr, zi⟩) = conj_Complex F64.neg (cos_Complex o id ⟨zr, zi⟩) ∧
      sinh_Complex o id ⟨zi, zr⟩ = ⟨tr.sinh zi, zr⟩ ∧
      (cosh_Complex o F64.neg id ⟨zi, zr⟩).re = tr.cosh zi ∧
      F64.iszero (cosh_Complex o F64.neg id ⟨zi, zr⟩).im = true) ∧
    (∀ (zr zi : F64), F64.isnan zr = false → F64.isnan zi = false →
      (sin_Complex o id (conj_Complex F64.neg ⟨zr, zi⟩)).re = (sin_Complex o id ⟨zr, zi⟩).re ∧
      (cos_Complex o id (conj_Complex F64.neg ⟨zr, zi⟩)).re = (cos_Complex o id ⟨zr, zi⟩).re ∧
      (tanh_Complex o id (conj_Complex F64.neg ⟨zr, zi⟩)).map Complex.re =
        (tanh_Complex o id ⟨zr, zi⟩).map Complex.re ∧
      (tan_Complex o F64.neg id ⟨F64.neg zr, zi⟩).map Complex.im =
        (tan_Complex o F64.neg id ⟨zr, zi⟩).map Complex.im) ∧
    (∀ (zr zi : F64),
      F64.lt (o.asinh (o.prevfloat o.inf)) (F64.mul (F64.ofInt 4) (F64.abs zi)) = true →
      F64.isnan zi = false →
      ∃ w v, tanh_Complex o id ⟨zi, zr⟩ = .ok w ∧
        w.re = Fl64.copysign F64.one zi ∧ F64.iszero w.im = true ∧
        tan_Complex o F64.neg id ⟨zr, zi⟩ = .ok v ∧
        F64.iszero v.re = true ∧ v.im = Fl64.copysign F64.one zi) ∧
    (∀ (s : Bool) (zi : F64), F64.isinf zi = false →
      (asin_Complex o sq ⟨F64.zero s, zi⟩).re = F64.zero s ∧
      (asinh_Complex o sq ⟨zi, F64.zero s⟩).im = F64.zero s) ∧
    (∀ (sr si : Bool),
      let zr := F64.inf sr
      let zi := F64.inf si
      sin_Complex o id ⟨zr, F64.zero si⟩ = ⟨F64.nan, F64.zero si⟩ ∧
      sin_Complex o id ⟨zr, zi⟩ = ⟨F64.nan, zi⟩ ∧
      cos_Complex o id ⟨zr, F64.zero si⟩ = ⟨F64.nan, F64.zero (sr == si)⟩ ∧
      cos_Complex o id ⟨zr, zi⟩ = ⟨Fl64.inf, F64.nan⟩ ∧
      (asin_Complex o sq ⟨zr, zi⟩).im = zi ∧
      F64.signbit (asin_Complex o sq ⟨zr, zi⟩).re = sr ∧
      (asinh_Complex o sq ⟨zr, zi⟩).re = zr ∧
      (asinh_Complex o sq ⟨zr, zi⟩).im = Fl64.copysign (F64.div Fl64.pi (F64.ofInt 4)) zi ∧
      acos_Complex o id sq ⟨F64.zero sr, F64.zero si⟩ = ⟨F64.div Fl64.pi Fl64.two, F64.zero (!si)⟩ ∧
      acos_Complex o id sq ⟨Fl64.inf, Fl64.pzero⟩ = ⟨Fl64.pzero, Fl64.ninf⟩ ∧
      acos_Complex o id sq ⟨Fl64.ninf, Fl64.nzero⟩ = ⟨Fl64.pi, Fl64.inf⟩ ∧
      acosh_Complex o sq ⟨Fl64.ninf, Fl64.nzero⟩ = ⟨Fl64.inf, F64.neg Fl64.pi⟩ ∧
      acosh_Complex o sq ⟨F64.nan, zi⟩ = ⟨Fl64.inf, F64.nan⟩) ∧
    (∀ (s : Bool) (x y : F64),
      atanh_Complex o id inv_Complex_F64 ⟨F64.one, F64.zero s⟩ = ⟨Fl64.inf, F64.zero s⟩ ∧
      atanh_Complex o id inv_Complex_F64 ⟨F64.neg F64.one, F64.zero s⟩ = ⟨Fl64.ninf, F64.zero s⟩ ∧
      atan_Complex o F64.neg id inv_Complex_F64 ⟨F64.zero s, F64.one⟩ = ⟨F64.zero s, Fl64.inf⟩ ∧
      atan_Complex o F64.neg id inv_Complex_F64 ⟨F64.zero s, F64.neg F64.one⟩ = ⟨F64.zero s, Fl64.ninf⟩ ∧
      (F64.lt θ (F64.abs y) = false →
        (atanh_Complex o id inv_Complex_F64 ⟨F64.zero s, y⟩).re = F64.zero s ∧
        (atan_Complex o F64.neg id inv_Complex_F64 ⟨y, F64.zero s⟩).im = F64.zero s) ∧
      ((F64.lt θ (F64.abs x) || F64.lt θ (F64.abs y)) = true → F64.isnan y = false → F64.isinf y = false →
        atanh_Complex o id inv_Complex_F64 ⟨x, y⟩ =
          ⟨(inv_Complex_F64 ⟨x, y⟩).re, Fl64.copysign (F64.div Fl64.pi Fl64.two) y⟩)) ∧
    ((∀ v k, F64.isnan v = false →
        tr.ldexp (F64.neg v) k = F64.neg (tr.ldexp v k) ∧ F64.isnan (tr.ldexp v k) = false) →
     (∀ v, F64.isnan (tr.sqrt v) = false) →
     (∀ y x,
        tr.atan2 (F64.neg y) x = F64.neg (tr.atan2 y x) ∧ F64.isfinite (tr.atan2 y x) = true) →
     (∀ x, tr.asinh (F64.neg x) = F64.neg (tr.asinh x)) →
     ∀ (zr zi : F64), F64.isfinite zr = true → F64.isfinite zi = true →
      let z : ComplexF64 := ⟨zr, zi⟩
      let oneMinusZ : ComplexF64 := sub_Real_Complex F64.sub (fun _ y => y) F64.neg F64.one z
      let onePlusZ : ComplexF64 := add_Real_Complex F64.add (fun a b => (a, b)) F64.one z
      let zMinus1 : ComplexF64 := sub_Complex_Real F64.sub (fun a b => (a, b)) z F64.one
      let zPlus1 : ComplexF64 := add_Complex_Real F64.add (fun a b => (a, b)) z F64.one
      let iz : ComplexF64 := ⟨F64.neg zi, zr⟩
      let oneMinusIz : ComplexF64 := sub_Real_Complex F64.sub (fun _ y => y) F64.neg F64.one iz
      let onePlusIz : ComplexF64 := add_Real_Complex F64.add (fun a b => (a, b)) F64.one iz
      (F64.eq zr Fl64.pzero = false →
        asin_Complex o sq z =
          ⟨tr.atan2 zr (real_Complex (mul_Complex F64.mul F64.sub F64.add (sq oneMinusZ) (sq onePlusZ))),
           tr.asinh (Fl64.copysign (imag_Complex (mul_Complex F64.mul F64.sub F64.add (sq (conj_Complex F64.neg oneMinusZ)) (sq onePlusZ))) zi)⟩) ∧
      (F64.eq zi Fl64.pzero = false →
        asinh_Complex o sq z =
          ⟨tr.asinh (Fl64.copysign (imag_Complex (mul_Complex F64.mul F64.sub F64.add (sq (conj_Complex F64.neg oneMinusIz)) (sq onePlusIz))) zr),
           F64.neg (tr.atan2 (F64.neg zi) (real_Complex (mul_Complex F64.mul F64.sub F64.add (sq oneMinusIz) (sq onePlusIz))))⟩) ∧
      ((F64.eq zr zi && F64.eq zi Fl64.pzero) = false →
        acos_Complex o id sq z =
          ⟨F64.mul Fl64.two (tr.atan2 (real_Complex (sq oneMinusZ)) (real_Complex (sq onePlusZ))),
           tr.asinh (imag_Complex (mul_Complex F64.mul F64.sub F64.add (sq (conj_Complex F64.neg onePlusZ)) (sq oneMinusZ)))⟩) ∧
      acosh_Complex o sq z =
        ⟨tr.asinh (real_Complex (mul_Complex F64.mul F64.sub F64.add (sq (conj_Complex F64.neg zMinus1)) (sq zPlus1))),
         F64.mul Fl64.two (tr.atan2 (imag_Complex (sq zMinus1)) (real_Complex (sq zPlus1)))⟩ ∧
      (acos_Complex o id sq (conj_Complex F64.neg z)).re = (acos_Complex o id sq z).re ∧
      (acosh_Complex o sq (conj_Complex F64.neg z)).im = F64.neg (acosh_Complex o sq z).im ∧
      (F64.isnan (sq oneMinusZ).im = false → F64.isnan (sq onePlusZ).im = false →
        (asin_Complex o sq (conj_Complex F64.neg z)).re = (asin_Complex o sq z).re) ∧
      (F64.isnan (sq oneMinusIz).im = false → F64.isnan (sq onePlusIz).im = false →
        (asinh_Complex o sq ⟨F64.neg zr, zi⟩).im = (asinh_Complex o sq z).im) ∧
      (F64.isnan (sq (conj_Complex F64.neg zMinus1)).im = false → F64.isnan (sq zPlus1).im = false →
        acosh_Complex o sq (conj_Complex F64.neg z) = conj_Complex F64.neg (acosh_Complex o sq z)) ∧
      (let s1c := sq (conj_Complex F64.neg oneMinusZ)
       let s2 := sq onePlusZ
       F64.isfinite s1c.re = true → F64.isfinite s1c.im = true →
       F64.isfinite s2.re = true → F64.isfinite s2.im = true →
       F64.isfinite (F64.mul s1c.re s2.im) = true → F64.isfinite (F64.mul s1c.im s2.re) = true →
       F64.isnan (sq oneMinusZ).im = false →
        asin_Complex o sq (conj_Complex F64.neg z) = conj_Complex F64.neg (asin_Complex o sq z)) ∧
      (let s1c := sq (conj_Complex F64.neg oneMinusIz)
       let s2 := sq onePlusIz
       F64.isfinite s1c.re = true → F64.isfinite s1c.im = true →
       F64.isfinite s2.re = true → F64.isfinite s2.im = true →
       F64.isfinite (F64.mul s1c.re s2.im) = true → F64.isfinite (F64.mul s1c.im s2.re) = true →
       F64.isnan (sq oneMinusIz).im = false →
        asinh_Complex o sq ⟨F64.neg zr, zi⟩ = ⟨F64.neg (asinh_Complex o sq z).re, (asinh_Complex o sq z).im⟩))
private theorem ite_true_of_eq_true {α : Type} (b : Bool) (t e : α) (h : b = true) :
    (if b = true then t else e) = t := by subst h; rfl

private theorem ite_false_of_eq_false {α : Type} (b : Bool) (t e : α) (h : b = false) :
    (if b = true then t else e) = e := by subst h; rfl

@[simp] theorem flipsign_neg_left (x y : F64) :
    Fl64.flipsign (F64.neg x) y = F64.neg (Fl64.flipsign x y) := by
  unfold Fl64.flipsign
  by_cases h : F64.signbit y = true <;> simp [h]

@[simp] theorem flipsign_neg_right (x y : F64) :
    Fl64.flipsign x (F64.neg y) = F64.neg (Fl64.flipsign x y) := by
  unfold Fl64.flipsign; rw [signbit_neg]
  by_cases h : F64.signbit y = true <;> simp [h, neg_neg_f64]

@[simp] theorem iszero_flipsign_zero (s : Bool) (y : F64) :
    F64.iszero (Fl64.flipsign (F64.zero s) y) = true := by
  unfold Fl64.flipsign
  have hz : F64.iszero (F64.zero s) = true := by cases s <;> decide
  by_cases h : F64.signbit y = true <;> simp [h, iszero_neg, hz]

theorem sin_Complex_not_fin (o : FloatOps F64) (zr zi : F64)
    (h1 : o.eq zr o.zero = false) (h2 : o.isfinite zr = false)
    (h3 : (o.eq zi o.zero || o.isinf zi) = true) :
    sin_Complex o id ⟨zr, zi⟩ = ⟨o.nan, zi⟩ := by
  unfold sin_Complex real_Complex imag_Complex id
  dsimp only
  have hc2 : (!o.isfinite zr) = true := by simp [h2]
  rw [ite_false_of_eq_false _ _ _ h1, ite_true_of_eq_true _ _ _ hc2, ite_true_of_eq_true _ _ _ h3]

theorem cos_Complex_not_fin_zero (o : FloatOps F64) (zr zi : F64)
    (h1 : o.eq zr o.zero = false) (h2 : o.isfinite zr = false)
    (h3 : o.eq zi o.zero = true) (h4 : o.isnan zr = false) :
    cos_Complex o id ⟨zr, zi⟩ = ⟨o.nan, o.neg (o.flipsign zi zr)⟩ := by
  unfold cos_Complex real_Complex imag_Complex id
  dsimp only
  have hc2 : (!o.isfinite zr) = true := by simp [h2]
  rw [ite_false_of_eq_false _ _ _ h1, ite_true_of_eq_true _ _ _ hc2,
      ite_true_of_eq_true _ _ _ h3, ite_false_of_eq_false _ _ _ h4]

theorem cos_Complex_not_fin_inf (o : FloatOps F64) (zr zi : F64)
    (h1 : o.eq zr o.zero = false) (h2 : o.isfinite zr = false)
    (h3 : o.eq zi o.zero = false) (h4 : o.isinf zi = true) :
    cos_Complex o id ⟨zr, zi⟩ = ⟨o.inf, o.nan⟩ := by
  unfold cos_Complex real_Complex imag_Complex id
  dsimp only
  have hc2 : (!o.isfinite zr) = true := by simp [h2]
  rw [ite_false_of_eq_false _ _ _ h1, ite_true_of_eq_true _ _ _ hc2,
      ite_false_of_eq_false _ _ _ h3, ite_true_of_eq_true _ _ _ h4]

theorem asin_Complex_re_of_not_isinf (o : FloatOps F64) (sq : ComplexF64 → ComplexF64) (zr zi : F64)
    (h1 : o.isinf zr = false) (h2 : o.eq zr o.zero = true) :
    (asin_Complex o sq ⟨zr, zi⟩).re = zr := by
  unfold asin_Complex reim real_Complex imag_Complex
  dsimp only
  have hc1 : (o.isinf zr && o.isinf zi) = false := by simp [h1]
  have hc2 : (o.isnan zi && o.isinf zr) = false := by simp [h1]
  rw [ite_false_of_eq_false _ _ _ hc1, ite_false_of_eq_false _ _ _ hc2]
  dsimp only
  rw [ite_true_of_eq_true _ _ _ h2]

theorem asin_Complex_inf_inf (o : FloatOps F64) (sq : ComplexF64 → ComplexF64) (zr zi : F64)
    (h1 : o.isinf zr = true) (h2 : o.isinf zi = true) :
    asin_Complex o sq ⟨zr, zi⟩ = ⟨o.copysign (o.div o.pi (o.ofInt 4)) zr, zi⟩ := by
  unfold asin_Complex reim real_Complex imag_Complex
  dsimp only
  have hc1 : (o.isinf zr && o.isinf zi) = true := by simp [h1, h2]
  rw [ite_true_of_eq_true _ _ _ hc1]

theorem asinh_Complex_inf_inf (o : FloatOps F64) (sq : ComplexF64 → ComplexF64) (zr zi : F64)
    (h1 : o.isinf (o.neg zi) = true) (h2 : o.isinf zr = true) :
    asinh_Complex o sq ⟨zr, zi⟩ = ⟨zr, o.neg (o.copysign (o.div o.pi (o.ofInt 4)) (o.neg zi))⟩ := by
  unfold asinh_Complex real_Complex imag_Complex
  dsimp only
  rw [asin_Complex_inf_inf o sq (o.neg zi) zr h1 h2]

theorem acos_Complex_zero_zero (o : FloatOps F64) (sq : ComplexF64 → ComplexF64) (zr zi : F64)
    (h1 : o.isnan zr = false) (h2 : o.isnan zi = false)
    (h3 : o.eq zr zi = true) (h4 : o.eq zi o.zero = true) :
    acos_Complex o id sq ⟨zr, zi⟩ = ⟨o.div o.pi o.two, o.neg zi⟩ := by
  unfold acos_Complex reim real_Complex imag_Complex id
  dsimp only
  have hc3 : (o.eq zr zi && o.eq zi o.zero) = true := by simp [h3, h4]
  rw [ite_false_of_eq_false _ _ _ h1, ite_false_of_eq_false _ _ _ h2, ite_true_of_eq_true _ _ _ hc3]

theorem acos_Complex_inf_zero (o : FloatOps F64) (sq : ComplexF64 → ComplexF64) (zr zi : F64)
    (h1 : o.isnan zr = false) (h2 : o.isnan zi = false)
    (h3 : o.eq zr zi = false) (h4 : o.eq zr o.inf = true) (h5 : o.identical zi o.zero = true) :
    acos_Complex o id sq ⟨zr, zi⟩ = ⟨zi, o.neg zr⟩ := by
  unfold acos_Complex reim real_Complex imag_Complex id
  dsimp only
  have hc3 : (o.eq zr zi && o.eq zi o.zero) = false := by simp [h3]
  have hc4 : (o.eq zr o.inf && o.identical zi o.zero) = true := by simp [h4, h5]
  rw [ite_false_of_eq_false _ _ _ h1, ite_false_of_eq_false _ _ _ h2,
      ite_false_of_eq_false _ _ _ hc3, ite_true_of_eq_true _ _ _ hc4]

theorem acos_Complex_ninf_nzero (o : FloatOps F64) (sq : ComplexF64 → ComplexF64) (zr zi : F64)
    (h1 : o.isnan zr = false) (h2 : o.isnan zi = false)
    (h3 : o.eq zr zi = false) (h4 : o.eq zr o.inf = false)
    (h5 : o.eq zr o.ninf = true) (h6 : o.identical zi o.nzero = true) :
    acos_Complex o id sq ⟨zr, zi⟩ = ⟨o.pi, o.neg zr⟩ := by
  unfold acos_Complex reim real_Complex imag_Complex id
  dsimp only
  have hc3 : (o.eq zr zi && o.eq zi o.zero) = false := by simp [h3]
  have hc4 : (o.eq zr o.inf && o.identical zi o.zero) = false := by simp [h4]
  have hc5 : (o.eq zr o.ninf && o.identical zi o.nzero) = true := by simp [h5, h6]
  rw [ite_false_of_eq_false _ _ _ h1, ite_false_of_eq_false _ _ _ h2,
      ite_false_of_eq_false _ _ _ hc3, ite_false_of_eq_false _ _ _ hc4, ite_true_of_eq_true _ _ _ hc5]

theorem acosh_Complex_ninf_nzero (o : FloatOps F64) (sq : ComplexF64 → ComplexF64) (zr zi : F64)
    (h1 : o.isnan zr = false) (h2 : o.isnan zi = false)
    (h3 : o.eq zr o.ninf = true) (h4 : o.identical zi o.nzero = true) :
    acosh_Complex o sq ⟨zr, zi⟩ = ⟨o.inf, o.neg o.pi⟩ := by
  unfold acosh_Complex reim real_Complex imag_Complex
  dsimp only
  have hc1 : (o.isnan zr || o.isnan zi) = false := by simp [h1, h2]
  have hc2 : (o.eq zr o.ninf && o.identical zi o.nzero) = true := by simp [h3, h4]
  rw [ite_false_of_eq_false _ _ _ hc1, ite_true_of_eq_true _ _ _ hc2]

theorem acosh_Complex_nan_inf (o : FloatOps F64) (sq : ComplexF64 → ComplexF64) (zr zi : F64)
    (h1 : o.isnan zr = true) (h2 : o.isinf zi = true) :
    acosh_Complex o sq ⟨zr, zi⟩ = ⟨o.inf, o.nan⟩ := by
  unfold acosh_Complex reim real_Complex imag_Complex
  dsimp only
  have hc1 : (o.isnan zr || o.isnan zi) = true := by simp [h1]
  have hc2 : (o.isinf zr || o.isinf zi) = true := by simp [h2]
  rw [ite_true_of_eq_true _ _ _ hc1, ite_true_of_eq_true _ _ _ hc2]

theorem asin_Complex_finite (o : FloatOps F64) (sq : ComplexF64 → ComplexF64) (zr zi : F64)
    (h1 : o.isinf zr = false) (h2 : o.isfinite zr = true) :
    let oneMinusZ : ComplexF64 := sub_Real_Complex o.sub (fun _ y => y) o.neg o.one ⟨zr, zi⟩
    let onePlusZ : ComplexF64 := add_Real_Complex o.add (fun a b => (a, b)) o.one ⟨zr, zi⟩
    asin_Complex o sq ⟨zr, zi⟩ =
      ⟨if o.eq zr o.zero then zr
       else o.atan2 zr (real_Complex (mul_Complex o.mul o.sub o.add (sq oneMinusZ) (sq onePlusZ))),
       o.asinh (o.copysign (imag_Complex (mul_Complex o.mul o.sub o.add (sq (conj_Complex o.neg oneMinusZ)) (sq onePlusZ))) zi)⟩ := by
  unfold asin_Complex reim real_Complex imag_Complex
  dsimp only
  have hc1 : (o.isinf zr && o.isinf zi) = false := by simp [h1]
  have hc2 : (o.isnan zi && o.isinf zr) = false := by simp [h1]
  have hc3 : (!o.isfinite zr) = false := by simp [h2]
  rw [ite_false_of_eq_false _ _ _ hc1, ite_false_of_eq_false _ _ _ hc2,
      ite_false_of_eq_false _ _ _ hc3]

theorem asin_Complex_general (o : FloatOps F64) (sq : ComplexF64 → ComplexF64) (zr zi : F64)
    (h1 : o.isinf zr = false) (h2 : o.eq zr o.zero = false) (h3 : o.isfinite zr = true) :
    let oneMinusZ : ComplexF64 := sub_Real_Complex o.sub (fun _ y => y) o.neg o.one ⟨zr, zi⟩
    let onePlusZ : ComplexF64 := add_Real_Complex o.add (fun a b => (a, b)) o.one ⟨zr, zi⟩
    asin_Complex o sq ⟨zr, zi⟩ =
      ⟨o.atan2 zr (real_Complex (mul_Complex o.mul o.sub o.add (sq oneMinusZ) (sq onePlusZ))),
       o.asinh (o.copysign (imag_Complex (mul_Complex o.mul o.sub o.add (sq (conj_Complex o.neg oneMinusZ)) (sq onePlusZ))) zi)⟩ := by
  dsimp only
  rw [asin_Complex_finite o sq zr zi h1 h3, ite_false_of_eq_false _ _ _ h2]

theorem acos_Complex_general (o : FloatOps F64) (sq : ComplexF64 → ComplexF64) (zr zi : F64)
    (h1 : o.isnan zr = false) (h2 : o.isnan zi = false)
    (h3 : (o.eq zr zi && o.eq zi o.zero) = false)
    (h4 : o.eq zr o.inf = false) (h5 : o.eq zr o.ninf = false)
    (h6 : o.isinf zr = false) :
    let oneMinusZ : ComplexF64 := sub_Real_Complex o.sub (fun _ y => y) o.neg o.one ⟨zr, zi⟩
    let onePlusZ : ComplexF64 := add_Real_Complex o.add (fun a b => (a, b)) o.one ⟨zr, zi⟩
    acos_Complex o id sq ⟨zr, zi⟩ =
      ⟨o.mul o.two (o.atan2 (real_Complex (sq oneMinusZ)) (real_Complex (sq onePlusZ))),
       o.asinh (imag_Complex (mul_Complex o.mul o.sub o.add (sq (conj_Complex o.neg onePlusZ)) (sq oneMinusZ)))⟩ := by
  unfold acos_Complex reim real_Complex imag_Complex id
  dsimp only
  have hc4 : (o.eq zr o.inf && o.identical zi o.zero) = false := by simp [h4]
  have hc5 : (o.eq zr o.ninf && o.identical zi o.nzero) = false := by simp [h5]
  have hc6 : (o.isinf zr && o.isinf zi) = false := by simp [h6]
  rw [ite_false_of_eq_false _ _ _ h1, ite_false_of_eq_false _ _ _ h2,
      ite_false_of_eq_false _ _ _ h3, ite_false_of_eq_false _ _ _ hc4,
      ite_false_of_eq_false _ _ _ hc5, ite_false_of_eq_false _ _ _ hc6]

theorem acosh_Complex_general (o : FloatOps F64) (sq : ComplexF64 → ComplexF64) (zr zi : F64)
    (h1 : o.isnan zr = false) (h2 : o.isnan zi = false)
    (h3 : o.eq zr o.ninf = false) (h4 : o.isinf zr = false) :
    let zMinus1 : ComplexF64 := sub_Complex_Real o.sub (fun a b => (a, b)) ⟨zr, zi⟩ o.one
    let zPlus1 : ComplexF64 := add_Complex_Real o.add (fun a b => (a, b)) ⟨zr, zi⟩ o.one
    acosh_Complex o sq ⟨zr, zi⟩ =
      ⟨o.asinh (real_Complex (mul_Complex o.mul o.sub o.add (sq (conj_Complex o.neg zMinus1)) (sq zPlus1))),
       o.mul o.two (o.atan2 (imag_Complex (sq zMinus1)) (real_Complex (sq zPlus1)))⟩ := by
  unfold acosh_Complex reim real_Complex imag_Complex
  dsimp only
  have hc1 : (o.isnan zr || o.isnan zi) = false := by simp [h1, h2]
  have hc2 : (o.eq zr o.ninf && o.identical zi o.nzero) = false := by simp [h3]
  have hc3 : (o.isinf zr && o.isinf zi) = false := by simp [h4]
  rw [ite_false_of_eq_false _ _ _ hc1, ite_false_of_eq_false _ _ _ hc2,
      ite_false_of_eq_false _ _ _ hc3]

theorem conj_conj_f64 (w : ComplexF64) :
    conj_Complex F64.neg (conj_Complex F64.neg w) = w := by
  cases w; simp [conj_Complex, real_Complex, imag_Complex, neg_neg_f64]

theorem mul_Complex_conj_re (u v : ComplexF64)
    (hu : F64.isnan u.im = false) (hv : F64.isnan v.im = false) :
    real_Complex (mul_Complex F64.mul F64.sub F64.add (conj_Complex F64.neg u) (conj_Complex F64.neg v)) =
      real_Complex (mul_Complex F64.mul F64.sub F64.add u v) := by
  unfold mul_Complex conj_Complex real_Complex imag_Complex
  dsimp only
  rw [mul_neg_neg_of_not_nan u.im v.im hu hv]

theorem mul_Complex_conj_im_abs (u v : ComplexF64)
    (hu_re : F64.isfinite u.re = true) (hu_im : F64.isfinite u.im = true)
    (hv_re : F64.isfinite v.re = true) (hv_im : F64.isfinite v.im = true)
    (hp1 : F64.isfinite (F64.mul u.re v.im) = true)
    (hp2 : F64.isfinite (F64.mul u.im v.re) = true) :
    F64.abs (imag_Complex (mul_Complex F64.mul F64.sub F64.add (conj_Complex F64.neg u) (conj_Complex F64.neg v))) =
      F64.abs (imag_Complex (mul_Complex F64.mul F64.sub F64.add u v)) := by
  unfold mul_Complex conj_Complex real_Complex imag_Complex
  dsimp only
  rw [mul_neg_right_of_finite u.re v.im hu_re hv_im,
      mul_neg_left_of_finite u.im v.re hu_im hv_re,
      abs_add_neg_neg_of_finite _ _ hp1 hp2]

theorem atanh_Complex_pole (o : FloatOps F64) (invC : ComplexF64 → ComplexF64) (x y : F64)
    (h1 : (o.lt (o.div (o.sqrt o.floatmax) (o.ofInt 4)) (o.abs x) ||
           o.lt (o.div (o.sqrt o.floatmax) (o.ofInt 4)) (o.abs y)) = false)
    (h2 : o.eq (o.mul (o.copysign o.one x) x) o.one = true)
    (h3 : o.eq (o.mul (o.copysign o.one x) y) o.zero = true) :
    atanh_Complex o id invC ⟨x, y⟩ =
      ⟨o.mul (o.copysign o.one x) o.inf,
       o.mul (o.copysign o.one x) (o.mul (o.copysign o.one x) y)⟩ := by
  unfold atanh_Complex mul_Complex_Real mul_Real_Complex reim real_Complex imag_Complex id
  dsimp only
  rw [ite_false_of_eq_false _ _ _ h1, ite_true_of_eq_true _ _ _ h2, ite_true_of_eq_true _ _ _ h3]

theorem atanh_Complex_re_zero (o : FloatOps F64) (invC : ComplexF64 → ComplexF64) (x y : F64)
    (h1 : (o.lt (o.div (o.sqrt o.floatmax) (o.ofInt 4)) (o.abs x) ||
           o.lt (o.div (o.sqrt o.floatmax) (o.ofInt 4)) (o.abs y)) = false)
    (h2 : o.eq (o.mul (o.copysign o.one x) x) o.one = false)
    (h3 : o.eq (o.mul (o.copysign o.one x) x) o.zero = true) :
    (atanh_Complex o id invC ⟨x, y⟩).re =
      o.mul (o.copysign o.one x) (o.mul (o.copysign o.one x) x) := by
  unfold atanh_Complex mul_Complex_Real mul_Real_Complex reim real_Complex imag_Complex id
  dsimp only
  rw [ite_false_of_eq_false _ _ _ h1, ite_false_of_eq_false _ _ _ h2, ite_true_of_eq_true _ _ _ h3]

theorem atanh_Complex_large (o : FloatOps F64) (invC : ComplexF64 → ComplexF64) (x y : F64)
    (h1 : (o.lt (o.div (o.sqrt o.floatmax) (o.ofInt 4)) (o.abs x) ||
           o.lt (o.div (o.sqrt o.floatmax) (o.ofInt 4)) (o.abs y)) = true)
    (h2 : o.isnan y = false) (h3 : o.isinf y = false) :
    atanh_Complex o id invC ⟨x, y⟩ =
      ⟨(invC ⟨x, y⟩).re, o.copysign (o.div o.pi o.two) y⟩ := by
  unfold atanh_Complex reim real_Complex imag_Complex id
  dsimp only
  rw [ite_true_of_eq_true _ _ _ h1, ite_false_of_eq_false _ _ _ h2, ite_false_of_eq_false _ _ _ h3]

private theorem trig_part1 (tr : F64Transcendentals)
    (htr : ∀ x : F64, F64.isnan x = false →
      tr.sincos (F64.neg x) = (F64.neg (tr.sincos x).1, (tr.sincos x).2) ∧
      tr.sincospi (F64.neg x) = (F64.neg (tr.sincospi x).1, (tr.sincospi x).2) ∧
      tr.sinh (F64.neg x) = F64.neg (tr.sinh x) ∧
      tr.cosh (F64.neg x) = tr.cosh x ∧
      tr.tan (F64.neg x) = F64.neg (tr.tan x) ∧
      F64.isnan (tr.tan x) = false) :
    ∀ (theta zr zi : F64), F64.isnan theta = false → F64.isnan zr = false →
      let o := f64Ops tr
      cis_Real o.sincosResult (F64.neg theta) = (cis_Real o.sincosResult theta).map (conj_Complex F64.neg) ∧
      cispi_Real o.sincospiResult (F64.neg theta) = (cispi_Real o.sincospiResult theta).map (conj_Complex F64.neg) ∧
      (cis_Complex F64.neg o.exp o.sincosResult F64.mul ⟨F64.neg zr, zi⟩).map Complex.re =
        (cis_Complex F64.neg o.exp o.sincosResult F64.mul ⟨zr, zi⟩).map Complex.re ∧
      (cispi_Complex Fl64.pi F64.mul F64.neg o.exp o.sincospiResult F64.mul ⟨F64.neg zr, zi⟩).map Complex.re =
        (cispi_Complex Fl64.pi F64.mul F64.neg o.exp o.sincospiResult F64.mul ⟨zr, zi⟩).map Complex.re := by
  intro theta zr zi hth hzr
  have hsc := (htr theta hth).1
  have hscpi := (htr theta hth).2.1
  have hzr_sc := (htr zr hzr).1
  have hzr_scpi := (htr zr hzr).2.1
  by_cases ht : F64.isinf theta = true <;> by_cases hz : F64.isinf zr = true <;>
    simp [cis_Real, cispi_Real, cis_Complex, cispi_Complex, FloatOps.sincosResult, FloatOps.sincospiResult,
      checkedFloatTrigPair, conj_Complex, real_Complex, imag_Complex, hsc, hscpi,
      hzr_sc, hzr_scpi, hth, hzr, ht, hz, isnan_neg, isinf_neg, bind, pure, Except.bind, Except.pure, Except.map]

private theorem trig_part3 (tr : F64Transcendentals)
    (htr : ∀ x : F64, F64.isnan x = false →
      tr.sincos (F64.neg x) = (F64.neg (tr.sincos x).1, (tr.sincos x).2) ∧
      tr.sincospi (F64.neg x) = (F64.neg (tr.sincospi x).1, (tr.sincospi x).2) ∧
      tr.sinh (F64.neg x) = F64.neg (tr.sinh x) ∧
      tr.cosh (F64.neg x) = tr.cosh x ∧
      tr.tan (F64.neg x) = F64.neg (tr.tan x) ∧
      F64.isnan (tr.tan x) = false) :
    ∀ (s : Bool) (zi : F64), F64.isnan zi = false →
      let zr := F64.zero s
      sin_Complex (f64Ops tr) id ⟨zr, zi⟩ = ⟨zr, tr.sinh zi⟩ ∧
      sin_Complex (f64Ops tr) id (neg_Complex F64.neg ⟨zr, zi⟩) = neg_Complex F64.neg (sin_Complex (f64Ops tr) id ⟨zr, zi⟩) ∧
      sin_Complex (f64Ops tr) id (conj_Complex F64.neg ⟨zr, zi⟩) = conj_Complex F64.neg (sin_Complex (f64Ops tr) id ⟨zr, zi⟩) ∧
      cos_Complex (f64Ops tr) id ⟨zr, zi⟩ = ⟨tr.cosh zi, F64.neg (Fl64.flipsign zr zi)⟩ ∧
      cos_Complex (f64Ops tr) id (neg_Complex F64.neg ⟨zr, zi⟩) = cos_Complex (f64Ops tr) id ⟨zr, zi⟩ ∧
      cos_Complex (f64Ops tr) id (conj_Complex F64.neg ⟨zr, zi⟩) = conj_Complex F64.neg (cos_Complex (f64Ops tr) id ⟨zr, zi⟩) ∧
      sinh_Complex (f64Ops tr) id ⟨zi, zr⟩ = ⟨tr.sinh zi, zr⟩ ∧
      (cosh_Complex (f64Ops tr) F64.neg id ⟨zi, zr⟩).re = tr.cosh zi ∧
      F64.iszero (cosh_Complex (f64Ops tr) F64.neg id ⟨zi, zr⟩).im = true := by
  intro s zi hnan
  have heq0 : F64.eq (F64.zero s) Fl64.pzero = true := by cases s <;> decide
  have heq0_neg : F64.eq (F64.neg (F64.zero s)) Fl64.pzero = true := by cases s <;> decide
  have hnan_neg : F64.isnan (F64.neg zi) = false := by rw [isnan_neg, hnan]
  have hsh := (htr zi hnan).2.2.1
  have hch := (htr zi hnan).2.2.2.1
  simp only [sin_Complex, sinh_Complex, cos_Complex, cosh_Complex, neg_Complex, conj_Complex,
    f64Ops_isnan, f64Ops_eq, f64Ops_zero, f64Ops_neg, f64Ops_flipsign, f64Ops_sinh, f64Ops_cosh,
    reim, real_Complex, imag_Complex, id_eq, heq0, heq0_neg, hnan, hnan_neg,
    hsh, hch, neg_neg_f64, flipsign_neg_left, flipsign_neg_right, iszero_flipsign_zero,
    Bool.false_eq_true, ↓reduceIte, and_self]

private theorem projectRealAfterPhase (phase : Jl F64) (re : F64) (imag : F64 → F64) :
    ((do
        let p ← phase
        pure (⟨re, imag p⟩ : ComplexF64)) : Jl ComplexF64).map Complex.re =
      phase.map (fun _ => re) := by
  cases phase <;> rfl

private theorem tanh_real_conj (tr : F64Transcendentals) (zr zi : F64)
    (hzr : F64.isnan zr = false) (hzi : F64.isnan zi = false)
    (htan : tr.tan (F64.neg zi) = F64.neg (tr.tan zi))
    (htan_nan : F64.isnan (tr.tan zi) = false) :
    (tanh_Complex (f64Ops tr) id (conj_Complex F64.neg ⟨zr, zi⟩)).map Complex.re =
      (tanh_Complex (f64Ops tr) id ⟨zr, zi⟩).map Complex.re := by
  have hzi_neg : F64.isnan (F64.neg zi) = false := by rw [isnan_neg, hzi]
  have htt := mul_neg_neg_of_not_nan _ _ htan_nan htan_nan
  unfold tanh_Complex conj_Complex div_Complex_Real reim real_Complex imag_Complex
  simp only [f64Ops_isnan, f64Ops_eq, f64Ops_zero, f64Ops_lt, f64Ops_asinh, f64Ops_prevfloat,
    f64Ops_inf, f64Ops_mul, f64Ops_ofInt, f64Ops_abs, f64Ops_copysign, f64Ops_one, f64Ops_tan,
    f64Ops_isinf, f64Ops_sinh, f64Ops_add, f64Ops_div, id_eq, hzr, eq_zero_neg,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  by_cases hc1 : F64.lt (tr.asinh (F64.prevfloat Fl64.inf)) (F64.mul (F64.ofInt 4) (F64.abs zr)) = true
  · simp only [hc1, f64Ops_isfinite, isfinite_neg, abs_neg_f64, ↓reduceIte, projectRealAfterPhase] <;> rfl
  · simp only [hc1, ↓reduceIte, FloatOps.tanResult, checkedFloatTrig, f64Ops_isnan, f64Ops_isinf,
      f64Ops_tan, hzi, hzi_neg, isinf_neg, Bool.false_eq_true]
    by_cases hi : F64.isinf zi = true
    · simp [hi, bind, Except.bind, Except.map]
    · by_cases ht : F64.isinf (tr.tan zi) = true <;>
        simp only [hi, Bool.false_eq_true, ↓reduceIte, bind, pure, Except.bind, Except.pure,
          Except.map, htan, htt, isinf_neg, ht]

private theorem trig_part4 (tr : F64Transcendentals)
    (htr : ∀ x : F64, F64.isnan x = false →
      tr.sincos (F64.neg x) = (F64.neg (tr.sincos x).1, (tr.sincos x).2) ∧
      tr.sincospi (F64.neg x) = (F64.neg (tr.sincospi x).1, (tr.sincospi x).2) ∧
      tr.sinh (F64.neg x) = F64.neg (tr.sinh x) ∧
      tr.cosh (F64.neg x) = tr.cosh x ∧
      tr.tan (F64.neg x) = F64.neg (tr.tan x) ∧
      F64.isnan (tr.tan x) = false) :
    ∀ (zr zi : F64), F64.isnan zr = false → F64.isnan zi = false →
      (sin_Complex (f64Ops tr) id (conj_Complex F64.neg ⟨zr, zi⟩)).re = (sin_Complex (f64Ops tr) id ⟨zr, zi⟩).re ∧
      (cos_Complex (f64Ops tr) id (conj_Complex F64.neg ⟨zr, zi⟩)).re = (cos_Complex (f64Ops tr) id ⟨zr, zi⟩).re ∧
      (tanh_Complex (f64Ops tr) id (conj_Complex F64.neg ⟨zr, zi⟩)).map Complex.re =
        (tanh_Complex (f64Ops tr) id ⟨zr, zi⟩).map Complex.re ∧
      (tan_Complex (f64Ops tr) F64.neg id ⟨F64.neg zr, zi⟩).map Complex.im =
        (tan_Complex (f64Ops tr) F64.neg id ⟨zr, zi⟩).map Complex.im := by
  intro zr zi hzr hzi
  have hzi_neg : F64.isnan (F64.neg zi) = false := by rw [isnan_neg, hzi]
  have hch := (htr zi hzi).2.2.2.1
  have htan := (htr zi hzi).2.2.2.2.1
  have htan_nan := (htr zi hzi).2.2.2.2.2
  have htan_zr := (htr zr hzr).2.2.2.2.1
  have htan_zr_nan := (htr zr hzr).2.2.2.2.2
  have tan_projected_imag (tr : F64Transcendentals) (z : ComplexF64) :
      ((do
          let w ← tanh_Complex (f64Ops tr) id z
          pure (⟨w.im, F64.neg w.re⟩ : ComplexF64)) : Jl ComplexF64).map Complex.im =
        ((tanh_Complex (f64Ops tr) id z).map Complex.re).map F64.neg := by
    cases tanh_Complex (f64Ops tr) id z <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold sin_Complex conj_Complex real_Complex imag_Complex
    simp only [f64Ops_eq, f64Ops_zero, f64Ops_isfinite, f64Ops_isinf, f64Ops_nan,
      f64Ops_mul, f64Ops_sinh, f64Ops_cosh, id_eq, eq_zero_neg, isinf_neg, hch]
    by_cases h1 : F64.eq zr Fl64.pzero = true
    · simp [h1]
    · by_cases h2 : F64.isfinite zr = true
      · simp [h1, h2]
      · by_cases h3 : (F64.eq zi Fl64.pzero || F64.isinf zi) = true <;> simp [h1, h2, h3]
  · unfold cos_Complex conj_Complex real_Complex imag_Complex
    simp only [f64Ops_eq, f64Ops_zero, f64Ops_isfinite, f64Ops_isinf, f64Ops_nan, f64Ops_neg,
      f64Ops_mul, f64Ops_sinh, f64Ops_cosh, f64Ops_flipsign, id_eq, eq_zero_neg, isinf_neg, hch]
    by_cases h1 : F64.eq zr Fl64.pzero = true
    · simp [h1]
    · by_cases h2 : F64.isfinite zr = true
      · simp [h1, h2]
      · by_cases h3 : F64.eq zi Fl64.pzero = true
        · simp [h1, h2, h3]
        · by_cases h4 : F64.isinf zi = true <;> simp [h1, h2, h3, h4]
  · exact tanh_real_conj tr zr zi hzr hzi htan htan_nan
  ·
    have hh := tanh_real_conj tr (F64.neg zi) zr hzi_neg hzr htan_zr htan_zr_nan
    simpa only [tan_Complex, reim, real_Complex, imag_Complex, f64Ops_neg] using
      (tan_projected_imag tr ⟨F64.neg zi, F64.neg zr⟩).trans
        ((congrArg (fun v : Jl F64 => v.map F64.neg) hh).trans
          (tan_projected_imag tr ⟨F64.neg zi, zr⟩).symm)

theorem positiveRoundOverflow (n d : Nat) (hd : (d == 0) = false)
    (hn : ((n : Int) == 0) = false) (he : 1024 ≤ F64.floorLog2Rat n d) :
    F64.roundRat (n : Int) d false = Fl64.inf := by
  have habs : (n : Int).natAbs = n := rfl
  simp only [F64.roundRat, hd, hn, Bool.false_eq_true, ↓reduceIte, habs, he,
    Int.not_lt.mpr (Int.ofNat_nonneg _), decide_false]
  rfl

theorem floatmax_double_overflows : F64.mul Fl64.two (F64.abs F64.floatmax) = Fl64.inf := by
  have habs : F64.abs F64.floatmax = F64.floatmax := by decide
  rw [habs]
  let m : Nat := (2^53 - 1) * 2^971
  have hx : F64.toRat Fl64.two = (4503599627370496, 2251799813685248) := by decide +kernel
  have hy : F64.toRat F64.floatmax = ((m : Int), 1) := by decide +kernel
  have hc : F64.isnan Fl64.two = false ∧ F64.isnan F64.floatmax = false ∧
      F64.isinf Fl64.two = false ∧ F64.isinf F64.floatmax = false ∧
      (F64.signbit Fl64.two != F64.signbit F64.floatmax) = false := by decide
  unfold F64.mul
  simp only [hx, hy, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
    Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Nat.mul_one]
  let n : Nat := 4503599627370496 * m
  have hnum : 4503599627370496 * (m : Int) = (n : Int) := rfl
  have hd : ((2251799813685248 : Nat) == 0) = false := by decide
  have hn : ((n : Int) == 0) = false := by decide +kernel
  have hexp : F64.floorLog2Rat n 2251799813685248 = 1024 := by decide +kernel
  exact (congrArg (fun v => F64.roundRat v 2251799813685248 false) hnum).trans
    (positiveRoundOverflow n _ hd hn (hexp ▸ Int.le_refl 1024))

private theorem tanh_sin_overflow (tr : F64Transcendentals) (x y : F64)
    (hreal : F64.isnan x = false) (hfinite : F64.isfinite y = true)
    (hlarge : F64.lt (tr.asinh (F64.prevfloat Fl64.inf))
      (F64.mul (F64.ofInt 4) (F64.abs x)) = true)
    (hdouble : F64.mul Fl64.two (F64.abs y) = Fl64.inf) :
    tanh_Complex (f64Ops tr) id ⟨x, y⟩ = .error (.domainError "sin") := by
  have hinf : F64.isinf Fl64.inf = true := by decide
  have hnan : F64.isnan Fl64.inf = false := by decide
  simp only [tanh_Complex, real_Complex, imag_Complex, reim, id_eq, f64Ops_isnan,
    f64Ops_eq, f64Ops_zero, f64Ops_lt, f64Ops_asinh, f64Ops_prevfloat, f64Ops_inf, f64Ops_mul,
    f64Ops_ofInt, f64Ops_abs, f64Ops_isfinite, hreal, Bool.false_and, Bool.false_eq_true,
    hlarge, hfinite, ↓reduceIte, FloatOps.sinResult, checkedFloatTrig, f64Ops_isinf,
    f64Ops_two, hdouble, hinf, hnan, bind, Except.bind]

theorem tanhImaginaryDoubleOverflow_witness (tr : F64Transcendentals)
    (hlarge : F64.lt (tr.asinh (F64.prevfloat Fl64.inf))
      (F64.mul (F64.ofInt 4) (F64.abs (F64.ofInt 200))) = true) :
    tanh_Complex (f64Ops tr) id ⟨F64.ofInt 200, F64.floatmax⟩ =
      .error (.domainError "sin") :=
  tanh_sin_overflow tr _ _ (by decide) (by decide) hlarge floatmax_double_overflows

private theorem trig_part6 (tr : F64Transcendentals) (sq : ComplexF64 → ComplexF64) :
    ∀ (s : Bool) (zi : F64), F64.isinf zi = false →
      (asin_Complex (f64Ops tr) sq ⟨F64.zero s, zi⟩).re = F64.zero s ∧
      (asinh_Complex (f64Ops tr) sq ⟨zi, F64.zero s⟩).im = F64.zero s := by
  intro s zi _
  have hz0 : (f64Ops tr).isinf (F64.zero s) = false := by rw [f64Ops_isinf]; cases s <;> decide
  have heq0 : (f64Ops tr).eq (F64.zero s) (f64Ops tr).zero = true := by rw [f64Ops_eq, f64Ops_zero]; cases s <;> decide
  have hz0_neg : (f64Ops tr).isinf (F64.neg (F64.zero s)) = false := by rw [f64Ops_isinf]; cases s <;> decide
  have heq0_neg : (f64Ops tr).eq (F64.neg (F64.zero s)) (f64Ops tr).zero = true := by rw [f64Ops_eq, f64Ops_zero]; cases s <;> decide
  have h1 := asin_Complex_re_of_not_isinf (f64Ops tr) sq (F64.zero s) zi hz0 heq0
  have h2 : (asinh_Complex (f64Ops tr) sq ⟨zi, F64.zero s⟩).im = F64.zero s := by
    unfold asinh_Complex real_Complex imag_Complex
    dsimp only
    rw [f64Ops_neg, asin_Complex_re_of_not_isinf (f64Ops tr) sq (F64.neg (F64.zero s)) zi hz0_neg heq0_neg, neg_neg_f64]
  exact ⟨h1, h2⟩

private theorem trig_part7 (tr : F64Transcendentals) (sq : ComplexF64 → ComplexF64) :
    ∀ (sr si : Bool),
      let zr := F64.inf sr
      let zi := F64.inf si
      let o := f64Ops tr
      sin_Complex o id ⟨zr, F64.zero si⟩ = ⟨F64.nan, F64.zero si⟩ ∧
      sin_Complex o id ⟨zr, zi⟩ = ⟨F64.nan, zi⟩ ∧
      cos_Complex o id ⟨zr, F64.zero si⟩ = ⟨F64.nan, F64.zero (sr == si)⟩ ∧
      cos_Complex o id ⟨zr, zi⟩ = ⟨Fl64.inf, F64.nan⟩ ∧
      (asin_Complex o sq ⟨zr, zi⟩).im = zi ∧
      F64.signbit (asin_Complex o sq ⟨zr, zi⟩).re = sr ∧
      (asinh_Complex o sq ⟨zr, zi⟩).re = zr ∧
      (asinh_Complex o sq ⟨zr, zi⟩).im = Fl64.copysign (F64.div Fl64.pi (F64.ofInt 4)) zi ∧
      acos_Complex o id sq ⟨F64.zero sr, F64.zero si⟩ = ⟨F64.div Fl64.pi Fl64.two, F64.zero (!si)⟩ ∧
      acos_Complex o id sq ⟨Fl64.inf, Fl64.pzero⟩ = ⟨Fl64.pzero, Fl64.ninf⟩ ∧
      acos_Complex o id sq ⟨Fl64.ninf, Fl64.nzero⟩ = ⟨Fl64.pi, Fl64.inf⟩ ∧
      acosh_Complex o sq ⟨Fl64.ninf, Fl64.nzero⟩ = ⟨Fl64.inf, F64.neg Fl64.pi⟩ ∧
      acosh_Complex o sq ⟨F64.nan, zi⟩ = ⟨Fl64.inf, F64.nan⟩ := by
  intro sr si
  dsimp only
  have hi_eq0 : (f64Ops tr).eq (F64.inf sr) (f64Ops tr).zero = false := by
    rw [f64Ops_eq, f64Ops_zero]; cases sr <;> decide
  have hi_fin : (f64Ops tr).isfinite (F64.inf sr) = false := by
    rw [f64Ops_isfinite]; cases sr <;> decide
  have hi_nan : (f64Ops tr).isnan (F64.inf sr) = false := by
    rw [f64Ops_isnan]; cases sr <;> decide
  have hi_inf : (f64Ops tr).isinf (F64.inf sr) = true := by
    rw [f64Ops_isinf]; cases sr <;> decide
  have hi_inf2 : (f64Ops tr).isinf (F64.inf si) = true := by
    rw [f64Ops_isinf]; cases si <;> decide
  have hi_eq0_2 : (f64Ops tr).eq (F64.inf si) (f64Ops tr).zero = false := by
    rw [f64Ops_eq, f64Ops_zero]; cases si <;> decide
  have hz_eq0 : (f64Ops tr).eq (F64.zero si) (f64Ops tr).zero = true := by
    rw [f64Ops_eq, f64Ops_zero]; cases si <;> decide
  have hsin1 : sin_Complex (f64Ops tr) id ⟨F64.inf sr, F64.zero si⟩ = ⟨F64.nan, F64.zero si⟩ := by
    have h3 : ((f64Ops tr).eq (F64.zero si) (f64Ops tr).zero || (f64Ops tr).isinf (F64.zero si)) = true := by
      rw [hz_eq0, Bool.true_or]
    rw [sin_Complex_not_fin (f64Ops tr) (F64.inf sr) (F64.zero si) hi_eq0 hi_fin h3, f64Ops_nan]
  have hsin2 : sin_Complex (f64Ops tr) id ⟨F64.inf sr, F64.inf si⟩ = ⟨F64.nan, F64.inf si⟩ := by
    have h3 : ((f64Ops tr).eq (F64.inf si) (f64Ops tr).zero || (f64Ops tr).isinf (F64.inf si)) = true := by
      rw [hi_inf2, Bool.or_true]
    rw [sin_Complex_not_fin (f64Ops tr) (F64.inf sr) (F64.inf si) hi_eq0 hi_fin h3, f64Ops_nan]
  have hcos1 : cos_Complex (f64Ops tr) id ⟨F64.inf sr, F64.zero si⟩ = ⟨F64.nan, F64.zero (sr == si)⟩ := by
    have hflip : F64.neg (Fl64.flipsign (F64.zero si) (F64.inf sr)) = F64.zero (sr == si) := by
      cases sr <;> cases si <;> decide
    rw [cos_Complex_not_fin_zero (f64Ops tr) (F64.inf sr) (F64.zero si) hi_eq0 hi_fin hz_eq0 hi_nan,
      f64Ops_nan, f64Ops_neg, f64Ops_flipsign, hflip]
  have hcos2 : cos_Complex (f64Ops tr) id ⟨F64.inf sr, F64.inf si⟩ = ⟨Fl64.inf, F64.nan⟩ := by
    rw [cos_Complex_not_fin_inf (f64Ops tr) (F64.inf sr) (F64.inf si) hi_eq0 hi_fin hi_eq0_2 hi_inf2,
      f64Ops_inf, f64Ops_nan]
  have hasin_im : (asin_Complex (f64Ops tr) sq ⟨F64.inf sr, F64.inf si⟩).im = F64.inf si := by
    rw [asin_Complex_inf_inf (f64Ops tr) sq (F64.inf sr) (F64.inf si) hi_inf hi_inf2]
  have hasin_re : F64.signbit (asin_Complex (f64Ops tr) sq ⟨F64.inf sr, F64.inf si⟩).re = sr := by
    have hsb : F64.signbit (F64.inf sr) = sr := by cases sr <;> decide
    rw [asin_Complex_inf_inf (f64Ops tr) sq (F64.inf sr) (F64.inf si) hi_inf hi_inf2]
    dsimp only
    rw [f64Ops_copysign, signbit_copysign, hsb]
  have hinf_neg : (f64Ops tr).isinf ((f64Ops tr).neg (F64.inf si)) = true := by
    rw [f64Ops_isinf, f64Ops_neg]; cases si <;> decide
  have hasinh_re : (asinh_Complex (f64Ops tr) sq ⟨F64.inf sr, F64.inf si⟩).re = F64.inf sr := by
    rw [asinh_Complex_inf_inf (f64Ops tr) sq (F64.inf sr) (F64.inf si) hinf_neg hi_inf]
  have hasinh_im :
      (asinh_Complex (f64Ops tr) sq ⟨F64.inf sr, F64.inf si⟩).im =
        Fl64.copysign (F64.div Fl64.pi (F64.ofInt 4)) (F64.inf si) := by
    rw [asinh_Complex_inf_inf (f64Ops tr) sq (F64.inf sr) (F64.inf si) hinf_neg hi_inf]
    dsimp only
    rw [f64Ops_neg, f64Ops_copysign, f64Ops_div, f64Ops_pi, f64Ops_ofInt, neg_copysign_neg]
  have hacos1 :
      acos_Complex (f64Ops tr) id sq ⟨F64.zero sr, F64.zero si⟩ = ⟨F64.div Fl64.pi Fl64.two, F64.zero (!si)⟩ := by
    have h1 : (f64Ops tr).isnan (F64.zero sr) = false := by rw [f64Ops_isnan]; cases sr <;> decide
    have h2 : (f64Ops tr).isnan (F64.zero si) = false := by rw [f64Ops_isnan]; cases si <;> decide
    have h3 : (f64Ops tr).eq (F64.zero sr) (F64.zero si) = true := by rw [f64Ops_eq]; cases sr <;> cases si <;> decide
    have h4 : (f64Ops tr).eq (F64.zero si) (f64Ops tr).zero = true := hz_eq0
    have hz_neg : F64.neg (F64.zero si) = F64.zero (!si) := by cases si <;> decide
    rw [acos_Complex_zero_zero (f64Ops tr) sq (F64.zero sr) (F64.zero si) h1 h2 h3 h4,
      f64Ops_div, f64Ops_pi, f64Ops_two, f64Ops_neg, hz_neg]
  have hacos2 :
      acos_Complex (f64Ops tr) id sq ⟨Fl64.inf, Fl64.pzero⟩ = ⟨Fl64.pzero, Fl64.ninf⟩ := by
    have h1 : (f64Ops tr).isnan Fl64.inf = false := by rw [f64Ops_isnan]; decide
    have h2 : (f64Ops tr).isnan Fl64.pzero = false := by rw [f64Ops_isnan]; decide
    have h3 : (f64Ops tr).eq Fl64.inf Fl64.pzero = false := by rw [f64Ops_eq]; decide
    have h4 : (f64Ops tr).eq Fl64.inf (f64Ops tr).inf = true := by rw [f64Ops_eq, f64Ops_inf]; decide
    have h5 : (f64Ops tr).identical Fl64.pzero (f64Ops tr).zero = true := by rw [f64Ops_identical, f64Ops_zero]; decide
    have hn : F64.neg Fl64.inf = Fl64.ninf := by decide
    rw [acos_Complex_inf_zero (f64Ops tr) sq Fl64.inf Fl64.pzero h1 h2 h3 h4 h5, f64Ops_neg, hn]
  have hacos3 :
      acos_Complex (f64Ops tr) id sq ⟨Fl64.ninf, Fl64.nzero⟩ = ⟨Fl64.pi, Fl64.inf⟩ := by
    have h1 : (f64Ops tr).isnan Fl64.ninf = false := by rw [f64Ops_isnan]; decide
    have h2 : (f64Ops tr).isnan Fl64.nzero = false := by rw [f64Ops_isnan]; decide
    have h3 : (f64Ops tr).eq Fl64.ninf Fl64.nzero = false := by rw [f64Ops_eq]; decide
    have h4 : (f64Ops tr).eq Fl64.ninf (f64Ops tr).inf = false := by rw [f64Ops_eq, f64Ops_inf]; decide
    have h5 : (f64Ops tr).eq Fl64.ninf (f64Ops tr).ninf = true := by rw [f64Ops_eq, f64Ops_ninf]; decide
    have h6 : (f64Ops tr).identical Fl64.nzero (f64Ops tr).nzero = true := by rw [f64Ops_identical, f64Ops_nzero]; decide
    have hn : F64.neg Fl64.ninf = Fl64.inf := by decide
    rw [acos_Complex_ninf_nzero (f64Ops tr) sq Fl64.ninf Fl64.nzero h1 h2 h3 h4 h5 h6,
      f64Ops_pi, f64Ops_neg, hn]
  have hacosh1 :
      acosh_Complex (f64Ops tr) sq ⟨Fl64.ninf, Fl64.nzero⟩ = ⟨Fl64.inf, F64.neg Fl64.pi⟩ := by
    have h1 : (f64Ops tr).isnan Fl64.ninf = false := by rw [f64Ops_isnan]; decide
    have h2 : (f64Ops tr).isnan Fl64.nzero = false := by rw [f64Ops_isnan]; decide
    have h3 : (f64Ops tr).eq Fl64.ninf (f64Ops tr).ninf = true := by rw [f64Ops_eq, f64Ops_ninf]; decide
    have h4 : (f64Ops tr).identical Fl64.nzero (f64Ops tr).nzero = true := by rw [f64Ops_identical, f64Ops_nzero]; decide
    rw [acosh_Complex_ninf_nzero (f64Ops tr) sq Fl64.ninf Fl64.nzero h1 h2 h3 h4,
      f64Ops_inf, f64Ops_neg, f64Ops_pi]
  have hacosh2 :
      acosh_Complex (f64Ops tr) sq ⟨F64.nan, F64.inf si⟩ = ⟨Fl64.inf, F64.nan⟩ := by
    have h1 : (f64Ops tr).isnan F64.nan = true := by rw [f64Ops_isnan]; decide
    rw [acosh_Complex_nan_inf (f64Ops tr) sq F64.nan (F64.inf si) h1 hi_inf2,
      f64Ops_inf, f64Ops_nan]
  exact ⟨hsin1, hsin2, hcos1, hcos2, hasin_im, hasin_re, hasinh_re, hasinh_im,
    hacos1, hacos2, hacos3, hacosh1, hacosh2⟩

private theorem trig_part8 (tr : F64Transcendentals)
    (hθ1 : F64.lt (F64.div (tr.sqrt F64.floatmax) (F64.ofInt 4)) F64.one = false)
    (hθ0 : ∀ s : Bool, F64.lt (F64.div (tr.sqrt F64.floatmax) (F64.ofInt 4)) (F64.abs (F64.zero s)) = false) :
    ∀ (s : Bool) (x y : F64),
      atanh_Complex (f64Ops tr) id inv_Complex_F64 ⟨F64.one, F64.zero s⟩ = ⟨Fl64.inf, F64.zero s⟩ ∧
      atanh_Complex (f64Ops tr) id inv_Complex_F64 ⟨F64.neg F64.one, F64.zero s⟩ = ⟨Fl64.ninf, F64.zero s⟩ ∧
      atan_Complex (f64Ops tr) F64.neg id inv_Complex_F64 ⟨F64.zero s, F64.one⟩ = ⟨F64.zero s, Fl64.inf⟩ ∧
      atan_Complex (f64Ops tr) F64.neg id inv_Complex_F64 ⟨F64.zero s, F64.neg F64.one⟩ = ⟨F64.zero s, Fl64.ninf⟩ ∧
      (F64.lt (F64.div (tr.sqrt F64.floatmax) (F64.ofInt 4)) (F64.abs y) = false →
        (atanh_Complex (f64Ops tr) id inv_Complex_F64 ⟨F64.zero s, y⟩).re = F64.zero s ∧
        (atan_Complex (f64Ops tr) F64.neg id inv_Complex_F64 ⟨y, F64.zero s⟩).im = F64.zero s) ∧
      ((F64.lt (F64.div (tr.sqrt F64.floatmax) (F64.ofInt 4)) (F64.abs x) ||
        F64.lt (F64.div (tr.sqrt F64.floatmax) (F64.ofInt 4)) (F64.abs y)) = true →
        F64.isnan y = false → F64.isinf y = false →
        atanh_Complex (f64Ops tr) id inv_Complex_F64 ⟨x, y⟩ =
          ⟨(inv_Complex_F64 ⟨x, y⟩).re, Fl64.copysign (F64.div Fl64.pi Fl64.two) y⟩) := by
  intro s x y
  have h1 : F64.lt (F64.div (tr.sqrt F64.floatmax) (F64.ofInt 4)) (F64.abs (F64.zero s)) = false := hθ0 s
  have habs1 : F64.abs F64.one = F64.one := by decide
  have habs_n1 : F64.abs (F64.neg F64.one) = F64.one := by decide
  have hcs1 : Fl64.copysign F64.one F64.one = F64.one := by decide
  have hcs_n1 : Fl64.copysign F64.one (F64.neg F64.one) = F64.neg F64.one := by decide
  have hfin1 : F64.isfinite F64.one = true := by decide
  have hfin_n1 : F64.isfinite (F64.neg F64.one) = true := by decide
  have hmul_1_1 : F64.mul F64.one F64.one = F64.one := by decide
  have hmul_n1_n1 : F64.mul (F64.neg F64.one) (F64.neg F64.one) = F64.one := by decide
  have heq_1_1 : F64.eq F64.one F64.one = true := by decide
  have heq_z_0 : ∀ b : Bool, F64.eq (F64.zero b) Fl64.pzero = true := by intro b; cases b <;> decide
  have heq_z_1 : ∀ b : Bool, F64.eq (F64.zero b) F64.one = false := by intro b; cases b <;> decide
  have hmul_1_inf : F64.mul F64.one Fl64.inf = Fl64.inf := by decide
  have hmul_n1_inf : F64.mul (F64.neg F64.one) Fl64.inf = Fl64.ninf := by decide
  have hneg_inf : F64.neg Fl64.inf = Fl64.ninf := by decide
  have hneg_ninf : F64.neg Fl64.ninf = Fl64.inf := by decide
  have hsb1 : F64.signbit F64.one = false := by decide
  have hsb_n1 : F64.signbit (F64.neg F64.one) = true := by decide
  have hneg_z : ∀ b : Bool, F64.neg (F64.zero b) = F64.zero (!b) := by
    intro b; cases b <;> decide
  have hcs_z : ∀ b : Bool, F64.isfinite (Fl64.copysign F64.one (F64.zero b)) = true := by
    intro b; cases b <;> decide
  have hsb_cs : ∀ b : Bool, F64.signbit (Fl64.copysign F64.one (F64.zero b)) = b := by
    intro b; cases b <;> decide
  have hp_pos :
      atanh_Complex (f64Ops tr) id inv_Complex_F64 ⟨F64.one, F64.zero s⟩ = ⟨Fl64.inf, F64.zero s⟩ := by
    have hc1 : ((f64Ops tr).lt ((f64Ops tr).div ((f64Ops tr).sqrt (f64Ops tr).floatmax) ((f64Ops tr).ofInt 4)) ((f64Ops tr).abs F64.one) ||
                (f64Ops tr).lt ((f64Ops tr).div ((f64Ops tr).sqrt (f64Ops tr).floatmax) ((f64Ops tr).ofInt 4)) ((f64Ops tr).abs (F64.zero s))) = false := by
      simp only [f64Ops_lt, f64Ops_div, f64Ops_sqrt, f64Ops_floatmax, f64Ops_ofInt, f64Ops_abs, habs1, hθ1, h1, Bool.or_self]
    have hc2 : (f64Ops tr).eq ((f64Ops tr).mul ((f64Ops tr).copysign (f64Ops tr).one F64.one) F64.one) (f64Ops tr).one = true := by
      simp only [f64Ops_eq, f64Ops_mul, f64Ops_copysign, f64Ops_one, hcs1, hmul_1_1, heq_1_1]
    have hc3 : (f64Ops tr).eq ((f64Ops tr).mul ((f64Ops tr).copysign (f64Ops tr).one F64.one) (F64.zero s)) (f64Ops tr).zero = true := by
      simp only [f64Ops_eq, f64Ops_mul, f64Ops_copysign, f64Ops_one, f64Ops_zero, hcs1, mul_zero_f64 F64.one s hfin1, heq_z_0]
    rw [atanh_Complex_pole (f64Ops tr) inv_Complex_F64 F64.one (F64.zero s) hc1 hc2 hc3]
    simp only [f64Ops_mul, f64Ops_copysign, f64Ops_one, f64Ops_inf, hcs1, hmul_1_inf,
      mul_zero_f64 F64.one _ hfin1, hsb1, Bool.false_bne]
  have hp_neg :
      ∀ b : Bool, atanh_Complex (f64Ops tr) id inv_Complex_F64 ⟨F64.neg F64.one, F64.zero b⟩ = ⟨Fl64.ninf, F64.zero b⟩ := by
    intro b
    have hc1 : ((f64Ops tr).lt ((f64Ops tr).div ((f64Ops tr).sqrt (f64Ops tr).floatmax) ((f64Ops tr).ofInt 4)) ((f64Ops tr).abs (F64.neg F64.one)) ||
                (f64Ops tr).lt ((f64Ops tr).div ((f64Ops tr).sqrt (f64Ops tr).floatmax) ((f64Ops tr).ofInt 4)) ((f64Ops tr).abs (F64.zero b))) = false := by
      simp only [f64Ops_lt, f64Ops_div, f64Ops_sqrt, f64Ops_floatmax, f64Ops_ofInt, f64Ops_abs, habs_n1, hθ1, hθ0 b, Bool.or_self]
    have hc2 : (f64Ops tr).eq ((f64Ops tr).mul ((f64Ops tr).copysign (f64Ops tr).one (F64.neg F64.one)) (F64.neg F64.one)) (f64Ops tr).one = true := by
      simp only [f64Ops_eq, f64Ops_mul, f64Ops_copysign, f64Ops_one, hcs_n1, hmul_n1_n1, heq_1_1]
    have hc3 : (f64Ops tr).eq ((f64Ops tr).mul ((f64Ops tr).copysign (f64Ops tr).one (F64.neg F64.one)) (F64.zero b)) (f64Ops tr).zero = true := by
      simp only [f64Ops_eq, f64Ops_mul, f64Ops_copysign, f64Ops_one, f64Ops_zero, hcs_n1, mul_zero_f64 (F64.neg F64.one) b hfin_n1, heq_z_0]
    rw [atanh_Complex_pole (f64Ops tr) inv_Complex_F64 (F64.neg F64.one) (F64.zero b) hc1 hc2 hc3]
    simp only [f64Ops_mul, f64Ops_copysign, f64Ops_one, f64Ops_inf, hcs_n1, hmul_n1_inf,
      mul_zero_f64 (F64.neg F64.one) _ hfin_n1, hsb_n1]
    cases b <;> rfl
  have hatan_pos :
      atan_Complex (f64Ops tr) F64.neg id inv_Complex_F64 ⟨F64.zero s, F64.one⟩ = ⟨F64.zero s, Fl64.inf⟩ := by
    unfold atan_Complex real_Complex imag_Complex
    dsimp only
    rw [f64Ops_neg, hp_neg s]
    dsimp only
    rw [hneg_ninf]
  have hatan_neg :
      atan_Complex (f64Ops tr) F64.neg id inv_Complex_F64 ⟨F64.zero s, F64.neg F64.one⟩ = ⟨F64.zero s, Fl64.ninf⟩ := by
    have hnn1 : F64.neg (F64.neg F64.one) = F64.one := by decide
    unfold atan_Complex real_Complex imag_Complex
    dsimp only
    rw [f64Ops_neg, hnn1, hp_pos]
    dsimp only
    rw [hneg_inf]
  refine ⟨hp_pos, hp_neg s, hatan_pos, hatan_neg, ?_, ?_⟩
  · intro hy
    have haxis : ∀ (b : Bool) (v : F64),
        F64.lt (F64.div (tr.sqrt F64.floatmax) (F64.ofInt 4)) (F64.abs v) = false →
        (atanh_Complex (f64Ops tr) id inv_Complex_F64 ⟨F64.zero b, v⟩).re = F64.zero b := by
      intro b v hv
      have hc1 : ((f64Ops tr).lt ((f64Ops tr).div ((f64Ops tr).sqrt (f64Ops tr).floatmax) ((f64Ops tr).ofInt 4)) ((f64Ops tr).abs (F64.zero b)) ||
                  (f64Ops tr).lt ((f64Ops tr).div ((f64Ops tr).sqrt (f64Ops tr).floatmax) ((f64Ops tr).ofInt 4)) ((f64Ops tr).abs v)) = false := by
        simp only [f64Ops_lt, f64Ops_div, f64Ops_sqrt, f64Ops_floatmax, f64Ops_ofInt, f64Ops_abs, hθ0 b, hv, Bool.or_self]
      have hc2 : (f64Ops tr).eq ((f64Ops tr).mul ((f64Ops tr).copysign (f64Ops tr).one (F64.zero b)) (F64.zero b)) (f64Ops tr).one = false := by
        simp only [f64Ops_eq, f64Ops_mul, f64Ops_copysign, f64Ops_one, mul_zero_f64 _ b (hcs_z b), heq_z_1]
      have hc3 : (f64Ops tr).eq ((f64Ops tr).mul ((f64Ops tr).copysign (f64Ops tr).one (F64.zero b)) (F64.zero b)) (f64Ops tr).zero = true := by
        simp only [f64Ops_eq, f64Ops_mul, f64Ops_copysign, f64Ops_one, f64Ops_zero, mul_zero_f64 _ b (hcs_z b), heq_z_0]
      rw [atanh_Complex_re_zero (f64Ops tr) inv_Complex_F64 (F64.zero b) v hc1 hc2 hc3]
      simp only [f64Ops_mul, f64Ops_copysign, f64Ops_one, mul_zero_f64 _ _ (hcs_z b), hsb_cs]
      cases b <;> rfl
    refine ⟨haxis s y hy, ?_⟩
    unfold atan_Complex real_Complex imag_Complex
    dsimp only
    rw [f64Ops_neg, hneg_z s, haxis (!s) y hy, hneg_z (!s)]
    cases s <;> rfl
  · intro hxy hny hiy
    have hc1 : ((f64Ops tr).lt ((f64Ops tr).div ((f64Ops tr).sqrt (f64Ops tr).floatmax) ((f64Ops tr).ofInt 4)) ((f64Ops tr).abs x) ||
                (f64Ops tr).lt ((f64Ops tr).div ((f64Ops tr).sqrt (f64Ops tr).floatmax) ((f64Ops tr).ofInt 4)) ((f64Ops tr).abs y)) = true := by
      simpa only [f64Ops_lt, f64Ops_div, f64Ops_sqrt, f64Ops_floatmax, f64Ops_ofInt, f64Ops_abs] using hxy
    have hc2 : (f64Ops tr).isnan y = false := by rw [f64Ops_isnan]; exact hny
    have hc3 : (f64Ops tr).isinf y = false := by rw [f64Ops_isinf]; exact hiy
    rw [atanh_Complex_large (f64Ops tr) inv_Complex_F64 x y hc1 hc2 hc3,
      f64Ops_copysign, f64Ops_div, f64Ops_pi, f64Ops_two]

private theorem trig_part9 (tr : F64Transcendentals) :
    let o := f64Ops tr
    let sq := sqrt_ComplexF64_tr tr
    (∀ v k, F64.isnan v = false →
        tr.ldexp (F64.neg v) k = F64.neg (tr.ldexp v k) ∧ F64.isnan (tr.ldexp v k) = false) →
    (∀ v, F64.isnan (tr.sqrt v) = false) →
    (∀ y x,
        tr.atan2 (F64.neg y) x = F64.neg (tr.atan2 y x) ∧ F64.isfinite (tr.atan2 y x) = true) →
    (∀ x, tr.asinh (F64.neg x) = F64.neg (tr.asinh x)) →
    ∀ (zr zi : F64), F64.isfinite zr = true → F64.isfinite zi = true →
      let z : ComplexF64 := ⟨zr, zi⟩
      let oneMinusZ : ComplexF64 := sub_Real_Complex F64.sub (fun _ y => y) F64.neg F64.one z
      let onePlusZ : ComplexF64 := add_Real_Complex F64.add (fun a b => (a, b)) F64.one z
      let zMinus1 : ComplexF64 := sub_Complex_Real F64.sub (fun a b => (a, b)) z F64.one
      let zPlus1 : ComplexF64 := add_Complex_Real F64.add (fun a b => (a, b)) z F64.one
      let iz : ComplexF64 := ⟨F64.neg zi, zr⟩
      let oneMinusIz : ComplexF64 := sub_Real_Complex F64.sub (fun _ y => y) F64.neg F64.one iz
      let onePlusIz : ComplexF64 := add_Real_Complex F64.add (fun a b => (a, b)) F64.one iz
      (F64.eq zr Fl64.pzero = false →
        asin_Complex o sq z =
          ⟨tr.atan2 zr (real_Complex (mul_Complex F64.mul F64.sub F64.add (sq oneMinusZ) (sq onePlusZ))),
           tr.asinh (Fl64.copysign (imag_Complex (mul_Complex F64.mul F64.sub F64.add (sq (conj_Complex F64.neg oneMinusZ)) (sq onePlusZ))) zi)⟩) ∧
      (F64.eq zi Fl64.pzero = false →
        asinh_Complex o sq z =
          ⟨tr.asinh (Fl64.copysign (imag_Complex (mul_Complex F64.mul F64.sub F64.add (sq (conj_Complex F64.neg oneMinusIz)) (sq onePlusIz))) zr),
           F64.neg (tr.atan2 (F64.neg zi) (real_Complex (mul_Complex F64.mul F64.sub F64.add (sq oneMinusIz) (sq onePlusIz))))⟩) ∧
      ((F64.eq zr zi && F64.eq zi Fl64.pzero) = false →
        acos_Complex o id sq z =
          ⟨F64.mul Fl64.two (tr.atan2 (real_Complex (sq oneMinusZ)) (real_Complex (sq onePlusZ))),
           tr.asinh (imag_Complex (mul_Complex F64.mul F64.sub F64.add (sq (conj_Complex F64.neg onePlusZ)) (sq oneMinusZ)))⟩) ∧
      acosh_Complex o sq z =
        ⟨tr.asinh (real_Complex (mul_Complex F64.mul F64.sub F64.add (sq (conj_Complex F64.neg zMinus1)) (sq zPlus1))),
         F64.mul Fl64.two (tr.atan2 (imag_Complex (sq zMinus1)) (real_Complex (sq zPlus1)))⟩ ∧
      (acos_Complex o id sq (conj_Complex F64.neg z)).re = (acos_Complex o id sq z).re ∧
      (acosh_Complex o sq (conj_Complex F64.neg z)).im = F64.neg (acosh_Complex o sq z).im ∧
      (F64.isnan (sq oneMinusZ).im = false → F64.isnan (sq onePlusZ).im = false →
        (asin_Complex o sq (conj_Complex F64.neg z)).re = (asin_Complex o sq z).re) ∧
      (F64.isnan (sq oneMinusIz).im = false → F64.isnan (sq onePlusIz).im = false →
        (asinh_Complex o sq ⟨F64.neg zr, zi⟩).im = (asinh_Complex o sq z).im) ∧
      (F64.isnan (sq (conj_Complex F64.neg zMinus1)).im = false → F64.isnan (sq zPlus1).im = false →
        acosh_Complex o sq (conj_Complex F64.neg z) = conj_Complex F64.neg (acosh_Complex o sq z)) ∧
      (let s1c := sq (conj_Complex F64.neg oneMinusZ)
       let s2 := sq onePlusZ
       F64.isfinite s1c.re = true → F64.isfinite s1c.im = true →
       F64.isfinite s2.re = true → F64.isfinite s2.im = true →
       F64.isfinite (F64.mul s1c.re s2.im) = true → F64.isfinite (F64.mul s1c.im s2.re) = true →
       F64.isnan (sq oneMinusZ).im = false →
        asin_Complex o sq (conj_Complex F64.neg z) = conj_Complex F64.neg (asin_Complex o sq z)) ∧
      (let s1c := sq (conj_Complex F64.neg oneMinusIz)
       let s2 := sq onePlusIz
       F64.isfinite s1c.re = true → F64.isfinite s1c.im = true →
       F64.isfinite s2.re = true → F64.isfinite s2.im = true →
       F64.isfinite (F64.mul s1c.re s2.im) = true → F64.isfinite (F64.mul s1c.im s2.re) = true →
       F64.isnan (sq oneMinusIz).im = false →
        asinh_Complex o sq ⟨F64.neg zr, zi⟩ = ⟨F64.neg (asinh_Complex o sq z).re, (asinh_Complex o sq z).im⟩) := by
  dsimp only
  intro hld hsq hatan hasinh_odd
  have hasin_laws : ∀ (zr zi : F64), F64.isfinite zr = true → F64.isfinite zi = true →
      let z : ComplexF64 := ⟨zr, zi⟩
      let oneMinusZ : ComplexF64 := sub_Real_Complex F64.sub (fun _ y => y) F64.neg F64.one z
      let onePlusZ : ComplexF64 := add_Real_Complex F64.add (fun a b => (a, b)) F64.one z
      let sq := sqrt_ComplexF64_tr tr
      (F64.isnan (sq oneMinusZ).im = false → F64.isnan (sq onePlusZ).im = false →
        (asin_Complex (f64Ops tr) sq (conj_Complex F64.neg z)).re = (asin_Complex (f64Ops tr) sq z).re) ∧
      (let s1c := sq (conj_Complex F64.neg oneMinusZ)
       let s2 := sq onePlusZ
       F64.isfinite s1c.re = true → F64.isfinite s1c.im = true →
       F64.isfinite s2.re = true → F64.isfinite s2.im = true →
       F64.isfinite (F64.mul s1c.re s2.im) = true → F64.isfinite (F64.mul s1c.im s2.re) = true →
       F64.isnan (sq oneMinusZ).im = false →
        asin_Complex (f64Ops tr) sq (conj_Complex F64.neg z) =
          conj_Complex F64.neg (asin_Complex (f64Ops tr) sq z)) := by
    intro zr zi hzr hzi
    dsimp only
    have hizr : F64.isinf zr = false := by
      rw [isfinite_iff_not_nan_not_inf] at hzr; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hzr; exact hzr.2
    have hnzi : F64.isnan zi = false := by
      rw [isfinite_iff_not_nan_not_inf] at hzi; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hzi; exact hzi.1
    have ho_izr : (f64Ops tr).isinf zr = false := by rw [f64Ops_isinf]; exact hizr
    have ho_fzr : (f64Ops tr).isfinite zr = true := by rw [f64Ops_isfinite]; exact hzr
    have hfin1 := asin_Complex_finite (f64Ops tr) (sqrt_ComplexF64_tr tr) zr zi ho_izr ho_fzr
    have hfin2 := asin_Complex_finite (f64Ops tr) (sqrt_ComplexF64_tr tr) zr (F64.neg zi) ho_izr ho_fzr
    dsimp only at hfin1 hfin2
    have hsq_1m :
        sqrt_ComplexF64_tr tr (sub_Real_Complex F64.sub (fun _ y => y) F64.neg F64.one ⟨zr, F64.neg zi⟩) =
        conj_Complex F64.neg (sqrt_ComplexF64_tr tr (sub_Real_Complex F64.sub (fun _ y => y) F64.neg F64.one ⟨zr, zi⟩)) := by
      have hn : F64.isnan (F64.neg zi) = false := by rw [isnan_neg]; exact hnzi
      exact sqrt_ComplexF64_tr_conj tr hld hsq (F64.sub F64.one zr) (F64.neg zi) hn
    have hsq_1p :
        sqrt_ComplexF64_tr tr (add_Real_Complex F64.add (fun a b => (a, b)) F64.one ⟨zr, F64.neg zi⟩) =
        conj_Complex F64.neg (sqrt_ComplexF64_tr tr (add_Real_Complex F64.add (fun a b => (a, b)) F64.one ⟨zr, zi⟩)) :=
      sqrt_ComplexF64_tr_conj tr hld hsq (F64.add F64.one zr) zi hnzi
    have h_1mc :
        sqrt_ComplexF64_tr tr (conj_Complex F64.neg (sub_Real_Complex F64.sub (fun _ y => y) F64.neg F64.one ⟨zr, F64.neg zi⟩)) =
        conj_Complex F64.neg (sqrt_ComplexF64_tr tr (conj_Complex F64.neg (sub_Real_Complex F64.sub (fun _ y => y) F64.neg F64.one ⟨zr, zi⟩))) := by
      change sqrt_ComplexF64_tr tr (conj_Complex F64.neg ⟨F64.sub F64.one zr, F64.neg (F64.neg zi)⟩) =
        conj_Complex F64.neg (sqrt_ComplexF64_tr tr ⟨F64.sub F64.one zr, F64.neg (F64.neg zi)⟩)
      exact sqrt_ComplexF64_tr_conj tr hld hsq _ _ (by rw [neg_neg_f64]; exact hnzi)
    have hre_law :
        F64.isnan (sqrt_ComplexF64_tr tr (sub_Real_Complex F64.sub (fun _ y => y) F64.neg F64.one ⟨zr, zi⟩)).im = false →
        F64.isnan (sqrt_ComplexF64_tr tr (add_Real_Complex F64.add (fun a b => (a, b)) F64.one ⟨zr, zi⟩)).im = false →
        (asin_Complex (f64Ops tr) (sqrt_ComplexF64_tr tr) (conj_Complex F64.neg ⟨zr, zi⟩)).re =
          (asin_Complex (f64Ops tr) (sqrt_ComplexF64_tr tr) ⟨zr, zi⟩).re := by
      intro hu hv
      change (asin_Complex (f64Ops tr) (sqrt_ComplexF64_tr tr) ⟨zr, F64.neg zi⟩).re = _
      rw [hfin1, hfin2]
      change (if F64.eq zr Fl64.pzero then zr else tr.atan2 zr
        (real_Complex (mul_Complex F64.mul F64.sub F64.add
          (sqrt_ComplexF64_tr tr (sub_Real_Complex F64.sub (fun _ y => y) F64.neg F64.one ⟨zr, F64.neg zi⟩))
          (sqrt_ComplexF64_tr tr (add_Real_Complex F64.add (fun a b => (a, b)) F64.one ⟨zr, F64.neg zi⟩))))) = _
      rw [hsq_1m, hsq_1p, mul_Complex_conj_re _ _ hu hv]
      rfl
    refine ⟨hre_law, ?_⟩
    intro h1r h1i h2r h2i hp1 hp2 hu
    have hv : F64.isnan (sqrt_ComplexF64_tr tr (add_Real_Complex F64.add (fun a b => (a, b)) F64.one ⟨zr, zi⟩)).im = false := by
      rw [isfinite_iff_not_nan_not_inf] at h2i; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2i; exact h2i.1
    have hre := hre_law hu hv
    have him :
        (asin_Complex (f64Ops tr) (sqrt_ComplexF64_tr tr) (conj_Complex F64.neg ⟨zr, zi⟩)).im =
          F64.neg (asin_Complex (f64Ops tr) (sqrt_ComplexF64_tr tr) ⟨zr, zi⟩).im := by
      change (asin_Complex (f64Ops tr) (sqrt_ComplexF64_tr tr) ⟨zr, F64.neg zi⟩).im = _
      rw [hfin1, hfin2]
      change tr.asinh (Fl64.copysign (imag_Complex (mul_Complex F64.mul F64.sub F64.add
        (sqrt_ComplexF64_tr tr (conj_Complex F64.neg (sub_Real_Complex F64.sub (fun _ y => y) F64.neg F64.one ⟨zr, F64.neg zi⟩)))
        (sqrt_ComplexF64_tr tr (add_Real_Complex F64.add (fun a b => (a, b)) F64.one ⟨zr, F64.neg zi⟩)))) (F64.neg zi)) = _
      rw [h_1mc, hsq_1p]
      have habs := mul_Complex_conj_im_abs _ _ h1r h1i h2r h2i hp1 hp2
      rw [copysign_eq_of_abs_eq _ _ (F64.neg zi) habs, ← neg_copysign_neg, neg_neg_f64, hasinh_odd]
      rfl
    cases h_lhs : asin_Complex (f64Ops tr) (sqrt_ComplexF64_tr tr) (conj_Complex F64.neg ⟨zr, zi⟩) with
    | mk rl il =>
      cases h_rhs : asin_Complex (f64Ops tr) (sqrt_ComplexF64_tr tr) ⟨zr, zi⟩ with
      | mk rr ir =>
        rw [h_lhs, h_rhs] at hre him
        dsimp only at hre him
        simp [conj_Complex, real_Complex, imag_Complex, hre, him]
  intro zr zi hzr hzi
  have hnzr : F64.isnan zr = false := by
    rw [isfinite_iff_not_nan_not_inf] at hzr; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hzr; exact hzr.1
  have hizr : F64.isinf zr = false := by
    rw [isfinite_iff_not_nan_not_inf] at hzr; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hzr; exact hzr.2
  have hnzi : F64.isnan zi = false := by
    rw [isfinite_iff_not_nan_not_inf] at hzi; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hzi; exact hzi.1
  have hizi : F64.isinf zi = false := by
    rw [isfinite_iff_not_nan_not_inf] at hzi; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hzi; exact hzi.2
  have hzr_inf : F64.eq zr Fl64.inf = false :=
    eq_inf_false_of_isinf_false zr Fl64.inf hizr (by decide) (by decide)
  have hzr_ninf : F64.eq zr Fl64.ninf = false :=
    eq_inf_false_of_isinf_false zr Fl64.ninf hizr (by decide) (by decide)
  have ho_izr : (f64Ops tr).isinf zr = false := by rw [f64Ops_isinf]; exact hizr
  have ho_fzr : (f64Ops tr).isfinite zr = true := by rw [f64Ops_isfinite]; exact hzr
  have ho_nzr : (f64Ops tr).isnan zr = false := by rw [f64Ops_isnan]; exact hnzr
  have ho_nzi : (f64Ops tr).isnan zi = false := by rw [f64Ops_isnan]; exact hnzi
  have ho_nnzi : (f64Ops tr).isnan (F64.neg zi) = false := by rw [f64Ops_isnan, isnan_neg]; exact hnzi
  have ho_inf : (f64Ops tr).eq zr (f64Ops tr).inf = false := by rw [f64Ops_eq, f64Ops_inf]; exact hzr_inf
  have ho_ninf : (f64Ops tr).eq zr (f64Ops tr).ninf = false := by rw [f64Ops_eq, f64Ops_ninf]; exact hzr_ninf
  have ho_inzi : (f64Ops tr).isinf (F64.neg zi) = false := by rw [f64Ops_isinf, isinf_neg]; exact hizi
  have ho_fnzi : (f64Ops tr).isfinite (F64.neg zi) = true := by rw [f64Ops_isfinite, isfinite_neg]; exact hzi
  have h1 : F64.eq zr Fl64.pzero = false →
      asin_Complex (f64Ops tr) (sqrt_ComplexF64_tr tr) ⟨zr, zi⟩ =
        ⟨tr.atan2 zr (real_Complex (mul_Complex F64.mul F64.sub F64.add (sqrt_ComplexF64_tr tr (sub_Real_Complex F64.sub (fun _ y => y) F64.neg F64.one ⟨zr, zi⟩)) (sqrt_ComplexF64_tr tr (add_Real_Complex F64.add (fun a b => (a, b)) F64.one ⟨zr, zi⟩)))),
         tr.asinh (Fl64.copysign (imag_Complex (mul_Complex F64.mul F64.sub F64.add (sqrt_ComplexF64_tr tr (conj_Complex F64.neg (sub_Real_Complex F64.sub (fun _ y => y) F64.neg F64.one ⟨zr, zi⟩))) (sqrt_ComplexF64_tr tr (add_Real_Complex F64.add (fun a b => (a, b)) F64.one ⟨zr, zi⟩)))) zi)⟩ := by
    intro hzr0
    have ho_zr0 : (f64Ops tr).eq zr (f64Ops tr).zero = false := by rw [f64Ops_eq, f64Ops_zero]; exact hzr0
    have hgen := asin_Complex_general (f64Ops tr) (sqrt_ComplexF64_tr tr) zr zi ho_izr ho_zr0 ho_fzr
    dsimp only at hgen
    rw [hgen]
    simp only [f64Ops_atan2, f64Ops_mul, f64Ops_sub, f64Ops_add, f64Ops_neg, f64Ops_one, f64Ops_asinh, f64Ops_copysign]
  have h2 : F64.eq zi Fl64.pzero = false →
      asinh_Complex (f64Ops tr) (sqrt_ComplexF64_tr tr) ⟨zr, zi⟩ =
        ⟨tr.asinh (Fl64.copysign (imag_Complex (mul_Complex F64.mul F64.sub F64.add (sqrt_ComplexF64_tr tr (conj_Complex F64.neg (sub_Real_Complex F64.sub (fun _ y => y) F64.neg F64.one ⟨F64.neg zi, zr⟩))) (sqrt_ComplexF64_tr tr (add_Real_Complex F64.add (fun a b => (a, b)) F64.one ⟨F64.neg zi, zr⟩)))) zr),
         F64.neg (tr.atan2 (F64.neg zi) (real_Complex (mul_Complex F64.mul F64.sub F64.add (sqrt_ComplexF64_tr tr (sub_Real_Complex F64.sub (fun _ y => y) F64.neg F64.one ⟨F64.neg zi, zr⟩)) (sqrt_ComplexF64_tr tr (add_Real_Complex F64.add (fun a b => (a, b)) F64.one ⟨F64.neg zi, zr⟩)))))⟩ := by
    intro hzi0
    have ho_nzi0 : (f64Ops tr).eq (F64.neg zi) (f64Ops tr).zero = false := by
      rw [f64Ops_eq, f64Ops_zero, eq_zero_neg]; exact hzi0
    have hgen := asin_Complex_general (f64Ops tr) (sqrt_ComplexF64_tr tr) (F64.neg zi) zr ho_inzi ho_nzi0 ho_fnzi
    dsimp only at hgen
    unfold asinh_Complex real_Complex imag_Complex
    dsimp only
    rw [f64Ops_neg, hgen]
    simp only [f64Ops_atan2, f64Ops_mul, f64Ops_sub, f64Ops_add, f64Ops_neg, f64Ops_one, f64Ops_asinh, f64Ops_copysign,
      real_Complex, imag_Complex]
  have h3 : (F64.eq zr zi && F64.eq zi Fl64.pzero) = false →
      acos_Complex (f64Ops tr) id (sqrt_ComplexF64_tr tr) ⟨zr, zi⟩ =
        ⟨F64.mul Fl64.two (tr.atan2 (real_Complex (sqrt_ComplexF64_tr tr (sub_Real_Complex F64.sub (fun _ y => y) F64.neg F64.one ⟨zr, zi⟩))) (real_Complex (sqrt_ComplexF64_tr tr (add_Real_Complex F64.add (fun a b => (a, b)) F64.one ⟨zr, zi⟩)))),
         tr.asinh (imag_Complex (mul_Complex F64.mul F64.sub F64.add (sqrt_ComplexF64_tr tr (conj_Complex F64.neg (add_Real_Complex F64.add (fun a b => (a, b)) F64.one ⟨zr, zi⟩))) (sqrt_ComplexF64_tr tr (sub_Real_Complex F64.sub (fun _ y => y) F64.neg F64.one ⟨zr, zi⟩))))⟩ := by
    intro hzz0
    have ho_zz0 : ((f64Ops tr).eq zr zi && (f64Ops tr).eq zi (f64Ops tr).zero) = false := by
      rw [f64Ops_eq, f64Ops_zero]; exact hzz0
    have hgen := acos_Complex_general (f64Ops tr) (sqrt_ComplexF64_tr tr) zr zi ho_nzr ho_nzi ho_zz0 ho_inf ho_ninf ho_izr
    dsimp only at hgen
    rw [hgen]
    simp only [f64Ops_mul, f64Ops_two, f64Ops_atan2, f64Ops_sub, f64Ops_add, f64Ops_neg, f64Ops_one, f64Ops_asinh]
  have h4 :
      acosh_Complex (f64Ops tr) (sqrt_ComplexF64_tr tr) ⟨zr, zi⟩ =
        ⟨tr.asinh (real_Complex (mul_Complex F64.mul F64.sub F64.add (sqrt_ComplexF64_tr tr (conj_Complex F64.neg (sub_Complex_Real F64.sub (fun a b => (a, b)) ⟨zr, zi⟩ F64.one))) (sqrt_ComplexF64_tr tr (add_Complex_Real F64.add (fun a b => (a, b)) ⟨zr, zi⟩ F64.one)))),
         F64.mul Fl64.two (tr.atan2 (imag_Complex (sqrt_ComplexF64_tr tr (sub_Complex_Real F64.sub (fun a b => (a, b)) ⟨zr, zi⟩ F64.one))) (real_Complex (sqrt_ComplexF64_tr tr (add_Complex_Real F64.add (fun a b => (a, b)) ⟨zr, zi⟩ F64.one))))⟩ := by
    have hgen := acosh_Complex_general (f64Ops tr) (sqrt_ComplexF64_tr tr) zr zi ho_nzr ho_nzi ho_ninf ho_izr
    dsimp only at hgen
    rw [hgen]
    simp only [f64Ops_asinh, f64Ops_mul, f64Ops_sub, f64Ops_add, f64Ops_neg, f64Ops_one, f64Ops_two, f64Ops_atan2]
  have hsq_1m :
      sqrt_ComplexF64_tr tr (sub_Real_Complex F64.sub (fun _ y => y) F64.neg F64.one ⟨zr, F64.neg zi⟩) =
      conj_Complex F64.neg (sqrt_ComplexF64_tr tr (sub_Real_Complex F64.sub (fun _ y => y) F64.neg F64.one ⟨zr, zi⟩)) := by
    have hn : F64.isnan (F64.neg zi) = false := by rw [isnan_neg]; exact hnzi
    exact sqrt_ComplexF64_tr_conj tr hld hsq (F64.sub F64.one zr) (F64.neg zi) hn
  have hsq_1p :
      sqrt_ComplexF64_tr tr (add_Real_Complex F64.add (fun a b => (a, b)) F64.one ⟨zr, F64.neg zi⟩) =
      conj_Complex F64.neg (sqrt_ComplexF64_tr tr (add_Real_Complex F64.add (fun a b => (a, b)) F64.one ⟨zr, zi⟩)) :=
    sqrt_ComplexF64_tr_conj tr hld hsq (F64.add F64.one zr) zi hnzi
  have hsq_m1 :
      sqrt_ComplexF64_tr tr (sub_Complex_Real F64.sub (fun a b => (a, b)) ⟨zr, F64.neg zi⟩ F64.one) =
      conj_Complex F64.neg (sqrt_ComplexF64_tr tr (sub_Complex_Real F64.sub (fun a b => (a, b)) ⟨zr, zi⟩ F64.one)) :=
    sqrt_ComplexF64_tr_conj tr hld hsq (F64.sub zr F64.one) zi hnzi
  have hsq_p1 :
      sqrt_ComplexF64_tr tr (add_Complex_Real F64.add (fun a b => (a, b)) ⟨zr, F64.neg zi⟩ F64.one) =
      conj_Complex F64.neg (sqrt_ComplexF64_tr tr (add_Complex_Real F64.add (fun a b => (a, b)) ⟨zr, zi⟩ F64.one)) :=
    sqrt_ComplexF64_tr_conj tr hld hsq (F64.add F64.one zr) zi hnzi
  have hacos_re :
      (acos_Complex (f64Ops tr) id (sqrt_ComplexF64_tr tr) (conj_Complex F64.neg ⟨zr, zi⟩)).re =
      (acos_Complex (f64Ops tr) id (sqrt_ComplexF64_tr tr) ⟨zr, zi⟩).re := by
    by_cases hzz0 : (F64.eq zr zi && F64.eq zi Fl64.pzero) = true
    · have hzz0_c : (F64.eq zr (F64.neg zi) && F64.eq (F64.neg zi) Fl64.pzero) = true := by
        rw [eq_conj_zero_iff zr zi hnzi]; exact hzz0
      simp only [Bool.and_eq_true] at hzz0 hzz0_c
      have ha1 := acos_Complex_zero_zero (f64Ops tr) (sqrt_ComplexF64_tr tr) zr zi ho_nzr ho_nzi
        (by rw [f64Ops_eq]; exact hzz0.1) (by rw [f64Ops_eq, f64Ops_zero]; exact hzz0.2)
      have ha2 := acos_Complex_zero_zero (f64Ops tr) (sqrt_ComplexF64_tr tr) zr (F64.neg zi) ho_nzr ho_nnzi
        (by rw [f64Ops_eq]; exact hzz0_c.1) (by rw [f64Ops_eq, f64Ops_zero]; exact hzz0_c.2)
      change (acos_Complex (f64Ops tr) id (sqrt_ComplexF64_tr tr) ⟨zr, F64.neg zi⟩).re = _
      rw [ha1, ha2]
    · have hzz0_f : (F64.eq zr zi && F64.eq zi Fl64.pzero) = false := Bool.eq_false_iff.mpr hzz0
      have hzz0_cf : ((f64Ops tr).eq zr (F64.neg zi) && (f64Ops tr).eq (F64.neg zi) (f64Ops tr).zero) = false := by
        rw [f64Ops_eq, f64Ops_zero, eq_conj_zero_iff zr zi hnzi]; exact hzz0_f
      have ha2 := acos_Complex_general (f64Ops tr) (sqrt_ComplexF64_tr tr) zr (F64.neg zi)
        ho_nzr ho_nnzi hzz0_cf ho_inf ho_ninf ho_izr
      dsimp only at ha2
      change (acos_Complex (f64Ops tr) id (sqrt_ComplexF64_tr tr) ⟨zr, F64.neg zi⟩).re = _
      rw [h3 hzz0_f, ha2]
      simp only [f64Ops_mul, f64Ops_two, f64Ops_atan2, f64Ops_sub, f64Ops_add, f64Ops_neg, f64Ops_one,
        hsq_1m, hsq_1p, conj_Complex, real_Complex]
  have hacosh_conj_eq :
      acosh_Complex (f64Ops tr) (sqrt_ComplexF64_tr tr) (conj_Complex F64.neg ⟨zr, zi⟩) =
        ⟨tr.asinh (real_Complex (mul_Complex F64.mul F64.sub F64.add
            (conj_Complex F64.neg (sqrt_ComplexF64_tr tr (conj_Complex F64.neg (sub_Complex_Real F64.sub (fun a b => (a, b)) ⟨zr, zi⟩ F64.one))))
            (conj_Complex F64.neg (sqrt_ComplexF64_tr tr (add_Complex_Real F64.add (fun a b => (a, b)) ⟨zr, zi⟩ F64.one))))),
         F64.neg (F64.mul Fl64.two (tr.atan2 (imag_Complex (sqrt_ComplexF64_tr tr (sub_Complex_Real F64.sub (fun a b => (a, b)) ⟨zr, zi⟩ F64.one)))
            (real_Complex (sqrt_ComplexF64_tr tr (add_Complex_Real F64.add (fun a b => (a, b)) ⟨zr, zi⟩ F64.one)))))⟩ := by
    have hgen := acosh_Complex_general (f64Ops tr) (sqrt_ComplexF64_tr tr) zr (F64.neg zi) ho_nzr ho_nnzi ho_ninf ho_izr
    dsimp only at hgen
    change acosh_Complex (f64Ops tr) (sqrt_ComplexF64_tr tr) ⟨zr, F64.neg zi⟩ = _
    rw [hgen]
    have h_m1c :
        sqrt_ComplexF64_tr tr (conj_Complex F64.neg (sub_Complex_Real F64.sub (fun a b => (a, b)) ⟨zr, F64.neg zi⟩ F64.one)) =
        conj_Complex F64.neg (sqrt_ComplexF64_tr tr (conj_Complex F64.neg (sub_Complex_Real F64.sub (fun a b => (a, b)) ⟨zr, zi⟩ F64.one))) := by
      change sqrt_ComplexF64_tr tr (conj_Complex F64.neg ⟨F64.sub zr F64.one, F64.neg zi⟩) =
        conj_Complex F64.neg (sqrt_ComplexF64_tr tr ⟨F64.sub zr F64.one, F64.neg zi⟩)
      exact sqrt_ComplexF64_tr_conj tr hld hsq (F64.sub zr F64.one) (F64.neg zi) (by rw [isnan_neg]; exact hnzi)
    simp only [f64Ops_asinh, f64Ops_mul, f64Ops_sub, f64Ops_add, f64Ops_neg, f64Ops_one, f64Ops_two, f64Ops_atan2]
    rw [h_m1c, hsq_p1, hsq_m1]
    dsimp only [real_Complex, imag_Complex, conj_Complex]
    rw [(hatan _ _).1, mul_neg_right_of_finite Fl64.two _ (by decide) (hatan _ _).2]
  have hacosh_im :
      (acosh_Complex (f64Ops tr) (sqrt_ComplexF64_tr tr) (conj_Complex F64.neg ⟨zr, zi⟩)).im =
      F64.neg (acosh_Complex (f64Ops tr) (sqrt_ComplexF64_tr tr) ⟨zr, zi⟩).im := by
    rw [hacosh_conj_eq, h4]
  have hacosh_full :
      F64.isnan (sqrt_ComplexF64_tr tr (conj_Complex F64.neg (sub_Complex_Real F64.sub (fun a b => (a, b)) ⟨zr, zi⟩ F64.one))).im = false →
      F64.isnan (sqrt_ComplexF64_tr tr (add_Complex_Real F64.add (fun a b => (a, b)) ⟨zr, zi⟩ F64.one)).im = false →
      acosh_Complex (f64Ops tr) (sqrt_ComplexF64_tr tr) (conj_Complex F64.neg ⟨zr, zi⟩) =
        conj_Complex F64.neg (acosh_Complex (f64Ops tr) (sqrt_ComplexF64_tr tr) ⟨zr, zi⟩) := by
    intro hu hv
    rw [hacosh_conj_eq, h4, mul_Complex_conj_re _ _ hu hv]
    rfl
  have hasin_both := hasin_laws zr zi hzr hzi
  have hasinh_both := hasin_laws (F64.neg zi) zr (by rw [isfinite_neg]; exact hzi) hzr
  dsimp only at hasin_both hasinh_both
  have hasinh_im :
      F64.isnan (sqrt_ComplexF64_tr tr (sub_Real_Complex F64.sub (fun _ y => y) F64.neg F64.one ⟨F64.neg zi, zr⟩)).im = false →
      F64.isnan (sqrt_ComplexF64_tr tr (add_Real_Complex F64.add (fun a b => (a, b)) F64.one ⟨F64.neg zi, zr⟩)).im = false →
      (asinh_Complex (f64Ops tr) (sqrt_ComplexF64_tr tr) ⟨F64.neg zr, zi⟩).im =
        (asinh_Complex (f64Ops tr) (sqrt_ComplexF64_tr tr) ⟨zr, zi⟩).im := by
    intro hu hv
    unfold asinh_Complex real_Complex imag_Complex
    dsimp only
    rw [f64Ops_neg]
    exact congrArg F64.neg (hasinh_both.1 hu hv)
  have hasinh_full :
      let oneMinusIz : ComplexF64 := sub_Real_Complex F64.sub (fun _ y => y) F64.neg F64.one ⟨F64.neg zi, zr⟩
      let onePlusIz : ComplexF64 := add_Real_Complex F64.add (fun a b => (a, b)) F64.one ⟨F64.neg zi, zr⟩
      let s1c := sqrt_ComplexF64_tr tr (conj_Complex F64.neg oneMinusIz)
      let s2 := sqrt_ComplexF64_tr tr onePlusIz
      F64.isfinite s1c.re = true → F64.isfinite s1c.im = true →
      F64.isfinite s2.re = true → F64.isfinite s2.im = true →
      F64.isfinite (F64.mul s1c.re s2.im) = true → F64.isfinite (F64.mul s1c.im s2.re) = true →
      F64.isnan (sqrt_ComplexF64_tr tr oneMinusIz).im = false →
      asinh_Complex (f64Ops tr) (sqrt_ComplexF64_tr tr) ⟨F64.neg zr, zi⟩ =
        ⟨F64.neg (asinh_Complex (f64Ops tr) (sqrt_ComplexF64_tr tr) ⟨zr, zi⟩).re,
         (asinh_Complex (f64Ops tr) (sqrt_ComplexF64_tr tr) ⟨zr, zi⟩).im⟩ := by
    dsimp only
    intro h1r h1i h2r h2i hp1 hp2 hu
    have hconj := hasinh_both.2 h1r h1i h2r h2i hp1 hp2 hu
    unfold asinh_Complex real_Complex imag_Complex
    dsimp only
    rw [f64Ops_neg]
    change (⟨(asin_Complex (f64Ops tr) (sqrt_ComplexF64_tr tr) (conj_Complex F64.neg ⟨F64.neg zi, zr⟩)).im,
             F64.neg (asin_Complex (f64Ops tr) (sqrt_ComplexF64_tr tr) (conj_Complex F64.neg ⟨F64.neg zi, zr⟩)).re⟩ : ComplexF64) = _
    rw [hconj]
    rfl
  exact ⟨h1, h2, h3, h4, hacos_re, hacosh_im, hasin_both.1, hasinh_im, hacosh_full, hasin_both.2, hasinh_full⟩

def overflowWitnessCalls : F64Transcendentals where
  sincos := fun x => (x, F64.one)
  sincospi := fun x => (x, F64.one)
  tan := id
  asin := id
  acos := id
  atan := id
  atan2 := fun x _ => x
  sinh := id
  cosh := fun _ => F64.one
  tanh := id
  asinh := fun _ => F64.ofInt 711
  acosh := id
  atanh := id
  exp := id
  expm1 := id
  exp2 := id
  exp10 := id
  log := id
  log1p := id
  pow := F64.mul
  sqrt := fun _ => F64.ofInt 32
  ldexp := fun x _ => x
  exponent := fun _ => 0

theorem trigHyperbolicIdentities_refuted : ¬ TrigHyperbolicIdentities := by
  intro claim
  have parity : ∀ x : F64, F64.isnan x = false →
      overflowWitnessCalls.sincos (F64.neg x) =
        (F64.neg (overflowWitnessCalls.sincos x).1, (overflowWitnessCalls.sincos x).2) ∧
      overflowWitnessCalls.sincospi (F64.neg x) =
        (F64.neg (overflowWitnessCalls.sincospi x).1, (overflowWitnessCalls.sincospi x).2) ∧
      overflowWitnessCalls.sinh (F64.neg x) = F64.neg (overflowWitnessCalls.sinh x) ∧
      overflowWitnessCalls.cosh (F64.neg x) = overflowWitnessCalls.cosh x ∧
      overflowWitnessCalls.tan (F64.neg x) = F64.neg (overflowWitnessCalls.tan x) ∧
      F64.isnan (overflowWitnessCalls.tan x) = false := by
    intro x hx
    exact ⟨rfl, rfl, rfl, rfl, rfl, hx⟩
  have root : F64.lt (F64.div (overflowWitnessCalls.sqrt F64.floatmax) (F64.ofInt 4)) F64.one = false :=
    by decide
  have rootZero : ∀ s : Bool, F64.lt (F64.div (overflowWitnessCalls.sqrt F64.floatmax) (F64.ofInt 4))
      (F64.abs (F64.zero s)) = false := by intro s; cases s <;> decide
  have large : F64.lt (overflowWitnessCalls.asinh (F64.prevfloat Fl64.inf))
      (F64.mul (F64.ofInt 4) (F64.abs (F64.ofInt 200))) = true := by decide
  obtain ⟨w, _, hret, _⟩ := (claim overflowWitnessCalls parity root rootZero).2.2.2.2.1
      F64.floatmax (F64.ofInt 200) large (by decide)
  have incompatible := (tanhImaginaryDoubleOverflow_witness overflowWitnessCalls large).symm.trans hret
  cases incompatible



open JuliaLean.Reasonable

def TrigHyperbolicIdentitiesReasonable : Prop :=
  ∀ (tr : F64Transcendentals),
    (∀ x : F64, F64.isnan x = false →
      tr.sincos (F64.neg x) = (F64.neg (tr.sincos x).1, (tr.sincos x).2) ∧
      tr.sincospi (F64.neg x) = (F64.neg (tr.sincospi x).1, (tr.sincospi x).2) ∧
      tr.sinh (F64.neg x) = F64.neg (tr.sinh x) ∧
      tr.cosh (F64.neg x) = tr.cosh x ∧
      tr.tan (F64.neg x) = F64.neg (tr.tan x) ∧
      F64.isnan (tr.tan x) = false) →
    let o := f64Ops tr
    let sq := sqrt_ComplexF64_tr tr
    let θ := F64.div (tr.sqrt F64.floatmax) (F64.ofInt 4)
    F64.lt θ F64.one = false →
    (∀ s : Bool, F64.lt θ (F64.abs (F64.zero s)) = false) →
    (∀ (theta zr zi : F64), ReasonableF64 theta → ReasonableF64 zr → ReasonableF64 zi → F64.isnan theta = false → F64.isnan zr = false →
      cis_Real o.sincosResult (F64.neg theta) = (cis_Real o.sincosResult theta).map (conj_Complex F64.neg) ∧
      cispi_Real o.sincospiResult (F64.neg theta) = (cispi_Real o.sincospiResult theta).map (conj_Complex F64.neg) ∧
      (cis_Complex F64.neg o.exp o.sincosResult F64.mul ⟨F64.neg zr, zi⟩).map Complex.re =
        (cis_Complex F64.neg o.exp o.sincosResult F64.mul ⟨zr, zi⟩).map Complex.re ∧
      (cispi_Complex Fl64.pi F64.mul F64.neg o.exp o.sincospiResult F64.mul ⟨F64.neg zr, zi⟩).map Complex.re =
        (cispi_Complex Fl64.pi F64.mul F64.neg o.exp o.sincospiResult F64.mul ⟨zr, zi⟩).map Complex.re) ∧
    (∀ (zr zi : F64), ReasonableF64 zr → ReasonableF64 zi →
      sinh_Complex o id ⟨zr, zi⟩ = ⟨(sin_Complex o id ⟨zi, zr⟩).im, (sin_Complex o id ⟨zi, zr⟩).re⟩ ∧
      cosh_Complex o F64.neg id ⟨zr, zi⟩ = cos_Complex o id ⟨zi, F64.neg zr⟩) ∧
    (∀ (s : Bool) (zi : F64), ReasonableF64 zi → F64.isnan zi = false →
      let zr := F64.zero s
      sin_Complex o id ⟨zr, zi⟩ = ⟨zr, tr.sinh zi⟩ ∧
      sin_Complex o id (neg_Complex F64.neg ⟨zr, zi⟩) = neg_Complex F64.neg (sin_Complex o id ⟨zr, zi⟩) ∧
      sin_Complex o id (conj_Complex F64.neg ⟨zr, zi⟩) = conj_Complex F64.neg (sin_Complex o id ⟨zr, zi⟩) ∧
      cos_Complex o id ⟨zr, zi⟩ = ⟨tr.cosh zi, F64.neg (Fl64.flipsign zr zi)⟩ ∧
      cos_Complex o id (neg_Complex F64.neg ⟨zr, zi⟩) = cos_Complex o id ⟨zr, zi⟩ ∧
      cos_Complex o id (conj_Complex F64.neg ⟨zr, zi⟩) = conj_Complex F64.neg (cos_Complex o id ⟨zr, zi⟩) ∧
      sinh_Complex o id ⟨zi, zr⟩ = ⟨tr.sinh zi, zr⟩ ∧
      (cosh_Complex o F64.neg id ⟨zi, zr⟩).re = tr.cosh zi ∧
      F64.iszero (cosh_Complex o F64.neg id ⟨zi, zr⟩).im = true) ∧
    (∀ (zr zi : F64), ReasonableF64 zr → ReasonableF64 zi → F64.isnan zr = false → F64.isnan zi = false →
      (sin_Complex o id (conj_Complex F64.neg ⟨zr, zi⟩)).re = (sin_Complex o id ⟨zr, zi⟩).re ∧
      (cos_Complex o id (conj_Complex F64.neg ⟨zr, zi⟩)).re = (cos_Complex o id ⟨zr, zi⟩).re ∧
      (tanh_Complex o id (conj_Complex F64.neg ⟨zr, zi⟩)).map Complex.re =
        (tanh_Complex o id ⟨zr, zi⟩).map Complex.re ∧
      (tan_Complex o F64.neg id ⟨F64.neg zr, zi⟩).map Complex.im =
        (tan_Complex o F64.neg id ⟨zr, zi⟩).map Complex.im) ∧
    (∀ (zr zi : F64), ReasonableF64 zr → ReasonableF64 zi →
      F64.lt (o.asinh (o.prevfloat o.inf)) (F64.mul (F64.ofInt 4) (F64.abs zi)) = true →
      F64.isnan zi = false →
      ∃ w v, tanh_Complex o id ⟨zi, zr⟩ = .ok w ∧
        w.re = Fl64.copysign F64.one zi ∧ F64.iszero w.im = true ∧
        tan_Complex o F64.neg id ⟨zr, zi⟩ = .ok v ∧
        F64.iszero v.re = true ∧ v.im = Fl64.copysign F64.one zi) ∧
    (∀ (s : Bool) (zi : F64), ReasonableF64 zi → F64.isinf zi = false →
      (asin_Complex o sq ⟨F64.zero s, zi⟩).re = F64.zero s ∧
      (asinh_Complex o sq ⟨zi, F64.zero s⟩).im = F64.zero s) ∧
    (∀ (sr si : Bool),
      let zr := F64.inf sr
      let zi := F64.inf si
      sin_Complex o id ⟨zr, F64.zero si⟩ = ⟨F64.nan, F64.zero si⟩ ∧
      sin_Complex o id ⟨zr, zi⟩ = ⟨F64.nan, zi⟩ ∧
      cos_Complex o id ⟨zr, F64.zero si⟩ = ⟨F64.nan, F64.zero (sr == si)⟩ ∧
      cos_Complex o id ⟨zr, zi⟩ = ⟨Fl64.inf, F64.nan⟩ ∧
      (asin_Complex o sq ⟨zr, zi⟩).im = zi ∧
      F64.signbit (asin_Complex o sq ⟨zr, zi⟩).re = sr ∧
      (asinh_Complex o sq ⟨zr, zi⟩).re = zr ∧
      (asinh_Complex o sq ⟨zr, zi⟩).im = Fl64.copysign (F64.div Fl64.pi (F64.ofInt 4)) zi ∧
      acos_Complex o id sq ⟨F64.zero sr, F64.zero si⟩ = ⟨F64.div Fl64.pi Fl64.two, F64.zero (!si)⟩ ∧
      acos_Complex o id sq ⟨Fl64.inf, Fl64.pzero⟩ = ⟨Fl64.pzero, Fl64.ninf⟩ ∧
      acos_Complex o id sq ⟨Fl64.ninf, Fl64.nzero⟩ = ⟨Fl64.pi, Fl64.inf⟩ ∧
      acosh_Complex o sq ⟨Fl64.ninf, Fl64.nzero⟩ = ⟨Fl64.inf, F64.neg Fl64.pi⟩ ∧
      acosh_Complex o sq ⟨F64.nan, zi⟩ = ⟨Fl64.inf, F64.nan⟩) ∧
    (∀ (s : Bool) (x y : F64), ReasonableF64 x → ReasonableF64 y →
      atanh_Complex o id inv_Complex_F64 ⟨F64.one, F64.zero s⟩ = ⟨Fl64.inf, F64.zero s⟩ ∧
      atanh_Complex o id inv_Complex_F64 ⟨F64.neg F64.one, F64.zero s⟩ = ⟨Fl64.ninf, F64.zero s⟩ ∧
      atan_Complex o F64.neg id inv_Complex_F64 ⟨F64.zero s, F64.one⟩ = ⟨F64.zero s, Fl64.inf⟩ ∧
      atan_Complex o F64.neg id inv_Complex_F64 ⟨F64.zero s, F64.neg F64.one⟩ = ⟨F64.zero s, Fl64.ninf⟩ ∧
      (F64.lt θ (F64.abs y) = false →
        (atanh_Complex o id inv_Complex_F64 ⟨F64.zero s, y⟩).re = F64.zero s ∧
        (atan_Complex o F64.neg id inv_Complex_F64 ⟨y, F64.zero s⟩).im = F64.zero s) ∧
      ((F64.lt θ (F64.abs x) || F64.lt θ (F64.abs y)) = true → F64.isnan y = false → F64.isinf y = false →
        atanh_Complex o id inv_Complex_F64 ⟨x, y⟩ =
          ⟨(inv_Complex_F64 ⟨x, y⟩).re, Fl64.copysign (F64.div Fl64.pi Fl64.two) y⟩)) ∧
    ((∀ v k, F64.isnan v = false →
        tr.ldexp (F64.neg v) k = F64.neg (tr.ldexp v k) ∧ F64.isnan (tr.ldexp v k) = false) →
     (∀ v, F64.isnan (tr.sqrt v) = false) →
     (∀ y x,
        tr.atan2 (F64.neg y) x = F64.neg (tr.atan2 y x) ∧ F64.isfinite (tr.atan2 y x) = true) →
     (∀ x, tr.asinh (F64.neg x) = F64.neg (tr.asinh x)) →
     ∀ (zr zi : F64), ReasonableF64 zr → ReasonableF64 zi → F64.isfinite zr = true → F64.isfinite zi = true →
      let z : ComplexF64 := ⟨zr, zi⟩
      let oneMinusZ : ComplexF64 := sub_Real_Complex F64.sub (fun _ y => y) F64.neg F64.one z
      let onePlusZ : ComplexF64 := add_Real_Complex F64.add (fun a b => (a, b)) F64.one z
      let zMinus1 : ComplexF64 := sub_Complex_Real F64.sub (fun a b => (a, b)) z F64.one
      let zPlus1 : ComplexF64 := add_Complex_Real F64.add (fun a b => (a, b)) z F64.one
      let iz : ComplexF64 := ⟨F64.neg zi, zr⟩
      let oneMinusIz : ComplexF64 := sub_Real_Complex F64.sub (fun _ y => y) F64.neg F64.one iz
      let onePlusIz : ComplexF64 := add_Real_Complex F64.add (fun a b => (a, b)) F64.one iz
      (F64.eq zr Fl64.pzero = false →
        asin_Complex o sq z =
          ⟨tr.atan2 zr (real_Complex (mul_Complex F64.mul F64.sub F64.add (sq oneMinusZ) (sq onePlusZ))),
           tr.asinh (Fl64.copysign (imag_Complex (mul_Complex F64.mul F64.sub F64.add (sq (conj_Complex F64.neg oneMinusZ)) (sq onePlusZ))) zi)⟩) ∧
      (F64.eq zi Fl64.pzero = false →
        asinh_Complex o sq z =
          ⟨tr.asinh (Fl64.copysign (imag_Complex (mul_Complex F64.mul F64.sub F64.add (sq (conj_Complex F64.neg oneMinusIz)) (sq onePlusIz))) zr),
           F64.neg (tr.atan2 (F64.neg zi) (real_Complex (mul_Complex F64.mul F64.sub F64.add (sq oneMinusIz) (sq onePlusIz))))⟩) ∧
      ((F64.eq zr zi && F64.eq zi Fl64.pzero) = false →
        acos_Complex o id sq z =
          ⟨F64.mul Fl64.two (tr.atan2 (real_Complex (sq oneMinusZ)) (real_Complex (sq onePlusZ))),
           tr.asinh (imag_Complex (mul_Complex F64.mul F64.sub F64.add (sq (conj_Complex F64.neg onePlusZ)) (sq oneMinusZ)))⟩) ∧
      acosh_Complex o sq z =
        ⟨tr.asinh (real_Complex (mul_Complex F64.mul F64.sub F64.add (sq (conj_Complex F64.neg zMinus1)) (sq zPlus1))),
         F64.mul Fl64.two (tr.atan2 (imag_Complex (sq zMinus1)) (real_Complex (sq zPlus1)))⟩ ∧
      (acos_Complex o id sq (conj_Complex F64.neg z)).re = (acos_Complex o id sq z).re ∧
      (acosh_Complex o sq (conj_Complex F64.neg z)).im = F64.neg (acosh_Complex o sq z).im ∧
      (F64.isnan (sq oneMinusZ).im = false → F64.isnan (sq onePlusZ).im = false →
        (asin_Complex o sq (conj_Complex F64.neg z)).re = (asin_Complex o sq z).re) ∧
      (F64.isnan (sq oneMinusIz).im = false → F64.isnan (sq onePlusIz).im = false →
        (asinh_Complex o sq ⟨F64.neg zr, zi⟩).im = (asinh_Complex o sq z).im) ∧
      (F64.isnan (sq (conj_Complex F64.neg zMinus1)).im = false → F64.isnan (sq zPlus1).im = false →
        acosh_Complex o sq (conj_Complex F64.neg z) = conj_Complex F64.neg (acosh_Complex o sq z)) ∧
      (let s1c := sq (conj_Complex F64.neg oneMinusZ)
       let s2 := sq onePlusZ
       F64.isfinite s1c.re = true → F64.isfinite s1c.im = true →
       F64.isfinite s2.re = true → F64.isfinite s2.im = true →
       F64.isfinite (F64.mul s1c.re s2.im) = true → F64.isfinite (F64.mul s1c.im s2.re) = true →
       F64.isnan (sq oneMinusZ).im = false →
        asin_Complex o sq (conj_Complex F64.neg z) = conj_Complex F64.neg (asin_Complex o sq z)) ∧
      (let s1c := sq (conj_Complex F64.neg oneMinusIz)
       let s2 := sq onePlusIz
       F64.isfinite s1c.re = true → F64.isfinite s1c.im = true →
       F64.isfinite s2.re = true → F64.isfinite s2.im = true →
       F64.isfinite (F64.mul s1c.re s2.im) = true → F64.isfinite (F64.mul s1c.im s2.re) = true →
       F64.isnan (sq oneMinusIz).im = false →
        asinh_Complex o sq ⟨F64.neg zr, zi⟩ = ⟨F64.neg (asinh_Complex o sq z).re, (asinh_Complex o sq z).im⟩))

theorem TrigHyperbolicIdentitiesReasonable_weaken :
    TrigHyperbolicIdentities → TrigHyperbolicIdentitiesReasonable := by
  intro full tr htr o sq θ hθ1 hθ0
  dsimp only [o, sq, θ] at hθ1 hθ0 ⊢
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := full tr htr hθ1 hθ0
  exact ⟨fun θ a b _ _ _ => h1 θ a b, fun a b _ _ => h2 a b, fun s b _ => h3 s b,
    fun a b _ _ => h4 a b, fun a b _ _ => h5 a b, fun s b _ => h6 s b,
    h7, fun s a b _ _ => h8 s a b,
    fun ld hs ha hsh a b _ _ => h9 ld hs ha hsh a b⟩

private theorem tanhReasonableOverflowBranch (tr : F64Transcendentals) (x y : F64)
    (hy : ReasonableF64 y) (hx : F64.isnan x = false)
    (hlarge : F64.lt (tr.asinh (F64.prevfloat Fl64.inf))
      (F64.mul (F64.ofInt 4) (F64.abs x)) = true) :
    ∃ w, tanh_Complex (f64Ops tr) id ⟨x,y⟩ = .ok w ∧
      w.re = Fl64.copysign F64.one x ∧ F64.iszero w.im = true := by
  have hzero (v : F64) : F64.iszero (Fl64.copysign Fl64.pzero v) = true := by
    unfold Fl64.copysign
    cases F64.signbit v <;> decide
  have phase : ∃ p, (if F64.isfinite y then (f64Ops tr).sinResult (F64.mul Fl64.two (F64.abs y))
      else .ok F64.one) = .ok p := by
    by_cases hf : F64.isfinite y = true
    · have habs := JuliaLean.Derived.Topic10.Group1.intInvAbsFields y
      have hya : ReasonableF64 (F64.abs y) := by
        unfold ReasonableF64 at hy ⊢
        rw [habs.1, habs.2.1]
        have hz : F64.iszero (F64.abs y) = F64.iszero y := by
          apply Bool.eq_iff_iff.mpr
          rw [JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits.iszero_iff,
            JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits.iszero_iff,
            JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits.tb_abs,
            Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2^63))]
        rw [hz]
        exact hy
      have hp := reasonableMulFinite Fl64.two (F64.abs y) (by decide) (habs.1.trans hf) (by decide) hya
      have hn := JuliaLean.Derived.Topic10.Group1.Scalar.ProofMisc.finite_not_nan _ hp
      have hi := JuliaLean.Derived.Topic10.Group1.Scalar.ProofMisc.finite_not_inf _ hp
      simp only [hf, ↓reduceIte, FloatOps.sinResult, checkedFloatTrig, f64Ops_isnan, f64Ops_isinf,
        hn, hi, Bool.false_eq_true]
      exact ⟨_, rfl⟩
    · exact ⟨_, if_neg hf⟩
  obtain ⟨p, hp⟩ := phase
  refine ⟨⟨Fl64.copysign F64.one x, Fl64.copysign Fl64.pzero (F64.mul y p)⟩, ?_, rfl, hzero _⟩
  simp only [tanh_Complex, reim, real_Complex, imag_Complex, id_eq, f64Ops_isnan, hx,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, f64Ops_lt, f64Ops_asinh, f64Ops_prevfloat,
    f64Ops_inf, f64Ops_mul, f64Ops_ofInt, f64Ops_abs, hlarge, f64Ops_isfinite, f64Ops_two,
    f64Ops_copysign, f64Ops_one, f64Ops_zero, pure, Except.pure]
  change Except.bind
    (if F64.isfinite y then (f64Ops tr).sinResult (F64.mul Fl64.two (F64.abs y)) else .ok F64.one)
    (fun t => .ok (⟨Fl64.copysign F64.one x, Fl64.copysign Fl64.pzero (F64.mul y t)⟩ : ComplexF64)) = _
  rw [hp] <;> rfl

theorem trigHyperbolicIdentitiesReasonable_proven : TrigHyperbolicIdentitiesReasonable := by
  intro tr ht o sq θ hθ1 hθ0
  dsimp only [o, sq, θ] at hθ1 hθ0 ⊢
  refine ⟨fun θ a b _ _ _ => trig_part1 tr ht θ a b, ?_,
    fun s y _ => trig_part3 tr ht s y, fun a b _ _ => trig_part4 tr ht a b, ?_,
    fun s y _ => trig_part6 tr _ s y, trig_part7 tr _,
    fun s a b _ _ => trig_part8 tr hθ1 hθ0 s a b,
    fun ld hs ha hsh a b _ _ => trig_part9 tr ld hs ha hsh a b⟩
  · intros; exact ⟨rfl, rfl⟩
  · intro a b ha _ hlarge hb
    simp only [f64Ops_asinh, f64Ops_prevfloat, f64Ops_inf] at hlarge
    obtain ⟨w, hw, wr, wi⟩ := tanhReasonableOverflowBranch tr b a ha hb hlarge
    have hbn : F64.isnan (F64.neg b) = false := (isnan_neg b).trans hb
    have hln : F64.lt (tr.asinh (F64.prevfloat Fl64.inf))
        (F64.mul (F64.ofInt 4) (F64.abs (F64.neg b))) = true := by
      simpa only [abs_neg_f64] using hlarge
    obtain ⟨v, hv, vr, vi⟩ := tanhReasonableOverflowBranch tr (F64.neg b) a ha hbn hln
    refine ⟨w, ⟨v.im, F64.neg v.re⟩, hw, wr, wi, ?_, vi, ?_⟩
    · simp only [tan_Complex, reim, real_Complex, imag_Complex, hv, bind, Except.bind, f64Ops_neg] <;> rfl
    · exact (congrArg F64.neg vr).trans (neg_copysign_neg _ _)

end JuliaLean.Proofs.base.complex
