import JuliaLean.Proofs.RemainingGaps.NaN.Encoding

namespace JuliaLean.Proofs.RemainingGaps.NaNArithmetic

open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.MathCov
open NaNEncoding

set_option maxRecDepth 4096

theorem quiet_nan (x : Float.F64) (h : Float.F64.isnan x = true) :
    Float.F64.isnan (if Float.F64.fraction x < 2^51 then
      Float.F64.ofBits (Float.F64.toBits x + 2^51) else x) = true := by
  split
  · have hb := x.isLt
    simp [Float.F64.isnan, Float.F64.exponentField, Float.F64.fraction,
      Float.F64.ofBits, Float.F64.toBits] at *
    omega
  · exact h

theorem f64_add_left (x y : Float.F64) (h : Float.F64.isnan x = true) :
    Float.F64.isnan (Float.F64.add x y) = true := by
  simp only [Float.F64.add, h, ite_true]
  change Float.F64.isnan (if Float.F64.fraction x < 2^51 then
    Float.F64.ofBits (Float.F64.toBits x + 2^51) else x) = true
  exact quiet_nan x h

theorem f64_add_right (x y : Float.F64) (h : Float.F64.isnan y = true) :
    Float.F64.isnan (Float.F64.add x y) = true := by
  by_cases hx : Float.F64.isnan x = true
  · exact f64_add_left x y hx
  · simp only [Float.F64.add, hx, h, Bool.false_eq_true, ite_false, ite_true]
    change Float.F64.isnan (if Float.F64.fraction y < 2^51 then
      Float.F64.ofBits (Float.F64.toBits y + 2^51) else y) = true
    exact quiet_nan y h

theorem f64_sub_left (x y : Float.F64) (h : Float.F64.isnan x = true) :
    Float.F64.isnan (Float.F64.sub x y) = true := by
  simp only [Float.F64.sub, h, ite_true]
  change Float.F64.isnan (if Float.F64.fraction x < 2^51 then
    Float.F64.ofBits (Float.F64.toBits x + 2^51) else x) = true
  exact quiet_nan x h

theorem f64_sub_right (x y : Float.F64) (h : Float.F64.isnan y = true) :
    Float.F64.isnan (Float.F64.sub x y) = true := by
  by_cases hx : Float.F64.isnan x = true
  · exact f64_sub_left x y hx
  · simp only [Float.F64.sub, hx, h, Bool.false_eq_true, ite_false, ite_true]
    change Float.F64.isnan (if Float.F64.fraction y < 2^51 then
      Float.F64.ofBits (Float.F64.toBits y + 2^51) else y) = true
    exact quiet_nan y h

theorem f64_mul_left (x y : Float.F64) (h : Float.F64.isnan x = true) :
    Float.F64.isnan (Float.F64.mul x y) = true := by
  simp only [Float.F64.mul, h, ite_true]
  change Float.F64.isnan (if Float.F64.fraction x < 2^51 then
    Float.F64.ofBits (Float.F64.toBits x + 2^51) else x) = true
  exact quiet_nan x h

theorem f64_mul_right (x y : Float.F64) (h : Float.F64.isnan y = true) :
    Float.F64.isnan (Float.F64.mul x y) = true := by
  by_cases hx : Float.F64.isnan x = true
  · exact f64_mul_left x y hx
  · simp only [Float.F64.mul, hx, h, Bool.false_eq_true, ite_false, ite_true]
    change Float.F64.isnan (if Float.F64.fraction y < 2^51 then
      Float.F64.ofBits (Float.F64.toBits y + 2^51) else y) = true
    exact quiet_nan y h

theorem f64_div_left (x y : Float.F64) (h : Float.F64.isnan x = true) :
    Float.F64.isnan (Float.F64.div x y) = true := by
  simp only [Float.F64.div, h, ite_true]
  change Float.F64.isnan (if Float.F64.fraction x < 2^51 then
    Float.F64.ofBits (Float.F64.toBits x + 2^51) else x) = true
  exact quiet_nan x h

theorem f64_div_right (x y : Float.F64) (h : Float.F64.isnan y = true) :
    Float.F64.isnan (Float.F64.div x y) = true := by
  by_cases hx : Float.F64.isnan x = true
  · exact f64_div_left x y hx
  · simp only [Float.F64.div, hx, h, Bool.false_eq_true, ite_false, ite_true]
    change Float.F64.isnan (if Float.F64.fraction y < 2^51 then
      Float.F64.ofBits (Float.F64.toBits y + 2^51) else y) = true
    exact quiet_nan y h

theorem f64_fma_left (x y z : Float.F64) (h : Float.F64.isnan x = true) :
    Float.F64.isnan (Float.F64.fma x y z) = true := by
  simp only [Float.F64.fma, h, ite_true]
  change Float.F64.isnan (if Float.F64.fraction x < 2^51 then
    Float.F64.ofBits (Float.F64.toBits x + 2^51) else x) = true
  exact quiet_nan x h

theorem f64_fma_middle (x y z : Float.F64) (h : Float.F64.isnan y = true) :
    Float.F64.isnan (Float.F64.fma x y z) = true := by
  by_cases hx : Float.F64.isnan x = true
  · exact f64_fma_left x y z hx
  · simp only [Float.F64.fma, hx, h, Bool.false_eq_true, ite_false, ite_true]
    change Float.F64.isnan (if Float.F64.fraction y < 2^51 then
      Float.F64.ofBits (Float.F64.toBits y + 2^51) else y) = true
    exact quiet_nan y h

theorem f64_fma_right (x y z : Float.F64) (h : Float.F64.isnan z = true) :
    Float.F64.isnan (Float.F64.fma x y z) = true := by
  by_cases hx : Float.F64.isnan x = true
  · exact f64_fma_left x y z hx
  · by_cases hy : Float.F64.isnan y = true
    · exact f64_fma_middle x y z hy
    · simp only [Float.F64.fma, hx, hy, h, Bool.false_eq_true, ite_false, ite_true]
      change Float.F64.isnan (if Float.F64.fraction z < 2^51 then
        Float.F64.ofBits (Float.F64.toBits z + 2^51) else z) = true
      exact quiet_nan z h

theorem toF64_nan (x : FV .f64) (h : x.isnan = true) :
    Float.F64.isnan (Fl.toF64 x) = true := by
  have hb := x.bits.isLt
  simp [Float.F64.isnan, Float.F64.exponentField, Float.F64.fraction,
    Float.F64.ofBits, Float.F64.toBits, Fl.toF64, Fl.isnan, Fl.expField,
    Fl.frac, Fl.toBits, FTy.fmt, Fmt.width, Fmt.emax, double] at *
  omega

theorem ofF64_nan (x : Float.F64) (h : Float.F64.isnan x = true) :
    (Fl.ofF64 x).isnan = true := by
  have hb := x.isLt
  simp [Float.F64.isnan, Float.F64.exponentField, Float.F64.fraction,
    Float.F64.toBits, Fl.ofF64, Fl.ofBits, Fl.isnan, Fl.expField,
    Fl.frac, Fl.toBits, Fmt.width, Fmt.emax, double] at *
  omega

theorem toD_nan (T : FTy) (x : FV T) (h : x.isnan = true) :
    Float.F64.isnan (FP.toD x) = true :=
  toF64_nan _ (convert_nan T .f64 x h)

theorem ofD_nan (T : FTy) (x : Float.F64) (h : Float.F64.isnan x = true) :
    (FP.ofD x : FV T).isnan = true :=
  convert_nan .f64 T _ (ofF64_nan x h)

theorem add_left (T : FTy) (x y : FV T) (h : x.isnan = true) :
    (FP.add x y).isnan = true :=
  ofD_nan T _ (f64_add_left _ _ (toD_nan T x h))

theorem add_right (T : FTy) (x y : FV T) (h : y.isnan = true) :
    (FP.add x y).isnan = true :=
  ofD_nan T _ (f64_add_right _ _ (toD_nan T y h))

theorem sub_left (T : FTy) (x y : FV T) (h : x.isnan = true) :
    (FP.sub x y).isnan = true :=
  ofD_nan T _ (f64_sub_left _ _ (toD_nan T x h))

theorem sub_right (T : FTy) (x y : FV T) (h : y.isnan = true) :
    (FP.sub x y).isnan = true :=
  ofD_nan T _ (f64_sub_right _ _ (toD_nan T y h))

theorem mul_left (T : FTy) (x y : FV T) (h : x.isnan = true) :
    (FP.mul x y).isnan = true :=
  ofD_nan T _ (f64_mul_left _ _ (toD_nan T x h))

theorem mul_right (T : FTy) (x y : FV T) (h : y.isnan = true) :
    (FP.mul x y).isnan = true :=
  ofD_nan T _ (f64_mul_right _ _ (toD_nan T y h))

theorem div_left (T : FTy) (x y : FV T) (h : x.isnan = true) :
    (FP.div x y).isnan = true :=
  ofD_nan T _ (f64_div_left _ _ (toD_nan T x h))

theorem div_right (T : FTy) (x y : FV T) (h : y.isnan = true) :
    (FP.div x y).isnan = true :=
  ofD_nan T _ (f64_div_right _ _ (toD_nan T y h))

theorem nan_not_finite (T : FTy) (x : FV T) (h : x.isnan = true) :
    x.isfinite = false := by
  have he := (payload_bounds x h).1
  simp [Fl.isfinite, he]

theorem fma_left (T : FTy) (x y z : FV T) (h : x.isnan = true) :
    (FP.fma x y z).isnan = true := by
  have hw := ofD_nan T _ (f64_fma_left (FP.toD x) (FP.toD y) (FP.toD z) (toD_nan T x h))
  simpa [FP.fma, nan_not_finite T x h] using hw

theorem fma_middle (T : FTy) (x y z : FV T) (h : y.isnan = true) :
    (FP.fma x y z).isnan = true := by
  have hw := ofD_nan T _ (f64_fma_middle (FP.toD x) (FP.toD y) (FP.toD z) (toD_nan T y h))
  simpa [FP.fma, nan_not_finite T y h] using hw

theorem fma_right (T : FTy) (x y z : FV T) (h : z.isnan = true) :
    (FP.fma x y z).isnan = true := by
  have hw := ofD_nan T _ (f64_fma_right (FP.toD x) (FP.toD y) (FP.toD z) (toD_nan T z h))
  simpa [FP.fma, nan_not_finite T z h] using hw

end JuliaLean.Proofs.RemainingGaps.NaNArithmetic
