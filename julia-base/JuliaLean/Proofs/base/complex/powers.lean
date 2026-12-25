import JuliaLean.Proofs.base.complex.foundations

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex

open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.Registry JuliaLean.base.complex

/-- Across all three `^(::Complex, ::Bool)` methods and `_cpow` (with `f64Ops tr` and `inv_ComplexF64` from `JuliaLean.base.complex`):
1. For all `z : ComplexF64` and `t : IntTy, w : Complex (JInt t)`:
   - `z ^ true = z` across all three `Bool` power methods, `pow_ComplexFloat_Bool F64.one Fl64.pzero z false = ⟨1.0, copysign(0.0, z.im)⟩` (preserving the signbit of `z.im` in `±0.0`), and `.ok (z ^ b) = z ^ Int(b)` (`power_by_squaring`).
2. For all `z : ComplexF64` and `sp, spi : Bool` (zero exponent `p = ±0.0 ± 0.0im`):
   `pow_Complex_Complex` returns `.ok ⟨1.0, flipsign(±0.0, z.im)⟩` with `signbit(r.im) = (sp != signbit(z.im))`.
3. For EVERY small integer real exponent `pr : F64` and `ip : JInt .i64` (`isinteger_F64 pr = true`, `|pr| < 2147483647`, `pr != 0`, `toInt_F64 pr = .ok ip`) and every non-real `z : ComplexF64` (`iszero(z.im) = false`):
   both `pow_Complex_Complex` at `⟨pr, ±0.0⟩` and `pow_Complex_Real_same` at `pr` delegate to `pow_ComplexF64_Int z ip` (`power_by_squaring`).
4. For EVERY positive real base `zr : F64` (`0 < zr`) and EVERY non-small-integer real exponent `pr : F64` (`!(isinteger_F64 pr && |pr| < 2147483647)`):
   `pow_Real_Complex_same` (`z isa Real`) sets `imag = (zr < 1 ? -p.im : p.im)`, whereas `pow_Complex_Complex` (`!(z isa Real)`) sets `imag = flipsign(z.im, pr)`.
5. For EVERY zero base `z = ⟨±0.0, ±0.0⟩` and EVERY non-small-integer or complex exponent `p = ⟨pr, pi⟩` (`!(iszero pi && isinteger_F64 pr && |pr| < 2147483647)`):
   `pow_Complex_Complex` returns `.ok z` (preserving both zero signs) when `0 < pr` and `.ok ⟨NaN, NaN⟩` when `!(0 < pr)`. -/
def PowBoolAndZero : Prop :=
  ∀ (tr : F64Transcendentals),
    let o := f64Ops tr
    (∀ (z : ComplexF64) (b : Bool),
      let nb := JInt.lit .i64 (if b then 1 else 0)
      pow_Complex_Bool one_ComplexF64 z true = z ∧
      pow_Complex_Bool one_ComplexF64 z false = ⟨F64.one, Fl64.pzero⟩ ∧
      pow_ComplexFloat_Bool F64.one Fl64.pzero z true = z ∧
      pow_ComplexFloat_Bool F64.one Fl64.pzero z false = ⟨F64.one, Fl64.pzero⟩ ∧
      .ok (pow_ComplexFloat_Bool F64.one Fl64.pzero z b) = pow_ComplexF64_Int z nb) ∧
    (∀ (t : IntTy) (z : Complex (JInt t)) (b : Bool),
      pow_ComplexInteger_Bool z true = z ∧
      pow_ComplexInteger_Bool z false = ⟨JInt.lit t 1, JInt.lit t 0⟩ ∧
      .ok (pow_ComplexInteger_Bool z b) =
        pow_ComplexInteger_Integer z (JInt.lit .i64 (if b then 1 else 0))) ∧
    (∀ (z : ComplexF64) (sp spi : Bool),
      ∃ r,
        pow_Complex_Complex o floatArg_F64 inv_ComplexF64 z ⟨F64.zero sp, F64.zero spi⟩ = .ok r ∧
        r.re = F64.one ∧
        F64.iszero r.im = true ∧
        F64.signbit r.im = (sp != F64.signbit z.im)) ∧
    (∀ (z : ComplexF64) (pr : F64) (spi : Bool) (ip : JInt .i64),
      F64.iszero z.im = false →
      isinteger_F64 pr = true →
      F64.lt (F64.abs pr) (F64.ofInt 2147483647) = true →
      F64.iszero pr = false →
      toInt_F64 pr = .ok ip →
      pow_Complex_Complex o floatArg_F64 inv_ComplexF64 z ⟨pr, F64.zero spi⟩ =
        pow_ComplexF64_Int z ip ∧
      pow_Complex_Real_same o floatArg_F64 inv_ComplexF64 z pr =
        pow_ComplexF64_Int z ip) ∧
    (∀ (zr pr : F64) (sz sp : Bool),
      F64.lt Fl64.pzero zr = true →
      (isinteger_F64 pr && F64.lt (F64.abs pr) (F64.ofInt 2147483647)) = false →
      pow_Real_Complex_same o (floatArg_F64_zero sz) inv_ComplexF64 zr ⟨pr, F64.zero sp⟩ =
        .ok ⟨tr.pow zr pr, if F64.lt zr F64.one then F64.neg (F64.zero sp) else F64.zero sp⟩ ∧
      pow_Complex_Complex o floatArg_F64 inv_ComplexF64 ⟨zr, F64.zero sz⟩ ⟨pr, F64.zero sp⟩ =
        .ok ⟨tr.pow zr pr, Fl64.flipsign (F64.zero sz) pr⟩) ∧
    (∀ (pr pi : F64) (szr szi : Bool),
      (F64.iszero pi && (isinteger_F64 pr && F64.lt (F64.abs pr) (F64.ofInt 2147483647))) = false →
      pow_Complex_Complex o floatArg_F64 inv_ComplexF64 ⟨F64.zero szr, F64.zero szi⟩ ⟨pr, pi⟩ =
        .ok (if F64.lt Fl64.pzero pr then ⟨F64.zero szr, F64.zero szi⟩ else ⟨F64.nan, F64.nan⟩))

theorem powBoolAndZero_proven : PowBoolAndZero := by
  intro tr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z b
    refine ⟨rfl, rfl, by cases z; rfl, rfl, ?_⟩
    cases b
    · rfl
    · cases z; rfl
  · intro t z b
    refine ⟨by cases z; rfl, rfl, ?_⟩
    cases b
    · rfl
    · cases z; rfl
  · intro z sp spi
    refine ⟨⟨F64.one, Fl64.flipsign (Fl64.copysign Fl64.pzero (F64.zero sp)) z.im⟩, ?_, rfl, ?_, ?_⟩
    · have h0 :
          isreal_Complex F64.iszero ⟨F64.zero sp, F64.zero spi⟩ = true ∧
          (isinteger_F64 (F64.zero sp) && F64.lt (F64.abs (F64.zero sp)) (F64.ofInt 2147483647)) = true ∧
          F64.iszero (F64.zero sp) = true := by
        cases sp <;> cases spi <;> decide
      unfold pow_Complex_Complex _cpow floatArg_F64 f64Ops
      simp only [real_Complex, imag_Complex, h0.1, h0.2.1, h0.2.2, ↓reduceIte, pure, Except.pure]
    · cases sp <;> by_cases hs : z.im.toNat ≥ 2^63 <;>
        simp [Fl64.flipsign, Fl64.copysign, Fl64.pzero, F64.zero, F64.signbit,
          F64.iszero, F64.neg, F64.abs, F64.toBits, F64.ofBits, hs]
    · cases sp <;> by_cases hs : z.im.toNat ≥ 2^63 <;>
        simp [Fl64.flipsign, Fl64.copysign, Fl64.pzero, F64.zero, F64.signbit,
          F64.neg, F64.abs, F64.toBits, F64.ofBits, hs]
  · intro z pr spi ip hzim hint hlt hnz hto
    have hspi : F64.iszero (F64.zero spi) = true := by cases spi <;> decide
    have hpz0 : F64.iszero Fl64.pzero = true := by decide
    unfold pow_Complex_Complex pow_Complex_Real_same _cpow floatArg_F64
      pow_ComplexF64_Int pow_ComplexFloat_Integer isreal_Complex f64Ops
    simp only [real_Complex, imag_Complex, hspi, hpz0, hint, hlt, Bool.and_self,
      hnz, hto, hzim, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, and_self]
    by_cases hip : ip.val < 0
    · have hge : ¬ (0 ≤ ip.val) := by omega
      simp [hip, hge, ops_ComplexF64]
      rfl
    · have hge : 0 ≤ ip.val := by omega
      simp [hip, hge, ops_ComplexF64]
      rfl
  · intro zr pr sz sp hzr hni
    have hsz : F64.iszero (F64.zero sz) = true := by cases sz <;> decide
    have hsp : F64.iszero (F64.zero sp) = true := by cases sp <;> decide
    have hzr0 : F64.iszero zr = false := by
      unfold F64.lt Fl64.pzero F64.zero at hzr
      unfold F64.iszero F64.abs F64.toBits F64.ofBits at hzr ⊢
      by_cases hiz : (zr.toNat % 2^63 % 2^64 == 0) = true
      · simp [hiz] at hzr
      · exact Bool.eq_false_iff.mpr hiz
    unfold pow_Real_Complex_same pow_Complex_Complex _cpow floatArg_F64 floatArg_F64_zero
      isreal_Complex f64Ops
    simp [real_Complex, imag_Complex, hsz, hsp, hni, hzr0, hzr, pure, Except.pure]
    rfl
  · intro pr pi szr szi hnp
    have hszr : F64.iszero (F64.zero szr) = true := by cases szr <;> decide
    have hszi : F64.iszero (F64.zero szi) = true := by cases szi <;> decide
    unfold pow_Complex_Complex _cpow floatArg_F64 isreal_Complex iszero_Complex f64Ops
    simp only [real_Complex, imag_Complex, hszr, hszi, Bool.and_self]
    by_cases hpi : F64.iszero pi = true
    · simp only [hpi, Bool.true_and] at hnp ⊢
      simp [hnp, pure, Except.pure]
      rfl
    · simp [hpi, pure, Except.pure]
      rfl


end JuliaLean.Proofs.base.complex
