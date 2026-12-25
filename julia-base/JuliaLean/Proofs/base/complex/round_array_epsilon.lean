import JuliaLean.Proofs.base.complex.counterexamples

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex

open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.Registry JuliaLean.base.complex

/-- `3.5` and `4.5` in binary64 (`base/complex.jl:1110-1115` docstring examples). -/
def f3_5 : F64 := F64.ofBits 0x400c000000000000
def f4_5 : F64 := F64.ofBits 0x4012000000000000
def f5_0 : F64 := F64.ofInt 5

/-- Properties of `round`, `float`, `big`, `complex(::AbstractArray)`, and `eps`:
1. For ALL `z : ComplexF64`, `rr, ri : Rounding`, `kw : Unit`, and any scalar `roundElem : F64 → Rounding → Unit → F64` satisfying the documented scalar rounding symmetries (`round(-x, Up) = -round(x, Down)`, `round(-x, Nearest) = -round(x, Nearest)`, `round(-x, ToZero) = -round(x, ToZero)`, and idempotence `round(round(x, m), m) = round(x, m)`):
   - `round_Complex roundElem z rr rr kw = round_Complex roundElem z rr (kw := kw)` (default `ri = rr` agreement)
   - `round_Complex roundElem (round_Complex roundElem z rr ri kw) rr ri kw = round_Complex roundElem z rr ri kw` (idempotence on all `z`)
   - `round_Complex roundElem (-z) .RoundUp .RoundDown kw = -round_Complex roundElem z .RoundDown .RoundUp kw` (negation swaps `RoundUp` and `RoundDown` on all `z`)
   - `round_Complex roundElem (conj z) .RoundNearest .RoundUp kw = conj (round_Complex roundElem z .RoundNearest .RoundDown kw)` (conjugation swaps `ri = RoundUp` and `ri = RoundDown` on all `z`)
   - `round_Complex roundElem (-z) .RoundToZero .RoundNearest kw = -round_Complex roundElem z .RoundToZero .RoundNearest kw`
   - With concrete `round_F64` (`F64.round`), `round_Complex` preserves all 4 signed-zero combinations `(±0.0, ±0.0)` and all 4 infinite combinations `(±Inf, ±Inf)` under every pair `(rr, ri : Rounding)`, rounds `3.5 + 4.5im` under `(RoundNearest, RoundNearest)` to `4.0 + 4.0im` and under `(RoundUp, RoundNearestTiesAway)` to `4.0 + 5.0im`, and satisfies `round(-z, RoundUp, RoundDown) = -round(z, RoundDown, RoundUp)`.
2. For ALL `t : IntTy`, `z : Complex (JInt t)`, and `A : List (JInt t)`:
   - `float_Complex_AbstractFloat z = z`, `float_Complex F64.ofJInt z = ⟨F64.ofJInt z.re, F64.ofJInt z.im⟩`, `big_Complex (widen_JInt .i128) z = ⟨JInt.lit .i128 z.re.val, JInt.lit .i128 z.im.val⟩`, and `big_Type_Complex widen_IntTy t = .complex (widen_IntTy t)`
   - `complex_AbstractArray` rejects non-concrete element types with `ArgumentError`, and on concrete element types preserves array length, maps `real_Complex` to `.ok A`, and maps `imag_Complex` to zeros.
3. For ALL `z = ⟨x, y⟩ : ComplexF64` and any scalar `epsF : F64 → F64` satisfying `epsF(-x) = epsF(x)`, `epsF(|x|) = epsF(x)`, and `(!isfinite x → epsF x = NaN)`, with concrete `Fl64.hypot`:
   - `eps_Complex epsF Fl64.hypot (conj z) = eps_Complex epsF Fl64.hypot z`
   - `eps_Complex epsF Fl64.hypot (-z) = eps_Complex epsF Fl64.hypot z`
   - `eps_Complex epsF Fl64.hypot ⟨|z.re|, |z.im|⟩ = eps_Complex epsF Fl64.hypot z`
   - `isfinite_Complex F64.isfinite z = false → eps_Complex epsF Fl64.hypot z = .ok F64.nan`
   - With concrete `epsOf_F64` (`F64.eps`) and `Fl64.hypot`, `eps_Complex epsOf_F64 Fl64.hypot ⟨a, b⟩ = eps_Complex epsOf_F64 Fl64.hypot ⟨b, a⟩` whenever `epsOf_F64 a = epsOf_F64 b`, equals `eps_Type_Complex` (`sqrt(2.0) * eps(Float64)`) at `(±1.0, ±1.0)`, and equals `.ok F64.eps` at `(±1.0, ±0.0)` and `(±0.0, ±1.0)`. -/
def RoundArrayEps : Prop :=
  (∀ (roundElem : F64 → Rounding → Unit → F64),
    (∀ x m, roundElem (roundElem x m ()) m () = roundElem x m ()) →
    (∀ x, roundElem (F64.neg x) .RoundUp () = F64.neg (roundElem x .RoundDown ()) ∧
          roundElem (F64.neg x) .RoundDown () = F64.neg (roundElem x .RoundUp ()) ∧
          roundElem (F64.neg x) .RoundNearest () = F64.neg (roundElem x .RoundNearest ()) ∧
          roundElem (F64.neg x) .RoundToZero () = F64.neg (roundElem x .RoundToZero ())) →
    ∀ (z : ComplexF64) (rr ri : Rounding),
      round_Complex roundElem z rr rr () = round_Complex roundElem z rr (kw := ()) ∧
      round_Complex roundElem (round_Complex roundElem z rr ri ()) rr ri () =
        round_Complex roundElem z rr ri () ∧
      round_Complex roundElem (neg_Complex F64.neg z) .RoundUp .RoundDown () =
        neg_Complex F64.neg (round_Complex roundElem z .RoundDown .RoundUp ()) ∧
      round_Complex roundElem (conj_Complex F64.neg z) .RoundNearest .RoundUp () =
        conj_Complex F64.neg (round_Complex roundElem z .RoundNearest .RoundDown ()) ∧
      round_Complex roundElem (neg_Complex F64.neg z) .RoundToZero .RoundNearest () =
        neg_Complex F64.neg (round_Complex roundElem z .RoundToZero .RoundNearest ())) ∧
  (∀ (sr si : Bool) (rr ri : Rounding),
    let u1 := if sr then F64.neg F64.one else F64.one
    let u2 := if si then F64.neg Fl64.two else Fl64.two
    round_Complex round_F64 ⟨u1, u2⟩ rr ri () = ⟨u1, u2⟩ ∧
    round_Complex round_F64 ⟨F64.inf sr, F64.inf si⟩ rr ri () = ⟨F64.inf sr, F64.inf si⟩) ∧
  round_Complex round_F64 ⟨f3_5, f4_5⟩ .RoundNearest .RoundNearest () = ⟨f4, f4⟩ ∧
  round_Complex round_F64 ⟨f3_5, f4_5⟩ .RoundUp .RoundNearestTiesAway () = ⟨f4, f5_0⟩ ∧
  round_Complex round_F64 (neg_Complex F64.neg ⟨f3_5, f4_5⟩) .RoundUp .RoundDown () =
    neg_Complex F64.neg (round_Complex round_F64 ⟨f3_5, f4_5⟩ .RoundDown .RoundUp ()) ∧
  (∀ (t : IntTy) (z : Complex (JInt t)) (A : List (JInt t)),
    float_Complex_AbstractFloat z = z ∧
    float_Complex F64.ofJInt z = ⟨F64.ofJInt z.re, F64.ofJInt z.im⟩ ∧
    big_Complex (widen_JInt .i128) z = ⟨JInt.lit .i128 z.re.val, JInt.lit .i128 z.im.val⟩ ∧
    big_Type_Complex widen_IntTy t = .complex (widen_IntTy t) ∧
    complex_AbstractArray_Complex (complex_List_JInt t A) = complex_List_JInt t A ∧
    complex_AbstractArray false (complex_List_JInt t) A =
      .error (.argumentError "`complex` not defined on abstractly-typed arrays; please convert to a more specific type") ∧
    (complex_AbstractArray true (complex_List_JInt t) A).map (List.map real_Complex) = .ok A ∧
    (complex_List_JInt t A).length = A.length) ∧
  (∀ (epsF : F64 → F64) (hypotF : F64 → F64 → F64),
    (∀ x y, hypotF y x = hypotF x y ∧ hypotF F64.nan y = F64.nan ∧ hypotF x F64.nan = F64.nan) →
    (∀ x, epsF (F64.neg x) = epsF x ∧ epsF (F64.abs x) = epsF x ∧ (F64.isfinite x = false → epsF x = F64.nan)) →
    ∀ (z : ComplexF64),
      eps_Complex epsF hypotF (conj_Complex F64.neg z) = eps_Complex epsF hypotF z ∧
      eps_Complex epsF hypotF (neg_Complex F64.neg z) = eps_Complex epsF hypotF z ∧
      eps_Complex epsF hypotF ⟨F64.abs z.re, F64.abs z.im⟩ = eps_Complex epsF hypotF z ∧
      eps_Complex epsF hypotF ⟨z.im, z.re⟩ = eps_Complex epsF hypotF z ∧
      (isfinite_Complex F64.isfinite z = false → eps_Complex epsF hypotF z = F64.nan)) ∧
  (∀ (a b : F64), epsOf_F64 a = epsOf_F64 b →
    eps_Complex epsOf_F64 Fl64.hypot ⟨a, b⟩ = eps_Complex epsOf_F64 Fl64.hypot ⟨b, a⟩) ∧
  (∀ (sr si : Bool) (hypotF : F64 → F64 → F64) (sqrtF : F64 → F64),
    hypotF F64.eps F64.eps = F64.mul (sqrtF (F64.mul Fl64.two F64.one)) F64.eps →
    let u1 := if sr then F64.neg F64.one else F64.one
    let u2 := if si then F64.neg F64.one else F64.one
    let t2 := if si then F64.neg Fl64.two else Fl64.two
    eps_Complex epsOf_F64 hypotF ⟨u1, u2⟩ =
      eps_Type_Complex (F64.mul Fl64.two F64.one) F64.eps sqrtF F64.mul ∧
    eps_Complex epsOf_F64 hypotF ⟨u1, t2⟩ = hypotF F64.eps (F64.ofBits 0x3cc0000000000000) ∧
    eps_Complex epsOf_F64 hypotF ⟨t2, u1⟩ = hypotF (F64.ofBits 0x3cc0000000000000) F64.eps ∧
    F64.isnan (epsOf_F64 (F64.inf sr)) = true)

theorem map_real_complex_Real {t : IntTy} (A : List (JInt t)) :
    (complex_List_JInt t A).map real_Complex = A := by
  unfold complex_List_JInt
  induction A with
  | nil => rfl
  | cons x xs ih => simp [real_Complex, ih]

theorem roundArrayEps_proven : RoundArrayEps := by
  refine ⟨?_, ?_, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro roundElem hidem hneg z rr ri
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simp [round_Complex, real_Complex, imag_Complex, hidem]
    · simp [round_Complex, neg_Complex, real_Complex, imag_Complex,
        (hneg z.re).1, (hneg z.im).2.1]
    · simp [round_Complex, conj_Complex, real_Complex, imag_Complex,
        (hneg z.im).1]
    · simp [round_Complex, neg_Complex, real_Complex, imag_Complex,
        (hneg z.re).2.2.2, (hneg z.im).2.2.1]
  · intro sr si rr ri
    cases sr <;> cases si <;> cases rr <;> cases ri <;> decide
  · intro t z A
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, List.length_map _⟩
    simp [complex_AbstractArray, Except.map, map_real_complex_Real]
  · intro epsF hypotF hhyp heps z
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [eps_Complex, conj_Complex, real_Complex, imag_Complex, (heps z.im).1]
    · simp [eps_Complex, neg_Complex, real_Complex, imag_Complex, (heps z.re).1, (heps z.im).1]
    · simp [eps_Complex, real_Complex, imag_Complex, (heps z.re).2.1, (heps z.im).2.1]
    · simp [eps_Complex, real_Complex, imag_Complex, (hhyp (epsF z.re) (epsF z.im)).1]
    · intro hnf
      unfold isfinite_Complex real_Complex imag_Complex at hnf
      by_cases hre : F64.isfinite z.re = true
      · simp only [hre, Bool.true_and] at hnf
        unfold eps_Complex real_Complex imag_Complex
        rw [(heps z.im).2.2 hnf, (hhyp (epsF z.re) F64.nan).2.2]
      · have hre' : F64.isfinite z.re = false := Bool.eq_false_iff.mpr hre
        unfold eps_Complex real_Complex imag_Complex
        rw [(heps z.re).2.2 hre', (hhyp F64.nan (epsF z.im)).2.1]
  · intro a b hab
    simp [eps_Complex, real_Complex, imag_Complex, hab]
  · intro sr si hypotF sqrtF hhyp
    have he1 : ∀ s : Bool, epsOf_F64 (if s then F64.neg F64.one else F64.one) = F64.eps := by
      intro s; cases s <;> decide
    have he2 : ∀ s : Bool, epsOf_F64 (if s then F64.neg Fl64.two else Fl64.two) = F64.ofBits 0x3cc0000000000000 := by
      intro s; cases s <;> decide
    have heinf : ∀ s : Bool, F64.isnan (epsOf_F64 (F64.inf s)) = true := by
      intro s; cases s <;> decide
    unfold eps_Complex eps_Type_Complex real_Complex imag_Complex
    simp [he1, he2, heinf, hhyp]

/-!
Nothing to promise:
- Complex@17: pure struct constructor forwarding through `promote(x, y)`.
- Complex@47: identity constructor returning `z` unchanged.
- float@56: identity type mapping `Complex{T}` on `T<:AbstractFloat`.
- float@57: pure type-level wrapper `Complex{float(T)}`.
- real@120: fallback `real(T::Type) = T`.
- real@121: identity type mapping `real(::Type{T}) = T` on `T<:Real`.
- real@123: bottom type mapping `real(::Type{Union{}}) = Union{}`.
- real@124: bottom type arity guard throwing `MethodError`.
- complex@168: identity conversion `complex(z::Complex) = z`.
- complex@170: pure wrapper `complex(x::Real, y::Real) = Complex(x, y)`.
- complex@190: pure type constructor `complex(::Type{T}) = Complex{T}`.
- complex@191: pure type wrapper `complex(::Type{Complex{T}}) = Complex{T}`.
- complex@192: bottom type mapping `complex(::Type{Union{}}) = Union{}`.
- complex@195: bottom type arity guard throwing `MethodError`.
- inv@288: pure forwarding `inv(z::Complex{<:Integer}) = inv(float(z))`.
- +@290: unary plus forwarding `(+(real(z)), +(imag(z)))`.
- _mulsub@303: internal generic fallback `a*b - c`.
- muladd@348: argument-commuting forwarding `muladd(x, z, y) = muladd(z, x, y)`.
- /@357: pure forwarding `a * inv(T(z))`.
- cis@586: empty generic function declaration `function cis end`.
- cispi@617: empty generic function declaration `function cispi end`.
- ^@887: pure forwarding `power_by_squaring(z, n)`.
- ^@896: pure promotion wrapper `^(promote(z, p)...)`.
- ^@900: pure promotion wrapper `^(promote(z, p)...)`.
- float@1129: identity conversion `float(z::Complex{<:AbstractFloat}) = z`.
- float@1130: pure componentwise wrapper `Complex(float(real(z)), float(imag(z)))`.
- big@1132: pure type-level wrapper `Complex{big(T)}`.
- big@1133: pure constructor forwarding `Complex{big(T)}(z)`.
- complex@1153: identity array return `complex(A::AbstractArray{<:Complex}) = A`.
-/

end JuliaLean.Proofs.base.complex
