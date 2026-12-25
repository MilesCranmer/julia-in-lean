import JuliaLean.base.complex
import JuliaLean.Registry.Types
import JuliaLean.base.float

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

/-!
# Properties of `base/complex.jl`

Specifications of the methods modelled in `JuliaLean.base.complex`, stated from the
docstrings, the manual, and mathematical/IEEE invariants, with their proofs and refutations.

## Nothing to promise (pure forwarding / plumbing / empty generic declarations)
- `Complex@17`: `Complex(x::Real, y::Real) = Complex(promote(x,y)...)` — pure forwarding to `promote` and the inner struct constructor (also covered in `complex-type-algebra`).
- `Complex@47`: `Complex(z::Complex) = z` — identity constructor on an already-complex argument (also covered in `complex-type-algebra`).
- `float@56`: `float(::Type{Complex{T}}) where {T<:AbstractFloat} = Complex{T}` — identity type mapping on complex float types (also covered in `complex-type-algebra`).
- `float@57`: `float(::Type{Complex{T}}) where {T} = Complex{float(T)}` — pure forwarding of `float(T)` into `Complex{...}` (also covered in `complex-type-algebra`).
- `real@120`: `real(T::Type) = typeof(real(zero(T)))` — pure fallback forwarding `zero`, `real`, and `typeof`.
- `real@121`: `real(::Type{T}) where {T<:Real} = T` — identity type mapping on real types (also covered in `complex-type-algebra`).
- `real@123`: `real(::Type{Union{}}) = Union{}` — bottom-type dispatch identity (also covered in `complex-type-algebra`).
- `real@124`: `real(::Type{Union{}}, slurp...) = throw(MethodError(real, (Union{}, slurp...)))` — bottom-type arity pruning throwing `MethodError` (also covered in `complex-type-algebra`).
- `complex@168`: `complex(z::Complex) = z` — identity conversion on an already-complex value (also covered in `complex-type-algebra`).
- `complex@169`: `complex(x::Real) = Complex(x)` — pure forwarding to `Complex(x)` (also covered in `complex-type-algebra`).
- `complex@170`: `complex(x::Real, y::Real) = Complex(x, y)` — pure forwarding to `Complex(x, y)` (also covered in `complex-type-algebra`).
- `complex@190`: `complex(::Type{T}) where {T<:Real} = Complex{T}` — wraps a real type `T` in `Complex{T}` (also covered in `complex-type-algebra`).
- `complex@191`: `complex(::Type{Complex{T}}) where {T<:Real} = Complex{T}` — identity on `Complex{T}` (also covered in `complex-type-algebra`).
- `complex@192`: `complex(::Type{Union{}}) = Union{}` — bottom-type dispatch identity (also covered in `complex-type-algebra`).
- `complex@195`: `complex(::Type{Union{}}, slurp...) = throw(MethodError(complex, (Union{}, slurp...)))` — bottom-type arity pruning throwing `MethodError` (also covered in `complex-type-algebra`).
- `inv@288`: `inv(z::Complex{<:Integer}) = inv(float(z))` — pure forwarding to `float` and `inv` (also covered in `complex-inv-properties`).
- `+@290`: `+(z::Complex) = Complex(+real(z), +imag(z))` — unary `+` forwarding to componentwise unary `+` (also covered in `complex-gaussian-ring`).
- `_mulsub@303`: `_mulsub(a, b, c) = _mulsub(promote(a, b, c)...)` — pure promotion forwarding helper (also covered in `complex-gaussian-ring`).
- `muladd@348`: `muladd(x::Real, z::Complex, y::Union{Real,Complex}) = muladd(z, x, y)` — argument-commuting forwarding wrapper (also covered in `complex-gaussian-ring`).
- `/@357`: `/(a::R, z::S) where {R<:Real,S<:Complex} = (T = promote_type(R,S); a*inv(T(z)))` — pure forwarding to `promote_type`, conversion, `inv`, and `*` (also covered in `complex-div-scaling-and-inf`).
- `cis@586`: `function cis end` — empty generic function declaration with no method body.
- `cispi@617`: `function cispi end` — empty generic function declaration with no method body.
- `log10@695`: `log10(z::Complex) = (a = log(z); a/log(oftype(real(a),10)))` — pure scaling of `log(z)` by `log(10)` (also covered in `complex-exp-log-special-values`).
- `log2@699`: `log2(z::Complex) = (a = log(z); a/log(oftype(real(a),2)))` — pure scaling of `log(z)` by `log(2)` (also covered in `complex-exp-log-special-values`).
- `^@882`: `^(z::Complex{T}, p::Complex{T}) where T<:Real = _cpow(z, p)` — pure forwarding to `_cpow` (also covered in `complex-pow-bool-and-zero`).
- `^@883`: `^(z::Complex{T}, p::T) where T<:Real = _cpow(z, p)` — pure forwarding to `_cpow` (also covered in `complex-pow-bool-and-zero`).
- `^@884`: `^(z::T, p::Complex{T}) where T<:Real = _cpow(z, p)` — pure forwarding to `_cpow` (also covered in `complex-pow-bool-and-zero`).
- `^@886`: `^(z::Complex, n::Bool) = n ? z : one(z)` — ambiguity-resolving forwarding to `one(z)` (also covered in `complex-pow-bool-and-zero`).
- `^@887`: `^(z::Complex, n::Integer) = z^Complex(n)` — pure forwarding to `Complex(n)` and `^` (also covered in `complex-pow-bool-and-zero`).
- `^@889`: `^(z::Complex{<:AbstractFloat}, n::Bool) = n ? z : one(z)` — ambiguity-resolving forwarding to `one(z)` (also covered in `complex-pow-bool-and-zero`).
- `^@890`: `^(z::Complex{<:Integer}, n::Bool) = n ? z : one(z)` — ambiguity-resolving forwarding to `one(z)` (also covered in `complex-pow-bool-and-zero`).
- `^@896`: `^(z::Complex{T}, p::S) where {T<:Real,S<:Real}` — pure promotion forwarding to `promote_type(T,S)` and `^` (also covered in `complex-pow-bool-and-zero`).
- `^@900`: `^(z::T, p::Complex{S}) where {T<:Real,S<:Real}` — pure promotion forwarding to `promote_type(T,S)` and `^` (also covered in `complex-pow-bool-and-zero`).
- `tan@943`: `tan(z::Complex) = (w = tanh(Complex(-zi, zr)); Complex(imag(w), -real(w)))` — rotation wrapper around `tanh` (also unfolded with `tanh_Complex` in `complex-trig-hyperbolic-identities`).
- `atan@986`: `atan(z::Complex) = (w = atanh(Complex(-imag(z),real(z))); Complex(imag(w),-real(w)))` — rotation wrapper around `atanh` (also unfolded with `atanh_Complex` in `complex-trig-hyperbolic-identities`).
- `sinh@991`: `sinh(z::Complex) = (w = sin(Complex(zi, zr)); Complex(imag(w),real(w)))` — rotation wrapper around `sin` (also unfolded with `sin_Complex` in `complex-trig-hyperbolic-identities`).
- `cosh@997`: `cosh(z::Complex) = cos(Complex(zi,-zr))` — rotation wrapper around `cos` (also unfolded with `cos_Complex` in `complex-trig-hyperbolic-identities`).
- `asinh@1024`: `asinh(z::Complex) = (w = asin(Complex(-imag(z),real(z))); Complex(imag(w),-real(w)))` — rotation wrapper around `asin` (also unfolded with `asin_Complex` in `complex-trig-hyperbolic-identities`).
- `float@1129`: `float(z::Complex{<:AbstractFloat}) = z` — identity on complex floats (also covered in `complex-round-array-eps`).
- `float@1130`: `float(z::Complex) = Complex(float(real(z)), float(imag(z)))` — componentwise forwarding to `float` (also covered in `complex-round-array-eps`).
- `big@1132`: `big(::Type{Complex{T}}) where {T<:Real} = Complex{big(T)}` — pure type forwarding to `big(T)` (also covered in `complex-round-array-eps`).
- `big@1133`: `big(z::Complex{T}) where {T<:Real} = Complex{big(T)}(z)` — pure forwarding to `Complex{big(T)}(z)` (also covered in `complex-round-array-eps`).
- `complex@1153`: `complex(A::AbstractArray{<:Complex}) = A` — identity on complex arrays (also covered in `complex-round-array-eps`).
-/

namespace JuliaLean.Proofs.base.complex

open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.Registry JuliaLean.base.complex

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun hc => Except.ok.inj hc |> h)
  | .error a, .error b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun hc => Except.error.inj hc |> h)
  | .ok _, .error _ => isFalse (by intro h; cases h)
  | .error _, .ok _ => isFalse (by intro h; cases h)

/-! ## Specification vocabulary -/

/-- Whether a `Jl` computation returned normally. -/
def jlOk {α : Type} : Jl α → Bool
  | .ok _ => true
  | .error _ => false

/-- Exact value of a finite binary64 number as a fraction `(num, den)` with `den > 0`. -/
def ratOf (x : F64) : Int × Int := ((F64.toRat x).1, ((F64.toRat x).2 : Int))

/-- Numerator and denominator of the exact real part `(ac + bd)/(c² + d²)` of `z / w`. -/
def exactDivRe (z w : ComplexF64) : Int × Int :=
  let (na, da) := ratOf z.re
  let (nb, db) := ratOf z.im
  let (nc, dc) := ratOf w.re
  let (nd, dd) := ratOf w.im
  ((na * nc * db * dd + nb * nd * da * dc) * dc * dd,
   da * db * (nc * nc * dd * dd + nd * nd * dc * dc))

/-- Exact `x * y`: the binary64 product is finite and equal to the rational product. -/
def exactMul (x y : F64) : Bool :=
  let p := ratOf (F64.mul x y)
  let a := ratOf x
  let b := ratOf y
  F64.isfinite (F64.mul x y) && p.1 * (a.2 * b.2) == a.1 * b.1 * p.2

/-- Exact `x + y` (`sign = 1`) or `x - y` (`sign = -1`): finite and equal to the rational sum. -/
def exactAdd (x y : F64) (sign : Int) : Bool :=
  let s := if sign < 0 then F64.sub x y else F64.add x y
  let p := ratOf s
  let a := ratOf x
  let b := ratOf y
  F64.isfinite s && p.1 * (a.2 * b.2) == (a.1 * b.2 + sign * b.1 * a.2) * p.2

/-- Exact Gaussian-integer product. -/
def gmul (a b : Int × Int) : Int × Int := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- Exact Gaussian-integer power by repeated multiplication. -/
def gpow (a : Int × Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => gmul (gpow a n) a

/-- `t` can represent the mathematical integer `z` without overflow. -/
def fits (t : IntTy) (z : Int) : Prop := t.min ≤ z ∧ z ≤ t.max

/-- Widening map on signed `IntTy` below 128 bits (`base/int.jl:911-914`). -/
def widenSignedInt : IntTy → Option IntTy
  | .i8 => some .i16
  | .i16 => some .i32
  | .i32 => some .i64
  | .i64 => some .i128
  | _ => none

/-! ## Two's-complement modular reduction lemmas -/

theorem wrapInt_congr (t : IntTy) {a b : Int}
    (h : a % ((2 ^ t.bits : Nat) : Int) = b % ((2 ^ t.bits : Nat) : Int)) :
    wrapInt t a = wrapInt t b := by
  cases t <;> simp only [wrapInt, IntTy.signed, IntTy.bits] at h ⊢ <;> simp at h ⊢ <;> omega

theorem wrapInt_emod_self (t : IntTy) (z : Int) :
    wrapInt t z % ((2 ^ t.bits : Nat) : Int) = z % ((2 ^ t.bits : Nat) : Int) := by
  cases t <;> simp only [wrapInt, IntTy.signed, IntTy.bits] <;> simp <;> omega

@[simp] theorem wrapInt_wrapInt (t : IntTy) (z : Int) : wrapInt t (wrapInt t z) = wrapInt t z :=
  wrapInt_congr t (wrapInt_emod_self t z)

@[simp] theorem wrapInt_val {t : IntTy} (x : JInt t) : wrapInt t x.val = x.val :=
  wrapInt_of_inRange t x.val x.property

@[simp] theorem wrapInt_add_left (t : IntTy) (a b : Int) : wrapInt t (wrapInt t a + b) = wrapInt t (a + b) :=
  wrapInt_congr t (by rw [Int.add_emod, wrapInt_emod_self, ← Int.add_emod])

@[simp] theorem wrapInt_add_right (t : IntTy) (a b : Int) : wrapInt t (a + wrapInt t b) = wrapInt t (a + b) :=
  wrapInt_congr t (by rw [Int.add_emod, wrapInt_emod_self, ← Int.add_emod])

@[simp] theorem wrapInt_sub_left (t : IntTy) (a b : Int) : wrapInt t (wrapInt t a - b) = wrapInt t (a - b) :=
  wrapInt_congr t (by rw [Int.sub_emod, wrapInt_emod_self, ← Int.sub_emod])

@[simp] theorem wrapInt_sub_right (t : IntTy) (a b : Int) : wrapInt t (a - wrapInt t b) = wrapInt t (a - b) :=
  wrapInt_congr t (by rw [Int.sub_emod, wrapInt_emod_self, ← Int.sub_emod])

@[simp] theorem wrapInt_mul_left (t : IntTy) (a b : Int) : wrapInt t (wrapInt t a * b) = wrapInt t (a * b) :=
  wrapInt_congr t (by rw [Int.mul_emod, wrapInt_emod_self, ← Int.mul_emod])

@[simp] theorem wrapInt_mul_right (t : IntTy) (a b : Int) : wrapInt t (a * wrapInt t b) = wrapInt t (a * b) :=
  wrapInt_congr t (by rw [Int.mul_emod, wrapInt_emod_self, ← Int.mul_emod])

@[simp] theorem wrapInt_neg (t : IntTy) (a : Int) : wrapInt t (-wrapInt t a) = wrapInt t (-a) :=
  wrapInt_congr t (by cases t <;> simp only [wrapInt, IntTy.signed, IntTy.bits] <;> simp <;> omega)

@[simp] theorem jint_add_val {t : IntTy} (a b : JInt t) : (a + b).val = wrapInt t (a.val + b.val) := rfl
@[simp] theorem jint_sub_val {t : IntTy} (a b : JInt t) : (a - b).val = wrapInt t (a.val - b.val) := rfl
@[simp] theorem jint_mul_val {t : IntTy} (a b : JInt t) : (a * b).val = wrapInt t (a.val * b.val) := rfl
@[simp] theorem jint_neg_val {t : IntTy} (a : JInt t) : (-a).val = wrapInt t (-a.val) := rfl
@[simp] theorem jint_wrap_val (t : IntTy) (x : Int) : (JInt.wrap t x).val = wrapInt t x := rfl
@[simp] theorem jint_lit_val (t : IntTy) (x : Int) : (JInt.lit t x).val = wrapInt t x := rfl

theorem neg_neg_jint {t : IntTy} (x : JInt t) : -(-x) = x := by
  apply Subtype.ext
  change wrapInt t (-wrapInt t (-x.val)) = x.val
  rw [wrapInt_neg, Int.neg_neg, wrapInt_val]


end JuliaLean.Proofs.base.complex
