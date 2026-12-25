import JuliaLean.base.complex
import JuliaLean.base.int
import JuliaLean.Registry.Types

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-!
# Property gaps of `base/complex.jl`: `muladd` with mixed BitInteger element types

The registered `GaussianRingLaws` clause fixes one element type `JInt t` for all three
`muladd` arguments; at a single width, wrapping arithmetic is a ring and every evaluation
order agrees. Julia's `muladd(a, b, c)` on numbers of different types promotes first
(`base/promotion.jl:510-514`) and then computes `a*b+c` (`base/promotion.jl:659`), so the
contract for independent factor widths `z::Complex{S1}`, `w::Complex{S2}` and an addend `x`
of element type `T` is the Gaussian-integer value `z*w + x` reduced into
`P = promote_type(S1, S2, T) = promote_type(promote_type(S1, S2), T)`.

The complex methods are evaluated with every scalar step dispatched on the runtime element
types (`Box`): same-type `muladd`/`_mulsub`, or their promoting generic methods, then the
`Complex(x::Real, y::Real)` constructor's own `promote`.
-/

namespace JuliaLean.Proofs.base.complex.gaps

open JuliaLean
open JuliaLean.base.complex

/-- A BitInteger value of any of the ten widths with its Julia type. -/
abbrev Box := Σ u : IntTy, JInt u

/-- A scalar step of the complex methods; it may throw from a checked promotion. -/
abbrev JB := Jl Box

def boxOf {u : IntTy} (x : JInt u) : JB := pure ⟨u, x⟩

/-- Embed a `Complex{JInt u}` argument. -/
def liftC {u : IntTy} (z : Complex (JInt u)) : Complex JB := ⟨boxOf z.re, boxOf z.im⟩

/-! ## Scalar dispatch -/

/-- `promote(x, y)`: `base/promotion.jl:441` returns same-type arguments unchanged; otherwise
`base/promotion.jl:397-401,423-428` converts both to `promote_type(T, S)`
(`base/int.jl:809-822`, `IntTy.promote`) with the checked BitInteger `convert`. -/
def promote2 (a b : Box) : Jl (Box × Box) :=
  if a.1 = b.1 then pure (a, b)
  else do
    let p := a.1.promote b.1
    let pa ← JuliaLean.base.int.convert p a.2
    let pb ← JuliaLean.base.int.convert p b.2
    pure (⟨p, pa⟩, ⟨p, pb⟩)

/-- `promote(x, y, z)`: `base/promotion.jl:441` for three equal types; otherwise
`base/promotion.jl:429-434` converts to `promote_type(T, S, U) =
promote_type(promote_type(T, S), U)` (`base/promotion.jl:328`). -/
def promote3 (a b c : Box) : Jl (Box × Box × Box) :=
  if a.1 = b.1 ∧ b.1 = c.1 then pure (a, b, c)
  else do
    let p := (a.1.promote b.1).promote c.1
    let pa ← JuliaLean.base.int.convert p a.2
    let pb ← JuliaLean.base.int.convert p b.2
    let pc ← JuliaLean.base.int.convert p c.2
    pure (⟨p, pa⟩, ⟨p, pb⟩, ⟨p, pc⟩)

/-- `muladd(x::T, y::T, z::T) where {T<:Number} = x*y+z`, `base/promotion.jl:659`, with the
BitInteger `*` and `+` of `base/int.jl:88-89`. -/
def muladdSame (a b c : Box) : Box :=
  ⟨_, JuliaLean.base.int.binop JuliaLean.base.int.add
    (JuliaLean.base.int.binop JuliaLean.base.int.mulSame a.2 b.2) c.2⟩

/-- *dispatch*: `muladd(a, b, c)` on three BitIntegers: the same-type method, or
`base/promotion.jl:510-514`:
```julia
function muladd(a::Number, b::Number, c::Number)
    _a, _b, _c = promote(a, b, c)
    ((a === false) || (b === false)) && return _c
    return muladd(_a, _b, _c)
end
```
No BitInteger is `false`, so the early return is never taken. -/
def muladdBox (a b c : Box) : Jl Box :=
  if a.1 = b.1 ∧ b.1 = c.1 then pure (muladdSame a b c)
  else do
    let (pa, pb, pc) ← promote3 a b c
    pure (muladdSame pa pb pc)

def muladdJ (a b c : JB) : JB := do muladdBox (← a) (← b) (← c)

/-- `-x`, `base/int.jl:86`. -/
def negJ (a : JB) : JB := do
  let a ← a
  pure ⟨a.1, JuliaLean.base.int.neg a.2⟩

/-- `x * y`: `base/int.jl:89`, promoted through `base/int.jl:1092-1100`. -/
def mulJ (a b : JB) : JB := do
  let a ← a
  let b ← b
  pure ⟨_, JuliaLean.base.int.binop JuliaLean.base.int.mulSame a.2 b.2⟩

/-- `promote(a, b, c)` as the three components consumed by `_mulsub_generic`. -/
def promote3J (a b c : JB) : JB × JB × JB :=
  let r : Jl (Box × Box × Box) := do promote3 (← a) (← b) (← c)
  (r.map (·.1), r.map (·.2.1), r.map (·.2.2))

/-- Whether three evaluated scalars share one element type (exceptions propagate through
either method alike). -/
def sameType3J (a b c : JB) : Bool :=
  match a, b, c with
  | .ok a, .ok b, .ok c => decide (a.1 = b.1 ∧ b.1 = c.1)
  | _, _, _ => true

/-- *dispatch*: `_mulsub` at master `f755f49`, `base/complex.jl:303-304`:
`_mulsub(a::T, b::T, c::T) where {T<:Real} = muladd(a, b, -c)` for one element type,
otherwise `_mulsub(a, b, c) = _mulsub(promote(a, b, c)...)`. -/
def mulsubJ (a b c : JB) : JB :=
  if sameType3J a b c then _mulsub_Real muladdJ negJ a b c
  else _mulsub_generic promote3J (_mulsub_Real muladdJ negJ) a b c

/-- `Complex(x::Real, y::Real) = Complex(promote(x,y)...)`, `base/complex.jl:17`, then the
default constructor. -/
def complexJ (re im : JB) : Jl (Complex Box) := do
  let (r, i) ← promote2 (← re) (← im)
  pure ⟨r, i⟩

/-! ## The complex methods -/

/-- `muladd(z::Complex, w::Complex, x::Complex)` at master `f755f49`, `base/complex.jl:305-307`:
```julia
muladd(z::Complex, w::Complex, x::Complex) =
    Complex(muladd(real(z), real(w), -_mulsub(imag(z), imag(w), real(x))),
            muladd(real(z), imag(w), muladd(imag(z), real(w), imag(x))))
```
The installed `muladd_Complex_Complex_Complex` has one element type and therefore fixes
`_mulsub` to its same-type method; here `_mulsub` is a parameter so that mixed element
types reach the generic method. -/
def muladdCCCSource {T : Type} (muladd : T → T → T → T) (mulsub : T → T → T → T)
    (neg : T → T) (z w x : Complex T) : Complex T :=
  ⟨muladd (real_Complex z) (real_Complex w) (neg (mulsub (imag_Complex z) (imag_Complex w) (real_Complex x))),
   muladd (real_Complex z) (imag_Complex w) (muladd (imag_Complex z) (real_Complex w) (imag_Complex x))⟩

/-- Master `muladd(z::Complex{S1}, w::Complex{S2}, x::Complex{T})`, with independent factor widths. -/
def muladdCCC {s1 s2 t : IntTy} (z : Complex (JInt s1)) (w : Complex (JInt s2))
    (x : Complex (JInt t)) : Jl (Complex Box) :=
  let r := muladdCCCSource muladdJ mulsubJ negJ (liftC z) (liftC w) (liftC x)
  complexJ r.re r.im

/-- Master `muladd(z::Complex{S1}, w::Complex{S2}, x::T)`, with independent factor widths,
`base/complex.jl:353-355`, through the installed `muladd_Complex_Complex_Real` with the
dispatched `_mulsub`. -/
def muladdCCR {s1 s2 t : IntTy} (z : Complex (JInt s1)) (w : Complex (JInt s2))
    (x : JInt t) : Jl (Complex Box) :=
  let r := muladd_Complex_Complex_Real muladdJ mulsubJ negJ mulJ (liftC z) (liftC w) (boxOf x)
  complexJ r.re r.im

/-! ## The contract -/

/-- With `fits`, the call returns without throwing a value of element type `P` whose components
are `re`, `im` reduced into `P`; without `fits`, it throws the promotion's `InexactError`.
Any other outcome fails. -/
def muladdResultOk (P : IntTy) (fits : Bool) (re im : Int) : Jl (Complex Box) → Bool
  | .ok v => fits && v.re.1 == P && v.re.2.val == wrapInt P re && v.im.1 == P &&
      v.im.2.val == wrapInt P im
  | .error (.inexactError _) => !fits
  | .error _ => false

/-- Whether an argument component converts to `P` (`convert(P, v)` does not throw
`InexactError`, `base/int.jl` BitInteger constructors). -/
def fitsIn (P : IntTy) (v : Int) : Bool := decide (P.min ≤ v ∧ v ≤ P.max)

abbrev MuladdComplexImpl :=
  ∀ {s1 s2 t : IntTy}, Complex (JInt s1) → Complex (JInt s2) → Complex (JInt t) → Jl (Complex Box)

abbrev MuladdRealImpl :=
  ∀ {s1 s2 t : IntTy}, Complex (JInt s1) → Complex (JInt s2) → JInt t → Jl (Complex Box)

/-- For `z :: Complex{S1}`, `w :: Complex{S2}` with independent factor widths and
`x :: Complex{T}` with any BitInteger `S1`, `S2`, `T`, and
`P = promote_type(S1, S2, T) = promote_type(promote_type(S1, S2), T)`: if every component
of `z`, `w`, `x` converts to `P`, then `muladd(z, w, x)` returns without throwing the
`Complex{P}` value `z*w + x` computed after promoting all arguments; otherwise it throws
the `InexactError` of that promotion. -/
def ComplexMuladdMixedComplexFor (impl : MuladdComplexImpl) : Prop :=
  ∀ (s1 s2 t : IntTy) (z : Complex (JInt s1)) (w : Complex (JInt s2)) (x : Complex (JInt t)),
    muladdResultOk ((s1.promote s2).promote t)
      ([z.re.val, z.im.val, w.re.val, w.im.val, x.re.val, x.im.val].all
        (fitsIn ((s1.promote s2).promote t)))
      (z.re.val * w.re.val - z.im.val * w.im.val + x.re.val)
      (z.re.val * w.im.val + z.im.val * w.re.val + x.im.val)
      (impl z w x) = true

/-- For `z :: Complex{S1}`, `w :: Complex{S2}` with independent factor widths and a real
`x :: T` with any BitInteger `S1`, `S2`, `T`, and
`P = promote_type(S1, S2, T) = promote_type(promote_type(S1, S2), T)`: if every component
of `z`, `w` and `x` converts to `P`, then `muladd(z, w, x)` returns without throwing the
`Complex{P}` value `z*w + x` computed after promoting all arguments; otherwise it throws
the `InexactError` of that promotion. -/
def ComplexMuladdMixedRealFor (impl : MuladdRealImpl) : Prop :=
  ∀ (s1 s2 t : IntTy) (z : Complex (JInt s1)) (w : Complex (JInt s2)) (x : JInt t),
    muladdResultOk ((s1.promote s2).promote t)
      ([z.re.val, z.im.val, w.re.val, w.im.val, x.val].all (fitsIn ((s1.promote s2).promote t)))
      (z.re.val * w.re.val - z.im.val * w.im.val + x.val)
      (z.re.val * w.im.val + z.im.val * w.re.val)
      (impl z w x) = true

def ComplexMuladdMixedComplex : Prop := ComplexMuladdMixedComplexFor muladdCCC
def ComplexMuladdMixedReal : Prop := ComplexMuladdMixedRealFor muladdCCR

/-! ## Worked checks on master -/

private def i1 : Complex (JInt .i64) := ⟨JInt.lit .i64 0, JInt.lit .i64 1⟩

-- `muladd(1im, 1im, 0x01) == 0 + 0im` and `muladd(1im, 1im, 0x01 + 0x00im) == 0 + 0im`.
example : muladdResultOk .i64 true 0 0 (muladdCCR i1 i1 (JInt.lit .u8 1)) = true := by decide
example : muladdResultOk .i64 true 0 0
    (muladdCCC i1 i1 (⟨JInt.lit .u8 1, JInt.lit .u8 0⟩ : Complex (JInt .u8))) = true := by decide
-- The promoted complex addend computes the imaginary product in `Int64`.
example : muladdResultOk .i64 true 0 256
    (muladdCCC (⟨JInt.lit .i8 0, JInt.lit .i8 16⟩ : Complex (JInt .i8))
      ⟨JInt.lit .i8 16, JInt.lit .i8 0⟩ (⟨JInt.lit .i64 0, JInt.lit .i64 0⟩ : Complex (JInt .i64)))
      = true := by decide
-- A negative `Int8` component does not convert to `UInt64`: `InexactError`.
example : muladdResultOk .u64 false 0 0
    (muladdCCR (⟨JInt.lit .i8 (-1), JInt.lit .i8 0⟩ : Complex (JInt .i8))
      ⟨JInt.lit .i8 1, JInt.lit .i8 0⟩ (JInt.lit .u64 0)) = true := by decide

-- All three argument element types differ, including the two factors.
example : muladdResultOk .i32 true 0 16
    (muladdCCC (⟨JInt.lit .i8 1, JInt.lit .i8 2⟩ : Complex (JInt .i8))
      (⟨JInt.lit .i16 3, JInt.lit .i16 4⟩ : Complex (JInt .i16))
      (⟨JInt.lit .i32 5, JInt.lit .i32 6⟩ : Complex (JInt .i32))) = true := by decide
example : muladdResultOk .i32 true 0 10
    (muladdCCR (⟨JInt.lit .i8 1, JInt.lit .i8 2⟩ : Complex (JInt .i8))
      (⟨JInt.lit .i16 3, JInt.lit .i16 4⟩ : Complex (JInt .i16))
      (JInt.lit .i32 5)) = true := by decide
-- Initial promotion to `UInt64` rejects the negative component for either addend method.
example : muladdResultOk .u64 false 0 0
    (muladdCCC (⟨JInt.lit .i8 (-1), JInt.lit .i8 0⟩ : Complex (JInt .i8))
      (⟨JInt.lit .i16 1, JInt.lit .i16 0⟩ : Complex (JInt .i16))
      (⟨JInt.lit .u64 0, JInt.lit .u64 0⟩ : Complex (JInt .u64))) = true := by decide
example : muladdResultOk .u64 false 0 0
    (muladdCCR (⟨JInt.lit .i8 (-1), JInt.lit .i8 0⟩ : Complex (JInt .i8))
      (⟨JInt.lit .i16 1, JInt.lit .i16 0⟩ : Complex (JInt .i16))
      (JInt.lit .u64 0)) = true := by decide

/-! ## Master refutation of the real-addend clause

`muladd(z::Complex, w::Complex, x::Real)` computes its imaginary part as
`muladd(real(z), imag(w), imag(z) * real(w))` (`base/complex.jl:355`): all three operands
have the element type `S` of `z`, `w`, so the product wraps in `S` before the constructor
promotes to `promote_type(S, T)`. With `z = Complex{Int8}(0, 16)`, `w = Complex{Int8}(16, 0)`,
`x = Int64(0)`, every component fits `Int64` and the model returns `0 + 0im`; the promoted
contract requires `0 + 256im`, which the method for the equivalent complex addend
`Complex{Int64}(0, 0)` returns (above). The ordinary unpromoted expression `z*w + x` also
evaluates to `0 + 0im`; the violation is of the promote-first `muladd` contract and of
agreement between the real and complex addend methods. -/

theorem complexMuladdMixedReal_refuted : ¬ ComplexMuladdMixedReal := by
  intro h
  have bad := h .i8 .i8 .i64 ⟨JInt.lit .i8 0, JInt.lit .i8 16⟩ ⟨JInt.lit .i8 16, JInt.lit .i8 0⟩
    (JInt.lit .i64 0)
  revert bad
  decide

open JuliaLean.Registry

/-- Entries of this gap file. -/
def entries : List JuliaLean.Registry.Entry := [
  { id := "complex-muladd-mixed-int-complex-addend", juliaFile := "base/complex.jl"
    juliaFns := ["muladd(::Complex, ::Complex, ::Complex)", "_mulsub(a, b, c)",
      "_mulsub(a::T, b::T, c::T) where {T<:Real}", "muladd(::Number, ::Number, ::Number)"]
    statement := "For z :: Complex{S1}, w :: Complex{S2} with independent factor widths and x :: Complex{T} with any BitInteger S1, S2, T (all ten widths, independently) and P = promote_type(S1, S2, T) = promote_type(promote_type(S1, S2), T): if every component of z, w, x converts to P, muladd(z, w, x) returns without throwing the Complex{P} whose parts are re(z)re(w) - im(z)im(w) + re(x) and re(z)im(w) + im(z)re(w) + im(x) reduced modulo 2^bits(P), i.e. z*w + x after promoting all arguments; otherwise it throws InexactError from that promotion and nothing else."
    source := "base/math.jl:1245-1265 (muladd docstring: computes x*y+z); base/promotion.jl:510-514 (mixed muladd promotes first)"
    status := .todo
    prop := ``ComplexMuladdMixedComplex
    notes := "Master: muladd(1im, 1im, 0x01 + 0x00im), a promoted imaginary product, and unregistered decide checks with independent factor widths and checked promotion failures. The proof is still open; it is expected to need wrapInt congruence through promote3/convert. Pre-fix (parent of #59688) refutation: research/expansion/prefix/issue-59684/PreFix.lean." },
  { id := "complex-muladd-mixed-int-real-addend", juliaFile := "base/complex.jl"
    juliaFns := ["muladd(::Complex, ::Complex, ::Real)", "_mulsub(a, b, c)",
      "_mulsub(a::T, b::T, c::T) where {T<:Real}", "muladd(::Number, ::Number, ::Number)"]
    statement := "For z :: Complex{S1}, w :: Complex{S2} with independent factor widths and real x :: T with any BitInteger S1, S2, T (all ten widths, independently) and P = promote_type(S1, S2, T) = promote_type(promote_type(S1, S2), T): if every component of z, w and x converts to P, muladd(z, w, x) returns without throwing the Complex{P} whose parts are re(z)re(w) - im(z)im(w) + x and re(z)im(w) + im(z)re(w) reduced modulo 2^bits(P), i.e. z*w + x after promoting all arguments; otherwise it throws InexactError from that promotion and nothing else."
    source := "base/math.jl:1245-1265 (muladd docstring: computes x*y+z); base/promotion.jl:510-514 (mixed muladd promotes first)"
    status := .refuted
    refutationEvidence := .runtime
    prop := ``ComplexMuladdMixedReal
    thm := some ``complexMuladdMixedReal_refuted
    issue := "No exact duplicate found; related issue #59684 (closed), PR #62005 (open). Queries: muladd complex mixed integer imaginary; muladd Int8; muladd promotion."
    notes := "Confirmed on Julia 1.13.2 and master f755f49. A real Int64 zero addend gives 0 + 0im for Complex{Int8}(0,16) and Complex{Int8}(16,0), while an equal complex addend and explicit promotion give 0 + 256im. Ordinary unpromoted z*w+x is also 0 + 0im. The refutation concerns the requested promote-first consistency expectation; the public muladd documentation permits merged evaluation, and whether its generic promotion rule must hold for specialized complex methods needs clarification. Classified P3 documentation/consistency. The historical #59684 witness is fixed, while narrow imaginary multiplication is a residual unpromoted-arithmetic case." }
]

end JuliaLean.Proofs.base.complex.gaps
