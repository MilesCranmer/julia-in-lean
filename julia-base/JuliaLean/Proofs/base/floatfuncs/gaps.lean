import JuliaLean.Reasonable
import JuliaLean.base.floatfuncs
import JuliaLean.base.checked
import JuliaLean.Registry.Types

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-!
# Property gaps of `base/floatfuncs.jl`: integer `isapprox` at every BitInteger width

The registered `IntIsapproxFormula` instances fix `Int64` arguments and tolerances. This file
instantiates the source-mirrored `isapprox_Integer` (`base/floatfuncs.jl:289-303` at master
`f755f49`) with the installed BitInteger operations for all ten `BitInteger` widths, for
arguments of two independent widths and tolerances of two further independent widths, and
states the docstring formula (`base/floatfuncs.jl:166-170`) over unbounded integers:
`isapprox(x, y; atol, rtol)` is `x == y || |x - y| <= max(atol, rtol*max(|x|, |y|))`
computed exactly.

Values whose Julia type depends on the dispatch (`uabs`, `promote`, `max`, `widen`) are
carried with their type tag: `Box` for a BitInteger of any width, `IVal` additionally for the
`BigInt` that `widen(::Type{UInt128})` returns.
-/

namespace JuliaLean.Proofs.base.floatfuncs.gaps

open JuliaLean
open JuliaLean.base.floatfuncs

/-! ## Tagged integer values -/

/-- A BitInteger value of any of the ten widths with its Julia type. -/
abbrev Box := Σ u : IntTy, JInt u

/-- An integer value reachable in integer `isapprox`: a BitInteger, or the `BigInt` that
`widen` returns for the 128-bit types (`base/gmp.jl:298-299`). -/
inductive IVal where
  | bits (u : IntTy) (x : JInt u)
  | big (z : Int)

/-- The mathematical value. -/
def IVal.val : IVal → Int
  | .bits _ x => x.val
  | .big z => z

def IVal.ofBox (a : Box) : IVal := .bits a.1 a.2

/-- `x <= y`: two BitIntegers use the installed `<=` dispatch (`base/int.jl:577-589`,
promotion otherwise); a comparison involving a `BigInt` is exact (`base/gmp.jl` `cmp`). -/
def leV : IVal → IVal → Bool
  | .bits _ x, .bits _ y => JuliaLean.base.int.le x y
  | a, b => decide (a.val ≤ b.val)

/-- `x < y`, dispatched as `leV`. -/
def ltV : IVal → IVal → Bool
  | .bits _ x, .bits _ y => JuliaLean.base.int.lt x y
  | a, b => decide (a.val < b.val)

/-- `x == y`, dispatched as `leV`. -/
def eqV : IVal → IVal → Bool
  | .bits _ x, .bits _ y => JuliaLean.base.int.eq x y
  | a, b => decide (a.val = b.val)

/-- `max(x, y)`: `base/int.jl:591-595` (`ifelse(x < y, y % R, x % R)`) for BitIntegers;
exact for `BigInt`. -/
def maxV : IVal → IVal → IVal
  | .bits _ x, .bits _ y => .bits _ (JuliaLean.base.int.jmax x y)
  | a, b => .big (Max.max a.val b.val)

/-- `x * y`: unchecked promoted multiplication (`base/int.jl:1092-1100`); exact for `BigInt`. -/
def mulV : IVal → IVal → IVal
  | .bits _ x, .bits _ y => .bits _ (JuliaLean.base.int.binop JuliaLean.base.int.mulSame x y)
  | a, b => .big (a.val * b.val)

/-- `x + y`: unchecked promoted addition (`base/int.jl:1092-1100`); exact for `BigInt`. -/
def addV : IVal → IVal → IVal
  | .bits _ x, .bits _ y => .bits _ (JuliaLean.base.int.binop JuliaLean.base.int.add x y)
  | a, b => .big (a.val + b.val)

/-- `abs(x)`: `base/int.jl:233-234` (`flipsign(x, x)`, so `abs(typemin) == typemin`);
exact for `BigInt`. -/
def absV : IVal → IVal
  | .bits _ x => .bits _ (JuliaLean.base.int.abs x)
  | .big z => .big (if z < 0 then -z else z)

/-- `promote(x, y)`: the same-type method returns its arguments (`base/promotion.jl:441`);
otherwise `convert(promote_type(T, S), ·)` of each argument (`base/promotion.jl:397-401,
423-428`), with the checked BitInteger `convert` (InexactError when out of range) and the
BitInteger promotion rules of `base/int.jl:809-822` (`IntTy.promote`). Mixing with a
`BigInt` converts exactly to `BigInt`. -/
def promoteV : IVal → IVal → Jl (IVal × IVal)
  | .bits u x, .bits v y =>
      if u = v then pure (.bits u x, .bits v y)
      else do
        let p := u.promote v
        let px ← JuliaLean.base.int.convert p x
        let py ← JuliaLean.base.int.convert p y
        pure (.bits p px, .bits p py)
  | a, b => pure (.big a.val, .big b.val)

/-- `mul_with_overflow(x::T, y::T)`, `base/checked.jl:239-240`: `checked_smul_int` for signed
and `checked_umul_int` for unsigned `T`. No method exists for other argument types. -/
def mulWithOverflowV : IVal → IVal → Jl (IVal × Bool)
  | .bits u x, .bits v y =>
      if u = v then
        if h : u.signed = true then
          let r := JuliaLean.base.checked.mulWithOverflowSigned h x (JuliaLean.base.int.remT u y)
          pure (.bits u r.1, r.2)
        else
          let r := JuliaLean.base.checked.mulWithOverflowUnsigned (by simpa using h) x
            (JuliaLean.base.int.remT u y)
          pure (.bits u r.1, r.2)
      else .error (.methodError "mul_with_overflow")
  | _, _ => .error (.methodError "mul_with_overflow")

/-- `widen(x)` (`base/int.jl:911-919`; `BigInt` for the 128-bit types, `base/gmp.jl:298-299`). -/
def widenV (a : Box) : IVal :=
  match JuliaLean.base.int.widenType a.1 with
  | some w => .bits w (JuliaLean.base.int.widenTo w a.2)
  | none => .big a.2.val

/-! ## Box operations used by `_uabsdiff` -/

/-- `minmax(x, y)`, `base/int.jl:599`. -/
def boxMinmax (a b : Box) : Box × Box :=
  let p := JuliaLean.base.int.minmax_BitInteger a.2 b.2
  (⟨_, p.1⟩, ⟨_, p.2⟩)

/-- `unsigned(x)`, `base/int.jl` (`unsigned(x::BitSigned)` reinterprets). -/
def boxUnsigned (a : Box) : Box := ⟨_, JuliaLean.base.int.unsigned a.2⟩

/-- `x - y`, unchecked (`base/int.jl:87`, promoted via `base/int.jl:1092-1100`). -/
def boxSub (a b : Box) : Box := ⟨_, JuliaLean.base.int.binop JuliaLean.base.int.sub a.2 b.2⟩

/-- `-x`, unchecked (`base/int.jl:86`). -/
def boxNeg (a : Box) : Box := ⟨_, JuliaLean.base.int.neg a.2⟩

def boxLt (a b : Box) : Bool := JuliaLean.base.int.lt a.2 b.2

/-! ## Instantiation of the `_uabsdiff` and `_uabsdiff_le` methods -/

/-- `_mixed_uabsdiff(x::BitSigned, y::BitUnsigned)`, `base/floatfuncs.jl:261-267`:
`U = promote_type(unsigned(typeof(x)), typeof(y))`, `v, u = x % U, y % U`, `x < 0` against
the `Int` literal `0`. -/
def mixedOps {s t : IntTy} : MixedUabsdiffOps (JInt s) (JInt t) Box where
  unsignedSigned := fun x => ⟨s.toUnsigned.promote t, JuliaLean.base.int.remT _ x⟩
  unsigned := fun y => ⟨s.toUnsigned.promote t, JuliaLean.base.int.remT _ y⟩
  lessMixed := fun x y => JuliaLean.base.int.lt x y
  sub := boxSub
  neg := boxNeg
  less := boxLt
  isnegative := fun x => JuliaLean.base.int.lt x (JuliaLean.base.int.lit .i64 0)

/-- `_uabsdiff(x::BitSigned, y::BitUnsigned)` result step, `base/floatfuncs.jl:269-272`:
`carried ? widen(m) + widen(u) : d`. -/
def mixedResultOps : UabsdiffMixedResultOps Box IVal where
  narrow := IVal.ofBox
  widenedSum := fun m u => addV (widenV m) (widenV u)

/-- `_uabsdiff_le(x::BitSigned, y::BitUnsigned, b)`, `base/floatfuncs.jl:277-283`:
`b > typemax(d)`, `_widesum_le(m, u, b) = widen(m) + widen(u) <= b`, `d <= b`. -/
def mixedLeOps {s t : IntTy} : MixedUabsdiffLeOps (JInt s) (JInt t) Box IVal IVal where
  mixedOps := mixedOps
  boundGreaterThanTypemax := fun b d => ltV (.bits d.1 (JuliaLean.base.int.typemax d.1)) b
  widesumOps := { widen := widenV, add := addV, le := leV }
  distanceLe := fun d b => leV (IVal.ofBox d) b

/-- `_uabsdiff(x::BitSigned, y::BitSigned)`, `base/floatfuncs.jl:253-257`. -/
def signedOps : UabsdiffSignedOps Box Box IVal where
  minmax := boxMinmax
  unsigned := boxUnsigned
  sub := fun a b => IVal.ofBox (boxSub a b)

/-- `_uabsdiff(x::BitUnsigned, y::BitUnsigned)`, `base/floatfuncs.jl:249-252`. -/
def unsignedOps : UabsdiffUnsignedOps Box IVal where
  minmax := boxMinmax
  sub := fun a b => IVal.ofBox (boxSub a b)

/-- `_uabsdiff(x::Integer, y::Integer) = x < y ? y - x : x - y` and
`_uabsdiff_le(x::Integer, y::Integer, b) = _uabsdiff(x, y) <= b`, `base/floatfuncs.jl:244,275`. -/
def differenceOps {s t : IntTy} : IntegerDifferenceOps (JInt s) (JInt t) IVal IVal where
  less := fun x y => JuliaLean.base.int.lt x y
  subXY := fun x y => .bits _ (JuliaLean.base.int.binop JuliaLean.base.int.sub x y)
  subYX := fun y x => .bits _ (JuliaLean.base.int.binop JuliaLean.base.int.sub y x)
  leBound := leV

/-- *dispatch*: `_uabsdiff(x, y)` for two BitIntegers, `base/floatfuncs.jl:249-273`. -/
def uabsdiffBits {s t : IntTy} (x : JInt s) (y : JInt t) : IVal :=
  if s.signed then
    if t.signed then uabsdiff_BitSigned signedOps ⟨s, x⟩ ⟨t, y⟩
    else uabsdiff_BitSigned_BitUnsigned mixedOps mixedResultOps x y
  else
    if t.signed then uabsdiff_BitUnsigned_BitSigned mixedOps mixedResultOps x y
    else uabsdiff_BitUnsigned unsignedOps ⟨s, x⟩ ⟨t, y⟩

/-- *dispatch*: `_uabsdiff_le(x, y, b)` for two BitIntegers, `base/floatfuncs.jl:275-284`:
the mixed-signedness methods, otherwise the generic `_uabsdiff(x, y) <= b`. -/
def uabsdiffLeBits {s t : IntTy} (x : JInt s) (y : JInt t) (b : IVal) : Bool :=
  if s.signed then
    if t.signed then uabsdiffLe_Integer differenceOps uabsdiffBits x y b
    else uabsdiffLe_BitSigned_BitUnsigned mixedLeOps x y b
  else
    if t.signed then uabsdiffLe_BitUnsigned_BitSigned mixedLeOps x y b
    else uabsdiffLe_Integer differenceOps uabsdiffBits x y b

/-- `_scaled_rtol(rtol::BitInteger, scale::BitInteger) = mul_with_overflow(promote(rtol,
scale)...)`, `base/floatfuncs.jl:286-287`. Every tolerance here is a BitInteger, so the
BitInteger method is selected. -/
def scaledRtolOps : ScaledRtolOps IVal IVal IVal where
  bitInteger := true
  mulReal := fun rtol scale => pure (mulV rtol scale)
  bitRtol := pure
  bitScale := pure
  promote := promoteV
  mulWithOverflow := mulWithOverflowV

/-- The installed integer `isapprox` callees for `x::JInt s`, `y::JInt t` and BitInteger
tolerances, with the default `norm = abs`; `atol < 1` and `rtol == 0` compare against the
`Int` literals `1` and `0`. -/
def integerOps (s t : IntTy) : IntegerApproxOps (JInt s) (JInt t) IVal IVal IVal IVal where
  equal := fun x y => JuliaLean.base.int.eq x y
  normIsAbs := true
  atolLessOne := fun atol => ltV atol (.bits .i64 (JuliaLean.base.int.lit .i64 1))
  rtolIsZero := fun rtol => eqV rtol (.bits .i64 (JuliaLean.base.int.lit .i64 0))
  uabsX := fun x => .bits _ (JuliaLean.base.float.uabs x)
  uabsY := fun y => .bits _ (JuliaLean.base.float.uabs y)
  maxMagnitude := maxV
  scaledRtol := scaledRtolOps
  difference := differenceOps
  uabsdiff := uabsdiffBits
  uabsdiffLe := fun x y b => pure (uabsdiffLeBits x y b)
  normDifference := absV
  normUabsX := fun x => absV (.bits _ (JuliaLean.base.float.uabs x))
  normUabsY := fun y => absV (.bits _ (JuliaLean.base.float.uabs y))
  maxValues := maxV
  maxBound := maxV
  mulBound := mulV
  le := leV

/-- `isapprox(x::Integer, y::Integer; atol, rtol)` at master `f755f49`
(`base/floatfuncs.jl:289-303`) for BitInteger arguments and tolerances of any widths. -/
def isapproxBits {s t a r : IntTy} (x : JInt s) (y : JInt t) (atol : JInt a) (rtol : JInt r) :
    Jl Bool :=
  isapprox_Integer (integerOps s t) x y (.bits a atol) (.bits r rtol)

/-! ## The exact formula -/

/-- The docstring formula `x == y || norm(x-y) <= max(atol, rtol*max(norm(x), norm(y)))`
(`base/floatfuncs.jl:166-170`) with `norm = abs`, evaluated over unbounded integers. -/
def exactApprox (x y atol rtol : Int) : Bool :=
  decide (x = y ∨
    ((x - y).natAbs : Int) ≤ Max.max atol (rtol * ((Max.max x.natAbs y.natAbs : Nat) : Int)))

/-- The comparison must return the exact Boolean formula. An exception cannot
satisfy this value-and-totality promise. -/
def approxResultOk (expected : Bool) : Jl Bool → Bool
  | .ok b => b == expected
  | .error _ => false

/-- An integer `isapprox` implementation over all BitInteger argument and tolerance widths. -/
abbrev IntApproxImpl :=
  ∀ {s t a r : IntTy}, JInt s → JInt t → JInt a → JInt r → Jl Bool

/-- `isapprox(x, y; atol, rtol)` returns the exact docstring formula, for
`x`, `y`, `atol`, `rtol` of any four BitInteger types. -/
def IntIsapproxExactFor (impl : IntApproxImpl) : Prop :=
  ∀ (s t a r : IntTy) (x : JInt s) (y : JInt t) (atol : JInt a) (rtol : JInt r),
    approxResultOk (exactApprox x.val y.val atol.val rtol.val) (impl x y atol rtol) = true

/-- The general contract on the installed master source. -/
def IntIsapproxExactAllWidths : Prop := IntIsapproxExactFor isapproxBits

/-! ## Worked agreement checks on master -/

-- `Int8(-68) ≈ Int8(60)` with the default `atol = 0`, `rtol = rtoldefault(...) = 0`.
example : isapproxBits (JInt.lit .i8 (-68)) (JInt.lit .i8 60) (JInt.lit .i64 0)
    (JInt.lit .i64 0) = .ok false := by decide

-- `isapprox(UInt8(60), UInt8(61), atol=1)`.
example : isapproxBits (JInt.lit .u8 60) (JInt.lit .u8 61) (JInt.lit .i64 1)
    (JInt.lit .i64 0) = .ok true := by decide

-- `isapprox(Int8(-128), Int8(127), atol=1)`: the distance 255 exceeds `typemax(Int8)`.
example : isapproxBits (JInt.lit .i8 (-128)) (JInt.lit .i8 127) (JInt.lit .i64 1)
    (JInt.lit .i64 0) = .ok false := by decide

-- Mixed signedness with a carried distance `128 + 255 = 383` and the widened comparison.
example : isapproxBits (JInt.lit .i8 (-128)) (JInt.lit .u8 255) (JInt.lit .i64 383)
    (JInt.lit .i64 0) = .ok true := by decide
example : isapproxBits (JInt.lit .i8 (-128)) (JInt.lit .u8 255) (JInt.lit .i64 382)
    (JInt.lit .i64 0) = .ok false := by decide

/-! ## Master refutation

`isapprox(Int8(2), Int8(-2); atol=0, rtol=typemin(Int))`: `_scaled_rtol` promotes
`(typemin(Int), 0x02)` to `Int64`, `mul_with_overflow` reports overflow, and the source
returns `true` on the assumption that overflow implies `rtol >= 2`
(`base/floatfuncs.jl:298-299`). The exact bound is `max(0, -2^64) = 0 < 4`. -/

theorem intIsapproxExactAllWidths_refuted : ¬ IntIsapproxExactAllWidths := by
  intro h
  have bad := h .i8 .i8 .i64 .i64 (JInt.lit .i8 2) (JInt.lit .i8 (-2)) (JInt.lit .i64 0)
    (JInt.lit .i64 (-9223372036854775808))
  revert bad
  decide

open JuliaLean.Registry

open JuliaLean JuliaLean.Reasonable

def IntIsapproxExactAllWidthsReasonable : Prop :=
  ∀ (s t a r : IntTy) (x : JInt s) (y : JInt t)
      (atol : JInt a) (rtol : JInt r),
    ReasonableJInt x → ReasonableJInt y →
    ReasonableJInt atol → ReasonableJInt rtol →
    approxResultOk (exactApprox x.val y.val atol.val rtol.val)
      (isapproxBits x y atol rtol) = true

theorem IntIsapproxExactAllWidthsReasonable_weaken :
    IntIsapproxExactAllWidths → IntIsapproxExactAllWidthsReasonable := by
  intro h s t a r x y atol rtol _ _ _ _
  apply h s t a r x y atol rtol

theorem IntIsapproxExactAllWidthsReasonable_refuted :
    ¬ IntIsapproxExactAllWidthsReasonable := by
  intro h
  have bad := h .i8 .i8 .i16 .i16
    (JInt.lit .i8 2) (JInt.lit .i8 (-2))
    (JInt.lit .i16 0) (JInt.lit .i16 (-32768))
    (by decide) (by decide) (by decide) (by decide)
  have mismatch :
      approxResultOk
        (exactApprox (JInt.lit .i8 2).val (JInt.lit .i8 (-2)).val
          (JInt.lit .i16 0).val (JInt.lit .i16 (-32768)).val)
        (isapproxBits (JInt.lit .i8 2) (JInt.lit .i8 (-2))
          (JInt.lit .i16 0) (JInt.lit .i16 (-32768))) = false := by
    decide
  rw [mismatch] at bad
  cases bad


/-- Entries of this gap file. -/
def entries : List JuliaLean.Registry.Entry := [
  { id := "floatfuncs-int-isapprox-exact-all-widths", juliaFile := "base/floatfuncs.jl"
    juliaFns := ["isapprox(::Integer, ::Integer)", "_uabsdiff", "_uabsdiff_le", "_mixed_uabsdiff",
      "_widesum_le", "_scaled_rtol"]
    statement := "For x, y, atol, rtol of any four BitInteger types (Int8..Int128, UInt8..UInt128, independently), isapprox(x, y; atol, rtol) returns the Bool x == y || |x - y| <= max(atol, rtol*max(|x|, |y|)) computed over unbounded integers, without throwing; the source-mirrored isapprox_Integer is instantiated with the installed BitInteger comparison, promotion, convert, uabs, max, widen and mul_with_overflow methods."
    source := "base/floatfuncs.jl:166-170 (isapprox docstring: true iff norm(x-y) <= max(atol, rtol*max(norm(x), norm(y))))"
    rprop := some ``JuliaLean.Proofs.base.floatfuncs.gaps.IntIsapproxExactAllWidthsReasonable
    rweaken := some ``JuliaLean.Proofs.base.floatfuncs.gaps.IntIsapproxExactAllWidthsReasonable_weaken
    rstatus := .refuted
    rthm := some ``JuliaLean.Proofs.base.floatfuncs.gaps.IntIsapproxExactAllWidthsReasonable_refuted
    status := .refuted
    refutationEvidence := .runtime
    prop := ``IntIsapproxExactAllWidths
    thm := some ``intIsapproxExactAllWidths_refuted
    issue := "bugs/floatfuncs-int-isapprox-exact-all-widths.yaml; related local negative-rtol report and closed issues #50380 and #55814."
    notes := "repro/floatfuncs-int-isapprox-exact-all-widths.jl confirms the Lean witness on master f755f49: isapprox(Int8(2), Int8(-2); atol=0, rtol=typemin(Int64)) returns true while the exact formula is false. Julia 1.13.2 returns the correct false on the same witness. The dedicated YAML records release:false/nightly:true separately from older negative-tolerance cases. This differs from the historical wrapping x-y cause of #50380, whose signed and unsigned witnesses agree on master."
  }
]

end JuliaLean.Proofs.base.floatfuncs.gaps
