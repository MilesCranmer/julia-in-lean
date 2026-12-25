import JuliaLean.Proofs.base.mpfr
import JuliaLean.Core
import JuliaLean.Registry.Types
import JuliaLean.Proofs.base.gmp.integer_contracts
import JuliaLean.Proofs.base.mpfr.big_number_contracts
import JuliaLean.Proofs.base.gmp.rational_contracts
import JuliaLean.Proofs.base.mpfr.rational_construction
import JuliaLean.Proofs.base.gmp.big_number_parsing
import JuliaLean.Proofs.base.mpfr.big_number_parsing
import JuliaLean.Proofs.base.gmp.big_number_division
import JuliaLean.Proofs.base.gmp.big_number_modular
import JuliaLean.Proofs.base.gmp.big_number_conversion
import JuliaLean.Proofs.base.gmp.big_number_hashing
import JuliaLean.Proofs.base.gmp.big_number_roundtrip
import JuliaLean.Reasonable

/-!
`BigInt` and `BigFloat` (`base/gmp.jl`, `base/mpfr.jl`) at master `bbfa0ce4150`.
GMP and MPFR calls are exact primitives defined by their manuals; Julia's wrapper code is
mirrored line by line. The models are in `JuliaLean/base/gmp.lean` and
`JuliaLean/base/mpfr.lean`.

Differential check (master):
6,820 rows over BigInt `div`/`rem`/`mod`/`fld`/`cld`, `isqrt`, conversion to and `rem` into all
ten `BitInteger` types, `powermod`, `invmod`, `^`, `digits`, `parse`, `string(base, pad)`,
`BigFloat(::Rational, mode; precision)`, `cmp(::BigFloat, ::Float64)`, `round(Int64, ::BigFloat,
mode)` and `cmp(::Rational{BigInt}, ::Rational{BigInt})` all match, except one `mpq_cmp` call
on a zero denominator (`cmp(-3//1, -1//0)`), where GMP's behaviour is undefined and the model
leaves the result unspecified.
-/

namespace JuliaLean.BigNums

open JuliaLean JuliaLean.Registry JuliaLean.Reasonable

def IsqrtSpecReasonable : Prop :=
  ∀ x : Int, ReasonableInt x →
    (0 ≤ x → ∃ m, isqrt x = .ok m ∧ m * m ≤ x ∧ x < (m + 1) * (m + 1)) ∧
    (x < 0 → ∃ msg, isqrt x = .error (.domainError msg))

theorem IsqrtSpecReasonable_weaken : IsqrtSpec → IsqrtSpecReasonable := by
  intro h x _
  exact h x

theorem IsqrtSpecReasonable_refuted : ¬ IsqrtSpecReasonable := by
  intro h
  obtain ⟨msg, hm⟩ := (h (-4) (by decide)).2 (by decide)
  simp [isqrt, mpzSqrt] at hm

def PowermodMatchesIntReasonable : Prop :=
  ∀ x p m : JInt .i64,
    ReasonableJInt x → ReasonableJInt p → ReasonableJInt m →
    sameOutcome (powermod x.val p.val m.val)
      (IntArith.NumberTheory.powermod IntArith.NumberTheory.gmpGcdx
        IntArith.NumberTheory.gmpPowermod x p m) = true

theorem PowermodMatchesIntReasonable_weaken :
    PowermodMatchesInt → PowermodMatchesIntReasonable := by
  intro h x p m _ _ _
  exact h x p m

theorem PowermodMatchesIntReasonable_refuted : ¬ PowermodMatchesIntReasonable := by
  intro h
  have := h (JInt.lit .i64 2) (JInt.lit .i64 (-1)) (JInt.lit .i64 4)
    (by decide) (by decide) (by decide)
  revert this
  decide +kernel

def DigitsMatchesIntReasonable : Prop :=
  ∀ (t : IntTy) (n : JInt .i64) (b : Nat),
    ReasonableJInt n → ReasonableInt (b : Int) →
    2 ≤ b → b ≤ 62 →
    sameJl (List.map Subtype.val) (digitsBig t n.val b) ((digitsMachine t n.val b).map
      (List.map Subtype.val)) = true

theorem DigitsMatchesIntReasonable_weaken :
    DigitsMatchesInt → DigitsMatchesIntReasonable := by
  intro h t n b _ _ hb1 hb2
  exact h t n b hb1 hb2

theorem DigitsMatchesIntReasonable_refuted : ¬ DigitsMatchesIntReasonable := by
  intro h
  have := h .u8 (JInt.lit .i64 (-7)) 10 (by decide) (by decide) (by decide) (by decide)
  revert this
  decide +kernel

def DigitsBangFillsLowReasonable : Prop :=
  ∀ (a : Vec) (n : Int) (k : Nat),
    ReasonableInt (a.len : Int) → ReasonableInt n → ReasonableInt (k : Int) →
    6 ≤ k → k ≤ 62 → 0 ≤ n →
    digitsBangBig a n k = .ok (lowDigits a.len n k)

theorem DigitsBangFillsLowReasonable_weaken :
    DigitsBangFillsLow → DigitsBangFillsLowReasonable := by
  intro h a n k _ _ _ hk1 hk2 hn
  exact h a n k hk1 hk2 hn

theorem DigitsBangFillsLowReasonable_refuted : ¬ DigitsBangFillsLowReasonable := by
  intro h
  have := h ⟨1, false⟩ 128 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  revert this
  decide +kernel

def TryparseBigFloatTotalReasonable : Prop :=
  ∀ (setStr : List Char → Nat → Option BF) (s : List Char) (base : Int),
    ReasonableInt (s.length : Int) → ReasonableInt base →
    tryparseBF setStr s base ≠ .abort

theorem TryparseBigFloatTotalReasonable_weaken :
    TryparseBigFloatTotal → TryparseBigFloatTotalReasonable := by
  intro h setStr s base _ _
  exact h setStr s base

theorem TryparseBigFloatTotalReasonable_refuted : ¬ TryparseBigFloatTotalReasonable := by
  intro h
  exact h (fun _ _ => none) ['1'] 1 (by decide) (by decide) (by decide)

def TryparseBigFloatNoThrowReasonable : Prop :=
  ∀ (setStr : List Char → Nat → Option BF) (s : List Char),
    ReasonableInt (s.length : Int) →
    ∃ v, tryparseBF setStr s 0 = .ok v

theorem TryparseBigFloatNoThrowReasonable_weaken :
    TryparseBigFloatNoThrow → TryparseBigFloatNoThrowReasonable := by
  intro h setStr s _
  exact h setStr s

theorem TryparseBigFloatNoThrowReasonable_refuted : ¬ TryparseBigFloatNoThrowReasonable := by
  intro h
  obtain ⟨v, hv⟩ := h (fun _ _ => none) ['1', Char.ofNat 0] (by decide)
  have h2 : tryparseBF (fun _ _ => none) ['1', Char.ofNat 0] 0 =
      .throw (.argumentError "embedded NULs are not allowed in C strings") := by decide
  rw [h2] at hv
  cases hv

def RoundBigFloatAllModesReasonable : Prop :=
  ∀ (m e : Int) (r : RMode),
    ReasonableInt m → ReasonableInt e → m ≠ 0 →
    roundToInt .i64 (.fin m e) r =
      match JInt.convert (IntTy.i64.name) .i64 (roundIntSpec r (BF.fin m e).toRat.1 (BF.fin m e).toRat.2) with
      | .ok v => .ok v
      | .error _ => .error (.inexactError "round")

theorem RoundBigFloatAllModesReasonable_weaken :
    RoundBigFloatAllModes → RoundBigFloatAllModesReasonable := by
  intro h m e r _ _ hm
  exact h m e r hm

theorem RoundBigFloatAllModesReasonable_refuted : ¬ RoundBigFloatAllModesReasonable := by
  intro h
  have := h 5 (-1) .nearestTiesAway (by decide) (by decide) (by decide)
  revert this
  decide +kernel

def ParseBigIntMatchesIntReasonable : Prop :=
  ∀ (s : List Char) (base : Nat) (v : Int),
    ReasonableInt (s.length : Int) → ReasonableInt (base : Int) →
    s.all (fun c => !isSpace c) = true →
    parseBig s base = .ok v → (s.filter (fun c => c = '-' || c = '+')).length ≤ 1

theorem ParseBigIntMatchesIntReasonable_weaken :
    ParseBigIntMatchesInt → ParseBigIntMatchesIntReasonable := by
  intro h s base v _ _ hs hp
  exact h s base v hs hp

theorem ParseBigIntMatchesIntReasonable_refuted : ¬ ParseBigIntMatchesIntReasonable := by
  intro h
  have := h ['-', '-', '5'] 0 5 (by decide) (by decide) (by decide) (by decide +kernel)
  revert this
  decide

def ParseBigIntNoInteriorSpaceReasonable : Prop :=
  ∀ (s : List Char) (base : Nat) (v : Int),
    ReasonableInt (s.length : Int) → ReasonableInt (base : Int) →
    s.all (fun c => c != '-' && c != '+') = true →
    parseBig s base = .ok v →
      ((s.dropWhile isSpace).reverse.dropWhile isSpace).all (fun c => !isSpace c) = true

theorem ParseBigIntNoInteriorSpaceReasonable_weaken :
    ParseBigIntNoInteriorSpace → ParseBigIntNoInteriorSpaceReasonable := by
  intro h s base v _ _ hs hp
  exact h s base v hs hp

theorem ParseBigIntNoInteriorSpaceReasonable_refuted : ¬ ParseBigIntNoInteriorSpaceReasonable := by
  intro h
  have := h ['1', ' ', '2'] 0 12 (by decide) (by decide) (by decide) (by decide +kernel)
  revert this
  decide

def StringBigIntMatchesIntReasonable : Prop :=
  ∀ (n : JInt .i64) (base pad : Int),
    ReasonableJInt n → ReasonableInt base → ReasonableInt pad →
    sameJl id (stringBig n.val base pad) (stringMachine n.val base pad) = true

theorem StringBigIntMatchesIntReasonable_weaken :
    StringBigIntMatchesInt → StringBigIntMatchesIntReasonable := by
  intro h n base pad _ _ _
  exact h n base pad

theorem StringBigIntMatchesIntReasonable_refuted : ¬ StringBigIntMatchesIntReasonable := by
  intro h
  have := h (JInt.lit .i64 7) 63 1 (by decide) (by decide) (by decide)
  revert this
  decide +kernel

/-- Registry entries of this area. -/
def entries : List Entry := [
  { id := "bignums-division-matches-int", juliaFile := "base/gmp.jl",
    juliaFns := ["div(::BigInt,::BigInt)", "rem(::BigInt,::BigInt)", "mod(::BigInt,::BigInt)", "fld(::BigInt,::BigInt)", "cld(::BigInt,::BigInt)"],
    statement := "div, rem, fld, cld and mod on BigInt agree with the same functions on every BitInteger type wherever the machine call does not overflow, including DivideError for a zero divisor.",
    source := "invariant: BigInt arithmetic is exact integer arithmetic; base/gmp.jl:495-514, base/div.jl, base/int.jl:331-351",
    status := .proven, prop := ``DivisionMatchesInt, thm := some ``divisionMatchesInt_proven },
  { id := "bignums-powermod-floored-mod", juliaFile := "base/gmp.jl",
    juliaFns := ["powermod(::BigInt,::BigInt,::BigInt)"],
    statement := "For p >= 0 and m != 0, powermod(x, p, m) == mod(x^p, m), with the sign of m.",
    source := "powermod docstring, base/intfuncs.jl:501-523; base/gmp.jl:669-672 comment",
    status := .proven, prop := ``PowermodFlooredMod, thm := some ``powermodFlooredMod_proven },
  { id := "bignums-invmod-postcondition", juliaFile := "base/gmp.jl",
    juliaFns := ["invmod(::BigInt,::BigInt)"],
    statement := "When invmod(x, y) returns z, mod(z*x, y) == mod(1, y) and div(z, y) == 0.",
    source := "invmod docstring, base/intfuncs.jl:289-294; postcondition comment base/gmp.jl:533",
    status := .proven, prop := ``InvmodPostcondition, thm := some ``invmodPostcondition_proven },
  { id := "bignums-to-int-exact", juliaFile := "base/gmp.jl",
    juliaFns := ["(::Type{T})(::BigInt) where T<:BitInteger", "rem(::BigInt, ::Type{T})"],
    statement := "T(x::BigInt) returns x when it is representable in T and throws InexactError otherwise, for all ten BitInteger types.",
    source := "convert docstring, base/essentials.jl; base/gmp.jl:367-407",
    status := .proven, prop := ``ToIntExact, thm := some ``toIntExact_proven },
  { id := "bignums-hash-small", juliaFile := "base/gmp.jl",
    juliaFns := ["hash(::BigInt, ::UInt)", "hash(::Int64, ::UInt)", "hash(::UInt64, ::UInt)"],
    statement := "hash(big(x), h) == hash(x, h) for every Int64 and UInt64 x.",
    source := "isequal docstring, base/operators.jl:160-161: isequal(x,y) must imply hash(x) == hash(y); base/gmp.jl:917-955",
    status := .proven, prop := ``HashBigMatchesSmall, thm := some ``hashBigMatchesSmall_proven },
  { id := "bignums-hash-128", juliaFile := "base/gmp.jl",
    juliaFns := ["hash(::BigInt, ::UInt)", "hash(::Int128, ::UInt)", "hash(::UInt128, ::UInt)"],
    statement := "hash(big(x), h) == hash(x, h) for every Int128 and UInt128 x, through all branches of the BigInt hash (single limb, float-representable, byte hash).",
    source := "isequal docstring, base/operators.jl:160-161; base/gmp.jl:917-955, base/hashing.jl:200-246",
    status := .proven, prop := ``HashBigMatches128, thm := some ``hashBigMatches128_proven },
  { id := "bignums-pow-negative-exponent", juliaFile := "base/gmp.jl",
    juliaFns := ["^(::BigInt, ::Integer)", "bigint_pow"],
    statement := "For negative exponents, big(x)^p agrees with x^p on Int64: 1 for x == 1, +-1 for x == -1, DomainError otherwise.",
    source := "invariant: consistency with power_by_squaring, base/intfuncs.jl; base/gmp.jl:641-661",
    status := .proven, prop := ``PowNegativeMatchesInt, thm := some ``powNegativeMatchesInt_proven },
  { id := "bignums-string-parse-roundtrip", juliaFile := "base/gmp.jl",
    juliaFns := ["string(::BigInt; base, pad)", "parse(::Type{BigInt}, ::AbstractString; base)"],
    statement := "parse(BigInt, string(n; base, pad); base) == n for every BigInt n, base 2..62 and pad >= 1.",
    source := "invariant: string/parse round trip; base/gmp.jl:307-331,765-782",
    status := .proven, prop := ``StringParseRoundtrip, thm := some ``stringParseRoundtrip_proven },
  { id := "bignums-isqrt-negative", juliaFile := "base/gmp.jl",
    juliaFns := ["isqrt(::BigInt)"],
    statement := "isqrt(n) is the floor square root for n >= 0 and throws DomainError for n < 0, as for machine integers.",
    source := "isqrt docstring, base/intfuncs.jl:1283-1293",
    status := .refuted, prop := ``IsqrtSpec, thm := some ``isqrtSpec_refuted,
    rprop := some ``IsqrtSpecReasonable,
    rweaken := some ``IsqrtSpecReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``IsqrtSpecReasonable_refuted,
    issue := "none found (queries: isqrt BigInt; isqrt negative; isqrt; mpz_sqrt; isqrt DivideError); related #4884",
    notes := "isqrt(big(-4)) throws DivideError (GMP SQRT_OF_NEGATIVE via SIGFPE); isqrt(-4) throws DomainError. Same on 1.13.2 and master." },
  { id := "bignums-powermod-noninvertible", juliaFile := "base/gmp.jl",
    juliaFns := ["powermod(::BigInt,::BigInt,::BigInt)", "powermod(::Integer,::Integer,::BigInt)"],
    statement := "powermod on BigInt agrees with powermod on Int64 for all Int64 arguments: the same value or the same exception type.",
    source := "invariant: consistency between integer types; invmod docstring base/intfuncs.jl:289-294",
    status := .refuted, prop := ``PowermodMatchesInt, thm := some ``powermodMatchesInt_refuted,
    rprop := some ``PowermodMatchesIntReasonable,
    rweaken := some ``PowermodMatchesIntReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``PowermodMatchesIntReasonable_refuted,
    issue := "none found (queries: powermod; powermod BigInt; powermod DivideError; powermod BigInt negative; invmod BigInt); related #15350",
    notes := "powermod(big(2), -1, big(4)) throws DivideError from mpz_powm; powermod(2, -1, 4) throws DomainError from invmod. Same on 1.13.2 and master." },
  { id := "bignums-digits-unsigned-negative", juliaFile := "base/gmp.jl",
    juliaFns := ["digits!(::AbstractVector{T}, ::BigInt)", "digits(::Type{T}, ::BigInt)"],
    statement := "digits(T, n; base) on BigInt agrees with digits(T, n; base) on Int64 for every element type and base 2..62: the same digits or the same exception type.",
    source := "digits docstring, base/intfuncs.jl:1170-1211",
    status := .refuted, prop := ``DigitsMatchesInt, thm := some ``digitsMatchesInt_refuted,
    rprop := some ``DigitsMatchesIntReasonable,
    rweaken := some ``DigitsMatchesIntReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``DigitsMatchesIntReasonable_refuted,
    issue := "none found (queries: digits BigInt; digits! BigInt; digits BigInt unsigned; digits!; mpz_export digits)",
    notes := "digits(UInt8, big(-7)) == UInt8[0xf9] while digits(UInt8, -7) throws InexactError. Same on 1.13.2 and master." },
  { id := "bignums-digits-view-pow2-base", juliaFile := "base/gmp.jl",
    juliaFns := ["digits!(::AbstractVector{T}, ::BigInt)", "Base.GMP.MPZ.export!"],
    statement := "digits!(a, n; base) with a power-of-two base above 62 fills a with its length(a) least significant digits for every output vector, resizable or not.",
    source := "digits! docstring, base/intfuncs.jl:1223-1228",
    status := .refuted, prop := ``DigitsBangFillsLow, thm := some ``digitsBangFillsLow_refuted,
    rprop := some ``DigitsBangFillsLowReasonable,
    rweaken := some ``DigitsBangFillsLowReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``DigitsBangFillsLowReasonable_refuted,
    issue := "none found (queries: digits! BigInt; digits!; digits! resize; mpz_export digits; digits BigInt)",
    notes := "digits!(view(zeros(Int, 10), 1:3), big(2)^62 + 5; base=128) throws MethodError (resize! on a SubArray). Same on 1.13.2 and master." },
  { id := "bignums-parse-base-abort", juliaFile := "base/mpfr.jl",
    juliaFns := ["tryparse(::Type{BigFloat}, ::AbstractString; base)", "parse(::Type{BigFloat}, ::AbstractString; base)"],
    statement := "tryparse(BigFloat, s; base) never aborts the process, for any string and base.",
    source := "tryparse docstring, base/parse.jl:241-246",
    status := .refuted, prop := ``TryparseBigFloatTotal, thm := some ``tryparseBigFloatTotal_refuted,
    rprop := some ``TryparseBigFloatTotalReasonable,
    rweaken := some ``TryparseBigFloatTotalReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``TryparseBigFloatTotalReasonable_refuted,
    issue := "none found (queries: BigFloat base abort; MPFR assertion failed; parse BigFloat base; tryparse BigFloat; BigFloat parse; parse BigFloat)",
    notes := "tryparse(BigFloat, \"1\"; base=1) dies with SIGABRT: MPFR assertion base == 0 || (base >= 2 && base <= 62). Same on 1.13.2 and master." },
  { id := "bignums-tryparse-nul", juliaFile := "base/mpfr.jl",
    juliaFns := ["tryparse(::Type{BigFloat}, ::AbstractString)"],
    statement := "tryparse(BigFloat, s) returns a value or nothing and never throws.",
    source := "tryparse docstring, base/parse.jl:241-246",
    status := .refuted, prop := ``TryparseBigFloatNoThrow, thm := some ``tryparseBigFloatNoThrow_refuted,
    rprop := some ``TryparseBigFloatNoThrowReasonable,
    rweaken := some ``TryparseBigFloatNoThrowReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``TryparseBigFloatNoThrowReasonable_refuted,
    issue := "none found (queries: tryparse BigFloat; BigFloat embedded NUL; parse BigFloat; BigFloat parse); related #16499",
    notes := "tryparse(BigFloat, \"1\\0\") throws ArgumentError from the Cstring conversion; tryparse(Float64, \"1\\0\") === nothing. Same on 1.13.2 and master." },
  { id := "bignums-cmp-signed-zero", juliaFile := "base/mpfr.jl",
    juliaFns := ["cmp(::BigFloat, ::CdoubleMax)", "cmp(::BigFloat, ::Integer)"],
    statement := "cmp(x::BigFloat, y::Float64) follows the total order implemented by isless.",
    source := "cmp docstring, base/operators.jl:508-511",
    status := .refuted, prop := ``CmpBigFloatIsless, thm := some ``cmpBigFloatIsless_refuted,
    rprop := some ``JuliaLean.BigNums.CmpBigFloatIslessReasonable,
    rweaken := some ``JuliaLean.BigNums.CmpBigFloatIslessReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.BigNums.CmpBigFloatIslessReasonable_refuted,
    issue := "none found (queries: BigFloat cmp; BigFloat -0.0; BigFloat signed zero; cmp signed zero); related promotion-cmp-rational-signed-zero",
    notes := "cmp(big(-0.0), 0.0) == 0 and cmp(big(-0.0), 0) == 0 while isless(big(-0.0), 0.0) is true and cmp(-0.0, 0.0) == -1. Same on 1.13.2 and master." },
  { id := "bignums-bigfloat-rational-rounding", juliaFile := "base/mpfr.jl",
    juliaFns := ["BigFloat(::Rational, ::RoundingMode)"],
    statement := "BigFloat(q, r; precision = p) is q correctly rounded to p bits in direction r.",
    source := "BigFloat docstring, base/mpfr.jl:258-263",
    status := .refuted, prop := ``BigFloatOfRationalRounded, thm := some ``bigFloatOfRationalRounded_refuted,
    rprop := some ``JuliaLean.BigNums.BigFloatOfRationalRoundedReasonable,
    rweaken := some ``JuliaLean.BigNums.BigFloatOfRationalRoundedReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.BigNums.BigFloatOfRationalRoundedReasonable_refuted,
    issue := "related #49749 (open PR, correctly rounded floats from rationals); no issue found (queries: BigFloat Rational rounding; BigFloat rational precision; BigFloat Rational)",
    notes := "BigFloat(1//5; precision=2) == 0.25 (nearest 0.1875); BigFloat(1//5, RoundToZero; precision=2) == 0.25 > 1//5. Same on 1.13.2 and master." },
  { id := "bignums-round-ties-away", juliaFile := "base/mpfr.jl",
    juliaFns := ["round(::Type{T}, ::BigFloat, ::RoundingMode)"],
    statement := "round(Int64, x::BigFloat, r) rounds x in direction r for every RoundingMode, throwing InexactError only when the result does not fit.",
    source := "round docstring, base/rounding.jl:331-350",
    status := .refuted, prop := ``RoundBigFloatAllModes, thm := some ``roundBigFloatAllModes_refuted,
    rprop := some ``RoundBigFloatAllModesReasonable,
    rweaken := some ``RoundBigFloatAllModesReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``RoundBigFloatAllModesReasonable_refuted,
    issue := "none found (queries: round BigFloat RoundNearestTiesAway; RoundNearestTiesAway BigFloat; round BigFloat; round BigFloat Int MethodError)",
    notes := "round(Int, big(2.5), RoundNearestTiesAway) throws MethodError (no convert to MPFRRoundingMode); round(Int, 2.5, RoundNearestTiesAway) == 3. Same on 1.13.2 and master." },
  { id := "bignums-rational-cmp-range", juliaFile := "base/gmp.jl",
    juliaFns := ["cmp(::Rational{BigInt}, ::Rational{BigInt})"],
    statement := "cmp on Rational{BigInt} values, including infinities, returns -1, 0 or 1.",
    source := "cmp docstring, base/operators.jl:508-511",
    status := .proven, prop := ``RationalCmpUnit, thm := some ``rationalCmpUnit_proven,
    issue := "none found (queries: mpq_cmp; cmp Rational BigInt; Rational{BigInt} cmp; cmp returns; MPQ)",
    notes := "Julia 1.13.2 and prior master returned -4 for cmp(big(0)//1, big(2)^200//1). Target master normalizes the GMP result." },
  { id := "bignums-rational-cmp-infinite", juliaFile := "base/gmp.jl",
    juliaFns := ["cmp(::Rational{BigInt}, ::Rational{BigInt})"],
    statement := "cmp on Rational{BigInt} values, infinite ones included, is a defined computation whose sign is the order of the values.",
    source := "cmp docstring, base/operators.jl:508-511; GMP manual: mpq functions require canonical operands",
    status := .proven, prop := ``RationalCmpIsless, thm := some ``rationalCmpIsless_proven,
    issue := "none found (queries: mpq_cmp; cmp Rational BigInt; Rational{BigInt} cmp; Rational BigInt infinity; MPQ)",
    notes := "Julia 1.13.2 and prior master passed infinite rationals to GMP. Target master handles zero denominators before the GMP call." },
  { id := "bignums-parse-bigint-sign", juliaFile := "base/gmp.jl",
    juliaFns := ["tryparse_internal(::Type{BigInt}, ...)", "parse(::Type{BigInt}, ::AbstractString)"],
    statement := "parse(BigInt, s) accepts at most one sign, as Julia's integer grammar does (checked on strings without whitespace).",
    source := "parse docstring, base/parse.jl:6-30; parseint_preamble base/parse.jl:96-121",
    status := .refuted, prop := ``ParseBigIntMatchesInt, thm := some ``parseBigIntMatchesInt_refuted,
    rprop := some ``ParseBigIntMatchesIntReasonable,
    rweaken := some ``ParseBigIntMatchesIntReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``ParseBigIntMatchesIntReasonable_refuted,
    issue := "none found (queries: parse BigInt; BigInt parse minus sign; parse BigInt double minus; BigInt parse sign); related #44570",
    notes := "parse(BigInt, \"--5\") == 5, parse(BigInt, \"+-5\") == -5, parse(BigInt, \"-0x-5\") == 5; parse(Int, ·) throws. Same on 1.13.2 and master." },
  { id := "bignums-parse-bigint-whitespace", juliaFile := "base/gmp.jl",
    juliaFns := ["tryparse_internal(::Type{BigInt}, ...)", "parse(::Type{BigInt}, ::AbstractString)"],
    statement := "parse(BigInt, s) rejects whitespace between digits, as parse(Int, s) does (checked on strings without signs).",
    source := "parse docstring, base/parse.jl:6-30; base/parse.jl:126-160",
    status := .refuted, prop := ``ParseBigIntNoInteriorSpace, thm := some ``parseBigIntNoInteriorSpace_refuted,
    rprop := some ``ParseBigIntNoInteriorSpaceReasonable,
    rweaken := some ``ParseBigIntNoInteriorSpaceReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``ParseBigIntNoInteriorSpaceReasonable_refuted,
    issue := "#44570",
    notes := "parse(BigInt, \"100 10\") == 10010. Duplicate of open issue #44570. Same on 1.13.2 and master." },
  { id := "bignums-rational-nan", juliaFile := "base/mpfr.jl",
    juliaFns := ["Rational{BigInt}(::AbstractFloat)"],
    statement := "Rational{BigInt}(NaN) throws InexactError, as Rational{T}(NaN) does for machine T.",
    source := "convert docstring, base/essentials.jl; consistency with base/rational.jl",
    status := .refuted, prop := ``RationalOfNaNInexact, thm := some ``rationalOfNaNInexact_refuted,
    rprop := some ``JuliaLean.BigNums.RationalOfNaNInexactReasonable,
    rweaken := some ``JuliaLean.BigNums.RationalOfNaNInexactReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.BigNums.RationalOfNaNInexactReasonable_refuted,
    issue := "none found (queries: Rational NaN InexactError; Rational(NaN); Rational BigInt infinity; BigFloat Rational)",
    notes := "Rational{BigInt}(NaN) throws ArgumentError \"invalid rational: zero(BigInt)//zero(BigInt)\". Same on 1.13.2 and master." },
  { id := "bignums-string-base-error", juliaFile := "base/gmp.jl",
    juliaFns := ["string(::BigInt; base, pad)"],
    statement := "string(n; base, pad) on BigInt agrees with string(n; base, pad) on Int64: the same text or the same exception type.",
    source := "invariant: consistency between integer types; base/intfuncs.jl:1047-1119",
    status := .refuted, prop := ``StringBigIntMatchesInt, thm := some ``stringBigIntMatchesInt_refuted,
    rprop := some ``StringBigIntMatchesIntReasonable,
    rweaken := some ``StringBigIntMatchesIntReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``StringBigIntMatchesIntReasonable_refuted,
    issue := "none found (queries: BigInt string base; string BigInt base error; digits BigInt)",
    notes := "string(big(7); base=63) throws ArgumentError; string(7; base=63) throws DomainError. Same on 1.13.2 and master." }
]

end JuliaLean.BigNums
