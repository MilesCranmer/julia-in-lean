import JuliaLean.Proofs.base.rational.MixedSignRounding
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.rational.Models1Group20

open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20

/-!
Independent full-domain native contracts for source 612 onward. The earlier
`RoundedValue` and `RoundedFits` specifications in this group's division
section are mathematical inequalities and target representability, not
models used as expected answers. Here all rounding modes, zeros, infinities,
negative exponents and arithmetic failures stay in the quantified domain.
No statement assumes any supplied callee-correctness law.
-/

/-- Only the exception class is part of the conversion contract. -/
def RemainingInexact {α : Type} (run : Jl α) : Prop :=
  ∃ message, run = .error (.inexactError message)

/-- Rational-target rounding's mathematical result and conversion errors.
The infinity branch requires sign preservation for a target that can hold
the signed infinity; a negative infinity cannot be stored by an unsigned
rational component. These are requested outcomes, not facts assumed about
`copysign` or conversion. -/
def RemainingRationalRounding {s target : IntTy} (x : Rat s)
    (mode : Rounding) (run : Jl (Rat target)) : Prop :=
  if x.den.val = 0 then
    if x.num.val < 0 ∧ target.signed = false then RemainingInexact run
    else ∃ q, run = .ok q ∧ Normalized q ∧ q.den.val = 0 ∧
      q.num.val = (if x.num.val < 0 then -1 else 1)
  else ∃ a : Int, RoundedValue x.num.val x.den.val mode a ∧
    (if RoundedFits target a then
      ∃ q, run = .ok q ∧ Normalized q ∧ q.num.val = a ∧ q.den.val = 1
    else RemainingInexact run)

/-- The return type and numeric rounding promised by `round(x,r)` at
base/rounding.jl:333-352, including the default nearest/ties-even mode. -/
def RoundNativeDefaultCorrect : Prop :=
  ∀ (t : IntTy) (x : Rat t), Normalized x → ∀ mode,
    RemainingRationalRounding x mode (roundNativeDefault x mode)

/-- Rational target conversion, for all source and target native widths,
all seven rounding modes, finite values, and both representable infinities. -/
def RoundNativeRationalCorrect : Prop :=
  ∀ (s target : IntTy) (x : Rat s), Normalized x → ∀ mode,
    RemainingRationalRounding x mode (roundNativeRational target x mode)

/-- Floating target integers include the two infinities, as documented by
base/rounding.jl:350-352. Finite nonintegral floating values and NaNs are not
members of this mathematical rounding target set. -/
def RemainingFloatInteger (f : JuliaLean.base.float.FTy)
    (x : JuliaLean.base.float.FV f) : Prop :=
  x.isinf = true ∨
    (x.isfinite = true ∧ ((Fl.toRat x).2 : Int) ∣ (Fl.toRat x).1)

/-- Exact extended-real pair, used only in a specification. -/
def remainingFloatPair {f : JuliaLean.base.float.FTy}
    (x : JuliaLean.base.float.FV f) : Int × Int :=
  if x.isinf then (if x.signbit then -1 else 1, 0)
  else ((Fl.toRat x).1, (Fl.toRat x).2)

/-- The documented distance coordinate puts infinity one ulp above
floatmax; it does not use any floating operation from the model. -/
def remainingFloatCoordinate {f : JuliaLean.base.float.FTy}
    (x : JuliaLean.base.float.FV f) : Int :=
  if x.isinf then (if x.signbit then -1 else 1) * (2 : Int) ^ (f.fmt.bias + 1)
  else (Fl.toRat x).1.tdiv (Fl.toRat x).2

/-- Parity for nearest/ties-even rounding, using integer parity where
adjacent integral values are representable, and significand parity after
adjacent representable integers are farther apart. -/
def RemainingFloatEven {f : JuliaLean.base.float.FTy}
    (x : JuliaLean.base.float.FV f) : Prop :=
  if (remainingFloatCoordinate x).natAbs < 2 ^ (f.fmt.sb + 1) then
    remainingFloatCoordinate x % 2 = 0
  else x.toBits % 2 = 0

/-- Mathematical ordering of canonical finite pairs and signed infinities. -/
def remainingExtendedCompare (n d m e : Int) : Int :=
  if d = 0 then
    if e = 0 then intCmp (intSign n) (intSign m) else intSign n
  else if e = 0 then -intSign m else intCmp (n * e) (m * d)

/-- Independent rounding directly to integers representable by the
requested IEEE type. This does not substitute a two-stage integer rounding
and floating conversion for the documented target-type rounding promise. -/
def RemainingFloatRounding (f : JuliaLean.base.float.FTy)
    (out : JuliaLean.base.float.FV f) (n d : Int) (mode : Rounding) : Prop :=
  let order := fun z : JuliaLean.base.float.FV f =>
    remainingExtendedCompare (remainingFloatPair z).1 (remainingFloatPair z).2 n d
  let down := order out ≤ 0 ∧
    ∀ z, RemainingFloatInteger f z → order z ≤ 0 →
      remainingExtendedCompare (remainingFloatPair z).1 (remainingFloatPair z).2
        (remainingFloatPair out).1 (remainingFloatPair out).2 ≤ 0
  let up := 0 ≤ order out ∧
    ∀ z, RemainingFloatInteger f z → 0 ≤ order z →
      remainingExtendedCompare (remainingFloatPair out).1 (remainingFloatPair out).2
        (remainingFloatPair z).1 (remainingFloatPair z).2 ≤ 0
  let distance := fun z : JuliaLean.base.float.FV f =>
    (remainingFloatCoordinate z * d - n).natAbs
  RemainingFloatInteger f out ∧ match mode with
  | .down => down
  | .up => up
  | .toZero => if n < 0 then up else down
  | .fromZero => if n < 0 then down else up
  | .nearest | .nearestAway | .nearestUp =>
      (∀ z, RemainingFloatInteger f z → distance out ≤ distance z) ∧
      (∀ z, RemainingFloatInteger f z → distance out = distance z →
        remainingFloatCoordinate out ≠ remainingFloatCoordinate z →
        match mode with
        | .nearest => RemainingFloatEven out
        | .nearestAway =>
            (remainingFloatCoordinate z).natAbs ≤ (remainingFloatCoordinate out).natAbs
        | .nearestUp => remainingFloatCoordinate z ≤ remainingFloatCoordinate out
        | _ => True)

/-- IEEE-target `round` obeys the documented target representable-integer
set for every mode. Signed infinities are preserved. This unproved claim
can detect both double-rounding and the unsigned-infinity copysign path. -/
def RoundNativeIEEECorrect : Prop :=
  ∀ (s : IntTy) (f : JuliaLean.base.float.FTy) (x : Rat s),
    Normalized x → ∀ mode,
    let run := roundNativeIEEE f x mode
    if x.den.val = 0 then
      ∃ out, run = .ok out ∧ out.isinf = true ∧
        out.signbit = decide (x.num.val < 0)
    else ∃ out, run = .ok out ∧
      RemainingFloatRounding f out x.num.val x.den.val mode

/-- Exact rational value, with a separate signed-infinity case to avoid
vacuous cross multiplication at denominator zero. -/
def RemainingRationalValue {t : IntTy} (q : Rat t) (n d : Int) : Prop :=
  Normalized q ∧
    ((d = 0 ∧ q.den.val = 0 ∧ q.num.val = intSign n) ∨
     (d ≠ 0 ∧ 0 < q.den.val ∧ q.num.val * d = n * q.den.val))

/-- Full native integer-power contract. Every success is the exact
mathematical power. Whenever that normalized mathematical numerator and
denominator fit, the computation must succeed; otherwise the only permitted
error classes are checked arithmetic overflow or the integer-power domain
error. In particular exponent zero is not excluded because the source's
eager initial square might overflow. This deliberately leaves a falsifiable
contract for that behavior and for wrapped typemin exponent negation. -/
def PowerNativeRationalCorrect : Prop :=
  ∀ (t s : IntTy) (x : Rat t) (n : JInt s), Normalized x →
    let a := if 0 ≤ n.val then x.num.val
      else if x.num.val < 0 then -x.den.val else x.den.val
    let b := if 0 ≤ n.val then x.den.val else Int.ofNat x.num.val.natAbs
    let exactNum := a ^ n.val.natAbs
    let exactDen := b ^ n.val.natAbs
    let run := powerNativeRational x n
    (∀ out, run = .ok out → RemainingRationalValue out exactNum exactDen) ∧
    ((RoundedFits t exactNum ∧ RoundedFits t exactDen) →
      ∃ out, run = .ok out ∧ RemainingRationalValue out exactNum exactDen) ∧
    (∀ e, run = .error e →
      (∃ message, e = .overflowError message) ∨
      (∃ message, e = .domainError message))

/-- Boolean powers preserve a complex input at exponent one and produce
a normalized complex multiplicative identity at exponent zero. Both Boolean
values and all native rational-component inputs are quantified. -/
def PowerNativeComplexBoolCorrect : Prop :=
  ∀ (t : IntTy) (z : JuliaLean.base.complex.Complex (Rat t)) (n : Bool),
    (n = true → powerNativeComplexBool z n = .ok z) ∧
    (n = false → ∃ out, powerNativeComplexBool z n = .ok out ∧
      Normalized out.re ∧ Normalized out.im ∧
      out.re.num.val = 1 ∧ out.re.den.val = 1 ∧
      out.im.num.val = 0 ∧ out.im.den.val = 1)

/-- The floating type corresponding to every represented native integer
rational type is Float64, independent of the particular component width or
signedness. The model computes the actual `float(T)` dispatch to establish
its returned type; the expected result here is a documented type identity. -/
def FloatNativeRationalTypeCorrect : Prop :=
  ∀ t : IntTy, floatNativeRationalType t = .f64

end JuliaLean.Proofs.base.rational.Models1Group20

namespace JuliaLean.Derived.Topic10.Group2

set_option maxRecDepth 4096

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.Models1Group20

theorem Models1G20FloatNativeRationalType_proven : JuliaLean.Proofs.base.rational.Models1Group20.FloatNativeRationalTypeCorrect := by
  intro t
  rfl

theorem Models1G20PowerNativeComplexBool_proven : JuliaLean.Proofs.base.rational.Models1Group20.PowerNativeComplexBoolCorrect := by
  intro t z n
  cases n
  · constructor
    · intro h
      cases h
    · intro _
      cases t <;> exact ⟨_, rfl, by change (0 : Int) ≤ 1 ∧ Nat.gcd 1 1 = 1; decide,
        by change (0 : Int) ≤ 1 ∧ Nat.gcd 0 1 = 1; decide, rfl, rfl, rfl, rfl⟩
  · constructor
    · intro _
      rfl
    · intro h
      cases h


end JuliaLean.Derived.Topic10.Group2

namespace JuliaLean.Derived.Topic10.Group2

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.Models1Group20

theorem g2_unsignedInf_normalized : Normalized unsignedInf := by
  unfold Normalized unsignedInf
  decide

theorem g2_unsignedInf_round_default :
    roundNativeDefault unsignedInf .nearest =
      .error (.overflowError "cannot negate unsigned number") := by decide

theorem g2_unsignedInf_round_rational :
    roundNativeRational .u8 unsignedInf .nearest =
      .error (.overflowError "cannot negate unsigned number") := by decide

theorem g2_unsignedInf_round_ieee :
    roundNativeIEEE .f64 unsignedInf .nearest =
      .error (.overflowError "cannot negate unsigned number") := by decide

theorem g2_unsignedInf_bad_rational_round (run : Jl (Rat .u8))
    (hrun : run = .error (.overflowError "cannot negate unsigned number")) :
    ¬ RemainingRationalRounding unsignedInf .nearest run := by
  intro h
  have hd : unsignedInf.den.val = 0 := by decide
  have hn : ¬ unsignedInf.num.val < 0 := by decide
  simp only [RemainingRationalRounding, hd, hn, false_and, ite_false] at h
  rcases h with ⟨q, hq, _⟩
  rw [hrun] at hq
  cases hq

theorem Models1G20RoundNativeDefault_refuted :
    ¬ JuliaLean.Proofs.base.rational.Models1Group20.RoundNativeDefaultCorrect := by
  intro h
  exact g2_unsignedInf_bad_rational_round _ g2_unsignedInf_round_default
    (h .u8 unsignedInf g2_unsignedInf_normalized .nearest)

theorem Models1G20RoundNativeRationalTarget_refuted :
    ¬ JuliaLean.Proofs.base.rational.Models1Group20.RoundNativeRationalCorrect := by
  intro h
  exact g2_unsignedInf_bad_rational_round _ g2_unsignedInf_round_rational
    (h .u8 .u8 unsignedInf g2_unsignedInf_normalized .nearest)

theorem Models1G20RoundNativeIeeeTarget_refuted :
    ¬ JuliaLean.Proofs.base.rational.Models1Group20.RoundNativeIEEECorrect := by
  intro h
  have hs := h .u8 .f64 unsignedInf g2_unsignedInf_normalized .nearest
  have hd : unsignedInf.den.val = 0 := by decide
  simp only [hd] at hs
  rcases hs with ⟨out, hrun, _⟩
  rw [g2_unsignedInf_round_ieee] at hrun
  cases hrun


end JuliaLean.Derived.Topic10.Group2

namespace JuliaLean.Proofs.base.rational.Models1Group20

open JuliaLean.Registry
open JuliaLean JuliaLean.base.rational JuliaLean.base.rational.Models1Group20

/-- Concatenate into the assigned namespace's `entriesModels1Group20`. -/

def g20RationalPowerTwelve : Rat .i8 := ⟨JInt.lit .i8 12, JInt.lit .i8 1⟩

set_option maxRecDepth 4096 in
theorem g20RationalPowerTwelveZeroRun :
    powerNativeRational g20RationalPowerTwelve (JInt.lit .i8 0) =
      .error (.overflowError "12 * 12 overflowed for type Int8") := by
  decide

set_option maxRecDepth 4096 in
theorem powerNativeRational_refuted : ¬ PowerNativeRationalCorrect := by
  intro h
  have hx := h .i8 .i8 g20RationalPowerTwelve (JInt.lit .i8 0)
    (by unfold Normalized g20RationalPowerTwelve; decide)
  have hfit : RoundedFits .i8 ((if 0 ≤ (JInt.lit .i8 0).val then g20RationalPowerTwelve.num.val
      else if g20RationalPowerTwelve.num.val < 0 then -g20RationalPowerTwelve.den.val else g20RationalPowerTwelve.den.val) ^
        (JInt.lit .i8 0).val.natAbs) ∧
      RoundedFits .i8 ((if 0 ≤ (JInt.lit .i8 0).val then g20RationalPowerTwelve.den.val
        else Int.ofNat g20RationalPowerTwelve.num.val.natAbs) ^ (JInt.lit .i8 0).val.natAbs) := by
    unfold RoundedFits g20RationalPowerTwelve
    decide
  obtain ⟨out, hrun, _⟩ := hx.2.1 hfit
  rw [g20RationalPowerTwelveZeroRun] at hrun
  cases hrun

open JuliaLean.Reasonable JuliaLean.Derived.Topic10.Group2

def RoundNativeDefaultCorrectReasonable : Prop :=
  ∀ (t : IntTy) (x : Rat t), ReasonableJInt x.num → ReasonableJInt x.den → Normalized x → ∀ mode,
    RemainingRationalRounding x mode (roundNativeDefault x mode)

theorem RoundNativeDefaultCorrectReasonable_weaken : RoundNativeDefaultCorrect →
    RoundNativeDefaultCorrectReasonable := by
  intro h t x hn hd hnorm mode
  apply h t x hnorm mode

def PowerNativeRationalCorrectReasonable : Prop :=
  ∀ (t s : IntTy) (x : Rat t) (n : JInt s), ReasonableJInt x.num → ReasonableJInt x.den → ReasonableJInt n → Normalized x →
    let a := if 0 ≤ n.val then x.num.val
      else if x.num.val < 0 then -x.den.val else x.den.val
    let b := if 0 ≤ n.val then x.den.val else Int.ofNat x.num.val.natAbs
    let exactNum := a ^ n.val.natAbs
    let exactDen := b ^ n.val.natAbs
    let run := powerNativeRational x n
    (∀ out, run = .ok out → RemainingRationalValue out exactNum exactDen) ∧
    ((RoundedFits t exactNum ∧ RoundedFits t exactDen) →
      ∃ out, run = .ok out ∧ RemainingRationalValue out exactNum exactDen) ∧
    (∀ e, run = .error e →
      (∃ message, e = .overflowError message) ∨
      (∃ message, e = .domainError message))

theorem PowerNativeRationalCorrectReasonable_weaken : PowerNativeRationalCorrect →
    PowerNativeRationalCorrectReasonable := by
  intro h t s x n hn hd he hnorm
  apply h t s x n hnorm

theorem RoundNativeDefaultCorrectReasonable_refuted :
    ¬ RoundNativeDefaultCorrectReasonable := by
  intro h
  exact g2_unsignedInf_bad_rational_round _ g2_unsignedInf_round_default
    (h .u8 unsignedInf (by decide) (by decide)
      g2_unsignedInf_normalized .nearest)

theorem PowerNativeRationalCorrectReasonable_refuted :
    ¬ PowerNativeRationalCorrectReasonable := by
  intro h
  have hx := h .i8 .i8 g20RationalPowerTwelve (JInt.lit .i8 0)
    (by decide) (by decide) (by decide)
    (by unfold Normalized g20RationalPowerTwelve; decide)
  have hfit : RoundedFits .i8
      ((if 0 ≤ (JInt.lit .i8 0).val then g20RationalPowerTwelve.num.val
        else if g20RationalPowerTwelve.num.val < 0
          then -g20RationalPowerTwelve.den.val else g20RationalPowerTwelve.den.val) ^
        (JInt.lit .i8 0).val.natAbs) ∧
      RoundedFits .i8
        ((if 0 ≤ (JInt.lit .i8 0).val then g20RationalPowerTwelve.den.val
          else Int.ofNat g20RationalPowerTwelve.num.val.natAbs) ^
          (JInt.lit .i8 0).val.natAbs) := by
    unfold RoundedFits g20RationalPowerTwelve
    decide
  obtain ⟨out, hrun, _⟩ := hx.2.1 hfit
  rw [g20RationalPowerTwelveZeroRun] at hrun
  cases hrun

def RoundNativeRationalCorrectReasonable : Prop :=
  ∀ (s target : IntTy) (x : Rat s),
    ReasonableJInt x.num → ReasonableJInt x.den → Normalized x → ∀ mode,
    RemainingRationalRounding x mode (roundNativeRational target x mode)

theorem roundNativeRationalCorrectReasonable_weaken :
    RoundNativeRationalCorrect → RoundNativeRationalCorrectReasonable :=
  fun h s t x _ _ => h s t x

theorem roundNativeRationalCorrectReasonable_refuted :
    ¬ RoundNativeRationalCorrectReasonable := by
  intro h
  exact g2_unsignedInf_bad_rational_round _ g2_unsignedInf_round_rational
    (h .u8 .u8 unsignedInf (by decide) (by decide) g2_unsignedInf_normalized .nearest)

def RoundNativeIEEECorrectReasonable : Prop :=
  ∀ (s : IntTy) (f : JuliaLean.base.float.FTy) (x : Rat s),
    ReasonableJInt x.num → ReasonableJInt x.den → Normalized x → ∀ mode,
    let run := roundNativeIEEE f x mode
    if x.den.val = 0 then
      ∃ out, run = .ok out ∧ out.isinf = true ∧
        out.signbit = decide (x.num.val < 0)
    else ∃ out, run = .ok out ∧
      RemainingFloatRounding f out x.num.val x.den.val mode

theorem roundNativeIEEECorrectReasonable_weaken :
    RoundNativeIEEECorrect → RoundNativeIEEECorrectReasonable :=
  fun h s f x _ _ => h s f x

theorem roundNativeIEEECorrectReasonable_refuted :
    ¬ RoundNativeIEEECorrectReasonable := by
  intro h
  have hs := h .u8 .f64 unsignedInf (by decide) (by decide) g2_unsignedInf_normalized .nearest
  have hd : unsignedInf.den.val = 0 := by decide
  simp only [hd] at hs
  obtain ⟨out, hrun, _⟩ := hs
  rw [g2_unsignedInf_round_ieee] at hrun
  cases hrun

def remainingEntries : List JuliaLean.Registry.Entry := [
  { id := "intarith-round-unsigned-rational-infinity", juliaFile := "base/rational.jl",
    juliaFns := ["round(x::Rational, r::RoundingMode=RoundNearest)"],
    statement := "For every normalized native rational and every rounding mode, default-return round has the original rational type, returns the mathematical rounded integer for finite values, and preserves the sign of representable rational infinity.",
    source := "base/rational.jl:612; base/rounding.jl:333-352",
    issue := "Counterexample confirmed on release and pinned master; duplicate search and runtime evidence: bugs/intarith-round-unsigned-rational-infinity.yaml.", status := .refuted, prop := ``JuliaLean.Proofs.base.rational.Models1Group20.RoundNativeDefaultCorrect, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20RoundNativeDefault_refuted,
    rprop := some ``RoundNativeDefaultCorrectReasonable,
    rweaken := some ``RoundNativeDefaultCorrectReasonable_weaken,
    rstatus := .refuted, rthm := some ``RoundNativeDefaultCorrectReasonable_refuted,
    notes := "Counterexample confirmed on Julia 1.13.2 and pinned master. See bugs/intarith-round-unsigned-rational-infinity.yaml." },
  { id := "intarith-round-rational-unsigned-infinity", juliaFile := "base/rational.jl",
    juliaFns := ["round(::Type{T}, x::Rational{Tr}, r::RoundingMode=RoundNearest) where {T,Tr}"],
    statement := "For every normalized rational with a native integer component, each native Rational target, and all seven modes, round returns the mathematically rounded value when representable, reports InexactError when the target cannot represent it, and preserves signed rational infinity when its numerator sign fits the target.",
    source := "base/rational.jl:614-619; base/rounding.jl:333-352",
    issue := "Counterexample confirmed on release and pinned master; duplicate search and runtime evidence: bugs/intarith-round-rational-unsigned-infinity.yaml.", status := .refuted, prop := ``JuliaLean.Proofs.base.rational.Models1Group20.RoundNativeRationalCorrect, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20RoundNativeRationalTarget_refuted,
    rprop := some ``RoundNativeRationalCorrectReasonable,
    rweaken := some ``roundNativeRationalCorrectReasonable_weaken,
    rstatus := .refuted, rthm := some ``roundNativeRationalCorrectReasonable_refuted,
    notes := "Counterexample confirmed on Julia 1.13.2 and pinned master. See bugs/intarith-round-rational-unsigned-infinity.yaml." },
  { id := "intarith-round-float64-unsigned-rational-infinity", juliaFile := "base/rational.jl",
    juliaFns := ["round(::Type{T}, x::Rational{Tr}, r::RoundingMode=RoundNearest) where {T,Tr}"],
    statement := "For all normalized native rationals and Float16, Float32 or Float64 targets, every mode rounds directly to an integral value representable by that IEEE target, treating infinity one ulp above floatmax for nearest rounding, and preserves signed input infinity.",
    source := "base/rational.jl:614-619; base/rounding.jl:333-352",
    issue := "Counterexample confirmed on release and pinned master; duplicate search and runtime evidence: bugs/intarith-round-float64-unsigned-rational-infinity.yaml.", status := .refuted, prop := ``JuliaLean.Proofs.base.rational.Models1Group20.RoundNativeIEEECorrect, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20RoundNativeIeeeTarget_refuted,
    rprop := some ``RoundNativeIEEECorrectReasonable,
    rweaken := some ``roundNativeIEEECorrectReasonable_weaken,
    rstatus := .refuted, rthm := some ``roundNativeIEEECorrectReasonable_refuted,
    notes := "Counterexample confirmed on Julia 1.13.2 and pinned master. See bugs/intarith-round-float64-unsigned-rational-infinity.yaml." },
  { id := "rational-power-native-rational-integer", juliaFile := "base/rational.jl",
    juliaFns := ["^(x::Rational, n::Integer)"],
    statement := "For every normalized native rational and signed or unsigned native exponent, every successful value is the exact mathematical integer power; a representable normalized result is returned successfully, while any failure is a checked overflow or power-domain exception. Zero, negative and typemin exponents remain in the domain.",
    source := "base/rational.jl:628-630; base/intfuncs.jl:399-443; doc/src/manual/complex-and-rational-numbers.md:180-247",
    status := .refuted, prop := ``JuliaLean.Proofs.base.rational.Models1Group20.PowerNativeRationalCorrect, thm := some ``JuliaLean.Proofs.base.rational.Models1Group20.powerNativeRational_refuted, issue := "none found (queries: complex rational zero power overflow; power_by_squaring Int8 OverflowError; Rational Complex zero exponent)",
    rprop := some ``PowerNativeRationalCorrectReasonable,
    rweaken := some ``PowerNativeRationalCorrectReasonable_weaken,
    rstatus := .refuted, rthm := some ``PowerNativeRationalCorrectReasonable_refuted,
    notes := "The initial checked square 12*12 overflows Int8 even for exponent zero, whose exact result 1//1 fits." },
  { id := "rational-power-native-complex-bool", juliaFile := "base/rational.jl",
    juliaFns := ["^(z::Complex{<:Rational}, n::Bool)"],
    statement := "For every complex value with represented native rational components, Boolean exponent one preserves the input and exponent zero successfully produces normalized rational real part one and imaginary part zero.",
    source := "base/rational.jl:636; base/number.jl:405-406; base/complex.jl:42",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models1Group20.PowerNativeComplexBoolCorrect, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20PowerNativeComplexBool_proven,
    notes := "Calls actual oneValue/oneType, Complex_T_Real and component conversions; no arbitrary identity callback. Native component specialization only." },
  { id := "rational-float-native-rational-type", juliaFile := "base/rational.jl",
    juliaFns := ["float(::Type{Rational{T}}) where {T<:Integer}"],
    statement := "The floating type of Rational{T} is Float64 for every represented native integer component type T, including all signed and unsigned widths.",
    source := "base/rational.jl:648; base/float.jl:384",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models1Group20.FloatNativeRationalTypeCorrect, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20FloatNativeRationalType_proven,
    notes := "Actual float_Type_Number and float_BitInteger callees compute the result; BigInt and user-defined integer types remain outside this concrete partial binding." }
]


/-- Representation invariant for the existing stored UnitRange type.
All endpoints are normalized native rationals. For finite endpoints, the
source constructor at base/range.jl:443-445 makes their difference an integer,
keeps a common denominator, and canonicalizes an empty range to one step
below its start. This condition does not exclude infinite endpoints, and
never replaces a native-sized endpoint by an unrestricted Lean list. -/
def RemainingUnitRangeRepresentation {t : IntTy}
    (r : JuliaLean.base.range.UnitRange (Rat t)) : Prop :=
  Normalized r.start ∧ Normalized r.stop ∧
    (0 < r.start.den.val → 0 < r.stop.den.val →
      r.start.den.val = r.stop.den.val ∧
      ∃ k : Int, -1 ≤ k ∧ r.stop.num.val - r.start.num.val = k * r.start.den.val)

/-- Mathematical cardinality of the inclusive finite unit-step interval.
The expression uses exact endpoint values, independently of the source's
same-denominator wrapping-numerator optimization. -/
def remainingUnitRangeCardinality {t : IntTy}
    (r : JuliaLean.base.range.UnitRange (Rat t)) : Int :=
  max 0 ((r.stop.num.val * r.start.den.val - r.start.num.val * r.stop.den.val) /
    (r.start.den.val * r.stop.den.val) + 1)

/-- Wrapped native range length is the cardinality modulo the native
result width for finite stored ranges. Infinity in the first endpoint
makes the source's divisor zero; otherwise native integer division must
produce a value. Infinite last endpoints stay in the input domain, but no
finite cardinality is claimed for them. This can expose premature numerator
overflow even when the actual element count is representable. -/
def LengthNativeRationalRangeCorrect : Prop :=
  ∀ (t : IntTy) (r : JuliaLean.base.range.UnitRange (Rat t)),
    RemainingUnitRangeRepresentation r →
    let run := lengthNativeRationalRange r
    if r.start.den.val = 0 then run = .error (.jl .divideError)
    else ∃ out, run = .ok out ∧
      (0 < r.stop.den.val → out.val = wrapInt t (remainingUnitRangeCardinality r))

/-- The observable checked-arithmetic error class in the range monad. -/
def RemainingRangeOverflow {t : IntTy}
    (run : JuliaLean.base.range.JlX (JInt t)) : Prop :=
  ∃ message, run = .error (.jl (.overflowError message))

/-- Checked length includes empty ranges, infinite endpoints, and every
checked intermediate overflow. Arithmetic safety is a conclusion-side case
split, not a precondition discarding difficult ranges. A successful checked
length is nonnegative, and for finite intervals equals the exact cardinality. -/
def CheckedLengthNativeRationalRangeCorrect : Prop :=
  ∀ (t w : IntTy) (wide : JuliaLean.base.int.widenType t = some w)
    (r : JuliaLean.base.range.UnitRange (Rat t)),
    RemainingUnitRangeRepresentation r →
    let run := checkedLengthNativeRationalRange wide r
    let empty := remainingExtendedCompare r.stop.num.val r.stop.den.val
      r.start.num.val r.start.den.val < 0
    let delta := r.stop.num.val - r.start.num.val
    let scaledCount := delta + r.start.den.val
    if empty then ∃ out, run = .ok out ∧ out.val = 0
    else if ¬ RoundedFits t delta then RemainingRangeOverflow run
    else if ¬ RoundedFits t scaledCount then RemainingRangeOverflow run
    else if r.start.den.val = 0 then run = .error (.jl .divideError)
    else ∃ out, run = .ok out ∧ 0 ≤ out.val ∧
      (0 < r.stop.den.val → out.val = remainingUnitRangeCardinality r)

end JuliaLean.Proofs.base.rational.Models1Group20

namespace JuliaLean.Derived.Topic10.Group2

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.Models1Group20

def g2LengthRange : JuliaLean.base.range.UnitRange (Rat .i8) :=
  ⟨⟨JInt.lit .i8 (-1), JInt.lit .i8 2⟩,
   ⟨JInt.lit .i8 125, JInt.lit .i8 2⟩⟩

theorem g2LengthRange_representation : RemainingUnitRangeRepresentation g2LengthRange := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Normalized g2LengthRange
    decide
  · unfold Normalized g2LengthRange
    decide
  · intro _ _
    exact ⟨rfl, 63, by decide, by decide⟩

theorem g2LengthRange_run :
    lengthNativeRationalRange g2LengthRange = .ok (JInt.lit .i8 (-64)) := by
  decide

theorem Models1G20LengthNativeRationalRange_refuted :
    ¬ JuliaLean.Proofs.base.rational.Models1Group20.LengthNativeRationalRangeCorrect := by
  intro h
  have hs := h .i8 g2LengthRange g2LengthRange_representation
  have hden : g2LengthRange.start.den.val ≠ 0 := by decide
  simp only [hden, ite_false] at hs
  rcases hs with ⟨out, hrun, hvalue⟩
  rw [g2LengthRange_run] at hrun
  cases hrun
  have hbad := hvalue (by decide)
  change (-64 : Int) = 64 at hbad
  omega


end JuliaLean.Derived.Topic10.Group2

namespace JuliaLean.Proofs.base.rational.Models1Group20

open JuliaLean.Registry
open JuliaLean JuliaLean.base.rational JuliaLean.base.rational.Models1Group20

/-- Additional range entries; concatenate with `remainingEntries`. -/

def g20CheckedLengthInfiniteStop : JuliaLean.base.range.UnitRange (Rat .i8) :=
  ⟨⟨JInt.lit .i8 5, JInt.lit .i8 1⟩, ⟨JInt.lit .i8 1, JInt.lit .i8 0⟩⟩

theorem g20CheckedLengthInfiniteStop_rep :
    RemainingUnitRangeRepresentation g20CheckedLengthInfiniteStop := by
  refine ⟨by unfold Normalized g20CheckedLengthInfiniteStop; decide,
    by unfold Normalized g20CheckedLengthInfiniteStop; decide, ?_⟩
  intro _ hstop
  change 0 < (0 : Int) at hstop
  omega

theorem g20CheckedLengthInfiniteStop_run :
    checkedLengthNativeRationalRange (t := .i8) (w := .i16) rfl g20CheckedLengthInfiniteStop =
      .ok (JInt.lit .i8 (-3)) := by
  decide

theorem checkedLengthNativeRationalRange_refuted :
    ¬ CheckedLengthNativeRationalRangeCorrect := by
  intro h
  have hs := h .i8 .i16 rfl g20CheckedLengthInfiniteStop g20CheckedLengthInfiniteStop_rep
  have hempty : ¬ remainingExtendedCompare
      g20CheckedLengthInfiniteStop.stop.num.val g20CheckedLengthInfiniteStop.stop.den.val
      g20CheckedLengthInfiniteStop.start.num.val g20CheckedLengthInfiniteStop.start.den.val < 0 := by
    decide
  have hdelta : ¬ ¬ RoundedFits .i8
      (g20CheckedLengthInfiniteStop.stop.num.val - g20CheckedLengthInfiniteStop.start.num.val) := by
    unfold RoundedFits g20CheckedLengthInfiniteStop
    decide
  have hscaled : ¬ ¬ RoundedFits .i8
      (g20CheckedLengthInfiniteStop.stop.num.val - g20CheckedLengthInfiniteStop.start.num.val +
        g20CheckedLengthInfiniteStop.start.den.val) := by
    unfold RoundedFits g20CheckedLengthInfiniteStop
    decide
  have hden : g20CheckedLengthInfiniteStop.start.den.val ≠ 0 := by decide
  simp only [hempty, hdelta, hscaled, hden, ite_false] at hs
  rcases hs with ⟨out, hrun, hnonneg, _⟩
  rw [g20CheckedLengthInfiniteStop_run] at hrun
  cases hrun
  change (0 : Int) ≤ -3 at hnonneg
  omega


open JuliaLean.Reasonable JuliaLean.Derived.Topic10.Group2

def LengthNativeRationalRangeCorrectReasonable : Prop :=
  ∀ (t : IntTy) (r : JuliaLean.base.range.UnitRange (Rat t)),
    ReasonableJInt r.start.num → ReasonableJInt r.start.den →
    ReasonableJInt r.stop.num → ReasonableJInt r.stop.den →
    RemainingUnitRangeRepresentation r →
    let run := lengthNativeRationalRange r
    if r.start.den.val = 0 then run = .error (.jl .divideError)
    else ∃ out, run = .ok out ∧
      (0 < r.stop.den.val → out.val = wrapInt t (remainingUnitRangeCardinality r))

theorem LengthNativeRationalRangeCorrectReasonable_weaken : LengthNativeRationalRangeCorrect →
    LengthNativeRationalRangeCorrectReasonable := by
  intro h t r hsn hsd htn htd hrep
  apply h t r hrep

def CheckedLengthNativeRationalRangeCorrectReasonable : Prop :=
  ∀ (t w : IntTy) (wide : JuliaLean.base.int.widenType t = some w)
    (r : JuliaLean.base.range.UnitRange (Rat t)),
    ReasonableJInt r.start.num → ReasonableJInt r.start.den →
    ReasonableJInt r.stop.num → ReasonableJInt r.stop.den →
    RemainingUnitRangeRepresentation r →
    let run := checkedLengthNativeRationalRange wide r
    let empty := remainingExtendedCompare r.stop.num.val r.stop.den.val
      r.start.num.val r.start.den.val < 0
    let delta := r.stop.num.val - r.start.num.val
    let scaledCount := delta + r.start.den.val
    if empty then ∃ out, run = .ok out ∧ out.val = 0
    else if ¬ RoundedFits t delta then RemainingRangeOverflow run
    else if ¬ RoundedFits t scaledCount then RemainingRangeOverflow run
    else if r.start.den.val = 0 then run = .error (.jl .divideError)
    else ∃ out, run = .ok out ∧ 0 ≤ out.val ∧
      (0 < r.stop.den.val → out.val = remainingUnitRangeCardinality r)

theorem CheckedLengthNativeRationalRangeCorrectReasonable_weaken : CheckedLengthNativeRationalRangeCorrect →
    CheckedLengthNativeRationalRangeCorrectReasonable := by
  intro h t w wide r hsn hsd htn htd hrep
  apply h t w wide r hrep

theorem LengthNativeRationalRangeCorrectReasonable_refuted :
    ¬ LengthNativeRationalRangeCorrectReasonable := by
  intro h
  have hs := h .i8 g2LengthRange
    (by decide) (by decide) (by decide) (by decide)
    g2LengthRange_representation
  have hden : g2LengthRange.start.den.val ≠ 0 := by decide
  simp only [hden, ite_false] at hs
  rcases hs with ⟨out, hrun, hvalue⟩
  rw [g2LengthRange_run] at hrun
  cases hrun
  have hbad := hvalue (by decide)
  change (-64 : Int) = 64 at hbad
  omega

theorem CheckedLengthNativeRationalRangeCorrectReasonable_refuted :
    ¬ CheckedLengthNativeRationalRangeCorrectReasonable := by
  intro h
  have hs := h .i8 .i16 rfl g20CheckedLengthInfiniteStop
    (by decide) (by decide) (by decide) (by decide)
    g20CheckedLengthInfiniteStop_rep
  have hempty : ¬ remainingExtendedCompare
      g20CheckedLengthInfiniteStop.stop.num.val g20CheckedLengthInfiniteStop.stop.den.val
      g20CheckedLengthInfiniteStop.start.num.val
      g20CheckedLengthInfiniteStop.start.den.val < 0 := by
    decide
  have hdelta : ¬ ¬ RoundedFits .i8
      (g20CheckedLengthInfiniteStop.stop.num.val -
        g20CheckedLengthInfiniteStop.start.num.val) := by
    unfold RoundedFits g20CheckedLengthInfiniteStop
    decide
  have hscaled : ¬ ¬ RoundedFits .i8
      (g20CheckedLengthInfiniteStop.stop.num.val -
        g20CheckedLengthInfiniteStop.start.num.val +
        g20CheckedLengthInfiniteStop.start.den.val) := by
    unfold RoundedFits g20CheckedLengthInfiniteStop
    decide
  have hden : g20CheckedLengthInfiniteStop.start.den.val ≠ 0 := by decide
  simp only [hempty, hdelta, hscaled, hden, ite_false] at hs
  rcases hs with ⟨out, hrun, hnonneg, _⟩
  rw [g20CheckedLengthInfiniteStop_run] at hrun
  cases hrun
  change (0 : Int) ≤ -3 at hnonneg
  omega

def remainingRangeEntries : List JuliaLean.Registry.Entry := [
  { id := "ranges-rational-int8-length-wraps", juliaFile := "base/rational.jl",
    juliaFns := ["length(r::AbstractUnitRange{T}) where T<:Rational"],
    statement := "For represented native rational UnitRanges with the finite constructor invariant, finite length agrees with the exact unit-step cardinality modulo the native result width. A zero first denominator yields DivideError; otherwise the call succeeds, including its source behavior on an infinite last endpoint.",
    source := "base/rational.jl:704-712; base/range.jl:443-445,867,877; base/abstractarray.jl:283-285",
    issue := "Counterexample confirmed on release and pinned master; duplicate search and runtime evidence: bugs/ranges-rational-int8-length-wraps.yaml.", status := .refuted, prop := ``JuliaLean.Proofs.base.rational.Models1Group20.LengthNativeRationalRangeCorrect, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20LengthNativeRationalRange_refuted,
    rprop := some ``LengthNativeRationalRangeCorrectReasonable,
    rweaken := some ``LengthNativeRationalRangeCorrectReasonable_weaken,
    rstatus := .refuted, rthm := some ``LengthNativeRationalRangeCorrectReasonable_refuted,
    notes := "Counterexample confirmed on Julia 1.13.2 and pinned master. See bugs/ranges-rational-int8-length-wraps.yaml." },
  { id := "rational-checked-length-native-rational-range", juliaFile := "base/rational.jl",
    juliaFns := ["checked_length(r::AbstractUnitRange{T}) where T<:Rational"],
    statement := "For native rational UnitRanges with component widths through 64 bits, emptiness returns zero before checked arithmetic; exact checked differences and scaled counts outside the component range cause OverflowError, a surviving zero divisor causes DivideError, and successful checked lengths are nonnegative and equal finite interval cardinality.",
    source := "base/rational.jl:713-720; base/range.jl:443-445,711,867,877",
    status := .refuted, prop := ``JuliaLean.Proofs.base.rational.Models1Group20.CheckedLengthNativeRationalRangeCorrect, thm := some ``JuliaLean.Proofs.base.rational.Models1Group20.checkedLengthNativeRationalRange_refuted, issue := "PR #41479 (closed, related): Julia Rational UnitRange checked_length overflow Int8",
    rprop := some ``CheckedLengthNativeRationalRangeCorrectReasonable,
    rweaken := some ``CheckedLengthNativeRationalRangeCorrectReasonable_weaken,
    rstatus := .refuted, rthm := some ``CheckedLengthNativeRationalRangeCorrectReasonable_refuted,
    notes := "The constructible UnitRange from 5//1 to 1//0 returns checked length -3; the common-denominator assumption does not hold at its infinite stop." }
]

end JuliaLean.Proofs.base.rational.Models1Group20
