import JuliaLean.Proofs.Search.parse.IntegerTotality
import JuliaLean.Registry.Types
import JuliaLean.Reasonable

/-!
Contracts of the supplied byte-oriented `BitInteger` parser.

The general statements in this file concern all ten `IntTy` constructors, all
finite byte strings, and every optional integer base.  They add cross-operation
contracts absent from `JuliaLean/Proofs/base/parse.lean`.

Source: `julia-source/base/parse.jl`, pinned commit
`f755f49a9e41380d7da126b3c1db9fe7f83dd027`.  No parser is reimplemented here.
-/

namespace JuliaLean.Proofs.Search.parse

open JuliaLean
open JuliaLean.ParsePrint

/-- `parse` and `tryparse` return the same value whenever either succeeds.
This includes invalid keyword bases, for which neither can succeed. -/
def ParseTryparseSuccessAgreement : Prop :=
  ∀ (t : IntTy) (s : IntParse.Bytes) (base : Option Int) (v : JInt t),
    IntParse.parse t s base = .ok v ↔ IntParse.tryparse t s base = .ok (some v)

theorem parseTryparseSuccessAgreement : ParseTryparseSuccessAgreement := by
  intro t s base v
  unfold IntParse.parse IntParse.tryparse
  cases hb : IntParse.validBase base with
  | error e => simp [Bind.bind, Except.bind]
  | ok b =>
    simp only [Bind.bind, Except.bind]
    unfold IntParse.parseintUtf8
    cases hc : IntParse.parseintUtf8Core t s 1 (IntParse.ncu s) b with
    | error e => simp [Bind.bind, Except.bind]
    | ok r =>
      cases r with
      | inl w => simp [Bind.bind, Except.bind, Pure.pure, Except.pure]
      | inr f =>
        cases he : IntParse.throwParseintError t s (IntParse.ncu s) f.sgn f.base f.d <;>
          simp [he, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- An absent keyword selects auto-detection; explicit bases must be 2–62. -/
def LegalIntegerBase : Option Int → Prop
  | none => True
  | some b => 2 ≤ b ∧ b ≤ 62

/-- A legal base guarantees that malformed input is represented by `none`,
not an exception of a checked arithmetic operation inside the parser. -/
def ValidBaseTryparseTotal : Prop :=
  ∀ (t : IntTy) (s : IntParse.Bytes) (base : Option Int),
    LegalIntegerBase base → ∃ result, IntParse.tryparse t s base = .ok result

theorem validBaseTryparseTotal : ValidBaseTryparseTotal := by
  intro t s base hb
  obtain ⟨b, hv⟩ : ∃ b, IntParse.validBase base = .ok b := by
    cases base with
    | none => exact ⟨0, rfl⟩
    | some b =>
      have hbb : 2 ≤ b ∧ b ≤ 62 := hb
      exact ⟨b, by simp [IntParse.validBase, hbb, Pure.pure, Except.pure]⟩
  obtain ⟨r, hr⟩ := parseintUtf8CoreTotal t s 1 (IntParse.ncu s) b
  cases r with
  | inl v =>
    exact ⟨some v, by simp [IntParse.tryparse,
      IntParse.parseintUtf8, hv, hr, Bind.bind, Except.bind, Pure.pure, Except.pure]⟩
  | inr f =>
    exact ⟨none, by simp [IntParse.tryparse,
      IntParse.parseintUtf8, hv, hr, Bind.bind, Except.bind, Pure.pure, Except.pure]⟩

/-- For legal bases, throwing is exactly the condition represented by
`tryparse` returning `nothing`. The statement quantifies over all error
constructors rather than assuming the formatter cannot itself fail. -/
def ParseFailureIffTryparseNone : Prop :=
  ∀ (t : IntTy) (s : IntParse.Bytes) (base : Option Int),
    LegalIntegerBase base →
    ((∃ e, IntParse.parse t s base = .error e) ↔
      IntParse.tryparse t s base = .ok none)

theorem parseFailureIffTryparseNone : ParseFailureIffTryparseNone := by
  intro t s base hb
  obtain ⟨r, hr⟩ := validBaseTryparseTotal t s base hb
  cases r with
  | none =>
    constructor
    · intro _; exact hr
    · intro _
      cases hp : IntParse.parse t s base with
      | error e => exact ⟨e, rfl⟩
      | ok v =>
        have hs := (parseTryparseSuccessAgreement t s base v).mp hp
        simp [hr] at hs
  | some v =>
    have hp := (parseTryparseSuccessAgreement t s base v).mpr hr
    simp [hp, hr]

/-- Invalid bases are invalid arguments for both APIs, even for an otherwise
valid numeral. The `nothing` promise concerns input text at a legal base. -/
def InvalidBaseRejected : Prop :=
  ∀ (t : IntTy) (s : IntParse.Bytes) (base : Int),
    ¬ (2 ≤ base ∧ base ≤ 62) →
    ∃ parseMessage tryparseMessage,
      IntParse.parse t s (some base) = .error (.argumentError parseMessage) ∧
      IntParse.tryparse t s (some base) = .error (.argumentError tryparseMessage)

theorem invalidBaseRejected : InvalidBaseRejected := by
  intro t s base hb
  refine ⟨"invalid base", "invalid base", ?_⟩
  simp [IntParse.parse, IntParse.tryparse,
    IntParse.validBase, hb, Bind.bind, Except.bind]

open JuliaLean.Reasonable

private def reasonableText (s : IntParse.Bytes) : Prop :=
  ReasonableInt (s.length : Int) ∧ ∀ b ∈ s, ReasonableJInt b

private def reasonableBase (base : Option Int) : Prop :=
  ∀ b, base = some b → ReasonableInt b

def ParseTryparseSuccessAgreementReasonable : Prop :=
  ∀ (t : IntTy) (s : IntParse.Bytes) (base : Option Int) (v : JInt t),
    reasonableText s → reasonableBase base →
    (IntParse.parse t s base = .ok v ↔ IntParse.tryparse t s base = .ok (some v))

theorem ParseTryparseSuccessAgreementReasonable_weaken :
    ParseTryparseSuccessAgreement → ParseTryparseSuccessAgreementReasonable :=
  fun h t s base v _ _ => h t s base v

theorem ParseTryparseSuccessAgreementReasonable_proven : ParseTryparseSuccessAgreementReasonable :=
  ParseTryparseSuccessAgreementReasonable_weaken parseTryparseSuccessAgreement

def ValidBaseTryparseTotalReasonable : Prop :=
  ∀ (t : IntTy) (s : IntParse.Bytes) (base : Option Int),
    reasonableText s → reasonableBase base → LegalIntegerBase base →
    ∃ result, IntParse.tryparse t s base = .ok result

theorem ValidBaseTryparseTotalReasonable_weaken :
    ValidBaseTryparseTotal → ValidBaseTryparseTotalReasonable :=
  fun h t s base _ _ => h t s base

theorem ValidBaseTryparseTotalReasonable_proven : ValidBaseTryparseTotalReasonable :=
  ValidBaseTryparseTotalReasonable_weaken validBaseTryparseTotal

def ParseFailureIffTryparseNoneReasonable : Prop :=
  ∀ (t : IntTy) (s : IntParse.Bytes) (base : Option Int),
    reasonableText s → reasonableBase base → LegalIntegerBase base →
    ((∃ e, IntParse.parse t s base = .error e) ↔
      IntParse.tryparse t s base = .ok none)

theorem ParseFailureIffTryparseNoneReasonable_weaken :
    ParseFailureIffTryparseNone → ParseFailureIffTryparseNoneReasonable :=
  fun h t s base _ _ => h t s base

theorem ParseFailureIffTryparseNoneReasonable_proven : ParseFailureIffTryparseNoneReasonable :=
  ParseFailureIffTryparseNoneReasonable_weaken parseFailureIffTryparseNone

def InvalidBaseRejectedReasonable : Prop :=
  ∀ (t : IntTy) (s : IntParse.Bytes) (base : Int),
    reasonableText s → ReasonableInt base → ¬ (2 ≤ base ∧ base ≤ 62) →
    ∃ parseMessage tryparseMessage,
      IntParse.parse t s (some base) = .error (.argumentError parseMessage) ∧
      IntParse.tryparse t s (some base) = .error (.argumentError tryparseMessage)

theorem InvalidBaseRejectedReasonable_weaken :
    InvalidBaseRejected → InvalidBaseRejectedReasonable :=
  fun h t s base _ _ => h t s base

theorem InvalidBaseRejectedReasonable_proven : InvalidBaseRejectedReasonable :=
  InvalidBaseRejectedReasonable_weaken invalidBaseRejected

def integerEntries : List Registry.Entry := [
  { id := "search-parse-integer-success-agreement"
    juliaFile := "base/parse.jl"
    juliaFns := ["parse(::Type{T}, ::String; base) where T<:BitInteger",
      "tryparse(::Type{T}, ::String; base) where T<:BitInteger"]
    statement := "For every BitInteger type, byte string, optional base, and value, parse succeeds with that value iff tryparse succeeds with some of that value."
    source := "tryparse docstring: Like parse, but returns either a value of the requested type, or nothing."
    status := .proven
    prop := ``ParseTryparseSuccessAgreement
    thm := some ``parseTryparseSuccessAgreement
    rprop := some ``ParseTryparseSuccessAgreementReasonable,
    rweaken := some ``ParseTryparseSuccessAgreementReasonable_weaken,
    rstatus := .proven, rthm := some ``ParseTryparseSuccessAgreementReasonable_proven },
  { id := "search-parse-integer-tryparse-total"
    juliaFile := "base/parse.jl"
    juliaFns := ["tryparse(::Type{T}, ::String; base) where T<:BitInteger"]
    statement := "For every BitInteger type and finite byte string at an absent or legal base, tryparse returns a value or nothing and never raises an internal arithmetic exception."
    source := "tryparse docstring; base/parse.jl check_valid_base and parseint_string"
    status := .proven
    prop := ``ValidBaseTryparseTotal
    thm := some ``validBaseTryparseTotal
    rprop := some ``ValidBaseTryparseTotalReasonable,
    rweaken := some ``ValidBaseTryparseTotalReasonable_weaken,
    rstatus := .proven, rthm := some ``ValidBaseTryparseTotalReasonable_proven
    notes := "Internal totality is proved from actual UInt64/UInt128 checked-multiply semantics, not assumed." },
  { id := "search-parse-integer-failure-agreement"
    juliaFile := "base/parse.jl"
    juliaFns := ["parse(::Type{T}, ::String; base) where T<:BitInteger",
      "tryparse(::Type{T}, ::String; base) where T<:BitInteger"]
    statement := "At every absent or legal base, parse throws iff tryparse returns nothing, for every BitInteger type and byte string."
    source := "parse and tryparse docstrings; same conversion with throwing/nonthrowing mode"
    status := .proven
    prop := ``ParseFailureIffTryparseNone
    thm := some ``parseFailureIffTryparseNone
    rprop := some ``ParseFailureIffTryparseNoneReasonable,
    rweaken := some ``ParseFailureIffTryparseNoneReasonable_weaken,
    rstatus := .proven, rthm := some ``ParseFailureIffTryparseNoneReasonable_proven },
  { id := "search-parse-integer-invalid-base"
    juliaFile := "base/parse.jl"
    juliaFns := ["parse(::Type{T}, ::String; base) where T<:BitInteger",
      "tryparse(::Type{T}, ::String; base) where T<:BitInteger"]
    statement := "Every explicit base outside 2–62 raises ArgumentError in both integer parsing APIs, independently of the byte string and target type."
    source := "base/parse.jl check_valid_base; integer radix invariant"
    status := .proven
    prop := ``InvalidBaseRejected
    thm := some ``invalidBaseRejected
    rprop := some ``InvalidBaseRejectedReasonable,
    rweaken := some ``InvalidBaseRejectedReasonable_weaken,
    rstatus := .proven, rthm := some ``InvalidBaseRejectedReasonable_proven }
]

end JuliaLean.Proofs.Search.parse
