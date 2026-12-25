import JuliaLean.Core
import JuliaLean.Reasonable

/-!
# Refuted contracts: miscellaneous Julia standard libraries

Source: Julia `f755f49a9e41380d7da126b3c1db9fe7f83dd027`.
-/
namespace JuliaLean.Proofs.Bugs.DatesAndRandom

open JuliaLean.Reasonable

namespace DateTimeFloorSubmillisecondPeriod

/-!
Verbatim Julia source, `stdlib/Dates/src/rounding.jl`:

```julia
function Base.floor(dt::DateTime, p::TimePeriod)
    value(p) < 1 && throw(DomainError(p))
    milliseconds = datetime2epochms(dt)
    return epochms2datetime(milliseconds - mod(milliseconds, value(Millisecond(p))))
end
```

Verbatim Julia documentation, `stdlib/Dates/src/rounding.jl`:

```
    floor(dt::TimeType, p::Period)::TimeType

Return the nearest `Date`, `DateTime`, or `Timestamp` less than or equal to `dt`
at resolution `p`.
```

`DateTime` stores whole milliseconds. Every stored value is therefore also an exact
multiple of one microsecond. The source converts the requested period to milliseconds
before flooring; converting one microsecond to milliseconds throws `InexactError`.
-/

/-- The pinned `Millisecond(p)` conversion succeeds only when `p` is a whole millisecond. -/
def sourcePeriodConversionSucceeds (microseconds : Nat) : Bool :=
  microseconds % 1000 == 0

/-- The source `floor(::DateTime, ::TimePeriod)` reaches its result only after converting `p`. -/
def sourceDateTimeFloorSucceeds (_milliseconds microseconds : Nat) : Bool :=
  (microseconds > 0) && sourcePeriodConversionSucceeds microseconds

/-- Flooring an exactly aligned DateTime to a positive resolution should return a value. -/
def DateTimeFloorSupportsAlignedPeriod : Prop :=
  ∀ (milliseconds microseconds : Nat),
    microseconds > 0 →
    (milliseconds * 1000) % microseconds = 0 →
    sourceDateTimeFloorSucceeds milliseconds microseconds = true

/-- The same public API contract for ordinary integer timestamps and period sizes. -/
def DateTimeFloorSupportsAlignedPeriodReasonable : Prop :=
  ∀ (milliseconds microseconds : Nat),
    ReasonableInt (milliseconds : Int) →
    ReasonableInt (microseconds : Int) →
    microseconds > 0 →
    (milliseconds * 1000) % microseconds = 0 →
    sourceDateTimeFloorSucceeds milliseconds microseconds = true

theorem DateTimeFloorSupportsAlignedPeriod_refuted :
    ¬ DateTimeFloorSupportsAlignedPeriod := by
  intro h
  have hEq := h 678 1 (by decide) (by decide)
  have hFalse : sourceDateTimeFloorSucceeds 678 1 = false := by decide
  rw [hFalse] at hEq
  cases hEq

theorem DateTimeFloorSupportsAlignedPeriodReasonable_refuted :
    ¬ DateTimeFloorSupportsAlignedPeriodReasonable := by
  intro h
  have hEq := h 678 1 (by decide) (by decide) (by decide) (by decide)
  have hFalse : sourceDateTimeFloorSucceeds 678 1 = false := by decide
  rw [hFalse] at hEq
  cases hEq

end DateTimeFloorSubmillisecondPeriod

namespace RandomRandsubseqAlias

/-!
Verbatim Julia source, `stdlib/Random/src/misc.jl`:

```julia
function randsubseq!(r::AbstractRNG, S::AbstractArray, A::AbstractArray, p::Real)
    require_one_based_indexing(S, A)
    0 <= p <= 1 || _throw_argerror(LazyString("probability ", p, " not in [0,1]"))
    n = length(A)
    p == 1 && return copyto!(resize!(S, n), A)
    empty!(S)
    p == 0 && return S
    nexpected = p * length(A)
    sizehint!(S, round(Int,nexpected + 5*sqrt(nexpected)))
    if p > 0.15
        for i = 1:n
            rand(r) <= p && push!(S, A[i])
        end
```

When `S === A` and `0 < p < 1`, `empty!(S)` also empties the source. A random
decision to include the first element then reads `A[1]` from the empty array.
-/

/-- The aliased path fails when it selects an element after clearing its source. -/
def sourceAliasedRandsubseqSucceeds (length : Nat) (selectsFirst : Bool) : Bool :=
  !(length > 0 && selectsFirst)

/-- An aliased `randsubseq!` call should return for every possible nonempty selection. -/
def RandsubseqAliasReturns : Prop :=
  ∀ (length : Nat), length > 0 →
    ∀ (selectsFirst : Bool), sourceAliasedRandsubseqSucceeds length selectsFirst = true

/-- The same public API contract for ordinary source lengths. -/
def RandsubseqAliasReturnsReasonable : Prop :=
  ∀ (length : Nat), ReasonableInt (length : Int) → length > 0 →
    ∀ (selectsFirst : Bool), sourceAliasedRandsubseqSucceeds length selectsFirst = true

theorem RandsubseqAliasReturns_refuted :
    ¬ RandsubseqAliasReturns := by
  intro h
  have hEq := h 8 (by decide) true
  have hFalse : sourceAliasedRandsubseqSucceeds 8 true = false := by decide
  rw [hFalse] at hEq
  cases hEq

theorem RandsubseqAliasReturnsReasonable_refuted :
    ¬ RandsubseqAliasReturnsReasonable := by
  intro h
  have hEq := h 8 (by decide) (by decide) true
  have hFalse : sourceAliasedRandsubseqSucceeds 8 true = false := by decide
  rw [hFalse] at hEq
  cases hEq

end RandomRandsubseqAlias
namespace DateTimeISOEmptyFraction

/-!
Verbatim Julia source, `stdlib/Dates/src/parse.jl`:

```julia
            c, i = iterate(s, i)::Tuple{Char, Int}
            c != '.' && break error
            i > end_pos && break done

            let val = tryparsenext_base10(s, i, end_pos, 1, 3)
                val === nothing && break error
                tms, j = val
                tms *= 10 ^ (3 - (j - i))
                j > end_pos || break error
            end
```

After consuming a decimal point at end of input, `break done` bypasses the
required fractional digits. The parser then constructs and returns a valid
`DateTime`, silently accepting an incomplete ISO timestamp such as
`2020-01-02T03:04:05.`.
-/

/-- The valid-seconds branch reaches `DateTime(...)` after the empty fraction exits early. -/
def sourceAcceptsTrailingDecimal (second : Nat) : Bool :=
  second < 60

/-- An ISO timestamp with a decimal point must contain at least one fractional digit. -/
def DateTimeISORejectsTrailingDecimal : Prop :=
  ∀ (second : Nat), second < 60 →
    sourceAcceptsTrailingDecimal second = false

/-- The same syntax contract for ordinary seconds fields. -/
def DateTimeISORejectsTrailingDecimalReasonable : Prop :=
  ∀ (second : Nat), ReasonableInt (second : Int) → second < 60 →
    sourceAcceptsTrailingDecimal second = false

theorem DateTimeISORejectsTrailingDecimal_refuted :
    ¬ DateTimeISORejectsTrailingDecimal := by
  intro h
  have hEq := h 5 (by decide)
  have hTrue : sourceAcceptsTrailingDecimal 5 = true := by decide
  rw [hTrue] at hEq
  cases hEq

theorem DateTimeISORejectsTrailingDecimalReasonable_refuted :
    ¬ DateTimeISORejectsTrailingDecimalReasonable := by
  intro h
  have hEq := h 5 (by decide) (by decide)
  have hTrue : sourceAcceptsTrailingDecimal 5 = true := by decide
  rw [hTrue] at hEq
  cases hEq

end DateTimeISOEmptyFraction



end JuliaLean.Proofs.Bugs.DatesAndRandom
