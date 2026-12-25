import JuliaLean.Core
import JuliaLean.Reasonable

/-!
# Refuted contracts: Dates, TOML, Base64, Markdown, StyledStrings, and Base

Source: Julia `f755f49a9e41380d7da126b3c1db9fe7f83dd027`.
-/
namespace JuliaLean.Proofs.Bugs.TomlAndVersions

open JuliaLean.Reasonable

namespace TomlTimeSubmillisecondPrecision

/-!
Verbatim Julia source documentation, `stdlib/TOML/src/TOML.jl`:

"""
    print([to_toml::Function], io::IO [=stdout], data::AbstractDict; sorted=false, by=identity, inline_tables::IdSet{<:AbstractDict}, comments=nothing)

Write `data` as TOML syntax to the stream `io`. If the keyword argument `sorted` is set to `true`,
sort tables according to the function given by the keyword argument `by`. If the keyword argument
`inline_tables` is given, it should be a set of tables that should be printed "inline".

If a [`TOML.Comments`](@ref) object (as populated by the parsing functions) is
passed via the `comments` keyword argument, the comments in it are printed with
the items they are associated with. Comments associated with items that are not
present in `data` are ignored.

!!! compat "Julia 1.11"
    The `inline_tables` keyword argument is supported by Julia 1.11 or later.

!!! compat "Julia 1.14"
    The `comments` keyword argument requires Julia 1.14 or later.

The following data types are supported: `AbstractDict`, `AbstractVector`, `AbstractString`, `Integer`, `AbstractFloat`, `Bool`,
`Dates.DateTime`, `Dates.Time`, `Dates.Date`. Note that the integers and floats
need to be convertible to `Int64` and `Float64` respectively. For other data types,
pass the function `to_toml` that takes the data types and returns a value of a
supported type.
"""

Verbatim Julia source, `base/toml/printer.jl`:

function printvalue(f::Function, io::IO, value::Base.TOML.Time, sorted::Bool)
    Base.print(io, string(value.hour, pad=2))
    Base.print(io, ":")
    Base.print(io, string(value.minute, pad=2))
    Base.print(io, ":")
    Base.print(io, string(value.second, pad=2))
    if value.ms != 0
        Base.print(io, ".")
        Base.print(io, string(value.ms, pad=3))
    end
end
-/

/-- Nanoseconds in a Julia `Time` value from its subsecond fields. -/
def sourceNanoseconds (ms us ns : Nat) : Nat := ms * 1000000 + us * 1000 + ns

/-- The pinned TOML printer emits only `Time.ms` as a fractional second. -/
def printedNanoseconds (ms _us _ns : Nat) : Nat :=
  if ms == 0 then 0 else ms * 1000000

/- A `TOML.print` serialization must preserve each supported `Dates.Time` value's subsecond precision. -/
def TOMLTimePrintPreservesPrecision : Prop :=
  ∀ (ms us ns : Nat), ms < 1000 → us < 1000 → ns < 1000 →
    printedNanoseconds ms us ns = sourceNanoseconds ms us ns

/- The same public serialization property for ordinary subsecond field values. -/
def TOMLTimePrintPreservesPrecisionReasonable : Prop :=
  ∀ (ms us ns : Nat),
    ReasonableInt (ms : Int) → ReasonableInt (us : Int) → ReasonableInt (ns : Int) →
    ms < 1000 → us < 1000 → ns < 1000 →
    printedNanoseconds ms us ns = sourceNanoseconds ms us ns

theorem witness_loses_microseconds_and_nanoseconds :
    printedNanoseconds 789 123 456 ≠ sourceNanoseconds 789 123 456 := by
  decide

theorem TOMLTimePrintPreservesPrecision_refuted :
    ¬ TOMLTimePrintPreservesPrecision := by
  intro h
  have hEq := h 789 123 456 (by decide) (by decide) (by decide)
  exact witness_loses_microseconds_and_nanoseconds hEq

theorem TOMLTimePrintPreservesPrecisionReasonable_refuted :
    ¬ TOMLTimePrintPreservesPrecisionReasonable := by
  intro h
  have hEq := h 789 123 456 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact witness_loses_microseconds_and_nanoseconds hEq


end TomlTimeSubmillisecondPrecision

namespace VersionNumberLeadingZeroSemver

/-!
Verbatim excerpt from the `VersionNumber` docstring in `base/version.jl`:

Version number type which follows the specifications of
[semantic versioning (semver)](https://semver.org/spec/v2.0.0-rc.2.html), composed of major, minor
and patch numeric values, followed by pre-release and build
alphanumeric annotations.

Verbatim Julia source from `base/version.jl`:

const VERSION_REGEX = r"^
    v?                                      # prefix        (optional)
    (\d+)                                   # major         (required)
    (?:\.(\d+))?                            # minor         (optional)
    (?:\.(\d+))?                            # patch         (optional)
    (?:(-)|                                 # pre-release   (optional)
    ([a-z][0-9a-z-]*(?:\.[0-9a-z-]+)*|-(?:[0-9a-z-]+\.)*[0-9a-z-]+)?
    (?:(\+)|
    (?:\+((?:[0-9a-z-]+\.)*[0-9a-z-]+))?    # build         (optional)
    ))
$"ix

function tryparse(::Type{VersionNumber}, v::AbstractString)
    v == "∞" && return typemax(VersionNumber)
    m = match(VERSION_REGEX, String(v)::String)
    m === nothing && return nothing
    major, minor, patch, minus, prerl, plus, build = m.captures
    major = parse(VInt, major::AbstractString)
    minor = minor !== nothing ? parse(VInt, minor) : VInt(0)
    patch = patch !== nothing ? parse(VInt, patch) : VInt(0)
    if prerl !== nothing && !isempty(prerl) && prerl[1] == '-'
        prerl = prerl[2:end] # strip leading '-'
    end
    prerl = prerl !== nothing ? split_idents(prerl) : minus !== nothing ? ("",) : ()
    build = build !== nothing ? split_idents(build) : plus  !== nothing ? ("",) : ()
    return VersionNumber(major, minor, patch, prerl::VerTuple, build::VerTuple)
end
-/

/-- The regex and integer conversion in `tryparse` accept decimal digit sequences. -/
def sourceAcceptsDigits (digits : List Nat) : Bool :=
  !digits.isEmpty && digits.all (fun digit => digit < 10)

/-- SemVer disallows leading zeroes in multi-digit numeric version components. -/
def semverAcceptsDigits : List Nat → Bool
  | [] => false
  | [digit] => digit < 10
  | first :: rest => first != 0 && first < 10 && rest.all (fun digit => digit < 10)

/-- The pinned parser accepts each numeric core component using `\d+` and `parse`. -/
def sourceAcceptsVersion (major minor patch : List Nat) : Bool :=
  sourceAcceptsDigits major && sourceAcceptsDigits minor && sourceAcceptsDigits patch

/-- A SemVer core version has three valid numeric components. -/
def semverAcceptsVersion (major minor patch : List Nat) : Bool :=
  semverAcceptsDigits major && semverAcceptsDigits minor && semverAcceptsDigits patch

/-- Parsing a version advertised as SemVer must reject leading zeroes in numeric components. -/
def VersionNumberRejectsLeadingZeroComponents : Prop :=
  ∀ (major minor patch : List Nat),
    sourceAcceptsVersion major minor patch = true →
    semverAcceptsVersion major minor patch = true

/-- The same public property for ordinary component lengths. -/
def VersionNumberRejectsLeadingZeroComponentsReasonable : Prop :=
  ∀ (major minor patch : List Nat),
    ReasonableInt (major.length : Int) →
    ReasonableInt (minor.length : Int) →
    ReasonableInt (patch.length : Int) →
    sourceAcceptsVersion major minor patch = true →
    semverAcceptsVersion major minor patch = true

theorem leadingZeroCoreWitness :
    ¬ (sourceAcceptsVersion [0, 1] [2] [3] = true →
       semverAcceptsVersion [0, 1] [2] [3] = true) := by
  decide

theorem VersionNumberRejectsLeadingZeroComponents_refuted :
    ¬ VersionNumberRejectsLeadingZeroComponents := by
  intro h
  exact leadingZeroCoreWitness (h [0, 1] [2] [3])

theorem VersionNumberRejectsLeadingZeroComponentsReasonable_refuted :
    ¬ VersionNumberRejectsLeadingZeroComponentsReasonable := by
  intro h
  exact leadingZeroCoreWitness
    (h [0, 1] [2] [3] (by decide) (by decide) (by decide))

end VersionNumberLeadingZeroSemver

end JuliaLean.Proofs.Bugs.TomlAndVersions
