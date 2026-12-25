import JuliaLean.Reasonable
import JuliaLean.Registry.Types
import JuliaLean.Proofs.stdlib.Sockets.src.IPAddr.Refutations
import JuliaLean.Proofs.stdlib.Sockets.src.IPAddr.IPv4Proofs
import JuliaLean.Proofs.stdlib.Sockets.src.IPAddr.IPv6Proofs
import JuliaLean.Proofs.stdlib.Sockets.src.IPAddr.IPv6Print
import JuliaLean.Proofs.stdlib.Sockets.src.IPAddr.Formatting
import JuliaLean.Proofs.stdlib.Sockets.src.IPAddr.Interface

namespace JuliaLean.Sockets

open JuliaLean.Registry

open JuliaLean JuliaLean.Reasonable

def IPv6NonemptyReasonable : Prop := ∀ cs : JStr,
    ReasonableInt ((cs.map Char.utf8Size).sum) → (parseIPv6 cs).isOk → cs ≠ []

theorem IPv6NonemptyReasonable_weaken : IPv6Nonempty → IPv6NonemptyReasonable := by
  intro h cs _
  exact h cs

theorem IPv6NonemptyReasonable_refuted : ¬ IPv6NonemptyReasonable := by
  intro h
  exact absurd rfl (h [] (by decide) (by decide))

def IPv6ColonPairedReasonable : Prop :=
  ∀ cs : JStr,
    ReasonableInt ((cs.map Char.utf8Size).sum) → (parseIPv6 cs).isOk → ColonPaired cs = true

theorem IPv6ColonPairedReasonable_weaken : IPv6ColonPaired → IPv6ColonPairedReasonable := by
  intro h cs _
  exact h cs

theorem IPv6ColonPairedReasonable_refuted : ¬ IPv6ColonPairedReasonable := by
  intro h
  exact absurd (h ":1".toList (by decide) (by decide)) (by decide)

def IPv6OneElisionReasonable : Prop :=
  ∀ cs : JStr,
    ReasonableInt ((cs.map Char.utf8Size).sum) → (parseIPv6 cs).isOk → elisionRuns 0 cs ≤ 1

theorem IPv6OneElisionReasonable_weaken : IPv6OneElision → IPv6OneElisionReasonable := by
  intro h cs _
  exact h cs

theorem IPv6OneElisionReasonable_refuted : ¬ IPv6OneElisionReasonable := by
  intro h
  exact absurd (h "1::2::3".toList (by decide) (by decide)) (by decide)

def IPv6ErrorIsArgumentReasonable : Prop :=
  ∀ cs : JStr,
    ReasonableInt ((cs.map Char.utf8Size).sum) → ∀ e : JlError, parseIPv6 cs = .error e → isArgError e = true

theorem IPv6ErrorIsArgumentReasonable_weaken : IPv6ErrorIsArgument → IPv6ErrorIsArgumentReasonable := by
  intro h cs _
  exact h cs

theorem IPv6ErrorIsArgumentReasonable_refuted : ¬ IPv6ErrorIsArgumentReasonable := by
  intro h
  exact absurd
    (h "::-1".toList (by decide) (.inexactError "UInt128") rfl)
    (by decide)

def IPv6FieldRangeReasonable : Prop :=
  ∀ cs : JStr,
    ReasonableInt ((cs.map Char.utf8Size).sum) → (parseIPv6 cs).isOk →
    ∀ f ∈ splitOn ':' cs, f ≠ [] → '.' ∉ f → bareNum 16 f ∧ numVal 16 f ≤ 65535

theorem IPv6FieldRangeReasonable_weaken : IPv6FieldRange → IPv6FieldRangeReasonable := by
  intro h cs _
  exact h cs

theorem IPv6FieldRangeReasonable_refuted : ¬ IPv6FieldRangeReasonable := by
  intro h
  have hh := (h "::10000".toList (by decide) (by decide)) "10000".toList (by decide) (by decide) (by decide)
  exact absurd hh.2 (by decide)

def IPv6FieldBareReasonable : Prop :=
  ∀ cs : JStr,
    ReasonableInt ((cs.map Char.utf8Size).sum) → (parseIPv6 cs).isOk →
    ∀ f ∈ splitOn ':' cs, f ≠ [] → '.' ∉ f → bareNum 16 f

theorem IPv6FieldBareReasonable_weaken : IPv6FieldBare → IPv6FieldBareReasonable := by
  intro h cs _
  exact h cs

theorem IPv6FieldBareReasonable_refuted : ¬ IPv6FieldBareReasonable := by
  intro h
  exact absurd
    (h "::+1".toList (by decide) (by decide) "+1".toList (by decide) (by decide) (by decide))
    (by decide)

def IPv4FieldBareReasonable : Prop :=
  ∀ cs : JStr,
    ReasonableInt ((cs.map Char.utf8Size).sum) → (parseIPv4 cs).isOk → ∀ f ∈ splitOn '.' cs, bareNum 10 f

theorem IPv4FieldBareReasonable_weaken : IPv4FieldBare → IPv4FieldBareReasonable := by
  intro h cs _
  exact h cs

theorem IPv4FieldBareReasonable_refuted : ¬ IPv4FieldBareReasonable := by
  intro h
  exact absurd (h "1.2.3.+4".toList (by decide) (by decide) "+4".toList (by decide)) (by decide)

def IPv4ErrorIsArgumentReasonable : Prop :=
  ∀ cs : JStr,
    ReasonableInt ((cs.map Char.utf8Size).sum) → ∀ e : JlError, parseIPv4 cs = .error e → isArgError e = true

theorem IPv4ErrorIsArgumentReasonable_weaken : IPv4ErrorIsArgument → IPv4ErrorIsArgumentReasonable := by
  intro h cs _
  exact h cs

theorem IPv4ErrorIsArgumentReasonable_refuted : ¬ IPv4ErrorIsArgumentReasonable := by
  intro h
  exact absurd
    (h "1.2.3.999999999999999999999999".toList (by decide) (.overflowError "overflow parsing") rfl)
    (by decide)

def IPv6AcceptsFiveGroupsV4Reasonable : Prop :=
  ∀ g1 g2 g3 g4 g5 a b c d : Nat,
    ReasonableInt g1 → ReasonableInt g2 → ReasonableInt g3 → ReasonableInt g4 → ReasonableInt g5 → ReasonableInt a → ReasonableInt b → ReasonableInt c → ReasonableInt d →
    g1 ≤ 65535 → g2 ≤ 65535 → g3 ≤ 65535 → g4 ≤ 65535 → g5 ≤ 65535 →
    a ≤ 255 → b ≤ 255 → c ≤ 255 → d ≤ 255 →
    parseIPv6 ([':', ':'] ++ hexStr g1 ++ [':'] ++ hexStr g2 ++ [':'] ++ hexStr g3 ++ [':'] ++
        hexStr g4 ++ [':'] ++ hexStr g5 ++ [':'] ++
        decStr a ++ ['.'] ++ decStr b ++ ['.'] ++ decStr c ++ ['.'] ++ decStr d)
      = .ok (g1 * 2 ^ 96 + g2 * 2 ^ 80 + g3 * 2 ^ 64 + g4 * 2 ^ 48 + g5 * 2 ^ 32
        + a * 2 ^ 24 + b * 2 ^ 16 + c * 2 ^ 8 + d)

theorem IPv6AcceptsFiveGroupsV4Reasonable_weaken : IPv6AcceptsFiveGroupsV4 → IPv6AcceptsFiveGroupsV4Reasonable := by
  intro h g1 g2 g3 g4 g5 a b c d _ _ _ _ _ _ _ _ _
  exact h g1 g2 g3 g4 g5 a b c d

theorem IPv6AcceptsFiveGroupsV4Reasonable_refuted : ¬ IPv6AcceptsFiveGroupsV4Reasonable := by
  intro h
  exact absurd
    (h 1 2 3 4 5 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)) (by decide)

def IPv6BoundaryElisionReasonable : Prop := ∀ a b c d e f g : Nat,
    ReasonableInt a → ReasonableInt b → ReasonableInt c → ReasonableInt d → ReasonableInt e → ReasonableInt f → ReasonableInt g →
  a < 65536 → b < 65536 → c < 65536 → d < 65536 → e < 65536 → f < 65536 → g < 65536 →
  parseIPv6 ([':', ':'] ++ List.intercalate [':'] ([a,b,c,d,e,f,g].map hexStr)) =
    .ok (hostOf [a,b,c,d,e,f,g])

theorem IPv6BoundaryElisionReasonable_weaken : IPv6BoundaryElision → IPv6BoundaryElisionReasonable := by
  intro h a b c d e f g _ _ _ _ _ _ _
  exact h a b c d e f g

theorem IPv6BoundaryElisionReasonable_refuted : ¬ IPv6BoundaryElisionReasonable := by
  intro h
  have he := h 1 2 3 4 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact absurd he (by decide)

def BigIntConstructorsReasonable : Prop := ∀ n : Int,
    ReasonableInt n → 0 ≤ n → n ≤ IntTy.u32.max →
  bigCtor .u32 n = .ok (JInt.lit .u32 n) ∧ bigCtor .u128 n = .ok (JInt.lit .u128 n)

theorem BigIntConstructorsReasonable_weaken : BigIntConstructors → BigIntConstructorsReasonable := by
  intro h n _
  exact h n

theorem BigIntConstructorsReasonable_refuted : ¬ BigIntConstructorsReasonable := by
  intro h
  have he := (h 1 (by decide) (by decide) (by decide)).1
  cases he


/-- Settled properties of the pure Sockets address code. -/
def entries : List Entry := [
  { id := "sockets-ipv6-empty-string", juliaFile := "stdlib/Sockets/src/IPAddr.jl"
    juliaFns := ["parse(::Type{IPv6}, ::AbstractString)"]
    statement := "Accepted IPv6 text is nonempty."
    source := "IPv6(str) docstring, IPAddr.jl:117-127; RFC 4291 section 2.2"
    status := .refuted, prop := ``IPv6Nonempty, thm := some ``ipv6Nonempty_refuted
    rprop := some ``IPv6NonemptyReasonable
    rweaken := some ``IPv6NonemptyReasonable_weaken
    rstatus := .refuted
    rthm := some ``IPv6NonemptyReasonable_refuted
    issue := "none found (queries: IPv6 parse, parse IPv6); related #40255 (open)"
    notes := "parse(IPv6, \"\") returns ip\"::\" on both versions." },
  { id := "sockets-ipv6-lone-colon", juliaFile := "stdlib/Sockets/src/IPAddr.jl"
    juliaFns := ["parse(::Type{IPv6}, ::AbstractString)", "parseipv6fields"]
    statement := "A leading or trailing colon in accepted IPv6 text belongs to a :: pair."
    source := "RFC 4291 section 2.2; IPv6(str) docstring"
    status := .refuted, prop := ``IPv6ColonPaired, thm := some ``ipv6ColonPaired_refuted
    rprop := some ``IPv6ColonPairedReasonable
    rweaken := some ``IPv6ColonPairedReasonable_weaken
    rstatus := .refuted
    rthm := some ``IPv6ColonPairedReasonable_refuted
    issue := "none found (queries: IPv6 colon, lone colon); related #40255 (open)"
    notes := "':1' becomes '0:1::'; '1:' becomes '1::' on both versions." },
  { id := "sockets-ipv6-double-elision", juliaFile := "stdlib/Sockets/src/IPAddr.jl"
    juliaFns := ["parse(::Type{IPv6}, ::AbstractString)", "parseipv6fields"]
    statement := "Accepted IPv6 text contains at most one :: elision."
    source := "RFC 4291 section 2.2: The :: can only appear once in an address."
    status := .refuted, prop := ``IPv6OneElision, thm := some ``ipv6OneElision_refuted
    rprop := some ``IPv6OneElisionReasonable
    rweaken := some ``IPv6OneElisionReasonable_weaken
    rstatus := .refuted
    rthm := some ``IPv6OneElisionReasonable_refuted
    issue := "none found (queries: IPv6 parse, IPv6 colon); related #40255 (open)"
    notes := "'1::2::3' becomes '1::2:0:0'; the final field shifts right by 48 bits and vanishes." },
  { id := "sockets-ipv6-signed-field-error", juliaFile := "stdlib/Sockets/src/IPAddr.jl"
    juliaFns := ["parse(::Type{IPv6}, ::AbstractString)"]
    statement := "Rejected IPv6 text throws ArgumentError."
    source := "exception-consistency invariant; IPAddr.jl:85-88,223,246"
    status := .refuted, prop := ``IPv6ErrorIsArgument, thm := some ``ipv6ErrorIsArgument_refuted
    rprop := some ``IPv6ErrorIsArgumentReasonable
    rweaken := some ``IPv6ErrorIsArgumentReasonable_weaken
    rstatus := .refuted
    rthm := some ``IPv6ErrorIsArgumentReasonable_refuted
    issue := "none found (queries: InexactError IPv6, IPv6 parse); related #40255 (open)"
    notes := "'::-1' throws InexactError. No docstring explicitly promises a uniform exception type." },
  { id := "sockets-ipv6-field-overflow", juliaFile := "stdlib/Sockets/src/IPAddr.jl"
    juliaFns := ["parse(::Type{IPv6}, ::AbstractString)", "parseipv6fields"]
    statement := "Nonempty hexadecimal groups of accepted IPv6 text have values at most 0xFFFF; embedded IPv4 tails are excluded."
    source := "RFC 4291 section 2.2; IPv6 field constructor range check, IPAddr.jl:85-88"
    status := .refuted, prop := ``IPv6FieldRange, thm := some ``ipv6FieldRange_refuted
    rprop := some ``IPv6FieldRangeReasonable
    rweaken := some ``IPv6FieldRangeReasonable_weaken
    rstatus := .refuted
    rthm := some ``IPv6FieldRangeReasonable_refuted
    issue := "none found (queries: IPv6 parse, IPv6 field out of range, IPv6 10000); related #40255 (open)"
    notes := "'::10000' becomes '::1:0'; '::12345' becomes '::1:2345' on both versions." },
  { id := "sockets-ipv6-field-grammar", juliaFile := "stdlib/Sockets/src/IPAddr.jl"
    juliaFns := ["parse(::Type{IPv6}, ::AbstractString)"]
    statement := "Nonempty non-IPv4 groups of accepted IPv6 text contain only hexadecimal digits."
    source := "RFC 4291 section 2.2; IPv6(str) docstring"
    status := .refuted, prop := ``IPv6FieldBare, thm := some ``ipv6FieldBare_refuted
    rprop := some ``IPv6FieldBareReasonable
    rweaken := some ``IPv6FieldBareReasonable_weaken
    rstatus := .refuted
    rthm := some ``IPv6FieldBareReasonable_refuted
    issue := "none found (queries: IPv6 whitespace, IPv6 parse); related #40255 (open)"
    notes := "'::+1' and ':: 1' both become '::1'. Whitespace tolerance may be intentional." },
  { id := "sockets-ipv4-field-grammar", juliaFile := "stdlib/Sockets/src/IPAddr.jl"
    juliaFns := ["parse(::Type{IPv4}, ::AbstractString)"]
    statement := "Accepted dotted-quad IPv4 fields contain only decimal digits, without signs or whitespace."
    source := "IPv4(str) docstring; inet_pton-style dotted-quad grammar; #40255"
    status := .refuted, prop := ``IPv4FieldBare, thm := some ``ipv4FieldBare_refuted
    rprop := some ``IPv4FieldBareReasonable
    rweaken := some ``IPv4FieldBareReasonable_weaken
    rstatus := .refuted
    rthm := some ``IPv4FieldBareReasonable_refuted
    issue := "none found (queries: IPv4 parse, IPv4 whitespace); related #40255 (open), #9187 (closed), PR #40257 (merged)"
    notes := "'+1.2.3.4', '1.2.3.+4', '1.2.3.-0', and padded fields succeed. Release also accepts 1/2/3-part shorthand; master deliberately requires a dotted quad." },
  { id := "sockets-ipv4-overflow-error", juliaFile := "stdlib/Sockets/src/IPAddr.jl"
    juliaFns := ["parse(::Type{IPv4}, ::AbstractString)"]
    statement := "Rejected IPv4 text throws ArgumentError."
    source := "exception-consistency invariant; IPAddr.jl:201,205,208,213"
    status := .refuted, prop := ``IPv4ErrorIsArgument, thm := some ``ipv4ErrorIsArgument_refuted
    rprop := some ``IPv4ErrorIsArgumentReasonable
    rweaken := some ``IPv4ErrorIsArgumentReasonable_weaken
    rstatus := .refuted
    rthm := some ``IPv4ErrorIsArgumentReasonable_refuted
    issue := "none found (queries: IPv4 parse, OverflowError parse); related #40255 (open)"
    notes := "'1.2.3.999999999999999999999999' throws OverflowError. This may be intentional propagation of Base.parse; no explicit uniform-exception promise." },
  { id := "sockets-ipv6-embedded-8fields", juliaFile := "stdlib/Sockets/src/IPAddr.jl"
    juliaFns := ["parse(::Type{IPv6}, ::AbstractString)"]
    statement := "A leading :: followed by five hexadecimal groups and an embedded IPv4 tail parses to its RFC 4291 value."
    source := "IPv6(str) docstring; RFC 4291 section 2.2 form 3"
    status := .refuted, prop := ``IPv6AcceptsFiveGroupsV4, thm := some ``ipv6AcceptsFiveGroupsV4_refuted
    rprop := some ``IPv6AcceptsFiveGroupsV4Reasonable
    rweaken := some ``IPv6AcceptsFiveGroupsV4Reasonable_weaken
    rstatus := .refuted
    rthm := some ``IPv6AcceptsFiveGroupsV4Reasonable_refuted
    issue := "none found (queries: IPv6 embedded IPv4, IPv6 parse); related #40255 (open)"
    notes := "'::1:2:3:4:5:1.2.3.4' raises ArgumentError; libc inet_pton accepts it as 0:1:2:3:4:5:102:304." },
  { id := "sockets-ipv6-boundary-single-elision", juliaFile := "stdlib/Sockets/src/IPAddr.jl"
    juliaFns := ["parse(::Type{IPv6}, ::AbstractString)"]
    statement := "Seven explicit IPv6 groups with a leading :: parse as a single omitted zero group."
    source := "RFC 4291 section 2.2; RFC 5952 section 4 input acceptance requirement"
    status := .refuted, prop := ``IPv6BoundaryElision, thm := some ``ipv6BoundaryElision_refuted
    rprop := some ``IPv6BoundaryElisionReasonable
    rweaken := some ``IPv6BoundaryElisionReasonable_weaken
    rstatus := .refuted
    rthm := some ``IPv6BoundaryElisionReasonable_refuted
    issue := "none found (queries: IPv6 single zero, PR IPv6 parse); related #40255 (open)"
    notes := "Both '::1:2:3:4:5:6:7' and '1:2:3:4:5:6:7::' are valid but rejected on both versions." },
  { id := "sockets-bigint-constructor", juliaFile := "stdlib/Sockets/src/IPAddr.jl"
    juliaFns := ["IPv4(::Integer)", "IPv6(::Integer)"]
    statement := "Both Integer-host constructors accept nonnegative BigInt values fitting within 32 bits."
    source := "IPv4(host::Integer) and IPv6(host::Integer) docstrings, IPAddr.jl:31-34,94-97"
    status := .refuted, prop := ``BigIntConstructors, thm := some ``bigIntConstructors_refuted
    rprop := some ``BigIntConstructorsReasonable
    rweaken := some ``BigIntConstructorsReasonable_weaken
    rstatus := .refuted
    rthm := some ``BigIntConstructorsReasonable_refuted
    issue := "none found (queries: IPv4 BigInt, IPv6 BigInt, PR Sockets BigInt)"
    notes := "IPv4(big(1)) and IPv6(big(1)) both fail at typemax(BigInt), although ordinary Int(1) succeeds." },
  { id := "sockets-ipv4-print-canonical", juliaFile := "stdlib/Sockets/src/IPAddr.jl"
    juliaFns := ["print(::IO, ::IPv4)", "string(::IPv4)"]
    statement := "Each printed IPv4 field is a bare decimal value 0-255 without leading zeros."
    source := "IPAddr.jl:66-69; dotted-quad invariant"
    status := .proven, prop := ``IPv4PrintBare, thm := some ``ipv4PrintBare_proven },
  { id := "sockets-ipv4-roundtrip", juliaFile := "stdlib/Sockets/src/IPAddr.jl"
    juliaFns := ["parse(::Type{IPv4}, ::AbstractString)", "string(::IPv4)"]
    statement := "parse(IPv4, string(a)) == a for every IPv4 address."
    source := "print/parse roundtrip invariant; IPAddr.jl:66-69,196-219"
    status := .proven, prop := ``IPv4Roundtrip, thm := some ``ipv4Roundtrip_proven
    notes := "All 2^32 host values, symbolically. Model is master; release's extra shorthand forms do not change printed dotted-quad roundtrips." },
  { id := "sockets-ipaddr-ipv4-roundtrip", juliaFile := "stdlib/Sockets/src/IPAddr.jl"
    juliaFns := ["parse(::Type{IPAddr}, ::AbstractString)", "string(::IPv4)"]
    statement := "Parsing a printed IPv4 address as IPAddr recovers the IPv4 type and host."
    source := "IPAddr.jl:263-269; print/parse roundtrip invariant"
    status := .proven, prop := ``IPv4IPAddrRoundtrip, thm := some ``ipv4IPAddrRoundtrip_proven },
  { id := "sockets-ipv6-eight-groups", juliaFile := "stdlib/Sockets/src/IPAddr.jl"
    juliaFns := ["parse(::Type{IPv6}, ::AbstractString)"]
    statement := "Eight explicit hexadecimal groups parse to their field-wise value."
    source := "IPv6(str) docstring; RFC 4291 section 2.2 form 1"
    status := .proven, prop := ``IPv6EightGroups, thm := some ``ipv6EightGroups_proven },
  { id := "sockets-ipv6-embedded-value", juliaFile := "stdlib/Sockets/src/IPAddr.jl"
    juliaFns := ["parse(::Type{IPv6}, ::AbstractString)"]
    statement := "An IPv6 address written as ::a.b.c.d embeds the four IPv4 bytes in its low 32 bits."
    source := "IPv6(str) docstring; RFC 4291 section 2.2 form 3"
    status := .proven, prop := ``IPv6EmbeddedValue, thm := some ``ipv6EmbeddedValue_proven },
  { id := "sockets-ipv6-rfc5952", juliaFile := "stdlib/Sockets/src/IPAddr.jl"
    juliaFns := ["print(::IO, ::IPv6)", "string(::IPv6)"]
    statement := "IPv6 printing equals the RFC 5952 section 4 reference form: compress the longest zero run, the leftmost on ties, and never a single zero."
    source := "IPAddr.jl:142-143; https://www.rfc-editor.org/rfc/rfc5952#section-4"
    status := .proven, prop := ``IPv6Rfc5952, thm := some ``ipv6Rfc5952_proven
    notes := "256 zero/nonzero control-flow cases, with arbitrary values for nonzero groups. Section 5's mixed IPv4 display recommendations are outside this claim." },
  { id := "sockets-ipv6-hex-format", juliaFile := "stdlib/Sockets/src/IPAddr.jl"
    juliaFns := ["print_ipv6_field"]
    statement := "Every 16-bit group prints as 1-4 lowercase hexadecimal digits without leading zeros."
    source := "IPAddr.jl:130-131; RFC 5952 sections 4.1 and 4.3"
    status := .proven, prop := ``IPv6HexFormat, thm := some ``ipv6HexFormat_proven },
  { id := "sockets-isless-order", juliaFile := "stdlib/Sockets/src/IPAddr.jl"
    juliaFns := ["isless(::T, ::T) where T<:IPAddr"]
    statement := "Host-value isless is irreflexive, asymmetric, transitive, and total modulo equality."
    source := "IPAddr.jl:10; strict total order invariant"
    status := .proven, prop := ``IslessStrictOrder, thm := some ``islessStrictOrder_proven },
  { id := "sockets-inetaddr-ipv4-show", juliaFile := "stdlib/Sockets/src/IPAddr.jl"
    juliaFns := ["show(::IO, ::InetAddr{IPv4})"]
    statement := "InetAddr{IPv4} show embeds ip\"<address>\" and the decimal port in the documented constructor form."
    source := "IPAddr.jl:301-302,324-329"
    status := .proven, prop := ``Inet4ShowText, thm := some ``inet4ShowText_proven },
  { id := "sockets-inetaddr-ipv6-show", juliaFile := "stdlib/Sockets/src/IPAddr.jl"
    juliaFns := ["show(::IO, ::InetAddr{IPv6})"]
    statement := "InetAddr{IPv6} show embeds ip\"<address>\" and the decimal port in constructor form."
    source := "IPAddr.jl:324-329"
    status := .proven, prop := ``Inet6ShowText, thm := some ``inet6ShowText_proven },
  { id := "sockets-integer-constructors-inrange", juliaFile := "stdlib/Sockets/src/IPAddr.jl"
    juliaFns := ["IPv4(::Integer)", "IPv6(::Integer)"]
    statement := "Every nonnegative in-range fixed-width integer constructor preserves the exact host value."
    source := "IPAddr.jl:42-50,105-115; Core.JInt exact conversion"
    status := .proven, prop := ``WordConstructorInRange, thm := some ``wordConstructorInRange_proven },
  { id := "sockets-integer-constructors-reject", juliaFile := "stdlib/Sockets/src/IPAddr.jl"
    juliaFns := ["IPv4(::Integer)", "IPv6(::Integer)"]
    statement := "Negative and too-large fixed-width integer hosts raise ArgumentError."
    source := "IPAddr.jl:43-46,106-111"
    status := .proven, prop := ``WordConstructorRejects, thm := some ``wordConstructorRejects_proven },
  { id := "sockets-field-constructors-range", juliaFile := "stdlib/Sockets/src/IPAddr.jl"
    juliaFns := ["IPv4(::Integer, ::Integer, ::Integer, ::Integer)", "IPv6(::Integer...)"]
    statement := "An out-of-range component makes the field constructor raise ArgumentError."
    source := "IPAddr.jl:23-28,83-91"
    status := .proven, prop := ``FieldsRejectOutOfRange, thm := some ``fieldsRejectOutOfRange_proven },
  { id := "sockets-isequal-hash", juliaFile := "stdlib/Sockets/src/IPAddr.jl"
    juliaFns := ["isequal(::IPAddr, ::IPAddr)", "hash(::IPAddr, ::UInt)"]
    statement := "Equal typed address values have equal hashes for any deterministic objectid and UInt-hash functions."
    source := "base/hashing.jl:12-15,46; immutable isbits address identity"
    status := .proven, prop := ``AddressHashCongruent, thm := some ``addressHashCongruent_proven
    notes := "The C runtime's objectid and generic UInt hashing remain explicit function parameters; no numerical hash values or collision claims are assumed." }
]

end JuliaLean.Sockets
