import JuliaLean.Core
import JuliaLean.Reasonable
import JuliaLean.base.strings.util
import JuliaLean.stdlib.Printf.src.Printf

/-!
# Refuted contracts: Julia Base strings, I/O, and parsing

Each section mirrors pinned Julia source (`@ f755f49a9e41380d7da126b3c1db9fe7f83dd027`) faithfully,
states a general public-API contract (`Prop`) together with its reasonable-input tier
(`PropReasonable` via `JuliaLean.Reasonable`), and proves both refutations with zero proof escapes.
-/

namespace JuliaLean.Proofs.Bugs.StringsAndParsing

open JuliaLean JuliaLean.Reasonable

/-! ## Bug 1: `tryparse(Complex{T}, s)` / `parse(Complex{T}, s)` crashes with `BoundsError`
when the last `'m'`/`'i'`/`'j'` in `s` is `'m'` at `firstindex(s)` -/

namespace ComplexLeadingMBoundsError

abbrev Bytes := List UInt8

/-- All bytes in `s` are valid ASCII bytes (`< 0x80`), so every 1-based byte index
`1 ≤ i ≤ s.length` is a valid UTF-8 character index, `firstindex(s) = 1`,
`lastindex(s) = s.length`, `nextind(s, i) = i + 1`, and `prevind(s, i) = i - 1`. -/
def IsAscii (s : Bytes) : Prop :=
  ∀ b ∈ s, b.toNat < 128

/-- Checked `getindex(s::String, i::Int)` on an ASCII string: throws `BoundsError`
whenever `i < 1` or `i > ncodeunits(s)` (`base/strings/string.jl:254-270`). -/
def checkedCharAt (s : Bytes) (i : Int) : Jl UInt8 :=
  if 1 ≤ i then
    let idx := (i - 1).toNat
    match s[idx]? with
    | some b => .ok b
    | none => .error .boundsError
  else
    .error .boundsError

def isAsciiSpace (b : UInt8) : Bool :=
  b == 32 || (9 ≤ b && b ≤ 13)

def skipLeadingAscii (s : Bytes) (e : Int) : Nat → Int → Jl Int
  | 0, i => .ok i
  | fuel + 1, i =>
    if i ≤ e then do
      let b ← checkedCharAt s i
      if isAsciiSpace b then
        skipLeadingAscii s e fuel (i + 1)
      else
        .ok i
    else
      .ok i

def findnextSignAscii (s : Bytes) : Nat → Int → Int
  | 0, _ => 0
  | fuel + 1, i =>
    if i < 1 || i > s.length then 0
    else
      match s[(i - 1).toNat]? with
      | some b => if b == 43 || b == 45 then i else findnextSignAscii s fuel (i + 1)
      | none => 0

def findprevUnitAscii (s : Bytes) : Nat → Int → Int
  | 0, _ => 0
  | fuel + 1, i =>
    if i < 1 then 0
    else if i > s.length then findprevUnitAscii s fuel s.length
    else
      match s[(i - 1).toNat]? with
      | some b => if b == 109 || b == 105 || b == 106 then i else findprevUnitAscii s fuel (i - 1)
      | none => 0

/--
Julia source: base/parse.jl:281-339 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia

## string to complex functions ##

function tryparse_internal(::Type{Complex{T}}, s::DenseUTF8String, i::Int, e::Int, raise::Bool) where {T<:Real}
    # skip initial whitespace
    while i ≤ e && isspace(s[i])
        i = nextind(s, i)
    end
    if i > e
        raise && throw(ArgumentError("input string is empty or only contains whitespace"))
        return nothing
    end

    # find index of ± separating real/imaginary parts (if any)
    i₊ = something(findnext(in(('+','-')), s, i), 0)
    if i₊ == i # leading ± sign
        i₊ = something(findnext(in(('+','-')), s, i₊+1), 0)
    end
    if i₊ != 0 && s[prevind(s, i₊)] in ('e','E') # exponent sign
        i₊ = something(findnext(in(('+','-')), s, i₊+1), 0)
    end

    # find trailing im/i/j
    iᵢ = something(findprev(in(('m','i','j')), s, e), 0)
    if iᵢ > 0 && s[iᵢ] == 'm' # im
        iᵢ = prevind(s, iᵢ)
        if s[iᵢ] != 'i'
            raise && throw(ArgumentError("expected trailing \"im\", found only \"m\""))
            return nothing
        end
    end

    if i₊ == 0 # purely real or imaginary value
        if iᵢ > i && !(iᵢ == i+1 && s[i] in ('+','-')) # purely imaginary (not "±inf")
            x = tryparse_internal(T, s, i, prevind(s, iᵢ), raise)
            x === nothing && return nothing
            return Complex{T}(zero(x),x)
        else # purely real
            x = tryparse_internal(T, s, i, e, raise)
            x === nothing && return nothing
            return Complex{T}(x)
        end
    end

    if iᵢ < i₊
        raise && throw(ArgumentError("missing imaginary unit"))
        return nothing # no imaginary part
    end

    # parse real part
    re = tryparse_internal(T, s, i, prevind(s, i₊), raise)
    re === nothing && return nothing

    # parse imaginary part
    im = tryparse_internal(T, s, i₊+1, prevind(s, iᵢ), raise)
    im === nothing && return nothing

    return Complex{T}(re, s[i₊]=='-' ? -im : im)
end
```
Faithful model of `tryparse_internal(::Type{Complex{T}}, s::String, i, e, raise)` on ASCII
strings with exact `getindex` bounds checks (`checkedCharAt`). -/
def tryparseInternalComplexChecked {R : Type}
    (zeroR : R) (negR : R → R)
    (parseComp : Bytes → Int → Int → Bool → Jl (Option R))
    (s : Bytes) (i e : Int) (raise : Bool) : Jl (Option (R × R)) := do
  let fuel := s.length + 1
  let i ← skipLeadingAscii s e fuel i
  if i > e then
    if raise then throw (.argumentError "input string is empty or only contains whitespace")
    return none
  let mut iplus := findnextSignAscii s fuel i
  if iplus == i then
    iplus := findnextSignAscii s fuel (iplus + 1)
  if iplus != 0 then
    let prevByte ← checkedCharAt s (iplus - 1)
    if prevByte == 101 || prevByte == 69 then
      iplus := findnextSignAscii s fuel (iplus + 1)
  let mut ii := findprevUnitAscii s fuel e
  if ii > 0 then
    let unitByte ← checkedCharAt s ii
    if unitByte == 109 then
      ii := ii - 1
      let beforeM ← checkedCharAt s ii
      if beforeM != 105 then
        if raise then throw (.argumentError "expected trailing \"im\", found only \"m\"")
        return none
  if iplus == 0 then
    let isSignAtI ← do
      let b ← checkedCharAt s i
      pure (b == 43 || b == 45)
    if ii > i && !(ii == i + 1 && isSignAtI) then
      match ← parseComp s i (ii - 1) raise with
      | none => return none
      | some x => return some (zeroR, x)
    else
      match ← parseComp s i e raise with
      | none => return none
      | some x => return some (x, zeroR)
  if ii < iplus then
    if raise then throw (.argumentError "missing imaginary unit")
    return none
  match ← parseComp s i (iplus - 1) raise with
  | none => return none
  | some re =>
    match ← parseComp s (iplus + 1) (ii - 1) raise with
    | none => return none
    | some im =>
      let sepByte ← checkedCharAt s iplus
      return some (re, if sepByte == 45 then negR im else im)

/--
Julia source: base/parse.jl:372-374 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia

tryparse(T::Type{Complex{S}}, s::AbstractString) where S<:Real =
    tryparse_internal(T, s, firstindex(s), lastindex(s), false)
```
-/
def tryparseComplexChecked {R : Type}
    (zeroR : R) (negR : R → R)
    (parseComp : Bytes → Int → Int → Bool → Jl (Option R))
    (s : Bytes) : Jl (Option (R × R)) :=
  tryparseInternalComplexChecked zeroR negR parseComp s 1 (s.length : Int) false

/-- Trivial non-throwing component parser for `tryparse` (always succeeds with `.ok none`
when called with `raise = false`, illustrating that the crash happens before component
parsing is ever reached). -/
def noThrowComp : Bytes → Int → Int → Bool → Jl (Option Int) :=
  fun _ _ _ _ => .ok none

/-- `tryparse(Complex{T}, s)` must not throw `BoundsError` on any valid ASCII string `s`
when the component `tryparse_internal` does not throw (`base/parse.jl:244-245`). -/
def TryparseComplexNoBoundsError : Prop :=
  ∀ (s : Bytes), IsAscii s →
    tryparseComplexChecked (0 : Int) (fun x => -x) noThrowComp s ≠ .error .boundsError

/-- Reasonable-input tier: input length and every input byte satisfy `ReasonableInt`. -/
def TryparseComplexNoBoundsErrorReasonable : Prop :=
  ∀ (s : Bytes),
    ReasonableInt (s.length : Int) →
    (∀ b ∈ s, ReasonableInt (b.toNat : Int)) →
    IsAscii s →
    tryparseComplexChecked (0 : Int) (fun x => -x) noThrowComp s ≠ .error .boundsError

theorem TryparseComplexNoBoundsErrorReasonable_weaken :
    TryparseComplexNoBoundsError → TryparseComplexNoBoundsErrorReasonable := by
  intro h s _ _ hascii
  exact h s hascii

/-- Concrete everyday counterexample: `s = "m"` (UTF-8 byte `[0x6d]`). -/
def witnessM : Bytes := [109]

theorem witnessM_throws_boundsError :
    tryparseComplexChecked (0 : Int) (fun x => -x) noThrowComp witnessM = .error .boundsError := by
  decide +kernel

theorem TryparseComplexNoBoundsError_refuted : ¬ TryparseComplexNoBoundsError := by
  intro h
  have hascii : IsAscii witnessM := by
    intro b hb
    simp only [witnessM, List.mem_singleton] at hb
    subst b
    decide
  exact h witnessM hascii witnessM_throws_boundsError

theorem TryparseComplexNoBoundsErrorReasonable_refuted :
    ¬ TryparseComplexNoBoundsErrorReasonable := by
  intro h
  have hbytes : ∀ b ∈ witnessM, ReasonableInt (b.toNat : Int) := by
    intro b hb
    simp only [witnessM, List.mem_singleton] at hb
    subst b
    decide
  have hascii : IsAscii witnessM := by
    intro b hb
    simp only [witnessM, List.mem_singleton] at hb
    subst b
    decide
  exact h witnessM (by decide) hbytes hascii witnessM_throws_boundsError

end ComplexLeadingMBoundsError

/-! ## Bug 2: `replace(s, pat => repl...; count=k)` consumes `count` on skipped empty matches -/

namespace ReplaceCountSkippedEmpty

open JuliaLean JuliaLean.Strings JuliaLean.StringUtil JuliaLean.Reasonable

/-- Build a `StringUtil.Pair` using Base's installed `findnextStr` string pattern finder
(`base/strings/search.jl:507`, `base/strings/util.jl:1028,1042`). -/
def stringPair (s : JStr) (pat : JStr) (repl : List UInt8) : JuliaLean.StringUtil.Pair :=
  ⟨fun k => match findnextStr pat s k with
     | .error e => .error e
     | .ok none => .ok .nothing
     | .ok (some (a, b)) => .ok (.range (ix a) (ix b)),
   repl⟩

/--
Julia source: base/strings/util.jl:1053-1104 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function _replace_finish(io::IO, str, count::Int,
                         e1::Int, patterns::Tuple, replaces::Tuple, rs::Tuple)
    n = 1
    i = start = firstindex(str)
    while n <= count
        rs, _, r, _, i = @inline _replace_once(
            io, str, start, e1, patterns, replaces, rs, count, n, i)
        first(r) >= e1 && break
        n += 1
    end
    foreach(_free_pat_replacer, patterns)
    write(io, SubString(str, i))
    return io
end
```
Contract (`base/strings/util.jl:1136-1143`): "If `count` is specified, then replace at most
`count` occurrences in total." Consequently, if running `replace` with a larger `bigCount`
performs `totalReps` actual replacements and returns `outAll`, then running `replace` with
any `smallCount` satisfying `totalReps ≤ smallCount ≤ bigCount` must perform all
`totalReps` replacements and return the same `outAll`. -/
def ReplaceCountSufficient : Prop :=
  ∀ (s : JStr) (ps : List (JStr × List UInt8)) (smallCount bigCount : JInt64)
    (outAll : List UInt8) (totalReps : Nat),
    (totalReps : Int) ≤ smallCount.val →
    smallCount.val ≤ bigCount.val →
    JuliaLean.StringUtil.replaceN s (ps.map (fun pr => stringPair s pr.1 pr.2)) bigCount =
      .ok (outAll, totalReps) →
    JuliaLean.StringUtil.replace s (ps.map (fun pr => stringPair s pr.1 pr.2)) smallCount =
      .ok outAll

/-- Reasonable-input tier: string byte length, pattern/replacement byte lengths, and both
count limits satisfy `ReasonableInt`. -/
def ReplaceCountSufficientReasonable : Prop :=
  ∀ (s : JStr) (ps : List (JStr × List UInt8)) (smallCount bigCount : JInt64)
    (outAll : List UInt8) (totalReps : Nat),
    ReasonableInt (s.bytes.length : Int) →
    ReasonableInt (ps.length : Int) →
    (∀ pr ∈ ps, ReasonableInt (pr.1.bytes.length : Int) ∧ ReasonableInt (pr.2.length : Int)) →
    ReasonableJInt smallCount →
    ReasonableJInt bigCount →
    (totalReps : Int) ≤ smallCount.val →
    smallCount.val ≤ bigCount.val →
    JuliaLean.StringUtil.replaceN s (ps.map (fun pr => stringPair s pr.1 pr.2)) bigCount =
      .ok (outAll, totalReps) →
    JuliaLean.StringUtil.replace s (ps.map (fun pr => stringPair s pr.1 pr.2)) smallCount =
      .ok outAll

theorem ReplaceCountSufficientReasonable_weaken :
    ReplaceCountSufficient → ReplaceCountSufficientReasonable := by
  intro h s ps smallCount bigCount outAll totalReps _ _ _ _ _ hle1 hle2 hall
  exact h s ps smallCount bigCount outAll totalReps hle1 hle2 hall

/-- Concrete everyday witness: `replace("ab", "a" => "X", "" => "Y"; count=2)`. -/
def strAB : JStr := ⟨[97, 98], by decide⟩
def strA : JStr := ⟨[97], by decide⟩
def strEmpty : JStr := ⟨[], by decide⟩
def witnessPairs : List (JStr × List UInt8) := [(strA, [88]), (strEmpty, [89])]

theorem witness_replaceN_big :
    JuliaLean.StringUtil.replaceN strAB
      (witnessPairs.map (fun pr => stringPair strAB pr.1 pr.2)) (ix 10) =
      .ok ([88, 98, 89], 2) := by
  decide +kernel

theorem witness_replace_count2 :
    JuliaLean.StringUtil.replace strAB
      (witnessPairs.map (fun pr => stringPair strAB pr.1 pr.2)) (ix 2) =
      .ok [88, 98] := by
  decide +kernel

theorem ReplaceCountSufficient_refuted : ¬ ReplaceCountSufficient := by
  intro h
  have bad := h strAB witnessPairs (ix 2) (ix 10) [88, 98, 89] 2
    (by decide) (by decide) witness_replaceN_big
  rw [witness_replace_count2] at bad
  cases bad

theorem ReplaceCountSufficientReasonable_refuted : ¬ ReplaceCountSufficientReasonable := by
  intro h
  have hps : ∀ pr ∈ witnessPairs,
      ReasonableInt (pr.1.bytes.length : Int) ∧ ReasonableInt (pr.2.length : Int) := by
    intro pr hmem
    simp only [witnessPairs, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> exact ⟨by decide, by decide⟩
  have bad := h strAB witnessPairs (ix 2) (ix 10) [88, 98, 89] 2
    (by decide) (by decide) hps (by decide) (by decide)
    (by decide) (by decide) witness_replaceN_big
  rw [witness_replace_count2] at bad
  cases bad

end ReplaceCountSkippedEmpty

/-! ## Bug 3: `Printf.@sprintf("%#.0s", s)` crashes with `BoundsError` on `String` and `Symbol` -/

namespace PrintfAlternateZeroPrecisionCrash

open JuliaLean JuliaLean.Printf JuliaLean.Reasonable

/-- Every glyph in `gs` is a valid single-byte ASCII character (`bytes.length = 1`, `width = 1`). -/
def AsciiGlyphs (gs : List Glyph) : Prop :=
  ∀ g ∈ gs, g.bytes.length = 1 ∧ g.width = 1

/-- `Printf.format(Printf.Format("%#s" / "%#W.Ps"), s)` with non-negative `width` and `precision`
must succeed (never fail with `BoundsError`) on any valid ASCII string (`stdlib/Printf/src/Printf.jl:339-377,874-901`). -/
def PrintfAlternateStringNoBoundsError : Prop :=
  ∀ (gs : List Glyph) (width prec : JuliaLean.Printf.I),
    AsciiGlyphs gs →
    0 ≤ width.val →
    0 ≤ prec.val →
    let spec : Spec := { conv := cs, hash := true, width := width, precision := prec }
    let fmt : Format := ⟨[[], []], [spec], 1⟩
    JuliaLean.Printf.format fmt [.str gs] ≠ .error (.julia .boundsError)

/-- Reasonable-input tier: string length, width, and precision all satisfy `ReasonableInt`. -/
def PrintfAlternateStringNoBoundsErrorReasonable : Prop :=
  ∀ (gs : List Glyph) (width prec : JuliaLean.Printf.I),
    ReasonableInt (gs.length : Int) →
    ReasonableJInt width →
    ReasonableJInt prec →
    AsciiGlyphs gs →
    0 ≤ width.val →
    0 ≤ prec.val →
    let spec : Spec := { conv := cs, hash := true, width := width, precision := prec }
    let fmt : Format := ⟨[[], []], [spec], 1⟩
    JuliaLean.Printf.format fmt [.str gs] ≠ .error (.julia .boundsError)

theorem PrintfAlternateStringNoBoundsErrorReasonable_weaken :
    PrintfAlternateStringNoBoundsError → PrintfAlternateStringNoBoundsErrorReasonable := by
  intro h gs width prec _ _ _ hascii hw hp
  exact h gs width prec hascii hw hp

/-- Concrete everyday witness: `Printf.@sprintf("%#.0s", "abc")`. -/
def witnessAbc : List Glyph := [⟨[97], 1⟩, ⟨[98], 1⟩, ⟨[99], 1⟩]

theorem witness_printf_hash_prec0_oob :
    let spec : Spec := { conv := cs, hash := true, width := JuliaLean.Printf.ix 0,
                         precision := JuliaLean.Printf.ix 0 }
    let fmt : Format := ⟨[[], []], [spec], 1⟩
    JuliaLean.Printf.format fmt [.str witnessAbc] = .error (.julia .boundsError) := by
  decide +kernel

theorem witness_sprintf_parse_hash_prec0_oob :
    JuliaLean.Printf.sprintf "%#.0s" [.str witnessAbc] = .error (.julia .boundsError) := by
  decide +kernel

theorem PrintfAlternateStringNoBoundsError_refuted :
    ¬ PrintfAlternateStringNoBoundsError := by
  intro h
  have hascii : AsciiGlyphs witnessAbc := by
    intro g hg
    simp only [witnessAbc, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  exact h witnessAbc (JuliaLean.Printf.ix 0) (JuliaLean.Printf.ix 0)
    hascii (by decide) (by decide) witness_printf_hash_prec0_oob

theorem PrintfAlternateStringNoBoundsErrorReasonable_refuted :
    ¬ PrintfAlternateStringNoBoundsErrorReasonable := by
  intro h
  have hascii : AsciiGlyphs witnessAbc := by
    intro g hg
    simp only [witnessAbc, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  exact h witnessAbc (JuliaLean.Printf.ix 0) (JuliaLean.Printf.ix 0)
    (by decide) (by decide) (by decide)
    hascii (by decide) (by decide) witness_printf_hash_prec0_oob

end PrintfAlternateZeroPrecisionCrash

/-! ## Bug 4 & Bug 5: `DelimitedFiles.readdlm` (`dlm_parse` + `store_cell`) -/

namespace DelimitedFilesBugs

open JuliaLean JuliaLean.Reasonable

abbrev Bytes := List UInt8

/-- UTF-8 byte length determined by a lead byte. -/
def utf8Len (b : UInt8) : Nat :=
  if b.toNat < 0x80 then 1
  else if b.toNat < 0xE0 then 2
  else if b.toNat < 0xF0 then 3
  else 4

/-- Whether a byte is a UTF-8 continuation byte (`0x80..0xBF`). -/
def isCont (b : UInt8) : Bool :=
  (b.toNat / 64) == 2

/-- Decode one UTF-8 character at 1-based byte index `idx`, returning `(codepoint, nextIdx)`.
Mirrors `iterate(s::String, idx::Int)` on valid UTF-8 strings. -/
def iterateUtf8 (s : Bytes) (idx : Nat) : Option (Nat × Nat) :=
  match s[idx - 1]? with
  | none => none
  | some b0 =>
    let n0 := b0.toNat
    if n0 < 0x80 then
      some (n0, idx + 1)
    else if n0 < 0xE0 then
      match s[idx]? with
      | some b1 => some ((n0 % 32) * 64 + (b1.toNat % 64), idx + 2)
      | none => none
    else if n0 < 0xF0 then
      match s[idx]?, s[idx + 1]? with
      | some b1, some b2 =>
        some ((n0 % 16) * 4096 + (b1.toNat % 64) * 64 + (b2.toNat % 64), idx + 3)
      | _, _ => none
    else
      match s[idx]?, s[idx + 1]?, s[idx + 2]? with
      | some b1, some b2, some b3 =>
        some ((n0 % 8) * 262144 + (b1.toNat % 64) * 4096 + (b2.toNat % 64) * 64 + (b3.toNat % 64), idx + 4)
      | _, _, _ => none

/-- `nextind(s::String, i::Int)` on valid UTF-8 byte strings (1-based indices). -/
def nextindUtf8 (s : Bytes) (i : Int) : Int :=
  if i < 1 then 1
  else
    let rec go : Nat → Nat → Int
      | 0, k => (k : Int)
      | fuel + 1, k =>
        if k > s.length then (s.length + 1 : Int)
        else match s[k - 1]? with
          | some b => if isCont b then go fuel (k + 1) else (k : Int)
          | none => (s.length + 1 : Int)
    go (s.length + 1) (i.toNat + 1)

/-- `prevind(s::String, i::Int)` on valid UTF-8 byte strings (1-based indices). -/
def previndUtf8 (s : Bytes) (i : Int) : Int :=
  if i ≤ 1 then 0
  else
    let start := min (i.toNat - 1) s.length
    let rec go : Nat → Nat → Int
      | 0, k => (k : Int)
      | fuel + 1, k =>
        if k == 0 then 0
        else match s[k - 1]? with
          | some b => if isCont b then go fuel (k - 1) else (k : Int)
          | none => 0
    go (s.length + 1) start

/-- `SubString(s, startpos, endpos)` bytes for valid UTF-8 `s`: bytes from `startpos` through
`nextind(s, endpos) - 1`, or empty when `endpos < startpos`. -/
def subStringBytes (s : Bytes) (startpos endpos : Int) : Bytes :=
  if endpos < startpos || startpos < 1 then []
  else
    let stopByte := (nextindUtf8 s endpos - 1).toNat
    let start0 := (startpos - 1).toNat
    (s.drop start0).take (stopByte - start0)

/-- Character at 1-based byte index `i`, or 0 if out of range. -/
def charAtUtf8 (s : Bytes) (i : Int) : Nat :=
  if i < 1 then 0
  else match iterateUtf8 s i.toNat with
    | some (cp, _) => cp
    | none => 0

/-- Unicode `isspace` for ASCII whitespace plus common Unicode spaces (`U+00A0`, `U+2003`, `U+3000`). -/
def isSpaceCp (cp : Nat) : Bool :=
  cp == 32 || (9 ≤ cp && cp ≤ 13) || cp == 0x85 || cp == 0xA0 || cp == 0x2003 || cp == 0x3000

/-- A cell emitted by `store_cell` for `String` target type (`T = String`). -/
structure Cell where
  row : Nat
  col : Nat
  text : Bytes
  deriving Repr, DecidableEq

/--
Julia source: stdlib/DelimitedFiles/src/DelimitedFiles.jl:357-375 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function store_cell(dlmstore::DLMStore{T}, row::Int, col::Int,
                    quoted::Bool, startpos::Int, endpos::Int) where T
    drow = row - dlmstore.hdr_offset

    ncols = dlmstore.ncols
    lastcol = dlmstore.lastcol
    lastrow = dlmstore.lastrow
    cells::Matrix{T} = dlmstore.data
    sbuff = dlmstore.sbuff

    endpos = prevind(sbuff, nextind(sbuff,endpos))
    if (endpos > 0) && ('\n' == dlmstore.eol) && ('\r' == Char(sbuff[endpos]))
        endpos = prevind(sbuff, endpos)
    end
    if quoted
        startpos += 1
        endpos = prevind(sbuff, endpos)
    end
```
Faithful model of `store_cell`'s index normalization and `SubString` slice extraction for
`T = String` without internal escaped quotes. -/
def storeCellString (sbuff : Bytes) (eolCp : Nat) (row col : Nat) (quoted : Bool)
    (startpos endpos : Int) : Cell :=
  let endpos := previndUtf8 sbuff (nextindUtf8 sbuff endpos)
  let endpos := if endpos > 0 && eolCp == 10 && charAtUtf8 sbuff endpos == 13
    then previndUtf8 sbuff endpos else endpos
  let (startpos, endpos) := if quoted
    then (startpos + 1, previndUtf8 sbuff endpos) else (startpos, endpos)
  ⟨row, col, subStringBytes sbuff startpos endpos⟩

/-- Parser state of `DelimitedFiles.dlm_parse` (`stdlib/DelimitedFiles/src/DelimitedFiles.jl:596-753`). -/
structure ParseState where
  nrows : Nat
  ncols : Nat
  col : Nat
  state : Nat
  isDlm : Bool
  expctCol : Bool
  wasCr : Bool
  colStartIdx : Int
  idx : Nat
  skipstart : Nat
  errorStr : String
  cells : List Cell
  deriving Repr, DecidableEq

/--
Julia source: stdlib/DelimitedFiles/src/DelimitedFiles.jl:596-753 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function dlm_parse(dbuff::String, eol::D, dlm::D, qchar::D, cchar::D,
                   ign_adj_dlm::Bool, allow_quote::Bool, allow_comments::Bool,
                   skipstart::Int, skipblanks::Bool, dh::DLMHandler) where D
    ncols = nrows = col = 0
    is_default_dlm = (dlm == invalid_dlm(D))
    error_str = ""
    # 0: begin field, 1: quoted field, 2: unquoted field,
    # 3: second quote (could either be end of field or escape character),
    # 4: comment, 5: skipstart
    state = (skipstart > 0) ? 5 : 0
    is_eol = is_dlm = is_cr = is_quote = is_comment = expct_col = false
    idx = 1
    try
        slen = sizeof(dbuff)
        col_start_idx = 1
        was_cr = false
        while idx <= slen
            val,idx = iterate(dbuff, idx)
            if (is_eol = (Char(val) == Char(eol)))
                is_dlm = is_comment = is_cr = is_quote = false
            elseif (is_dlm = (is_default_dlm ? isspace(Char(val)) : (Char(val) == Char(dlm))))
                is_comment = is_cr = is_quote = false
            elseif (is_quote = (Char(val) == Char(qchar)))
                is_comment = is_cr = false
            elseif (is_comment = (Char(val) == Char(cchar)))
                is_cr = false
            else
                is_cr = (Char(eol) == '\n') && (Char(val) == '\r')
            end

            if 2 == state   # unquoted field
                if is_dlm
                    state = 0
                    col += 1
                    store_cell(dh, nrows+1, col, false, col_start_idx, idx-2)
                    col_start_idx = idx
                    !ign_adj_dlm && (expct_col = true)
                elseif is_eol
                    nrows += 1
                    col += 1
                    store_cell(dh, nrows, col, false, col_start_idx, idx - (was_cr ? 3 : 2))
                    col_start_idx = idx
                    ncols = max(ncols, col)
                    col = 0
                    state = 0
                elseif (is_comment && allow_comments)
                    nrows += 1
                    col += 1
                    store_cell(dh, nrows, col, false, col_start_idx, idx - 2)
                    ncols = max(ncols, col)
                    col = 0
                    state = 4
                end
            elseif 1 == state   # quoted field
                is_quote && (state = 3)
            elseif 4 == state   # comment line
                if is_eol
                    col_start_idx = idx
                    state = 0
                end
            elseif 0 == state   # begin field
                if is_quote
                    state = (allow_quote && !was_cr) ? 1 : 2
                    expct_col = false
                elseif is_dlm
                    if !ign_adj_dlm
                        expct_col = true
                        col += 1
                        store_cell(dh, nrows+1, col, false, col_start_idx, idx-2)
                    end
                    col_start_idx = idx
                elseif is_eol
                    if (col > 0) || !skipblanks
                        nrows += 1
                        if expct_col
                            col += 1
                            store_cell(dh, nrows, col, false, col_start_idx, idx - (was_cr ? 3 : 2))
                        end
                        ncols = max(ncols, col)
                        col = 0
                    end
                    col_start_idx = idx
                    expct_col = false
                elseif is_comment && allow_comments
                    if col > 0
                        nrows += 1
                        if expct_col
                            col += 1
                            store_cell(dh, nrows, col, false, col_start_idx, idx - 2)
                        end
                        ncols = max(ncols, col)
                        col = 0
                    end
                    expct_col = false
                    state = 4
                elseif !is_cr
                    state = 2
                    expct_col = false
                end
            elseif 3 == state   # second quote
                if is_quote && !was_cr
                    state = 1
                elseif is_dlm && !was_cr
                    state = 0
                    col += 1
                    store_cell(dh, nrows+1, col, true, col_start_idx, idx-2)
                    col_start_idx = idx
                    !ign_adj_dlm && (expct_col = true)
                elseif is_eol
                    nrows += 1
                    col += 1
                    store_cell(dh, nrows, col, true, col_start_idx, idx - (was_cr ? 3 : 2))
                    col_start_idx = idx
                    ncols = max(ncols, col)
                    col = 0
                    state = 0
                elseif is_comment && allow_comments && !was_cr
                    nrows += 1
                    col += 1
                    store_cell(dh, nrows, col, true, col_start_idx, idx - 2)
                    ncols = max(ncols, col)
                    col = 0
                    state = 4
                elseif (is_cr && was_cr) || !is_cr
                    error_str = escape_string("unexpected character '$(Char(val))' after quoted field at row $(nrows+1) column $(col+1)")
                    break
                end
            elseif 5 == state # skip start
                if is_eol
                    col_start_idx = idx
                    skipstart -= 1
                    (0 == skipstart) && (state = 0)
                end
            end
            was_cr = is_cr
        end

        if isempty(error_str)
            if 1 == state       # quoted field
                error_str = "truncated column at row $(nrows+1) column $(col+1)"
            elseif (2 == state) || (3 == state) || ((0 == state) && is_dlm)   # unquoted field, second quote, or begin field with last character as delimiter
                col += 1
                nrows += 1
                store_cell(dh, nrows, col, (3 == state), col_start_idx, idx-1)
                ncols = max(ncols, col)
            end
        end
    ...
    return (nrows, ncols)
end
```
Faithful model of `dlm_parse` coupled with `store_cell` for `String` cells (`dlm = none` models
`is_default_dlm = true`, `ign_adj_dlm = true`; `dlm = some cp` models explicit delimiter `cp`). -/
def dlmParseLoop (dbuff : Bytes) (eolCp : Nat) (dlmCp : Option Nat) (qcharCp ccharCp : Nat)
    (allowQuote allowComments skipblanks : Bool) : Nat → ParseState → ParseState
  | 0, st => st
  | fuel + 1, st =>
    if st.idx > dbuff.length || !st.errorStr.isEmpty then st
    else
      match iterateUtf8 dbuff st.idx with
      | none => st
      | some (val, nextIdx) =>
        let isDefault := dlmCp.isNone
        let ignAdj := isDefault
        let isEol := val == eolCp
        let isDlm := if isEol then false else
          match dlmCp with
          | none => isSpaceCp val
          | some d => val == d
        let isQuote := if isEol || isDlm then false else val == qcharCp
        let isComment := if isEol || isDlm || isQuote then false else val == ccharCp
        let isCr := if isEol || isDlm || isQuote || isComment then false else (eolCp == 10 && val == 13)
        let emit (row col : Nat) (quoted : Bool) (endpos : Int) (cells : List Cell) : List Cell :=
          cells ++ [storeCellString dbuff eolCp row col quoted st.colStartIdx endpos]
        let st' : ParseState :=
          if st.state == 2 then
            if isDlm then
              let col' := st.col + 1
              { st with
                state := 0, col := col',
                cells := emit (st.nrows + 1) col' false ((nextIdx : Int) - 2) st.cells,
                colStartIdx := (nextIdx : Int),
                expctCol := if !ignAdj then true else st.expctCol,
                isDlm := isDlm, wasCr := isCr, idx := nextIdx }
            else if isEol then
              let nrows' := st.nrows + 1
              let col' := st.col + 1
              { st with
                nrows := nrows', col := 0, ncols := max st.ncols col', state := 0,
                cells := emit nrows' col' false ((nextIdx : Int) - (if st.wasCr then 3 else 2)) st.cells,
                colStartIdx := (nextIdx : Int),
                isDlm := isDlm, wasCr := isCr, idx := nextIdx }
            else if isComment && allowComments then
              let nrows' := st.nrows + 1
              let col' := st.col + 1
              { st with
                nrows := nrows', col := 0, ncols := max st.ncols col', state := 4,
                cells := emit nrows' col' false ((nextIdx : Int) - 2) st.cells,
                isDlm := isDlm, wasCr := isCr, idx := nextIdx }
            else
              { st with isDlm := isDlm, wasCr := isCr, idx := nextIdx }
          else if st.state == 1 then
            { st with state := if isQuote then 3 else 1, isDlm := isDlm, wasCr := isCr, idx := nextIdx }
          else if st.state == 4 then
            if isEol then
              { st with colStartIdx := (nextIdx : Int), state := 0, isDlm := isDlm, wasCr := isCr, idx := nextIdx }
            else
              { st with isDlm := isDlm, wasCr := isCr, idx := nextIdx }
          else if st.state == 0 then
            if isQuote then
              { st with state := if allowQuote && !st.wasCr then 1 else 2, expctCol := false,
                        isDlm := isDlm, wasCr := isCr, idx := nextIdx }
            else if isDlm then
              if !ignAdj then
                let col' := st.col + 1
                { st with expctCol := true, col := col',
                          cells := emit (st.nrows + 1) col' false ((nextIdx : Int) - 2) st.cells,
                          colStartIdx := (nextIdx : Int),
                          isDlm := isDlm, wasCr := isCr, idx := nextIdx }
              else
                { st with colStartIdx := (nextIdx : Int), isDlm := isDlm, wasCr := isCr, idx := nextIdx }
            else if isEol then
              if st.col > 0 || !skipblanks then
                let nrows' := st.nrows + 1
                let (col', cells') :=
                  if st.expctCol then
                    (st.col + 1, emit nrows' (st.col + 1) false ((nextIdx : Int) - (if st.wasCr then 3 else 2)) st.cells)
                  else (st.col, st.cells)
                { st with nrows := nrows', ncols := max st.ncols col', col := 0,
                          cells := cells', colStartIdx := (nextIdx : Int), expctCol := false,
                          isDlm := isDlm, wasCr := isCr, idx := nextIdx }
              else
                { st with colStartIdx := (nextIdx : Int), expctCol := false,
                          isDlm := isDlm, wasCr := isCr, idx := nextIdx }
            else if isComment && allowComments then
              if st.col > 0 then
                let nrows' := st.nrows + 1
                let (col', cells') :=
                  if st.expctCol then
                    (st.col + 1, emit nrows' (st.col + 1) false ((nextIdx : Int) - 2) st.cells)
                  else (st.col, st.cells)
                { st with nrows := nrows', ncols := max st.ncols col', col := 0,
                          cells := cells', expctCol := false, state := 4,
                          isDlm := isDlm, wasCr := isCr, idx := nextIdx }
              else
                { st with expctCol := false, state := 4, isDlm := isDlm, wasCr := isCr, idx := nextIdx }
            else if !isCr then
              { st with state := 2, expctCol := false, isDlm := isDlm, wasCr := isCr, idx := nextIdx }
            else
              { st with isDlm := isDlm, wasCr := isCr, idx := nextIdx }
          else if st.state == 3 then
            if isQuote && !st.wasCr then
              { st with state := 1, isDlm := isDlm, wasCr := isCr, idx := nextIdx }
            else if isDlm && !st.wasCr then
              let col' := st.col + 1
              { st with state := 0, col := col',
                        cells := emit (st.nrows + 1) col' true ((nextIdx : Int) - 2) st.cells,
                        colStartIdx := (nextIdx : Int),
                        expctCol := if !ignAdj then true else st.expctCol,
                        isDlm := isDlm, wasCr := isCr, idx := nextIdx }
            else if isEol then
              let nrows' := st.nrows + 1
              let col' := st.col + 1
              { st with nrows := nrows', col := 0, ncols := max st.ncols col', state := 0,
                        cells := emit nrows' col' true ((nextIdx : Int) - (if st.wasCr then 3 else 2)) st.cells,
                        colStartIdx := (nextIdx : Int),
                        isDlm := isDlm, wasCr := isCr, idx := nextIdx }
            else if isComment && allowComments && !st.wasCr then
              let nrows' := st.nrows + 1
              let col' := st.col + 1
              { st with nrows := nrows', col := 0, ncols := max st.ncols col', state := 4,
                        cells := emit nrows' col' true ((nextIdx : Int) - 2) st.cells,
                        isDlm := isDlm, wasCr := isCr, idx := nextIdx }
            else if (isCr && st.wasCr) || !isCr then
              { st with errorStr := "unexpected character after quoted field",
                        isDlm := isDlm, wasCr := isCr, idx := nextIdx }
            else
              { st with isDlm := isDlm, wasCr := isCr, idx := nextIdx }
          else if st.state == 5 then
            if isEol then
              let sk' := st.skipstart - 1
              { st with colStartIdx := (nextIdx : Int), skipstart := sk',
                        state := if sk' == 0 then 0 else 5,
                        isDlm := isDlm, wasCr := isCr, idx := nextIdx }
            else
              { st with isDlm := isDlm, wasCr := isCr, idx := nextIdx }
          else
            { st with isDlm := isDlm, wasCr := isCr, idx := nextIdx }
        dlmParseLoop dbuff eolCp dlmCp qcharCp ccharCp allowQuote allowComments skipblanks fuel st'

def dlmParseString (dbuff : Bytes) (eolCp : Nat := 10) (dlmCp : Option Nat := none)
    (allowQuote : Bool := true) (allowComments : Bool := false) (ccharCp : Nat := 35)
    (skipstart : Nat := 0) (skipblanks : Bool := true) :
    Except String ((Nat × Nat) × List Cell) :=
  let init : ParseState := {
    nrows := 0, ncols := 0, col := 0,
    state := if skipstart > 0 then 5 else 0,
    isDlm := false, expctCol := false, wasCr := false,
    colStartIdx := 1, idx := 1, skipstart := skipstart,
    errorStr := "", cells := []
  }
  let fin := dlmParseLoop dbuff eolCp dlmCp 34 ccharCp allowQuote allowComments skipblanks
    (dbuff.length + 1) init
  let fin :=
    if fin.errorStr.isEmpty then
      if fin.state == 1 then
        { fin with errorStr := "truncated column" }
      else if fin.state == 2 || fin.state == 3 || (fin.state == 0 && fin.isDlm) then
        let col' := fin.col + 1
        let nrows' := fin.nrows + 1
        let cell := storeCellString dbuff eolCp nrows' col' (fin.state == 3)
          fin.colStartIdx ((fin.idx : Int) - 1)
        { fin with col := col', nrows := nrows', ncols := max fin.ncols col',
                   cells := fin.cells ++ [cell] }
      else fin
    else fin
  if !fin.errorStr.isEmpty then .error fin.errorStr
  else .ok ((fin.nrows, fin.ncols), fin.cells)

/-- Encode a valid Unicode scalar value into UTF-8 bytes. -/
def encodeUtf8 (cp : Nat) : Bytes :=
  if cp < 0x80 then [UInt8.ofNat cp]
  else if cp < 0x800 then
    [UInt8.ofNat (0xC0 + cp / 64), UInt8.ofNat (0x80 + cp % 64)]
  else if cp < 0x10000 then
    [UInt8.ofNat (0xE0 + cp / 4096), UInt8.ofNat (0x80 + (cp / 64) % 64),
     UInt8.ofNat (0x80 + cp % 64)]
  else
    [UInt8.ofNat (0xF0 + cp / 262144), UInt8.ofNat (0x80 + (cp / 4096) % 64),
     UInt8.ofNat (0x80 + (cp / 64) % 64), UInt8.ofNat (0x80 + cp % 64)]

/-- Simple ASCII alphanumeric word (no delimiter, quote, CR, or LF). -/
def IsSimpleWord (s : Bytes) : Prop :=
  s ≠ [] ∧ ∀ b ∈ s, (48 ≤ b.toNat ∧ b.toNat ≤ 57) ∨ (65 ≤ b.toNat ∧ b.toNat ≤ 90) ∨ (97 ≤ b.toNat ∧ b.toNat ≤ 122)

/-- Contract for Bug 4 (`stdlib/DelimitedFiles/src/DelimitedFiles.jl:10-40,596-753`):
Reading a single two-column row `a ++ dlm ++ b ++ "\n"` with any valid non-newline, non-quote,
non-CR `Char` delimiter `dlm` must recover the two cells `[a, b]` verbatim, without leaving
the delimiter attached to the first cell. -/
def ReaddlmTwoCellRoundtrip : Prop :=
  ∀ (a b : Bytes) (dlmCp : Nat),
    IsSimpleWord a → IsSimpleWord b →
    1 ≤ dlmCp → dlmCp < 0xD800 →
    dlmCp ≠ 10 → dlmCp ≠ 13 → dlmCp ≠ 34 →
    ¬ (48 ≤ dlmCp ∧ dlmCp ≤ 57) →
    ¬ (65 ≤ dlmCp ∧ dlmCp ≤ 90) →
    ¬ (97 ≤ dlmCp ∧ dlmCp ≤ 122) →
    dlmParseString (a ++ encodeUtf8 dlmCp ++ b ++ [10]) 10 (some dlmCp) =
      .ok ((1, 2), [⟨1, 1, a⟩, ⟨1, 2, b⟩])

/-- Reasonable-input tier for Bug 4: cell lengths, byte values, and delimiter code point
satisfy `ReasonableInt`. -/
def ReaddlmTwoCellRoundtripReasonable : Prop :=
  ∀ (a b : Bytes) (dlmCp : Nat),
    ReasonableInt (a.length : Int) →
    ReasonableInt (b.length : Int) →
    ReasonableInt (dlmCp : Int) →
    IsSimpleWord a → IsSimpleWord b →
    1 ≤ dlmCp → dlmCp < 0xD800 →
    dlmCp ≠ 10 → dlmCp ≠ 13 → dlmCp ≠ 34 →
    ¬ (48 ≤ dlmCp ∧ dlmCp ≤ 57) →
    ¬ (65 ≤ dlmCp ∧ dlmCp ≤ 90) →
    ¬ (97 ≤ dlmCp ∧ dlmCp ≤ 122) →
    dlmParseString (a ++ encodeUtf8 dlmCp ++ b ++ [10]) 10 (some dlmCp) =
      .ok ((1, 2), [⟨1, 1, a⟩, ⟨1, 2, b⟩])

theorem ReaddlmTwoCellRoundtripReasonable_weaken :
    ReaddlmTwoCellRoundtrip → ReaddlmTwoCellRoundtripReasonable := by
  intro h a b dlmCp _ _ _ ha hb h1 h2 h3 h4 h5 h6 h7 h8
  exact h a b dlmCp ha hb h1 h2 h3 h4 h5 h6 h7 h8

/-- Everyday counterexample: `"a§b\n"` with delimiter `'§'` (`U+00A7`, UTF-8 `[0xC2, 0xA7]`). -/
def wordA : Bytes := [97]
def wordB : Bytes := [98]
def sectionCp : Nat := 0x00A7

theorem witness_readdlm_section_corrupts :
    dlmParseString (wordA ++ encodeUtf8 sectionCp ++ wordB ++ [10]) 10 (some sectionCp) =
      .ok ((1, 2), [⟨1, 1, [97, 0xC2, 0xA7]⟩, ⟨1, 2, [98]⟩]) := by
  decide +kernel

theorem ReaddlmTwoCellRoundtrip_refuted : ¬ ReaddlmTwoCellRoundtrip := by
  intro h
  have ha : IsSimpleWord wordA := by
    refine ⟨by decide, ?_⟩
    intro b hb; simp only [wordA, List.mem_singleton] at hb; subst b; decide
  have hb : IsSimpleWord wordB := by
    refine ⟨by decide, ?_⟩
    intro b hb; simp only [wordB, List.mem_singleton] at hb; subst b; decide
  have bad := h wordA wordB sectionCp ha hb
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rw [witness_readdlm_section_corrupts] at bad
  cases bad

theorem ReaddlmTwoCellRoundtripReasonable_refuted : ¬ ReaddlmTwoCellRoundtripReasonable := by
  intro h
  have ha : IsSimpleWord wordA := by
    refine ⟨by decide, ?_⟩
    intro b hb; simp only [wordA, List.mem_singleton] at hb; subst b; decide
  have hb : IsSimpleWord wordB := by
    refine ⟨by decide, ?_⟩
    intro b hb; simp only [wordB, List.mem_singleton] at hb; subst b; decide
  have bad := h wordA wordB sectionCp (by decide) (by decide) (by decide) ha hb
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rw [witness_readdlm_section_corrupts] at bad
  cases bad

/-! ### Bug 5: Default whitespace-delimited `readdlm` adds a phantom empty column on trailing whitespace at EOF -/

/-- Contract (`stdlib/DelimitedFiles/src/DelimitedFiles.jl:10-40,668-675,736-740`):
With default whitespace delimiter (`ign_adj_dlm = true`), trailing whitespace before EOF
without a final newline must produce the same cells and column count as the same line
terminated by `\n` (trailing whitespace must not invent an extra empty column). -/
def ReaddlmDefaultTrailingSpaceEof : Prop :=
  ∀ (a b : Bytes),
    IsSimpleWord a → IsSimpleWord b →
    dlmParseString (a ++ [32] ++ b ++ [32]) 10 none =
      dlmParseString (a ++ [32] ++ b ++ [32, 10]) 10 none

/-- Reasonable-input tier for Bug 5: both cell byte lengths satisfy `ReasonableInt`. -/
def ReaddlmDefaultTrailingSpaceEofReasonable : Prop :=
  ∀ (a b : Bytes),
    ReasonableInt (a.length : Int) →
    ReasonableInt (b.length : Int) →
    IsSimpleWord a → IsSimpleWord b →
    dlmParseString (a ++ [32] ++ b ++ [32]) 10 none =
      dlmParseString (a ++ [32] ++ b ++ [32, 10]) 10 none

theorem ReaddlmDefaultTrailingSpaceEofReasonable_weaken :
    ReaddlmDefaultTrailingSpaceEof → ReaddlmDefaultTrailingSpaceEofReasonable := by
  intro h a b _ _ ha hb
  exact h a b ha hb

/-- Everyday counterexample: `"1 2 "` (no newline) vs `"1 2 \n"`. -/
def word1 : Bytes := [49]
def word2 : Bytes := [50]

theorem witness_readdlm_trailing_space_nl :
    dlmParseString (word1 ++ [32] ++ word2 ++ [32, 10]) 10 none =
      .ok ((1, 2), [⟨1, 1, [49]⟩, ⟨1, 2, [50]⟩]) := by
  decide +kernel

theorem witness_readdlm_trailing_space_eof :
    dlmParseString (word1 ++ [32] ++ word2 ++ [32]) 10 none =
      .ok ((1, 3), [⟨1, 1, [49]⟩, ⟨1, 2, [50]⟩, ⟨1, 3, []⟩]) := by
  decide +kernel

theorem ReaddlmDefaultTrailingSpaceEof_refuted : ¬ ReaddlmDefaultTrailingSpaceEof := by
  intro h
  have h1 : IsSimpleWord word1 := by
    refine ⟨by decide, ?_⟩
    intro b hb; simp only [word1, List.mem_singleton] at hb; subst b; decide
  have h2 : IsSimpleWord word2 := by
    refine ⟨by decide, ?_⟩
    intro b hb; simp only [word2, List.mem_singleton] at hb; subst b; decide
  have bad := h word1 word2 h1 h2
  rw [witness_readdlm_trailing_space_eof, witness_readdlm_trailing_space_nl] at bad
  cases bad

theorem ReaddlmDefaultTrailingSpaceEofReasonable_refuted :
    ¬ ReaddlmDefaultTrailingSpaceEofReasonable := by
  intro h
  have h1 : IsSimpleWord word1 := by
    refine ⟨by decide, ?_⟩
    intro b hb; simp only [word1, List.mem_singleton] at hb; subst b; decide
  have h2 : IsSimpleWord word2 := by
    refine ⟨by decide, ?_⟩
    intro b hb; simp only [word2, List.mem_singleton] at hb; subst b; decide
  have bad := h word1 word2 (by decide) (by decide) h1 h2
  rw [witness_readdlm_trailing_space_eof, witness_readdlm_trailing_space_nl] at bad
  cases bad

end DelimitedFilesBugs

/-! ## Bug 6: `replace(::AnnotatedString, pat => f)` drops annotations returned by `f` -/

namespace AnnotatedReplaceFunctionDropsAnnotations

open JuliaLean JuliaLean.Reasonable

abbrev Bytes := List UInt8

/-- A region annotation `(region = first:last, label, value)` on an `AnnotatedString`. -/
structure RegionAnnot where
  first : Int
  last : Int
  label : String
  value : String
  deriving Repr, DecidableEq

/-- An `AnnotatedString{String}`: underlying UTF-8 bytes and its `RegionAnnotation` list. -/
structure AnnotStr where
  bytes : Bytes
  annots : List RegionAnnot
  deriving Repr, DecidableEq

/-- A replacement value passed to `replace(::AnnotatedString, pat => repl)`:
either a direct `AnnotatedString` or a `Function` returning an `AnnotatedString`. -/
inductive AnnotRepl where
  | constStr (val : AnnotStr)
  | fnStr (f : Bytes → AnnotStr)

/-- Find the first 1-based byte index of nonempty `pat` in `s` starting at 1-based index `start`. -/
def findSubBytes (s pat : Bytes) (start : Nat) : Option (Nat × Nat) :=
  if pat.isEmpty then none
  else
    let rec go : Nat → Nat → Option (Nat × Nat)
      | 0, _ => none
      | fuel + 1, pos =>
        if pos + pat.length - 1 > s.length then none
        else if (s.drop (pos - 1)).take pat.length == pat then
          some (pos, pos + pat.length - 1)
        else
          go fuel (pos + 1)
    go (s.length + 1) start

/--
Julia source: base/strings/util.jl:1011-1024 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
_replace(io, repl::Union{<:AbstractString, <:AbstractChar}, str, r, pattern) =
    write(io, repl)
...
_replace(io, repl::Function, str, r, pattern) =
    _replace(io, repl(SubString(str, first(r), last(r))), str, r, pattern)
```
Julia source: base/strings/annotated_io.jl:240-338 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function replace(out::AnnotatedIOBuffer, str::AnnotatedString, pat_f::Pair...; count = typemax(Int))
    ...
    while nrep <= count
        repspans, ridx, xspan, newbytes, bytepos = @inline _replace_once(
            out.io, str.string, bytestart, e1, patterns, replacers, repspans, count, nrep, bytepos)
        first(xspan) >= e1 && break
        nrep += 1
        ...
        drift = last(replacements).offset
        thisrep = (region = xspan, offset = drift + newbytes - length(xspan))
        destoff = first(xspan) - 1 + drift
        push!(replacements, thisrep)
        replacement = replacers[ridx]
        _isannotated(replacement) || continue
        annots = annotations(replacement)
        ...
        _insert_annotations!(newannots, annots′, destoff)
    end
    ...
    append!(out.annotations, newannots)
    out
end
```
Faithful model of single-pattern `replace(str::AnnotatedString, pat => repl)` on ASCII strings
for a single non-empty pattern `pat`: `_replace_once` writes the replacement bytes to the raw
`out.io`, and lines 267-276 only copy annotations when `_isannotated(replacers[ridx])` holds
on the replacer object itself (which is `true` for `.constStr` and `false` for `.fnStr`). -/
def replaceAnnotatedSingle (str : AnnotStr) (pat : Bytes) (repl : AnnotRepl) : AnnotStr :=
  let rec loop : Nat → Nat → Int → Bytes → List (Nat × Nat × Int) → List RegionAnnot →
      (Bytes × List (Nat × Nat × Int) × List RegionAnnot)
    | 0, bytepos, _, outBytes, reps, newAnns =>
      (outBytes ++ str.bytes.drop (bytepos - 1), reps, newAnns)
    | fuel + 1, bytepos, drift, outBytes, reps, newAnns =>
      match findSubBytes str.bytes pat bytepos with
      | none =>
        (outBytes ++ str.bytes.drop (bytepos - 1), reps, newAnns)
      | some (j, k) =>
        let preserved := (str.bytes.drop (bytepos - 1)).take (j - bytepos)
        let matched := (str.bytes.drop (j - 1)).take (k - j + 1)
        let writtenBytes : Bytes :=
          match repl with
          | .constStr a => a.bytes
          | .fnStr f => (f matched).bytes
        let newbytes : Int := writtenBytes.length
        let spanlen : Int := (k - j + 1 : Nat)
        let destoff : Int := (j - 1 : Int) + drift
        let drift' : Int := drift + newbytes - spanlen
        -- base/strings/annotated_io.jl:267-276: `_isannotated(replacers[ridx]) || continue`
        let newAnns' : List RegionAnnot :=
          match repl with
          | .constStr a =>
            newAnns ++ a.annots.map (fun ann =>
              { ann with first := ann.first + destoff, last := ann.last + destoff })
          | .fnStr _ => newAnns
        loop fuel (k + 1) drift' (outBytes ++ preserved ++ writtenBytes)
          (reps ++ [(j, k, drift')]) newAnns'
  let (outBytes, reps, newAnns) := loop (str.bytes.length + 1) 1 0 [] [] []
  -- Original annotations strictly after all replacements are shifted; those contained inside
  -- a replacement are dropped (base/strings/annotated_io.jl:288-322).
  let keptOrig := str.annots.filterMap fun ann =>
    if reps.any (fun (j, k, _) => (j : Int) ≤ ann.first && ann.last ≤ (k : Int)) then
      none
    else
      let priorOffset := (reps.filter (fun (j, _, _) => (j : Int) ≤ ann.first)).getLast?.map (·.2.2) |>.getD 0
      some { ann with first := ann.first + priorOffset, last := ann.last + priorOffset }
  ⟨outBytes, keptOrig ++ newAnns⟩

/-- Public-API contract (`base/strings/util.jl:1136-1143`, `base/strings/annotated_io.jl:240-338`):
Replacing `pat` in an `AnnotatedString` with a constant function `_ -> repl` returning an
`AnnotatedString` must produce the same result (including annotations) as replacing with `repl`
directly. -/
def ReplaceConstFnPreservesAnnotations : Prop :=
  ∀ (str repl : AnnotStr) (pat : Bytes),
    pat ≠ [] →
    replaceAnnotatedSingle str pat (.fnStr (fun _ => repl)) =
      replaceAnnotatedSingle str pat (.constStr repl)

/-- Reasonable-input tier: string lengths, pattern length, and annotation counts/bounds
satisfy `ReasonableInt`. -/
def ReplaceConstFnPreservesAnnotationsReasonable : Prop :=
  ∀ (str repl : AnnotStr) (pat : Bytes),
    ReasonableInt (str.bytes.length : Int) →
    ReasonableInt (repl.bytes.length : Int) →
    ReasonableInt (pat.length : Int) →
    ReasonableInt (str.annots.length : Int) →
    ReasonableInt (repl.annots.length : Int) →
    pat ≠ [] →
    replaceAnnotatedSingle str pat (.fnStr (fun _ => repl)) =
      replaceAnnotatedSingle str pat (.constStr repl)

theorem ReplaceConstFnPreservesAnnotationsReasonable_weaken :
    ReplaceConstFnPreservesAnnotations → ReplaceConstFnPreservesAnnotationsReasonable := by
  intro h str repl pat _ _ _ _ _ hpat
  exact h str repl pat hpat

/-- Everyday witness: `replace(AnnotatedString("hello world", [(1:5,:face,:bold)]), "hello" => _ -> AnnotatedString("HI", [(1:2,:face,:red)]))`. -/
def witnessHelloWorld : AnnotStr :=
  ⟨[104, 101, 108, 108, 111, 32, 119, 111, 114, 108, 100], [⟨1, 5, "face", "bold"⟩]⟩
def witnessHI : AnnotStr :=
  ⟨[72, 73], [⟨1, 2, "face", "red"⟩]⟩
def witnessPatHello : Bytes := [104, 101, 108, 108, 111]
def witnessHIWorldBytes : Bytes := [72, 73, 32, 119, 111, 114, 108, 100]

theorem witness_const_preserves :
    replaceAnnotatedSingle witnessHelloWorld witnessPatHello (.constStr witnessHI) =
      ⟨witnessHIWorldBytes, [⟨1, 2, "face", "red"⟩]⟩ := by
  decide +kernel

theorem witness_fn_drops :
    replaceAnnotatedSingle witnessHelloWorld witnessPatHello (.fnStr (fun _ => witnessHI)) =
      ⟨witnessHIWorldBytes, []⟩ := by
  decide +kernel

theorem ReplaceConstFnPreservesAnnotations_refuted :
    ¬ ReplaceConstFnPreservesAnnotations := by
  intro h
  have bad := h witnessHelloWorld witnessHI witnessPatHello (by decide)
  rw [witness_fn_drops, witness_const_preserves] at bad
  cases bad

theorem ReplaceConstFnPreservesAnnotationsReasonable_refuted :
    ¬ ReplaceConstFnPreservesAnnotationsReasonable := by
  intro h
  have bad := h witnessHelloWorld witnessHI witnessPatHello
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [witness_fn_drops, witness_const_preserves] at bad
  cases bad

end AnnotatedReplaceFunctionDropsAnnotations

end JuliaLean.Proofs.Bugs.StringsAndParsing
