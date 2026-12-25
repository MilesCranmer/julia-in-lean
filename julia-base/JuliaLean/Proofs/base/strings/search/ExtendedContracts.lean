import JuliaLean.base.strings.search
import JuliaLean.Registry.Types
import JuliaLean.Reasonable

namespace JuliaLean.Strings.SearchExtendedContracts

open JuliaLean JuliaLean.Registry JuliaLean.Reasonable
open JuliaLean.base.strings.search (DenseOps NativeError FwCharPosIter RvCharPosIter
  iteratorSize iteratorEltype memchrUInt8Checked memchrInt8Checked memrchrUInt8Checked memrchrInt8Checked
  cMemchr cMemrchr
  nthStringByte searchRange liftE MatchRange)
open JuliaLean.StringsCovA.SearchRebuilt (GenericCandidate searchindexGeneric rsearchindexGeneric)

/-- The iterator trait does not promise a length for either direction. -/
def SizeUnknown : Prop := ∀ S : Type,
  iteratorSize (FwCharPosIter S) = .sizeUnknown ∧ iteratorSize (RvCharPosIter S) = .sizeUnknown
abbrev SizeUnknownR : Prop := SizeUnknown
theorem sizeUnknown_proven : SizeUnknown := fun _ => ⟨rfl, rfl⟩
theorem sizeUnknown_weaken (h : SizeUnknown) : SizeUnknownR := h
theorem sizeUnknown_reasonable : SizeUnknownR := sizeUnknown_weaken sizeUnknown_proven

def PositionType : Prop := ∀ S : Type,
  iteratorEltype (FwCharPosIter S) = JInt64 ∧ iteratorEltype (RvCharPosIter S) = JInt64
abbrev PositionTypeR : Prop := PositionType
theorem positionType_proven : PositionType := fun _ => ⟨rfl, rfl⟩
theorem positionType_weaken (h : PositionType) : PositionTypeR := h
theorem positionType_reasonable : PositionTypeR := positionType_weaken positionType_proven

private def data : List UInt8 := [0xff, 0x02, 0xff, 0x02]
private def ptr := JInt.wrap .u64 100
private def dense (value : B → Int) (zero : B) (fromByte : UInt8 → B) : DenseOps Unit B NativeError where
  firstindex _ := ix 5
  lastindex _ := ix 8
  length _ := ix 4
  getindex _ n := match data[(n.val - 5).toNat]? with
    | some b => .ok (fromByte b)
    | none => .error (JuliaLean.base.strings.search.boundsErrorN)
  value := value
  zero := zero
  boundsError _ _ := JuliaLean.base.strings.search.boundsErrorN
  pointer _ := ptr
  memchrCall _ := cMemchr ptr data
  memrchrCall _ := cMemrchr ptr data

private def unsigned := dense (fun (b : UInt8) => Int.ofNat b.toNat) 0 id
private def signed := dense (fun (b : JInt .i8) => b.val) (JInt.wrap .i8 0)
  (fun b => JInt.wrap .i8 b.toNat)
private def minusOne := JInt.wrap .i8 (-1)
private def countError : NativeError := .string (.jl (.inexactError IntTy.u64.name))

def ScanForwardUInt8 : Prop :=
  memchrUInt8Checked unsigned () 0xff (ix 5) = .ok (some (ix 5)) ∧
  memchrUInt8Checked unsigned () 0xff (ix 6) = .ok (some (ix 7)) ∧
  memchrUInt8Checked unsigned () 0xff (ix 8) = .ok none ∧
  memchrUInt8Checked unsigned () 0xff (ix 10) = .error countError
abbrev ScanForwardUInt8R : Prop := ScanForwardUInt8
theorem scanForwardUInt8_proven : ScanForwardUInt8 := ⟨rfl, rfl, rfl, rfl⟩
theorem scanForwardUInt8_weaken (h : ScanForwardUInt8) : ScanForwardUInt8R := h
theorem scanForwardUInt8_reasonable : ScanForwardUInt8R := scanForwardUInt8_weaken scanForwardUInt8_proven

def ScanForwardInt8 : Prop :=
  memchrInt8Checked signed () minusOne (ix 5) = .ok (some (ix 5)) ∧
  memchrInt8Checked signed () minusOne (ix 6) = .ok (some (ix 7)) ∧
  memchrInt8Checked signed () minusOne (ix 8) = .ok none ∧
  memchrInt8Checked signed () minusOne (ix 10) = .error countError
abbrev ScanForwardInt8R : Prop := ScanForwardInt8
theorem scanForwardInt8_proven : ScanForwardInt8 := ⟨rfl, rfl, rfl, rfl⟩
theorem scanForwardInt8_weaken (h : ScanForwardInt8) : ScanForwardInt8R := h
theorem scanForwardInt8_reasonable : ScanForwardInt8R := scanForwardInt8_weaken scanForwardInt8_proven

def ScanReverseUInt8 : Prop :=
  memrchrUInt8Checked unsigned () 0xff (ix 8) = .ok (some (ix 7)) ∧
  memrchrUInt8Checked unsigned () 0xff (ix 6) = .ok (some (ix 5)) ∧
  memrchrUInt8Checked unsigned () 0x02 (ix 5) = .ok none ∧
  memrchrUInt8Checked unsigned () 0x02 (ix 3) = .error countError
abbrev ScanReverseUInt8R : Prop := ScanReverseUInt8
theorem scanReverseUInt8_proven : ScanReverseUInt8 := ⟨rfl, rfl, rfl, rfl⟩
theorem scanReverseUInt8_weaken (h : ScanReverseUInt8) : ScanReverseUInt8R := h
theorem scanReverseUInt8_reasonable : ScanReverseUInt8R := scanReverseUInt8_weaken scanReverseUInt8_proven

def ScanReverseInt8 : Prop :=
  memrchrInt8Checked signed () minusOne (ix 8) = .ok (some (ix 7)) ∧
  memrchrInt8Checked signed () minusOne (ix 6) = .ok (some (ix 5)) ∧
  memrchrInt8Checked signed () (JInt.wrap .i8 2) (ix 5) = .ok none ∧
  memrchrInt8Checked signed () minusOne (ix 3) = .error countError
abbrev ScanReverseInt8R : Prop := ScanReverseInt8
theorem scanReverseInt8_proven : ScanReverseInt8 := ⟨rfl, rfl, rfl, rfl⟩
theorem scanReverseInt8_weaken (h : ScanReverseInt8) : ScanReverseInt8R := h
theorem scanReverseInt8_reasonable : ScanReverseInt8R := scanReverseInt8_weaken scanReverseInt8_proven

private def nth (s : JStr) (idx : JInt64) : Prop :=
  (¬ (1 ≤ idx.val ∧ idx.val ≤ (ncodeunits s).val) →
    nthStringByte codeunit s idx = .error boundsErr) ∧
  (1 ≤ idx.val ∧ idx.val ≤ (ncodeunits s).val →
    nthStringByte codeunit s idx = .ok (s.bytes.getD (idx.val.toNat - 1) 0))
def NthByte : Prop := ∀ s idx, nth s idx
def NthByteR : Prop := ∀ s idx, ReasonableInt (s.bytes.length : Int) → ReasonableJInt idx → nth s idx
theorem nthByte_proven : NthByte := by
  intro s idx
  constructor <;> intro h <;> simp [nthStringByte, codeunit, h, cu]
theorem nthByte_weaken (h : NthByte) : NthByteR := fun s i _ _ => h s i
theorem nthByte_reasonable : NthByteR := nthByte_weaken nthByte_proven

private def ForwardCases (start : JInt64) : Prop :=
  (ix 1 ≤ start → start ≤ ix 5 → searchindexGeneric (ix 1) (ix 5) start true [] = .ok start) ∧
  searchindexGeneric (ix 1) (ix 5) (ix 2) false [⟨ix 2, false⟩, ⟨ix 3, true⟩, ⟨ix 4, true⟩] =
    .ok (ix 3) ∧
  searchindexGeneric (ix 1) (ix 5) (ix 2) false [⟨ix 2, false⟩] = .ok (ix 0)
def Forward : Prop := ∀ start, ForwardCases start
def ForwardR : Prop := ∀ start, ReasonableJInt start → ForwardCases start
theorem forward_proven : Forward := by
  intro start
  refine ⟨?_, rfl, rfl⟩
  intro h₁ h₂
  simp [searchindexGeneric, h₁, h₂]
theorem forward_weaken (h : Forward) : ForwardR := fun s _ => h s
theorem forward_reasonable : ForwardR := forward_weaken forward_proven

private def ReverseCases (start : JInt64) : Prop :=
  (ix 1 ≤ start → start ≤ ix 5 → rsearchindexGeneric (ix 1) (ix 5) start true [] = .ok start) ∧
  rsearchindexGeneric (ix 1) (ix 5) (ix 4) false [⟨ix 2, true⟩, ⟨ix 3, true⟩, ⟨ix 4, false⟩] =
    .ok (ix 3) ∧
  rsearchindexGeneric (ix 1) (ix 5) (ix 4) false [⟨ix 4, false⟩] = .ok (ix 0)
def Reverse : Prop := ∀ start, ReverseCases start
def ReverseR : Prop := ∀ start, ReasonableJInt start → ReverseCases start
theorem reverse_proven : Reverse := by
  intro start
  refine ⟨?_, rfl, rfl⟩
  intro h₁ h₂
  simp [rsearchindexGeneric, h₁, h₂]
theorem reverse_weaken (h : Reverse) : ReverseR := fun s _ => h s
theorem reverse_reasonable : ReverseR := reverse_weaken reverse_proven

/-- The matching start is given by character equality. The two encodings have
    independent code-unit widths; the range must use the source's widths. -/
private def encodedRange (sourceWidth patternWidth : JInt64) : Option (SJl (Option MatchRange)) :=
  let start := ix 1
  let nextAfterLast := sourceWidth + ix 2
  let candidates : List GenericCandidate := [⟨start, true⟩]
  let find := fun (_ _ : Unit) i => liftE (searchindexGeneric start nextAfterLast i false candidates)
  (searchRange find (fun _ => false) (fun _ => .ok start) (fun _ => .ok start)
    (fun _ => .ok (patternWidth + ix 1)) () () start).run

def MixedEncoding : Prop := ∀ sourceWidth patternWidth : JInt64,
  0 < sourceWidth.val → 0 < patternWidth.val →
  encodedRange sourceWidth patternWidth = .some (.ok (.some ⟨ix 1, sourceWidth + ix 1⟩))
def MixedEncodingR : Prop := ∀ sourceWidth patternWidth : JInt64,
  ReasonableJInt sourceWidth → ReasonableJInt patternWidth →
  0 < sourceWidth.val → 0 < patternWidth.val →
  encodedRange sourceWidth patternWidth = .some (.ok (.some ⟨ix 1, sourceWidth + ix 1⟩))

theorem mixedEncoding_weaken (h : MixedEncoding) : MixedEncodingR := fun a b _ _ => h a b

theorem mixedEncoding_wrong_stop :
    encodedRange (ix 1) (ix 2) = .some (.ok (.some ⟨ix 1, ix 3⟩)) := rfl

theorem mixedEncoding_continuation_stop :
    encodedRange (ix 2) (ix 1) = .some (.ok (.some ⟨ix 1, ix 2⟩)) ∧
    getindexRange ⟨[0xc3, 0xa9, 0x78, 0x7a], by decide⟩ (ix 1) (ix 2) =
      .error (.stringIndexError 2) := ⟨rfl, rfl⟩

theorem mixedEncoding_refuted : ¬ MixedEncoding := by
  intro h
  have impossible := h (ix 1) (ix 2) (by decide) (by decide)
  rw [mixedEncoding_wrong_stop] at impossible
  revert impossible
  decide

theorem mixedEncoding_reasonable_refuted : ¬ MixedEncodingR := by
  intro h
  have impossible := h (ix 1) (ix 2) (by decide) (by decide) (by decide) (by decide)
  rw [mixedEncoding_wrong_stop] at impossible
  revert impossible
  decide

private def proven (id fn lines statement : String) (p t r w rt : Lean.Name) : Entry :=
  { id := "strings-search-extended-" ++ id, juliaFile := "base/strings/search.jl", juliaFns := [fn],
    statement, source := "base/strings/search.jl:" ++ lines, status := .proven, prop := p,
    thm := some t, rprop := some r, rweaken := some w, rstatus := .proven, rthm := some rt }

def entries : List Entry := [
  proven "iterator-size" "IteratorSize(::Type{<:Union{FwCharPosIter,RvCharPosIter}})" "102" "Both directions expose the unknown-size trait."
    ``SizeUnknown ``sizeUnknown_proven ``SizeUnknownR ``sizeUnknown_weaken ``sizeUnknown_reasonable,
  proven "iterator-eltype" "eltype(::Type{<:Union{FwCharPosIter,RvCharPosIter}})" "103" "Both iterators declare machine Int positions."
    ``PositionType ``positionType_proven ``PositionTypeR ``positionType_weaken ``positionType_reasonable,
  proven "memchr-u8" "memchr(::DenseUInt8, ::UInt8, ::Int)" "182-189" "With a non-unit first index, the first remaining match is restored to the caller's index axis."
    ``ScanForwardUInt8 ``scanForwardUInt8_proven ``ScanForwardUInt8R ``scanForwardUInt8_weaken ``scanForwardUInt8_reasonable,
  proven "memchr-i8" "memchr(::DenseInt8, ::Int8, ::Int)" "191-198" "The signed scan for -1 finds raw 0xff and skips occurrences before the starting index."
    ``ScanForwardInt8 ``scanForwardInt8_proven ``ScanForwardInt8R ``scanForwardInt8_weaken ``scanForwardInt8_reasonable,
  proven "memrchr-u8" "memrchr(::DenseUInt8, ::UInt8, ::Int)" "246-253" "The unsigned reverse scan stops at the last match at or before the index."
    ``ScanReverseUInt8 ``scanReverseUInt8_proven ``ScanReverseUInt8R ``scanReverseUInt8_weaken ``scanReverseUInt8_reasonable,
  proven "memrchr-i8" "memrchr(::DenseInt8, ::Int8, ::Int)" "255-262" "The signed reverse scan finds the last byte with the requested bit pattern and respects the search window."
    ``ScanReverseInt8 ``scanReverseInt8_proven ``ScanReverseInt8R ``scanReverseInt8_weaken ``scanReverseInt8_reasonable,
  proven "searchindex" "_searchindex(::Union{AbstractString,DenseUInt8OrInt8}, ..., ::Integer)" "365-384" "Generic forward search chooses the first fully matched candidate, otherwise returning the sentinel; an empty pattern keeps an in-range start."
    ``Forward ``forward_proven ``ForwardR ``forward_weaken ``forward_reasonable,
  proven "nth-byte" "_nthbyte(::DenseUTF8String, i)" "392" "Byte access checks bounds without requiring the offset to be a UTF-8 character start."
    ``NthByte ``nthByte_proven ``NthByteR ``nthByte_weaken ``nthByte_reasonable,
  proven "rsearchindex" "_rsearchindex(::AbstractString, ..., ::Integer)" "681-703" "Generic reverse search skips a failing suffix, returns the last full match or zero, and preserves a valid empty-pattern start."
    ``Reverse ``reverse_proven ``ReverseR ``reverse_weaken ``reverse_reasonable,
  { id := "strings-search-extended-mixed-encoding", juliaFile := "base/strings/search.jl",
    juliaFns := ["findnext(::AbstractString, ::AbstractString, ::Integer)"], source := "base/strings/search.jl:468-479,485-493",
    statement := "For a matched two-character pattern, the returned stop uses the haystack's code-unit width.",
    status := .refuted, refutationEvidence := .runtime,
    prop := ``MixedEncoding, thm := some ``mixedEncoding_refuted,
    rprop := some ``MixedEncodingR, rweaken := some ``mixedEncoding_weaken,
    rstatus := .refuted, rthm := some ``mixedEncoding_reasonable_refuted,
    issue := "none found (queries: issues: mixed encoding findnext; issues: AbstractString UTF-32 findnext range; prs: mixed encoding findnext)",
    notes := "Reproduced on Julia release, nightly, and pinned master f755f49a9e41380d7da126b3c1db9fe7f83dd027: findnext uses the needle's code-unit width for the stop index (1:3 on UTF-32 haystack; 1:2 invalid UTF-8 boundary on UTF-8 haystack). Filed in bugs/strings-search-mixed-encoding-stop-index.yaml and repro/strings-search-mixed-encoding-stop-index.jl." }]

end JuliaLean.Strings.SearchExtendedContracts
