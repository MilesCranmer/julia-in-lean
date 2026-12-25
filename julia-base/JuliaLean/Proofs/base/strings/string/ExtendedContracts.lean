import JuliaLean.base.strings.string
import JuliaLean.Proofs.base.strings.string.indices
import JuliaLean.Registry.Types
import JuliaLean.Reasonable

namespace JuliaLean.Strings.StringExtendedContracts

open JuliaLean JuliaLean.Reasonable JuliaLean.Registry
open JuliaLean.StringsCovA.StringRebuilt (convertIndex getindexAbstractRangeRun)
open JuliaLean.base.strings.string (pointerString pointerAt)

private abbrev small (s : JStr) : Prop := ReasonableInt (s.bytes.length : Int)
private def raw (bytes : List UInt8) (h : bytes.length < 2 ^ 62 := by decide) : JStr := ⟨bytes, h⟩

/-- Both ends of the one-based byte span are relative to the original pointer. -/
def PointerSpan : Prop := ∀ (s : JStr) (base : JStr → Int) (n : Int),
  0 < n → pointerAt base id s 1 = pointerString base s ∧
    pointerAt base id s n - pointerString base s = n - 1
def PointerSpanR : Prop := ∀ (s : JStr) (base : JStr → Int) (n : Int),
  ReasonableInt n → 0 < n → pointerAt base id s 1 = pointerString base s ∧
    pointerAt base id s n - pointerString base s = n - 1
theorem pointerSpan_proven : PointerSpan := by
  intro s base n _
  unfold pointerAt
  simp only [id_eq]
  omega
theorem pointerSpan_weaken (h : PointerSpan) : PointerSpanR := fun s b n _ => h s b n
theorem pointerSpan_reasonable : PointerSpanR := pointerSpan_weaken pointerSpan_proven

private def codeunitWide {t : IntTy} (s : JStr) (index : JInt t) : SJl UInt8 := do
  let index ← convertIndex index
  codeunit s index

private def byteResult {t : IntTy} (s : JStr) (index : JInt t) : Prop :=
  (IntTy.i64.min ≤ index.val ∧ index.val ≤ IntTy.i64.max →
    ((1 ≤ index.val ∧ index.val ≤ (ncodeunits s).val) →
      codeunitWide s index = .ok (s.bytes.getD (index.val.toNat - 1) 0)) ∧
    (¬ (1 ≤ index.val ∧ index.val ≤ (ncodeunits s).val) →
      codeunitWide s index = .error boundsErr)) ∧
  (¬ (IntTy.i64.min ≤ index.val ∧ index.val ≤ IntTy.i64.max) →
    codeunitWide s index = .error (.jl (.inexactError IntTy.i64.name)))

def CodeunitWide : Prop := ∀ (s : JStr) (t : IntTy) (index : JInt t), byteResult s index
def CodeunitWideR : Prop := ∀ (s : JStr) (t : IntTy) (index : JInt t),
  small s → ReasonableJInt index → byteResult s index
theorem codeunitWide_proven : CodeunitWide := by
  intro s t index
  unfold byteResult
  constructor
  · intro h
    have conv : convertIndex index = .ok (⟨index.val, h⟩ : JInt64) := by
      simp [convertIndex, JInt.convert, h]
    constructor
    · intro bounds
      simp [codeunitWide, conv, codeunit, cu, bounds, bind, Except.bind]
    · intro bounds
      simp [codeunitWide, conv, codeunit, bounds, bind, Except.bind]
  · intro h
    have conv : convertIndex index = .error (.jl (.inexactError IntTy.i64.name)) := by
      simp [convertIndex, JInt.convert, h]
    simp [codeunitWide, conv, bind, Except.bind]
theorem codeunitWide_weaken (h : CodeunitWide) : CodeunitWideR := fun s t i _ _ => h s t i
theorem codeunitWide_reasonable : CodeunitWideR := codeunitWide_weaken codeunitWide_proven

private def lastCases : Prop :=
  lastindex JStr.empty = ix 0 ∧
  lastindex (raw [0x61, 0xc3, 0xa9]) = ix 2 ∧
  lastindex (raw [0x61, 0x80]) = ix 2 ∧
  lastindex (raw [0x61, 0xf0, 0x90, 0x80]) = ix 2

def LastIndex : Prop := lastCases ∧ ∀ s : JStr,
  ∃ j, thisind s (ncodeunits s) = .ok j
def LastIndexR : Prop := lastCases ∧ ∀ s : JStr, small s →
  ∃ j, thisind s (ncodeunits s) = .ok j
theorem lastIndex_proven : LastIndex := by
  refine ⟨by unfold lastCases; decide, ?_⟩
  intro s
  have hn := ncu_val s
  by_cases hz : (ncodeunits s).val = 0
  · exact ⟨ix 0, by unfold thisind; exact if_pos hz⟩
  · have hp : 1 ≤ (ncodeunits s).val := by
      rw [hn] at hz ⊢
      omega
    obtain ⟨j, hj, _⟩ := thisind_mid s (ncodeunits s) hp (Int.le_of_eq hn)
    exact ⟨j, hj⟩
theorem lastIndex_weaken (h : LastIndex) : LastIndexR := ⟨h.1, fun s _ => h.2 s⟩
theorem lastIndex_reasonable : LastIndexR := lastIndex_weaken lastIndex_proven

private def rangeCases (s : JStr) : Prop :=
  getindexAbstractRangeRun s (JInt.lit .i128 (2 ^ 63)) (JInt.lit .u8 0) =
    .error (.jl (.inexactError IntTy.i64.name)) ∧
  getindexAbstractRangeRun s (JInt.lit .u8 4) (JInt.lit .i16 3) = .ok JStr.empty

private def boundaryCases : Prop :=
  getindexAbstractRangeRun (raw [0x61, 0xc3, 0xa9, 0xff]) (JInt.lit .u8 2) (JInt.lit .i16 2) =
    .ok (raw [0xc3, 0xa9]) ∧
  getindexAbstractRangeRun (raw [0x61, 0xc3, 0xa9, 0xff]) (JInt.lit .u8 2) (JInt.lit .i16 3) =
    .error (.stringIndexError 3)

def ConvertedRange : Prop := boundaryCases ∧ ∀ s : JStr, rangeCases s
def ConvertedRangeR : Prop := boundaryCases ∧ ∀ s : JStr, small s → rangeCases s
theorem convertedRange_proven : ConvertedRange := ⟨⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
theorem convertedRange_weaken (h : ConvertedRange) : ConvertedRangeR := ⟨h.1, fun s _ => h.2 s⟩
theorem convertedRange_reasonable : ConvertedRangeR := convertedRange_weaken convertedRange_proven

private abbrev repeatBit := JuliaLean.StringsCovA.String.repeatCharBit
private def repeatCases (c : UInt32) : Prop :=
  repeatBit c (ix 0) = .ok JStr.empty ∧
  repeatBit c (ix (-1)) = .error (.jl (.argumentError "can't repeat a character r times"))
private def repeatBytes : Prop :=
  repeatBit 0xc3a90000 (ix 3) = .ok (raw [0xc3, 0xa9, 0xc3, 0xa9, 0xc3, 0xa9]) ∧
  repeatBit 0xff000000 (ix 2) = .ok (raw [0xff, 0xff])
def RepeatBit : Prop := repeatBytes ∧ ∀ c, repeatCases c
def RepeatBitR : Prop := repeatBytes ∧ ∀ c, repeatCases c
theorem repeatBit_proven : RepeatBit := ⟨⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
theorem repeatBit_weaken (h : RepeatBit) : RepeatBitR := h
theorem repeatBit_reasonable : RepeatBitR := repeatBit_weaken repeatBit_proven

private def proven (id fn lines statement : String) (p t r w rt : Lean.Name) : Entry :=
  { id := "strings-string-extended-" ++ id, juliaFile := "base/strings/string.jl", juliaFns := [fn],
    statement, source := "base/strings/string.jl:" ++ lines, status := .proven, prop := p,
    thm := some t, rprop := some r, rweaken := some w, rstatus := .proven, rthm := some rt }

def entries : List Entry := [
  proven "pointer" "pointer(::String)" "206-207" "The first one-based address is the original pointer and the nth address is offset by n minus one."
    ``PointerSpan ``pointerSpan_proven ``PointerSpanR ``pointerSpan_weaken ``pointerSpan_reasonable,
  proven "codeunit-integer" "codeunit(::String, ::Integer)" "212-217" "Conversion precedes bounds checking; an in-bounds index reads the original byte regardless of its UTF-8 role."
    ``CodeunitWide ``codeunitWide_proven ``CodeunitWideR ``codeunitWide_weaken ``codeunitWide_reasonable,
  proven "lastindex" "lastindex(::String)" "245-271" "Rewinding from the final code unit cannot throw; it finds the last character start even on truncated UTF-8."
    ``LastIndex ``lastIndex_proven ``LastIndexR ``lastIndex_weaken ``lastIndex_reasonable,
  proven "abstract-range" "getindex(::Union{String,StringView}, ::AbstractUnitRange{<:Integer})" "575-595" "The String branch checks endpoint conversion before empty-range handling and copies a complete multibyte character at a valid endpoint."
    ``ConvertedRange ``convertedRange_proven ``ConvertedRangeR ``convertedRange_weaken ``convertedRange_reasonable,
  proven "repeat-bit" "repeat(::Char, ::BitInteger)" "668,682-715" "With an Int count, repeat rejects a negative count, returns empty for zero, and preserves packed bytes."
    ``RepeatBit ``repeatBit_proven ``RepeatBitR ``repeatBit_weaken ``repeatBit_reasonable]

end JuliaLean.Strings.StringExtendedContracts
