import JuliaLean.base.strings.basic
import JuliaLean.base.abstractarray
import JuliaLean.base.boot
import JuliaLean.Registry.Types
import JuliaLean.Reasonable

namespace JuliaLean.Strings.BasicExtendedContracts

open JuliaLean JuliaLean.Reasonable JuliaLean.Registry
open JuliaLean.StringsCovA.BasicRebuilt

private abbrev small (s : JStr) : Prop := ReasonableInt (s.bytes.length : Int)
private def raw (bytes : List UInt8) (h : bytes.length < 2 ^ 62 := by decide) : JStr := ⟨bytes, h⟩
private def wrapBytes (s : JStr) : SJl (List UInt8) := .ok s.bytes
private def vectorBytes (s : JStr) : Prop :=
  vectorUInt8 (⟨(), .ok s⟩ : ByteConversionInput Unit) wrapBytes = .ok s.bytes
def VectorBytes : Prop := ∀ s, vectorBytes s
def VectorBytesR : Prop := ∀ s, small s → vectorBytes s
theorem vectorBytes_proven : VectorBytes := fun _ => rfl
theorem vectorBytes_weaken (h : VectorBytes) : VectorBytesR := fun s _ => h s
theorem vectorBytes_reasonable : VectorBytesR := vectorBytes_weaken vectorBytes_proven

private def arrayBytes (s : JStr) : Prop :=
  arrayUInt8 (⟨(), .ok s⟩ : ByteConversionInput Unit) wrapBytes = .ok s.bytes ∧
  ∀ err, arrayUInt8 (⟨(), .error err⟩ : ByteConversionInput Unit) wrapBytes = .error err
def ArrayBytes : Prop := ∀ s, arrayBytes s
def ArrayBytesR : Prop := ∀ s, small s → arrayBytes s
theorem arrayBytes_proven : ArrayBytes := fun _ => ⟨rfl, fun _ => rfl⟩
theorem arrayBytes_weaken (h : ArrayBytes) : ArrayBytesR := fun s _ => h s
theorem arrayBytes_reasonable : ArrayBytesR := arrayBytes_weaken arrayBytes_proven

private def collectChars (convert : UInt32 → SJl C) (s : JStr) : SJl (List C) :=
  (collectPairs s).mapM (fun p => convert p.1)

private def collectMultibyte : Prop :=
  vectorAbstractChar (raw [0xc3, 0xa9, 0xff, 0x00]) (collectChars (.ok ·)) =
    .ok [0xc3a90000, 0xff000000, 0]
def VectorChars : Prop := collectMultibyte ∧ ∀ err,
  vectorAbstractChar (raw [0xc3, 0xa9, 0xff]) (collectChars (C := UInt32)
    (fun c => if c == 0xff000000 then .error err else .ok c)) = .error err
abbrev VectorCharsR : Prop := VectorChars
theorem vectorChars_proven : VectorChars := ⟨rfl, fun _ => rfl⟩
theorem vectorChars_weaken (h : VectorChars) : VectorCharsR := h
theorem vectorChars_reasonable : VectorCharsR := vectorChars_weaken vectorChars_proven

private def intern (s : JStr) : SJl (List Nat) :=
  match JuliaLean.BootCov.Arrays.symbolOfString (s.bytes.map UInt8.toNat) with
  | .ok name => .ok name
  | .error _ => .error (.jl (.argumentError "invalid Symbol name"))

private def nameOf (s : JStr) : SJl (List Nat) :=
  symbolAbstractString (⟨(), .ok s, intern⟩ : SymbolStringInput Unit (List Nat))

/-- NUL is rejected; unrelated malformed bytes are passed through to the name. -/
def SymbolString : Prop :=
  nameOf (raw [0xff, 0x62]) = .ok [0xff, 0x62] ∧
  nameOf (raw [0xff, 0, 0x62]) = .error (.jl (.argumentError "invalid Symbol name"))
abbrev SymbolStringR : Prop := SymbolString
theorem symbolString_proven : SymbolString := ⟨rfl, rfl⟩
theorem symbolString_weaken (h : SymbolString) : SymbolStringR := h
theorem symbolString_reasonable : SymbolStringR := symbolString_weaken symbolString_proven

private def argsName (args : List JStr) : SJl (List Nat) :=
  symbolArgs ⟨args, fun xs =>
    let bytes := xs.flatMap JStr.bytes
    stringN bytes.length (fun _ => bytes), intern⟩

def SymbolArgs : Prop :=
  argsName [] = .ok [] ∧ argsName [raw [0xce, 0xb2], raw [0x78]] = .ok [0xce, 0xb2, 0x78] ∧
  argsName [raw [0x78], raw [0], raw [0x79]] = .error (.jl (.argumentError "invalid Symbol name"))
abbrev SymbolArgsR : Prop := SymbolArgs
theorem symbolArgs_proven : SymbolArgs := ⟨rfl, rfl, rfl⟩
theorem symbolArgs_weaken (h : SymbolArgs) : SymbolArgsR := h
theorem symbolArgs_reasonable : SymbolArgsR := symbolArgs_weaken symbolArgs_proven

private def repeatOnceOrZero (s : JStr) : Prop :=
  repeatString (.ok s) (ix 0) repeatStr = .ok JStr.empty ∧
  repeatString (.ok s) (ix 1) repeatStr = .ok s ∧
  ∀ err, repeatString (.error err) (ix 0) repeatStr = .error err
def RepeatString : Prop := (∀ s, repeatOnceOrZero s) ∧
  repeatString (.ok (raw [0, 0xff])) (ix 2) repeatStr = .ok (raw [0, 0xff, 0, 0xff])
def RepeatStringR : Prop := (∀ s, small s → repeatOnceOrZero s) ∧
  repeatString (.ok (raw [0, 0xff])) (ix 2) repeatStr = .ok (raw [0, 0xff, 0, 0xff])
theorem repeatString_proven : RepeatString := ⟨fun _ => ⟨rfl, rfl, fun _ => rfl⟩, rfl⟩
theorem repeatString_weaken (h : RepeatString) : RepeatStringR := ⟨fun s _ => h.1 s, h.2⟩
theorem repeatString_reasonable : RepeatStringR := repeatString_weaken repeatString_proven

private def powerCases (c : UInt32) : Prop :=
  powerString c (ix 0) repeatChar = .ok JStr.empty ∧
  powerString c (ix (-1)) repeatChar = .error (.jl (.argumentError "can't repeat a character r times"))
def Power : Prop := (∀ c, powerCases c) ∧ ∀ s,
  powerString s (ix 1) repeatStr = .ok s
def PowerR : Prop := (∀ c, powerCases c) ∧ ∀ s,
  small s → powerString s (ix 1) repeatStr = .ok s
theorem power_proven : Power := ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
theorem power_weaken (h : Power) : PowerR := ⟨h.1, fun s _ => h.2 s⟩
theorem power_reasonable : PowerR := power_weaken power_proven

private def units (s : JStr) : CodeUnits JStr UInt8 := codeUnitsCtor s
private def identityThroughViews (s : JStr) (dataIds : JStr → SJl (List Nat)) : Prop :=
  cuDataids (units s) dataIds = dataIds s
def Dataids : Prop := ∀ s dataIds, identityThroughViews s dataIds
def DataidsR : Prop := ∀ s dataIds, small s → identityThroughViews s dataIds
theorem dataids_proven : Dataids := fun _ _ => rfl
theorem dataids_weaken (h : Dataids) : DataidsR := fun s d _ => h s d
theorem dataids_reasonable : DataidsR := dataids_weaken dataids_proven

private def writesBytes (s : JStr) (prior : List UInt8) : Prop :=
  cuWrite prior (units s) (fun bs input => .ok (input.bytes.length, bs ++ input.bytes)) =
    .ok (s.bytes.length, prior ++ s.bytes) ∧
  ∀ err, cuWrite prior (units s) (fun _ _ => (.error err : SJl Nat)) = .error err
def Write : Prop := ∀ s prior, writesBytes s prior
def WriteR : Prop := ∀ s prior, small s → ReasonableInt (prior.length : Int) → writesBytes s prior
theorem write_proven : Write := fun _ _ => ⟨rfl, fun _ => rfl⟩
theorem write_weaken (h : Write) : WriteR := fun s p _ _ => h s p
theorem write_reasonable : WriteR := write_weaken write_proven

private def typedOwner (s : JStr) : Prop :=
  cuCconvert .typed (units s) (fun target owner => match target with
    | .typed => .ok owner | .int8 => .error boundsErr) = .ok s
private def signedOwner (s : JStr) : Prop :=
  cuCconvert .int8 (units s) (fun target owner => match target with
    | .typed => .error boundsErr | .int8 => .ok owner) = .ok s

def TypedPointer : Prop := ∀ s, typedOwner s
def TypedPointerR : Prop := ∀ s, small s → typedOwner s
theorem typedPointer_proven : TypedPointer := fun _ => rfl
theorem typedPointer_weaken (h : TypedPointer) : TypedPointerR := fun s _ => h s
theorem typedPointer_reasonable : TypedPointerR := typedPointer_weaken typedPointer_proven

def SignedPointer : Prop := ∀ s, signedOwner s
def SignedPointerR : Prop := ∀ s, small s → signedOwner s
theorem signedPointer_proven : SignedPointer := fun _ => rfl
theorem signedPointer_weaken (h : SignedPointer) : SignedPointerR := fun s _ => h s
theorem signedPointer_reasonable : SignedPointerR := signedPointer_weaken signedPointer_proven

private def shaped (dims : List JInt64) : Prop :=
  let allocate := JuliaLean.AbstractArraySpecs.arrayUndef (β := UInt8)
  let result := JuliaLean.base.strings.basic.codeUnitsSimilar (fun (_ : UInt8) => allocate) 0 dims
  (∀ arr, result = .ok arr →
    arr.shape = dims ∧ arr.cells.length = (dims.map fun s => s.val.toNat).foldl (· * ·) 1) ∧
  (JuliaLean.AbstractArraySpecs.dimsInvalid dims = true → result = .error .argumentError)

def Similar : Prop := ∀ dims, shaped dims
def SimilarR : Prop := ∀ dims, (∀ n ∈ dims, ReasonableJInt n) → shaped dims
theorem similar_proven : Similar := by
  intro dims
  unfold shaped
  constructor
  · intro arr h
    simp only [JuliaLean.base.strings.basic.codeUnitsSimilar, JuliaLean.AbstractArraySpecs.arrayUndef] at h
    split at h
    · cases h
    · cases h
      simp
  · intro h
    simp [JuliaLean.base.strings.basic.codeUnitsSimilar, JuliaLean.AbstractArraySpecs.arrayUndef, h]
theorem similar_weaken (h : Similar) : SimilarR := fun d _ => h d
theorem similar_reasonable : SimilarR := similar_weaken similar_proven

private def proven (id fn lines statement : String) (p t r w rt : Lean.Name) : Entry :=
  { id := "strings-basic-extended-" ++ id, juliaFile := "base/strings/basic.jl", juliaFns := [fn],
    statement, source := "base/strings/basic.jl:" ++ lines, status := .proven, prop := p,
    thm := some t, rprop := some r, rweaken := some w, rstatus := .proven, rthm := some rt }

def entries : List Entry := [
  proven "vector-bytes" "Vector{UInt8}(::AbstractString)" "220" "The byte vector wraps the converted String's raw buffer, including malformed code units."
    ``VectorBytes ``vectorBytes_proven ``VectorBytesR ``vectorBytes_weaken ``vectorBytes_reasonable,
  proven "array-bytes" "Array{UInt8}(::AbstractString)" "221" "The array keeps the original converted bytes and propagates conversion failure."
    ``ArrayBytes ``arrayBytes_proven ``ArrayBytesR ``arrayBytes_weaken ``arrayBytes_reasonable,
  proven "vector-chars" "Vector{T}(::AbstractString) where T<:AbstractChar" "222" "Collection consumes whole characters and propagates a character conversion failure."
    ``VectorChars ``vectorChars_proven ``VectorCharsR ``vectorChars_weaken ``vectorChars_reasonable,
  proven "symbol-string" "Symbol(::AbstractString)" "224" "The interned name retains malformed nonzero bytes and rejects an embedded NUL."
    ``SymbolString ``symbolString_proven ``SymbolStringR ``symbolString_weaken ``symbolString_reasonable,
  proven "symbol-args" "Symbol(x...)" "225" "String arguments supply their joined bytes without separators, including the empty-argument case."
    ``SymbolArgs ``symbolArgs_proven ``SymbolArgsR ``symbolArgs_weaken ``symbolArgs_reasonable,
  proven "repeat" "repeat(::AbstractString, ::Integer)" "757" "String conversion precedes zero-repeat handling, and repetition keeps raw bytes."
    ``RepeatString ``repeatString_proven ``RepeatStringR ``repeatString_weaken ``repeatString_reasonable,
  proven "power" "^(::Union{AbstractString,AbstractChar}, ::Integer)" "772" "Exponentiation inherits character repeat's zero and negative cases and the string identity at one."
    ``Power ``power_proven ``PowerR ``power_weaken ``power_reasonable,
  proven "dataids" "dataids(::CodeUnits)" "798" "The wrapper returns the underlying string's storage identifiers, preserving alias information."
    ``Dataids ``dataids_proven ``DataidsR ``dataids_weaken ``dataids_reasonable,
  proven "write" "write(::IO, ::CodeUnits)" "801" "Writing passes all raw bytes to the stream and propagates a write failure."
    ``Write ``write_proven ``WriteR ``write_weaken ``write_reasonable,
  proven "cconvert-typed" "cconvert(::Type{Ptr{T}}, ::CodeUnits{T})" "803" "The same-type conversion passes the original string to the typed pointer conversion."
    ``TypedPointer ``typedPointer_proven ``TypedPointerR ``typedPointer_weaken ``typedPointer_reasonable,
  proven "cconvert-int8" "cconvert(::Type{Ptr{Int8}}, ::CodeUnits{UInt8})" "804" "The Int8 pointer overload requests a signed pointer from the original string owner."
    ``SignedPointer ``signedPointer_proven ``SignedPointerR ``signedPointer_weaken ``signedPointer_reasonable,
  proven "similar" "similar(::Type{<:CodeUnits{T}}, ::Dims)" "806" "With a dense array allocator, the result preserves the requested shape and has the product of the dimensions as its element count."
    ``Similar ``similar_proven ``SimilarR ``similar_weaken ``similar_reasonable]

end JuliaLean.Strings.BasicExtendedContracts
