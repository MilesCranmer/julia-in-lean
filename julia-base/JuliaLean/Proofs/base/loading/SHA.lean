import JuliaLean.Proofs.base.loading.ByteWrites
import JuliaLean.Proofs.base.int
import JuliaLean.Reasonable
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.loading.Models1Group9.SHAIO

open JuliaLean
open JuliaLean.base.loading
open JuliaLean.base.loading.Models1Group9.SHAIO
open JuliaLean.base.show
open JuliaLean.base.strings.io

/-- An observation of one existing IOPrims/CharIO runtime dispatch.
Bytes record the arguments requested, including a dispatch that throws;
they do not claim that a failed stream actually committed every requested byte. -/
inductive Event where
  | lock (stream : Nat)
  | unlock (stream : Nat)
  | bytes (stream : Nat) (value : List UInt8)
  | byte (stream : Nat) (value : UInt8)
  deriving DecidableEq, Repr

def Event.stream : Event → Nat
  | .lock s | .unlock s | .bytes s _ | .byte s _ => s

def Event.requested : Event → List UInt8
  | .bytes _ bs => bs
  | .byte _ b => [b]
  | _ => []

structure Attempt where
  event : Event
  succeeded : Bool
  deriving DecidableEq, Repr

structure ProbeState where
  attempts : List Attempt := []
  /-- Zero-based primitive calls that throw; positions past the end are irrelevant. -/
  failures : List Nat := []

inductive ProbeError where
  | primitive (call : Nat)
  | jl
  | char
  | string (error : JuliaLean.Strings.SErr)
  deriving DecidableEq, Repr

abbrev ProbeM := EStateM ProbeError ProbeState

/-- Observer lifts retain the exceptional outcome as a distinct error tag.
The subjects do not catch either lifted exception class. -/
instance : MonadLiftT (Except JlError) ProbeM where
  monadLift result := match result with
    | .ok value => pure value
    | .error _ => throwThe ProbeError .jl

instance : MonadLiftT (Except JuliaLean.base.char.CharError) ProbeM where
  monadLift result := match result with
    | .ok value => pure value
    | .error _ => throwThe ProbeError .char

/-- Preserve the selected String concatenation exception before any IO dispatch. -/
instance : MonadLiftT (Except JuliaLean.Strings.SErr) ProbeM where
  monadLift result := match result with
    | .ok value => pure value
    | .error error => throwThe ProbeError (.string error)

/-- A concrete error-injecting observer of the pre-existing IO primitive boundary.
It retains every attempted call in state before returning or throwing. No
correctness law about a supplied printer is assumed. -/
def observe (event : Event) : ProbeM Unit := fun state =>
  let fails := state.failures.contains state.attempts.length
  let next := { state with attempts := state.attempts ++ [⟨event, !fails⟩] }
  if fails then .error (.primitive state.attempts.length) next else .ok () next

def probePrims : IOPrims ProbeM Nat Unit where
  write stream bytes := observe (.bytes stream bytes)
  lock stream := observe (.lock stream)
  unlock stream := observe (.unlock stream)
  get _ _ := none
  displaysize _ := pure (JInt.wrap .i64 24, JInt.wrap .i64 80)

def probeCharIO : CharIO ProbeM Nat Unit where
  prims := probePrims
  writeByte stream byte := do
    observe (.byte stream byte)
    pure (JInt.wrap .i64 1)

/-- The stream identity that an IOContext exposes to the installed dispatch. -/
def streamOf : JIO Nat Unit → Nat
  | .plain stream => stream
  | .context context => context.io

def requestedBytes (attempts : List Attempt) : List UInt8 :=
  attempts.flatMap (fun attempt => attempt.event.requested)

/-- Mathematical lowercase hexadecimal digits, independent of the model's
bit shifts, table lookup, tuple iterator and Char representation. -/
def digitValue (byte : UInt8) : Option Nat :=
  if 48 ≤ byte.toNat ∧ byte.toNat ≤ 57 then some (byte.toNat - 48)
  else if 97 ≤ byte.toNat ∧ byte.toNat ≤ 102 then some (byte.toNat - 87)
  else none

/-- Positional hexadecimal encoding, including the exact output length. -/
def Encodes (input output : List UInt8) : Prop :=
  output.length = 2 * input.length ∧
  ∀ (i : Nat) (byte : UInt8), input[i]? = some byte →
    ∃ high low highValue lowValue,
      output[2 * i]? = some high ∧ output[2 * i + 1]? = some low ∧
      digitValue high = some highValue ∧ digitValue low = some lowValue ∧
      byte.toNat = 16 * highValue + lowValue

/-- Every successful lock has one attempted unlock, even if that unlock is
itself the failing primitive. An unsuccessful lock needs no unlock. -/
def CleanupBalanced (attempts : List Attempt) : Prop :=
  (attempts.filter (fun a => match a.event with
    | .lock _ => a.succeeded | _ => false)).length =
  (attempts.filter (fun a => match a.event with
    | .unlock _ => true | _ => false)).length

/-- Once a primitive throws, only finally-block unlocks may be dispatched. -/
def OnlyCleanupAfterFailure (attempts : List Attempt) : Prop :=
  ∀ (i : Nat) (a : Attempt), attempts[i]? = some a → a.succeeded = false →
    ∀ (j : Nat) (b : Attempt), i < j → attempts[j]? = some b →
      ∃ stream, b.event = .unlock stream

def IsPrefix (initial full : List UInt8) : Prop := ∃ rest, full = initial ++ rest

/-- Independent observable result specification for a complete digest output.
Every runtime call targets the supplied stream. The primitive fault schedule
is arbitrary, and error cases retain the requested byte prefix and cleanup. -/
def Emission (stream : Nat) (Output : List UInt8 → Prop)
    (result : EStateM.Result ProbeError ProbeState Unit) : Prop :=
  let state := match result with | .ok _ state | .error _ state => state
  CleanupBalanced state.attempts ∧ OnlyCleanupAfterFailure state.attempts ∧
  (∀ a ∈ state.attempts, a.event.stream = stream) ∧
  match result with
  | .ok _ _ =>
      Output (requestedBytes state.attempts) ∧
      (∀ a ∈ state.attempts, a.succeeded = true)
  | .error (.primitive call) _ =>
      (∃ failed, state.attempts[call]? = some failed ∧ failed.succeeded = false) ∧
      (∀ j a, call < j → state.attempts[j]? = some a → a.succeeded = true) ∧
      ∃ full, Output full ∧ IsPrefix (requestedBytes state.attempts) full
  | .error _ _ => False

/-- SHA1 and SHA256 print request exactly two lowercase hex digits per byte,
in digest order, with no delimiters. Every possible primitive failure schedule
propagates the primitive error, preserves the requested prefix and performs
all applicable unlock attempts; IOContext forwarding preserves stream identity.
The sole input condition is the source NTuple field invariant.
Julia source: base/loading.jl:114-138; base/strings/util.jl:1286-1291,1329-1334;
base/strings/io.jl:42-54 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
def PrintCorrect : Prop :=
  ∀ (kind : Kind) (hash : SHA kind.width) (io : JIO Nat Unit) (failures : List Nat),
    hash.bytes.length = kind.width →
    Emission (streamOf io) (Encodes hash.bytes)
      (printDigest probeCharIO io kind hash { failures := failures })

/-- SHA show's constructor syntax surrounds the independent hexadecimal output.
Every raw prefix allocation outcome and fresh byte value is included. Refusal
of its6/8-byte String allocation yields OutOfMemoryError before any IO event;
success retains the complete arbitrary primitive-error/cleanup contract.
The expected prefix spelling and hexadecimal relation do not call the prefix
builder, String copy or output implementation.
Julia source: base/loading.jl:114-139; base/strings/basic.jl:257-263;
base/strings/substring.jl:252-283; base/strings/io.jl:42-54. -/
def ShowCorrect : Prop :=
  ∀ (allocation : Nat → JuliaLean.base.strings.string.StringAllocationOutcome)
      (initial : Nat → JuliaLean.base.pointer.Byte)
      (kind : Kind) (hash : SHA kind.width) (io : JIO Nat Unit) (failures : List Nat),
    hash.bytes.length = kind.width →
    let result := showDigest allocation initial probeCharIO io kind hash { failures := failures }
    let prefixSize := match kind with | .sha1 => 6 | .sha256 => 8
    match allocation prefixSize with
    | .outOfMemory =>
        result = .error (.string .outOfMemory) { failures := failures }
    | .allocated =>
        Emission (streamOf io)
          (fun output => ∃ digits, Encodes hash.bytes digits ∧ output =
            (match kind with | .sha1 => "SHA1(\"" | .sha256 => "SHA256(\"").toUTF8.toList ++
              digits ++ "\")".toUTF8.toList)
          result

end JuliaLean.Proofs.base.loading.Models1Group9.SHAIO
namespace JuliaLean.Proofs.base.loading.Models1Group9.SHAString

open JuliaLean
open JuliaLean.base.loading
open JuliaLean.base.loading.Models1Group9.SHAString
open JuliaLean.base.strings.string (StringAllocationOutcome)

/-- Mathematical value of an ASCII lowercase hexadecimal digit. This does not
refer to the model's table, bit shifts, pointer heap or enumeration. -/
def digitValue (byte : UInt8) : Option Nat :=
  if 48 ≤ byte.toNat ∧ byte.toNat ≤ 57 then some (byte.toNat - 48)
  else if 97 ≤ byte.toNat ∧ byte.toNat ≤ 102 then some (byte.toNat - 87)
  else none

/-- Independent positional encoding relation, including exact output length. -/
def Encodes (input output : List UInt8) : Prop :=
  output.length = 2 * input.length ∧
  ∀ (i : Nat) (byte : UInt8), input[i]? = some byte →
    ∃ high low highValue lowValue,
      output[2 * i]? = some high ∧ output[2 * i + 1]? = some low ∧
      digitValue high = some highValue ∧ digitValue low = some lowValue ∧
      byte.toNat = 16 * highValue + lowValue

/-- Both digest String methods produce exactly two lowercase hexadecimal digits
per byte, with no delimiters, from every possible fixed-width digest. The result
is independent of the fresh allocation's initial contents. OutOfMemoryError at
the actual requested size propagates, without a successful-run premise or an
assumed allocator correctness law. The only hypotheses restore the generated
NTuple{20/32,UInt8} field invariant. Runtime allocation decisions at all sizes
are quantified freely; the expected 40/64-byte request is mathematical.
Julia source: base/loading.jl:114-137; base/strings/util.jl:1286-1291,1316-1327;
base/strings/string.jl:184-185 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
def StringCorrect : Prop :=
  ∀ (allocation : Nat → StringAllocationOutcome) (initial : Nat → JuliaLean.base.pointer.Byte)
      (n : Nat) (hash : SHA n),
    (n = 20 ∨ n = 32) → hash.bytes.length = n →
    match allocation (2 * n) with
    | .allocated => ∃ output,
        stringDigest allocation initial hash = .ok output ∧ Encodes hash.bytes output.bytes
    | .outOfMemory => stringDigest allocation initial hash = .error .outOfMemory


end JuliaLean.Proofs.base.loading.Models1Group9.SHAString

namespace JuliaLean.Proofs.base.loading.Models1Group9.SHAIO
open JuliaLean
open JuliaLean.base.loading
open JuliaLean.base.loading.Models1Group9.SHAIO
open JuliaLean.base.show

private def printInputsReasonable (kind : Kind) (hash : SHA kind.width)
    (io : JIO Nat Unit) (failures : List Nat) : Prop :=
  JuliaLean.Reasonable.ReasonableInt hash.bytes.length ∧ JuliaLean.Reasonable.ReasonableInt (streamOf io) ∧
  JuliaLean.Reasonable.ReasonableInt failures.length ∧ (∀ call ∈ failures, JuliaLean.Reasonable.ReasonableInt call) ∧
  ∀ byte ∈ hash.bytes, JuliaLean.Reasonable.ReasonableInt byte.toNat

end JuliaLean.Proofs.base.loading.Models1Group9.SHAIO

namespace JuliaLean.Proofs.base.loading.Models1Group9.SHAIO
open JuliaLean
open JuliaLean.base.loading
open JuliaLean.base.loading.Models1Group9.SHAIO
open JuliaLean.base.show

def PrintCorrectReasonable : Prop :=
  ∀ (kind : Kind) (hash : SHA kind.width) (io : JIO Nat Unit) (failures : List Nat),
    printInputsReasonable kind hash io failures →
    hash.bytes.length = kind.width →
    Emission (streamOf io) (Encodes hash.bytes)
      (printDigest probeCharIO io kind hash { failures := failures })

theorem PrintCorrectReasonable_weaken : PrintCorrect → PrintCorrectReasonable := by
  intro h kind hash io failures _ hn
  apply h kind hash io failures hn

def ShowCorrectReasonable : Prop :=
  ∀ (allocation : Nat → JuliaLean.base.strings.string.StringAllocationOutcome)
      (initial : Nat → JuliaLean.base.pointer.Byte)
      (kind : Kind) (hash : SHA kind.width) (io : JIO Nat Unit) (failures : List Nat),
    printInputsReasonable kind hash io failures →
    hash.bytes.length = kind.width →
    let result := showDigest allocation initial probeCharIO io kind hash { failures := failures }
    let prefixSize := match kind with | .sha1 => 6 | .sha256 => 8
    match allocation prefixSize with
    | .outOfMemory =>
        result = .error (.string .outOfMemory) { failures := failures }
    | .allocated =>
        Emission (streamOf io)
          (fun output => ∃ digits, Encodes hash.bytes digits ∧ output =
            (match kind with | .sha1 => "SHA1(\"" | .sha256 => "SHA256(\"").toUTF8.toList ++
              digits ++ "\")".toUTF8.toList)
          result

theorem ShowCorrectReasonable_weaken : ShowCorrect → ShowCorrectReasonable := by
  intro h allocation initial kind hash io failures _ hn
  apply h allocation initial kind hash io failures hn

end JuliaLean.Proofs.base.loading.Models1Group9.SHAIO

namespace JuliaLean.Proofs.base.loading.Models1Group9.SHAString
open JuliaLean
open JuliaLean.base.loading
open JuliaLean.base.loading.Models1Group9.SHAString
open JuliaLean.base.strings.string (StringAllocationOutcome)

def StringCorrectReasonable : Prop :=
  ∀ (allocation : Nat → StringAllocationOutcome) (initial : Nat → JuliaLean.base.pointer.Byte)
      (n : Nat) (hash : SHA n),
    JuliaLean.Reasonable.ReasonableInt n →
    (JuliaLean.Reasonable.ReasonableInt hash.bytes.length ∧ ∀ byte ∈ hash.bytes, JuliaLean.Reasonable.ReasonableInt byte.toNat) →
    (n = 20 ∨ n = 32) → hash.bytes.length = n →
    match allocation (2 * n) with
    | .allocated => ∃ output,
        stringDigest allocation initial hash = .ok output ∧ Encodes hash.bytes output.bytes
    | .outOfMemory => stringDigest allocation initial hash = .error .outOfMemory

theorem StringCorrectReasonable_weaken : StringCorrect → StringCorrectReasonable := by
  intro h allocation initial n hash _ _ hn hbytes
  apply h allocation initial n hash hn hbytes

end JuliaLean.Proofs.base.loading.Models1Group9.SHAString

namespace JuliaLean.Proofs.base.loading.Models1Group9.SHAIO
open JuliaLean JuliaLean.Reasonable
open JuliaLean.base.loading
open JuliaLean.base.loading.Models1Group9.SHAIO
open JuliaLean.base.show

private theorem hexTableValue :
    ∀ digit : Fin 16,
      digitValue (hexDigit (JInt.wrap .i64 (Int.ofNat (digit.val + 1)))) =
        some digit.val := by
  decide

private theorem byteHexBounds (byte : UInt8) :
    byte.toNat / 16 < 16 ∧ byte.toNat % 16 < 16 := by
  have h := byte.toNat_lt
  have hm := Nat.mod_lt byte.toNat (by decide : 0 < 16)
  omega

private theorem byteHexRecombine (byte : UInt8) :
    byte.toNat = 16 * (byte.toNat / 16) + byte.toNat % 16 := by
  omega

private def hexPair (byte : UInt8) : List UInt8 :=
  [hexDigit (JInt.wrap .i64 (Int.ofNat (byte.toNat / 16 + 1))),
   hexDigit (JInt.wrap .i64 (Int.ofNat (byte.toNat % 16 + 1)))]

private def hexOutput (bytes : List UInt8) : List UInt8 :=
  bytes.flatMap hexPair

private theorem hexOutputLength (bytes : List UInt8) :
    (hexOutput bytes).length = 2 * bytes.length := by
  induction bytes with
  | nil => rfl
  | cons byte bytes ih =>
      simp only [hexOutput, List.flatMap_cons, hexPair, List.cons_append,
        List.nil_append, List.length_cons] at *
      omega

private theorem hexOutputAt (bytes : List UInt8) (index : Nat) (byte : UInt8)
    (h : bytes[index]? = some byte) :
    ∃ high low highValue lowValue,
      (hexOutput bytes)[2 * index]? = some high ∧
      (hexOutput bytes)[2 * index + 1]? = some low ∧
      digitValue high = some highValue ∧ digitValue low = some lowValue ∧
      byte.toNat = 16 * highValue + lowValue := by
  induction bytes generalizing index with
  | nil => simp at h
  | cons first rest ih =>
      cases index with
      | zero =>
          have he : first = byte := Option.some.inj h
          subst first
          refine ⟨_, _, byte.toNat / 16, byte.toNat % 16, rfl, rfl, ?_, ?_, ?_⟩
          · exact hexTableValue ⟨_, (byteHexBounds byte).1⟩
          · exact hexTableValue ⟨_, (byteHexBounds byte).2⟩
          · exact byteHexRecombine byte
      | succ index =>
          have hrest : rest[index]? = some byte := h
          obtain ⟨high, low, highValue, lowValue, hh, hl, hd, he, hv⟩ :=
            ih index hrest
          refine ⟨high, low, highValue, lowValue, ?_, ?_, hd, he, hv⟩
          · simpa only [hexOutput, List.flatMap_cons, hexPair,
              List.cons_append, List.nil_append, Nat.succ_eq_add_one, Nat.mul_add,
              Nat.mul_one, Nat.add_assoc, List.getElem?_cons_succ] using hh
          · simpa only [hexOutput, List.flatMap_cons, hexPair,
              List.cons_append, List.nil_append, Nat.succ_eq_add_one, Nat.mul_add,
              Nat.mul_one, Nat.add_assoc, List.getElem?_cons_succ] using hl

private theorem hexOutputEncodes (bytes : List UInt8) :
    Encodes bytes (hexOutput bytes) := by
  exact ⟨hexOutputLength bytes, hexOutputAt bytes⟩

private theorem wrapI64 (x : Int)
    (h : -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807) : wrapInt .i64 x = x :=
  wrapInt_of_inRange .i64 x (by
    change (-9223372036854775808 : Int) ≤ x ∧ x ≤ 9223372036854775807
    exact h)

private theorem wrapU64 (x : Int)
    (h : 0 ≤ x ∧ x ≤ 18446744073709551615) : wrapInt .u64 x = x :=
  wrapInt_of_inRange .u64 x (by
    change (0 : Int) ≤ x ∧ x ≤ 18446744073709551615
    exact h)

/-- The installed shift/mask table indices, as the mathematical nibble positions. -/
private theorem hexIndices (byte : UInt8) :
    JuliaLean.base.strings.util.hexHighIndex byte =
        JInt.wrap .i64 (Int.ofNat (byte.toNat / 16 + 1)) ∧
      JuliaLean.base.strings.util.hexLowIndex byte =
        JInt.wrap .i64 (Int.ofNat (byte.toNat % 16 + 1)) := by
  have high : (byte >>> 4).toNat = byte.toNat / 16 := by
    rw [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow] <;> rfl
  have low : (byte &&& 0xf).toNat = byte.toNat % 16 := by
    rw [UInt8.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 4
  constructor
  · unfold JuliaLean.base.strings.util.hexHighIndex JuliaLean.base.strings.basic.int JInt.lit
    rw [high]
    apply congrArg (JInt.wrap .i64)
    change (1 : Int) + (byte.toNat / 16 : Nat) = ((byte.toNat / 16 + 1 : Nat) : Int)
    rw [Int.natCast_add, Int.add_comm] <;> rfl
  · unfold JuliaLean.base.strings.util.hexLowIndex JuliaLean.base.strings.basic.int JInt.lit
    rw [low]
    apply congrArg (JInt.wrap .i64)
    change (1 : Int) + (byte.toNat % 16 : Nat) = ((byte.toNat % 16 + 1 : Nat) : Int)
    rw [Int.natCast_add, Int.add_comm] <;> rfl

private theorem tupleAtEnd (bytes : List UInt8) (index : Int)
    (h : index = ((bytes.length + 1 : Nat) : Int)) :
    JuliaLean.base.tuple.iterateTuple bytes index = none := by
  have hout : ¬(1 ≤ index ∧ index ≤ (bytes.length : Int)) := by omega
  unfold JuliaLean.base.tuple.iterateTuple
  rw [if_neg hout]

private theorem tupleAtCons («prefix» : List UInt8) (byte : UInt8) (rest : List UInt8)
    (index : Int) (h : index = ((«prefix».length + 1 : Nat) : Int)) :
    JuliaLean.base.tuple.iterateTuple («prefix» ++ byte :: rest) index =
      some (byte, index + 1) := by
  have bounds : 1 ≤ index ∧ index ≤ ((«prefix» ++ byte :: rest).length : Int) := by
    simp only [List.length_append, List.length_cons]
    omega
  have offset : (index - 1).toNat = «prefix».length := by omega
  unfold JuliaLean.base.tuple.iterateTuple
  rw [if_pos bounds, offset, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero] <;> rfl


end JuliaLean.Proofs.base.loading.Models1Group9.SHAIO

namespace JuliaLean.Proofs.base.loading.Models1Group9.SHAString
open JuliaLean JuliaLean.Reasonable
open JuliaLean.base.loading
open JuliaLean.base.loading.Models1Group9.SHAString
open JuliaLean.base.strings.string (StringAllocationOutcome)

private theorem digestAllocation40Dependency
    (allocation : Nat → StringAllocationOutcome) (initial : Nat → JuliaLean.base.pointer.Byte) :
    allocateStorage allocation initial (JInt.wrap .i64 40) =
      allocateStorage (fun _ => allocation 40) initial (JInt.wrap .i64 40) := by
  rfl

private theorem digestAllocation64Dependency
    (allocation : Nat → StringAllocationOutcome) (initial : Nat → JuliaLean.base.pointer.Byte) :
    allocateStorage allocation initial (JInt.wrap .i64 64) =
      allocateStorage (fun _ => allocation 64) initial (JInt.wrap .i64 64) := by
  rfl

private theorem digestAllocationRefused40
    (allocation : Nat → StringAllocationOutcome) (initial : Nat → JuliaLean.base.pointer.Byte)
    (h : allocation 40 = .outOfMemory) :
    allocateStorage allocation initial (JInt.wrap .i64 40) = .error .outOfMemory := by
  rw [digestAllocation40Dependency, h] <;> rfl

private theorem digestAllocationRefused64
    (allocation : Nat → StringAllocationOutcome) (initial : Nat → JuliaLean.base.pointer.Byte)
    (h : allocation 64 = .outOfMemory) :
    allocateStorage allocation initial (JInt.wrap .i64 64) = .error .outOfMemory := by
  rw [digestAllocation64Dependency, h] <;> rfl


end JuliaLean.Proofs.base.loading.Models1Group9.SHAString

namespace JuliaLean.Proofs.base.loading.Models1Group9.SHAIO
open JuliaLean
open JuliaLean.base.loading.Models1Group9.SHAIO

/-- One installed ASCII `Char(::UInt8)` conversion, after its range test. -/
private theorem toCharAscii (byte : UInt8)
    (h : JuliaLean.base.char.isAsciiSmall (JInt.wrap .u8 (byte.toNat : Int)) = true) :
    toChar byte = .ok (JuliaLean.base.char.shl32
      (JuliaLean.base.char.smallBitsUInt32 (JInt.wrap .u8 (byte.toNat : Int))) 24) := by
  simp only [toChar, JuliaLean.base.char.charOfInteger,
    JuliaLean.base.char.char_SmallInteger, h, if_true]

private theorem hexTableAscii : ∀ digit : Fin 16,
    JuliaLean.base.char.isAsciiSmall
      (JInt.wrap .u8 ((hexDigit (JInt.wrap .i64 (Int.ofNat (digit.val + 1)))).toNat : Int)) =
        true := by
  decide +kernel

private theorem hexTableBits : ∀ digit : Fin 16,
    JuliaLean.base.char.shl32 (JuliaLean.base.char.smallBitsUInt32
        (JInt.wrap .u8 ((hexDigit (JInt.wrap .i64 (Int.ofNat (digit.val + 1)))).toNat : Int)))
        24 =
      JuliaLean.base.strings.io.asciiLit
        (UInt32.ofNat (if digit.val < 10 then 48 + digit.val else 87 + digit.val)) := by
  decide +kernel

private theorem hexTableCharacter (digit : Fin 16) :
    toChar (hexDigit (JInt.wrap .i64 (Int.ofNat (digit.val + 1)))) =
      .ok (JuliaLean.base.strings.io.asciiLit
        (UInt32.ofNat (if digit.val < 10 then 48 + digit.val else 87 + digit.val))) := by
  rw [toCharAscii _ (hexTableAscii digit), hexTableBits digit]

private theorem hexTableCharacterBytes :
    ∀ digit : Fin 16,
      JuliaLean.base.strings.io.charUtf8Bytes
        (JuliaLean.base.strings.io.asciiLit
          (UInt32.ofNat (if digit.val < 10 then 48 + digit.val else 87 + digit.val))) =
        [hexDigit (JInt.wrap .i64 (Int.ofNat (digit.val + 1)))] := by
  decide


end JuliaLean.Proofs.base.loading.Models1Group9.SHAIO

namespace JuliaLean.Proofs.base.loading.Models1Group9.SHAIO
open JuliaLean
open JuliaLean.base.loading.Models1Group9.SHAIO
open JuliaLean.base.pointer (Byte)
open JuliaLean.base.strings.string (JString StringAllocationOutcome)

private theorem showByteList (bytes : ByteArray) : bytes.toList = bytes.data.toList := by
  have loop : ∀ (index : Nat) (acc : List UInt8),
      ByteArray.toList.loop bytes index acc = acc.reverse ++ bytes.data.toList.drop index := by
    intro index acc
    fun_induction ByteArray.toList.loop bytes index acc with
    | case1 index acc h ih =>
        rw [ih, List.reverse_cons, List.append_assoc]
        have hsize : index < bytes.data.toList.length := h
        rw [List.drop_eq_getElem_cons hsize]
        simp only [List.singleton_append, Array.getElem_toList]
        congr 2
        cases bytes with
        | mk data => exact getElem!_pos data index h
    | case2 index acc h =>
        have hsize : bytes.data.toList.length ≤ index := Nat.le_of_not_gt h
        rw [List.drop_eq_nil_of_le hsize, List.append_nil]
  unfold ByteArray.toList
  rw [loop] <;> rfl

private theorem showPrefixBytesSha1 :
    Kind.sha1.prefix.toUTF8.toList = ([83, 72, 65, 49, 40, 34] : List UInt8) := by
  simp only [Kind.prefix, String.toUTF8_eq_toByteArray, showByteList] <;> rfl

private theorem showPrefixBytesSha256 :
    Kind.sha256.prefix.toUTF8.toList = ([83, 72, 65, 50, 53, 54, 40, 34] : List UInt8) := by
  simp only [Kind.prefix, String.toUTF8_eq_toByteArray, showByteList] <;> rfl

private theorem showPrefixSha1Dependency
    (allocation : Nat → StringAllocationOutcome) (initial : Nat → Byte) :
    buildPrefix allocation initial .sha1 =
      buildPrefix (fun _ => allocation 6) initial .sha1 := by
  rfl

private theorem showPrefixSha256Dependency
    (allocation : Nat → StringAllocationOutcome) (initial : Nat → Byte) :
    buildPrefix allocation initial .sha256 =
      buildPrefix (fun _ => allocation 8) initial .sha256 := by
  rfl

set_option maxRecDepth 16384 in
private theorem showPrefixSha1
    (allocation : Nat → StringAllocationOutcome) (initial : Nat → Byte) :
    buildPrefix allocation initial .sha1 =
      match allocation 6 with
      | .outOfMemory => .error .outOfMemory
      | .allocated => .ok (⟨[83, 72, 65, 49, 40, 34], by decide⟩ : JString) := by
  rw [showPrefixSha1Dependency]
  cases h : allocation 6 <;>
    simp only [h] <;>
    simp! [buildPrefix, prefixBuilder, JuliaLean.base.strings.basic.concat,
      JuliaLean.base.strings.substring.stringRestricted,
      JuliaLean.base.strings.substring.buildString, allocatePrefix,
      JuliaLean.base.loading.Models1Group9.SHAString.allocateStorage,
      JuliaLean.base.strings.string.stringN, Bind.bind, Except.bind, Pure.pure,
      Except.pure] <;> rfl

set_option maxRecDepth 16384 in
private theorem showPrefixSha256
    (allocation : Nat → StringAllocationOutcome) (initial : Nat → Byte) :
    buildPrefix allocation initial .sha256 =
      match allocation 8 with
      | .outOfMemory => .error .outOfMemory
      | .allocated => .ok (⟨[83, 72, 65, 50, 53, 54, 40, 34], by decide⟩ : JString) := by
  rw [showPrefixSha256Dependency]
  cases h : allocation 8 <;>
    simp only [h] <;>
    simp! [buildPrefix, prefixBuilder, JuliaLean.base.strings.basic.concat,
      JuliaLean.base.strings.substring.stringRestricted,
      JuliaLean.base.strings.substring.buildString, allocatePrefix,
      JuliaLean.base.loading.Models1Group9.SHAString.allocateStorage,
      JuliaLean.base.strings.string.stringN, Bind.bind, Except.bind, Pure.pure,
      Except.pure] <;> rfl

private theorem showPrefixOutcomeSha1
    (allocation : Nat → StringAllocationOutcome) (initial : Nat → Byte) :
    match allocation 6 with
    | .outOfMemory => buildPrefix allocation initial .sha1 = .error .outOfMemory
    | .allocated => ∃ «prefix» : JString,
        buildPrefix allocation initial .sha1 = .ok «prefix» ∧
        «prefix».bytes = Kind.sha1.prefix.toUTF8.toList := by
  rw [showPrefixSha1]
  cases allocation 6 with
  | outOfMemory => rfl
  | allocated => exact ⟨_, rfl, showPrefixBytesSha1.symm⟩

private theorem showPrefixOutcomeSha256
    (allocation : Nat → StringAllocationOutcome) (initial : Nat → Byte) :
    match allocation 8 with
    | .outOfMemory => buildPrefix allocation initial .sha256 = .error .outOfMemory
    | .allocated => ∃ «prefix» : JString,
        buildPrefix allocation initial .sha256 = .ok «prefix» ∧
        «prefix».bytes = Kind.sha256.prefix.toUTF8.toList := by
  rw [showPrefixSha256]
  cases allocation 8 with
  | outOfMemory => rfl
  | allocated => exact ⟨_, rfl, showPrefixBytesSha256.symm⟩


end JuliaLean.Proofs.base.loading.Models1Group9.SHAIO

namespace JuliaLean.Proofs.base.loading.Models1Group9.SHAString
open JuliaLean
open JuliaLean.base.loading
open JuliaLean.base.loading.Models1Group9.SHAString
open JuliaLean.base.pointer (Byte ByteHeap Ptr)
open JuliaLean.base.strings.string (StringAllocationOutcome)
open JuliaLean.Proofs.base.loading.Models1Group9.SHAIO

private theorem jvalAdd {t : IntTy} (a b : JInt t) : (a + b).val = wrapInt t (a.val + b.val) :=
  rfl

private theorem jvalSub {t : IntTy} (a b : JInt t) : (a - b).val = wrapInt t (a.val - b.val) :=
  rfl

private theorem jvalMul {t : IntTy} (a b : JInt t) : (a * b).val = wrapInt t (a.val * b.val) :=
  rfl

private theorem jvalWrap (t : IntTy) (x : Int) : (JInt.wrap t x).val = wrapInt t x := rfl

private theorem jvalLit (t : IntTy) (x : Int) : (JInt.lit t x).val = wrapInt t x := rfl

private theorem jvalInt (x : Int) :
    (JuliaLean.base.strings.basic.int x).val = wrapInt .i64 x := rfl

private theorem okBind {ε α β : Type} (x : α) (f : α → Except ε β) :
    (Except.ok x >>= f) = f x := rfl

private theorem errorBind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl

private abbrev shaHigh (byte : UInt8) : UInt8 :=
  JuliaLean.base.loading.Models1Group9.SHAIO.hexDigit
    (JuliaLean.base.strings.util.hexHighIndex byte)

private abbrev shaLow (byte : UInt8) : UInt8 :=
  JuliaLean.base.loading.Models1Group9.SHAIO.hexDigit
    (JuliaLean.base.strings.util.hexLowIndex byte)

private def shaDigits (bytes : List UInt8) : List UInt8 :=
  bytes.flatMap (fun byte => [shaHigh byte, shaLow byte])

private theorem shaDigitPair (byte : UInt8) : [shaHigh byte, shaLow byte] = hexPair byte := by
  have h := hexIndices byte
  simp only [shaHigh, shaLow, hexPair, h.1, h.2]

private theorem shaDigitsEq (bytes : List UInt8) : shaDigits bytes = hexOutput bytes := by
  induction bytes with
  | nil => simp only [shaDigits, hexOutput, List.flatMap_nil]
  | cons byte rest ih =>
      show [shaHigh byte, shaLow byte] ++ shaDigits rest = hexPair byte ++ hexOutput rest
      rw [shaDigitPair, ih]

private theorem shaDigitsLength (bytes : List UInt8) : (shaDigits bytes).length = 2 * bytes.length := by
  rw [shaDigitsEq]
  exact hexOutputLength bytes

/-- One installed byte store into the fresh String heap at a logical address. -/
private def storeAt (storage : Storage) (address : Nat) (byte : UInt8) : Storage :=
  let heap := shaHeapWrite storage.heap address (JInt.wrap .u8 (Int.ofNat byte.toNat))
  ⟨stringView heap storage.string.bytes.length storage.string.small, heap⟩

private theorem storeAtLength (storage : Storage) (address : Nat) (byte : UInt8) :
    (storeAt storage address byte).string.bytes.length = storage.string.bytes.length := by
  simp only [storeAt, stringView, List.length_map, List.length_range]

private def fillFrom (storage : Storage) (index : Nat) : List UInt8 → Storage
  | [] => storage
  | byte :: rest =>
      fillFrom (storeAt (storeAt storage (2 * index + 1) (shaHigh byte))
        (2 * index + 2) (shaLow byte)) (index + 1) rest

private theorem fillFromLength (storage : Storage) (index : Nat) (bytes : List UInt8) :
    (fillFrom storage index bytes).string.bytes.length = storage.string.bytes.length := by
  induction bytes generalizing storage index with
  | nil => rfl
  | cons byte rest ih =>
      simp only [fillFrom, ih, storeAtLength]

private theorem fillFromHeap (storage : Storage) (index : Nat) (bytes : List UInt8) :
    (fillFrom storage index bytes).heap =
      shaWriteAll storage.heap (2 * index + 1) (shaDigits bytes) := by
  induction bytes generalizing storage index with
  | nil => rfl
  | cons byte rest ih =>
      simp only [fillFrom]
      rw [ih]
      have hnext : 2 * (index + 1) + 1 = 2 * index + 1 + 1 + 1 := by omega
      rw [hnext]
      rfl

private def shaIsView (storage : Storage) : Prop :=
  ∀ index, index < storage.string.bytes.length →
    storage.string.bytes[index]? =
      some (UInt8.ofNat (storage.heap.readByte (1 + index)).val.toNat)

private theorem shaFreshView (heap : ByteHeap) (size : Nat) (small : size < 2 ^ 62) :
    shaIsView ⟨stringView heap size small, heap⟩ := by
  intro index hi
  simp only [stringView, List.length_map, List.length_range] at hi
  simp [stringView, hi]

private theorem storeAtView (storage : Storage) (address : Nat) (byte : UInt8) :
    shaIsView (storeAt storage address byte) := by
  exact shaFreshView _ _ _

private theorem fillFromView (storage : Storage) (index : Nat) (bytes : List UInt8)
    (hview : shaIsView storage) : shaIsView (fillFrom storage index bytes) := by
  induction bytes generalizing storage index with
  | nil => exact hview
  | cons byte rest ih =>
      exact ih _ _ (storeAtView _ _ _)

private theorem fillBytes (storage : Storage) (bytes : List UInt8)
    (hwidth : bytes.length ≤ 32) (hsize : storage.string.bytes.length = 2 * bytes.length)
    (hview : shaIsView storage) :
    (fillFrom storage 0 bytes).string.bytes = shaDigits bytes := by
  have hlength := fillFromLength storage 0 bytes
  have hdigits := shaDigitsLength bytes
  have hheap := fillFromHeap storage 0 bytes
  have finalView := fillFromView storage 0 bytes hview
  apply List.ext_getElem?
  intro index
  by_cases hi : index < (shaDigits bytes).length
  · have hfinal : index < (fillFrom storage 0 bytes).string.bytes.length := by omega
    let byte := (shaDigits bytes)[index]'hi
    have hbyte : (shaDigits bytes)[index]? = some byte := List.getElem?_eq_getElem hi
    rw [finalView index hfinal, hheap]
    rw [shaWriteAllAt _ 1 index _ byte (by omega) hbyte, shaCopiedByte]
    exact hbyte.symm
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private def shaFresh (initial : Nat → Byte) (size : Nat) (small : size < 2 ^ 62) : Storage :=
  let heap : ByteHeap :=
    { byteAt := fun address => if address == size + 1 then JInt.wrap .u8 0 else initial address
      validByte := fun address => decide (1 ≤ address ∧ address ≤ size + 1) }
  ⟨stringView heap size small, heap⟩

private theorem shaFreshLength (initial : Nat → Byte) (size : Nat) (small : size < 2 ^ 62) :
    (shaFresh initial size small).string.bytes.length = size := by
  simp only [shaFresh, stringView, List.length_map, List.length_range]

private theorem shaFreshIsView (initial : Nat → Byte) (size : Nat) (small : size < 2 ^ 62) :
    shaIsView (shaFresh initial size small) := shaFreshView _ _ _

private theorem shaAllocated40 (allocation : Nat → StringAllocationOutcome)
    (initial : Nat → Byte) (ha : allocation 40 = .allocated) :
    allocateStorage allocation initial (JInt.wrap .i64 40) =
      .ok (shaFresh initial 40 (by decide)) := by
  rw [digestAllocation40Dependency, ha] <;> rfl

private theorem shaAllocated64 (allocation : Nat → StringAllocationOutcome)
    (initial : Nat → Byte) (ha : allocation 64 = .allocated) :
    allocateStorage allocation initial (JInt.wrap .i64 64) =
      .ok (shaFresh initial 64 (by decide)) := by
  rw [digestAllocation64Dependency, ha] <;> rfl

/-- `pointer(str)` of every digest String storage, at its logical origin. -/
private def onePointer : Ptr Byte := ⟨JInt.wrap .u64 1⟩

private theorem storagePointerOne (storage : Storage) : storagePointer storage = onePointer := rfl

private theorem storeDigitAt (storage : Storage) (byte : UInt8) (index : JInt64) (k : Nat)
    (hk : index.val = (k : Int)) (hpos : 1 ≤ k) (hsmall : k ≤ 64) :
    storeDigit storage onePointer byte index = .ok (storeAt storage k byte) := by
  have one64 : wrapInt .i64 1 = 1 := wrapI64 1 (by omega)
  have oneU : wrapInt .u64 1 = 1 := wrapU64 1 (by omega)
  have e1 : wrapInt .i64 ((k : Int) - 1) = (k : Int) - 1 := wrapI64 _ (by omega)
  have e2 : wrapInt .u64 ((k : Int) - 1) = (k : Int) - 1 := wrapU64 _ (by omega)
  have e3 : wrapInt .u64 (1 + ((k : Int) - 1)) = 1 + ((k : Int) - 1) := wrapU64 _ (by omega)
  have haddr :
      (JuliaLean.base.pointer.indexedPointer byteCodec onePointer index).address.val.toNat = k := by
    simp only [JuliaLean.base.pointer.indexedPointer, JuliaLean.base.pointer.addPtrBytes,
      JuliaLean.base.pointer.int64ToUInt64, onePointer, byteCodec,
      JuliaLean.base.pointer.oneI64, JuliaLean.base.pointer.i64, jvalAdd, jvalMul, jvalSub,
      jvalWrap, jvalLit, one64, oneU, hk, Int.one_mul, e1, e2, e3]
    omega
  have hrun : storeDigit storage onePointer byte index =
      .ok ⟨stringView (storage.heap.writeBytes
            (JuliaLean.base.pointer.indexedPointer byteCodec onePointer index).address.val.toNat
            [JInt.wrap .u8 (Int.ofNat byte.toNat)])
          storage.string.bytes.length storage.string.small,
        storage.heap.writeBytes
          (JuliaLean.base.pointer.indexedPointer byteCodec onePointer index).address.val.toNat
          [JInt.wrap .u8 (Int.ofNat byte.toNat)]⟩ := rfl
  rw [hrun, haddr] <;> rfl

private def stateCounter : Option (JInt64 × JInt64) → JInt64
  | none => JInt.lit .i64 1
  | some (counter, _) => counter

private def stateTuple : Option (JInt64 × JInt64) → JInt64
  | none => JInt.wrap .i64 1
  | some (_, tuple) => tuple

/-- Enumerate's counter and tuple state both point at the next one-based element. -/
private def StateAt (count : Nat) (state : Option (JInt64 × JInt64)) : Prop :=
  (stateCounter state).val = ((count + 1 : Nat) : Int) ∧
    (stateTuple state).val = ((count + 1 : Nat) : Int)

private theorem stateStart : StateAt ([] : List UInt8).length none := by
  have one64 : wrapInt .i64 1 = 1 := wrapI64 1 (by omega)
  refine ⟨?_, ?_⟩
  · show wrapInt .i64 1 = _
    rw [one64] <;> rfl
  · show wrapInt .i64 1 = _
    rw [one64] <;> rfl

private theorem stateNext («prefix» : List UInt8) (byte : UInt8)
    (state : Option (JInt64 × JInt64)) (hstate : StateAt «prefix».length state)
    (hsmall : «prefix».length + 1 ≤ 64) :
    StateAt («prefix» ++ [byte]).length
      (some (stateCounter state + JInt.lit .i64 1,
        JInt.wrap .i64 ((stateTuple state).val + 1))) := by
  have one64 : wrapInt .i64 1 = 1 := wrapI64 1 (by omega)
  have hnext : wrapInt .i64 (((«prefix».length + 1 : Nat) : Int) + 1) =
      ((«prefix».length + 1 : Nat) : Int) + 1 := wrapI64 _ (by omega)
  have hlen : ((((«prefix» ++ [byte]).length + 1 : Nat)) : Int) =
      ((«prefix».length + 1 : Nat) : Int) + 1 := by
    simp only [List.length_append, List.length_singleton]
    omega
  refine ⟨?_, ?_⟩
  · show (stateCounter state + JInt.lit .i64 1).val = _
    rw [jvalAdd, jvalLit, one64, hstate.1, hnext, hlen]
  · show (JInt.wrap .i64 ((stateTuple state).val + 1)).val = _
    rw [jvalWrap, hstate.2, hnext, hlen]

private theorem enumerateAt (bytes : List UInt8) (state : Option (JInt64 × JInt64)) :
    JuliaLean.base.iterators.iterateEnumerate tupleIterate
        (JuliaLean.base.iterators.enumerateModel bytes) state =
      ((tupleIterate bytes (some (stateTuple state))) >>= fun result =>
        match result with
        | none => pure none
        | some (x, next) =>
            pure (some ((stateCounter state, x), (stateCounter state + JInt.lit .i64 1, next)))) := by
  cases state with
  | none =>
      simp only [JuliaLean.base.iterators.iterateEnumerate, JuliaLean.base.iterators.enumerateModel,
        stateCounter, stateTuple, tupleIterate, Option.getD_none, Option.getD_some,
        Bind.bind, Except.bind] <;>
        generalize Option.map (fun p : UInt8 × Int => (p.1, JInt.wrap .i64 p.2))
          (JuliaLean.base.tuple.iterateTuple bytes (JInt.wrap .i64 1).val) = result <;>
        rcases result with _ | ⟨x, next⟩ <;> rfl
  | some pair =>
      obtain ⟨counter, tuple⟩ := pair
      simp only [JuliaLean.base.iterators.iterateEnumerate, JuliaLean.base.iterators.enumerateModel,
        stateCounter, stateTuple, Bind.bind, Except.bind]
      generalize tupleIterate bytes (some tuple) = result
      rcases result with e | (_ | ⟨x, next⟩) <;> rfl

private theorem tupleIterateCons («prefix» rest : List UInt8) (byte : UInt8) (tuple : JInt64)
    (h : tuple.val = ((«prefix».length + 1 : Nat) : Int)) :
    tupleIterate («prefix» ++ byte :: rest) (some tuple) =
      .ok (some (byte, JInt.wrap .i64 (tuple.val + 1))) := by
  show Except.ok ((JuliaLean.base.tuple.iterateTuple («prefix» ++ byte :: rest) tuple.val).map _) = _
  rw [tupleAtCons «prefix» byte rest tuple.val h] <;> rfl

private theorem tupleIterateEnd (bytes : List UInt8) (tuple : JInt64)
    (h : tuple.val = ((bytes.length + 1 : Nat) : Int)) :
    tupleIterate bytes (some tuple) = .ok none := by
  show Except.ok ((JuliaLean.base.tuple.iterateTuple bytes tuple.val).map _) = _
  rw [tupleAtEnd bytes tuple.val h] <;> rfl

private theorem stepsCons («prefix» rest : List UInt8) (byte : UInt8)
    (state : Option (JInt64 × JInt64)) (hstate : StateAt «prefix».length state) (fuel : Nat) :
    enumeratedSteps («prefix» ++ byte :: rest) state (fuel + 1) =
      .yield (stateCounter state, byte)
        (stateCounter state + JInt.lit .i64 1, JInt.wrap .i64 ((stateTuple state).val + 1))
        (fun next => enumeratedSteps («prefix» ++ byte :: rest) (some next) fuel) := by
  have hstep : JuliaLean.base.iterators.iterateEnumerate tupleIterate
      (JuliaLean.base.iterators.enumerateModel («prefix» ++ byte :: rest)) state =
      .ok (some ((stateCounter state, byte),
        (stateCounter state + JInt.lit .i64 1, JInt.wrap .i64 ((stateTuple state).val + 1)))) := by
    rw [enumerateAt, tupleIterateCons «prefix» rest byte (stateTuple state) hstate.2] <;> rfl
  simp only [enumeratedSteps, hstep]

private theorem stepsEnd (bytes : List UInt8) (state : Option (JInt64 × JInt64))
    (hstate : StateAt bytes.length state) (fuel : Nat) :
    enumeratedSteps bytes state (fuel + 1) = .done := by
  have hstep : JuliaLean.base.iterators.iterateEnumerate tupleIterate
      (JuliaLean.base.iterators.enumerateModel bytes) state = .ok none := by
    rw [enumerateAt, tupleIterateEnd bytes (stateTuple state) hstate.2] <;> rfl
  simp only [enumeratedSteps, hstep]

private theorem storeIndexHigh (counter : JInt64) (n : Nat)
    (hc : counter.val = ((n + 1 : Nat) : Int)) (hn : n ≤ 31) :
    (JuliaLean.base.strings.basic.int 2 * counter - JuliaLean.base.strings.basic.int 1).val =
      ((2 * n + 1 : Nat) : Int) := by
  have e2 : wrapInt .i64 2 = 2 := wrapI64 2 (by omega)
  have e1 : wrapInt .i64 1 = 1 := wrapI64 1 (by omega)
  have em : wrapInt .i64 (2 * ((n + 1 : Nat) : Int)) = 2 * ((n + 1 : Nat) : Int) :=
    wrapI64 _ (by omega)
  have es : wrapInt .i64 (2 * ((n + 1 : Nat) : Int) - 1) = 2 * ((n + 1 : Nat) : Int) - 1 :=
    wrapI64 _ (by omega)
  simp only [jvalSub, jvalMul, jvalInt, hc, e2, e1, em, es]
  omega

private theorem storeIndexLow (counter : JInt64) (n : Nat)
    (hc : counter.val = ((n + 1 : Nat) : Int)) (hn : n ≤ 31) :
    (JuliaLean.base.strings.basic.int 2 * counter).val = ((2 * n + 2 : Nat) : Int) := by
  have e2 : wrapInt .i64 2 = 2 := wrapI64 2 (by omega)
  have em : wrapInt .i64 (2 * ((n + 1 : Nat) : Int)) = 2 * ((n + 1 : Nat) : Int) :=
    wrapI64 _ (by omega)
  simp only [jvalMul, jvalInt, hc, e2, em]
  omega

private theorem storeYield (allocation : Nat → StringAllocationOutcome) (initial : Nat → Byte)
    (storage : Storage) (i : JInt64) (byte : UInt8) (s : JInt64 × JInt64)
    (rest : (JInt64 × JInt64) →
      JuliaLean.base.strings.basic.IterSteps (JInt64 × UInt8) (JInt64 × JInt64) Strings.SErr) :
    JuliaLean.base.strings.util.bytes2hexStore (encodingOps allocation initial) onePointer
      (.yield (i, byte) s rest) storage =
      (storeDigit storage onePointer (shaHigh byte)
          (JuliaLean.base.strings.basic.int 2 * i - JuliaLean.base.strings.basic.int 1) >>= fun str =>
        storeDigit str onePointer (shaLow byte) (JuliaLean.base.strings.basic.int 2 * i) >>= fun str =>
          JuliaLean.base.strings.util.bytes2hexStore (encodingOps allocation initial)
            onePointer (rest s) str) := by
  have hhex (index : JInt64) : (encodingOps allocation initial).hexChar index =
      JuliaLean.base.loading.Models1Group9.SHAIO.hexDigit index := rfl
  simp only [JuliaLean.base.strings.util.bytes2hexStore, hhex,
    show (encodingOps allocation initial).store = storeDigit from rfl, shaHigh, shaLow]

/-- The installed enumerate/store loop, one tuple element at a time. -/
private theorem storeLoop (allocation : Nat → StringAllocationOutcome) (initial : Nat → Byte)
    («prefix» rest : List UInt8) (storage : Storage) (state : Option (JInt64 × JInt64))
    (hstate : StateAt «prefix».length state) (hsmall : («prefix» ++ rest).length ≤ 32) :
    JuliaLean.base.strings.util.bytes2hexStore (encodingOps allocation initial) onePointer
        (enumeratedSteps («prefix» ++ rest) state (rest.length + 1)) storage =
      .ok (fillFrom storage «prefix».length rest) := by
  induction rest generalizing «prefix» storage state with
  | nil =>
      have hend := stepsEnd («prefix» ++ []) state
        (by rw [List.append_nil]; exact hstate) ([] : List UInt8).length
      rw [hend] <;> rfl
  | cons byte rest ih =>
      have hlen : «prefix».length + (rest.length + 1) ≤ 32 := by
        simpa only [List.length_append, List.length_cons] using hsmall
      have hsteps := stepsCons «prefix» rest byte state hstate (rest.length + 1)
      have high := storeDigitAt storage (shaHigh byte) _ (2 * «prefix».length + 1)
        (storeIndexHigh (stateCounter state) «prefix».length hstate.1 (by omega))
        (by omega) (by omega)
      have low := storeDigitAt (storeAt storage (2 * «prefix».length + 1) (shaHigh byte))
        (shaLow byte) _ (2 * «prefix».length + 2)
        (storeIndexLow (stateCounter state) «prefix».length hstate.1 (by omega))
        (by omega) (by omega)
      have next := ih («prefix» ++ [byte])
        (storeAt (storeAt storage (2 * «prefix».length + 1) (shaHigh byte))
          (2 * «prefix».length + 2) (shaLow byte))
        _ (stateNext «prefix» byte state hstate (by omega))
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hsmall)
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append,
        List.length_singleton] at next
      rw [List.length_cons, hsteps]
      rw [storeYield, high, okBind, low, okBind, next] <;> rfl

private theorem encIsUInt8 (allocation : Nat → StringAllocationOutcome) (initial : Nat → Byte)
    (bytes : List UInt8) : (encodingOps allocation initial).isUInt8Iterator bytes = true := rfl

private theorem encAllocate (allocation : Nat → StringAllocationOutcome) (initial : Nat → Byte)
    (size : JInt64) :
    (encodingOps allocation initial).allocate size = allocateStorage allocation initial size := rfl

private theorem encPointer (allocation : Nat → StringAllocationOutcome) (initial : Nat → Byte)
    (storage : Storage) : (encodingOps allocation initial).pointer storage = storagePointer storage :=
  rfl

private theorem encEnumerate (allocation : Nat → StringAllocationOutcome) (initial : Nat → Byte)
    (bytes : List UInt8) :
    (encodingOps allocation initial).enumerate bytes = enumeratedSteps bytes none (bytes.length + 1) :=
  rfl

private theorem shaStringComplete (allocation : Nat → StringAllocationOutcome)
    (initial : Nat → Byte) (n : Nat) (hash : SHA n)
    (hn : n = 20 ∨ n = 32) (hlen : hash.bytes.length = n) :
    match allocation (2 * n) with
    | .allocated => ∃ output,
        stringDigest allocation initial hash = .ok output ∧ Encodes hash.bytes output.bytes
    | .outOfMemory => stringDigest allocation initial hash = .error .outOfMemory := by
  rcases hash with ⟨bytes⟩
  have hlen' : bytes.length = n := hlen
  rcases hn with rfl | rfl
  ·
    have hsize : JuliaLean.base.strings.basic.int 2 * (encodingOps allocation initial).length bytes =
        JInt.wrap .i64 40 := by
      show JuliaLean.base.strings.basic.int 2 * JInt.wrap .i64 ((bytes.length : Nat) : Int) = _
      rw [hlen']
      decide +kernel
    have hloop := storeLoop allocation initial [] bytes (shaFresh initial 40 (by decide)) none
      stateStart (by simp [hlen'])
    simp only [List.nil_append, List.length_nil] at hloop
    cases ha : allocation 40 with
    | outOfMemory =>
        show stringDigest allocation initial (⟨bytes⟩ : SHA 20) = .error .outOfMemory
        unfold stringDigest JuliaLean.base.strings.util.bytes2hex
        simp only [encIsUInt8, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind,
          encAllocate, hsize, digestAllocationRefused40 allocation initial ha, errorBind]
    | allocated =>
        have hrun : stringDigest allocation initial (⟨bytes⟩ : SHA 20) =
            .ok (fillFrom (shaFresh initial 40 (by decide)) 0 bytes).string := by
          unfold stringDigest JuliaLean.base.strings.util.bytes2hex
          simp only [encIsUInt8, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind,
            encAllocate, hsize, shaAllocated40 allocation initial ha, okBind, encPointer,
            storagePointerOne, encEnumerate]
          rw [hloop] <;> rfl
        refine ⟨_, hrun, ?_⟩
        have hb := fillBytes (shaFresh initial 40 (by decide)) bytes (by omega)
          (by simp [shaFreshLength, hlen']) (shaFreshIsView _ _ _)
        rw [hb, shaDigitsEq]
        exact hexOutputEncodes bytes
  ·
    have hsize : JuliaLean.base.strings.basic.int 2 * (encodingOps allocation initial).length bytes =
        JInt.wrap .i64 64 := by
      show JuliaLean.base.strings.basic.int 2 * JInt.wrap .i64 ((bytes.length : Nat) : Int) = _
      rw [hlen']
      decide +kernel
    have hloop := storeLoop allocation initial [] bytes (shaFresh initial 64 (by decide)) none
      stateStart (by simp [hlen'])
    simp only [List.nil_append, List.length_nil] at hloop
    cases ha : allocation 64 with
    | outOfMemory =>
        show stringDigest allocation initial (⟨bytes⟩ : SHA 32) = .error .outOfMemory
        unfold stringDigest JuliaLean.base.strings.util.bytes2hex
        simp only [encIsUInt8, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind,
          encAllocate, hsize, digestAllocationRefused64 allocation initial ha, errorBind]
    | allocated =>
        have hrun : stringDigest allocation initial (⟨bytes⟩ : SHA 32) =
            .ok (fillFrom (shaFresh initial 64 (by decide)) 0 bytes).string := by
          unfold stringDigest JuliaLean.base.strings.util.bytes2hex
          simp only [encIsUInt8, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind,
            encAllocate, hsize, shaAllocated64 allocation initial ha, okBind, encPointer,
            storagePointerOne, encEnumerate]
          rw [hloop] <;> rfl
        refine ⟨_, hrun, ?_⟩
        have hb := fillBytes (shaFresh initial 64 (by decide)) bytes (by omega)
          (by simp [shaFreshLength, hlen']) (shaFreshIsView _ _ _)
        rw [hb, shaDigitsEq]
        exact hexOutputEncodes bytes


end JuliaLean.Proofs.base.loading.Models1Group9.SHAString

namespace JuliaLean.Proofs.base.loading.Models1Group9.SHAIO
open JuliaLean
open JuliaLean.base.loading
open JuliaLean.base.loading.Models1Group9.SHAIO
open JuliaLean.base.show
open JuliaLean.base.strings.io

private def pairAction (stream : Nat) (high low : UInt8) : ProbeM Unit := do
  observe (.lock stream)
  tryFinally (do observe (.byte stream high); observe (.byte stream low))
    (observe (.unlock stream))

private def traceAppend (state : ProbeState) (suffix : List Attempt) : ProbeState :=
  { state with attempts := state.attempts ++ suffix }

private def pairResult (stream : Nat) (high low : UInt8) (state : ProbeState) :
    EStateM.Result ProbeError ProbeState Unit :=
  let first := state.attempts.length
  if state.failures.contains first then
    .error (.primitive first) (traceAppend state [⟨.lock stream, false⟩])
  else if state.failures.contains (first + 1) then
    if state.failures.contains (first + 2) then
      .error (.primitive (first + 2))
        (traceAppend state [⟨.lock stream, true⟩, ⟨.byte stream high, false⟩,
          ⟨.unlock stream, false⟩])
    else
      .error (.primitive (first + 1))
        (traceAppend state [⟨.lock stream, true⟩, ⟨.byte stream high, false⟩,
          ⟨.unlock stream, true⟩])
  else if state.failures.contains (first + 2) then
    if state.failures.contains (first + 3) then
      .error (.primitive (first + 3))
        (traceAppend state [⟨.lock stream, true⟩, ⟨.byte stream high, true⟩,
          ⟨.byte stream low, false⟩, ⟨.unlock stream, false⟩])
    else
      .error (.primitive (first + 2))
        (traceAppend state [⟨.lock stream, true⟩, ⟨.byte stream high, true⟩,
          ⟨.byte stream low, false⟩, ⟨.unlock stream, true⟩])
  else if state.failures.contains (first + 3) then
    .error (.primitive (first + 3))
      (traceAppend state [⟨.lock stream, true⟩, ⟨.byte stream high, true⟩,
        ⟨.byte stream low, true⟩, ⟨.unlock stream, false⟩])
  else
    .ok () (traceAppend state [⟨.lock stream, true⟩, ⟨.byte stream high, true⟩,
      ⟨.byte stream low, true⟩, ⟨.unlock stream, true⟩])

private theorem pairActionRun (stream : Nat) (high low : UInt8) (state : ProbeState) :
    pairAction stream high low state = pairResult stream high low state := by
  cases h0 : state.failures.contains state.attempts.length <;>
    cases h1 : state.failures.contains (state.attempts.length + 1) <;>
    cases h2 : state.failures.contains (state.attempts.length + 2) <;>
    cases h3 : state.failures.contains (state.attempts.length + 3)
  all_goals
    simp [pairAction, pairResult, traceAppend, observe, h0, h1, h2, h3,
      tryFinally, MonadFinally.tryFinally', Functor.map, EStateM.map,
      Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, List.append_assoc,
      Nat.add_assoc, -List.contains_eq_mem, -List.contains_iff_mem]

private def BalanceDebt (debt : Nat) (attempts : List Attempt) : Prop :=
  (attempts.filter (fun a => match a.event with
    | .lock _ => a.succeeded | _ => false)).length =
  (attempts.filter (fun a => match a.event with
    | .unlock _ => true | _ => false)).length + debt

private def DebtEmission (debt stream : Nat) (Output : List UInt8 → Prop)
    (result : EStateM.Result ProbeError ProbeState Unit) : Prop :=
  let state := match result with | .ok _ state | .error _ state => state
  BalanceDebt debt state.attempts ∧ OnlyCleanupAfterFailure state.attempts ∧
  (∀ a ∈ state.attempts, a.event.stream = stream) ∧
  match result with
  | .ok _ _ =>
      Output (requestedBytes state.attempts) ∧
      (∀ a ∈ state.attempts, a.succeeded = true)
  | .error (.primitive call) _ =>
      (∃ failed, state.attempts[call]? = some failed ∧ failed.succeeded = false) ∧
      (∀ j a, call < j → state.attempts[j]? = some a → a.succeeded = true) ∧
      ∃ full, Output full ∧ IsPrefix (requestedBytes state.attempts) full
  | .error _ _ => False

private def GoodPrefix (debt stream : Nat) (attempts : List Attempt) : Prop :=
  BalanceDebt debt attempts ∧
  (∀ a ∈ attempts, a.succeeded = true) ∧
  (∀ a ∈ attempts, a.event.stream = stream)

private theorem cleanupTrueCons (first : Attempt) (rest : List Attempt)
    (hs : first.succeeded = true) (hr : OnlyCleanupAfterFailure rest) :
    OnlyCleanupAfterFailure (first :: rest) := by
  intro i a hi ha j b hij hj
  cases i with
  | zero =>
      have he : first = a := Option.some.inj hi
      subst a
      simp [hs] at ha
  | succ i =>
      cases j with
      | zero => omega
      | succ j =>
          exact hr i a hi ha j b (by omega) hj

private theorem cleanupUnlockTail (first : Attempt) (rest : List Attempt)
    (hr : ∀ a ∈ rest, ∃ stream, a.event = .unlock stream) :
    OnlyCleanupAfterFailure (first :: rest) := by
  intro i a hi ha j b hij hj
  cases j with
  | zero => omega
  | succ j =>
      exact hr b (List.mem_of_getElem? hj)

private theorem cleanupEmpty : OnlyCleanupAfterFailure [] := by
  intro i a hi
  simp at hi

private theorem cleanupAllTrue (attempts : List Attempt)
    (h : ∀ a ∈ attempts, a.succeeded = true) :
    OnlyCleanupAfterFailure attempts := by
  induction attempts with
  | nil => exact cleanupEmpty
  | cons first rest ih =>
      apply cleanupTrueCons first rest (h first List.mem_cons_self)
      exact ih (fun a ha => h a (List.mem_cons_of_mem first ha))

private theorem cleanupAppend («prefix» suffix : List Attempt)
    (hp : ∀ a ∈ «prefix», a.succeeded = true)
    (hs : OnlyCleanupAfterFailure suffix) :
    OnlyCleanupAfterFailure («prefix» ++ suffix) := by
  induction «prefix» with
  | nil => exact hs
  | cons first rest ih =>
      apply cleanupTrueCons first (rest ++ suffix) (hp first List.mem_cons_self)
      exact ih (fun a ha => hp a (List.mem_cons_of_mem first ha))

private theorem traceIndexAppend («prefix» suffix : List Attempt) (index : Nat) :
    («prefix» ++ suffix)[«prefix».length + index]? = suffix[index]? := by
  rw [List.getElem?_append_right (by omega)]
  congr 1
  omega

private theorem traceStreamsAppend (stream : Nat) («prefix» suffix : List Attempt)
    (hp : ∀ a ∈ «prefix», a.event.stream = stream)
    (hs : ∀ a ∈ suffix, a.event.stream = stream) :
    ∀ a ∈ «prefix» ++ suffix, a.event.stream = stream := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact hp a h
  · exact hs a h

private theorem traceBalancedAppend (debt : Nat) («prefix» suffix : List Attempt)
    (hp : BalanceDebt debt «prefix») (hs : CleanupBalanced suffix) :
    BalanceDebt debt («prefix» ++ suffix) := by
  unfold BalanceDebt at hp ⊢
  unfold CleanupBalanced at hs
  simp only [List.filter_append, List.length_append]
  omega

private theorem requestedAppend («prefix» suffix : List Attempt) :
    requestedBytes («prefix» ++ suffix) = requestedBytes «prefix» ++ requestedBytes suffix := by
  simp only [requestedBytes, List.flatMap_append]

private theorem traceLastFailureAppend («prefix» suffix : List Attempt) (call : Nat)
    (h : ∀ j a, call < j → suffix[j]? = some a → a.succeeded = true) :
    ∀ j a, «prefix».length + call < j →
      («prefix» ++ suffix)[j]? = some a → a.succeeded = true := by
  intro j a hj ha
  have hjp : «prefix».length ≤ j := by omega
  rw [List.getElem?_append_right hjp] at ha
  exact h (j - «prefix».length) a (by omega) ha

private theorem emissionFromErrorSuffix (debt stream : Nat) (state : ProbeState)
    (suffix : List Attempt) (call : Nat) (remaining : List UInt8)
    (hp : GoodPrefix debt stream state.attempts)
    (hb : CleanupBalanced suffix)
    (hc : OnlyCleanupAfterFailure suffix)
    (hs : ∀ a ∈ suffix, a.event.stream = stream)
    (hf : ∃ failed, suffix[call]? = some failed ∧ failed.succeeded = false)
    (hl : ∀ j a, call < j → suffix[j]? = some a → a.succeeded = true)
    (ho : IsPrefix (requestedBytes suffix) remaining) :
    DebtEmission debt stream (fun output => output = requestedBytes state.attempts ++ remaining)
      (.error (.primitive (state.attempts.length + call)) (traceAppend state suffix)) := by
  refine ⟨traceBalancedAppend _ _ _ hp.1 hb,
    cleanupAppend _ _ hp.2.1 hc,
    traceStreamsAppend _ _ _ hp.2.2 hs, ?_, ?_, ?_⟩
  · obtain ⟨failed, hf, hfailed⟩ := hf
    exact ⟨failed, (traceIndexAppend _ _ _).trans hf, hfailed⟩
  · exact traceLastFailureAppend _ _ _ hl
  · obtain ⟨rest, hrest⟩ := ho
    refine ⟨requestedBytes state.attempts ++ remaining, rfl, rest, ?_⟩
    change requestedBytes state.attempts ++ remaining =
      requestedBytes (state.attempts ++ suffix) ++ rest
    rw [requestedAppend, hrest, List.append_assoc]

private theorem goodPrefixEmpty (stream : Nat) : GoodPrefix 0 stream [] := by
  simp [GoodPrefix, BalanceDebt]

private theorem goodPrefixPair (debt stream : Nat) (high low : UInt8)
    («prefix» : List Attempt) (hp : GoodPrefix debt stream «prefix») :
    GoodPrefix debt stream
      («prefix» ++ [⟨.lock stream, true⟩, ⟨.byte stream high, true⟩,
        ⟨.byte stream low, true⟩, ⟨.unlock stream, true⟩]) := by
  refine ⟨traceBalancedAppend _ _ _ hp.1 ?_, ?_,
    traceStreamsAppend _ _ _ hp.2.2 ?_⟩
  · rfl
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hp.2.1 a ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> rfl
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> rfl

private theorem nothingAfterLast (suffix : List Attempt) (call : Nat)
    (hlen : suffix.length ≤ call + 1) :
    ∀ j a, call < j → suffix[j]? = some a → a.succeeded = true := by
  intro j a hj ha
  rw [List.getElem?_eq_none (by omega)] at ha
  cases ha

private theorem trueAfterPenultimate (suffix : List Attempt) (call : Nat)
    (last : Attempt) (hlen : suffix.length ≤ call + 2)
    (hlast : suffix[call + 1]? = some last) (hs : last.succeeded = true) :
    ∀ j a, call < j → suffix[j]? = some a → a.succeeded = true := by
  intro j a hj ha
  by_cases heq : j = call + 1
  · subst j
    rw [hlast] at ha
    have ea : last = a := Option.some.inj ha
    subst a
    exact hs
  · rw [List.getElem?_eq_none (by omega)] at ha
    cases ha

private theorem lockFailureEmission (debt stream : Nat) (high low : UInt8)
    (state : ProbeState) (tail : List UInt8) (hp : GoodPrefix debt stream state.attempts) :
    DebtEmission debt stream
      (fun output => output = requestedBytes state.attempts ++ high :: low :: tail)
      (.error (.primitive state.attempts.length)
        (traceAppend state [⟨.lock stream, false⟩])) := by
  apply emissionFromErrorSuffix debt stream state [⟨.lock stream, false⟩] 0
    (high :: low :: tail) hp
  · rfl
  · apply cleanupUnlockTail
    simp
  · intro a ha
    have he : a = ⟨.lock stream, false⟩ := by simpa using ha
    cases he
    rfl
  · exact ⟨⟨.lock stream, false⟩, rfl, rfl⟩
  · apply nothingAfterLast
    simp
  · exact ⟨high :: low :: tail, rfl⟩

private theorem highFailureEmission (debt stream : Nat) (high low : UInt8)
    (state : ProbeState) (tail : List UInt8) (cleanupSucceeded : Bool)
    (hp : GoodPrefix debt stream state.attempts) :
    DebtEmission debt stream
      (fun output => output = requestedBytes state.attempts ++ high :: low :: tail)
      (.error (.primitive (state.attempts.length + if cleanupSucceeded then 1 else 2))
        (traceAppend state [⟨.lock stream, true⟩, ⟨.byte stream high, false⟩,
          ⟨.unlock stream, cleanupSucceeded⟩])) := by
  apply emissionFromErrorSuffix debt stream state _ (if cleanupSucceeded then 1 else 2)
    (high :: low :: tail) hp
  · rfl
  · apply cleanupTrueCons _ _ rfl
    apply cleanupUnlockTail
    intro a ha
    have he : a = ⟨.unlock stream, cleanupSucceeded⟩ := by simpa using ha
    exact ⟨stream, congrArg Attempt.event he⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> rfl
  · cases cleanupSucceeded
    · exact ⟨⟨.unlock stream, false⟩, rfl, rfl⟩
    · exact ⟨⟨.byte stream high, false⟩, rfl, rfl⟩
  · cases cleanupSucceeded
    · apply nothingAfterLast
      simp
    · apply trueAfterPenultimate _ _ ⟨.unlock stream, true⟩
      · simp
      · rfl
      · rfl
  · exact ⟨low :: tail, rfl⟩

private theorem lowFailureEmission (debt stream : Nat) (high low : UInt8)
    (state : ProbeState) (tail : List UInt8) (cleanupSucceeded : Bool)
    (hp : GoodPrefix debt stream state.attempts) :
    DebtEmission debt stream
      (fun output => output = requestedBytes state.attempts ++ high :: low :: tail)
      (.error (.primitive (state.attempts.length + if cleanupSucceeded then 2 else 3))
        (traceAppend state [⟨.lock stream, true⟩, ⟨.byte stream high, true⟩,
          ⟨.byte stream low, false⟩, ⟨.unlock stream, cleanupSucceeded⟩])) := by
  apply emissionFromErrorSuffix debt stream state _ (if cleanupSucceeded then 2 else 3)
    (high :: low :: tail) hp
  · rfl
  · apply cleanupTrueCons _ _ rfl
    apply cleanupTrueCons _ _ rfl
    apply cleanupUnlockTail
    intro a ha
    have he : a = ⟨.unlock stream, cleanupSucceeded⟩ := by simpa using ha
    exact ⟨stream, congrArg Attempt.event he⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> rfl
  · cases cleanupSucceeded
    · exact ⟨⟨.unlock stream, false⟩, rfl, rfl⟩
    · exact ⟨⟨.byte stream low, false⟩, rfl, rfl⟩
  · cases cleanupSucceeded
    · apply nothingAfterLast
      simp
    · apply trueAfterPenultimate _ _ ⟨.unlock stream, true⟩
      · simp
      · rfl
      · rfl
  · exact ⟨tail, rfl⟩

private theorem unlockFailureEmission (debt stream : Nat) (high low : UInt8)
    (state : ProbeState) (tail : List UInt8) (hp : GoodPrefix debt stream state.attempts) :
    DebtEmission debt stream
      (fun output => output = requestedBytes state.attempts ++ high :: low :: tail)
      (.error (.primitive (state.attempts.length + 3))
        (traceAppend state [⟨.lock stream, true⟩, ⟨.byte stream high, true⟩,
          ⟨.byte stream low, true⟩, ⟨.unlock stream, false⟩])) := by
  apply emissionFromErrorSuffix debt stream state _ 3 (high :: low :: tail) hp
  · rfl
  · apply cleanupTrueCons _ _ rfl
    apply cleanupTrueCons _ _ rfl
    apply cleanupTrueCons _ _ rfl
    apply cleanupUnlockTail
    simp
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> rfl
  · exact ⟨⟨.unlock stream, false⟩, rfl, rfl⟩
  · apply nothingAfterLast
    simp
  · exact ⟨tail, rfl⟩

private def pairActions (stream : Nat) : List (UInt8 × UInt8) → ProbeM Unit
  | [] => pure ()
  | (high, low) :: tail => do
      pairAction stream high low
      pairActions stream tail

private def pairBytes (pairs : List (UInt8 × UInt8)) : List UInt8 :=
  pairs.flatMap (fun (high, low) => [high, low])

private theorem requestedPairSuccess (state : ProbeState) (stream : Nat) (high low : UInt8) :
    requestedBytes (traceAppend state [⟨.lock stream, true⟩, ⟨.byte stream high, true⟩,
      ⟨.byte stream low, true⟩, ⟨.unlock stream, true⟩]).attempts =
      requestedBytes state.attempts ++ [high, low] := by
  show requestedBytes (state.attempts ++ _) = _
  rw [requestedAppend] <;> rfl

private theorem pairActionsEmission (debt stream : Nat) (pairs : List (UInt8 × UInt8))
    (state : ProbeState) (hp : GoodPrefix debt stream state.attempts) :
    DebtEmission debt stream
      (fun output => output = requestedBytes state.attempts ++ pairBytes pairs)
      (pairActions stream pairs state) := by
  induction pairs generalizing state with
  | nil =>
      change BalanceDebt debt state.attempts ∧ OnlyCleanupAfterFailure state.attempts ∧
        (∀ a ∈ state.attempts, a.event.stream = stream) ∧
        requestedBytes state.attempts = requestedBytes state.attempts ++ [] ∧
        (∀ a ∈ state.attempts, a.succeeded = true)
      exact ⟨hp.1, cleanupAllTrue _ hp.2.1, hp.2.2, (List.append_nil _).symm, hp.2.1⟩
  | cons pair pairs ih =>
      rcases pair with ⟨high, low⟩
      simp only [pairActions, pairBytes, Bind.bind, EStateM.bind]
      rw [pairActionRun]
      cases h0 : state.failures.contains state.attempts.length <;>
        cases h1 : state.failures.contains (state.attempts.length + 1) <;>
        cases h2 : state.failures.contains (state.attempts.length + 2) <;>
        cases h3 : state.failures.contains (state.attempts.length + 3)
      all_goals
        simp only [pairResult, h0, h1, h2, h3, Bool.false_eq_true,
          ↓reduceIte]
      all_goals
        first
        | exact lockFailureEmission debt stream high low state (pairBytes pairs) hp
        | exact highFailureEmission debt stream high low state (pairBytes pairs) false hp
        | exact highFailureEmission debt stream high low state (pairBytes pairs) true hp
        | exact lowFailureEmission debt stream high low state (pairBytes pairs) false hp
        | exact lowFailureEmission debt stream high low state (pairBytes pairs) true hp
        | exact unlockFailureEmission debt stream high low state (pairBytes pairs) hp
        | have h := ih
            (traceAppend state [⟨.lock stream, true⟩, ⟨.byte stream high, true⟩,
              ⟨.byte stream low, true⟩, ⟨.unlock stream, true⟩])
            (goodPrefixPair debt stream high low state.attempts hp)
          rw [requestedPairSuccess, List.append_assoc] at h
          exact h

private theorem probeLock (io : JIO Nat Unit) :
    lockIO probePrims io = observe (.lock (streamOf io)) := by
  cases io <;> rfl

private theorem probeUnlock (io : JIO Nat Unit) :
    unlockIO probePrims io = observe (.unlock (streamOf io)) := by
  cases io <;> rfl

private theorem printSingleByte (io : JIO Nat Unit)
    (character : JuliaLean.base.char.JChar) (byte : UInt8)
    (hb : charUtf8Bytes character = [byte]) :
    printChar probeCharIO io character = observe (.byte (streamOf io) byte) := by
  funext state
  cases h : observe (.byte (streamOf io) byte) state <;>
    cases io <;>
    simp [printChar, writeChar, hb, List.forIn_cons, List.forIn_nil,
      writeByteIO, probeCharIO, streamOf, pipe_writer,
      Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, h] at *

private theorem twoActions (first second : ProbeM Unit) :
    (do for action in [first, second] do action) = (do first; second) := by
  funext state
  cases hfirst : first state with
  | error error next =>
      simp [List.forIn_cons, List.forIn_nil, Bind.bind, EStateM.bind,
        Pure.pure, EStateM.pure, hfirst]
  | ok value next =>
      cases value
      cases hsecond : second next <;>
        simp [List.forIn_cons, List.forIn_nil, Bind.bind, EStateM.bind,
          Pure.pure, EStateM.pure, hfirst, hsecond]

private theorem thenPureUnit (action : ProbeM Unit) :
    (do action; pure ()) = action := by
  funext state
  cases h : action state with
  | error error next => simp [Bind.bind, EStateM.bind, h]
  | ok value next =>
      cases value
      simp [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, h]

private theorem printPair (io : JIO Nat Unit) (high low : UInt8) :
    printValues probePrims io
      [observe (.byte (streamOf io) high), observe (.byte (streamOf io) low)] =
      pairAction (streamOf io) high low := by
  simp only [printValues, lockedAll, probeLock, probeUnlock, twoActions, pairAction]

private def nativePairAction (io : JIO Nat Unit) (byte : UInt8) : ProbeM Unit := do
  let high ← liftM (toChar (hexDigit (JuliaLean.base.strings.util.hexHighIndex byte)))
  let low ← liftM (toChar (hexDigit (JuliaLean.base.strings.util.hexLowIndex byte)))
  printValues probePrims io
    [printChar probeCharIO io high, printChar probeCharIO io low]

private def bytePair (byte : UInt8) : UInt8 × UInt8 :=
  (hexDigit (JInt.wrap .i64 (Int.ofNat (byte.toNat / 16 + 1))),
   hexDigit (JInt.wrap .i64 (Int.ofNat (byte.toNat % 16 + 1))))

private theorem nativePairActionRun (io : JIO Nat Unit) (byte : UInt8) :
    nativePairAction io byte =
      pairAction (streamOf io) (hexDigit (JInt.wrap .i64 (Int.ofNat (byte.toNat / 16 + 1))))
        (hexDigit (JInt.wrap .i64 (Int.ofNat (byte.toNat % 16 + 1)))) := by
  have hb := byteHexBounds byte
  have hidx := hexIndices byte
  have highCharacter : toChar (hexDigit (JInt.wrap .i64 (Int.ofNat (byte.toNat / 16 + 1)))) =
      .ok (asciiLit (UInt32.ofNat
        (if byte.toNat / 16 < 10 then 48 + byte.toNat / 16 else 87 + byte.toNat / 16))) :=
    hexTableCharacter ⟨byte.toNat / 16, hb.1⟩
  have lowCharacter : toChar (hexDigit (JInt.wrap .i64 (Int.ofNat (byte.toNat % 16 + 1)))) =
      .ok (asciiLit (UInt32.ofNat
        (if byte.toNat % 16 < 10 then 48 + byte.toNat % 16 else 87 + byte.toNat % 16))) :=
    hexTableCharacter ⟨byte.toNat % 16, hb.2⟩
  have highBytes : charUtf8Bytes (asciiLit (UInt32.ofNat
        (if byte.toNat / 16 < 10 then 48 + byte.toNat / 16 else 87 + byte.toNat / 16))) =
      [hexDigit (JInt.wrap .i64 (Int.ofNat (byte.toNat / 16 + 1)))] :=
    hexTableCharacterBytes ⟨byte.toNat / 16, hb.1⟩
  have lowBytes : charUtf8Bytes (asciiLit (UInt32.ofNat
        (if byte.toNat % 16 < 10 then 48 + byte.toNat % 16 else 87 + byte.toNat % 16))) =
      [hexDigit (JInt.wrap .i64 (Int.ofNat (byte.toNat % 16 + 1)))] :=
    hexTableCharacterBytes ⟨byte.toNat % 16, hb.2⟩
  unfold nativePairAction
  rw [hidx.1, hidx.2, highCharacter, lowCharacter]
  change printValues probePrims io
      [printChar probeCharIO io _, printChar probeCharIO io _] = _
  rw [printSingleByte io _ _ highBytes, printSingleByte io _ _ lowBytes]
  exact printPair io _ _

private def ioStagePair (io : JIO Nat Unit) (initial : ProbeM Unit)
    (high low : UInt8) : ProbeM Unit := do
  initial
  let high ← liftM (toChar high)
  let low ← liftM (toChar low)
  printValues probePrims io [printChar probeCharIO io high, printChar probeCharIO io low]

private def ioStage {S : Type} (io : JIO Nat Unit)
    (steps : JuliaLean.base.strings.basic.IterSteps UInt8 S JlError)
    (initial : ProbeM Unit) : Except JlError (ProbeM Unit) :=
  JuliaLean.base.strings.util.bytes2hexIO
    (fun (_ : Unit) => steps) (fun _ => true) hexDigit (fun byte => byte)
    (fun action high low => Except.ok (ioStagePair io action high low))
    JlError.argumentError initial ()

private theorem ioStageDone {S : Type} (io : JIO Nat Unit) (initial : ProbeM Unit) :
    ioStage io (.done : JuliaLean.base.strings.basic.IterSteps UInt8 S JlError) initial =
      .ok initial := rfl

private theorem ioOkBind {E A B : Type} (a : A) (f : A → Except E B) :
    ((Except.ok a : Except E A) >>= f) = f a := rfl

private theorem ioStageStep {S A E : Type}
    (hex : JInt64 → UInt8) (step : A → UInt8 → UInt8 → A)
    (byte : UInt8) (next : S) (rest : S → JuliaLean.base.strings.basic.IterSteps UInt8 S E)
    (initial : A) :
    JuliaLean.base.strings.util.bytes2hexIOLoop hex (fun b : UInt8 => b)
        (fun a hi lo => .ok (step a hi lo)) (.yield byte next rest) initial =
      JuliaLean.base.strings.util.bytes2hexIOLoop hex (fun b : UInt8 => b)
        (fun a hi lo => .ok (step a hi lo)) (rest next)
        (step initial (hex (JuliaLean.base.strings.util.hexHighIndex byte))
          (hex (JuliaLean.base.strings.util.hexLowIndex byte))) := by
  simp only [JuliaLean.base.strings.util.bytes2hexIOLoop, ioOkBind, id]

private theorem ioStageAssoc (initial : ProbeM Unit) (high low : UInt8) (io : JIO Nat Unit) :
    ioStagePair io initial high low =
    (do
      initial
      (do
        let h ← liftM (toChar high)
        let l ← liftM (toChar low)
        printValues probePrims io [printChar probeCharIO io h, printChar probeCharIO io l]) :
          ProbeM Unit) := by
  simp only [ioStagePair, bind_assoc]

private theorem ioStageYield {S : Type} (io : JIO Nat Unit) (byte : UInt8)
    (next : S) (rest : S → JuliaLean.base.strings.basic.IterSteps UInt8 S JlError)
    (initial : ProbeM Unit) :
    ioStage io (.yield byte next rest) initial =
      ioStage io (rest next) (do initial; nativePairAction io byte) := by
  simp only [ioStage, JuliaLean.base.strings.util.bytes2hexIO, Bool.not_true,
    Bool.false_eq_true, if_false, pure_bind]
  rw [ioStageStep hexDigit (ioStagePair io) byte next rest initial, ioStageAssoc]
  rfl

private theorem tupleStepsEnd (bytes : List UInt8) (index : JInt64)
    (h : index.val = ((bytes.length + 1 : Nat) : Int)) (fuel : Nat) :
    tupleSteps bytes index (fuel + 1) = .done := by
  simp only [tupleSteps, tupleAtEnd bytes index.val h]

private theorem tupleStepsCons («prefix» rest : List UInt8) (byte : UInt8) (index : JInt64)
    (h : index.val = ((«prefix».length + 1 : Nat) : Int)) (fuel : Nat) :
    tupleSteps («prefix» ++ byte :: rest) index (fuel + 1) =
      .yield byte (JInt.wrap .i64 (index.val + 1))
        (fun next => tupleSteps («prefix» ++ byte :: rest) next fuel) := by
  simp only [tupleSteps, tupleAtCons «prefix» byte rest index.val h]

private theorem ioStageTuple (io : JIO Nat Unit) («prefix» rest : List UInt8) (index : JInt64)
    (hindex : index.val = ((«prefix».length + 1 : Nat) : Int))
    (small : («prefix» ++ rest).length ≤ 32) (initial : ProbeM Unit) :
    ioStage io (tupleSteps («prefix» ++ rest) index (rest.length + 1)) initial =
      .ok (do initial; pairActions (streamOf io) (rest.map bytePair)) := by
  induction rest generalizing «prefix» index initial with
  | nil =>
      have hend := tupleStepsEnd («prefix» ++ []) index
        (by rw [List.append_nil]; exact hindex) ([] : List UInt8).length
      rw [hend, ioStageDone]
      simp [pairActions, thenPureUnit]
  | cons byte rest ih =>
      have hlen : «prefix».length + (rest.length + 1) ≤ 32 := by
        simpa only [List.length_append, List.length_cons] using small
      have nextIndex : (JInt.wrap .i64 (index.val + 1)).val =
          (((«prefix» ++ [byte]).length + 1 : Nat) : Int) := by
        have hrange : -9223372036854775808 ≤ index.val + 1 ∧
            index.val + 1 ≤ 9223372036854775807 := by
          omega
        show wrapInt .i64 (index.val + 1) = _
        rw [wrapI64 _ hrange]
        simp only [List.length_append, List.length_singleton]
        omega
      have nextSmall : ((«prefix» ++ [byte]) ++ rest).length ≤ 32 := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using small
      have next := ih («prefix» ++ [byte]) (JInt.wrap .i64 (index.val + 1)) nextIndex nextSmall
        (do initial; nativePairAction io byte)
      simp only [List.append_assoc, List.cons_append, List.nil_append] at next
      rw [List.length_cons, tupleStepsCons «prefix» rest byte index hindex, ioStageYield, next,
        nativePairActionRun]
      simp [pairActions, bytePair, bind_assoc]

private theorem printDigestActions (kind : Kind) (hash : SHA kind.width)
    (io : JIO Nat Unit) (hlen : hash.bytes.length = kind.width) :
    printDigest probeCharIO io kind hash =
      pairActions (streamOf io) (hash.bytes.map bytePair) := by
  have small : ([] ++ hash.bytes).length ≤ 32 := by
    cases kind <;> simp_all [Kind.width]
  have start : (JInt.wrap .i64 1).val = ((([] : List UInt8).length + 1 : Nat) : Int) := by
    show wrapInt .i64 1 = _
    rw [wrapI64 1 (by omega)] <;> rfl
  have staged := ioStageTuple io [] hash.bytes (JInt.wrap .i64 1) start small (pure ())
  simp only [List.nil_append, pure_bind] at staged
  unfold printDigest
  split
  next action heq =>
    have same : (Except.ok action : Except JlError (ProbeM Unit)) =
        .ok (pairActions (streamOf io) (hash.bytes.map bytePair)) := heq.symm.trans staged
    cases same
    rfl
  next error heq =>
    have impossible := heq.symm.trans staged
    cases impossible

private theorem pairBytesEncode (bytes : List UInt8) :
    Encodes bytes (pairBytes (bytes.map bytePair)) := by
  have same : pairBytes (bytes.map bytePair) = hexOutput bytes := by
    induction bytes with
    | nil => rfl
    | cons byte bytes ih =>
        simp only [List.map_cons, pairBytes, List.flatMap_cons, bytePair,
          hexOutput, hexPair, List.cons_append, List.nil_append] at *
        rw [ih]
  rw [same]
  exact hexOutputEncodes bytes

private theorem emissionMono (stream : Nat) (P Q : List UInt8 → Prop)
    (result : EStateM.Result ProbeError ProbeState Unit)
    (h : ∀ output, P output → Q output) (he : Emission stream P result) :
    Emission stream Q result := by
  cases result with
  | ok value state =>
      exact ⟨he.1, he.2.1, he.2.2.1, h _ he.2.2.2.1, he.2.2.2.2⟩
  | error error state =>
      cases error with
      | primitive call =>
          obtain ⟨full, hf, hp⟩ := he.2.2.2.2.2
          exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1,
            full, h full hf, hp⟩
      | jl => exact he
      | char => exact he
      | string error => exact he

private theorem printDigestEmission (kind : Kind) (hash : SHA kind.width)
    (io : JIO Nat Unit) (failures : List Nat)
    (hlen : hash.bytes.length = kind.width) :
    Emission (streamOf io) (Encodes hash.bytes)
      (printDigest probeCharIO io kind hash { failures := failures }) := by
  rw [printDigestActions kind hash io hlen]
  apply emissionMono _
    (fun output => output = requestedBytes [] ++ pairBytes (hash.bytes.map bytePair))
  · intro output houtput
    change output = pairBytes (hash.bytes.map bytePair) at houtput
    rw [houtput]
    exact pairBytesEncode hash.bytes
  · exact pairActionsEmission 0 _ _ _ (goodPrefixEmpty _)

private theorem traceIndexBound (attempts : List Attempt) (index : Nat) (a : Attempt)
    (h : attempts[index]? = some a) : index < attempts.length := by
  by_cases hn : index < attempts.length
  · exact hn
  · rw [List.getElem?_eq_none (by omega)] at h
    cases h

private theorem cleanupAppendUnlock (attempts : List Attempt) (stream : Nat)
    (succeeded : Bool) (h : OnlyCleanupAfterFailure attempts) :
    OnlyCleanupAfterFailure (attempts ++ [⟨.unlock stream, succeeded⟩]) := by
  intro i a hi ha j b hij hj
  by_cases hjold : j < attempts.length
  · have hiold : i < attempts.length := by omega
    rw [List.getElem?_append_left hiold] at hi
    rw [List.getElem?_append_left hjold] at hj
    exact h i a hi ha j b hij hj
  · rw [List.getElem?_append_right (by omega)] at hj
    cases hd : j - attempts.length with
    | zero =>
        rw [hd] at hj
        have hb : (⟨.unlock stream, succeeded⟩ : Attempt) = b := Option.some.inj hj
        exact ⟨stream, (congrArg Attempt.event hb).symm⟩
    | succ k => simp [hd] at hj

private theorem balanceUnlock (stream : Nat) (succeeded : Bool)
    (attempts : List Attempt) (h : BalanceDebt 1 attempts) :
    CleanupBalanced (attempts ++ [⟨.unlock stream, succeeded⟩]) := by
  unfold BalanceDebt at h
  unfold CleanupBalanced
  simp only [List.filter_append, List.length_append, List.filter_cons,
    List.filter_nil, List.length_cons, List.length_nil, Bool.false_eq_true,
    ↓reduceIte, Nat.add_zero]
  exact h

private theorem successesAppend («prefix» suffix : List Attempt)
    (hp : ∀ a ∈ «prefix», a.succeeded = true)
    (hs : ∀ a ∈ suffix, a.succeeded = true) :
    ∀ a ∈ «prefix» ++ suffix, a.succeeded = true := by
  intro a ha
  rcases List.mem_append.mp ha with hp' | hs'
  · exact hp a hp'
  · exact hs a hs'

private theorem lastFailureAppendSuccess (attempts : List Attempt) (call : Nat)
    (last : Attempt) (hlast : last.succeeded = true)
    (h : ∀ j a, call < j → attempts[j]? = some a → a.succeeded = true) :
    ∀ j a, call < j → (attempts ++ [last])[j]? = some a → a.succeeded = true := by
  intro j a hj ha
  by_cases hjold : j < attempts.length
  · rw [List.getElem?_append_left hjold] at ha
    exact h j a hj ha
  · rw [List.getElem?_append_right (by omega)] at ha
    cases hd : j - attempts.length with
    | zero =>
        rw [hd] at ha
        have he : last = a := Option.some.inj ha
        subst a
        exact hlast
    | succ k => simp [hd] at ha

private theorem requestedUnlock (state : ProbeState) (stream : Nat) (succeeded : Bool) :
    requestedBytes (traceAppend state [⟨.unlock stream, succeeded⟩]).attempts =
      requestedBytes state.attempts := by
  simp [traceAppend, requestedAppend, requestedBytes, Event.requested]

private def releaseResult (stream : Nat)
    (result : EStateM.Result ProbeError ProbeState Unit) :
    EStateM.Result ProbeError ProbeState Unit :=
  match result with
  | .ok value state =>
      match observe (.unlock stream) state with
      | .ok _ next => .ok value next
      | .error error next => .error error next
  | .error oldError state =>
      match observe (.unlock stream) state with
      | .ok _ next => .error oldError next
      | .error error next => .error error next

private theorem releaseFailureEmission (stream : Nat) (Output : List UInt8 → Prop)
    (state : ProbeState) (hb : BalanceDebt 1 state.attempts)
    (hc : OnlyCleanupAfterFailure state.attempts)
    (hs : ∀ a ∈ state.attempts, a.event.stream = stream)
    (ho : ∃ full, Output full ∧ IsPrefix (requestedBytes state.attempts) full) :
    Emission stream Output
      (.error (.primitive state.attempts.length)
        (traceAppend state [⟨.unlock stream, false⟩])) := by
  refine ⟨balanceUnlock _ _ _ hb, cleanupAppendUnlock _ _ _ hc,
    traceStreamsAppend _ _ _ hs ?_, ?_, ?_, ?_⟩
  · intro a ha
    have he : a = ⟨.unlock stream, false⟩ := by simpa using ha
    cases he
    rfl
  · refine ⟨⟨.unlock stream, false⟩, ?_, rfl⟩
    exact traceIndexAppend state.attempts [⟨.unlock stream, false⟩] 0
  · apply nothingAfterLast
    simp [traceAppend]
  · change ∃ full, Output full ∧
      IsPrefix (requestedBytes (traceAppend state [⟨.unlock stream, false⟩]).attempts) full
    rw [requestedUnlock state stream false]
    exact ho

private theorem releaseEmission (stream : Nat) (Output : List UInt8 → Prop)
    (result : EStateM.Result ProbeError ProbeState Unit)
    (he : DebtEmission 1 stream Output result) :
    Emission stream Output (releaseResult stream result) := by
  cases result with
  | ok value state =>
      cases hf : state.failures.contains state.attempts.length
      · simp only [releaseResult, observe, hf, Bool.not_false, Bool.false_eq_true,
          ↓reduceIte]
        refine ⟨balanceUnlock _ _ _ he.1,
          cleanupAppendUnlock _ _ _ he.2.1,
          traceStreamsAppend _ _ _ he.2.2.1 ?_, ?_, ?_⟩
        · intro a ha
          have ha' : a = ⟨.unlock stream, true⟩ := by simpa using ha
          cases ha'
          rfl
        · change Output (requestedBytes (traceAppend state [⟨.unlock stream, true⟩]).attempts)
          rw [requestedUnlock]
          exact he.2.2.2.1
        · apply successesAppend _ _ he.2.2.2.2
          intro a ha
          have ha' : a = ⟨.unlock stream, true⟩ := by simpa using ha
          cases ha'
          rfl
      · simp only [releaseResult, observe, hf, Bool.not_true, ↓reduceIte]
        exact releaseFailureEmission stream Output state he.1 he.2.1 he.2.2.1
          ⟨requestedBytes state.attempts, he.2.2.2.1, [], (List.append_nil _).symm⟩
  | error error state =>
      cases error with
      | primitive call =>
          cases hf : state.failures.contains state.attempts.length
          · simp only [releaseResult, observe, hf, Bool.not_false, Bool.false_eq_true,
              ↓reduceIte]
            refine ⟨balanceUnlock _ _ _ he.1,
              cleanupAppendUnlock _ _ _ he.2.1,
              traceStreamsAppend _ _ _ he.2.2.1 ?_, ?_, ?_, ?_⟩
            · intro a ha
              have ha' : a = ⟨.unlock stream, true⟩ := by simpa using ha
              cases ha'
              rfl
            · obtain ⟨failed, hfailed, hsucceeded⟩ := he.2.2.2.1
              refine ⟨failed, ?_, hsucceeded⟩
              rw [List.getElem?_append_left (traceIndexBound _ _ _ hfailed)]
              exact hfailed
            · exact lastFailureAppendSuccess _ _ _ rfl he.2.2.2.2.1
            · change ∃ full, Output full ∧
                IsPrefix (requestedBytes (traceAppend state [⟨.unlock stream, true⟩]).attempts) full
              rw [requestedUnlock]
              exact he.2.2.2.2.2
          · simp only [releaseResult, observe, hf, Bool.not_true, ↓reduceIte]
            exact releaseFailureEmission stream Output state he.1 he.2.1 he.2.2.1
              he.2.2.2.2.2
      | jl => exact False.elim he.2.2.2
      | char => exact False.elim he.2.2.2
      | string error => exact False.elim he.2.2.2

private theorem finallyRelease (stream : Nat) (body : ProbeM Unit) (state : ProbeState) :
    tryFinally body (observe (.unlock stream)) state = releaseResult stream (body state) := by
  simp only [tryFinally, MonadFinally.tryFinally', Functor.map, EStateM.map, releaseResult]
  cases hb : body state with
  | ok value next =>
      cases h : observe (.unlock stream) next <;> simp only [h] <;> rfl
  | error error next =>
      cases h : observe (.unlock stream) next <;> simp only [h] <;> rfl

private theorem prefixExtend (bytes full suffix : List UInt8) (h : IsPrefix bytes full) :
    IsPrefix bytes (full ++ suffix) := by
  obtain ⟨rest, hrest⟩ := h
  refine ⟨rest ++ suffix, ?_⟩
  rw [hrest, List.append_assoc]

private def finishBytes (stream : Nat) (bytes : List UInt8)
    (result : EStateM.Result ProbeError ProbeState Unit) :
    EStateM.Result ProbeError ProbeState Unit :=
  match result with
  | .ok _ state => observe (.bytes stream bytes) state
  | .error error state => .error error state

private theorem goodPrefixBytes (debt stream : Nat) (bytes : List UInt8)
    (state : ProbeState) (hp : GoodPrefix debt stream state.attempts) :
    GoodPrefix debt stream (traceAppend state [⟨.bytes stream bytes, true⟩]).attempts := by
  refine ⟨traceBalancedAppend _ _ _ hp.1 (by rfl),
    successesAppend _ _ hp.2.1 ?_, traceStreamsAppend _ _ _ hp.2.2 ?_⟩
  · intro a ha
    have he : a = ⟨.bytes stream bytes, true⟩ := by simpa using ha
    cases he
    rfl
  · intro a ha
    have he : a = ⟨.bytes stream bytes, true⟩ := by simpa using ha
    cases he
    rfl

private theorem bytesFailureEmission (debt stream : Nat) (bytes rest : List UInt8)
    (state : ProbeState) (hp : GoodPrefix debt stream state.attempts) :
    DebtEmission debt stream
      (fun output => output = requestedBytes state.attempts ++ bytes ++ rest)
      (.error (.primitive state.attempts.length)
        (traceAppend state [⟨.bytes stream bytes, false⟩])) := by
  have h := emissionFromErrorSuffix debt stream state
    [⟨.bytes stream bytes, false⟩] 0 (bytes ++ rest) hp (by rfl)
    (cleanupUnlockTail _ [] (by simp))
    (by
      intro a ha
      have he : a = ⟨.bytes stream bytes, false⟩ := by simpa using ha
      cases he
      rfl)
    ⟨⟨.bytes stream bytes, false⟩, rfl, rfl⟩
    (nothingAfterLast _ _ (by simp))
    ⟨rest, by simp [requestedBytes, Event.requested]⟩
  rw [← List.append_assoc] at h
  exact h

private theorem finishBytesEmission (debt stream : Nat) («prefix» suffix : List UInt8)
    (result : EStateM.Result ProbeError ProbeState Unit)
    (he : DebtEmission debt stream (fun output => output = «prefix») result) :
    DebtEmission debt stream (fun output => output = «prefix» ++ suffix)
      (finishBytes stream suffix result) := by
  cases result with
  | ok value state =>
      have hp : GoodPrefix debt stream state.attempts :=
        ⟨he.1, he.2.2.2.2, he.2.2.1⟩
      have hout : requestedBytes state.attempts = «prefix» := he.2.2.2.1
      cases hf : state.failures.contains state.attempts.length
      · simp only [finishBytes, observe, hf, Bool.not_false, Bool.false_eq_true,
          ↓reduceIte]
        have nextGood := goodPrefixBytes debt stream suffix state hp
        refine ⟨nextGood.1, cleanupAllTrue _ nextGood.2.1, nextGood.2.2,
          ?_, nextGood.2.1⟩
        change requestedBytes (state.attempts ++ [⟨.bytes stream suffix, true⟩]) = _
        rw [requestedAppend, hout]
        simp [requestedBytes, Event.requested]
      · simp only [finishBytes, observe, hf, Bool.not_true, ↓reduceIte]
        have h := bytesFailureEmission debt stream suffix [] state hp
        rw [hout, List.append_nil] at h
        exact h
  | error error state =>
      cases error with
      | primitive call =>
          obtain ⟨full, hfull, hprefix⟩ := he.2.2.2.2.2
          subst full
          exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1,
            «prefix» ++ suffix, rfl, prefixExtend _ _ _ hprefix⟩
      | jl => exact False.elim he.2.2.2
      | char => exact False.elim he.2.2.2
      | string error => exact False.elim he.2.2.2

private theorem observeOk (event : Event) (state : ProbeState)
    (h : state.failures.contains state.attempts.length = false) :
    observe event state = .ok () (traceAppend state [⟨event, true⟩]) := by
  simp only [observe, h, Bool.not_false, Bool.false_eq_true, ↓reduceIte, traceAppend]

private theorem observeFail (event : Event) (state : ProbeState)
    (h : state.failures.contains state.attempts.length = true) :
    observe event state =
      .error (.primitive state.attempts.length) (traceAppend state [⟨event, false⟩]) := by
  simp only [observe, h, Bool.not_true, ↓reduceIte, traceAppend]

private def showBody (stream : Nat) («prefix» : List UInt8)
    (pairs : List (UInt8 × UInt8)) (suffix : List UInt8) : ProbeM Unit := do
  observe (.bytes stream «prefix»)
  pairActions stream pairs
  observe (.bytes stream suffix)

private theorem outerPrefixGood (stream : Nat) (failures : List Nat) :
    GoodPrefix 1 stream [⟨.lock stream, true⟩] := by
  refine ⟨rfl, ?_, ?_⟩
  · intro a ha
    have he : a = ⟨.lock stream, true⟩ := by simpa using ha
    cases he
    rfl
  · intro a ha
    have he : a = ⟨.lock stream, true⟩ := by simpa using ha
    cases he
    rfl

private theorem showBodyEmissionAt (stream : Nat) («prefix» : List UInt8)
    (pairs : List (UInt8 × UInt8)) (suffix : List UInt8) (state : ProbeState)
    (hp : GoodPrefix 1 stream state.attempts) :
    DebtEmission 1 stream
      (fun output => output = requestedBytes state.attempts ++ «prefix» ++ pairBytes pairs ++ suffix)
      (showBody stream «prefix» pairs suffix state) := by
  cases hf : state.failures.contains state.attempts.length
  · have hrun : showBody stream «prefix» pairs suffix state =
        finishBytes stream suffix
          (pairActions stream pairs (traceAppend state [⟨.bytes stream «prefix», true⟩])) := by
      unfold showBody
      simp only [Bind.bind, EStateM.bind, observeOk (.bytes stream «prefix») state hf]
      cases pairActions stream pairs (traceAppend state [⟨.bytes stream «prefix», true⟩]) <;> rfl
    have hpairs := pairActionsEmission 1 stream pairs
      (traceAppend state [⟨.bytes stream «prefix», true⟩])
      (goodPrefixBytes 1 stream «prefix» state hp)
    have hreq : requestedBytes (traceAppend state [⟨.bytes stream «prefix», true⟩]).attempts =
        requestedBytes state.attempts ++ «prefix» := by
      show requestedBytes (state.attempts ++ _) = _
      rw [requestedAppend]
      congr 1
      simp [requestedBytes, Event.requested]
    rw [hreq] at hpairs
    have done := finishBytesEmission 1 stream
      (requestedBytes state.attempts ++ «prefix» ++ pairBytes pairs) suffix _ hpairs
    rw [hrun]
    exact done
  · have hrun : showBody stream «prefix» pairs suffix state =
        .error (.primitive state.attempts.length)
          (traceAppend state [⟨.bytes stream «prefix», false⟩]) := by
      unfold showBody
      simp only [Bind.bind, EStateM.bind, observeFail (.bytes stream «prefix») state hf]
    rw [hrun]
    have failed := bytesFailureEmission 1 stream «prefix» (pairBytes pairs ++ suffix) state hp
    simp only [List.append_assoc] at failed ⊢
    exact failed

private theorem showBodyEmission (stream : Nat) («prefix» : List UInt8)
    (pairs : List (UInt8 × UInt8)) (suffix : List UInt8) (failures : List Nat) :
    DebtEmission 1 stream
      (fun output => output = «prefix» ++ pairBytes pairs ++ suffix)
      (showBody stream «prefix» pairs suffix
        { attempts := [⟨.lock stream, true⟩], failures := failures }) := by
  exact showBodyEmissionAt stream «prefix» pairs suffix
    ({ attempts := [⟨.lock stream, true⟩], failures := failures } : ProbeState)
    (outerPrefixGood stream failures)

private def showAction (stream : Nat) («prefix» : List UInt8)
    (pairs : List (UInt8 × UInt8)) (suffix : List UInt8) : ProbeM Unit := do
  observe (.lock stream)
  tryFinally (showBody stream «prefix» pairs suffix) (observe (.unlock stream))

private theorem showActionEmission (stream : Nat) («prefix» : List UInt8)
    (pairs : List (UInt8 × UInt8)) (suffix : List UInt8) (failures : List Nat) :
    Emission stream (fun output => output = «prefix» ++ pairBytes pairs ++ suffix)
      (showAction stream «prefix» pairs suffix { failures := failures }) := by
  cases hf : failures.contains 0
  · have finished := releaseEmission stream
      (fun output => output = «prefix» ++ pairBytes pairs ++ suffix) _
      (showBodyEmission stream «prefix» pairs suffix failures)
    simpa [showAction, observe, hf, Bind.bind, EStateM.bind, finallyRelease, -List.contains_eq_mem, -List.contains_iff_mem] using finished
  · have failed := emissionFromErrorSuffix 0 stream
      ({ failures := failures } : ProbeState) [⟨.lock stream, false⟩] 0
      («prefix» ++ pairBytes pairs ++ suffix) (goodPrefixEmpty stream) (by rfl)
      (cleanupUnlockTail _ [] (by simp))
      (by
        intro a ha
        have he : a = ⟨.lock stream, false⟩ := by simpa using ha
        cases he
        rfl)
      ⟨⟨.lock stream, false⟩, rfl, rfl⟩
      (nothingAfterLast _ _ (by simp))
      ⟨«prefix» ++ pairBytes pairs ++ suffix, rfl⟩
    simpa [showAction, observe, hf, Bind.bind, EStateM.bind,
      traceAppend, requestedBytes, DebtEmission, BalanceDebt, Emission, CleanupBalanced, -List.contains_eq_mem, -List.contains_iff_mem] using failed

private theorem threeActions (first second third : ProbeM Unit) :
    (do for action in [first, second, third] do action) =
      (do first; second; third) := by
  funext state
  simp only [List.forIn_cons, bind_assoc, pure_bind]
  cases hfirst : first state with
  | error error next =>
      simp [Bind.bind, EStateM.bind, hfirst]
  | ok value next =>
      cases value
      cases hsecond : second next with
      | error error after =>
          simp [Bind.bind, EStateM.bind, hfirst, hsecond]
      | ok value after =>
          cases value
          cases hthird : third after <;>
            simp [List.forIn_nil, Bind.bind, EStateM.bind,
              Pure.pure, EStateM.pure, hfirst, hsecond, hthird]

private theorem probeBytes (io : JIO Nat Unit) (bytes : List UInt8) :
    printBytes probePrims io bytes = observe (.bytes (streamOf io) bytes) := by
  cases io <;> rfl

private theorem probeString (io : JIO Nat Unit) (text : String) :
    printStr probePrims io text = observe (.bytes (streamOf io) text.toUTF8.toList) := by
  cases io <;> rfl

private theorem showDigestAction
    (allocation : Nat → JuliaLean.base.strings.string.StringAllocationOutcome)
    (initial : Nat → JuliaLean.base.pointer.Byte)
    (kind : Kind) (hash : SHA kind.width) (io : JIO Nat Unit)
    («prefix» : JuliaLean.base.strings.string.JString)
    (hprefix : buildPrefix allocation initial kind = .ok «prefix»)
    (hlen : hash.bytes.length = kind.width) :
    showDigest allocation initial probeCharIO io kind hash =
      showAction (streamOf io) «prefix».bytes (hash.bytes.map bytePair) "\")".toUTF8.toList := by
  unfold showDigest
  rw [hprefix]
  change printValues probePrims io
      [printBytes probePrims io «prefix».bytes, printDigest probeCharIO io kind hash,
        printStr probePrims io "\")"] = _
  rw [probeBytes, printDigestActions kind hash io hlen, probeString]
  simp only [printValues, lockedAll, probeLock, probeUnlock, threeActions,
    showAction, showBody]

private theorem showDigestGeneric
    (allocation : Nat → JuliaLean.base.strings.string.StringAllocationOutcome)
    (initial : Nat → JuliaLean.base.pointer.Byte)
    (kind : Kind) (hash : SHA kind.width) (io : JIO Nat Unit) (failures : List Nat)
    (hlen : hash.bytes.length = kind.width) (size : Nat)
    (hprefix : match allocation size with
      | .outOfMemory => buildPrefix allocation initial kind = .error .outOfMemory
      | .allocated => ∃ «prefix» : JuliaLean.base.strings.string.JString,
          buildPrefix allocation initial kind = .ok «prefix» ∧
          «prefix».bytes = kind.prefix.toUTF8.toList) :
    match allocation size with
    | .outOfMemory =>
        showDigest allocation initial probeCharIO io kind hash { failures := failures } =
          .error (.string .outOfMemory) { failures := failures }
    | .allocated =>
        Emission (streamOf io)
          (fun output => ∃ digits, Encodes hash.bytes digits ∧
            output = kind.prefix.toUTF8.toList ++ digits ++ "\")".toUTF8.toList)
          (showDigest allocation initial probeCharIO io kind hash { failures := failures }) := by
  revert hprefix
  cases allocation size with
  | outOfMemory =>
      intro hprefix
      have refused : buildPrefix allocation initial kind = .error .outOfMemory := hprefix
      show showDigest allocation initial probeCharIO io kind hash { failures := failures } =
        .error (.string .outOfMemory) { failures := failures }
      unfold showDigest
      rw [refused] <;> rfl
  | allocated =>
      intro hprefix
      obtain ⟨«prefix», run, bytes⟩ := hprefix
      show Emission (streamOf io)
        (fun output => ∃ digits, Encodes hash.bytes digits ∧
          output = kind.prefix.toUTF8.toList ++ digits ++ "\")".toUTF8.toList)
        (showDigest allocation initial probeCharIO io kind hash { failures := failures })
      rw [showDigestAction allocation initial kind hash io «prefix» run hlen]
      apply emissionMono _
        (fun output => output = «prefix».bytes ++
          pairBytes (hash.bytes.map bytePair) ++ "\")".toUTF8.toList)
      · intro output houtput
        refine ⟨pairBytes (hash.bytes.map bytePair), pairBytesEncode hash.bytes, ?_⟩
        rw [← bytes]
        exact houtput
      · exact showActionEmission _ _ _ _ failures


end JuliaLean.Proofs.base.loading.Models1Group9.SHAIO

namespace JuliaLean.Proofs.base.loading.Models1Group9.SHAString
open JuliaLean
open JuliaLean.base.loading
open JuliaLean.base.loading.Models1Group9.SHAString
open JuliaLean.base.pointer (Byte ByteHeap Ptr)
open JuliaLean.base.strings.string (StringAllocationOutcome)
open JuliaLean.Proofs.base.loading.Models1Group9.SHAIO

theorem StringCorrectReasonable_proven : StringCorrectReasonable := by
  intro allocation initial n hash _ _ hn hlen
  exact shaStringComplete allocation initial n hash hn hlen

theorem StringCorrect_proven : StringCorrect := by
  intro allocation initial n hash hn hlen
  exact shaStringComplete allocation initial n hash hn hlen


end JuliaLean.Proofs.base.loading.Models1Group9.SHAString

namespace JuliaLean.Proofs.base.loading.Models1Group9.SHAIO
open JuliaLean
open JuliaLean.base.loading
open JuliaLean.base.loading.Models1Group9.SHAIO
open JuliaLean.base.show
open JuliaLean.base.strings.io

theorem PrintCorrectReasonable_proven : PrintCorrectReasonable := by
  intro kind hash io failures _ hlen
  exact printDigestEmission kind hash io failures hlen

theorem PrintCorrect_proven : PrintCorrect := by
  intro kind hash io failures hlen
  exact printDigestEmission kind hash io failures hlen

theorem ShowCorrectReasonable_proven : ShowCorrectReasonable := by
  intro allocation initial kind hash io failures _ hlen
  cases kind
  · exact showDigestGeneric allocation initial .sha1 hash io failures hlen 6
      (showPrefixOutcomeSha1 allocation initial)
  · exact showDigestGeneric allocation initial .sha256 hash io failures hlen 8
      (showPrefixOutcomeSha256 allocation initial)

theorem ShowCorrect_proven : ShowCorrect := by
  intro allocation initial kind hash io failures hlen
  cases kind
  · exact showDigestGeneric allocation initial .sha1 hash io failures hlen 6
      (showPrefixOutcomeSha1 allocation initial)
  · exact showDigestGeneric allocation initial .sha256 hash io failures hlen 8
      (showPrefixOutcomeSha256 allocation initial)


end JuliaLean.Proofs.base.loading.Models1Group9.SHAIO
