import JuliaLean.base.iobuffer
import JuliaLean.Registry.Types
import JuliaLean.Reasonable
import JuliaLean.Reasonable.Array

namespace JuliaLean.Proofs.base.iobuffer.ReadonlyCopyVectorLength

open JuliaLean JuliaLean.base.iobuffer

/-- Copy preserves the unread bytes of every valid vector-backed, read-only buffer.
The constructor is the Vector dispatch of `IOBuffer(data; read=true, write=false)`
(base/iobuffer.jl:141-161, 230-244). The copy promise already appears as
`CopyObservableContract` in the parent proof module. -/
def ReadOnlyVectorCopyContents : Prop :=
  ∀ (v : Vec) (maxsize : Int) (original copied : BufferState),
    VecValid7 v →
    genericIOBuffer (.vec v) true false true false maxsize false = .ok original →
    copyModel (fun _ n => stringMemoryBytes n.val) original = .ok copied →
    slice copied.data copied.ptr.val copied.size.val =
      slice original.data original.ptr.val original.size.val

/-- Three initialized bytes, with the last removed from the Vector before construction.
This is the backing storage and logical window of `pop!(UInt8[0x41, 0x42, 0x43])`.
No custom storage or externally mutated buffer is required. -/
def vectorAfterPop : Vec := { mem := [0x41, 0x42, 0x43], off := 0, len := 2 }

def original : BufferState :=
  { newBuf vectorAfterPop.mem true true false true false (i 3) with size := i 2 }

def copied : BufferState :=
  newBuf vectorAfterPop.mem true true false true false (i 3)

theorem vectorAfterPop_valid : VecValid7 vectorAfterPop := by
  unfold VecValid7 MemoryLengthValid7
  decide

theorem original_constructed :
    genericIOBuffer (.vec vectorAfterPop) true false true false 3 false = .ok original := by
  rfl

theorem original_valid : DocumentedInvariant7 original := by
  unfold DocumentedInvariant7 MemoryLengthValid7
  decide

/-- This uses the installed `source_copy` through `copyModel`. Its read-only branch
reconstructs size from backing memory length and never calls the allocator. -/
theorem copied_constructed :
    copyModel (fun _ n => stringMemoryBytes n.val) original = .ok copied := by
  rfl

theorem readOnlyVectorCopyContents_refuted : ¬ ReadOnlyVectorCopyContents := by
  intro h
  have mismatch := h vectorAfterPop 3 original copied vectorAfterPop_valid
    original_constructed copied_constructed
  have unequal : slice copied.data copied.ptr.val copied.size.val ≠
      slice original.data original.ptr.val original.size.val := by decide
  exact unequal mismatch

open JuliaLean.Reasonable

def ReadOnlyVectorCopyContentsReasonable : Prop :=
  ∀ (v : Vec) (maxsize : Int) (original copied : BufferState),
    ReasonableArray [(1, (v.len : Int))] v.len →
    ReasonableInt (v.mem.length : Int) → ReasonableInt maxsize → VecValid7 v →
    genericIOBuffer (.vec v) true false true false maxsize false = .ok original →
    copyModel (fun _ n => stringMemoryBytes n.val) original = .ok copied →
    slice copied.data copied.ptr.val copied.size.val =
      slice original.data original.ptr.val original.size.val

theorem readOnlyVectorCopyContentsReasonable_weaken :
    ReadOnlyVectorCopyContents → ReadOnlyVectorCopyContentsReasonable :=
  fun h v maxsize orig copy _ _ _ => h v maxsize orig copy

theorem readOnlyVectorCopyContentsReasonable_refuted : ¬ ReadOnlyVectorCopyContentsReasonable := by
  intro h
  have bad := h vectorAfterPop 3 original copied (by decide) (by decide) (by decide)
    vectorAfterPop_valid original_constructed copied_constructed
  exact (by decide : slice copied.data copied.ptr.val copied.size.val ≠
    slice original.data original.ptr.val original.size.val) bad

def entries : List JuliaLean.Registry.Entry := [{
  id := "iobuffer-readonly-copy-vector-length"
  juliaFile := "base/iobuffer.jl"
  juliaFns := ["IOBuffer(data::Vector{UInt8})", "copy(::GenericIOBuffer)"]
  statement := "Copying a valid read-only vector-backed buffer preserves its unread bytes."
  source := "copy observable-value invariant; base/iobuffer.jl:141-161, 230-244, 302-332"
  status := .refuted
  prop := ``ReadOnlyVectorCopyContents
  thm := some ``readOnlyVectorCopyContents_refuted
  rprop := some ``ReadOnlyVectorCopyContentsReasonable
  rweaken := some ``readOnlyVectorCopyContentsReasonable_weaken
  rstatus := .refuted, rthm := some ``readOnlyVectorCopyContentsReasonable_refuted
  issue := "same root cause as bugs/iocov-iobuffer-copy.yaml"
  notes := "An initialized three-byte vector shortened by pop! contains two bytes, but reading a copy of its default read-only IOBuffer returns all three. Reproduced on 1.13.2/45b6d15 and target f755f49."
}]

end JuliaLean.Proofs.base.iobuffer.ReadonlyCopyVectorLength
