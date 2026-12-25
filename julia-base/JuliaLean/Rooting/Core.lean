import JuliaLean.Registry.Types

/-!
A source-level model of Julia's pointer-rooting contract at
`f755f49a9e41380d7da126b3c1db9fe7f83dd027`.

Raw pointers carry the identity of the Julia object that owns their storage, but
that identity is ghost state and is not a strong GC reference. A `cconvert`
result may own fresh storage distinct from the original argument. `unsafe_convert`
and `pointer` expose the address without adding a root. `GC.@preserve` adds an
explicit root for its lexical body. A direct `ccall` conversion adds the
`cconvert` result as an implicit root for that call only. Every call that may
allocate is represented by `safepoint`; the collector may reclaim every storage
owner absent from the root set.
-/

namespace JuliaLean.Rooting

abbrev OwnerId := Nat

structure Object where
  owner : OwnerId
  deriving DecidableEq, Repr

structure Conversion where
  owner : OwnerId
  deriving DecidableEq, Repr

structure RawPointer where
  owner : OwnerId
  deriving DecidableEq, Repr

/-- `cconvert` may return the original owner or a fresh conversion owner. -/
def cconvert (_input : Object) (result : Conversion) : Conversion := result

/-- A raw pointer has no strong reference to its conversion result. -/
def unsafeConvert (converted : Conversion) : RawPointer := ⟨converted.owner⟩

/-- The generic `pointer` composition used by Base. -/
def pointer (input : Object) (result : Conversion) : RawPointer :=
  unsafeConvert (cconvert input result)

inductive Event where
  | preserveBegin (owner : OwnerId)
  | preserveEnd (owner : OwnerId)
  | safepoint
  | dereference (pointer : RawPointer)
  | ccallRaw (pointer : RawPointer)
  | ccallConverted (converted : Conversion)
  deriving DecidableEq, Repr

/-- Roots visible during an event. A direct converted `ccall` argument receives
an implicit root; a precomputed raw pointer does not. -/
def rootsDuring (roots : List OwnerId) : Event → List OwnerId
  | .ccallConverted converted => converted.owner :: roots
  | _ => roots

/-- The storage owner required by a pointer-consuming event. -/
def requiredOwner : Event → Option OwnerId
  | .dereference p => some p.owner
  | .ccallRaw p => some p.owner
  | .ccallConverted converted => some converted.owner
  | _ => none

/-- General rooting property: each raw-pointer dereference or C-call argument is
used while the object owning its storage, including a `cconvert` result that
owns temporary storage, is rooted. -/
def useRooted (roots : List OwnerId) (event : Event) : Prop :=
  match requiredOwner event with
  | none => True
  | some owner => owner ∈ rootsDuring roots event

/-- Execute explicit preserve scopes while checking every pointer use. A
safepoint does not itself require a pointer, but it may collect every unrooted
owner before the next use. -/
def WellRootedFrom : List OwnerId → List Event → Prop
  | _, [] => True
  | roots, event :: rest =>
      useRooted roots event ∧
      match event with
      | .preserveBegin owner => WellRootedFrom (owner :: roots) rest
      | .preserveEnd owner => WellRootedFrom (roots.erase owner) rest
      | _ => WellRootedFrom roots rest

def WellRooted (events : List Event) : Prop := WellRootedFrom [] events

/-- Maximal permitted collection at a safepoint. -/
def collect (roots live : List OwnerId) : List OwnerId :=
  live.filter fun owner => owner ∈ roots

/-- `GC.@preserve owner begin ... end`. -/
def explicitlyPreserved (pointer : RawPointer) : List Event :=
  [.preserveBegin pointer.owner, .safepoint, .dereference pointer,
    .preserveEnd pointer.owner]

/-- A direct object argument to `ccall` is converted by the call machinery and
its conversion result is implicitly preserved for the call. -/
def implicitCCall (converted : Conversion) : List Event :=
  [.ccallConverted converted]

/-- Passing a precomputed pointer to `ccall` does not recover its owner. -/
def rawCCall (pointer : RawPointer) : List Event :=
  [.ccallRaw pointer]

end JuliaLean.Rooting
