import JuliaLean.Registry.Types

/-!
A finite SSA-use and garbage-collection model for Julia's `AllocOpt` pass at
`f755f49a9e41380d7da126b3c1db9fe7f83dd027`.

The escape flags mirror `src/llvm-alloc-helpers.h:52-94`.  The use classifier
mirrors `src/llvm-alloc-helpers.cpp:188-384`; in particular, `memset` has a
special case while every other LLVM intrinsic is classified only as an address
escape (`:215-239`).  The transformation choice follows
`src/llvm-alloc-opt.cpp:222-338`.
-/

namespace JuliaLean.Codegen.AllocOpt

inductive FieldKind where
  | bits
  | objref
  deriving Repr, BEq, DecidableEq

inductive Value where
  | bits (n : Nat)
  | object (id : Nat)
  deriving Repr, BEq, DecidableEq

/-- Escape-relevant uses accepted by `checkInst`.  `memcpyIn` and `memcpyOut`
stand for LLVM memcpy intrinsics whose allocation operand is respectively the
destination or source. -/
inductive Use where
  | load (offset : Option Nat) (kind : FieldKind)
  | store (offset : Option Nat) (value : Value)
  | atomic (offset : Option Nat) (value : Value)
  | memcpyIn (values : List Value)
  | memcpyOut (field : Nat)
  | memset (knownOffsetAndSize : Bool)
  | pointerCast
  | gcLoaded
  | writeBarrier
  | gcPreserve
  | ccallRoot
  | safepoint
  | pointerFromObjref
  | typeof
  | unknownCall
  | returnObject
  | errorCall
  deriving Repr, BEq, DecidableEq

structure Program where
  layout : List FieldKind
  uses : List Use
  deriving Repr, BEq, DecidableEq

structure MemOp where
  offset : Nat
  kind : FieldKind
  isLoad : Bool
  isStore : Bool
  deriving Repr, BEq, DecidableEq

/-- The flags in `AllocUseInfo`, with the field map represented by a list of
known-offset memory operations. -/
structure AllocUseInfo where
  escaped : Bool := false
  addrescaped : Bool := false
  hasload : Bool := false
  haspreserve : Bool := false
  refload : Bool := false
  refstore : Bool := false
  hastypeof : Bool := false
  hasunknownmem : Bool := false
  returned : Bool := false
  haserror : Bool := false
  hasUnknownObjref : Bool := false
  hasUnknownObjrefAggr : Bool := false
  hasUnknownUnboxed : Bool := false
  memops : List MemOp := []
  deriving Repr, BEq, DecidableEq

private def valueKind : Value → FieldKind
  | .bits _ => .bits
  | .object _ => .objref

private def noteUnknown (info : AllocUseInfo) (kind : FieldKind)
    (isLoad isStore : Bool) : AllocUseInfo :=
  { info with
    hasload := info.hasload || isLoad
    refload := info.refload || (isLoad && kind == .objref)
    refstore := info.refstore || (isStore && kind == .objref)
    hasunknownmem := true
    hasUnknownObjref := info.hasUnknownObjref || kind == .objref
    hasUnknownUnboxed := info.hasUnknownUnboxed || kind == .bits }

private def noteKnown (info : AllocUseInfo) (offset : Nat) (kind : FieldKind)
    (isLoad isStore : Bool) : AllocUseInfo :=
  { info with
    hasload := info.hasload || isLoad
    refload := info.refload || (isLoad && kind == .objref)
    refstore := info.refstore || (isStore && kind == .objref)
    memops := { offset, kind, isLoad, isStore } :: info.memops }

/-- One step of `runEscapeAnalysis`/`checkInst`. -/
def checkUse (info : AllocUseInfo) : Use → AllocUseInfo
  | .load (some offset) kind => noteKnown info offset kind true false
  | .load none kind => noteUnknown info kind true false
  | .store (some offset) value => noteKnown info offset (valueKind value) false true
  | .store none value => noteUnknown info (valueKind value) false true
  | .atomic (some offset) value => noteKnown info offset (valueKind value) true true
  | .atomic none value => noteUnknown info (valueKind value) true true
  | .memcpyIn _ | .memcpyOut _ => { info with addrescaped := true }
  | .memset known => if known then info else { info with hasunknownmem := true }
  | .pointerCast | .gcLoaded | .writeBarrier | .safepoint => info
  | .gcPreserve | .ccallRoot => { info with haspreserve := true }
  | .pointerFromObjref => { info with addrescaped := true }
  | .typeof => { info with hastypeof := true }
  | .unknownCall => { info with escaped := true }
  | .returnObject => { info with returned := true }
  | .errorCall => { info with haserror := true }

/-- Complete use analysis for one allocation. -/
def analyze (program : Program) : AllocUseInfo :=
  program.uses.foldl checkUse {}

def AllocUseInfo.hasRef (info : AllocUseInfo) : Bool :=
  info.hasUnknownObjref || info.memops.any (·.kind == .objref)

def AllocUseInfo.hasUnboxed (info : AllocUseInfo) : Bool :=
  info.hasUnknownUnboxed || info.memops.any (·.kind == .bits)

inductive Decision where
  | keep
  | remove
  | moveToStack
  | splitOnStack
  deriving Repr, BEq, DecidableEq

/-- The ordered choices in `Optimizer::optimizeAll`. -/
def decideTransform (info : AllocUseInfo) : Decision :=
  if info.escaped || info.haserror || info.returned then .keep
  else if !info.addrescaped && !info.hasload &&
      (!info.haspreserve || !info.refstore) then .remove
  else if !info.hasUnknownObjrefAggr && !info.hasunknownmem &&
      !info.addrescaped then .splitOnStack
  else if info.hasUnknownObjrefAggr ||
      (info.hasRef && (info.hasUnboxed || info.addrescaped)) then .keep
  else .moveToStack

/-- A split allocation is represented by one independently addressable stack
cell per source field. -/
def splitOnStack (fields : List Value) : Nat → Option Value :=
  fun offset => fields[offset]?

/-- Reading a split field uses its original source offset. -/
def readSplit (fields : List Value) (offset : Nat) : Option Value :=
  splitOnStack fields offset

/-- A tiny executable GC state.  `live` is the allocation's current contents;
`rooted` records child object IDs that survive the next safepoint. -/
structure GCState where
  live : List Value
  rooted : List Nat
  output : Option Value := none
  deriving Repr, BEq, DecidableEq

private def objectIds (values : List Value) : List Nat :=
  values.filterMap fun
    | .object id => some id
    | .bits _ => none

private def collect (_layout : List FieldKind) (heapAllocated : Bool)
    (state : GCState) : GCState :=
  let traced := if heapAllocated then objectIds state.live else state.rooted
  { state with live := state.live.map fun
      | .object id => if id ∈ traced then .object id else .bits 0
      | value => value }

private def executeUse (layout : List FieldKind) (heapAllocated : Bool)
    (state : GCState) : Use → GCState
  | .store (some offset) value =>
      { state with live := state.live.set offset value }
  | .memcpyIn values => { state with live := values }
  | .memcpyOut field => { state with output := state.live[field]? }
  | .gcPreserve => { state with rooted := objectIds state.live ++ state.rooted }
  | .ccallRoot => { state with rooted := objectIds state.live ++ state.rooted }
  | .safepoint => collect layout heapAllocated state
  | _ => state

/-- Execute the observable fragment before AllocOpt.  A heap object is traced
according to its Julia layout at a safepoint. -/
def observeOriginal (program : Program) : Option Value :=
  let initial : GCState := { live := program.layout.map (fun _ => .bits 0), rooted := [] }
  (program.uses.foldl (executeUse program.layout true) initial).output

/-- `removeAlloc` eliminates a use graph proved to have no observable read. -/
def removeAlloc : Option Value := none

/-- `moveToStack` uses tracked pointer slots exactly when analysis found an
object-reference field; otherwise it creates an untracked byte buffer. -/
def moveToStackUsesTrackedSlots (info : AllocUseInfo) : Bool := info.hasRef

/-- Execute after the ordered `removeAlloc`, `splitOnStack`, or `moveToStack`
decision.  A split representation and a tracked stack move expose object fields
to GC lowering; an untracked byte-buffer move does not. -/
def observeTransformed (program : Program) : Option Value :=
  let info := analyze program
  match decideTransform info with
  | .remove => removeAlloc
  | .moveToStack =>
      let initial : GCState :=
        { live := program.layout.map (fun _ => .bits 0), rooted := [] }
      (program.uses.foldl
        (executeUse program.layout (moveToStackUsesTrackedSlots info)) initial).output
  | .splitOnStack | .keep => observeOriginal program

/-- Every copied object reference in a stack-moved allocation is covered by
tracked pointer slots or by an explicit preserve/ccall root. -/
def ProgramStackPointersRooted (program : Program) : Prop :=
  decideTransform (analyze program) = .moveToStack →
    ∀ values, .memcpyIn values ∈ program.uses →
      ∀ id, .object id ∈ values →
        (analyze program).hasRef = true ∨
        .gcPreserve ∈ program.uses ∨ .ccallRoot ∈ program.uses

/-- Root safety for every use graph accepted by the modeled pass. -/
def StackPointersRooted : Prop :=
  ∀ program, ProgramStackPointersRooted program

/-- Whole-program observational preservation for all allocation-use graphs. -/
def ObservableBehaviorPreserved : Prop :=
  ∀ program, observeOriginal program = observeTransformed program

/-- Splitting fields preserves every in-range and out-of-range read. -/
def SplitFieldsPreserveReads : Prop :=
  ∀ fields offset, readSplit fields offset = fields[offset]?

end JuliaLean.Codegen.AllocOpt
