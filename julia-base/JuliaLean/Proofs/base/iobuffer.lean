import JuliaLean.base.iobuffer
import JuliaLean.Proofs.base.int
import JuliaLean.Registry.Types
import JuliaLean.Reasonable
import JuliaLean.Proofs.base.iobuffer.memory_safety

/-!
Properties for `base/iobuffer.jl` stated over the source-mirrored `BufferState` model.
Every buffer premise is the field invariant. Each registry entry records a proved contract, a
refutation, or a property still open.
-/

namespace JuliaLean.Proofs.base.iobuffer

open JuliaLean JuliaLean.Registry JuliaLean.base.iobuffer JuliaLean.Reasonable

instance instDecidableEqExceptIOErr {α} [DecidableEq α] : DecidableEq (Except IOErr α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => isFalse (fun e => nomatch e)
  | .error _, .ok _ => isFalse (fun e => nomatch e)

def resultOf {α} (m : M α) (io : BufferState) : Except IOErr α :=
  match m.run io with
  | .ok a _ => .ok a
  | .error e _ => .error e

def stateOf {α} (m : M α) (io : BufferState) : BufferState :=
  match m.run io with
  | .ok _ s => s
  | .error _ s => s

def content (io : BufferState) : List UInt8 :=
  slice io.data ((getOffset io).val + 1) io.size.val

def available (io : BufferState) : List UInt8 := slice io.data io.ptr.val io.size.val

def positionWithin (io : BufferState) : Prop :=
  0 ≤ (source_position io).val ∧ (source_position io).val ≤ (logicalSize io).val

def observe (io : BufferState) : List UInt8 × Int × List UInt8 :=
  (content io, (source_position io).val, available io)

/-- The list models a Julia `Vector{UInt8}`, whose length is a nonnegative `Int`. -/
def vectorBytesValid (bytes : List UInt8) : Prop := bytes.length < 2 ^ 63



def defaultBufferState : BufferState :=
  { data := [], isMemory := false, reinit := false, readable := false, writable := false,
    seekable := false, append := false, size := zero, maxsize := zero, ptr := one,
    offset := zero, mark := JuliaLean.base.int.lit .i64 (-1) }

instance : Inhabited BufferState := ⟨defaultBufferState⟩

abbrev CtorM := StateT BufferState (Except IOErr)

instance : MonadExceptOf JuliaLean.base.abstractarray.ArrayError CtorM where
  throw
    | .julia e => fun _ => .error (.jl e)
    | .dimensionMismatch msg => fun _ => .error (.jl (.argumentError msg))
    | .canonicalIndex fn _ => fun _ => .error (.jl (.argumentError fn))
    | .errorException msg => fun _ => .error (.errorException msg)
    | .assertionError msg => fun _ => .error (.errorException msg)
    | .showError error => fun _ => .error (.showError error)
  tryCatch body handler := fun s =>
    match body s with
    | .ok a => .ok a
    | .error (.jl e) => handler (.julia e) s
    | .error e => .error e

def runCtorM (act : CtorM Unit) : Except IOErr BufferState :=
  (act.run default).map Prod.snd

def runNewGenericBuffer {T : Type} (data : T) (dataBytes : T → List UInt8)
    (isMemory : T → Bool) (readable writable seekable append : Bool) (maxsize : I) : BufferState :=
  match runCtorM (source_new_generic_iobuffer (ctorStateAccess (isMemory data))
      (fun _ => pure (dataBytes data).length) (fun n => pure (i n)) (dataBytes data)
      readable writable seekable append maxsize) with
  | .ok io => io
  | .error _ => default

def runGenericIOBufferTyped (requireOneBased : DataArg → Except IOErr Unit)
    (data : DataArg) (readable writable seekable append : Bool) (maxsize : Int)
    (truncate : Bool) : Except IOErr BufferState :=
  runCtorM (source_GenericIOBuffer_typed (ctorStateAccess (dataIsMemory data))
    (fun _ => StateT.lift (requireOneBased data >>= fun _ => .ok false))
    (fun d => pure d.length) (fun n => pure (i n))
    (fun m => StateT.lift (toI m))
    (dataBytes data) readable writable seekable append maxsize truncate)

def runGenericIOBuffer (data : DataArg) (readable writable seekable append : Bool)
    (maxsize : Int) (truncate : Bool) : Except IOErr BufferState :=
  runCtorM (source_GenericIOBuffer (ctorStateAccess (dataIsMemory data))
    (fun _ => pure (i 1)) pure (fun d => pure d.length) (fun n => StateT.lift (toI n))
    (fun m => StateT.lift (toI m))
    (dataBytes data) readable writable seekable append maxsize truncate)

def runGenericIOBufferVector (v : Vec) (readable writable seekable append : Bool)
    (maxsize : Int) (truncate : Bool) : Except IOErr BufferState :=
  runCtorM (source_GenericIOBuffer_Vector (ctorStateAccess true)
    (fun _ => pure v) (fun w => pure w.mem) (fun w => pure (i (w.off + 1)))
    (fun w => pure (i w.len)) (fun m => pure (i m.length))
    (fun m => StateT.lift (toI m))
    v readable writable seekable append maxsize truncate)

def runIOBufferData (sizehint : DataArg → Int → Except IOErr DataArg)
    (data : DataArg) (read write append truncate : Option Bool) (maxsize : Int)
    (sizeHint : Option Int) : Except IOErr BufferState :=
  StateT.run' (s := data) do
    source_IOBuffer_data (m := StateT DataArg (Except IOErr))
      (fun _ n => do let d ← get; let d' ← StateT.lift (sizehint d n); set d')
      (fun _ r w s a mz tr => do
        let d ← get
        match d with
        | .vec v => StateT.lift (runGenericIOBufferVector v r w s a mz tr)
        | _ => StateT.lift (runGenericIOBuffer d r w s a mz tr))
      data read write append truncate maxsize sizeHint

def runIOBufferEmpty (read write append truncate : Option Bool) (maxsize : Int)
    (sizehint : Option Int) : Except IOErr BufferState :=
  runCtorM (source_IOBuffer_empty (ctorStateAccess true)
    (fun m => StateT.lift (toI m)) (fun h => StateT.lift (toI h))
    (fun sz => StateT.lift (stringMemoryBytes sz.val))
    (fun m => pure m.length) (fun n => pure (i n))
    read write append truncate maxsize sizehint)

def runPipeBufferData (data : DataArg) (maxsize : I) : Except IOErr BufferState :=
  source_PipeBuffer_data (m := Except IOErr)
    (fun d r w s a mz tr =>
      match d with
      | .vec v => runGenericIOBufferVector v r w s a mz.val tr
      | _ => runGenericIOBuffer d r w s a mz.val tr)
    data maxsize

def runPipeBufferKeyword {N : Type} (keyword : KeywordInt N)
    (data : DataArg) (maxsize : N) : Except IOErr BufferState := do
  let maximum ← assertKeywordInt keyword maxsize
  runPipeBufferData data maximum

def runPipeBufferMaxsize (t : IntTy) (maxsize : Int) : Except IOErr BufferState :=
  runCtorM (source_PipeBuffer_maxsize (ctorStateAccess true)
    (fun m => StateT.lift (stringMemoryBytes m))
    (fun m => if t != .i64 then StateT.lift (.error .typeError) else pure (i m))
    (fun mem mz => do
      let x ← StateT.lift (runPipeBufferData (.mem mem) mz)
      set x)
    maxsize)

def runTruncatedPipebuffer (data : DataArg) (maxsize : I) : Except IOErr BufferState :=
  runCtorM (source_truncated_pipebuffer (ctorStateAccess (dataIsMemory data))
    (fun d => do
      let buf ← StateT.lift (runPipeBufferData d imaxval)
      set buf)
    data maxsize)

def untilSpec (bytes : List UInt8) (delimiter : UInt8) (keep : Bool) : List UInt8 :=
  match bytes.idxOf? delimiter with
  | some k => bytes.take (if keep then k + 1 else k)
  | none => bytes

def afterSpec (bytes : List UInt8) (delimiter : UInt8) : List UInt8 :=
  match bytes.idxOf? delimiter with
  | some k => bytes.drop (k + 1)
  | none => []

def lineSpec (bytes : List UInt8) (keep : Bool) : List UInt8 :=
  match bytes.idxOf? 0x0a with
  | some k =>
      if keep then bytes.take (k + 1)
      else if 0 < k && bytes[k - 1]! = 0x0d then bytes.take (k - 1)
      else bytes.take k
  | none => bytes

def stripNewline (line : List UInt8) : List UInt8 :=
  if line.getLast? = some 0x0a then
    if line.dropLast.getLast? = some 0x0d then line.dropLast.dropLast else line.dropLast
  else line

/-! Shared-state interfaces for the reference-based source models. The fields
below are primitive heap observations and external callees, never IOBuffer results. -/
structure BufferWorld where
  Heap : Type
  Ref : Type
  Data : Type
  NewData : Type
  Vector : Type
  View : Type
  StringRef : Type
  Stream : Type
  VectorRef : Type
  Cancel : Type
  fields : Heap → Ref → Fields Data
  setFields : Heap → Ref → Fields Data → Heap
  newFields : Fields Data → EStateM IOErr Heap Ref
  memoryType : Heap → Ref → Bool
  bytes : Heap → Data → List UInt8
  vectorStringOps : StringVectorOps (EStateM IOErr Heap) Vector VectorRef Data StringRef
  emptyMemory : EStateM IOErr Heap Data
  memoryref : Data → I → EStateM IOErr Heap VectorRef
  wrapCheck : VectorRef → List I → EStateM IOErr Heap VectorRef
  newArray : VectorRef → List I → EStateM IOErr Heap Vector
  allocateString : U → EStateM IOErr Heap StringRef
  stringToMemory : StringRef → EStateM IOErr Heap Data
  memoryLength : Data → I
  memoryrefBase : Data → EStateM IOErr Heap VectorRef
  vectorType : Heap → Data → Bool
  dataReference : Data → EStateM IOErr Heap VectorRef
  referenceMemory : VectorRef → EStateM IOErr Heap Data
  memoryOffset : VectorRef → EStateM IOErr Heap I
  dataLength : Data → EStateM IOErr Heap I
  firstIndex : Data → EStateM IOErr Heap I
  sizehint : Data → Int → EStateM IOErr Heap Unit
  vectorBytes : Heap → Vector → List UInt8
  vectorFromBytes : List UInt8 → EStateM IOErr Heap Vector
  stringBytes : Heap → StringRef → List UInt8
  outputBytes : Heap → Ref → List UInt8
  streamBytes : Heap → Stream → List UInt8
  storage : Storage (EStateM IOErr Heap) Ref Data NewData
  copyVector : Vector → I → Data → I → I → EStateM IOErr Heap Vector
  readInto : Ref → Vector → EStateM IOErr Heap Vector
  vectorLength : Vector → EStateM IOErr Heap I
  vectorResize : Vector → I → EStateM IOErr Heap Unit
  vectorBounds : Vector → I → EStateM IOErr Heap Unit
  vectorPointer : Vector → EStateM IOErr Heap (JuliaLean.base.pointer.Ptr Byte)
  pointerBytes : Heap → JuliaLean.base.pointer.Ptr Byte → Nat → List UInt8
  validPointer : Heap → JuliaLean.base.pointer.Ptr Byte → U → Prop
  getIndex : Data → I → EStateM IOErr Heap Byte
  getIndexU : Data → U → EStateM IOErr Heap Byte
  setIndex : Data → Byte → I → EStateM IOErr Heap Unit
  setIndexU : Data → Byte → U → EStateM IOErr Heap Unit
  dense : Heap → Data → Bool
  pointer : Data → I → EStateM IOErr Heap (JuliaLean.base.pointer.Ptr Byte)
  load : JuliaLean.base.pointer.Ptr Byte → U → EStateM IOErr Heap Byte
  store : JuliaLean.base.pointer.Ptr Byte → Byte → U → EStateM IOErr Heap Unit
  copyPointer : JuliaLean.base.pointer.Ptr Byte → JuliaLean.base.pointer.Ptr Byte → U →
    EStateM IOErr Heap (JuliaLean.base.pointer.Ptr Byte)
  precheck : Cancel → EStateM IOErr Heap Unit
  defaultCancel : Cancel
  isDefault : Cancel → EStateM IOErr Heap Bool
  isDefaultPure : Cancel → Bool
  checkCancel : Cancel → EStateM IOErr Heap Cancel
  view : Data → I → I → EStateM IOErr Heap View
  viewBytes : Heap → View → List UInt8
  findFirst : Byte → View → EStateM IOErr Heap (Option I)
  viewLength : View → EStateM IOErr Heap I
  viewIndex : View → I → EStateM IOErr Heap Byte
  writeView : Ref → View → EStateM IOErr Heap Unit
  writeViewToken : Ref → View → Cancel → EStateM IOErr Heap Unit
  identical : Ref → Ref → EStateM IOErr Heap Bool
  copyStream : Ref → Stream → Byte → Bool → EStateM IOErr Heap Unit
  copyStreamToken : Ref → Stream → Byte → Bool → Cancel → EStateM IOErr Heap Unit
  vectorLast : Vector → EStateM IOErr Heap Byte
  vectorPop : Vector → EStateM IOErr Heap Unit
  writeVector : Ref → Vector → Cancel → EStateM IOErr Heap Unit
  spanLength : I → I → EStateM IOErr Heap I
  spanEmpty : I → I → EStateM IOErr Heap Bool
  emptyString : EStateM IOErr Heap StringRef
  memoryToString : Data → I → EStateM IOErr Heap StringRef
  copyMemory : Data → I → Data → I → I → EStateM IOErr Heap Unit
  takeMemory : Data → EStateM IOErr Heap StringRef
  member : Byte → View → EStateM IOErr Heap Bool
  lock : Ref → EStateM IOErr Heap Unit
  unlock : Ref → EStateM IOErr Heap Unit
  print : Ref → ShowArgument → EStateM IOErr Heap Unit
  printed : Heap → Ref → List ShowArgument

abbrev WorldM (w : BufferWorld) := EStateM IOErr w.Heap

def worldAccess (w : BufferWorld) : Access (WorldM w) w.Ref w.Data where
  get := fun ref => do pure (w.fields (← get) ref)
  set := fun ref fields => modify fun heap => w.setFields heap ref fields
  new := w.newFields
  isIOBuffer := fun ref => do pure (w.memoryType (← get) ref)

instance {H : Type} : MonadExceptOf JuliaLean.base.abstractarray.ArrayError (EStateM IOErr H) where
  throw
    | .julia error => throw (.jl error)
    | .dimensionMismatch message => throw (.jl (.argumentError message))
    | .canonicalIndex name _ => throw (.jl (.argumentError name))
    | .errorException message => throw (.errorException message)
    | .assertionError message => throw (.errorException message)
    | .showError error => throw (.showError error)
  tryCatch body handler := fun heap =>
    match body heap with
    | .ok value next => .ok value next
    | .error (.jl error) next => handler (.julia error) next
    | .error error next => .error error next

def worldMemoryUInt (w : BufferWorld) (count : U) : WorldM w w.Data :=
  source_StringMemory (fun n : U => liftNative (JuliaLean.base.int.convert .u64 n))
    w.allocateString w.stringToMemory count

def worldMemoryInt (w : BufferWorld) (count : I) : WorldM w w.Data :=
  source_StringMemory (fun n : I => liftNative (JuliaLean.base.int.convert .u64 n))
    w.allocateString w.stringToMemory count

def worldAllocateVector (w : BufferWorld) (count : I) : WorldM w w.Vector :=
  source_StringVector (fun n : I => liftNative (JuliaLean.base.int.convert .u64 n))
    w.allocateString w.stringToMemory w.memoryrefBase w.memoryLength w.newArray count

def worldNewBuffer (w : BufferWorld) : WorldM w w.Ref :=
  source_IOBuffer_empty (worldAccess w)
    (fun n : I => liftNative (JuliaLean.base.int.convert .i64 n))
    (fun n : I => liftNative (JuliaLean.base.int.convert .i64 n))
    (worldMemoryInt w) (fun data => pure (w.memoryLength data)) pure
    (some true) (some true) none none imaxval none

def worldWrapVector (w : BufferWorld) (memory : w.Data) (first count : I) : WorldM w w.Vector := do
  let reference ← w.memoryref memory first
  JuliaLean.base.array.wrapRefLength
    (fun n : I => liftNative (JuliaLean.base.int.convert .i64 n))
    w.wrapCheck w.newArray reference count

def worldGenericConstructor (w : BufferWorld) (data : w.Data)
    (readable writable seekable append : Bool) (maxsize : Int) (truncate : Bool) : WorldM w w.Ref := do
  if w.vectorType (← get) data then
    source_GenericIOBuffer_Vector (worldAccess w) w.dataReference w.referenceMemory w.memoryOffset
      w.dataLength (fun memory => pure (w.memoryLength memory))
      (fun n => liftIO (toI n)) data readable writable seekable append maxsize truncate
  else
    source_GenericIOBuffer_typed (worldAccess w)
      (hasOffsetVector w.firstIndex pure) w.storage.length w.storage.lengthToInt
      (fun n => liftIO (toI n)) data readable writable seekable append maxsize truncate

def worldDataConstructor (w : BufferWorld) (data : w.Data)
    (read write append truncate : Option Bool) (maxsize : Int) (hint : Option Int) : WorldM w w.Ref :=
  source_IOBuffer_data w.sizehint (worldGenericConstructor w)
    data read write append truncate maxsize hint

def worldEmptyConstructor (w : BufferWorld) (read write append truncate : Option Bool)
    (maxsize : Int) (hint : Option Int) : WorldM w w.Ref :=
  source_IOBuffer_empty (worldAccess w) (fun n => liftIO (toI n)) (fun n => liftIO (toI n))
    (worldMemoryInt w) (fun memory => pure (w.memoryLength memory)) pure
    read write append truncate maxsize hint

def worldSnapshot (w : BufferWorld) (heap : w.Heap) (ref : w.Ref) : BufferState :=
  { data := w.bytes heap (w.fields heap ref).data
    isMemory := w.memoryType heap ref
    reinit := (w.fields heap ref).reinit
    readable := (w.fields heap ref).readable
    writable := (w.fields heap ref).writable
    seekable := (w.fields heap ref).seekable
    append := (w.fields heap ref).append
    size := (w.fields heap ref).size
    maxsize := (w.fields heap ref).maxsize
    ptr := (w.fields heap ref).ptr
    offset := (w.fields heap ref).offset
    mark := (w.fields heap ref).mark }

def worldReadBang (w : BufferWorld) (dest : JuliaLean.base.pointer.Ptr Byte)
    (data : w.Data) (start : I) (count : U) : WorldM w Unit := do
  if w.dense (← get) data then
    source_unsafe_read_dense w.pointer w.copyPointer dest data start count
  else
    source_unsafe_read_vector
      (fun first index => pure (JuliaLean.base.int.binop JuliaLean.base.int.sub
        (JuliaLean.base.int.binop JuliaLean.base.int.add first index) (i 1)))
      w.getIndexU w.store dest data start count

def worldWrite (w : BufferWorld) (ref : w.Ref) (pointer : JuliaLean.base.pointer.Ptr Byte)
    (count : U) (cancel : w.Cancel) : WorldM w I :=
  source_unsafe_write (worldAccess w) w.storage w.precheck
    (fun data pointer first count => do
      if w.dense (← get) data then
        source_unsafe_write_dense w.setIndex w.load w.pointer w.copyPointer data pointer first count
      else
        source_unsafe_write_vector w.setIndexU (fun p => w.load p (u 1))
          (fun p => pure (pointerAdvance p)) data pointer first count
        pure (.inl ()))
    ref pointer count cancel

def worldReadBytes (w : BufferWorld) (ref : w.Ref) (dest : w.Vector) (count : I) : WorldM w I :=
  source_readbytes_int (worldAccess w) w.vectorLength w.vectorResize w.vectorBounds
    w.vectorPointer (worldReadBang w) ref dest count

def worldReadDefault (w : BufferWorld) (ref : w.Ref) (dest : w.Vector) (count : Option I) : WorldM w I :=
  source_readbytes_default (worldAccess w) w.vectorLength pure w.vectorLength w.vectorResize
    w.vectorBounds w.vectorPointer (worldReadBang w) ref dest count

def worldTake (w : BufferWorld) (ref : w.Ref) : WorldM w w.Vector :=
  source_take_IOBuffer (worldAccess w) (worldAllocateVector w) (worldWrapVector w) w.copyVector ref

def worldTakeGeneric (w : BufferWorld) (ref : w.Ref) : WorldM w w.Vector :=
  source_take_generic (worldAccess w) (worldAllocateVector w) w.copyVector w.readInto ref

def worldTakestring (w : BufferWorld) (ref : w.Ref) : WorldM w w.StringRef :=
  source_takestring_IOBuffer (worldAccess w) w.spanLength w.spanEmpty w.emptyString
    w.memoryToString (worldMemoryUInt w) (worldMemoryInt w) w.copyMemory w.takeMemory ref

def worldTruncate (w : BufferWorld) (ref : w.Ref) (count : Int) : WorldM w w.Ref :=
  source_truncate (worldAccess w) w.storage (fun n => pure (decide (n < 0)))
    (fun n limit => pure (decide (limit.val < n))) (fun n => liftIO (toI n)) toString ref count

def worldCopyuntil (w : BufferWorld) (out ref : w.Ref) (delimiter : Byte)
    (keep : Bool) (cancel : w.Cancel) : WorldM w w.Ref :=
  source_copyuntil (worldAccess w) w.view w.findFirst w.viewLength w.viewIndex w.isDefault
    w.writeView w.writeViewToken out ref delimiter keep cancel

def worldCopyline (w : BufferWorld) (out ref : w.Ref) (keep : Bool) (cancel : w.Cancel) : WorldM w w.Ref :=
  source_copyline_read (worldAccess w) w.view w.findFirst w.viewLength w.viewIndex
    w.isDefaultPure
    w.writeView w.writeViewToken out ref keep cancel

def worldRead (w : BufferWorld) (ref : w.Ref) (count : Int) : WorldM w w.Vector :=
  source_read_n (worldAccess w) (fun n available => liftIO (toI (min n available.val)))
    (worldAllocateVector w) w.readInto ref count

def worldReadAll (w : BufferWorld) (ref : w.Ref) : WorldM w w.Vector :=
  source_readavailable (worldAccess w) (worldAllocateVector w) w.readInto ref

def worldWriteByte (w : BufferWorld) (ref : w.Ref) (byte : Byte) : WorldM w I :=
  source_write_uint8 (worldAccess w) w.storage (fun data index byte => w.setIndex data byte index) ref byte

def worldReadByte (w : BufferWorld) (ref : w.Ref) : WorldM w Byte :=
  source_read_uint8 (worldAccess w) w.getIndex ref

def worldTakestringGeneric (w : BufferWorld) (ref : w.Ref) : WorldM w w.StringRef :=
  source_takestring_generic (worldTakeGeneric w) (stringVectorConvert w.vectorStringOps) ref

def worldUnsafeTake (w : BufferWorld) (ref : w.Ref) : WorldM w w.Vector :=
  source_unsafe_take (worldAccess w) w.emptyMemory w.memoryref w.wrapCheck w.newArray
    (fun n => liftNative (JuliaLean.base.int.convert .i64 n)) ref

def worldUnsafeTakestring (w : BufferWorld) (ref : w.Ref) : WorldM w w.StringRef :=
  source_unsafe_takestring (worldAccess w) w.spanLength w.spanEmpty w.emptyString
    w.memoryToString (worldMemoryUInt w) w.copyMemory w.takeMemory ref

def worldCopylineBuffer (w : BufferWorld) (out : w.Ref) (stream : w.Stream)
    (keep : Bool) (cancel : w.Cancel) : WorldM w w.Ref :=
  source_copyline_buffer (worldAccess w) w.isDefault w.checkCancel (worldNewBuffer w)
    w.copyStream w.copyStreamToken (worldTake w) w.vectorLength w.vectorLast w.vectorPop
    w.writeVector w.getIndex out stream keep cancel

def worldShow (w : BufferWorld) (out ref : w.Ref) : WorldM w Unit :=
  source_show (E := IOErr) (worldAccess w) w.lock w.unlock w.print out ref

def worldResult {H A : Type} (action : EStateM IOErr H A) (heap : H) : Except IOErr A :=
  match action.run heap with
  | .ok value _ => .ok value
  | .error error _ => .error error

def worldState {H A : Type} (action : EStateM IOErr H A) (heap : H) : H :=
  match action.run heap with
  | .ok _ next => next
  | .error _ next => next

def worldAfter {A : Type} (w : BufferWorld) (action : WorldM w A) (heap : w.Heap)
    (ref : w.Ref) : BufferState := worldSnapshot w (worldState action heap) ref

def worldValid (w : BufferWorld) (heap : w.Heap) (ref : w.Ref) : Prop :=
  stateInvariant (worldSnapshot w heap ref)

/-- Field assignment leaves the object's type and the backing arrays unchanged. -/
structure WorldFieldLaws (w : BufferWorld) : Prop where
  fields : ∀ heap ref fields, w.fields (w.setFields heap ref fields) ref = fields
  memoryType : ∀ heap ref fields, w.memoryType (w.setFields heap ref fields) ref = w.memoryType heap ref
  bytes : ∀ heap ref fields data, w.bytes (w.setFields heap ref fields) data = w.bytes heap data

/-- A read from the array observes its bytes without changing the heap. -/
def WorldByteIndexLaw (w : BufferWorld) : Prop :=
  ∀ (heap : w.Heap) data index, w.getIndex data index heap =
    match getUnchecked (w.bytes heap data) index with
    | .ok byte => .ok (JuliaLean.base.int.lit .u8 byte.toNat) heap
    | .error error => .error error heap

def worldWriteBytes (w : BufferWorld) (ref : w.Ref) (bytes : List UInt8) : WorldM w I := do
  let vector ← w.vectorFromBytes bytes
  let pointer ← w.vectorPointer vector
  worldWrite w ref pointer (u bytes.length) w.defaultCancel

def worldCopylineIO (w : BufferWorld) (out ref : w.Ref) (keep : Bool) (cancel : w.Cancel) : WorldM w w.Ref :=
  source_copyline_IO (worldAccess w) w.view w.findFirst w.viewLength w.viewIndex
    w.isDefaultPure w.writeView w.writeViewToken out ref keep cancel

def worldCopylineBufferBuffer (w : BufferWorld) (out ref : w.Ref) (keep : Bool)
    (cancel : w.Cancel) : WorldM w w.Ref :=
  source_copyline_buffer_buffer (worldAccess w) w.view w.findFirst w.viewLength w.viewIndex
    w.isDefaultPure w.writeView w.writeViewToken out ref keep cancel

inductive WorldAction (w : BufferWorld) where
  | write (pointer : JuliaLean.base.pointer.Ptr Byte) (count : U)
  | read (count : Int)

def runWorldActions (w : BufferWorld) (ref : w.Ref) : List (WorldAction w) →
    WorldM w (List UInt8 × List UInt8)
  | [] => pure ([], [])
  | .write pointer count :: actions => do
      let bytes := w.pointerBytes (← get) pointer count.val.toNat
      let accepted ← worldWrite w ref pointer count w.defaultCancel
      let (observed, writes) ← runWorldActions w ref actions
      pure (observed, bytes.take accepted.val.toNat ++ writes)
  | .read count :: actions => do
      let vector ← worldRead w ref count
      let bytes := w.vectorBytes (← get) vector
      let (observed, writes) ← runWorldActions w ref actions
      pure (bytes ++ observed, writes)

def worldActionsValid (w : BufferWorld) (ref : w.Ref) (heap : w.Heap) :
    List (WorldAction w) → Prop
  | [] => True
  | .write pointer count :: actions =>
      w.validPointer heap pointer count ∧
      worldActionsValid w ref
        (worldState (worldWrite w ref pointer count w.defaultCancel) heap) actions
  | .read count :: actions =>
      0 ≤ count ∧ worldActionsValid w ref (worldState (worldRead w ref count) heap) actions

def ReasonableBufferState (io : BufferState) : Prop :=
  ReasonableInt io.data.length ∧
  ReasonableJInt io.size ∧ ReasonableJInt io.maxsize ∧ ReasonableJInt io.ptr ∧
  ReasonableJInt io.offset ∧ ReasonableJInt io.mark

def ReasonableWorldAt (w : BufferWorld) (heap : w.Heap) (ref : w.Ref) : Prop :=
  ReasonableBufferState (worldSnapshot w heap ref)

def ReasonablePointer (pointer : JuliaLean.base.pointer.Ptr Byte) : Prop :=
  ReasonableJInt pointer.address

def ReasonablePointerCount (pointer : JuliaLean.base.pointer.Ptr Byte) (count : U) : Prop :=
  ReasonablePointer pointer ∧ ReasonableJInt count

def ReasonableWorldActions (w : BufferWorld) : List (WorldAction w) → Prop
  | [] => True
  | .write pointer count :: actions =>
      ReasonablePointerCount pointer count ∧ ReasonableWorldActions w actions
  | .read count :: actions =>
      ReasonableInt count ∧ ReasonableWorldActions w actions

def ReasonableVec (v : Vec) : Prop :=
  ReasonableInt v.mem.length ∧ ReasonableInt v.off ∧ ReasonableInt v.len


/-! ## Core buffer contracts -/

/-- Position/file-size identities hold and successful operations preserve the field invariant. -/
def InvariantHolds : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref →
    let io := worldSnapshot w heap ref
    positionWithin io ∧ 0 ≤ (source_bytesavailable io).val ∧
    (source_eof io = true ↔ (source_bytesavailable io).val = 0) ∧
    (io.seekable = true →
      (source_position io).val + (source_bytesavailable io).val = (source_filesize io).val) ∧
    (∀ pointer count cancel, w.validPointer heap pointer count →
      (∀ written, worldResult (worldWrite w ref pointer count cancel) heap = .ok written →
        stateInvariant (worldAfter w (worldWrite w ref pointer count cancel) heap ref)) ∧
      (∀ returned, worldResult (source_ensureroom (worldAccess w) w.storage ref count) heap = .ok returned →
        stateInvariant (worldAfter w (source_ensureroom (worldAccess w) w.storage ref count) heap ref))) ∧
    (∀ byte, worldResult (worldReadByte w ref) heap = .ok byte →
      stateInvariant (worldAfter w (worldReadByte w ref) heap ref)) ∧
    (∀ n : Int,
      (worldResult (source_seek (worldAccess w) ref (clampToI n)) heap = .ok ref →
        stateInvariant (worldAfter w (source_seek (worldAccess w) ref (clampToI n)) heap ref)) ∧
      (worldResult (source_skip (worldAccess w) (source_seek (worldAccess w)) ref (clampToI n)) heap = .ok ref →
        stateInvariant (worldAfter w
          (source_skip (worldAccess w) (source_seek (worldAccess w)) ref (clampToI n)) heap ref))) ∧
    (resultOf source_closewrite io = .ok () → stateInvariant (stateOf source_closewrite io)) ∧
    (∀ n returned, worldResult (worldTruncate w ref n) heap = .ok returned →
      stateInvariant (worldAfter w (worldTruncate w ref n) heap ref)) ∧
    (∀ deleted, worldResult (source_compact (worldAccess w) w.storage ref) heap = .ok deleted →
      stateInvariant (worldAfter w (source_compact (worldAccess w) w.storage ref) heap ref)) ∧
    (∀ taken, worldResult (worldTakeGeneric w ref) heap = .ok taken →
      stateInvariant (worldAfter w (worldTakeGeneric w ref) heap ref)) ∧
    (∀ taken, worldResult (worldTake w ref) heap = .ok taken →
      stateInvariant (worldAfter w (worldTake w ref) heap ref)) ∧
    (worldResult (source_close (worldAccess w) w.storage ref) heap = .ok () →
      stateInvariant (worldAfter w (source_close (worldAccess w) w.storage ref) heap ref))

/-- Checked reads, writes, compaction, resizing, and unsafe reads stay inside backing bytes. -/
def NoOutOfBounds : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref → ∀ pointer count cancel,
    w.validPointer heap pointer count →
    worldResult (worldWrite w ref pointer count cancel) heap ≠ .error .outOfBounds ∧
    worldResult (worldReadByte w ref) heap ≠ .error .outOfBounds ∧
    resultOf source_peek_uint8 (worldSnapshot w heap ref) ≠ .error .outOfBounds ∧
    worldResult (source_unsafe_read (worldAccess w) (worldReadBang w) ref pointer count) heap ≠
      .error .outOfBounds ∧
    worldResult (source_compact (worldAccess w) w.storage ref) heap ≠ .error .outOfBounds ∧
    (∀ requested exact, worldResult (source_resize (worldAccess w) w.storage ref requested exact) heap ≠
      .error .outOfBounds)

/-- A seekable non-append write overwrites from the current position and advances by the
number of bytes that fit before `maxsize`. -/
def WriteAtPosition : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref →
    let io := worldSnapshot w heap ref
    io.writable = true → io.seekable = true → io.append = false →
    ∀ pointer count cancel, w.validPointer heap pointer count →
      let roomAction := source_ensureroom (worldAccess w) w.storage ref count
      let room := worldAfter w roomAction heap ref
      let write := worldWrite w ref pointer count cancel
      let expected := w.pointerBytes heap pointer count.val.toNat
      let start := room.ptr - i 1
      let n := min count.val.toNat (max 0 (room.maxsize.val - (source_position room).val)).toNat
      worldResult roomAction heap = .ok ref ∧ stateInvariant room ∧
      worldResult write heap = .ok (i n) ∧
      (worldAfter w write heap ref).data =
        room.data.take start.val.toNat ++ expected.take n ++ room.data.drop (start.val.toNat + n) ∧
      (source_position (worldAfter w write heap ref)).val = (source_position io).val + (i n).val

/-- Append writes add bytes at the end, stop at `maxsize`, and leave the read position alone. -/
def AppendWritesAtEnd : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref →
    let io := worldSnapshot w heap ref
    io.writable = true → io.append = true →
    ∀ pointer count cancel, w.validPointer heap pointer count →
      let roomAction := source_ensureroom (worldAccess w) w.storage ref count
      let room := worldAfter w roomAction heap ref
      let write := worldWrite w ref pointer count cancel
      let next := worldAfter w write heap ref
      let expected := w.pointerBytes heap pointer count.val.toNat
      let n := min count.val.toNat (max 0 (room.maxsize.val - (room.size - getOffset room).val)).toNat
      worldResult roomAction heap = .ok ref ∧ stateInvariant room ∧
      worldResult write heap = .ok (i n) ∧
      next.data = room.data.take room.size.val.toNat ++ expected.take n ++
        room.data.drop (room.size.val.toNat + n) ∧
      available room = available io ∧ available next = available room ++ expected.take n ∧
      source_position next = source_position io

/-- Writing bytes, seeking to zero, and reading returns the first `maxsize` bytes. -/
def WriteReadRoundtrip : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref →
    let io := worldSnapshot w heap ref
    io.readable = true → io.writable = true → io.seekable = true → io.append = false →
    io.size = io.offset → io.ptr = io.offset + i 1 →
    ∀ pointer count cancel, w.validPointer heap pointer count →
      let action : WorldM w w.Vector := do
        let _ ← worldWrite w ref pointer count cancel
        let _ ← source_seek (worldAccess w) ref (i 0)
        worldReadAll w ref
      ∃ vector, worldResult action heap = .ok vector ∧
        w.vectorBytes (worldState action heap) vector =
          (w.pointerBytes heap pointer count.val.toNat).take io.maxsize.val.toNat

/-- Every interleaving of pipe writes and reads preserves the order of written bytes. -/
def PipeFIFO : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref →
    let io := worldSnapshot w heap ref
    io.seekable = false → io.readable = true → io.writable = true → io.append = true →
    ∀ actions, worldActionsValid w ref heap actions →
      ∃ observed writes, worldResult (runWorldActions w ref actions) heap = .ok (observed, writes) ∧
        observed ++ available (worldAfter w (runWorldActions w ref actions) heap ref) =
          available io ++ writes

/-- Pipe reset restores the position saved by the `base/io.jl` mark/reset methods. -/
def PipeMarkReset : Prop :=
  ∀ w : BufferWorld, ∀ (markMethod resetMethod : w.Ref → WorldM w I),
    (∀ heap ref, worldValid w heap ref →
      worldResult (markMethod ref) heap = .ok (source_position (worldSnapshot w heap ref)) ∧
      (worldAfter w (markMethod ref) heap ref).mark = source_position (worldSnapshot w heap ref)) →
    (∀ heap ref, worldValid w heap ref → ismarked (worldSnapshot w heap ref) = true →
      worldResult (resetMethod ref) heap = .ok (worldSnapshot w heap ref).mark ∧
      source_position (worldAfter w (resetMethod ref) heap ref) = (worldSnapshot w heap ref).mark) →
    ∀ heap ref, worldValid w heap ref →
      let io := worldSnapshot w heap ref
      io.seekable = false → io.readable = true → io.writable = true → io.append = true →
      ∀ pointer count, w.validPointer heap pointer count → ∀ actions,
        let markAction : WorldM w I := do
          let accepted ← worldWrite w ref pointer count w.defaultCancel
          let _ ← markMethod ref
          pure accepted
        worldActionsValid w ref (worldState markAction heap) actions →
        ∃ beforeCount, worldResult markAction heap = .ok beforeCount ∧
          let markedHeap := worldState markAction heap
          let marked := worldSnapshot w markedHeap ref
          let afterHeap := worldState (runWorldActions w ref actions) markedHeap
          ∃ observed writes,
            worldResult (runWorldActions w ref actions) markedHeap = .ok (observed, writes) ∧
            worldResult (resetMethod ref) afterHeap = .ok marked.mark ∧
            available (worldAfter w (resetMethod ref) afterHeap ref) =
              available io ++
                (w.pointerBytes heap pointer count.val.toNat).take beforeCount.val.toNat ++ writes

/-- Seek uses the public offset/live-mark invariant. Physical endpoint additions and
the reported position use native Int arithmetic; ordinary endpoint clamping follows
when the physical one-past-end index fits.
Julia source: base/iobuffer.jl:496-523; base/iostream.jl:143-146. -/
def SeekSpec : Prop :=
  ∀ io, DocumentedInvariant7 io → ∀ n : Int,
    (io.seekable = true ∨ (ismarked io = true ∧ clampToI n = io.mark) →
      resultOf (source_seek_integer (source_seek bufferAccess) intClampgt intClamplt
        intClampConvert () n) io = .ok () ∧
      (source_position (stateOf (source_seek bufferAccess () (clampToI n)) io)).val =
        ((clampI (clampToI ((clampToI n).val + io.offset.val + 1))
          (getOffset io + i 1) (io.size + i 1)) - io.offset - i 1).val) ∧
    (io.seekable = true → io.size.val < 2 ^ 63 - 1 →
      (source_position (stateOf (source_seek bufferAccess () (clampToI n)) io)).val =
        max 0 (min n (source_filesize io).val)) ∧
    (io.seekable = false →
      (resultOf (source_seek bufferAccess () (clampToI n)) io =
        if ismarked io then
          if clampToI n = io.mark then .ok ()
          else .error (.jl (.argumentError "seek failed, IOBuffer is not seekable and n != mark"))
        else .error (.jl (.argumentError "seek failed, IOBuffer is not seekable and is not marked"))) ∧
      (io.size.val < 2 ^ 63 - 1 → ismarked io = true → clampToI n = io.mark →
        (source_position (stateOf (source_seek bufferAccess () (clampToI n)) io)).val = io.mark.val))

/-- Skip clamps Integer arguments to Int, advances nonnegative requests with native
pointer arithmetic, and seeks to a widened, clamped relative target for negative
requests. Ordinary position equations apply when physical and logical ends fit.
Julia source: base/iobuffer.jl:475-493,512-523; base/iostream.jl:198-202. -/
def SkipSpec : Prop :=
  ∀ io, DocumentedInvariant7 io → ∀ n : Int,
    (0 ≤ n → resultOf (source_skip_integer (source_skip bufferAccess (source_seek bufferAccess))
        intClampgt intClamplt intClampConvert () n) io = .ok () ∧
      (source_position (stateOf (source_skip bufferAccess (source_seek bufferAccess) () (clampToI n)) io)).val =
        ((io.ptr + imin (clampToI n) (io.size + i 1 - io.ptr)) - io.offset - i 1).val) ∧
    (0 ≤ n → io.size.val < 2 ^ 63 - 1 →
      io.size.val - io.offset.val ≤ 2 ^ 63 - 1 →
      (source_position (stateOf (source_skip bufferAccess (source_seek bufferAccess) () (clampToI n)) io)).val =
        (source_position io).val + min n (source_bytesavailable io).val) ∧
    (n < 0 →
      let target := clampToI ((source_position io).val + (clampToI n).val)
      (io.seekable = true ∨ (ismarked io = true ∧ target = io.mark) →
        resultOf (source_skip bufferAccess (source_seek bufferAccess) () (clampToI n)) io = .ok () ∧
        (source_position (stateOf (source_skip bufferAccess (source_seek bufferAccess) () (clampToI n)) io)).val =
          ((clampI (clampToI (target.val + io.offset.val + 1))
            (getOffset io + i 1) (io.size + i 1)) - io.offset - i 1).val)) ∧
    (n < 0 → io.seekable = true → io.size.val < 2 ^ 63 - 1 →
      (source_position (stateOf (source_skip bufferAccess (source_seek bufferAccess) () (clampToI n)) io)).val =
        max 0 ((source_position io).val + n)) ∧
    (n < 0 → io.seekable = false →
      let target := clampToI ((source_position io).val + (clampToI n).val)
      resultOf (source_skip bufferAccess (source_seek bufferAccess) () (clampToI n)) io =
        if ismarked io then
          if target = io.mark then .ok ()
          else .error (.jl (.argumentError "seek failed, IOBuffer is not seekable and n != mark"))
        else .error (.jl (.argumentError "seek failed, IOBuffer is not seekable and is not marked")))

/-- Truncation checks writability, seekability, nonnegative length and `maxsize`, then
retains or zero-pads bytes and clamps position to the new end. -/
def TruncateSpec : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref → ∀ n : Int,
    let io := worldSnapshot w heap ref
    let action := worldTruncate w ref n
    (worldResult action heap =
      if io.writable = false then .error (.jl (.argumentError "truncate failed, IOBuffer is not writeable"))
      else if io.seekable = false then .error (.jl (.argumentError "truncate failed, IOBuffer is not seekable"))
      else if n < 0 then .error (.jl (.argumentError
        ("truncate failed, n bytes must be ≥ 0, got " ++ toString n)))
      else if n > io.maxsize.val then .error (.jl (.argumentError
        ("truncate failed, n bytes is exceeds IOBuffer maxsize " ++ toString io.maxsize.val)))
      else .ok ref) ∧
    (0 ≤ n → n ≤ io.maxsize.val → worldResult action heap = .ok ref →
      content (worldAfter w action heap ref) = (content io ++ List.replicate n.toNat 0).take n.toNat ∧
      (source_position (worldAfter w action heap ref)).val = min (source_position io).val n)


/-- The allocation and the ensuing `read!` have distinct failure paths. -/
private def allocatedReadOutcome (w : BufferWorld) (heap : w.Heap) (ref : w.Ref)
    (count : I) : EStateM.Result IOErr w.Heap w.Vector :=
  match (worldAllocateVector w count).run heap with
  | .error error next => .error error next
  | .ok vector next => (w.readInto ref vector).run next

private def readVectorObservation (w : BufferWorld) (heap : w.Heap) (ref : w.Ref)
    (count : I) (action : WorldM w w.Vector) : Prop :=
  ∀ vector after, action.run heap = .ok vector after →
    let io := worldSnapshot w heap ref
    let next := worldSnapshot w after ref
    w.vectorBytes after vector = (available io).take count.val.toNat ∧
    available next = (available io).drop count.val.toNat ∧
    source_position next = source_position io + count

private def readBytesObservation (w : BufferWorld) (heap : w.Heap) (ref : w.Ref)
    (dest : w.Vector) (count : I) (action : WorldM w I) : Prop :=
  ∀ n after, action.run heap = .ok n after →
    let io := worldSnapshot w heap ref
    let next := worldSnapshot w after ref
    n = count ∧
    (w.vectorBytes after dest).take count.val.toNat = (available io).take count.val.toNat ∧
    (w.vectorBytes after dest).drop count.val.toNat = (w.vectorBytes heap dest).drop count.val.toNat ∧
    (w.vectorBytes after dest).length = max (w.vectorBytes heap dest).length count.val.toNat ∧
    available next = (available { io with data := next.data }).drop count.val.toNat ∧
    source_position next = source_position io + count


/-- Read wrappers preserve the allocated destination or propagate the transfer error. -/
def ReadSpec : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref →
    let io := worldSnapshot w heap ref
    io.readable = true →
    (∀ n : Int, 0 ≤ n →
      let count := i (min n (source_bytesavailable io).val)
      let action := worldRead w ref n
      action.run heap = allocatedReadOutcome w heap ref count ∧
      readVectorObservation w heap ref count action) ∧
    (available io = [] → worldResult (worldReadByte w ref) heap = .error .eofError ∧
      resultOf source_peek_uint8 io = .error .eofError) ∧
    (∀ byte rest, available io = byte :: rest →
      (match w.getIndex (w.fields heap ref).data io.ptr heap with
      | .error error next => (worldReadByte w ref).run heap = .error error next
      | .ok value next =>
        (worldReadByte w ref).run heap = .ok value
          (w.setFields next ref { w.fields next ref with ptr := io.ptr + i 1 }) ∧
        value = JuliaLean.base.int.lit .u8 byte.toNat ∧
        available (worldAfter w (worldReadByte w ref) heap ref) = rest) ∧
      resultOf source_peek_uint8 io = .ok byte ∧ stateOf source_peek_uint8 io = io) ∧
    (∀ dest (n : I), 0 ≤ n.val →
      readBytesObservation w heap ref dest (imin n (source_bytesavailable io))
        (worldReadBytes w ref dest n)) ∧
    (∀ dest,
      readBytesObservation w heap ref dest
        (imin (i (w.vectorBytes heap dest).length) (source_bytesavailable io))
        (worldReadDefault w ref dest none)) ∧
    (∀ {N : Type} (length : w.Vector → WorldM w N) (toInt : N → WorldM w I)
      dest requested error, worldResult (toInt requested) heap = .error error →
      worldResult (source_readbytes_default (worldAccess w) length toInt w.vectorLength
        w.vectorResize w.vectorBounds w.vectorPointer (worldReadBang w) ref dest (some requested)) heap =
          .error error)

/-- Delimited reads return through the delimiter, honor `keep`, strip CRLF for lines,
and consume exactly those bytes. -/
def ReadUntilSpec : Prop :=
  ∀ w : BufferWorld, ∀ heap ref out, worldValid w heap ref →
    let io := worldSnapshot w heap ref
    io.readable = true → ∀ (delimiter : UInt8) keep cancel,
      let action := worldCopyuntil w out ref (JuliaLean.base.int.lit .u8 delimiter.toNat) keep cancel
      worldResult action heap = .ok out ∧
      w.outputBytes (worldState action heap) out =
        w.outputBytes heap out ++ untilSpec (available io) delimiter keep ∧
      available (worldAfter w action heap ref) = afterSpec (available io) delimiter ∧
      let line := worldCopyline w out ref keep cancel
      worldResult line heap = .ok out ∧
      w.outputBytes (worldState line heap) out = w.outputBytes heap out ++ lineSpec (available io) keep ∧
      available (worldAfter w line heap ref) = afterSpec (available io) 0x0a

/-- The view observes its selected bytes, and membership searches them. -/
structure WorldMembershipLaws (w : BufferWorld) : Prop where
  view : ∀ heap data first last view next,
    w.view data first last heap = .ok view next →
    w.viewBytes next view = slice (w.bytes heap data) first.val last.val
  member : ∀ heap view (delimiter : UInt8),
    w.member (JuliaLean.base.int.lit .u8 delimiter.toNat) view heap =
      .ok (decide (delimiter ∈ w.viewBytes heap view)) heap

/-- `occursin` delegates to the dispatched view and membership operations. -/
def OccursinSpec : Prop :=
  ∀ w : BufferWorld, ∀ heap ref (delimiter : UInt8),
    let f := w.fields heap ref
    let d := JuliaLean.base.int.lit .u8 delimiter.toNat
    let action := source_occursin (worldAccess w) w.view w.member d ref
    (action heap =
      match w.view f.data f.ptr f.size heap with
      | .ok view next => w.member d view next
      | .error error next => .error error next) ∧
    (WorldMembershipLaws w →
      worldResult action heap =
        match w.view f.data f.ptr f.size heap with
        | .ok _ _ => .ok (decide (delimiter ∈ available (worldSnapshot w heap ref)))
        | .error error _ => .error error)

theorem occursinSpec_proven : OccursinSpec := by
  intro w heap ref delimiter
  dsimp only
  have hrun :
      source_occursin (worldAccess w) w.view w.member
          (JuliaLean.base.int.lit .u8 delimiter.toNat) ref heap =
        match w.view (w.fields heap ref).data (w.fields heap ref).ptr
            (w.fields heap ref).size heap with
        | .ok view next => w.member (JuliaLean.base.int.lit .u8 delimiter.toNat) view next
        | .error error next => .error error next := by
    simp only [source_occursin, worldAccess, Bind.bind, EStateM.bind, get, getThe,
      MonadStateOf.get, EStateM.get, Pure.pure, EStateM.pure]
    cases w.view (w.fields heap ref).data (w.fields heap ref).ptr (w.fields heap ref).size heap <;> rfl
  refine ⟨hrun, ?_⟩
  intro laws
  simp only [worldResult, EStateM.run, hrun]
  cases h : w.view (w.fields heap ref).data (w.fields heap ref).ptr (w.fields heap ref).size heap with
  | error error next => rfl
  | ok view next =>
    simp only [laws.member next view delimiter, laws.view _ _ _ _ _ _ h,
      available, worldSnapshot] <;> rfl

/-- A readable but non-writable buffer returns its contents from the source `take!` method. -/
def TakeReadOnly : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref →
    let io := worldSnapshot w heap ref
    io.isMemory = true → io.readable = true → io.writable = false →
    ∃ vector, worldResult (worldTake w ref) heap = .ok vector ∧
      w.vectorBytes (worldState (worldTake w ref) heap) vector =
        (if io.seekable then content io else available io)

/-- After `take!`, even a read-only buffer has position zero. -/
def TakeResets : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref →
    let io := worldSnapshot w heap ref
    io.isMemory = true → io.readable = true →
    (∃ vector, worldResult (worldTake w ref) heap = .ok vector) →
      source_position (worldAfter w (worldTake w ref) heap ref) = i 0

/-- `takestring!` returns a String whose bytes equal the source `take!` result. -/
def TakestringEqTake : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref →
    (worldSnapshot w heap ref).isMemory = true → ∀ vector,
    worldResult (worldTake w ref) heap = .ok vector →
      ∃ string, worldResult (worldTakestring w ref) heap = .ok string ∧
        w.stringBytes (worldState (worldTakestring w ref) heap) string =
          w.vectorBytes (worldState (worldTake w ref) heap) vector

/-- `readuntil` and `readline` reject unreadable buffers with `ArgumentError`. -/
def ReadUntilUnreadable : Prop :=
  ∀ w : BufferWorld, ∀ heap ref out, worldValid w heap ref →
    (worldSnapshot w heap ref).readable = false → ∀ delimiter keep cancel,
      (∃ message, worldResult (worldCopyuntil w out ref delimiter keep cancel) heap =
        .error (.jl (.argumentError message))) ∧
      (∃ message, worldResult (worldCopyline w out ref keep cancel) heap =
        .error (.jl (.argumentError message)))

/-- Copying a line into the middle of an output buffer has the same state as writing it
without its newline. -/
def CopylineMiddle : Prop :=
  ∀ w : BufferWorld, ∀ heap out stream, worldValid w heap out →
    let io := worldSnapshot w heap out
    io.isMemory = true → io.writable = true → io.append = false → io.ptr.val ≤ io.size.val →
    ∀ cancel,
      let action := worldCopylineBuffer w out stream false cancel
      let write := worldWriteBytes w out (stripNewline (w.streamBytes heap stream))
      (worldResult action heap).map (fun ref => worldSnapshot w (worldState action heap) ref) =
        (worldResult write heap).map (fun _ => worldAfter w write heap out)

/-- Copying at the end has the same observable buffer state as writing the newline-free line. -/
def CopylineAtEnd : Prop :=
  ∀ w : BufferWorld, ∀ heap out stream, worldValid w heap out →
    let io := worldSnapshot w heap out
    io.writable = true → (io.append = true ∨ io.ptr = io.size + i 1) →
    ∀ cancel,
      let action := worldCopylineBuffer w out stream false cancel
      let write := worldWriteBytes w out (stripNewline (w.streamBytes heap stream))
      (worldResult action heap).map (fun ref => worldSnapshot w (worldState action heap) ref) =
        (worldResult write heap).map (fun _ => worldAfter w write heap out)

/-- Writing to a writable vector-backed buffer does not fail with `MethodError`. -/
def WriteNoMethodError : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref →
    (worldSnapshot w heap ref).writable = true → ∀ pointer count cancel,
    w.validPointer heap pointer count → ∀ name,
      worldResult (worldWrite w ref pointer count cancel) heap ≠ .error (.jl (.methodError name))

/-- `PipeBuffer` accepts the documented integer maxsize types. -/
def PipeBufferMaxsizeInteger : Prop :=
  ∀ t m, t.min ≤ m → m ≤ t.max → 0 ≤ m → m < 2 ^ 63 →
    ∃ io, runPipeBufferMaxsize t m = .ok io

/-- Truncation retains a mark that still points within the shortened buffer. -/
def TruncateKeepsMark : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref →
    let io := worldSnapshot w heap ref
    ismarked io = true → ∀ n : Int, io.mark.val ≤ n →
      worldResult (worldTruncate w ref n) heap = .ok ref →
        ismarked (worldAfter w (worldTruncate w ref n) heap ref) = true

/-! ## Constructor, representation, and low-level method contracts -/

/-- String-backed allocation and wrapping preserve the requested byte count. -/
def StringMemoryInBounds : Prop :=
  ∀ (stringN : Int → Except IOErr (List UInt8)),
    (∀ n, 0 ≤ n → n ≤ 2 ^ 64 - 1 →
      ∃ bytes, stringN n = .ok bytes ∧ bytes.length = n.toNat) →
    ∀ (wrap : List UInt8 → Except IOErr (List UInt8)),
      (∀ bytes, wrap bytes = .ok bytes) →
      ∀ n, 0 ≤ n → n ≤ 2 ^ 64 - 1 →
        ∃ bytes, source_StringMemory toU (fun u => stringN u.val) wrap n = .ok bytes ∧ bytes.length = n.toNat

/-- Reads, used spans, takes, and exact-size string copies stay within the backing vector. -/
def IOBufferOperationsInBounds : Prop :=
  JuliaLean.MemSafety.G1.IOBufferOperationsInBounds

/-- The `show` pointer equals the read position plus one. -/
def ShowPtrPosition : Prop :=
  ∀ w : BufferWorld, ∀ heap out ref, worldValid w heap ref →
    worldResult (worldShow w out ref) heap = .ok () ∧
    ∃ value : I, (w.printed (worldState (worldShow w out ref) heap) out)[20]? =
      some (.integer value) ∧ value.val = (source_position (worldSnapshot w heap ref)).val + 1

/-- Arguments evaluated before Julia dispatches the variadic `print` call. -/
def showArguments {D : Type} (io : Fields D) : List ShowArgument :=
  [.text "IOBuffer(data=UInt8[...], ", .text "readable=", .boolean io.readable,
   .text ", ", .text "writable=", .boolean io.writable, .text ", ",
   .text "seekable=", .boolean io.seekable, .text ", ",
   .text "append=", .boolean io.append, .text ", ",
   .text "size=", .integer (JuliaLean.base.int.sub io.size (fieldsOffset io)), .text ", ",
   .text "maxsize=", if JuliaLean.base.int.eq_int io.maxsize (JInt.typemax .i64) then .text "Inf"
     else .integer io.maxsize,
   .text ", ", .text "ptr=", .integer (JuliaLean.base.int.sub io.ptr (fieldsOffset io)),
   .text ", ", .text "mark=", .integer io.mark, .text ")"]

def worldShowDispatch (w : BufferWorld) {Out A : Type}
    (printMany : Out → List ShowArgument → WorldM w A) (out : Out) (ref : w.Ref) :
    WorldM w A := do
  let io ← (worldAccess w).get ref
  printMany out (showArguments io)

theorem worldShowDispatch_base (w : BufferWorld) (out ref : w.Ref) :
    worldShowDispatch w (printArgs (E := IOErr) w.lock w.unlock w.print) out ref =
      worldShow w out ref := rfl

/-- Base's variadic `print` submits arguments in order to the destination. -/
structure WorldPrintLaws (w : BufferWorld) : Prop where
  lock : ∀ out heap next, w.lock out heap = .ok () next →
    w.printed next out = w.printed heap out
  unlock : ∀ out heap next, w.unlock out heap = .ok () next →
    w.printed next out = w.printed heap out
  print : ∀ out arg heap next, w.print out arg heap = .ok () next →
    w.printed next out = w.printed heap out ++ [arg]

def ShowUncompacted : Prop :=
  (∀ (w : BufferWorld) (Out A : Type)
    (printMany : Out → List ShowArgument → WorldM w A) (heap : w.Heap)
    (out : Out) (ref : w.Ref), (worldShowDispatch w printMany out ref).run heap =
      (printMany out (showArguments (w.fields heap ref))).run heap) ∧
  (∀ (w : BufferWorld), WorldPrintLaws w → ∀ heap out ref next,
    (worldShow w out ref).run heap = .ok () next →
      (w.printed next out).drop (w.printed heap out).length = showArguments (w.fields heap ref))

private def showPrintStep (w : BufferWorld) (out : w.Ref) (arg : ShowArgument) (_ : PUnit) :
    WorldM w (ForInStep PUnit) := do
  w.print out arg
  pure (.yield PUnit.unit)

private theorem showPrintLoop_trace (w : BufferWorld) (laws : WorldPrintLaws w)
    (out : w.Ref) (args : List ShowArgument) (heap next : w.Heap)
    (h : (forIn args PUnit.unit (showPrintStep w out)) heap = .ok PUnit.unit next) :
    w.printed next out = w.printed heap out ++ args := by
  induction args generalizing heap next with
  | nil =>
    rw [List.forIn_nil] at h
    change EStateM.Result.ok PUnit.unit heap = .ok PUnit.unit next at h
    cases h
    rw [List.append_nil]
  | cons arg args ih =>
    rw [List.forIn_cons] at h
    simp only [showPrintStep, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure] at h
    cases hp : w.print out arg heap with
    | error error failed =>
      simp only [EStateM.bind, hp] at h
      cases h
    | ok value printed =>
      have ht : (forIn args PUnit.unit (showPrintStep w out)) printed =
          .ok PUnit.unit next := by
        simpa only [EStateM.bind, EStateM.pure, hp] using h
      rw [ih printed next ht, laws.print out arg heap printed hp,
        List.append_assoc, List.singleton_append]

private theorem showPrintArgs_trace (w : BufferWorld) (laws : WorldPrintLaws w)
    (out : w.Ref) (args : List ShowArgument) (heap next : w.Heap)
    (h : printArgs (E := IOErr) w.lock w.unlock w.print out args heap = .ok () next) :
    w.printed next out = w.printed heap out ++ args := by
  let loop : WorldM w PUnit := forIn args PUnit.unit (showPrintStep w out)
  let body : WorldM w Unit := EStateM.bind loop (fun _ => pure ())
  let cleanup : IOErr → WorldM w Unit :=
    fun error => EStateM.bind (w.unlock out) (fun _ => EStateM.throw error)
  change EStateM.bind (w.lock out)
    (fun _ => EStateM.bind (EStateM.tryCatch body cleanup) (fun _ => w.unlock out))
    heap = _ at h
  cases hl : w.lock out heap with
  | error error failed => simp [EStateM.bind, hl] at h
  | ok value locked =>
    cases value
    simp only [EStateM.bind, hl] at h
    cases hp : loop locked with
    | error error failed =>
      have hb : body locked = .error error failed := by
        simp only [body, EStateM.bind, hp]
      simp only [EStateM.tryCatch, hb] at h
      change EStateM.bind
        (EStateM.bind (w.unlock out) (fun _ => EStateM.throw error))
        (fun _ => w.unlock out) failed = _ at h
      cases hu : w.unlock out failed <;> simp [EStateM.bind, EStateM.throw, hu] at h
    | ok value printed =>
      have hb : body locked = .ok () printed := by
        simp only [body, EStateM.bind, hp]
        rfl
      have hu : w.unlock out printed = .ok () next := by
        simpa only [EStateM.tryCatch, hb] using h
      rw [laws.unlock out printed next hu,
        showPrintLoop_trace w laws out args locked printed hp,
        laws.lock out heap locked hl]

theorem showUncompacted_native_proven : ShowUncompacted := by
  have hd : ∀ (w : BufferWorld) (Out A : Type)
      (printMany : Out → List ShowArgument → WorldM w A) (heap : w.Heap)
      (out : Out) (ref : w.Ref), (worldShowDispatch w printMany out ref).run heap =
        (printMany out (showArguments (w.fields heap ref))).run heap :=
    fun _ _ _ _ _ _ _ => rfl
  refine ⟨hd, ?_⟩
  intro w laws heap out ref next h
  rw [← worldShowDispatch_base w out ref,
    hd w w.Ref Unit (printArgs (E := IOErr) w.lock w.unlock w.print)] at h
  rw [showPrintArgs_trace w laws out (showArguments (w.fields heap ref)) heap next h,
    List.drop_left]

/-- The unchecked constructor initializes observable state from its typed inputs. -/
def NewGenericFields : Prop :=
  ∀ {T : Type} (data : T) (dataBytes : T → List UInt8) (isMemory : T → Bool)
    (readable writable seekable append : Bool) (maxsize : I),
    (dataBytes data).length < 2 ^ 63 →
    let io := runNewGenericBuffer data dataBytes isMemory readable writable seekable append maxsize
    io.data = dataBytes data ∧ io.isMemory = isMemory data ∧ io.reinit = false ∧
    io.readable = readable ∧ io.writable = writable ∧ io.seekable = seekable ∧
    io.append = append ∧ io.size = i (dataBytes data).length ∧ io.maxsize = maxsize ∧
    io.ptr = i 1 ∧ io.offset = i 0 ∧ io.mark = i (-1)


namespace Layer14

def JuliaLengthBounded (length : Nat) : Prop := length < 2 ^ 62

def VectorSizeBounded (v : Vec) : Prop :=
  JuliaLengthBounded v.mem.length ∧ v.off + v.len ≤ v.mem.length

/-- The Vector overload preserves the view's offset and length on a valid Julia-sized Vector. -/
def VectorConstructorR14 : Prop :=
  ∀ v readable writable seekable append maxsize truncate io,
    VectorSizeBounded v →
    runGenericIOBufferVector v readable writable seekable append maxsize truncate = .ok io →
    io.offset = i v.off ∧ io.ptr = i (v.off + 1) ∧
    io.size = i (if truncate then v.off else v.len + v.off) ∧ io.isMemory = true

end Layer14

/-- iocov-iobuffer-offset-accessors. The complete signed Int domain includes
typemin(Int), explicitly permitted by base/iobuffer.jl:85-87. This statement
deliberately retains that boundary even if wrapping negation refutes it.
The actual accessor definitions are base/iobuffer.jl:163-164. -/
def OffsetAccessors : Prop :=
  ∀ io : BufferState,
    source_get_offset io - source_get_compacted io = io.offset ∧
    (source_get_offset io = i 0 ∨ source_get_compacted io = i 0)

/-- StringVector preserves allocator bytes and the requested length. -/
def StringAllocators : Prop :=
  ∀ (stringN : Int → Except IOErr (List UInt8))
    (unsafeWrap wrapArray : List UInt8 → Except IOErr (List UInt8)),
    (∀ bytes, unsafeWrap bytes = .ok bytes) →
    (∀ bytes, wrapArray bytes = .ok bytes) →
    ∀ n bytes, 0 ≤ n → n ≤ 2 ^ 64 - 1 →
      stringN n = .ok bytes → bytes.length = n.toNat →
      source_StringVector toU (fun u => stringN u.val) unsafeWrap
        (fun m => .ok m) (fun m => i m.length) (fun m _ => wrapArray m) n = .ok bytes

/-- Public constructor flags, initial field invariants, and exceptional dispatch. -/
def PublicConstructors : Prop :=
  (∀ data (read write append truncate : Option Bool) maxsize io,
    0 ≤ maxsize → maxsize < 2 ^ 63 → (dataBytes data).length < 2 ^ 63 →
    DataValid7 data →
    runIOBufferData (fun d _ => .ok d) data read write append truncate maxsize none = .ok io →
      let flags := openFlags read write none truncate append
      io.readable = flags.read ∧ io.writable = flags.write ∧ io.seekable = true ∧
      io.append = flags.append ∧ (stateInvariant io ↔ io.size.val < 2 ^ 63 - 1)) ∧
  (∀ (read write append truncate : Option Bool) maxsize hint io,
    0 ≤ maxsize → maxsize < 2 ^ 63 →
    (hint = none ∨ ∃ n, hint = some n ∧ -(2 ^ 63) ≤ n ∧ n < 2 ^ 63) →
    runIOBufferEmpty read write append truncate maxsize hint = .ok io →
      let flags := openFlags read write none truncate append
      io.readable = flags.read ∧ io.writable = flags.write ∧ io.seekable = true ∧
      io.append = flags.append ∧ io.size = i 0 ∧ stateInvariant io) ∧
  (∀ data maxsize io, 0 ≤ maxsize.val → DataValid7 data →
    runPipeBufferKeyword (.native rfl) data maxsize = .ok io →
      io.readable = true ∧ io.writable = true ∧ io.seekable = false ∧
      io.append = true ∧ io.maxsize = maxsize ∧
      (stateInvariant io ↔ io.size.val < 2 ^ 63 - 1)) ∧
  (∀ (N : Type) (maximum : N) data,
    runPipeBufferKeyword .other data maximum = .error .typeError) ∧
  (DataValid7 (.vec ⟨[], 0, 0⟩) ∧
    runPipeBufferKeyword .other (.vec ⟨[], 0, 0⟩) (u 10) = .error .typeError ∧
    runPipeBufferMaxsize .u64 10 = .error .typeError)

/- An internal truncated pipe is empty, reports EOF, and retains its requested size limit. -/
def TruncatedPipeCorrect : Prop :=
  ∀ data maxsize io,
    runTruncatedPipebuffer data maxsize = .ok io →
      io.size = source_get_offset io ∧ source_filesize io = i 0 ∧
      source_bytesavailable io = i 0 ∧ source_eof io = true ∧ io.maxsize = maxsize ∧
      worldResult (source_read_uint8 bufferAccess
        (fun bytes index => lift ((getChecked bytes index).map
          (fun byte => JuliaLean.base.int.lit .u8 byte.toNat))) ()) io = .error .eofError

/-- Both storage helpers preserve the length guaranteed by the external allocator. -/
def SimilarDataCorrect : Prop :=
  ∀ (similar : List UInt8 → I → Except IOErr (List UInt8))
    (stringN : Int → Except IOErr (List UInt8))
    (wrap : List UInt8 → Except IOErr (List UInt8)),
    (∀ bytes, wrap bytes = .ok bytes) →
    ∀ b n genericBytes memoryBytes, 0 ≤ n.val →
      similar b.data n = .ok genericBytes → genericBytes.length = n.val.toNat →
      stringN n.val = .ok memoryBytes → memoryBytes.length = n.val.toNat →
      source_similar_data_generic (m := Except IOErr)
        { get := fun _ => .ok (bufferFields b)
          set := fun _ _ => .ok ()
          new := fun _ => .ok ()
          isIOBuffer := fun _ => .ok b.isMemory }
        similar () n = .ok genericBytes ∧
      source_similar_data_IOBuffer (m := Except IOErr)
        { get := fun _ => .ok (bufferFields b)
          set := fun _ _ => .ok ()
          new := fun _ => .ok ()
          isIOBuffer := fun _ => .ok b.isMemory }
        (fun u => stringN u.val) wrap () n = .ok memoryBytes ∧
      genericBytes.length = memoryBytes.length

/- Copy must retain the observable buffer state while reinitializing or compacting owned data. -/
def CopyObservableContract : Prop :=
  ∀ b similar copied,
    (∀ len bytes, similar b.data len = .ok bytes → bytes.length = len.val.toNat) →
    (b.reinit → b.writable = true) →
    copyModel similar b = .ok copied →
      copied.readable = b.readable ∧ copied.writable = b.writable ∧
      copied.seekable = b.seekable ∧ copied.append = b.append ∧ copied.maxsize = b.maxsize ∧
      (b.reinit = true →
        copied.reinit = false ∧ copied.data = [] ∧ copied.size = i 0 ∧
        copied.ptr = i 1 ∧ copied.offset = i 0 ∧ copied.mark = i (-1) ∧
        source_position copied = i 0 ∧ available copied = []) ∧
      (b.reinit = false → b.writable = true →
        ∃ first last, getUsedSpan b = .ok (first, last) ∧
          copied.data = slice b.data first.val last.val ∧
          copied.size = rangeLength first last ∧
          copied.ptr = b.ptr - first + i 1 ∧
          copied.offset = -getCompacted b - (first - getOffset b - i 1) ∧
          copied.mark = b.mark ∧ available copied = available b ∧
          source_position copied = source_position b) ∧
      (b.reinit = false → b.writable = false →
        copied.data = b.data ∧ copied.ptr = b.ptr ∧ copied.mark = b.mark ∧
        copied.offset = b.offset ∧ source_position copied = source_position b ∧
        available copied = available b)

theorem copyObservableContract_refuted : ¬ CopyObservableContract := by
  intro h
  let b : BufferState :=
    { data := [0x41, 0x42], isMemory := true, reinit := false, readable := true,
      writable := false, seekable := true, append := false, size := ⟨0, by decide⟩,
      maxsize := ⟨2, by decide⟩, ptr := ⟨1, by decide⟩, offset := ⟨0, by decide⟩,
      mark := ⟨-1, by decide⟩ }
  let similar : List UInt8 → I → Except IOErr (List UInt8) :=
    fun _ n => .ok (List.replicate n.val.toNat 0)
  let copied : BufferState :=
    { newBuf b.data b.isMemory b.readable b.writable b.seekable b.append b.maxsize with
      offset := b.offset, ptr := b.ptr, mark := b.mark }
  have hsimilar : ∀ len bytes, similar b.data len = .ok bytes → bytes.length = len.val.toNat := by
    intro len bytes hs
    simp [similar] at hs
    cases hs
    simp
  have hc : copyModel similar b = .ok copied := by
    rfl
  have hcopy := h b similar copied hsimilar (by simp [b]) hc
  rcases hcopy with ⟨_, _, _, _, _, _, _, hread⟩
  rcases hread (by simp [b]) (by simp [b]) with
    ⟨_, _, _, _, _, havail⟩
  have hbavail : available b = [] := by
    simp [available, slice, b, i, JInt.wrap, wrapInt]
  have hcavail : available copied = [0x41, 0x42] := by
    simp [available, slice, copied, b, newBuf, i, JInt.wrap, wrapInt,
      IntTy.signed, IntTy.bits, IntTy.min, IntTy.max] <;> omega
  have hlength := congrArg List.length havail
  rw [hcavail, hbavail] at hlength
  simp at hlength

/-- The unreadable helper throws the documented error, which byte reads and peeks propagate. -/
def ThrowNotReadable : Prop :=
  (∀ α, (source_throw_not_readable : Except IOErr α) =
    .error (.jl (.argumentError "read failed, IOBuffer is not readable"))) ∧
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref →
    (worldSnapshot w heap ref).readable = false →
      worldResult (worldReadByte w ref) heap =
        .error (.jl (.argumentError "read failed, IOBuffer is not readable")) ∧
      resultOf source_peek_uint8 (worldSnapshot w heap ref) =
        .error (.jl (.argumentError "read failed, IOBuffer is not readable"))

/-- The vector and dense `unsafe_read!` methods transfer consecutive source bytes. -/
def UnsafeReadMethods : Prop :=
  ∀ w : BufferWorld, ∀ {Start Index : Type} (startValue : Start → Int)
    (sourceIndex : Start → U → WorldM w Index)
    (getindex : w.Data → Index → WorldM w Byte)
    (pointer : w.Data → Start → WorldM w (JuliaLean.base.pointer.Ptr Byte)),
    ∀ heap (src : w.Data) dest start (count : U),
      1 ≤ startValue start →
      (startValue start - 1).toNat + count.val.toNat ≤ (w.bytes heap src).length →
      w.validPointer heap dest count →
        let vector := source_unsafe_read_vector sourceIndex getindex w.store dest src start count
        let dense := source_unsafe_read_dense pointer w.copyPointer dest src start count
        worldResult vector heap = .ok () ∧ worldResult dense heap = .ok () ∧
        w.pointerBytes (worldState vector heap) dest count.val.toNat =
          ((w.bytes heap src).drop (startValue start - 1).toNat).take count.val.toNat ∧
        w.pointerBytes (worldState dense heap) dest count.val.toNat =
          ((w.bytes heap src).drop (startValue start - 1).toNat).take count.val.toNat

/-- Little-endian loading equals the base-256 value of the selected bytes. -/
def LoadFromArrayLittleEndian : Prop :=
  ∀ (data : List UInt8) (start : Nat) (kind : Multibyte),
    let width := (JuliaLean.base.int.sizeof (initialWord kind)).val.toNat
    start + width ≤ data.length →
    data.length < 2 ^ 63 →
    source_load_from_array (m := Except IOErr)
      (fun bytes index => .ok (JuliaLean.base.int.lit .u8 (bytes.getD (index.val - 1).toNat 0).toNat))
      (fun _ w => .ok w) (fun k w => .ok (bitcastWord k w)) kind data (i (start + 1)) =
        .ok (bitcastWord kind (JuliaLean.base.int.lit (wordType kind)
          (((List.range width).map (fun k => (data.getD (start + k) 0).toNat * 256 ^ k)).sum)))

/-- Both source multibyte peek paths leave the buffer pointer unchanged. -/
def PeekMethodsDoNotAdvance : Prop :=
  ∀ io, stateInvariant io → ∀ (kind : Multibyte)
    (ltoh : (t : IntTy) → JInt t → Except IOErr (JInt t))
    (full : (k : Multibyte) → JInt (wordType k) → Except IOErr (valueType k)),
    stateOf (peekArrayModel kind (fun t w => lift (ltoh t w)) (fun k w => lift (full k w))) io = io ∧
    ∀ (heap : JuliaLean.base.pointer.ByteHeap)
      (codec : (k : Multibyte) → JuliaLean.base.pointer.ByteCodec (valueType k))
      (pointer : List UInt8 → I → Except IOErr (JuliaLean.base.pointer.Ptr Byte))
      (withPreserve : (k : Multibyte) → Unit → (Unit → Except IOErr (valueType k)) →
        Except IOErr (valueType k)),
      let runDense : M (valueType kind) :=
        let inst : MonadExceptOf JuliaLean.base.pointer.PointerError M :=
          { throw := fun _ => throwThe IOErr .outOfBounds
            tryCatch := fun b _ => b }
        @source_peek_multibyte_dense M _ _ inst Unit (List UInt8)
          bufferAccess { get := pure heap, set := fun _ => pure () } codec
          (fun d p => lift (pointer d p))
          (fun k r f => do
            let s ← get
            lift (withPreserve k r (fun u => resultOf (f u) s)))
          () kind
      stateOf runDense io = io

/-- Source multibyte reads return the peeked value and advance one value width. -/
def ReadMultiAdvances : Prop :=
  ∀ io, stateInvariant io → ∀ (kind : Multibyte)
    (ltoh : (t : IntTy) → JInt t → Except IOErr (JInt t))
    (full : (k : Multibyte) → JInt (wordType k) → Except IOErr (valueType k))
    (value : valueType kind),
    let ltohM : (t : IntTy) → JInt t → M (JInt t) := fun t w => lift (ltoh t w)
    let fullM : (k : Multibyte) → JInt (wordType k) → M (valueType k) := fun k w => lift (full k w)
    let getByte : List UInt8 → I → M Byte := fun bytes idx => do
      let b ← lift (getChecked bytes idx)
      pure (JuliaLean.base.int.lit .u8 b.toNat)
    resultOf (peekArrayModel kind ltohM fullM) io = .ok value →
      resultOf (source_read_multibyte bufferAccess getByte ltohM fullM () kind) io = .ok value ∧
      source_position (stateOf (source_read_multibyte bufferAccess getByte ltohM fullM () kind) io) =
        source_position io + JuliaLean.base.int.sizeof (initialWord kind)

/-- Pointer reads convert the source UInt reader's value and consume the same bytes. -/
def PtrReadIsUIntRead : Prop :=
  ∀ io, stateInvariant io → ∀ (T : Type) value,
    let getByte : List UInt8 → I → M Byte := fun bytes idx => do
      let b ← lift (getChecked bytes idx)
      pure (JuliaLean.base.int.lit .u8 b.toNat)
    resultOf readUIntModel io = .ok value →
      resultOf (source_read_pointer (T := T) bufferAccess getByte
        (fun _ w => pure w) (fun _ v => pure (bitcastWord _ v)) ()) io =
          .ok (JuliaLean.base.pointer.convertIntegerToPtrMethod pointerConstructor (.unsigned value)) ∧
      stateOf (source_read_pointer (T := T) bufferAccess getByte
        (fun _ w => pure w) (fun _ v => pure (bitcastWord _ v)) ()) io = stateOf readUIntModel io

private def byteReadOutcome (w : BufferWorld) (heap : w.Heap) (ref : w.Ref)
    (io : Fields w.Data) : EStateM.Result IOErr w.Heap Byte :=
  if !io.readable then .error (.jl (.argumentError "read failed, IOBuffer is not readable")) heap
  else if JuliaLean.base.int.lt io.size io.ptr then .error .eofError heap
  else match w.getIndex io.data io.ptr heap with
    | .error error next => .error error next
    | .ok byte next => .ok byte (w.setFields next ref
        { w.fields next ref with ptr := JuliaLean.base.int.add io.ptr one })

private theorem worldReadByte_outcome (w : BufferWorld) (heap : w.Heap) (ref : w.Ref) :
    (worldReadByte w ref).run heap = byteReadOutcome w heap ref (w.fields heap ref) := by
  cases hr : (w.fields heap ref).readable <;>
    cases he : JuliaLean.base.int.lt (w.fields heap ref).size (w.fields heap ref).ptr <;>
    simp only [worldReadByte, source_read_uint8, worldAccess, EStateM.run, byteReadOutcome,
      Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, Pure.pure,
      EStateM.pure, hr, he, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false,
      ↓reduceIte] <;> first | rfl | (cases (w.getIndex (w.fields heap ref).data
        (w.fields heap ref).ptr heap) <;> rfl)

/-- Ordinary storage returns the byte at the original index and advances the pointer. -/
theorem worldReadByte_ordinary (w : BufferWorld) (laws : WorldFieldLaws w)
    (indexing : WorldByteIndexLaw w) (heap : w.Heap) (ref : w.Ref) (byte : UInt8)
    (hr : (w.fields heap ref).readable = true)
    (he : JuliaLean.base.int.lt (w.fields heap ref).size (w.fields heap ref).ptr = false)
    (hb : getUnchecked (w.bytes heap (w.fields heap ref).data) (w.fields heap ref).ptr = .ok byte) :
    worldResult (worldReadByte w ref) heap = .ok (JuliaLean.base.int.lit .u8 byte.toNat) ∧
    (worldAfter w (worldReadByte w ref) heap ref).ptr =
      JuliaLean.base.int.add (w.fields heap ref).ptr one := by
  have hrun : (worldReadByte w ref).run heap =
      .ok (JuliaLean.base.int.lit .u8 byte.toNat) (w.setFields heap ref
        { w.fields heap ref with ptr := JuliaLean.base.int.add (w.fields heap ref).ptr one }) := by
    rw [worldReadByte_outcome]
    have hi := indexing heap (w.fields heap ref).data (w.fields heap ref).ptr
    rw [hb] at hi
    simp only [byteReadOutcome, hr, he, Bool.not_true, Bool.false_eq_true, ite_false, hi]
  refine ⟨?_, ?_⟩
  · simp only [worldResult, hrun]
  · simp only [worldAfter, worldSnapshot, worldState, hrun, laws.fields]

private theorem worldWriteByte_notWritable (w : BufferWorld) (heap : w.Heap)
    (ref : w.Ref) (byte : Byte) (hw : (w.fields heap ref).writable = false) :
    (worldWriteByte w ref byte).run heap =
      .error (.jl (.argumentError "ensureroom failed, IOBuffer is not writeable")) heap := by
  simp only [worldWriteByte, source_write_uint8, source_ensureroom, source_ensureroom_reallocate,
    worldAccess, EStateM.run, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get,
    EStateM.get, Pure.pure, EStateM.pure, hw, Bool.not_false, Bool.true_or, ↓reduceIte] <;> rfl

/-- `closewrite` clears the write capability, leaving subsequent reads to normal dispatch. -/
def ReadWriteFlags : Prop :=
  ∀ w : BufferWorld, WorldFieldLaws w → ∀ heap ref,
    let io := worldSnapshot w heap ref
    let fields := w.fields heap ref
    let closedFields := { fields with writable := false }
    let closed := w.setFields heap ref closedFields
    source_isreadable io = fields.readable ∧ source_iswritable io = fields.writable ∧
    w.fields closed ref = closedFields ∧
    worldSnapshot w closed ref = stateOf source_closewrite io ∧
    source_isreadable (worldSnapshot w closed ref) = fields.readable ∧
    source_iswritable (worldSnapshot w closed ref) = false ∧
    (∀ byte, (worldWriteByte w ref byte).run closed =
      .error (.jl (.argumentError "ensureroom failed, IOBuffer is not writeable")) closed) ∧
    (worldReadByte w ref).run closed = byteReadOutcome w closed ref fields ∧
    (WorldByteIndexLaw w →
      worldResult (worldReadByte w ref) closed = worldResult (worldReadByte w ref) heap)

theorem readWriteFlags_proven : ReadWriteFlags := by
  intro w laws heap ref
  let fields := w.fields heap ref
  let closedFields := { fields with writable := false }
  let closed := w.setFields heap ref closedFields
  have hf : w.fields closed ref = closedFields := laws.fields heap ref closedFields
  have hm : w.memoryType closed ref = w.memoryType heap ref := laws.memoryType heap ref closedFields
  have hb : w.bytes closed fields.data = w.bytes heap fields.data := laws.bytes heap ref closedFields fields.data
  have hs : worldSnapshot w closed ref = stateOf source_closewrite (worldSnapshot w heap ref) := by
    change worldSnapshot w closed ref = { worldSnapshot w heap ref with writable := false }
    simp only [worldSnapshot, hf, hm, closedFields, hb] <;> rfl
  have hread : (worldReadByte w ref).run closed = byteReadOutcome w closed ref fields := by
    rw [worldReadByte_outcome, hf] <;> rfl
  refine ⟨rfl, rfl, hf, hs, ?_, ?_, ?_, hread, ?_⟩
  · change (w.fields closed ref).readable = fields.readable
    rw [hf]
  · exact congrArg Fields.writable hf
  · intro byte
    apply worldWriteByte_notWritable
    rw [hf] <;> rfl
  · intro hindex
    unfold worldResult
    rw [hread, worldReadByte_outcome w heap ref]
    have hc := hindex closed fields.data fields.ptr
    have ho := hindex heap (w.fields heap ref).data (w.fields heap ref).ptr
    rw [hb] at hc
    simp only [byteReadOutcome, hc, ho]
    cases fields.readable <;> cases JuliaLean.base.int.lt fields.size fields.ptr <;>
      cases getUnchecked (w.bytes heap fields.data) fields.ptr <;> rfl

def SeekMethodsCorrect : Prop :=
  SeekSpec ∧ SkipSpec ∧
    (∀ io, stateInvariant io → ∀ n : I,
      source_translate_seek_position (bufferFields io) n =
        .ok (clampToI (n.val + io.offset.val + 1))) ∧
    (∀ io, stateInvariant io →
      (source_position (stateOf (source_seekend bufferAccess ()) io)).val = (source_filesize io).val)

/- Room management takes the no-allocation fast path, reallocates reinitialized storage, and
   sends insufficient capacity through the source slow path. -/
def EnsureRoomMethods : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref → ∀ count : U,
    let io := worldSnapshot w heap ref
    let action := source_ensureroom (worldAccess w) w.storage ref count
    (io.writable = false → worldResult action heap =
      .error (.jl (.argumentError "ensureroom failed, IOBuffer is not writeable")) ∧
      worldAfter w action heap ref = io) ∧
    (io.writable = true → io.reinit = true →
      worldResult action heap = worldResult
        (source_ensureroom_reallocate (worldAccess w) w.storage ref count) heap ∧
      (worldResult action heap = .ok ref →
        let next := worldAfter w action heap ref
        next.reinit = false ∧ next.offset = -getCompacted io ∧
        next.data.length = (imin io.maxsize (JInt.rem .i64 count)).val.toNat)) ∧
    (io.writable = true → io.reinit = false →
      let start := if io.append then io.size else io.ptr - i 1
      let space := imin (i io.data.length - start) (io.maxsize - (start - getOffset io))
      (space.val ≥ (JInt.rem .i64 count).val →
        worldResult action heap = .ok ref ∧ worldAfter w action heap ref = io) ∧
      (space.val < (JInt.rem .i64 count).val →
        worldResult action heap =
          worldResult (source_ensureroom_slowpath (worldAccess w) w.storage ref count space) heap ∧
        (worldResult action heap = .ok ref →
          available (worldAfter w action heap ref) = available io ∧
          source_position (worldAfter w action heap ref) = source_position io))) ∧
    (∀ n : I, n.val < 0 →
      worldResult (source_ensureroom_int (worldAccess w) w.storage ref n) heap =
        .error (.jl (.inexactError "convert")))

def CloseMethodCorrect : Prop :=
  ∀ w : BufferWorld, WorldFieldLaws w → ∀ heap ref, worldValid w heap ref →
    let io := worldSnapshot w heap ref
    let resized := worldAfter w (source_resize (worldAccess w) w.storage ref (i 0) true) heap ref
    let before := if io.writable && !io.reinit then resized else io
    let action := source_close (worldAccess w) w.storage ref
    worldResult action heap = .ok () →
      let closed := worldAfter w action heap ref
      closed.readable = false ∧ closed.writable = false ∧ closed.seekable = false ∧
      closed.size = i 0 ∧ closed.maxsize = i 0 ∧ closed.ptr = i 1 ∧ closed.mark = i (-1) ∧
      closed.offset = JuliaLean.base.int.neg_int (fieldsCompacted (bufferFields before)) ∧
      closed.data = before.data ∧
      closed.isMemory = before.isMemory ∧ closed.reinit = before.reinit ∧ closed.append = before.append

def IsopenCorrect : Prop :=
  ∀ w : BufferWorld, WorldFieldLaws w → ∀ heap ref, worldValid w heap ref →
    let io := worldSnapshot w heap ref
    (source_isopen source_bytesavailable io = true ↔
      io.readable = true ∨ io.writable = true ∨ io.seekable = true ∨ 0 < (source_bytesavailable io).val) ∧
    (source_isopen source_bytesavailable (stateOf source_closewrite io) = true ↔
      io.readable = true ∨ io.seekable = true ∨ 0 < (source_bytesavailable io).val) ∧
    (worldResult (source_close (worldAccess w) w.storage ref) heap = .ok () →
      source_isopen source_bytesavailable
        (worldAfter w (source_close (worldAccess w) w.storage ref) heap ref) = false)

private def worldTakePublic (w : BufferWorld) (ref : w.Ref) : WorldM w w.Vector := do
  if w.memoryType (← get) ref then worldTake w ref else worldTakeGeneric w ref

private def takeUnmarked (w : BufferWorld) (heap : w.Heap) (ref : w.Ref) : w.Heap :=
  w.setFields heap ref { w.fields heap ref with mark := JuliaLean.base.int.lit .i64 (-1) }

private def takeTransfer (w : BufferWorld) (ref : w.Ref) (memory : Bool)
    (f : Fields w.Data) : WorldM w w.Vector :=
  if memory then
    if f.seekable then do
      let count := fieldsFilesize f
      let first := JuliaLean.base.int.add (fieldsOffset f) one
      if JuliaLean.base.int.eq_int count zero || f.reinit then worldAllocateVector w zero
      else if f.writable then worldWrapVector w f.data first count
      else w.copyVector (← worldAllocateVector w count) one f.data first count
    else do
      let count := fieldsBytesavailable f
      if JuliaLean.base.int.eq_int count zero then worldAllocateVector w zero
      else if f.writable then worldWrapVector w f.data f.ptr count
      else throwThe IOErr (.errorException "Unreachable IOBuffer state")
  else
    if f.seekable then do
      let offset := fieldsOffset f
      let count := JuliaLean.base.int.sub f.size offset
      w.copyVector (← worldAllocateVector w count) one f.data
        (JuliaLean.base.int.add offset one) count
    else do w.readInto ref (← worldAllocateVector w (fieldsBytesavailable f))

private def takeFinish (w : BufferWorld) (ref : w.Ref) (heap : w.Heap) : w.Heap :=
  let f := w.fields heap ref
  if f.writable then
    w.setFields heap ref { f with reinit := true, ptr := one, size := zero, offset := zero }
  else heap

private def takeOutcome (w : BufferWorld) (ref : w.Ref)
    (result : EStateM.Result IOErr w.Heap w.Vector) : EStateM.Result IOErr w.Heap w.Vector :=
  match result with
  | .error e next => .error e next
  | .ok v next => .ok v (takeFinish w ref next)

private theorem takeFinish_run (w : BufferWorld) (ref : w.Ref)
    (transfer : WorldM w w.Vector) (heap : w.Heap) :
    (do
      let v ← transfer
      let current ← (worldAccess w).get ref
      if current.writable then
        (worldAccess w).set ref { current with reinit := true, ptr := one, size := zero, offset := zero }
      pure v) heap = takeOutcome w ref (transfer heap) := by
  cases ht : transfer heap with
  | error e next => simp only [takeOutcome, Bind.bind, EStateM.bind, ht] <;> rfl
  | ok v next =>
    simp only [takeOutcome, takeFinish, Bind.bind, EStateM.bind, ht, worldAccess, get, getThe,
      MonadStateOf.get, EStateM.get, Pure.pure, EStateM.pure]
    cases (w.fields next ref).writable <;> rfl

/-- Public dispatch selects the Memory overload. Generic `takestring!` converts its generic take. -/
def TakeMethodsCorrect : Prop :=
  ∀ (w : BufferWorld) (heap : w.Heap) (ref : w.Ref),
    let f := w.fields heap ref
    (f.writable = true → f.seekable = true ∨ (f.readable = true ∧ f.append = true)) →
    let memory := w.memoryType heap ref
    let unmarked := takeUnmarked w heap ref
    let transfer := takeTransfer w ref memory (w.fields unmarked ref)
    (worldTakePublic w ref heap = takeOutcome w ref (transfer unmarked)) ∧
    (memory = false →
      worldTakestringGeneric w ref heap =
        match worldTakePublic w ref heap with
        | .error e next => .error e next
        | .ok v next => stringVectorConvert w.vectorStringOps v next)

theorem takeMethodsCorrect_proven : TakeMethodsCorrect := by
  intro w heap ref
  dsimp only
  intro _
  let before := takeUnmarked w heap ref
  let f := w.fields before ref
  constructor
  · change worldTakePublic w ref heap =
      takeOutcome w ref (takeTransfer w ref (w.memoryType heap ref) f before)
    cases hm : w.memoryType heap ref <;>
      simp only [worldTakePublic, worldTake, worldTakeGeneric, Bind.bind, EStateM.bind, get, getThe,
        MonadStateOf.get, EStateM.get, hm, Bool.false_eq_true, ite_false, ↓reduceIte,
        source_take_IOBuffer, source_take_generic, worldAccess, modify, modifyGet,
        MonadStateOf.modifyGet, EStateM.modifyGet, Pure.pure, EStateM.pure]
    all_goals
      have hf : f = w.fields (w.setFields heap ref
          { w.fields heap ref with mark := JuliaLean.base.int.lit .i64 (-1) }) ref := rfl
      dsimp only at hf
      simp only [← hf]
      simp only [takeTransfer, fieldsFilesize, takeUnmarked, ← hf, Bool.false_eq_true,
        ite_false, ↓reduceIte, bind_assoc]
      by_cases hn : f.seekable = true <;>
        simp only [hn, ite_true, ite_false]
    all_goals
      rw [← takeFinish_run]
      simp only [worldAccess, get, getThe, MonadStateOf.get, EStateM.get, EStateM.pure,
        Bind.bind, EStateM.bind, Pure.pure, modify, modifyGet, MonadStateOf.modifyGet,
        EStateM.modifyGet, Bool.false_eq_true, ite_false, bind_assoc]
    all_goals
      dsimp only [before, takeUnmarked]
      try simp only [EStateM.bind, Bind.bind, EStateM.get, EStateM.pure]
      repeat' first | rfl | split
    all_goals
      simp_all only [Bool.false_eq_true, ite_false, ↓reduceIte, EStateM.bind, Bind.bind,
        EStateM.get, EStateM.pure, EStateM.modifyGet]
    all_goals
      repeat' first | rfl | split
    all_goals simp_all only [Bool.false_eq_true, ite_false, ↓reduceIte,
      EStateM.Result.ok.injEq, EStateM.Result.error.injEq]
    all_goals first | rfl | grind
  · intro hm
    simp only [worldTakePublic, worldTakestringGeneric, source_takestring_generic, Bind.bind,
      EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, hm, Bool.false_eq_true,
      ite_false] <;>
      cases worldTakeGeneric w ref heap <;> rfl

/-- Base allocates an empty vector or wraps the prescribed Memory range.
The storage callbacks may fail; these observations apply to successful transfers. -/
structure WorldMemoryTakeLaws (w : BufferWorld) : Prop where
  empty : ∀ heap ref vector next, worldAllocateVector w zero heap = .ok vector next →
    w.vectorBytes next vector = [] ∧ w.fields next ref = w.fields heap ref
  wrap : ∀ heap ref data first count vector next,
    worldWrapVector w data first count heap = .ok vector next →
    w.vectorBytes next vector =
      ((w.bytes heap data).drop (first.val - 1).toNat).take count.val.toNat ∧
    w.fields next ref = w.fields heap ref
  fields : WorldFieldLaws w
  vectorBytes : ∀ heap ref fields vector,
    w.vectorBytes (w.setFields heap ref fields) vector = w.vectorBytes heap vector

/-- A successful writable Memory take returns the retained span and resets its observations. -/
def TakeSpec : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref →
    let io := worldSnapshot w heap ref
    io.isMemory = true → io.writable = true →
    (io.seekable = false → io.readable = true ∧ io.append = true) →
    MemoryLengthValid7 io.data.length →
    WorldMemoryTakeLaws w →
    ∀ vector next, (worldTake w ref).run heap = .ok vector next →
      let after := worldSnapshot w next ref
      w.vectorBytes next vector = (if io.seekable then content io else available io) ∧
      source_position after = i 0 ∧ source_bytesavailable after = i 0 ∧
      source_filesize after = i 0 ∧ ismarked after = false

/-- The unsafe take view contains exactly the used bytes. -/
def UnsafeTakeReturnsUsed : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref →
    let io := worldSnapshot w heap ref
    io.isMemory = true → io.seekable = true →
      ∃ vector, worldResult (worldUnsafeTake w ref) heap = .ok vector ∧
        w.vectorBytes (worldState (worldUnsafeTake w ref) heap) vector = content io

private def writeFromOutcome (w : BufferWorld) {Out : Type} (same : Out → w.Ref → Bool)
    (write : Out → w.View → WorldM w I) (heap : w.Heap) (out : Out) (ref : w.Ref) :
    EStateM.Result IOErr w.Heap I :=
  let before := w.fields heap ref
  if same out ref then
    .error (.jl (.argumentError "Writing all content fron an IOBuffer into itself in invalid")) heap
  else if !before.readable then
    .error (.jl (.argumentError "read failed, IOBuffer is not readable")) heap
  else match w.view before.data before.ptr before.size heap with
    | .error error next => .error error next
    | .ok view next =>
      match write out view next with
      | .error error next => .error error next
      | .ok count written =>
        let current := w.fields written ref
        .ok count (w.setFields written ref
          { current with ptr := JuliaLean.base.int.add current.size one })

/-- Self-copy and unreadability are rejected before dispatch, and a successful destination
write consumes all input independently of the byte count returned. -/
def WriteFromConsumes : Prop :=
  ∀ w : BufferWorld, ∀ (Out : Type) (same : Out → w.Ref → Bool)
    (write : Out → w.View → WorldM w I) (heap : w.Heap) (out : Out) (ref : w.Ref),
    let action := source_write_buffer_to_IO (worldAccess w)
      (fun out ref => pure (same out ref)) w.view write out ref
    (action.run heap = writeFromOutcome w same write heap out ref) ∧
    (WorldFieldLaws w → ∀ count next, action.run heap = .ok count next →
      let after := worldSnapshot w next ref
      source_bytesavailable after = i 0 ∧ source_position after = after.size - after.offset)

private theorem writeFromObservations (io : BufferState) :
    let after := { io with ptr := JuliaLean.base.int.add io.size one }
    source_bytesavailable after = i 0 ∧ source_position after = after.size - after.offset := by
  have ha : JuliaLean.base.int.add io.size one = io.size + i 1 :=
    Subtype.ext (JuliaLean.Proofs.base.int.add_int_val io.size one)
  dsimp only
  rw [ha]
  constructor <;> apply Subtype.ext
  · change wrapInt .i64 (wrapInt .i64 (io.size.val - wrapInt .i64 (io.size.val + 1)) + 1) = 0
    rw [JuliaLean.Proofs.base.int.wrapInt_sub_right, JuliaLean.Proofs.base.int.wrapInt_add_left]
    rw [show io.size.val - (io.size.val + 1) + 1 = 0 by omega]
    rfl
  · change wrapInt .i64 (wrapInt .i64 (wrapInt .i64 (io.size.val + 1) - io.offset.val) - 1) =
      wrapInt .i64 (io.size.val - io.offset.val)
    simp only [JuliaLean.Proofs.base.int.wrapInt_sub_left]
    congr 1
    omega

theorem writeFromConsumes_proven : WriteFromConsumes := by
  intro w Out same write heap out ref
  let before := w.fields heap ref
  let action := source_write_buffer_to_IO (worldAccess w)
    (fun out ref => pure (same out ref)) w.view write out ref
  have hrun : action.run heap = writeFromOutcome w same write heap out ref := by
    cases hsame : same out ref <;> cases hr : before.readable <;>
      simp only [action, source_write_buffer_to_IO, writeFromOutcome, worldAccess, EStateM.run,
        Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, Pure.pure,
        EStateM.pure, hsame, show (w.fields heap ref).readable = _ from hr,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ↓reduceIte] <;>
      first | rfl | (cases w.view before.data before.ptr before.size heap with
        | error e next => rfl
        | ok view next =>
          dsimp only
          cases write out view next <;> rfl)
  refine ⟨hrun, ?_⟩
  intro laws count next hs
  change action.run heap = .ok count next at hs
  rw [hrun] at hs
  unfold writeFromOutcome at hs
  split at hs
  · cases hs
  dsimp only at hs
  split at hs
  · cases hs
  split at hs
  · cases hs
  · split at hs
    · cases hs
    · rename_i writtenCount written he
      cases hs
      have hf := laws.fields written ref
        { w.fields written ref with ptr := JuliaLean.base.int.add (w.fields written ref).size one }
      simpa only [worldSnapshot, hf, source_bytesavailable, source_position] using
        writeFromObservations (worldSnapshot w written ref)

/-- The vector write stores pointer bytes; large dense writes call the copy callback at the exact range. -/
def UnsafeWriteMethods : Prop :=
  ∀ w : BufferWorld, ∀ heap data pointer (start : I) count,
    1 ≤ start.val → (start.val - 1).toNat + count.val.toNat ≤ (w.bytes heap data).length →
    w.validPointer heap pointer count →
      let expected := (w.bytes heap data).take (start.val - 1).toNat ++
        w.pointerBytes heap pointer count.val.toNat ++
        (w.bytes heap data).drop ((start.val - 1).toNat + count.val.toNat)
      let vector := source_unsafe_write_vector w.setIndexU (fun p => w.load p (u 1))
        (fun p => pure (pointerAdvance p)) data pointer start count
      let dense := source_unsafe_write_dense w.setIndex w.load w.pointer w.copyPointer
        data pointer start count
      worldResult vector heap = .ok () ∧ w.bytes (worldState vector heap) data = expected ∧
      (∃ result, worldResult dense heap = .ok result) ∧ w.bytes (worldState dense heap) data = expected

private def byteWriteOutcome (w : BufferWorld) (heap : w.Heap) (ref : w.Ref)
    (byte : Byte) : EStateM.Result IOErr w.Heap I :=
  match (source_ensureroom (worldAccess w) w.storage ref (u 1)).run heap with
  | .error error next => .error error next
  | .ok _ ready =>
    let io := w.fields ready ref
    let ptr := if io.append then JuliaLean.base.int.add io.size one else io.ptr
    if JuliaLean.base.int.lt io.maxsize (JuliaLean.base.int.sub ptr (fieldsOffset io)) then .ok zero ready
    else match w.setIndex io.data byte ptr ready with
      | .error error next => .error error next
      | .ok () written =>
        let current := w.fields written ref
        let sized := w.setFields written ref { current with size := JuliaLean.base.int.jmax current.size ptr }
        let current := w.fields sized ref
        .ok one (if current.append then sized else
          w.setFields sized ref { current with ptr := JuliaLean.base.int.add current.ptr one })

private theorem worldWriteByte_outcome (w : BufferWorld) (heap : w.Heap)
    (ref : w.Ref) (byte : Byte) : (worldWriteByte w ref byte).run heap =
      byteWriteOutcome w heap ref byte := by
  have hu : (u 1) = JuliaLean.base.int.lit .u64 1 := rfl
  simp only [worldWriteByte, source_write_uint8, byteWriteOutcome, EStateM.run, hu,
    Bind.bind, EStateM.bind]
  cases source_ensureroom (worldAccess w) w.storage ref (JuliaLean.base.int.lit .u64 1) heap with
  | error error ready => rfl
  | ok result ready =>
    simp only [worldAccess, get, getThe, MonadStateOf.get, EStateM.get, Pure.pure,
      EStateM.pure, Bind.bind, EStateM.bind]
    let io := w.fields ready ref
    let ptr := if io.append then JuliaLean.base.int.add io.size one else io.ptr
    cases hcap : JuliaLean.base.int.lt io.maxsize (JuliaLean.base.int.sub ptr (fieldsOffset io))
    · simp only [show JuliaLean.base.int.lt _ _ = false from hcap, Bool.false_eq_true, ite_false,
        EStateM.bind]
      cases hstore : w.setIndex io.data byte ptr ready with
      | error error next => simp only [show w.setIndex _ _ _ _ = _ from hstore] <;> rfl
      | ok value written =>
        cases value
        simp only [show w.setIndex _ _ _ _ = _ from hstore]
        let current := w.fields written ref
        let sized := w.setFields written ref { current with size := JuliaLean.base.int.jmax current.size ptr }
        simp only [modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, EStateM.bind,
          EStateM.get, EStateM.pure]
        generalize (w.fields sized ref).append = append
        cases append <;> rfl
    · simp only [show JuliaLean.base.int.lt _ _ = true from hcap, ↓reduceIte] <;> rfl

/-- Byte reads and writes propagate backing errors and update fields after successful transfer. -/
def ByteReadWriteMethods : Prop :=
  ∀ w : BufferWorld, ∀ heap ref,
    (worldReadByte w ref).run heap = byteReadOutcome w heap ref (w.fields heap ref) ∧
    ∀ byte, (worldWriteByte w ref byte).run heap = byteWriteOutcome w heap ref byte

theorem byteReadWriteMethods_proven : ByteReadWriteMethods := by
  intro w heap ref
  exact ⟨worldReadByte_outcome w heap ref, worldWriteByte_outcome w heap ref⟩

/-- The buffer line readers return through the newline, strip CRLF when requested, and write the same bytes to IO or IOBuffer outputs. -/
def CopylineMethods : Prop :=
  ∀ w : BufferWorld, ∀ heap ref out, worldValid w heap ref →
    let io := worldSnapshot w heap ref
    io.readable = true → ∀ keep cancel,
      (∀ action ∈ [worldCopyline w out ref keep cancel, worldCopylineIO w out ref keep cancel,
          worldCopylineBufferBuffer w out ref keep cancel],
        worldResult action heap = .ok out ∧
        w.outputBytes (worldState action heap) out = w.outputBytes heap out ++ lineSpec (available io) keep ∧
        available (worldAfter w action heap ref) = afterSpec (available io) 0x0a ∧
        (worldValid w heap out → (worldSnapshot w heap out).writable = true →
          worldAfter w action heap out =
            worldAfter w (worldWriteBytes w out (lineSpec (available io) keep)) heap out)) ∧
      (∀ stream, w.streamBytes heap stream = available io → worldValid w heap out →
        (worldSnapshot w heap out).writable = true →
        let output := worldCopylineBuffer w out stream keep cancel
        let write := worldWriteBytes w out (lineSpec (available io) keep)
        (worldResult output heap).map (fun ref => worldSnapshot w (worldState output heap) ref) =
          (worldResult write heap).map (fun _ => worldAfter w write heap out))

/-- CRC results cover the unread prefix, consume its bytes, and preserve documented errors. -/
def bufferCrcCalls (unsafeCRC : (List UInt8 × I) → I → UInt32 → Except IOErr UInt32)
    (pointer : List UInt8 → I → List UInt8 × I) :
    CrcCalls M (List UInt8) Int I Int (List UInt8 × I) where
  negative := fun nb => pure (decide (nb < 0))
  showCount := fun nb => pure (toString nb)
  minimum := fun nb avail => lift (toI (min nb avail.val))
  iszero := fun n => pure (decide (n.val = 0))
  pointer := fun d ptr => pure (pointer d ptr)
  unsafeCrc := fun p n crc => lift (unsafeCRC p n crc)
  addPointer := fun ptr n => pure (ptr.val + n.val)
  toNativePointer := fun s => pure (i s)

def defaultCrcCalls (unsafeCRC : (List UInt8 × I) → I → UInt32 → Except IOErr UInt32)
    (pointer : List UInt8 → I → List UInt8 × I) :
    CrcCalls M (List UInt8) I I Int (List UInt8 × I) where
  negative := fun nb => pure (decide (nb.val < 0))
  showCount := fun nb => pure (toString nb.val)
  minimum := fun nb avail => pure (imin nb avail)
  iszero := fun n => pure (decide (n.val = 0))
  pointer := fun d ptr => pure (pointer d ptr)
  unsafeCrc := fun p n crc => lift (unsafeCRC p n crc)
  addPointer := fun ptr n => pure (ptr.val + n.val)
  toNativePointer := fun s => pure (i s)

def CrcDefaultUsesAvailable : Prop :=
  ∀ (checksum : List UInt8 → UInt32 → UInt32)
    (unsafeCRC : (List UInt8 × I) → I → UInt32 → Except IOErr UInt32),
    (∀ seed, checksum [] seed = seed) →
    (∀ data (ptr count : I) seed, 0 ≤ count.val → 1 ≤ ptr.val →
      ptr.val + count.val - 1 ≤ data.length →
      unsafeCRC (data, ptr) count seed =
        .ok (checksum (slice data ptr.val (ptr.val + count.val - 1)) seed)) →
    ∀ io, stateInvariant io → ∀ (n : Int) (seed : Option UInt32),
      let pointer := fun (data : List UInt8) (index : I) => (data, index)
      let calls := bufferCrcCalls unsafeCRC pointer
      let defCalls := defaultCrcCalls unsafeCRC pointer
      let preserve : Unit → (Unit → M UInt32) → M UInt32 := fun _ f => f ()
      let initial := seed.getD 0
      (n < 0 →
        resultOf (source_crc32c_bytes bufferAccess calls preserve () n seed) io =
          .error (.jl (.argumentError
            ("number of bytes to checksum must be ≥ 0, got " ++ toString n)))) ∧
      (0 ≤ n → io.readable = false →
        resultOf (source_crc32c_bytes bufferAccess calls preserve () n seed) io =
          .error (.jl (.argumentError "read failed, IOBuffer is not readable"))) ∧
      (0 ≤ n → io.readable = true →
        let count := min n (source_bytesavailable io).val
        resultOf (source_crc32c_bytes bufferAccess calls preserve () n seed) io =
          .ok (checksum ((available io).take count.toNat) initial) ∧
        (source_bytesavailable
          (stateOf (source_crc32c_bytes bufferAccess calls preserve () n seed) io)).val =
            (source_bytesavailable io).val - count) ∧
      (io.readable = true →
        resultOf (source_crc32c_default bufferAccess defCalls preserve () seed) io =
          .ok (checksum (available io) initial) ∧
        available (stateOf (source_crc32c_default bufferAccess defCalls preserve () seed) io) = [])
/-! ## Additional user-requested read, write, and position statements -/

/-- readavailable returns all unread bytes, read(n) returns its available prefix, and peek does not advance. -/
def ReadAvailableAndPeekCounts : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref →
    let io := worldSnapshot w heap ref
    io.readable = true →
      (let count := source_bytesavailable io
       let action := worldReadAll w ref
       action.run heap = allocatedReadOutcome w heap ref count ∧
       readVectorObservation w heap ref count action ∧
       (∀ vector after, action.run heap = .ok vector after →
         w.vectorBytes after vector = available io ∧
         source_bytesavailable (worldSnapshot w after ref) = i 0)) ∧
      (∀ n : Int, 0 ≤ n →
        let count := i (min n (source_bytesavailable io).val)
        let action := worldRead w ref n
        action.run heap = allocatedReadOutcome w heap ref count ∧
        readVectorObservation w heap ref count action) ∧
      (∀ byte, available io = byte :: (available io).drop 1 →
        resultOf source_peek_uint8 io = .ok byte ∧ stateOf source_peek_uint8 io = io)

structure NativeReadSetup (w : BufferWorld) : Prop where
  length : ∀ heap vector, (w.vectorLength vector).run heap =
    .ok (i (w.vectorBytes heap vector).length) heap
  allocated : ∀ heap ref count vector next, (worldAllocateVector w count).run heap = .ok vector next →
    worldSnapshot w next ref = worldSnapshot w heap ref
  allocationError : ∀ heap ref count error next, (worldAllocateVector w count).run heap = .error error next →
    worldSnapshot w next ref = worldSnapshot w heap ref
  cancel : ∀ heap ref token, worldSnapshot w (worldState (w.checkCancel token) heap) ref =
    worldSnapshot w heap ref
  readInto : ∀ heap ref vector, (worldSnapshot w heap ref).readable = false →
    (w.readInto ref vector).run heap =
      match (w.checkCancel w.defaultCancel).run heap with
      | .ok _ next => .error (.jl (.argumentError "read failed, IOBuffer is not readable")) next
      | .error error next => .error error next

private def readPermissionOutcome (w : BufferWorld) (heap : w.Heap) (ref : w.Ref)
    (count : I) : Except IOErr w.Vector :=
  match (worldAllocateVector w count).run heap with
  | .ok _ next => match (w.checkCancel w.defaultCancel).run next with
    | .ok _ _ => .error (.jl (.argumentError "read failed, IOBuffer is not readable"))
    | .error error _ => .error error
  | .error error _ => .error error

private def writePermissionOutcome (w : BufferWorld) (heap : w.Heap)
    (cancel : w.Cancel) : Except IOErr I :=
  match (w.precheck cancel).run heap with
  | .ok _ _ => .error (.jl (.argumentError "ensureroom failed, IOBuffer is not writeable"))
  | .error error _ => .error error


/-- Writes on non-writable buffers and reads on non-readable buffers raise their documented ArgumentErrors. -/
def ReadWritePermissionErrors : Prop :=
  ∀ w : BufferWorld, NativeReadSetup w →
    (∀ heap ref cancel, worldSnapshot w (worldState (w.precheck cancel) heap) ref =
      worldSnapshot w heap ref) →
    ∀ heap ref, worldValid w heap ref →
    let io := worldSnapshot w heap ref
    (io.writable = false →
      (∀ pointer count cancel,
        worldResult (worldWrite w ref pointer count cancel) heap = writePermissionOutcome w heap cancel ∧
        worldAfter w (worldWrite w ref pointer count cancel) heap ref = io) ∧
      (∀ byte, worldResult (worldWriteByte w ref byte) heap =
        .error (.jl (.argumentError "ensureroom failed, IOBuffer is not writeable")) ∧
        worldAfter w (worldWriteByte w ref byte) heap ref = io)) ∧
    (io.readable = false →
      worldResult (worldReadByte w ref) heap =
        .error (.jl (.argumentError "read failed, IOBuffer is not readable")) ∧
      worldAfter w (worldReadByte w ref) heap ref = io ∧
      resultOf source_peek_uint8 io = .error (.jl (.argumentError "read failed, IOBuffer is not readable")) ∧
      stateOf source_peek_uint8 io = io ∧
      (∀ n : Int, 0 ≤ n → worldResult (worldRead w ref n) heap =
        readPermissionOutcome w heap ref (i (min n (source_bytesavailable io).val)) ∧
        worldAfter w (worldRead w ref n) heap ref = io) ∧
      worldResult (worldReadAll w ref) heap = readPermissionOutcome w heap ref (source_bytesavailable io) ∧
      worldAfter w (worldReadAll w ref) heap ref = io ∧
      (∀ dest, worldResult (worldReadDefault w ref dest none) heap =
        .error (.jl (.argumentError "read failed, IOBuffer is not readable")) ∧
        worldAfter w (worldReadDefault w ref dest none) heap ref = io))

/-- A successful source write never advances beyond the configured `maxsize` boundary. -/
def MaxsizeCapsWrites : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref →
    (worldSnapshot w heap ref).writable = true → ∀ pointer count cancel,
    w.validPointer heap pointer count →
      let roomAction := source_ensureroom (worldAccess w) w.storage ref count
      let room := worldAfter w roomAction heap ref
      let start := if room.append then room.size else room.ptr - i 1
      ∃ written, worldResult roomAction heap = .ok ref ∧ stateInvariant room ∧
        worldResult (worldWrite w ref pointer count cancel) heap = .ok written ∧
        written.val ≤ count.val ∧
        written.val ≤ max 0 (room.maxsize.val - (start - getOffset room).val)

/-- Position, invalid seek/truncate errors, and typed mark/reset follow the IO contracts. -/
def PositionBoundsAfterOperations : Prop :=
  SeekSpec ∧ SkipSpec ∧ TruncateSpec ∧
  ∀ w : BufferWorld, ∀ (markMethod resetMethod : w.Ref → WorldM w I),
    (∀ heap ref, worldValid w heap ref →
      worldResult (markMethod ref) heap = .ok (source_position (worldSnapshot w heap ref)) ∧
      (worldAfter w (markMethod ref) heap ref).mark = source_position (worldSnapshot w heap ref)) →
    (∀ heap ref, worldValid w heap ref → ismarked (worldSnapshot w heap ref) = true →
      worldResult (resetMethod ref) heap = .ok (worldSnapshot w heap ref).mark ∧
      source_position (worldAfter w (resetMethod ref) heap ref) = (worldSnapshot w heap ref).mark) →
    (∀ heap ref, worldValid w heap ref → ismarked (worldSnapshot w heap ref) = false →
      worldResult (resetMethod ref) heap = .error (.jl (.argumentError "IOBuffer not marked"))) →
    ∀ heap ref, worldValid w heap ref → ∀ n : Int,
      let io := worldSnapshot w heap ref
      (ismarked io = false → worldResult (resetMethod ref) heap =
        .error (.jl (.argumentError "IOBuffer not marked"))) ∧
      (worldResult (source_seek (worldAccess w) ref (clampToI n)) heap = .ok ref →
        positionWithin (worldAfter w (source_seek (worldAccess w) ref (clampToI n)) heap ref)) ∧
      (worldResult (source_skip (worldAccess w) (source_seek (worldAccess w)) ref (clampToI n)) heap = .ok ref →
        positionWithin (worldAfter w
          (source_skip (worldAccess w) (source_seek (worldAccess w)) ref (clampToI n)) heap ref)) ∧
      (worldResult (markMethod ref) heap = .ok (source_position io) →
        positionWithin (worldAfter w (markMethod ref) heap ref)) ∧
      (worldResult (worldTruncate w ref n) heap = .ok ref →
        positionWithin (worldAfter w (worldTruncate w ref n) heap ref)) ∧
      (worldResult (resetMethod ref) heap = .ok io.mark →
        positionWithin (worldAfter w (resetMethod ref) heap ref))


/-! ## Reasonable-input tiers for refuted contracts -/

def NoOutOfBoundsReasonable : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref → ReasonableWorldAt w heap ref →
    ∀ pointer count cancel, ReasonablePointerCount pointer count →
    w.validPointer heap pointer count →
    worldResult (worldWrite w ref pointer count cancel) heap ≠ .error .outOfBounds ∧
    worldResult (worldReadByte w ref) heap ≠ .error .outOfBounds ∧
    resultOf source_peek_uint8 (worldSnapshot w heap ref) ≠ .error .outOfBounds ∧
    worldResult (source_unsafe_read (worldAccess w) (worldReadBang w) ref pointer count) heap ≠
      .error .outOfBounds ∧
    worldResult (source_compact (worldAccess w) w.storage ref) heap ≠ .error .outOfBounds ∧
    (∀ requested exact, ReasonableJInt requested →
      worldResult (source_resize (worldAccess w) w.storage ref requested exact) heap ≠
        .error .outOfBounds)

theorem NoOutOfBoundsReasonable_weaken : NoOutOfBounds → NoOutOfBoundsReasonable := by
  intro h w heap ref hv _ pointer count cancel _ hp
  obtain ⟨hw, hr, hp', hu, hc, hz⟩ := h w heap ref hv pointer count cancel hp
  exact ⟨hw, hr, hp', hu, hc, fun requested exact _ => hz requested exact⟩

def WriteAtPositionReasonable : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref → ReasonableWorldAt w heap ref →
    let io := worldSnapshot w heap ref
    io.writable = true → io.seekable = true → io.append = false →
    ∀ pointer count cancel, ReasonablePointerCount pointer count →
      w.validPointer heap pointer count →
      let roomAction := source_ensureroom (worldAccess w) w.storage ref count
      let room := worldAfter w roomAction heap ref
      let write := worldWrite w ref pointer count cancel
      let expected := w.pointerBytes heap pointer count.val.toNat
      let start := room.ptr - i 1
      let n := min count.val.toNat (max 0 (room.maxsize.val - (source_position room).val)).toNat
      worldResult roomAction heap = .ok ref ∧ stateInvariant room ∧
      worldResult write heap = .ok (i n) ∧
      (worldAfter w write heap ref).data =
        room.data.take start.val.toNat ++ expected.take n ++ room.data.drop (start.val.toNat + n) ∧
      (source_position (worldAfter w write heap ref)).val = (source_position io).val + (i n).val

theorem WriteAtPositionReasonable_weaken : WriteAtPosition → WriteAtPositionReasonable :=
  fun h w heap ref hv _ hw hs ha pointer count cancel _ hp =>
    h w heap ref hv hw hs ha pointer count cancel hp

def AppendWritesAtEndReasonable : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref → ReasonableWorldAt w heap ref →
    let io := worldSnapshot w heap ref
    io.writable = true → io.append = true →
    ∀ pointer count cancel, ReasonablePointerCount pointer count →
      w.validPointer heap pointer count →
      let roomAction := source_ensureroom (worldAccess w) w.storage ref count
      let room := worldAfter w roomAction heap ref
      let write := worldWrite w ref pointer count cancel
      let next := worldAfter w write heap ref
      let expected := w.pointerBytes heap pointer count.val.toNat
      let n := min count.val.toNat (max 0 (room.maxsize.val - (room.size - getOffset room).val)).toNat
      worldResult roomAction heap = .ok ref ∧ stateInvariant room ∧
      worldResult write heap = .ok (i n) ∧
      next.data = room.data.take room.size.val.toNat ++ expected.take n ++
        room.data.drop (room.size.val.toNat + n) ∧
      available room = available io ∧ available next = available room ++ expected.take n ∧
      source_position next = source_position io

theorem AppendWritesAtEndReasonable_weaken : AppendWritesAtEnd → AppendWritesAtEndReasonable :=
  fun h w heap ref hv _ hw ha pointer count cancel _ hp =>
    h w heap ref hv hw ha pointer count cancel hp

def WriteReadRoundtripReasonable : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref → ReasonableWorldAt w heap ref →
    let io := worldSnapshot w heap ref
    io.readable = true → io.writable = true → io.seekable = true → io.append = false →
    io.size = io.offset → io.ptr = io.offset + i 1 →
    ∀ pointer count cancel, ReasonablePointerCount pointer count →
      w.validPointer heap pointer count →
      let action : WorldM w w.Vector := do
        let _ ← worldWrite w ref pointer count cancel
        let _ ← source_seek (worldAccess w) ref (i 0)
        worldReadAll w ref
      ∃ vector, worldResult action heap = .ok vector ∧
        w.vectorBytes (worldState action heap) vector =
          (w.pointerBytes heap pointer count.val.toNat).take io.maxsize.val.toNat

theorem WriteReadRoundtripReasonable_weaken :
    WriteReadRoundtrip → WriteReadRoundtripReasonable :=
  fun h w heap ref hv _ hr hw hs ha hz hp pointer count cancel _ hptr =>
    h w heap ref hv hr hw hs ha hz hp pointer count cancel hptr

def PipeFIFOReasonable : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref → ReasonableWorldAt w heap ref →
    let io := worldSnapshot w heap ref
    io.seekable = false → io.readable = true → io.writable = true → io.append = true →
    ∀ actions, ReasonableWorldActions w actions → worldActionsValid w ref heap actions →
      ∃ observed writes, worldResult (runWorldActions w ref actions) heap = .ok (observed, writes) ∧
        observed ++ available (worldAfter w (runWorldActions w ref actions) heap ref) =
          available io ++ writes

theorem PipeFIFOReasonable_weaken : PipeFIFO → PipeFIFOReasonable :=
  fun h w heap ref hv _ hs hr hw ha actions _ hactions =>
    h w heap ref hv hs hr hw ha actions hactions

def TruncateSpecReasonable : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref → ReasonableWorldAt w heap ref →
    ∀ n : Int, ReasonableInt n →
    let io := worldSnapshot w heap ref
    let action := worldTruncate w ref n
    (worldResult action heap =
      if io.writable = false then .error (.jl (.argumentError "truncate failed, IOBuffer is not writeable"))
      else if io.seekable = false then .error (.jl (.argumentError "truncate failed, IOBuffer is not seekable"))
      else if n < 0 then .error (.jl (.argumentError
        ("truncate failed, n bytes must be ≥ 0, got " ++ toString n)))
      else if n > io.maxsize.val then .error (.jl (.argumentError
        ("truncate failed, n bytes is exceeds IOBuffer maxsize " ++ toString io.maxsize.val)))
      else .ok ref) ∧
    (0 ≤ n → n ≤ io.maxsize.val → worldResult action heap = .ok ref →
      content (worldAfter w action heap ref) =
        (content io ++ List.replicate n.toNat 0).take n.toNat ∧
      (source_position (worldAfter w action heap ref)).val = min (source_position io).val n)

theorem TruncateSpecReasonable_weaken : TruncateSpec → TruncateSpecReasonable :=
  fun h w heap ref hv _ n _ => h w heap ref hv n

def ReadUntilSpecReasonable : Prop :=
  ∀ w : BufferWorld, ∀ heap ref out, worldValid w heap ref → ReasonableWorldAt w heap ref →
    let io := worldSnapshot w heap ref
    io.readable = true → ∀ (delimiter : UInt8) keep cancel,
      let action := worldCopyuntil w out ref (JuliaLean.base.int.lit .u8 delimiter.toNat) keep cancel
      worldResult action heap = .ok out ∧
      w.outputBytes (worldState action heap) out =
        w.outputBytes heap out ++ untilSpec (available io) delimiter keep ∧
      available (worldAfter w action heap ref) = afterSpec (available io) delimiter ∧
      let line := worldCopyline w out ref keep cancel
      worldResult line heap = .ok out ∧
      w.outputBytes (worldState line heap) out = w.outputBytes heap out ++ lineSpec (available io) keep ∧
      available (worldAfter w line heap ref) = afterSpec (available io) 0x0a

theorem ReadUntilSpecReasonable_weaken : ReadUntilSpec → ReadUntilSpecReasonable :=
  fun h w heap ref out hv _ hr delimiter keep cancel =>
    h w heap ref out hv hr delimiter keep cancel

def TakeReadOnlyReasonable : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref → ReasonableWorldAt w heap ref →
    let io := worldSnapshot w heap ref
    io.isMemory = true → io.readable = true → io.writable = false →
    ∃ vector, worldResult (worldTake w ref) heap = .ok vector ∧
      w.vectorBytes (worldState (worldTake w ref) heap) vector =
        (if io.seekable then content io else available io)

theorem TakeReadOnlyReasonable_weaken : TakeReadOnly → TakeReadOnlyReasonable :=
  fun h w heap ref hv _ => h w heap ref hv

def TakeResetsReasonable : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref → ReasonableWorldAt w heap ref →
    let io := worldSnapshot w heap ref
    io.isMemory = true → io.readable = true →
    (∃ vector, worldResult (worldTake w ref) heap = .ok vector) →
      source_position (worldAfter w (worldTake w ref) heap ref) = i 0

theorem TakeResetsReasonable_weaken : TakeResets → TakeResetsReasonable :=
  fun h w heap ref hv _ => h w heap ref hv

def TakestringEqTakeReasonable : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref → ReasonableWorldAt w heap ref →
    (worldSnapshot w heap ref).isMemory = true → ∀ vector,
    worldResult (worldTake w ref) heap = .ok vector →
      ∃ string, worldResult (worldTakestring w ref) heap = .ok string ∧
        w.stringBytes (worldState (worldTakestring w ref) heap) string =
          w.vectorBytes (worldState (worldTake w ref) heap) vector

theorem TakestringEqTakeReasonable_weaken : TakestringEqTake → TakestringEqTakeReasonable :=
  fun h w heap ref hv _ => h w heap ref hv

def ReadUntilUnreadableReasonable : Prop :=
  ∀ w : BufferWorld, ∀ heap ref out, worldValid w heap ref → ReasonableWorldAt w heap ref →
    (worldSnapshot w heap ref).readable = false → ∀ delimiter keep cancel,
      (∃ message, worldResult (worldCopyuntil w out ref delimiter keep cancel) heap =
        .error (.jl (.argumentError message))) ∧
      (∃ message, worldResult (worldCopyline w out ref keep cancel) heap =
        .error (.jl (.argumentError message)))

theorem ReadUntilUnreadableReasonable_weaken :
    ReadUntilUnreadable → ReadUntilUnreadableReasonable :=
  fun h w heap ref out hv _ => h w heap ref out hv

def CopylineMiddleReasonable : Prop :=
  ∀ w : BufferWorld, ∀ heap out stream, worldValid w heap out → ReasonableWorldAt w heap out →
    let io := worldSnapshot w heap out
    io.isMemory = true → io.writable = true → io.append = false → io.ptr.val ≤ io.size.val →
    ∀ cancel,
      let action := worldCopylineBuffer w out stream false cancel
      let write := worldWriteBytes w out (stripNewline (w.streamBytes heap stream))
      (worldResult action heap).map (fun ref => worldSnapshot w (worldState action heap) ref) =
        (worldResult write heap).map (fun _ => worldAfter w write heap out)

theorem CopylineMiddleReasonable_weaken : CopylineMiddle → CopylineMiddleReasonable :=
  fun h w heap out stream hv _ => h w heap out stream hv

def CopylineAtEndReasonable : Prop :=
  ∀ w : BufferWorld, ∀ heap out stream, worldValid w heap out → ReasonableWorldAt w heap out →
    let io := worldSnapshot w heap out
    io.writable = true → (io.append = true ∨ io.ptr = io.size + i 1) →
    ∀ cancel,
      let action := worldCopylineBuffer w out stream false cancel
      let write := worldWriteBytes w out (stripNewline (w.streamBytes heap stream))
      (worldResult action heap).map (fun ref => worldSnapshot w (worldState action heap) ref) =
        (worldResult write heap).map (fun _ => worldAfter w write heap out)

theorem CopylineAtEndReasonable_weaken : CopylineAtEnd → CopylineAtEndReasonable :=
  fun h w heap out stream hv _ => h w heap out stream hv

def PipeBufferMaxsizeIntegerReasonable : Prop :=
  ∀ t m, ReasonableInt m → t.min ≤ m → m ≤ t.max → 0 ≤ m → m < 2 ^ 63 →
    ∃ io, runPipeBufferMaxsize t m = .ok io

theorem PipeBufferMaxsizeIntegerReasonable_weaken :
    PipeBufferMaxsizeInteger → PipeBufferMaxsizeIntegerReasonable :=
  fun h t m _ => h t m

def TruncateKeepsMarkReasonable : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref → ReasonableWorldAt w heap ref →
    let io := worldSnapshot w heap ref
    ismarked io = true → ∀ n : Int, ReasonableInt n → io.mark.val ≤ n →
      worldResult (worldTruncate w ref n) heap = .ok ref →
        ismarked (worldAfter w (worldTruncate w ref n) heap ref) = true

theorem TruncateKeepsMarkReasonable_weaken :
    TruncateKeepsMark → TruncateKeepsMarkReasonable :=
  fun h w heap ref hv _ hm n _ => h w heap ref hv hm n


def ShowPtrPositionReasonable : Prop :=
  ∀ w : BufferWorld, ∀ heap out ref, worldValid w heap ref → ReasonableWorldAt w heap ref →
    worldResult (worldShow w out ref) heap = .ok () ∧
    ∃ value : I, (w.printed (worldState (worldShow w out ref) heap) out)[20]? =
      some (.integer value) ∧ value.val = (source_position (worldSnapshot w heap ref)).val + 1

theorem ShowPtrPositionReasonable_weaken : ShowPtrPosition → ShowPtrPositionReasonable :=
  fun h w heap out ref hv _ => h w heap out ref hv

def CopyObservableContractReasonable : Prop :=
  ∀ b similar copied, ReasonableBufferState b →
    (∀ len bytes, similar b.data len = .ok bytes → bytes.length = len.val.toNat) →
    (b.reinit → b.writable = true) →
    copyModel similar b = .ok copied →
      copied.readable = b.readable ∧ copied.writable = b.writable ∧
      copied.seekable = b.seekable ∧ copied.append = b.append ∧ copied.maxsize = b.maxsize ∧
      (b.reinit = true →
        copied.reinit = false ∧ copied.data = [] ∧ copied.size = i 0 ∧
        copied.ptr = i 1 ∧ copied.offset = i 0 ∧ copied.mark = i (-1) ∧
        source_position copied = i 0 ∧ available copied = []) ∧
      (b.reinit = false → b.writable = true →
        ∃ first last, getUsedSpan b = .ok (first, last) ∧
          copied.data = slice b.data first.val last.val ∧
          copied.size = rangeLength first last ∧
          copied.ptr = b.ptr - first + i 1 ∧
          copied.offset = -getCompacted b - (first - getOffset b - i 1) ∧
          copied.mark = b.mark ∧ available copied = available b ∧
          source_position copied = source_position b) ∧
      (b.reinit = false → b.writable = false →
        copied.data = b.data ∧ copied.ptr = b.ptr ∧ copied.mark = b.mark ∧
        copied.offset = b.offset ∧ source_position copied = source_position b ∧
        available copied = available b)

theorem CopyObservableContractReasonable_weaken :
    CopyObservableContract → CopyObservableContractReasonable :=
  fun h b similar copied _ => h b similar copied

def CopylineMethodsReasonable : Prop :=
  ∀ w : BufferWorld, ∀ heap ref out, worldValid w heap ref →
    ReasonableWorldAt w heap ref →
    let io := worldSnapshot w heap ref
    io.readable = true → ∀ keep cancel,
      (∀ action ∈ [worldCopyline w out ref keep cancel, worldCopylineIO w out ref keep cancel,
          worldCopylineBufferBuffer w out ref keep cancel],
        worldResult action heap = .ok out ∧
        w.outputBytes (worldState action heap) out =
          w.outputBytes heap out ++ lineSpec (available io) keep ∧
        available (worldAfter w action heap ref) = afterSpec (available io) 0x0a ∧
        (worldValid w heap out → ReasonableWorldAt w heap out →
          (worldSnapshot w heap out).writable = true →
          worldAfter w action heap out =
            worldAfter w (worldWriteBytes w out (lineSpec (available io) keep)) heap out)) ∧
      (∀ stream, w.streamBytes heap stream = available io → worldValid w heap out →
        ReasonableWorldAt w heap out → (worldSnapshot w heap out).writable = true →
        let output := worldCopylineBuffer w out stream keep cancel
        let write := worldWriteBytes w out (lineSpec (available io) keep)
        (worldResult output heap).map (fun ref => worldSnapshot w (worldState output heap) ref) =
          (worldResult write heap).map (fun _ => worldAfter w write heap out))

theorem CopylineMethodsReasonable_weaken : CopylineMethods → CopylineMethodsReasonable := by
  intro h w heap ref out hv _
  dsimp only
  intro hr keep cancel
  refine ⟨?_, ?_⟩
  · intro action ha
    obtain ⟨ho, hb, hi, hw⟩ := (h w heap ref out hv hr keep cancel).1 action ha
    exact ⟨ho, hb, hi, fun hvo _ hwo => hw hvo hwo⟩
  · intro stream hs hvo _ hwo
    exact (h w heap ref out hv hr keep cancel).2 stream hs hvo hwo

def MaxsizeCapsWritesReasonable : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref → ReasonableWorldAt w heap ref →
    (worldSnapshot w heap ref).writable = true → ∀ pointer count cancel,
    ReasonablePointerCount pointer count → w.validPointer heap pointer count →
      let roomAction := source_ensureroom (worldAccess w) w.storage ref count
      let room := worldAfter w roomAction heap ref
      let start := if room.append then room.size else room.ptr - i 1
      ∃ written, worldResult roomAction heap = .ok ref ∧ stateInvariant room ∧
        worldResult (worldWrite w ref pointer count cancel) heap = .ok written ∧
        written.val ≤ count.val ∧
        written.val ≤ max 0 (room.maxsize.val - (start - getOffset room).val)

theorem MaxsizeCapsWritesReasonable_weaken :
    MaxsizeCapsWrites → MaxsizeCapsWritesReasonable :=
  fun h w heap ref hv _ hw pointer count cancel _ hp =>
    h w heap ref hv hw pointer count cancel hp


def InvariantHoldsReasonable : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref → ReasonableWorldAt w heap ref →
    let io := worldSnapshot w heap ref
    positionWithin io ∧ 0 ≤ (source_bytesavailable io).val ∧
    (source_eof io = true ↔ (source_bytesavailable io).val = 0) ∧
    (io.seekable = true →
      (source_position io).val + (source_bytesavailable io).val = (source_filesize io).val) ∧
    (∀ pointer count cancel, ReasonablePointerCount pointer count →
      w.validPointer heap pointer count →
      (∀ written, worldResult (worldWrite w ref pointer count cancel) heap = .ok written →
        stateInvariant (worldAfter w (worldWrite w ref pointer count cancel) heap ref)) ∧
      (∀ returned, worldResult (source_ensureroom (worldAccess w) w.storage ref count) heap =
          .ok returned →
        stateInvariant
          (worldAfter w (source_ensureroom (worldAccess w) w.storage ref count) heap ref))) ∧
    (∀ byte, worldResult (worldReadByte w ref) heap = .ok byte →
      stateInvariant (worldAfter w (worldReadByte w ref) heap ref)) ∧
    (∀ n : Int, ReasonableInt n →
      (worldResult (source_seek (worldAccess w) ref (clampToI n)) heap = .ok ref →
        stateInvariant (worldAfter w (source_seek (worldAccess w) ref (clampToI n)) heap ref)) ∧
      (worldResult (source_skip (worldAccess w) (source_seek (worldAccess w)) ref
          (clampToI n)) heap = .ok ref →
        stateInvariant (worldAfter w
          (source_skip (worldAccess w) (source_seek (worldAccess w)) ref
            (clampToI n)) heap ref))) ∧
    (resultOf source_closewrite io = .ok () → stateInvariant (stateOf source_closewrite io)) ∧
    (∀ n returned, ReasonableInt n →
      worldResult (worldTruncate w ref n) heap = .ok returned →
      stateInvariant (worldAfter w (worldTruncate w ref n) heap ref)) ∧
    (∀ deleted, worldResult (source_compact (worldAccess w) w.storage ref) heap = .ok deleted →
      stateInvariant (worldAfter w (source_compact (worldAccess w) w.storage ref) heap ref)) ∧
    (∀ taken, worldResult (worldTakeGeneric w ref) heap = .ok taken →
      stateInvariant (worldAfter w (worldTakeGeneric w ref) heap ref)) ∧
    (∀ taken, worldResult (worldTake w ref) heap = .ok taken →
      stateInvariant (worldAfter w (worldTake w ref) heap ref)) ∧
    (worldResult (source_close (worldAccess w) w.storage ref) heap = .ok () →
      stateInvariant (worldAfter w (source_close (worldAccess w) w.storage ref) heap ref))

theorem InvariantHoldsReasonable_weaken : InvariantHolds → InvariantHoldsReasonable := by
  intro h w heap ref hv _
  obtain ⟨hp, hb, he, hf, hw, hr, hs, hcw, ht, hcompact, htgeneric, htake, hc⟩ :=
    h w heap ref hv
  refine ⟨hp, hb, he, hf, ?_, hr, ?_, hcw, ?_, hcompact, htgeneric, htake, hc⟩
  · intro pointer count cancel _ hp'
    exact hw pointer count cancel hp'
  · intro n _
    exact hs n
  · intro n returned _
    exact ht n returned

def SeekSpecReasonable : Prop :=
  ∀ io, DocumentedInvariant7 io → ReasonableBufferState io → ∀ n : Int,
    ReasonableInt n →
    (io.seekable = true ∨ (ismarked io = true ∧ clampToI n = io.mark) →
      resultOf (source_seek_integer (source_seek bufferAccess) intClampgt intClamplt
        intClampConvert () n) io = .ok () ∧
      (source_position (stateOf (source_seek bufferAccess () (clampToI n)) io)).val =
        ((clampI (clampToI ((clampToI n).val + io.offset.val + 1))
          (getOffset io + i 1) (io.size + i 1)) - io.offset - i 1).val) ∧
    (io.seekable = true → io.size.val < 2 ^ 63 - 1 →
      (source_position (stateOf (source_seek bufferAccess () (clampToI n)) io)).val =
        max 0 (min n (source_filesize io).val)) ∧
    (io.seekable = false →
      (resultOf (source_seek bufferAccess () (clampToI n)) io =
        if ismarked io then
          if clampToI n = io.mark then .ok ()
          else .error (.jl (.argumentError "seek failed, IOBuffer is not seekable and n != mark"))
        else .error (.jl (.argumentError "seek failed, IOBuffer is not seekable and is not marked"))) ∧
      (io.size.val < 2 ^ 63 - 1 → ismarked io = true → clampToI n = io.mark →
        (source_position (stateOf (source_seek bufferAccess () (clampToI n)) io)).val = io.mark.val))

theorem SeekSpecReasonable_weaken : SeekSpec → SeekSpecReasonable :=
  fun h io hi _ n _ => h io hi n

def SkipSpecReasonable : Prop :=
  ∀ io, DocumentedInvariant7 io → ReasonableBufferState io → ∀ n : Int,
    ReasonableInt n →
    (0 ≤ n → resultOf (source_skip_integer (source_skip bufferAccess (source_seek bufferAccess))
        intClampgt intClamplt intClampConvert () n) io = .ok () ∧
      (source_position
        (stateOf (source_skip bufferAccess (source_seek bufferAccess) () (clampToI n)) io)).val =
        ((io.ptr + imin (clampToI n) (io.size + i 1 - io.ptr)) - io.offset - i 1).val) ∧
    (0 ≤ n → io.size.val < 2 ^ 63 - 1 →
      io.size.val - io.offset.val ≤ 2 ^ 63 - 1 →
      (source_position
        (stateOf (source_skip bufferAccess (source_seek bufferAccess) () (clampToI n)) io)).val =
        (source_position io).val + min n (source_bytesavailable io).val) ∧
    (n < 0 →
      let target := clampToI ((source_position io).val + (clampToI n).val)
      (io.seekable = true ∨ (ismarked io = true ∧ target = io.mark) →
        resultOf (source_skip bufferAccess (source_seek bufferAccess) () (clampToI n)) io = .ok () ∧
        (source_position
          (stateOf (source_skip bufferAccess (source_seek bufferAccess) () (clampToI n)) io)).val =
          ((clampI (clampToI (target.val + io.offset.val + 1))
            (getOffset io + i 1) (io.size + i 1)) - io.offset - i 1).val)) ∧
    (n < 0 → io.seekable = true → io.size.val < 2 ^ 63 - 1 →
      (source_position
        (stateOf (source_skip bufferAccess (source_seek bufferAccess) () (clampToI n)) io)).val =
        max 0 ((source_position io).val + n)) ∧
    (n < 0 → io.seekable = false →
      let target := clampToI ((source_position io).val + (clampToI n).val)
      resultOf (source_skip bufferAccess (source_seek bufferAccess) () (clampToI n)) io =
        if ismarked io then
          if target = io.mark then .ok ()
          else .error (.jl (.argumentError "seek failed, IOBuffer is not seekable and n != mark"))
        else .error (.jl (.argumentError "seek failed, IOBuffer is not seekable and is not marked")))

theorem SkipSpecReasonable_weaken : SkipSpec → SkipSpecReasonable :=
  fun h io hi _ n _ => h io hi n

def SeekMethodsCorrectReasonable : Prop :=
  SeekSpecReasonable ∧ SkipSpecReasonable ∧
    (∀ io, stateInvariant io → ReasonableBufferState io → ∀ n : I,
      ReasonableJInt n →
      source_translate_seek_position (bufferFields io) n =
        .ok (clampToI (n.val + io.offset.val + 1))) ∧
    (∀ io, stateInvariant io → ReasonableBufferState io →
      (source_position (stateOf (source_seekend bufferAccess ()) io)).val =
        (source_filesize io).val)

theorem SeekMethodsCorrectReasonable_weaken :
    SeekMethodsCorrect → SeekMethodsCorrectReasonable := by
  intro h
  exact ⟨SeekSpecReasonable_weaken h.1, SkipSpecReasonable_weaken h.2.1,
    fun io hi _ n _ => h.2.2.1 io hi n, fun io hi _ => h.2.2.2 io hi⟩

def PositionBoundsAfterOperationsReasonable : Prop :=
  SeekSpecReasonable ∧ SkipSpecReasonable ∧ TruncateSpecReasonable ∧
  ∀ w : BufferWorld, ∀ (markMethod resetMethod : w.Ref → WorldM w I),
    (∀ heap ref, worldValid w heap ref →
      worldResult (markMethod ref) heap = .ok (source_position (worldSnapshot w heap ref)) ∧
      (worldAfter w (markMethod ref) heap ref).mark =
        source_position (worldSnapshot w heap ref)) →
    (∀ heap ref, worldValid w heap ref → ismarked (worldSnapshot w heap ref) = true →
      worldResult (resetMethod ref) heap = .ok (worldSnapshot w heap ref).mark ∧
      source_position (worldAfter w (resetMethod ref) heap ref) =
        (worldSnapshot w heap ref).mark) →
    (∀ heap ref, worldValid w heap ref → ismarked (worldSnapshot w heap ref) = false →
      worldResult (resetMethod ref) heap =
        .error (.jl (.argumentError "IOBuffer not marked"))) →
    ∀ heap ref, worldValid w heap ref → ReasonableWorldAt w heap ref → ∀ n : Int,
      ReasonableInt n →
      let io := worldSnapshot w heap ref
      (ismarked io = false → worldResult (resetMethod ref) heap =
        .error (.jl (.argumentError "IOBuffer not marked"))) ∧
      (worldResult (source_seek (worldAccess w) ref (clampToI n)) heap = .ok ref →
        positionWithin (worldAfter w (source_seek (worldAccess w) ref (clampToI n)) heap ref)) ∧
      (worldResult (source_skip (worldAccess w) (source_seek (worldAccess w)) ref
          (clampToI n)) heap = .ok ref →
        positionWithin (worldAfter w
          (source_skip (worldAccess w) (source_seek (worldAccess w)) ref
            (clampToI n)) heap ref)) ∧
      (worldResult (markMethod ref) heap = .ok (source_position io) →
        positionWithin (worldAfter w (markMethod ref) heap ref)) ∧
      (worldResult (worldTruncate w ref n) heap = .ok ref →
        positionWithin (worldAfter w (worldTruncate w ref n) heap ref)) ∧
      (worldResult (resetMethod ref) heap = .ok io.mark →
        positionWithin (worldAfter w (resetMethod ref) heap ref))

theorem PositionBoundsAfterOperationsReasonable_weaken :
    PositionBoundsAfterOperations → PositionBoundsAfterOperationsReasonable := by
  intro h
  refine ⟨SeekSpecReasonable_weaken h.1, SkipSpecReasonable_weaken h.2.1,
    TruncateSpecReasonable_weaken h.2.2.1, ?_⟩
  intro w markMethod resetMethod hm hr he heap ref hv _ n _
  exact h.2.2.2 w markMethod resetMethod hm hr he heap ref hv n

theorem newGenericFields_proven : NewGenericFields := by
  intro T data dataBytes isMemory readable writable seekable append maxsize hlen
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem resultAndStateDetermineRun {α : Type} (m : M α) (io : BufferState) (value : α)
    (next : BufferState) (hresult : resultOf m io = .ok value)
    (hstate : stateOf m io = next) : m.run io = .ok value next := by
  cases hrun : m.run io with
  | ok actual state =>
      have hactual : actual = value := by simpa [resultOf, hrun] using hresult
      have hnext : state = next := by simpa [stateOf, hrun] using hstate
      simp [hrun, hactual, hnext]
  | error error state =>
      simp [resultOf, hrun] at hresult

theorem sourcePositionAfterPtrAdd (io : BufferState) (n : I) :
    source_position { io with ptr := io.ptr + n } = source_position io + n := by
  apply Subtype.ext
  change
    wrapInt .i64 (wrapInt .i64 (wrapInt .i64 (io.ptr.val + n.val) - io.offset.val) - 1) =
      wrapInt .i64 (wrapInt .i64 (wrapInt .i64 (io.ptr.val - io.offset.val) - 1) + n.val)
  simp only [JuliaLean.Proofs.base.int.wrapInt_sub_left,
    JuliaLean.Proofs.base.int.wrapInt_add_left]
  congr 1
  omega


theorem toIOfRange (x : Int) (h0 : -2 ^ 63 ≤ x) (h1 : x < 2 ^ 63) : ∃ v, toI x = .ok v := by
  have hr : IntTy.i64.min ≤ x ∧ x ≤ IntTy.i64.max := by
    simp only [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]
    simp
    omega
  exact ⟨⟨x, hr⟩, by simp [toI, JInt.convert, hr]⟩

theorem toUOfRange (x : Int) (h0 : 0 ≤ x) (h1 : x < 2 ^ 64) : ∃ v, toU x = .ok v := by
  have hr : IntTy.u64.min ≤ x ∧ x ≤ IntTy.u64.max := by
    simp only [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]
    simp
    omega
  exact ⟨⟨x, hr⟩, by simp [toU, JInt.convert, hr]⟩

theorem resultStateOfRunError {α : Type} (m : M α) (io : BufferState) (e : IOErr)
    (h : m.run io = .error e io) : resultOf m io = .error e ∧ stateOf m io = io := by
  simp [resultOf, stateOf, h]

theorem stringVectorOfRange (n : Int) (h0 : 0 ≤ n) (h1 : n < 2 ^ 63) :
    stringVectorBytes n = .ok (List.replicate n.toNat 0) := by
  have hr : IntTy.u64.min ≤ n ∧ n ≤ IntTy.u64.max := by
    simp only [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; simp; omega
  have hv : toU n = .ok ⟨n, hr⟩ := by simp [toU, JInt.convert, hr]
  have hneg : ¬(n < 0) := by omega
  have hhi : ¬(n > 2 ^ 64 - 1) := by omega
  simp [stringVectorBytes, source_StringVector, source_StringMemory, stringN,
    unsafeWrapMemory, unsafeWrapModel, wrapArrayModel, JuliaLean.base.array.wrapMemory,
    hv, stringNModel, hneg, hhi, Bind.bind, Except.bind]

/-! ## Registry entries -/

/-! Nothing to promise:
`GenericIOBuffer@134` forwards the same arguments to `GenericIOBuffer{T}@110`.
`readavailable@980` forwards to `read@977`; its documented byte behavior is stated by
`ReadAvailableAndPeekCounts`.
`copyline@1079` and `copyline@1080` forward unchanged to `_copyline@1057`; their
documented byte behavior is stated by `CopylineMethods`.
-/

def counterexampleByte (byte : UInt8) : Byte :=
  JuliaLean.base.int.lit .u8 byte.toNat

def counterexampleUInt8 (byte : Byte) : UInt8 :=
  UInt8.ofNat byte.val.toNat


def counterexampleWorld : BufferWorld where
  Heap := (BufferState × BufferState) × List UInt8
  Ref := Bool
  Data := List UInt8
  NewData := List UInt8
  Vector := List UInt8
  View := List UInt8
  StringRef := List UInt8
  Stream := List UInt8
  VectorRef := List UInt8
  Cancel := Unit
  fields := fun heap ref => bufferFields (if ref then heap.1.2 else heap.1.1)
  setFields := fun heap ref fields =>
    if ref then
      ((heap.1.1, updateBufferFields heap.1.2 fields), heap.2)
    else
      ((updateBufferFields heap.1.1 fields, heap.1.2), heap.2)
  newFields := fun fields => fun heap =>
    .ok true ((heap.1.1, updateBufferFields heap.1.2 fields), heap.2)
  memoryType := fun heap ref => (if ref then heap.1.2 else heap.1.1).isMemory
  bytes := fun _ data => data
  vectorStringOps := {
    length := fun vector => pure (i vector.length)
    reference := fun vector => pure vector
    ptrOrOffset := fun _ => pure (u 0)
    memory := fun reference => pure reference
    memoryPointer := fun _ => pure (u 0)
    memoryToString := fun memory count => pure (memory.take count.val.toNat)
    pointerToString := fun reference count => pure (reference.take count.val.toNat)
    emptyString := pure []
    emptyMemory := pure []
    memoryref := fun memory => pure memory
    setSize := fun _ _ => pure ()
    setReference := fun _ _ => pure ()
  }
  emptyMemory := pure []
  memoryref := fun memory first => pure (memory.drop (first.val.toNat - 1))
  wrapCheck := fun memory dimensions => pure (memory.take (dimensions.getD 0 (i 0)).val.toNat)
  newArray := fun memory _ => pure memory
  allocateString := fun count => pure (List.replicate count.val.toNat 0)
  stringToMemory := fun memory => pure memory
  memoryLength := fun memory => i memory.length
  memoryrefBase := fun memory => pure memory
  vectorType := fun _ _ => true
  dataReference := fun data => pure data
  referenceMemory := fun reference => pure reference
  memoryOffset := fun _ => pure (i 0)
  dataLength := fun data => pure (i data.length)
  firstIndex := fun _ => pure (i 1)
  sizehint := fun _ _ => pure ()
  vectorBytes := fun _ vector => vector
  vectorFromBytes := fun bytes => pure bytes
  stringBytes := fun _ string => string
  outputBytes := fun heap ref => if ref then heap.1.2.data else []
  streamBytes := fun _ stream => stream
  storage := {
    Length := I
    LastIndex := I
    IndexDifference := I
    SpaceOther := Unit
    ShiftedLength := Unit
    AddedLength := Unit
    DesiredOther := Unit
    Bound := I
    length := fun data => pure (i data.length)
    lastIndex := fun data => pure (i data.length)
    subtractIndex := fun last start => pure (last - start)
    minimumSpace := fun difference capacity => pure (.inl (imin difference capacity))
    spaceLess := fun existing requested => pure (match existing with
      | .inl available => decide (available.val < requested.val)
      | .inr _ => false)
    shiftLength := fun _ => pure ()
    reclaimEnough := fun _ _ => pure false
    addLength := fun _ _ => pure ()
    subtractAvailable := fun _ _ => pure (.inl (i 0))
    desiredGreater := fun desired limit => pure (match desired with
      | .inl value => decide (limit.val < value.val)
      | .inr _ => false)
    lengthLess := fun length limit => pure (decide (length.val < limit.val))
    lengthToInt := fun length => pure length
    minimumLength := fun length limit => pure (imin length limit)
    boundToInt := fun bound => pure bound
    applicableResize := fun _ _ => pure false
    resize := fun _ _ => pure ()
    similar := fun _ count => pure (List.replicate count.val.toNat 0)
    convertData := fun data => pure data
    copyIntoNew := fun _ _ _ _ _ => pure ()
    copyWithin := fun _ _ _ _ _ => pure ()
    spanLength := fun first last => pure (rangeLength first last)
    fillNew := fun _ _ => pure ()
    fillView := fun _ _ _ _ => pure ()
  }
  copyVector := fun _ _ memory first count =>
    pure (slice memory first.val (first + count - i 1).val)
  readInto := fun _ vector => pure vector
  vectorLength := fun vector => pure (i vector.length)
  vectorResize := fun _ _ => pure ()
  vectorBounds := fun _ _ => pure ()
  vectorPointer := fun _ => pure ⟨JuliaLean.base.pointer.u64 0⟩
  pointerBytes := fun heap pointer count =>
    (heap.2.drop pointer.address.val.toNat).take count
  validPointer := fun heap pointer count =>
    pointer.address.val.toNat + count.val.toNat ≤ heap.2.length
  getIndex := fun data index =>
    pure (counterexampleByte (data.getD (index.val.toNat - 1) 0))
  getIndexU := fun data index =>
    pure (counterexampleByte (data.getD (index.val.toNat - 1) 0))
  setIndex := fun _ _ _ => pure ()
  setIndexU := fun _ _ _ => pure ()
  dense := fun _ _ => false
  pointer := fun _ _ => pure ⟨JuliaLean.base.pointer.u64 0⟩
  load := fun pointer index => do
    let heap ← get
    pure (counterexampleByte
      ((heap.2.drop pointer.address.val.toNat).getD (index.val.toNat - 1) 0))
  store := fun _ _ _ => pure ()
  copyPointer := fun destination _ _ => pure destination
  precheck := fun _ => pure ()
  defaultCancel := ()
  isDefault := fun _ => pure true
  isDefaultPure := fun _ => true
  checkCancel := fun cancel => pure cancel
  view := fun data first last => pure (slice data first.val last.val)
  viewBytes := fun _ view => view
  findFirst := fun byte view => pure
    (if byte = JuliaLean.base.int.lit .u8 10 ∧
        view = [0x61, 0x62, 0x0a, 0x63, 0x64] then
      some (i 3)
    else (view.idxOf? (counterexampleUInt8 byte)).map fun index => i (Int.ofNat (index + 1)))
  viewLength := fun view => pure (i view.length)
  viewIndex := fun view index =>
    pure (counterexampleByte (view.getD (index.val.toNat - 1) 0))
  writeView := fun _ _ => pure ()
  writeViewToken := fun _ _ _ => pure ()
  identical := fun left right => pure (left == right)
  copyStream := fun _ _ _ _ => pure ()
  copyStreamToken := fun _ _ _ _ _ => pure ()
  vectorLast := fun vector =>
    pure (counterexampleByte (vector.getD (vector.length - 1) 0))
  vectorPop := fun _ => pure ()
  writeVector := fun _ _ _ => pure ()
  spanLength := fun first last => pure (rangeLength first last)
  spanEmpty := fun first last => pure (decide (last.val < first.val))
  emptyString := pure []
  memoryToString := fun memory count => pure (memory.take count.val.toNat)
  copyMemory := fun _ _ _ _ _ => pure ()
  takeMemory := fun memory => pure memory
  member := fun byte view => pure (view.contains (counterexampleUInt8 byte))
  lock := fun _ => pure ()
  unlock := fun _ => pure ()
  print := fun _ _ => pure ()
  printed := fun _ _ => []

instance : DecidableEq counterexampleWorld.Vector := by
  change DecidableEq (List UInt8)
  infer_instance

instance : DecidableEq counterexampleWorld.StringRef := by
  change DecidableEq (List UInt8)
  infer_instance

instance : DecidableEq counterexampleWorld.Ref := by
  change DecidableEq Bool
  infer_instance

set_option maxRecDepth 10000 in
theorem takeReadOnly_refuted : ¬ TakeReadOnly := by
  intro h
  let io : BufferState :=
    { data := [0x41, 0x42, 0x43], isMemory := true, reinit := false, readable := true,
      writable := false, seekable := false, append := true, size := i 3,
      maxsize := i 10, ptr := i 1, offset := i 0, mark := i (-1) }
  let heap : ((BufferState × BufferState) × List UInt8) := ((io, defaultBufferState), [])
  have hinv : worldValid counterexampleWorld heap false := by
    change stateInvariant io
    unfold stateInvariant
    decide
  have htake := h counterexampleWorld heap false hinv rfl rfl rfl
  rcases htake with ⟨vector, htake, _⟩
  have hfail : worldResult (worldTake counterexampleWorld false) heap =
      .error (.errorException "Unreachable IOBuffer state") := by
    decide
  rw [hfail] at htake
  cases htake

set_option maxRecDepth 10000 in
theorem takeResets_refuted : ¬ TakeResets := by
  intro h
  let io : BufferState :=
    { data := [0x41, 0x42, 0x43], isMemory := true, reinit := false, readable := true,
      writable := false, seekable := true, append := false, size := i 3,
      maxsize := i 3, ptr := i 2, offset := i 0, mark := i (-1) }
  let heap : ((BufferState × BufferState) × List UInt8) := ((io, defaultBufferState), [])
  have hinv : worldValid counterexampleWorld heap false := by
    change stateInvariant io
    unfold stateInvariant
    decide
  have htake :
      ∃ vector, worldResult (worldTake counterexampleWorld false) heap = .ok vector := by
    refine ⟨[0x41, 0x42, 0x43], ?_⟩
    decide
  have hreset := h counterexampleWorld heap false hinv rfl rfl htake
  have hposition :
      source_position (worldAfter counterexampleWorld (worldTake counterexampleWorld false)
        heap false) = i 1 := by
    decide
  rw [hposition] at hreset
  have hone : i 1 ≠ i 0 := by decide
  exact hone hreset

namespace JuliaLean.Derived.Topic3.Group5
open JuliaLean JuliaLean.base.iobuffer JuliaLean.Proofs.base.iobuffer

/-- An unreadable byte reader stops before the supplied indexing operation. -/
theorem iobufferWorldReadByteNotReadable (w : BufferWorld) (heap : w.Heap) (ref : w.Ref)
    (hr : (w.fields heap ref).readable = false) :
    (worldReadByte w ref).run heap =
      .error (.jl (.argumentError "read failed, IOBuffer is not readable")) heap := by
  dsimp [worldReadByte, source_read_uint8, worldAccess, EStateM.run]
  simp only [hr, Bool.not_false, ite_true]
  rfl

/-- The byte peek rejects unreadable buffers without changing their state. -/
theorem iobufferPeekNotReadable (io : BufferState) (hr : io.readable = false) :
    source_peek_uint8.run io =
      .error (.jl (.argumentError "read failed, IOBuffer is not readable")) io := by
  dsimp [source_peek_uint8, EStateM.run]
  simp only [hr, Bool.not_false, ite_true]
  rfl

/-- iocov-iobuffer-not-readable: reads and peeks propagate the same documented error. -/
theorem IocovIobufferNotReadable_proven :
    JuliaLean.Proofs.base.iobuffer.ThrowNotReadable := by
  refine ⟨fun _ => rfl, ?_⟩
  intro w heap ref _ hr
  have hw := iobufferWorldReadByteNotReadable w heap ref hr
  have hp := iobufferPeekNotReadable (worldSnapshot w heap ref) hr
  constructor
  · simp only [worldResult, hw]
  · simp only [resultOf, hp]

/-- State reached by reading one byte from a two-byte PipeBuffer. -/
def iobufferSeekendPipe : BufferState :=
  { data := [0x41, 0x42], isMemory := true, reinit := false,
    readable := true, writable := true, seekable := false, append := true,
    size := i 2, maxsize := i 2, ptr := i 2, offset := i 0, mark := i (-1) }

theorem iobufferSeekendPipeInvariant : stateInvariant iobufferSeekendPipe := by
  unfold stateInvariant
  decide

theorem iobufferSeekendPipePosition :
    (source_position (stateOf (source_seekend bufferAccess ()) iobufferSeekendPipe)).val = 2 := by
  decide

theorem iobufferSeekendPipeFilesize : (source_filesize iobufferSeekendPipe).val = 1 := by
  decide

/-- iocov-iobuffer-seek-methods: seekend uses the absolute end, while a pipe's filesize is unread bytes. -/
theorem IocovIobufferSeekMethods_refuted :
    ¬ JuliaLean.Proofs.base.iobuffer.SeekMethodsCorrect := by
  intro h
  have he := h.2.2.2 iobufferSeekendPipe iobufferSeekendPipeInvariant
  rw [iobufferSeekendPipePosition, iobufferSeekendPipeFilesize] at he
  omega


/-! Diagnostics for missing reachability clauses; these are not public Julia refutations. -/

/-- A field-invariant witness, excluded by the public seekable-buffer construction discipline. -/
def iobufferNegativeSeekableOffset : BufferState :=
  { data := [], isMemory := true, reinit := false, readable := true, writable := true,
    seekable := true, append := false, size := i 0, maxsize := imaxval,
    ptr := i 1, offset := i (-1), mark := i (-1) }

theorem iobufferNegativeSeekableOffsetInvariant :
    stateInvariant iobufferNegativeSeekableOffset := by
  unfold stateInvariant
  decide

/-- The field invariant alone does not guarantee clamping to position zero. -/
theorem iobufferNegativeOffsetSeekPosition :
    (source_position (stateOf (source_seek bufferAccess () (clampToI 0))
      iobufferNegativeSeekableOffset)).val = 1 := by
  decide

theorem iobufferNegativeOffsetSeekExpected :
    max 0 (min (0 : Int) (source_filesize iobufferNegativeSeekableOffset).val) = 0 := by
  decide

/-- The same unreachable state obstructs the negative-skip clause. -/
theorem iobufferNegativeOffsetSkipPosition :
    (source_position (stateOf (source_skip bufferAccess (source_seek bufferAccess) ()
      (clampToI (-1))) iobufferNegativeSeekableOffset)).val = 1 := by
  decide

theorem iobufferNegativeOffsetSkipExpected :
    max 0 ((source_position iobufferNegativeSeekableOffset).val + (-1)) = 0 := by
  decide

/-- This mark is already in the discarded prefix, which public pipe operations do not allow. -/
def iobufferStalePipeMark : BufferState :=
  { data := [], isMemory := true, reinit := false, readable := true, writable := true,
    seekable := false, append := true, size := i 0, maxsize := imaxval,
    ptr := i 1, offset := i (-1), mark := i 0 }

theorem iobufferStalePipeMarkInvariant : stateInvariant iobufferStalePipeMark := by
  unfold stateInvariant
  decide

theorem iobufferStalePipeMarkPosition :
    (source_position (stateOf (source_seek bufferAccess () (clampToI 0))
      iobufferStalePipeMark)).val = 1 ∧ iobufferStalePipeMark.mark.val = 0 := by
  decide


/-! General source-operation lemmas and corrected consequences of DocumentedInvariant7. -/

open JuliaLean.Proofs.base.int

theorem iobufferI64Bounds (x : I) : -2 ^ 63 ≤ x.val ∧ x.val ≤ 2 ^ 63 - 1 := by
  have h := x.property
  simpa [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] using h

theorem iobufferClampBits {t : IntTy} (n : JInt t) :
    clampBits n = .ok (clampToI n.val) := by
  unfold clampBits clampInteger JuliaLean.base.intfuncs.clamp_Type
  simp only [lt_eq, decide_eq_true_eq]
  have hlo : (JInt.typemin .i64).val = -2 ^ 63 := rfl
  have hhi : (JInt.typemax .i64).val = 2 ^ 63 - 1 := rfl
  rw [hlo, hhi]
  by_cases hh : 2 ^ 63 - 1 < n.val
  · simp only [hh, ite_true, clampToI]
    rfl
  · by_cases hl : n.val < -2 ^ 63
    · simp only [hh, hl, ite_false, ite_true, clampToI]
      rfl
    · have hb : IntTy.i64.min ≤ n.val ∧ n.val ≤ IntTy.i64.max := by
        change -2 ^ 63 ≤ n.val ∧ n.val ≤ 2 ^ 63 - 1
        omega
      simp only [hh, hl, ite_false, clampToI, JuliaLean.base.int.convert,
        JInt.convert, dite_eq_left hb, Except.mapError]
      congr 1
      apply Subtype.ext
      exact (wrapInt_of_inRange .i64 n.val hb).symm

theorem iobufferWidenI128Value (n : I) :
    (JuliaLean.base.int.widenTo .i128 n).val = n.val := by
  rw [widenTo_val]
  apply wrapInt_of_inRange
  have hn := iobufferI64Bounds n
  change -(2 : Int) ^ 127 ≤ n.val ∧ n.val ≤ 2 ^ 127 - 1
  omega

theorem iobufferTranslateSeekPosition {D : Type} (io : Fields D) (n : I) :
    source_translate_seek_position io n = .ok (clampToI (n.val + io.offset.val + 1)) := by
  unfold source_translate_seek_position
  rw [iobufferClampBits]
  apply congrArg (fun z => Except.ok (clampToI z))
  simp only [JuliaLean.base.int.add, add_int_val, iobufferWidenI128Value]
  have hn := iobufferI64Bounds n
  have ho := iobufferI64Bounds io.offset
  change wrapInt .i128 (wrapInt .i128 (n.val + io.offset.val) + 1) =
    n.val + io.offset.val + 1
  simp [wrapInt, IntTy.signed, IntTy.bits]
  omega

theorem iobufferCoreAdd (x y : I) : JuliaLean.base.int.add x y = x + y := by
  apply Subtype.ext
  exact add_int_val x y

theorem iobufferCoreSub (x y : I) : JuliaLean.base.int.sub x y = x - y := by
  apply Subtype.ext
  exact sub_int_val x y

theorem iobufferCoreMax (x y : I) : JuliaLean.base.int.jmax x y = imax x y := by
  apply Subtype.ext
  rw [jmax_val]
  unfold imax
  split <;> omega

theorem iobufferCoreMin (x y : I) : JuliaLean.base.int.jmin x y = imin x y := by
  apply Subtype.ext
  rw [jmin_val]
  unfold imin
  split <;> omega

theorem iobufferConvertI64 (x : I) : JuliaLean.base.int.convert .i64 x = .ok x := by
  unfold JuliaLean.base.int.convert JInt.convert
  rw [dite_eq_left x.property]

theorem iobufferCoreClamp (x lo hi : I) :
    JuliaLean.base.intfuncs.clamp (fun x hi => JuliaLean.base.int.lt hi x)
      JuliaLean.base.int.lt (JuliaLean.base.int.convert .i64)
      (JuliaLean.base.int.convert .i64) (JuliaLean.base.int.convert .i64) x lo hi =
      .ok (clampI x lo hi) := by
  simp only [JuliaLean.base.intfuncs.clamp, lt_eq, iobufferConvertI64,
    decide_eq_true_eq, clampI]
  split
  · rfl
  · split <;> rfl

theorem iobufferValueEq (x y : I) : (x.val = y.val) ↔ x = y :=
  ⟨Subtype.ext, congrArg Subtype.val⟩

theorem iobufferSourceSeekEq (n : I) : source_seek bufferAccess () n = seek n := by
  funext io
  dsimp [source_seek, seek, bufferAccess]
  simp only [bufferFields, fieldsIsmarked, fieldsOffset, iobufferCoreMax,
    iobufferCoreAdd, eq_int_eq, iobufferTranslateSeekPosition,
    iobufferCoreClamp, ismarked, not_decide_eq_true, iobufferValueEq]
  dsimp [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.instMonadStateOf, EStateM.get,
    pure, EStateM.pure]
  cases hs : io.seekable <;> by_cases hm : 0 ≤ io.mark.val <;>
    by_cases hn : n = io.mark <;>
    (try simp only [hm, hn, Bool.not_false, Bool.not_true, ite_true, ite_false,
      not_true_eq_false, not_false_eq_true]) <;> rfl

theorem iobufferIntClamp (n : Int) :
    clampInteger intClampgt intClamplt intClampConvert n = .ok (clampToI n) := by
  unfold clampInteger JuliaLean.base.intfuncs.clamp_Type intClampgt intClamplt
  simp only [decide_eq_true_eq]
  have hlo : (JInt.typemin .i64).val = -2 ^ 63 := rfl
  have hhi : (JInt.typemax .i64).val = 2 ^ 63 - 1 := rfl
  rw [hlo, hhi]
  by_cases hh : 2 ^ 63 - 1 < n
  · simp only [hh, ite_true, clampToI]
    rfl
  · by_cases hl : n < -2 ^ 63
    · simp only [hh, hl, ite_false, ite_true, clampToI]
      rfl
    · have hb : IntTy.i64.min ≤ n ∧ n ≤ IntTy.i64.max := by
        change -2 ^ 63 ≤ n ∧ n ≤ 2 ^ 63 - 1
        omega
      simp only [hh, hl, ite_false, clampToI, intClampConvert,
        JInt.convert, dite_eq_left hb, Except.mapError]
      congr 1
      apply Subtype.ext
      exact (wrapInt_of_inRange .i64 n hb).symm

theorem iobufferSourceSeekIntegerEq (n : Int) :
    source_seek_integer (source_seek bufferAccess) intClampgt intClamplt
      intClampConvert () n = source_seek bufferAccess () (clampToI n) := by
  unfold source_seek_integer
  rw [iobufferIntClamp]
  rfl

theorem iobufferIValue (x : Int) (hlo : -2 ^ 63 ≤ x) (hhi : x ≤ 2 ^ 63 - 1) :
    (i x).val = x := by
  change wrapInt .i64 x = x
  apply wrapInt_of_inRange
  change -2 ^ 63 ≤ x ∧ x ≤ 2 ^ 63 - 1
  exact ⟨hlo, hhi⟩

theorem iobufferClampToIValue (x : Int) :
    (clampToI x).val = max (-2 ^ 63) (min x (2 ^ 63 - 1)) := by
  unfold clampToI imaxval
  split
  · rw [iobufferIValue _ (by decide) (by decide)]
    omega
  · split
    · rw [iobufferIValue _ (by decide) (by decide)]
      omega
    · rw [iobufferIValue _ (by omega) (by omega)]
      omega

theorem iobufferClampIValue (x lo hi : I) (h : lo.val ≤ hi.val) :
    (clampI x lo hi).val = max lo.val (min x.val hi.val) := by
  unfold clampI
  split
  · omega
  · split <;> omega

theorem iobufferAddOneValue (x : I) (hx : x.val < 2 ^ 63 - 1) :
    (x + i 1).val = x.val + 1 := by
  change wrapInt .i64 (x.val + 1) = x.val + 1
  apply wrapInt_of_inRange
  have hb := iobufferI64Bounds x
  change -2 ^ 63 ≤ x.val + 1 ∧ x.val + 1 ≤ 2 ^ 63 - 1
  omega

theorem iobufferPositionAt (io : BufferState) (ptr : I)
    (hlo : -2 ^ 63 ≤ ptr.val - io.offset.val - 1)
    (hhi : ptr.val - io.offset.val - 1 ≤ 2 ^ 63 - 1) :
    (source_position { io with ptr }).val = ptr.val - io.offset.val - 1 := by
  change wrapInt .i64 (wrapInt .i64 (ptr.val - io.offset.val) - 1) = _
  rw [wrapInt_sub_left]
  apply wrapInt_of_inRange
  change -2 ^ 63 ≤ ptr.val - io.offset.val - 1 ∧
    ptr.val - io.offset.val - 1 ≤ 2 ^ 63 - 1
  exact ⟨hlo, hhi⟩

theorem iobufferSeekRunSuccess (io : BufferState) (n : I)
    (hc : io.seekable = true ∨ (ismarked io = true ∧ n = io.mark)) :
    (source_seek bufferAccess () n).run io = .ok ()
      { io with ptr := clampI (translateSeekPosition io n) (getOffset io + i 1) (io.size + i 1) } := by
  rw [iobufferSourceSeekEq]
  dsimp [seek, EStateM.run]
  rcases hc with hs | ⟨hm, hn⟩
  · simp only [hs, Bool.not_true, Bool.false_eq_true, ite_false]
    rfl
  · cases hs : io.seekable <;>
      simp only [hm, hn, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ite_false, ite_true, not_true_eq_false] <;> rfl

theorem iobufferMaxValue (a b : I) : (imax a b).val = max a.val b.val := by
  unfold imax
  split <;> omega

theorem iobufferMinValue (a b : I) : (imin a b).val = min a.val b.val := by
  unfold imin
  split <;> omega

theorem iobufferOffsetValue (io : BufferState) :
    (getOffset io).val = max 0 io.offset.val := by
  rw [getOffset, iobufferMaxValue]
  rfl

theorem iobufferSeekPointerValue (io : BufferState) (n : I)
    (hos : (getOffset io).val ≤ io.size.val) (hsize : io.size.val < 2 ^ 63 - 1) :
    (clampI (translateSeekPosition io n) (getOffset io + i 1) (io.size + i 1)).val =
      max ((getOffset io).val + 1)
        (min (max (-2 ^ 63) (min (n.val + io.offset.val + 1) (2 ^ 63 - 1)))
          (io.size.val + 1)) := by
  have hlo := iobufferAddOneValue (getOffset io) (by omega)
  have hhi := iobufferAddOneValue io.size hsize
  rw [iobufferClampIValue _ _ _ (by rw [hlo, hhi]; omega), hlo, hhi,
    translateSeekPosition, iobufferClampToIValue]

/-- The seekable part of the seek claim follows from the documented offset clause. -/
theorem iobufferSeekableDocumented (io : BufferState) (hd : DocumentedInvariant7 io)
    (hsize : io.size.val < 2 ^ 63 - 1) (hs : io.seekable = true) (n : Int) :
    resultOf (source_seek_integer (source_seek bufferAccess) intClampgt intClamplt
      intClampConvert () n) io = .ok () ∧
    (source_position (stateOf (source_seek bufferAccess () (clampToI n)) io)).val =
      max 0 (min n (source_filesize io).val) := by
  rcases hd with ⟨_, hs0, _, _, ho0, hos, _, _, _, hseek, _, _, _, _⟩
  have hoff := hseek hs
  have hoffval : (getOffset io).val = io.offset.val := by
    rw [iobufferOffsetValue]
    omega
  have hfs : (source_filesize io).val = io.size.val - io.offset.val := by
    simp only [source_filesize, hs, ite_true]
    change wrapInt .i64 (io.size.val - (getOffset io).val) = _
    rw [hoffval]
    apply wrapInt_of_inRange
    change -2 ^ 63 ≤ io.size.val - io.offset.val ∧
      io.size.val - io.offset.val ≤ 2 ^ 63 - 1
    omega
  let ptr := clampI (translateSeekPosition io (clampToI n))
    (getOffset io + i 1) (io.size + i 1)
  have hp : ptr.val = max (io.offset.val + 1)
      (min (max (-2 ^ 63) (min ((clampToI n).val + io.offset.val + 1) (2 ^ 63 - 1)))
        (io.size.val + 1)) := by
    rw [iobufferSeekPointerValue io (clampToI n) hos hsize, hoffval]
  have hrun := iobufferSeekRunSuccess io (clampToI n) (Or.inl hs)
  have hn := iobufferClampToIValue n
  constructor
  · rw [iobufferSourceSeekIntegerEq]
    simp only [resultOf, hrun]
  · have hst : stateOf (source_seek bufferAccess () (clampToI n)) io = { io with ptr } := by
      simp only [stateOf, hrun]
      rfl
    rw [hst, iobufferPositionAt io ptr (by omega) (by omega), hfs]
    omega

/-- The documented live-mark interval makes an allowed pipe seek restore the exact mark. -/
theorem iobufferMarkedSeekDocumented (io : BufferState) (hd : DocumentedInvariant7 io)
    (hsize : io.size.val < 2 ^ 63 - 1) (hm : ismarked io = true) :
    resultOf (source_seek bufferAccess () io.mark) io = .ok () ∧
    (source_position (stateOf (source_seek bufferAccess () io.mark) io)).val = io.mark.val := by
  rcases hd with ⟨_, _, _, _, ho0, hos, _, _, _, _, _, hlive, _, _⟩
  have hm0 : 0 ≤ io.mark.val := by simpa only [ismarked, decide_eq_true_eq] using hm
  have hmark := hlive hm0
  have hmb := iobufferI64Bounds io.mark
  let ptr := clampI (translateSeekPosition io io.mark)
    (getOffset io + i 1) (io.size + i 1)
  have hp : ptr.val = io.mark.val + io.offset.val + 1 := by
    have hx := iobufferSeekPointerValue io io.mark hos hsize
    change ptr.val = _ at hx
    omega
  have hrun := iobufferSeekRunSuccess io io.mark (Or.inr ⟨hm, rfl⟩)
  constructor
  · simp only [resultOf, hrun]
  · have hst : stateOf (source_seek bufferAccess () io.mark) io = { io with ptr } := by
      simp only [stateOf, hrun]
      rfl
    rw [hst, iobufferPositionAt io ptr (by omega) (by omega), hp]
    omega

theorem iobufferClampValueIdentity (n : I) : clampToI n.val = n := by
  apply Subtype.ext
  rw [iobufferClampToIValue]
  have hn := iobufferI64Bounds n
  omega

theorem iobufferWidenAdd (x y : I) :
    (JuliaLean.base.int.add (JuliaLean.base.int.widenTo .i128 x)
      (JuliaLean.base.int.widenTo .i128 y)).val = x.val + y.val := by
  rw [JuliaLean.base.int.add, add_int_val, iobufferWidenI128Value, iobufferWidenI128Value]
  apply wrapInt_of_inRange
  have hx := iobufferI64Bounds x
  have hy := iobufferI64Bounds y
  change -(2 : Int) ^ 127 ≤ x.val + y.val ∧ x.val + y.val ≤ 2 ^ 127 - 1
  omega

theorem iobufferSignbitI64 (n : I) : JuliaLean.base.int.signbit n = decide (n.val < 0) := by
  change JuliaLean.base.int.signbit_Integer n = decide (n.val < 0)
  unfold JuliaLean.base.int.signbit_Integer JuliaLean.base.int.Generic.signbit_Integer
  change JuliaLean.base.int.lt n (JuliaLean.base.int.lit .i64 0) = decide (n.val < 0)
  rw [lt_eq]
  rfl

/-- Source skip has the same complete state/error behavior as the concrete skip model. -/
theorem iobufferSourceSkipEq (n : I) :
    source_skip bufferAccess (source_seek bufferAccess) () n = skip n.val := by
  funext io
  unfold source_skip skip
  rw [iobufferClampValueIdentity]
  simp only [iobufferSignbitI64, decide_eq_true_eq, iobufferClampBits,
    iobufferWidenAdd, iobufferSourceSeekEq]
  dsimp [bufferAccess, fieldsPosition]
  simp only [iobufferCoreAdd, iobufferCoreSub, iobufferCoreMin, bufferFields]
  dsimp [bind, EStateM.bind, get, getThe, MonadStateOf.get,
    EStateM.instMonadStateOf, EStateM.get, pure, EStateM.pure]
  by_cases hn : n.val < 0 <;> simp only [hn, ite_true, ite_false] <;> rfl

/-- Arbitrary integer skip arguments are clamped before the Int method is called. -/
theorem iobufferSourceSkipIntegerEq (n : Int) :
    source_skip_integer (source_skip bufferAccess (source_seek bufferAccess))
      intClampgt intClamplt intClampConvert () n =
    source_skip bufferAccess (source_seek bufferAccess) () (clampToI n) := by
  unfold source_skip_integer
  rw [iobufferIntClamp]
  rfl

theorem iobufferSkipRunNonneg (io : BufferState) (n : I) (hn : 0 ≤ n.val) :
    (source_skip bufferAccess (source_seek bufferAccess) () n).run io =
      .ok () { io with ptr := io.ptr + imin n (io.size + i 1 - io.ptr) } := by
  rw [iobufferSourceSkipEq]
  unfold skip
  rw [iobufferClampValueIdentity]
  dsimp [EStateM.run]
  simp only [ite_eq_right (Int.not_lt.mpr hn)]
  rfl

theorem iobufferSkipRunNegative (io : BufferState) (n : I) (hn : n.val < 0) :
    (source_skip bufferAccess (source_seek bufferAccess) () n).run io =
      (source_seek bufferAccess () (clampToI ((source_position io).val + n.val))).run io := by
  rw [iobufferSourceSkipEq, iobufferSourceSeekEq]
  unfold skip
  rw [iobufferClampValueIdentity]
  dsimp [EStateM.run]
  simp only [ite_eq_left hn]
  rfl

/-- The documented pointer interval gives the exact mathematical position when its logical end fits. -/
theorem iobufferDocumentedPosition (io : BufferState) (hd : DocumentedInvariant7 io)
    (hlogical : io.size.val - io.offset.val ≤ 2 ^ 63 - 1) :
    (source_position io).val = io.ptr.val - io.offset.val - 1 ∧
      0 ≤ (source_position io).val ∧
      (source_position io).val ≤ io.size.val - io.offset.val := by
  rcases hd with ⟨_, _, _, _, ho0, hos, hplo, hphi, _, _, _, _, _, _⟩
  have hoff := iobufferOffsetValue io
  have hp := iobufferPositionAt io io.ptr (by omega) (by omega)
  change (source_position io).val = io.ptr.val - io.offset.val - 1 at hp
  exact ⟨hp, by omega, by omega⟩

/-- Remaining bytes are the unwrapped distance from the pointer through the stored end. -/
theorem iobufferDocumentedAvailable (io : BufferState) (hd : DocumentedInvariant7 io)
    (hsize : io.size.val < 2 ^ 63 - 1) :
    (source_bytesavailable io).val = io.size.val - io.ptr.val + 1 := by
  rcases hd with ⟨_, _, _, _, ho0, _, hplo, hphi, _, _, _, _, _, _⟩
  change wrapInt .i64 (wrapInt .i64 (io.size.val - io.ptr.val) + 1) = _
  rw [wrapInt_add_left]
  apply wrapInt_of_inRange
  change -2 ^ 63 ≤ io.size.val - io.ptr.val + 1 ∧
    io.size.val - io.ptr.val + 1 ≤ 2 ^ 63 - 1
  omega

/-- Nonnegative source skip obeys the position formula under the documented pointer bounds. -/
theorem iobufferSkipNonnegDocumented (io : BufferState) (hd : DocumentedInvariant7 io)
    (hsize : io.size.val < 2 ^ 63 - 1)
    (hlogical : io.size.val - io.offset.val ≤ 2 ^ 63 - 1) (n : Int) (hn : 0 ≤ n) :
    resultOf (source_skip_integer (source_skip bufferAccess (source_seek bufferAccess))
      intClampgt intClamplt intClampConvert () n) io = .ok () ∧
    (source_position (stateOf (source_skip bufferAccess (source_seek bufferAccess) ()
      (clampToI n)) io)).val =
      (source_position io).val + min n (source_bytesavailable io).val := by
  have hp := iobufferDocumentedPosition io hd hlogical
  have ha := iobufferDocumentedAvailable io hd hsize
  rcases hd with ⟨_, _, _, _, ho0, hos, hplo, hphi, _, _, _, _, _, _⟩
  have hoff := iobufferOffsetValue io
  have hnval := iobufferClampToIValue n
  have hnn : 0 ≤ (clampToI n).val := by omega
  have hnmax : (io.size + i 1 - io.ptr).val = io.size.val + 1 - io.ptr.val := by
    change wrapInt .i64 ((io.size + i 1).val - io.ptr.val) = _
    rw [iobufferAddOneValue io.size hsize]
    apply wrapInt_of_inRange
    change -2 ^ 63 ≤ io.size.val + 1 - io.ptr.val ∧
      io.size.val + 1 - io.ptr.val ≤ 2 ^ 63 - 1
    omega
  have hmin : (imin (clampToI n) (io.size + i 1 - io.ptr)).val =
      min n (source_bytesavailable io).val := by
    rw [iobufferMinValue, hnmax, ha]
    omega
  let ptr := io.ptr + imin (clampToI n) (io.size + i 1 - io.ptr)
  have hptr : ptr.val = io.ptr.val + min n (source_bytesavailable io).val := by
    change wrapInt .i64 (io.ptr.val + (imin (clampToI n) (io.size + i 1 - io.ptr)).val) = _
    rw [hmin]
    apply wrapInt_of_inRange
    change -2 ^ 63 ≤ io.ptr.val + min n (source_bytesavailable io).val ∧
      io.ptr.val + min n (source_bytesavailable io).val ≤ 2 ^ 63 - 1
    omega
  have hrun := iobufferSkipRunNonneg io (clampToI n) hnn
  constructor
  · rw [iobufferSourceSkipIntegerEq]
    simp only [resultOf, hrun]
  · have hst : stateOf (source_skip bufferAccess (source_seek bufferAccess) () (clampToI n)) io =
        { io with ptr } := by
      simp only [stateOf, hrun]
      rfl
    rw [hst, iobufferPositionAt io ptr (by omega) (by omega), hptr]
    omega

/-- A negative seekable skip has the documented backward-clamping behavior. -/
theorem iobufferSkipNegativeDocumented (io : BufferState) (hd : DocumentedInvariant7 io)
    (hsize : io.size.val < 2 ^ 63 - 1) (hs : io.seekable = true)
    (n : Int) (hn : n < 0) :
    resultOf (source_skip bufferAccess (source_seek bufferAccess) () (clampToI n)) io = .ok () ∧
    (source_position (stateOf (source_skip bufferAccess (source_seek bufferAccess) ()
      (clampToI n)) io)).val = max 0 ((source_position io).val + n) := by
  have hd' := hd
  rcases hd' with ⟨_, hs0, _, _, _, hos, _, _, _, hseek, _, _, _, _⟩
  have hoff := hseek hs
  have hoffval : (getOffset io).val = io.offset.val := by
    rw [iobufferOffsetValue]
    omega
  have hp := iobufferDocumentedPosition io hd (by omega)
  have hfs : (source_filesize io).val = io.size.val - io.offset.val := by
    simp only [source_filesize, hs, ite_true]
    change wrapInt .i64 (io.size.val - (getOffset io).val) = _
    rw [hoffval]
    apply wrapInt_of_inRange
    change -2 ^ 63 ≤ io.size.val - io.offset.val ∧
      io.size.val - io.offset.val ≤ 2 ^ 63 - 1
    omega
  have hnval := iobufferClampToIValue n
  have hneg : (clampToI n).val < 0 := by omega
  have hrun := iobufferSkipRunNegative io (clampToI n) hneg
  have hseeked := iobufferSeekableDocumented io hd hsize hs
    ((source_position io).val + (clampToI n).val)
  rw [iobufferSourceSeekIntegerEq] at hseeked
  constructor
  · simpa only [resultOf, hrun] using hseeked.1
  · have hsame : stateOf (source_skip bufferAccess (source_seek bufferAccess) () (clampToI n)) io =
        stateOf (source_seek bufferAccess ()
          (clampToI ((source_position io).val + (clampToI n).val))) io := by
      simp only [stateOf, hrun]
    rw [hsame, hseeked.2, hfs]
    omega

/-- The pipe seek error cases hold for every state, without extra invariant hypotheses. -/
theorem iobufferSeekPipeResult (io : BufferState) (hs : io.seekable = false) (n : I) :
    resultOf (source_seek bufferAccess () n) io =
      if ismarked io then
        if n = io.mark then .ok ()
        else .error (.jl (.argumentError "seek failed, IOBuffer is not seekable and n != mark"))
      else .error (.jl (.argumentError "seek failed, IOBuffer is not seekable and is not marked")) := by
  rw [iobufferSourceSeekEq]
  dsimp [resultOf, seek, EStateM.run, bind, EStateM.bind, get, getThe,
    MonadStateOf.get, EStateM.instMonadStateOf, EStateM.get]
  cases hm : ismarked io <;> by_cases he : n = io.mark <;>
    simp only [hs, he, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_true, ite_false, not_true_eq_false, not_false_eq_true] <;> rfl

/-- The negative pipe-skip error clause is independent of the physical-position invariants. -/
theorem iobufferSkipNegativePipeResult (io : BufferState) (hs : io.seekable = false)
    (n : Int) (hn : n < 0) :
    let target := clampToI ((source_position io).val + (clampToI n).val)
    resultOf (source_skip bufferAccess (source_seek bufferAccess) () (clampToI n)) io =
      if ismarked io then
        if target = io.mark then .ok ()
        else .error (.jl (.argumentError "seek failed, IOBuffer is not seekable and n != mark"))
      else .error (.jl (.argumentError "seek failed, IOBuffer is not seekable and is not marked")) := by
  have hc := iobufferClampToIValue n
  have hneg : (clampToI n).val < 0 := by omega
  have hrun := iobufferSkipRunNegative io (clampToI n) hneg
  simpa only [resultOf, hrun] using
    iobufferSeekPipeResult io hs (clampToI ((source_position io).val + (clampToI n).val))

/-- Every clause of the seek target follows after supplying the existing documented invariant
and excluding the physical `size + 1` overflow boundary. This helper does not change the target. -/
theorem iobufferSeekFromDocumented (io : BufferState) (hd : DocumentedInvariant7 io)
    (hsize : io.size.val < 2 ^ 63 - 1) (n : Int) :
    (io.seekable = true →
      resultOf (source_seek_integer (source_seek bufferAccess) intClampgt intClamplt
        intClampConvert () n) io = .ok () ∧
      (source_position (stateOf (source_seek bufferAccess () (clampToI n)) io)).val =
        max 0 (min n (source_filesize io).val)) ∧
    (io.seekable = false →
      (resultOf (source_seek bufferAccess () (clampToI n)) io =
        if ismarked io then
          if clampToI n = io.mark then .ok ()
          else .error (.jl (.argumentError "seek failed, IOBuffer is not seekable and n != mark"))
        else .error (.jl (.argumentError "seek failed, IOBuffer is not seekable and is not marked"))) ∧
      (ismarked io = true → clampToI n = io.mark →
        (source_position (stateOf (source_seek bufferAccess () (clampToI n)) io)).val = io.mark.val)) := by
  constructor
  · intro hs
    exact iobufferSeekableDocumented io hd hsize hs n
  · intro hs
    refine ⟨iobufferSeekPipeResult io hs (clampToI n), ?_⟩
    intro hm he
    rw [he]
    exact (iobufferMarkedSeekDocumented io hd hsize hm).2

/-- Every skip-target clause follows from the documented invariant when both the physical
and logical ends fit. The missing assumptions are explicit helper premises, not changes to the target. -/
theorem iobufferSkipFromDocumented (io : BufferState) (hd : DocumentedInvariant7 io)
    (hsize : io.size.val < 2 ^ 63 - 1)
    (hlogical : io.size.val - io.offset.val ≤ 2 ^ 63 - 1) (n : Int) :
    (0 ≤ n → resultOf (source_skip_integer (source_skip bufferAccess (source_seek bufferAccess))
        intClampgt intClamplt intClampConvert () n) io = .ok () ∧
      (source_position (stateOf (source_skip bufferAccess (source_seek bufferAccess) () (clampToI n)) io)).val =
        (source_position io).val + min n (source_bytesavailable io).val) ∧
    (n < 0 → io.seekable = true →
      resultOf (source_skip bufferAccess (source_seek bufferAccess) () (clampToI n)) io = .ok () ∧
      (source_position (stateOf (source_skip bufferAccess (source_seek bufferAccess) () (clampToI n)) io)).val =
        max 0 ((source_position io).val + n)) ∧
    (n < 0 → io.seekable = false →
      let target := clampToI ((source_position io).val + (clampToI n).val)
      resultOf (source_skip bufferAccess (source_seek bufferAccess) () (clampToI n)) io =
        if ismarked io then
          if target = io.mark then .ok ()
          else .error (.jl (.argumentError "seek failed, IOBuffer is not seekable and n != mark"))
        else .error (.jl (.argumentError "seek failed, IOBuffer is not seekable and is not marked"))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hn
    exact iobufferSkipNonnegDocumented io hd hsize hlogical n hn
  · intro hn hs
    exact iobufferSkipNegativeDocumented io hd hsize hs n hn
  · intro hn hs
    exact iobufferSkipNegativePipeResult io hs n hn

theorem IobuffersSeek_proven : SeekSpec := by
  intro io hd n
  refine ⟨?_, ?_, ?_⟩
  · intro allowed
    have run := iobufferSeekRunSuccess io (clampToI n) allowed
    constructor
    · rw [iobufferSourceSeekIntegerEq]
      simp only [resultOf, run]
    · simp only [stateOf, run]
      rfl
  · intro hs hsize
    exact (iobufferSeekableDocumented io hd hsize hs n).2
  · intro hs
    refine ⟨iobufferSeekPipeResult io hs (clampToI n), ?_⟩
    intro hsize hm he
    rw [he]
    exact (iobufferMarkedSeekDocumented io hd hsize hm).2

theorem IobuffersSkip_proven : SkipSpec := by
  intro io hd n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hn
    have hc := iobufferClampToIValue n
    have run := iobufferSkipRunNonneg io (clampToI n) (by omega)
    constructor
    · rw [iobufferSourceSkipIntegerEq]
      simp only [resultOf, run]
    · simp only [stateOf, run]
      rfl
  · intro hn hsize hlogical
    exact (iobufferSkipNonnegDocumented io hd hsize hlogical n hn).2
  · intro hn
    dsimp only
    intro allowed
    have hc := iobufferClampToIValue n
    have run := iobufferSkipRunNegative io (clampToI n) (by omega)
    have seekRun := iobufferSeekRunSuccess io
      (clampToI ((source_position io).val + (clampToI n).val)) allowed
    constructor
    · simp only [resultOf, run, seekRun]
    · simp only [stateOf, run, seekRun]
      rfl
  · intro hn hs hsize
    exact (iobufferSkipNegativeDocumented io hd hsize hs n hn).2
  · intro hn hs
    exact iobufferSkipNegativePipeResult io hs n hn

end JuliaLean.Derived.Topic3.Group5
namespace Layer17

open JuliaLean JuliaLean.base.iobuffer

/-! Byte-observation statements over physically valid retained spans: the stored span stays inside the backing bytes, with no hypothesis on maxsize, permissions, seekability or marks. -/

/-! The following helper contains only storage/representation invariants. It
places no constraint on maxsize, permissions, seekability, or a requested integer.
The length bound keeps a one-past-end physical index representable as Julia Int.
-/
def StoredSpanValid (io : BufferState) : Prop :=
  io.data.length < 2 ^ 63 - 1 ∧
  0 ≤ io.size.val ∧ io.size.val ≤ (io.data.length : Int) ∧
  (getOffset io).val ≤ io.size.val ∧
  (getOffset io).val + 1 ≤ io.ptr.val ∧ io.ptr.val ≤ io.size.val + 1

/-- The available-byte count equals the length of the actual unread byte sequence.
Julia source: base/iobuffer.jl:55-71,466-467 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
Julia documentation: base/io.jl:132-144; base/iobuffer.jl:466 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-/
def AvailableByteCount : Prop :=
  ∀ io : BufferState, StoredSpanValid io →
    (source_bytesavailable io).val = (available io).length

/-- End-of-file is exactly the absence of unread bytes, including empty and compacted buffers.
Julia source: base/iobuffer.jl:55-71,691 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
Julia documentation: base/io.jl:209-215 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-/
def EofUnreadEquivalence : Prop :=
  ∀ io : BufferState, StoredSpanValid io →
    (source_eof io = true ↔ available io = [])

/-- File size counts all retained logical bytes for a seekable buffer and the unread bytes for a pipe.
Julia source: base/iobuffer.jl:55-71,463-467 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
Julia documentation: base/iobuffer.jl:463-466 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-/
def FilesizeByteCount : Prop :=
  ∀ io : BufferState, StoredSpanValid io →
    (io.seekable = true → (source_filesize io).val = (content io).length) ∧
    (io.seekable = false → (source_filesize io).val = (available io).length)

end Layer17

namespace ArchiveSectionBLayer17

open JuliaLean JuliaLean.base.iobuffer JuliaLean.Proofs.base.iobuffer

/-- Seeking clamps a seekable buffer to its endpoints and permits a nonseekable
buffer to seek exactly to a retained live mark, with the original error cases.
Julia source: base/iobuffer.jl:495-523 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
Julia documentation: base/iostream.jl:143-146; base/iobuffer.jl:518-523 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-/
def SeekSpecReachable : Prop :=
  ∀ io, DocumentedInvariant7 io → io.size.val < 2 ^ 63 - 1 → ∀ n : Int,
    (io.seekable = true →
      resultOf (source_seek_integer (source_seek bufferAccess) intClampgt intClamplt
        intClampConvert () n) io = .ok () ∧
      (source_position (stateOf (source_seek bufferAccess () (clampToI n)) io)).val =
        max 0 (min n (source_filesize io).val)) ∧
    (io.seekable = false →
      (resultOf (source_seek bufferAccess () (clampToI n)) io =
        if ismarked io then
          if clampToI n = io.mark then .ok ()
          else .error (.jl (.argumentError "seek failed, IOBuffer is not seekable and n != mark"))
        else .error (.jl (.argumentError "seek failed, IOBuffer is not seekable and is not marked"))) ∧
      (ismarked io = true → clampToI n = io.mark →
        (source_position (stateOf (source_seek bufferAccess () (clampToI n)) io)).val = io.mark.val))

/-- Nonnegative skip advances up to the end; negative skip moves backward with
seekable clamping or the original nonseekable mark/error classification.
Julia source: base/iobuffer.jl:475-493,512-523 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
Julia documentation: base/iostream.jl:198-202; base/iobuffer.jl:480-482 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-/
def SkipSpecReachable : Prop :=
  ∀ io, DocumentedInvariant7 io → io.size.val < 2 ^ 63 - 1 →
    io.size.val - io.offset.val ≤ 2 ^ 63 - 1 → ∀ n : Int,
    (0 ≤ n → resultOf (source_skip_integer (source_skip bufferAccess (source_seek bufferAccess))
        intClampgt intClamplt intClampConvert () n) io = .ok () ∧
      (source_position (stateOf (source_skip bufferAccess (source_seek bufferAccess) () (clampToI n)) io)).val =
        (source_position io).val + min n (source_bytesavailable io).val) ∧
    (n < 0 → io.seekable = true →
      resultOf (source_skip bufferAccess (source_seek bufferAccess) () (clampToI n)) io = .ok () ∧
      (source_position (stateOf (source_skip bufferAccess (source_seek bufferAccess) () (clampToI n)) io)).val =
        max 0 ((source_position io).val + n)) ∧
    (n < 0 → io.seekable = false →
      let target := clampToI ((source_position io).val + (clampToI n).val)
      resultOf (source_skip bufferAccess (source_seek bufferAccess) () (clampToI n)) io =
        if ismarked io then
          if target = io.mark then .ok ()
          else .error (.jl (.argumentError "seek failed, IOBuffer is not seekable and n != mark"))
        else .error (.jl (.argumentError "seek failed, IOBuffer is not seekable and is not marked")))

end ArchiveSectionBLayer17

namespace JuliaLean.Derived.Topic7.Group1

open JuliaLean JuliaLean.base.iobuffer JuliaLean.base.pointer
  JuliaLean.Proofs.base.iobuffer

/-- iocov-iobuffer-string-allocators: StringVector wraps the storage returned by StringMemory at the requested size. -/
theorem IocovIobufferStringAllocators_proven :
    JuliaLean.Proofs.base.iobuffer.StringAllocators := by
  intro stringN unsafeWrap wrapArray hUnsafe hWrap n bytes hn0 hnMax hString _
  have hr : IntTy.u64.min ≤ n ∧ n ≤ IntTy.u64.max := by
    simp only [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]
    simp
    omega
  have hu : toU n = .ok ⟨n, hr⟩ := by simp [toU, JInt.convert, hr]
  simp [source_StringVector, source_StringMemory, JuliaLean.base.strings.string.stringN,
    JuliaLean.base.strings.string.unsafeWrapMemory, hu, hString, hUnsafe,
    JuliaLean.base.array.wrapMemory, hWrap, Bind.bind, Except.bind]

/-- iocov-iobuffer-read-ptr: Pointer reads convert the UInt result and preserve the UInt reader's state change. -/
theorem IocovIobufferReadPtr_proven :
    JuliaLean.Proofs.base.iobuffer.PtrReadIsUIntRead := by
  intro io _ T value
  dsimp only
  intro h
  change
    resultOf (readUIntModel >>= fun word =>
      pure (JuliaLean.base.pointer.convertIntegerToPtrMethod pointerConstructor (.unsigned word))) io =
        .ok (JuliaLean.base.pointer.convertIntegerToPtrMethod pointerConstructor (.unsigned value)) ∧
      stateOf (readUIntModel >>= fun word =>
        pure (JuliaLean.base.pointer.convertIntegerToPtrMethod pointerConstructor (.unsigned word))) io =
          stateOf readUIntModel io
  cases hr : readUIntModel.run io with
  | ok actual next =>
      have hActual : actual = value := by simpa [resultOf, hr] using h
      subst actual
      have hMapped :
          EStateM.map
            (fun word =>
              (JuliaLean.base.pointer.convertIntegerToPtrMethod pointerConstructor (.unsigned word) :
                JuliaLean.base.pointer.Ptr T))
            readUIntModel io =
          .ok (JuliaLean.base.pointer.convertIntegerToPtrMethod pointerConstructor (.unsigned value) :
            JuliaLean.base.pointer.Ptr T) next := by
        unfold EStateM.map
        rw [show readUIntModel io = .ok value next from hr]
      have hMapped' :
          EStateM.run
            ((fun word =>
              (JuliaLean.base.pointer.convertIntegerToPtrMethod pointerConstructor (.unsigned word) :
                JuliaLean.base.pointer.Ptr T)) <$> readUIntModel) io =
          .ok (JuliaLean.base.pointer.convertIntegerToPtrMethod pointerConstructor (.unsigned value) :
            JuliaLean.base.pointer.Ptr T) next := by
        exact hMapped
      simp [resultOf, stateOf, hMapped', hr]
  | error error next =>
      simp [resultOf, hr] at h

end JuliaLean.Derived.Topic7.Group1

end JuliaLean.Proofs.base.iobuffer

section

namespace JuliaLean.Derived.Topic6.Group1
open JuliaLean JuliaLean.base.iobuffer JuliaLean.Proofs.base.iobuffer


theorem group1SliceLength {α : Type} (xs : List α) (first last : Int)
    (hfirst : 1 ≤ first) (horder : first ≤ last + 1)
    (hlast : last ≤ (xs.length : Int)) :
    (((xs.drop (first - 1).toNat).take (last - first + 1).toNat).length : Int) =
      last - first + 1 := by
  have htake : (last - first + 1).toNat ≤ xs.length - (first - 1).toNat := by
    omega
  simp only [List.length_take, List.length_drop]
  rw [Nat.min_eq_left htake]
  omega

theorem group1SliceEmpty {α : Type} (xs : List α) (first last : Int)
    (hfirst : 1 ≤ first) (horder : first ≤ last + 1)
    (hlast : last ≤ (xs.length : Int)) :
    (xs.drop (first - 1).toNat).take (last - first + 1).toNat = [] ↔
      first = last + 1 := by
  have hlen := group1SliceLength xs first last hfirst horder hlast
  constructor
  · intro h
    rw [h] at hlen
    change (0 : Int) = last - first + 1 at hlen
    omega
  · intro h
    have hz : (last - first + 1).toNat = 0 := by omega
    rw [hz, List.take_zero]

theorem group1SpanIntegerBounds (capacity : Nat) (size ptr offset : Int)
    (hcapacity : capacity < 9223372036854775807)
    (hsize0 : 0 ≤ size) (hsize : size ≤ (capacity : Int))
    (hoffset0 : 0 ≤ offset) (hoffset : offset ≤ size)
    (hptr0 : offset + 1 ≤ ptr) (hptr : ptr ≤ size + 1) :
    (-9223372036854775808 ≤ size - ptr ∧ size - ptr ≤ 9223372036854775807) ∧
    (0 ≤ size - ptr + 1 ∧ size - ptr + 1 ≤ 9223372036854775807) ∧
    (0 ≤ ptr - 1 ∧ ptr - 1 ≤ 9223372036854775807) ∧
    (0 ≤ size - offset ∧ size - offset ≤ 9223372036854775807) := by
  omega


theorem resultFromRun {E H A : Type} (action : EStateM E H A) (heap next : H)
    (value : A) (h : action.run heap = .ok value next) :
    (match action.run heap with
      | .ok result _ => Except.ok result
      | .error error _ => Except.error error) = (Except.ok value : Except E A) := by
  rw [h]

theorem stateFromRun {E H A : Type} (action : EStateM E H A) (heap next : H)
    (value : A) (h : action.run heap = .ok value next) :
    (match action.run heap with
      | .ok _ state => state
      | .error _ state => state) = next := by
  rw [h]


-- Target proof candidates reconstructed from the supplied definitions.

theorem group1OffsetNonneg (io : BufferState) :
    0 ≤ (getOffset io).val := by
  rw [_root_.JuliaLean.Proofs.base.iobuffer.JuliaLean.Derived.Topic3.Group5.iobufferOffsetValue io]
  omega

theorem group1WrapValue (io : BufferState) (h : Layer17.StoredSpanValid io)
    (x : Int) (hlo : -1 ≤ x) (hhi : x ≤ io.size.val + 1) :
    (i x).val = x := by
  rcases h with ⟨hcap, hsize0, hsizeData, hoffSize, hoffPtr, hptrSize⟩
  change io.data.length < 9223372036854775807 at hcap
  apply _root_.JuliaLean.Proofs.base.iobuffer.JuliaLean.Derived.Topic3.Group5.iobufferIValue
  · change (-9223372036854775808 : Int) ≤ x
    omega
  · change x ≤ (9223372036854775807 : Int)
    omega

theorem group1AvailableLength (io : BufferState) (h : Layer17.StoredSpanValid io) :
    ((available io).length : Int) = io.size.val - io.ptr.val + 1 := by
  have hoff0 := group1OffsetNonneg io
  rcases h with ⟨hcap, hsize0, hsizeData, hoffSize, hoffPtr, hptrSize⟩
  exact group1SliceLength io.data io.ptr.val io.size.val
    (by omega) (by omega) hsizeData

theorem group1ContentLength (io : BufferState) (h : Layer17.StoredSpanValid io) :
    ((content io).length : Int) = io.size.val - (getOffset io).val := by
  have hoff0 := group1OffsetNonneg io
  rcases h with ⟨hcap, hsize0, hsizeData, hoffSize, hoffPtr, hptrSize⟩
  have hlen := group1SliceLength io.data ((getOffset io).val + 1) io.size.val
    (by omega) (by omega) hsizeData
  change ((content io).length : Int) =
    io.size.val - ((getOffset io).val + 1) + 1 at hlen
  omega

theorem group1BytesavailableValue (io : BufferState) (h : Layer17.StoredSpanValid io) :
    (source_bytesavailable io).val = io.size.val - io.ptr.val + 1 := by
  have hwrap := group1WrapValue io h
  have hoff0 := group1OffsetNonneg io
  rcases h with ⟨hcap, hsize0, hsizeData, hoffSize, hoffPtr, hptrSize⟩
  have hone : (i 1).val = 1 := hwrap 1 (by omega) (by omega)
  have hsub : (i (io.size.val - io.ptr.val)).val = io.size.val - io.ptr.val :=
    hwrap (io.size.val - io.ptr.val) (by omega) (by omega)
  change (i ((i (io.size.val - io.ptr.val)).val + (i 1).val)).val =
    io.size.val - io.ptr.val + 1
  rw [hsub, hone]
  exact hwrap (io.size.val - io.ptr.val + 1) (by omega) (by omega)

theorem group1PreviousValue (io : BufferState) (h : Layer17.StoredSpanValid io) :
    (io.ptr - i 1).val = io.ptr.val - 1 := by
  have hwrap := group1WrapValue io h
  have hoff0 := group1OffsetNonneg io
  rcases h with ⟨hcap, hsize0, hsizeData, hoffSize, hoffPtr, hptrSize⟩
  have hone : (i 1).val = 1 := hwrap 1 (by omega) (by omega)
  change (i (io.ptr.val - (i 1).val)).val = io.ptr.val - 1
  rw [hone]
  exact hwrap (io.ptr.val - 1) (by omega) (by omega)

theorem group1StoredSizeValue (io : BufferState) (h : Layer17.StoredSpanValid io) :
    (io.size - getOffset io).val = io.size.val - (getOffset io).val := by
  have hwrap := group1WrapValue io h
  have hoff0 := group1OffsetNonneg io
  rcases h with ⟨hcap, hsize0, hsizeData, hoffSize, hoffPtr, hptrSize⟩
  change (i (io.size.val - (getOffset io).val)).val =
    io.size.val - (getOffset io).val
  exact hwrap (io.size.val - (getOffset io).val) (by omega) (by omega)

theorem IobufferAvailableByteCount_proven :
    JuliaLean.Proofs.base.iobuffer.Layer17.AvailableByteCount := by
  intro io h
  exact (group1BytesavailableValue io h).trans (group1AvailableLength io h).symm

theorem IobufferEofUnreadEquivalence_proven :
    JuliaLean.Proofs.base.iobuffer.Layer17.EofUnreadEquivalence := by
  intro io h
  have hprev := group1PreviousValue io h
  have hoff0 := group1OffsetNonneg io
  rcases h with ⟨hcap, hsize0, hsizeData, hoffSize, hoffPtr, hptrSize⟩
  have hnil : available io = [] ↔ io.ptr.val = io.size.val + 1 :=
    group1SliceEmpty io.data io.ptr.val io.size.val (by omega) (by omega) hsizeData
  change decide ((io.ptr - i 1).val ≥ io.size.val) = true ↔ available io = []
  rw [hprev, hnil]
  simp only [decide_eq_true_eq]
  omega

theorem IobufferFilesizeByteCount_proven :
    JuliaLean.Proofs.base.iobuffer.Layer17.FilesizeByteCount := by
  intro io h
  constructor
  · intro hseek
    have heq : (io.size - getOffset io).val = ((content io).length : Int) :=
      (group1StoredSizeValue io h).trans (group1ContentLength io h).symm
    simpa [source_filesize, hseek] using heq
  · intro hseek
    have heq := IobufferAvailableByteCount_proven io h
    simpa [source_filesize, source_bytesavailable, bytesavailable, hseek] using heq

theorem IobuffersSeekV2_proven :
    JuliaLean.Proofs.base.iobuffer.ArchiveSectionBLayer17.SeekSpecReachable := by
  intro io hd hsize n
  exact _root_.JuliaLean.Proofs.base.iobuffer.JuliaLean.Derived.Topic3.Group5.iobufferSeekFromDocumented
    io hd hsize n

theorem IobuffersSkipV2_proven :
    JuliaLean.Proofs.base.iobuffer.ArchiveSectionBLayer17.SkipSpecReachable := by
  intro io hd hsize hlogical n
  exact _root_.JuliaLean.Proofs.base.iobuffer.JuliaLean.Derived.Topic3.Group5.iobufferSkipFromDocumented
    io hd hsize hlogical n

-- Concrete refutation candidates; runtime evidence and limitations are recorded separately.

def group1MarkedPipe : BufferState :=
  { data := [0x61, 0x62, 0x63], isMemory := true, reinit := false,
    readable := true, writable := true, seekable := false, append := true,
    size := i 3, maxsize := i 10, ptr := i 2, offset := i 0, mark := i 0 }

set_option maxRecDepth 10000 in
theorem IobuffersTakestringMark_refuted :
    ¬ JuliaLean.Proofs.base.iobuffer.TakestringEqTake := by
  intro h
  let heap : counterexampleWorld.Heap := ((group1MarkedPipe, defaultBufferState), [])
  have hinv : worldValid counterexampleWorld heap false := by
    change stateInvariant group1MarkedPipe
    unfold stateInvariant
    decide
  have htake : worldResult (worldTake counterexampleWorld false) heap =
      .ok [0x62, 0x63] := by
    decide
  obtain ⟨string, hs, hbytes⟩ :=
    h counterexampleWorld heap false hinv rfl [0x62, 0x63] htake
  have hstring : worldResult (worldTakestring counterexampleWorld false) heap =
      .ok [0x61, 0x62, 0x63] := by
    decide
  rw [hstring] at hs
  have hs' : string = [0x61, 0x62, 0x63] := (Except.ok.inj hs).symm
  subst string
  change ([0x61, 0x62, 0x63] : List UInt8) = [0x62, 0x63] at hbytes
  have hne : ([0x61, 0x62, 0x63] : List UInt8) ≠ [0x62, 0x63] := by decide
  exact hne hbytes

def group1UnreadableInput : BufferState :=
  { data := [0x61, 0x0a], isMemory := true, reinit := false,
    readable := false, writable := true, seekable := true, append := false,
    size := i 2, maxsize := i 2, ptr := i 1, offset := i 0, mark := i (-1) }

def group1EmptyOutput : BufferState :=
  { data := [0, 0], isMemory := true, reinit := false,
    readable := true, writable := true, seekable := true, append := false,
    size := i 0, maxsize := i 2, ptr := i 1, offset := i 0, mark := i (-1) }

set_option maxRecDepth 10000 in
theorem IobuffersReaduntilUnreadable_refuted :
    ¬ JuliaLean.Proofs.base.iobuffer.ReadUntilUnreadable := by
  intro h
  let heap : counterexampleWorld.Heap := ((group1UnreadableInput, group1EmptyOutput), [])
  have hinv : worldValid counterexampleWorld heap false := by
    change stateInvariant group1UnreadableInput
    unfold stateInvariant
    decide
  have hc := h counterexampleWorld heap false true hinv rfl
    (counterexampleByte 0x0a) false ()
  obtain ⟨message, hm⟩ := hc.1
  have hok : worldResult
      (worldCopyuntil counterexampleWorld true false (counterexampleByte 0x0a) false ()) heap =
        .ok true := by
    decide +kernel
  rw [hok] at hm
  cases hm

set_option maxRecDepth 10000 in
theorem IobuffersPipebufferMaxsizeType_refuted :
    ¬ JuliaLean.Proofs.base.iobuffer.PipeBufferMaxsizeInteger := by
  intro h
  obtain ⟨io, hio⟩ := h .i32 1 (by decide) (by decide) (by decide) (by decide)
  have herror : runPipeBufferMaxsize .i32 1 = .error .typeError := by
    decide
  rw [herror] at hio
  cases hio

end JuliaLean.Derived.Topic6.Group1

end

namespace JuliaLean.Proofs.base.iobuffer

open JuliaLean.Registry

open JuliaLean JuliaLean.base.iobuffer

private def viewGrowthBuffer (append : Bool) : BufferState :=
  { data := [0, 0, 0, 0], isMemory := false, reinit := false, readable := true,
    writable := true, seekable := !append, append := append, size := if append then i 4 else i 0,
    maxsize := i 8, ptr := i 1, offset := i 0, mark := i (-1) }

private def viewGrowthHeap (append : Bool) : counterexampleWorld.Heap :=
  ((viewGrowthBuffer append, defaultBufferState), [1, 2, 3, 4, 5])

private def viewGrowthPointer : JuliaLean.base.pointer.Ptr Byte :=
  ⟨JuliaLean.base.pointer.u64 0⟩

set_option maxRecDepth 10000 in
private theorem viewGrowthValid (append : Bool) :
    worldValid counterexampleWorld (viewGrowthHeap append) false := by
  cases append <;> change stateInvariant _ <;> unfold stateInvariant <;> decide

set_option maxRecDepth 10000 in
private theorem viewGrowthRoomFails (append : Bool) :
    worldResult (source_ensureroom (worldAccess counterexampleWorld)
      counterexampleWorld.storage false (u 5)) (viewGrowthHeap append) =
      .error (.jl (.methodError "get_used_span")) := by
  cases append <;> decide

private theorem viewGrowthPointerValid (append : Bool) :
    counterexampleWorld.validPointer (viewGrowthHeap append) viewGrowthPointer (u 5) := by
  change 0 + 5 ≤ 5
  decide

set_option maxRecDepth 10000 in
theorem writeAtPosition_native_refuted : ¬ WriteAtPosition := by
  intro h
  have contract := h counterexampleWorld (viewGrowthHeap false) false
    (viewGrowthValid false) rfl rfl rfl viewGrowthPointer (u 5) () (viewGrowthPointerValid false)
  have impossible := contract.1
  rw [viewGrowthRoomFails false] at impossible
  cases impossible

set_option maxRecDepth 10000 in
theorem appendWritesAtEnd_native_refuted : ¬ AppendWritesAtEnd := by
  intro h
  have contract := h counterexampleWorld (viewGrowthHeap true) false
    (viewGrowthValid true) rfl rfl viewGrowthPointer (u 5) () (viewGrowthPointerValid true)
  have impossible := contract.1
  rw [viewGrowthRoomFails true] at impossible
  cases impossible

set_option maxRecDepth 10000 in
theorem truncate_native_refuted : ¬ TruncateSpec := by
  intro h
  have ran := (h counterexampleWorld (viewGrowthHeap false) false (viewGrowthValid false) 5).1
  have failed : worldResult (worldTruncate counterexampleWorld false 5) (viewGrowthHeap false) =
      .error (.jl (.methodError "get_used_span")) := by decide
  have expected : worldResult (worldTruncate counterexampleWorld false 5) (viewGrowthHeap false) =
      .ok false := by
    have hw : (worldSnapshot counterexampleWorld (viewGrowthHeap false) false).writable = true := rfl
    have hs : (worldSnapshot counterexampleWorld (viewGrowthHeap false) false).seekable = true := rfl
    have hm : (worldSnapshot counterexampleWorld (viewGrowthHeap false) false).maxsize.val = 8 := rfl
    simpa only [hw, hs, hm, Bool.true_eq_false, ite_false,
      show ¬ (5 : Int) < 0 by omega, show ¬ (5 : Int) > 8 by omega] using ran
  rw [failed] at expected
  cases expected

private def copylinePriorWorld : BufferWorld :=
  { counterexampleWorld with dense := fun _ _ => true }

private def copylinePriorInput : BufferState :=
  { data := [], isMemory := true, reinit := false, readable := true,
    writable := false, seekable := true, append := false, size := i 0,
    maxsize := i 0, ptr := i 1, offset := i 0, mark := i (-1) }

private def copylinePriorOutput : BufferState :=
  { data := [0x61, 0x0a], isMemory := true, reinit := false, readable := true,
    writable := true, seekable := true, append := false, size := i 2,
    maxsize := i 10, ptr := i 3, offset := i 0, mark := i (-1) }

private def copylinePriorHeap : copylinePriorWorld.Heap :=
  ((copylinePriorInput, copylinePriorOutput), [])

set_option maxRecDepth 10000 in
private theorem copylinePriorDiff :
    (worldResult (worldCopylineBuffer copylinePriorWorld true [] false ()) copylinePriorHeap).map
      (fun ref => worldSnapshot copylinePriorWorld
        (worldState (worldCopylineBuffer copylinePriorWorld true [] false ()) copylinePriorHeap) ref) ≠
    (worldResult (worldWriteBytes copylinePriorWorld true []) copylinePriorHeap).map
      (fun _ => worldAfter copylinePriorWorld
        (worldWriteBytes copylinePriorWorld true []) copylinePriorHeap true) := by
  decide

set_option maxRecDepth 10000 in
theorem copylineAtEnd_native_refuted : ¬ CopylineAtEnd := by
  intro h
  have hout : worldValid copylinePriorWorld copylinePriorHeap true := by
    change stateInvariant copylinePriorOutput
    unfold stateInvariant
    decide
  exact copylinePriorDiff
    (h copylinePriorWorld copylinePriorHeap true [] hout rfl (Or.inr rfl) ())

set_option maxRecDepth 10000 in
theorem copylineMethods_native_refuted : ¬ CopylineMethods := by
  intro h
  have hin : worldValid copylinePriorWorld copylinePriorHeap false := by
    change stateInvariant copylinePriorInput
    unfold stateInvariant
    decide
  have hout : worldValid copylinePriorWorld copylinePriorHeap true := by
    change stateInvariant copylinePriorOutput
    unfold stateInvariant
    decide
  have contract := (h copylinePriorWorld copylinePriorHeap false true hin rfl false ()).2
  exact copylinePriorDiff (contract [] rfl hout rfl)

set_option maxRecDepth 10000 in
theorem truncateKeepsMark_native_refuted : ¬ TruncateKeepsMark := by
  intro h
  let io : BufferState :=
    { data := [0x61, 0x62, 0x63, 0x64, 0x65, 0x66], isMemory := true,
      reinit := false, readable := true, writable := true, seekable := true,
      append := false, size := i 6, maxsize := i 32, ptr := i 4,
      offset := i 0, mark := i 3 }
  let heap : counterexampleWorld.Heap := ((io, defaultBufferState), [])
  have hinv : worldValid counterexampleWorld heap false := by
    change stateInvariant io
    unfold stateInvariant
    decide
  have marked : ismarked (worldSnapshot counterexampleWorld heap false) = true := by decide
  have within : (worldSnapshot counterexampleWorld heap false).mark.val ≤ (3 : Int) := by decide
  have ran : worldResult (worldTruncate counterexampleWorld false 3) heap = .ok false := by decide
  have lost : ismarked (worldAfter counterexampleWorld
      (worldTruncate counterexampleWorld false 3) heap false) = false := by decide
  have kept := h counterexampleWorld heap false hinv marked 3 within ran
  rw [lost] at kept
  cases kept

namespace SharedMemoryProofs

open JuliaLean JuliaLean.base.iobuffer
open JuliaLean.base.iobuffer.SharedMemory

private def Unchanged {Other A : Type} (action : Action Other A) : Prop :=
  ∀ heap, worldState action heap = heap

private theorem unchanged_pure {Other A : Type} (value : A) :
    Unchanged (pure value : Action Other A) := fun _ => rfl

private theorem unchanged_get {Other : Type} :
    Unchanged (get : Action Other (Heap Other)) := fun _ => rfl

private theorem unchanged_bind {Other A B : Type} (action : Action Other A)
    (next : A → Action Other B) (ha : Unchanged action)
    (hn : ∀ value, Unchanged (next value)) : Unchanged (action >>= next) := by
  simp only [Unchanged, worldState, EStateM.run, Bind.bind, EStateM.bind] at *
  intro heap
  have hs := ha heap
  cases hrun : action heap with
  | error error after => simpa [hrun] using hs
  | ok value after =>
    have heq : after = heap := by simpa [hrun] using hs
    subst after
    simpa [hrun] using hn value heap

private theorem unchanged_find {Other : Type} (ref : Nat)
    (fields : List (Nat × Fields ByteMemory)) :
    Unchanged (findBufferFields (m := Action Other) (fun a b => decide (a = b)) ref fields) := by
  induction fields with
  | nil => exact unchanged_pure none
  | cons pair rest ih =>
    simp only [findBufferFields]
    split
    · exact unchanged_pure _
    · exact ih

private theorem unchanged_fields {Other : Type}
    (allocateObject : Fields ByteMemory → Action Other Nat) (ref : Nat) :
    Unchanged ((access allocateObject).get ref) := by
  unfold access bindHeapAccess
  apply unchanged_bind _ _ unchanged_get
  intro heap
  apply unchanged_bind _ _ (unchanged_find ref heap.buffers)
  intro fields
  cases fields <;> intro heap <;> rfl

private theorem unchanged_pointer_heap {Other : Type} :
    Unchanged (pointerHeap.get : Action Other JuliaLean.base.pointer.ByteHeap) := by
  unfold pointerHeap bindHeapPointerHeap
  apply unchanged_bind _ _ unchanged_get
  intro heap
  exact unchanged_pure _

/-- Concrete Memory-backed peek preserves all buffer fields and shared bytes,
including on permission and EOF errors. No getter, pointer, or storage callback
is left open; the codec has no world operations. -/
def PeekPreservesSharedHeap : Prop :=
  ∀ (Other : Type) (allocateObject : Fields ByteMemory → Action Other Nat)
    (codec : (kind : Multibyte) → JuliaLean.base.pointer.ByteCodec (valueType kind))
    (ref : Nat) (kind : Multibyte) (heap : Heap Other),
    worldState (SharedMemory.peek allocateObject codec ref kind) heap = heap

theorem peekPreservesSharedHeap_proven : PeekPreservesSharedHeap := by
  intro Other allocateObject codec ref kind
  change Unchanged (SharedMemory.peek allocateObject codec ref kind)
  unfold SharedMemory.peek source_peek_multibyte_dense
  apply unchanged_bind _ _ (unchanged_fields allocateObject ref)
  intro fields
  by_cases hr : (!fields.readable) = true
  · simp only [hr, ↓reduceIte, liftIO, source_throw_not_readable]
    intro heap
    rfl
  · simp only [hr, Bool.false_eq_true, ite_false]
    split
    · intro heap
      rfl
    · apply unchanged_bind _ _ (unchanged_fields allocateObject ref)
      intro current
      apply unchanged_bind _ _ (unchanged_pure _)
      intro pointer
      apply unchanged_bind _ _ unchanged_pointer_heap
      intro bytes
      split
      · intro heap
        rfl
      · rename_i error _
        cases error <;> intro heap <;> rfl


open JuliaLean JuliaLean.base.iobuffer
open JuliaLean.base.iobuffer.SharedMemory

private def lookup (ref : Nat) (fields : List (Nat × Fields ByteMemory)) :
    Option (Fields ByteMemory) :=
  findBufferFields (m := Id) (fun a b => decide (a = b)) ref fields

private theorem find_run {Other : Type} (ref : Nat)
    (fields : List (Nat × Fields ByteMemory)) (heap : Heap Other) :
    findBufferFields (m := Action Other) (fun a b => decide (a = b)) ref fields heap =
      .ok (lookup ref fields) heap := by
  induction fields with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨key, fields⟩
    by_cases h : ref = key
    · simp [findBufferFields, lookup, h]
      rfl
    · simpa [findBufferFields, lookup, h] using ih

private theorem get_run {Other : Type}
    (allocateObject : Fields ByteMemory → Action Other Nat)
    (ref : Nat) (heap : Heap Other) (fields : Fields ByteMemory)
    (h : lookup ref heap.buffers = some fields) :
    (access allocateObject).get ref heap = .ok fields heap := by
  simp only [access, bindHeapAccess, Bind.bind, EStateM.bind, get, getThe,
    MonadStateOf.get, EStateM.get, find_run, h, Pure.pure, EStateM.pure]

private theorem replace_lookup (ref : Nat)
    (before : List (Nat × Fields ByteMemory)) (old new : Fields ByteMemory)
    (h : lookup ref before = some old) :
    ∃ after,
      replaceBufferFields (fun a b => decide (a = b)) ref new before = some after ∧
      lookup ref after = some new := by
  induction before with
  | nil => simp [lookup, findBufferFields] at h
  | cons pair rest ih =>
    rcases pair with ⟨key, fields⟩
    by_cases heq : ref = key
    · subst key
      refine ⟨(ref, new) :: rest, ?_, ?_⟩ <;>
        simp [lookup, findBufferFields, replaceBufferFields] <;> rfl
    · have hr : lookup ref rest = some old := by
        simpa [lookup, findBufferFields, heq] using h
      obtain ⟨after, replaced, found⟩ := ih hr
      refine ⟨(key, fields) :: after, ?_, ?_⟩
      · simp [replaceBufferFields, heq, replaced]
      · simpa [lookup, findBufferFields, heq] using found

private theorem fieldsPosition_after_add (fields : Fields ByteMemory) (count : I) :
    fieldsPosition { fields with ptr := JuliaLean.base.int.add fields.ptr count } =
      JuliaLean.base.int.add (fieldsPosition fields) count := by
  apply Subtype.ext
  simp only [fieldsPosition, JuliaLean.base.int.add, JuliaLean.base.int.sub,
    JuliaLean.Proofs.base.int.add_int_val, JuliaLean.Proofs.base.int.sub_int_val]
  simp only [JuliaLean.Proofs.base.int.wrapInt_sub_left,
    JuliaLean.Proofs.base.int.wrapInt_add_left]
  congr 1
  omega

def ReadAdvancesSharedPointer : Prop :=
  ∀ (Other : Type) (allocateObject : Fields ByteMemory → Action Other Nat)
    (codec : (kind : Multibyte) → JuliaLean.base.pointer.ByteCodec (valueType kind))
    (ref : Nat) (kind : Multibyte) (before after : Heap Other)
    (fields : Fields ByteMemory) (value : valueType kind),
    lookup ref before.buffers = some fields →
    SharedMemory.read allocateObject codec ref kind before = .ok value after →
      lookup ref after.buffers = some { fields with ptr := (JuliaLean.base.int.add fields.ptr (JuliaLean.base.int.sizeof (initialWord kind))) } ∧
      fieldsPosition { fields with ptr := (JuliaLean.base.int.add fields.ptr (JuliaLean.base.int.sizeof (initialWord kind))) } =
        JuliaLean.base.int.add (fieldsPosition fields) (JuliaLean.base.int.sizeof (initialWord kind)) ∧
      after.bytes = before.bytes ∧ after.other = before.other

theorem readAdvancesSharedPointer_proven : ReadAdvancesSharedPointer := by
  intro Other allocateObject codec ref kind before after fields value hfields hread
  have hkeep := peekPreservesSharedHeap_proven Other allocateObject codec ref kind before
  let nextFields := { fields with ptr := (JuliaLean.base.int.add fields.ptr (JuliaLean.base.int.sizeof (initialWord kind))) }
  obtain ⟨buffers, hreplace, hfound⟩ := replace_lookup ref before.buffers fields nextFields hfields
  have hget := get_run allocateObject ref before fields hfields
  unfold SharedMemory.read readMultibyteDense at hread
  change ((SharedMemory.peek allocateObject codec ref kind >>= fun value => do
    let current ← (access allocateObject).get ref
    (access allocateObject).set ref { current with ptr := (JuliaLean.base.int.add current.ptr (JuliaLean.base.int.sizeof (initialWord kind))) }
    pure value) before) = .ok value after at hread
  cases hp : SharedMemory.peek allocateObject codec ref kind before with
  | error error state =>
    simp only [worldState, EStateM.run, hp] at hkeep
    simp [Bind.bind, EStateM.bind, hp] at hread
  | ok result state =>
    have hs : state = before := by simpa only [worldState, EStateM.run, hp] using hkeep
    subst state
    simp only [Bind.bind, EStateM.bind, hp, hget] at hread
    have hset : (access allocateObject).set ref nextFields before =
        .ok () { before with buffers := buffers } := by
      simp only [access, bindHeapAccess, Bind.bind, EStateM.bind, get, getThe,
        set, MonadStateOf.get, MonadStateOf.set, EStateM.get, EStateM.set, hreplace]
    change ((access allocateObject).set ref nextFields >>= fun _ => pure result) before =
      .ok value after at hread
    simp only [Bind.bind, EStateM.bind, hset, Pure.pure, EStateM.pure] at hread
    cases hread
    exact ⟨hfound, fieldsPosition_after_add fields _, rfl, rfl⟩


end SharedMemoryProofs

private theorem viewGrowthWriteFails (append : Bool) :
    worldWrite counterexampleWorld false viewGrowthPointer (u 5) () (viewGrowthHeap append) =
      .error (IOErr.jl (.methodError "get_used_span")) (viewGrowthHeap append) := by
  cases append <;> rfl

private theorem viewGrowthRoundtripFails :
    worldResult (do
      let _ ← worldWrite counterexampleWorld false viewGrowthPointer (u 5) ()
      let _ ← source_seek (worldAccess counterexampleWorld) false (i 0)
      worldReadAll counterexampleWorld false) (viewGrowthHeap false) =
      .error (IOErr.jl (.methodError "get_used_span")) := by
  simp only [worldResult, EStateM.run, Bind.bind, EStateM.bind, viewGrowthWriteFails]

private theorem viewGrowthFIFOFails :
    worldResult (runWorldActions counterexampleWorld false [.write viewGrowthPointer (u 5)])
      (viewGrowthHeap true) = .error (IOErr.jl (.methodError "get_used_span")) := by
  have hwrite : worldWrite counterexampleWorld false viewGrowthPointer (u 5)
      counterexampleWorld.defaultCancel (viewGrowthHeap true) =
      .error (IOErr.jl (.methodError "get_used_span")) (viewGrowthHeap true) :=
    viewGrowthWriteFails true
  simp only [runWorldActions, worldResult, EStateM.run, Bind.bind, EStateM.bind,
    get, getThe, MonadStateOf.get, EStateM.get, hwrite]


theorem writeReadRoundtrip_native_refuted : ¬ WriteReadRoundtrip := by
  intro h
  obtain ⟨_, hrun, _⟩ := h counterexampleWorld (viewGrowthHeap false) false
    (viewGrowthValid false) rfl rfl rfl rfl rfl rfl
    viewGrowthPointer (u 5) () (viewGrowthPointerValid false)
  rw [viewGrowthRoundtripFails] at hrun
  cases hrun

theorem pipeFIFO_native_refuted : ¬ PipeFIFO := by
  intro h
  let actions : List (WorldAction counterexampleWorld) := [.write viewGrowthPointer (u 5)]
  have hvalid : worldActionsValid counterexampleWorld false (viewGrowthHeap true) actions :=
    ⟨viewGrowthPointerValid true, trivial⟩
  obtain ⟨_, _, hrun, _⟩ := h counterexampleWorld (viewGrowthHeap true) false
    (viewGrowthValid true) rfl rfl rfl rfl actions hvalid
  change worldResult (runWorldActions counterexampleWorld false [.write viewGrowthPointer (u 5)])
    (viewGrowthHeap true) = _ at hrun
  rw [viewGrowthFIFOFails] at hrun
  cases hrun

theorem maxsizeCapsWrites_native_refuted : ¬ MaxsizeCapsWrites := by
  intro h
  obtain ⟨_, hroom, _⟩ := h counterexampleWorld (viewGrowthHeap false) false
    (viewGrowthValid false) rfl viewGrowthPointer (u 5) () (viewGrowthPointerValid false)
  rw [viewGrowthRoomFails false] at hroom
  cases hroom

theorem positionBoundsAfterOperations_native_refuted : ¬ PositionBoundsAfterOperations :=
  fun h => truncate_native_refuted h.2.2.1

private def showArgumentByte : ShowArgument → UInt8
  | .integer value => UInt8.ofNat value.val.toNat
  | _ => 0

private def compactedShowWorld : BufferWorld :=
  { counterexampleWorld with
    print := fun _ arg => modify fun heap =>
      (heap.1, heap.2 ++ [showArgumentByte arg])
    printed := fun heap _ => heap.2.map fun byte => .integer (i byte.toNat) }

private theorem compactedShowLoop (args : List ShowArgument) (out : compactedShowWorld.Ref)
    (heap : compactedShowWorld.Heap) :
    (forIn args PUnit.unit (fun arg _ => do
      compactedShowWorld.print out arg
      pure (.yield PUnit.unit))) heap =
        .ok PUnit.unit (heap.1, heap.2 ++ args.map showArgumentByte) := by
  induction args generalizing heap with
  | nil => simp only [List.forIn_nil, List.map_nil, List.append_nil]; cases heap; rfl
  | cons arg args ih =>
    rw [List.forIn_cons]
    change (forIn args PUnit.unit _ : WorldM compactedShowWorld PUnit)
      (heap.1, heap.2 ++ [showArgumentByte arg]) = _
    simpa only [List.map_cons, List.append_assoc, List.singleton_append] using
      ih (heap.1, heap.2 ++ [showArgumentByte arg])

private theorem compactedShowPrint (args : List ShowArgument) (out : compactedShowWorld.Ref)
    (heap : compactedShowWorld.Heap) :
    printArgs (E := IOErr) compactedShowWorld.lock compactedShowWorld.unlock
      compactedShowWorld.print out args heap =
        .ok () (heap.1, heap.2 ++ args.map showArgumentByte) := by
  unfold printArgs
  let step : ShowArgument → PUnit → WorldM compactedShowWorld (ForInStep PUnit) :=
    fun arg _ => do
      compactedShowWorld.print out arg
      pure (.yield PUnit.unit)
  let body : WorldM compactedShowWorld Unit := do
    forIn args PUnit.unit step
    pure ()
  have hbody : body heap = .ok () (heap.1, heap.2 ++ args.map showArgumentByte) := by
    change EStateM.bind (forIn args PUnit.unit step) (fun _ => pure ()) heap = _
    unfold EStateM.bind
    rw [show (forIn args PUnit.unit step) heap = _ from compactedShowLoop args out heap]
    rfl
  change EStateM.bind (EStateM.tryCatch body _) (fun _ => compactedShowWorld.unlock out) heap = _
  simp only [EStateM.bind, EStateM.tryCatch, hbody]
  rfl

private theorem compactedShowPtr (heap : compactedShowWorld.Heap)
    (out ref : compactedShowWorld.Ref)
    (htrace : heap.2 = []) :
    (compactedShowWorld.printed
      (worldState (worldShow compactedShowWorld out ref) heap) out)[20]? =
      some (.integer (i (showArgumentByte (.integer
        (JuliaLean.base.int.sub (compactedShowWorld.fields heap ref).ptr
          (fieldsOffset (compactedShowWorld.fields heap ref))))).toNat)) := by
  unfold worldShow source_show
  simp only [worldAccess, worldState, EStateM.run, Bind.bind, EStateM.bind,
    get, getThe, MonadStateOf.get, EStateM.get, Pure.pure, EStateM.pure, compactedShowPrint]
  change ((heap.2 ++ _).map (fun byte : UInt8 => ShowArgument.integer (i byte.toNat)))[20]? = _
  rw [htrace, List.nil_append]
  rfl

theorem showPtrPosition_native_refuted : ¬ ShowPtrPosition := by
  intro h
  let io : BufferState :=
    { data := [0], isMemory := true, reinit := false, readable := true, writable := true,
      seekable := false, append := true, size := i 1, maxsize := i 8,
      ptr := i 1, offset := i (-1), mark := i (-1) }
  let heap : compactedShowWorld.Heap := ((io, defaultBufferState), [])
  have hinv : worldValid compactedShowWorld heap false := by
    change stateInvariant io
    unfold stateInvariant
    decide
  obtain ⟨_, value, hprinted, hval⟩ := h compactedShowWorld heap true false hinv
  have hactual :
      (compactedShowWorld.printed
        (worldState (worldShow compactedShowWorld true false) heap) true)[20]? =
        some (.integer (i 1)) := by
    rw [compactedShowPtr heap true false rfl]
    have hbyte : showArgumentByte (.integer
        (JuliaLean.base.int.sub (compactedShowWorld.fields heap false).ptr
          (fieldsOffset (compactedShowWorld.fields heap false)))) = 1 := by decide
    rw [hbyte]
    rfl
  rw [hactual] at hprinted
  have heq : i 1 = value := ShowArgument.integer.inj (Option.some.inj hprinted)
  have hpos : (source_position (worldSnapshot compactedShowWorld heap false)).val = 1 := by decide
  have hbad : (i 1).val ≠ (1 : Int) + 1 := by decide
  exact hbad (by simpa only [← heq, hpos] using hval)

private theorem ctorNewRun (memory : Bool) (f : Fields (List UInt8)) (s : BufferState) :
    (ctorStateAccess memory).new f s = .ok ((), { updateBufferFields s f with isMemory := memory }) := rfl

private theorem ctorGetRun (memory : Bool) (s : BufferState) :
    (ctorStateAccess memory).get () s = .ok (bufferFields s, s) := rfl

private theorem ctorSetRun (memory : Bool) (f : Fields (List UInt8)) (s : BufferState) :
    (ctorStateAccess memory).set () f s =
      .ok (PUnit.unit, { updateBufferFields s f with isMemory := memory }) := rfl

private theorem vectorCtorAllocation (bytes : List UInt8) (r w s a : Bool) (mz : I) :
    source_new_generic_iobuffer (ctorStateAccess true) (fun m => pure (i m.length))
      (fun n : I => liftNative (JuliaLean.base.int.convert .i64 n))
      bytes r w s a mz =
      fun _ => .ok ((), ⟨bytes, true, false, r, w, s, a, i bytes.length, mz, one, zero,
        JuliaLean.base.int.lit .i64 (-1)⟩) := by
  have hconvert : (fun n : I => liftNative (m := CtorM) (JuliaLean.base.int.convert .i64 n)) =
      (fun n => pure n) := by
    funext n
    rw [JuliaLean.Derived.Topic3.Group5.iobufferConvertI64]
    rfl
  rw [hconvert]
  funext state
  rw [source_new_generic_iobuffer, pure_bind, pure_bind]
  exact ctorNewRun true _ state

private theorem ctorBindRun {A B : Type} (x : CtorM A) (k : A → CtorM B)
    (state : BufferState) :
    (x >>= k) state = (do let (a, next) ← x state; k a next) := rfl

private theorem ctorLiftRun {A : Type} (x : Except IOErr A) (state : BufferState) :
    (StateT.lift x : CtorM A) state = (do let a ← x; pure (a, state)) := rfl

private theorem ctorBindOk {A B : Type} (x : CtorM A) (k : A → CtorM B)
    (state : BufferState) (a : A) (next : BufferState) (h : x state = .ok (a, next)) :
    (x >>= k) state = k a next := by
  rw [ctorBindRun, h]
  rfl

private theorem ctorStateBindOk {A B : Type} (x : CtorM A) (k : A → CtorM B)
    (state : BufferState) (a : A) (next : BufferState) (h : x state = .ok (a, next)) :
    StateT.bind x k state = k a next :=
  ctorBindOk x k state a next h

private theorem vectorCtorSetOffset (ref : Unit) (offset : I) (state : BufferState) :
    ((do
      let current ← (ctorStateAccess true).get ref
      (ctorStateAccess true).set ref { current with offset := offset }) : CtorM PUnit) state =
      .ok (PUnit.unit, { state with isMemory := true, offset := offset }) := by
  cases ref
  rw [ctorBindOk _ _ _ _ _ (ctorGetRun true state), ctorSetRun]
  rfl

private theorem vectorCtorSetPtr (ref : Unit) (ptr : I) (state : BufferState) :
    ((do
      let current ← (ctorStateAccess true).get ref
      (ctorStateAccess true).set ref { current with ptr := ptr }) : CtorM PUnit) state =
      .ok (PUnit.unit, { state with isMemory := true, ptr := ptr }) := by
  cases ref
  rw [ctorBindOk _ _ _ _ _ (ctorGetRun true state), ctorSetRun]
  rfl

private theorem vectorCtorSetSize (ref : Unit) (size : I) (state : BufferState) :
    ((do
      let current ← (ctorStateAccess true).get ref
      (ctorStateAccess true).set ref { current with size := size }) : CtorM PUnit) state =
      .ok (PUnit.unit, { state with isMemory := true, size := size }) := by
  cases ref
  rw [ctorBindOk _ _ _ _ _ (ctorGetRun true state), ctorSetRun]
  rfl

private def vectorCtorFinish (ref : Unit) (offset len : I) (truncate : Bool) : CtorM Unit := do
  let current ← (ctorStateAccess true).get ref
  (ctorStateAccess true).set ref { current with offset := offset }
  let current ← (ctorStateAccess true).get ref
  (ctorStateAccess true).set ref { current with ptr := JuliaLean.base.int.add offset one }
  let current ← (ctorStateAccess true).get ref
  if truncate then (ctorStateAccess true).set ref { current with size := offset }
  else (ctorStateAccess true).set ref { current with size := JuliaLean.base.int.add len offset }
  pure ref

private theorem vectorCtorFinishRun (ref : Unit) (offset len : I) (truncate : Bool)
    (state : BufferState) :
    vectorCtorFinish ref offset len truncate state =
      .ok (ref, { state with
        isMemory := true
        offset := offset
        ptr := JuliaLean.base.int.add offset one
        size := if truncate then offset else JuliaLean.base.int.add len offset }) := by
  cases truncate <;> unfold vectorCtorFinish
  all_goals
    simp only [Bool.false_eq_true, ite_false, ↓reduceIte]
    rw [← bind_assoc, ctorBindOk _ _ _ _ _ (vectorCtorSetOffset ref offset state)]
    rw [← bind_assoc, ctorBindOk _ _ _ _ _ (vectorCtorSetPtr ref _ _)]
    rw [← bind_assoc, ctorBindOk _ _ _ _ _ (vectorCtorSetSize ref _ _)]
    rfl

private def vectorCtorAction (converted : Except IOErr I)
    (alloc : I → CtorM Unit) (offset len : I) (truncate : Bool) : CtorM Unit := do
  let mz ← StateT.lift converted
  if !truncate then
    if JuliaLean.base.int.lt mz len then
      throwThe IOErr (.jl (.argumentError "maxsize must not be smaller than data length"))
  let ref ← alloc mz
  vectorCtorFinish ref offset len truncate

private theorem vectorCtorResult (converted : Except IOErr I)
    (alloc : I → CtorM Unit) (initial : I → BufferState) (offset len : I) (truncate : Bool)
    (halloc : ∀ mz, alloc mz default = .ok ((), initial mz)) :
    runCtorM (vectorCtorAction converted alloc offset len truncate) =
      (do
        let mz ← converted
        if !truncate && JuliaLean.base.int.lt mz len then
          throw (.jl (.argumentError "maxsize must not be smaller than data length"))
        pure { initial mz with
          isMemory := true
          offset := offset
          ptr := JuliaLean.base.int.add offset one
          size := if truncate then offset else JuliaLean.base.int.add len offset }) := by
  unfold runCtorM vectorCtorAction
  rw [StateT.run, ctorBindRun, ctorLiftRun]
  cases converted with
  | error e => rfl
  | ok mz =>
    cases truncate <;> cases hlt : JuliaLean.base.int.lt mz len <;>
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Bool.not_true, Bool.not_false,
        Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false, ↓reduceIte, hlt]
    case false.true => rfl
    all_goals
      rw [ctorStateBindOk _ _ _ _ _ (halloc mz), vectorCtorFinishRun]
      rfl

private theorem vectorCtorActionEq (v : Vec) (r w s a : Bool) (maxsize : Int)
    (truncate : Bool) :
    source_GenericIOBuffer_Vector (ctorStateAccess true)
        (fun _ => pure v) (fun w => pure w.mem) (fun w => pure (i (w.off + 1)))
        (fun w => pure (i w.len)) (fun m => pure (i m.length))
        (fun m => StateT.lift (toI m)) v r w s a maxsize truncate =
      vectorCtorAction (toI maxsize)
        (source_new_generic_iobuffer (ctorStateAccess true) (fun m => pure (i m.length))
          (fun n : I => liftNative (JuliaLean.base.int.convert .i64 n)) v.mem r w s a)
        (JuliaLean.base.int.sub (i (v.off + 1)) one) (i v.len) truncate := by
  simp only [source_GenericIOBuffer_Vector, vectorCtorAction, vectorCtorFinish, pure_bind,
    throw, throwThe]

private theorem vectorCtorFields (v : Vec) (readable writable seekable append : Bool)
    (maxsize : Int) (truncate : Bool) :
    runGenericIOBufferVector v readable writable seekable append maxsize truncate =
      (do
        let mz ← toI maxsize
        if !truncate && JuliaLean.base.int.lt mz (i v.len) then
          throw (.jl (.argumentError "maxsize must not be smaller than data length"))
        let offset := JuliaLean.base.int.sub (i (v.off + 1)) one
        pure (⟨v.mem, true, false, readable, writable, seekable, append,
          if truncate then offset else JuliaLean.base.int.add (i v.len) offset,
          mz, JuliaLean.base.int.add offset one, offset, i (-1)⟩ : BufferState)) := by
  unfold runGenericIOBufferVector
  rw [vectorCtorActionEq]
  exact vectorCtorResult (toI maxsize)
    (source_new_generic_iobuffer (ctorStateAccess true) (fun m => pure (i m.length))
      (fun n : I => liftNative (JuliaLean.base.int.convert .i64 n))
      v.mem readable writable seekable append)
    (fun mz => ⟨v.mem, true, false, readable, writable, seekable, append,
      i v.mem.length, mz, one, zero, i (-1)⟩)
    (JuliaLean.base.int.sub (i (v.off + 1)) one) (i v.len) truncate
    (fun mz => congrFun (vectorCtorAllocation v.mem readable writable seekable append mz) default)

private theorem iAdd (x y : Int) : JuliaLean.base.int.add (i x) (i y) = i (x + y) := by
  apply Subtype.ext
  rw [JuliaLean.base.int.add, JuliaLean.Proofs.base.int.add_int_val]
  change wrapInt .i64 (wrapInt .i64 x + wrapInt .i64 y) = wrapInt .i64 (x + y)
  rw [JuliaLean.Proofs.base.int.wrapInt_add_left, JuliaLean.Proofs.base.int.wrapInt_add_right]

private theorem vectorCtorOffset (off : Nat) :
    JuliaLean.base.int.sub (i (↑off + 1)) one = i off := by
  apply Subtype.ext
  rw [JuliaLean.base.int.sub, JuliaLean.Proofs.base.int.sub_int_val]
  change wrapInt .i64 (wrapInt .i64 (↑off + 1) - 1) = wrapInt .i64 (↑off : Int)
  rw [JuliaLean.Proofs.base.int.wrapInt_sub_left]
  congr 1 <;> omega

theorem vectorConstructorR14_proven : Layer14.VectorConstructorR14 := by
  intro v readable writable seekable append maxsize truncate io _ hrun
  rw [vectorCtorFields] at hrun
  cases hmax : toI maxsize with
  | error e => simp only [hmax, Bind.bind, Except.bind] at hrun; cases hrun
  | ok mz =>
    simp only [hmax, Bind.bind, Except.bind] at hrun
    split at hrun
    · cases hrun
    · cases hrun
      have hoff := vectorCtorOffset v.off
      have hptr : JuliaLean.base.int.add (i v.off) one = i (↑v.off + 1) := iAdd _ _
      cases truncate <;>
        simp only [hoff, hptr, iAdd, Bool.false_eq_true, ite_false, ↓reduceIte, and_self]

section PublicConstructorProofs

open JuliaLean.Derived.Topic3.Group5

private theorem publicCtorToI (z : Int) (hlo : -2 ^ 63 ≤ z) (hhi : z < 2 ^ 63) :
    toI z = .ok (i z) := by
  have hb : IntTy.i64.min ≤ z ∧ z ≤ IntTy.i64.max := by
    change -2 ^ 63 ≤ z ∧ z ≤ 2 ^ 63 - 1
    omega
  simp only [toI, JInt.convert, dite_eq_left hb]
  congr 1
  exact Subtype.ext (iobufferIValue z hlo (by omega)).symm

private theorem publicCtorNative (n : I) : toI n.val = .ok n := by
  have hb := iobufferI64Bounds n
  rw [publicCtorToI _ hb.1 (by omega)]
  exact congrArg Except.ok (Subtype.ext (iobufferIValue _ hb.1 hb.2))

private theorem publicCtorInvariant (io : BufferState)
    (hoff : 0 ≤ io.offset.val) (hsize : io.offset.val ≤ io.size.val)
    (hdata : io.size.val ≤ io.data.length) (hmax : 0 ≤ io.maxsize.val)
    (hptr : io.ptr.val = io.offset.val + 1)
    (hmark : io.mark.val = -1) (hreinit : io.reinit = false) :
    stateInvariant io ↔ io.size.val < 2 ^ 63 - 1 := by
  have hcap := (iobufferI64Bounds io.size).2
  have ho : (getOffset io).val = io.offset.val := by
    rw [iobufferOffsetValue]
    omega
  have ha : (getOffset io + i 1).val = io.offset.val + 1 := by
    have hbound := (iobufferI64Bounds io.ptr).2
    have hbelow : (getOffset io).val < 2 ^ 63 - 1 := by omega
    rw [iobufferAddOneValue _ hbelow, ho]
  have hp : (position io).val = 0 := by
    change wrapInt .i64 (wrapInt .i64 (io.ptr.val - io.offset.val) - 1) = 0
    rw [JuliaLean.Proofs.base.int.wrapInt_sub_left, hptr]
    have he : io.offset.val + 1 - io.offset.val - 1 = 0 := by omega
    rw [he]
    rfl
  have hl : (logicalSize io).val = io.size.val - io.offset.val := by
    change wrapInt .i64 (io.size.val - io.offset.val) = _
    apply wrapInt_of_inRange
    change -2 ^ 63 ≤ io.size.val - io.offset.val ∧
      io.size.val - io.offset.val ≤ 2 ^ 63 - 1
    omega
  constructor
  · intro hi
    by_cases hh : io.size.val < 2 ^ 63 - 1
    · exact hh
    · have he : io.size.val = 2 ^ 63 - 1 := by omega
      have he' : io.size = imaxval := Subtype.ext he
      have hwrap : (io.size + i 1).val = -2 ^ 63 := by rw [he']; rfl
      have hu : io.ptr.val ≤ (io.size + i 1).val := hi.2.2.2.2.2.1
      omega
  · intro hh
    have hu := iobufferAddOneValue io.size hh
    unfold stateInvariant
    refine ⟨by omega, hdata, hmax, ?_, ?_, ?_, by omega,
      fun hm => by omega, by omega, by omega, ?_⟩
    · change (getOffset io).val ≤ io.size.val
      omega
    · change (getOffset io + i 1).val ≤ io.ptr.val
      omega
    · change io.ptr.val ≤ (io.size + i 1).val
      omega
    · simp [hreinit]

private theorem publicCtorRecordInvariant (bytes : List UInt8) (memory r w s a : Bool)
    (maximum : I) (off n : Nat) (hon : off ≤ n) (hn : n ≤ bytes.length)
    (hsize : n < 2 ^ 63) (hoff : off < 2 ^ 63 - 1) (hmax : 0 ≤ maximum.val) :
    stateInvariant ⟨bytes, memory, false, r, w, s, a, i n,
      maximum, i (↑off + 1), i off, i (-1)⟩ ↔
      (i n).val < 2 ^ 63 - 1 := by
  have ho : (i off).val = off := iobufferIValue _ (by omega) (by omega)
  have hs : (i n).val = n := iobufferIValue _ (by omega) (by omega)
  have hp : (i (↑off + 1)).val = ↑off + 1 := iobufferIValue _ (by omega) (by omega)
  apply publicCtorInvariant
  · change 0 ≤ (i off).val
    omega
  · change (i off).val ≤ (i n).val
    omega
  · change (i n).val ≤ (bytes.length : Int)
    omega
  · exact hmax
  · change (i (↑off + 1)).val = (i off).val + 1
    omega
  · rfl
  · rfl

private theorem publicGenericCtorFields (data : DataArg) (r w s a : Bool)
    (maximum : Int) (truncate : Bool) :
    runGenericIOBuffer data r w s a maximum truncate =
      (do
        let mz ← toI maximum
        let len ← toI (dataBytes data).length
        if !truncate && JuliaLean.base.int.lt mz len then
          throw (.jl (.argumentError "maxsize must not be smaller than data length"))
        pure { newBuf (dataBytes data) (dataIsMemory data) r w s a mz with
          size := if truncate then i 0 else len }) := by
  have hfirst : ((i 1).val != (1 : Int)) = false := by decide
  cases hmax : toI maximum <;> cases hlen : toI (dataBytes data).length <;>
    cases truncate <;>
    simp only [runGenericIOBuffer, runCtorM, source_GenericIOBuffer,
      source_GenericIOBuffer_typed, JuliaLean.base.abstractarray.hasOffsetVector,
      JuliaLean.base.abstractarray.requireOneBased, source_new_generic_iobuffer,
      ctorStateAccess, bufferFields, updateBufferFields, newBuf,
      StateT.run, StateT.bind, StateT.pure, StateT.set, StateT.lift,
      Bind.bind, Pure.pure, Except.bind, Except.pure, Except.map, hmax, hlen, hfirst,
      modify, modifyGet, MonadStateOf.modifyGet, get, getThe, MonadStateOf.get,
      set, MonadStateOf.set, throw, throwThe, MonadExceptOf.throw,
      Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ite_false, ↓reduceIte]
  all_goals first | rfl | (rename_i mz len; cases hlt : JuliaLean.base.int.lt mz len <;>
    simp only [hlt, Bool.false_eq_true, ite_false, ↓reduceIte, StateT.modifyGet, StateT.get,
      StateT.bind, StateT.pure, StateT.set, StateT.lift, Bind.bind, Pure.pure,
      hlen, Except.bind, Except.pure] <;> rfl)

private theorem publicGenericCtorOk (data : DataArg) (r w s a : Bool)
    (mz : I) (truncate : Bool) (io : BufferState) (hmax : 0 ≤ mz.val)
    (hrun : runGenericIOBuffer data r w s a mz.val truncate = .ok io) :
    io.readable = r ∧ io.writable = w ∧ io.seekable = s ∧ io.append = a ∧
    io.maxsize = mz ∧ (stateInvariant io ↔ io.size.val < 2 ^ 63 - 1) := by
  rw [publicGenericCtorFields] at hrun
  simp only [publicCtorNative, Bind.bind, Except.bind] at hrun
  by_cases hb : (dataBytes data).length < 2 ^ 63
  · rw [publicCtorToI _ (by omega) (by omega)] at hrun
    simp only [Bind.bind, Except.bind] at hrun
    split at hrun
    · cases hrun
    · cases hrun
      cases truncate
      · exact ⟨rfl, rfl, rfl, rfl, rfl,
          publicCtorRecordInvariant (dataBytes data) _ _ _ _ _ _ 0 (dataBytes data).length
            (Nat.zero_le _) (Nat.le_refl _) hb (by decide) hmax⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl,
          publicCtorRecordInvariant _ _ _ _ _ _ _ 0 0 (by omega) (by omega) (by decide) (by decide) hmax⟩
  · have hb' : ¬ (IntTy.i64.min ≤ ((dataBytes data).length : Int) ∧
        ((dataBytes data).length : Int) ≤ IntTy.i64.max) := by
      change ¬ (-2 ^ 63 ≤ ((dataBytes data).length : Int) ∧
        ((dataBytes data).length : Int) ≤ 2 ^ 63 - 1)
      omega
    simp only [toI, JInt.convert, hb', dite_false, Bind.bind, Except.bind] at hrun
    cases hrun

private theorem publicVectorCtorOk (v : Vec) (r w s a : Bool)
    (mz : I) (truncate : Bool) (io : BufferState) (hmax : 0 ≤ mz.val) (hv : VecValid7 v)
    (hrun : runGenericIOBufferVector v r w s a mz.val truncate = .ok io) :
    io.readable = r ∧ io.writable = w ∧ io.seekable = s ∧ io.append = a ∧
    io.maxsize = mz ∧ (stateInvariant io ↔ io.size.val < 2 ^ 63 - 1) := by
  rcases hv with ⟨hlen, hspan⟩
  unfold MemoryLengthValid7 at hlen
  have hoff : v.off < 2 ^ 63 - 1 := by omega
  rw [vectorCtorFields] at hrun
  simp only [publicCtorNative, Bind.bind, Except.bind] at hrun
  split at hrun
  · cases hrun
  · cases hrun
    cases truncate
    all_goals
      have hoffset := vectorCtorOffset v.off
      have hptr : JuliaLean.base.int.add (i v.off) one = i (↑v.off + 1) := iAdd _ _
      simp only [hoffset, hptr, iAdd, Bool.false_eq_true, ite_false, ↓reduceIte]
      refine ⟨trivial, trivial, trivial, trivial, trivial, ?_⟩
    · have h := publicCtorRecordInvariant v.mem true r w s a mz v.off (v.off + v.len)
        (by omega) hspan (by omega) hoff hmax
      rw [Nat.add_comm v.off v.len, Int.natCast_add] at h
      exact h
    · exact publicCtorRecordInvariant v.mem true r w s a mz v.off v.off
        (by omega) (by omega) (by omega) hoff hmax

local macro "public_ctor_empty_simp" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [runIOBufferEmpty, runCtorM, source_IOBuffer_empty,
       source_new_generic_iobuffer, ctorStateAccess, bufferFields, updateBufferFields, newBuf,
       StateT.run, StateT.bind, StateT.pure, StateT.get, StateT.set, StateT.lift, StateT.modifyGet,
       Bind.bind, Pure.pure, Except.bind, Except.pure, Except.map,
       modify, modifyGet, MonadStateOf.modifyGet, get, getThe, MonadStateOf.get,
       set, MonadStateOf.set, throw, throwThe, MonadExceptOf.throw,
       $hs,*, Bool.false_eq_true, ite_false, ↓reduceIte]))

private theorem publicEmptyCtorFields (r w a tr : Option Bool) (maximum : Int)
    (hint : Option Int) :
    runIOBufferEmpty r w a tr maximum hint =
      (do
        let mz ← toI maximum
        if JuliaLean.base.int.lt mz zero then throw (.jl (.argumentError "negative maxsize"))
        let size ← match hint with
          | none => pure (JuliaLean.base.int.jmin mz (i 32))
          | some n => do pure (JuliaLean.base.int.jmin mz (JuliaLean.base.int.jmax zero (← toI n)))
        let bytes ← stringMemoryBytes size.val
        let f := openFlags r w none tr a
        pure { newBuf bytes true f.read f.write true f.append mz with size := i 0 }) := by
  cases hmax : toI maximum with
  | error err => public_ctor_empty_simp [hmax]
  | ok mz =>
    cases hneg : JuliaLean.base.int.lt mz zero
    · cases hint with
      | none =>
        have h32 : i 32 = JuliaLean.base.int.lit .i64 32 := rfl
        cases hbytes : stringMemoryBytes (JuliaLean.base.int.jmin mz (JuliaLean.base.int.lit .i64 32)).val <;>
          public_ctor_empty_simp [hmax, hneg, hbytes, h32] <;> rfl
      | some n =>
        cases hhint : toI n with
        | error err => public_ctor_empty_simp [hmax, hneg, hhint] <;> rfl
        | ok hv =>
          public_ctor_empty_simp [hmax, hneg, hhint]
          cases hbytes : stringMemoryBytes (JuliaLean.base.int.jmin (s := .i64)
            (t := .i64) mz (JuliaLean.base.int.jmax zero hv)).val <;>
            simp only [hbytes] <;> rfl
    · public_ctor_empty_simp [hmax, hneg] <;> rfl

private theorem publicDataCtorOk (data : DataArg) (r w s a : Bool) (mz : I)
    (truncate : Bool) (io : BufferState) (hmax : 0 ≤ mz.val) (hdata : DataValid7 data)
    (hrun : (match data with
      | .vec v => runGenericIOBufferVector v r w s a mz.val truncate
      | _ => runGenericIOBuffer data r w s a mz.val truncate) = .ok io) :
    io.readable = r ∧ io.writable = w ∧ io.seekable = s ∧ io.append = a ∧
    io.maxsize = mz ∧ (stateInvariant io ↔ io.size.val < 2 ^ 63 - 1) := by
  cases data with
  | vec v => exact publicVectorCtorOk _ _ _ _ _ _ _ _ hmax hdata hrun
  | mem b => exact publicGenericCtorOk _ _ _ _ _ _ _ _ hmax hrun
  | other b => exact publicGenericCtorOk _ _ _ _ _ _ _ _ hmax hrun

theorem publicConstructors_proven : PublicConstructors := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro data r w a tr maximum io hm0 hm64 _ hdata hrun
    let f := openFlags r w none tr a
    change io.readable = f.read ∧ io.writable = f.write ∧ io.seekable = true ∧
      io.append = f.append ∧ (stateInvariant io ↔ io.size.val < 2 ^ 63 - 1)
    have hval := iobufferIValue maximum (by omega) (by omega)
    have hh : (match data with
      | .vec v => runGenericIOBufferVector v f.read f.write true f.append maximum f.truncate
      | _ => runGenericIOBuffer data f.read f.write true f.append maximum f.truncate) = .ok io := by
      have peel (x : Except IOErr BufferState) (initial : DataArg) :
          (match (match x with
            | .error e => (Except.error e : Except IOErr (BufferState × DataArg))
            | .ok y => .ok (y, initial)) with
            | .error e => (Except.error e : Except IOErr BufferState)
            | .ok y => .ok y.1) = x := by
        cases x <;> rfl
      cases data with
      | vec v =>
        simp only [runIOBufferData, source_IOBuffer_data, StateT.run', StateT.run,
          StateT.bind, StateT.lift, StateT.get, StateT.pure, get, getThe, MonadStateOf.get,
          Bind.bind, Except.bind, Except.map, Functor.map, Pure.pure, Except.pure] at hrun
        generalize hctor : runGenericIOBufferVector v (openFlags r w none tr a).read
          (openFlags r w none tr a).write true (openFlags r w none tr a).append
          maximum (openFlags r w none tr a).truncate = ctor at hrun ⊢
        cases h : ctor <;> simp only [h] at hrun
        · cases hrun
        · rename_i value
          exact hctor.trans (h.trans hrun)
      | mem m =>
        simp only [runIOBufferData, source_IOBuffer_data, StateT.run', StateT.run,
          StateT.bind, StateT.lift, StateT.get, StateT.pure, get, getThe, MonadStateOf.get,
          Bind.bind, Except.bind, Except.map, Functor.map, Pure.pure, Except.pure] at hrun
        generalize runGenericIOBuffer (.mem m) (openFlags r w none tr a).read
          (openFlags r w none tr a).write true (openFlags r w none tr a).append
          maximum (openFlags r w none tr a).truncate = ctor at hrun ⊢
        cases ctor <;> exact hrun
      | other d =>
        simp only [runIOBufferData, source_IOBuffer_data, StateT.run', StateT.run,
          StateT.bind, StateT.lift, StateT.get, StateT.pure, get, getThe, MonadStateOf.get,
          Bind.bind, Except.bind, Except.map, Functor.map, Pure.pure, Except.pure] at hrun
        generalize runGenericIOBuffer (.other d) (openFlags r w none tr a).read
          (openFlags r w none tr a).write true (openFlags r w none tr a).append
          maximum (openFlags r w none tr a).truncate = ctor at hrun ⊢
        cases ctor <;> exact hrun
    rw [← hval] at hh
    obtain ⟨hr, hw, hs, ha, _, hi⟩ :=
      publicDataCtorOk data f.read f.write true f.append (i maximum) f.truncate io
        (by omega) hdata hh
    exact ⟨hr, hw, hs, ha, hi⟩
  · intro r w a tr maximum hint io hm0 hm64 _ hrun
    let f := openFlags r w none tr a
    have hval := iobufferIValue maximum (by omega) (by omega)
    have hlt : JuliaLean.base.int.lt (i maximum) zero = false := by
      rw [JuliaLean.Proofs.base.int.lt_eq, hval, show zero.val = 0 from rfl]
      exact decide_eq_false (by omega)
    rw [publicEmptyCtorFields] at hrun
    simp only [publicCtorToI _ (by omega) hm64, Bind.bind, Except.bind, hlt, Bool.false_eq_true,
      ↓reduceIte, Pure.pure, Except.pure] at hrun
    cases hint with
    | none =>
      cases hbytes : stringMemoryBytes (JuliaLean.base.int.jmin (i maximum) (i 32)).val <;>
        simp only [hbytes, Bind.bind, Except.bind, Except.pure] at hrun
      · cases hrun
      · rename_i bytes
        cases hrun
        exact ⟨rfl, rfl, rfl, rfl, rfl,
          (publicCtorRecordInvariant bytes true f.read f.write true f.append (i maximum) 0 0
            (by omega) (by omega) (by decide) (by decide) (by omega)).2 (by decide)⟩
    | some n =>
      cases hhint : toI n with
      | error err => simp only [hhint, Bind.bind, Except.bind] at hrun; cases hrun
      | ok nh =>
        simp only [hhint, Bind.bind, Except.bind, Pure.pure, Except.pure] at hrun
        cases hbytes : stringMemoryBytes (JuliaLean.base.int.jmin (s := .i64)
            (t := .i64) (i maximum) (JuliaLean.base.int.jmax zero nh)).val
        · simp only [hbytes] at hrun
          cases hrun
        · rename_i bytes
          simp only [hbytes] at hrun
          cases hrun
          exact ⟨rfl, rfl, rfl, rfl, rfl,
            (publicCtorRecordInvariant bytes true f.read f.write true f.append (i maximum) 0 0
              (by omega) (by omega) (by decide) (by decide) (by omega)).2 (by decide)⟩
  · intro data maximum io hmax hdata hrun
    exact publicDataCtorOk data true true false true maximum false io hmax hdata (by
      cases data <;> exact hrun)
  · intro N maximum data
    rfl
  · refine ⟨?_, by decide, by decide⟩
    unfold DataValid7 VecValid7 MemoryLengthValid7
    decide

/-- A one-based custom vector of native maximum length constructs a buffer
with the requested flags, while the wrapped pointer upper bound fails. -/
theorem publicCtorMaxLengthOther (bytes : List UInt8) (hbytes : bytes.length = 2 ^ 63 - 1) :
    DataValid7 (.other bytes) ∧
    ∃ io, runIOBufferData (fun d _ => .ok d) (.other bytes)
        (some true) (some true) none (some false) (2 ^ 63 - 1) none = .ok io ∧
      io.readable = true ∧ io.writable = true ∧ io.seekable = true ∧ io.append = false ∧
      io.size = imaxval ∧ ¬ stateInvariant io := by
  let io := newBuf bytes false true true true false imaxval
  have hlen : (bytes.length : Int) = 2 ^ 63 - 1 := by omega
  have hsize : io.size = imaxval := by
    change i (bytes.length : Int) = imaxval
    rw [hlen]
    rfl
  refine ⟨True.intro, ⟨io, ?_, rfl, rfl, rfl, rfl, hsize, ?_⟩⟩
  · have hf : openFlags (some true) (some true) none (some false) none =
        ⟨true, true, false, false, false⟩ := by
      simp [openFlags]
    simp only [runIOBufferData, source_IOBuffer_data, StateT.run', StateT.run, StateT.bind,
      StateT.lift, StateT.get, StateT.pure, get, getThe, MonadStateOf.get, Bind.bind,
      Except.bind, Except.map, Functor.map, Pure.pure, Except.pure, hf]
    suffices hrun : runGenericIOBuffer (.other bytes) true true true false (2 ^ 63 - 1) false = .ok io by
      rw [hrun]
    rw [publicGenericCtorFields]
    have hmax : toI (2 ^ 63 - 1) = .ok imaxval := by decide
    have hcmp : JuliaLean.base.int.lt imaxval imaxval = false := by decide
    simp only [dataBytes, hlen, hmax, Bind.bind, Except.bind, Bool.not_false,
      Bool.true_and, hcmp, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure]
    <;> simp only [io, newBuf, hlen, imaxval, dataIsMemory]
  · intro hi
    have hu : io.ptr.val ≤ (io.size + i 1).val := hi.2.2.2.2.2.1
    rw [hsize] at hu
    exact (by decide : ¬ (i 1).val ≤ (imaxval + i 1).val) hu

end PublicConstructorProofs

private def KeepsBuffer {α : Type} (action : M α) : Prop :=
  ∀ io, stateOf action io = io

private theorem keepsBuffer_bind {α β : Type} (action : M α) (next : α → M β)
    (ha : KeepsBuffer action) (hn : ∀ value, KeepsBuffer (next value)) :
    KeepsBuffer (action >>= next) := by
  intro io
  have hs := ha io
  cases hr : action io with
  | error error after =>
    simpa only [stateOf, EStateM.run, Bind.bind, EStateM.bind, hr] using hs
  | ok value after =>
    have heq : after = io := by simpa only [stateOf, EStateM.run, hr] using hs
    subst after
    simpa only [stateOf, EStateM.run, Bind.bind, EStateM.bind, hr] using hn value io

private theorem keepsBuffer_lift {α : Type} (result : Except IOErr α) :
    KeepsBuffer (lift result) := by
  cases result <;> intro io <;> rfl

private theorem keepsBuffer_forIn {α β : Type} (xs : List α) (initial : β)
    (step : α → β → M (ForInStep β))
    (hstep : ∀ x value, KeepsBuffer (step x value)) :
    KeepsBuffer (forIn xs initial step) := by
  induction xs generalizing initial with
  | nil =>
    rw [List.forIn_nil]
    intro io
    rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply keepsBuffer_bind _ _ (hstep x initial)
    intro result
    cases result with
    | done value => intro io; rfl
    | yield value => exact ih value

private theorem loadFromArrayKeepsBuffer (kind : Multibyte)
    (data : List UInt8) (first : I)
    (getindex : List UInt8 → I → M Byte)
    (hindex : ∀ bytes index, KeepsBuffer (getindex bytes index))
    (ltoh : (t : IntTy) → JInt t → Except IOErr (JInt t))
    (full : (k : Multibyte) → JInt (wordType k) → Except IOErr (valueType k)) :
    KeepsBuffer (source_load_from_array getindex (fun t w => lift (ltoh t w))
      (fun k w => lift (full k w)) kind data first) := by
  unfold source_load_from_array
  have hconvert (byte : Byte) :
      KeepsBuffer (liftNative (JuliaLean.base.int.convert (wordType kind) byte)) := by
    unfold liftNative
    cases JuliaLean.base.int.convert (wordType kind) byte <;> intro io <;> rfl
  let step (k : Nat) (word : JInt (wordType kind)) :
      M (ForInStep (JInt (wordType kind))) := do
    let index := JuliaLean.base.int.lit .i64 k
    let byte ← getindex data (JuliaLean.base.int.add first index)
    let converted ← liftNative (JuliaLean.base.int.convert (wordType kind) byte)
    pure (.yield (JuliaLean.base.int.bor word (JuliaLean.base.int.shl_Int converted
      (JuliaLean.base.int.mul (JuliaLean.base.int.lit .i64 8) index))))
  let relevant := List.range (JuliaLean.base.int.sizeof (initialWord kind)).val.toNat
  have hstep : ∀ k word, KeepsBuffer (step k word) := by
    intro k word
    exact keepsBuffer_bind _ _ (hindex _ _)
      (fun byte => keepsBuffer_bind _ _ (hconvert byte) (fun _ _ => rfl))
  let finish (word : JInt (wordType kind)) : M (valueType kind) := do
    reinterpretWord (fun k w => lift (full k w)) kind (← lift (ltoh (wordType kind) word))
  have hfinish (word : JInt (wordType kind)) : KeepsBuffer (finish word) :=
    keepsBuffer_bind _ _ (keepsBuffer_lift (ltoh (wordType kind) word)) (fun _ _ => rfl)
  exact keepsBuffer_bind _ _ (keepsBuffer_forIn relevant (initialWord kind) step hstep) hfinish

private theorem peekArrayKeepsBufferAux (kind : Multibyte)
    (getindex : List UInt8 → I → M Byte)
    (hindex : ∀ bytes index, KeepsBuffer (getindex bytes index))
    (ltoh : (t : IntTy) → JInt t → Except IOErr (JInt t))
    (full : (k : Multibyte) → JInt (wordType k) → Except IOErr (valueType k)) :
    KeepsBuffer (source_peek_multibyte bufferAccess getindex (fun t w => lift (ltoh t w))
      (fun k w => lift (full k w)) () kind) := by
  unfold source_peek_multibyte
  have hget : KeepsBuffer (bufferAccess.get ()) := fun _ => rfl
  apply keepsBuffer_bind _ _ hget
  intro fields
  by_cases hr : (!fields.readable) = true
  · simp only [hr, ↓reduceIte, liftIO, source_throw_not_readable]
    intro io
    rfl
  · simp only [hr]
    by_cases he : JuliaLean.base.int.lt (fieldsBytesavailable fields)
        (JuliaLean.base.int.sizeof (initialWord kind)) = true
    · simp only [he, ite_true]
      intro io
      rfl
    · simp only [he, ite_false]
      exact loadFromArrayKeepsBuffer kind fields.data fields.ptr getindex hindex ltoh full

private theorem peekArrayKeepsBuffer (kind : Multibyte)
    (ltoh : (t : IntTy) → JInt t → Except IOErr (JInt t))
    (full : (k : Multibyte) → JInt (wordType k) → Except IOErr (valueType k)) :
    KeepsBuffer (peekArrayModel kind (fun t w => lift (ltoh t w))
      (fun k w => lift (full k w))) := by
  unfold peekArrayModel
  apply peekArrayKeepsBufferAux
  intro data index
  exact keepsBuffer_bind _ _ (keepsBuffer_lift (getChecked data index)) (fun _ _ => rfl)

private def densePeekErrors : MonadExceptOf JuliaLean.base.pointer.PointerError M :=
  { throw := fun _ => throwThe IOErr .outOfBounds
    tryCatch := fun b _ => b }

private theorem peekDenseKeepsBuffer (kind : Multibyte)
    (heap : HeapAccess M)
    (codec : (k : Multibyte) → JuliaLean.base.pointer.ByteCodec (valueType k))
    (pointer : List UInt8 → I → M (JuliaLean.base.pointer.Ptr Byte))
    (preserve : (k : Multibyte) → Unit → (Unit → M (valueType k)) → M (valueType k))
    (hpreserve : ∀ k r f, KeepsBuffer (preserve k r f)) :
    KeepsBuffer (@source_peek_multibyte_dense M _ _ densePeekErrors Unit (List UInt8)
      bufferAccess heap codec pointer preserve () kind) := by
  unfold source_peek_multibyte_dense
  have hget : KeepsBuffer (bufferAccess.get ()) := fun _ => rfl
  apply keepsBuffer_bind _ _ hget
  intro fields
  by_cases hr : (!fields.readable) = true
  · simp only [hr, ↓reduceIte, liftIO, source_throw_not_readable]
    intro before
    rfl
  · simp only [hr]
    by_cases he : JuliaLean.base.int.lt (fieldsBytesavailable fields)
        (JuliaLean.base.int.sizeof (initialWord kind)) = true
    · simp only [he, ite_true]
      intro before
      rfl
    · simp only [he, ite_false]
      apply hpreserve

theorem peekMethodsDoNotAdvance_proven : PeekMethodsDoNotAdvance := by
  intro io _ kind ltoh full
  refine ⟨peekArrayKeepsBuffer kind ltoh full io, ?_⟩
  intro heap codec pointer preserve
  let runPreserve (k : Multibyte) (r : Unit) (f : Unit → M (valueType k)) :
      M (valueType k) := do
    let s ← get
    lift (preserve k r (fun u => resultOf (f u) s))
  have hpreserve k r f : KeepsBuffer (runPreserve k r f) := by
    intro state
    change stateOf (lift (preserve k r (fun u => resultOf (f u) state))) state = state
    exact keepsBuffer_lift _ _
  exact peekDenseKeepsBuffer kind { get := pure heap, set := fun _ => pure () } codec
    (fun d p => lift (pointer d p)) runPreserve hpreserve io

theorem readMultiAdvances_proven : ReadMultiAdvances := by
  intro io _ kind ltoh full value
  dsimp only
  intro hresult
  have hpeek := resultAndStateDetermineRun _ io value io hresult
    (peekArrayKeepsBuffer kind ltoh full io)
  let count := JuliaLean.base.int.sizeof (initialWord kind)
  have hread :
      (source_read_multibyte bufferAccess
        (fun bytes idx => do
          let b ← lift (getChecked bytes idx)
          pure (JuliaLean.base.int.lit .u8 b.toNat))
        (fun t w => lift (ltoh t w)) (fun k w => lift (full k w)) () kind).run io =
        .ok value { io with ptr := JuliaLean.base.int.add io.ptr count } := by
    unfold source_read_multibyte
    change EStateM.bind
      (peekArrayModel kind (fun t w => lift (ltoh t w)) (fun k w => lift (full k w)))
      _ io = _
    unfold EStateM.bind
    rw [show peekArrayModel kind (fun t w => lift (ltoh t w)) (fun k w => lift (full k w)) io =
      .ok value io from hpeek] <;> rfl
  refine ⟨by simp only [resultOf, hread], ?_⟩
  have hptr : JuliaLean.base.int.add io.ptr count = io.ptr + count :=
    Subtype.ext (JuliaLean.Proofs.base.int.add_int_val io.ptr count)
  simpa only [stateOf, hread, hptr] using sourcePositionAfterPtrAdd io count

private def virtualEndHeap : counterexampleWorld.Heap :=
  (({ data := List.replicate 32 0, isMemory := true, reinit := false,
      readable := true, writable := true, seekable := false, append := true,
      size := i 31, maxsize := i 32, ptr := i 1, offset := i (32 - 2 ^ 63),
      mark := i (-1) }, defaultBufferState), [0])

private def virtualEndWorld : BufferWorld :=
  { counterexampleWorld with dense := fun _ _ => true }

theorem iobufferInvariantHolds_refuted : ¬ InvariantHolds := by
  intro h
  let p : JuliaLean.base.pointer.Ptr Byte := ⟨JuliaLean.base.pointer.u64 0⟩
  have hv : worldValid virtualEndWorld virtualEndHeap false := by
    change stateInvariant virtualEndHeap.1.1
    unfold stateInvariant
    decide +kernel
  have hp : virtualEndWorld.validPointer virtualEndHeap p (u 1) := by
    change (0 : Nat) + 1 ≤ ([0] : List UInt8).length
    decide
  have result : worldResult (worldWrite virtualEndWorld false p (u 1) ()) virtualEndHeap =
      .ok (i 1) := by decide +kernel
  have bad : ¬ stateInvariant
      (worldAfter virtualEndWorld (worldWrite virtualEndWorld false p (u 1) ()) virtualEndHeap false) := by
    unfold stateInvariant
    decide +kernel
  exact bad (((h virtualEndWorld virtualEndHeap false hv).2.2.2.2.1 p (u 1) () hp).1 (i 1) result)

private theorem memoryStoredSpan (io : BufferState) (hv : stateInvariant io)
    (hm : MemoryLengthValid7 io.data.length) : Layer17.StoredSpanValid io := by
  obtain ⟨hs0, hsd, _, hos, hop, hps, _⟩ := hv
  have hcap : io.data.length < 2 ^ 63 - 1 := by
    change (io.data.length : Int) < 2 ^ 63 - 1 at hm
    omega
  have hos' : (getOffset io).val ≤ io.size.val := hos
  have hop' : (getOffset io + i 1).val ≤ io.ptr.val := hop
  have hps' : io.ptr.val ≤ (io.size + i 1).val := hps
  rw [JuliaLean.Derived.Topic3.Group5.iobufferAddOneValue _ (by omega)] at hop' hps'
  exact ⟨hcap, hs0, hsd, hos', hop', hps'⟩

private theorem takeTransferWritable (w : BufferWorld) (ref : w.Ref) (f : Fields w.Data)
    (hw : f.writable = true) :
    takeTransfer w ref true f =
      if f.seekable then
        if JuliaLean.base.int.eq_int (fieldsFilesize f) zero || f.reinit then
          worldAllocateVector w zero
        else worldWrapVector w f.data (JuliaLean.base.int.add (fieldsOffset f) one) (fieldsFilesize f)
      else if JuliaLean.base.int.eq_int (fieldsBytesavailable f) zero then
        worldAllocateVector w zero
      else worldWrapVector w f.data f.ptr (fieldsBytesavailable f) := by
  simp only [takeTransfer, hw, ↓reduceIte]

theorem takeSpec_proven : TakeSpec := by
  intro w heap ref hv
  intro io hm hw hpipe hcapacity laws vector next hrun
  let f := w.fields heap ref
  let unmarked := takeUnmarked w heap ref
  let g := { f with mark := JuliaLean.base.int.lit .i64 (-1) }
  have hg : w.fields unmarked ref = g := laws.fields.fields _ _ _
  have hgw : g.writable = true := hw
  have hf : f.writable = true := hw
  have hmem : w.memoryType heap ref = true := hm
  have hdispatch : f.writable = true → f.seekable = true ∨
      (f.readable = true ∧ f.append = true) := by
    intro _
    cases hs : f.seekable
    · exact Or.inr (hpipe hs)
    · exact Or.inl rfl
  have hsource := (takeMethodsCorrect_proven w heap ref hdispatch).1
  have htake : worldTake w ref heap = takeOutcome w ref (takeTransfer w ref true g unmarked) := by
    simpa only [worldTakePublic, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, hmem, ↓reduceIte, ← hg] using hsource
  have hstored := memoryStoredSpan io hv hcapacity
  have hc : (fieldsFilesize g).val = (content io).length ∨ g.seekable = false := by
    cases hs : g.seekable
    · exact Or.inr rfl
    · have he : fieldsFilesize g = source_filesize io := by
        change (if g.seekable then JuliaLean.base.int.sub g.size (fieldsOffset g)
          else fieldsBytesavailable g) = _
        have hs' : io.seekable = true := hs
        rw [hs, source_filesize, hs']
        change JuliaLean.base.int.sub g.size (fieldsOffset g) = _
        apply Subtype.ext
        have ho : (fieldsOffset g).val = (getOffset io).val := by
          rw [fieldsOffset, JuliaLean.Proofs.base.int.jmax_val,
            JuliaLean.Derived.Topic3.Group5.iobufferOffsetValue]
          rfl
        rw [JuliaLean.base.int.sub, JuliaLean.Proofs.base.int.sub_int_val]
        change (i (io.size.val - (fieldsOffset g).val)).val =
          (i (io.size.val - (getOffset io).val)).val
        rw [ho]
      rw [he]
      exact Or.inl ((_root_.JuliaLean.Derived.Topic6.Group1.IobufferFilesizeByteCount_proven
        io hstored).1 hs)
  have havail : fieldsBytesavailable g = source_bytesavailable io := by
    unfold fieldsBytesavailable source_bytesavailable
    have hsub : JuliaLean.base.int.sub g.size g.ptr = io.size - io.ptr :=
      Subtype.ext (JuliaLean.Proofs.base.int.sub_int_val g.size g.ptr)
    rw [hsub]
    exact Subtype.ext (JuliaLean.Proofs.base.int.add_int_val (io.size - io.ptr) one)
  have ha : (fieldsBytesavailable g).val = (available io).length := by
    rw [havail]
    exact _root_.JuliaLean.Derived.Topic6.Group1.IobufferAvailableByteCount_proven io hstored
  have hsfirst : (JuliaLean.base.int.add (fieldsOffset g) one).val = (getOffset io).val + 1 := by
    have he : fieldsOffset g = getOffset io := by
      apply Subtype.ext
      rw [fieldsOffset, JuliaLean.Proofs.base.int.jmax_val,
        JuliaLean.Derived.Topic3.Group5.iobufferOffsetValue]
      rfl
    rw [he]
    have hlt : (getOffset io).val < 2 ^ 63 - 1 := by
      obtain ⟨hcap, _, hdata, ho, _⟩ := hstored
      omega
    exact (Subtype.ext_iff.mp (show JuliaLean.base.int.add (getOffset io) one =
      getOffset io + i 1 from Subtype.ext
        (JuliaLean.Proofs.base.int.add_int_val (getOffset io) one))).trans
        (JuliaLean.Derived.Topic3.Group5.iobufferAddOneValue _ hlt)
  have hempty {n : I} (xs : List UInt8) (hlen : n.val = xs.length)
      (hz : JuliaLean.base.int.eq_int n zero = true) : xs = [] := by
    rw [JuliaLean.Proofs.base.int.eq_int_eq, decide_eq_true_eq] at hz
    apply List.length_eq_zero_iff.mp
    change n.val = 0 at hz
    omega
  have hreinit (hr : g.reinit = true) : content io = [] := by
    obtain ⟨hsize, _, hoff⟩ := hv.2.2.2.2.2.2.2.2.2.2 hr
    have he : (io.size - getOffset io).val = 0 := by
      unfold getOffset
      rw [hsize, hoff]
      rfl
    apply List.length_eq_zero_iff.mp
    have hl := _root_.JuliaLean.Derived.Topic6.Group1.group1StoredSizeValue io hstored
    have hb := _root_.JuliaLean.Derived.Topic6.Group1.group1ContentLength io hstored
    omega
  let expected := if io.seekable then content io else available io
  have htransfer : ∀ v mid, takeTransfer w ref true g unmarked = .ok v mid →
      w.vectorBytes mid v = expected ∧ w.fields mid ref = g := by
    intro v mid ht
    rw [takeTransferWritable _ _ _ hgw] at ht
    have hemptyRun (he : expected = [])
        (hr : worldAllocateVector w zero unmarked = .ok v mid) :
        w.vectorBytes mid v = expected ∧ w.fields mid ref = g := by
      obtain ⟨hb, hfields⟩ := laws.empty unmarked ref v mid hr
      exact ⟨hb.trans he.symm, hfields.trans hg⟩
    have hwrapRun (first count : I)
        (hbytes : ((w.bytes unmarked g.data).drop (first.val - 1).toNat).take
          count.val.toNat = expected)
        (hr : worldWrapVector w g.data first count unmarked = .ok v mid) :
        w.vectorBytes mid v = expected ∧ w.fields mid ref = g := by
      obtain ⟨hb, hfields⟩ := laws.wrap unmarked ref g.data first count v mid hr
      exact ⟨hb.trans hbytes, hfields.trans hg⟩
    have hbytes : w.bytes unmarked g.data = io.data := laws.fields.bytes _ _ _ _
    cases hs : g.seekable with
    | false =>
      have hs' : io.seekable = false := hs
      simp only [hs, Bool.false_eq_true, ite_false] at ht
      split at ht
      · rename_i hzero
        have he := hempty (available io) ha hzero
        exact hemptyRun (by simpa only [expected, hs', Bool.false_eq_true, ite_false] using he) ht
      · refine hwrapRun g.ptr (fieldsBytesavailable g) ?_ ht
        have hp : g.ptr.val = io.ptr.val := rfl
        have hn := _root_.JuliaLean.Derived.Topic6.Group1.group1BytesavailableValue io hstored
        simp only [expected, hs', Bool.false_eq_true, ite_false, available, slice, hbytes, hp, havail, hn]
    | true =>
      have hs' : io.seekable = true := hs
      have hcount := hc.resolve_right (by rw [hs]; decide)
      simp only [hs, ↓reduceIte] at ht
      split at ht
      · rename_i hzero
        rw [Bool.or_eq_true] at hzero
        rcases hzero with hz | hr
        · have he := hempty (content io) hcount hz
          exact hemptyRun (by simpa only [expected, hs', ↓reduceIte] using he) ht
        · have he := hreinit hr
          exact hemptyRun (by simpa only [expected, hs', ↓reduceIte] using he) ht
      · refine hwrapRun _ _ ?_ ht
        rw [hbytes, hsfirst, hcount]
        have hl := _root_.JuliaLean.Derived.Topic6.Group1.group1ContentLength io hstored
        rw [hl]
        simp only [expected, hs', ↓reduceIte, content, slice]
        have he : io.size.val - ((getOffset io).val + 1) + 1 =
            io.size.val - (getOffset io).val := by omega
        rw [he]
  change worldTake w ref heap = _ at hrun
  rw [htake] at hrun
  cases ht : takeTransfer w ref true g unmarked with
  | error e mid => simp only [takeOutcome, ht] at hrun; cases hrun
  | ok v mid =>
    obtain ⟨hb, hfields⟩ := htransfer v mid ht
    let reset := { g with reinit := true, ptr := one, size := zero, offset := zero }
    have hdone : takeFinish w ref mid = w.setFields mid ref reset := by
      unfold takeFinish
      rw [hfields, ite_eq_left hgw]
    simp only [takeOutcome, ht, hdone] at hrun
    obtain ⟨hv, hn⟩ := EStateM.Result.ok.inj hrun
    subst v
    subst next
    have hreset : w.fields (w.setFields mid ref reset) ref = reset := laws.fields.fields _ _ _
    refine ⟨(laws.vectorBytes mid ref reset vector).trans hb, ?_⟩
    simp only [worldSnapshot, hreset, reset, g, source_position,
      source_bytesavailable, source_filesize, bytesavailable, ismarked]
    cases hs : f.seekable <;> exact ⟨rfl, rfl, rfl, rfl⟩

private def shortDelimitedWorld : BufferWorld :=
  { counterexampleWorld with
    outputBytes := fun heap _ => heap.2
    writeView := fun _ bytes => modify fun heap => (heap.1, heap.2 ++ bytes.take 1) }

private def shortDelimitedHeap : shortDelimitedWorld.Heap :=
  (({ defaultBufferState with
      data := [0x61, 0x62, 0x0a, 0x63]
      isMemory := true
      readable := true
      seekable := true
      size := i 4
      maxsize := i 4 },
    defaultBufferState), [])

theorem readUntilSpec_refuted : ¬ ReadUntilSpec := by
  intro h
  have hv : worldValid shortDelimitedWorld shortDelimitedHeap false := by
    change stateInvariant shortDelimitedHeap.1.1
    unfold stateInvariant
    decide
  have hb := (h shortDelimitedWorld shortDelimitedHeap false true hv rfl 0x0a false ()).2.1
  have hbad : ¬ shortDelimitedWorld.outputBytes
      (worldState (worldCopyuntil shortDelimitedWorld true false (counterexampleByte 0x0a)
        false ()) shortDelimitedHeap) true =
      shortDelimitedWorld.outputBytes shortDelimitedHeap true ++
        untilSpec (available (worldSnapshot shortDelimitedWorld shortDelimitedHeap false)) 0x0a false := by
    decide +kernel
  exact hbad hb



private def paddingStorageWorld : BufferWorld :=
  { counterexampleWorld with
    getIndex := fun _ _ => throw (.errorException "PaddingError")
    getIndexU := fun _ _ => throw (.errorException "PaddingError") }

private def paddingReadWorld : BufferWorld :=
  { paddingStorageWorld with
    readInto := fun _ vec =>
      if vec.isEmpty then pure vec else throw (.errorException "PaddingError") }

private def paddingReadHeap : paddingReadWorld.Heap :=
  (({ defaultBufferState with
      data := List.replicate 8 0
      readable := true
      seekable := true
      size := i 8
      maxsize := i 8 },
    defaultBufferState), [])

private instance : DecidableEq paddingReadWorld.Vector :=
  inferInstanceAs (DecidableEq (List UInt8))

theorem readPaddingError_proven :
    worldResult (worldRead paddingReadWorld false 1) paddingReadHeap =
      .error (.errorException "PaddingError") ∧
    worldResult (worldReadAll paddingReadWorld false) paddingReadHeap =
      .error (.errorException "PaddingError") := by
  constructor <;> decide +kernel



private theorem readAllRoute (w : BufferWorld) (heap : w.Heap) (ref : w.Ref) :
    (worldReadAll w ref).run heap =
      allocatedReadOutcome w heap ref (source_bytesavailable (worldSnapshot w heap ref)) := by
  have hf : fieldsBytesavailable (w.fields heap ref) =
      source_bytesavailable (worldSnapshot w heap ref) := by
    simp only [fieldsBytesavailable, source_bytesavailable, worldSnapshot,
      JuliaLean.Derived.Topic3.Group5.iobufferCoreAdd,
      JuliaLean.Derived.Topic3.Group5.iobufferCoreSub]
    rfl
  simp only [worldReadAll, source_readavailable, source_read_all, worldAccess, EStateM.run,
    Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, Pure.pure, EStateM.pure,
    hf, allocatedReadOutcome]
  cases worldAllocateVector w (source_bytesavailable (worldSnapshot w heap ref)) heap <;> rfl

private theorem readCountedRoute (w : BufferWorld) (heap : w.Heap) (ref : w.Ref)
    (n : Int) (hn : 0 ≤ n) :
    (worldRead w ref n).run heap =
      allocatedReadOutcome w heap ref (i (min n (source_bytesavailable (worldSnapshot w heap ref)).val)) := by
  let count := min n (source_bytesavailable (worldSnapshot w heap ref)).val
  have hb := JuliaLean.Derived.Topic3.Group5.iobufferI64Bounds
    (source_bytesavailable (worldSnapshot w heap ref))
  have hr : IntTy.i64.min ≤ count ∧ count ≤ IntTy.i64.max := by
    change -2 ^ 63 ≤ count ∧ count ≤ 2 ^ 63 - 1
    dsimp only [count]
    omega
  have hc : toI count = .ok (i count) := by
    unfold toI JInt.convert
    rw [dif_pos hr]
    change Except.ok (⟨count, hr⟩ : I) = Except.ok (i count)
    apply congrArg Except.ok
    apply Subtype.ext
    exact (JuliaLean.wrapInt_of_inRange .i64 count hr).symm
  have hf : fieldsBytesavailable (w.fields heap ref) =
      source_bytesavailable (worldSnapshot w heap ref) := by
    simp only [fieldsBytesavailable, source_bytesavailable, worldSnapshot,
      JuliaLean.Derived.Topic3.Group5.iobufferCoreAdd,
      JuliaLean.Derived.Topic3.Group5.iobufferCoreSub]
    rfl
  simp only [worldRead, source_read_n, worldAccess, EStateM.run, Bind.bind, EStateM.bind,
    get, getThe, MonadStateOf.get, EStateM.get, Pure.pure, EStateM.pure, hf, ← show
      count = min n (source_bytesavailable (worldSnapshot w heap ref)).val from rfl, hc, liftIO]
  simp only [allocatedReadOutcome, EStateM.run]
  cases worldAllocateVector w (i count) heap <;> rfl


theorem ioBufferOperationsInBounds_proven : IOBufferOperationsInBounds :=
  JuliaLean.MemSafety.G1.ioBufferOperationsInBounds_proven



private theorem unsafeReadNotReadable (w : BufferWorld) (heap : w.Heap) (ref : w.Ref)
    (ptr : JuliaLean.base.pointer.Ptr Byte) (n : U)
    (hr : (w.fields heap ref).readable = false) :
    source_unsafe_read (worldAccess w) (worldReadBang w) ref ptr n heap =
      .error (.jl (.argumentError "read failed, IOBuffer is not readable")) heap := by
  simp only [source_unsafe_read, worldAccess, Bind.bind, EStateM.bind, get, getThe,
    MonadStateOf.get, EStateM.get, Pure.pure, EStateM.pure, hr, Bool.not_false, ite_true]
  rfl

private theorem readPermissionOfAllocated (w : BufferWorld) (laws : NativeReadSetup w)
    (heap : w.Heap) (ref : w.Ref) (n : I) (action : WorldM w w.Vector)
    (hr : (worldSnapshot w heap ref).readable = false)
    (ha : action.run heap = allocatedReadOutcome w heap ref n) :
    worldResult action heap = readPermissionOutcome w heap ref n ∧
    worldAfter w action heap ref = worldSnapshot w heap ref := by
  simp only [worldResult, worldAfter, worldState, ha, readPermissionOutcome, allocatedReadOutcome]
  cases halloc : (worldAllocateVector w n).run heap with
  | error error next => exact ⟨rfl, laws.allocationError heap ref n error next halloc⟩
  | ok vec next =>
    have hin := laws.allocated heap ref n vec next halloc
    have hcancel := laws.cancel next ref w.defaultCancel
    cases hc : (w.checkCancel w.defaultCancel).run next with
    | error error after =>
      simp only [worldState, hc] at hcancel
      have hx := laws.readInto next ref vec ((congrArg BufferState.readable hin).trans hr)
      simp only [hx, hc, true_and, hcancel, hin]
    | ok token after =>
      simp only [worldState, hc] at hcancel
      have hx := laws.readInto next ref vec ((congrArg BufferState.readable hin).trans hr)
      simp only [hx, hc, true_and, hcancel, hin]

theorem readWritePermissionErrors_proven : ReadWritePermissionErrors := by
  intro w laws precheck heap ref _
  dsimp only
  constructor
  · intro hw
    constructor
    · intro ptr count cancel
      have hpre := precheck heap ref cancel
      cases hc : (w.precheck cancel).run heap with
      | error error next =>
        have hx : (worldWrite w ref ptr count cancel).run heap = .error error next := by
          simp only [EStateM.run, worldWrite, source_unsafe_write, Bind.bind, EStateM.bind] at hc ⊢
          rw [hc]
        simpa only [worldResult, writePermissionOutcome, worldAfter, worldState, hx, hc, true_and]
          using hpre
      | ok value next =>
        simp only [worldState, hc] at hpre
        have hf : (w.fields next ref).writable = false := by
          change (worldSnapshot w next ref).writable = false
          rw [hpre, hw]
        have hx : (worldWrite w ref ptr count cancel).run heap =
            .error (.jl (.argumentError "ensureroom failed, IOBuffer is not writeable")) next := by
          simp only [EStateM.run] at hc
          simp only [EStateM.run, worldWrite, source_unsafe_write, Bind.bind, EStateM.bind, hc]
          simp only [source_ensureroom, source_ensureroom_reallocate, worldAccess, Bind.bind,
            EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, Pure.pure, EStateM.pure,
            hf, Bool.not_false, Bool.true_or, ite_true]
          rfl
        simp only [worldResult, writePermissionOutcome, worldAfter, worldState, hx, hc, hpre, and_self]
    · intro byte
      simp [worldResult, worldAfter, worldState, worldWriteByte_notWritable w heap ref byte hw]
  · intro hr
    have hb := JuliaLean.Derived.Topic3.Group5.iobufferWorldReadByteNotReadable w heap ref hr
    have hp := JuliaLean.Derived.Topic3.Group5.iobufferPeekNotReadable (worldSnapshot w heap ref) hr
    simp only [worldResult, worldAfter, worldState, resultOf, stateOf, hb, hp, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun n hn => readPermissionOfAllocated w laws heap ref _ _ hr (readCountedRoute w heap ref n hn)
    · exact (readPermissionOfAllocated w laws heap ref _ _ hr (readAllRoute w heap ref)).1
    · exact (readPermissionOfAllocated w laws heap ref _ _ hr (readAllRoute w heap ref)).2
    · intro dest
      have hlen := laws.length heap dest
      change (w.fields heap ref).readable = false at hr
      have hrun : (worldReadDefault w ref dest none).run heap =
          .error (.jl (.argumentError "read failed, IOBuffer is not readable")) heap := by
        simp only [EStateM.run] at hlen
        simp only [worldReadDefault, source_readbytes_default, source_readbytes_int, worldAccess,
          EStateM.run, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
          Pure.pure, EStateM.pure, hlen, hr, Bool.not_false, ite_true]
        rfl
      simp only [hrun, and_self]

private theorem closeResult (w : BufferWorld) (laws : WorldFieldLaws w)
    (heap : w.Heap) (ref : w.Ref)
    (h : worldResult (source_close (worldAccess w) w.storage ref) heap = .ok ()) :
    let before := if (w.fields heap ref).writable && !(w.fields heap ref).reinit
      then worldState (source_resize (worldAccess w) w.storage ref zero true) heap else heap
    worldAfter w (source_close (worldAccess w) w.storage ref) heap ref =
      { worldSnapshot w before ref with
        readable := false, writable := false, seekable := false, size := zero, maxsize := zero,
        ptr := one, mark := JuliaLean.base.int.lit .i64 (-1),
        offset := JuliaLean.base.int.neg_int (fieldsCompacted (w.fields before ref)) } := by
  have finish (before : w.Heap) :
      worldSnapshot w (w.setFields before ref
        { w.fields before ref with
          readable := false, writable := false, seekable := false,
          size := zero, maxsize := zero, ptr := one, mark := JuliaLean.base.int.lit .i64 (-1),
          offset := JuliaLean.base.int.neg_int (fieldsCompacted (w.fields before ref)) }) ref =
        { worldSnapshot w before ref with
          readable := false, writable := false, seekable := false,
          size := zero, maxsize := zero, ptr := one, mark := JuliaLean.base.int.lit .i64 (-1),
          offset := JuliaLean.base.int.neg_int (fieldsCompacted (w.fields before ref)) } := by
    simp only [worldSnapshot, laws.fields, laws.memoryType, laws.bytes]
  by_cases hd : ((w.fields heap ref).writable && !(w.fields heap ref).reinit) = true
  · cases hr : (source_resize (worldAccess w) w.storage ref zero true).run heap with
    | error error next =>
      simp only [worldResult, source_close, worldAccess, EStateM.run, Bind.bind, EStateM.bind,
        get, getThe, MonadStateOf.get, EStateM.get, Pure.pure, EStateM.pure, hd, ↓reduceIte] at h
      simp only [EStateM.run, worldAccess, Bind.bind, Pure.pure, get, getThe, MonadStateOf.get] at hr
      erw [hr] at h
      cases h
    | ok value next =>
      simp only [worldAfter, worldState, hr, hd, ↓reduceIte]
      simp only [source_close, worldAccess, EStateM.run, Bind.bind, EStateM.bind,
        get, getThe, MonadStateOf.get, EStateM.get, Pure.pure, EStateM.pure, hd, ↓reduceIte]
      simp only [EStateM.run, worldAccess, Bind.bind, Pure.pure, get, getThe, MonadStateOf.get] at hr
      erw [hr]
      exact finish next
  · simp only [worldAfter, worldState, source_close, worldAccess, EStateM.run, Bind.bind,
      EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, Pure.pure, EStateM.pure,
      hd, ite_false]
    exact finish heap

theorem closeMethodCorrect_proven : CloseMethodCorrect := by
  intro w laws heap ref _
  dsimp only
  intro h
  rw [closeResult w laws heap ref h]
  cases hd : ((w.fields heap ref).writable && !(w.fields heap ref).reinit) <;>
    simp [worldAfter, worldSnapshot, bufferFields, fieldsCompacted, hd,
      show zero = i 0 from rfl, show one = i 1 from rfl,
      show JuliaLean.base.int.lit .i64 (-1) = i (-1) from rfl]

theorem isopenCorrect_proven : IsopenCorrect := by
  intro w laws heap ref _
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [source_isopen, or_assoc]
  · simp [source_isopen, stateOf, source_closewrite, source_bytesavailable, EStateM.run,
      modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, or_assoc]
  · intro h
    rw [closeResult w laws heap ref h]
    simp only [source_isopen, source_bytesavailable]
    rfl

private def copylineMiddleWorld : BufferWorld :=
  { counterexampleWorld with
    dense := fun _ _ => true
    copyStream := fun (ref : Bool) (bytes : List UInt8) _ _ => fun heap =>
      let io := if ref then heap.1.2 else heap.1.1
      let next := { io with data := bytes, size := i bytes.length, ptr := i (bytes.length + 1) }
      if ref then .ok () ((heap.1.1, next), heap.2) else .ok () ((next, heap.1.2), heap.2)
    writeVector := fun (ref : Bool) (bytes : List UInt8) _ => fun heap =>
      let io := if ref then heap.1.2 else heap.1.1
      let p := (io.ptr.val - 1).toNat
      let next := { io with
        data := io.data.take p ++ bytes ++ io.data.drop (p + bytes.length)
        ptr := io.ptr + i bytes.length }
      if ref then .ok () ((heap.1.1, next), heap.2) else .ok () ((next, heap.1.2), heap.2) }

private def copylineMiddleOutput : BufferState :=
  { defaultBufferState with
    data := [0x51, 0x51, 0x51, 0x51], size := i 4, maxsize := i 4,
    writable := true, readable := true, seekable := true, isMemory := true }

private def copylineMiddleHeap : copylineMiddleWorld.Heap :=
  ((copylineMiddleOutput, { defaultBufferState with isMemory := true }), [])

theorem copylineMiddle_refuted : ¬ CopylineMiddle := by
  intro h
  have hv : worldValid copylineMiddleWorld copylineMiddleHeap false := by
    change stateInvariant copylineMiddleOutput
    unfold stateInvariant
    decide
  have he := h copylineMiddleWorld copylineMiddleHeap false [0x0a] hv rfl rfl rfl
    (show (i 1).val ≤ (i 4).val by decide) ()
  have hcopy : worldResult (worldCopylineBuffer copylineMiddleWorld false [0x0a] false ())
      copylineMiddleHeap = .ok false := by rfl
  have hwrite : worldResult (worldWriteBytes copylineMiddleWorld false [])
      copylineMiddleHeap = .ok (i 0) := by decide +kernel
  change (worldResult (worldCopylineBuffer copylineMiddleWorld false [0x0a] false ())
      copylineMiddleHeap).map _ =
    (worldResult (worldWriteBytes copylineMiddleWorld false []) copylineMiddleHeap).map _ at he
  rw [hcopy, hwrite] at he
  have hdata := congrArg (Except.map BufferState.data) he
  have hdiff : (Except.ok [0x0a, 0x51, 0x51, 0x51] : Except IOErr (List UInt8)) ≠
      .ok [0x51, 0x51, 0x51, 0x51] := by decide
  apply hdiff
  exact hdata


theorem memoryUsedSpanBounds {D : Type} (f : Fields D) (capacity : Nat)
    (hc : capacity < 2 ^ 63 - 1) (hs : f.size.val ≤ (capacity : Int))
    (ho : (fieldsOffset f).val ≤ f.size.val)
    (hp : (fieldsOffset f).val + 1 ≤ f.ptr.val ∧ f.ptr.val ≤ f.size.val + 1)
    (hm : 0 ≤ f.mark.val → (fieldsOffset f).val ≤ f.mark.val + f.offset.val)
    (first last : I) (hr : source_get_used_span f = .ok (first, last)) :
    1 ≤ first.val ∧ first.val ≤ last.val + 1 ∧ last.val ≤ capacity := by
  have hoff0 : 0 ≤ (fieldsOffset f).val := by
    rw [fieldsOffset, JuliaLean.Proofs.base.int.jmax_val]
    change 0 ≤ max 0 f.offset.val
    omega
  unfold source_get_used_span at hr
  split at hr
  · cases hr
    have ha : (JuliaLean.base.int.add (fieldsOffset f) one).val =
        (fieldsOffset f).val + 1 := by
      have hadd := JuliaLean.Derived.Topic3.Group5.iobufferAddOneValue
        (fieldsOffset f) (by omega)
      exact (JuliaLean.Proofs.base.int.add_int_val (fieldsOffset f) one).trans hadd
    rw [ha]
    omega
  · split at hr
    · rename_i hmark
      rw [JuliaLean.Proofs.base.int.lt_eq, decide_eq_true_eq] at hmark
      change -1 < f.mark.val at hmark
      rw [JuliaLean.Derived.Topic3.Group5.iobufferTranslateSeekPosition] at hr
      change Except.ok (JuliaLean.base.int.jmin f.ptr
        (clampToI (f.mark.val + f.offset.val + 1)), f.size) = _ at hr
      cases hr
      rw [JuliaLean.Proofs.base.int.jmin_val,
        JuliaLean.Derived.Topic3.Group5.iobufferClampToIValue]
      have hl := hm (by omega)
      omega
    · cases hr
      omega

private def zeroWriteBuffer : BufferState :=
  BufferState.mk [0] false false true true true false zero one one zero (i (-1))
private def zeroWriteHeap : counterexampleWorld.Heap :=
  ((zeroWriteBuffer, defaultBufferState), [41, 42])

private def zeroWriteStore (data : List UInt8) (byte : Byte) (index : U) :
    WorldM counterexampleWorld Unit := fun heap =>
  if 1 ≤ index.val ∧ index.val ≤ data.length then
    let next := { heap.1.1 with
      data := heap.1.1.data.set (index.val.toNat - 1) (counterexampleUInt8 byte) }
    .ok () ((next, heap.1.2), heap.2)
  else .error .outOfBounds heap

private def zeroWriteWorld : BufferWorld :=
  { counterexampleWorld with setIndexU := zeroWriteStore }

private def zeroWriteAfter : counterexampleWorld.Heap :=
  (({ zeroWriteBuffer with data := [41] }, defaultBufferState), [41, 42])

private def zeroWriteIndices : List Nat :=
  List.range ((JuliaLean.base.int.binop JuliaLean.base.int.sub (u 0) one).val.toNat + 1)

private theorem zeroWriteIndices_cons (tail : List Nat)
    (h : tail = List.range' 2 (2 ^ 64 - 2)) :
    zeroWriteIndices = 0 :: 1 :: tail := by
  subst tail
  unfold zeroWriteIndices
  rw [List.range_eq_range']
  have hn : ((JuliaLean.base.int.binop JuliaLean.base.int.sub (u 0) one).val.toNat + 1) =
      (2 ^ 64 - 2) + 1 + 1 := by decide
  rw [hn, List.range'_succ, List.range'_succ]

private def zeroWriteStep (k : Nat) (pointer : JuliaLean.base.pointer.Ptr Byte) :
    WorldM counterexampleWorld (ForInStep (JuliaLean.base.pointer.Ptr Byte)) := do
  zeroWriteStore [0] (← counterexampleWorld.load pointer (u 1))
    (JuliaLean.base.int.binop JuliaLean.base.int.add one
      (JuliaLean.base.int.lit .u64 (Int.ofNat k)))
  pure (.yield (pointerAdvance pointer))

private theorem zeroWriteTailError (tail : List Nat) :
    forIn (1 :: tail) (pointerAdvance viewGrowthPointer) zeroWriteStep zeroWriteAfter =
      .error .outOfBounds zeroWriteAfter := by
  rw [List.forIn_cons]
  rfl

private theorem zeroWriteLoopPrefix (tail : List Nat)
    (h : zeroWriteIndices = 0 :: 1 :: tail) :
    source_unsafe_write_vector zeroWriteStore (fun pointer =>
      counterexampleWorld.load pointer (u 1))
      (fun pointer => pure (pointerAdvance pointer)) [0] viewGrowthPointer one (u 0)
      zeroWriteHeap = .error .outOfBounds zeroWriteAfter := by
  unfold source_unsafe_write_vector
  change ((forIn zeroWriteIndices viewGrowthPointer zeroWriteStep : WorldM counterexampleWorld _) >>=
    fun _ => pure ()) zeroWriteHeap = _
  rw [h, List.forIn_cons]
  change (match zeroWriteStep 0 viewGrowthPointer zeroWriteHeap with
    | .ok (.done pointer) next => EStateM.Result.ok () next
    | .ok (.yield pointer) next =>
        match forIn (1 :: tail) pointer zeroWriteStep next with
        | .ok _ after => .ok () after
        | .error error after => .error error after
    | .error error next => .error error next) = _
  have hfirst : zeroWriteStep 0 viewGrowthPointer zeroWriteHeap =
      .ok (.yield (pointerAdvance viewGrowthPointer)) zeroWriteAfter := rfl
  rw [hfirst]
  change (match (forIn (1 :: tail) (pointerAdvance viewGrowthPointer) zeroWriteStep :
      WorldM counterexampleWorld _) zeroWriteAfter with
    | EStateM.Result.ok _ after => EStateM.Result.ok () after
    | EStateM.Result.error error after => EStateM.Result.error error after) = _
  rw [zeroWriteTailError]

private def zeroWriteAction : WorldM counterexampleWorld Unit :=
  source_unsafe_write_vector zeroWriteStore (fun pointer =>
    counterexampleWorld.load pointer (u 1))
    (fun pointer => pure (pointerAdvance pointer)) [0] viewGrowthPointer one (u 0)

private theorem zeroWriteLoop :
    zeroWriteAction zeroWriteHeap = .error .outOfBounds zeroWriteAfter := by
  unfold zeroWriteAction
  exact zeroWriteLoopPrefix _ (zeroWriteIndices_cons _ rfl)


private def zeroWriteCancel : counterexampleWorld.Cancel := ()

private def zeroWriteRef : counterexampleWorld.Ref := false



private def zeroWriteBugPrecheck : counterexampleWorld.Cancel →
    WorldM counterexampleWorld Unit := fun _ => zeroWriteAction

private theorem zeroWriteBugPrecheckError :
    zeroWriteBugPrecheck zeroWriteCancel zeroWriteHeap =
      .error .outOfBounds zeroWriteAfter := by
  change zeroWriteAction zeroWriteHeap = .error .outOfBounds zeroWriteAfter
  exact zeroWriteLoop

private def zeroWriteBugWorld : BufferWorld :=
  { zeroWriteWorld with precheck := zeroWriteBugPrecheck }

private theorem worldWritePrecheckError (w : BufferWorld) (heap next : w.Heap)
    (ref : w.Ref) (pointer : JuliaLean.base.pointer.Ptr Byte) (count : U)
    (cancel : w.Cancel) (error : IOErr)
    (hc : w.precheck cancel heap = .error error next) :
    worldResult (worldWrite w ref pointer count cancel) heap = .error error := by
  have hx : (worldWrite w ref pointer count cancel).run heap = .error error next := by
    simp only [EStateM.run, worldWrite, source_unsafe_write, Bind.bind, EStateM.bind] at hc ⊢
    rw [hc]
  simp only [worldResult, hx]

private theorem zeroWriteRun :
    worldResult (worldWrite zeroWriteBugWorld zeroWriteRef viewGrowthPointer (u 0)
      zeroWriteCancel) zeroWriteHeap = .error .outOfBounds :=
  worldWritePrecheckError zeroWriteBugWorld zeroWriteHeap zeroWriteAfter zeroWriteRef
    viewGrowthPointer (u 0) zeroWriteCancel .outOfBounds zeroWriteBugPrecheckError

theorem noOutOfBounds_refuted : ¬ NoOutOfBounds := by
  intro h
  have hv : worldValid zeroWriteBugWorld zeroWriteHeap zeroWriteRef := by
    change stateInvariant zeroWriteBuffer
    unfold stateInvariant
    decide
  have hp : zeroWriteBugWorld.validPointer zeroWriteHeap viewGrowthPointer (u 0) := by
    change 0 + 0 ≤ 2
    decide
  exact (h zeroWriteBugWorld zeroWriteHeap zeroWriteRef hv viewGrowthPointer (u 0)
    zeroWriteCancel hp).1 zeroWriteRun


private theorem viewGrowthReasonable (append : Bool) :
    ReasonableWorldAt counterexampleWorld (viewGrowthHeap append) false := by
  cases append <;>
    unfold ReasonableWorldAt ReasonableBufferState
      JuliaLean.Reasonable.ReasonableInt JuliaLean.Reasonable.ReasonableJInt <;> decide

private theorem viewGrowthPointerCountReasonable :
    ReasonablePointerCount viewGrowthPointer (u 5) := by
  unfold ReasonablePointerCount ReasonablePointer JuliaLean.Reasonable.ReasonableJInt
    JuliaLean.Reasonable.ReasonableInt
  decide

set_option maxRecDepth 10000 in
theorem writeAtPositionReasonable_refuted : ¬ WriteAtPositionReasonable := by
  intro h
  have contract := h counterexampleWorld (viewGrowthHeap false) false
    (viewGrowthValid false) (viewGrowthReasonable false) rfl rfl rfl
    viewGrowthPointer (u 5) () viewGrowthPointerCountReasonable (viewGrowthPointerValid false)
  have impossible := contract.1
  rw [viewGrowthRoomFails false] at impossible
  cases impossible

set_option maxRecDepth 10000 in
theorem appendWritesAtEndReasonable_refuted : ¬ AppendWritesAtEndReasonable := by
  intro h
  have contract := h counterexampleWorld (viewGrowthHeap true) false
    (viewGrowthValid true) (viewGrowthReasonable true) rfl rfl
    viewGrowthPointer (u 5) () viewGrowthPointerCountReasonable (viewGrowthPointerValid true)
  have impossible := contract.1
  rw [viewGrowthRoomFails true] at impossible
  cases impossible

set_option maxRecDepth 10000 in
theorem truncateSpecReasonable_refuted : ¬ TruncateSpecReasonable := by
  intro h
  have ran := (h counterexampleWorld (viewGrowthHeap false) false
    (viewGrowthValid false) (viewGrowthReasonable false) 5
    (by unfold JuliaLean.Reasonable.ReasonableInt; decide)).1
  have failed : worldResult (worldTruncate counterexampleWorld false 5) (viewGrowthHeap false) =
      .error (.jl (.methodError "get_used_span")) := by decide
  have expected : worldResult (worldTruncate counterexampleWorld false 5) (viewGrowthHeap false) =
      .ok false := by
    have hw : (worldSnapshot counterexampleWorld (viewGrowthHeap false) false).writable = true := rfl
    have hs : (worldSnapshot counterexampleWorld (viewGrowthHeap false) false).seekable = true := rfl
    have hm : (worldSnapshot counterexampleWorld (viewGrowthHeap false) false).maxsize.val = 8 := rfl
    simpa only [hw, hs, hm, Bool.true_eq_false, ite_false,
      show ¬ (5 : Int) < 0 by omega, show ¬ (5 : Int) > 8 by omega] using ran
  rw [failed] at expected
  cases expected

theorem writeReadRoundtripReasonable_refuted : ¬ WriteReadRoundtripReasonable := by
  intro h
  obtain ⟨_, hrun, _⟩ := h counterexampleWorld (viewGrowthHeap false) false
    (viewGrowthValid false) (viewGrowthReasonable false) rfl rfl rfl rfl rfl rfl
    viewGrowthPointer (u 5) () viewGrowthPointerCountReasonable (viewGrowthPointerValid false)
  rw [viewGrowthRoundtripFails] at hrun
  cases hrun

theorem pipeFIFOReasonable_refuted : ¬ PipeFIFOReasonable := by
  intro h
  let actions : List (WorldAction counterexampleWorld) := [.write viewGrowthPointer (u 5)]
  have hvalid : worldActionsValid counterexampleWorld false (viewGrowthHeap true) actions :=
    ⟨viewGrowthPointerValid true, trivial⟩
  have hreasonable : ReasonableWorldActions counterexampleWorld actions := by
    exact ⟨viewGrowthPointerCountReasonable, trivial⟩
  obtain ⟨_, _, hrun, _⟩ := h counterexampleWorld (viewGrowthHeap true) false
    (viewGrowthValid true) (viewGrowthReasonable true) rfl rfl rfl rfl
    actions hreasonable hvalid
  change worldResult (runWorldActions counterexampleWorld false [.write viewGrowthPointer (u 5)])
    (viewGrowthHeap true) = _ at hrun
  rw [viewGrowthFIFOFails] at hrun
  cases hrun

theorem maxsizeCapsWritesReasonable_refuted : ¬ MaxsizeCapsWritesReasonable := by
  intro h
  obtain ⟨_, hroom, _⟩ := h counterexampleWorld (viewGrowthHeap false) false
    (viewGrowthValid false) (viewGrowthReasonable false) rfl
    viewGrowthPointer (u 5) () viewGrowthPointerCountReasonable (viewGrowthPointerValid false)
  rw [viewGrowthRoomFails false] at hroom
  cases hroom

theorem positionBoundsAfterOperationsReasonable_refuted :
    ¬ PositionBoundsAfterOperationsReasonable :=
  fun h => truncateSpecReasonable_refuted h.2.2.1

set_option maxRecDepth 10000 in
theorem copylineMethodsReasonable_refuted : ¬ CopylineMethodsReasonable := by
  intro h
  have hin : worldValid copylinePriorWorld copylinePriorHeap false := by
    change stateInvariant copylinePriorInput
    unfold stateInvariant
    decide
  have hrin : ReasonableWorldAt copylinePriorWorld copylinePriorHeap false := by
    unfold ReasonableWorldAt ReasonableBufferState
      JuliaLean.Reasonable.ReasonableInt JuliaLean.Reasonable.ReasonableJInt
    decide
  have hout : worldValid copylinePriorWorld copylinePriorHeap true := by
    change stateInvariant copylinePriorOutput
    unfold stateInvariant
    decide
  have hrout : ReasonableWorldAt copylinePriorWorld copylinePriorHeap true := by
    unfold ReasonableWorldAt ReasonableBufferState
      JuliaLean.Reasonable.ReasonableInt JuliaLean.Reasonable.ReasonableJInt
    decide
  have contract :=
    (h copylinePriorWorld copylinePriorHeap false true hin hrin rfl false ()).2
  exact copylinePriorDiff (contract [] rfl hout hrout rfl)

set_option maxRecDepth 10000 in
theorem noOutOfBoundsReasonable_refuted : ¬ NoOutOfBoundsReasonable := by
  intro h
  have hv : worldValid zeroWriteBugWorld zeroWriteHeap zeroWriteRef := by
    change stateInvariant zeroWriteBuffer
    unfold stateInvariant
    decide
  have hr : ReasonableWorldAt zeroWriteBugWorld zeroWriteHeap zeroWriteRef := by
    unfold ReasonableWorldAt ReasonableBufferState
      JuliaLean.Reasonable.ReasonableInt JuliaLean.Reasonable.ReasonableJInt
    decide
  have hpc : ReasonablePointerCount viewGrowthPointer (u 0) := by
    unfold ReasonablePointerCount ReasonablePointer JuliaLean.Reasonable.ReasonableJInt

      JuliaLean.Reasonable.ReasonableInt
    decide
  have hp : zeroWriteBugWorld.validPointer zeroWriteHeap viewGrowthPointer (u 0) := by
    change 0 + 0 ≤ 2
    decide
  exact (h zeroWriteBugWorld zeroWriteHeap zeroWriteRef hv hr viewGrowthPointer (u 0)
    zeroWriteCancel hpc hp).1 zeroWriteRun
set_option maxRecDepth 10000 in
theorem takeReadOnlyReasonable_refuted : ¬ TakeReadOnlyReasonable := by
  intro h
  let io : BufferState :=
    { data := [0x41, 0x42, 0x43], isMemory := true, reinit := false, readable := true,
      writable := false, seekable := false, append := true, size := i 3,
      maxsize := i 10, ptr := i 1, offset := i 0, mark := i (-1) }
  let heap : counterexampleWorld.Heap := ((io, defaultBufferState), [])
  have hinv : worldValid counterexampleWorld heap false := by
    change stateInvariant io
    unfold stateInvariant
    decide
  have hr : ReasonableWorldAt counterexampleWorld heap false := by
    unfold ReasonableWorldAt ReasonableBufferState
      JuliaLean.Reasonable.ReasonableInt JuliaLean.Reasonable.ReasonableJInt
    decide
  obtain ⟨vector, htake, _⟩ := h counterexampleWorld heap false hinv hr rfl rfl rfl
  have hfail : worldResult (worldTake counterexampleWorld false) heap =
      .error (.errorException "Unreachable IOBuffer state") := by decide
  rw [hfail] at htake
  cases htake

set_option maxRecDepth 10000 in
theorem takeResetsReasonable_refuted : ¬ TakeResetsReasonable := by
  intro h
  let io : BufferState :=
    { data := [0x41, 0x42, 0x43], isMemory := true, reinit := false, readable := true,
      writable := false, seekable := true, append := false, size := i 3,
      maxsize := i 3, ptr := i 2, offset := i 0, mark := i (-1) }
  let heap : counterexampleWorld.Heap := ((io, defaultBufferState), [])
  have hinv : worldValid counterexampleWorld heap false := by
    change stateInvariant io
    unfold stateInvariant
    decide
  have hr : ReasonableWorldAt counterexampleWorld heap false := by
    unfold ReasonableWorldAt ReasonableBufferState
      JuliaLean.Reasonable.ReasonableInt JuliaLean.Reasonable.ReasonableJInt
    decide
  have htake : ∃ vector, worldResult (worldTake counterexampleWorld false) heap = .ok vector := by
    refine ⟨[0x41, 0x42, 0x43], ?_⟩
    decide
  have hreset := h counterexampleWorld heap false hinv hr rfl rfl htake
  have hposition :
      source_position (worldAfter counterexampleWorld (worldTake counterexampleWorld false)
        heap false) = i 1 := by decide
  rw [hposition] at hreset
  exact (show i 1 ≠ i 0 by decide) hreset

set_option maxRecDepth 10000 in
theorem truncateKeepsMarkReasonable_refuted : ¬ TruncateKeepsMarkReasonable := by
  intro h
  let io : BufferState :=
    { data := [0x61, 0x62, 0x63, 0x64, 0x65, 0x66], isMemory := true,
      reinit := false, readable := true, writable := true, seekable := true,
      append := false, size := i 6, maxsize := i 32, ptr := i 4,
      offset := i 0, mark := i 3 }
  let heap : counterexampleWorld.Heap := ((io, defaultBufferState), [])
  have hinv : worldValid counterexampleWorld heap false := by
    change stateInvariant io
    unfold stateInvariant
    decide
  have hr : ReasonableWorldAt counterexampleWorld heap false := by
    unfold ReasonableWorldAt ReasonableBufferState
      JuliaLean.Reasonable.ReasonableInt JuliaLean.Reasonable.ReasonableJInt
    decide
  have kept := h counterexampleWorld heap false hinv hr (by decide) 3
    (by unfold JuliaLean.Reasonable.ReasonableInt; decide) (by decide) (by decide)
  have lost : ismarked (worldAfter counterexampleWorld
      (worldTruncate counterexampleWorld false 3) heap false) = false := by decide
  rw [lost] at kept
  cases kept

set_option maxRecDepth 10000 in
theorem showPtrPositionReasonable_refuted : ¬ ShowPtrPositionReasonable := by
  intro h
  let io : BufferState :=
    { data := [0], isMemory := true, reinit := false, readable := true, writable := true,
      seekable := false, append := true, size := i 1, maxsize := i 8,
      ptr := i 1, offset := i (-1), mark := i (-1) }
  let heap : compactedShowWorld.Heap := ((io, defaultBufferState), [])
  have hinv : worldValid compactedShowWorld heap false := by
    change stateInvariant io
    unfold stateInvariant
    decide
  have hr : ReasonableWorldAt compactedShowWorld heap false := by
    unfold ReasonableWorldAt ReasonableBufferState
      JuliaLean.Reasonable.ReasonableInt JuliaLean.Reasonable.ReasonableJInt
    decide
  obtain ⟨_, value, hprinted, hval⟩ := h compactedShowWorld heap true false hinv hr
  have hactual :
      (compactedShowWorld.printed
        (worldState (worldShow compactedShowWorld true false) heap) true)[20]? =
        some (.integer (i 1)) := by
    rw [compactedShowPtr heap true false rfl]
    have hbyte : showArgumentByte (.integer
        (JuliaLean.base.int.sub (compactedShowWorld.fields heap false).ptr
          (fieldsOffset (compactedShowWorld.fields heap false)))) = 1 := by decide
    rw [hbyte]
    rfl
  rw [hactual] at hprinted
  have heq : i 1 = value := ShowArgument.integer.inj (Option.some.inj hprinted)
  have hpos : (source_position (worldSnapshot compactedShowWorld heap false)).val = 1 := by decide
  have hbad : (i 1).val ≠ (1 : Int) + 1 := by decide
  exact hbad (by simpa only [← heq, hpos] using hval)

theorem seekMethodsCorrectReasonable_refuted : ¬ SeekMethodsCorrectReasonable := by
  intro h
  have hr : ReasonableBufferState
      JuliaLean.Proofs.base.iobuffer.JuliaLean.Derived.Topic3.Group5.iobufferSeekendPipe := by
    unfold ReasonableBufferState JuliaLean.Reasonable.ReasonableInt
      JuliaLean.Reasonable.ReasonableJInt
    decide
  have he := h.2.2.2
    JuliaLean.Proofs.base.iobuffer.JuliaLean.Derived.Topic3.Group5.iobufferSeekendPipe
    JuliaLean.Proofs.base.iobuffer.JuliaLean.Derived.Topic3.Group5.iobufferSeekendPipeInvariant hr
  rw [JuliaLean.Proofs.base.iobuffer.JuliaLean.Derived.Topic3.Group5.iobufferSeekendPipePosition,
    JuliaLean.Proofs.base.iobuffer.JuliaLean.Derived.Topic3.Group5.iobufferSeekendPipeFilesize] at he
  omega

set_option maxRecDepth 10000 in
theorem readUntilSpecReasonable_refuted : ¬ ReadUntilSpecReasonable := by
  intro h
  have hv : worldValid shortDelimitedWorld shortDelimitedHeap false := by
    change stateInvariant shortDelimitedHeap.1.1
    unfold stateInvariant
    decide
  have hr : ReasonableWorldAt shortDelimitedWorld shortDelimitedHeap false := by
    unfold ReasonableWorldAt ReasonableBufferState
      JuliaLean.Reasonable.ReasonableInt JuliaLean.Reasonable.ReasonableJInt
    decide
  have hb := (h shortDelimitedWorld shortDelimitedHeap false true hv hr rfl 0x0a false ()).2.1
  have hbad : ¬ shortDelimitedWorld.outputBytes
      (worldState (worldCopyuntil shortDelimitedWorld true false (counterexampleByte 0x0a)
        false ()) shortDelimitedHeap) true =
      shortDelimitedWorld.outputBytes shortDelimitedHeap true ++
        untilSpec (available (worldSnapshot shortDelimitedWorld shortDelimitedHeap false)) 0x0a false := by
    decide +kernel
  exact hbad hb

set_option maxRecDepth 10000 in
theorem copylineMiddleReasonable_refuted : ¬ CopylineMiddleReasonable := by
  intro h
  have hv : worldValid copylineMiddleWorld copylineMiddleHeap false := by
    change stateInvariant copylineMiddleOutput
    unfold stateInvariant
    decide
  have hr : ReasonableWorldAt copylineMiddleWorld copylineMiddleHeap false := by
    unfold ReasonableWorldAt ReasonableBufferState
      JuliaLean.Reasonable.ReasonableInt JuliaLean.Reasonable.ReasonableJInt
    decide
  have he := h copylineMiddleWorld copylineMiddleHeap false [0x0a] hv hr rfl rfl rfl
    (show (i 1).val ≤ (i 4).val by decide) ()
  have hcopy : worldResult (worldCopylineBuffer copylineMiddleWorld false [0x0a] false ())
      copylineMiddleHeap = .ok false := by rfl
  have hwrite : worldResult (worldWriteBytes copylineMiddleWorld false [])
      copylineMiddleHeap = .ok (i 0) := by decide +kernel
  change (worldResult (worldCopylineBuffer copylineMiddleWorld false [0x0a] false ())
      copylineMiddleHeap).map _ =
    (worldResult (worldWriteBytes copylineMiddleWorld false []) copylineMiddleHeap).map _ at he
  rw [hcopy, hwrite] at he
  have hdata := congrArg (Except.map BufferState.data) he
  have hdiff : (Except.ok [0x0a, 0x51, 0x51, 0x51] : Except IOErr (List UInt8)) ≠
      .ok [0x51, 0x51, 0x51, 0x51] := by decide
  apply hdiff
  exact hdata



set_option maxRecDepth 10000 in
theorem takestringEqTakeReasonable_refuted : ¬ TakestringEqTakeReasonable := by
  intro h
  let io := _root_.JuliaLean.Derived.Topic6.Group1.group1MarkedPipe
  let heap : counterexampleWorld.Heap := ((io, defaultBufferState), [])
  have hinv : worldValid counterexampleWorld heap false := by
    change stateInvariant io
    unfold io _root_.JuliaLean.Derived.Topic6.Group1.group1MarkedPipe stateInvariant
    decide
  have hr : ReasonableWorldAt counterexampleWorld heap false := by
    change ReasonableBufferState io
    unfold ReasonableBufferState io JuliaLean.Reasonable.ReasonableInt
      JuliaLean.Reasonable.ReasonableJInt
    decide
  have htake : worldResult (worldTake counterexampleWorld false) heap =
      .ok [0x62, 0x63] := by decide
  obtain ⟨string, hs, hbytes⟩ := h counterexampleWorld heap false hinv hr rfl
    [0x62, 0x63] htake
  have hstring : worldResult (worldTakestring counterexampleWorld false) heap =
      .ok [0x61, 0x62, 0x63] := by decide
  rw [hstring] at hs
  have hs' : string = [0x61, 0x62, 0x63] := (Except.ok.inj hs).symm
  subst string
  exact (show ([0x61, 0x62, 0x63] : List UInt8) ≠ [0x62, 0x63] by decide) hbytes

set_option maxRecDepth 10000 in
theorem readUntilUnreadableReasonable_refuted : ¬ ReadUntilUnreadableReasonable := by
  intro h
  let input := _root_.JuliaLean.Derived.Topic6.Group1.group1UnreadableInput
  let output := _root_.JuliaLean.Derived.Topic6.Group1.group1EmptyOutput
  let heap : counterexampleWorld.Heap := ((input, output), [])
  have hinv : worldValid counterexampleWorld heap false := by
    change stateInvariant input
    unfold input
    unfold stateInvariant
    decide
  have hr : ReasonableWorldAt counterexampleWorld heap false := by
    change ReasonableBufferState input
    unfold ReasonableBufferState input JuliaLean.Reasonable.ReasonableInt
      JuliaLean.Reasonable.ReasonableJInt
    decide
  obtain ⟨message, hm⟩ := (h counterexampleWorld heap false true hinv hr rfl
    (counterexampleByte 0x0a) false ()).1
  have hok : worldResult
      (worldCopyuntil counterexampleWorld true false (counterexampleByte 0x0a) false ()) heap =
        .ok true := by decide +kernel
  rw [hok] at hm
  cases hm

set_option maxRecDepth 10000 in
theorem copylineAtEndReasonable_refuted : ¬ CopylineAtEndReasonable := by
  intro h
  have hout : worldValid copylinePriorWorld copylinePriorHeap true := by
    change stateInvariant copylinePriorOutput
    unfold stateInvariant
    decide
  have hrout : ReasonableWorldAt copylinePriorWorld copylinePriorHeap true := by
    unfold ReasonableWorldAt ReasonableBufferState
      JuliaLean.Reasonable.ReasonableInt JuliaLean.Reasonable.ReasonableJInt
    decide
  exact copylinePriorDiff
    (h copylinePriorWorld copylinePriorHeap true [] hout hrout rfl (Or.inr rfl) ())

theorem pipeBufferMaxsizeIntegerReasonable_refuted :
    ¬ PipeBufferMaxsizeIntegerReasonable := by
  intro h
  obtain ⟨io, hio⟩ := h .i32 1
    (by unfold JuliaLean.Reasonable.ReasonableInt; decide)
    (by decide) (by decide) (by decide) (by decide)
  have herror : runPipeBufferMaxsize .i32 1 = .error .typeError := by decide
  rw [herror] at hio
  cases hio

theorem copyObservableContractReasonable_refuted :
    ¬ CopyObservableContractReasonable := by
  intro h
  let b : BufferState :=
    { data := [0x41, 0x42], isMemory := true, reinit := false, readable := true,
      writable := false, seekable := true, append := false, size := ⟨0, by decide⟩,
      maxsize := ⟨2, by decide⟩, ptr := ⟨1, by decide⟩, offset := ⟨0, by decide⟩,
      mark := ⟨-1, by decide⟩ }
  let similar : List UInt8 → I → Except IOErr (List UInt8) :=
    fun _ n => .ok (List.replicate n.val.toNat 0)
  let copied : BufferState :=
    { newBuf b.data b.isMemory b.readable b.writable b.seekable b.append b.maxsize with
      offset := b.offset, ptr := b.ptr, mark := b.mark }
  have hr : ReasonableBufferState b := by
    unfold ReasonableBufferState b JuliaLean.Reasonable.ReasonableInt
      JuliaLean.Reasonable.ReasonableJInt
    decide
  have hsimilar : ∀ len bytes, similar b.data len = .ok bytes →
      bytes.length = len.val.toNat := by
    intro len bytes hs
    simp [similar] at hs
    cases hs
    simp
  have hc : copyModel similar b = .ok copied := by rfl
  have hcopy := h b similar copied hr hsimilar (by simp [b]) hc
  rcases hcopy with ⟨_, _, _, _, _, _, _, hread⟩
  rcases hread (by simp [b]) (by simp [b]) with ⟨_, _, _, _, _, havail⟩
  have hbavail : available b = [] := by decide
  have hcavail : available copied = [0x41, 0x42] := by decide
  rw [hbavail, hcavail] at havail
  cases havail


private def invariantBugPrecheck : counterexampleWorld.Cancel →
    WorldM counterexampleWorld Unit := fun _ =>
  modify fun heap => (({ heap.1.1 with mark := i 100 }, heap.1.2), heap.2)

private def invariantBugWorld : BufferWorld :=
  { zeroWriteWorld with precheck := invariantBugPrecheck }

set_option maxRecDepth 10000 in
theorem invariantHoldsReasonable_refuted : ¬ InvariantHoldsReasonable := by
  intro h
  let p : JuliaLean.base.pointer.Ptr Byte := ⟨JuliaLean.base.pointer.u64 0⟩
  have hv : worldValid invariantBugWorld zeroWriteHeap false := by
    change stateInvariant zeroWriteBuffer
    unfold stateInvariant
    decide
  have hr : ReasonableWorldAt invariantBugWorld zeroWriteHeap false := by
    change ReasonableBufferState zeroWriteBuffer
    unfold ReasonableBufferState zeroWriteBuffer JuliaLean.Reasonable.ReasonableInt
      JuliaLean.Reasonable.ReasonableJInt
    decide
  have hpc : ReasonablePointerCount p (u 1) := by
    unfold ReasonablePointerCount ReasonablePointer p JuliaLean.Reasonable.ReasonableJInt
      JuliaLean.Reasonable.ReasonableInt
    decide
  have hp : invariantBugWorld.validPointer zeroWriteHeap p (u 1) := by
    change 0 + 1 ≤ 2
    decide
  have result : worldResult (worldWrite invariantBugWorld false p (u 1) ())
      zeroWriteHeap = .ok (i 1) := by decide +kernel
  have bad : ¬ stateInvariant
      (worldAfter invariantBugWorld (worldWrite invariantBugWorld false p (u 1) ())
        zeroWriteHeap false) := by
    unfold stateInvariant
    decide +kernel
  exact bad (((h invariantBugWorld zeroWriteHeap false hv hr).2.2.2.2.1
    p (u 1) () hpc hp).1 (i 1) result)

section IOBufferInputTiers

open JuliaLean JuliaLean.base.iobuffer JuliaLean.Reasonable



private def tierHookBuffer : BufferState :=
  { data := [0x41, 0x42], isMemory := false, reinit := false,
    readable := true, writable := true, seekable := true, append := false,
    size := i 2, maxsize := i 2, ptr := i 1, offset := i 0, mark := i (-1) }

private def tierHookHeap : counterexampleWorld.Heap :=
  ((tierHookBuffer, defaultBufferState), [])

private def tierHookAt (index : Nat) : WorldM counterexampleWorld Byte := fun heap =>
  let byte := counterexampleByte (heap.1.1.data.getD (index - 1) 0)
  let next := { heap.1.1 with data := heap.1.1.data.set 1 0x58, mark := i 3 }
  .ok byte ((next, heap.1.2), heap.2)

private def tierHookByteWorld : BufferWorld :=
  { counterexampleWorld with
    getIndex := fun _ index => tierHookAt index.val.toNat
    getIndexU := fun _ index => tierHookAt index.val.toNat }

private def tierHookReadBang (_ : Unit) (data : List UInt8) (start : I) (count : U) :
    WorldM counterexampleWorld Unit :=
  source_unsafe_read_vector
    (fun first index => pure (JuliaLean.base.int.binop JuliaLean.base.int.sub
      (JuliaLean.base.int.binop JuliaLean.base.int.add first index) (i 1)))
    (fun _ index => tierHookAt index.val.toNat)
    (fun (_ : Unit) byte index => modify fun heap =>
      (heap.1, heap.2.set (index.val.toNat - 1) (counterexampleUInt8 byte)))
    () data start count

private def tierHookReadInto (ref : Bool) (vector : List UInt8) :
    WorldM counterexampleWorld (List UInt8) := do
  modify fun heap => (heap.1, vector)
  source_unsafe_read (worldAccess tierHookByteWorld) tierHookReadBang
    ref () (u vector.length)
  pure (← get).2

private def tierHookWorld : BufferWorld :=
  { tierHookByteWorld with readInto := tierHookReadInto }

private def tierHookAfterByte : counterexampleWorld.Heap :=
  (({ tierHookBuffer with data := [0x41, 0x58], ptr := i 2, mark := i 3 },
    defaultBufferState), [])

private def tierHookAfterAll : counterexampleWorld.Heap :=
  (({ tierHookBuffer with data := [0x41, 0x58], ptr := i 3, mark := i 3 },
    defaultBufferState), [0x41, 0x58])

private theorem tierHookValid : worldValid tierHookWorld tierHookHeap false := by
  change stateInvariant tierHookBuffer
  unfold stateInvariant
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

private theorem tierHookReasonable : ReasonableWorldAt tierHookWorld tierHookHeap false := by
  change ReasonableBufferState tierHookBuffer
  unfold ReasonableBufferState
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem tierHookByteRun :
    (worldReadByte tierHookWorld false).run tierHookHeap =
      .ok (counterexampleByte 0x41) tierHookAfterByte := by
  exact (worldReadByte_outcome tierHookWorld tierHookHeap false).trans rfl

private theorem tierHookByteAfter :
    worldAfter tierHookWorld (worldReadByte tierHookWorld false) tierHookHeap false =
      tierHookAfterByte.1.1 := by
  simp only [worldAfter, worldState, tierHookByteRun]
  all_goals rfl

private theorem tierHookBadInvariant : ¬ stateInvariant tierHookAfterByte.1.1 := by
  intro h
  rcases h with ⟨_, _, _, _, _, _, _, hmark, _, _, _⟩
  have impossible : (3 : Int) ≤ 2 := hmark (by decide)
  omega

private theorem tierHookAllocate :
    (worldAllocateVector tierHookWorld (i 2)).run tierHookHeap =
      .ok [0, 0] tierHookHeap := by
  rfl

private theorem tierHookReadIntoRun :
    tierHookReadInto false [0, 0] tierHookHeap =
      .ok [0x41, 0x58] tierHookAfterAll := by
  rfl

private theorem tierHookAllRun :
    (worldReadAll tierHookWorld false).run tierHookHeap =
      .ok [0x41, 0x58] tierHookAfterAll := by
  refine (readAllRoute tierHookWorld tierHookHeap false).trans ?_
  change allocatedReadOutcome tierHookWorld tierHookHeap false (i 2) = _
  unfold allocatedReadOutcome
  rw [tierHookAllocate]
  all_goals exact tierHookReadIntoRun

private def tierZeroPipe : BufferState :=
  { data := [0], isMemory := false, reinit := false,
    readable := true, writable := true, seekable := false, append := true,
    size := i 1, maxsize := i 0, ptr := i 1, offset := i 0, mark := i (-1) }

private def tierZeroPipeHeap : counterexampleWorld.Heap :=
  ((tierZeroPipe, defaultBufferState), [])

private def tierNullPointer : JuliaLean.base.pointer.Ptr Byte :=
  ⟨JuliaLean.base.pointer.u64 0⟩

private theorem tierZeroPipeValid :
    worldValid counterexampleWorld tierZeroPipeHeap false := by
  change stateInvariant tierZeroPipe
  unfold stateInvariant
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

private theorem tierZeroPipeReasonable :
    ReasonableWorldAt counterexampleWorld tierZeroPipeHeap false := by
  change ReasonableBufferState tierZeroPipe
  unfold ReasonableBufferState
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem tierNullZeroReasonable :
    ReasonablePointerCount tierNullPointer (u 0) := by
  exact ⟨by unfold ReasonablePointer; decide, by decide⟩

private theorem tierNullZeroValid :
    counterexampleWorld.validPointer tierZeroPipeHeap tierNullPointer (u 0) := by
  change (0 : Nat) + 0 ≤ 0
  decide

private theorem tierZeroPipeWriteFails :
    worldWrite counterexampleWorld false tierNullPointer (u 0) () tierZeroPipeHeap =
      .error (.jl (.methodError "get_used_span")) tierZeroPipeHeap := by
  rfl

private def tierMark (ref : Bool) : WorldM counterexampleWorld I := fun heap =>
  let io := if ref then heap.1.2 else heap.1.1
  let saved := source_position io
  .ok saved (counterexampleWorld.setFields heap ref { bufferFields io with mark := saved })

private def tierReset (ref : Bool) : WorldM counterexampleWorld I := fun heap =>
  let io := if ref then heap.1.2 else heap.1.1
  .ok io.mark (counterexampleWorld.setFields heap ref
    { bufferFields io with ptr := io.mark + io.offset + i 1, mark := i (-1) })

private theorem tierResetPosition (io : BufferState) :
    source_position { io with ptr := io.mark + io.offset + i 1, mark := i (-1) } =
      io.mark := by
  apply Subtype.ext
  change wrapInt .i64
    (wrapInt .i64 (wrapInt .i64 (wrapInt .i64 (io.mark.val + io.offset.val) + 1)
      - io.offset.val) - 1) = io.mark.val
  simp only [JuliaLean.Proofs.base.int.wrapInt_sub_left,
    JuliaLean.Proofs.base.int.wrapInt_add_left]
  rw [show io.mark.val + io.offset.val + 1 - io.offset.val - 1 = io.mark.val by omega]
  exact wrapInt_of_inRange .i64 io.mark.val io.mark.property

private theorem tierMarkLaw :
    ∀ heap ref, worldValid counterexampleWorld heap ref →
      worldResult (tierMark ref) heap =
        .ok (source_position (worldSnapshot counterexampleWorld heap ref)) ∧
      (worldAfter counterexampleWorld (tierMark ref) heap ref).mark =
        source_position (worldSnapshot counterexampleWorld heap ref) := by
  intro heap ref _
  cases ref <;> exact ⟨rfl, rfl⟩

private theorem tierResetLaw :
    ∀ heap ref, worldValid counterexampleWorld heap ref →
      ismarked (worldSnapshot counterexampleWorld heap ref) = true →
      worldResult (tierReset ref) heap =
        .ok (worldSnapshot counterexampleWorld heap ref).mark ∧
      source_position (worldAfter counterexampleWorld (tierReset ref) heap ref) =
        (worldSnapshot counterexampleWorld heap ref).mark := by
  intro heap ref _ _
  cases ref
  · exact ⟨rfl, tierResetPosition heap.1.1⟩
  · exact ⟨rfl, tierResetPosition heap.1.2⟩

private theorem tierZeroPipeMarkFails :
    worldResult (do
      let accepted ← worldWrite counterexampleWorld false tierNullPointer (u 0)
        counterexampleWorld.defaultCancel
      let _ ← tierMark false
      pure accepted) tierZeroPipeHeap = .error (.jl (.methodError "get_used_span")) := by
  simp only [worldResult, EStateM.run, Bind.bind, EStateM.bind]
  have hw := tierZeroPipeWriteFails
  change worldWrite counterexampleWorld false tierNullPointer (u 0)
    counterexampleWorld.defaultCancel tierZeroPipeHeap = _ at hw
  rw [hw]

/-! ## New reasonable-input tiers -/

def PipeMarkResetReasonable : Prop :=
  ∀ w : BufferWorld, ∀ (markMethod resetMethod : w.Ref → WorldM w I),
    (∀ heap ref, worldValid w heap ref →
      worldResult (markMethod ref) heap = .ok (source_position (worldSnapshot w heap ref)) ∧
      (worldAfter w (markMethod ref) heap ref).mark = source_position (worldSnapshot w heap ref)) →
    (∀ heap ref, worldValid w heap ref → ismarked (worldSnapshot w heap ref) = true →
      worldResult (resetMethod ref) heap = .ok (worldSnapshot w heap ref).mark ∧
      source_position (worldAfter w (resetMethod ref) heap ref) = (worldSnapshot w heap ref).mark) →
    ∀ heap ref, worldValid w heap ref → ReasonableWorldAt w heap ref →
      let io := worldSnapshot w heap ref
      io.seekable = false → io.readable = true → io.writable = true → io.append = true →
      ∀ pointer count, ReasonablePointerCount pointer count →
        w.validPointer heap pointer count → ∀ actions, ReasonableInt actions.length →
        ReasonableWorldActions w actions →
        let markAction : WorldM w I := do
          let accepted ← worldWrite w ref pointer count w.defaultCancel
          let _ ← markMethod ref
          pure accepted
        worldActionsValid w ref (worldState markAction heap) actions →
        ∃ beforeCount, worldResult markAction heap = .ok beforeCount ∧
          let markedHeap := worldState markAction heap
          let marked := worldSnapshot w markedHeap ref
          let afterHeap := worldState (runWorldActions w ref actions) markedHeap
          ∃ observed writes,
            worldResult (runWorldActions w ref actions) markedHeap = .ok (observed, writes) ∧
            worldResult (resetMethod ref) afterHeap = .ok marked.mark ∧
            available (worldAfter w (resetMethod ref) afterHeap ref) =
              available io ++
                (w.pointerBytes heap pointer count.val.toNat).take beforeCount.val.toNat ++ writes

theorem PipeMarkResetReasonable_weaken : PipeMarkReset → PipeMarkResetReasonable := by
  intro h w markMethod resetMethod hm hr heap ref hv _
  dsimp only
  intro hs hread hw ha pointer count _ hp actions _ _ hvactions
  apply h w markMethod resetMethod hm hr heap ref hv hs hread hw ha
    pointer count hp actions hvactions

def ReadSpecReasonable : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref → ReasonableWorldAt w heap ref →
    let io := worldSnapshot w heap ref
    io.readable = true →
    (∀ n : Int, ReasonableInt n → 0 ≤ n →
      let count := i (min n (source_bytesavailable io).val)
      let action := worldRead w ref n
      action.run heap = allocatedReadOutcome w heap ref count ∧
      readVectorObservation w heap ref count action) ∧
    (available io = [] → worldResult (worldReadByte w ref) heap = .error .eofError ∧
      resultOf source_peek_uint8 io = .error .eofError) ∧
    (∀ byte rest, available io = byte :: rest →
      (match w.getIndex (w.fields heap ref).data io.ptr heap with
      | .error error next => (worldReadByte w ref).run heap = .error error next
      | .ok value next =>
        (worldReadByte w ref).run heap = .ok value
          (w.setFields next ref { w.fields next ref with ptr := io.ptr + i 1 }) ∧
        value = JuliaLean.base.int.lit .u8 byte.toNat ∧
        available (worldAfter w (worldReadByte w ref) heap ref) = rest) ∧
      resultOf source_peek_uint8 io = .ok byte ∧ stateOf source_peek_uint8 io = io) ∧
    (∀ dest (n : I), ReasonableInt (w.vectorBytes heap dest).length →
      ReasonableJInt n → 0 ≤ n.val →
      readBytesObservation w heap ref dest (imin n (source_bytesavailable io))
        (worldReadBytes w ref dest n)) ∧
    (∀ dest, ReasonableInt (w.vectorBytes heap dest).length →
      readBytesObservation w heap ref dest
        (imin (i (w.vectorBytes heap dest).length) (source_bytesavailable io))
        (worldReadDefault w ref dest none)) ∧
    (∀ {N : Type} (length : w.Vector → WorldM w N) (toInt : N → WorldM w I)
      dest requested error, ReasonableInt (w.vectorBytes heap dest).length →
      worldResult (toInt requested) heap = .error error →
      worldResult (source_readbytes_default (worldAccess w) length toInt w.vectorLength
        w.vectorResize w.vectorBounds w.vectorPointer (worldReadBang w) ref dest (some requested)) heap =
          .error error)

theorem ReadSpecReasonable_weaken : ReadSpec → ReadSpecReasonable := by
  intro h w heap ref hv _
  dsimp only
  intro hr
  apply And.intro
  · intro n _ hn
    apply (h w heap ref hv hr).1 n hn
  · apply And.intro
    · apply (h w heap ref hv hr).2.1
    · apply And.intro
      · apply (h w heap ref hv hr).2.2.1
      · apply And.intro
        · intro dest n _ _ hn
          apply (h w heap ref hv hr).2.2.2.1 dest n hn
        · apply And.intro
          · intro dest _
            apply (h w heap ref hv hr).2.2.2.2.1 dest
          · intro N length toInt dest requested error _ herr
            apply (h w heap ref hv hr).2.2.2.2.2 length toInt dest requested error herr

def ReadAvailableAndPeekCountsReasonable : Prop :=
  ∀ w : BufferWorld, ∀ heap ref, worldValid w heap ref → ReasonableWorldAt w heap ref →
    let io := worldSnapshot w heap ref
    io.readable = true →
      (let count := source_bytesavailable io
       let action := worldReadAll w ref
       action.run heap = allocatedReadOutcome w heap ref count ∧
       readVectorObservation w heap ref count action ∧
       (∀ vector after, action.run heap = .ok vector after →
         w.vectorBytes after vector = available io ∧
         source_bytesavailable (worldSnapshot w after ref) = i 0)) ∧
      (∀ n : Int, ReasonableInt n → 0 ≤ n →
        let count := i (min n (source_bytesavailable io).val)
        let action := worldRead w ref n
        action.run heap = allocatedReadOutcome w heap ref count ∧
        readVectorObservation w heap ref count action) ∧
      (∀ byte, available io = byte :: (available io).drop 1 →
        resultOf source_peek_uint8 io = .ok byte ∧ stateOf source_peek_uint8 io = io)

theorem ReadAvailableAndPeekCountsReasonable_weaken :
    ReadAvailableAndPeekCounts → ReadAvailableAndPeekCountsReasonable := by
  intro h w heap ref hv _
  dsimp only
  intro hr
  apply And.intro
  · apply (h w heap ref hv hr).1
  · apply And.intro
    · intro n _ hn
      apply (h w heap ref hv hr).2.1 n hn
    · apply (h w heap ref hv hr).2.2

/-! ## Reasonable-tier conclusions, followed by full conclusions

The `InvariantHolds`, `ReadSpec` and `ReadAvailableAndPeekCounts` refutations below are
statement/model diagnostics, not Julia defects: `tierHookAt` is a user `getindex` that assigns the
owning buffer's `mark` and rewrites a later backing byte. The statements quantify over every
`BufferWorld` without `WorldByteIndexLaw`, field-preservation laws for `precheck`, or a law tying
`readInto` to Base's `read!`, so these registry rows stay open. -/

theorem InvariantHoldsReasonable_refuted : ¬ InvariantHoldsReasonable := by
  intro h
  have hread := (h tierHookWorld tierHookHeap false tierHookValid
    tierHookReasonable).2.2.2.2.2.1
  have hresult : worldResult (worldReadByte tierHookWorld false) tierHookHeap =
      .ok (counterexampleByte 0x41) := by
    simp only [worldResult, tierHookByteRun]
  have hnext := hread (counterexampleByte 0x41) hresult
  rw [tierHookByteAfter] at hnext
  exact tierHookBadInvariant hnext

theorem PipeMarkResetReasonable_refuted : ¬ PipeMarkResetReasonable := by
  intro h
  obtain ⟨beforeCount, hrun, _⟩ :=
    h counterexampleWorld tierMark tierReset tierMarkLaw tierResetLaw
      tierZeroPipeHeap false tierZeroPipeValid tierZeroPipeReasonable
      rfl rfl rfl rfl tierNullPointer (u 0) tierNullZeroReasonable tierNullZeroValid
      [] (by decide) True.intro True.intro
  rw [tierZeroPipeMarkFails] at hrun
  cases hrun

theorem ReadSpecReasonable_refuted : ¬ ReadSpecReasonable := by
  intro h
  have hread := (h tierHookWorld tierHookHeap false tierHookValid
    tierHookReasonable rfl).2.2.1 (0x41 : UInt8) [0x42] rfl
  have hsuffix :
      available (worldAfter tierHookWorld (worldReadByte tierHookWorld false)
        tierHookHeap false) = [0x42] := hread.1.2.2
  rw [tierHookByteAfter] at hsuffix
  have different : ([0x58] : List UInt8) ≠ [0x42] := by decide
  exact different hsuffix

theorem ReadAvailableAndPeekCountsReasonable_refuted :
    ¬ ReadAvailableAndPeekCountsReasonable := by
  intro h
  have hread := (h tierHookWorld tierHookHeap false tierHookValid
    tierHookReasonable rfl).1.2.2 [0x41, 0x58] tierHookAfterAll tierHookAllRun
  have different : ([0x41, 0x58] : List UInt8) ≠ [0x41, 0x42] := by decide
  exact different hread.1

theorem InvariantHolds_refuted : ¬ InvariantHolds := by
  intro h
  apply InvariantHoldsReasonable_refuted
  apply InvariantHoldsReasonable_weaken h

theorem PipeMarkReset_refuted : ¬ PipeMarkReset := by
  intro h
  apply PipeMarkResetReasonable_refuted
  apply PipeMarkResetReasonable_weaken h

theorem ReadSpec_refuted : ¬ ReadSpec := by
  intro h
  apply ReadSpecReasonable_refuted
  apply ReadSpecReasonable_weaken h

theorem ReadAvailableAndPeekCounts_refuted : ¬ ReadAvailableAndPeekCounts := by
  intro h
  apply ReadAvailableAndPeekCountsReasonable_refuted
  apply ReadAvailableAndPeekCountsReasonable_weaken h

end IOBufferInputTiers

def entries : List Entry := [
  { id := "iobuffer-memory-read-shared-position", juliaFile := "base/iobuffer.jl",
    juliaFns := ["read(::GenericIOBuffer{Memory{UInt8}}, ::MultiByteBitNumberType)"],
    statement := "A successful multibyte read advances the reported position by sizeof(T), with native Int arithmetic, and preserves the shared byte storage and auxiliary state.",
    source := "base/iobuffer.jl:432-436",
    status := .proven, prop := ``SharedMemoryProofs.ReadAdvancesSharedPointer,
    thm := some ``SharedMemoryProofs.readAdvancesSharedPointer_proven },
  { id := "iobuffer-memory-peek-shared-state", juliaFile := "base/iobuffer.jl",
    juliaFns := ["peek(::GenericIOBuffer{Memory{UInt8}}, ::MultiByteBitNumberType)"],
    statement := "Peeking a multibyte value from a Memory-backed IOBuffer leaves its shared buffer fields and byte storage unchanged, including on read-permission and EOF errors.",
    source := "base/iobuffer.jl:418-430; base/subarray.jl:365-370",
    status := .proven, prop := ``SharedMemoryProofs.PeekPreservesSharedHeap,
    thm := some ``SharedMemoryProofs.peekPreservesSharedHeap_proven },
  { id := "iobuffers-invariant", juliaFile := "base/iobuffer.jl",
    juliaFns := ["position", "bytesavailable", "eof", "filesize", "write", "read(::GenericIOBuffer, ::Type{UInt8})", "seek", "skip", "truncate", "compact!", "take!", "closewrite", "close"],
    statement := "Valid states keep position between zero and logical size; bytesavailable is nonnegative, eof means no bytes remain, and seekable position plus bytesavailable equals filesize. Successful state-changing methods preserve the field invariant.", source := "invariant base/iobuffer.jl:55-93 (field comments)",
    status := .todo, prop := ``InvariantHolds,
    rprop := some ``InvariantHoldsReasonable, rweaken := some ``InvariantHoldsReasonable_weaken,
    notes := "The full PipeBuffer virtual-end overflow has no practical runtime reproduction; the reasonable-tier witness relies on a model callback introducing an invalid mark." },
  { id := "iobuffers-no-out-of-bounds", juliaFile := "base/iobuffer.jl",
    juliaFns := ["unsafe_write", "unsafe_read", "read(::GenericIOBuffer, ::Type{UInt8})", "peek", "compact!", "_resize!"],
    statement := "With a nonnegative maxsize, no operation on a reachable buffer reads or writes outside its memory.", source := "invariant base/iobuffer.jl:55-70",
    status := .refuted, prop := ``NoOutOfBounds, thm := some ``noOutOfBounds_refuted,
    rprop := some ``NoOutOfBoundsReasonable,
    rweaken := some ``NoOutOfBoundsReasonable_weaken, rstatus := .refuted,
    rthm := some ``noOutOfBoundsReasonable_refuted,
    issue := "see bugs/iobuffer-generic-zero-byte-write.yaml" },
  { id := "iobuffers-write-at-position", juliaFile := "base/iobuffer.jl",
    juliaFns := ["unsafe_write(::GenericIOBuffer, ::Ptr{UInt8}, ::UInt)", "ensureroom"],
    statement := "write on a seekable non-append IOBuffer overwrites from the position, writes min(n, maxsize - position) bytes and advances the position by that much.", source := "base/iobuffer.jl:173-180 (IOBuffer docstring: maxsize), 67-69",
    status := .refuted, prop := ``WriteAtPosition, thm := some ``writeAtPosition_native_refuted,
    rprop := some ``WriteAtPositionReasonable,
    rweaken := some ``WriteAtPositionReasonable_weaken, rstatus := .refuted,
    rthm := some ``writeAtPositionReasonable_refuted,
    issue := "see bugs/iobuffers-view-grow.yaml" },
  { id := "iobuffers-append-at-end", juliaFile := "base/iobuffer.jl",
    juliaFns := ["unsafe_write(::GenericIOBuffer, ::Ptr{UInt8}, ::UInt)", "PipeBuffer"],
    statement := "write on an append buffer adds min(n, maxsize - retained bytes) bytes at the end and leaves the position alone, also across compaction.", source := "base/iobuffer.jl:52-53 (append writes to size+1), 278 (PipeBuffer performs writes by appending)",
    status := .refuted, prop := ``AppendWritesAtEnd, thm := some ``appendWritesAtEnd_native_refuted,
    rprop := some ``AppendWritesAtEndReasonable,
    rweaken := some ``AppendWritesAtEndReasonable_weaken, rstatus := .refuted,
    rthm := some ``appendWritesAtEndReasonable_refuted,
    issue := "see bugs/iobuffers-view-grow.yaml" },
  { id := "iobuffers-write-read-roundtrip", juliaFile := "base/iobuffer.jl",
    juliaFns := ["IOBuffer(; maxsize)", "write", "seekstart", "read(::GenericIOBuffer)"],
    statement := "IOBuffer(maxsize=m), any writes, seekstart, read returns the first m bytes written.", source := "base/iobuffer.jl:180, 214-221 (maxsize docstring and example)",
    status := .refuted, prop := ``WriteReadRoundtrip, thm := some ``writeReadRoundtrip_native_refuted,
    rprop := some ``WriteReadRoundtripReasonable,
    rweaken := some ``WriteReadRoundtripReasonable_weaken, rstatus := .refuted,
    rthm := some ``writeReadRoundtripReasonable_refuted,
    issue := "see bugs/iobuffers-view-grow.yaml" },
  { id := "iobuffers-pipe-fifo", juliaFile := "base/iobuffer.jl",
    juliaFns := ["PipeBuffer", "write", "read(::GenericIOBuffer, ::Type{UInt8})", "read(::GenericIOBuffer, nb)", "read(::GenericIOBuffer)"],
    statement := "On a PipeBuffer, bytes read and still available equal the initially unread bytes plus bytes accepted by writes, preserving order under every interleaving.", source := "base/iobuffer.jl:272-283 (PipeBuffer behaves like a Unix pipe)",
    status := .refuted, prop := ``PipeFIFO, thm := some ``pipeFIFO_native_refuted,
    rprop := some ``PipeFIFOReasonable,
    rweaken := some ``PipeFIFOReasonable_weaken, rstatus := .refuted,
    rthm := some ``pipeFIFOReasonable_refuted,
    issue := "see bugs/iobuffers-view-grow.yaml" },
  { id := "iobuffers-pipe-mark-reset", juliaFile := "base/iobuffer.jl",
    rprop := some ``JuliaLean.Proofs.base.iobuffer.PipeMarkResetReasonable,
    rweaken := some ``JuliaLean.Proofs.base.iobuffer.PipeMarkResetReasonable_weaken,
    juliaFns := ["mark", "reset", "compact!", "get_used_span", "PipeBuffer"],
    statement := "On a PipeBuffer, reset after mark restores the marked position and makes every byte accepted by later writes available, even after reads and compaction.", source := "base/io.jl:1569-1606 (mark/reset docstrings); base/iobuffer.jl:44-46",
    status := .refuted, prop := ``PipeMarkReset, thm := some ``PipeMarkReset_refuted,
    rstatus := .refuted, rthm := some ``PipeMarkResetReasonable_refuted,
    issue := "see bugs/iobuffers-view-grow.yaml",
    notes := "A zero-byte write can throw MethodError(get_used_span) on a view-backed pipe before mark or reset runs." },
  { id := "iobuffers-seek", juliaFile := "base/iobuffer.jl",
    juliaFns := ["seek(::GenericIOBuffer, ::Integer)", "seekstart"],
    statement := "On the full documented offset/live-mark invariant, seek clamps Integer requests to Int and translates by the offset; physical endpoints and reported position use native wrapping Int arithmetic. Seekable buffers clamp to [0, filesize] when size + 1 fits; pipes accept exactly their retained mark and restore its position when size + 1 fits.", source := "base/iostream.jl:143-146; base/iobuffer.jl:496-523",
    status := .proven, prop := ``SeekSpec, thm := some ``JuliaLean.Derived.Topic3.Group5.IobuffersSeek_proven },
  { id := "iobuffers-skip", juliaFile := "base/iobuffer.jl",
    juliaFns := ["skip(::GenericIOBuffer, ::Integer)"],
    statement := "On the full documented offset/live-mark invariant, skip clamps Integer requests to Int. Nonnegative skip adds min(request, size + 1 - ptr) using native wrapping Int arithmetic; negative skip seeks to the widened, Int-clamped position + request and retains the pipe mark/error classification. Ordinary forward and backward position equations hold when the physical and logical ends fit.", source := "base/iostream.jl:198-202; base/iobuffer.jl:475-493,512-523",
    status := .proven, prop := ``SkipSpec, thm := some ``JuliaLean.Derived.Topic3.Group5.IobuffersSkip_proven },
  { id := "iobuffers-truncate", juliaFile := "base/iobuffer.jl",
    juliaFns := ["truncate(::GenericIOBuffer, ::Integer)"],
    statement := "truncate(io, n) throws ArgumentError exactly when not writable, not seekable, n < 0 or n > maxsize; otherwise the buffer holds its old bytes cut or zero-padded to n and position <= n.", source := "base/iobuffer.jl:558-593; truncate docstring (base/iostream.jl)",
    status := .refuted, prop := ``TruncateSpec, thm := some ``truncate_native_refuted,
    rprop := some ``TruncateSpecReasonable,
    rweaken := some ``TruncateSpecReasonable_weaken, rstatus := .refuted,
    rthm := some ``truncateSpecReasonable_refuted,
    issue := "see bugs/iobuffers-view-grow.yaml" },
  { id := "iobuffers-take", juliaFile := "base/iobuffer.jl",
    juliaFns := ["take!(::IOBuffer)"],
    statement := "take! on a writable IOBuffer returns all bytes (the unread bytes of a pipe) and leaves position, bytesavailable and filesize 0 and no mark.", source := "base/iobuffer.jl:716-718 (take! docstring)",
    status := .proven, prop := ``TakeSpec, thm := some ``takeSpec_proven },
  { id := "iobuffers-read", juliaFile := "base/iobuffer.jl",
    rprop := some ``JuliaLean.Proofs.base.iobuffer.ReadSpecReasonable,
    rweaken := some ``JuliaLean.Proofs.base.iobuffer.ReadSpecReasonable_weaken,
    juliaFns := ["read(::GenericIOBuffer, nb)", "readbytes!", "read(::GenericIOBuffer, ::Type{UInt8})", "peek(::GenericIOBuffer, ::Type{UInt8})"],
    statement := "read(io, n) and readbytes! return the next min(n, bytesavailable) bytes and advance by that much; read(io, UInt8) returns the next byte or throws EOFError; peek does not move.", source := "base/io.jl:1295-1330 (read and readbytes! docstrings)",
    status := .todo, prop := ``ReadSpec, thm := none,
    notes := "BufferWorld.readInto combines Base's transfer loop with user backing dispatch; callback-level laws cannot yet derive the byte guarantees without assuming them." },
  { id := "iobuffers-readuntil", juliaFile := "base/iobuffer.jl",
    juliaFns := ["readuntil(::IO, ::UInt8)", "copyuntil(::IO, ::GenericIOBuffer, ::UInt8)", "readline", "_copyline"],
    statement := "readuntil(io, d; keep) and readline(io; keep) return the bytes up to the delimiter (with it iff keep; readline also strips \\r\\n) and consume through the delimiter.", source := "base/io.jl:640-648 (copyuntil docstring), 719-728 (copyline docstring)",
    status := .refuted, prop := ``ReadUntilSpec, thm := some ``readUntilSpec_refuted,
    rprop := some ``ReadUntilSpecReasonable,
    rweaken := some ``ReadUntilSpecReasonable_weaken, rstatus := .refuted,
    rthm := some ``readUntilSpecReasonable_refuted,
    issue := "No direct duplicate found; #62417 (open, related); PR #48273 (merged, introduced); PR #63323 (merged, related). See bugs/copyuntil-bounded-iobuffer-drops-bytes.yaml.",
    notes := "copyuntil consumes through the delimiter even when the destination accepts only a prefix." },
  { id := "iobuffers-occursin", juliaFile := "base/iobuffer.jl",
    juliaFns := ["occursin(::UInt8, ::GenericIOBuffer)"],
    statement := "occursin(d, io) delegates to view and membership and propagates either error. Base's ordinary implementations test exactly the bytes available.", source := "base/iobuffer.jl:984-986",
    status := .proven, prop := ``OccursinSpec, thm := some ``occursinSpec_proven,
    notes := "The view observes the backing slice and membership tests that view, without a readability precondition." },
  { id := "iobuffers-take-closewrite", juliaFile := "base/iobuffer.jl",
    juliaFns := ["take!(::IOBuffer)", "closewrite(::GenericIOBuffer)"],
    statement := "take! on a readable IOBuffer that is not writable returns its contents (the unread bytes of a pipe).", source := "base/iobuffer.jl:716-718 (take! docstring)",
    status := .refuted, prop := ``TakeReadOnly, thm := some ``takeReadOnly_refuted,
    rprop := some ``TakeReadOnlyReasonable,
    rweaken := some ``TakeReadOnlyReasonable_weaken, rstatus := .refuted,
    rthm := some ``takeReadOnlyReasonable_refuted,
    issue := "none found (queries: Unreachable IOBuffer state, Unreachable IOBuffer, closewrite PipeBuffer take!, closewrite PipeBuffer)" },
  { id := "iobuffers-take-readonly-reset", juliaFile := "base/iobuffer.jl",
    juliaFns := ["take!(::IOBuffer)"],
    statement := "After take!(io) the IOBuffer is reset to its initial state (position 0).", source := "base/iobuffer.jl:716-718 (take! docstring: Afterwards, the IOBuffer is reset to its initial state)",
    status := .refuted, prop := ``TakeResets, thm := some ``takeResets_refuted,
    rprop := some ``TakeResetsReasonable,
    rweaken := some ``TakeResetsReasonable_weaken, rstatus := .refuted,
    rthm := some ``takeResetsReasonable_refuted,
    issue := "none found (queries: take! read-only IOBuffer, take! reset initial state)" },
  { id := "iobuffers-takestring-mark", juliaFile := "base/iobuffer.jl",
    juliaFns := ["takestring!(::IOBuffer)"],
    statement := "takestring!(io) returns the same bytes as String(take!(io)).", source := "base/iobuffer.jl:812-817 (takestring! docstring)",
    status := .refuted, prop := ``TakestringEqTake,
    thm := some ``JuliaLean.Derived.Topic6.Group1.IobuffersTakestringMark_refuted,
    rprop := some ``TakestringEqTakeReasonable,
    rweaken := some ``TakestringEqTakeReasonable_weaken, rstatus := .refuted,
    rthm := some ``takestringEqTakeReasonable_refuted,
    issue := "see bugs/iobuffers-takestring-mark.yaml" },
  { id := "iobuffers-readuntil-unreadable", juliaFile := "base/iobuffer.jl",
    juliaFns := ["copyuntil(::IO, ::GenericIOBuffer, ::UInt8)", "_copyline(::IO, ::GenericIOBuffer)"],
    statement := "readuntil and readline on an IOBuffer that is not readable throw ArgumentError, like read.", source := "base/iobuffer.jl:178 (read keyword restricts operations), 344-350",
    status := .refuted, prop := ``ReadUntilUnreadable,
    thm := some ``JuliaLean.Derived.Topic6.Group1.IobuffersReaduntilUnreadable_refuted,
    rprop := some ``ReadUntilUnreadableReasonable,
    rweaken := some ``ReadUntilUnreadableReasonable_weaken, rstatus := .refuted,
    rthm := some ``readUntilUnreadableReasonable_refuted,
    issue := "see bugs/iobuffers-readuntil-unreadable.yaml" },
  { id := "iobuffers-copyline-middle", juliaFile := "base/iobuffer.jl",
    juliaFns := ["copyline(::GenericIOBuffer, ::IO)"],
    statement := "copyline(out::IOBuffer, s; keep=false) into the middle of out writes the line without its newline.", source := "base/io.jl:724-728 (copyline docstring)",
    status := .refuted, prop := ``CopylineMiddle, thm := some ``copylineMiddle_refuted,
    rprop := some ``CopylineMiddleReasonable,
    rweaken := some ``CopylineMiddleReasonable_weaken, rstatus := .refuted,
    rthm := some ``copylineMiddleReasonable_refuted,
    issue := "see bugs/iobuffers-copyline-middle.yaml" },
  { id := "iobuffers-copyline-prior", juliaFile := "base/iobuffer.jl",
    juliaFns := ["copyline(::GenericIOBuffer, ::IO)"],
    statement := "copyline(out::IOBuffer, s; keep=false) at the end of out leaves the bytes already in out untouched.", source := "base/io.jl:718-728 (copyline docstring)",
    status := .refuted, prop := ``CopylineAtEnd,
    thm := some ``copylineAtEnd_native_refuted,
    rprop := some ``CopylineAtEndReasonable,
    rweaken := some ``CopylineAtEndReasonable_weaken, rstatus := .refuted,
    rthm := some ``copylineAtEndReasonable_refuted,
    issue := "see bugs/iobuffers-copyline-prior.yaml; JuliaLang/julia#64164" },
  { id := "iobuffers-pipebuffer-maxsize-type", juliaFile := "base/iobuffer.jl",
    juliaFns := ["PipeBuffer(data; maxsize)", "PipeBuffer(maxsize::Integer)"],
    statement := "PipeBuffer accepts maxsize of any Integer type, as documented.", source := "base/iobuffer.jl:276 (PipeBuffer docstring: maxsize::Integer)",
    status := .refuted, prop := ``PipeBufferMaxsizeInteger, thm := some ``JuliaLean.Derived.Topic6.Group1.IobuffersPipebufferMaxsizeType_refuted,
    rprop := some ``PipeBufferMaxsizeIntegerReasonable,
    rweaken := some ``PipeBufferMaxsizeIntegerReasonable_weaken,
    rstatus := .refuted, rthm := some ``pipeBufferMaxsizeIntegerReasonable_refuted,
    issue := "see bugs/iobuffers-pipebuffer-maxsize-type.yaml" },
  { id := "iobuffers-truncate-mark", juliaFile := "base/iobuffer.jl",
    juliaFns := ["truncate(::GenericIOBuffer, ::Integer)"],
    statement := "truncate(io, n) keeps a mark at a position <= n.", source := "base/iobuffer.jl:578 (comment: clear the mark if it points to data that has now been deleted)",
    status := .refuted, prop := ``TruncateKeepsMark, thm := some ``truncateKeepsMark_native_refuted,
    rprop := some ``TruncateKeepsMarkReasonable,
    rweaken := some ``TruncateKeepsMarkReasonable_weaken, rstatus := .refuted,
    rthm := some ``truncateKeepsMarkReasonable_refuted,
    issue := "see bugs/iobuffers-truncate-mark.yaml" },
  { id := "memsafety-iobuffer-operations", juliaFile := "base/iobuffer.jl",
    juliaFns := ["peek", "read", "take!", "get_used_span", "mark", "reset", "unsafe_takestring!", "takestring!", "_unsafe_take!"],
    statement := "The documented IOBuffer field invariant bounds the computed read pointer, take view, translated marked span, and both exact-size string copies.", source := "base/iobuffer.jl:55-93,406-448,661-673,758-859; JuliaLean.IOBuffers.reachable_inv",
    status := .proven, prop := ``IOBufferOperationsInBounds,
    thm := some ``ioBufferOperationsInBounds_proven },
  { id := "iocov-iobuffer-show-compacted", juliaFile := "base/iobuffer.jl",
    juliaFns := ["show(::IO, ::GenericIOBuffer)"],
    statement := "The ptr printed by show(::IOBuffer) is the read position plus one, as the skipchars docstring example shows.", source := "base/io.jl:1628-1632 (skipchars docstring example)",
    status := .refuted, prop := ``ShowPtrPosition, thm := some ``showPtrPosition_native_refuted,
    rprop := some ``ShowPtrPositionReasonable,
    rweaken := some ``ShowPtrPositionReasonable_weaken, rstatus := .refuted,
    rthm := some ``showPtrPositionReasonable_refuted,
    issue := "see bugs/iocov-iobuffer-show-compacted.yaml" },
  { id := "iocov-iobuffer-show", juliaFile := "base/iobuffer.jl",
    juliaFns := ["show(::IO, ::GenericIOBuffer)", "get_offset", "get_compacted"],
    statement := "show passes the ordered argument tuple, including size and ptr relative to get_offset, to one variadic print call and propagates its outcome. Successful ordinary Base printing appends those arguments to the existing trace.", source := "base/iobuffer.jl:163,334-342; base/strings/io.jl:42-53",
    status := .proven, prop := ``ShowUncompacted, thm := some ``showUncompacted_native_proven },
  { id := "iocov-iobuffer-vector-constructor", juliaFile := "base/iobuffer.jl",
    juliaFns := ["GenericIOBuffer(::Vector{UInt8},...)"],
    statement := "For a Vector with backing length below 2^62 and a valid view range, the constructor preserves its memory offset and restricts size to the view.",
    source := "base/iobuffer.jl:141-161",
    status := .proven, prop := ``Layer14.VectorConstructorR14, thm := some ``vectorConstructorR14_proven },
  { id := "iocov-iobuffer-string-allocators", juliaFile := "base/iobuffer.jl",
    juliaFns := ["StringMemory", "StringVector"],
    statement := "StringVector wraps the storage returned by StringMemory at the requested size.", source := "base/iobuffer.jl:167-168",
    status := .proven, prop := ``StringAllocators,
    thm := some ``JuliaLean.Derived.Topic7.Group1.IocovIobufferStringAllocators_proven },
  { id := "iocov-iobuffer-public-constructors", juliaFile := "base/iobuffer.jl",
    juliaFns := ["IOBuffer", "PipeBuffer"],
    statement := "Public constructors apply their documented flags. The native pointer upper bound fails at maximum-length custom storage. PipeBuffer rejects non-Int maxsize.", source := "base/iobuffer.jl:96-161,230-286",
    status := .proven, prop := ``PublicConstructors, thm := some ``publicConstructors_proven,
    notes := "The valid backing representations include the non-Int PipeBuffer witness." },
  { id := "iocov-iobuffer-copy", juliaFile := "base/iobuffer.jl",
    juliaFns := ["copy(::GenericIOBuffer)"],
    statement := "A reinitialized copy is empty, a writable copy retains its used bytes and position after compaction, and a read-only copy preserves its readable bytes and position.", source := "base/iobuffer.jl:302-332",
    status := .refuted, prop := ``CopyObservableContract, thm := some ``copyObservableContract_refuted,
    rprop := some ``CopyObservableContractReasonable,
    rweaken := some ``CopyObservableContractReasonable_weaken,
    rstatus := .refuted, rthm := some ``copyObservableContractReasonable_refuted,
    issue := "none found (queries: IOBuffer copy, IOBuffer truncate copy, copy IOBuffer size, read-only IOBuffer copy)" },
  { id := "iocov-iobuffer-not-readable", juliaFile := "base/iobuffer.jl",
    juliaFns := ["_throw_not_readable", "read(::GenericIOBuffer, ::Type{UInt8})", "peek(::GenericIOBuffer, ::Type{UInt8})"],
    statement := "The unreadable helper always throws the documented ArgumentError, which byte reads and peeks propagate.", source := "base/iobuffer.jl:344-350,438-456",
    status := .proven, prop := ``ThrowNotReadable, thm := some ``JuliaLean.Derived.Topic3.Group5.IocovIobufferNotReadable_proven },
  { id := "iocov-iobuffer-peek-multibyte", juliaFile := "base/iobuffer.jl",
    juliaFns := ["peek(::GenericIOBuffer,::MultiByteBitNumberType)"],
    statement := "Both multibyte peek paths check readability and availability and do not advance the pointer.", source := "base/iobuffer.jl:406-430",
    status := .proven, prop := ``PeekMethodsDoNotAdvance, thm := some ``peekMethodsDoNotAdvance_proven },
  { id := "iocov-iobuffer-read-multibyte", juliaFile := "base/iobuffer.jl",
    juliaFns := ["read(::GenericIOBuffer,::MultiByteBitNumberType)"],
    statement := "A successful multibyte read advances by sizeof(T).", source := "base/iobuffer.jl:432-436",
    status := .proven, prop := ``ReadMultiAdvances, thm := some ``readMultiAdvances_proven },
  { id := "iocov-iobuffer-read-ptr", juliaFile := "base/iobuffer.jl",
    juliaFns := ["read(::GenericIOBuffer,::Type{Ptr{T}})"],
    statement := "Pointer reads convert the UInt result and preserve the UInt reader's state change.", source := "base/iobuffer.jl:458",
    status := .proven, prop := ``PtrReadIsUIntRead,
    thm := some ``JuliaLean.Derived.Topic7.Group1.IocovIobufferReadPtr_proven },
  { id := "iocov-iobuffer-read-write-flags", juliaFile := "base/iobuffer.jl",
    juliaFns := ["isreadable", "iswritable", "closewrite"],
    statement := "Capability queries match their fields. closewrite clears writability, preserves every other field, and causes subsequent byte writes to throw ArgumentError before storage dispatch.", source := "base/iobuffer.jl:438-448,460-461,599-605,618-624,693-696,948-956",
    status := .proven, prop := ``ReadWriteFlags, thm := some ``readWriteFlags_proven,
    notes := "A read after closewrite uses the actual getindex result and heap. Ordinary byte indexing gives the same read result. The take! regression remains in iobuffers-take-closewrite." },
  { id := "iocov-iobuffer-seek-methods", juliaFile := "base/iobuffer.jl",
    juliaFns := ["skip(::GenericIOBuffer,::Int)", "translate_seek_position", "seek(::GenericIOBuffer,::Int)", "seekend"],
    statement := "Seeking methods clamp positions and preserve the documented non-seekable checks.", source := "base/iobuffer.jl:479-529",
    status := .refuted, prop := ``SeekMethodsCorrect,
    thm := some ``JuliaLean.Derived.Topic3.Group5.IocovIobufferSeekMethods_refuted,
    rprop := some ``SeekMethodsCorrectReasonable,
    rweaken := some ``SeekMethodsCorrectReasonable_weaken, rstatus := .refuted,
    rthm := some ``seekMethodsCorrectReasonable_refuted,
    issue := "none found (queries: PipeBuffer seekend filesize position; PipeBuffer seekend)" },
  { id := "iocov-iobuffer-close-method", juliaFile := "base/iobuffer.jl",
    juliaFns := ["close(::GenericIOBuffer)"],
    statement := "A successful close resets the capability, size, limit, pointer and mark fields, removes any positive offset, and only tries to release storage when the buffer is writable and owns it.", source := "base/iobuffer.jl:698-711",
    status := .proven, prop := ``CloseMethodCorrect, thm := some ``closeMethodCorrect_proven,
    notes := "Field assignment affects only the named fields; close preserves append and reinit." },
  { id := "iocov-iobuffer-isopen-method", juliaFile := "base/iobuffer.jl",
    juliaFns := ["isopen(::GenericIOBuffer)", "close(::GenericIOBuffer)", "closewrite(::GenericIOBuffer)"],
    statement := "A buffer is open when any capability remains or unread bytes remain; close and closewrite update that state accordingly.", source := "base/iobuffer.jl:698-713",
    status := .proven, prop := ``IsopenCorrect, thm := some ``isopenCorrect_proven,
    notes := "A successful close has the fields set by Julia's actual field assignment." },
  { id := "iocov-iobuffer-take-methods", juliaFile := "base/iobuffer.jl",
    juliaFns := ["take!(::GenericIOBuffer)", "takestring!(::GenericIOBuffer)"],
    statement := "Public take selects the Memory or generic worker by storage type. The worker clears the mark, propagates transfer failures and resets a still-writable buffer after transfer; generic takestring then converts the vector.", source := "base/iobuffer.jl:230-286,731-786,862",
    status := .proven, prop := ``TakeMethodsCorrect, thm := some ``takeMethodsCorrect_proven,
    notes := "The byte-content and reset observations for Memory take are specified by iobuffers-take. The half-closed pipe and marked takestring witnesses remain in their separate entries." },
  { id := "iocov-iobuffer-write-from-buffer", juliaFile := "base/iobuffer.jl",
    juliaFns := ["write(::IO,::GenericIOBuffer)"],
    statement := "Self-copy and unreadability throw before storage dispatch. View and write errors propagate with their effects. Success returns the destination's count, even when short or zero, consumes the input, and sets its position to the final size minus the signed offset.", source := "base/iobuffer.jl:463-473,886-897",
    status := .proven, prop := ``WriteFromConsumes, thm := some ``writeFromConsumes_proven },
  { id := "iocov-iobuffer-byte-read-write", juliaFile := "base/iobuffer.jl",
    juliaFns := ["read(::GenericIOBuffer,::Type{UInt8})", "write(::GenericIOBuffer,::UInt8)"],
    statement := "A byte read checks readability and EOF before indexing, propagates storage failures, and advances from the original pointer on success. A byte write propagates room-making and storage failures, returns zero when the selected index exceeds maxsize, and otherwise updates size and the non-append pointer.", source := "base/iobuffer.jl:438-448,599-657,948-963",
    status := .proven, prop := ``ByteReadWriteMethods, thm := some ``byteReadWriteMethods_proven,
    notes := "readbytes! and counted read are covered by iobuffers-read. readavailable and counted read are covered by iobuffer-read-available-peek-counts. The view-growth MethodError remains in scope (bugs/iobuffers-view-grow.yaml)." },
  { id := "iocov-iobuffer-copyline-methods", juliaFile := "base/iobuffer.jl",
    juliaFns := ["copyline(::GenericIOBuffer,::IO)", "copyline(::IO,::GenericIOBuffer)", "copyline(::GenericIOBuffer,::GenericIOBuffer)"],
    statement := "The optimized copyline methods copy one line, strip the delimiter when requested, and advance the input.", source := "base/iobuffer.jl:1010-1080",
    status := .refuted, prop := ``CopylineMethods, thm := some ``copylineMethods_native_refuted,
    rprop := some ``CopylineMethodsReasonable,
    rweaken := some ``CopylineMethodsReasonable_weaken, rstatus := .refuted,
    rthm := some ``copylineMethodsReasonable_refuted,
    issue := "see bugs/iobuffers-copyline-prior.yaml; JuliaLang/julia#64164" },
  { id := "iobuffer-read-available-peek-counts", juliaFile := "base/iobuffer.jl",
    rprop := some ``JuliaLean.Proofs.base.iobuffer.ReadAvailableAndPeekCountsReasonable,
    rweaken := some ``JuliaLean.Proofs.base.iobuffer.ReadAvailableAndPeekCountsReasonable_weaken,
    juliaFns := ["readavailable(::GenericIOBuffer)", "read(::GenericIOBuffer, nb::Integer)", "peek(::GenericIOBuffer, ::Type{UInt8})", "peek(::GenericIOBuffer, ::MultiByteBitNumberType)"],
    statement := "readavailable returns all unread bytes, read(n) returns min(n, bytesavailable), and peek leaves position unchanged.", source := "base/iobuffer.jl:406-456, 977-982 (read and peek bodies); read and peek contracts",
    status := .todo, prop := ``ReadAvailableAndPeekCounts, thm := none,
    notes := "Blocked with iobuffers-read: BufferWorld cannot separate Base-owned allocation and transfer control from arbitrary backing operations." },
  { id := "iobuffer-read-write-permission-errors", juliaFile := "base/iobuffer.jl",
    juliaFns := ["read(::GenericIOBuffer, ::Type{UInt8})", "peek(::GenericIOBuffer, ::Type{UInt8})", "ensureroom_reallocate", "write(::GenericIOBuffer, ::UInt8)", "unsafe_write"],
    statement := "Writes to non-writable buffers and reads from non-readable buffers throw ArgumentError before transferring bytes.", source := "base/iobuffer.jl:344-347, 618-620, 948-963; IOBuffer read/write options",
    status := .proven, prop := ``ReadWritePermissionErrors,
    thm := some ``readWritePermissionErrors_proven },
  { id := "iobuffer-maxsize-write-cap", juliaFile := "base/iobuffer.jl",
    juliaFns := ["ensureroom", "unsafe_write", "write(::GenericIOBuffer, ::UInt8)"],
    statement := "Every successful write stays within the configured maxsize boundary, including when the backing storage is larger.", source := "base/iobuffer.jl:55-69, 609-610, 910-920, 949-963 (maxsize and write bounds)",
    status := .refuted, prop := ``MaxsizeCapsWrites, thm := some ``maxsizeCapsWrites_native_refuted,
    rprop := some ``MaxsizeCapsWritesReasonable,
    rweaken := some ``MaxsizeCapsWritesReasonable_weaken, rstatus := .refuted,
    rthm := some ``maxsizeCapsWritesReasonable_refuted,
    issue := "see bugs/iobuffers-view-grow.yaml" },
  { id := "iobuffer-position-bounds", juliaFile := "base/iobuffer.jl",
    juliaFns := ["position", "seek", "seekend", "skip", "mark", "reset", "truncate"],
    statement := "Successful seek, skip, mark/reset and truncate operations keep the zero-based position within the logical buffer size; resetting without a mark throws ArgumentError.", source := "base/iobuffer.jl:69-93, 475-593; mark/reset contracts in base/io.jl",
    status := .refuted, prop := ``PositionBoundsAfterOperations, thm := some ``positionBoundsAfterOperations_native_refuted,
    rprop := some ``PositionBoundsAfterOperationsReasonable,
    rweaken := some ``PositionBoundsAfterOperationsReasonable_weaken, rstatus := .refuted,
    rthm := some ``positionBoundsAfterOperationsReasonable_refuted,
    issue := "see bugs/iobuffers-view-grow.yaml" },
  { id := "iobuffer-available-byte-count", juliaFile := "base/iobuffer.jl",
    juliaFns := ["bytesavailable(::GenericIOBuffer)"],
    statement := "bytesavailable equals the number of unread bytes (the slice from ptr through size) for every physically valid retained span, including compacted pipes, any permissions and any maxsize.",
    source := "bytesavailable docstring base/io.jl:132-144; base/iobuffer.jl:55-71,466-467",
    status := .proven, prop := ``Layer17.AvailableByteCount, thm := some ``JuliaLean.Derived.Topic6.Group1.IobufferAvailableByteCount_proven },
  { id := "iobuffer-eof-unread-equivalence", juliaFile := "base/iobuffer.jl",
    juliaFns := ["eof(::GenericIOBuffer)"],
    statement := "eof is true exactly when no unread byte remains, for every physically valid retained span.",
    source := "eof docstring base/io.jl:209-215; base/iobuffer.jl:55-71,691",
    status := .proven, prop := ``Layer17.EofUnreadEquivalence, thm := some ``JuliaLean.Derived.Topic6.Group1.IobufferEofUnreadEquivalence_proven },
  { id := "iobuffer-filesize-byte-count", juliaFile := "base/iobuffer.jl",
    juliaFns := ["filesize(::GenericIOBuffer)"],
    statement := "filesize counts all retained logical bytes of a seekable buffer and the unread bytes of a pipe.",
    source := "base/iobuffer.jl:55-71,463-467",
    status := .proven, prop := ``Layer17.FilesizeByteCount, thm := some ``JuliaLean.Derived.Topic6.Group1.IobufferFilesizeByteCount_proven },
{ id := "iobuffers-seek-v2", juliaFile := "base/iobuffer.jl",
    juliaFns := ["seek(::GenericIOBuffer, ::Integer)"],
    statement := "Seeking clamps a seekable buffer to its endpoints and permits a nonseekable buffer to seek exactly to a retained live mark, with the original error cases.",
    source := "base/iobuffer.jl:495-523", status := .proven,
    prop := ``ArchiveSectionBLayer17.SeekSpecReachable, thm := some ``JuliaLean.Derived.Topic6.Group1.IobuffersSeekV2_proven },
  { id := "iobuffers-skip-v2", juliaFile := "base/iobuffer.jl",
    juliaFns := ["skip(::GenericIOBuffer, ::Integer)"],
    statement := "Nonnegative skip advances up to the end; negative skip moves backward with seekable clamping or the original nonseekable mark/error classification.",
    source := "base/iobuffer.jl:475-493,512-523", status := .proven,
    prop := ``ArchiveSectionBLayer17.SkipSpecReachable, thm := some ``JuliaLean.Derived.Topic6.Group1.IobuffersSkipV2_proven }
]

end JuliaLean.Proofs.base.iobuffer
