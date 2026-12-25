import JuliaLean.Codegen.Layout.Core

/-!
Resolved layout computation at f755f49, x86_64 Linux. Type lookup, normalization,
wrapper reuse, singleton allocation and the layout-cache allocator are outside
this module. `TypeLayout` supplies the already-computed child datatype metadata;
no claim of coverage of recursive type resolution is made.
-/
namespace JuliaLean.Codegen.Layout.Datatype

/-- src/support/dtypes.h:254-265, unsigned int is 32 bits on this target. -/
def nextPower32 (x : UInt32) : UInt32 :=
  let v := x - 1
  let v := v ||| (v >>> 1)
  let v := v ||| (v >>> 2)
  let v := v ||| (v >>> 4)
  let v := v ||| (v >>> 8)
  let v := v ||| (v >>> 16)
  v + 1

/-- src/support/dtypes.h:267, size_t version of LLT_ALIGN, including wrap. -/
def align64 (x al : UInt64) : UInt64 := (x + al - 1) &&& (~~~ (al - 1))

/-- src/datatype.c:1016-1048, primitive layout on the 64-bit target. -/
def primitiveLayout (nbits : UInt64) : LayoutRec :=
  let nbytes : UInt32 := UInt32.ofNat ((nbits + 7) / 8).toNat
  let alignment := min (nextPower32 nbytes).toNat maxAlign
  let size := UInt32.ofNat (align64 (UInt64.ofNat nbytes.toNat) (UInt64.ofNat alignment)).toNat
  let unused := UInt8.ofNat ((UInt64.ofNat (size * 8).toNat) - nbits).toNat
  { size := size.toNat, nfields := 0, alignment := (UInt16.ofNat alignment).toNat
    haspadding := unused != 0, isbitsegal := true, fielddesc := .fd8
    npointers := 0, firstPtr := -1, unusedBits := unused.toNat % 128 }

/-- Child metadata read by src/datatype.c:385-427,449-486,758-806. -/
structure TypeLayout where
  layout : LayoutRec
  primitive : Bool := false
  mayinlinealloc : Bool := true
  layoutAvailable : Bool := true
  nUninitialized : Nat := 0
  zeroinit : Bool := false
  pointerEgal : Bool := false
  deriving Inhabited

/-- Resolved field types. `boxed` covers non-datatypes and failed layout lookup. -/
inductive FieldType where
  | datatype (ty : TypeLayout)
  | union (a b : FieldType)
  | boxed (pointerEgal : Bool)
  deriving Inhabited

/-- src/datatype.c:385-401. The compact-descriptor restriction is significant for GC. -/
def inlineAlloc (t : TypeLayout) (pointerfree : Bool) : Bool :=
  t.mayinlinealloc && t.layoutAvailable &&
    (t.layout.npointers == 0 ||
      (!pointerfree && t.nUninitialized == 0 &&
        (t.layout.fielddesc == .fd8 || t.layout.fielddesc == .fd16)))

structure InlineSize where
  count : UInt32
  size : UInt64
  alignment : UInt64
  deriving Inhabited

/-- src/datatype.c:403-427. Union recursion forces pointer-free members and
threads maxima through both arms, including the failed-right-arm case. -/
def unionSize (ty : FieldType) (pointerfree asfield : Bool)
    (size alignment : UInt64) : InlineSize :=
  match ty with
  | .union a b =>
    let ra := unionSize a true asfield size alignment
    if ra.count == 0 then ra else
      let rb := unionSize b true asfield ra.size ra.alignment
      { rb with count := if rb.count == 0 then 0 else ra.count + rb.count }
  | .datatype t =>
    if inlineAlloc t pointerfree then
      let sz := UInt64.ofNat t.layout.size
      let al := UInt64.ofNat t.layout.alignment
      let sz := if asfield && t.primitive then align64 sz al else sz
      { count := 1, size := max size sz, alignment := max alignment al }
    else { count := 0, size, alignment }
  | .boxed _ => { count := 0, size, alignment }

/-- src/datatype.c:436-440. -/
def inlineSize (ty : FieldType) : Option InlineSize :=
  let r := unionSize ty false true 0 1
  if 0 < r.count.toNat && r.count.toNat < 127 then some r else none

/-- Resolved Union classification used at src/datatype.c:758,764. -/
def isUnion : FieldType → Bool
  | .union _ _ => true
  | _ => false

/-- src/datatype.c:449-486. Leaf results are resolved metadata inputs; the
source's recursive Union case combines both leaf promises. -/
def pointerEgal : FieldType → Bool
  | .datatype t => t.pointerEgal
  | .union a b => pointerEgal a && pointerEgal b
  | .boxed p => p

/-- Every field carries the source type identity, used only for the homogeneous
Tuple test at src/datatype.c:825,842-848. -/
structure Field where
  ty : FieldType
  typeId : Nat
  atomic : Bool := false
  deriving Inhabited

inductive LayoutError where
  | fieldOverflow | assertion
  deriving Repr, DecidableEq

/-- src/datatype.c:191-291, julia.h:697-751. Packed sizes have one fewer bit
than packed offsets. `first_ptr` is a signed 32-bit cast of the first word offset. -/
def getLayout (size alignment npointers : UInt32) (fields : List FieldDesc)
    (pointers : List Nat) (haspadding isbitsegal : Bool)
    (unusedBits : Nat := 0) : Except LayoutError LayoutRec := do
  if alignment == 0 then throw .assertion
  let maxSize := fields.foldl (fun n f => max n f.size) 0
  let lastOffset := (fields.getLast?).map FieldDesc.offset |>.getD 0
  let maxOffset := max lastOffset (pointers.getLast?.getD 0)
  let kind := if maxSize < 128 && maxOffset < 256 then FDKind.fd8
    else if maxSize < 32768 && maxOffset < 65536 then FDKind.fd16 else FDKind.fd32
  if maxSize >= 2^31 || maxOffset >= 2^32 then throw .assertion
  let first := pointers.head?.getD (2^32 - 1)
  let first : Int := if first < 2^31 then Int.ofNat first else Int.ofNat first - 2^32
  let offsetLimit := match kind with
    | .fd8 => 256
    | .fd16 => 65536
    | .fd32 => 4294967296
  let packedFields := fields.map (fun f => { f with
    offset := f.offset % offsetLimit, size := f.size % (offsetLimit / 2) })
  return {
    size := size.toNat, nfields := (UInt32.ofNat fields.length).toNat,
    alignment := (UInt16.ofNat alignment.toNat).toNat,
    npointers := npointers.toNat, firstPtr := first,
    haspadding, isbitsegal, fielddesc := kind, fields := packedFields,
    pointers := if first < 0 then [] else pointers.map (· % offsetLimit),
    unusedBits := unusedBits % 128 }

structure FieldState where
  size : UInt64 := 0
  alignment : UInt64 := 1
  npointers : UInt32 := 0
  haspadding : Bool := false
  isbitsegal : Bool := true
  zeroinit : Bool := false
  needlock : Bool := false
  reversedFields : List FieldDesc := []
  deriving Inhabited

/-- src/datatype.c:753-830, one iteration in source order. `markPrimitivePadding`
is true on master; false is used only by the historical source evidence. -/
def placeField (markPrimitivePadding : Bool) (uninitialized : Bool)
    (st : FieldState) (f : Field) : Except LayoutError FieldState := do
  let r := inlineSize f.ty
  let canInline := r.isSome && (!f.atomic || !isUnion f.ty)
  let (fsz, al, isptr, hp, be, zi, np) ←
    if canInline then do
      let r := r.getD default
      if r.size.toNat > 2^31 - 1 then throw .fieldOverflow
      match f.ty with
      | .union _ _ => pure (r.size + 1, r.alignment, false, st.haspadding,
          false, true, st.npointers)
      | .datatype t =>
        let widened := markPrimitivePadding && r.size.toNat > t.layout.size
        let undefBits := uninitialized && t.layout.npointers != 0 &&
          t.layout.npointers * ptrSize != r.size.toNat
        pure (r.size, r.alignment, false,
          st.haspadding || widened || t.layout.haspadding,
          st.isbitsegal && !widened && t.layout.isbitsegal && !undefBits,
          st.zeroinit || t.zeroinit, st.npointers + UInt32.ofNat t.layout.npointers)
      | .boxed _ => throw .assertion
    else pure (8, 8, true, st.haspadding,
      st.isbitsegal && pointerEgal f.ty, true, st.npointers + 1)
  let needlock := st.needlock || (f.atomic && fsz.toNat > maxAtomicSize)
  let rounded := nextPower32 (UInt32.ofNat fsz.toNat)
  let (fsz, al) := if f.atomic && fsz.toNat <= maxAtomicSize then
      (UInt64.ofNat rounded.toNat, UInt64.ofNat rounded.toNat) else (fsz, al)
  let sz := if al != 0 then align64 st.size al else st.size
  let hp := hp || (al != 0 && sz != st.size)
  let alignment := if al != 0 then max st.alignment al else st.alignment
  let desc := { offset := (UInt32.ofNat sz.toNat).toNat
                size := fsz.toNat % 2^31, isptr : FieldDesc }
  if ((4294967295 : UInt64) - sz) < fsz then throw .fieldOverflow
  return {
    size := sz + fsz, alignment, npointers := np, haspadding := hp,
    isbitsegal := be, zeroinit := zi, needlock, reversedFields := desc :: st.reversedFields }

/-- src/datatype.c:858-873, pointer offsets relative to object data in words. -/
def fieldPointers (desc : FieldDesc) (f : Field) : List Nat :=
  let offset := desc.offset / ptrSize
  if desc.isptr then [offset] else
    match f.ty with
    | .datatype t => t.layout.pointers.map (fun p => (UInt32.ofNat (offset + p)).toNat)
    | _ => []

/-- src/datatype.c:327-357, final size multiplication is size_t, and the call to
next_power_of_two truncates its argument to unsigned int. The element metadata
here is the unwrapped VecElement primitive, not its wrapper. -/
def specialVectorAlignment (nfields : UInt64) (element : Option TypeLayout) : UInt32 :=
  match element with
  | none => 0
  | some t =>
    let size := UInt64.ofNat t.layout.size
    if !t.primitive || (nextPower32 (UInt32.ofNat size.toNat)).toNat != size.toNat ||
        t.layout.unusedBits != 0 then 0
    else nextPower32 (UInt32.ofNat (nfields * size).toNat)

/-- src/datatype.c:740-879, resolved non-opaque struct/Tuple layout kernel.
`vectorElement` is present exactly for a Tuple whose first field is a
VecElement of the supplied primitive; identity is checked over all fields. -/
def computeFields (fields : List Field) (nUninitialized : Nat)
    (vectorElement : Option TypeLayout := none)
    (markPrimitivePadding : Bool := true) : Except LayoutError ComputedLayout := do
  let indexed := fields.zipIdx
  let st ← indexed.foldlM (fun st fi =>
    placeField markPrimitivePadding (decide (fi.2 >= fields.length - nUninitialized)) st fi.1)
      ({} : FieldState)
  let desc := st.reversedFields.reverse
  let lockOffset := if st.needlock then align64 16 st.alignment else 0
  let desc := desc.map (fun f => { f with
    offset := (UInt32.ofNat f.offset + UInt32.ofNat lockOffset.toNat).toNat })
  if ((4294967295 : UInt64) - st.size) < lockOffset then throw .fieldOverflow
  let size := st.size + lockOffset
  let homogeneous := fields.all (fun f => f.typeId == (fields.head?.map Field.typeId).getD 0)
  let vectorAlign := if homogeneous then
      specialVectorAlignment (UInt64.ofNat fields.length) vectorElement else 0
  if vectorAlign.toNat % st.alignment.toNat != 0 then throw .assertion
  let alignment := max st.alignment (UInt64.ofNat vectorAlign.toNat)
  let roundedSize := align64 size alignment
  let pointers := (desc.zip fields).flatMap (fun df => fieldPointers df.1 df.2)
  if pointers.length != st.npointers.toNat then throw .assertion
  let layout ← getLayout (UInt32.ofNat roundedSize.toNat)
    (UInt32.ofNat alignment.toNat) st.npointers desc pointers
    (st.haspadding || st.needlock || roundedSize > size) st.isbitsegal
  return { layout, zeroinit := st.zeroinit }

/-- src/datatype.c:524-639. GenericMemory descriptors are opaque (zero fields),
with npointers=1, first_ptr=-1 and no table even for pointer-free elements.
The lock prefix shifts explicit pointer tables before the descriptor is made. -/
def genericMemory (eltype : FieldType) (atomic : Bool) : Except LayoutError ComputedLayout := do
  let r := inlineSize eltype
  let unboxed := r.isSome && (!atomic || !isUnion eltype)
  let union := unboxed && isUnion eltype
  let r := r.getD default
  let size := if unboxed then align64 r.size r.alignment else 8
  let alignment := if unboxed then r.alignment else 8
  let locked := unboxed && atomic && size.toNat > maxAtomicSize
  let rounded := nextPower32 (UInt32.ofNat size.toNat)
  let (size, alignment) := if unboxed && atomic && !locked && size != 0 then
      (UInt64.ofNat rounded.toNat, UInt64.ofNat rounded.toNat) else (size, alignment)
  let child := match eltype with | .datatype t => some t | _ => none
  let child := child.getD default
  let explicit := unboxed && !union && decide ((0 : Int) <= child.layout.firstPtr)
  let pointers := if explicit then child.layout.pointers else [4294967295]
  let npointers : UInt32 := if explicit then UInt32.ofNat child.layout.npointers else 1
  if locked && alignment.toNat > jlSmallByteAlignment then throw .assertion
  let lockPrefix := if locked then align64 16 16 else 0
  let size := size + lockPrefix
  let size := if locked && alignment.toNat < ptrSize then align64 size 8 else size
  let alignment := if locked then max alignment 8 else alignment
  let pointers := if locked && explicit then pointers.map
      (fun p => (UInt32.ofNat p + UInt32.ofNat (lockPrefix.toNat / ptrSize)).toNat) else pointers
  let layout ← getLayout (UInt32.ofNat size.toNat) (UInt32.ofNat alignment.toNat)
    npointers [] pointers true false
  let zeroinit := !unboxed || union || child.zeroinit || locked
  let layout := { layout with
    arrayelemIsboxed := !unboxed, arrayelemIsunion := union, arrayelemIsatomic := atomic,
    arrayelemIslocked := locked }
  return { layout, zeroinit }

end JuliaLean.Codegen.Layout.Datatype
