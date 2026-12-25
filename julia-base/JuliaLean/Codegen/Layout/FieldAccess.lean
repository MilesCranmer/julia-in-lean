import JuliaLean.Codegen.Layout.Properties
import JuliaLean.Reasonable

namespace JuliaLean.Codegen.Layout.FieldAccess
open Datatype Properties JuliaLean.Reasonable

/-- src/cgutils.cpp:962-968. Unsigned negation is modulo 2^32. -/
def fieldAlignment (layout : LayoutRec) (offset : UInt32) : Nat :=
  let al := offset ||| 16
  let al := al &&& (0 - al)
  min (min al.toNat layout.alignment) jlHeapAlignment

/-- src/cgutils.cpp:3593,3638-3643,4581-4587. The packed runtime offset is
zero-extended to pointer width before the byte GEP is emitted. -/
def fieldAddress (layout : LayoutRec) (base : UInt64) (index : Nat) : Option UInt64 :=
  layout.fields[index]?.map (fun f =>
    let byteOffset := UInt64.ofNat (UInt32.ofNat f.offset).toNat
    if byteOffset == 0 then base else base + byteOffset)

/-- src/cgutils.cpp:3650-3657,4592-4596: a Union's selector is its last field byte. -/
def fieldSelector (layout : LayoutRec) (base : UInt64) (index : Nat) : Option UInt64 :=
  layout.fields[index]?.map (fun f =>
    base + UInt64.ofNat f.offset + UInt64.ofNat f.size - 1)

/-- All field access alignment promises fit the heap allocator guarantee. -/
def FieldAlignmentBound : Prop :=
  ∀ layout offset, fieldAlignment layout offset ≤ jlHeapAlignment

theorem fieldAlignmentBound : FieldAlignmentBound := by
  intro layout offset
  exact Nat.min_le_right _ _

/-- Every successfully computed datatype must make a positive alignment promise that
divides every address satisfying the heap allocator guarantee. -/
def HeapAddressAlignment : Prop :=
  ∀ fields nUninitialized vectorElement out,
    computeFields fields nUninitialized vectorElement = .ok out →
    ∀ (datatypeObject : Bool) address,
      jlHeapAlignment ∣ address →
      0 < juliaAlignment datatypeObject out.layout ∧
        juliaAlignment datatypeObject out.layout ∣ address

theorem heapAddressAlignment_refuted : ¬ HeapAddressAlignment := by
  intro h
  have positive := (h alignmentCounterexampleFields 0
    (some alignmentCounterexamplePrimitive) alignmentCounterexampleLayout
    alignmentCounterexampleComputed false 16 (by decide)).1
  simp [juliaAlignment, alignmentCounterexampleLayout] at positive

/-- src/gc-common.c:730-737. The layout size is uint32_t and is promoted to
size_t before multiplication; the selector-plane addition also wraps at 64 bits. -/
def gcMemoryNbytes (layout : LayoutRec) (length : UInt64) : UInt64 :=
  let bytes := UInt64.ofNat (UInt32.ofNat layout.size).toNat * length
  if layout.arrayelemIsunion then bytes + length else bytes

/-- Every legal, representable payload and selector plane is accounted for by
the collector without losing high bits in the intermediate C arithmetic. -/
def GcByteAccounting : Prop :=
  ∀ layout (length : UInt64), layout.size < 2^32 →
    layout.size * length.toNat + (if layout.arrayelemIsunion then length.toNat else 0) < 2^64 →
    (gcMemoryNbytes layout length).toNat =
      layout.size * length.toNat + (if layout.arrayelemIsunion then length.toNat else 0)

theorem gcByteAccounting : GcByteAccounting := by
  intro layout length hs hbound
  have hs64 : layout.size < 2^64 := by omega
  have hsize : (UInt64.ofNat (UInt32.ofNat layout.size).toNat).toNat = layout.size := by
    simp [UInt32.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hs64]
  have hmul : layout.size * length.toNat < 2^64 := by
    have := Nat.le_add_right (layout.size * length.toNat)
      (if layout.arrayelemIsunion then length.toNat else 0)
    omega
  by_cases hu : layout.arrayelemIsunion = true
  · simp only [gcMemoryNbytes, hu, ↓reduceIte, UInt64.toNat_add,
      UInt64.toNat_mul, hsize, Nat.mod_eq_of_lt hmul]
    exact Nat.mod_eq_of_lt (by simpa only [hu, ↓reduceIte] using hbound)
  · simp only [gcMemoryNbytes, if_neg hu, UInt64.toNat_mul, hsize,
      Nat.mod_eq_of_lt hmul, Nat.add_zero]

/-- Every field of a successfully computed datatype occupies a disjoint ordered
byte interval inside its allocation, and codegen addresses that same interval.
The final clause requires the actual emitted alignment to divide the address.
All input layouts retain source integer widths through `computeFields`. -/
def FieldOffsetsSafe : Prop :=
  ∀ fields nUninitialized vectorElement out,
    (∀ f ∈ fields, TypeValid f.ty) → nUninitialized ≤ fields.length →
    computeFields fields nUninitialized vectorElement = .ok out →
    out.layout.fields.length = fields.length ∧
    (∀ i (f : FieldDesc), out.layout.fields[i]? = some f →
      f.offset + f.size ≤ out.layout.size ∧
      ∀ base : UInt64,
        base.toNat + out.layout.size < 2^64 → jlHeapAlignment ∣ base.toNat →
        fieldAddress out.layout base i = some (UInt64.ofNat (base.toNat + f.offset)) ∧
        fieldAlignment out.layout (UInt32.ofNat f.offset) ∣ base.toNat + f.offset) ∧
    (∀ (i j : Nat) (a b : FieldDesc), i < j →
      out.layout.fields[i]? = some a → out.layout.fields[j]? = some b →
      a.offset + a.size ≤ b.offset)


/-- `jl_special_vector_alignment` can produce 65536, which `jl_get_layout` accepts
before storing it in the UInt16 `alignment` field as zero. The resulting zero field
alignment does not divide an ordinary heap field address. -/
theorem fieldOffsetsSafe_refuted : ¬ FieldOffsetsSafe := by
  intro h
  have hs := h alignmentCounterexampleFields 0 (some alignmentCounterexamplePrimitive)
    alignmentCounterexampleLayout
    (by
      intro f hf
      simp [alignmentCounterexampleFields, alignmentCounterexampleField] at hf
      subst f
      show ChildValid alignmentCounterexamplePrimitive
      refine ⟨by decide, ⟨4, by decide, by decide⟩, ?_⟩
      simp [alignmentCounterexamplePrimitive])
    (by decide) alignmentCounterexampleComputed
  have hf := hs.2.1 1 { offset := 32768, size := 32768, isptr := false } (by decide)
  have ha := (hf.2 (16 : UInt64) (by decide) (by decide)).2
  simp [fieldAlignment, alignmentCounterexampleLayout] at ha

def HeapAddressAlignmentReasonable : Prop :=
  ∀ (fields : List Field) (nUninitialized : Nat) (vectorElement : Option TypeLayout)
    (out : ComputedLayout),
    ReasonableInt (fields.length : Int) → ReasonableInt (nUninitialized : Int) →
    (∀ f ∈ fields, reasonableFieldType f.ty) →
    (∀ t ∈ vectorElement, reasonableTypeLayout t) →
    computeFields fields nUninitialized vectorElement = .ok out →
    ∀ (datatypeObject : Bool) (address : Nat),
      ReasonableInt (address : Int) →
      jlHeapAlignment ∣ address →
      0 < juliaAlignment datatypeObject out.layout ∧
        juliaAlignment datatypeObject out.layout ∣ address

theorem HeapAddressAlignmentReasonable_weaken :
    HeapAddressAlignment → HeapAddressAlignmentReasonable :=
  fun h fields nUninitialized vectorElement out _ _ _ _ hc dt addr _ hdiv =>
    h fields nUninitialized vectorElement out hc dt addr hdiv

theorem HeapAddressAlignmentReasonable_refuted : ¬ HeapAddressAlignmentReasonable := by
  intro h
  have hfields : ∀ f ∈ alignmentCounterexampleFields, reasonableFieldType f.ty := by
    intro f hf
    simp [alignmentCounterexampleFields, alignmentCounterexampleField] at hf
    subst f
    exact reasonableAlignmentCounterexamplePrimitive
  have hvec : ∀ t ∈ (some alignmentCounterexamplePrimitive : Option TypeLayout), reasonableTypeLayout t := by
    intro t ht
    simp at ht
    subst ht
    exact reasonableAlignmentCounterexamplePrimitive
  have positive := (h alignmentCounterexampleFields 0
    (some alignmentCounterexamplePrimitive) alignmentCounterexampleLayout
    (by decide) (by decide) hfields hvec
    alignmentCounterexampleComputed false 16 (by decide) (by decide)).1
  simp [juliaAlignment, alignmentCounterexampleLayout] at positive

def FieldOffsetsSafeReasonable : Prop :=
  ∀ (fields : List Field) (nUninitialized : Nat) (vectorElement : Option TypeLayout)
    (out : ComputedLayout),
    ReasonableInt (fields.length : Int) → ReasonableInt (nUninitialized : Int) →
    (∀ f ∈ fields, reasonableFieldType f.ty) →
    (∀ t ∈ vectorElement, reasonableTypeLayout t) →
    (∀ f ∈ fields, TypeValid f.ty) → nUninitialized ≤ fields.length →
    computeFields fields nUninitialized vectorElement = .ok out →
    out.layout.fields.length = fields.length ∧
    (∀ i (f : FieldDesc), out.layout.fields[i]? = some f →
      f.offset + f.size ≤ out.layout.size ∧
      ∀ base : UInt64,
        ReasonableInt (base.toNat : Int) →
        base.toNat + out.layout.size < 2^64 → jlHeapAlignment ∣ base.toNat →
        fieldAddress out.layout base i = some (UInt64.ofNat (base.toNat + f.offset)) ∧
        fieldAlignment out.layout (UInt32.ofNat f.offset) ∣ base.toNat + f.offset) ∧
    (∀ (i j : Nat) (a b : FieldDesc), i < j →
      out.layout.fields[i]? = some a → out.layout.fields[j]? = some b →
      a.offset + a.size ≤ b.offset)

theorem FieldOffsetsSafeReasonable_weaken :
    FieldOffsetsSafe → FieldOffsetsSafeReasonable := by
  intro h fields nUninitialized vectorElement out _ _ _ _ hv hn hc
  obtain ⟨hl, h1, h2⟩ := h fields nUninitialized vectorElement out hv hn hc
  exact ⟨hl, fun i f hf => ⟨(h1 i f hf).1, fun base _ hbound hdiv => (h1 i f hf).2 base hbound hdiv⟩, h2⟩

theorem FieldOffsetsSafeReasonable_refuted : ¬ FieldOffsetsSafeReasonable := by
  intro h
  have hfields : ∀ f ∈ alignmentCounterexampleFields, reasonableFieldType f.ty := by
    intro f hf
    simp [alignmentCounterexampleFields, alignmentCounterexampleField] at hf
    subst f
    exact reasonableAlignmentCounterexamplePrimitive
  have hvec : ∀ t ∈ (some alignmentCounterexamplePrimitive : Option TypeLayout), reasonableTypeLayout t := by
    intro t ht
    simp at ht
    subst ht
    exact reasonableAlignmentCounterexamplePrimitive
  have hs := h alignmentCounterexampleFields 0 (some alignmentCounterexamplePrimitive)
    alignmentCounterexampleLayout
    (by decide) (by decide) hfields hvec
    (by
      intro f hf
      simp [alignmentCounterexampleFields, alignmentCounterexampleField] at hf
      subst f
      show ChildValid alignmentCounterexamplePrimitive
      refine ⟨by decide, ⟨4, by decide, by decide⟩, ?_⟩
      simp [alignmentCounterexamplePrimitive])
    (by decide) alignmentCounterexampleComputed
  have hf := hs.2.1 1 { offset := 32768, size := 32768, isptr := false } (by decide)
  have ha := (hf.2 (16 : UInt64) (by decide) (by decide) (by decide)).2
  simp [fieldAlignment, alignmentCounterexampleLayout] at ha

open JuliaLean.Registry

def entries : List Entry := [
  { id := "codegen-layout-field-alignment"
    juliaFile := "src/cgutils.cpp"
    juliaFns := ["jl_field_align", "emit_getfield_knownidx", "emit_setfield"]
    statement := "Every emitted field alignment fits the heap allocator guarantee."
    source := "f755f49 src/cgutils.cpp:962-968,3593,3666-3668,4581-4590"
    status := .proven
    prop := ``FieldAlignmentBound
    thm := some ``fieldAlignmentBound
    notes := "RESTATING: fieldAlignment takes min with JL_HEAP_ALIGNMENT, so this upper bound follows directly from the emitter body." },
  { id := "codegen-layout-heap-address-alignment"
    juliaFile := "src/cgutils.cpp"
    juliaFns := ["julia_alignment"]
    statement := "For every successfully computed datatype, julia_alignment is positive and divides every heap address."
    source := "f755f49 src/datatype.c:191-291,740-879; src/cgutils.cpp:721-735; src/julia.h:727; src/julia_internal.h:672-674"
    status := .refuted
    prop := ``HeapAddressAlignment
    thm := some ``heapAddressAlignment_refuted
    rprop := some ``HeapAddressAlignmentReasonable
    rweaken := some ``HeapAddressAlignmentReasonable_weaken
    rstatus := .refuted
    rthm := some ``HeapAddressAlignmentReasonable_refuted
    issue := "No duplicate found in JuliaLang/julia searches for datatype_alignment/VecElement, 65536 alignment, aligned_sizeof zero, or UInt16 datatype alignment; related #56937, #57722, #57713."
    notes := "Refuted by the same UInt16 vector-alignment truncation as codegen-layout-field-offsets; unlike the former statement, this property does not assume a positive power-of-two alignment." },
  { id := "codegen-layout-gc-byte-accounting"
    juliaFile := "src/gc-common.c"
    juliaFns := ["jl_genericmemory_nbytes"]
    statement := "For every representable element payload and Union selector plane, the collector counts exactly their combined bytes without C integer overflow."
    source := "f755f49 src/gc-common.c:730-737"
    status := .proven
    prop := ``GcByteAccounting
    thm := some ``gcByteAccounting
    notes := "RESTATING: the input bound already assumes the mathematical byte count fits UInt64; the proof only shows that the mirrored UInt64 operations do not wrap under that assumption." },
  { id := "codegen-layout-field-offsets"
    juliaFile := "src/datatype.c"
    juliaFns := ["jl_compute_field_offsets", "emit_getfield_knownidx", "emit_setfield"]
    statement := "For every valid resolved datatype, fields lie in ordered disjoint intervals inside the allocation and codegen addresses and aligns those same intervals."
    source := "f755f49 src/datatype.c:729-879; src/cgutils.cpp:962-968,3593,3638-3668,4581-4590"
    status := .refuted
    prop := ``FieldOffsetsSafe
    thm := some ``fieldOffsetsSafe_refuted
    rprop := some ``FieldOffsetsSafeReasonable
    rweaken := some ``FieldOffsetsSafeReasonable_weaken
    rstatus := .refuted
    rthm := some ``FieldOffsetsSafeReasonable_refuted
    issue := "No duplicate found in JuliaLang/julia searches for datatype_alignment/VecElement, 65536 alignment, aligned_sizeof zero, or UInt16 datatype alignment; related #56937, #57722, #57713."
    notes := "Runtime confirmation: repro/datatype-vecelement-alignment-truncation.jl. Model evidence: research/expansion/prefix/datatype-vecelement-alignment-truncation/LayoutAlignment.lean. src/datatype.c installs a 65536-byte special vector alignment and jl_get_layout stores it in the UInt16 alignment field as zero." }
]

end JuliaLean.Codegen.Layout.FieldAccess
