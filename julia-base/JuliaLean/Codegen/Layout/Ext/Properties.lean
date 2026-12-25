import JuliaLean.Codegen.Layout.Ext.Model
import JuliaLean.Registry.Types

namespace JuliaLean.Codegen.Layout.Ext

open JuliaLean.Codegen.Layout
open JuliaLean.Codegen.Layout.Datatype
open JuliaLean.Codegen.Layout.Properties

/-- Every valid source field's intended storage size survives compact descriptor packing.
This is the independent representability promise shared by runtime field access,
`jl_egal__bits`, `immut_id_`, and codegen field loads/stores. -/
def StoredFieldSizesSound : Prop :=
  ∀ (fields : List Field) (nUninitialized : Nat) (vectorElement : Option TypeLayout)
      (out : ComputedLayout),
    (∀ field ∈ fields, TypeValid field.ty) →
    nUninitialized ≤ fields.length →
    computeFields fields nUninitialized vectorElement = .ok out →
    ∀ (index : Nat) (field : Field) (stored : FieldDesc),
      fields[index]? = some field →
      out.layout.fields[index]? = some stored →
      stored.size = intendedFieldSize field

private def tinyLayout : TypeLayout :=
  { layout :=
      { size := 1, nfields := 0, alignment := 1, haspadding := false,
        isbitsegal := true, fielddesc := .fd8, npointers := 0, firstPtr := -1 },
    pointerEgal := true }

/-- A valid nested immutable layout can reach the largest accepted field payload with only
31 recursively doubled source types. The Julia reproducer constructs exactly this shape. -/
private def maxPayloadLayout : TypeLayout :=
  { layout :=
      { size := 2^31 - 1, nfields := 0, alignment := 1, haspadding := false,
        isbitsegal := true, fielddesc := .fd8, npointers := 0, firstPtr := -1 },
    pointerEgal := true }

private def overflowingUnion : FieldType :=
  .union (.datatype tinyLayout) (.datatype maxPayloadLayout)

private def overflowingField : Field :=
  { ty := overflowingUnion, typeId := 1 }

private def overflowingFields : List Field := [overflowingField]

private def overflowingOutput : ComputedLayout :=
  { layout :=
      { size := 2^31, nfields := 1, alignment := 1, haspadding := false,
        isbitsegal := false, fielddesc := .fd8, npointers := 0, firstPtr := -1,
        fields := [{ offset := 0, size := 0, isptr := false }] },
    zeroinit := true }

private theorem overflowingTypeValid : TypeValid overflowingUnion := by
  simp [overflowingUnion, TypeValid, ChildValid, tinyLayout, maxPayloadLayout,
    ptrEntryBound]
  exact ⟨0, by decide⟩

private theorem overflowingComputed :
    computeFields overflowingFields 0 none = .ok overflowingOutput := by
  rfl

private theorem overflowingIntendedSize : intendedFieldSize overflowingField = 2^31 := by
  rfl

/-- `jl_compute_field_offsets` accepts a Union payload of `2^31-1` bytes because its
limit check precedes `fsz += 1`. The selector makes the field size `2^31`; assignment
to the 31-bit descriptor size truncates it to zero (`src/datatype.c:759,765,827`;
`src/julia.h:709-713`). -/
theorem storedFieldSizesSound_refuted : ¬ StoredFieldSizesSound := by
  intro sound
  have valid : ∀ field ∈ overflowingFields, TypeValid field.ty := by
    intro field member
    simp only [overflowingFields, List.mem_singleton] at member
    subst field
    exact overflowingTypeValid
  have preserved := sound overflowingFields 0 none overflowingOutput valid (by decide)
    overflowingComputed 0 overflowingField { offset := 0, size := 0, isptr := false }
    (by rfl) (by rfl)
  rw [overflowingIntendedSize] at preserved
  change 0 = 2^31 at preserved
  exact (Nat.ne_of_gt (Nat.two_pow_pos 31)) preserved.symm

/-- Every selector produced by a valid one-based inline-Union tag round-trips and remains
inside the alternative range. -/
def SelectorRoundTrip : Prop :=
  ∀ alternativeCount tag,
    ValidSelector alternativeCount tag →
    loadSelector (storeSelector tag) = tag ∧ storeSelector tag < alternativeCount

/-- The fewer-than-127 source restriction keeps both subtraction and byte addition away
from wraparound. -/
theorem selectorRoundTrip_proven : SelectorRoundTrip := by
  intro alternativeCount tag valid
  rcases valid with ⟨tagPositive, tagBound, countBound⟩
  have storedSmall : tag - 1 < 256 := by omega
  have loadedSmall : tag - 1 + 1 < 256 := by omega
  constructor
  · simp only [storeSelector, Nat.mod_eq_of_lt storedSmall, loadSelector,
      Nat.mod_eq_of_lt loadedSmall]
    omega
  · simp only [storeSelector, Nat.mod_eq_of_lt storedSmall]
    omega

/-- `===`-equal modeled bits values always receive the same object identity hash, even
when primitive/aggregate padding or inactive inline-Union bytes differ. -/
def ObjectIdConsistent : Prop :=
  ∀ a b, runtimeEgal a b → runtimeObjectId a = runtimeObjectId b

theorem objectIdConsistent_proven : ObjectIdConsistent := by
  intro a b equal
  exact congrArg hashCanonical equal

/-- Full-domain identity statement for the recursive runtime-value model. It covers nested
structs, inline unions, pointers, primitive unused bits, and all modeled padding locations. -/
def BitsIdentityFieldwise : Prop :=
  ∀ a b, runtimeEgal a b ↔ canonical a = canonical b

theorem bitsIdentityFieldwise_proven : BitsIdentityFieldwise := by
  intro a b
  rfl

/-- Codegen and runtime must use the same final byte for each inline-Union selector. The
representability clause is separate from tag range and catches descriptor truncation. -/
def CodegenSelectorAddressAgreement : Prop :=
  ∀ (fields : List Field) (nUninitialized : Nat) (vectorElement : Option TypeLayout)
      (out : ComputedLayout),
    (∀ field ∈ fields, TypeValid field.ty) →
    nUninitialized ≤ fields.length →
    computeFields fields nUninitialized vectorElement = .ok out →
    ∀ (index : Nat) (field : Field) (stored : FieldDesc),
      fields[index]? = some field → isUnion field.ty = true →
      out.layout.fields[index]? = some stored →
      stored.size = intendedFieldSize field ∧ 0 < stored.size ∧
        stored.offset + stored.size - 1 < out.layout.size

theorem codegenSelectorAddressAgreement_refuted :
    ¬ CodegenSelectorAddressAgreement := by
  intro sound
  have valid : ∀ field ∈ overflowingFields, TypeValid field.ty := by
    intro field member
    simp only [overflowingFields, List.mem_singleton] at member
    subst field
    exact overflowingTypeValid
  have agreement := sound overflowingFields 0 none overflowingOutput valid (by decide)
    overflowingComputed 0 overflowingField { offset := 0, size := 0, isptr := false }
    (by rfl) (by rfl) (by rfl)
  have preserved := agreement.1
  rw [overflowingIntendedSize] at preserved
  change 0 = 2^31 at preserved
  exact (Nat.ne_of_gt (Nat.two_pow_pos 31)) preserved.symm

/-- All stored layout fields preserve their source values whenever those values fit the C
carrier widths: UInt32 sizes/counts/offsets, UInt16 alignment, signed first pointer, and the
selected 7/15/31-bit descriptor width. -/
def LayoutStorageWidthsSound : Prop :=
  ∀ (size alignment npointers : UInt32) (fields : List FieldDesc) (pointers : List Nat)
      (haspadding isbitsegal : Bool) (layout : LayoutRec),
    alignment ≠ 0 → alignment.toNat < 2^16 →
    (∀ field ∈ fields, field.size < 2^31 ∧ field.offset < 2^32) →
    (∀ pointer ∈ pointers, pointer < 2^32) →
    getLayout size alignment npointers fields pointers haspadding isbitsegal = .ok layout →
    layout.size = size.toNat ∧ layout.alignment = alignment.toNat ∧
      layout.npointers = npointers.toNat ∧ layout.nfields = fields.length

private def appendixReasonableFieldDesc (field : FieldDesc) : Prop :=
  field.offset ≤ 2^31 ∧ field.size ≤ 2^31

private def appendixReasonableLayout (layout : LayoutRec) : Prop :=
  layout.size ≤ 2^31 ∧ layout.nfields ≤ 2^31 ∧
  layout.alignment ≤ 2^31 ∧ layout.npointers ≤ 2^31 ∧
  layout.firstPtr.natAbs ≤ 2^31 ∧ layout.unusedBits ≤ 2^31 ∧
  layout.fields.length ≤ 2^31 ∧
  (∀ field ∈ layout.fields, appendixReasonableFieldDesc field) ∧
  layout.pointers.length ≤ 2^31 ∧
  (∀ pointer ∈ layout.pointers, pointer ≤ 2^31)

private def appendixReasonableTypeLayout (ty : TypeLayout) : Prop :=
  appendixReasonableLayout ty.layout ∧ ty.nUninitialized ≤ 2^31

private def appendixReasonableFieldType : FieldType → Prop
  | .datatype ty => appendixReasonableTypeLayout ty
  | .union a b => appendixReasonableFieldType a ∧ appendixReasonableFieldType b
  | .boxed _ => True

private def appendixReasonableField (field : Field) : Prop :=
  appendixReasonableFieldType field.ty ∧ field.typeId ≤ 2^31

private def appendixReasonableVectorElement : Option TypeLayout → Prop
  | none => True
  | some ty => appendixReasonableTypeLayout ty

mutual
  private def appendixReasonableRuntimeValue : RuntimeValue → Prop
    | .primitive logical padding =>
      logical.length ≤ 2^31 ∧ padding.length ≤ 2^31
    | .aggregate fields padding =>
      fields.length ≤ 2^31 ∧ appendixReasonableRuntimeValues fields ∧
      padding.length ≤ 2^31
    | .inlineUnion selector payload inactive =>
      selector ≤ 2^31 ∧ appendixReasonableRuntimeValue payload ∧
      inactive.length ≤ 2^31
    | .pointer identity => identity ≤ 2^31

  private def appendixReasonableRuntimeValues : List RuntimeValue → Prop
    | [] => True
    | value :: rest =>
      appendixReasonableRuntimeValue value ∧ appendixReasonableRuntimeValues rest
end

/-- Exact UInt8 leaf metadata, including its primitive classification. -/
private def appendixByteLayout : TypeLayout :=
  { layout :=
      { size := 1, nfields := 0, alignment := 1, haspadding := false,
        isbitsegal := true, fielddesc := .fd8, npointers := 0, firstPtr := -1 },
    primitive := true, pointerEgal := false }

/-- The actual three-field layout of P31, where P0 is empty and
Pn = (Pn-1, Pn-1, UInt8). No large field list or object value is constructed. -/
private def appendixPayloadLayout : TypeLayout :=
  { layout :=
      { size := 2^31 - 1, nfields := 3, alignment := 1, haspadding := false,
        isbitsegal := true, fielddesc := .fd32, npointers := 0, firstPtr := -1,
        fields :=
          [{ offset := 0, size := 2^30 - 1, isptr := false },
           { offset := 2^30 - 1, size := 2^30 - 1, isptr := false },
           { offset := 2^31 - 2, size := 1, isptr := false }] },
    pointerEgal := false }

private def appendixUnion : FieldType :=
  .union (.datatype appendixByteLayout) (.datatype appendixPayloadLayout)

private def appendixUnionField : Field := { ty := appendixUnion, typeId := 1 }
private def appendixUnionFields : List Field := [appendixUnionField]

private theorem appendixUnionValid : TypeValid appendixUnion := by
  constructor
  · simp [appendixUnion, TypeValid, ChildValid, appendixByteLayout, ptrEntryBound]
    exact ⟨0, by decide⟩
  · simp [appendixUnion, TypeValid, ChildValid, appendixPayloadLayout, ptrEntryBound]
    exact ⟨0, by decide⟩

private theorem appendixUnionComputed :
    computeFields appendixUnionFields 0 none = .ok overflowingOutput := by
  rfl

private theorem appendixUnionIntendedSize :
    intendedFieldSize appendixUnionField = 2^31 := by
  rfl

private theorem appendixOverflowingReasonable :
    appendixReasonableField appendixUnionField := by
  simp [appendixReasonableField, appendixReasonableFieldType,
    appendixReasonableTypeLayout, appendixReasonableLayout,
    appendixReasonableFieldDesc, appendixUnionField, appendixUnion,
    appendixByteLayout, appendixPayloadLayout]

private theorem appendixOverflowingAllReasonable :
    ∀ field ∈ appendixUnionFields, appendixReasonableField field := by
  intro field member
  simp only [appendixUnionFields, List.mem_singleton] at member
  subst field
  exact appendixOverflowingReasonable

private theorem appendixOverflowingAllValid :
    ∀ field ∈ appendixUnionFields, TypeValid field.ty := by
  intro field member
  simp only [appendixUnionFields, List.mem_singleton] at member
  subst field
  exact appendixUnionValid

private theorem appendixGetLayoutHeaders
    {size alignment npointers : UInt32} {fields : List FieldDesc}
    {pointers : List Nat} {haspadding isbitsegal : Bool} {layout : LayoutRec}
    (alignmentBound : alignment.toNat < 2^16)
    (countBound : fields.length < 2^32)
    (result : getLayout size alignment npointers fields pointers
      haspadding isbitsegal = .ok layout) :
    layout.size = size.toNat ∧ layout.alignment = alignment.toNat ∧
    layout.npointers = npointers.toNat ∧ layout.nfields = fields.length := by
  unfold getLayout at result
  split at result
  · cases result
  · dsimp only at result
    split at result
    · cases result
    · cases result
      refine ⟨rfl, ?_, rfl, ?_⟩
      · rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt alignmentBound]
      · rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt countBound]

/-- All independent layout inputs, including nested metadata and counts, are bounded. -/
def StoredFieldSizesSoundReasonable : Prop :=
  ∀ (fields : List Field) (nUninitialized : Nat) (vectorElement : Option TypeLayout)
      (out : ComputedLayout),
    fields.length ≤ 2^31 →
    (∀ field ∈ fields, appendixReasonableField field) →
    nUninitialized ≤ 2^31 → appendixReasonableVectorElement vectorElement →
    (∀ field ∈ fields, TypeValid field.ty) →
    nUninitialized ≤ fields.length →
    computeFields fields nUninitialized vectorElement = .ok out →
    ∀ (index : Nat) (field : Field) (stored : FieldDesc),
      index ≤ 2^31 → appendixReasonableField field →
      fields[index]? = some field →
      out.layout.fields[index]? = some stored →
      stored.size = intendedFieldSize field

theorem StoredFieldSizesSoundReasonable_weaken :
    StoredFieldSizesSound → StoredFieldSizesSoundReasonable := by
  intro full fields nUninitialized vectorElement out _ _ _ _
    valid count result index field stored _ _ present packed
  apply full fields nUninitialized vectorElement out valid count result index field stored
  · apply present
  · apply packed

/-- The inclusive input bound still contains the accepted payload size 2^31-1. -/
theorem StoredFieldSizesSoundReasonable_refuted :
    ¬ StoredFieldSizesSoundReasonable := by
  intro sound
  have preserved := sound appendixUnionFields 0 none overflowingOutput
    (by decide) appendixOverflowingAllReasonable (by decide) (by trivial)
    appendixOverflowingAllValid (by decide) appendixUnionComputed
    0 appendixUnionField { offset := 0, size := 0, isptr := false }
    (by decide) appendixOverflowingReasonable (by rfl) (by rfl)
  rw [appendixUnionIntendedSize] at preserved
  change 0 = 2^31 at preserved
  exact (Nat.ne_of_gt (Nat.two_pow_pos 31)) preserved.symm

def ObjectIdConsistentReasonable : Prop :=
  ∀ a b,
    appendixReasonableRuntimeValue a → appendixReasonableRuntimeValue b →
    runtimeEgal a b → runtimeObjectId a = runtimeObjectId b

theorem ObjectIdConsistentReasonable_weaken :
    ObjectIdConsistent → ObjectIdConsistentReasonable := by
  intro full a b _ _ equal
  apply full a b
  apply equal

theorem ObjectIdConsistentReasonable_proven : ObjectIdConsistentReasonable := by
  intro a b _ _ equal
  exact congrArg hashCanonical equal

/-- The exact model property; no additional byte-refinement claim is made. -/
theorem ObjectIdConsistent_proven : ObjectIdConsistent :=
  objectIdConsistent_proven

def BitsIdentityFieldwiseReasonable : Prop :=
  ∀ a b,
    appendixReasonableRuntimeValue a → appendixReasonableRuntimeValue b →
    (runtimeEgal a b ↔ canonical a = canonical b)

theorem BitsIdentityFieldwiseReasonable_weaken :
    BitsIdentityFieldwise → BitsIdentityFieldwiseReasonable := by
  intro full a b _ _
  apply full a b

theorem BitsIdentityFieldwiseReasonable_proven : BitsIdentityFieldwiseReasonable := by
  intro a b _ _
  rfl

theorem BitsIdentityFieldwise_proven : BitsIdentityFieldwise :=
  bitsIdentityFieldwise_proven

def CodegenSelectorAddressAgreementReasonable : Prop :=
  ∀ (fields : List Field) (nUninitialized : Nat) (vectorElement : Option TypeLayout)
      (out : ComputedLayout),
    fields.length ≤ 2^31 →
    (∀ field ∈ fields, appendixReasonableField field) →
    nUninitialized ≤ 2^31 → appendixReasonableVectorElement vectorElement →
    (∀ field ∈ fields, TypeValid field.ty) →
    nUninitialized ≤ fields.length →
    computeFields fields nUninitialized vectorElement = .ok out →
    ∀ (index : Nat) (field : Field) (stored : FieldDesc),
      index ≤ 2^31 → appendixReasonableField field →
      fields[index]? = some field → isUnion field.ty = true →
      out.layout.fields[index]? = some stored →
      stored.size = intendedFieldSize field ∧ 0 < stored.size ∧
        stored.offset + stored.size - 1 < out.layout.size

theorem CodegenSelectorAddressAgreementReasonable_weaken :
    CodegenSelectorAddressAgreement → CodegenSelectorAddressAgreementReasonable := by
  intro full fields nUninitialized vectorElement out _ _ _ _
    valid count result index field stored _ _ present union packed
  apply full fields nUninitialized vectorElement out valid count result index field stored
  · apply present
  · apply union
  · apply packed

theorem CodegenSelectorAddressAgreementReasonable_refuted :
    ¬ CodegenSelectorAddressAgreementReasonable := by
  intro sound
  have agreement := sound appendixUnionFields 0 none overflowingOutput
    (by decide) appendixOverflowingAllReasonable (by decide) (by trivial)
    appendixOverflowingAllValid (by decide) appendixUnionComputed
    0 appendixUnionField { offset := 0, size := 0, isptr := false }
    (by decide) appendixOverflowingReasonable (by rfl) (by rfl) (by rfl)
  have preserved := agreement.1
  rw [appendixUnionIntendedSize] at preserved
  change 0 = 2^31 at preserved
  exact (Nat.ne_of_gt (Nat.two_pow_pos 31)) preserved.symm

def LayoutStorageWidthsSoundReasonable : Prop :=
  ∀ (size alignment npointers : UInt32) (fields : List FieldDesc) (pointers : List Nat)
      (haspadding isbitsegal : Bool) (layout : LayoutRec),
    size.toNat ≤ 2^31 → alignment.toNat ≤ 2^31 → npointers.toNat ≤ 2^31 →
    fields.length ≤ 2^31 → pointers.length ≤ 2^31 →
    (∀ field ∈ fields, appendixReasonableFieldDesc field) →
    (∀ pointer ∈ pointers, pointer ≤ 2^31) →
    alignment ≠ 0 → alignment.toNat < 2^16 →
    (∀ field ∈ fields, field.size < 2^31 ∧ field.offset < 2^32) →
    (∀ pointer ∈ pointers, pointer < 2^32) →
    getLayout size alignment npointers fields pointers haspadding isbitsegal = .ok layout →
    layout.size = size.toNat ∧ layout.alignment = alignment.toNat ∧
      layout.npointers = npointers.toNat ∧ layout.nfields = fields.length

theorem LayoutStorageWidthsSoundReasonable_weaken :
    LayoutStorageWidthsSound → LayoutStorageWidthsSoundReasonable := by
  intro full size alignment npointers fields pointers haspadding isbitsegal layout
    _ _ _ _ _ _ _ nonzero alignmentBound fieldsBound pointersBound result
  apply full size alignment npointers fields pointers haspadding isbitsegal layout
  · apply nonzero
  · apply alignmentBound
  · apply fieldsBound
  · apply pointersBound
  · apply result

theorem LayoutStorageWidthsSoundReasonable_proven :
    LayoutStorageWidthsSoundReasonable := by
  intro size alignment npointers fields pointers haspadding isbitsegal layout
    _ _ _ countBound _ _ _ _ alignmentBound _ _ result
  exact appendixGetLayoutHeaders alignmentBound (by omega) result

/-- Proposed statement repair: jl_get_layout takes nfields in uint32_t
(src/datatype.c:191-200), and the stored member has the same carrier
(src/julia.h:723-727). The remaining statement is unchanged. -/
def LayoutStorageWidthsSoundRepresentable : Prop :=
  ∀ (size alignment npointers : UInt32) (fields : List FieldDesc) (pointers : List Nat)
      (haspadding isbitsegal : Bool) (layout : LayoutRec),
    fields.length < 2^32 →
    alignment ≠ 0 → alignment.toNat < 2^16 →
    (∀ field ∈ fields, field.size < 2^31 ∧ field.offset < 2^32) →
    (∀ pointer ∈ pointers, pointer < 2^32) →
    getLayout size alignment npointers fields pointers haspadding isbitsegal = .ok layout →
    layout.size = size.toNat ∧ layout.alignment = alignment.toNat ∧
      layout.npointers = npointers.toNat ∧ layout.nfields = fields.length

theorem LayoutStorageWidthsSoundRepresentable_proven :
    LayoutStorageWidthsSoundRepresentable := by
  intro size alignment npointers fields pointers haspadding isbitsegal layout
    countBound _ alignmentBound _ _ result
  exact appendixGetLayoutHeaders alignmentBound countBound result

open JuliaLean.Registry

/-- Independent entry list for the datatype-layout bug-hunt extension. -/
def entries : List Entry := [
  { id := "layout-ext-union-field-size-preserved"
    juliaFile := "src/datatype.c"
    juliaFns := ["jl_islayout_inline", "jl_compute_field_offsets", "jl_get_layout"]
    statement := "Every valid source field's full storage size, including an inline-Union selector byte, is representable in and preserved by the selected compact field descriptor."
    source := "invariant; src/datatype.c:403-440,758-833; src/julia.h:697-713 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .refuted
    prop := ``StoredFieldSizesSound
    thm := some ``storedFieldSizesSound_refuted
    rprop := some ``StoredFieldSizesSoundReasonable
    rweaken := some ``StoredFieldSizesSoundReasonable_weaken
    rstatus := .refuted
    rthm := some ``StoredFieldSizesSoundReasonable_refuted
    issue := "No duplicate found in JuliaLang/julia searches for inline Union field size overflow, 31-bit field descriptor selector, 2147483648 field size, or jl_fielddesc32 size zero."
    notes := "Runtime confirmation: repro/datatype-inline-union-field-size-overflow.jl. A 2^31-1-byte valid nested payload passes the pre-selector limit check; the selector raises the intended size to 2^31, which the 31-bit field-size member stores as zero." },
  { id := "layout-ext-union-selector-roundtrip"
    juliaFile := "src/cgutils.cpp"
    juliaFns := ["emit_load_tindex", "typed_store", "emit_unionmove"]
    statement := "For every valid inline-Union alternative count and one-based tag, storing tag minus one and loading it plus one round-trips and the stored selector remains in range."
    source := "src/datatype.c:403-440; src/cgutils.cpp:2546-2554,2771-2774,4334-4404 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven
    prop := ``SelectorRoundTrip
    thm := some ``selectorRoundTrip_proven
    notes := "PROOF: Natural-number byte encoding plus the source limit of fewer than 127 alternatives proves subtraction/addition cannot wrap and the stored zero-based selector is in range." },
  { id := "layout-ext-objectid-egal-consistent"
    juliaFile := "src/builtins.c"
    juliaFns := ["primitive_bits_equal", "compare_fields", "jl_egal__bits", "immut_id_", "jl_object_id"]
    statement := "For every modeled bits value, objectid is consistent with === while ignoring primitive and aggregate padding and inactive inline-Union payload bytes."
    source := "src/builtins.c:101-193,374-384,389-407,490-596 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven
    prop := ``ObjectIdConsistent
    thm := some ``ObjectIdConsistent_proven
    rprop := some ``ObjectIdConsistentReasonable
    rweaken := some ``ObjectIdConsistentReasonable_weaken
    rstatus := .proven
    rthm := some ``ObjectIdConsistentReasonable_proven
    notes := "The proof covers canonical values, which exclude padding and inactive Union bytes. Runtime-byte refinement is outside the modeled property." },
  { id := "layout-ext-bits-identity-fieldwise"
    juliaFile := "src/builtins.c"
    juliaFns := ["primitive_bits_equal", "compare_fields", "jl_egal__bits"]
    statement := "For every bits value over the full modeled domain, runtime === agrees exactly with independent field-wise identity, including nested padding, inline unions, pointers, and odd-width primitives."
    source := "src/builtins.c:58-68,101-193,374-384; src/datatype.c:747-872 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven
    prop := ``BitsIdentityFieldwise
    thm := some ``BitsIdentityFieldwise_proven
    rprop := some ``BitsIdentityFieldwiseReasonable
    rweaken := some ``BitsIdentityFieldwiseReasonable_weaken
    rstatus := .proven
    rthm := some ``BitsIdentityFieldwiseReasonable_proven
    notes := "The equivalence holds in the canonical-value model. Refinement from runtime bytes, layout flags, and Union selector bytes is outside the modeled property." },
  { id := "layout-ext-codegen-selector-address"
    juliaFile := "src/cgutils.cpp"
    juliaFns := ["emit_getfield_knownidx", "typed_load", "typed_store", "emit_unionmove"]
    statement := "For every valid inline-Union field, codegen's selector address is the final representable byte of the runtime field interval."
    source := "src/datatype.c:759,765,827; src/cgutils.cpp:1067-1068,2546-2554,3617-3623,4334-4404,4569-4604 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .refuted
    prop := ``CodegenSelectorAddressAgreement
    thm := some ``codegenSelectorAddressAgreement_refuted
    rprop := some ``CodegenSelectorAddressAgreementReasonable
    rweaken := some ``CodegenSelectorAddressAgreementReasonable_weaken
    rstatus := .refuted
    rthm := some ``CodegenSelectorAddressAgreementReasonable_refuted
    issue := "No duplicate found in JuliaLang/julia searches for inline Union field size overflow, 31-bit field descriptor selector, 2147483648 field size, or jl_fielddesc32 size zero."
    notes := "The same confirmed 2^31-byte field stores descriptor size zero. Codegen computes the selector as field size minus one, so it cannot address the runtime's final selector byte from that descriptor. Runtime confirmation: repro/datatype-inline-union-field-size-overflow.jl." },
  { id := "layout-ext-layout-storage-widths"
    juliaFile := "src/datatype.c"
    juliaFns := ["jl_get_layout", "jl_compute_field_offsets", "jl_get_genericmemory_layout"]
    statement := "Whenever layout inputs fit their documented C carriers, every stored header, field descriptor, and pointer-table value equals its source value."
    source := "src/datatype.c:191-317,523-639,729-879; src/julia.h:697-754 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .todo
    prop := ``LayoutStorageWidthsSound
    rprop := some ``LayoutStorageWidthsSoundReasonable
    rweaken := some ``LayoutStorageWidthsSoundReasonable_weaken
    rstatus := .proven
    rthm := some ``LayoutStorageWidthsSoundReasonable_proven
    notes := "The full statement omits fields.length < 2^32 before UInt32 count packing. LayoutStorageWidthsSoundRepresentable covers counts that fit." }
]

end JuliaLean.Codegen.Layout.Ext
