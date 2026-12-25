import JuliaLean.Codegen.Layout.Datatype
import JuliaLean.Codegen.Layout.PaddingStep
import JuliaLean.Registry.Types
import JuliaLean.Reasonable

namespace JuliaLean.Codegen.Layout.Properties
open Datatype

/-- src/cgutils.cpp:721-740. Types use the separate 16-byte GC header guarantee. -/
def juliaAlignment (datatypeObject : Bool) (layout : LayoutRec) : Nat :=
  if datatypeObject then 16 else if layout.alignment > jlHeapAlignment then
    jlHeapAlignment else layout.alignment

/-- A source-valid 32-KiB primitive keeps the vector-alignment counterexample small.
Two vector elements have the same 65536-byte preferred alignment as 8192 Int64 elements. -/
def alignmentCounterexamplePrimitive : TypeLayout :=
  { layout :=
      { size := 32768, nfields := 0, alignment := 16, haspadding := false,
        isbitsegal := true, fielddesc := .fd8, npointers := 0, firstPtr := -1 },
    primitive := true, pointerEgal := true }

def alignmentCounterexampleField : Field :=
  { ty := .datatype alignmentCounterexamplePrimitive, typeId := 1 }

def alignmentCounterexampleFields : List Field :=
  List.replicate 2 alignmentCounterexampleField

def alignmentCounterexampleLayout : ComputedLayout :=
  { layout :=
      { size := 65536, nfields := 2, alignment := 0, haspadding := false,
        isbitsegal := true, fielddesc := .fd32, npointers := 0, firstPtr := -1,
        fields :=
          [{ offset := 0, size := 32768, isptr := false },
           { offset := 32768, size := 32768, isptr := false }] }
    zeroinit := false }

theorem alignmentCounterexampleComputed :
    computeFields alignmentCounterexampleFields 0 (some alignmentCounterexamplePrimitive) =
      .ok alignmentCounterexampleLayout := by
  rfl

/-- src/codegen.cpp:4645-4653,5132-5139; src/cgutils.cpp:738-740. -/
def memoryAlignment (layout : LayoutRec) : Nat := min layout.alignment jlHeapAlignment

/-- Every successfully computed datatype layout must yield a positive codegen alignment
within the allocator guarantee. Positivity is part of the promise: zero is not an alignment. -/
def HeapAlignmentSound : Prop :=
  ∀ fields nUninitialized vectorElement out,
    computeFields fields nUninitialized vectorElement = .ok out →
    ∀ datatypeObject,
      0 < juliaAlignment datatypeObject out.layout ∧
        juliaAlignment datatypeObject out.layout ≤ jlHeapAlignment

theorem heapAlignmentSound_refuted : ¬ HeapAlignmentSound := by
  intro h
  have positive := (h alignmentCounterexampleFields 0
    (some alignmentCounterexamplePrimitive) alignmentCounterexampleLayout
    alignmentCounterexampleComputed false).1
  simp [juliaAlignment, alignmentCounterexampleLayout] at positive

/-- `1e2758e753~1:src/codegen.cpp:8926-8933` attached LLVM's preferred
alignment for the sret return type directly. The fixed source caps that independent
LLVM type-layout fact at `MAX_ALIGN`; it is not the Julia datatype alignment. -/
def SretAlignmentPromiseSound (emit : Nat → Nat) : Prop :=
  ∀ preferred address, (∃ k, preferred = 2^k) → maxAlign ∣ address →
    emit preferred ∣ address

def sretAlignmentFixed (preferred : Nat) : Nat := min preferred maxAlign

def SretAlignmentSound : Prop := SretAlignmentPromiseSound sretAlignmentFixed

theorem sretAlignmentSound : SretAlignmentSound := by
  intro preferred address hp ha
  obtain ⟨k, rfl⟩ := hp
  unfold sretAlignmentFixed maxAlign
  by_cases hlarge : 16 ≤ 2^k
  · rw [Nat.min_eq_right hlarge]
    exact ha
  · have hpow : 2^k ≤ 2^4 := by omega
    have hk : k ≤ 4 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
    rw [Nat.min_eq_left (by omega)]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) ha

/-- The memory data-pointer alignment promises have the same allocator bound. -/
def MemoryAlignmentSound : Prop :=
  ∀ layout, memoryAlignment layout ≤ jlHeapAlignment

theorem memoryAlignmentSound : MemoryAlignmentSound := by
  intro layout
  exact Nat.min_le_right _ _

/-- src/cgutils.cpp:3763-3784. Selector bytes are included for allocation size
only; memoryref pointer arithmetic uses add_isunion=false. -/
def emittedElementSize (layout : LayoutRec) (addUnion : Bool) : UInt64 :=
  UInt64.ofNat (layout.size + if layout.arrayelemIsunion && addUnion then 1 else 0)

/-- src/cgutils.cpp:5120-5127. A union/ghost reference stores an index, whereas
other references store an element address. The caller has checked the index. -/
def memoryrefDirect (layout : LayoutRec) (base index : UInt64) : UInt64 :=
  let idx0 := index - 1
  if (!layout.arrayelemIsboxed && layout.arrayelemIsunion) || layout.size == 0 then idx0
  else base + idx0 * emittedElementSize layout false

/-- src/codegen.cpp:5155-5183. Selector storage is after ALL payload slots;
locked atomic values begin after the mutex in each slot. -/
def memoryrefPayload (layout : LayoutRec) (base index : UInt64) : UInt64 :=
  if layout.arrayelemIsunion then base + (index - 1) * UInt64.ofNat layout.size
  else memoryrefDirect layout base index + if layout.arrayelemIslocked then 16 else 0

def memoryrefSelector (layout : LayoutRec) (base length index : UInt64) : UInt64 :=
  base + length * UInt64.ofNat layout.size + (index - 1)

/-- Independent storage specification: each slot contains the aligned payload,
plus a lock when it cannot be represented by one supported atomic operation.
The selector plane is separate and does not increase the element stride. -/
def storageBytes (ty : FieldType) (atomic : Bool) : Nat :=
  match inlineSize ty with
  | none => ptrSize
  | some r =>
    if atomic && isUnion ty then ptrSize else
      let payload := lltAlign r.size.toNat r.alignment.toNat
      if !atomic then payload
      else if payload > maxAtomicSize then
        lltAlign (payload + lltAlign mutexSize jlSmallByteAlignment)
          (max r.alignment.toNat ptrSize)
      else if payload == 0 then 0 else nextPowerOfTwo payload

/-- Exclusive bound of one decoded pointer-table entry: the table is
`uint8_t ptr8[]`, `uint16_t ptr16[]` or `uint32_t ptr32[]` by `fielddesc_type`
(src/julia.h:747-752). -/
def ptrEntryBound : FDKind → Nat
  | .fd8 => 2^8
  | .fd16 => 2^16
  | .fd32 => 2^32

/-- Valid resolved child metadata, from julia.h:697-752 and the constructor
jl_get_layout (src/datatype.c:205-290): every decoded pointer entry fits its
descriptor width, and a nonnegative `first_ptr` is the first table entry
(src/datatype.c:229). The field descriptor table holds `nfields` entries whose
packed `offset` and `size` fit the descriptor width (`size` has one bit fewer,
julia.h:697-713), and every pointer word lies inside some field
(src/datatype.c:845-868 generates pointer words only from field contents).
This does not assume the padding flag is correct. Historical raw-size
primitives satisfy it as well. -/
def ChildValid (t : TypeLayout) : Prop :=
  t.layout.size < 2^31 ∧
  (∃ k, t.layout.alignment = 2^k ∧ k < 16) ∧
  t.layout.npointers < 2^32 ∧
  (t.layout.firstPtr < 0 ∨ t.layout.pointers.length = t.layout.npointers) ∧
  (∀ p ∈ t.layout.pointers, p * ptrSize + ptrSize ≤ t.layout.size) ∧
  (∀ p ∈ t.layout.pointers, p < ptrEntryBound t.layout.fielddesc) ∧
  (0 ≤ t.layout.firstPtr → t.layout.pointers.head? = some t.layout.firstPtr.toNat) ∧
  t.layout.fields.length = t.layout.nfields ∧
  (∀ f ∈ t.layout.fields, f.offset < ptrEntryBound t.layout.fielddesc ∧
    f.size < ptrEntryBound t.layout.fielddesc / 2) ∧
  (∀ p ∈ t.layout.pointers, ∃ f ∈ t.layout.fields,
    f.offset ≤ p * ptrSize ∧ p * ptrSize + ptrSize ≤ f.offset + f.size)

def TypeValid : FieldType → Prop
  | .datatype t => ChildValid t
  | .union a b => TypeValid a ∧ TypeValid b
  | .boxed _ => True

/-- Codegen addresses must agree with the independent slot-storage contract for
all representable allocations, including selectors and lock-prefixed payloads. -/
def MemoryStrideAgreement : Prop :=
  ∀ ty atomic out, TypeValid ty → genericMemory ty atomic = .ok out →
    out.layout.size = storageBytes ty atomic ∧
    ∀ (base length index : UInt64),
      1 ≤ index.toNat → index.toNat ≤ length.toNat →
      base.toNat + length.toNat * (out.layout.size +
        if out.layout.arrayelemIsunion then 1 else 0) < 2^64 →
      (out.layout.size = 0 →
        (memoryrefDirect out.layout base index).toNat = index.toNat - 1) ∧
      (out.layout.size ≠ 0 →
        (memoryrefPayload out.layout base index).toNat =
          base.toNat + (index.toNat - 1) * storageBytes ty atomic +
            (if out.layout.arrayelemIslocked then mutexSize else 0)) ∧
      (out.layout.arrayelemIsunion = true →
        (memoryrefSelector out.layout base length index).toNat =
          base.toNat + length.toNat * storageBytes ty atomic + index.toNat - 1)

/-- Value bytes before storage-class widening. Union fields never take the
byte-wise identity path; their selector and alternative bytes are handled apart. -/
def contentBytes (f : Field) : Nat :=
  if (inlineSize f.ty).isSome && (!f.atomic || !isUnion f.ty) then
    match f.ty with
    | .datatype t => t.layout.size
    | _ => 0
  else ptrSize

/-- Byte-wise identity cannot inspect internal storage-class gaps. The contract
quantifies over all resolved field lists of every source datatype and does not
assume the output flags. `parentMutable` is whether the datatype is mutable;
source validity allows atomic fields only in mutable datatypes
(src/datatype.c:909-911). Byte-wise `===` applies only to immutable datatypes
(mutable ones compare by address), so the bytes promise is stated for those. -/
def PaddingFlagsSound
    (compute : List Field → Nat → Option TypeLayout → Except LayoutError ComputedLayout) : Prop :=
  ∀ (parentMutable : Bool) fields nUninitialized vectorElement out,
    (∀ f ∈ fields, TypeValid f.ty) →
    (∀ f ∈ fields, f.atomic = true → parentMutable = true) →
    nUninitialized ≤ fields.length →
    compute fields nUninitialized vectorElement = .ok out →
    parentMutable = false →
    out.layout.haspadding = false → out.layout.isbitsegal = true →
    out.layout.size = (fields.map contentBytes).sum

def StructPaddingSound : Prop := PaddingFlagsSound (fun fs n v => computeFields fs n v)

private theorem align64_ge (x a : UInt64) (ha : 0 < a.toNat)
    (hadd : x.toNat + a.toNat < 2^64) : x.toNat ≤ (align64 x a).toNat := by
  have hs : (x + a).toNat = x.toNat + a.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hadd]
  have h₁ : (1 : UInt64) ≤ x + a := UInt64.le_iff_toNat_le.mpr (by
    change 1 ≤ (x + a).toNat
    omega)
  have h₂ : (1 : UInt64) ≤ a := UInt64.le_iff_toNat_le.mpr ha
  let w := (x + a - 1).toBitVec
  let m := (a - 1).toBitVec
  let high := w &&& ~~~m
  let low := w &&& m
  have hd : high &&& low = 0 := by
    change (w &&& ~~~m) &&& (w &&& m) = 0
    rw [BitVec.and_assoc w (~~~m), ← BitVec.and_assoc (~~~m) w m,
      BitVec.and_comm (~~~m) w, BitVec.and_assoc w (~~~m) m, BitVec.not_and_self]
    simp
  have hw : high ||| low = w := by
    change (w &&& ~~~m) ||| (w &&& m) = w
    rw [← BitVec.and_or_distrib_left, BitVec.not_or_self, BitVec.and_allOnes]
  have hsum := congrArg BitVec.toNat ((BitVec.add_eq_or_of_and_eq_zero high low hd).trans hw)
  have hval : w.toNat = x.toNat + a.toNat - 1 := by
    change (x + a - 1).toNat = _
    rw [UInt64.toNat_sub_of_le _ _ h₁, hs]
    rfl
  have hm : m.toNat = a.toNat - 1 := by
    change (a - 1).toNat = _
    rw [UInt64.toNat_sub_of_le _ _ h₂]
    rfl
  have hl : low.toNat ≤ m.toNat := Nat.and_le_right
  change (high.toNat + low.toNat) % 2^64 = w.toNat at hsum
  have hmod := Nat.mod_le (high.toNat + low.toNat) (2^64)
  change x.toNat ≤ high.toNat
  omega

private theorem max64_bound (a b : UInt64) (h₁ : a.toNat < 2^32)
    (h₂ : b.toNat < 2^32) : (max a b).toNat < 2^32 := by
  change (if a ≤ b then b else a).toNat < _
  split <;> assumption

private theorem max64_zero_left (x : UInt64) : max 0 x = x := by
  have h : (0 : UInt64) ≤ x := UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)
  change (if 0 ≤ x then x else 0) = x
  simp [h]

theorem inlineDatatype_size_ge (t : TypeLayout) (r : InlineSize)
    (ht : ChildValid t) (hi : inlineSize (.datatype t) = some r) :
    t.layout.size ≤ r.size.toNat ∧ r.alignment.toNat < 2^32 := by
  obtain ⟨hs, ⟨k, hk, hk₁⟩, _⟩ := ht
  have hal : t.layout.alignment ≤ 2^15 := by
    rw [hk]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < t.layout.alignment := hk ▸ Nat.two_pow_pos k
  have hsz : (UInt64.ofNat t.layout.size).toNat = t.layout.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : t.layout.size < 2^64)]
  have ha : (UInt64.ofNat t.layout.alignment).toNat = t.layout.alignment := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : t.layout.alignment < 2^64)]
  have hge := align64_ge (UInt64.ofNat t.layout.size) (UInt64.ofNat t.layout.alignment)
    (by rw [ha]; exact hpos) (by rw [hsz, ha]; omega)
  rw [hsz] at hge
  cases hin : inlineAlloc t false <;> cases hp : t.primitive <;>
    simp [inlineSize, unionSize, hin, hp] at hi
  · subst r
    exact ⟨by rw [max64_zero_left, hsz]; exact Nat.le_refl _,
      max64_bound _ _ (by decide) (by rw [ha]; omega)⟩
  · subst r
    exact ⟨by rwa [max64_zero_left], max64_bound _ _ (by decide) (by rw [ha]; omega)⟩

private theorem paddingFieldTail (st : FieldState) (fsz al : UInt64) (hp be : Bool)
    (n : Nat) (hal : al.toNat < 2^32)
    (hstart : hp = false → be = true → st.size.toNat + fsz.toNat = n ∧
      st.size.toNat < 2^32 ∧ st.alignment.toNat < 2^32) :
    let sz := if al != 0 then align64 st.size al else st.size
    ¬ ((4294967295 : UInt64) - sz < fsz) →
    (hp || (al != 0 && sz != st.size)) = false → be = true →
    (sz + fsz).toNat = n ∧ (sz + fsz).toNat < 2^32 ∧
      (if al != 0 then max st.alignment al else st.alignment).toNat < 2^32 := by
  dsimp only
  intro hguard hpad he
  obtain ⟨hprev, hbound, halign⟩ := hstart (Bool.or_eq_false_iff.mp hpad).1 he
  have hsz : (if al != 0 then align64 st.size al else st.size) = st.size := by
    cases ha : (al != 0)
    · simp [ha]
    · simpa [ha] using (Bool.or_eq_false_iff.mp hpad).2
  rw [hsz] at hguard ⊢
  have hlim : st.size ≤ (4294967295 : UInt64) :=
    UInt64.le_iff_toNat_le.mpr (by change st.size.toNat ≤ 4294967295; omega)
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ hlim] at hguard
  change ¬ 4294967295 - st.size.toNat < fsz.toNat at hguard
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : st.size.toNat + fsz.toNat < 2^64)]
  refine ⟨hprev, by omega, ?_⟩
  split
  · exact max64_bound _ _ halign hal
  · exact halign

private theorem paddingPlaceField (st next : FieldState) (f : Field) (uninit : Bool) (n : Nat)
    (hat : f.atomic = false) (ht : TypeValid f.ty)
    (hprev : st.haspadding = false → st.isbitsegal = true →
      st.size.toNat = n ∧ st.size.toNat < 2^32 ∧ st.alignment.toNat < 2^32)
    (hl : st.needlock = false) (h : placeField true uninit st f = .ok next) :
    next.needlock = false ∧ (next.haspadding = false → next.isbitsegal = true →
      next.size.toNat = n + contentBytes f ∧ next.size.toNat < 2^32 ∧
      next.alignment.toNat < 2^32) := by
  cases hr : inlineSize f.ty with
  | none =>
    obtain ⟨hg, hs, ha, hp, he, hk⟩ := boxedPlacementFlags st next f uninit hr hat h
    have h8 : ((8 : UInt64) != 0) = true := by decide
    refine ⟨hk.trans hl, ?_⟩
    rw [hs, ha, hp, he]
    have hstart : st.haspadding = false → (st.isbitsegal && pointerEgal f.ty) = true →
        st.size.toNat + (8 : UInt64).toNat = n + contentBytes f ∧
          st.size.toNat < 2^32 ∧ st.alignment.toNat < 2^32 := by
      intro hp he
      simp only [Bool.and_eq_true] at he
      obtain ⟨hz, hb, hal⟩ := hprev hp he.1
      exact ⟨by simp [contentBytes, hr, ptrSize, hz], hb, hal⟩
    have htail := paddingFieldTail st 8 8 st.haspadding
      (st.isbitsegal && pointerEgal f.ty) (n + contentBytes f) (by decide) hstart
    simpa only [h8, ite_true, Bool.true_and] using htail hg
  | some r =>
    cases hty : f.ty with
    | boxed p => exact (inlineBoxedPlacementImpossible st next f uninit p r hty hr hat h).elim
    | union a b =>
      obtain ⟨he, hk⟩ := inlineUnionPlacementFlags st next f uninit a b r hty hr hat h
      exact ⟨hk.trans hl, fun _ h => Bool.noConfusion (he.symm.trans h)⟩
    | datatype t =>
      have ht' : ChildValid t := by simpa only [hty, TypeValid] using ht
      have hr' : inlineSize (.datatype t) = some r := by simpa only [hty] using hr
      obtain ⟨hge, hal⟩ := inlineDatatype_size_ge t r ht' hr'
      obtain ⟨hg, hs, ha, hp, he, hk⟩ := inlineDatatypePlacementFlags st next f uninit t r hty hr hat h
      refine ⟨hk.trans hl, ?_⟩
      rw [hs, ha, hp, he]
      apply paddingFieldTail
      · exact hal
      · intro hp he
        simp only [Bool.or_eq_false_iff, Bool.and_eq_true, decide_eq_false_iff_not] at hp he
        obtain ⟨hz, hb, ha⟩ := hprev hp.1.1 he.1.1.1
        have hle := hp.1.2
        have hsz : r.size.toNat = t.layout.size := by omega
        refine ⟨?_, hb, ha⟩
        simp [contentBytes, hty, hr', hat, hz, hsz]
      · exact hg

private theorem paddingFold (fs : List (Field × Nat)) (uninit : Nat → Bool)
    (st next : FieldState) (n : Nat)
    (hv : ∀ fi ∈ fs, fi.1.atomic = false ∧ TypeValid fi.1.ty)
    (hl : st.needlock = false)
    (hprev : st.haspadding = false → st.isbitsegal = true →
      st.size.toNat = n ∧ st.size.toNat < 2^32 ∧ st.alignment.toNat < 2^32)
    (h : fs.foldlM (fun s fi => placeField true (uninit fi.2) s fi.1) st = .ok next) :
    next.needlock = false ∧ (next.haspadding = false → next.isbitsegal = true →
      next.size.toNat = n + (fs.map (fun fi => contentBytes fi.1)).sum ∧
      next.size.toNat < 2^32 ∧ next.alignment.toNat < 2^32) := by
  induction fs generalizing st n with
  | nil =>
    change Except.ok st = Except.ok next at h
    cases h
    simpa using And.intro hl hprev
  | cons fi fs ih =>
    obtain ⟨ha, ht⟩ := hv fi (by simp)
    cases hn : placeField true (uninit fi.2) st fi.1 with
    | error e => simp [List.foldlM, hn, bind, Except.bind] at h
    | ok mid =>
      simp only [List.foldlM, hn, bind, Except.bind] at h
      obtain ⟨hm, hp⟩ := paddingPlaceField st mid fi.1 (uninit fi.2) n ha ht hprev hl hn
      simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using
        ih mid (n + contentBytes fi.1) (fun x hx => hv x (by simp [hx])) hm hp h

private theorem paddingLayoutFlags {size al np : UInt32} {fs : List FieldDesc}
    {ps : List Nat} {pad egal : Bool} {l : LayoutRec}
    (h : getLayout size al np fs ps pad egal = .ok l) :
    l.size = size.toNat ∧ l.haspadding = pad ∧ l.isbitsegal = egal ∧ al ≠ 0 := by
  by_cases ha : al = 0
  · simp [getLayout, ha, bind, throw, Except.bind] at h
  · simp only [getLayout, ha, beq_iff_eq, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
    split at h
    · simp [throw] at h
    · cases h
      exact ⟨rfl, rfl, rfl, ha⟩

theorem structPaddingSound : StructPaddingSound := by
  intro parent fields n vector out hv hat _ h hparent hp he
  have hn : ∀ f ∈ fields, f.atomic = false := by
    intro f hf
    simpa [hparent] using hat f hf
  change computeFields fields n vector = .ok out at h
  cases hf : fields.zipIdx.foldlM (fun s fi =>
      placeField true (decide (fi.2 ≥ fields.length - n)) s fi.1) ({} : FieldState) with
  | error e =>
    simp only [computeFields, hf, bind, Except.bind] at h
    cases h
  | ok st =>
    obtain ⟨hl, hfacts⟩ := paddingFold fields.zipIdx
      (fun i => decide (i ≥ fields.length - n)) {} st 0 (by
        intro fi hfi
        have hm : fi.1 ∈ fields := by
          have hmap : fi.1 ∈ fields.zipIdx.map Prod.fst := List.mem_map.mpr ⟨fi, hfi, rfl⟩
          simpa using hmap
        exact ⟨hn _ hm, hv _ hm⟩) rfl (by decide) hf
    simp only [computeFields, hf, hl, Bool.false_eq_true, ite_false, UInt64.add_zero,
      Bool.or_false, bind, Except.bind, pure, Except.pure] at h
    let v := if fields.all (fun f => f.typeId == (fields.head?.map Field.typeId).getD 0) then
      specialVectorAlignment (UInt64.ofNat fields.length) vector else (0 : UInt32)
    let a := max st.alignment (UInt64.ofNat v.toNat)
    let ds := st.reversedFields.reverse.map (fun f =>
      { f with offset := (UInt32.ofNat f.offset + UInt32.ofNat (0 : UInt64).toNat).toNat })
    let ps := (ds.zip fields).flatMap (fun df => fieldPointers df.1 df.2)
    have hzero : ¬ (4294967295 : UInt64) - st.size < 0 := Nat.not_lt_zero _
    rw [if_neg hzero] at h
    by_cases hvguard : (v.toNat % st.alignment.toNat != 0) = true
    · rw [if_pos hvguard] at h
      cases h
    rw [if_neg hvguard] at h
    by_cases hpguard : (ps.length != st.npointers.toNat) = true
    · rw [if_pos hpguard] at h
      cases h
    rw [if_neg hpguard] at h
    cases hg : getLayout (UInt32.ofNat (align64 st.size a).toNat) (UInt32.ofNat a.toNat)
        st.npointers ds ps (st.haspadding || decide (align64 st.size a > st.size)) st.isbitsegal with
    | error e =>
      rw [hg] at h
      cases h
    | ok l =>
      rw [hg] at h
      cases h
      obtain ⟨hs, hp', he', ha⟩ := paddingLayoutFlags hg
      rw [hp', Bool.or_eq_false_iff] at hp
      rw [he'] at he
      obtain ⟨hsum, hb, halign⟩ := hfacts hp.1 he
      have ha0 : 0 < a.toNat := by
        by_cases hh : a.toNat = 0
        · exfalso
          apply ha
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_ofNat', hh]
          rfl
        · omega
      have hab : a.toNat < 2^32 := by
        apply max64_bound st.alignment _ halign
        rw [UInt64.toNat_ofNat']
        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (UInt32.toNat_lt_size _)
      have hge := align64_ge st.size a ha0 (by omega)
      have hle : (align64 st.size a).toNat ≤ st.size.toNat := by
        have hneg : ¬ st.size < align64 st.size a := by simpa using hp.2
        exact Nat.le_of_not_gt hneg
      rw [hs, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega :
        (align64 st.size a).toNat < 2^32), Nat.le_antisymm hle hge, hsum]
      simp only [Nat.zero_add]
      change (fields.zipIdx.map (contentBytes ∘ Prod.fst)).sum = (fields.map contentBytes).sum
      rw [← List.map_map]
      simp

/-- src/builtins.c:104-122, actual primitive comparator, including masked last
byte and every legal primitive width rather than only machine integer sizes. -/
def primitiveBitsEqual (nbits : Nat) (a b : Nat → UInt8) : Bool :=
  let nb := (nbits + 7) / 8
  if nb == 0 then true else
    let mask := (255 : UInt8) >>> UInt8.ofNat (nb * 8 - nbits)
    (List.range (nb - 1)).all (fun i => a i == b i) &&
      ((((a (nb - 1)) ^^^ (b (nb - 1))) &&& mask) == 0)

/-- Independent logical bits of a primitive; allocation padding is absent. -/
def EqualValueBits (nbits : Nat) (a b : Nat → UInt8) : Prop :=
  ∀ i < nbits,
    (a (i / 8)).toNat / 2^(i % 8) % 2 =
      (b (i / 8)).toNat / 2^(i % 8) % 2

/-- src/builtins.c:104-122, `_primitivetype`:2592-2595 limits widths to <2^23.
The comparator is correct for arbitrary padding bytes and unused high bits. -/
def PrimitiveIdentityCorrect : Prop :=
  ∀ nbits (a b : Nat → UInt8), 1 ≤ nbits → nbits < 2^23 →
    (primitiveBitsEqual nbits a b = true ↔ EqualValueBits nbits a b)

open JuliaLean.Reasonable

def reasonableTypeLayout (t : TypeLayout) : Prop :=
  ReasonableInt (t.layout.size : Int) ∧ ReasonableInt (t.layout.nfields : Int) ∧
  ReasonableInt (t.layout.alignment : Int) ∧ ReasonableInt (t.layout.npointers : Int) ∧
  ReasonableInt t.layout.firstPtr ∧
  (∀ p ∈ t.layout.pointers, ReasonableInt (p : Int)) ∧
  (∀ f ∈ t.layout.fields, ReasonableInt (f.offset : Int) ∧ ReasonableInt (f.size : Int))

def reasonableFieldType : FieldType → Prop
  | .datatype t => reasonableTypeLayout t
  | .union a b => reasonableFieldType a ∧ reasonableFieldType b
  | .boxed _ => True

def MemoryStrideAgreementReasonable : Prop :=
  ∀ ty atomic out, reasonableFieldType ty → TypeValid ty → genericMemory ty atomic = .ok out →
    out.layout.size = storageBytes ty atomic ∧
    ∀ (base length index : UInt64),
      ReasonableInt (base.toNat : Int) → ReasonableInt (length.toNat : Int) →
      ReasonableInt (index.toNat : Int) →
      1 ≤ index.toNat → index.toNat ≤ length.toNat →
      base.toNat + length.toNat * (out.layout.size +
        if out.layout.arrayelemIsunion then 1 else 0) < 2^64 →
      (out.layout.size = 0 →
        (memoryrefDirect out.layout base index).toNat = index.toNat - 1) ∧
      (out.layout.size ≠ 0 →
        (memoryrefPayload out.layout base index).toNat =
          base.toNat + (index.toNat - 1) * storageBytes ty atomic +
            (if out.layout.arrayelemIslocked then mutexSize else 0)) ∧
      (out.layout.arrayelemIsunion = true →
        (memoryrefSelector out.layout base length index).toNat =
          base.toNat + length.toNat * storageBytes ty atomic + index.toNat - 1)

theorem MemoryStrideAgreementReasonable_weaken :
    MemoryStrideAgreement → MemoryStrideAgreementReasonable := by
  intro h ty atomic out _ ht ho
  obtain ⟨hsize, hp⟩ := h ty atomic out ht ho
  exact ⟨hsize, fun base length index _ _ _ => hp base length index⟩

def StructPaddingSoundReasonable : Prop :=
  ∀ (parentMutable : Bool) (fields : List Field) (nUninitialized : Nat)
    (vectorElement : Option TypeLayout) (out : ComputedLayout),
    ReasonableInt (fields.length : Int) → ReasonableInt (nUninitialized : Int) →
    (∀ f ∈ fields, reasonableFieldType f.ty) → (∀ t ∈ vectorElement, reasonableTypeLayout t) →
    (∀ f ∈ fields, TypeValid f.ty) →
    (∀ f ∈ fields, f.atomic = true → parentMutable = true) →
    nUninitialized ≤ fields.length →
    computeFields fields nUninitialized vectorElement = .ok out →
    parentMutable = false →
    out.layout.haspadding = false → out.layout.isbitsegal = true →
    out.layout.size = (fields.map contentBytes).sum

theorem StructPaddingSoundReasonable_weaken :
    StructPaddingSound → StructPaddingSoundReasonable :=
  fun h parentMutable fields nUninitialized vectorElement out _ _ _ _ =>
    h parentMutable fields nUninitialized vectorElement out

theorem structPaddingSoundReasonable : StructPaddingSoundReasonable :=
  StructPaddingSoundReasonable_weaken structPaddingSound

theorem reasonableAlignmentCounterexamplePrimitive :
    reasonableTypeLayout alignmentCounterexamplePrimitive := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro p hp; simp [alignmentCounterexamplePrimitive] at hp
  · intro f hf; simp [alignmentCounterexamplePrimitive] at hf

def HeapAlignmentSoundReasonable : Prop :=
  ∀ (fields : List Field) (nUninitialized : Nat) (vectorElement : Option TypeLayout)
    (out : ComputedLayout),
    ReasonableInt (fields.length : Int) → ReasonableInt (nUninitialized : Int) →
    (∀ f ∈ fields, reasonableFieldType f.ty) →
    (∀ t ∈ vectorElement, reasonableTypeLayout t) →
    computeFields fields nUninitialized vectorElement = .ok out →
    ∀ datatypeObject,
      0 < juliaAlignment datatypeObject out.layout ∧
        juliaAlignment datatypeObject out.layout ≤ jlHeapAlignment

theorem HeapAlignmentSoundReasonable_weaken :
    HeapAlignmentSound → HeapAlignmentSoundReasonable :=
  fun h fields nUninitialized vectorElement out _ _ _ _ =>
    h fields nUninitialized vectorElement out

theorem HeapAlignmentSoundReasonable_refuted : ¬ HeapAlignmentSoundReasonable := by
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
    alignmentCounterexampleComputed false).1
  simp [juliaAlignment, alignmentCounterexampleLayout] at positive

open JuliaLean.Registry

def entries : List Entry := [
  { id := "codegen-layout-heap-alignment"
    juliaFile := "src/cgutils.cpp", juliaFns := ["julia_alignment"]
    statement := "Every successfully computed datatype yields a positive julia_alignment promise within the heap allocator guarantee."
    source := "f755f49 src/datatype.c:191-291,740-879; src/cgutils.cpp:721-735; src/julia.h:727; src/julia_internal.h:672-674"
    status := .refuted, prop := ``HeapAlignmentSound, thm := some ``heapAlignmentSound_refuted
    rprop := some ``HeapAlignmentSoundReasonable
    rweaken := some ``HeapAlignmentSoundReasonable_weaken
    rstatus := .refuted, rthm := some ``HeapAlignmentSoundReasonable_refuted
    issue := "No duplicate found in JuliaLang/julia searches for datatype_alignment/VecElement, 65536 alignment, aligned_sizeof zero, or UInt16 datatype alignment; related #56937, #57722, #57713."
    notes := "Refuted by the same UInt16 vector-alignment truncation as codegen-layout-field-offsets; this property requires the emitted alignment to be positive instead of accepting zero." },
  { id := "codegen-sret-alignment-promise"
    juliaFile := "src/codegen.cpp", juliaFns := ["get_specsig_function", "get_function"]
    statement := "For every power-of-two LLVM preferred return-type alignment and every return-storage address satisfying Julia's MAX_ALIGN guarantee, the fixed sret alignment promise divides that address."
    source := "1e2758e753 src/codegen.cpp:8926-8935; src/julia_internal.h:117-119,672-674"
    status := .proven, prop := ``SretAlignmentSound, thm := some ``sretAlignmentSound
    issue := "56937 (fix #56938)"
    notes := "The pre-fix source attached DL.getPrefTypeAlign(RT) directly. research/expansion/prefix/issue_56937/LayoutAlignment.lean refutes SretAlignmentPromiseSound for that exact emitter with preferred alignment 64 and a 16-byte-aligned address. The fixed source caps the independent LLVM preferred alignment at MAX_ALIGN." },
  { id := "codegen-layout-memory-alignment"
    juliaFile := "src/cgutils.cpp", juliaFns := ["julia_memory_alignment", "emit_genericmemoryptr"]
    statement := "Every emitted GenericMemory data-pointer alignment is at most the heap allocator guarantee."
    source := "f755f49 src/cgutils.cpp:738-740,3830; src/codegen.cpp:5132-5139"
    status := .proven, prop := ``MemoryAlignmentSound, thm := some ``memoryAlignmentSound
    notes := "RESTATING: memoryAlignment is defined as min layout.alignment JL_HEAP_ALIGNMENT, so the upper bound is definitional." },
  { id := "codegen-layout-memory-stride"
    juliaFile := "src/datatype.c", juliaFns := ["jl_get_genericmemory_layout", "emit_memoryref_direct", "typed_load"]
    statement := "Every successfully computed GenericMemory element layout agrees with independent storage, lock-prefix and selector-plane addressing for all representable allocations; zero-size references carry their zero-based index rather than an address."
    source := "f755f49 src/datatype.c:523-639; src/cgutils.cpp:3763-3784,5120-5127; src/codegen.cpp:5155-5183"
    status := .todo, prop := ``MemoryStrideAgreement
    rprop := some ``MemoryStrideAgreementReasonable
    rweaken := some ``MemoryStrideAgreementReasonable_weaken },
  { id := "codegen-layout-padding-flags"
    juliaFile := "src/datatype.c", juliaFns := ["jl_compute_field_offsets", "jl_islayout_inline"]
    statement := "For every valid resolved field list of a source datatype (atomic fields only in mutable datatypes), the layouts of immutable datatypes marked bitwise-comparable and padding-free contain exactly the field value bytes, with no extra storage-class bytes."
    source := "f755f49 src/datatype.c:729-879,909-911; src/builtins.c:374-384"
    status := .proven, prop := ``StructPaddingSound, thm := some ``structPaddingSound
    rprop := some ``StructPaddingSoundReasonable
    rweaken := some ``StructPaddingSoundReasonable_weaken
    rstatus := .proven, rthm := some ``structPaddingSoundReasonable
    notes := "The proof tracks the sum of value bytes through non-atomic placement and the final alignment. Historical source before #58435 is refuted in prefix/issue_58434/LayoutPadding.lean." },
  { id := "codegen-layout-primitive-identity"
    juliaFile := "src/builtins.c", juliaFns := ["primitive_bits_equal", "jl_egal__bits"]
    statement := "For every legal primitive bit width and all byte memories, primitive identity compares exactly the logical bits and ignores all padding."
    source := "f755f49 src/builtins.c:104-122,374-384; src/datatype.c:1023-1048"
    status := .proven, prop := ``PrimitiveIdentityCorrect
    thm := some `JuliaLean.Codegen.Layout.Properties.primitiveIdentityCorrect }
]

end JuliaLean.Codegen.Layout.Properties
