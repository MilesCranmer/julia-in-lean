import JuliaLean.Codegen.Layout.Datatype

namespace JuliaLean.Codegen.Layout.Properties
open Datatype

private abbrev PlacementArgs :=
  UInt64 × UInt64 × Bool × Bool × Bool × Bool × UInt32

private def placementTail (atomic : Bool) (st : FieldState) (args : PlacementArgs) :
    Except LayoutError FieldState := do
  let (fsz, al, isptr, hp, be, zi, np) := args
  let needlock := st.needlock || (atomic && fsz.toNat > maxAtomicSize)
  let rounded := nextPower32 (UInt32.ofNat fsz.toNat)
  let (fsz, al) := if atomic && fsz.toNat <= maxAtomicSize then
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

private theorem bind_pure_value {E A B : Type} (a : A) (k : A → Except E B) :
    ((pure a : Except E A) >>= k) = k a := rfl

private def placementInputs (markPrimitivePadding uninit : Bool) (st : FieldState)
    (f : Field) (finish : PlacementArgs → Except LayoutError FieldState) :
    Except LayoutError FieldState := do
  let r := inlineSize f.ty
  let canInline := r.isSome && (!f.atomic || !isUnion f.ty)
  let args : PlacementArgs ←
    if canInline then do
      let r := r.getD default
      if r.size.toNat > 2^31 - 1 then throw .fieldOverflow
      match f.ty with
      | .union _ _ => pure (r.size + 1, r.alignment, false, st.haspadding,
          false, true, st.npointers)
      | .datatype t =>
        let widened := markPrimitivePadding && r.size.toNat > t.layout.size
        let undefBits := uninit && t.layout.npointers != 0 &&
          t.layout.npointers * ptrSize != r.size.toNat
        pure (r.size, r.alignment, false,
          st.haspadding || widened || t.layout.haspadding,
          st.isbitsegal && !widened && t.layout.isbitsegal && !undefBits,
          st.zeroinit || t.zeroinit, st.npointers + UInt32.ofNat t.layout.npointers)
      | .boxed _ => throw .assertion
    else pure (8, 8, true, st.haspadding,
      st.isbitsegal && pointerEgal f.ty, true, st.npointers + 1)
  finish args

private theorem placementInputs_boxed (mark uninit : Bool) (st : FieldState) (f : Field)
    (finish : PlacementArgs → Except LayoutError FieldState) (hr : inlineSize f.ty = none) :
    placementInputs mark uninit st f finish =
      finish (8, 8, true, st.haspadding, st.isbitsegal && pointerEgal f.ty,
        true, st.npointers + 1) := by
  unfold placementInputs
  dsimp only
  have hn : ((inlineSize f.ty).isSome && (!f.atomic || !isUnion f.ty)) ≠ true := by
    simp [hr]
  rw [if_neg hn, bind_pure_value]

set_option maxRecDepth 32768 in
private theorem placeField_boxed_tail (st : FieldState) (f : Field) (uninit : Bool)
    (hr : inlineSize f.ty = none) (hat : f.atomic = false) :
    placeField true uninit st f =
      placementTail false st (8, 8, true, st.haspadding,
        st.isbitsegal && pointerEgal f.ty, true, st.npointers + 1) := by
  change placementInputs true uninit st f (placementTail f.atomic st) = _
  rw [placementInputs_boxed true uninit st f _ hr, hat]

private theorem eight_nonzero : ((8 : UInt64) != 0) = true := by decide

set_option maxRecDepth 32768 in
private theorem placeField_boxed_projection (st : FieldState) (f : Field) (uninit : Bool)
    (hr : inlineSize f.ty = none) (hat : f.atomic = false) :
    let sz := align64 st.size 8
    (placeField true uninit st f).toOption.map
      (fun s => (s.size, s.alignment, s.haspadding, s.isbitsegal, s.needlock)) =
      if (4294967295 : UInt64) - sz < 8 then none
      else some (sz + 8, max st.alignment 8, st.haspadding || sz != st.size,
        st.isbitsegal && pointerEgal f.ty, st.needlock) := by
  rw [placeField_boxed_tail st f uninit hr hat]
  unfold placementTail
  simp only [Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_false,
    eight_nonzero, ite_true, Bool.true_and]
  split <;> rfl

/-- The boxed path's flags follow from its fixed eight-byte slot placement. -/
theorem boxedPlacementFlags (st next : FieldState) (f : Field) (uninit : Bool)
    (hr : inlineSize f.ty = none) (hat : f.atomic = false)
    (h : placeField true uninit st f = .ok next) :
    let sz := align64 st.size 8
    ¬ (4294967295 : UInt64) - sz < 8 ∧ next.size = sz + 8 ∧
      next.alignment = max st.alignment 8 ∧ next.haspadding = (st.haspadding || sz != st.size) ∧
      next.isbitsegal = (st.isbitsegal && pointerEgal f.ty) ∧ next.needlock = st.needlock := by
  have projection := congrArg
    (fun r : Except LayoutError FieldState => r.toOption.map fun s =>
      (s.size, s.alignment, s.haspadding, s.isbitsegal, s.needlock)) h
  rw [placeField_boxed_projection st f uninit hr hat] at projection
  change (if (4294967295 : UInt64) - align64 st.size 8 < 8 then none else
    some (align64 st.size 8 + 8, max st.alignment 8, st.haspadding || align64 st.size 8 != st.size,
      st.isbitsegal && pointerEgal f.ty, st.needlock)) =
    some (next.size, next.alignment, next.haspadding, next.isbitsegal, next.needlock) at projection
  by_cases hg : (4294967295 : UInt64) - align64 st.size 8 < 8
  · rw [if_pos hg] at projection
    cases projection
  · simp only [if_neg hg, Option.some.injEq, Prod.mk.injEq] at projection
    exact ⟨hg, projection.1.symm, projection.2.1.symm, projection.2.2.1.symm,
      projection.2.2.2.1.symm, projection.2.2.2.2.symm⟩

private theorem placementInputs_inline (uninit : Bool) (st : FieldState) (f : Field)
    (r : InlineSize) (finish : PlacementArgs → Except LayoutError FieldState)
    (hr : inlineSize f.ty = some r) (hat : f.atomic = false) :
    placementInputs true uninit st f finish =
      if r.size.toNat > 2^31 - 1 then .error .fieldOverflow
      else match f.ty with
        | .union _ _ => finish (r.size + 1, r.alignment, false, st.haspadding, false, true, st.npointers)
        | .datatype t =>
          let widened := r.size.toNat > t.layout.size
          let undefBits := uninit && t.layout.npointers != 0 &&
            t.layout.npointers * ptrSize != r.size.toNat
          finish (r.size, r.alignment, false,
            st.haspadding || decide widened || t.layout.haspadding,
            st.isbitsegal && !decide widened && t.layout.isbitsegal && !undefBits,
            st.zeroinit || t.zeroinit, st.npointers + UInt32.ofNat t.layout.npointers)
        | .boxed _ => .error .assertion := by
  unfold placementInputs
  dsimp only
  have hc : ((inlineSize f.ty).isSome && (!f.atomic || !isUnion f.ty)) = true := by
    simp [hr, hat]
  rw [if_pos hc]
  simp only [hr, Option.getD, Bool.true_and]
  split
  · rfl
  · cases f.ty <;> simp only [bind_pure_value] <;> rfl

private theorem placementTail_flags (st next : FieldState)
    (fsz al : UInt64) (isptr hp be zi : Bool) (np : UInt32)
    (h : placementTail false st (fsz, al, isptr, hp, be, zi, np) = .ok next) :
    let sz := if al != 0 then align64 st.size al else st.size
    ¬ (4294967295 : UInt64) - sz < fsz ∧ next.size = sz + fsz ∧
      next.alignment = (if al != 0 then max st.alignment al else st.alignment) ∧
      next.haspadding = (hp || (al != 0 && sz != st.size)) ∧ next.isbitsegal = be ∧
      next.needlock = st.needlock := by
  let sz := if al != 0 then align64 st.size al else st.size
  have projection := congrArg
    (fun r : Except LayoutError FieldState => r.toOption.map fun s =>
      (s.size, s.alignment, s.haspadding, s.isbitsegal, s.needlock)) h
  simp only [placementTail, Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_false] at projection
  by_cases hg : (4294967295 : UInt64) - sz < fsz
  · rw [if_pos hg] at projection
    cases projection
  · rw [if_neg hg] at projection
    simp only [Pure.pure, Except.pure, Except.toOption, Option.map,
      Option.some.injEq, Prod.mk.injEq] at projection
    exact ⟨hg, projection.1.symm, projection.2.1.symm, projection.2.2.1.symm,
      projection.2.2.2.1.symm, projection.2.2.2.2.symm⟩

theorem inlineDatatypePlacementFlags (st next : FieldState) (f : Field) (uninit : Bool)
    (t : TypeLayout) (r : InlineSize) (ht : f.ty = .datatype t)
    (hr : inlineSize f.ty = some r) (hat : f.atomic = false)
    (h : placeField true uninit st f = .ok next) :
    let al := r.alignment
    let sz := if al != 0 then align64 st.size al else st.size
    let widened := decide (r.size.toNat > t.layout.size)
    let undefBits := uninit && t.layout.npointers != 0 && t.layout.npointers * ptrSize != r.size.toNat
    ¬ (4294967295 : UInt64) - sz < r.size ∧ next.size = sz + r.size ∧
      next.alignment = (if al != 0 then max st.alignment al else st.alignment) ∧
      next.haspadding = ((st.haspadding || widened || t.layout.haspadding) ||
        (al != 0 && sz != st.size)) ∧
      next.isbitsegal = (st.isbitsegal && !widened && t.layout.isbitsegal && !undefBits) ∧
      next.needlock = st.needlock := by
  change placementInputs true uninit st f (placementTail f.atomic st) = .ok next at h
  rw [placementInputs_inline uninit st f r _ hr hat, hat] at h
  split at h
  · cases h
  · rw [ht] at h
    exact placementTail_flags st next _ _ _ _ _ _ _ h

theorem inlineUnionPlacementFlags (st next : FieldState) (f : Field) (uninit : Bool)
    (a b : FieldType) (r : InlineSize) (ht : f.ty = .union a b)
    (hr : inlineSize f.ty = some r) (hat : f.atomic = false)
    (h : placeField true uninit st f = .ok next) :
    next.isbitsegal = false ∧ next.needlock = st.needlock := by
  change placementInputs true uninit st f (placementTail f.atomic st) = .ok next at h
  rw [placementInputs_inline uninit st f r _ hr hat, hat] at h
  split at h
  · cases h
  · rw [ht] at h
    exact (placementTail_flags st next _ _ _ _ _ _ _ h).2.2.2.2

theorem inlineBoxedPlacementImpossible (st next : FieldState) (f : Field) (uninit : Bool)
    (p : Bool) (r : InlineSize) (ht : f.ty = .boxed p)
    (hr : inlineSize f.ty = some r) (hat : f.atomic = false)
    (h : placeField true uninit st f = .ok next) : False := by
  change placementInputs true uninit st f (placementTail f.atomic st) = .ok next at h
  rw [placementInputs_inline uninit st f r _ hr hat, ht] at h
  split at h <;> cases h

end JuliaLean.Codegen.Layout.Properties
