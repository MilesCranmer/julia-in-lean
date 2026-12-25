import JuliaLean.Proofs.base.int
import JuliaLean.Proofs.base.multidimensional.native_bounds

namespace JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic2

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6.NativeBounds
open JuliaLean.base.multidimensional.Models1Group6.NativeRegionBounds
open JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBounds
open JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeRegionBounds

private abbrev NAxis := JuliaLean.base.multidimensional.Models1Group6.NativeBounds.Axis
private abbrev NComp := JuliaLean.base.multidimensional.Models1Group6.NativeBounds.Component
private abbrev NInput := JuliaLean.base.multidimensional.Models1Group6.NativeBounds.Input
private abbrev NStep := JuliaLean.base.multidimensional.Models1Group6.NativeBounds.CartesianStepRange
private abbrev NRegion := JuliaLean.base.multidimensional.Models1Group6.NativeRegionBounds.Region

/-! ## Core scalar / axis-length / split helpers -/

private theorem rem_u64_i64_val (x : I64) :
    (JInt.rem .u64 x).val = if 0 ≤ x.val then x.val else x.val + 18446744073709551616 := by
  have hlo : -9223372036854775808 ≤ x.val := x.property.1
  have hhi : x.val ≤ 9223372036854775807 := x.property.2
  change wrapInt .u64 x.val = _
  by_cases h0 : 0 ≤ x.val
  · rw [if_pos h0]
    exact wrapInt_of_inRange .u64 x.val (by
      change 0 ≤ x.val ∧ x.val ≤ 18446744073709551615; omega)
  · rw [if_neg h0]
    simp only [wrapInt, IntTy.min, IntTy.max, IntTy.bits, IntTy.signed,
      Bool.false_eq_true, ↓reduceIte]
    omega

private theorem sub_one_i64_val (x : I64) :
    (x - JInt.lit .i64 1).val =
      if x.val = -9223372036854775808 then 9223372036854775807 else x.val - 1 := by
  have hlo : -9223372036854775808 ≤ x.val := x.property.1
  have hhi : x.val ≤ 9223372036854775807 := x.property.2
  have h1 : (JInt.lit .i64 1).val = 1 := by decide
  change wrapInt .i64 (x.val - (JInt.lit .i64 1).val) = _
  rw [h1]
  by_cases hmin : x.val = -9223372036854775808
  · rw [if_pos hmin, hmin]; decide
  · rw [if_neg hmin]
    exact wrapInt_of_inRange .i64 (x.val - 1) (by
      change -9223372036854775808 ≤ x.val - 1 ∧ x.val - 1 ≤ 9223372036854775807; omega)

private theorem checkScalar_iff (axis : NAxis) (coord : I64) :
    checkScalar axis coord = true ↔ AxisAccepted axis coord := by
  cases axis with
  | oneTo r =>
      unfold checkScalar JuliaLean.base.abstractarray.checkindexOneTo AxisAccepted
      change decide ((JInt.rem .u64 (coord - JInt.lit .i64 1)).val < (JInt.rem .u64 r.stop).val) = true ↔ _
      rw [decide_eq_true_eq, rem_u64_i64_val, rem_u64_i64_val, sub_one_i64_val]
      have hclo : -9223372036854775808 ≤ coord.val := coord.property.1
      have hchi : coord.val ≤ 9223372036854775807 := coord.property.2
      have hslo : -9223372036854775808 ≤ r.stop.val := r.stop.property.1
      have hshi : r.stop.val ≤ 9223372036854775807 := r.stop.property.2
      by_cases hmin : coord.val = -9223372036854775808
      · simp only [hmin, ↓reduceIte]
        by_cases hs : 0 ≤ r.stop.val
        · simp only [hs, ↓reduceIte]; omega
        · simp only [hs, ↓reduceIte]; omega
      · simp only [hmin, ↓reduceIte]
        by_cases hc : 0 ≤ coord.val - 1
        · simp only [hc, ↓reduceIte]
          by_cases hs : 0 ≤ r.stop.val
          · simp only [hs, ↓reduceIte]; omega
          · simp only [hs, ↓reduceIte]; omega
        · simp only [hc, ↓reduceIte]
          by_cases hs : 0 ≤ r.stop.val
          · simp only [hs, ↓reduceIte]; omega
          · simp only [hs, ↓reduceIte]; omega
  | unitRange r =>
      unfold checkScalar AxisAccepted
      rw [Bool.and_eq_true, JuliaLean.Proofs.base.int.le_eq, JuliaLean.Proofs.base.int.le_eq,
        decide_eq_true_eq, decide_eq_true_eq]

private theorem axisAccepted_oneToOne (coord : I64) :
    AxisAccepted oneToOne coord ↔ coord.val = 1 := by
  unfold AxisAccepted oneToOne
  dsimp only
  have h1 : (int 1).val = 1 := by decide
  rw [h1]
  simp only [show (0 : Int) ≤ 1 by omega, ↓reduceIte]
  omega

private theorem jint_convert_i64_self (x : I64) :
    JuliaLean.base.int.convert .i64 x = .ok x := by
  unfold JuliaLean.base.int.convert JInt.convert
  rw [dif_pos x.property]

private theorem nativePartitionUnitLength_eq (r : Models1Group6.NativePartitionUnitRange) :
    Models1Group6.nativePartitionUnitLength r =
      .ok (JuliaLean.base.int.add (int 1) (JuliaLean.base.int.sub r.stop r.start)) := by
  unfold Models1Group6.nativePartitionUnitLength JuliaLean.base.range.length_AbstractUnitRange
    JuliaLean.base.range.first_OrdinalRange JuliaLean.base.range.last_OrdinalRange
  change (do
    let start ← JuliaLean.base.range.liftJl (JuliaLean.base.int.convert .i64 r.start)
    let stop ← JuliaLean.base.range.liftJl (JuliaLean.base.int.convert .i64 r.stop)
    let mut a : I64 := int 1
    if true || JuliaLean.base.int.le start stop then
      a := JuliaLean.base.int.add a (JuliaLean.base.int.sub stop start)
    else
      a := JuliaLean.base.int.zero (int 0)
    .ok a) = _
  simp only [jint_convert_i64_self, JuliaLean.base.range.liftJl, Bool.true_or, ↓reduceIte,
    bind, Except.bind, pure, Except.pure]

private theorem axisLength_spec (axis : NAxis) :
    ∃ len : I64, axisLength axis = .ok len ∧ (len.val = 1 ↔ SingletonAxis axis) := by
  cases axis with
  | oneTo r =>
      refine ⟨r.stop, rfl, Iff.rfl⟩
  | unitRange r =>
      refine ⟨JuliaLean.base.int.add (int 1) (JuliaLean.base.int.sub r.stop r.start),
        nativePartitionUnitLength_eq r, ?_⟩
      unfold JuliaLean.base.int.add JuliaLean.base.int.sub SingletonAxis
      rw [JuliaLean.Proofs.base.int.add_int_val, JuliaLean.Proofs.base.int.sub_int_val,
        JuliaLean.Proofs.base.int.wrapInt_add_right]
      have h1 : (int 1).val = 1 := by decide
      rw [h1]
      have halo : -9223372036854775808 ≤ r.start.val := r.start.property.1
      have hahi : r.start.val ≤ 9223372036854775807 := r.start.property.2
      have hblo : -9223372036854775808 ≤ r.stop.val := r.stop.property.1
      have hbhi : r.stop.val ≤ 9223372036854775807 := r.stop.property.2
      constructor
      · intro h
        simp only [wrapInt, IntTy.min, IntTy.max, IntTy.bits, IntTy.signed, ↓reduceIte] at h
        omega
      · intro h
        rw [h]
        have harg : 1 + (r.stop.val - r.stop.val) = 1 := by omega
        rw [harg]
        decide

private theorem remainingSingleton_spec :
    ∀ (axes : List NAxis),
      ∃ b : Bool, remainingSingleton axes = .ok b ∧
        (b = true ↔ ∀ axis ∈ axes, SingletonAxis axis)
  | [] => ⟨true, rfl, by simp⟩
  | axis :: axes => by
      obtain ⟨len, hlen, hsing⟩ := axisLength_spec axis
      obtain ⟨b, hrest, hiff⟩ := remainingSingleton_spec axes
      have heq1 : JuliaLean.base.int.eq len (int 1) = decide (len.val = 1) := by
        rw [JuliaLean.Proofs.base.int.eq_eq]; rfl
      by_cases h1 : len.val = 1
      · refine ⟨b, ?_, ?_⟩
        · unfold remainingSingleton
          rw [hlen]
          simp only [bind, Except.bind, heq1, decide_eq_true h1, ↓reduceIte, hrest]
        · rw [hiff]
          constructor
          · intro hb a ha
            rcases List.mem_cons.mp ha with rfl | hmem
            · exact hsing.mp h1
            · exact hb a hmem
          · intro hall a ha
            exact hall a (List.mem_cons_of_mem _ ha)
      · refine ⟨false, ?_, ?_⟩
        · unfold remainingSingleton
          rw [hlen]
          simp only [bind, Except.bind, heq1, decide_eq_false h1, Bool.false_eq_true, ↓reduceIte,
            pure, Except.pure]
        · constructor
          · intro hf; cases hf
          · intro hall
            exact False.elim (h1 (hsing.mpr (hall axis List.mem_cons_self)))

private theorem split1Dispatch_eq {A : Type} :
    ∀ (ref : List Bool) (xs : List A), split1Dispatch xs ref = xs.take ref.length
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | _ :: rs, x :: xs => by
      simp only [split1Dispatch, split1Cons, List.length_cons, List.take_succ_cons,
        split1Dispatch_eq rs xs]

private theorem splitrestDispatch_eq {A : Type} :
    ∀ (ref : List Bool) (xs : List A), splitrestDispatch xs ref = xs.drop ref.length
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | _ :: rs, _ :: xs => by
      simp only [splitrestDispatch, splitrestCons, List.length_cons, List.drop_succ_cons,
        splitrestDispatch_eq rs xs]

private theorem splitTuple_eq {A : Type} (xs : List A) (n : Nat) :
    splitTuple split1Dispatch splitrestDispatch xs n = (xs.take n, xs.drop n) := by
  unfold splitTuple
  dsimp only
  rw [split1Dispatch_eq, splitrestDispatch_eq, List.length_replicate]

/-! ## Generic `SlotsAccepted` splitting and equivalence -/

private theorem slotsAccepted_nil (axes : List NAxis) :
    SlotsAccepted axes [] ↔ ∀ axis ∈ axes, SingletonAxis axis := by
  unfold SlotsAccepted
  simp

private theorem slotsAccepted_cons (axes : List NAxis) (s : Slot) (ss : List Slot) :
    SlotsAccepted axes (s :: ss) ↔
      SlotAccepted (axes.headD oneToOne) s ∧ SlotsAccepted axes.tail ss := by
  cases axes with
  | nil =>
      unfold SlotsAccepted
      simp only [List.zip_nil_left, List.not_mem_nil, false_implies, implies_true,
        List.length_nil, List.drop_zero, List.mem_cons, forall_eq_or_imp,
        List.drop_nil, true_and, and_true, List.headD_nil, List.tail_nil]
      constructor
      · rintro ⟨hs, hss⟩
        refine ⟨?_, hss⟩
        cases s with
        | coordinate v => exact (axisAccepted_oneToOne v).mpr hs
        | component r =>
            unfold SlotAccepted ExtraSlotAccepted at *
            rcases hs with hemp | ⟨h1, h2⟩
            · exact Or.inl hemp
            · exact Or.inr ⟨(axisAccepted_oneToOne _).mpr h1, (axisAccepted_oneToOne _).mpr h2⟩
      · rintro ⟨hs, hss⟩
        refine ⟨?_, hss⟩
        cases s with
        | coordinate v => exact (axisAccepted_oneToOne v).mp hs
        | component r =>
            unfold SlotAccepted ExtraSlotAccepted at *
            rcases hs with hemp | ⟨h1, h2⟩
            · exact Or.inl hemp
            · exact Or.inr ⟨(axisAccepted_oneToOne _).mp h1, (axisAccepted_oneToOne _).mp h2⟩
  | cons a as =>
      unfold SlotsAccepted
      simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp,
        List.length_cons, List.drop_succ_cons, List.headD_cons, List.tail_cons]
      exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h2, h3, h4⟩,
        fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩

private theorem slotsAccepted_append (s1 s2 : List Slot) :
    ∀ (axes : List NAxis),
      SlotsAccepted axes (s1 ++ s2) ↔
        SlotsAccepted (axes.take s1.length) s1 ∧ SlotsAccepted (axes.drop s1.length) s2 := by
  induction s1 with
  | nil =>
      intro axes
      simp [slotsAccepted_nil]
  | cons s s1 ih =>
      intro axes
      rw [List.cons_append, slotsAccepted_cons]
      cases axes with
      | nil =>
          simp only [List.headD_nil, List.tail_nil, List.take_nil, List.drop_nil,
            slotsAccepted_cons]
          have h := ih []
          simp only [List.take_nil, List.drop_nil] at h
          rw [h, and_assoc]
      | cons a as =>
          simp only [List.headD_cons, List.tail_cons, List.length_cons,
            List.take_succ_cons, List.drop_succ_cons, slotsAccepted_cons]
          rw [ih as, and_assoc]

private theorem slotsAccepted_map_coord (axes : List NAxis) (coords : CI) :
    SlotsAccepted axes (coords.map Slot.coordinate) ↔ CoordinatesAccepted axes coords := by
  unfold SlotsAccepted CoordinatesAccepted
  have hzip : axes.zip (coords.map Slot.coordinate) =
      (axes.zip coords).map (fun p => (p.1, Slot.coordinate p.2)) := by
    induction axes generalizing coords with
    | nil => simp
    | cons a as ih =>
        cases coords with
        | nil => simp
        | cons c cs => simp [ih cs]
  have hdrop : (coords.map Slot.coordinate).drop axes.length =
      (coords.drop axes.length).map Slot.coordinate := List.map_drop.symm
  simp only [hzip, hdrop, List.length_map, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, SlotAccepted, ExtraSlotAccepted]

private theorem slotsAccepted_map_comp (axes : List NAxis) (comps : List NComp) :
    SlotsAccepted axes (comps.map Slot.component) ↔ ComponentsAccepted axes comps := by
  unfold SlotsAccepted ComponentsAccepted
  have hzip : axes.zip (comps.map Slot.component) =
      (axes.zip comps).map (fun p => (p.1, Slot.component p.2)) := by
    induction axes generalizing comps with
    | nil => simp
    | cons a as ih =>
        cases comps with
        | nil => simp
        | cons c cs => simp [ih cs]
  have hdrop : (comps.map Slot.component).drop axes.length =
      (comps.drop axes.length).map Slot.component := List.map_drop.symm
  simp only [hzip, hdrop, List.length_map, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, SlotAccepted, ExtraSlotAccepted, ComponentAccepted]

private theorem coordinatesAccepted_nil (axes : List NAxis) :
    CoordinatesAccepted axes [] ↔ ∀ axis ∈ axes, SingletonAxis axis := by
  rw [← slotsAccepted_map_coord]
  exact slotsAccepted_nil axes

private theorem coordinatesAccepted_cons (axes : List NAxis) (c : I64) (cs : CI) :
    CoordinatesAccepted axes (c :: cs) ↔
      AxisAccepted (axes.headD oneToOne) c ∧ CoordinatesAccepted axes.tail cs := by
  rw [← slotsAccepted_map_coord, List.map_cons, slotsAccepted_cons, slotsAccepted_map_coord]
  rfl

private theorem coordinatesAccepted_append (axes : List NAxis) (c1 c2 : CI) :
    CoordinatesAccepted axes (c1 ++ c2) ↔
      CoordinatesAccepted (axes.take c1.length) c1 ∧ CoordinatesAccepted (axes.drop c1.length) c2 := by
  rw [← slotsAccepted_map_coord, List.map_append, slotsAccepted_append,
    List.length_map, slotsAccepted_map_coord, slotsAccepted_map_coord]

private theorem componentsAccepted_nil (axes : List NAxis) :
    ComponentsAccepted axes [] ↔ ∀ axis ∈ axes, SingletonAxis axis := by
  rw [← slotsAccepted_map_comp]
  exact slotsAccepted_nil axes

private theorem componentsAccepted_cons (axes : List NAxis)
    (c : NComp) (cs : List NComp) :
    ComponentsAccepted axes (c :: cs) ↔
      ComponentAccepted (axes.headD oneToOne) c ∧ ComponentsAccepted axes.tail cs := by
  rw [← slotsAccepted_map_comp, List.map_cons, slotsAccepted_cons, slotsAccepted_map_comp]
  rfl

/-! ## 1. `multidimensional-native-cartesian-bounds-protocol` & 2. `multidimensional-native-mixed-bounds-protocol` -/

private theorem checkScalarTuple_spec :
    ∀ (coords : CI) (axes : List NAxis),
      ∃ b : Bool, checkScalarTuple axes coords = .ok b ∧
        (b = true ↔ CoordinatesAccepted axes coords)
  | [], axes => by
      obtain ⟨b, hb, hiff⟩ := remainingSingleton_spec axes
      refine ⟨b, ?_, ?_⟩
      · rw [checkScalarTuple]; exact hb
      · rw [hiff, coordinatesAccepted_nil]
  | c :: cs, axes => by
      unfold checkScalarTuple
      by_cases hc : checkScalar (axes.headD oneToOne) c = true
      · obtain ⟨b, hb, hiff⟩ := checkScalarTuple_spec cs axes.tail
        refine ⟨b, ?_, ?_⟩
        · rw [if_pos hc]; exact hb
        · rw [hiff, coordinatesAccepted_cons]
          exact ⟨fun h => ⟨(checkScalar_iff _ _).mp hc, h⟩, fun h => h.2⟩
      · refine ⟨false, ?_, ?_⟩
        · rw [if_neg hc]; rfl
        · rw [coordinatesAccepted_cons]
          exact ⟨(fun hf => by cases hf), (fun ⟨ha, _⟩ => False.elim (hc ((checkScalar_iff _ _).mpr ha)))⟩

private theorem checkInputs_spec :
    ∀ (inputs : List NInput) (axes : List NAxis),
      ∃ b : Bool, checkInputs axes inputs = .ok b ∧
        (b = true ↔ CoordinatesAccepted axes (ExpandedCoordinates inputs))
  | [], axes => by
      obtain ⟨b, hb, hiff⟩ := remainingSingleton_spec axes
      refine ⟨b, ?_, ?_⟩
      · rw [checkInputs]; exact hb
      · rw [hiff]
        exact (coordinatesAccepted_nil axes).symm
  | .scalar c :: rest, axes => by
      unfold checkInputs ExpandedCoordinates
      simp only [List.flatMap_cons, List.singleton_append]
      by_cases hc : checkScalar (axes.headD oneToOne) c = true
      · obtain ⟨b, hb, hiff⟩ := checkInputs_spec rest axes.tail
        refine ⟨b, ?_, ?_⟩
        · rw [if_pos hc]; exact hb
        · rw [hiff, coordinatesAccepted_cons]
          exact ⟨fun h => ⟨(checkScalar_iff _ _).mp hc, h⟩, fun h => h.2⟩
      · refine ⟨false, ?_, ?_⟩
        · rw [if_neg hc]; rfl
        · rw [coordinatesAccepted_cons]
          exact ⟨(fun hf => by cases hf), (fun ⟨ha, _⟩ => False.elim (hc ((checkScalar_iff _ _).mpr ha)))⟩
  | .cartesian coords :: rest, axes => by
      unfold checkInputs ExpandedCoordinates
      simp only [List.flatMap_cons, splitTuple_eq]
      obtain ⟨b1, hb1, hiff1⟩ := checkScalarTuple_spec coords (axes.take coords.length)
      change ∃ b : Bool, (do
        if ← checkCartesian (axes.take coords.length) coords then
          checkInputs (axes.drop coords.length) rest
        else pure false) = .ok b ∧ _
      unfold checkCartesian
      rw [hb1]
      cases b1 with
      | false =>
          refine ⟨false, rfl, ?_⟩
          rw [coordinatesAccepted_append]
          constructor
          · intro hf; cases hf
          · rintro ⟨h1, _⟩
            exact False.elim (Bool.false_ne_true (hiff1.mpr h1))
      | true =>
          obtain ⟨b2, hb2, hiff2⟩ := checkInputs_spec rest (axes.drop coords.length)
          refine ⟨b2, ?_, ?_⟩
          · simpa only [bind, Except.bind, ↓reduceIte] using hb2
          · rw [hiff2, coordinatesAccepted_append]
            exact ⟨fun h2 => ⟨hiff1.mp rfl, h2⟩, fun h => h.2⟩

private theorem bool_ok_iff {α : Type} {x : Except α Bool} {b : Bool} {P : Prop}
    (hx : x = .ok b) (hiff : b = true ↔ P) :
    (x = .ok true ↔ P) ∧ (x = .ok false ↔ ¬ P) := by
  subst hx
  cases b with
  | true =>
      have hp : P := hiff.mp rfl
      exact ⟨by simp [hp], by simp [hp]⟩
  | false =>
      have hnp : ¬ P := fun hp => Bool.false_ne_true (hiff.mpr hp)
      exact ⟨by simp [hnp], by simp [hnp]⟩

theorem cartesianProtocol_proven : CartesianProtocol := by
  intro axes coords _ _
  obtain ⟨b1, hb1, hiff1⟩ := checkScalarTuple_spec coords axes
  obtain ⟨b2, hb2, hiff2⟩ := checkInputs_spec [.cartesian coords] axes
  have hdir := bool_ok_iff hb1 hiff1
  have hexp : ExpandedCoordinates [.cartesian coords] = coords := by
    simp [ExpandedCoordinates]
  rw [hexp] at hiff2
  have hout := bool_ok_iff hb2 hiff2
  exact ⟨hdir.1, hdir.2, hout.1, hout.2⟩

theorem mixedProtocol_proven : MixedProtocol := by
  intro axes inputs _ _
  obtain ⟨b, hb, hiff⟩ := checkInputs_spec inputs axes
  exact bool_ok_iff hb hiff

/-! ## 3. `multidimensional-native-cartesian-range-bounds-protocol` -/

private theorem cartesianRangePoint_eq (range : NStep) (pos : I64) :
    cartesianRangePoint range pos = .ok (CartesianRangePointReference range pos.val) := by
  unfold cartesianRangePoint JuliaLean.base.range.unsafe_getindex_StepRangeLen
    JuliaLean.base.range.oftype
  change (do
    let u := JuliaLean.base.int.sub
      (← JuliaLean.base.range.liftJl (JuliaLean.base.int.convert .i64 pos)) range.offset
    pure (cartesianAdd range.ref (scaleCartesian u range.step))) = _
  simp only [jint_convert_i64_self, JuliaLean.base.range.liftJl, bind, Except.bind,
    pure, Except.pure, Except.ok.injEq]
  unfold cartesianAdd scaleCartesian CartesianRangePointReference
  have hzip : ∀ (xs ys : CI) (f : I64 → I64),
      List.zipWith (· + ·) xs (ys.map f) = (xs.zip ys).map (fun p => p.1 + f p.2) := by
    intro xs
    induction xs with
    | nil => intro ys f; simp
    | cons r rs ih =>
        intro ys f
        cases ys with
        | nil => simp
        | cons s ss => simp [ih ss f]
  rw [hzip]
  apply List.map_congr_left
  intro pair _
  apply Subtype.ext
  change wrapInt .i64 (pair.1.val +
      (JuliaLean.base.int.mul (JuliaLean.base.int.sub pos range.offset) pair.2).val) =
    wrapInt .i64 (pair.1.val + (pos.val - range.offset.val) * pair.2.val)
  unfold JuliaLean.base.int.mul JuliaLean.base.int.sub
  rw [JuliaLean.Proofs.base.int.mul_int_val, JuliaLean.Proofs.base.int.sub_int_val,
    JuliaLean.Proofs.base.int.wrapInt_mul_left, JuliaLean.Proofs.base.int.wrapInt_add_right]

private theorem cartesianRangeIsEmpty_eq (range : NStep) :
    cartesianRangeIsEmpty range = .ok (decide (range.len.val = 0)) := by
  unfold cartesianRangeIsEmpty JuliaLean.base.range.isempty_StepRangeLen
    JuliaLean.base.range.length_StepRangeLen
  change Except.ok (JuliaLean.base.int.eq range.len (JuliaLean.base.range.jint 0)) = _
  rw [JuliaLean.Proofs.base.int.eq_eq]
  rfl

theorem cartesianRangeProtocol_proven : CartesianRangeProtocol := by
  intro axes range _ _
  have hemp := cartesianRangeIsEmpty_eq range
  have hfirst : cartesianRangeFirst range = .ok (CartesianRangePointReference range 1) := by
    unfold cartesianRangeFirst JuliaLean.base.range.first_StepRangeLen
    exact cartesianRangePoint_eq range (JuliaLean.base.range.jint 1)
  have hlast : cartesianRangeLast range = .ok (CartesianRangePointReference range range.len.val) := by
    unfold cartesianRangeLast JuliaLean.base.range.last_StepRangeLen
      JuliaLean.base.range.length_StepRangeLen
    exact cartesianRangePoint_eq range range.len
  obtain ⟨b1, hb1, hiff1⟩ := checkScalarTuple_spec (CartesianRangePointReference range 1) axes
  obtain ⟨b2, hb2, hiff2⟩ := checkScalarTuple_spec (CartesianRangePointReference range range.len.val) axes
  have hrun : checkCartesianRange axes range = .ok (decide (range.len.val = 0) || (b1 && b2)) := by
    unfold checkCartesianRange
    rw [hemp]
    simp only [bind, Except.bind, hfirst]
    change (do
      let lower ← checkCartesian axes (CartesianRangePointReference range 1)
      let endpoints ← if lower then do
          let last ← cartesianRangeLast range
          checkCartesian axes last
        else pure false
      pure (decide (range.len.val = 0) || endpoints)) = _
    unfold checkCartesian
    rw [hb1]
    cases b1 with
    | false =>
        simp [bind, Except.bind, pure, Except.pure]
    | true =>
        simp only [bind, Except.bind, ↓reduceIte, hlast, hb2, pure, Except.pure, Bool.true_and]
  apply bool_ok_iff hrun
  rw [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, hiff1, hiff2]

/-! ## 4. `multidimensional-native-region-bounds-protocol` -/

private theorem componentIsEmpty_spec (comp : NComp) :
    ∃ b : Bool, componentIsEmpty comp = .ok b ∧ (b = true ↔ ComponentEmpty comp) := by
  cases comp with
  | oneTo r =>
      refine ⟨decide (r.stop.val < 1), ?_, decide_eq_true_iff⟩
      unfold componentIsEmpty
      dsimp only
      unfold JuliaLean.base.range.isempty_AbstractUnitRange componentFirst
        JuliaLean.base.range.first_OneTo JuliaLean.base.range.JOneunit.oneunit
      change Except.ok (JuliaLean.base.int.lt r.stop (int 1)) = _
      rw [JuliaLean.Proofs.base.int.lt_eq]
      rfl
  | unitRange r =>
      refine ⟨decide (r.stop.val < r.start.val), ?_, decide_eq_true_iff⟩
      unfold componentIsEmpty
      dsimp only
      unfold JuliaLean.base.range.isempty_AbstractUnitRange
      change Except.ok (JuliaLean.base.int.lt r.stop r.start) = _
      rw [JuliaLean.Proofs.base.int.lt_eq]
  | stepRange r =>
      refine ⟨(!decide (r.start.val = r.stop.val)) &&
          (decide (0 < r.step.val) != decide (r.start.val < r.stop.val)), ?_, ?_⟩
      · unfold componentIsEmpty
        dsimp only
        unfold JuliaLean.base.range.isempty_StepRange
        change Except.ok ((!JuliaLean.base.int.eq r.start r.stop) &&
          (JuliaLean.base.int.lt (int 0) r.step != JuliaLean.base.int.lt r.start r.stop)) = _
        rw [JuliaLean.Proofs.base.int.eq_eq, JuliaLean.Proofs.base.int.lt_eq,
          JuliaLean.Proofs.base.int.lt_eq]
        rfl
      · unfold ComponentEmpty
        rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne]
        constructor
        · rintro ⟨hne, hne2⟩
          by_cases hstep : 0 < r.step.val
          · have hlt : ¬ (r.start.val < r.stop.val) := by
              intro h
              exact hne2 (by rw [decide_eq_true hstep, decide_eq_true h])
            exact Or.inl ⟨hstep, by omega⟩
          · by_cases hlt : r.start.val < r.stop.val
            · exact Or.inr ⟨by omega, hlt⟩
            · exact False.elim (hne2 (by rw [decide_eq_false hstep, decide_eq_false hlt]))
        · intro h
          rcases h with ⟨hpos, hlt⟩ | ⟨hneg, hlt⟩
          · refine ⟨by omega, ?_⟩
            rw [decide_eq_true hpos, decide_eq_false (by omega)]
            decide
          · refine ⟨by omega, ?_⟩
            rw [decide_eq_false (by omega), decide_eq_true hlt]
            decide

private theorem componentEndpoints_eq (comp : NComp) :
    componentFirst comp = (ComponentEndpoints comp).1 ∧
    componentLast comp = (ComponentEndpoints comp).2 := by
  cases comp <;> exact ⟨rfl, rfl⟩

private theorem checkComponent_spec (axis : NAxis) (comp : NComp) :
    ∃ b : Bool, checkComponent axis comp = .ok b ∧ (b = true ↔ ComponentAccepted axis comp) := by
  obtain ⟨be, hbe, hiffe⟩ := componentIsEmpty_spec comp
  refine ⟨be || (checkScalar axis (componentFirst comp) && checkScalar axis (componentLast comp)),
    ?_, ?_⟩
  · unfold checkComponent
    rw [hbe]
    rfl
  · unfold ComponentAccepted
    rw [Bool.or_eq_true, Bool.and_eq_true, hiffe, checkScalar_iff, checkScalar_iff,
      (componentEndpoints_eq comp).1, (componentEndpoints_eq comp).2]

private theorem checkComponentTuple_spec :
    ∀ (comps : List NComp) (axes : List NAxis),
      ∃ b : Bool, checkComponentTuple axes comps = .ok b ∧
        (b = true ↔ ComponentsAccepted axes comps)
  | [], axes => by
      obtain ⟨b, hb, hiff⟩ := remainingSingleton_spec axes
      refine ⟨b, ?_, ?_⟩
      · rw [checkComponentTuple]; exact hb
      · rw [hiff]
        exact (componentsAccepted_nil axes).symm
  | c :: cs, axes => by
      unfold checkComponentTuple
      obtain ⟨b1, hb1, hiff1⟩ := checkComponent_spec (axes.headD oneToOne) c
      rw [hb1]
      cases b1 with
      | false =>
          refine ⟨false, rfl, ?_⟩
          rw [componentsAccepted_cons]
          exact ⟨(fun hf => by cases hf), (fun ⟨hc, _⟩ => False.elim (Bool.false_ne_true (hiff1.mpr hc)))⟩
      | true =>
          obtain ⟨b2, hb2, hiff2⟩ := checkComponentTuple_spec cs axes.tail
          refine ⟨b2, ?_, ?_⟩
          · simpa only [bind, Except.bind, ↓reduceIte] using hb2
          · rw [hiff2, componentsAccepted_cons]
            exact ⟨fun h2 => ⟨hiff1.mp rfl, h2⟩, fun h => h.2⟩

theorem regionProtocol_proven : RegionProtocol := by
  intro axes comps _ _
  obtain ⟨b, hb, hiff⟩ := checkComponentTuple_spec comps axes
  exact bool_ok_iff hb hiff

/-! ## 5 & 6. `multidimensional-native-region-head-bounds` & `multidimensional-native-region-array-bounds` -/

private theorem checkHeadRegion_spec (axes : List NAxis)
    (region : NRegion) (tail : List NInput) :
    ∃ b : Bool, checkHeadRegion axes region tail = .ok b ∧
      (b = true ↔ SlotsAccepted axes (Obligations region tail)) := by
  unfold checkHeadRegion Obligations
  rw [splitTuple_eq]
  obtain ⟨b1, hb1, hiff1⟩ := checkComponentTuple_spec region (axes.take region.length)
  change ∃ b : Bool, (do
    if ← checkCartesianIndices (axes.take region.length) region then
      checkInputs (axes.drop region.length) tail
    else pure false) = .ok b ∧ _
  unfold checkCartesianIndices
  rw [hb1]
  cases b1 with
  | false =>
      refine ⟨false, rfl, ?_⟩
      rw [slotsAccepted_append, List.length_map, slotsAccepted_map_comp]
      exact ⟨(fun hf => by cases hf), (fun ⟨h1, _⟩ => False.elim (Bool.false_ne_true (hiff1.mpr h1)))⟩
  | true =>
      obtain ⟨b2, hb2, hiff2⟩ := checkInputs_spec tail (axes.drop region.length)
      refine ⟨b2, ?_, ?_⟩
      · simpa only [bind, Except.bind, ↓reduceIte] using hb2
      · rw [hiff2, slotsAccepted_append, List.length_map,
          slotsAccepted_map_comp, slotsAccepted_map_coord]
        exact ⟨fun h2 => ⟨hiff1.mp rfl, h2⟩, fun h => h.2⟩

theorem headRegionProtocol_proven : HeadRegionProtocol := by
  intro axes region tail _ _ _ _
  obtain ⟨b, hb, hiff⟩ := checkHeadRegion_spec axes region tail
  exact bool_ok_iff hb hiff

theorem outerRegionProtocol_proven : OuterRegionProtocol := by
  intro axes region _ _
  obtain ⟨b, hb, hiff⟩ := checkHeadRegion_spec axes region []
  have hobl : Obligations region [] = region.map Slot.component := by
    simp [Obligations, ExpandedCoordinates]
  rw [hobl, slotsAccepted_map_comp] at hiff
  exact bool_ok_iff hb hiff

end JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic2
