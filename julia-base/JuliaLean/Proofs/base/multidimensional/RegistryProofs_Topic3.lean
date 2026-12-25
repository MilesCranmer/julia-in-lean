import JuliaLean.Proofs.base.int
import JuliaLean.Proofs.base.multidimensional.native_bounds
import JuliaLean.Proofs.base.multidimensional.cartesian_contracts_native

namespace JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic3

open JuliaLean JuliaLean.base.multidimensional

/-! ## 1 & 2. `multidimensional-native-array-cartesian-read` & `multidimensional-native-array-cartesian-write` -/

section NativeArrayCartesianProofs

open JuliaLean.base.multidimensional.Models1Group6.NativeArrayCartesian
open JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeArrayCartesian
open JuliaLean.base.essentials

private abbrev EHeap := JuliaLean.base.essentials.Heap

private theorem hm_pure_run {α : Type} (v : α) (h : EHeap) :
    (pure v : HM α).run h = some (.ok (v, h)) := rfl

private theorem hm_throw_run {α : Type} (e : Err) (h : EHeap) :
    (throw e : HM α).run h = some (.error e) := rfl

private theorem hm_bind_run {α β : Type} (m : HM α) (f : α → HM β) (h : EHeap) :
    (m >>= f).run h =
      match m.run h with
      | none => none
      | some (.error e) => some (.error e)
      | some (.ok (v, h')) => (f v).run h' := by
  change (StateT.bind m f).run h = _
  unfold StateT.bind StateT.run
  simp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run,
    Option.bind]
  cases m h with
  | none => rfl
  | some r =>
      cases r with
      | error e => rfl
      | ok p => rfl

private theorem hm_modify_run (g : EHeap → EHeap) (h : EHeap) :
    (modify g : HM Unit).run h = some (.ok ((), g h)) := rfl

private theorem hm_get_run (h : EHeap) :
    (get : HM EHeap).run h = some (.ok (h, h)) := rfl

private theorem prodDims_val :
    ∀ (ds : List I64), (prodDims ds).val = wrapInt .i64 ((ds.map (·.val)).prod)
  | [] => by
      unfold prodDims
      simp only [List.map_nil, List.prod_nil]
      rfl
  | d :: ds => by
      unfold prodDims
      simp only [List.map_cons, List.prod_cons]
      change wrapInt .i64 (d.val * (prodDims ds).val) = _
      rw [prodDims_val ds, JuliaLean.Proofs.base.int.wrapInt_mul_right]

private theorem checkboundsBool_iff {Identity : Type} (array : ArrayRef Identity)
    (index : CartesianOne) :
    JuliaLean.BootCov.Arrays.checkboundsBool (prodDims array.header.size) index.coordinate = true ↔
      HeaderAllows true array index := by
  unfold JuliaLean.BootCov.Arrays.checkboundsBool HeaderAllows HeaderLength
  rw [decide_eq_true_eq]
  have hlen : (prodDims array.header.size).val = wrapInt .i64 ((array.header.size.map (·.val)).prod) :=
    prodDims_val array.header.size
  have hllo : -9223372036854775808 ≤ (prodDims array.header.size).val :=
    (prodDims array.header.size).property.1
  have hlhi : (prodDims array.header.size).val ≤ 9223372036854775807 :=
    (prodDims array.header.size).property.2
  have hclo : -9223372036854775808 ≤ index.coordinate.val := index.coordinate.property.1
  have hchi : index.coordinate.val ≤ 9223372036854775807 := index.coordinate.property.2
  have hsub : (index.coordinate - JInt.lit .i64 1).val =
      if index.coordinate.val = -9223372036854775808 then 9223372036854775807
      else index.coordinate.val - 1 := by
    change wrapInt .i64 (index.coordinate.val - (JInt.lit .i64 1).val) = _
    have h1 : (JInt.lit .i64 1).val = 1 := by decide
    rw [h1]
    by_cases hmin : index.coordinate.val = -9223372036854775808
    · rw [if_pos hmin, hmin]; decide
    · rw [if_neg hmin]
      exact wrapInt_of_inRange .i64 (index.coordinate.val - 1) (by
        change -9223372036854775808 ≤ index.coordinate.val - 1 ∧ index.coordinate.val - 1 ≤ 9223372036854775807
        omega)
  have hremU : ∀ (x : I64), (JInt.rem .u64 x).val =
      if 0 ≤ x.val then x.val else x.val + 18446744073709551616 := by
    intro x
    have hxlo : -9223372036854775808 ≤ x.val := x.property.1
    have hxhi : x.val ≤ 9223372036854775807 := x.property.2
    change wrapInt .u64 x.val = _
    simp only [wrapInt, IntTy.signed, IntTy.bits, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : 0 ≤ x.val
    · rw [if_pos h0]; omega
    · rw [if_neg h0]; omega
  rw [hremU, hremU, hsub, ← hlen]
  simp only [Bool.true_eq_false, false_or]
  by_cases hmin : index.coordinate.val = -9223372036854775808
  · simp only [hmin, ↓reduceIte]
    by_cases hl : 0 ≤ (prodDims array.header.size).val
    · simp only [hl, ↓reduceIte]; omega
    · simp only [hl, ↓reduceIte]; omega
  · simp only [hmin, ↓reduceIte]
    by_cases hc : 0 ≤ index.coordinate.val - 1
    · simp only [hc, ↓reduceIte]
      by_cases hl : 0 ≤ (prodDims array.header.size).val
      · simp only [hl, ↓reduceIte]; omega
      · simp only [hl, ↓reduceIte]; omega
    · simp only [hc, ↓reduceIte]
      by_cases hl : 0 ≤ (prodDims array.header.size).val
      · simp only [hl, ↓reduceIte]; omega
      · simp only [hl, ↓reduceIte]; omega

private theorem singletonIndices_ok {Identity : Type} (array : ArrayRef Identity)
    (index : CartesianOne) :
    singletonIndices array index = .ok ⟨index.coordinate⟩ := by
  unfold singletonIndices JuliaLean.base.indices.to_index_Array
    JuliaLean.base.indices.to_index_A_i JuliaLean.base.indices.to_index
    JuliaLean.base.indices.to_index_Integer JuliaLean.base.indices.convert_Int_BitInteger
    JuliaLean.base.int.convert JInt.convert
  dsimp only [splitTuple, split1Dispatch, splitrestDispatch]
  rw [dif_pos index.coordinate.property]
  rfl

private theorem slot_nonneg {Identity : Type} (array : ArrayRef Identity) (index : CartesianOne) :
    0 ≤ (((array.header.ref.index : Int) + index.coordinate.val - 1) % (2 ^ 64 : Int)) := by
  have hpos : (0 : Int) < 2 ^ 64 := by decide
  exact Int.emod_nonneg _ (by omega)

private theorem slot_lt_iff {Identity : Type} (array : ArrayRef Identity) (index : CartesianOne)
    (n : Nat) :
    (((array.header.ref.index : Int) + index.coordinate.val - 1) % (2 ^ 64 : Int) < (n : Int)) ↔
      Slot array index < n := by
  unfold Slot
  have hnn := slot_nonneg array index
  omega

private theorem memObj_run (m : Mem) (h : EHeap) :
    (memObj m).run h =
      match h[m.handle]? with
      | some o => some (.ok (o, h))
      | none => some (.error (.undefinedBehaviour "dangling memory handle")) := by
  unfold memObj
  rw [hm_bind_run, hm_get_run]
  dsimp only
  cases h[m.handle]? <;> rfl

private theorem memLength_run (m : Mem) (h : EHeap) :
    (memLength m).run h =
      match h[m.handle]? with
      | some o => some (.ok (o.slots.length, h))
      | none => some (.error (.undefinedBehaviour "dangling memory handle")) := by
  unfold memLength
  rw [hm_bind_run, memObj_run]
  cases h[m.handle]? <;> rfl

private theorem checkboundsLinear_run_pos {Identity : Type}
    (array : ArrayRef Identity) (index : CartesianOne) (h : EHeap)
    (hallow : HeaderAllows true array index) :
    (checkboundsLinear (prodDims array.header.size) index.coordinate).run h =
      some (.ok ((), h)) := by
  unfold checkboundsLinear
  have hb : JuliaLean.BootCov.Arrays.checkboundsBool
      (prodDims array.header.size) index.coordinate = true :=
    (checkboundsBool_iff array index).mpr hallow
  rw [if_pos hb, hm_pure_run]

private theorem checkboundsLinear_run_neg {Identity : Type}
    (array : ArrayRef Identity) (index : CartesianOne) (h : EHeap)
    (hallow : ¬ HeaderAllows true array index) :
    (checkboundsLinear (prodDims array.header.size) index.coordinate).run h =
      some (.error (.core .bounds)) := by
  unfold checkboundsLinear
  have hb : ¬ (JuliaLean.BootCov.Arrays.checkboundsBool
      (prodDims array.header.size) index.coordinate = true) :=
    fun h' => hallow ((checkboundsBool_iff array index).mp h')
  rw [if_neg hb, hm_throw_run]

private theorem memoryrefnewRef_run {Identity : Type} (array : ArrayRef Identity)
    (index : CartesianOne) (h : EHeap) :
    (memoryrefnewRef array.header.ref index.coordinate false).run h =
      match h[array.header.ref.mem.handle]? with
      | none => some (.error (.undefinedBehaviour "dangling memory handle"))
      | some obj =>
          if Slot array index < obj.slots.length then
            some (.ok (⟨array.header.ref.mem, Slot array index⟩, h))
          else some (.error (.core .bounds)) := by
  unfold memoryrefnewRef
  rw [hm_bind_run, memLength_run]
  cases h[array.header.ref.mem.handle]? with
  | none => rfl
  | some obj =>
      dsimp only
      by_cases hlt : Slot array index < obj.slots.length
      · have hlt' : ((array.header.ref.index : Int) + index.coordinate.val - 1) % (2 ^ 64 : Int) <
            (obj.slots.length : Int) := (slot_lt_iff array index obj.slots.length).mpr hlt
        rw [if_pos hlt', if_pos hlt]
        rfl
      · have hlt' : ¬ (((array.header.ref.index : Int) + index.coordinate.val - 1) % (2 ^ 64 : Int) <
            (obj.slots.length : Int)) := fun h' => hlt ((slot_lt_iff array index obj.slots.length).mp h')
        rw [if_neg hlt', if_neg hlt]
        rfl

private theorem checkAccessOrder_notAtomic (atomic loading storing : Bool) (wA wP : String) :
    checkAccessOrder atomic "not_atomic" loading storing wA wP =
      if atomic then .error (.concurrency wP) else .ok () := by
  cases atomic <;>
    simp [checkAccessOrder, atomicOrderChecked, atomicOrder, bind, Except.bind, pure, Except.pure]

private theorem handle_ge_of_none {α : Type} {xs : List α} {i : Nat} (h : xs[i]? = none) :
    xs.length ≤ i := List.getElem?_eq_none_iff.mp h

private theorem handle_lt_of_some {α : Type} {xs : List α} {i : Nat} {x : α} (h : xs[i]? = some x) :
    i < xs.length := by
  by_cases hlt : i < xs.length
  · exact hlt
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h; cases h

theorem readCellAndErrors_proven : ReadCellAndErrors := by
  intro Identity boundsChecks array index initial
  unfold JuliaLean.base.multidimensional.Models1Group6.NativeArrayCartesian.get
  rw [singletonIndices_ok]
  dsimp only
  have hbody : ((do
      let r ← memoryrefnewRef array.header.ref index.coordinate false
      memoryrefget r "not_atomic" false) : HM Value).run initial =
      match initial[array.header.ref.mem.handle]? with
      | none => some (.error (.undefinedBehaviour "dangling memory handle"))
      | some obj =>
          if Slot array index < obj.slots.length then
            if obj.atomic then
              some (.error (.concurrency "memoryrefget: atomic memory cannot be accessed non-atomically"))
            else
              match obj.slots[Slot array index]? with
              | some (some v) => some (.ok (v, initial))
              | some none => some (.error (.core .undefRef))
              | none => some (.error (.undefinedBehaviour "memoryrefget past the end"))
          else some (.error (.core .bounds)) := by
    rw [hm_bind_run, memoryrefnewRef_run]
    cases hobj : initial[array.header.ref.mem.handle]? with
    | none => rfl
    | some obj =>
        dsimp only
        by_cases hlt : Slot array index < obj.slots.length
        · rw [if_pos hlt, if_pos hlt]
          dsimp only
          unfold memoryrefget
          rw [hm_bind_run, memObj_run, hobj]
          dsimp only
          rw [hm_bind_run, checkAccessOrder_notAtomic]
          cases hat : obj.atomic with
          | true =>
              simp [liftHM, hm_throw_run]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, liftHM, hm_pure_run]
              have hne0 : ¬ (obj.slots.length = 0) := by omega
              rw [if_neg hne0]
              cases obj.slots[Slot array index]? with
              | none => rfl
              | some c => cases c <;> rfl
        · rw [if_neg hlt, if_neg hlt]
  open Classical in
  have hrun : (getindexArray boundsChecks array.header index.coordinate).run initial =
      if HeaderAllows boundsChecks array index then
        match initial[array.header.ref.mem.handle]? with
        | none => some (.error (.undefinedBehaviour "dangling memory handle"))
        | some obj =>
            if Slot array index < obj.slots.length then
              if obj.atomic then
                some (.error (.concurrency "memoryrefget: atomic memory cannot be accessed non-atomically"))
              else
                match obj.slots[Slot array index]? with
                | some (some v) => some (.ok (v, initial))
                | some none => some (.error (.core .undefRef))
                | none => some (.error (.undefinedBehaviour "memoryrefget past the end"))
            else some (.error (.core .bounds))
      else some (.error (.core .bounds)) := by
    unfold getindexArray
    cases boundsChecks with
    | false =>
        have ha : HeaderAllows false array index := Or.inl rfl
        simp only [Bool.false_eq_true, ↓reduceIte, if_pos ha]
        exact hbody
    | true =>
        simp only [↓reduceIte]
        rw [hm_bind_run]
        by_cases ha : HeaderAllows true array index
        · rw [checkboundsLinear_run_pos array index initial ha, if_pos ha]
          exact hbody
        · rw [checkboundsLinear_run_neg array index initial ha, if_neg ha]
  open Classical in
  rw [hrun]
  by_cases ha : HeaderAllows boundsChecks array index
  · rw [if_pos ha]
    cases hobj : initial[array.header.ref.mem.handle]? with
    | none =>
        have hge : initial.length ≤ array.header.ref.mem.handle := handle_ge_of_none hobj
        refine ⟨rfl, ⟨.error (.undefinedBehaviour "dangling memory handle"), rfl⟩, ?_, ?_⟩
        · intro v; simp [Ready, hobj]
        · intro err
          simp only [Option.some.injEq, Except.error.injEq, Sum.inr.injEq, ReadError, Ready, hobj]
          cases err with
          | undefinedBehaviour what =>
              simp only [CommonError, ha, hobj, Err.undefinedBehaviour.injEq, and_self, and_true,
                reduceCtorEq, false_and, or_false]
              exact ⟨Eq.symm, Eq.symm⟩
          | core k =>
              cases k <;> simp [CommonError, ha, hobj]
          | concurrency _ =>
              simp [CommonError, ha, hobj]
    | some obj =>
        have hltH : array.header.ref.mem.handle < initial.length := handle_lt_of_some hobj
        have hnotGe : ¬ (initial.length ≤ array.header.ref.mem.handle) := Nat.not_le_of_lt hltH
        dsimp only
        by_cases hlt : Slot array index < obj.slots.length
        · rw [if_pos hlt]
          cases hat : obj.atomic with
          | true =>
              refine ⟨rfl, ⟨.error (.concurrency "memoryrefget: atomic memory cannot be accessed non-atomically"), rfl⟩, ?_, ?_⟩
              · intro v; simp [Ready, hobj, hat]
              · intro err
                simp only [↓reduceIte, Option.some.injEq, Except.error.injEq, Sum.inr.injEq, ReadError, Ready, hobj, hat]
                cases err with
                | concurrency text =>
                    simp only [CommonError, ha, hobj, hlt, hat, Err.concurrency.injEq,
                      Option.some.injEq, exists_eq_left', and_self, and_true,
                      reduceCtorEq, false_and, or_false]
                    exact ⟨Eq.symm, Eq.symm⟩
                | core k =>
                    cases k <;> simp [CommonError, ha, hobj, hat, Nat.not_le_of_lt hlt]
                | undefinedBehaviour _ =>
                    simp [CommonError, ha, hobj, hnotGe]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hslot : ∃ c, obj.slots[Slot array index]? = some c :=
                ⟨obj.slots[Slot array index], List.getElem?_eq_getElem hlt⟩
              obtain ⟨c, hc⟩ := hslot
              rw [hc]
              cases c with
              | none =>
                  refine ⟨rfl, ⟨.error (.core .undefRef), rfl⟩, ?_, ?_⟩
                  · intro v
                    simp only [Option.some.injEq, reduceCtorEq, false_iff, not_exists, not_and]
                    intro obj' hready hget
                    have heq : obj' = obj := Option.some.inj (hready.2.1.symm.trans hobj)
                    subst obj'
                    rw [hc] at hget
                    cases hget
                  · intro err
                    simp only [Option.some.injEq, Except.error.injEq, Sum.inr.injEq, ReadError]
                    constructor
                    · intro heq; subst heq
                      exact Or.inr ⟨rfl, obj, ⟨ha, hobj, hlt, hat⟩, hc⟩
                    · intro hre
                      rcases hre with hcom | ⟨heq, _⟩
                      · cases err with
                        | core k =>
                            cases k <;> simp [CommonError, ha, hobj, Nat.not_le_of_lt hlt] at hcom
                        | undefinedBehaviour _ => simp [CommonError, hnotGe] at hcom
                        | concurrency _ => simp [CommonError, hobj, hat] at hcom
                      · exact heq.symm
              | some val =>
                  refine ⟨rfl, ⟨.ok val, rfl⟩, ?_, ?_⟩
                  · intro v
                    simp only [Option.some.injEq, Except.ok.injEq]
                    constructor
                    · intro hv; subst hv
                      exact ⟨obj, ⟨ha, hobj, hlt, hat⟩, hc⟩
                    · rintro ⟨obj', hready, hget⟩
                      have heq : obj' = obj := Option.some.inj (hready.2.1.symm.trans hobj)
                      subst obj'
                      rw [hc] at hget
                      exact Option.some.inj (Option.some.inj hget)
                  · intro err
                    simp only [Option.some.injEq, reduceCtorEq, false_iff, ReadError, not_or]
                    refine ⟨?_, ?_⟩
                    · cases err with
                      | core k =>
                          cases k <;> simp [CommonError, ha, hobj, Nat.not_le_of_lt hlt]
                      | undefinedBehaviour _ => simp [CommonError, hnotGe]
                      | concurrency _ => simp [CommonError, hobj, hat]
                    · rintro ⟨_, obj', hready, hget⟩
                      have heq : obj' = obj := Option.some.inj (hready.2.1.symm.trans hobj)
                      subst obj'
                      rw [hc] at hget
                      cases hget
        · rw [if_neg hlt]
          refine ⟨rfl, ⟨.error (.core .bounds), rfl⟩, ?_, ?_⟩
          · intro v
            simp only [Option.some.injEq, reduceCtorEq, false_iff, not_exists, not_and]
            intro obj' hready _
            have heq : obj' = obj := Option.some.inj (hready.2.1.symm.trans hobj)
            subst obj'
            exact hlt hready.2.2.1
          · intro err
            simp only [Option.some.injEq, Except.error.injEq, Sum.inr.injEq, ReadError]
            cases err with
            | core k =>
                cases k <;> simp [CommonError, Ready, ha, hobj, Nat.le_of_not_lt hlt, hlt]
            | undefinedBehaviour _ => simp [CommonError, Ready, hnotGe]
            | concurrency _ => simp [CommonError, Ready, hobj, hlt]
  · rw [if_neg ha]
    refine ⟨rfl, ⟨.error (.core .bounds), rfl⟩, ?_, ?_⟩
    · intro v; simp [Ready, ha]
    · intro err
      simp only [Option.some.injEq, Except.error.injEq, Sum.inr.injEq, ReadError, Ready, ha]
      cases err with
      | core k =>
          cases k <;> simp [CommonError, ha]
      | undefinedBehaviour _ => simp [CommonError, ha]
      | concurrency _ => simp [CommonError, ha]

theorem writeCellIdentityAndErrors_proven : WriteCellIdentityAndErrors := by
  intro Identity boundsChecks array value index initial
  unfold JuliaLean.base.multidimensional.Models1Group6.NativeArrayCartesian.set
  rw [singletonIndices_ok]
  dsimp only
  have hbody : ((do
      let r ← memoryrefnewRef array.header.ref index.coordinate false
      let _ ← memoryrefset r value "not_atomic" false
      pure array.header) : HM Arr).run initial =
      match initial[array.header.ref.mem.handle]? with
      | none => some (.error (.undefinedBehaviour "dangling memory handle"))
      | some obj =>
          if Slot array index < obj.slots.length then
            if obj.atomic then
              some (.error (.concurrency "memoryrefset!: atomic memory cannot be written non-atomically"))
            else
              some (.ok (array.header,
                initial.set array.header.ref.mem.handle
                  { obj with slots := obj.slots.set (Slot array index) (some value) }))
          else some (.error (.core .bounds)) := by
    rw [hm_bind_run, memoryrefnewRef_run]
    cases hobj : initial[array.header.ref.mem.handle]? with
    | none => rfl
    | some obj =>
        dsimp only
        by_cases hlt : Slot array index < obj.slots.length
        · rw [if_pos hlt, if_pos hlt]
          dsimp only
          rw [hm_bind_run]
          unfold memoryrefset
          rw [hm_bind_run, memObj_run, hobj]
          dsimp only
          rw [hm_bind_run, checkAccessOrder_notAtomic]
          cases hat : obj.atomic with
          | true =>
              simp [liftHM, hm_throw_run]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, liftHM, hm_pure_run]
              have hne0 : ¬ (obj.slots.length = 0) := by omega
              rw [if_neg hne0, if_pos hlt, hm_bind_run, hm_modify_run]
              dsimp only
              rw [hm_pure_run]
        · rw [if_neg hlt, if_neg hlt]
  open Classical in
  have hrun : (setindexArrayAny boundsChecks array.header value index.coordinate).run initial =
      if HeaderAllows boundsChecks array index then
        match initial[array.header.ref.mem.handle]? with
        | none => some (.error (.undefinedBehaviour "dangling memory handle"))
        | some obj =>
            if Slot array index < obj.slots.length then
              if obj.atomic then
                some (.error (.concurrency "memoryrefset!: atomic memory cannot be written non-atomically"))
              else
                some (.ok (array.header,
                  initial.set array.header.ref.mem.handle
                    { obj with slots := obj.slots.set (Slot array index) (some value) }))
            else some (.error (.core .bounds))
      else some (.error (.core .bounds)) := by
    unfold setindexArrayAny
    cases boundsChecks with
    | false =>
        have ha : HeaderAllows false array index := Or.inl rfl
        simp only [Bool.false_eq_true, ↓reduceIte, if_pos ha]
        exact hbody
    | true =>
        simp only [↓reduceIte]
        rw [hm_bind_run]
        by_cases ha : HeaderAllows true array index
        · rw [checkboundsLinear_run_pos array index initial ha, if_pos ha]
          exact hbody
        · rw [checkboundsLinear_run_neg array index initial ha, if_neg ha]
  open Classical in
  rw [hrun]
  by_cases ha : HeaderAllows boundsChecks array index
  · rw [if_pos ha]
    cases hobj : initial[array.header.ref.mem.handle]? with
    | none =>
        have hge : initial.length ≤ array.header.ref.mem.handle := handle_ge_of_none hobj
        refine ⟨⟨.error (.undefinedBehaviour "dangling memory handle"), rfl⟩,
          (by simp [Ready, hobj]), (fun _ h => by cases h), ?_, (fun _ _ => rfl),
          (fun _ hr => False.elim (by unfold Ready at hr; rw [hobj] at hr; cases hr.2.1))⟩
        intro err
        simp only [Option.some.injEq, Except.error.injEq, Sum.inr.injEq]
        cases err with
        | undefinedBehaviour what =>
            simp only [CommonError, ha, hobj, Err.undefinedBehaviour.injEq, and_self, and_true]
            exact ⟨Eq.symm, Eq.symm⟩
        | core k => cases k <;> simp [CommonError, ha, hobj]
        | concurrency _ => simp [CommonError, ha, hobj]
    | some obj =>
        have hltH : array.header.ref.mem.handle < initial.length := handle_lt_of_some hobj
        have hnotGe : ¬ (initial.length ≤ array.header.ref.mem.handle) := Nat.not_le_of_lt hltH
        dsimp only
        by_cases hlt : Slot array index < obj.slots.length
        · rw [if_pos hlt]
          cases hat : obj.atomic with
          | true =>
              refine ⟨⟨.error (.concurrency "memoryrefset!: atomic memory cannot be written non-atomically"), rfl⟩,
                (by simp [Ready, hobj, hat]), (fun _ h => by cases h), ?_, (fun _ _ => rfl),
                (fun obj' hr => False.elim (by
                  have heq : obj' = obj := Option.some.inj (hr.2.1.symm.trans hobj)
                  subst obj'; unfold Ready at hr; rw [hat] at hr; cases hr.2.2.2))⟩
              intro err
              simp only [↓reduceIte, Option.some.injEq, Except.error.injEq, Sum.inr.injEq]
              cases err with
              | concurrency text =>
                  simp only [CommonError, ha, hobj, hlt, hat, Err.concurrency.injEq,
                    Option.some.injEq, exists_eq_left', and_self, and_true]
                  exact ⟨Eq.symm, Eq.symm⟩
              | core k => cases k <;> simp [CommonError, ha, hobj, Nat.not_le_of_lt hlt]
              | undefinedBehaviour _ => simp [CommonError, ha, hobj, hnotGe]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨⟨.ok array, rfl⟩,
                ⟨fun _ => ⟨obj, ha, hobj, hlt, hat⟩, fun _ => trivial⟩,
                (fun ret h => (Except.ok.inj (Option.some.inj h)).symm),
                ?_, (fun _ h => by cases h), ?_⟩
              · intro err
                simp only [Option.some.injEq, reduceCtorEq, false_iff]
                cases err with
                | core k => cases k <;> simp [CommonError, ha, hobj, Nat.not_le_of_lt hlt]
                | undefinedBehaviour _ => simp [CommonError, hobj, hnotGe]
                | concurrency _ => simp [CommonError, hobj, hat]
              · intro obj' hr
                have heq : obj' = obj := Option.some.inj (hr.2.1.symm.trans hobj)
                subst obj'
                refine ⟨(by simp), ?_,
                  { obj with slots := obj.slots.set (Slot array index) (some value) },
                  (by rw [List.getElem?_set_self hltH, hat]), rfl, rfl, rfl, (by simp), ?_⟩
                · intro hne hne'
                  rw [List.getElem?_set_ne (Ne.symm hne')]
                · intro pos
                  by_cases hpos : pos = Slot array index
                  · subst hpos
                    rw [if_pos rfl, List.getElem?_set_self hlt]
                  · rw [if_neg hpos, List.getElem?_set_ne (Ne.symm hpos)]
        · rw [if_neg hlt]
          refine ⟨⟨.error (.core .bounds), rfl⟩,
            (by
              simp only [Option.some.injEq, reduceCtorEq, false_iff, not_exists]
              intro obj' hr
              have heq : obj' = obj := Option.some.inj (hr.2.1.symm.trans hobj)
              subst obj'
              exact hlt hr.2.2.1),
            (fun _ h => by cases h), ?_, (fun _ _ => rfl),
            (fun obj' hr => False.elim (by
              have heq : obj' = obj := Option.some.inj (hr.2.1.symm.trans hobj)
              subst obj'
              exact hlt hr.2.2.1))⟩
          intro err
          simp only [Option.some.injEq, Except.error.injEq, Sum.inr.injEq]
          cases err with
          | core k =>
              cases k <;> simp [CommonError, ha, hobj, Nat.le_of_not_lt hlt]
          | undefinedBehaviour _ => simp [CommonError, hnotGe]
          | concurrency _ => simp [CommonError, hobj, hlt]
  · rw [if_neg ha]
    refine ⟨⟨.error (.core .bounds), rfl⟩,
      (by simp [Ready, ha]), (fun _ h => by cases h), ?_, (fun _ _ => rfl),
      (fun _ hr => False.elim (ha hr.1))⟩
    intro err
    simp only [Option.some.injEq, Except.error.injEq, Sum.inr.injEq]
    cases err with
    | core k => cases k <;> simp [CommonError, ha]
    | undefinedBehaviour _ => simp [CommonError, ha]
    | concurrency _ => simp [CommonError, ha]

end NativeArrayCartesianProofs

/-! ## 3. `multidimensional-cartesian-promotion-builtins` -/

section PromotionProofs

open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.PromotionMetadata
open JuliaLean.Proofs.base.multidimensional.Models1Group5

private def leastTag : RangeType64 → RangeType64 → RangeType64
  | .stepRange, _ | _, .stepRange => .stepRange
  | .unitRange, _ | _, .unitRange => .unitRange
  | .oneTo, .oneTo => .oneTo

private theorem leastTag_spec (a b : RangeType64) :
    PromotionRangeLeast a b (leastTag a b) := by
  cases a <;> cases b <;> refine ⟨trivial, trivial, ?_⟩ <;> intro c hc1 hc2 <;>
    cases c <;> first | trivial | exact hc1 | exact hc2

private theorem promoteKnownHeads_eq (a b : RangeType64) :
    promoteKnownHeads a b = rangeType (leastTag a b) := by
  cases a <;> cases b <;> rfl

private theorem pIsVararg_rangeType (t : RangeType64) :
    JuliaLean.base.promotion.pIsVararg (rangeType t) = false := by
  cases t <;> decide

private theorem pEqual_rangeType (a b : RangeType64) :
    JuliaLean.base.promotion.pEqual (rangeType a) (rangeType b) = decide (a = b) := by
  cases a <;> cases b <;> decide

private theorem all_pEqual_rangeType (h : RangeType64) :
    ∀ (ts : List RangeType64),
      (ts.map rangeType).all (JuliaLean.base.promotion.pEqual (rangeType h)) = true ↔
        ts = List.replicate ts.length h
  | [] => by simp
  | t :: ts => by
      simp only [List.map_cons, List.all_cons, pEqual_rangeType, Bool.and_eq_true,
        decide_eq_true_eq, List.length_cons, List.replicate_succ, List.cons.injEq]
      rw [all_pEqual_rangeType h ts]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩

private theorem homogeneousTupleParams_rangeTuple (h : RangeType64) (ts : List RangeType64) :
    JuliaLean.base.indices.homogeneousTupleParams (rangeTupleType (h :: ts)) =
      if h :: ts = List.replicate (h :: ts).length h then some (rangeType h, ts.length)
      else none := by
  unfold rangeTupleType JuliaLean.base.indices.homogeneousTupleParams
  simp only [List.map_cons, pIsVararg_rangeType, true_and, List.length_map]
  have hall : (ts.map rangeType).all (JuliaLean.base.promotion.pEqual (rangeType h)) = true ↔
      h :: ts = List.replicate (h :: ts).length h := by
    rw [all_pEqual_rangeType h ts]
    simp [List.replicate_succ]
  by_cases hrep : h :: ts = List.replicate (h :: ts).length h
  · rw [if_pos (hall.mpr hrep), if_pos hrep]
  · rw [if_neg (fun ht => hrep (hall.mp ht)), if_neg hrep]

private theorem promotionRangeIdentity_rangeType (t : RangeType64) :
    PromotionRangeIdentity t (rangeType t) := by
  cases t <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem replicate_head_eq {α : Type} {n : Nat} {h a : α} {ts : List α}
    (heq : h :: ts = List.replicate n a) : h = a := by
  cases n with
  | zero => simp at heq
  | succ m =>
      simp only [List.replicate_succ, List.cons.injEq] at heq
      exact heq.1

theorem cartesianPromotionCorrect_proven : CartesianPromotionCorrect := by
  intro rank left right ⟨_, hllen, hrlen⟩
  unfold promoteRegionType64 PromotionMetadata.indicesType
  cases left with
  | nil =>
      have hr0 : rank = 0 := by simpa using hllen.symm
      subst hr0
      cases right with
      | nil =>
          refine ⟨fun h => Nat.lt_irrefl 0 h.1, rfl, rfl⟩
      | cons _ _ => simp at hrlen
  | cons hl tl =>
      cases right with
      | nil => simp at hllen hrlen; omega
      | cons hr tr =>
          have hpos : 0 < rank := by simp at hllen; omega
          have htlLen : tl.length = tr.length := by simp at hllen hrlen; omega
          have hrankEq : tl.length + 1 = rank := by simpa using hllen
          unfold JuliaLean.base.indices.indices_promote_type_dispatch
          rw [homogeneousTupleParams_rangeTuple hl tl, homogeneousTupleParams_rangeTuple hr tr]
          by_cases hL : hl :: tl = List.replicate (hl :: tl).length hl
          · by_cases hR : hr :: tr = List.replicate (hr :: tr).length hr
            · rw [if_pos hL, if_pos hR]
              dsimp only
              rw [if_pos htlLen]
              simp only [bind, Except.bind, pure, Except.pure,
                JuliaLean.base.indices.indices_promote_type, promoteKnownHeads_eq,
                CartesianPromotionOutcome]
              refine ⟨hpos, hl, hr, leastTag hl hr,
                by simpa [hllen] using hL, by simpa [hrlen] using hR,
                leastTag_spec hl hr, ?_⟩
              unfold PromotionCartesianIdentity PromotionMetadata.cartesianType
                PromotionMetadata.arrayType PromotionMetadata.cartesianIndexType
                JuliaLean.base.indices.homogeneousTupleType
              refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              refine ⟨rfl, rfl, rfl, by simp [hrankEq], ?_⟩
              intro p hp
              have hpEq := (List.mem_replicate.mp hp).2
              rw [hpEq]
              exact promotionRangeIdentity_rangeType (leastTag hl hr)
            · rw [if_pos hL, if_neg hR]
              refine ⟨?_, rfl, rfl⟩
              rintro ⟨_, a, b, _, hR'⟩
              have hhr : hr = b := replicate_head_eq hR'
              subst hhr
              exact hR (by simpa [hrlen] using hR')
          · rw [if_neg hL]
            refine ⟨?_, rfl, rfl⟩
            rintro ⟨_, a, b, hL', _⟩
            have hhl : hl = a := replicate_head_eq hL'
            subst hhl
            exact hL (by simpa [hllen] using hL')

end PromotionProofs

/-! ## 4 & 5. `multidimensional-colon-region` & `multidimensional-stepped-colon-region` -/

section ColonRegions

open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Proofs.base.multidimensional.Models1Group5

theorem unitStop_eq (a b : I64) :
    unitStop a b = .ok (if a.val ≤ b.val then b else JInt.wrap .i64 (a.val - 1)) := by
  change (if JuliaLean.base.int.leSame a b then Except.ok b
    else Except.ok (JuliaLean.base.int.sub_int a (int 1))) = _
  rw [JuliaLean.Proofs.base.int.leSame_eq]
  by_cases h : a.val ≤ b.val
  · rw [if_pos (decide_eq_true h), if_pos h]
  · rw [if_neg (by simp [h]), if_neg h]
    congr 1
    apply Subtype.ext
    rw [JuliaLean.Proofs.base.int.sub_int_val]
    have h1 : (int 1).val = 1 := by decide
    rw [h1]
    rfl

theorem makeUnit_spec (a b : I64) :
    ∃ raw : JuliaLean.base.range.UnitRange I64,
      makeUnit a b = .ok raw ∧
      raw.start = a ∧
      RangeConstructible (.unit raw) ∧
      NormalizedProgression a.val 1 b.val (.unit raw) := by
  let stop : I64 := if a.val ≤ b.val then b else JInt.wrap .i64 (a.val - 1)
  have hstop : unitStop a b = .ok stop := unitStop_eq a b
  have hmake : makeUnit a b = .ok ⟨a, stop⟩ := by
    change (do let last ← unitStop a b; pure (JuliaLean.base.range.UnitRange.mk a last)) = _
    rw [hstop]; rfl
  refine ⟨⟨a, stop⟩, hmake, rfl, ?_, ?_⟩
  · by_cases h : a.val ≤ b.val
    · exact Or.inl (by simpa [stop, h] using h)
    · right
      have halo : -9223372036854775808 ≤ a.val := a.property.1
      have hahi : a.val ≤ 9223372036854775807 := a.property.2
      have hblo : -9223372036854775808 ≤ b.val := b.property.1
      simp only [stop, if_neg h]
      exact wrapInt_of_inRange .i64 (a.val - 1) (by
        change -9223372036854775808 ≤ a.val - 1 ∧ a.val - 1 ≤ 9223372036854775807; omega)
  · have hstep1 : (rangeStep (.unit ⟨a, stop⟩)).val = 1 := by change (int 1).val = 1; decide
    unfold NormalizedProgression ProgressionCount
    by_cases h : a.val ≤ b.val
    · have hstopEq : stop = b := if_pos h
      have hcond : (0 < (1 : Int) ∧ a.val ≤ b.val) ∨ ((1 : Int) < 0 ∧ b.val ≤ a.val) :=
        Or.inl ⟨by omega, h⟩
      have hemp : rangeIsEmpty (.unit ⟨a, stop⟩) = false := by
        unfold rangeIsEmpty; dsimp only
        rw [JuliaLean.Proofs.base.int.ltSame_eq, hstopEq]
        exact decide_eq_false (by omega)
      have hcard : rangeCardinality (.unit ⟨a, stop⟩) = (b.val - a.val).natAbs / (1 : Int).natAbs + 1 := by
        unfold rangeCardinality
        rw [hemp]
        have hstep1b : (rangeStep (.unit ⟨a, b⟩)).val = 1 := by change (int 1).val = 1; decide
        simp only [Bool.false_eq_true, ↓reduceIte, rangeFirst, rangeLast, hstopEq, hstep1b,
          Int.ediv_one, Int.natAbs_one, Nat.div_one]
        omega
      refine ⟨rfl, hstep1, ?_, ?_⟩
      · rw [if_pos hcond, hcard]
      · rw [if_pos hcond, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, rangeLast, hstopEq]
        simp only [Int.natAbs_one, Nat.div_one, Int.mul_one]
        omega
    · have halo : -9223372036854775808 ≤ a.val := a.property.1
      have hahi : a.val ≤ 9223372036854775807 := a.property.2
      have hblo : -9223372036854775808 ≤ b.val := b.property.1
      have hstopVal : stop.val = a.val - 1 := by
        simp only [stop, if_neg h]
        exact wrapInt_of_inRange .i64 (a.val - 1) (by
          change -9223372036854775808 ≤ a.val - 1 ∧ a.val - 1 ≤ 9223372036854775807; omega)
      have hcond : ¬ ((0 < (1 : Int) ∧ a.val ≤ b.val) ∨ ((1 : Int) < 0 ∧ b.val ≤ a.val)) := by omega
      have hemp : rangeIsEmpty (.unit ⟨a, stop⟩) = true := by
        unfold rangeIsEmpty; dsimp only
        rw [JuliaLean.Proofs.base.int.ltSame_eq, hstopVal]
        exact decide_eq_true (by omega)
      have hcard : rangeCardinality (.unit ⟨a, stop⟩) = 0 := by
        unfold rangeCardinality; rw [hemp]; rfl
      refine ⟨rfl, hstep1, ?_, ?_⟩
      · rw [if_neg hcond, hcard]
      · rw [if_neg hcond, if_pos rfl, rangeLast, hstopVal]
        omega

private theorem list_mapM_ok {α β ε : Type} (f : α → Except ε β) (g : α → β) :
    ∀ (xs : List α), (∀ x ∈ xs, f x = .ok (g x)) → xs.mapM f = .ok (xs.map g)
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.mapM_cons, List.map_cons, h x List.mem_cons_self,
        list_mapM_ok f g xs (fun y hy => h y (List.mem_cons_of_mem _ hy)),
        bind, Except.bind, pure, Except.pure]

private theorem getElem?_zip_of_some {α β : Type} :
    ∀ {xs : List α} {ys : List β} {k : Nat} {a : α} {b : β},
      xs[k]? = some a → ys[k]? = some b → (xs.zip ys)[k]? = some (a, b)
  | [], _, _, _, _, ha, _ => by cases ha
  | _, [], _, _, _, _, hb => by cases hb
  | _ :: _, _ :: _, 0, _, _, ha, hb => by
      simp only [List.zip_cons_cons, List.getElem?_cons_zero, Option.some.injEq] at ha hb ⊢
      exact Prod.ext ha hb
  | _ :: _, _ :: _, _ + 1, _, _, ha, hb => by
      simp only [List.zip_cons_cons, List.getElem?_cons_succ] at ha hb ⊢
      exact getElem?_zip_of_some ha hb

private theorem mem_zip_fst_snd {α β : Type} :
    ∀ {xs : List α} {ys : List β} {a : α} {b : β},
      (a, b) ∈ xs.zip ys → a ∈ xs ∧ b ∈ ys
  | [], _, _, _, h => by simp at h
  | _, [], _, _, h => by simp at h
  | x :: xs, y :: ys, a, b, h => by
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | hm
      · exact ⟨List.mem_cons_self, List.mem_cons_self⟩
      · have ⟨h1, h2⟩ := mem_zip_fst_snd hm
        exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

theorem colonRegionCorrect_proven : ColonRegionCorrect := by
  intro lo hi hfits hlen
  let mk : I64 × I64 → OrdinalRange64 := fun p =>
    .unit ⟨p.1, if p.1.val ≤ p.2.val then p.2 else JInt.wrap .i64 (p.1.val - 1)⟩
  have hmap : (lo.zip hi).mapM (fun (a, b) => rangeUnit a b) = .ok ((lo.zip hi).map mk) := by
    apply list_mapM_ok
    rintro ⟨a, b⟩ _
    have hstop := unitStop_eq a b
    have hmake2 : makeUnit a b = .ok ⟨a, if a.val ≤ b.val then b else JInt.wrap .i64 (a.val - 1)⟩ := by
      change (do let last ← unitStop a b; pure (JuliaLean.base.range.UnitRange.mk a last)) = _
      rw [hstop]; rfl
    dsimp only
    unfold rangeUnit
    rw [hmake2]
    rfl
  unfold colonRegion
  rw [hmap]
  simp only [bind, Except.bind, regionFromRanges, List.map_id]
  have hlenR : ((lo.zip hi).map mk).length = lo.length := by simp [hlen]
  refine ⟨⟨(by unfold TupleFits; rw [hlenR]; exact hfits), ?_⟩, hlenR, ?_⟩
  · intro axis haxis
    obtain ⟨⟨a, b⟩, _, rfl⟩ := List.mem_map.mp haxis
    obtain ⟨raw, hmake, _, hrc, _⟩ := makeUnit_spec a b
    have hmake2 : makeUnit a b = .ok ⟨a, if a.val ≤ b.val then b else JInt.wrap .i64 (a.val - 1)⟩ := by
      change (do let last ← unitStop a b; pure (JuliaLean.base.range.UnitRange.mk a last)) = _
      rw [unitStop_eq a b]; rfl
    have heq : raw = ⟨a, if a.val ≤ b.val then b else JInt.wrap .i64 (a.val - 1)⟩ :=
      Except.ok.inj (hmake.symm.trans hmake2)
    dsimp only [mk]
    rwa [← heq]
  · intro k a b ha hb
    have hzip : (lo.zip hi)[k]? = some (a, b) := getElem?_zip_of_some ha hb
    obtain ⟨raw, hmake, hstart, _, hnorm⟩ := makeUnit_spec a b
    have hmake2 : makeUnit a b = .ok ⟨a, if a.val ≤ b.val then b else JInt.wrap .i64 (a.val - 1)⟩ := by
      change (do let last ← unitStop a b; pure (JuliaLean.base.range.UnitRange.mk a last)) = _
      rw [unitStop_eq a b]; rfl
    have heq : raw = ⟨a, if a.val ≤ b.val then b else JInt.wrap .i64 (a.val - 1)⟩ :=
      Except.ok.inj (hmake.symm.trans hmake2)
    have hget : ((lo.zip hi).map mk)[k]? = some (.unit raw) := by
      rw [List.getElem?_map, hzip, Option.map_some, heq]
    have hstep1 : rangeStep (.unit raw) = int 1 := rfl
    refine ⟨raw, hget, hnorm, ?_, ?_, ?_⟩
    · unfold regionFirst
      rw [List.getElem?_map, hget, Option.map_some]
      simp [rangeFirst, hstart]
    · unfold regionLast
      rw [List.getElem?_map, hget, Option.map_some]
      rfl
    · unfold regionStep
      rw [List.getElem?_map, hget, Option.map_some, hstep1]

private theorem unsignedRemSigned_val (x : U64) (y : I64) (hy : y.val ≠ 0) :
    ∃ r : U64, unsignedRemSigned x y = .ok r ∧
      r.val = ((x.val.toNat % y.val.natAbs : Nat) : Int) := by
  unfold unsignedRemSigned JuliaLean.base.int.Generic.rem_Unsigned_BitSigned liftCore
  let u : U64 := JuliaLean.base.int.unsigned (JuliaLean.base.int.abs y)
  have hu : u.val = (y.val.natAbs : Int) :=
    JuliaLean.Proofs.base.int.unsigned_abs_val rfl y
  change ∃ r : U64, Except.mapError JuliaLean.base.range.Exc.jl (JuliaLean.base.int.remSame x u) = .ok r ∧ _
  rw [JuliaLean.Proofs.base.int.remSame_eq]
  have hne : ¬ (u.val = 0) := by rw [hu]; omega
  rw [if_neg hne]
  refine ⟨JuliaLean.base.int.lit .u64 (x.val.tmod u.val), rfl, ?_⟩
  rw [hu]
  have hxlo : 0 ≤ x.val := x.property.1
  have hxhi : x.val ≤ 18446744073709551615 := x.property.2
  have htmod : x.val.tmod (y.val.natAbs : Int) = ((x.val.toNat % y.val.natAbs : Nat) : Int) := by
    calc x.val.tmod (y.val.natAbs : Int)
        = x.val % (y.val.natAbs : Int) := Int.tmod_eq_emod_of_nonneg hxlo
      _ = (x.val.toNat : Int) % (y.val.natAbs : Int) := by rw [Int.toNat_of_nonneg hxlo]
      _ = ((x.val.toNat % y.val.natAbs : Nat) : Int) := (Int.natCast_emod _ _).symm
  rw [htmod]
  change wrapInt .u64 ((x.val.toNat % y.val.natAbs : Nat) : Int) = _
  have hlt : x.val.toNat % y.val.natAbs < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  exact wrapInt_of_inRange .u64 _ (by
    change 0 ≤ ((x.val.toNat % y.val.natAbs : Nat) : Int) ∧
      ((x.val.toNat % y.val.natAbs : Nat) : Int) ≤ 18446744073709551615
    omega)

private theorem stepStop_zero (a s b : I64) (hs : s.val = 0) :
    stepStop a s b = .error (.jl (.argumentError "step cannot be zero")) := by
  have hz : JuliaLean.base.int.eqSame s (int 0) = true := by
    rw [JuliaLean.Proofs.base.int.eqSame_eq]; exact decide_eq_true hs
  unfold stepStop JuliaLean.base.range.steprange_last
  dsimp only [JuliaLean.base.range.JType.isAbstractFloat,
    JuliaLean.base.range.JType.isInteger, JuliaLean.base.range.JType.isSigned,
    JuliaLean.base.range.JIsinteger.isinteger, JuliaLean.base.range.JZero.zero,
    JuliaLean.base.range.JEq.eq, JuliaLean.base.range.JLt.lt]
  simp only [Bool.false_or, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hz]
  rfl

private theorem stepStop_nonzero_spec (a s b : I64) (hs : s.val ≠ 0) :
    ∃ last : I64,
      stepStop a s b = .ok last ∧
      RangeConstructible (.stepped ⟨a, s, last⟩) ∧
      NormalizedProgression a.val s.val b.val (.stepped ⟨a, s, last⟩) := by
  have hz : JuliaLean.base.int.eqSame s (int 0) = false := by
    rw [JuliaLean.Proofs.base.int.eqSame_eq]; exact decide_eq_false hs
  have halo : -9223372036854775808 ≤ a.val := a.property.1
  have hahi : a.val ≤ 9223372036854775807 := a.property.2
  have hslo : -9223372036854775808 ≤ s.val := s.property.1
  have hshi : s.val ≤ 9223372036854775807 := s.property.2
  have hblo : -9223372036854775808 ≤ b.val := b.property.1
  have hbhi : b.val ≤ 9223372036854775807 := b.property.2
  by_cases heq : b.val = a.val
  · have hba : b = a := Subtype.ext heq
    subst b
    have hss : stepStop a s a = .ok a := by
      have he : JuliaLean.base.int.eqSame a a = true := by
        rw [JuliaLean.Proofs.base.int.eqSame_eq]; exact decide_eq_true rfl
      unfold stepStop JuliaLean.base.range.steprange_last
      dsimp only [JuliaLean.base.range.JType.isAbstractFloat,
        JuliaLean.base.range.JType.isInteger, JuliaLean.base.range.JType.isSigned,
        JuliaLean.base.range.JIsinteger.isinteger, JuliaLean.base.range.JZero.zero,
        JuliaLean.base.range.JEq.eq, JuliaLean.base.range.JLt.lt,
        JuliaLean.base.range.JConvert.convert]
      simp only [Bool.false_or, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hz, he]
      rfl
    have hemp : rangeIsEmpty (.stepped ⟨a, s, a⟩) = false := by
      unfold rangeIsEmpty JuliaLean.base.range.isempty_StepRange
      have he : JuliaLean.base.int.eqSame a a = true := by
        rw [JuliaLean.Proofs.base.int.eqSame_eq]; exact decide_eq_true rfl
      change (!JuliaLean.base.int.eqSame a a && _) = false
      rw [he]; rfl
    refine ⟨a, hss, ⟨hs, by rw [hemp]; simp⟩, ?_⟩
    unfold NormalizedProgression ProgressionCount rangeCardinality
    have hcond : (0 < s.val ∧ a.val ≤ a.val) ∨ (s.val < 0 ∧ a.val ≤ a.val) := by omega
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp only [hcond, ↓reduceIte, hemp, Bool.false_eq_true, rangeFirst, rangeLast, rangeStep,
        JuliaLean.base.range.step_StepRange, Int.sub_self, Int.natAbs_zero, Nat.zero_div, Int.zero_ediv,
        Int.toNat_zero]
    · simp only [hcond, ↓reduceIte, rangeLast, Int.sub_self, Int.natAbs_zero, Nat.zero_div,
        Nat.zero_add, Nat.one_ne_zero, Nat.sub_self, Int.natCast_zero, Int.zero_mul, Int.add_zero]
  · have hba_ne : JuliaLean.base.int.eqSame b a = false := by
      rw [JuliaLean.Proofs.base.int.eqSame_eq]; exact decide_eq_false heq
    by_cases hdir : (0 < s.val ∧ a.val < b.val) ∨ (s.val < 0 ∧ b.val < a.val)
    · -- Nonempty, a ≠ b
      have hguard : (JuliaLean.base.int.ltSame (int 0) s != JuliaLean.base.int.ltSame a b) = false := by
        rw [JuliaLean.Proofs.base.int.ltSame_eq, JuliaLean.Proofs.base.int.ltSame_eq]
        change (decide (0 < s.val) != decide (a.val < b.val)) = false
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [decide_eq_true h1, decide_eq_true h2]; rfl
        · rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
      -- Compute absdiff and absstep
      let D : Nat := (b.val - a.val).natAbs
      let S : Nat := s.val.natAbs
      have hDpos : 1 ≤ D := by omega
      have hSpos : 1 ≤ S := by omega
      have hSmax : S ≤ 9223372036854775808 := by omega
      have hrem_lt_max : D % S ≤ 9223372036854775807 := by
        have hlt : D % S < S := Nat.mod_lt D (by omega)
        omega
      let lastInt : Int := if a.val < b.val then b.val - (D % S : Int) else b.val + (D % S : Int)
      have hlastFits : IntTy.i64.min ≤ lastInt ∧ lastInt ≤ IntTy.i64.max := by
        have hmod_le : D % S ≤ D := Nat.mod_le D S
        change -9223372036854775808 ≤ lastInt ∧ lastInt ≤ 9223372036854775807
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hD : (D : Int) = b.val - a.val := by omega
          simp only [lastInt, if_pos h2]; omega
        · have hD : (D : Int) = a.val - b.val := by omega
          simp only [lastInt, if_neg (by omega : ¬ (a.val < b.val))]; omega
      let last : I64 := ⟨lastInt, hlastFits⟩
      have hlast_eq : stepStop a s b = .ok last := by
        unfold stepStop JuliaLean.base.range.steprange_last
        dsimp only [JuliaLean.base.range.JType.isAbstractFloat,
          JuliaLean.base.range.JType.isInteger, JuliaLean.base.range.JType.isSigned,
          JuliaLean.base.range.JIsinteger.isinteger, JuliaLean.base.range.JZero.zero,
          JuliaLean.base.range.JEq.eq, JuliaLean.base.range.JLt.lt,
          JuliaLean.base.range.JRangeWrappingSub.rangeWrappingSub,
          JuliaLean.base.range.JNeg.neg, JuliaLean.base.range.JConvert.convert,
          JuliaLean.base.range.JRem.rem]
        simp only [Bool.false_or, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          hz, hba_ne, hguard]
        -- Extract absdiff and absstep
        have habsdiff_val : ∀ (x y : I64), y.val < x.val →
            let d := JuliaLean.base.int.sub_int x y
            (0 ≤ d.val → d.val = x.val - y.val ∧ (x.val - y.val).natAbs < 9223372036854775808) ∧
            (d.val < 0 → (JuliaLean.base.int.unsigned d).val = x.val - y.val) := by
          intro x y hxy
          have hxlo := x.property.1; have hxhi := x.property.2
          have hylo := y.property.1; have hyhi := y.property.2
          change -9223372036854775808 ≤ x.val at hxlo; change x.val ≤ 9223372036854775807 at hxhi
          change -9223372036854775808 ≤ y.val at hylo; change y.val ≤ 9223372036854775807 at hyhi
          have hdv : (JuliaLean.base.int.sub_int x y).val = wrapInt .i64 (x.val - y.val) :=
            JuliaLean.Proofs.base.int.sub_int_val x y
          have hdw : wrapInt .i64 (x.val - y.val) =
              if x.val - y.val ≤ 9223372036854775807 then x.val - y.val
              else x.val - y.val - 18446744073709551616 := by
            simp only [wrapInt, IntTy.min, IntTy.max, IntTy.bits, IntTy.signed, ↓reduceIte]
            by_cases hle : x.val - y.val ≤ 9223372036854775807
            · rw [if_pos hle]; omega
            · rw [if_neg hle]; omega
          refine ⟨fun hnn => ?_, fun hneg => ?_⟩
          · rw [hdv, hdw] at hnn ⊢
            by_cases hle : x.val - y.val ≤ 9223372036854775807
            · rw [if_pos hle] at hnn ⊢; omega
            · rw [if_neg hle] at hnn; omega
          · rw [hdv, hdw] at hneg
            by_cases hle : x.val - y.val ≤ 9223372036854775807
            · rw [if_pos hle] at hneg; omega
            · rw [if_neg hle] at hneg
              rw [JuliaLean.Proofs.base.int.unsigned_val, hdv, hdw, if_neg hle]
              simp only [wrapInt, IntTy.toUnsigned, IntTy.signed, IntTy.bits, Bool.false_eq_true, ↓reduceIte]
              omega
        have hrem_over : ∀ (absdiff absstep : I64),
            absdiff.val < 0 →
            (JuliaLean.base.int.unsigned absdiff).val = (D : Int) →
            absstep.val ≠ 0 →
            absstep.val.natAbs = S →
            (do
              let r ← unsignedRemSigned (JuliaLean.base.int.unsigned absdiff) absstep
              liftCore (JInt.convert "Int64" .i64 r.val)) = .ok (JInt.wrap .i64 ((D % S : Nat) : Int)) := by
          intro absdiff absstep _ hnegD hstNe hstAbs
          obtain ⟨r, hr, hrval⟩ := unsignedRemSigned_val (JuliaLean.base.int.unsigned absdiff) absstep hstNe
          rw [hr]
          have hrD : r.val = ((D % S : Nat) : Int) := by
            rw [hrval, hnegD, hstAbs, Int.toNat_natCast]
          have hrFits : IntTy.i64.min ≤ r.val ∧ r.val ≤ IntTy.i64.max := by
            rw [hrD]; change -9223372036854775808 ≤ _ ∧ _ ≤ 9223372036854775807; omega
          simp only [bind, Except.bind, liftCore, JInt.convert,
            dif_pos hrFits, Except.mapError]
          exact congrArg Except.ok (Subtype.ext (by
            change r.val = wrapInt .i64 ((D % S : Nat) : Int)
            rw [hrD]
            exact (wrapInt_of_inRange .i64 _ (by
              change -9223372036854775808 ≤ _ ∧ _ ≤ 9223372036854775807; omega)).symm))
        have hrem_pos : ∀ (absdiff absstep : I64),
            0 ≤ absdiff.val →
            absdiff.val = (D : Int) →
            absstep.val ≠ 0 →
            absstep.val.natAbs = S →
            liftCore (JuliaLean.base.int.remSame absdiff absstep) =
              .ok (JInt.wrap .i64 ((D % S : Nat) : Int)) := by
          intro absdiff absstep _ hposD hstNe hstAbs
          rw [JuliaLean.Proofs.base.int.remSame_eq, if_neg hstNe]
          simp only [liftCore, Except.mapError]
          have htmod : absdiff.val.tmod absstep.val = ((D % S : Nat) : Int) := by
            rw [hposD, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)]
            have h1 : (D : Int) % absstep.val = (D : Int) % (absstep.val.natAbs : Int) := by
              by_cases hsp : 0 ≤ absstep.val
              · have : (absstep.val.natAbs : Int) = absstep.val := by omega
                rw [this]
              · have : (absstep.val.natAbs : Int) = -absstep.val := by omega
                rw [this, Int.emod_neg]
            rw [h1, hstAbs, ← Int.natCast_emod]
          exact congrArg Except.ok (Subtype.ext (by
            change wrapInt .i64 (absdiff.val.tmod absstep.val) = wrapInt .i64 ((D % S : Nat) : Int)
            rw [htmod]))
        dsimp only [JuliaLean.base.range.steprange_last.overflow_case]
        rcases hdir with ⟨hsPos, habLt⟩ | ⟨hsNeg, hbaLt⟩
        · have hltT : JuliaLean.base.int.ltSame a b = true := by
            rw [JuliaLean.Proofs.base.int.ltSame_eq]; exact decide_eq_true habLt
          simp only [hltT, ↓reduceIte]
          dsimp only [sameSum, Sum.elim, id, JuliaLean.base.range.JUnsigned.unsigned,
            JuliaLean.base.range.JRem.rem, JuliaLean.base.range.JConvert.convert]
          have hd := habsdiff_val b a habLt
          have hD : (D : Int) = b.val - a.val := by omega
          have hS : s.val.natAbs = S := rfl
          have hsubLast : b - JInt.wrap .i64 ((D % S : Nat) : Int) = last := by
            apply Subtype.ext
            change wrapInt .i64 (b.val - (JInt.wrap .i64 ((D % S : Nat) : Int)).val) = last.val
            have hrv : (JInt.wrap .i64 ((D % S : Nat) : Int)).val = ((D % S : Nat) : Int) :=
              wrapInt_of_inRange .i64 _ (by change -9223372036854775808 ≤ _ ∧ _ ≤ 9223372036854775807; omega)
            rw [hrv]
            have hlastV : last.val = b.val - ((D % S : Nat) : Int) := by simp [last, lastInt, habLt]
            rw [hlastV]
            exact wrapInt_of_inRange .i64 _ (by simpa [last, lastInt, habLt] using hlastFits)
          by_cases hneg : (JuliaLean.base.int.sub_int b a).val < 0
          · have hlt0 : JuliaLean.base.int.ltSame (JuliaLean.base.int.sub_int b a) (int 0) = true := by
              rw [JuliaLean.Proofs.base.int.ltSame_eq]; exact decide_eq_true hneg
            simp only [hlt0, ↓reduceIte]
            have ho := hrem_over (JuliaLean.base.int.sub_int b a) s hneg (by rw [hd.2 hneg, hD]) hs hS
            erw [ho]
            simp only [bind, Except.bind, pure, Except.pure, hsubLast]
          · have hlt0 : JuliaLean.base.int.ltSame (JuliaLean.base.int.sub_int b a) (int 0) = false := by
              rw [JuliaLean.Proofs.base.int.ltSame_eq]; exact decide_eq_false hneg
            simp only [hlt0, Bool.false_eq_true, ↓reduceIte]
            have hp := hrem_pos (JuliaLean.base.int.sub_int b a) s (by omega) (by rw [(hd.1 (by omega)).1, hD]) hs hS
            rw [hp]
            simp only [bind, Except.bind, pure, Except.pure, hsubLast]
        · have hltF : JuliaLean.base.int.ltSame a b = false := by
            rw [JuliaLean.Proofs.base.int.ltSame_eq]; exact decide_eq_false (by omega)
          simp only [hltF, Bool.false_eq_true, ↓reduceIte]
          dsimp only [sameSum, Sum.elim, id, JuliaLean.base.range.JUnsigned.unsigned,
            JuliaLean.base.range.JRem.rem, JuliaLean.base.range.JConvert.convert]
          have hd := habsdiff_val a b hbaLt
          have hD : (D : Int) = a.val - b.val := by omega
          have hnegVal : (JuliaLean.base.int.neg_int s).val =
              if s.val = -9223372036854775808 then -9223372036854775808 else -s.val := by
            have h1 : (JuliaLean.base.int.neg_int s).val = wrapInt .i64 (-s.val) := by
              unfold JuliaLean.base.int.neg_int
              rw [JuliaLean.Proofs.base.int.toJInt_val]
              unfold JuliaLean.C.jlNegInt
              have hs1 := JuliaLean.Proofs.base.int.fromJInt_toInt s rfl
              simp only [IntTy.signed, ↓reduceIte]
              have hbt : (-JuliaLean.C.fromJInt s).toInt = wrapInt .i64 (-s.val) := by
                have h2 : (-JuliaLean.C.fromJInt s).toInt = ((-s.val + 9223372036854775808) % 18446744073709551616 - 9223372036854775808) := by
                  rw [BitVec.toInt_neg, hs1]
                  change Int.bmod (-s.val) (2 ^ 64) = _
                  unfold Int.bmod
                  dsimp only
                  change (if -s.val % 18446744073709551616 < (18446744073709551616 + 1) / 2
                    then -s.val % 18446744073709551616
                    else -s.val % 18446744073709551616 - 18446744073709551616) = _
                  omega
                rw [h2]
                simp [wrapInt, IntTy.signed, IntTy.bits]
              rw [hbt]
              exact wrapInt_of_inRange .i64 _ (wrapInt_bounds .i64 _)
            rw [h1]
            by_cases hmin : s.val = -9223372036854775808
            · rw [if_pos hmin, hmin]; decide
            · rw [if_neg hmin]
              exact wrapInt_of_inRange .i64 (-s.val) (by
                change -9223372036854775808 ≤ -s.val ∧ -s.val ≤ 9223372036854775807; omega)
          have hstNe : (JuliaLean.base.int.neg_int s).val ≠ 0 := by
            rw [hnegVal]; by_cases hmin : s.val = -9223372036854775808 <;> simp [hmin] <;> omega
          have hstAbs : (JuliaLean.base.int.neg_int s).val.natAbs = S := by
            rw [hnegVal]; by_cases hmin : s.val = -9223372036854775808 <;> simp [hmin, S] <;> omega
          have haddLast : b + JInt.wrap .i64 ((D % S : Nat) : Int) = last := by
            apply Subtype.ext
            change wrapInt .i64 (b.val + (JInt.wrap .i64 ((D % S : Nat) : Int)).val) = last.val
            have hrv : (JInt.wrap .i64 ((D % S : Nat) : Int)).val = ((D % S : Nat) : Int) :=
              wrapInt_of_inRange .i64 _ (by change -9223372036854775808 ≤ _ ∧ _ ≤ 9223372036854775807; omega)
            rw [hrv]
            have hlastV : last.val = b.val + ((D % S : Nat) : Int) := by
              simp [last, lastInt, show ¬ (a.val < b.val) by omega]
            rw [hlastV]
            exact wrapInt_of_inRange .i64 _ (by
              simpa [last, lastInt, show ¬ (a.val < b.val) by omega] using hlastFits)
          by_cases hneg : (JuliaLean.base.int.sub_int a b).val < 0
          · have hlt0 : JuliaLean.base.int.ltSame (JuliaLean.base.int.sub_int a b) (int 0) = true := by
              rw [JuliaLean.Proofs.base.int.ltSame_eq]; exact decide_eq_true hneg
            simp only [hlt0, ↓reduceIte]
            have ho := hrem_over (JuliaLean.base.int.sub_int a b) (JuliaLean.base.int.neg_int s) hneg
              (by rw [hd.2 hneg, hD]) hstNe hstAbs
            erw [ho]
            simp only [bind, Except.bind, pure, Except.pure, haddLast]
          · have hlt0 : JuliaLean.base.int.ltSame (JuliaLean.base.int.sub_int a b) (int 0) = false := by
              rw [JuliaLean.Proofs.base.int.ltSame_eq]; exact decide_eq_false hneg
            simp only [hlt0, Bool.false_eq_true, ↓reduceIte]
            have hp := hrem_pos (JuliaLean.base.int.sub_int a b) (JuliaLean.base.int.neg_int s) (by omega)
              (by rw [(hd.1 (by omega)).1, hD]) hstNe hstAbs
            rw [hp]
            simp only [bind, Except.bind, pure, Except.pure, haddLast]
      -- Now verify RangeConstructible and NormalizedProgression for `last`
      have hdivmod : D = S * (D / S) + D % S := (Nat.div_add_mod D S).symm
      have hlast_affine : last.val = a.val + ((D / S : Nat) : Int) * s.val := by
        rcases hdir with ⟨hsPos, habLt⟩ | ⟨hsNeg, hbaLt⟩
        · have hD : (D : Int) = b.val - a.val := by omega
          have hS : (S : Int) = s.val := by omega
          have hlastV : last.val = b.val - ((D % S : Nat) : Int) := by simp [last, lastInt, habLt]
          have hdm : (D : Int) = (S : Int) * ((D / S : Nat) : Int) + ((D % S : Nat) : Int) := by
            have := congrArg (fun n : Nat => (n : Int)) hdivmod
            simpa [Int.natCast_add, Int.natCast_mul] using this
          have hprod : (S : Int) * ((D / S : Nat) : Int) = ((D / S : Nat) : Int) * s.val := by
            rw [hS, Int.mul_comm]
          rw [hD, hprod] at hdm
          rw [hlastV]
          omega
        · have hD : (D : Int) = a.val - b.val := by omega
          have hS : (S : Int) = -s.val := by omega
          have hlastV : last.val = b.val + ((D % S : Nat) : Int) := by
            simp [last, lastInt, show ¬ (a.val < b.val) by omega]
          have hdm : (D : Int) = (S : Int) * ((D / S : Nat) : Int) + ((D % S : Nat) : Int) := by
            have := congrArg (fun n : Nat => (n : Int)) hdivmod
            simpa [Int.natCast_add, Int.natCast_mul] using this
          have hprod : (S : Int) * ((D / S : Nat) : Int) = -(((D / S : Nat) : Int) * s.val) := by
            rw [hS, Int.neg_mul, Int.mul_comm]
          rw [hD, hprod] at hdm
          rw [hlastV]
          omega
      have hemp : rangeIsEmpty (.stepped ⟨a, s, last⟩) = false := by
        unfold rangeIsEmpty JuliaLean.base.range.isempty_StepRange
        change (!JuliaLean.base.int.eqSame a last &&
          (JuliaLean.base.int.ltSame (int 0) s != JuliaLean.base.int.ltSame a last)) = false
        rw [JuliaLean.Proofs.base.int.eqSame_eq, JuliaLean.Proofs.base.int.ltSame_eq,
          JuliaLean.Proofs.base.int.ltSame_eq]
        change (!decide (a.val = last.val) && (decide (0 < s.val) != decide (a.val < last.val))) = false
        by_cases h0 : a.val = last.val
        · rw [decide_eq_true h0]; rfl
        · rw [decide_eq_false h0]
          rcases hdir with ⟨hsPos, habLt⟩ | ⟨hsNeg, hbaLt⟩
          · have hlt : a.val < last.val := by
              have hq : 0 ≤ ((D / S : Nat) : Int) * s.val := Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
              omega
            rw [decide_eq_true hsPos, decide_eq_true hlt]; rfl
          · have hlt : ¬ (a.val < last.val) := by
              have hq : ((D / S : Nat) : Int) * s.val ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (by omega)
              omega
            rw [decide_eq_false (by omega), decide_eq_false hlt]; rfl
      have hdivEq : (last.val - a.val) / s.val = ((D / S : Nat) : Int) := by
        have hsub : last.val - a.val = ((D / S : Nat) : Int) * s.val := by omega
        rw [hsub, Int.mul_ediv_cancel _ hs]
      have hmodEq : (last.val - a.val) % s.val = 0 := by
        have hsub : last.val - a.val = ((D / S : Nat) : Int) * s.val := by omega
        rw [hsub, Int.mul_emod_left]
      refine ⟨last, hlast_eq, ⟨hs, by rw [hemp]; exact hmodEq⟩, ?_⟩
      unfold NormalizedProgression ProgressionCount rangeCardinality
      have hcond : (0 < s.val ∧ a.val ≤ b.val) ∨ (s.val < 0 ∧ b.val ≤ a.val) := by
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, by omega⟩
        · exact Or.inr ⟨h1, by omega⟩
      refine ⟨rfl, rfl, ?_, ?_⟩
      · simp only [hcond, ↓reduceIte, hemp, Bool.false_eq_true, rangeFirst, rangeLast, rangeStep,
          JuliaLean.base.range.step_StepRange, hdivEq, Int.toNat_natCast]
        rfl
      · rw [if_pos hcond, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel]
        exact hlast_affine
    · -- Empty, a ≠ b, wrong direction
      have hguard : (JuliaLean.base.int.ltSame (int 0) s != JuliaLean.base.int.ltSame a b) = true := by
        rw [JuliaLean.Proofs.base.int.ltSame_eq, JuliaLean.Proofs.base.int.ltSame_eq]
        change (decide (0 < s.val) != decide (a.val < b.val)) = true
        by_cases hsp : 0 < s.val
        · have hab : ¬ (a.val < b.val) := fun h => hdir (Or.inl ⟨hsp, h⟩)
          rw [decide_eq_true hsp, decide_eq_false hab]; rfl
        · have hab : a.val < b.val := by
            by_cases hlt : a.val < b.val
            · exact hlt
            · exact False.elim (hdir (Or.inr ⟨by omega, by omega⟩))
          rw [decide_eq_false hsp, decide_eq_true hab]; rfl
      let lastInt : Int := a.val - (if 0 < s.val then 1 else -1)
      have hlastFits : IntTy.i64.min ≤ lastInt ∧ lastInt ≤ IntTy.i64.max := by
        change -9223372036854775808 ≤ lastInt ∧ lastInt ≤ 9223372036854775807
        by_cases hsp : 0 < s.val
        · have hba : b.val < a.val := by omega
          simp only [lastInt, if_pos hsp]; omega
        · have hab : a.val < b.val := by omega
          simp only [lastInt, if_neg hsp]; omega
      let last : I64 := ⟨lastInt, hlastFits⟩
      have hempty_run : emptyStepStop a s b = .ok last := by
        change Except.ok (if JuliaLean.base.int.ltSame (int 0) s then
            JuliaLean.base.int.sub_int a (int 1)
          else JuliaLean.base.int.add_int a (int 1)) = _
        rw [JuliaLean.Proofs.base.int.ltSame_eq]
        change Except.ok (if decide (0 < s.val) then _ else _) = _
        congr 1
        apply Subtype.ext
        by_cases hsp : 0 < s.val
        · rw [decide_eq_true hsp]
          simp only [↓reduceIte]
          rw [JuliaLean.Proofs.base.int.sub_int_val]
          have h1 : (int 1).val = 1 := by decide
          rw [h1]
          have hlv : last.val = a.val - 1 := by simp [last, lastInt, hsp]
          rw [hlv]
          exact wrapInt_of_inRange .i64 _ (by simpa [last, lastInt, hsp] using hlastFits)
        · rw [decide_eq_false hsp]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [JuliaLean.Proofs.base.int.add_int_val]
          have h1 : (int 1).val = 1 := by decide
          rw [h1]
          have hlv : last.val = a.val + 1 := by simp [last, lastInt, hsp]
          rw [hlv]
          exact wrapInt_of_inRange .i64 _ (by simpa [last, lastInt, hsp] using hlastFits)
      have hlast_eq : stepStop a s b = .ok last := by
        unfold stepStop JuliaLean.base.range.steprange_last
        dsimp only [JuliaLean.base.range.JType.isAbstractFloat,
          JuliaLean.base.range.JType.isInteger, JuliaLean.base.range.JType.isSigned,
          JuliaLean.base.range.JIsinteger.isinteger, JuliaLean.base.range.JZero.zero,
          JuliaLean.base.range.JEq.eq, JuliaLean.base.range.JLt.lt,
          JuliaLean.base.range.JSteprangeLastEmpty.steprangeLastEmpty,
          JuliaLean.base.range.JConvert.convert]
        simp only [Bool.false_or, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          hz, hba_ne, hguard, hempty_run]
        rfl
      have hemp : rangeIsEmpty (.stepped ⟨a, s, last⟩) = true := by
        unfold rangeIsEmpty JuliaLean.base.range.isempty_StepRange
        change (!JuliaLean.base.int.eqSame a last &&
          (JuliaLean.base.int.ltSame (int 0) s != JuliaLean.base.int.ltSame a last)) = true
        rw [JuliaLean.Proofs.base.int.eqSame_eq, JuliaLean.Proofs.base.int.ltSame_eq,
          JuliaLean.Proofs.base.int.ltSame_eq]
        change (!decide (a.val = last.val) && (decide (0 < s.val) != decide (a.val < last.val))) = true
        by_cases hsp : 0 < s.val
        · have hlv : last.val = a.val - 1 := by simp [last, lastInt, hsp]
          rw [hlv, decide_eq_false (by omega), decide_eq_true hsp, decide_eq_false (by omega)]; rfl
        · have hlv : last.val = a.val + 1 := by simp [last, lastInt, hsp]
          rw [hlv, decide_eq_false (by omega), decide_eq_false hsp, decide_eq_true (by omega)]; rfl
      refine ⟨last, hlast_eq, ⟨hs, by rw [hemp]; rfl⟩, ?_⟩
      unfold NormalizedProgression ProgressionCount rangeCardinality
      have hcond : ¬ ((0 < s.val ∧ a.val ≤ b.val) ∨ (s.val < 0 ∧ b.val ≤ a.val)) := by omega
      refine ⟨rfl, rfl, ?_, ?_⟩
      · rw [if_neg hcond, hemp]; rfl
      · rw [if_neg hcond, if_pos rfl]; rfl

theorem makeStep_spec (a s b : I64) (hs : s.val ≠ 0) :
    ∃ raw : JuliaLean.base.range.StepRange I64 I64,
      makeStep a s b = .ok raw ∧
      raw.start = a ∧ raw.step = s ∧
      RangeConstructible (.stepped raw) ∧
      NormalizedProgression a.val s.val b.val (.stepped raw) := by
  obtain ⟨last, hlast, hrc, hnorm⟩ := stepStop_nonzero_spec a s b hs
  refine ⟨⟨a, s, last⟩, ?_, rfl, rfl, hrc, hnorm⟩
  unfold makeStep JuliaLean.base.range.StepRange_TS_new
  change (do
    let st ← Except.ok a
    let sp ← Except.ok s
    let en ← Except.ok b
    let l ← stepStop st sp en
    pure (JuliaLean.base.range.StepRange.mk st sp l)) = _
  simp only [bind, Except.bind, pure, Except.pure, hlast]

private theorem makeStep_zero (a s b : I64) (hs : s.val = 0) :
    makeStep a s b = .error (.jl (.argumentError "step cannot be zero")) := by
  unfold makeStep JuliaLean.base.range.StepRange_TS_new
  change (do
    let st ← Except.ok a
    let sp ← Except.ok s
    let en ← Except.ok b
    let l ← stepStop st sp en
    pure (JuliaLean.base.range.StepRange.mk st sp l)) = _
  simp only [bind, Except.bind, stepStop_zero a s b hs]

private theorem mapM_rangeStepped_zero :
    ∀ (triples : List (I64 × I64 × I64)),
      (∃ t ∈ triples, t.2.1.val = 0) →
      (triples.mapM fun (a, s, b) => rangeStepped a s b) =
        .error (.jl (.argumentError "step cannot be zero"))
  | [], ⟨_, h, _⟩ => by cases h
  | (a, s, b) :: rest, ⟨t, ht, ht0⟩ => by
      simp only [List.mapM_cons]
      by_cases hs : s.val = 0
      · have hfail : rangeStepped a s b = .error (.jl (.argumentError "step cannot be zero")) := by
          unfold rangeStepped
          rw [makeStep_zero a s b hs]
          rfl
        rw [hfail]; rfl
      · obtain ⟨raw, hmake, _, _, _, _⟩ := makeStep_spec a s b hs
        have hok : rangeStepped a s b = .ok (.stepped raw) := by
          unfold rangeStepped; rw [hmake]; rfl
        rw [hok]
        rcases List.mem_cons.mp ht with rfl | hmem
        · exact False.elim (hs ht0)
        · rw [mapM_rangeStepped_zero rest ⟨t, hmem, ht0⟩]
          rfl

private theorem mapM_rangeStepped_nonzero :
    ∀ (triples : List (I64 × I64 × I64)),
      (∀ t ∈ triples, t.2.1.val ≠ 0) →
      ∃ out : Region64,
        (triples.mapM fun (a, s, b) => rangeStepped a s b) = .ok out ∧
        out.length = triples.length ∧
        (∀ r ∈ out, RangeConstructible r) ∧
        (∀ (k : Nat) (a s b : I64), triples[k]? = some (a, s, b) →
          ∃ raw : JuliaLean.base.range.StepRange I64 I64,
            out[k]? = some (.stepped raw) ∧
            raw.start = a ∧ raw.step = s ∧
            NormalizedProgression a.val s.val b.val (.stepped raw))
  | [], _ => ⟨[], rfl, rfl, by simp, fun _ _ _ _ h => by cases h⟩
  | (a, s, b) :: rest, hnz => by
      have hs : s.val ≠ 0 := hnz (a, s, b) List.mem_cons_self
      obtain ⟨raw, hmake, hstart, hstep, hrc, hnorm⟩ := makeStep_spec a s b hs
      obtain ⟨out, hout, hlen, hrcRest, hgetRest⟩ :=
        mapM_rangeStepped_nonzero rest (fun t ht => hnz t (List.mem_cons_of_mem _ ht))
      have hok : rangeStepped a s b = .ok (.stepped raw) := by
        unfold rangeStepped; rw [hmake]; rfl
      refine ⟨.stepped raw :: out, ?_, by simp [hlen], ?_, ?_⟩
      · simp only [List.mapM_cons, hok, hout, bind, Except.bind, pure, Except.pure]
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hmem
        · exact hrc
        · exact hrcRest r hmem
      · intro k a' s' b' hget
        cases k with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
            rcases hget with ⟨rfl, rfl, rfl⟩
            exact ⟨raw, rfl, hstart, hstep, hnorm⟩
        | succ k =>
            exact hgetRest k a' s' b' hget

theorem steppedColonRegionCorrect_proven : SteppedColonRegionCorrect := by
  intro lo strides hi hfits hlen1 hlen2
  have htripLen : (lo.zip (strides.zip hi)).length = lo.length := by
    simp only [List.length_zip]; omega
  by_cases hany : strides.any (fun s => s.val == 0) = true
  · rw [if_pos hany]
    obtain ⟨s, hsMem, hs0⟩ := List.any_eq_true.mp hany
    have hsVal0 : s.val = 0 := of_decide_eq_true (by simpa [BEq.beq] using hs0)
    obtain ⟨k, hk, hsk⟩ := List.mem_iff_getElem.mp hsMem
    have hklo : k < lo.length := by omega
    have hkhi : k < hi.length := by omega
    have hmemTrip : (lo[k], strides[k], hi[k]) ∈ lo.zip (strides.zip hi) := by
      have hget : (lo.zip (strides.zip hi))[k]? = some (lo[k], strides[k], hi[k]) :=
        getElem?_zip_of_some (List.getElem?_eq_getElem hklo)
          (getElem?_zip_of_some (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hkhi))
      exact List.mem_of_getElem? hget
    refine ⟨"step cannot be zero", ?_⟩
    unfold steppedColonRegion
    rw [mapM_rangeStepped_zero _ ⟨_, hmemTrip, by rw [hsk]; exact hsVal0⟩]
    rfl
  · rw [if_neg hany]
    have hnz : ∀ t ∈ lo.zip (strides.zip hi), t.2.1.val ≠ 0 := by
      rintro ⟨a', s', b'⟩ ht h0
      have hmemS : s' ∈ strides := (mem_zip_fst_snd (mem_zip_fst_snd ht).2).1
      apply hany
      apply List.any_eq_true.mpr
      exact ⟨s', hmemS, by simp [show s'.val = 0 from h0]⟩
    obtain ⟨out, hout, houtLen, hrcOut, hgetOut⟩ :=
      mapM_rangeStepped_nonzero (lo.zip (strides.zip hi)) hnz
    unfold steppedColonRegion
    rw [hout]
    simp only [bind, Except.bind, regionFromRanges, List.map_id]
    have hlenFinal : out.length = lo.length := by rw [houtLen, htripLen]
    refine ⟨⟨(by unfold TupleFits; rw [hlenFinal]; exact hfits), hrcOut⟩, hlenFinal, ?_⟩
    intro k a s b ha hs hb
    have htrip : (lo.zip (strides.zip hi))[k]? = some (a, s, b) :=
      getElem?_zip_of_some ha (getElem?_zip_of_some hs hb)
    obtain ⟨raw, hget, hstart, hstep, hnorm⟩ := hgetOut k a s b htrip
    refine ⟨raw, hget, hnorm, ?_, ?_, ?_⟩
    · unfold regionFirst
      rw [List.getElem?_map, hget, Option.map_some]
      simp [rangeFirst, hstart]
    · unfold regionLast
      rw [List.getElem?_map, hget, Option.map_some]
      rfl
    · unfold regionStep
      rw [List.getElem?_map, hget, Option.map_some]
      simp [rangeStep, JuliaLean.base.range.step_StepRange, hstep]

end ColonRegions

end JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic3
