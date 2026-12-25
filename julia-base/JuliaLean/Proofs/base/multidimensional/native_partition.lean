import JuliaLean.Proofs.base.multidimensional.atomic_protocol
import JuliaLean.Proofs.base.multidimensional.mixed_index_protocol

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean JuliaLean.base.multidimensional JuliaLean.Registry
section


namespace Models1Group6.Topic9

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.Proofs.base.multidimensional.Models1Group6.MixedIndices

private theorem mc_aux_axes
    {m : Type → Type} [Monad m] [MonadExceptOf Error m]
    {ARef BigRef Ptr Custom V Axis : Type}
    (runtime : MixedIndexRuntime m ARef BigRef Ptr Custom V)
    (array : MixedArray ARef) (indices : List (MixedIndex BigRef Custom))
    (left right : List Axis) :
    toIndicesMixedAux runtime array left indices =
      toIndicesMixedAux runtime array right indices := by
  induction indices generalizing left right with
  | nil => simp only [toIndicesMixedAux, JuliaLean.base.indices.to_indices_A_inds_Tuple0]
  | cons head tail ih =>
      cases head with
      | integer input =>
          simp only [toIndicesMixedAux]
          rw [ih left.tail right.tail]
      | cartesian coordinates =>
          simp only [toIndicesMixedAux]
          rw [ih]

private theorem mc_aux_flat
    {m : Type → Type} [Monad m] [LawfulMonad m] [MonadExceptOf Error m]
    {ARef BigRef Ptr Custom V Axis : Type}
    (runtime : MixedIndexRuntime m ARef BigRef Ptr Custom V)
    (array : MixedArray ARef) (indices : List (MixedIndex BigRef Custom))
    (axes : List Axis) :
    toIndicesMixedAux runtime array axes indices =
      (ExpandedInputs indices).mapM (toIndexMixedClosed runtime array) := by
  induction indices generalizing axes with
  | nil =>
      simp only [toIndicesMixedAux, JuliaLean.base.indices.to_indices_A_inds_Tuple0,
        ExpandedInputs, List.flatMap_nil, List.mapM_nil]
  | cons head tail ih =>
      cases head with
      | integer input =>
          simp only [toIndicesMixedAux, ExpandedInputs, List.flatMap_cons,
            List.singleton_append, List.mapM_cons, ih]
      | cartesian coordinates =>
          simp only [toIndicesMixedAux, ExpandedInputs, List.flatMap_cons,
            List.mapM_append, List.mapM_map, ih, Function.comp_def]

private theorem mc_observe_pure {State Value : Type} (value : Value) (initial : State) :
    observe (pure value : Effects State Value) initial = (.ok value, initial) := rfl

private theorem mc_observe_bind {State A B : Type}
    (first : Effects State A) (next : A → Effects State B) (initial : State) :
    observe (first >>= next) initial =
      match observe first initial with
      | (.error error, final) => (.error error, final)
      | (.ok value, middle) => observe (next value) middle := by
  cases h : ExceptT.run first initial with
  | mk result final =>
      simp only [ExceptT.run] at h
      cases result <;>
        simp only [observe, ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind,
          ExceptT.bindCont, StateT.bind, Pure.pure, StateT.pure, h]

private theorem mc_mapM_length {State A B : Type} (f : A → Effects State B)
    (inputs : List A) (initial final : State) (output : List B)
    (h : observe (inputs.mapM f) initial = (.ok output, final)) :
    output.length = inputs.length := by
  induction inputs generalizing initial final output with
  | nil =>
      have hp : ((Except.ok ([] : List B) : Except Error (List B)), initial) =
        (Except.ok output, final) := h
      cases hp
      rfl
  | cons input inputs ih =>
      rw [List.mapM_cons, mc_observe_bind] at h
      cases hfirst : observe (f input) initial with
      | mk result middle =>
          cases result with
          | error error => simp only [hfirst] at h; cases h
          | ok value =>
              simp only [hfirst, mc_observe_bind] at h
              cases hrest : observe (inputs.mapM f) middle with
              | mk result last =>
                  cases result with
                  | error error => simp only [hrest] at h; cases h
                  | ok rest =>
                      simp only [hrest, mc_observe_pure, Prod.mk.injEq, Except.ok.injEq] at h
                      rw [← h.1, List.length_cons, List.length_cons]
                      exact congrArg Nat.succ (ih middle last rest hrest)

private theorem mc_expanded_length {BigRef Custom : Type}
    (indices : List (MixedIndex BigRef Custom)) :
    (ExpandedInputs indices).length = (indices.map Arity).sum := by
  induction indices with
  | nil => rfl
  | cons head tail ih =>
      cases head with
      | integer input =>
          simp only [ExpandedInputs, List.flatMap_cons, List.singleton_append,
            List.length_cons, List.map_cons, Arity, List.sum_cons, ← ih]
          omega
      | cartesian coordinates =>
          simp only [ExpandedInputs, List.flatMap_cons, List.length_append,
            List.length_map, List.map_cons, Arity, List.sum_cons, ← ih]

private theorem mc_closed_length
    {State ARef BigRef Ptr Custom Value : Type}
    (runtime : MixedIndexRuntime (Effects State) ARef BigRef Ptr Custom Value)
    (array : MixedArray ARef) (indices : List (MixedIndex BigRef Custom))
    (initial final : State) (output : List Value)
    (h : observe (toIndicesMixedClosed runtime array indices) initial = (.ok output, final)) :
    output.length = (indices.map Arity).sum := by
  rw [toIndicesMixedClosed, mc_aux_flat] at h
  exact (mc_mapM_length _ _ _ _ _ h).trans (mc_expanded_length indices)

private theorem mc_machine_inputs {BigRef Custom : Type} (values : CI) :
    mixedOnlyMachineInts
      (values.map (fun value : I64 => (MixedIndex.integer (MixedInteger.bits .i64 value) :
        MixedIndex BigRef Custom))) = some values := by
  induction values with
  | nil => rfl
  | cons value values ih =>
      simp only [List.map_cons, mixedOnlyMachineInts, ih, Option.map_some]

private theorem mc_machine_arity {BigRef Custom : Type}
    (indices : List (MixedIndex BigRef Custom)) (values : CI)
    (h : mixedOnlyMachineInts indices = some values) :
    values.length = (indices.map Arity).sum := by
  induction indices generalizing values with
  | nil =>
      have hv : ([] : CI) = values := Option.some.inj h
      rw [← hv]
      rfl
  | cons head tail ih =>
      cases head with
      | cartesian coordinates => cases h
      | integer input =>
          cases input with
          | bool value => cases h
          | big reference => cases h
          | custom value => cases h
          | bits type value =>
              cases type with
              | i64 =>
                  simp only [mixedOnlyMachineInts] at h
                  cases ht : mixedOnlyMachineInts tail with
                  | none => simp only [ht, Option.map_none] at h; cases h
                  | some rest =>
                      simp only [ht, Option.map_some, Option.some.injEq] at h
                      rw [← h]
                      simp only [List.length_cons, List.map_cons, Arity, List.sum_cons]
                      have hr := ih rest ht
                      omega
              | i8 | i16 | i32 | i128 | u8 | u16 | u32 | u64 | u128 => cases h

private theorem mc_machine_none_append {BigRef Custom : Type}
    (earlier suffix : List (MixedIndex BigRef Custom))
    (h : mixedOnlyMachineInts earlier = none) :
    mixedOnlyMachineInts (earlier ++ suffix) = none := by
  induction earlier with
  | nil => cases h
  | cons head tail ih =>
      cases head with
      | cartesian coordinates => rfl
      | integer input =>
          cases input with
          | bool value => rfl
          | big reference => rfl
          | custom value => rfl
          | bits type value =>
              cases type <;> try rfl
              simp only [mixedOnlyMachineInts] at h
              cases ht : mixedOnlyMachineInts tail with
              | some rest => simp only [ht, Option.map_some] at h; cases h
              | none =>
                  simp only [List.cons_append, mixedOnlyMachineInts, ih ht, Option.map_none]

private theorem mc_closed_failure
    {State ARef BigRef Ptr Custom Value : Type}
    (runtime : MixedIndexRuntime (Effects State) ARef BigRef Ptr Custom Value)
    (array : MixedArray ARef) (earlier suffix : List (MixedIndex BigRef Custom))
    (initial final : State) (error : Error)
    (h : observe (toIndicesMixedClosed runtime array earlier) initial = (.error error, final)) :
    observe (toIndicesMixedClosed runtime array (earlier ++ suffix)) initial =
      (.error error, final) := by
  simp only [toIndicesMixedClosed, mc_aux_flat] at h ⊢
  rw [show ExpandedInputs (earlier ++ suffix) =
    ExpandedInputs earlier ++ ExpandedInputs suffix by
      simp only [ExpandedInputs, List.flatMap_append],
    List.mapM_append, mc_observe_bind, h]

theorem Models1G6MixedIndicesArity_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.MixedIndices.SuccessArity := by
  intro State ARef BigRef Ptr Custom Value runtime array indices initial final output h
  rcases h with h | h
  · exact mc_closed_length runtime array indices initial final output h
  · cases indices with
    | nil =>
        have hp : ((Except.ok ([] : List Value) : Except Error (List Value)), initial) =
          (Except.ok output, final) := h
        cases hp
        rfl
    | cons head tail =>
        simp only [toIndicesMixedDispatch] at h
        cases hm : mixedOnlyMachineInts (head :: tail) with
        | none =>
            rw [hm] at h
            exact mc_closed_length runtime array (head :: tail) initial final output h
        | some values =>
            simp only [hm, JuliaLean.base.indices.to_indices_A_Ints, mc_observe_pure,
              Prod.mk.injEq, Except.ok.injEq] at h
            rw [← h.1, List.length_map]
            exact mc_machine_arity (head :: tail) values hm

theorem Models1G6MixedIndicesFailurePrefix_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.MixedIndices.FailurePrefix := by
  intro State ARef BigRef Ptr Custom Value runtime array earlier suffix initial final error
  constructor
  · exact mc_closed_failure runtime array earlier suffix initial final error
  · intro h
    cases earlier with
    | nil =>
        have hp : ((Except.ok ([] : List Value) : Except Error (List Value)), initial) =
          (Except.error error, final) := h
        cases hp
    | cons head tail =>
        simp only [toIndicesMixedDispatch] at h
        cases hm : mixedOnlyMachineInts (head :: tail) with
        | some values =>
            simp only [hm, mc_observe_pure] at h
            cases h
        | none =>
            rw [hm] at h
            have ha : mixedOnlyMachineInts (head :: (tail ++ suffix)) = none :=
              mc_machine_none_append (head :: tail) suffix hm
            simp only [List.cons_append, toIndicesMixedDispatch, ha]
            exact mc_closed_failure runtime array (head :: tail) suffix initial final error h

theorem Models1G6MixedIndicesIntBypass_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.MixedIndices.MachineIntBypass := by
  intro State ARef BigRef Ptr Custom Value runtime array values initial
  cases values with
  | nil => rfl
  | cons value values =>
      simp only [List.map_cons, toIndicesMixedDispatch, mixedOnlyMachineInts,
        mc_machine_inputs, Option.map_some, JuliaLean.base.indices.to_indices_A_Ints]
      rfl

theorem Models1G6MixedIndicesAxes_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.MixedIndices.AxesIrrelevance := by
  intro State ARef BigRef Ptr Custom Value Axis runtime array indices left right initial
  rw [mc_aux_axes runtime array indices left right]

end Models1Group6.Topic9


namespace Models1Group6.Topic9
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.Proofs.base.multidimensional.Models1Group6

private theorem mc_reference_empty :
    PartitionCarryReference [] [] = Except.ok [] := rfl

private theorem mc_reference_single (state : I64)
    (range : JuliaLean.base.multidimensional.Models1Group6.PartitionRangeFields) :
    PartitionCarryReference [state] [range] =
      Except.ok [JInt.wrap .i64 (state.val + range.step.val)] := by
  simp only [PartitionCarryReference, List.isEmpty_cons, Bool.false_and,
    Bool.false_eq_true, ite_false, List.length_cons, List.length_nil,
    beq_self_eq_true, ite_true, Nat.sub_self, Nat.min_zero,
    Bool.true_eq_false, false_and, List.zip_cons_cons, List.zip_nil_left,
    List.getElem?_cons_zero, List.take_zero, List.map_nil, List.nil_append,
    Nat.zero_add, List.drop_succ_cons, List.drop_zero, List.append_nil]

private theorem mc_reference_no_carry (state state' : I64) (states : CI)
    (range range' : JuliaLean.base.multidimensional.Models1Group6.PartitionRangeFields)
    (ranges : List JuliaLean.base.multidimensional.Models1Group6.PartitionRangeFields)
    (h : (state == range.stop) = false) :
    PartitionCarryReference (state :: state' :: states) (range :: range' :: ranges) =
      Except.ok (JInt.wrap .i64 (state.val + range.step.val) :: state' :: states) := by
  have hl : ¬ min (state' :: states).length (range' :: ranges).length + 1 ≤ 1 := by
    simp only [List.length_cons]
    omega
  simp only [PartitionCarryReference, List.isEmpty_cons, Bool.false_and,
    Bool.false_eq_true, ite_false, List.zip_cons_cons, List.takeWhile_cons, h,
    List.length_nil, Nat.min_zero, Nat.zero_min, ite_self, Nat.zero_add]
  have hd : ¬ min (state :: state' :: states).length
      (range :: range' :: ranges).length ≤ 1 := by
    simp only [List.length_cons]
    omega
  rw [if_neg (by intro hh; exact hd hh.2)]
  rfl

private theorem mc_reference_rank_error (state : CI)
    (ranges : List JuliaLean.base.multidimensional.Models1Group6.PartitionRangeFields)
    (hne : state.length ≠ ranges.length)
    (hshort : min state.length ranges.length ≤ 1) :
    PartitionCarryReference state ranges = Except.error (Error.methodError "__inc") := by
  have hb : (state.length == ranges.length) = false := beq_eq_false_iff_ne.mpr hne
  have hn : (state.isEmpty && ranges.isEmpty) = false := by
    cases state with
    | nil =>
        cases ranges with
        | nil => exact False.elim (hne rfl)
        | cons range ranges => rfl
    | cons coordinate state => rfl
  simp only [PartitionCarryReference, hn, Bool.false_eq_true, ite_false, hb]
  rw [if_pos ⟨True.intro, by omega⟩]

private theorem mc_reference_carry (state : I64) (states : CI)
    (range : JuliaLean.base.multidimensional.Models1Group6.PartitionRangeFields)
    (ranges : List JuliaLean.base.multidimensional.Models1Group6.PartitionRangeFields)
    (hs : states ≠ []) (hr : ranges ≠ [])
    (h : (state == range.stop) = true) :
    PartitionCarryReference (state :: states) (range :: ranges) =
      (PartitionCarryReference states ranges).map (fun tail => range.first :: tail) := by
  have hse : states.isEmpty = false := List.isEmpty_eq_false_iff.mpr hs
  have hn : 0 < states.length := by
    cases states with
    | nil => exact False.elim (hs rfl)
    | cons head tail => exact Nat.succ_pos _
  let k := ((states.zip ranges).takeWhile (fun pair => pair.1 == pair.2.stop)).length
  let p := if states.length == ranges.length then min k (states.length - 1) else k
  have hsame : (states.length + 1 == ranges.length + 1) =
      (states.length == ranges.length) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, Nat.add_right_cancel_iff]
  have hmin : min (states.length + 1) (ranges.length + 1) =
      min states.length ranges.length + 1 := by omega
  have hp : (if states.length == ranges.length then min (k + 1) states.length else k + 1) =
      p + 1 := by
    dsimp only [p]
    split <;> omega
  dsimp only [k, p] at hp
  simp only [PartitionCarryReference, List.isEmpty_cons, hse, Bool.false_and,
    Bool.false_eq_true, ite_false, List.zip_cons_cons, List.takeWhile_cons,
    h, ite_true, List.length_cons, hsame,
    Nat.add_sub_cancel, hmin, hp, Nat.add_le_add_iff_right]
  change (if (states.length == ranges.length) = false ∧
      min states.length ranges.length ≤ p + 1 then
      Except.error (Error.methodError "__inc")
    else match ((state, range) :: states.zip ranges)[p + 1]? with
      | none => Except.error (Error.methodError "__inc")
      | some (coordinate, field) => .ok
          (((range :: ranges).take (p + 1)).map (·.first) ++
            [JInt.wrap .i64 (coordinate.val + field.step.val)] ++
            (state :: states).drop (p + 1 + 1))) =
    (if (states.length == ranges.length) = false ∧
      min states.length ranges.length ≤ p + 1 then
      Except.error (Error.methodError "__inc")
    else match (states.zip ranges)[p]? with
      | none => Except.error (Error.methodError "__inc")
      | some (coordinate, field) => .ok
          ((ranges.take p).map (·.first) ++
            [JInt.wrap .i64 (coordinate.val + field.step.val)] ++
            states.drop (p + 1))).map (fun tail => range.first :: tail)
  by_cases hg : (states.length == ranges.length) = false ∧
      min states.length ranges.length ≤ p + 1
  · rw [if_pos hg, if_pos hg]
    rfl
  · rw [if_neg hg, if_neg hg, List.getElem?_cons_succ]
    cases he : (states.zip ranges)[p]? with
    | none => rfl
    | some pair =>
        cases pair with
        | mk coordinate field =>
            simp only [List.take_succ_cons, List.map_cons, List.cons_append,
              List.drop_succ_cons]
            rfl

private theorem mc_model_carry (state state' : I64) (states : CI)
    (range range' : JuliaLean.base.multidimensional.Models1Group6.PartitionRangeFields)
    (ranges : List JuliaLean.base.multidimensional.Models1Group6.PartitionRangeFields)
    (h : state = range.stop) :
    partitionInc (state :: state' :: states) (range :: range' :: ranges) =
      (partitionInc (state' :: states) (range' :: ranges)).map
        (fun tail => range.first :: tail) := by
  unfold partitionInc
  rw [partitionIncrement]
  simp only [bne_eq_false_iff_eq.mpr h, Bool.false_eq_true, ite_false]
  cases hr : partitionIncrement (state' :: states) (range' :: ranges) with
  | error error => rfl
  | ok pair => cases pair; rfl

private theorem mc_partition_reference (state : CI)
    (ranges : List JuliaLean.base.multidimensional.Models1Group6.PartitionRangeFields) :
    partitionInc state ranges = PartitionCarryReference state ranges := by
  induction state generalizing ranges with
  | nil =>
      cases ranges with
      | nil =>
          rw [partitionInc, partitionIncrement, mc_reference_empty]
          rfl
      | cons range ranges =>
          rw [mc_reference_rank_error [] (range :: ranges)
            (by simp only [List.length_nil, List.length_cons]; omega)
            (by simp only [List.length_nil, Nat.zero_min]; omega)]
          rw [partitionInc, partitionIncrement] <;>
            first | rfl | (intros; simp_all only [List.cons.injEq,
              List.cons_ne_nil, reduceCtorEq, and_false, false_and])
  | cons state states ih =>
      cases states with
      | nil =>
          cases ranges with
          | nil =>
              rw [mc_reference_rank_error [state] []
                (by simp only [List.length_cons, List.length_nil]; omega)
                (by simp only [List.length_nil, Nat.min_zero]; omega)]
              rw [partitionInc, partitionIncrement] <;>
                first | rfl | (intros; simp_all only [List.cons.injEq,
                  List.cons_ne_nil, reduceCtorEq, and_false, false_and])
          | cons range ranges =>
              cases ranges with
              | nil =>
                  rw [mc_reference_single, partitionInc, partitionIncrement]
                  change Except.ok [JuliaLean.base.int.addWrap state range.step] =
                    Except.ok [JInt.wrap .i64 (state.val + range.step.val)]
                  have ha : JuliaLean.base.int.addWrap state range.step =
                      JInt.wrap .i64 (state.val + range.step.val) :=
                    Subtype.ext (JuliaLean.Proofs.base.int.add_int_val state range.step)
                  rw [ha]
              | cons range' ranges =>
                  rw [mc_reference_rank_error [state] (range :: range' :: ranges)
                    (by simp only [List.length_nil, List.length_cons]; omega)
                    (by simp only [List.length_nil, List.length_cons]; omega)]
                  rw [partitionInc, partitionIncrement] <;>
                    first | rfl | (intros; simp_all only [List.cons.injEq,
                      List.cons_ne_nil, reduceCtorEq, and_false, false_and])
      | cons state' states =>
          cases ranges with
          | nil =>
              rw [mc_reference_rank_error (state :: state' :: states) []
                (by simp only [List.length_nil, List.length_cons]; omega)
                (by simp only [List.length_nil, Nat.min_zero]; omega)]
              rw [partitionInc, partitionIncrement] <;>
                first | rfl | (intros; simp_all only [List.cons.injEq,
                  List.cons_ne_nil, reduceCtorEq, and_false, false_and])
          | cons range ranges =>
              cases ranges with
              | nil =>
                  rw [mc_reference_rank_error (state :: state' :: states) [range]
                    (by simp only [List.length_nil, List.length_cons]; omega)
                    (by simp only [List.length_nil, List.length_cons]; omega)]
                  rw [partitionInc, partitionIncrement] <;>
                    first | rfl | (intros; simp_all only [List.cons.injEq,
                      List.cons_ne_nil, reduceCtorEq, and_false, false_and])
              | cons range' ranges =>
                  by_cases h : state = range.stop
                  · rw [mc_model_carry state state' states range range' ranges h,
                      mc_reference_carry state (state' :: states) range (range' :: ranges)
                        (by intro hh; cases hh) (by intro hh; cases hh) (beq_iff_eq.mpr h), ih]
                  · rw [mc_reference_no_carry state state' states range range' ranges
                      (beq_eq_false_iff_ne.mpr h)]
                    unfold partitionInc
                    rw [partitionIncrement, if_pos (bne_iff_ne.mpr h)]
                    change Except.ok (JuliaLean.base.int.add state range.step :: state' :: states) =
                      Except.ok (JInt.wrap .i64 (state.val + range.step.val) :: state' :: states)
                    have ha : JuliaLean.base.int.add state range.step =
                        JInt.wrap .i64 (state.val + range.step.val) :=
                      Subtype.ext (JuliaLean.Proofs.base.int.add_int_val state range.step)
                    rw [ha]

theorem Models1G6PrecheckedCartesianCarry_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.PrecheckedCartesianCarryCorrect := by
  intro ranges state
  unfold precheckedCartesianNextFields
  rw [mc_partition_reference]
  cases PartitionCarryReference state ranges <;> rfl

end Models1Group6.Topic9

end
section
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6

private theorem multidimA_native_head {State Memory Pointer Element Value Expected Operation Output : Type}
    (runtime : AtomicRuntime (Models1Group6.AtomicProtocol.Effects State)
      Memory Pointer Element Value Expected Operation Output)
    (memoryType : JuliaLean.base.genericmemory.GenericMemoryType)
    (bounds : Bool) (memory : Memory) (request : AtomicRequest Value Expected Operation)
    (coordinates : CI) :
    atomicNativeIntegersFields runtime memoryType bounds memory request coordinates =
      match coordinates.head? with
      | none => do
        let index ← atomicEmptyLinearIndex runtime.readLengthField memory
        atomicScalarClosed runtime bounds memory request index
      | some first => atomicScalarClosed runtime bounds memory request first := by
  cases coordinates with
  | nil => rfl
  | cons first rest =>
    simp [atomicNativeIntegersFields, JuliaLean.base.indices.to_indices_A_Ints,
      JuliaLean.base.abstractarray.toLinearVector]

private theorem multidimA_cartesian_native {State Memory Pointer Element Value Expected Operation Output : Type}
    (runtime : AtomicRuntime (Models1Group6.AtomicProtocol.Effects State)
      Memory Pointer Element Value Expected Operation Output)
    (memoryType : JuliaLean.base.genericmemory.GenericMemoryType)
    (bounds : Bool) (memory : Memory) (request : AtomicRequest Value Expected Operation)
    (indices : AtomicIndexTuple) :
    atomicCartesianClosed runtime memoryType bounds memory request indices =
      atomicNativeIntegers runtime memoryType bounds memory request indices := by
  unfold atomicCartesianClosed atomicNativeIntegers cartesianToTuple
  rw [multidimA_native_head]
  cases indices.coordinates with
  | nil => rfl
  | cons first rest =>
    cases rest with
    | nil => rfl
    | cons second tail =>
      change atomicNativeIntegersFields runtime memoryType bounds memory request
        (first :: second :: tail) = _
      rw [multidimA_native_head]

theorem multidimA_atomicTail : Models1Group6.AtomicProtocol.CoordinateTailIrrelevance := by
  intro State Memory Pointer Element Value Expected Operation Output runtime ty bounds memory request left right initial h
  simp only [multidimA_cartesian_native, atomicNativeIntegers, multidimA_native_head, h]
  trivial

theorem multidimA_atomicEmptyFailure : Models1Group6.AtomicProtocol.EmptyReadFailurePropagation := by
  intro State Memory Pointer Element Value Expected Operation Output runtime ty bounds memory request indices initial final error hempty herror
  simp only [multidimA_cartesian_native, atomicNativeIntegers, multidimA_native_head,
    hempty, List.head?_nil, atomicEmptyLinearIndex, Models1Group6.AtomicProtocol.observe] at *
  constructor <;>
    simp only [ExceptT.run, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind] at herror ⊢
  all_goals rw [herror]; rfl

theorem multidimA_partitionIteration : Models1Group6.PartitionIterationCorrect := by
  intro partition state n
  unfold iteratePartition
  rw [Models1Group6.Topic9.mc_partition_reference]
  cases partition.lengthObservation with
  | error error => rfl
  | ok length =>
    change (do
      if n ≥ length then pure none
      else do
        let next ← Models1Group6.PartitionCarryReference state partition.parentIndices
        pure (some (next, (next, JuliaLean.base.int.add n (int 1))))) = _
    have hadd : JuliaLean.base.int.add n (int 1) = JInt.wrap .i64 (n.val + 1) := by
      apply Subtype.ext
      rw [JuliaLean.base.int.add, JuliaLean.Proofs.base.int.add_int_val]
      rfl
    rw [hadd]
    cases Models1Group6.PartitionCarryReference state partition.parentIndices <;>
      split <;> simp_all [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map]
    all_goals first
      | assumption
      | (have h : ¬ length.val ≤ n.val := ‹¬ length ≤ n›; omega)

theorem multidimA_nativePartitionIteration : Models1Group6.NativePartitionIterationCorrect := by
  intro view state n hnorm _ _
  unfold iterateNativePartition
  rw [Models1Group6.nativePartitionLengthCorrect_proven view hnorm]
  simp only [Except.mapError, Bind.bind, Except.bind]
  rw [multidimA_partitionIteration]
  dsimp only [Models1Group6.NativePartitionLengthValue, JInt.wrap]
  by_cases h : wrapInt .i64 (view.viewIndex.stop.val - view.viewIndex.start.val + 1) ≤ n.val <;>
    simp only [h, ite_true, ite_false]

end
end JuliaLean.Proofs.base.multidimensional
