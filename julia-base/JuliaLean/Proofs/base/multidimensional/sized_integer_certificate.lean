import JuliaLean.Proofs.base.multidimensional.construction_contracts

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

private theorem checkedNativeIndex (tag : String) (value : Int) :
    match (JuliaLean.base.tuple.liftJ (JInt.convert tag .i64 value)).mapError
        Models1Group5.adaptTupleError with
    | .ok result => result.val = value
    | .error (.inexactError _) => value < IntTy.min .i64 ∨ IntTy.max .i64 < value
    | .error _ => False := by
  by_cases fits : IntTy.min .i64 ≤ value ∧ value ≤ IntTy.max .i64
  · simp only [JInt.convert, dif_pos fits, JuliaLean.base.tuple.liftJ, Except.mapError]
  · simp only [JInt.convert, dif_neg fits, JuliaLean.base.tuple.liftJ, Except.mapError,
      Models1Group5.adaptTupleError, fromCoreError]
    omega

private theorem middle_convert_index (input : JuliaLean.base.tuple.Index) :
    match (JuliaLean.base.tuple.convertIndex input).mapError Models1Group5.adaptTupleError with
    | .ok value => value.val = input.value
    | .error (.inexactError _) =>
        input.value < IntTy.min .i64 ∨ IntTy.max .i64 < input.value
    | .error _ => False := by
  cases input with
  | bool value => cases value <;> rfl
  | integer type value =>
      cases type <;> first | rfl | exact checkedNativeIndex _ value.val
  | big value => exact checkedNativeIndex IntTy.i64.name value

private theorem middle_convert_fields (input : List JuliaLean.base.tuple.Index) :
    match Models1Group5.constructIntegers input with
    | .ok fields => fields.length = input.length ∧
        ∀ (position : Nat) (value : I64), fields[position]? = some value →
          ∃ (original : JuliaLean.base.tuple.Index),
            input[position]? = some original ∧ value.val = original.value
    | .error (.inexactError _) =>
        ∃ value ∈ input, value.value < IntTy.min .i64 ∨ IntTy.max .i64 < value.value
    | .error _ => False := by
  induction input with
  | nil => exact ⟨rfl, by intro position value present; cases position <;> cases present⟩
  | cons head tail ih =>
      unfold Models1Group5.constructIntegers cartesianInner at ih ⊢
      rw [List.mapM_cons]
      have first := middle_convert_index head
      cases converted : (JuliaLean.base.tuple.convertIndex head).mapError Models1Group5.adaptTupleError with
      | error error =>
          rw [converted] at first
          cases error <;> try contradiction
          exact ⟨head, List.mem_cons_self, first⟩
      | ok value =>
          rw [converted] at first
          cases remaining : tail.mapM
              (fun item => (JuliaLean.base.tuple.convertIndex item).mapError Models1Group5.adaptTupleError) with
          | error error =>
              rw [remaining] at ih
              cases error <;> try contradiction
              obtain ⟨bad, present, outside⟩ := ih
              exact ⟨bad, List.mem_cons_of_mem head present, outside⟩
          | ok fields =>
              rw [remaining] at ih
              refine ⟨by simpa only [List.length_cons] using congrArg Nat.succ ih.1, ?_⟩
              intro position returned present
              cases position with
              | zero =>
                  have equal : value = returned := Option.some.inj present
                  subst returned
                  exact ⟨head, rfl, first⟩
              | succ position => exact ih.2 position returned present

private theorem middle_generic_fill (rank : I64) (input : List JuliaLean.base.tuple.Index)
    (value : JuliaLean.base.tuple.Index) (arity : TupleArity input) :
    Models1Group5.fillIntegerTuple input value rank =
      if rank.val < (input.length : Int) then
        .error (.argumentError ("input tuple of length " ++ toString (input.length : Int) ++
          ", requested " ++ toString rank.val))
      else .ok (input ++ List.replicate (rank.val - (input.length : Int)).toNat value) := by
  have lengthValue := JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9.idx7_int_nat
    input.length arity
  by_cases longer : rank.val < (input.length : Int)
  · simp only [Models1Group5.fillIntegerTuple, lengthValue, longer, ite_true,
      Bind.bind, Except.bind, MonadExceptOf.throw]
    rfl
  · have bound : IntTy.min .i64 ≤ rank.val - (input.length : Int) ∧
        rank.val - (input.length : Int) ≤ IntTy.max .i64 := by
      have upper := rank.property.2
      have minimum : IntTy.min .i64 ≤ 0 := by decide
      omega
    have difference : (JuliaLean.base.int.sub rank (int (input.length : Int))).val =
        rank.val - (input.length : Int) := by
      rw [JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9Group19.bit_sub_val,
        lengthValue, wrapInt_of_inRange .i64 _ bound]
    simp only [Models1Group5.fillIntegerTuple, lengthValue, longer, ite_false, difference]
    rfl

private theorem middle_fill (rank : I64) (input : List JuliaLean.base.tuple.Index)
    (value : JuliaLean.base.tuple.Index) (arity : TupleArity input) :
    Models1Group5.fillTupleDispatch input value rank =
      if rank.val < (input.length : Int) then
        .error (.argumentError ("input tuple of length " ++ toString (input.length : Int) ++
          ", requested " ++ toString rank.val))
      else .ok (input ++ List.replicate (rank.val - (input.length : Int)).toNat value) := by
  by_cases same : rank.val = (input.length : Int)
  · have notLonger : ¬ rank.val < (input.length : Int) := by omega
    have zero : rank.val - (input.length : Int) = 0 := by omega
    rw [if_neg notLonger, zero]
    simp only [Int.toNat_zero, List.replicate_zero, List.append_nil]
    unfold Models1Group5.fillTupleDispatch
    rw [if_pos same]
    rfl
  · cases input with
    | nil =>
        by_cases one : rank.val = 1
        · have filled : Models1Group5.fillTupleDispatch [] value rank = Except.ok [value] := by
            unfold Models1Group5.fillTupleDispatch
            rw [if_neg same]
            change (if rank.val = 1 then Except.ok [value] else _) = Except.ok [value]
            exact if_pos one
          rw [filled]
          have longer : ¬ rank.val < (([] : List JuliaLean.base.tuple.Index).length : Int) := by
            rw [one]
            decide
          rw [if_neg longer, one]
          rfl
        · by_cases two : rank.val = 2
          · have filled : Models1Group5.fillTupleDispatch [] value rank = Except.ok [value, value] := by
              unfold Models1Group5.fillTupleDispatch
              rw [if_neg same]
              change (if rank.val = 1 then Except.ok [value]
                else if rank.val = 2 then Except.ok [value, value] else _) = _
              rw [if_neg one]
              exact if_pos two
            rw [filled]
            have longer : ¬ rank.val < (([] : List JuliaLean.base.tuple.Index).length : Int) := by
              rw [two]
              decide
            rw [if_neg longer, two]
            rfl
          · have filled : Models1Group5.fillTupleDispatch [] value rank =
                Models1Group5.fillIntegerTuple [] value rank := by
              unfold Models1Group5.fillTupleDispatch
              rw [if_neg same]
              change (if rank.val = 1 then Except.ok [value]
                else if rank.val = 2 then Except.ok [value, value]
                else Models1Group5.fillIntegerTuple [] value rank) = _
              rw [if_neg one]
              exact if_neg two
            rw [filled]
            exact middle_generic_fill rank [] value arity
    | cons head tail =>
        cases tail with
        | nil =>
            by_cases two : rank.val = 2
            · have filled : Models1Group5.fillTupleDispatch [head] value rank = Except.ok [head, value] := by
                unfold Models1Group5.fillTupleDispatch
                rw [if_neg same]
                change (if rank.val = 2 then Except.ok [head, value] else _) = _
                exact if_pos two
              rw [filled]
              have longer : ¬ rank.val < ([head].length : Int) := by
                rw [two]
                change ¬ (2 : Int) < 1
                decide
              rw [if_neg longer, two]
              rfl
            · have filled : Models1Group5.fillTupleDispatch [head] value rank =
                  Models1Group5.fillIntegerTuple [head] value rank := by
                unfold Models1Group5.fillTupleDispatch
                rw [if_neg same]
                change (if rank.val = 2 then Except.ok [head, value]
                  else Models1Group5.fillIntegerTuple [head] value rank) = _
                exact if_neg two
              rw [filled]
              exact middle_generic_fill rank [head] value arity
        | cons next rest =>
            have filled : Models1Group5.fillTupleDispatch (head :: next :: rest) value rank =
                Models1Group5.fillIntegerTuple (head :: next :: rest) value rank := by
              unfold Models1Group5.fillTupleDispatch
              rw [if_neg same]
            rw [filled]
            exact middle_generic_fill rank (head :: next :: rest) value arity

private theorem middle_replicate_at {A : Type} (count : Nat) (value : A)
    (position : Nat) (returned : A) (present : (List.replicate count value)[position]? = some returned) :
    returned = value := by
  induction count generalizing position with
  | zero => cases present
  | succ count ih =>
      cases position with
      | zero => exact (Option.some.inj present).symm
      | succ position => exact ih position present

private theorem middle_padding_at {A : Type} (input : List A) (count : Nat) (value : A)
    (position : Nat) (returned : A)
    (present : (input ++ List.replicate count value)[position]? = some returned) :
    match input[position]? with
    | some original => returned = original
    | none => returned = value := by
  induction input generalizing position with
  | nil => exact middle_replicate_at count value position returned present
  | cons head tail ih =>
      cases position with
      | zero => exact (Option.some.inj present).symm
      | succ position => exact ih position present

private theorem middle_replicate_member {A : Type} (count : Nat) (value returned : A)
    (present : returned ∈ List.replicate count value) : returned = value := by
  induction count with
  | zero => cases present
  | succ count ih =>
      simp only [List.replicate_succ, List.mem_cons] at present
      exact present.elim id ih

private theorem middle_sized_native : NativeSizedIntegerForwardCorrect := by
  intro rank input _ arity
  change (match (Models1Group5.fillTupleDispatch input (.integer .i64 (int 1)) rank >>=
      Models1Group5.constructIntegers) with
    | .ok fields => (fields.length : Int) = rank.val ∧ (input.length : Int) ≤ rank.val ∧
        ∀ (position : Nat) (value : I64), fields[position]? = some value →
          match input[position]? with
          | some original => value.val = original.value
          | none => value.val = 1
    | .error (.argumentError _) => rank.val < (input.length : Int)
    | .error (.inexactError _) => (input.length : Int) ≤ rank.val ∧ ∃ value ∈ input,
        value.value < IntTy.min .i64 ∨ IntTy.max .i64 < value.value
    | .error _ => False)
  rw [middle_fill rank input (.integer .i64 (int 1)) arity]
  by_cases longer : rank.val < (input.length : Int)
  · simp only [if_pos longer, Bind.bind, Except.bind]
    exact longer
  · simp only [if_neg longer, Bind.bind, Except.bind]
    let count := (rank.val - (input.length : Int)).toNat
    have converted := middle_convert_fields (input ++ List.replicate count (.integer .i64 (int 1)))
    cases outcome : Models1Group5.constructIntegers
        (input ++ List.replicate count (.integer .i64 (int 1))) with
    | ok fields =>
        rw [outcome] at converted
        refine ⟨?_, by omega, ?_⟩
        · have length := congrArg (fun n : Nat => (n : Int)) converted.1
          simp only [List.length_append, List.length_replicate, Int.natCast_add] at length
          have countValue : (count : Int) = rank.val - (input.length : Int) :=
            Int.toNat_of_nonneg (by omega)
          omega
        · intro position value present
          obtain ⟨original, originalPresent, conserved⟩ := converted.2 position value present
          have padded := middle_padding_at input count (.integer .i64 (int 1))
            position original originalPresent
          cases originalInput : input[position]? with
          | none =>
              rw [originalInput] at padded
              subst original
              exact conserved
          | some item =>
              rw [originalInput] at padded
              subst original
              exact conserved
    | error error =>
        rw [outcome] at converted
        cases error <;> try contradiction
        obtain ⟨bad, present, outside⟩ := converted
        refine ⟨by omega, ?_⟩
        simp only [List.mem_append] at present
        rcases present with present | present
        · exact ⟨bad, present, outside⟩
        · have equal := middle_replicate_member count (.integer .i64 (int 1)) bad present
          subst bad
          change (1 : Int) < IntTy.min .i64 ∨ IntTy.max .i64 < 1 at outside
          have lower : IntTy.min .i64 ≤ (1 : Int) := by decide
          have upper : (1 : Int) ≤ IntTy.max .i64 := by decide
          omega

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

theorem NativeSizedIntegerForwardCorrectReasonable_proven : NativeSizedIntegerForwardCorrectReasonable :=
  NativeSizedIntegerForwardCorrectReasonable_weaken middle_sized_native

theorem NativeSizedIntegerForwardCorrect_proven : NativeSizedIntegerForwardCorrect :=
  middle_sized_native

end JuliaLean.Proofs.base.multidimensional.Models2Group3
