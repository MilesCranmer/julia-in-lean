import JuliaLean.Proofs.base.multidimensional.partition_dispatch_contracts

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3


private theorem novemberNativeOne : (int 1).val = 1 := rfl

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

local instance novemberPartitionError {E S : Type} :
    MonadExceptOf Error (ConstructorObservationM E S) := constructorObservationError

private theorem novemberObservePureBind {E S Event A B : Type}
    (value : A) (event : Except (Sum Error E) A → Event)
    (next : A → ConstructorObservationM E (S × List (S × S × Event)) B)
    (state : S) (records : List (S × S × Event)) :
    (Bind.bind (observeConstructorAction (pure value) event) next).run (state, records) =
      (next value).run (state, records ++ [(state, state, event (.ok value))]) := rfl

private theorem novemberPartitionResidues (left right origin : I64) :
    ((JuliaLean.base.int.sub left origin).val + origin.val - left.val) % (2^64 : Int) = 0 ∧
    ((JuliaLean.base.int.add (JuliaLean.base.int.sub right left) (int 1)).val - 1 -
      right.val + left.val) % (2^64 : Int) = 0 := by
  constructor
  · rw [Models1Group6.Topic9Group19.bit_sub_val]
    have arithmetic :
        wrapInt .i64 (left.val - origin.val) + origin.val - left.val =
          wrapInt .i64 (left.val - origin.val) - (left.val - origin.val) := by omega
    rw [arithmetic]
    exact wrapInt_sub_self_mod (left.val - origin.val)
  · let width := JuliaLean.base.int.sub right left
    let count := JuliaLean.base.int.add width (int 1)
    have widthResidue : (width.val - (right.val - left.val)) % (2^64 : Int) = 0 := by
      dsimp only [width]
      rw [Models1Group6.Topic9Group19.bit_sub_val]
      exact wrapInt_sub_self_mod (right.val - left.val)
    have countResidue : (count.val - (width.val + 1)) % (2^64 : Int) = 0 := by
      dsimp only [count]
      rw [Models1Group6.Topic9Group19.bit_add_val, novemberNativeOne]
      exact wrapInt_sub_self_mod (width.val + 1)
    change (count.val - 1 - right.val + left.val) % (2^64 : Int) = 0
    have arithmetic : count.val - 1 - right.val + left.val =
        (count.val - (width.val + 1)) + (width.val - (right.val - left.val)) := by omega
    rw [arithmetic, Int.add_emod, countResidue, widthResidue]
    rfl

local macro "partition_suffix " first:ident axis:ident left:ident right:ident
    index:term " at " state:ident : tactic => `(tactic|
  (rw [observeConstructorAction_bind_run]
   cases ($first $axis).run $state with
   | none => trivial
   | some pair =>
     rcases pair with ⟨reply, final⟩
     cases reply with
     | error error => trivial
     | ok origin =>
       dsimp only
       simp only [novemberObservePureBind]
       change $index = $index ∧ PartitionNativeConservation $axis _
         (JuliaLean.base.int.sub $left origin,
           JuliaLean.base.int.add (JuliaLean.base.int.sub $right $left) (int 1), $index)
       refine ⟨rfl, $left, $right, origin, JuliaLean.base.int.sub $right $left,
         ?_, ?_, ?_, ?_, (novemberPartitionResidues $left $right origin).1,
         (novemberPartitionResidues $left $right origin).2⟩ <;> simp))

private theorem novemberPartitionNativeCartesian : PartitionNativeCartesianConservation := by
  intro E S A O first last firstOuter lastOuter axis outer fl fr coordinate initial
  dsimp only
  unfold partitionSkipCartesian observePartitionCartesian observePartitionArithmetic partitionNativeArithmetic
  dsimp only
  rw [observeConstructorAction_bind_run]
  cases (firstOuter outer).run initial with
  | none => trivial
  | some pair =>
      rcases pair with ⟨reply, afterOuterFirst⟩
      cases reply with
      | error error => trivial
      | ok outerFirst =>
          dsimp only
          rw [novemberObservePureBind]
          simp only [regionQueryBool, pure_bind]
          cases starting : cartesianEq [coordinate] outerFirst with
          | false =>
              simp only [Bool.false_eq_true, if_false]
              rw [observeConstructorAction_bind_run]
              cases (first axis).run afterOuterFirst with
              | none => trivial
              | some pair =>
                  rcases pair with ⟨reply, afterLeft⟩
                  cases reply with
                  | error error => trivial
                  | ok left =>
                      dsimp only
                      rw [observeConstructorAction_bind_run]
                      cases (lastOuter outer).run afterLeft with
                      | none => trivial
                      | some pair =>
                          rcases pair with ⟨reply, afterOuterLast⟩
                          cases reply with
                          | error error => trivial
                          | ok outerLast =>
                              dsimp only
                              rw [novemberObservePureBind]
                              simp only [regionQueryBool, pure_bind]
                              cases ending : cartesianEq [coordinate] outerLast with
                              | false =>
                                  simp only [Bool.false_eq_true, if_false]
                                  rw [observeConstructorAction_bind_run]
                                  cases (last axis).run afterOuterLast with
                                  | none => trivial
                                  | some pair =>
                                      rcases pair with ⟨reply, afterRight⟩
                                      cases reply with
                                      | error error => trivial
                                      | ok right =>
                                          dsimp only
                                          partition_suffix first axis left right [coordinate] at afterRight
                              | true =>
                                  simp only [ending, ↓reduceIte, pure_bind]
                                  partition_suffix first axis left fr [coordinate] at afterOuterLast
          | true =>
              simp only [starting, ↓reduceIte, pure_bind]
              rw [observeConstructorAction_bind_run]
              cases (lastOuter outer).run afterOuterFirst with
              | none => trivial
              | some pair =>
                  rcases pair with ⟨reply, afterOuterLast⟩
                  cases reply with
                  | error error => trivial
                  | ok outerLast =>
                      dsimp only
                      rw [novemberObservePureBind]
                      simp only [regionQueryBool, pure_bind]
                      cases ending : cartesianEq [coordinate] outerLast with
                      | false =>
                          simp only [Bool.false_eq_true, if_false]
                          rw [observeConstructorAction_bind_run]
                          cases (last axis).run afterOuterLast with
                          | none => trivial
                          | some pair =>
                              rcases pair with ⟨reply, afterRight⟩
                              cases reply with
                              | error error => trivial
                              | ok right =>
                                  dsimp only
                                  partition_suffix first axis fl right [coordinate] at afterRight
                      | true =>
                          simp only [ending, ↓reduceIte, pure_bind]
                          partition_suffix first axis fl fr [coordinate] at afterOuterLast

private theorem novemberPartitionNativeIndexed : PartitionNativeIndexedConservation := by
  intro E S A O first last length axis outer fl fr i index initial _
  dsimp only
  unfold partitionSkipIndexed observePartitionIndexed observePartitionArithmetic partitionNativeArithmetic
  dsimp only
  cases starting : JuliaLean.base.int.eqSame i (int 1) with
  | false =>
      simp only [Bool.false_eq_true, if_false, pure_bind]
      rw [observeConstructorAction_bind_run]
      cases (first axis).run initial with
      | none => trivial
      | some pair =>
          rcases pair with ⟨reply, afterLeft⟩
          cases reply with
          | error error => trivial
          | ok left =>
              dsimp only
              rw [observeConstructorAction_bind_run]
              cases (length outer).run afterLeft with
              | none => trivial
              | some pair =>
                  rcases pair with ⟨reply, afterLength⟩
                  cases reply with
                  | error error => trivial
                  | ok outerCount =>
                      dsimp only
                      rw [novemberObservePureBind]
                      simp only [regionQueryBool, pure_bind]
                      cases ending : JuliaLean.base.int.eqSame i outerCount with
                      | false =>
                          simp only [Bool.false_eq_true, if_false, pure_bind]
                          rw [observeConstructorAction_bind_run]
                          cases (last axis).run afterLength with
                          | none => trivial
                          | some pair =>
                              rcases pair with ⟨reply, afterRight⟩
                              cases reply with
                              | error error => trivial
                              | ok right =>
                                  dsimp only
                                  partition_suffix first axis left right index at afterRight
                      | true =>
                          simp only [ending, ↓reduceIte, pure_bind]
                          partition_suffix first axis left fr index at afterLength
  | true =>
      simp only [starting, ↓reduceIte, pure_bind]
      rw [observeConstructorAction_bind_run]
      cases (length outer).run initial with
      | none => trivial
      | some pair =>
          rcases pair with ⟨reply, afterLength⟩
          cases reply with
          | error error => trivial
          | ok outerCount =>
              dsimp only
              rw [novemberObservePureBind]
              simp only [regionQueryBool, pure_bind]
              cases ending : JuliaLean.base.int.eqSame i outerCount with
              | false =>
                  simp only [Bool.false_eq_true, if_false, pure_bind]
                  rw [observeConstructorAction_bind_run]
                  cases (last axis).run afterLength with
                  | none => trivial
                  | some pair =>
                      rcases pair with ⟨reply, afterRight⟩
                      cases reply with
                      | error error => trivial
                      | ok right =>
                          dsimp only
                          partition_suffix first axis fl right index at afterRight
              | true =>
                  simp only [ending, ↓reduceIte, pure_bind]
                  partition_suffix first axis fl fr index at afterLength

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
attribute [local instance] novemberPartitionError

theorem PartitionNativeCartesianConservationReasonable_proven :
    PartitionNativeCartesianConservationReasonable := by
  intro E S A O first last firstOuter lastOuter axis outer fl fr coordinate initial _ _ _
  exact novemberPartitionNativeCartesian E S A O first last firstOuter lastOuter
    axis outer fl fr coordinate initial

theorem PartitionNativeCartesianConservation_proven : PartitionNativeCartesianConservation :=
  novemberPartitionNativeCartesian

theorem PartitionNativeIndexedConservationReasonable_proven :
    PartitionNativeIndexedConservationReasonable := by
  intro E S A O first last length axis outer fl fr i index initial _ _ _ _ arity
  exact novemberPartitionNativeIndexed E S A O first last length axis outer fl fr i index initial arity

theorem PartitionNativeIndexedConservation_proven : PartitionNativeIndexedConservation :=
  novemberPartitionNativeIndexed

end JuliaLean.Proofs.base.multidimensional.Models2Group3
