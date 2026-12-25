import JuliaLean.Proofs.base.multidimensional.access_contracts

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Reasonable

private def earlyReasonableLength {A : Type} (xs : List A) : Prop :=
  ReasonableInt (xs.length : Int)

private def earlyReasonableCI (xs : CI) : Prop :=
  earlyReasonableLength xs ∧ ∀ value ∈ xs, ReasonableJInt value

private theorem earlyConstructorBindRun {E S A B : Type}
    (action : ConstructorObservationM E S A) (next : A → ConstructorObservationM E S B)
    (state : S) :
    (action >>= next).run state =
      match action.run state with
      | none => none
      | some (.error error, final) => some (.error error, final)
      | some (.ok value, final) => (next value).run final := by
  simp only [ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
    StateT.bind, Option.bind, Pure.pure, StateT.pure]
  cases action state with
  | none => rfl
  | some pair => rcases pair with ⟨result, final⟩; cases result <;> rfl

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models2Group3

local instance atomicLinearizationError {E S : Type} :
    MonadExceptOf Error (ConstructorObservationM E S) := constructorObservationError

private theorem novemberForallGet_cons {A : Type} (head : A) (tail : List A)
    (property : Nat → A → Prop) :
    (∀ k value, (head :: tail)[k]? = some value → property k value) ↔
      property 0 head ∧ (∀ k value, tail[k]? = some value → property (k + 1) value) := by
  constructor
  · intro all
    refine ⟨all 0 head rfl, ?_⟩
    intro k value present
    exact all (k + 1) value present
  · rintro ⟨first, remaining⟩ k value present
    cases k with
    | zero =>
        have same : head = value := Option.some.inj present
        subst value
        exact first
    | succ k => exact remaining k value present

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

local instance atomicLinearizationStepError {E S : Type} :
    MonadExceptOf Error (ConstructorObservationM E S) := constructorObservationError

private theorem novemberNativeOne : (int 1).val = 1 := rfl

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

private def novemberAddsOnly {E S Event A : Type} (property : Event → Prop)
    (action : ConstructorObservationM E (S × List (S × S × Event)) A) : Prop :=
  ∀ state prior, match action.run (state, prior) with
    | none => True
    | some (_, (_, records)) =>
        ∃ fresh, records = prior ++ fresh ∧ ∀ record ∈ fresh, property record.2.2

private theorem novemberAddsObserve {E S Event A : Type} (property : Event → Prop)
    (action : ConstructorObservationM E S A) (event : Except (Sum Error E) A → Event)
    (valid : ∀ reply, property (event reply)) :
    novemberAddsOnly property (observeConstructorAction action event) := by
  intro state prior
  rw [observeConstructorAction_run]
  cases action.run state with
  | none => trivial
  | some pair =>
      rcases pair with ⟨reply, final⟩
      refine ⟨[(state, final, event reply)], rfl, ?_⟩
      simpa using valid reply

private theorem novemberAddsBind {E S Event A B : Type} (property : Event → Prop)
    (action : ConstructorObservationM E (S × List (S × S × Event)) A)
    (next : A → ConstructorObservationM E (S × List (S × S × Event)) B)
    (first : novemberAddsOnly property action)
    (remaining : ∀ value, novemberAddsOnly property (next value)) :
    novemberAddsOnly property (action >>= next) := by
  intro state prior
  rw [earlyConstructorBindRun]
  have firstRun := first state prior
  cases firstActual : action.run (state, prior) with
  | none => trivial
  | some pair =>
      rcases pair with ⟨reply, middle, records⟩
      rw [firstActual] at firstRun
      obtain ⟨firstFresh, firstAssembly, firstValid⟩ := firstRun
      cases reply with
      | error error => exact ⟨firstFresh, firstAssembly, firstValid⟩
      | ok value =>
          dsimp only
          have secondRun := remaining value middle records
          cases secondActual : (next value).run (middle, records) with
          | none => trivial
          | some pair =>
              rcases pair with ⟨reply, final, completed⟩
              rw [secondActual] at secondRun
              obtain ⟨secondFresh, secondAssembly, secondValid⟩ := secondRun
              refine ⟨firstFresh ++ secondFresh, ?_, ?_⟩
              · rw [secondAssembly, firstAssembly, List.append_assoc]
              · intro record present
                rcases List.mem_append.mp present with firstMember | secondMember
                · exact firstValid record firstMember
                · exact secondValid record secondMember

private def novemberAtomicScalarEvent {E M P El V Ex Op Out B BP C O : Type}
    (memory : M) (index : I64) : AtomicWrapperEvent E M P El V Ex Op Out B BP C O → Prop
  | .reference actual position _ => actual = memory ∧ position = index
  | .convert _ _ | .primitive _ _ => True
  | _ => False

private theorem novemberAtomicScalarOnly {E S M P El V Ex Op Out B BP C O : Type}
    (ops : AtomicWrapperOps (AtomicObservationM E S) M P El V Ex Op Out B BP C O)
    (bounds : Bool) (memory : M) (request : Models1Group6.AtomicRequest V Ex Op) (index : I64) :
    novemberAddsOnly (novemberAtomicScalarEvent memory index)
      (Models1Group6.atomicScalarClosed (observeAtomicOps ops).scalar bounds memory request index) := by
  cases request with
  | get order =>
      unfold Models1Group6.atomicScalarClosed JuliaLean.base.genericmemory.getindexAtomic
      dsimp only [observeAtomicOps]
      apply novemberAddsBind
      · apply novemberAddsObserve
        intro reply
        exact ⟨rfl, rfl⟩
      · intro reference
        apply novemberAddsObserve
        intro reply
        trivial
  | set order value =>
      unfold Models1Group6.atomicScalarClosed JuliaLean.base.genericmemory.setindexAtomic
      dsimp only [observeAtomicOps]
      apply novemberAddsBind
      · apply novemberAddsObserve
        intro reply
        exact ⟨rfl, rfl⟩
      · intro reference
        cases cast : ops.scalar.castElement value with
        | some stored =>
            simp only [cast, pure_bind]
            apply novemberAddsObserve
            intro reply
            trivial
        | none =>
            simp only [cast]
            apply novemberAddsBind
            · apply novemberAddsObserve
              intro reply
              trivial
            · intro stored
              apply novemberAddsObserve
              intro reply
              trivial
  | setOnce success failure value =>
      unfold Models1Group6.atomicScalarClosed JuliaLean.base.genericmemory.setindexonceAtomic
      dsimp only [observeAtomicOps]
      apply novemberAddsBind
      · apply novemberAddsObserve
        intro reply
        exact ⟨rfl, rfl⟩
      · intro reference
        cases cast : ops.scalar.castElement value with
        | some stored =>
            simp only [cast, pure_bind]
            apply novemberAddsObserve
            intro reply
            trivial
        | none =>
            simp only [cast]
            apply novemberAddsBind
            · apply novemberAddsObserve
              intro reply
              trivial
            · intro stored
              apply novemberAddsObserve
              intro reply
              trivial
  | modify order operation value =>
      unfold Models1Group6.atomicScalarClosed JuliaLean.base.genericmemory.modifyindexAtomic
      dsimp only [observeAtomicOps]
      apply novemberAddsBind
      · apply novemberAddsObserve
        intro reply
        exact ⟨rfl, rfl⟩
      · intro reference
        apply novemberAddsObserve
        intro reply
        trivial
  | swap order value =>
      unfold Models1Group6.atomicScalarClosed JuliaLean.base.genericmemory.swapindexAtomic
      dsimp only [observeAtomicOps]
      apply novemberAddsBind
      · apply novemberAddsObserve
        intro reply
        exact ⟨rfl, rfl⟩
      · intro reference
        cases cast : ops.scalar.castElement value with
        | some stored =>
            simp only [cast, pure_bind]
            apply novemberAddsObserve
            intro reply
            trivial
        | none =>
            simp only [cast]
            apply novemberAddsBind
            · apply novemberAddsObserve
              intro reply
              trivial
            · intro stored
              apply novemberAddsObserve
              intro reply
              trivial
  | replace success failure expected desired =>
      unfold Models1Group6.atomicScalarClosed JuliaLean.base.genericmemory.replaceindexAtomic
      dsimp only [observeAtomicOps]
      apply novemberAddsBind
      · apply novemberAddsObserve
        intro reply
        exact ⟨rfl, rfl⟩
      · intro reference
        cases cast : ops.scalar.castElement desired with
        | some stored =>
            simp only [cast, pure_bind]
            apply novemberAddsObserve
            intro reply
            trivial
        | none =>
            simp only [cast]
            apply novemberAddsBind
            · apply novemberAddsObserve
              intro reply
              trivial
            · intro stored
              apply novemberAddsObserve
              intro reply
              trivial

private theorem novemberAtomicEmptyIndex {m : Type → Type} [Monad m] [LawfulMonad m]
    {M : Type} (length : M → m I64) (memory : M) :
    Models1Group6.atomicEmptyLinearIndex length memory = (do let _ ← length memory; pure (int 1)) := by
  unfold Models1Group6.atomicEmptyLinearIndex
  simp only [JuliaLean.base.indices.first_LinearIndices_1,
    JuliaLean.base.range.unchecked_oneto, JuliaLean.base.range.length_OneTo_bigints,
    JuliaLean.base.range.first_OneTo, pure_bind]

private theorem novemberAtomicNativeNonempty {m : Type → Type} [Monad m] [LawfulMonad m]
    {M P El V Ex Op Out : Type}
    (runtime : Models1Group6.AtomicRuntime m M P El V Ex Op Out)
    (memoryType : JuliaLean.base.genericmemory.GenericMemoryType)
    (bounds : Bool) (memory : M) (request : Models1Group6.AtomicRequest V Ex Op)
    (head : I64) (tail : CI) :
    Models1Group6.atomicNativeIntegersFields runtime memoryType bounds memory request (head :: tail) =
      Models1Group6.atomicScalarClosed runtime bounds memory request head := by
  simp only [Models1Group6.atomicNativeIntegersFields,
    JuliaLean.base.indices.to_indices_A_Ints, JuliaLean.base.genericmemory.indexStyle,
    JuliaLean.base.abstractarray.toLinearVector, pure_bind]

private theorem novemberAtomicGetMember {A : Type} (values : List A) (k : Nat) (value : A)
    (present : values[k]? = some value) : value ∈ values := by
  induction values generalizing k with
  | nil => simp at present
  | cons head tail ih =>
      cases k with
      | zero =>
          have same : head = value := Option.some.inj present
          subst value
          exact List.mem_cons_self
      | succ k => exact List.mem_cons_of_mem head (ih k present)

private theorem novemberAtomicNonemptyConclusion {E S M P El V Ex Op Out B BP C O : Type}
    (memory : M) (head : I64) (tail : CI)
    (records : List (S × S × AtomicWrapperEvent E M P El V Ex Op Out B BP C O))
    (valid : ∀ record ∈ records, novemberAtomicScalarEvent memory head record.2.2) :
    (∀ actual index reply,
      .reference actual index reply ∈ records.map (fun record => record.2.2) →
      actual = memory ∧ index.val = head.val) ∧
    (∀ (k : Nat) (event : AtomicWrapperEvent E M P El V Ex Op Out B BP C O),
      (records.map (fun record => record.2.2))[k]? = some event → match event with
      | .length actual _ => (head :: tail : CI) = [] ∧ actual = memory ∧ k = 0
      | .reference _ _ _ =>
          ((head :: tail : CI) = [] → ∃ length,
            (records.map (fun record => record.2.2))[0]? = some (.length memory (.ok length)))
      | .convert _ _ | .primitive _ _ => True
      | _ => False) := by
  have all : ∀ event ∈ records.map (fun record => record.2.2),
      novemberAtomicScalarEvent memory head event := by
    intro event present
    rcases List.mem_map.mp present with ⟨record, member, same⟩
    subst event
    exact valid record member
  constructor
  · intro actual index reply present
    have details := all _ present
    exact ⟨details.1, congrArg (fun value : I64 => value.val) details.2⟩
  · intro k event present
    have allowed := all event (novemberAtomicGetMember _ k event present)
    cases event <;> simp_all [novemberAtomicScalarEvent]

private theorem novemberAtomicEmptyConclusion {E S M P El V Ex Op Out B BP C O : Type}
    (memory : M) (length : I64) (initial middle : S)
    (records : List (S × S × AtomicWrapperEvent E M P El V Ex Op Out B BP C O))
    (valid : ∀ record ∈ records, novemberAtomicScalarEvent memory (int 1) record.2.2) :
    let events := ((initial, middle, AtomicWrapperEvent.length memory (.ok length)) :: records).map
      (fun record => record.2.2)
    (∀ actual index reply, .reference actual index reply ∈ events → actual = memory ∧ index.val = 1) ∧
    (∀ (k : Nat) (event : AtomicWrapperEvent E M P El V Ex Op Out B BP C O),
      events[k]? = some event → match event with
      | .length actual _ => ([] : CI) = [] ∧ actual = memory ∧ k = 0
      | .reference _ _ _ => (([] : CI) = [] → ∃ length, events[0]? = some (.length memory (.ok length)))
      | .convert _ _ | .primitive _ _ => True
      | _ => False) := by
  have all : ∀ event ∈ records.map (fun record => record.2.2),
      novemberAtomicScalarEvent memory (int 1) event := by
    intro event present
    rcases List.mem_map.mp present with ⟨record, member, same⟩
    subst event
    exact valid record member
  dsimp only
  constructor
  · intro actual index reply present
    have member : AtomicWrapperEvent.reference actual index reply ∈
        records.map (fun record => record.2.2) := by
      rcases List.mem_cons.mp present with impossible | member
      · cases impossible
      · exact member
    have details := all _ member
    refine ⟨details.1, ?_⟩
    rw [details.2]
    exact novemberNativeOne
  · intro k event present
    cases k with
    | zero =>
        have same : AtomicWrapperEvent.length memory (.ok length) = event := Option.some.inj present
        subst event
        exact ⟨rfl, rfl, rfl⟩
    | succ k =>
        have allowed := all event (novemberAtomicGetMember _ k event present)
        cases event <;> simp_all [novemberAtomicScalarEvent]

private theorem novemberAtomicCartesian : AtomicCartesianLinearizationCorrect := by
  intro E S M P El V Ex Op Out B BP C O ops memoryType bounds memory request coordinates initial _
  cases coordinates with
  | nil =>
      unfold Models2Group3.atomicCartesian cartesianToTuple Models1Group6.atomicNativeIntegersFields
      simp only [JuliaLean.base.indices.to_indices_A_Tuple0,
        JuliaLean.base.genericmemory.indexStyle, novemberAtomicEmptyIndex, bind_assoc]
      let lengthEvent : Except (Sum Error E) I64 →
          AtomicWrapperEvent E M P El V Ex Op Out B BP C O := .length memory
      have observedLength : (observeAtomicOps ops).scalar.readLengthField memory =
          observeConstructorAction (ops.scalar.readLengthField memory) lengthEvent := by
        unfold observeAtomicOps observeAtomicAction observeConstructorAction
        funext input
        rcases input with ⟨state, events⟩
        cases (ops.scalar.readLengthField memory).run state <;> rfl
      rw [observedLength, observeConstructorAction_bind_run]
      cases actual : (ops.scalar.readLengthField memory).run initial with
      | none => trivial
      | some pair =>
          rcases pair with ⟨reply, middle⟩
          cases reply with
          | error error =>
              simp [lengthEvent, novemberForallGet_cons]
          | ok length =>
              simp only [lengthEvent, List.nil_append, pure_bind]
              have invariant := novemberAtomicScalarOnly ops bounds memory request (int 1) middle
                [(initial, middle, .length memory (.ok length))]
              cases scalarRun : (Models1Group6.atomicScalarClosed (observeAtomicOps ops).scalar bounds memory request (int 1)).run
                  (middle, [(initial, middle, .length memory (.ok length))]) with
              | none => trivial
              | some pair =>
                  rcases pair with ⟨reply, final, records⟩
                  rw [scalarRun] at invariant
                  obtain ⟨fresh, assembly, valid⟩ := invariant
                  rw [assembly]
                  have conclusion := novemberAtomicEmptyConclusion memory length initial middle fresh valid
                  refine ⟨by simpa using conclusion.1, ?_⟩
                  intro index event present
                  have result := conclusion.2 index event (by simpa using present)
                  cases event <;> simpa using result
  | cons head tail =>
      have reduced : Models2Group3.atomicCartesian (observeAtomicOps ops).scalar memoryType
          bounds memory request (head :: tail) =
          Models1Group6.atomicScalarClosed (observeAtomicOps ops).scalar bounds memory request head := by
        cases tail with
        | nil => rfl
        | cons next rest =>
            exact novemberAtomicNativeNonempty _ memoryType bounds memory request head (next :: rest)
      rw [reduced]
      have invariant := novemberAtomicScalarOnly ops bounds memory request head initial []
      cases scalarRun : (Models1Group6.atomicScalarClosed (observeAtomicOps ops).scalar bounds memory request head).run
          (initial, []) with
      | none => trivial
      | some pair =>
          rcases pair with ⟨reply, final, records⟩
          rw [scalarRun] at invariant
          obtain ⟨fresh, assembly, valid⟩ := invariant
          simp only [List.nil_append] at assembly
          subst records
          exact novemberAtomicNonemptyConclusion memory head tail fresh valid

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

theorem AtomicCartesianLinearizationCorrectReasonable_proven : AtomicCartesianLinearizationCorrectReasonable := by
  intro E S M P El V Ex Op Out B BP C O ops memoryType bounds memory request coordinates initial _ arity
  exact novemberAtomicCartesian E S M P El V Ex Op Out B BP C O
    ops memoryType bounds memory request coordinates initial arity

theorem AtomicCartesianLinearizationCorrect_proven : AtomicCartesianLinearizationCorrect :=
  novemberAtomicCartesian

end JuliaLean.Proofs.base.multidimensional.Models2Group3
