import JuliaLean.Proofs.base.multidimensional.region_dispatch
import JuliaLean.Proofs.base.multidimensional.region_corner_cases

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5

/-- Independent call-stage, argument, return/error and state protocol. This
reads actual observations; it does not execute a model or assume callee laws. -/
def EarlySequenceObservation {E W Event Out : Type}
    (expected : List Nat) (phase : Event → Nat) (error : Event → Option E)
    (returned : Event → Option (Except E Out)) (coherent : List Event → Prop)
    (initial : W) (outcome : Option (Except E Out × (W × List (W × W × Event)))) : Prop :=
  match outcome with
  | none => True
  | some (result, (final, records)) =>
      let events := records.map (fun record => record.2.2)
      DimensionStateThread initial final records ∧ coherent events ∧
      (events.map phase).IsPrefix expected ∧
      (∀ position event, events[position]? = some event → ∀ exception,
        error event = some exception → position + 1 = events.length ∧ result = .error exception) ∧
      match result with
      | .ok value => events.map phase = expected ∧
          ∃ event, events.getLast? = some event ∧ returned event = some (.ok value)
      | .error exception =>
          ∃ event, events.getLast? = some event ∧ error event = some exception


theorem earlySequence_two {E W Event A Out : Type}
    (phase : Event → Nat) (error : Event → Option E)
    (returned : Event → Option (Except E Out)) (coherent : List Event → Prop)
    (a1 : Models2Group3.DimensionObservationM E W A) (ev1 : Except E A → Event)
    (a2 : A → Models2Group3.DimensionObservationM E W Out) (ev2 : A → Except E Out → Event)
    (hp1 : ∀ r, phase (ev1 r) = 0) (hp2 : ∀ x r, phase (ev2 x r) = 1)
    (he1_ok : ∀ x, error (ev1 (.ok x)) = none)
    (he1_err : ∀ e, error (ev1 (.error e)) = some e)
    (he2_ok : ∀ x v, error (ev2 x (.ok v)) = none)
    (he2_err : ∀ x e, error (ev2 x (.error e)) = some e)
    (hret : ∀ x r, returned (ev2 x r) = some r)
    (hc1 : ∀ e, coherent [ev1 (.error e)])
    (hc2 : ∀ x r, coherent [ev1 (.ok x), ev2 x r])
    (world : W) :
    Models2Group3.EarlySequenceObservation [0, 1] phase error returned coherent world
      ((Bind.bind (Models2Group3.observeDimensionAction a1 ev1)
        (fun x => Models2Group3.observeDimensionAction (a2 x) (ev2 x))).run (world, [])) := by
  rw [observeDimensionAction_bind_run]
  cases a1.run world with
  | none => trivial
  | some p1 =>
      rcases p1 with ⟨r1, s1⟩
      cases r1 with
      | error e1 =>
          refine ⟨dimensionStateThread_one world s1 _, hc1 e1, ⟨[1], by simp [hp1]⟩, ?_, ⟨_, rfl, he1_err e1⟩⟩
          intro k ev hk ex hex
          cases k with
          | zero => injection hk with hk; subst hk; rw [he1_err] at hex; injection hex with hex; subst hex; exact ⟨rfl, rfl⟩
          | succ k => cases hk
      | ok v1 =>
          dsimp only
          rw [observeDimensionAction_run]
          cases (a2 v1).run s1 with
          | none => trivial
          | some p2 =>
              rcases p2 with ⟨r2, s2⟩
              refine ⟨dimensionStateThread_two world s1 s2 _ _, hc2 v1 r2, ⟨[], by simp [hp1, hp2]⟩, ?_, ?_⟩
              · intro k ev hk ex hex
                cases k with
                | zero => injection hk with hk; subst hk; rw [he1_ok] at hex; cases hex
                | succ k =>
                    cases k with
                    | zero =>
                        injection hk with hk; subst hk
                        cases r2 with
                        | ok v2 => rw [he2_ok] at hex; cases hex
                        | error e2 => rw [he2_err] at hex; injection hex with hex; subst hex; exact ⟨rfl, rfl⟩
                    | succ k => cases hk
              · cases r2 with
                | ok v2 => exact ⟨by simp [hp1, hp2], _, rfl, hret v1 (.ok v2)⟩
                | error e2 => exact ⟨_, rfl, he2_err v1 e2⟩

theorem earlySequence_three {E W Event A B Out : Type}
    (phase : Event → Nat) (error : Event → Option E)
    (returned : Event → Option (Except E Out)) (coherent : List Event → Prop)
    (a1 : Models2Group3.DimensionObservationM E W A) (ev1 : Except E A → Event)
    (a2 : A → Models2Group3.DimensionObservationM E W B) (ev2 : A → Except E B → Event)
    (a3 : A → B → Models2Group3.DimensionObservationM E W Out) (ev3 : A → B → Except E Out → Event)
    (hp1 : ∀ r, phase (ev1 r) = 0) (hp2 : ∀ x r, phase (ev2 x r) = 1) (hp3 : ∀ x y r, phase (ev3 x y r) = 2)
    (he1_ok : ∀ x, error (ev1 (.ok x)) = none) (he1_err : ∀ e, error (ev1 (.error e)) = some e)
    (he2_ok : ∀ x y, error (ev2 x (.ok y)) = none) (he2_err : ∀ x e, error (ev2 x (.error e)) = some e)
    (he3_ok : ∀ x y v, error (ev3 x y (.ok v)) = none) (he3_err : ∀ x y e, error (ev3 x y (.error e)) = some e)
    (hret : ∀ x y r, returned (ev3 x y r) = some r)
    (hc1 : ∀ e, coherent [ev1 (.error e)])
    (hc2 : ∀ x e, coherent [ev1 (.ok x), ev2 x (.error e)])
    (hc3 : ∀ x y r, coherent [ev1 (.ok x), ev2 x (.ok y), ev3 x y r])
    (world : W) :
    Models2Group3.EarlySequenceObservation [0, 1, 2] phase error returned coherent world
      ((Bind.bind (Models2Group3.observeDimensionAction a1 ev1) (fun x =>
        Bind.bind (Models2Group3.observeDimensionAction (a2 x) (ev2 x)) (fun y =>
          Models2Group3.observeDimensionAction (a3 x y) (ev3 x y)))).run (world, [])) := by
  rw [observeDimensionAction_bind_run]
  cases a1.run world with
  | none => trivial
  | some p1 =>
      rcases p1 with ⟨r1, s1⟩
      cases r1 with
      | error e1 =>
          refine ⟨dimensionStateThread_one world s1 _, hc1 e1, ⟨[1, 2], by simp [hp1]⟩, ?_, ⟨_, rfl, he1_err e1⟩⟩
          intro k ev hk ex hex
          cases k with
          | zero => injection hk with hk; subst hk; rw [he1_err] at hex; injection hex with hex; subst hex; exact ⟨rfl, rfl⟩
          | succ k => cases hk
      | ok v1 =>
          dsimp only
          rw [observeDimensionAction_bind_run]
          cases (a2 v1).run s1 with
          | none => trivial
          | some p2 =>
              rcases p2 with ⟨r2, s2⟩
              cases r2 with
              | error e2 =>
                  refine ⟨dimensionStateThread_two world s1 s2 _ _, hc2 v1 e2, ⟨[2], by simp [hp1, hp2]⟩, ?_, ⟨_, rfl, he2_err v1 e2⟩⟩
                  intro k ev hk ex hex
                  cases k with
                  | zero => injection hk with hk; subst hk; rw [he1_ok] at hex; cases hex
                  | succ k =>
                      cases k with
                      | zero => injection hk with hk; subst hk; rw [he2_err] at hex; injection hex with hex; subst hex; exact ⟨rfl, rfl⟩
                      | succ k => cases hk
              | ok v2 =>
                  dsimp only
                  rw [observeDimensionAction_run]
                  cases (a3 v1 v2).run s2 with
                  | none => trivial
                  | some p3 =>
                      rcases p3 with ⟨r3, s3⟩
                      refine ⟨dimensionStateThread_three world s1 s2 s3 _ _ _, hc3 v1 v2 r3, ⟨[], by simp [hp1, hp2, hp3]⟩, ?_, ?_⟩
                      · intro k ev hk ex hex
                        cases k with
                        | zero => injection hk with hk; subst hk; rw [he1_ok] at hex; cases hex
                        | succ k =>
                            cases k with
                            | zero => injection hk with hk; subst hk; rw [he2_ok] at hex; cases hex
                            | succ k =>
                                cases k with
                                | zero =>
                                    injection hk with hk; subst hk
                                    cases r3 with
                                    | ok v3 => rw [he3_ok] at hex; cases hex
                                    | error e3 => rw [he3_err] at hex; injection hex with hex; subst hex; exact ⟨rfl, rfl⟩
                                | succ k => cases hk
                      · cases r3 with
                        | ok v3 => exact ⟨by simp [hp1, hp2, hp3], _, rfl, hret v1 v2 (.ok v3)⟩
                        | error e3 => exact ⟨_, rfl, he3_err v1 v2 e3⟩

theorem earlySequence_four {E W Event A B C Out : Type}
    (phase : Event → Nat) (error : Event → Option E)
    (returned : Event → Option (Except E Out)) (coherent : List Event → Prop)
    (a1 : Models2Group3.DimensionObservationM E W A) (ev1 : Except E A → Event)
    (a2 : A → Models2Group3.DimensionObservationM E W B) (ev2 : A → Except E B → Event)
    (a3 : A → B → Models2Group3.DimensionObservationM E W C) (ev3 : A → B → Except E C → Event)
    (a4 : A → B → C → Models2Group3.DimensionObservationM E W Out) (ev4 : A → B → C → Except E Out → Event)
    (hp1 : ∀ r, phase (ev1 r) = 0) (hp2 : ∀ x r, phase (ev2 x r) = 1)
    (hp3 : ∀ x y r, phase (ev3 x y r) = 2) (hp4 : ∀ x y z r, phase (ev4 x y z r) = 3)
    (he1_ok : ∀ x, error (ev1 (.ok x)) = none) (he1_err : ∀ e, error (ev1 (.error e)) = some e)
    (he2_ok : ∀ x y, error (ev2 x (.ok y)) = none) (he2_err : ∀ x e, error (ev2 x (.error e)) = some e)
    (he3_ok : ∀ x y z, error (ev3 x y (.ok z)) = none) (he3_err : ∀ x y e, error (ev3 x y (.error e)) = some e)
    (he4_ok : ∀ x y z v, error (ev4 x y z (.ok v)) = none) (he4_err : ∀ x y z e, error (ev4 x y z (.error e)) = some e)
    (hret : ∀ x y z r, returned (ev4 x y z r) = some r)
    (hc1 : ∀ e, coherent [ev1 (.error e)])
    (hc2 : ∀ x e, coherent [ev1 (.ok x), ev2 x (.error e)])
    (hc3 : ∀ x y e, coherent [ev1 (.ok x), ev2 x (.ok y), ev3 x y (.error e)])
    (hc4 : ∀ x y z r, coherent [ev1 (.ok x), ev2 x (.ok y), ev3 x y (.ok z), ev4 x y z r])
    (world : W) :
    Models2Group3.EarlySequenceObservation [0, 1, 2, 3] phase error returned coherent world
      ((Bind.bind (Models2Group3.observeDimensionAction a1 ev1) (fun x =>
        Bind.bind (Models2Group3.observeDimensionAction (a2 x) (ev2 x)) (fun y =>
          Bind.bind (Models2Group3.observeDimensionAction (a3 x y) (ev3 x y)) (fun z =>
            Models2Group3.observeDimensionAction (a4 x y z) (ev4 x y z))))).run (world, [])) := by
  rw [observeDimensionAction_bind_run]
  cases a1.run world with
  | none => trivial
  | some p1 =>
      rcases p1 with ⟨r1, s1⟩
      cases r1 with
      | error e1 =>
          refine ⟨dimensionStateThread_one world s1 _, hc1 e1, ⟨[1, 2, 3], by simp [hp1]⟩, ?_, ⟨_, rfl, he1_err e1⟩⟩
          intro k ev hk ex hex
          cases k with
          | zero => injection hk with hk; subst hk; rw [he1_err] at hex; injection hex with hex; subst hex; exact ⟨rfl, rfl⟩
          | succ k => cases hk
      | ok v1 =>
          dsimp only
          rw [observeDimensionAction_bind_run]
          cases (a2 v1).run s1 with
          | none => trivial
          | some p2 =>
              rcases p2 with ⟨r2, s2⟩
              cases r2 with
              | error e2 =>
                  refine ⟨dimensionStateThread_two world s1 s2 _ _, hc2 v1 e2, ⟨[2, 3], by simp [hp1, hp2]⟩, ?_, ⟨_, rfl, he2_err v1 e2⟩⟩
                  intro k ev hk ex hex
                  cases k with
                  | zero => injection hk with hk; subst hk; rw [he1_ok] at hex; cases hex
                  | succ k =>
                      cases k with
                      | zero => injection hk with hk; subst hk; rw [he2_err] at hex; injection hex with hex; subst hex; exact ⟨rfl, rfl⟩
                      | succ k => cases hk
              | ok v2 =>
                  dsimp only
                  rw [observeDimensionAction_bind_run]
                  cases (a3 v1 v2).run s2 with
                  | none => trivial
                  | some p3 =>
                      rcases p3 with ⟨r3, s3⟩
                      cases r3 with
                      | error e3 =>
                          refine ⟨dimensionStateThread_three world s1 s2 s3 _ _ _, hc3 v1 v2 e3, ⟨[3], by simp [hp1, hp2, hp3]⟩, ?_, ⟨_, rfl, he3_err v1 v2 e3⟩⟩
                          intro k ev hk ex hex
                          cases k with
                          | zero => injection hk with hk; subst hk; rw [he1_ok] at hex; cases hex
                          | succ k =>
                              cases k with
                              | zero => injection hk with hk; subst hk; rw [he2_ok] at hex; cases hex
                              | succ k =>
                                  cases k with
                                  | zero => injection hk with hk; subst hk; rw [he3_err] at hex; injection hex with hex; subst hex; exact ⟨rfl, rfl⟩
                                  | succ k => cases hk
                      | ok v3 =>
                          dsimp only
                          rw [observeDimensionAction_run]
                          cases (a4 v1 v2 v3).run s3 with
                          | none => trivial
                          | some p4 =>
                              rcases p4 with ⟨r4, s4⟩
                              refine ⟨dimensionStateThread_four world s1 s2 s3 s4 _ _ _ _, hc4 v1 v2 v3 r4, ⟨[], by simp [hp1, hp2, hp3, hp4]⟩, ?_, ?_⟩
                              · intro k ev hk ex hex
                                cases k with
                                | zero => injection hk with hk; subst hk; rw [he1_ok] at hex; cases hex
                                | succ k =>
                                    cases k with
                                    | zero => injection hk with hk; subst hk; rw [he2_ok] at hex; cases hex
                                    | succ k =>
                                        cases k with
                                        | zero => injection hk with hk; subst hk; rw [he3_ok] at hex; cases hex
                                        | succ k =>
                                            cases k with
                                            | zero =>
                                                injection hk with hk; subst hk
                                                cases r4 with
                                                | ok v4 => rw [he4_ok] at hex; cases hex
                                                | error e4 => rw [he4_err] at hex; injection hex with hex; subst hex; exact ⟨rfl, rfl⟩
                                            | succ k => cases hk
                              · cases r4 with
                                | ok v4 => exact ⟨by simp [hp1, hp2, hp3, hp4], _, rfl, hret v1 v2 v3 (.ok v4)⟩
                                | error e4 => exact ⟨_, rfl, he4_err v1 v2 v3 e4⟩

structure EarlySingleCall (A Out E : Type) where
  argument : A
  reply : Except E Out

def EarlySingleObservation {A Out E W : Type} (input : A) (initial : W)
    (outcome : Option (Except E Out × (W × List (W × W × EarlySingleCall A Out E)))) : Prop :=
  match outcome with
  | none => True
  | some (reply, (final, records)) => records = [(initial, final, ⟨input, reply⟩)]

inductive EarlyChainEvent (A B Out E : Type) where
  | first (argument : A) (reply : Except E B)
  | second (argument : B) (reply : Except E Out)

def earlyChainPhase {A B Out E : Type} : EarlyChainEvent A B Out E → Nat
  | .first _ _ => 0
  | .second _ _ => 1

def earlyChainError {A B Out E : Type} : EarlyChainEvent A B Out E → Option E
  | .first _ (.error error) | .second _ (.error error) => some error
  | _ => none

def earlyChainReturn {A B Out E : Type} : EarlyChainEvent A B Out E → Option (Except E Out)
  | .second _ reply => some reply
  | _ => none

def EarlyChainArguments {A B Out E : Type} (input : A)
    (events : List (EarlyChainEvent A B Out E)) : Prop :=
  ∀ event ∈ events, match event with
    | .first argument _ => argument = input
    | .second argument _ => .first input (.ok argument) ∈ events

/-- Sized forwarding preserves original rank/tuple, one selected call and its
arbitrary result, exception and mutation. Only already-formed rank and tuple
arity invariants are required. Source: base/multidimensional.jl:85. -/
def SizedIntegerForwardObservations : Prop :=
  ∀ (E W I Out : Type) (ops : SizedIntegerForwardOps (DimensionObservationM E W) I Out)
    (rank : I64) (input : List I) (world : W), 0 ≤ rank.val → TupleArity input →
    let observed : SizedIntegerForwardOps
        (DimensionObservationM E (W × List (W × W × EarlySingleCall (I64 × List I) Out E))) I Out := {
      construct := fun actualRank fields => observeDimensionAction
        (ops.construct actualRank fields) (fun reply => ⟨(actualRank, fields), reply⟩) }
    EarlySingleObservation (rank, input) world
      ((constructSizedIntegerOpen observed rank input).run (world, []))

theorem SizedIntegerForwardObservations_proven : SizedIntegerForwardObservations := by
  intro E W I Out ops rank input world _ _
  unfold constructSizedIntegerOpen EarlySingleObservation observeDimensionAction
  simp only [ExceptT.run_mk, List.nil_append]
  cases (ops.construct rank input).run world with
  | none => trivial
  | some _ => rfl

/-- Reflection receives the original type object and :I; eltype receives the
actual field type. Includes abstract/UnionAll metadata, arbitrary errors and
effects through the established Core primitive, with no known-rank premise.
Source: base/multidimensional.jl:109. -/
def CartesianEltypeObservations : Prop :=
  ∀ (E W T F Out : Type) (ops : CartesianEltypeOps (DimensionObservationM E W) T F Out)
    (target : T) (world : W),
    let observed : CartesianEltypeOps
        (DimensionObservationM E (W × List (W × W × EarlyChainEvent (T × String) F Out E))) T F Out := {
      fieldtype := fun type field =>
        observeDimensionAction (ops.fieldtype type field) (.first (type, field))
      eltype := fun field => observeDimensionAction (ops.eltype field) (.second field) }
    EarlySequenceObservation [0, 1] earlyChainPhase earlyChainError earlyChainReturn
      (EarlyChainArguments (target, "I")) world
      ((cartesianEltypeOpen observed target).run (world, []))

theorem cartesianEltypeObservations_proven :
    Models2Group3.CartesianEltypeObservations := by
  intro E W T F Out ops target world
  exact earlySequence_two
    Models2Group3.earlyChainPhase Models2Group3.earlyChainError Models2Group3.earlyChainReturn
    (Models2Group3.EarlyChainArguments (target, "I"))
    (ops.fieldtype target "I") (.first (target, "I"))
    (fun field => ops.eltype field) (fun field => .second field)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (by intro e ev hev; simp only [List.mem_singleton] at hev; subst hev; rfl)
    (by intro x r ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl
        · rfl
        · exact List.mem_cons_self)
    world

/-- Arbitrary replacement and subscript types are admitted. Setindex receives
the original stored tuple and both actual arguments; construction receives
its actual return only after it succeeds. First errors and mutation remain.
Source: base/multidimensional.jl:114. -/
def CartesianReplacementObservations : Prop :=
  ∀ (E W V I R Out : Type)
    (ops : CartesianReplacementOps (DimensionObservationM E W) V I R Out)
    (index : CI) (value : V) (position : I) (world : W), TupleArity index →
    let observed : CartesianReplacementOps
        (DimensionObservationM E
          (W × List (W × W × EarlyChainEvent (CI × V × I) R Out E))) V I R Out := {
      setindex := fun fields replacement subscript => observeDimensionAction
        (ops.setindex fields replacement subscript) (.first (fields, replacement, subscript))
      construct := fun replaced => observeDimensionAction (ops.construct replaced) (.second replaced) }
    EarlySequenceObservation [0, 1] earlyChainPhase earlyChainError earlyChainReturn
      (EarlyChainArguments (index, value, position)) world
      ((replaceCartesianOpen observed index value position).run (world, []))

theorem cartesianReplacementObservations_proven :
    Models2Group3.CartesianReplacementObservations := by
  intro E W V I R Out ops index value position world _
  exact earlySequence_two
    Models2Group3.earlyChainPhase Models2Group3.earlyChainError Models2Group3.earlyChainReturn
    (Models2Group3.EarlyChainArguments (index, value, position))
    (ops.setindex index value position) (.first (index, value, position))
    (fun replaced => ops.construct replaced) (fun replaced => .second replaced)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (by intro e ev hev; simp only [List.mem_singleton] at hev; subst hev; rfl)
    (by intro x r ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl
        · rfl
        · exact List.mem_cons_self)
    world

/-- Closed installed Integer padding/constructor instance. -/
def nativeSizedForwardOps : SizedIntegerForwardOps Result JuliaLean.base.tuple.Index CI where
  construct := Models1Group5.constructSizedIntegers

/-- Original positions are conserved and trailing positions are literal one.
Overlength takes precedence over coordinate conversion; otherwise any failure
is a mathematically unrepresentable field. No implementation is rerun in the
expectation. Source: base/multidimensional.jl:85; base/ntuple.jl:74-85. -/
def NativeSizedIntegerForwardCorrect : Prop :=
  ∀ (rank : I64) (input : List JuliaLean.base.tuple.Index), 0 ≤ rank.val → TupleArity input →
    match constructSizedIntegerOpen nativeSizedForwardOps rank input with
    | .ok fields =>
        (fields.length : Int) = rank.val ∧ (input.length : Int) ≤ rank.val ∧
        ∀ (position : Nat) (value : I64), fields[position]? = some value →
          (match input[position]? with
           | some original => value.val = original.value
           | none => value.val = 1)
    | .error (.argumentError _) => rank.val < (input.length : Int)
    | .error (.inexactError _) =>
        (input.length : Int) ≤ rank.val ∧ ∃ value ∈ input,
          value.value < IntTy.min .i64 ∨ IntTy.max .i64 < value.value
    | .error _ => False

def nativeCartesianEltypeOps : CartesianEltypeOps Result Nat Int64TupleTypeInfo JuliaLean.base.tuple.TupleType where
  fieldtype := fun rank _ => .ok (concreteIndexFieldI rank)
  eltype := fun field => .ok (concreteInt64TupleEltype field)

/-- Known-rank reflection distinguishes Bottom at zero rank from native Int
at every positive rank. The generic companion covers other type metadata.
Source: base/multidimensional.jl:109; base/tuple.jl:279-290. -/
def NativeCartesianEltypeCorrect : Prop :=
  ∀ rank : Nat, (rank : Int) ≤ IntTy.max .i64 →
    cartesianEltypeOpen nativeCartesianEltypeOps rank =
      .ok (if rank = 0 then .bottom else .atom "Int64")

theorem NativeCartesianEltypeCorrect_proven : NativeCartesianEltypeCorrect := by
  intro rank _
  rfl

def nativeCartesianReplacementOps : CartesianReplacementOps Result I64 I64 CI CI where
  setindex := fun fields value index =>
    (JuliaLean.base.tuple.setindexTuple
      (fun f n => (List.range n).map fun k => f (k + 1))
      (fun condition yes no => if condition then yes else no)
      fields value (.integer .i64 index)).mapError Models1Group5.adaptTupleError
  construct := fun fields => Models1Group5.constructTuple (fields.map (.integer .i64))

private theorem nativeCartesianReplacementFields (fields : CI) :
    List.mapM
      (fun x => (JuliaLean.base.tuple.convertIndex x).mapError Models1Group5.adaptTupleError)
      (fields.map (.integer .i64)) = .ok fields := by
  induction fields with
  | nil => rfl
  | cons field fields ih =>
      rw [List.map_cons, List.mapM_cons]
      change (do
        let head ← (.ok field : Except Error I64)
        let tail ← List.mapM
          (fun x => (JuliaLean.base.tuple.convertIndex x).mapError Models1Group5.adaptTupleError)
          (fields.map (.integer .i64))
        pure (head :: tail)) = .ok (field :: fields)
      rw [ih]
      rfl
private theorem nativeCartesianReplacementConstruct (fields : CI) :
    nativeCartesianReplacementOps.construct fields = .ok fields := by
  unfold nativeCartesianReplacementOps Models1Group5.constructTuple cartesianTuple
    Models1Group5.constructIntegers cartesianInner
  exact nativeCartesianReplacementFields fields


/-- Rank is preserved and exactly the requested coordinate is replaced. Only
an invalid one-based index produces BoundsError. All native values and rank
zero are included. Source: base/multidimensional.jl:114; base/tuple.jl:44-64. -/
def NativeCartesianReplacementCorrect : Prop :=
  ∀ (index : CI) (value position : I64), TupleArity index →
    match replaceCartesianOpen nativeCartesianReplacementOps index value position with
    | .ok replaced =>
        1 ≤ position.val ∧ position.val ≤ (index.length : Int) ∧ replaced.length = index.length ∧
        ∀ (k : Nat) (original : I64), index[k]? = some original →
          replaced[k]? = some (if (k : Int) + 1 = position.val then value else original)
    | .error .boundsError => position.val < 1 ∨ (index.length : Int) < position.val
    | .error _ => False
theorem NativeCartesianReplacementCorrect_proven :
    NativeCartesianReplacementCorrect := by
  intro index value position _
  unfold replaceCartesianOpen
  dsimp only [nativeCartesianReplacementOps, cartesianToTuple]
  unfold JuliaLean.base.tuple.setindexTuple
  by_cases valid :
      1 ≤ (JuliaLean.base.tuple.Index.integer .i64 position).value ∧
        (JuliaLean.base.tuple.Index.integer .i64 position).value ≤ index.length
  · rw [if_pos valid]
    have validPosition : 1 ≤ position.val ∧ position.val ≤ index.length := by
      simpa [JuliaLean.base.tuple.Index.value] using valid
    simp only [Except.mapError, adaptTupleError, Bind.bind, Except.bind]
    let replacement := JuliaLean.base.tuple.setindexVarargs
      (fun f n => (List.range n).map fun k => f (k + 1))
      (fun condition yes no => if condition then yes else no)
      value (.integer .i64 position) index
    have constructed :
        Models1Group5.constructTuple (replacement.map (.integer .i64)) = .ok replacement := by
      simpa only [nativeCartesianReplacementOps] using
        nativeCartesianReplacementConstruct replacement
    change (match Models1Group5.constructTuple (replacement.map (.integer .i64)) with
      | .ok replaced =>
          1 ≤ position.val ∧ position.val ≤ (index.length : Int) ∧
            replaced.length = index.length ∧
            ∀ (k : Nat) (original : I64), index[k]? = some original →
              replaced[k]? = some (if (k : Int) + 1 = position.val then value else original)
      | .error .boundsError => position.val < 1 ∨ (index.length : Int) < position.val
      | .error _ => False)
    rw [constructed]
    refine ⟨validPosition.1, validPosition.2, ?_, ?_⟩
    · simp [replacement, JuliaLean.base.tuple.setindexVarargs]
    · intro k original present
      have inRange : k < index.length := (List.getElem?_eq_some_iff.mp present).1
      simp [replacement, JuliaLean.base.tuple.setindexVarargs,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inRange,
        inRange, present]
      rw [show (JuliaLean.base.tuple.Index.integer .i64 position).value =
        position.val from rfl, (List.getElem?_eq_some_iff.mp present).2]
  · rw [if_neg valid]
    simp only [JuliaLean.base.tuple.bounds, Except.mapError, adaptTupleError,
      Bind.bind, Except.bind]
    have invalidPosition : ¬(1 ≤ position.val ∧ position.val ≤ index.length) := by
      simpa [JuliaLean.base.tuple.Index.value] using valid
    by_cases low : position.val < 1
    · exact Or.inl low
    · exact Or.inr (by omega)

inductive EarlyNavigationEvent (A X T R Out E : Type) where
  | axes (array : A) (reply : Except E X)
  | construct (axes : X) (reply : Except E T)
  | indices (iterator : T) (reply : Except E R)
  | next (index : CI) (indices : R) (reply : Except E Out)
  | previous (index : CI) (indices : R) (reply : Except E Out)

def earlyNavigationPhase {A X T R Out E : Type} : EarlyNavigationEvent A X T R Out E → Nat
  | .axes _ _ => 0
  | .construct _ _ => 1
  | .indices _ _ => 2
  | .next _ _ _ | .previous _ _ _ => 3

def earlyNavigationError {A X T R Out E : Type} : EarlyNavigationEvent A X T R Out E → Option E
  | .axes _ (.error error) | .construct _ (.error error) | .indices _ (.error error) => some error
  | .next _ _ (.error error) | .previous _ _ (.error error) => some error
  | _ => none

def earlyNavigationReturn {A X T R Out E : Type} :
    EarlyNavigationEvent A X T R Out E → Option (Except E Out)
  | .next _ _ reply | .previous _ _ reply => some reply
  | _ => none

def EarlyNavigationArguments {A X T R Out E : Type} (forward : Bool) (array : A) (index : CI)
    (events : List (EarlyNavigationEvent A X T R Out E)) : Prop :=
  ∀ event ∈ events, match event with
    | .axes actual _ => actual = array
    | .construct axes _ => .axes array (.ok axes) ∈ events
    | .indices iterator _ => ∃ axes, .construct axes (.ok iterator) ∈ events
    | .next actual indices _ => forward = true ∧ actual = index ∧
        ∃ iterator, .indices iterator (.ok indices) ∈ events
    | .previous actual indices _ => forward = false ∧ actual = index ∧
        ∃ iterator, .indices iterator (.ok indices) ∈ events

def observeEarlyNavigationOps {E W A X T R Out : Type}
    (ops : CartesianNavigationOps (DimensionObservationM E W) A X T R Out) :
    CartesianNavigationOps
      (DimensionObservationM E (W × List (W × W × EarlyNavigationEvent A X T R Out E)))
      A X T R Out where
  axes := fun array => observeDimensionAction (ops.axes array) (.axes array)
  construct := fun axes => observeDimensionAction (ops.construct axes) (.construct axes)
  indices := fun iterator => observeDimensionAction (ops.indices iterator) (.indices iterator)
  next := fun index indices => observeDimensionAction (ops.next index indices) (.next index indices)
  previous := fun index indices => observeDimensionAction (ops.previous index indices) (.previous index indices)

/-- Every AbstractArray dispatch and every actual axes/iterator/property type
is quantified without laws. The four calls form an exact ordered prefix;
each later argument is the earlier actual return. inc receives the original
coordinates and every first error and state update is conserved.
Source: base/multidimensional.jl:159-164. -/
def NextCartesianObservations : Prop :=
  ∀ (E W A X T R Out : Type)
    (ops : CartesianNavigationOps (DimensionObservationM E W) A X T R Out)
    (array : A) (index : CI) (world : W), TupleArity index →
    EarlySequenceObservation [0, 1, 2, 3] earlyNavigationPhase earlyNavigationError
      earlyNavigationReturn (EarlyNavigationArguments true array index) world
      ((nextCartesianOpen (observeEarlyNavigationOps ops) array index).run (world, []))

theorem nextCartesianObservations_proven :
    Models2Group3.NextCartesianObservations := by
  intro E W A X T R Out ops array index world _
  exact earlySequence_four
    Models2Group3.earlyNavigationPhase Models2Group3.earlyNavigationError Models2Group3.earlyNavigationReturn
    (Models2Group3.EarlyNavigationArguments true array index)
    (ops.axes array) (.axes array)
    (fun axes => ops.construct axes) (fun axes => .construct axes)
    (fun _ iterator => ops.indices iterator) (fun _ iterator => .indices iterator)
    (fun _ _ indices => ops.next index indices) (fun _ _ indices => .next index indices)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl)
    (by intro e ev hev; simp only [List.mem_singleton] at hev; subst hev; rfl)
    (by intro x e ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl
        · rfl
        · exact List.mem_cons_self)
    (by intro x y e ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl
        · rfl
        · exact List.mem_cons_self
        · exact ⟨x, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    (by intro x y z r ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl
        · rfl
        · exact List.mem_cons_self
        · exact ⟨x, List.mem_cons_of_mem _ List.mem_cons_self⟩
        · exact ⟨rfl, rfl, y, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
    world

/-- Same complete-domain argument, order, mutation and error protocol, with
dec as the final selected call. No one-based-axis or in-bounds-coordinate
precondition is imposed. Source: base/multidimensional.jl:165-170. -/
def PreviousCartesianObservations : Prop :=
  ∀ (E W A X T R Out : Type)
    (ops : CartesianNavigationOps (DimensionObservationM E W) A X T R Out)
    (array : A) (index : CI) (world : W), TupleArity index →
    EarlySequenceObservation [0, 1, 2, 3] earlyNavigationPhase earlyNavigationError
      earlyNavigationReturn (EarlyNavigationArguments false array index) world
      ((previousCartesianOpen (observeEarlyNavigationOps ops) array index).run (world, []))

theorem previousCartesianObservations_proven :
    Models2Group3.PreviousCartesianObservations := by
  intro E W A X T R Out ops array index world _
  exact earlySequence_four
    Models2Group3.earlyNavigationPhase Models2Group3.earlyNavigationError Models2Group3.earlyNavigationReturn
    (Models2Group3.EarlyNavigationArguments false array index)
    (ops.axes array) (.axes array)
    (fun axes => ops.construct axes) (fun axes => .construct axes)
    (fun _ iterator => ops.indices iterator) (fun _ iterator => .indices iterator)
    (fun _ _ indices => ops.previous index indices) (fun _ _ indices => .previous index indices)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl)
    (by intro e ev hev; simp only [List.mem_singleton] at hev; subst hev; rfl)
    (by intro x e ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl
        · rfl
        · exact List.mem_cons_self)
    (by intro x y e ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl
        · rfl
        · exact List.mem_cons_self
        · exact ⟨x, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    (by intro x y z r ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl
        · rfl
        · exact List.mem_cons_self
        · exact ⟨x, List.mem_cons_of_mem _ List.mem_cons_self⟩
        · exact ⟨rfl, rfl, y, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
    world

/-- A concrete installed Base instance, including actual constructor and
inc/dec recursion, for native ordinal-range axes. -/
def nativeEarlyNavigationOps : CartesianNavigationOps
    RegionResult Region64 Region64 Region64 Region64 CI where
  axes := regionAxes
  construct := regionFromRanges
  indices := pure
  next := incrementIndexStored
  previous := decrementIndexStored

inductive EarlyStepShowEvent (IO R F S L Out E : Type) where
  | first (range : R) (reply : Except E F)
  | step (range : R) (reply : Except E S)
  | length (range : R) (reply : Except E L)
  | print (io : IO) (opening : String) (first : F) (separator1 : String)
      (step : S) (separator2 : String) (length : L) (closing : String) (reply : Except E Out)

def earlyStepShowPhase {IO R F S L Out E : Type} : EarlyStepShowEvent IO R F S L Out E → Nat
  | .first _ _ => 0
  | .step _ _ => 1
  | .length _ _ => 2
  | .print _ _ _ _ _ _ _ _ _ => 3

def earlyStepShowError {IO R F S L Out E : Type} : EarlyStepShowEvent IO R F S L Out E → Option E
  | .first _ (.error error) | .step _ (.error error) | .length _ (.error error) => some error
  | .print _ _ _ _ _ _ _ _ (.error error) => some error
  | _ => none

def earlyStepShowReturn {IO R F S L Out E : Type} :
    EarlyStepShowEvent IO R F S L Out E → Option (Except E Out)
  | .print _ _ _ _ _ _ _ _ reply => some reply
  | _ => none

def EarlyStepShowArguments {IO R F S L Out E : Type} (io : IO) (range : R)
    (events : List (EarlyStepShowEvent IO R F S L Out E)) : Prop :=
  ∀ event ∈ events, match event with
    | .first actual _ | .step actual _ | .length actual _ => actual = range
    | .print actual opening first separator1 step separator2 length closing _ =>
        actual = io ∧ opening = "StepRangeLen(" ∧ separator1 = ", " ∧
        separator2 = ", " ∧ closing = ")" ∧
        .first range (.ok first) ∈ events ∧ .step range (.ok step) ∈ events ∧
        .length range (.ok length) ∈ events

/-- Every IO and StepRangeLen parameter instantiation is admitted, including
custom first/step/length return types. All three argument expressions finish
before the single print; its exact delimiter/value order, original IO,
arbitrary return, mutation and first exception are preserved. An error while
evaluating a range observation cannot print the opening delimiter here.
Source: base/multidimensional.jl:187-190. -/
def CartesianStepShowObservations : Prop :=
  ∀ (E W IO R F S L Out : Type)
    (ops : CartesianStepShowOps (DimensionObservationM E W) IO R F S L Out)
    (io : IO) (range : R) (world : W),
    let observed : CartesianStepShowOps
        (DimensionObservationM E (W × List (W × W × EarlyStepShowEvent IO R F S L Out E)))
        IO R F S L Out := {
      first := fun value => observeDimensionAction (ops.first value) (.first value)
      step := fun value => observeDimensionAction (ops.step value) (.step value)
      length := fun value => observeDimensionAction (ops.length value) (.length value)
      print := fun actual opening first separator1 step separator2 length closing =>
        observeDimensionAction (ops.print actual opening first separator1 step separator2 length closing)
          (.print actual opening first separator1 step separator2 length closing) }
    EarlySequenceObservation [0, 1, 2, 3] earlyStepShowPhase earlyStepShowError
      earlyStepShowReturn (EarlyStepShowArguments io range) world
      ((showCartesianStepOpen observed io range).run (world, []))

theorem cartesianStepShowObservations_proven :
    Models2Group3.CartesianStepShowObservations := by
  intro E W IO R F S L Out ops io range world
  exact earlySequence_four
    Models2Group3.earlyStepShowPhase Models2Group3.earlyStepShowError Models2Group3.earlyStepShowReturn
    (Models2Group3.EarlyStepShowArguments io range)
    (ops.first range) (Models2Group3.EarlyStepShowEvent.first range)
    (fun _ => ops.step range) (fun _ => Models2Group3.EarlyStepShowEvent.step range)
    (fun _ _ => ops.length range) (fun _ _ => Models2Group3.EarlyStepShowEvent.length range)
    (fun f s l => ops.print io "StepRangeLen(" f ", " s ", " l ")")
    (fun f s l => Models2Group3.EarlyStepShowEvent.print io "StepRangeLen(" f ", " s ", " l ")")
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl)
    (by intro e ev hev; simp only [List.mem_singleton] at hev; subst hev; rfl)
    (by intro x e ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl <;> rfl)
    (by intro x y e ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl <;> rfl)
    (by intro x y z r ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl
        · rfl
        · rfl
        · rfl
        · exact ⟨rfl, rfl, rfl, rfl, rfl, List.mem_cons_self,
            List.mem_cons_of_mem _ List.mem_cons_self,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
    world

inductive EarlyScaleEvent (A P N Out E : Type) where
  | multiply (scalar : A) (coordinate : I64) (reply : AccessResult E P)
  | map (scalar : A) (coordinates : CI) (reply : AccessResult E (Sum (List P) N))
  | splat (head : P) (tail : N) (reply : AccessResult E (List P))
  | construct (rank : I64) (mapped : Sum (List P) N) (reply : AccessResult E Out)
  | left (scalar : A) (coordinates : CI) (reply : AccessResult E Out)

def earlyScaleMapEvent {A P N Out E : Type} :
    EarlyScaleEvent A P N Out E → Option (MapQueryEvent E I64 P N)
  | .multiply _ coordinate reply => some (.element coordinate reply)
  | .map _ coordinates reply => some (.selected coordinates reply)
  | .splat head tail reply => some (.splat head tail reply)
  | _ => none

def earlyScaleConstructEvent {A P N Out E : Type} :
    EarlyScaleEvent A P N Out E → Option (I64 × Sum (List P) N × AccessResult E Out)
  | .construct rank mapped reply => some (rank, mapped, reply)
  | _ => none

def observeEarlyScaleOps {W E A P N Out : Type}
    (ops : CartesianScaleOps (AccessEffects W E) A P N Out) :
    CartesianScaleOps
      (AccessEffects (W × List (W × W × EarlyScaleEvent A P N Out E)) E) A P N Out where
  multiply := fun scalar coordinate =>
    observeAccessAction (ops.multiply scalar coordinate) (.multiply scalar coordinate)
  selectedMap := fun scalar _ coordinates =>
    (ops.selectedMap scalar (ops.multiply scalar) coordinates).map fun action =>
      observeAccessAction action (.map scalar coordinates)
  applyIterateOther := fun head tail =>
    observeAccessAction (ops.applyIterateOther head tail) (.splat head tail)
  construct := fun rank mapped => observeAccessAction (ops.construct rank mapped) (.construct rank mapped)
  selectedLeft := fun scalar coordinates =>
    (ops.selectedLeft scalar coordinates).map fun action =>
      observeAccessAction action (.left scalar coordinates)

/-- The empty captured-function case may have selected map dispatch; all
nonempty tuple shapes use the independent positional map protocol. -/
def EarlyScaleMapObservation {W E A P N Out : Type}
    (ops : CartesianScaleOps (AccessEffects W E) A P N Out) (scalar : A) (index : CI)
    (initial final : W) (reply : AccessResult E (Sum (List P) N))
    (records : List (W × W × MapQueryEvent E I64 P N)) : Prop :=
  if index.isEmpty then
    match ops.selectedMap scalar (ops.multiply scalar) index with
    | none => records = [] ∧ final = initial ∧ reply = .ok (.inl [])
    | some _ => records = [(initial, final, .selected index reply)]
  else MapQueryTerminal {
    element := ops.multiply scalar
    selected := ops.selectedMap scalar
    applyIterateOther := ops.applyIterateOther } index initial final reply records

/-- Products are left-multiplications with the original scalar. The whole
mapping result, including a selected non-Tuple, reaches the constructor only
after map succeeds. Rank is the original rank; no derived value is coerced.
This invariant observes call data instead of executing multiplication or
construction to synthesize an expected result. -/
def EarlyScaleTerminal {W E A P N Out : Type}
    (ops : CartesianScaleOps (AccessEffects W E) A P N Out) (scalar : A) (index : CI)
    (initial final : W) (reply : AccessResult E Out)
    (records : List (W × W × EarlyScaleEvent A P N Out E)) : Prop :=
  let events := records.map (fun record => record.2.2)
  let mapped := records.filterMap fun record =>
    (earlyScaleMapEvent record.2.2).map fun event => (record.1, record.2.1, event)
  let constructors := records.filterMap fun record =>
    (earlyScaleConstructEvent record.2.2).map fun call => (record.1, record.2.1, call)
  AccessStateThread initial final records ∧
  (∀ event ∈ events, match event with
    | .multiply actual _ _ | .map actual _ _ => actual = scalar
    | .left _ _ _ => False
    | _ => True) ∧
  (events.map (fun event => match event with | .construct _ _ _ => 1 | _ => 0)) =
    List.replicate mapped.length 0 ++ List.replicate constructors.length 1 ∧
  match constructors with
  | [] => ∃ error, reply = .error error ∧
      EarlyScaleMapObservation ops scalar index initial final (.error error) mapped
  | [(before, after, rank, values, result)] =>
      rank.val = (index.length : Int) ∧ after = final ∧ reply = result ∧
      EarlyScaleMapObservation ops scalar index initial before (.ok values) mapped
  | _ => False

/-- Full constructible-rank, arbitrary Integer subtype and open product/map
result domain. Preserves source order, captured scalar/coordinate argument
order, selected suffix dataflow, constructor rank, arbitrary return, first
error and every state update. Source: base/multidimensional.jl:138. -/
def CartesianScaleLeftObservations : Prop :=
  ∀ (W E A P N Out : Type) (ops : CartesianScaleOps (AccessEffects W E) A P N Out)
    (scalar : A) (index : CI) (world : W), TupleArity index →
    match accessRun (scaleCartesianLeftOpen (observeEarlyScaleOps ops) scalar index) (world, []) with
    | none => True
    | some (reply, (final, records)) => EarlyScaleTerminal ops scalar index world final reply records

/-- Right multiplication calls left multiplication with the scalar first.
A selected override is one atomic call retaining its actual arbitrary return
and state; otherwise the complete map/constructor protocol applies.
Source: base/multidimensional.jl:139. -/
def CartesianScaleRightObservations : Prop :=
  ∀ (W E A P N Out : Type) (ops : CartesianScaleOps (AccessEffects W E) A P N Out)
    (scalar : A) (index : CI) (world : W), TupleArity index →
    match accessRun (scaleCartesianRightOpen (observeEarlyScaleOps ops) index scalar) (world, []) with
    | none => True
    | some (reply, (final, records)) =>
        match ops.selectedLeft scalar index with
        | some _ => records = [(world, final, .left scalar index reply)]
        | none => EarlyScaleTerminal ops scalar index world final reply records

def nativeEarlyScaleOps : CartesianScaleOps Result I64 I64 Empty CI where
  multiply := fun scalar coordinate => .ok (JuliaLean.base.int.mul scalar coordinate)
  applyIterateOther := fun _ impossible => nomatch impossible
  construct := fun rank mapped => match mapped with
    | .inl fields => constructSizedIntegers rank (fields.map (.integer .i64))
    | .inr impossible => nomatch impossible

/-- Native scaling conserves rank and multiplies each original coordinate
modulo 2^64 in both operand orders, including overflowing products and rank
zero. The expected congruence is mathematical and independent of the map or
machine multiplication implementation. Source: base/multidimensional.jl:138-139. -/
def NativeCartesianScaleConservation : Prop :=
  ∀ (scalar : I64) (index : CI), TupleArity index →
    ∃ (output : CI),
      scaleCartesianLeftOpen nativeEarlyScaleOps scalar index = .ok output ∧
      scaleCartesianRightOpen nativeEarlyScaleOps index scalar = .ok output ∧
      output.length = index.length ∧
      ∀ (position : Nat) (original : I64), index[position]? = some original →
        ∃ (returned : I64), output[position]? = some returned ∧
          (returned.val - scalar.val * original.val) % (2 ^ 64 : Int) = 0

inductive EarlyMixedEvent (I V O E : Type) where
  | integerTuple (input : I) (reply : AccessResult E (MixedConstructorValue I V))
  | otherTuple (input : V) (reply : AccessResult E (MixedConstructorValue I V))
  | flatten (input : List (MixedConstructorValue I V)) (reply : AccessResult E (MixedConstructorValue I V))
  | splat (iterator : MixedConstructorValue I V) (arguments : List (MixedConstructorValue I V))
      (reply : AccessResult E (MixedConstructorValue I V))
  | construct (input : MixedConstructorValue I V) (reply : AccessResult E (Sum CI O))
  | varargs (input : List (MixedConstructorArgument I)) (reply : AccessResult E (Sum CI O))

def observeEarlyMixedOps {W E I V O : Type}
    (ops : MixedConstructionOps (AccessEffects W E) I V O) :
    MixedConstructionOps
      (AccessEffects (W × List (W × W × EarlyMixedEvent I V O E)) E) I V O where
  integerTuple := fun value => observeAccessAction (ops.integerTuple value) (.integerTuple value)
  otherTuple := fun value => observeAccessAction (ops.otherTuple value) (.otherTuple value)
  selectedFlatten := fun input => (ops.selectedFlatten input).map fun action =>
    observeAccessAction action (.flatten input)
  applyIterate := fun iterator arguments =>
    observeAccessAction (ops.applyIterate iterator arguments) (.splat iterator arguments)
  coreTuple := ops.coreTuple
  baseIterate := ops.baseIterate
  construct := fun input => observeAccessAction (ops.construct input) (.construct input)
  selectedVarargs := fun input => (ops.selectedVarargs input).map fun action =>
    observeAccessAction action (.varargs input)

def earlyMixedIntegers {I : Type} (input : List (MixedConstructorArgument I)) : List I :=
  input.filterMap fun value => match value with | .integer value => some value | _ => none

def earlyMixedTupleCalls {I V O E : Type} (events : List (EarlyMixedEvent I V O E)) :
    List (I × AccessResult E (MixedConstructorValue I V)) :=
  events.filterMap fun event => match event with
    | .integerTuple value reply => some (value, reply)
    | _ => none

def earlyMixedFlattenCalls {I V O E : Type} (events : List (EarlyMixedEvent I V O E)) :
    List (List (MixedConstructorValue I V) × AccessResult E (MixedConstructorValue I V)) :=
  events.filterMap fun event => match event with
    | .flatten input reply => some (input, reply)
    | _ => none

def earlyMixedSplats {I V O E : Type} (events : List (EarlyMixedEvent I V O E)) :
    List (MixedConstructorValue I V × List (MixedConstructorValue I V) × AccessResult E (MixedConstructorValue I V)) :=
  events.filterMap fun event => match event with
    | .splat iterator arguments reply => some (iterator, arguments, reply)
    | _ => none

def earlyMixedConstructors {I V O E : Type} (events : List (EarlyMixedEvent I V O E)) :
    List (MixedConstructorValue I V × AccessResult E (Sum CI O)) :=
  events.filterMap fun event => match event with
    | .construct value reply => some (value, reply)
    | _ => none

def earlyMixedError {I V O E : Type} : EarlyMixedEvent I V O E → Option (Sum Error E)
  | .integerTuple _ (.error error) | .otherTuple _ (.error error) => some error
  | .flatten _ (.error error) | .splat _ _ (.error error) => some error
  | .construct _ (.error error) | .varargs _ (.error error) => some error
  | _ => none

/-- Successful original-field Tuple replies are related by position. Known
CartesianIndex fields are observed through their immutable native tuple;
Integer replies are the actual dispatched returns, without any value law. -/
def earlyMixedTupleAt {I V O E : Type} (input : List (MixedConstructorArgument I))
    (events : List (EarlyMixedEvent I V O E)) (position : Nat) :
    Option (MixedConstructorValue I V) :=
  match input[position]? with
  | none => none
  | some (.cartesian fields) => some (.tuple (fields.map MixedConstructorValue.native))
  | some (.integer _) =>
      match (earlyMixedTupleCalls events)[(earlyMixedIntegers (input.take position)).length]? with
      | some (_, .ok value) => some value
      | _ => none

/-- The complete native-output relation is positional and makes no call to
a constructor, map, conversion or model. It covers zero rank as well. -/
def EarlyMixedNativeOutput {I V : Type} (value : MixedConstructorValue I V) (output : CI) : Prop :=
  match value with
  | .native field => output = [field]
  | .cartesian fields => output = fields
  | .tuple fields => fields.length = output.length ∧
      ∀ (position : Nat) (field : I64), output[position]? = some field → fields[position]? = some (MixedConstructorValue.native field : MixedConstructorValue I V)
  | _ => False

/-- Final construction conserves native fields directly; other actual result
types make one open constructor call with the precise flatten return. -/
def EarlyMixedFinishObservation {I V O E : Type} (value : MixedConstructorValue I V)
    (constructors : List (MixedConstructorValue I V × AccessResult E (Sum CI O)))
    (reply : AccessResult E (Sum CI O)) : Prop :=
  (∃ output, EarlyMixedNativeOutput value output ∧ constructors = [] ∧ reply = .ok (.inl output)) ∨
  (¬ (∃ output, EarlyMixedNativeOutput value output)) ∧ constructors = [(value, reply)]

/-- Right-to-left splats consume the preceding head's actual Tuple result
and the immediately preceding tail result. The initial tail is either the
last original field or an actual selected suffix result. -/
def EarlyMixedSplatArguments {W E I V O : Type}
    (ops : MixedConstructionOps (AccessEffects W E) I V O)
    (input : List (MixedConstructorArgument I)) (events : List (EarlyMixedEvent I V O E)) : Prop :=
  let selected := earlyMixedFlattenCalls events
  let splats := earlyMixedSplats events
  let depth := match selected with | [(suffix, _)] => input.length - suffix.length | _ => input.length
  ∀ position iterator arguments reply, splats[position]? = some (iterator, arguments, reply) →
    ∃ head tail,
      earlyMixedTupleAt input events (if selected.isEmpty then input.length - 2 - position
        else depth - 1 - position) = some head ∧
      iterator = ops.baseIterate ∧ arguments = [ops.coreTuple, head, tail] ∧
      (if position = 0 then
        if selected.isEmpty then earlyMixedTupleAt input events (input.length - 1) = some tail
        else ∃ suffix, selected = [(suffix, .ok tail)]
       else ∃ previousIterator previousArguments,
         splats[position - 1]? = some (previousIterator, previousArguments, .ok tail))

/-- Reconstruct only the last observed return value, with the empty and
singleton known cases handled positionally. No model operation is rerun. -/
def earlyMixedFlattenReturn {I V O E : Type} (input : List (MixedConstructorArgument I))
    (events : List (EarlyMixedEvent I V O E)) : Option (MixedConstructorValue I V) :=
  match (earlyMixedSplats events).getLast? with
  | some (_, _, .ok value) => some value
  | some (_, _, .error _) => none
  | none => match (earlyMixedFlattenCalls events).getLast? with
      | some (_, .ok value) => some value
      | some (_, .error _) => none
      | none => if input.isEmpty then some (.tuple []) else earlyMixedTupleAt input events 0

/-- Full-domain flatten/construction trace invariant. Integer Tuple calls
form the original prefix; a selected flatten receives an exact original
suffix, and recursive splats unwind afterward. Native fields are conserved;
unknown returned types retain the actual constructor return/error. -/
def EarlyMixedTerminal {W E I V O : Type}
    (ops : MixedConstructionOps (AccessEffects W E) I V O)
    (input : List (MixedConstructorArgument I)) (initial final : W)
    (reply : AccessResult E (Sum CI O)) (records : List (W × W × EarlyMixedEvent I V O E)) : Prop :=
  let events := records.map (fun record => record.2.2)
  let tuples := earlyMixedTupleCalls events
  let selected := earlyMixedFlattenCalls events
  let splats := earlyMixedSplats events
  let constructors := earlyMixedConstructors events
  AccessStateThread initial final records ∧
  (tuples.map Prod.fst).IsPrefix (earlyMixedIntegers input) ∧ selected.length ≤ 1 ∧
  constructors.length ≤ 1 ∧ splats.length ≤ input.length - 1 ∧
  events = (tuples.map fun call => .integerTuple call.1 call.2) ++
    (selected.map fun call => .flatten call.1 call.2) ++
    (splats.map fun call => .splat call.1 call.2.1 call.2.2) ++
    (constructors.map fun call => .construct call.1 call.2) ∧
  (∀ suffix result, selected = [(suffix, result)] →
    ∃ depth, depth < input.length ∧
      suffix = (input.map mixedConstructorInputValue).drop depth ∧
      tuples.map Prod.fst = earlyMixedIntegers (input.take depth)) ∧
  EarlyMixedSplatArguments ops input events ∧
  (∀ event ∈ events, ∀ error, earlyMixedError event = some error →
    events.getLast? = some event ∧ reply = .error error) ∧
  (match reply with
   | .error error => ∃ event, events.getLast? = some event ∧ earlyMixedError event = some error
   | .ok _ =>
       (∀ event ∈ events, earlyMixedError event = none) ∧
       (match selected with
        | [] => tuples.map Prod.fst = earlyMixedIntegers input ∧ splats.length = input.length - 1
        | [(suffix, _)] => splats.length = input.length - suffix.length
        | _ => False) ∧
       ∃ flattened, earlyMixedFlattenReturn input events = some flattened ∧
         EarlyMixedFinishObservation flattened constructors reply) ∧
  (∀ value result, constructors = [(value, result)] →
    earlyMixedFlattenReturn input events = some value ∧
    EarlyMixedFinishObservation value constructors reply)

def EarlyMixedInputBounded {I : Type} (input : List (MixedConstructorArgument I)) : Prop :=
  TupleArity input ∧ ∀ value ∈ input, match value with
    | .cartesian fields => TupleArity fields
    | .integer _ => True

/-- All Integer subtypes and already formed CartesianIndex arguments, custom
Tuple and flatten methods, non-Tuple successful returns, state mutation,
arbitrary errors and divergence. Known Tuple(CartesianIndex) and native
constructor paths remain concrete. Source: base/multidimensional.jl:89. -/
def MixedConstructorObservations : Prop :=
  ∀ (W E I V O : Type) (ops : MixedConstructionOps (AccessEffects W E) I V O)
    (input : List (MixedConstructorArgument I)) (world : W), EarlyMixedInputBounded input →
    match accessRun (constructMixedOpen (observeEarlyMixedOps ops) input) (world, []) with
    | none => True
    | some (reply, (final, records)) => EarlyMixedTerminal ops input world final reply records

/-- Tuple forwarding preserves its exact stored arguments. A selected vararg
method is one call. The default mixed path obeys the flatten invariant; the
all-Integer path forwards the original tuple directly without extra Tuple
calls. Rank zero closes to the concrete empty native constructor.
Source: base/multidimensional.jl:93. -/
def MixedTupleConstructorObservations : Prop :=
  ∀ (W E I V O : Type) (ops : MixedConstructionOps (AccessEffects W E) I V O)
    (input : List (MixedConstructorArgument I)) (world : W), EarlyMixedInputBounded input →
    match accessRun (constructMixedTupleOpen (observeEarlyMixedOps ops) input) (world, []) with
    | none => True
    | some (reply, (final, records)) =>
        let values : List (MixedConstructorValue I V) := input.map mixedConstructorInputValue
        match (if mixedConstructorHasOpen values then ops.selectedVarargs input else none) with
        | some _ => records = [(world, final, .varargs input reply)]
        | none =>
            if input.any (fun value => match value with | .cartesian _ => true | _ => false) then
              EarlyMixedTerminal ops input world final reply records
            else if input.isEmpty then records = [] ∧ final = world ∧ reply = .ok (.inl [])
            else records = [(world, final, .construct (.tuple values) reply)]

/-- Native AbstractArray instantiation closes axes, construction and all
inc/dec recursion. Every representable native axis tuple and original index
of the same rank retains its rank, including empty axes and out-of-bounds
coordinates. Neither nextind nor prevind validates the starting coordinate.
Source: base/multidimensional.jl:159-170,459-486. -/
def NativeNavigationRankConservation : Prop :=
  ∀ (array : Region64) (index : CI), TupleArity array → index.length = array.length →
    (∀ axis ∈ array, RangeDependencies.RangeConstructible axis) →
    ∃ next previous,
      nextCartesianOpen nativeEarlyNavigationOps array index = .ok next ∧
      previousCartesianOpen nativeEarlyNavigationOps array index = .ok previous ∧
      next.length = index.length ∧ previous.length = index.length

theorem nativeNavigationRankConservation_proven :
    Models2Group3.NativeNavigationRankConservation := by
  intro array index harity hlen hconst
  have ha : Models1Group5.RegionDomain array := ⟨harity, hconst⟩
  have haxes := Models1Group5.Topic9.ctor7_axes_run
    Models1Group5.Topic9.scalar7_range_count array ha.2
  have hg := Models1Group5.Topic9.ctor7_axes_geometry
    Models1Group5.Topic9.scalar7_range_count array ha.2
  have hlenAxes : (Models1Group5.Topic9.ctor7_machineAxes array).length = index.length := by
    rw [hg.1, hlen.symm]
  obtain ⟨_, nextRes, hinc, hnextGeo⟩ :=
    Models1Group5.Topic9.nav7_increment index (Models1Group5.Topic9.ctor7_machineAxes array) hlenAxes
  obtain ⟨_, prevRes, hdec, hprevGeo⟩ :=
    Models1Group5.Topic9.nav7_decrement index (Models1Group5.Topic9.ctor7_machineAxes array) hlenAxes
  refine ⟨nextRes, prevRes, ?_, ?_, hnextGeo.1, hprevGeo.1⟩
  · unfold Models2Group3.nextCartesianOpen Models2Group3.nativeEarlyNavigationOps
      Models1Group5.regionFromRanges Models1Group5.incrementIndexStored cartesianToTuple
    dsimp only
    rw [haxes]
    simp only [List.map_id_fun, id_eq, Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [hinc]
  · unfold Models2Group3.previousCartesianOpen Models2Group3.nativeEarlyNavigationOps
      Models1Group5.regionFromRanges Models1Group5.decrementIndexStored cartesianToTuple
    dsimp only
    rw [haxes]
    simp only [List.map_id_fun, id_eq, Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [hdec]

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean.Registry

def entriesModels2Group3EarlyRecovered : List Entry := [
  { id := "multidimensional-sized-integer-forward-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["CartesianIndex{N}(index::Integer...)"],
    statement := "Sized Integer varargs forward the original rank and complete tuple once, preserving the selected constructor's arbitrary return, first exception and mutation.",
    source := "base/multidimensional.jl:85", status := .proven,
    prop := ``Models2Group3.SizedIntegerForwardObservations, thm := some ``Models2Group3.SizedIntegerForwardObservations_proven,
    notes := "All Integer subtypes, constructible tuple lengths and already-formed native nonnegative ranks; no constructor law assumed." },
  { id := "multidimensional-sized-integer-native-padding", juliaFile := "base/multidimensional.jl",
    juliaFns := ["CartesianIndex{N}(index::Integer...)"],
    statement := "The installed native constructor preserves original coordinate values, pads only with one, checks overlength before conversion and reports unrepresentable fields with InexactError.",
    source := "base/multidimensional.jl:85; base/ntuple.jl:74-85", status := .todo,
    prop := ``Models2Group3.NativeSizedIntegerForwardCorrect, thm := none,
    notes := "Concrete Base instantiation complements the all-dispatch effects property." },
  { id := "multidimensional-mixed-constructor-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["CartesianIndex(index::Union{Integer, CartesianIndex}...)"],
    statement := "Mixed construction converts Integer fields in source order, retains known CartesianIndex fields, delegates only exact original flatten suffixes, splats actual replies from right to left, and constructs only after flatten succeeds. Native result fields are conserved; arbitrary open constructor returns, errors and state are retained.",
    source := "base/multidimensional.jl:89-92", status := .todo,
    prop := ``Models2Group3.MixedConstructorObservations, thm := none,
    notes := "Covers every MixedConstructionOps helper and the actual flatten recursion, including selected non-Tuple returns. Existing Core applyIterate boundary is preserved." },
  { id := "multidimensional-mixed-tuple-forward-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["CartesianIndex(index::Tuple{Vararg{Union{Integer, CartesianIndex}}})"],
    statement := "Tuple forwarding splats precisely its original fields, preserves a selected vararg method atomically, selects the actual mixed body when needed, and forwards all-Integer tuples without spurious Tuple conversions; rank zero returns the concrete empty CartesianIndex.",
    source := "base/multidimensional.jl:93", status := .todo,
    prop := ``Models2Group3.MixedTupleConstructorObservations, thm := none,
    notes := "Full source union domain, original identities, arbitrary output types, errors, mutation and divergence." },
  { id := "multidimensional-cartesian-eltype-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["eltype(::Type{T}) where {T<:CartesianIndex}"],
    statement := "Reflection receives the original type object and field symbol I before eltype receives its actual returned field type. The ordered calls preserve arbitrary metadata, output, first errors and mutation.",
    source := "base/multidimensional.jl:109; base/boot.jl:fieldtype", status := .proven,
    prop := ``Models2Group3.CartesianEltypeObservations, thm := some ``Models2Group3.cartesianEltypeObservations_proven,
    notes := "Retains full abstract/UnionAll type metadata via the existing CoreOps.fieldtype primitive projection; no concrete-rank restriction." },
  { id := "multidimensional-cartesian-eltype-native", juliaFile := "base/multidimensional.jl",
    juliaFns := ["eltype(::Type{T}) where {T<:CartesianIndex}"],
    statement := "Known-rank CartesianIndex type reflection gives Bottom for zero rank and Int64 for every positive constructible rank.",
    source := "base/multidimensional.jl:109; base/tuple.jl:279-290", status := .proven,
    prop := ``Models2Group3.NativeCartesianEltypeCorrect, thm := some ``Models2Group3.NativeCartesianEltypeCorrect_proven,
    notes := "Uses installed concreteIndexFieldI and concreteInt64TupleEltype." },
  { id := "multidimensional-cartesian-replacement-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["Base.setindex(x::CartesianIndex,i,j)"],
    statement := "Replacement passes the original stored tuple and actual replacement/subscript to setindex, then passes its actual returned object to construction, preserving first exceptions, arbitrary return and mutation.",
    source := "base/multidimensional.jl:114", status := .proven,
    prop := ``Models2Group3.CartesianReplacementObservations, thm := some ``Models2Group3.cartesianReplacementObservations_proven,
    notes := "Full Any replacement/subscript domain and unrestricted dispatched result type." },
  { id := "multidimensional-cartesian-replacement-native", juliaFile := "base/multidimensional.jl",
    juliaFns := ["Base.setindex(x::CartesianIndex,i,j)"],
    statement := "Native replacement preserves rank and every unselected coordinate; it changes exactly the requested one-based position and throws BoundsError exactly outside the stored tuple.",
    source := "base/multidimensional.jl:114; base/tuple.jl:44-64", status := .proven,
    prop := ``Models2Group3.NativeCartesianReplacementCorrect,
    thm := some ``Models2Group3.NativeCartesianReplacementCorrect_proven,
    notes := "Concrete installed tuple setindex/constructor composition, full native value domain including rank zero." },
  { id := "multidimensional-cartesian-scale-left-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["(*)(a::Integer, index::CartesianIndex{N})"],
    statement := "Scaling maps the actual scalar as the left operand in original coordinate order, preserves selected map and suffix results, and passes the complete map return and original rank to construction only after mapping succeeds.",
    source := "base/multidimensional.jl:138; base/tuple.jl:358-401", status := .todo,
    prop := ``Models2Group3.CartesianScaleLeftObservations, thm := none,
    notes := "All custom Integer, product/map result, state/error domains. Covers real shared tuple traversal; selected map receives the actual captured function." },
  { id := "multidimensional-cartesian-scale-right-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["(*)(index::CartesianIndex, a::Integer)"],
    statement := "Right scaling forwards scalar then index to left scaling, preserving a selected override atomically or the complete explicit map/construction protocol.",
    source := "base/multidimensional.jl:139", status := .todo,
    prop := ``Models2Group3.CartesianScaleRightObservations, thm := none,
    notes := "No commutativity or other correctness law is assumed for custom Integer methods." },
  { id := "multidimensional-cartesian-scale-native-conservation", juliaFile := "base/multidimensional.jl",
    juliaFns := ["(*)(a::Integer, index::CartesianIndex{N})", "(*)(index::CartesianIndex, a::Integer)"],
    statement := "Both native scaling operand orders conserve rank and each output coordinate is congruent modulo 2^64 to the scalar times its original coordinate, including overflow and zero rank.",
    source := "base/multidimensional.jl:138-139; base/int.jl:90", status := .todo,
    prop := ``Models2Group3.NativeCartesianScaleConservation, thm := none,
    notes := "Concrete installed int.mul and sized constructor; mathematical congruence independent of the implementation." },
  { id := "multidimensional-next-cartesian-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["Base.nextind(a::AbstractArray{<:Any,N}, i::CartesianIndex{N})"],
    statement := "nextind evaluates axes, constructs its actual iterator, reads its actual indices property and calls inc with the original coordinates, preserving ordered argument dataflow, first errors, arbitrary results and mutation.",
    source := "base/multidimensional.jl:159-164", status := .proven,
    prop := ``Models2Group3.NextCartesianObservations, thm := some ``Models2Group3.nextCartesianObservations_proven,
    notes := "Unknown AbstractArray and every downstream returned type use the literal dispatch-parameter rule; no one-based indexing premise." },
  { id := "multidimensional-previous-cartesian-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["Base.prevind(a::AbstractArray{<:Any,N}, i::CartesianIndex{N})"],
    statement := "prevind evaluates axes, constructs its actual iterator, reads its actual indices property and calls dec with the original coordinates, preserving ordered argument dataflow, first errors, arbitrary results and mutation.",
    source := "base/multidimensional.jl:165-170", status := .proven,
    prop := ``Models2Group3.PreviousCartesianObservations, thm := some ``Models2Group3.previousCartesianObservations_proven,
    notes := "Full constructible-rank and arbitrary coordinate domain; selected callees need no correctness laws." },
  { id := "multidimensional-navigation-native-rank", juliaFile := "base/multidimensional.jl",
    juliaFns := ["Base.nextind", "Base.prevind"],
    statement := "The closed native ordinal-range AbstractArray instance preserves the original rank through both nextind and prevind, including empty axes and arbitrary in-bounds or out-of-bounds coordinates.",
    source := "base/multidimensional.jl:159-170,459-486", status := .proven,
    prop := ``Models2Group3.NativeNavigationRankConservation, thm := some ``Models2Group3.nativeNavigationRankConservation_proven,
    notes := "Concrete axes, region constructor and true installed inc/dec recursion; representable native axes and equal ranks are actual representation/type invariants." },
  { id := "multidimensional-cartesian-step-show-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["show(io::IO, r::StepRangeLen{<:CartesianIndex})"],
    statement := "StepRangeLen display evaluates first, step and length before one print call, whose arguments retain the original IO, exact delimiters and actual observation results. The first exception, all mutation and the print return are preserved.",
    source := "base/multidimensional.jl:187-190", status := .proven,
    prop := ``Models2Group3.CartesianStepShowObservations, thm := some ``Models2Group3.cartesianStepShowObservations_proven,
    notes := "All IO and open StepRangeLen parameter types; argument-evaluation failure cannot emit this call's opening delimiter." }
]

end JuliaLean.Proofs.base.multidimensional
