import JuliaLean.Proofs.base.intfuncs

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

open JuliaLean
open JuliaLean.base.intfuncs.Models2Group16

private theorem batchP2_tests_append {Ty V : Type} (left right : List (Pow2Event Ty V)) :
    pow2TestInputs (left ++ right) = pow2TestInputs left ++ pow2TestInputs right := by
  exact List.filterMap_append

private theorem batchP2_negative_append {Ty V : Type} (left right : List (Pow2Event Ty V)) :
    pow2NegativeTests (left ++ right) = pow2NegativeTests left ++ pow2NegativeTests right := by
  exact List.filterMap_append

private theorem batchP2_inputs_append {Ty V : Type} (kind : Pow2Call)
    (left right : List (Pow2Event Ty V)) :
    pow2CallInputs kind (left ++ right) = pow2CallInputs kind left ++ pow2CallInputs kind right := by
  exact List.filterMap_append

private theorem batchP2_outputs_append {Ty V : Type} (kind : Pow2Call)
    (left right : List (Pow2Event Ty V)) :
    pow2CallOutputs kind (left ++ right) = pow2CallOutputs kind left ++ pow2CallOutputs kind right := by
  exact List.filterMap_append

private theorem batchP2_restored_append {Ty V : Type} (left right : List (Pow2Event Ty V)) :
    pow2ReinterpretTypes (left ++ right) = pow2ReinterpretTypes left ++ pow2ReinterpretTypes right := by
  exact List.filterMap_append

private theorem batchP2_errors_append {Ty V : Type} (left right : List (Pow2Event Ty V)) :
    (left ++ right).filterMap pow2EventError =
      left.filterMap pow2EventError ++ right.filterMap pow2EventError := by
  exact List.filterMap_append

private theorem batchP2_tests_singleton {Ty V : Type} (event : Pow2Event Ty V) :
    pow2TestInputs [event] = match event with | .test value _ _ => [value] | _ => [] := by
  cases event <;> rfl

private theorem batchP2_negative_singleton {Ty V : Type} (event : Pow2Event Ty V) :
    pow2NegativeTests [event] =
      match event with | .test value _ (.ok true) => [value] | _ => [] := by
  cases event with
  | test value zero result => cases result with
    | error error => rfl
    | ok value => cases value <;> rfl
  | call operation arguments literal result => rfl
  | reinterpret type value result => rfl

private theorem batchP2_inputs_singleton {Ty V : Type} (kind : Pow2Call)
    (event : Pow2Event Ty V) :
    pow2CallInputs kind [event] = match event with
      | .call operation arguments _ _ => if operation = kind then [arguments] else []
      | _ => [] := by
  cases event with
  | test value zero result => rfl
  | call operation arguments literal result =>
      by_cases h : operation = kind <;> simp [pow2CallInputs, h]
  | reinterpret type value result => rfl

private theorem batchP2_outputs_singleton {Ty V : Type} (kind : Pow2Call)
    (event : Pow2Event Ty V) :
    pow2CallOutputs kind [event] = match event with
      | .call operation _ _ (.ok value) => if operation = kind then [value] else []
      | _ => [] := by
  cases event with
  | test value zero result => rfl
  | call operation arguments literal result =>
      cases result with
      | error error => rfl
      | ok value => by_cases h : operation = kind <;> simp [pow2CallOutputs, h]
  | reinterpret type value result => rfl

private theorem batchP2_outputs_other {Ty V : Type} (kind operation : Pow2Call)
    (trace : List (Pow2Event Ty V)) (arguments : List V) (literal : Option JInt64)
    (outcome : Except JuliaLean.base.io.Error V) (different : operation ≠ kind) :
    pow2CallOutputs kind (trace ++ [.call operation arguments literal outcome]) =
      pow2CallOutputs kind trace := by
  cases outcome <;> simp [pow2CallOutputs, List.filterMap_append, different]

private theorem batchP2_restored_singleton {Ty V : Type} (event : Pow2Event Ty V) :
    pow2ReinterpretTypes [event] = match event with | .reinterpret type _ _ => [type] | _ => [] := by
  cases event <;> rfl

private theorem batchP2_errors_singleton {Ty V : Type} (event : Pow2Event Ty V) :
    [event].filterMap pow2EventError = match pow2EventError event with
      | some error => [error]
      | none => [] := by
  cases h : pow2EventError event <;> simp [h]

private def batchP2NoRestore {Ty V : Type} (trace : List (Pow2Event Ty V)) : Prop :=
  pow2ReinterpretTypes trace = []

private def batchP2NoEnter {Ty V : Type} (trace : List (Pow2Event Ty V)) : Prop :=
  pow2TestInputs trace = [] ∧ pow2CallInputs .toUnsigned trace = []

private theorem batchP2_noEnter_append {Ty V : Type} (left right : List (Pow2Event Ty V))
    (hl : batchP2NoEnter left) (hr : batchP2NoEnter right) : batchP2NoEnter (left ++ right) := by
  exact ⟨by rw [batchP2_tests_append, hl.1, hr.1]; rfl,
    by rw [batchP2_inputs_append, hl.2, hr.2]; rfl⟩

private theorem batchP2_noRestore_append {Ty V : Type} (left right : List (Pow2Event Ty V))
    (hl : batchP2NoRestore left) (hr : batchP2NoRestore right) : batchP2NoRestore (left ++ right) := by
  change pow2ReinterpretTypes (left ++ right) = []
  rw [batchP2_restored_append, hl, hr]
  rfl

private theorem batchP2_noEnter_suffix {Ty V : Type} (prior suffix : List (Pow2Event Ty V))
    (empty : batchP2NoEnter (prior ++ suffix)) : batchP2NoEnter suffix := by
  have ht := congrArg List.length empty.1
  have hu := congrArg List.length empty.2
  simp only [batchP2_tests_append, batchP2_inputs_append, List.length_append,
    List.length_nil] at ht hu
  exact ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩

private theorem batchP2_noRestore_tail {Ty V : Type} (head : Pow2Event Ty V)
    (tail : List (Pow2Event Ty V)) (empty : batchP2NoRestore (head :: tail)) :
    batchP2NoRestore tail := by
  cases head <;> simp_all [batchP2NoRestore, pow2ReinterpretTypes]

/-- Once restoration starts, a partition into descent and return events
excludes later comparison or unsigned-conversion calls. -/
private theorem batchP2_restore_suffix {Ty V : Type} :
    ∀ (entry exit before : List (Pow2Event Ty V)) (type : Ty) (value : V)
      (outcome : Except JuliaLean.base.io.Error V) (after : List (Pow2Event Ty V)),
      batchP2NoRestore entry → batchP2NoEnter exit →
      entry ++ exit = before ++ [.reinterpret type value outcome] ++ after →
      batchP2NoEnter after := by
  intro entry
  induction entry with
  | nil =>
      intro exit before type value outcome after _ empty equal
      have he : exit = (before ++ [.reinterpret type value outcome]) ++ after := by
        simpa only [List.nil_append, List.append_assoc] using equal
      rw [he] at empty
      exact batchP2_noEnter_suffix _ after empty
  | cons first entry ih =>
      intro exit before type value outcome after absent empty equal
      cases before with
      | nil =>
          have he : first :: (entry ++ exit) = .reinterpret type value outcome :: after := by
            simpa only [List.cons_append, List.nil_append, List.singleton_append] using equal
          have hf := (List.cons.inj he).1
          rw [hf] at absent
          simp [batchP2NoRestore, pow2ReinterpretTypes] at absent
      | cons head before =>
          have he : first :: (entry ++ exit) = head :: (before ++ [.reinterpret type value outcome] ++ after) := by
            simpa only [List.cons_append] using equal
          exact ih exit before type value outcome after
            (batchP2_noRestore_tail first entry absent) empty (List.cons.inj he).2

private theorem batchP2_partition_suffix {Ty V : Type}
    (trace entry exit : List (Pow2Event Ty V))
    (partition : trace = entry ++ exit) (absent : batchP2NoRestore entry)
    (empty : batchP2NoEnter exit) :
    ∀ before type value outcome after,
      trace = before ++ [.reinterpret type value outcome] ++ after →
      pow2TestInputs after = [] ∧ pow2CallInputs .toUnsigned after = [] := by
  intro before type value outcome after equal
  rw [partition] at equal
  exact batchP2_restore_suffix entry exit before type value outcome after absent empty equal

private theorem batchP2_prefix_take {A : Type} (prior suffix full : List A)
    (equal : prior ++ suffix = full) : prior = full.take prior.length := by
  rw [← equal]
  simp

private theorem batchP2_pop_restored {A : Type} (restored pending full : List A) (frame : A)
    (equal : restored ++ (frame :: pending) = full) :
    (restored ++ [frame]) ++ pending = full := by
  simpa only [List.append_assoc, List.singleton_append] using equal

private theorem batchP2_restored_prefix {A : Type} (restored pending tested : List A)
    (equal : restored ++ pending = tested.reverse) :
    restored = tested.reverse.take restored.length :=
  batchP2_prefix_take restored pending tested.reverse equal

private theorem batchP2_cursor_prefix {A : Type} (initial current : A)
    (converted tests : List A) (chain : initial :: converted = tests ++ [current]) :
    tests = (initial :: converted).take tests.length :=
  batchP2_prefix_take tests [current] (initial :: converted) chain.symm

private theorem batchP2_cursor_test {A : Type} (initial current : A)
    (converted tests : List A) (chain : initial :: converted = tests ++ [current]) :
    tests ++ [current] = (initial :: converted).take (tests ++ [current]).length := by
  rw [← chain]
  simp

private theorem batchP2_cursor_convert {A : Type} (initial current next : A)
    (converted tests : List A) (chain : initial :: converted = tests ++ [current]) :
    initial :: (converted ++ [next]) = (tests ++ [current]) ++ [next] := by
  simpa only [List.cons_append] using congrArg (fun xs => xs ++ [next]) chain

private theorem batchP2_reverse_push {A B : Type} (project : A → B)
    (tests : List A) (current : A) :
    ((tests ++ [current]).map project).reverse = project current :: (tests.map project).reverse := by
  simp

private theorem batchP2_frames_push {Ty V : Type} (typeOf : V → Ty)
    (tests : List V) (frames : List (Pow2Frame Ty)) (current : V) (negative : Bool)
    (equal : frames.map Pow2Frame.originalType = (tests.map typeOf).reverse) :
    ({ originalType := typeOf current, negateReturned := negative } :: frames).map
      Pow2Frame.originalType = ((tests ++ [current]).map typeOf).reverse := by
  simpa only [List.map_cons, batchP2_reverse_push] using
    congrArg (List.cons (typeOf current)) equal

end JuliaLean.Proofs.base.intfuncs.Models2Group16

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

open JuliaLean
open JuliaLean.base.intfuncs.Models2Group16

private theorem batchP2_zero : (JuliaLean.base.int.lit .i64 0).val = 0 := rfl

private theorem batchP2_one : (JuliaLean.base.int.lit .i64 1).val = 1 := rfl

private def BatchP2Legal {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) : Pow2Event Ty V → Prop
  | .test _ zero _ => zero.val = 0
  | .call .prevSub _ (some one) _ => one.val = 1
  | .call .custom [value] none _ => ops.select fn value = .custom
  | .call .nextOneunit [value] none _ => fn = .next ∧ ops.select fn value = .unsigned
  | .call .prevOne [value] none _ => fn = .prev ∧ ops.select fn value = .unsigned
  | _ => True

private def BatchP2Budget {Ty V : Type} (trace : List (Pow2Event Ty V)) : Prop :=
  (pow2CallInputs .custom trace).length ≤ 1 ∧
  (pow2CallInputs .nextOneunit trace).length ≤ 2 ∧
  (pow2CallInputs .prevOne trace).length ≤ 1 ∧
  ((pow2CallInputs .custom trace).isEmpty = true ∨
    (pow2CallInputs .nextOneunit trace).isEmpty = true ∧
    (pow2CallInputs .prevOne trace).isEmpty = true)

private def BatchP2Partition {Ty V : Type} (trace : List (Pow2Event Ty V)) : Prop :=
  ∃ entry exit, trace = entry ++ exit ∧ batchP2NoRestore entry ∧ batchP2NoEnter exit

private def batchP2Pending {Ty : Type} (frames : List (Pow2Frame Ty)) : Nat :=
  (frames.filter fun frame => frame.negateReturned).length

private theorem batchP2_legal_append {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) (left right : List (Pow2Event Ty V))
    (hl : ∀ event ∈ left, BatchP2Legal ops fn event)
    (hr : ∀ event ∈ right, BatchP2Legal ops fn event) :
    ∀ event ∈ left ++ right, BatchP2Legal ops fn event := by
  intro event member
  rcases List.mem_append.mp member with member | member
  · exact hl event member
  · exact hr event member

private theorem batchP2_partition_append {Ty V : Type}
    (trace more : List (Pow2Event Ty V))
    (partition : BatchP2Partition trace) (empty : batchP2NoEnter more) :
    BatchP2Partition (trace ++ more) := by
  obtain ⟨entry, exit, equal, absent, noEnter⟩ := partition
  exact ⟨entry, exit ++ more, by rw [equal, List.append_assoc], absent,
    batchP2_noEnter_append exit more noEnter empty⟩

private theorem batchP2_frame {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) (origin : V) (trace : List (Pow2Event Ty V))
    (prior : pow2TestInputs trace = (origin :: pow2CallOutputs .toUnsigned trace).take
      (pow2TestInputs trace).length)
    (restored : pow2ReinterpretTypes trace =
      ((pow2TestInputs trace).map ops.typeOf).reverse.take (pow2ReinterpretTypes trace).length)
    (restoreCount : (pow2ReinterpretTypes trace).length ≤ (pow2CallOutputs .toUnsigned trace).length)
    (unsignedCount : (pow2CallInputs .toUnsigned trace).length ≤ (pow2TestInputs trace).length)
    (negateCount : (pow2CallInputs .negate trace).length ≤ 2 * (pow2NegativeTests trace).length)
    (budget : BatchP2Budget trace) (legal : ∀ event ∈ trace, BatchP2Legal ops fn event)
    (partition : BatchP2Partition trace) : Pow2FrameInvariant ops fn origin trace := by
  rcases budget with ⟨custom, next, prev, exclusive⟩
  obtain ⟨entry, exit, split, noRestore, noEnter⟩ := partition
  refine ⟨prior, restored, restoreCount, unsignedCount, negateCount,
    custom, next, prev, exclusive, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro value zero result member
    exact legal (.test value zero result) member
  · intro args one result member
    exact legal (.call .prevSub args (some one) result) member
  · intro value result member
    exact legal (.call .custom [value] none result) member
  · intro value result member
    exact legal (.call .nextOneunit [value] none result) member
  · intro value result member
    exact legal (.call .prevOne [value] none result) member
  · exact batchP2_partition_suffix trace entry exit split noRestore noEnter

private structure BatchP2Entry {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) (origin current : V) (frames : List (Pow2Frame Ty))
    (trace : List (Pow2Event Ty V)) : Prop where
  chain : origin :: pow2CallOutputs .toUnsigned trace = pow2TestInputs trace ++ [current]
  types : frames.map Pow2Frame.originalType = ((pow2TestInputs trace).map ops.typeOf).reverse
  pending : batchP2Pending frames = (pow2NegativeTests trace).length
  unsigned : (pow2CallInputs .toUnsigned trace).length = (pow2TestInputs trace).length
  negations : (pow2CallInputs .negate trace).length = (pow2NegativeTests trace).length
  noRestore : batchP2NoRestore trace
  custom : pow2CallInputs .custom trace = []
  next : pow2CallInputs .nextOneunit trace = []
  prev : pow2CallInputs .prevOne trace = []
  legal : ∀ event ∈ trace, BatchP2Legal ops fn event
  clean : trace.filterMap pow2EventError = []
  last : frames ≠ [] → ∃ argument,
    trace.getLast? = some (.call .toUnsigned [argument] none (.ok current))

private theorem batchP2_entry_frame {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) (origin current : V) (frames : List (Pow2Frame Ty))
    (trace : List (Pow2Event Ty V)) (entry : BatchP2Entry ops fn origin current frames trace) :
    Pow2FrameInvariant ops fn origin trace := by
  apply batchP2_frame ops fn origin trace
  · exact batchP2_cursor_prefix origin current _ _ entry.chain
  · rw [entry.noRestore]
    rfl
  · rw [entry.noRestore]
    simp
  · have := entry.unsigned
    omega
  · have := entry.negations
    omega
  · simp [BatchP2Budget, entry.custom, entry.next, entry.prev]
  · exact entry.legal
  · exact ⟨trace, [], by simp, entry.noRestore, ⟨rfl, rfl⟩⟩

private structure BatchP2ReturnShape {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) (origin : V) (frames : List (Pow2Frame Ty))
    (trace : List (Pow2Event Ty V)) : Prop where
  prior : pow2TestInputs trace = (origin :: pow2CallOutputs .toUnsigned trace).take
    (pow2TestInputs trace).length
  types : pow2ReinterpretTypes trace ++ frames.map Pow2Frame.originalType =
    ((pow2TestInputs trace).map ops.typeOf).reverse
  unsigned : (pow2CallInputs .toUnsigned trace).length = (pow2TestInputs trace).length
  converted : (pow2CallOutputs .toUnsigned trace).length = (pow2TestInputs trace).length
  negations : (pow2CallInputs .negate trace).length + batchP2Pending frames =
    2 * (pow2NegativeTests trace).length
  budget : BatchP2Budget trace
  legal : ∀ event ∈ trace, BatchP2Legal ops fn event
  partition : BatchP2Partition trace

private def BatchP2Return {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) (origin current : V) (frames : List (Pow2Frame Ty))
    (trace : List (Pow2Event Ty V)) : Prop :=
  BatchP2ReturnShape ops fn origin frames trace ∧ trace.filterMap pow2EventError = [] ∧
  (frames = [] → ∃ type argument,
    trace.getLast? = some (.reinterpret type argument (.ok current)))

private theorem batchP2_return_frame {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) (origin : V) (frames : List (Pow2Frame Ty))
    (trace : List (Pow2Event Ty V)) (shape : BatchP2ReturnShape ops fn origin frames trace) :
    Pow2FrameInvariant ops fn origin trace := by
  have length := congrArg List.length shape.types
  simp only [List.length_append, List.length_map, List.length_reverse] at length
  apply batchP2_frame ops fn origin trace
  · exact shape.prior
  · exact batchP2_prefix_take _ _ _ shape.types
  · have := shape.converted
    omega
  · have := shape.unsigned
    omega
  · have := shape.negations
    omega
  · exact shape.budget
  · exact shape.legal
  · exact shape.partition

private theorem batchP2_error {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) (trace : List (Pow2Event Ty V)) (event : Pow2Event Ty V)
    (error : JuliaLean.base.io.Error) (clean : trace.filterMap pow2EventError = [])
    (failed : pow2EventError event = some error) :
    Pow2FrameTerminal ops fn (trace ++ [event]) (.error error) := by
  exact Or.inl ⟨by simp [batchP2_errors_append, clean, failed], event, by simp, failed⟩

private theorem batchP2_return_neg {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) (origin value : V) (type : Ty) (frames : List (Pow2Frame Ty))
    (trace : List (Pow2Event Ty V)) (outcome : Except JuliaLean.base.io.Error V)
    (shape : BatchP2ReturnShape ops fn origin
      ({ originalType := type, negateReturned := true } :: frames) trace) :
    BatchP2ReturnShape ops fn origin
      ({ originalType := type, negateReturned := false } :: frames)
      (trace ++ [.call .negate [value] none outcome]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [batchP2_outputs_other, pow2TestInputs, List.filterMap_append] using shape.prior
  · simpa [pow2ReinterpretTypes, pow2TestInputs, List.filterMap_append] using shape.types
  · simpa [pow2CallInputs, pow2TestInputs, List.filterMap_append] using shape.unsigned
  · simpa [batchP2_outputs_other, pow2TestInputs, List.filterMap_append] using shape.converted
  · simpa [pow2CallInputs, pow2NegativeTests, batchP2Pending, List.filterMap_append,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using shape.negations
  · simpa [BatchP2Budget, pow2CallInputs, List.filterMap_append] using shape.budget
  · apply batchP2_legal_append ops fn trace _ shape.legal
    simp [BatchP2Legal]
  · apply batchP2_partition_append trace _ shape.partition
    exact ⟨rfl, by simp [pow2CallInputs]⟩

private theorem batchP2_return_restore {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) (origin value : V) (type : Ty) (frames : List (Pow2Frame Ty))
    (trace : List (Pow2Event Ty V)) (outcome : Except JuliaLean.base.io.Error V)
    (shape : BatchP2ReturnShape ops fn origin
      ({ originalType := type, negateReturned := false } :: frames) trace) :
    BatchP2ReturnShape ops fn origin frames (trace ++ [.reinterpret type value outcome]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [pow2TestInputs, pow2CallOutputs, List.filterMap_append] using shape.prior
  · simpa [pow2ReinterpretTypes, pow2TestInputs, List.filterMap_append,
      List.append_assoc] using shape.types
  · simpa [pow2CallInputs, pow2TestInputs, List.filterMap_append] using shape.unsigned
  · simpa [pow2CallOutputs, pow2TestInputs, List.filterMap_append] using shape.converted
  · simpa [pow2CallInputs, pow2NegativeTests, batchP2Pending, List.filterMap_append] using shape.negations
  · simpa [BatchP2Budget, pow2CallInputs, List.filterMap_append] using shape.budget
  · apply batchP2_legal_append ops fn trace _ shape.legal
    simp [BatchP2Legal]
  · apply batchP2_partition_append trace _ shape.partition
    exact ⟨rfl, rfl⟩

private def BatchP2DescentError {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) (current : V) (tail : List (Pow2Event Ty V)) : Prop :=
  pow2TestInputs tail = [current] ∧ pow2CallOutputs .toUnsigned tail = [] ∧
  pow2ReinterpretTypes tail = [] ∧ (pow2CallInputs .toUnsigned tail).length ≤ 1 ∧
  (pow2CallInputs .negate tail).length ≤ (pow2NegativeTests tail).length ∧
  pow2CallInputs .custom tail = [] ∧ pow2CallInputs .nextOneunit tail = [] ∧
  pow2CallInputs .prevOne tail = [] ∧ ∀ event ∈ tail, BatchP2Legal ops fn event

private theorem batchP2_descent_error_frame {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) (origin current : V) (frames : List (Pow2Frame Ty))
    (trace tail : List (Pow2Event Ty V)) (entry : BatchP2Entry ops fn origin current frames trace)
    (block : BatchP2DescentError ops fn current tail) :
    Pow2FrameInvariant ops fn origin (trace ++ tail) := by
  rcases block with ⟨tests, converted, restored, unsignedCount, negations,
    custom, next, prev, legal⟩
  apply batchP2_frame ops fn origin (trace ++ tail)
  · simpa only [batchP2_tests_append, tests, batchP2_outputs_append, converted,
      List.append_nil] using batchP2_cursor_test origin current _ _ entry.chain
  · rw [batchP2_restored_append, entry.noRestore, restored]
    rfl
  · rw [batchP2_restored_append, entry.noRestore, restored]
    exact Nat.zero_le _
  · simp only [batchP2_inputs_append, batchP2_tests_append, tests,
      List.length_append, List.length_singleton]
    have := entry.unsigned
    omega
  · simp only [batchP2_inputs_append, batchP2_negative_append, List.length_append]
    have := entry.negations
    omega
  · simp [BatchP2Budget, batchP2_inputs_append, entry.custom, entry.next, entry.prev,
      custom, next, prev]
  · exact batchP2_legal_append ops fn trace tail entry.legal legal
  · refine ⟨trace ++ tail, [], by simp, ?_, ⟨rfl, rfl⟩⟩
    exact batchP2_noRestore_append trace tail entry.noRestore restored

private def BatchP2DescentDone {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) (current next : V) (negative : Bool)
    (tail : List (Pow2Event Ty V)) : Prop :=
  pow2TestInputs tail = [current] ∧
  pow2NegativeTests tail = (if negative then [current] else []) ∧
  pow2CallOutputs .toUnsigned tail = [next] ∧
  (pow2CallInputs .toUnsigned tail).length = 1 ∧
  (pow2CallInputs .negate tail).length = (if negative then 1 else 0) ∧
  pow2ReinterpretTypes tail = [] ∧ pow2CallInputs .custom tail = [] ∧
  pow2CallInputs .nextOneunit tail = [] ∧ pow2CallInputs .prevOne tail = [] ∧
  (∀ event ∈ tail, BatchP2Legal ops fn event) ∧ tail.filterMap pow2EventError = []

private theorem batchP2_descent_done {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) (origin current next argument : V) (negative : Bool)
    (frames : List (Pow2Frame Ty)) (trace tail : List (Pow2Event Ty V))
    (entry : BatchP2Entry ops fn origin current frames trace)
    (block : BatchP2DescentDone ops fn current next negative tail)
    (last : (trace ++ tail).getLast? = some (.call .toUnsigned [argument] none (.ok next))) :
    BatchP2Entry ops fn origin next
      ({ originalType := ops.typeOf current, negateReturned := negative } :: frames) (trace ++ tail) := by
  rcases block with ⟨tests, negatives, converted, unsignedCount, negations, restored,
    custom, nextCalls, prev, legal, clean⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [batchP2_outputs_append, batchP2_tests_append, tests, converted]
      using batchP2_cursor_convert origin current next _ _ entry.chain
  · simpa only [batchP2_tests_append, tests] using
      batchP2_frames_push ops.typeOf _ frames current negative entry.types
  · simp only [batchP2_negative_append, negatives, List.length_append]
    have := entry.pending
    cases negative <;> simp [batchP2Pending] at this ⊢ <;> omega
  · simp only [batchP2_inputs_append, batchP2_tests_append, tests, List.length_append,
      List.length_singleton, unsignedCount]
    rw [entry.unsigned]
  · simp only [batchP2_inputs_append, batchP2_negative_append, negatives,
      List.length_append, negations]
    rw [entry.negations]
    cases negative <;> rfl
  · exact batchP2_noRestore_append trace tail entry.noRestore restored
  · rw [batchP2_inputs_append, entry.custom, custom]; rfl
  · rw [batchP2_inputs_append, entry.next, nextCalls]; rfl
  · rw [batchP2_inputs_append, entry.prev, prev]; rfl
  · exact batchP2_legal_append ops fn trace tail entry.legal legal
  · rw [batchP2_errors_append, entry.clean, clean]; rfl
  · intro _
    exact ⟨argument, last⟩

private def BatchP2TerminalBlock {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) (tail : List (Pow2Event Ty V)) : Prop :=
  batchP2NoEnter tail ∧ pow2CallOutputs .toUnsigned tail = [] ∧
  pow2NegativeTests tail = [] ∧ pow2CallInputs .negate tail = [] ∧
  batchP2NoRestore tail ∧ BatchP2Budget tail ∧ ∀ event ∈ tail, BatchP2Legal ops fn event

private theorem batchP2_terminal_shape {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) (origin current : V) (frames : List (Pow2Frame Ty))
    (trace tail : List (Pow2Event Ty V)) (entry : BatchP2Entry ops fn origin current frames trace)
    (block : BatchP2TerminalBlock ops fn tail) :
    BatchP2ReturnShape ops fn origin frames (trace ++ tail) := by
  rcases block with ⟨empty, converted, negatives, negations, absent, budget, legal⟩
  have length := congrArg List.length entry.chain
  simp only [List.length_cons, List.length_append, List.length_singleton] at length
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [batchP2_tests_append, empty.1, batchP2_outputs_append, converted,
      List.append_nil] using batchP2_cursor_prefix origin current _ _ entry.chain
  · rw [batchP2_restored_append, entry.noRestore, absent]
    simpa only [List.nil_append, batchP2_tests_append, empty.1, List.append_nil] using entry.types
  · simpa only [batchP2_inputs_append, empty.2, batchP2_tests_append, empty.1,
      List.append_nil] using entry.unsigned
  · simp only [batchP2_outputs_append, converted, batchP2_tests_append, empty.1, List.append_nil]
    simpa only [List.length_cons, List.length_append, List.length_singleton,
      List.length_nil, Nat.zero_add, Nat.add_right_cancel_iff] using length
  · simp only [batchP2_inputs_append, negations, batchP2_negative_append, negatives, List.append_nil]
    rw [entry.negations, entry.pending]
    omega
  · simpa only [BatchP2Budget, batchP2_inputs_append, entry.custom, entry.next, entry.prev,
      List.nil_append] using budget
  · exact batchP2_legal_append ops fn trace tail entry.legal legal
  · exact ⟨trace, tail, rfl, entry.noRestore, empty⟩

private def BatchP2State {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) (origin : V) : Pow2State V Ty → W × List (Pow2Event Ty V) → Prop
  | .body current frames, (_, trace) => BatchP2Entry ops fn origin current frames trace
  | .dispatch current frames, (_, trace) =>
      BatchP2Entry ops fn origin current frames trace ∧ frames ≠ []
  | .returned current frames, (_, trace) => BatchP2Return ops fn origin current frames trace

private def BatchP2Post {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) (origin : V) :
    Except (JuliaLean.base.io.Error × (W × List (Pow2Event Ty V)))
      (V × (W × List (Pow2Event Ty V))) → Prop
  | .error (error, (_, trace)) =>
      Pow2FrameInvariant ops fn origin trace ∧ Pow2FrameTerminal ops fn trace (.error error)
  | .ok (value, (_, trace)) =>
      Pow2FrameInvariant ops fn origin trace ∧ Pow2FrameTerminal ops fn trace (.ok value)

private def batchP2Step {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) (state : Pow2State V Ty) :
    JuliaLean.base.io.M W (Sum V (Pow2State V Ty)) := do
  match state with
  | .body value frames =>
      let originalType := ops.typeOf value
      let negative ← ops.lessZero value (JuliaLean.base.int.lit .i64 0)
      let argument ← if negative then ops.neg value else pure value
      let argument ← ops.unsigned argument
      pure (.inr (.dispatch argument ({ originalType := originalType, negateReturned := negative } :: frames)))
  | .dispatch value frames =>
      match ops.select fn value with
      | .integer => pure (.inr (.body value frames))
      | .unsigned =>
          let result ← match fn with
            | .next => nextpow2Unsigned ops.nextUnsigned value
            | .prev => prevpow2Unsigned ops.prevUnsigned value
          pure (.inr (.returned result frames))
      | .custom =>
          let result ← ops.custom fn value
          pure (.inr (.returned result frames))
      | .noMethod =>
          throw (.jl (.methodError (match fn with | .next => "_nextpow2" | .prev => "_prevpow2")))
  | .returned value frames =>
      match frames with
      | [] => pure (.inl value)
      | frame :: rest =>
          let result ← if frame.negateReturned then ops.neg value else pure value
          let result ← ops.reinterpret frame.originalType result
          pure (.inr (.returned result rest))

private def BatchP2StepResult {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) (origin : V) :
    Option (Except (JuliaLean.base.io.Error × (W × List (Pow2Event Ty V)))
      (Sum V (Pow2State V Ty) × (W × List (Pow2Event Ty V)))) → Prop
  | none => True
  | some (.error error) => BatchP2Post ops fn origin (.error error)
  | some (.ok (.inl value, world)) => BatchP2Post ops fn origin (.ok (value, world))
  | some (.ok (.inr state, world)) => BatchP2State ops fn origin state world

local macro "batch_p2_block" : tactic => `(tactic|
  simp_all [BatchP2DescentError, BatchP2DescentDone, BatchP2TerminalBlock,
    BatchP2Budget, BatchP2Legal, batchP2NoEnter, batchP2NoRestore,
    pow2TestInputs, pow2NegativeTests, pow2CallInputs, pow2CallOutputs,
    pow2ReinterpretTypes, pow2EventError, List.filterMap_append, batchP2_zero, batchP2_one])

local macro "batch_p2_body_error " entry:ident : tactic => `(tactic|
  (try simp only [io_bind, io_pure, List.append_assoc, List.singleton_append]
   refine ⟨batchP2_descent_error_frame _ _ _ _ _ _ _ $entry ?_, Or.inl ⟨?_, ?_⟩⟩
   · batch_p2_block
   · simp [List.filterMap_append, List.filterMap_cons, ($entry).clean, pow2EventError]
   · simp [pow2EventError]))

local macro "batch_p2_body_done " entry:ident argument:ident : tactic => `(tactic|
  (try simp only [io_bind, io_pure, List.append_assoc, List.singleton_append]
   refine ⟨batchP2_descent_done _ _ _ _ _ $argument _ _ _ _ $entry ?_ ?_, by simp⟩
   · batch_p2_block
   · simp))

private theorem batchP2_body_step {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) (origin current : V) (frames : List (Pow2Frame Ty))
    (world : W) (trace : List (Pow2Event Ty V))
    (entry : BatchP2Entry ops fn origin current frames trace) :
    BatchP2StepResult ops fn origin
      (batchP2Step (observePow2Ops ops) fn (.body current frames) (world, trace)) := by
  unfold batchP2Step
  simp only [observePow2Ops, io_bind, recordCall_apply]
  cases ops.lessZero current (JuliaLean.base.int.lit .i64 0) world with
  | none => trivial
  | some result =>
      cases result with
      | error pair =>
          rcases pair with ⟨error, after⟩
          batch_p2_body_error entry
      | ok pair =>
          rcases pair with ⟨negative, w1⟩
          cases negative with
          | false =>
              simp only [Bool.false_eq_true, ite_false, io_bind, io_pure, recordCall_apply]
              cases ops.unsigned current w1 with
              | none => trivial
              | some result =>
                  cases result with
                  | error pair =>
                      rcases pair with ⟨error, after⟩
                      batch_p2_body_error entry
                  | ok pair =>
                      rcases pair with ⟨next, after⟩
                      batch_p2_body_done entry current
          | true =>
              simp only [ite_true, io_bind, recordCall_apply]
              cases ops.neg current w1 with
              | none => trivial
              | some result =>
                  cases result with
                  | error pair =>
                      rcases pair with ⟨error, after⟩
                      batch_p2_body_error entry
                  | ok pair =>
                      rcases pair with ⟨argument, w2⟩
                      simp only [io_bind, io_pure, recordCall_apply]
                      cases ops.unsigned argument w2 with
                      | none => trivial
                      | some result =>
                          cases result with
                          | error pair =>
                              rcases pair with ⟨error, after⟩
                              batch_p2_body_error entry
                          | ok pair =>
                              rcases pair with ⟨next, after⟩
                              batch_p2_body_done entry argument

private theorem batchP2_restore_step {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) (origin current : V) (type : Ty) (frames : List (Pow2Frame Ty))
    (world : W) (trace : List (Pow2Event Ty V))
    (shape : BatchP2ReturnShape ops fn origin
      ({ originalType := type, negateReturned := false } :: frames) trace)
    (clean : trace.filterMap pow2EventError = []) :
    BatchP2StepResult ops fn origin
      ((do let result ← (observePow2Ops ops).reinterpret type current
           pure (Sum.inr (.returned result frames) : Sum V (Pow2State V Ty))) (world, trace)) := by
  simp only [observePow2Ops, io_bind, recordCall_apply]
  cases ops.reinterpret type current world with
  | none => trivial
  | some result =>
      cases result with
      | error pair =>
          rcases pair with ⟨error, after⟩
          exact ⟨batchP2_return_frame ops fn origin frames _
            (batchP2_return_restore ops fn origin current type frames trace _ shape),
            batchP2_error ops fn trace _ error clean rfl⟩
      | ok pair =>
          rcases pair with ⟨result, after⟩
          exact ⟨batchP2_return_restore ops fn origin current type frames trace _ shape,
            by simp [List.filterMap_append, clean, pow2EventError],
            by intro _; exact ⟨type, current, by simp⟩⟩

private theorem batchP2_return_step {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) (origin current : V) (frames : List (Pow2Frame Ty))
    (world : W) (trace : List (Pow2Event Ty V))
    (live : BatchP2Return ops fn origin current frames trace) :
    BatchP2StepResult ops fn origin
      (batchP2Step (observePow2Ops ops) fn (.returned current frames) (world, trace)) := by
  rcases live with ⟨shape, clean, last⟩
  cases frames with
  | nil =>
      have length := congrArg List.length shape.types
      simp only [List.map_nil, List.append_nil, List.length_reverse, List.length_map] at length
      have negations := shape.negations
      simp only [batchP2Pending, List.filter_nil, List.length_nil, Nat.add_zero] at negations
      exact ⟨batchP2_return_frame ops fn origin [] trace shape,
        clean, length, negations, last rfl⟩
  | cons frame frames =>
      rcases frame with ⟨type, negative⟩
      cases negative with
      | false =>
          exact batchP2_restore_step ops fn origin current type frames world trace shape clean
      | true =>
          unfold batchP2Step
          simp only [observePow2Ops, ite_true, io_bind, recordCall_apply]
          cases ops.neg current world with
          | none => trivial
          | some result =>
              cases result with
              | error pair =>
                  rcases pair with ⟨error, after⟩
                  exact ⟨batchP2_return_frame ops fn origin _ _
                    (batchP2_return_neg ops fn origin current type frames trace _ shape),
                    batchP2_error ops fn trace _ error clean rfl⟩
              | ok pair =>
                  rcases pair with ⟨next, after⟩
                  simpa only [observePow2Ops, io_bind, recordCall_apply, Prod.fst, Prod.snd] using
                    batchP2_restore_step ops fn origin next type frames after
                    (trace ++ [.call .negate [current] none (.ok next)])
                    (batchP2_return_neg ops fn origin current type frames trace _ shape)
                    (by simp [List.filterMap_append, clean, pow2EventError])

private theorem batchP2_terminal_return {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) (origin current result : V) (frames : List (Pow2Frame Ty))
    (trace tail : List (Pow2Event Ty V)) (entry : BatchP2Entry ops fn origin current frames trace)
    (nonempty : frames ≠ []) (block : BatchP2TerminalBlock ops fn tail)
    (clean : tail.filterMap pow2EventError = []) :
    BatchP2Return ops fn origin result frames (trace ++ tail) := by
  refine ⟨batchP2_terminal_shape ops fn origin current frames trace tail entry block, ?_, ?_⟩
  · rw [batchP2_errors_append, entry.clean, clean]
    rfl
  · intro empty
    exact False.elim (nonempty empty)

local macro "batch_p2_terminal_error " entry:ident : tactic => `(tactic|
  (try simp only [io_bind, io_pure, List.append_assoc, List.singleton_append]
   refine ⟨batchP2_return_frame _ _ _ _ _
     (batchP2_terminal_shape _ _ _ _ _ _ _ $entry ?_), Or.inl ⟨?_, ?_⟩⟩
   · batch_p2_block
   · simp [List.filterMap_append, List.filterMap_cons, ($entry).clean, pow2EventError]
   · simp [pow2EventError]))

local macro "batch_p2_terminal_call " "(" action:term ")"
    value:ident after:ident entry:ident : tactic => `(tactic|
  (try simp only [io_bind, io_pure, recordCall_apply,
      List.append_assoc, List.singleton_append, Prod.fst, Prod.snd]
   rcases ($action) with _ | (⟨_, _⟩ | ⟨$value, $after⟩)
   · exact True.intro
   · batch_p2_terminal_error $entry))

local macro "batch_p2_terminal_done " entry:ident nonempty:ident : tactic => `(tactic|
  (try simp only [io_bind, io_pure, List.append_assoc, List.singleton_append]
   apply batchP2_terminal_return _ _ _ _ _ _ _ _ $entry $nonempty
   · batch_p2_block
   · simp [pow2EventError]))

private theorem batchP2_dispatch_step {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) (origin current : V) (frames : List (Pow2Frame Ty))
    (world : W) (trace : List (Pow2Event Ty V))
    (entry : BatchP2Entry ops fn origin current frames trace) (nonempty : frames ≠ []) :
    BatchP2StepResult ops fn origin
      (batchP2Step (observePow2Ops ops) fn (.dispatch current frames) (world, trace)) := by
  unfold batchP2Step
  simp only [observePow2Ops]
  cases route : ops.select fn current with
  | integer => exact entry
  | noMethod =>
      obtain ⟨argument, last⟩ := entry.last nonempty
      exact ⟨batchP2_entry_frame ops fn origin current frames trace entry,
        Or.inr ⟨entry.clean, rfl, argument, current, last, route⟩⟩
  | custom =>
      batch_p2_terminal_call (ops.custom fn current world) result after entry
      batch_p2_terminal_done entry nonempty
  | unsigned =>
      cases fn with
      | next =>
          unfold nextpow2Unsigned
          batch_p2_terminal_call (ops.nextUnsigned.oneunit current world) left w1 entry
          batch_p2_terminal_call (ops.nextUnsigned.oneunit current w1) right w2 entry
          batch_p2_terminal_call (ops.nextUnsigned.sub current right w2) difference w3 entry
          batch_p2_terminal_call (ops.nextUnsigned.topBit difference w3) count w4 entry
          batch_p2_terminal_call (ops.nextUnsigned.shift left count w4) result w5 entry
          batch_p2_terminal_done entry nonempty
      | prev =>
          unfold prevpow2Unsigned
          batch_p2_terminal_call (ops.prevUnsigned.one current world) left w1 entry
          batch_p2_terminal_call (ops.prevUnsigned.topBit current w1) top w2 entry
          batch_p2_terminal_call (ops.prevUnsigned.subOne top (JuliaLean.base.int.lit .i64 1) w2)
            count w3 entry
          batch_p2_terminal_call (ops.prevUnsigned.unsigned count w3) shift w4 entry
          batch_p2_terminal_call (ops.prevUnsigned.shift left shift w4) result w5 entry
          batch_p2_terminal_done entry nonempty

private theorem batchP2_initial {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) (origin : V) : BatchP2Entry ops fn origin origin [] [] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · intro event member
    cases member
  · intro nonempty
    exact False.elim (nonempty rfl)

private theorem batchP2_loop {W V Ty : Type} (ops : Pow2IntegerOps W V Ty)
    (fn : Pow2Function) (origin : V) (world : W) :
    match pow2IntegerLoop (observePow2Ops ops) fn origin (world, []) with
    | none => True
    | some result => BatchP2Post ops fn origin result := by
  change match JuliaLean.base.io.whileLoop (batchP2Step (observePow2Ops ops) fn)
      (.body origin []) (world, []) with
    | none => True
    | some result => BatchP2Post ops fn origin result
  cases run : JuliaLean.base.io.whileLoop (batchP2Step (observePow2Ops ops) fn)
      (.body origin []) (world, []) with
  | none => trivial
  | some result =>
      apply ioWhileLoop_invariant (batchP2Step (observePow2Ops ops) fn)
        (BatchP2State ops fn origin) (BatchP2Post ops fn origin) ?_
        (.body origin []) (world, []) result run (batchP2_initial ops fn origin)
      intro state initial invariant
      rcases initial with ⟨w, tr⟩
      have hs : BatchP2StepResult ops fn origin
          (batchP2Step (observePow2Ops ops) fn state (w, tr)) := by
        cases state with
        | body current frames => exact batchP2_body_step ops fn origin current frames w tr invariant
        | dispatch current frames =>
          exact batchP2_dispatch_step ops fn origin current frames w tr invariant.1 invariant.2
        | returned current frames => exact batchP2_return_step ops fn origin current frames w tr invariant
      cases he : batchP2Step (observePow2Ops ops) fn state (w, tr) with
      | none => exact True.intro
      | some pair =>
        rw [he] at hs
        rcases pair with e | ⟨s, next⟩
        · exact hs
        · cases s <;> exact hs

private theorem batchP2_spec : Pow2IntegerOpenFrameAccounting := by
  intro W V Ty ops fn origin world
  cases fn <;>
    simp only [nextpow2Integer, prevpow2Integer] <;>
    first
    | generalize he : pow2IntegerLoop (observePow2Ops ops) .next origin (world, []) = r
      have h := batchP2_loop ops .next origin world
      rw [he] at h
      rcases r with _ | (⟨_, _, _⟩ | ⟨_, _, _⟩) <;> exact h
    | generalize he : pow2IntegerLoop (observePow2Ops ops) .prev origin (world, []) = r
      have h := batchP2_loop ops .prev origin world
      rw [he] at h
      rcases r with _ | (⟨_, _, _⟩ | ⟨_, _, _⟩) <;> exact h

end JuliaLean.Proofs.base.intfuncs.Models2Group16

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

open JuliaLean JuliaLean.Reasonable JuliaLean.base.intfuncs
open JuliaLean.base.intfuncs.Models2Group16

def Pow2IntegerOpenFrameAccountingReasonable : Prop := Pow2IntegerOpenFrameAccounting

theorem Pow2IntegerOpenFrameAccountingReasonable_weaken :
    Pow2IntegerOpenFrameAccounting → Pow2IntegerOpenFrameAccountingReasonable := by
  intro h
  apply h

end JuliaLean.Proofs.base.intfuncs.Models2Group16

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

open JuliaLean
open JuliaLean.base.intfuncs.Models2Group16

theorem Pow2IntegerOpenFrameAccountingReasonable_proven :
    Pow2IntegerOpenFrameAccountingReasonable := by
  intro W V Ty ops fn origin world
  exact batchP2_spec W V Ty ops fn origin world

theorem pow2IntegerOpenFrameAccounting_proven : Pow2IntegerOpenFrameAccounting := by
  intro W V Ty ops fn origin world
  exact Pow2IntegerOpenFrameAccountingReasonable_proven W V Ty ops fn origin world

end JuliaLean.Proofs.base.intfuncs.Models2Group16

namespace JuliaLean.Proofs.base.intfuncs.Pow2Frames

open JuliaLean.Registry

def entries : List Entry := [
  { id := "intfuncs-pow2-integer-recursive-frames", juliaFile := "base/intfuncs.jl",
    juliaFns := ["_nextpow2(x::Integer)", "_prevpow2(x::Integer)"],
    statement := "For arbitrary effectful dispatch, recursive Integer power helpers conserve saved type frames in reverse order, account for negative-branch negations, retain actual unsigned-result provenance, preserve the returned reinterpret result and stop at the first error.",
    source := "base/intfuncs.jl:589-592", status := .proven,
    prop := ``JuliaLean.Proofs.base.intfuncs.Models2Group16.Pow2IntegerOpenFrameAccounting, notes := "Actually executes nextpow2Integer and prevpow2Integer with their fuel-free pow2IntegerLoop helper. Known recursive Integer and Unsigned bodies are closed; only selected custom dispatch is open. No callee laws or termination premise.",
    thm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.pow2IntegerOpenFrameAccounting_proven,
    rprop := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.Pow2IntegerOpenFrameAccountingReasonable,
    rweaken := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.Pow2IntegerOpenFrameAccountingReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.Pow2IntegerOpenFrameAccountingReasonable_proven }
]

end JuliaLean.Proofs.base.intfuncs.Pow2Frames

