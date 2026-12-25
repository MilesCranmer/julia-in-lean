import JuliaLean.Proofs.base.complex.foundations

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.base.complex
open JuliaLean.base.complex.Models2Group9 (Error Checked PredicateValue ComponentOps nativeComponents)
open JuliaLean.base.complex.Models2Group9 (DivideSameOps DivideSameTarget divideSameComplex)

/-- A standard transformer interpretation records arbitrary state changes even
when a callee throws.  `none` represents divergence, with no fabricated result.
Invariant: base/complex.jl:360-377. -/
abbrev MixedDivisionM (E State A : Type) :=
  ExceptT (Error E) (StateT State Option) A

/-- A condition receipt distinguishes an actual accepted Bool, a non-Bool
result, and a return value that is not tested as a condition. -/
inductive MixedDivisionCondition where
  | unrelated
  | accepted (value : Bool)
  | rejected

/-- Observable completed external calls retain argument identities, failure
identity, and state before and after the call. -/
structure MixedDivisionReceipt (E State V : Type) where
  label : String
  arguments : List V
  failure : Option (Error E)
  condition : MixedDivisionCondition
  returned : Option V
  before : State
  after : State

abbrev MixedDivisionWorld (E State V : Type) :=
  State × List (MixedDivisionReceipt E State V)

/-- Instrument an arbitrary selected callee without changing its actual return,
exception, divergence, or state transformation.  The history is external to that
callee, so it cannot rewrite or suppress the recorded observation. -/
def MixedDivisionObserve {E State V A : Type} (label : String) (arguments : List V)
    (condition : A → MixedDivisionCondition) (action : MixedDivisionM E State A)
    (returned : A → Option V := fun _ => none) :
    MixedDivisionM E (MixedDivisionWorld E State V) A := fun (state, history) =>
  match action state with
  | none => none
  | some (outcome, final) =>
      let receipt : MixedDivisionReceipt E State V :=
        { label, arguments
          failure := match outcome with | .error error => some error | .ok _ => none
          condition := match outcome with | .error _ => .unrelated | .ok value => condition value
          returned := match outcome with | .error _ => none | .ok value => returned value
          before := state
          after := final }
      some (outcome, (final, history ++ [receipt]))

/-- Record a scalar call whose result is not subsequently used as a Boolean
condition by this source method. -/
def MixedDivisionObserveValue {E State V A : Type}
    (label : String) (arguments : List V) (action : MixedDivisionM E State A) :
    MixedDivisionM E (MixedDivisionWorld E State V) A :=
  MixedDivisionObserve label arguments (fun _ => .unrelated) action

def MixedDivisionPredicateCondition {Other : Type} :
    PredicateValue Other → MixedDivisionCondition
  | .boolean value => .accepted value
  | .other _ => .rejected

def MixedDivisionCheckedCondition {Other : Type} :
    Checked Bool Other → MixedDivisionCondition
  | .accepted value => .accepted value
  | .rejected _ => .rejected

/-- The observed record preserves pure runtime dispatch metadata.  Inherited
recursive calls receive the same observed record and therefore expose their
actual external calls; no callback replaces the recursive body. -/
def MixedDivisionObservedOps {E State V T Other NotBool : Type}
    (ops : DivideSameOps (MixedDivisionM E State) V T Other NotBool) :
    DivideSameOps (MixedDivisionM E (MixedDivisionWorld E State V)) V T Other NotBool where
  isinf := fun value => MixedDivisionObserve "isinf" [value]
    MixedDivisionPredicateCondition (ops.isinf value)
  orOther := fun left right => MixedDivisionObserve "orOther" []
    MixedDivisionPredicateCondition (ops.orOther left right)
  isfinite := fun value => MixedDivisionObserve "isfinite" [value.re, value.im]
    MixedDivisionCheckedCondition (ops.isfinite value)
  zero := fun tag => MixedDivisionObserveValue "zero" [] (ops.zero tag)
  sign := fun value => MixedDivisionObserveValue "sign" [value] (ops.sign value)
  negate := fun value => MixedDivisionObserveValue "negate" [value] (ops.negate value)
  multiply := fun left right => MixedDivisionObserveValue "multiply" [left, right]
    (ops.multiply left right)
  multiplyThree := fun first second third => MixedDivisionObserveValue "multiplyThree"
    [first, second, third] (ops.multiplyThree first second third)
  publicComplex := fun left right => MixedDivisionObserveValue "complex" [left, right]
    (ops.publicComplex left right)
  fromNaN := fun tag nan => MixedDivisionObserveValue "fromNaN" [] (ops.fromNaN tag nan)
  multiplyImaginaryUnit := fun left right => MixedDivisionObserveValue "multiplyIm" [left]
    (ops.multiplyImaginaryUnit left right)
  add := fun left right => MixedDivisionObserveValue "add" [left, right] (ops.add left right)
  subtract := fun left right => MixedDivisionObserveValue "subtract" [left, right]
    (ops.subtract left right)
  abs := fun value => MixedDivisionObserveValue "abs" [value] (ops.abs value)
  le := fun left right => MixedDivisionObserve "le" [left, right]
    MixedDivisionCheckedCondition (ops.le left right)
  divideTarget := ops.divideTarget
  divideOther := fun left right => MixedDivisionObserveValue "divideOther" [left, right]
    (ops.divideOther left right)
  construct := fun left right => MixedDivisionObserveValue "Complex" [left, right]
    (ops.construct left right)

/-- Observe both accessors on their original complex argument, preserving
actual returned runtime values for the denominator predicate audit. -/
def MixedDivisionObservedParts {E State V : Type}
    (parts : ComponentOps (MixedDivisionM E State) V) :
    ComponentOps (MixedDivisionM E (MixedDivisionWorld E State V)) V where
  real := fun value => MixedDivisionObserve "real" [value.re, value.im]
    (fun _ => .unrelated) (parts.real value) some
  imag := fun value => MixedDivisionObserve "imag" [value.re, value.im]
    (fun _ => .unrelated) (parts.imag value) some

/-- Every completed execution starts with real(a), imag(a), real(b), imag(b),
then tests the two actual denominator accessor results in order.  A shorter
history must end in a failed accessor or predicate call.  Native true at the
first isinf does not permit skipping the second call. -/
def MixedDivisionOpening {E State V : Type} (a b : Complex V)
    (history : List (MixedDivisionReceipt E State V)) : Prop :=
  ∃ bre bim : V,
    (∀ call, history[2]? = some call → call.failure = none → call.returned = some bre) ∧
    (∀ call, history[3]? = some call → call.failure = none → call.returned = some bim) ∧
    let expected : List (String × List V) :=
      [("real", [a.re, a.im]), ("imag", [a.re, a.im]),
       ("real", [b.re, b.im]), ("imag", [b.re, b.im]),
       ("isinf", [bre]), ("isinf", [bim])]
    (history.map (fun call => (call.label, call.arguments))).take 6 =
      expected.take history.length ∧
    (history.length < 6 → ∃ call, history.getLast? = some call ∧ call.failure ≠ none)

/-- All mutations between method entry and exit are accounted for by recorded
callee transitions, including state retained after a thrown exception. -/
def MixedDivisionStateChain {E State V : Type} (initial final : State) :
    List (MixedDivisionReceipt E State V) → Prop
  | [] => final = initial
  | call :: remaining =>
      call.before = initial ∧ MixedDivisionStateChain call.after final remaining

/-- The only locally generated failure is a type assertion on a returned
non-Bool condition.  Its receipt identifies the exact just-completed operation. -/
def MixedDivisionLocalError {E State V : Type} (error : Error E)
    (last : MixedDivisionReceipt E State V) : Prop :=
  error = .typeError "if" ∧ last.failure = none ∧ last.condition = .rejected ∧
  (last.label = "orOther" ∨ last.label = "isfinite" ∨ last.label = "le")

/-- Once the top-level isfinite result selects the infinite-denominator,
finite-numerator branch, both signs precede each single ternary product.  This
is an independent call-order/count invariant, including every failure prefix. -/
def MixedDivisionTernaryOrder {E State V : Type} (complete : Bool)
    (history : List (MixedDivisionReceipt E State V)) : Prop :=
  let check := fun (finiteIndex : Nat) (opening : List String) =>
    match history[finiteIndex]? with
    | none => True
    | some condition =>
        match condition.condition with
        | .accepted true =>
            let expected := opening ++ ["isfinite", "zero", "sign", "sign", "multiplyThree",
              "zero", "negate", "sign", "sign", "multiplyThree", "complex"]
            history.map (fun call => call.label) = expected.take history.length ∧
            (complete = true → history.length = expected.length)
        | _ => True
  match history[6]? with
  | none => True
  | some call =>
      if call.label = "isfinite" then
        check 6 ["real", "imag", "real", "imag", "isinf", "isinf"]
      else if call.label = "orOther" then
        check 7 ["real", "imag", "real", "imag", "isinf", "isinf", "orOther"]
      else True

/-- Independent trace/failure specification, rather than a second copy of the
Smith-division arithmetic.  A callee error is terminal and retains its identity
and post-call state.  A local Boolean assertion retains that same post-call
state.  Normal return admits no failed call receipt. -/
def MixedDivisionAudit {E State V : Type} (a b : Complex V) (initial : State)
    (observation : Option (Except (Error E) V × MixedDivisionWorld E State V)) : Prop :=
  match observation with
  | none => True
  | some (outcome, (final, history)) =>
      MixedDivisionOpening a b history ∧
      MixedDivisionTernaryOrder (match outcome with | .ok _ => true | .error _ => false) history ∧
      MixedDivisionStateChain initial final history ∧
      match outcome with
      | .ok _ => ∀ call ∈ history, call.failure = none
      | .error error =>
          ∃ (earlier : List (MixedDivisionReceipt E State V))
            (last : MixedDivisionReceipt E State V),
            history = earlier ++ [last] ∧
            (∀ call ∈ earlier, call.failure = none) ∧
            final = last.after ∧
            (last.failure = some error ∨ MixedDivisionLocalError error last)

/-- Full-domain eager-check and exception/state invariant for same-component
complex division, including type-changing component accessors and arithmetic and repeated
inherited method selection.  Every selected callee and every runtime dispatch
classification is quantified without behavioral correctness assumptions.
The only input invariant is the source representation: a and b are Complex{t}
with real-valued stored fields, as documented by DivideSameOps.
Julia source: base/complex.jl:360-377. -/
def MixedDivisionOpeningAndFailureAudit : Prop :=
  ∀ (E State V T Other NotBool : Type)
      (ops : DivideSameOps (MixedDivisionM E State) V T Other NotBool)
      (parts : ComponentOps (MixedDivisionM E State) V)
      (tag : T) (a b : Complex V) (initial : State),
    MixedDivisionAudit a b initial
      ((divideSameComplex (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MixedDivisionWorld E State V) Option) (ε := Error E))
        (MixedDivisionObservedOps ops) tag a b (MixedDivisionObservedParts parts)) (initial, []))


open JuliaLean.base.complex.Models2Group9 (assertChecked)

private def divisionTrace {E State V A : Type} (initial final : State)
    (history : List (MixedDivisionReceipt E State V))
    (outcome : Except (Error E) A) : Prop :=
  MixedDivisionStateChain initial final history ∧
  match outcome with
  | .ok _ => ∀ call ∈ history, call.failure = none
  | .error error =>
      ∃ earlier last, history = earlier ++ [last] ∧
        (∀ call ∈ earlier, call.failure = none) ∧
        final = last.after ∧
        (last.failure = some error ∨ MixedDivisionLocalError error last)

private def divisionSafe {E State V A : Type}
    (action : MixedDivisionM E (MixedDivisionWorld E State V) A) : Prop :=
  ∀ world result, action world = some result →
    ∃ suffix, result.2.2 = world.2 ++ suffix ∧
      divisionTrace world.1 result.2.1 suffix result.1

private theorem divisionBind_run {E State A B : Type}
    (action : MixedDivisionM E State A) (next : A → MixedDivisionM E State B)
    (state : State) :
    (action >>= next) state =
      match action state with
      | none => none
      | some (.error error, final) => some (.error error, final)
      | some (.ok value, final) => next value final := by
  cases h : action state with
  | none =>
      simp [bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
        ExceptT.run, ExceptT.pure, StateT.bind, StateT.pure, Option.bind, h]
  | some pair =>
      rcases pair with ⟨outcome, final⟩
      cases outcome <;>
        simp [bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
          ExceptT.run, ExceptT.pure, StateT.bind, StateT.pure, Option.bind, h]

private theorem divisionChain_append {E State V : Type}
    {initial middle final : State}
    {left right : List (MixedDivisionReceipt E State V)}
    (hl : MixedDivisionStateChain initial middle left)
    (hr : MixedDivisionStateChain middle final right) :
    MixedDivisionStateChain initial final (left ++ right) := by
  induction left generalizing initial with
  | nil =>
      change middle = initial at hl
      subst middle
      exact hr
  | cons call rest ih =>
      rcases hl with ⟨hbefore, hrest⟩
      exact ⟨hbefore, ih hrest⟩

private theorem divisionTrace_append {E State V A B : Type}
    {initial middle final : State}
    {left right : List (MixedDivisionReceipt E State V)}
    {value : A} {outcome : Except (Error E) B}
    (hl : divisionTrace initial middle left (.ok value))
    (hr : divisionTrace middle final right outcome) :
    divisionTrace initial final (left ++ right) outcome := by
  refine ⟨divisionChain_append hl.1 hr.1, ?_⟩
  cases outcome with
  | ok result =>
      intro call hcall
      rcases List.mem_append.mp hcall with hleft | hright
      · exact hl.2 call hleft
      · exact hr.2 call hright
  | error error =>
      rcases hr.2 with ⟨earlier, last, hhistory, hgood, hfinal, herror⟩
      refine ⟨left ++ earlier, last, ?_, ?_, hfinal, herror⟩
      · rw [hhistory, List.append_assoc]
      · intro call hcall
        rcases List.mem_append.mp hcall with hleft | hright
        · exact hl.2 call hleft
        · exact hgood call hright

private theorem divisionSafe_pure {E State V A : Type} (value : A) :
    divisionSafe (pure value : MixedDivisionM E (MixedDivisionWorld E State V) A) := by
  intro world result h
  have heq : (Except.ok value, world) = result := by
    exact Option.some.inj h
  subst result
  refine ⟨[], by simp, ?_⟩
  simp [divisionTrace, MixedDivisionStateChain]

private theorem divisionSafe_bind {E State V A B : Type}
    (action : MixedDivisionM E (MixedDivisionWorld E State V) A)
    (next : A → MixedDivisionM E (MixedDivisionWorld E State V) B)
    (ha : divisionSafe action) (hn : ∀ value, divisionSafe (next value)) :
    divisionSafe (action >>= next) := by
  intro world result h
  cases hfirst : action world with
  | none =>
      simp [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run,
        StateT.bind, Option.bind, hfirst] at h
  | some first =>
      rcases first with ⟨outcome, middle⟩
      obtain ⟨left, hleft, htrace⟩ := ha world (outcome, middle) hfirst
      cases outcome with
      | error error =>
          have heq : (Except.error error, middle) = result := by
            simpa [bind, pure, ExceptT.bind, ExceptT.bindCont,
              ExceptT.mk, ExceptT.run, ExceptT.pure,
              StateT.bind, StateT.pure, Option.bind, hfirst] using h
          subst result
          exact ⟨left, hleft, htrace⟩
      | ok value =>
          have hnext : next value middle = some result := by
            simpa [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
              ExceptT.run, StateT.bind, Option.bind, hfirst] using h
          obtain ⟨right, hright, htail⟩ := hn value middle result hnext
          refine ⟨left ++ right, ?_, divisionTrace_append htrace htail⟩
          rw [hright, hleft, List.append_assoc]

private theorem divisionSafe_observe {E State V A : Type}
    (label : String) (arguments : List V)
    (condition : A → MixedDivisionCondition)
    (action : MixedDivisionM E State A) (returned : A → Option V) :
    divisionSafe (MixedDivisionObserve label arguments condition action returned) := by
  intro world result h
  rcases world with ⟨initial, beforeLog⟩
  cases haction : action initial with
  | none => simp [MixedDivisionObserve, haction] at h
  | some pair =>
      rcases pair with ⟨outcome, final⟩
      let receipt : MixedDivisionReceipt E State V :=
        { label, arguments
          failure := match outcome with | .error error => some error | .ok _ => none
          condition := match outcome with | .error _ => .unrelated | .ok value => condition value
          returned := match outcome with | .error _ => none | .ok value => returned value
          before := initial, after := final }
      have heq : (outcome, (final, beforeLog ++ [receipt])) = result := by
        cases outcome <;>
          simpa only [MixedDivisionObserve, haction, Option.some.injEq, receipt] using h
      subst result
      refine ⟨[receipt], rfl, ?_⟩
      cases outcome with
      | ok value => simp [divisionTrace, MixedDivisionStateChain, receipt]
      | error error =>
          refine ⟨⟨rfl, rfl⟩, [], receipt, rfl, ?_, rfl, Or.inl rfl⟩
          simp

private theorem divisionSafe_observeValue {E State V A : Type}
    (label : String) (arguments : List V) (action : MixedDivisionM E State A) :
    divisionSafe (MixedDivisionObserveValue label arguments action) :=
  divisionSafe_observe label arguments (fun _ => .unrelated) action (fun _ => none)

private theorem divisionSafe_observeCheck {E State V A B : Type}
    (label : String) (arguments : List V)
    (condition : A → MixedDivisionCondition)
    (action : MixedDivisionM E State A) (check : A → Except (Error E) B)
    (hbad : ∀ value error, check value = .error error →
      error = .typeError "if" ∧ condition value = .rejected ∧
        (label = "orOther" ∨ label = "isfinite" ∨ label = "le")) :
    divisionSafe
      (MixedDivisionObserve label arguments condition action >>= fun value =>
        fun world => some (check value, world)) := by
  intro world result h
  rcases world with ⟨initial, beforeLog⟩
  cases haction : action initial with
  | none =>
      simp [divisionBind_run, MixedDivisionObserve, haction] at h
  | some pair =>
      rcases pair with ⟨outcome, final⟩
      let receipt : MixedDivisionReceipt E State V :=
        { label, arguments
          failure := match outcome with | .error error => some error | .ok _ => none
          condition := match outcome with | .error _ => .unrelated | .ok value => condition value
          returned := none, before := initial, after := final }
      have heq :
          ((match outcome with | .error error => .error error | .ok value => check value),
            (final, beforeLog ++ [receipt])) = result := by
        cases outcome <;>
          exact Option.some.inj (by simpa [divisionBind_run, MixedDivisionObserve, haction, receipt] using h)
      subst result
      refine ⟨[receipt], rfl, ?_⟩
      cases outcome with
      | error error =>
          refine ⟨⟨rfl, rfl⟩, [], receipt, rfl, ?_, rfl, Or.inl rfl⟩
          simp
      | ok value =>
          cases hcheck : check value with
          | ok checked =>
              simp [divisionTrace, MixedDivisionStateChain, receipt, hcheck]
          | error error =>
              dsimp only [divisionTrace]
              rw [hcheck]
              obtain ⟨herror, hcondition, hlabel⟩ := hbad value error hcheck
              refine ⟨⟨rfl, rfl⟩, [], receipt, rfl, ?_, rfl, Or.inr ?_⟩
              · simp
              · exact ⟨herror, rfl, hcondition, hlabel⟩

private theorem divisionSafe_checked {E State V Other : Type}
    (label : String) (arguments : List V)
    (action : MixedDivisionM E State (Checked Bool Other))
    (hlabel : label = "orOther" ∨ label = "isfinite" ∨ label = "le") :
    divisionSafe (do
      let value ← MixedDivisionObserve label arguments MixedDivisionCheckedCondition action
      assertChecked (E := E) "if" value) := by
  let check : Checked Bool Other → Except (Error E) Bool := fun value =>
    match value with | .accepted result => .ok result | .rejected _ => .error (.typeError "if")
  have hparse :
      (fun value : Checked Bool Other =>
        (assertChecked (E := E) "if" value :
          MixedDivisionM E (MixedDivisionWorld E State V) Bool)) =
      (fun value world => some (check value, world)) := by
    funext value world
    cases value <;> rfl
  change divisionSafe
    (MixedDivisionObserve label arguments MixedDivisionCheckedCondition action >>=
      fun value => assertChecked (E := E) "if" value)
  rw [hparse]
  apply divisionSafe_observeCheck
  intro value error h
  cases value with
  | accepted result => cases h
  | rejected other =>
      cases h
      exact ⟨rfl, rfl, hlabel⟩

private theorem divisionSafe_predicate {E State V Other : Type}
    (label : String) (arguments : List V)
    (action : MixedDivisionM E State (PredicateValue Other))
    (hlabel : label = "orOther" ∨ label = "isfinite" ∨ label = "le") :
    divisionSafe (do
      let value ← MixedDivisionObserve label arguments MixedDivisionPredicateCondition action
      match value with
      | .boolean result => pure result
      | .other _ => throwThe (Error E) (.typeError "if")) := by
  let check : PredicateValue Other → Except (Error E) Bool := fun value =>
    match value with | .boolean result => .ok result | .other _ => .error (.typeError "if")
  have hparse :
      (fun value : PredicateValue Other =>
        (match value with
         | .boolean result => pure result
         | .other _ => throwThe (Error E) (.typeError "if") :
          MixedDivisionM E (MixedDivisionWorld E State V) Bool)) =
      (fun value world => some (check value, world)) := by
    funext value world
    cases value <;> rfl
  change divisionSafe
    (MixedDivisionObserve label arguments MixedDivisionPredicateCondition action >>= _)
  rw [hparse]
  apply divisionSafe_observeCheck
  intro value error h
  cases value with
  | boolean result => cases h
  | other value =>
      cases h
      exact ⟨rfl, rfl, hlabel⟩

private theorem divisionSafe_checkedBind {E State V Other A : Type}
    (label : String) (arguments : List V)
    (action : MixedDivisionM E State (Checked Bool Other))
    (hlabel : label = "orOther" ∨ label = "isfinite" ∨ label = "le")
    (next : Bool → MixedDivisionM E (MixedDivisionWorld E State V) A)
    (hn : ∀ value, divisionSafe (next value)) :
    divisionSafe (do
      let value ← MixedDivisionObserve label arguments MixedDivisionCheckedCondition action
      let condition ← assertChecked (E := E) "if" value
      next condition) := by
  simpa only [bind_assoc] using
    (divisionSafe_bind _ next (divisionSafe_checked label arguments action hlabel) hn)

private theorem divisionSafe_predicateBind {E State V Other A : Type}
    (label : String) (arguments : List V)
    (action : MixedDivisionM E State (PredicateValue Other))
    (hlabel : label = "orOther" ∨ label = "isfinite" ∨ label = "le")
    (next : Bool → MixedDivisionM E (MixedDivisionWorld E State V) A)
    (hn : ∀ value, divisionSafe (next value)) :
    divisionSafe (do
      let value ← MixedDivisionObserve label arguments MixedDivisionPredicateCondition action
      let condition ← match value with
        | .boolean result => pure result
        | .other _ => throwThe (Error E) (.typeError "if")
      next condition) := by
  have hsafe := divisionSafe_bind _ next (divisionSafe_predicate label arguments action hlabel) hn
  simp only [bind_assoc] at hsafe
  refine Eq.mp (congrArg divisionSafe ?_) hsafe
  apply congrArg (fun k => _ >>= k)
  funext value
  cases value <;> simp [ExceptT.bind_throw]

private theorem divisionSafe_branch {E State V A : Type} (p : Prop) [d : Decidable p]
    (no : ¬p → MixedDivisionM E (MixedDivisionWorld E State V) A)
    (yes : p → MixedDivisionM E (MixedDivisionWorld E State V) A)
    (hn : ∀ h, divisionSafe (no h)) (hy : ∀ h, divisionSafe (yes h)) :
    divisionSafe (Decidable.rec no yes d) := by
  cases d with
  | isFalse h => exact hn h
  | isTrue h => exact hy h

private theorem divisionSafe_method {E State V T Other NotBool : Type}
    (ops : DivideSameOps (MixedDivisionM E State) V T Other NotBool)
    (parts : ComponentOps (MixedDivisionM E State) V) :
    ∀ tag a b, divisionSafe
      (divideSameComplex (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MixedDivisionWorld E State V) Option) (ε := Error E))
        (MixedDivisionObservedOps ops) tag a b (MixedDivisionObservedParts parts)) := by
  apply JuliaLean.base.complex.Models2Group9.divideSameComplex.fixpoint_induct
    (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT (MixedDivisionWorld E State V) Option) (ε := Error E))
    (ops := MixedDivisionObservedOps ops)
    (parts := MixedDivisionObservedParts parts)
    (motive := fun recur => ∀ tag a b, divisionSafe (recur tag a b))
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : T) (f : Complex V → Complex V → MixedDivisionM E (MixedDivisionWorld E State V) V) =>
        ∀ a b, divisionSafe (f a b))
      (fun _ => Lean.Order.admissible_pi_apply
        (P := fun (_ : Complex V) (f : Complex V → MixedDivisionM E (MixedDivisionWorld E State V) V) =>
          ∀ b, divisionSafe (f b))
        (fun _ => Lean.Order.admissible_pi_apply
          (P := fun (_ : Complex V) (f : MixedDivisionM E (MixedDivisionWorld E State V) V) => divisionSafe f)
          (fun _ => Lean.Order.admissible_pi_apply
            (P := fun (world : MixedDivisionWorld E State V) (run : Option (Except (Error E) V × MixedDivisionWorld E State V)) =>
              ∀ result, run = some result → ∃ suffix, result.2.2 = world.2 ++ suffix ∧
                divisionTrace world.1 result.2.1 suffix result.1)
            (fun _ => Lean.Order.admissible_pi _ (fun result => Lean.Order.Option.admissible_eq_some _ result)))))
  · intro recur ih tag a b
    have hdivide (x y : V) : divisionSafe
        (match ops.divideTarget x y with
         | .inherited nextTag nextA nextB => recur nextTag nextA nextB
         | .selectedOther =>
             MixedDivisionObserveValue "divideOther" [x, y] (ops.divideOther x y)) := by
      cases ops.divideTarget x y with
      | inherited nextTag nextA nextB => exact ih nextTag nextA nextB
      | selectedOther => exact divisionSafe_observeValue _ _ _
    dsimp only [MixedDivisionObservedOps, MixedDivisionObservedParts]
    repeat' (
      try simp only [bind_assoc, pure_bind, ExceptT.bind_throw]
      first
      | exact divisionSafe_pure _
      | exact divisionSafe_observe _ _ _ _ _
      | exact divisionSafe_observeValue _ _ _
      | exact hdivide _ _
      | exact ih _ _ _
      | exact divisionSafe_checked _ _ _ (by simp)
      | exact divisionSafe_predicate _ _ _ (by simp)
      | refine divisionSafe_checkedBind _ _ _ (by simp) _ (fun value => ?_)
      | refine divisionSafe_predicateBind _ _ _ (by simp) _ (fun value => ?_)
      | refine divisionSafe_bind _ _ ?_ (fun value => ?_)
      | (apply divisionSafe_branch <;> intro)
      | split)

private def divisionHeads {E State V A : Type} (a b : Complex V)
    (observation : Option (Except (Error E) A × MixedDivisionWorld E State V)) : Prop :=
  match observation with
  | none => True
  | some (outcome, world) =>
      MixedDivisionOpening a b world.2 ∧
      MixedDivisionTernaryOrder (match outcome with | .ok _ => true | .error _ => false) world.2

private theorem divisionHeads_of_safe {E State V A : Type}
    (a b : Complex V)
    (action : MixedDivisionM E (MixedDivisionWorld E State V) A)
    (world : MixedDivisionWorld E State V)
    (hprefix : ∀ suffix complete,
      MixedDivisionOpening a b (world.2 ++ suffix) ∧
      MixedDivisionTernaryOrder complete (world.2 ++ suffix))
    (hsafe : divisionSafe action) : divisionHeads a b (action world) := by
  cases hrun : action world with
  | none => trivial
  | some result =>
      obtain ⟨suffix, hhistory, htrace⟩ := hsafe world result hrun
      change MixedDivisionOpening a b result.2.2 ∧
        MixedDivisionTernaryOrder
          (match result.1 with | .ok _ => true | .error _ => false) result.2.2
      rw [hhistory]
      exact hprefix suffix _

private theorem divisionTake_all {A : Type} (values : List A) (count : Nat)
    (hlen : values.length ≤ count) : values.take count = values := by
  induction values generalizing count with
  | nil => simp
  | cons value rest ih =>
      cases count with
      | zero => simp at hlen
      | succ count =>
          change rest.length + 1 ≤ count + 1 at hlen
          have hrest : rest.length ≤ count := by omega
          change value :: rest.take count = value :: rest
          rw [ih count hrest]

private def divisionReceipt {E State V A : Type}
    (label : String) (arguments : List V) (condition : A → MixedDivisionCondition)
    (returned : A → Option V) (before after : State) (outcome : Except (Error E) A) :
    MixedDivisionReceipt E State V :=
  { label, arguments
    failure := match outcome with | .error error => some error | .ok _ => none
    condition := match outcome with | .error _ => .unrelated | .ok value => condition value
    returned := match outcome with | .error _ => none | .ok value => returned value
    before, after }

private theorem divisionObserve_run {E State V A : Type}
    (label : String) (arguments : List V) (condition : A → MixedDivisionCondition)
    (action : MixedDivisionM E State A) (returned : A → Option V)
    (state : State) (history : List (MixedDivisionReceipt E State V)) :
    MixedDivisionObserve label arguments condition action returned (state, history) =
      match action state with
      | none => none
      | some (.error error, final) =>
          some (.error error,
            (final, history ++ [divisionReceipt label arguments condition returned state final (.error error)]))
      | some (.ok value, final) =>
          some (.ok value,
            (final, history ++ [divisionReceipt label arguments condition returned state final (.ok value)])) := by
  cases h : action state with
  | none => simp [MixedDivisionObserve, h]
  | some pair =>
      rcases pair with ⟨outcome, final⟩
      cases outcome <;> simp [MixedDivisionObserve, divisionReceipt, h]

private theorem divisionObserve_bind {E State V A B : Type}
    (label : String) (arguments : List V) (condition : A → MixedDivisionCondition)
    (action : MixedDivisionM E State A) (returned : A → Option V)
    (next : A → MixedDivisionM E (MixedDivisionWorld E State V) B)
    (state : State) (history : List (MixedDivisionReceipt E State V)) :
    (MixedDivisionObserve label arguments condition action returned >>= next) (state, history) =
      match action state with
      | none => none
      | some (.error error, final) =>
          some (.error error,
            (final, history ++ [divisionReceipt label arguments condition returned state final (.error error)]))
      | some (.ok value, final) =>
          next value
            (final, history ++ [divisionReceipt label arguments condition returned state final (.ok value)]) := by
  rw [divisionBind_run, divisionObserve_run]
  cases h : action state with
  | none => rfl
  | some pair =>
      rcases pair with ⟨outcome, final⟩
      cases outcome <;> rfl

private theorem divisionPure_run {E State A : Type} (value : A) (state : State) :
    (pure value : MixedDivisionM E State A) state = some (.ok value, state) := rfl

private theorem divisionThrow_run {E State A : Type} (error : Error E) (state : State) :
    (throwThe (Error E) error : MixedDivisionM E State A) state = some (.error error, state) := rfl

private theorem divisionThrow_bind {E State A B : Type} (error : Error E)
    (next : A → MixedDivisionM E State B) :
    ((throwThe (Error E) error : MixedDivisionM E State A) >>= next) =
      (throwThe (Error E) error : MixedDivisionM E State B) := rfl

local macro "division_packet_safe" hmethod:ident : tactic => `(tactic|
  (repeat' (
    try simp only [bind_assoc, pure_bind, ExceptT.bind_throw]
    first
    | exact divisionSafe_pure _
    | exact divisionSafe_observe _ _ _ _ _
    | exact divisionSafe_observeValue _ _ _
    | exact $hmethod _ _ _
    | exact divisionSafe_checked _ _ _ (by simp)
    | exact divisionSafe_predicate _ _ _ (by simp)
    | refine divisionSafe_checkedBind _ _ _ (by simp) _ (fun value => ?_)
    | refine divisionSafe_predicateBind _ _ _ (by simp) _ (fun value => ?_)
    | refine divisionSafe_bind _ _ ?_ (fun value => ?_)
    | (apply divisionSafe_branch <;> intro)
    | split)))

local macro "division_packet_heads" : tactic => `(tactic|
  (simp [divisionHeads, MixedDivisionOpening, MixedDivisionTernaryOrder,
    MixedDivisionPredicateCondition, MixedDivisionCheckedCondition,
    divisionReceipt, List.map_append, List.take_append] <;> try omega))

local macro "division_packet_step" hmethod:ident : tactic => `(tactic|
  (try dsimp only [MixedDivisionObservedOps, MixedDivisionObservedParts,
      MixedDivisionObserveValue, assertChecked]
   try simp only [bind_assoc, pure_bind, ExceptT.bind_throw]
   first
   | (solve
       | apply divisionHeads_of_safe
         · intro suffix complete
           division_packet_heads
         · division_packet_safe $hmethod)
   | (rw [divisionObserve_bind]; split)
   | (rw [divisionObserve_run]; split)
   | rw [divisionPure_run]
   | rw [divisionThrow_run]
   | split))

private theorem divisionHeads_method {E State V T Other NotBool : Type}
    (ops : DivideSameOps (MixedDivisionM E State) V T Other NotBool)
    (parts : ComponentOps (MixedDivisionM E State) V)
    (tag : T) (a b : Complex V) (initial : State) :
    divisionHeads a b
      ((divideSameComplex (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MixedDivisionWorld E State V) Option) (ε := Error E))
        (MixedDivisionObservedOps ops) tag a b (MixedDivisionObservedParts parts)) (initial, [])) := by
  letI : Nonempty V := ⟨a.re⟩
  have hmethod := divisionSafe_method ops parts
  unfold divideSameComplex
  repeat' division_packet_step hmethod
  all_goals try simp only [divisionThrow_bind, divisionThrow_run]
  all_goals try division_packet_heads
  all_goals split <;> simp_all only [MixedDivisionCondition.accepted.injEq,
    Bool.false_eq_true, Bool.true_eq_false]


def MixedDivisionOpeningAndFailureAuditReasonable : Prop :=
  MixedDivisionOpeningAndFailureAudit

theorem MixedDivisionOpeningAndFailureAuditReasonable_weaken :
    MixedDivisionOpeningAndFailureAudit → MixedDivisionOpeningAndFailureAuditReasonable := by
  intro h
  apply h

theorem MixedDivisionOpeningAndFailureAuditReasonable_proven :
    MixedDivisionOpeningAndFailureAuditReasonable := by
  intro E State V T Other NotBool ops parts tag a b initial
  let action := divideSameComplex (E := E)
    (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT (MixedDivisionWorld E State V) Option) (ε := Error E))
    (MixedDivisionObservedOps ops) tag a b (MixedDivisionObservedParts parts)
  have hsafe : divisionSafe action := divisionSafe_method ops parts tag a b
  have hheads : divisionHeads a b (action (initial, [])) :=
    divisionHeads_method ops parts tag a b initial
  change MixedDivisionAudit a b initial (action (initial, []))
  cases hrun : action (initial, []) with
  | none => trivial
  | some result =>
      obtain ⟨suffix, hhistory, htrace⟩ := hsafe (initial, []) result hrun
      simp only [List.nil_append] at hhistory
      have hhead : MixedDivisionOpening a b result.2.2 ∧
          MixedDivisionTernaryOrder
            (match result.1 with | .ok _ => true | .error _ => false) result.2.2 := by
        simpa only [hrun, divisionHeads] using hheads
      rw [← hhistory] at htrace
      exact ⟨hhead.1, hhead.2, htrace.1, htrace.2⟩

theorem MixedDivisionOpeningAndFailureAudit_proven :
    MixedDivisionOpeningAndFailureAudit := by
  exact MixedDivisionOpeningAndFailureAuditReasonable_proven
end JuliaLean.Proofs.base.complex.Models2Group9
