import JuliaLean.Proofs.base.complex.evaluation.primitive_observation

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.base.complex JuliaLean.base.complex.Models2Group9

/-!
Full selected-getter observations supplement the inherited/native-coordinate
properties.  No getter law is assumed.  Each selected query can change the
runtime value's type, mutate, throw, or diverge; the universal carrier A retains
those values.  The observations constrain call histories and error boundaries,
not an expected second execution of the source algorithm.
-/

def EarlyGetterObservedParts {E State A : Type}
    (parts : ComponentOps (MiddleM E State) A) :
    ComponentOps (MiddleM E (MiddleWorld E State)) A where
  real := fun value => MiddleObserve "real" (parts.real value)
  imag := fun value => MiddleObserve "imag" (parts.imag value)

/-- Typed complex conversion queries real before imaginary and constructs
only after both queries return.  Every selected error retains its post-call
state and suppresses later calls.  Invariant: base/complex.jl:43. -/
def ConstructorTypedComplexSelectedGetters : Prop :=
  ∀ (E State A Result : Type)
      (parts : ComponentOps (MiddleM E State) A)
      (ops : TypedComplexConstructorOps (MiddleM E State) A Result)
      (z : Complex A) (state : State),
    MiddleAudit (MiddleOnePath ["real", "imag", "construct"])
      MiddleNoLocalError state
      ((complexTypedComplex
        ({ construct := fun r i => MiddleObserve "construct" (ops.construct r i) } :
          TypedComplexConstructorOps (MiddleM E (MiddleWorld E State)) A Result)
        z (EarlyGetterObservedParts parts)).run (state, []))

def EarlyGetterIsRealPrefix {m : Type → Type} {A R : Type}
    (target : IsRealDispatch m A R) : List String :=
  match target with
  | .inherited _ => ["imag", "isreal"]
  | .selectedCustom _ => ["isreal"]

def EarlyGetterCheckedResultInfo {T Other : Type} : Checked T Other → String
  | .accepted _ => "accepted"
  | .rejected _ => "rejected"

/-- Explicit checks remain at their respective source boundaries after
arbitrary selected getters.  False realness must skip the real query; a bad
getter or constructor result is never replaced by a successful default.
Invariant: base/complex.jl:44-45,149. -/
def ComplexRealConversionSelectedGetters : Prop :=
  ∀ (E State A T NotBool NotT : Type)
      (parts : ComponentOps (MiddleM (Error E) State) A)
      (ops : RealConversionOps (MiddleM (Error E) State) A T NotBool NotT)
      (z : Complex A) (state : State),
    let opening := EarlyGetterIsRealPrefix ops.isreal
    let traced : RealConversionOps
        (MiddleM (Error E) (MiddleWorld (Error E) State)) A T NotBool NotT :=
      { isreal := MiddleObserveCheckedIsReal ops.isreal
        construct := fun value => MiddleObserveInfo "construct"
          EarlyGetterCheckedResultInfo (ops.construct value)
        typeName := ops.typeName }
    let observed := (realFromComplex (E := E) traced z
      (EarlyGetterObservedParts parts)).run (state, [])
    MiddleAudit (fun labels => labels = opening ++ ["real", "construct"])
      (fun error labels =>
        (labels = opening ∧ (error = .typeError "if" ∨
          error = .jl (.inexactError ops.typeName))) ∨
        (labels = opening ++ ["real", "construct"] ∧
          error = .typeError "T(real(z))::T")) state observed ∧
    MiddleOutcomeCheck (fun outcome history =>
      (MiddleDetails "isreal" history = ["false"] →
        outcome = .error (.jl (.inexactError ops.typeName)) ∧
          MiddleLabels history = opening) ∧
      (MiddleDetails "isreal" history = ["rejected"] →
        outcome = .error (.typeError "if") ∧ MiddleLabels history = opening) ∧
      (MiddleDetails "construct" history = ["rejected"] →
        outcome = .error (.typeError "T(real(z))::T")) ∧
      (MiddleDetails "construct" history = ["accepted"] →
        ∃ value, outcome = .ok value)) observed

def EarlyGetterObservedPredicates {E State A Other : Type}
    (ops : PredicateOps (MiddleM E State) A Other) :
    PredicateOps (MiddleM E (MiddleWorld E State)) A Other where
  isreal := match ops.isreal with
    | .inherited call => .inherited (fun value =>
        MiddleObserveInfo "isreal" MiddlePredicateInfo (call value))
    | .selectedCustom call => .selectedCustom (fun value =>
        MiddleObserveInfo "isreal" MiddlePredicateInfo (call value))
  isinteger := fun value => MiddleObserveInfo "isinteger" MiddlePredicateInfo (ops.isinteger value)
  isfinite := fun value => MiddleObserveInfo "isfinite" MiddlePredicateInfo (ops.isfinite value)
  isnan := fun value => MiddleObserveInfo "isnan" MiddlePredicateInfo (ops.isnan value)
  isinf := fun value => MiddleObserveInfo "isinf" MiddlePredicateInfo (ops.isinf value)
  iszero := fun value => MiddleObserveInfo "iszero" MiddlePredicateInfo (ops.iszero value)
  isone := fun value => MiddleObserveInfo "isone" MiddlePredicateInfo (ops.isone value)
  andOther := fun left right => MiddleObserveInfo "and" MiddlePredicateInfo (ops.andOther left right)
  orOther := fun left right => MiddleObserveInfo "or" MiddlePredicateInfo (ops.orOther left right)

def EarlyGetterPredicateDetails {E State : Type} (history : List (MiddleCall E State)) :
    List String :=
  (history.filter (fun call =>
    ["isreal", "isinteger", "isfinite", "isnan", "isinf", "iszero", "isone"].contains call.label)).map
      (fun call => call.detail)

/-- The two actual predicate receipts determine native truth behavior versus
selected non-Bool combination.  A later component query is observable even
when the first result would suffice for a short-circuit Boolean operation. -/
def EarlyGetterPredicateGate {E State Other : Type} (disjunction : Bool)
    (basePath : List String)
    (observed : Option (Except (E × MiddleWorld E State)
      (PredicateValue Other × MiddleWorld E State))) : Prop :=
  MiddleOutcomeCheck (fun outcome history =>
    match EarlyGetterPredicateDetails history with
    | [left, right] =>
        if (left = "true" ∨ left = "false") ∧ (right = "true" ∨ right = "false") then
          MiddleLabels history = basePath ∧
          ∃ answer : Bool, outcome = .ok (.boolean answer) ∧
            (if disjunction then answer = true ↔ left = "true" ∨ right = "true"
             else answer = true ↔ left = "true" ∧ right = "true")
        else if left ≠ "" ∧ right ≠ "" ∧ (left = "other" ∨ right = "other") then
          MiddleLabels history = basePath ++ [if disjunction then "or" else "and"]
        else True
    | _ => True) observed

/-- Classifier call histories include every component query, preserve eager
evaluation, and expose all selected errors and state changes.  The predicate
record and getter record range independently over their complete domains.
Invariant: base/complex.jl:150-155. -/
def EarlyGetterPredicateAudit {E State A Other : Type}
    (method : PredicateOps (MiddleM E (MiddleWorld E State)) A Other →
      Complex A → ComponentOps (MiddleM E (MiddleWorld E State)) A →
      MiddleM E (MiddleWorld E State) (PredicateValue Other))
    (disjunction : Bool) (basePath : List String)
    (parts : ComponentOps (MiddleM E State) A)
    (ops : PredicateOps (MiddleM E State) A Other) (z : Complex A) (state : State) : Prop :=
  let observed := (method (EarlyGetterObservedPredicates ops) z
    (EarlyGetterObservedParts parts)).run (state, [])
  MiddleAudit (fun labels => labels = basePath ∨
      labels = basePath ++ [if disjunction then "or" else "and"])
    MiddleNoLocalError state observed ∧
  EarlyGetterPredicateGate disjunction basePath observed

/-- Full-domain selected getter and eager predicate invariant, including
inherited isreal's selected imag call.  Invariant: base/complex.jl:150. -/
def IntegerComplexSelectedGetters : Prop :=
  ∀ (E State A Other : Type) (parts : ComponentOps (MiddleM E State) A)
      (ops : PredicateOps (MiddleM E State) A Other) (z : Complex A) (state : State),
    EarlyGetterPredicateAudit (fun ops z parts => integerComplex ops z parts) false
      (EarlyGetterIsRealPrefix ops.isreal ++ ["real", "isinteger"]) parts ops z state

/-- Both arbitrary component queries and finite predicates are eager.
Invariant: base/complex.jl:151. -/
def FiniteComplexSelectedGetters : Prop :=
  ∀ (E State A Other : Type) (parts : ComponentOps (MiddleM E State) A)
      (ops : PredicateOps (MiddleM E State) A Other) (z : Complex A) (state : State),
    EarlyGetterPredicateAudit (fun ops z parts => finiteComplex ops z parts) false
      ["real", "isfinite", "imag", "isfinite"] parts ops z state

/-- NaN queries preserve selected getters even after a true first predicate.
Invariant: base/complex.jl:152. -/
def NaNComplexSelectedGetters : Prop :=
  ∀ (E State A Other : Type) (parts : ComponentOps (MiddleM E State) A)
      (ops : PredicateOps (MiddleM E State) A Other) (z : Complex A) (state : State),
    EarlyGetterPredicateAudit (fun ops z parts => nanComplex ops z parts) true
      ["real", "isnan", "imag", "isnan"] parts ops z state

/-- Infinity queries preserve selected getter mutation and failure.
Invariant: base/complex.jl:153. -/
def InfiniteComplexSelectedGetters : Prop :=
  ∀ (E State A Other : Type) (parts : ComponentOps (MiddleM E State) A)
      (ops : PredicateOps (MiddleM E State) A Other) (z : Complex A) (state : State),
    EarlyGetterPredicateAudit (fun ops z parts => infiniteComplex ops z parts) true
      ["real", "isinf", "imag", "isinf"] parts ops z state

/-- Zero classification includes both selected component-query outcomes.
Invariant: base/complex.jl:154. -/
def ZeroComplexSelectedGetters : Prop :=
  ∀ (E State A Other : Type) (parts : ComponentOps (MiddleM E State) A)
      (ops : PredicateOps (MiddleM E State) A Other) (z : Complex A) (state : State),
    EarlyGetterPredicateAudit (fun ops z parts => zeroComplex ops z parts) false
      ["real", "iszero", "imag", "iszero"] parts ops z state

/-- One classification retains separate one/zero tests and selected queries.
Invariant: base/complex.jl:155. -/
def OneComplexSelectedGetters : Prop :=
  ∀ (E State A Other : Type) (parts : ComponentOps (MiddleM E State) A)
      (ops : PredicateOps (MiddleM E State) A Other) (z : Complex A) (state : State),
    EarlyGetterPredicateAudit (fun ops z parts => oneComplex ops z parts) false
      ["real", "isone", "imag", "iszero"] parts ops z state

theorem constructorTypedComplexSelectedGetters_proven : ConstructorTypedComplexSelectedGetters := by
  intro E State A Result parts ops z state
  unfold complexTypedComplex
  dsimp only [EarlyGetterObservedParts]
  middle_observe_steps
  all_goals finish_middle_audit

private theorem middleBindAssoc {E S A B C : Type} (first : MiddleM E S A)
    (second : A → MiddleM E S B) (last : B → MiddleM E S C) :
    ((first >>= second) >>= last) = (first >>= fun value => second value >>= last) := by
  apply congrArg MiddleM.mk
  funext state
  cases h : first.run state with
  | none => simp [bind, h]
  | some result => cases result <;> rename_i pair <;> cases pair <;> simp [bind, h]

private theorem middlePureBind {E S A B : Type} (value : A) (next : A → MiddleM E S B) :
    ((pure value : MiddleM E S A) >>= next) = next value := rfl

private theorem middleThrowBind {E S A B : Type} (error : E) (next : A → MiddleM E S B) :
    ((throwThe E error : MiddleM E S A) >>= next) = (throwThe E error : MiddleM E S B) := rfl

local macro "getter_predicate_steps" : tactic => `(tactic|
  repeat' (first
   | rw [middleBindAssoc]
   | (rw [middleObserveInfoBindRun]; split)
   | (rw [middleObserveInfoRun]; split)))

local macro "finish_getter_predicate" : tactic => `(tactic|
  (constructor
   all_goals dsimp only [EarlyGetterObservedParts, EarlyGetterObservedPredicates,
     EarlyGetterIsRealPrefix, MiddleObserve]
   all_goals try simp only [Bool.false_eq_true, eq_self, ite_false, ite_true, ↓reduceIte]
   all_goals getter_predicate_steps
   all_goals repeat' (rename (PredicateValue _) => p; cases p)
   all_goals repeat' (rename Bool => b; cases b)
   all_goals try simp only [predicateAnd, predicateOr]
   all_goals getter_predicate_steps
   all_goals try simp only [pure, MiddleOutcomeCheck, EarlyGetterPredicateGate,
     EarlyGetterPredicateDetails, MiddlePredicateInfo, MiddleLabels, List.filter_cons,
     List.filter_append, List.filter_nil, List.map_cons, List.map_nil, List.append_nil,
     List.nil_append, ↓reduceIte]
   all_goals first
   | exact True.intro
   | rfl
   | contradiction
   | solve | simp [MiddlePredicateInfo, MiddleLabels, List.filter_cons]
   | solve | change ["and"] = ["and"]; rfl
   | solve | change ["or"] = ["or"]; rfl
   | finish_middle_audit))

theorem integerComplexSelectedGetters_proven : IntegerComplexSelectedGetters := by
  intro E State A Other parts ops z state
  rcases ops with ⟨(_ | _), _, _, _, _, _, _, _, _⟩ <;>
    unfold EarlyGetterPredicateAudit integerComplex isRealComplex <;>
    finish_getter_predicate

theorem finiteComplexSelectedGetters_proven : FiniteComplexSelectedGetters := by
  intro E State A Other parts ops z state
  unfold EarlyGetterPredicateAudit finiteComplex
  finish_getter_predicate

theorem nanComplexSelectedGetters_proven : NaNComplexSelectedGetters := by
  intro E State A Other parts ops z state
  unfold EarlyGetterPredicateAudit nanComplex
  finish_getter_predicate

theorem infiniteComplexSelectedGetters_proven : InfiniteComplexSelectedGetters := by
  intro E State A Other parts ops z state
  unfold EarlyGetterPredicateAudit infiniteComplex
  finish_getter_predicate

theorem zeroComplexSelectedGetters_proven : ZeroComplexSelectedGetters := by
  intro E State A Other parts ops z state
  unfold EarlyGetterPredicateAudit zeroComplex
  finish_getter_predicate

theorem oneComplexSelectedGetters_proven : OneComplexSelectedGetters := by
  intro E State A Other parts ops z state
  unfold EarlyGetterPredicateAudit oneComplex
  finish_getter_predicate

theorem complexRealConversionSelectedGetters_proven : ComplexRealConversionSelectedGetters := by
  intro E State A T NotBool NotT parts ops z state
  rcases ops with ⟨(_ | _), _, _⟩ <;>
    dsimp only [EarlyGetterIsRealPrefix, MiddleObserveCheckedIsReal] <;>
    unfold realFromComplex isRealComplex
  all_goals constructor
  all_goals
    dsimp only [EarlyGetterObservedParts, MiddleObserve]
    getter_predicate_steps
  all_goals repeat' (rename (Checked _ _) => v; cases v)
  all_goals repeat' (rename Bool => b; cases b)
  all_goals try simp only [assertChecked, middlePureBind, middleThrowBind,
    Bool.false_eq_true, eq_self, ite_false, ite_true, ↓reduceIte]
  all_goals getter_predicate_steps
  all_goals repeat' (rename (Checked _ _) => v; cases v)
  all_goals
    simp [pure, throwThe, MonadExceptOf.throw, MiddleOutcomeCheck, MiddleDetails,
      MiddleCheckedInfo, EarlyGetterCheckedResultInfo, MiddleAudit, MiddlePrefix, MiddleLabels,
      MiddleLastState, List.mem_cons, List.filter_cons]
  all_goals first
    | refine ⟨[], _, rfl, ?_⟩ <;> simp
    | refine ⟨[_], _, rfl, ?_⟩ <;> simp
    | refine ⟨[_, _], _, rfl, ?_⟩ <;> simp
    | refine ⟨[_, _, _], _, rfl, ?_⟩ <;> simp

theorem middleRealEqualityAudit_proven : MiddleRealEqualityAudit := by
  intro E State R A NotBool Other ops parts x z state
  rcases ops with ⟨(_ | _), _⟩ <;>
    dsimp only [MiddleIsRealPath, MiddleObserveCheckedIsReal] <;>
    unfold equalRealComplex isRealComplex
  all_goals constructor
  all_goals
    dsimp only [MiddleObserveParts, MiddleObserve]
    getter_predicate_steps
  all_goals repeat' (rename (Checked _ _) => v; cases v)
  all_goals repeat' (rename Bool => b; cases b)
  all_goals try simp only [assertChecked, middlePureBind, middleThrowBind,
    Bool.false_eq_true, eq_self, ite_false, ite_true, ↓reduceIte]
  all_goals getter_predicate_steps
  all_goals
    simp [pure, throwThe, MonadExceptOf.throw, MiddleOutcomeCheck, MiddleDetails,
      MiddleCheckedInfo, MiddleConditionGate, MiddleAudit, MiddlePrefix, MiddleLabels,
      MiddleLastState, MiddleOnePath, List.mem_cons, List.filter_cons]
  all_goals first
    | exact ⟨[], rfl⟩
    | exact ⟨["equal"], rfl⟩
    | refine ⟨[], _, rfl, ?_⟩ <;> simp
    | refine ⟨[_], _, rfl, ?_⟩ <;> simp
    | refine ⟨[_, _], _, rfl, ?_⟩ <;> simp
    | refine ⟨[_, _, _], _, rfl, ?_⟩ <;> simp

end JuliaLean.Proofs.base.complex.Models2Group9


namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.base.complex JuliaLean.base.complex.Models2Group9

/-- Standard transformer interpretation with retained failure state and true
partiality.  No absent computation is replaced by a default Julia value. -/
abbrev RootM (E State A : Type) := ExceptT (Error E) (StateT State Option) A

structure RootReceipt (E State : Type) where
  label : String
  detail : String
  failure : Option (Error E)
  before : State
  after : State

abbrev RootWorld (E State : Type) := State × List (RootReceipt E State)

/-- Run each actual callee once; observing it adds no effects visible to the
callee.  The record retains exact exception identity and both boundary states. -/
def rootObserveInfo {E State A : Type} (label : String) (detail : A → String)
    (action : RootM E State A) : RootM E (RootWorld E State) A := fun (state, history) =>
  match action state with
  | none => none
  | some (outcome, final) =>
      let receipt : RootReceipt E State :=
        { label
          detail := match outcome with | .ok value => detail value | .error _ => ""
          failure := match outcome with | .ok _ => none | .error error => some error
          before := state, after := final }
      some (outcome, (final, history ++ [receipt]))

def rootObserve {E State A : Type} (label : String) (action : RootM E State A) :
    RootM E (RootWorld E State) A := rootObserveInfo label (fun _ => "") action

def RootStateChain {E State : Type} (initial final : State) : List (RootReceipt E State) → Prop
  | [] => final = initial
  | receipt :: rest => receipt.before = initial ∧ RootStateChain receipt.after final rest

/-- A completed recursive execution begins at its documented first external
call.  All mutation is accounted for by actual selected calls.  A selected
exception is terminal, keeps its identity and preserves its post-call state;
only explicitly listed native throw sites are admitted otherwise. -/
def RootRecursiveAudit {E State A : Type} (firstLabel : String)
    (lastLabels : List String)
    (localError : Error E → RootReceipt E State → Prop) (initial : State)
    (observed : Option (Except (Error E) A × RootWorld E State)) : Prop :=
  match observed with
  | none => True
  | some (outcome, (final, history)) =>
      RootStateChain initial final history ∧
      (∃ first rest, history = first :: rest ∧ first.label = firstLabel) ∧
      match outcome with
      | .ok _ =>
          (∀ receipt ∈ history, receipt.failure = none) ∧
          ∃ last, history.getLast? = some last ∧ last.label ∈ lastLabels
      | .error error =>
          ∃ earlier last, history = earlier ++ [last] ∧
            (∀ receipt ∈ earlier, receipt.failure = none) ∧
            (last.failure = some error ∨
              (last.failure = none ∧ localError error last))

def RootNoLocalError {E State : Type} (_ : Error E) (_ : RootReceipt E State) : Prop := False

def rootObservedParts {E State A : Type} (parts : ComponentOps (RootM E State) A) :
    ComponentOps (RootM E (RootWorld E State)) A where
  real := fun value => rootObserve "real" (parts.real value)
  imag := fun value => rootObserve "imag" (parts.imag value)

def rootObservedPredicates {E State A Other : Type}
    (ops : PredicateOps (RootM E State) A Other) :
    PredicateOps (RootM E (RootWorld E State)) A Other where
  isreal := match ops.isreal with
    | .inherited call => .inherited (fun value => rootObserveInfo "isreal" MiddlePredicateInfo (call value))
    | .selectedCustom call => .selectedCustom (fun value => rootObserveInfo "isreal" MiddlePredicateInfo (call value))
  isinteger := fun value => rootObserveInfo "isinteger" MiddlePredicateInfo (ops.isinteger value)
  isfinite := fun value => rootObserveInfo "isfinite" MiddlePredicateInfo (ops.isfinite value)
  isnan := fun value => rootObserveInfo "isnan" MiddlePredicateInfo (ops.isnan value)
  isinf := fun value => rootObserveInfo "isinf" MiddlePredicateInfo (ops.isinf value)
  iszero := fun value => rootObserveInfo "iszero" MiddlePredicateInfo (ops.iszero value)
  isone := fun value => rootObserveInfo "isone" MiddlePredicateInfo (ops.isone value)
  andOther := fun left right => rootObserveInfo "and" MiddlePredicateInfo (ops.andOther left right)
  orOther := fun left right => rootObserveInfo "or" MiddlePredicateInfo (ops.orOther left right)

/-- Full-domain partial-recursion and effect invariant, including getter
results that cause the source method itself to be selected again.
Invariant: base/complex.jl:150. -/
def IntegerComplexRecursiveEffects : Prop :=
  ∀ (E State A Other : Type) (ops : PredicateOps (RootM E State) A Other)
      (target : A → PredicateTarget A) (parts : ComponentOps (RootM E State) A)
      (isrealCall : Complex A → RootM E State (PredicateValue Other))
      (z : Complex A) (state : State),
    RootRecursiveAudit "isreal" ["isinteger", "and"] RootNoLocalError state
      ((integerComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (RootWorld E State) Option) (ε := Error E))
        (rootObservedPredicates ops) target z (rootObservedParts parts)
          (fun value => rootObserveInfo "isreal" MiddlePredicateInfo (isrealCall value))) (state, []))

/-- Finiteness cannot replace an inherited recursive selection by an external
callback or drop the state retained by a throwing callee.
Invariant: base/complex.jl:151. -/
def FiniteComplexRecursiveEffects : Prop :=
  ∀ (E State A Other : Type) (ops : PredicateOps (RootM E State) A Other)
      (target : A → PredicateTarget A) (parts : ComponentOps (RootM E State) A)
      (z : Complex A) (state : State),
    RootRecursiveAudit "real" ["isfinite", "and"] RootNoLocalError state
      ((finiteComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (RootWorld E State) Option) (ε := Error E))
        (rootObservedPredicates ops) target z (rootObservedParts parts)) (state, []))

/-- NaN classification includes all same-method recursion and call failures.
Invariant: base/complex.jl:152. -/
def NaNComplexRecursiveEffects : Prop :=
  ∀ (E State A Other : Type) (ops : PredicateOps (RootM E State) A Other)
      (target : A → PredicateTarget A) (parts : ComponentOps (RootM E State) A)
      (z : Complex A) (state : State),
    RootRecursiveAudit "real" ["isnan", "or"] RootNoLocalError state
      ((nanComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (RootWorld E State) Option) (ε := Error E))
        (rootObservedPredicates ops) target z (rootObservedParts parts)) (state, []))

/-- Infinity classification retains all observable recursive-call effects.
Invariant: base/complex.jl:153. -/
def InfiniteComplexRecursiveEffects : Prop :=
  ∀ (E State A Other : Type) (ops : PredicateOps (RootM E State) A Other)
      (target : A → PredicateTarget A) (parts : ComponentOps (RootM E State) A)
      (z : Complex A) (state : State),
    RootRecursiveAudit "real" ["isinf", "or"] RootNoLocalError state
      ((infiniteComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (RootWorld E State) Option) (ε := Error E))
        (rootObservedPredicates ops) target z (rootObservedParts parts)) (state, []))

/-- Zero classification retains recursive selection, state and exact errors.
Invariant: base/complex.jl:154. -/
def ZeroComplexRecursiveEffects : Prop :=
  ∀ (E State A Other : Type) (ops : PredicateOps (RootM E State) A Other)
      (target : A → PredicateTarget A) (parts : ComponentOps (RootM E State) A)
      (z : Complex A) (state : State),
    RootRecursiveAudit "real" ["iszero", "and"] RootNoLocalError state
      ((zeroComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (RootWorld E State) Option) (ε := Error E))
        (rootObservedPredicates ops) target z (rootObservedParts parts)) (state, []))

/-- One classification recurses at isone when needed, then still evaluates
the source's imaginary zero test.  Invariant: base/complex.jl:155. -/
def OneComplexRecursiveEffects : Prop :=
  ∀ (E State A Other : Type) (ops : PredicateOps (RootM E State) A Other)
      (target : A → PredicateTarget A) (parts : ComponentOps (RootM E State) A)
      (z : Complex A) (state : State),
    RootRecursiveAudit "real" ["iszero", "and"] RootNoLocalError state
      ((oneComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (RootWorld E State) Option) (ε := Error E))
        (rootObservedPredicates ops) target z (rootObservedParts parts)) (state, []))

/-- Source-local conversion errors are distinguished from selected callee
exceptions, including through any number of same-method redispatches.
Invariant: base/complex.jl:44-45. -/
def ComplexRealConversionRecursiveEffects : Prop :=
  ∀ (E State A T NotBool NotT Name : Type)
      (ops : RealConversionOps (RootM E State) A T NotBool NotT)
      (target : A → PredicateTarget A)
      (failure : ConversionFailureOps (RootM E State) E A Name) (parts : ComponentOps (RootM E State) A)
      (isrealCall : Complex A → RootM E State (Checked Bool NotBool))
      (z : Complex A) (state : State),
    let traced : RealConversionOps (RootM E (RootWorld E State)) A T NotBool NotT :=
      { isreal := match ops.isreal with
          | .inherited call => .inherited (fun value => rootObserveInfo "isreal" MiddleCheckedInfo (call value))
          | .selectedCustom call => .selectedCustom (fun value => rootObserveInfo "isreal" MiddleCheckedInfo (call value))
        construct := fun value => rootObserveInfo "construct" EarlyGetterCheckedResultInfo (ops.construct value)
        typeName := ops.typeName }
    let tracedFailure : ConversionFailureOps (RootM E (RootWorld E State)) E A Name :=
      { nameOf := rootObserve "nameof" failure.nameOf
        makeInexact := fun name value => rootObserve "makeInexact" (failure.makeInexact name value) }
    RootRecursiveAudit "isreal" ["construct"]
      (fun error last =>
        (last.label = "makeInexact") ∨
        (last.label = "isreal" ∧ last.detail = "rejected" ∧ error = .typeError "if") ∨
        (last.label = "construct" ∧ last.detail = "rejected" ∧ error = .typeError "T(real(z))::T"))
      state ((realFromComplexFull (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (RootWorld E State) Option) (ε := Error E))
        traced target tracedFailure z (rootObservedParts parts)
          (fun value => rootObserveInfo "isreal" MiddleCheckedInfo (isrealCall value))) (state, []))

/-- In the nonreal branch, the actual nameof result and original complex
argument reach the selected error constructor, whose returned object is thrown
unchanged.  Other operations can have arbitrary behavior and must remain
unreached.  This pure selected-callee instance also checks termination and
state preservation without a callee correctness premise.
Invariant: base/complex.jl:44-45. -/
def ComplexRealConversionThrowIdentity : Prop :=
  ∀ (E State A T NotBool NotT Name : Type)
      (ops : RealConversionOps (RootM E State) A T NotBool NotT)
      (target : A → PredicateTarget A) (parts : ComponentOps (RootM E State) A)
      (name : Name) (make : Name → Complex A → Error E)
      (z : Complex A) (state : State),
    let failure : ConversionFailureOps (RootM E State) E A Name :=
      { nameOf := pure name, makeInexact := fun actualName actual => pure (make actualName actual) }
    (realFromComplexFull (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT State Option) (ε := Error E))
      ops target failure z parts (fun _ => pure (.accepted false))) state =
        some (.error (make name z), state)

/-- Type-query recursion retains the first zero call and all subsequent
state/exception boundaries, without assuming the selected real call's type.
Invariant: base/complex.jl:120. -/
def RealTypeQueryRecursiveEffects : Prop :=
  ∀ (E State Tag : Type) (Value : Tag → Type)
      (ops : RealTypeQueryOps (RootM E State) Tag Value)
      (target : Sigma Value → RealTypeQueryTarget Tag)
      (typeObject : Tag → Sigma Value) (t : Tag) (state : State),
    let traced : RealTypeQueryOps (RootM E (RootWorld E State)) Tag Value :=
      { zero := fun tag => rootObserve "zero" (ops.zero tag)
        real := fun value => rootObserve "real" (ops.real value) }
    RootRecursiveAudit "zero" ["real"] RootNoLocalError state
      ((realTypeQueryFull
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (RootWorld E State) Option) (ε := Error E))
        traced target typeObject t) (state, []))

/-- Native integer dispatch is a closed instance of the complete recursive
models.  No same-method target is possible for a stored native integer. -/
def rootNativeIntegerPredicates (t : IntTy) : PredicateOps (RootM Unit Unit) (JInt t) Unit where
  isreal := .inherited (fun value => pure (.boolean (iszero_JInt value)))
  isinteger := fun value => pure (.boolean (isinteger_JInt value))
  isfinite := fun value => pure (.boolean (isfinite_JInt value))
  isnan := fun value => pure (.boolean (isnan_JInt value))
  isinf := fun value => pure (.boolean (isinf_JInt value))
  iszero := fun value => pure (.boolean (iszero_JInt value))
  isone := fun value => pure (.boolean (isone_JInt value))
  andOther := fun _ _ => throwThe (Error Unit) (.user ())
  orOther := fun _ _ => throwThe (Error Unit) (.user ())

def RootNativeBooleanObservation (truth : Prop)
    (observed : Option (Except (Error Unit) (PredicateValue Unit) × Unit)) : Prop :=
  ∃ value : Bool, observed = some (.ok (.boolean value), ()) ∧ (value = true ↔ truth)

/-- Independent mathematical classifications and guaranteed native termination
for all ten machine-integer widths.  This specifies the complete recursive
methods, not only their finite source-body helpers.
Invariant/documentation: base/complex.jl:126-155. -/
def NativeIntegerRecursiveClassification : Prop :=
  ∀ (t : IntTy) (z : Complex (JInt t)),
    let ops := rootNativeIntegerPredicates t
    let target : JInt t → PredicateTarget (JInt t) := fun _ => .selectedOther
    RootNativeBooleanObservation (z.im.val = 0) ((integerComplexFull (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT Unit Option) (ε := Error Unit)) ops target z) ()) ∧
    RootNativeBooleanObservation True ((finiteComplexFull (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT Unit Option) (ε := Error Unit)) ops target z) ()) ∧
    RootNativeBooleanObservation False ((nanComplexFull (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT Unit Option) (ε := Error Unit)) ops target z) ()) ∧
    RootNativeBooleanObservation False ((infiniteComplexFull (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT Unit Option) (ε := Error Unit)) ops target z) ()) ∧
    RootNativeBooleanObservation (z.re.val = 0 ∧ z.im.val = 0) ((zeroComplexFull (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT Unit Option) (ε := Error Unit)) ops target z) ()) ∧
    RootNativeBooleanObservation (z.re.val = 1 ∧ z.im.val = 0) ((oneComplexFull (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT Unit Option) (ε := Error Unit)) ops target z) ())

/-- A custom real getter which always produces another argument selecting the
same finiteness fallback can diverge.  The model preserves this behavior and
does not stop at a fuel limit or return a fabricated Boolean.
Invariant: base/complex.jl:151 and Julia's unrestricted selected method calls. -/
def RecursiveFiniteCycleDiverges : Prop :=
  ∀ (E State : Type) (ops : PredicateOps (RootM E State) Bool Unit) (state : State),
    let z : Complex Bool := ⟨false, false⟩
    let parts : ComponentOps (RootM E State) Bool :=
      { real := fun _ => pure true, imag := fun _ => pure true }
    (finiteComplexFull
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT State Option) (ε := Error E))
      ops (fun value => if value then .inherited z else .selectedOther) z parts) state = none

end JuliaLean.Proofs.base.complex.Models2Group9


namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.base.complex JuliaLean.base.complex.Models2Group9

def RootArrayAbstractError {E : Type} : Error E := .errorException
  "`complex` not defined on abstractly-typed arrays; please convert to a more specific type"

/-- Every element descriptor and array handle is included, without requiring
the selected isconcretetype result to agree with intrinsic type metadata.
Every completed run starts with that query.  Selected calls retain their state
and exact errors through actual recursive array dispatch.  Only the source
ErrorException after a false predicate or true custom negation, and the Bool
condition assertion after a rejected custom negation, may arise locally.
Invariant: base/complex.jl:1155-1160. -/
def ComplexArrayRecursiveEffects : Prop :=
  ∀ (E State Tag Array NotBool : Type) (Value : Tag → Type)
      (ops : ArrayComplexOps (RootM E State) Tag Value Array NotBool)
      (element : ArrayElementType Tag) (array : Array) (state : State),
    let traced : ArrayComplexOps (RootM E (RootWorld E State)) Tag Value Array NotBool :=
      { isConcrete := fun tag => rootObserveInfo "isconcretetype"
          (fun value => match value with
            | .boolean true => "true"
            | .boolean false => "false"
            | .other _ => "other") (ops.isConcrete tag)
        notOther := fun value => rootObserveInfo "not"
          (fun result => match result with
            | .accepted true => "true"
            | .accepted false => "false"
            | .rejected _ => "rejected") (ops.notOther value)
        zero := fun tag => rootObserve "zero" (ops.zero tag)
        complexTarget := ops.complexTarget
        complexOther := fun value => rootObserve "complex" (ops.complexOther value)
        convert := fun target value => rootObserve "convert" (ops.convert target value) }
    RootRecursiveAudit "isconcretetype" ["convert"]
      (fun error last =>
        (error = RootArrayAbstractError ∧
          ((last.label = "isconcretetype" ∧ last.detail = "false") ∨
           (last.label = "not" ∧ last.detail = "true"))) ∨
        (error = .typeError "if" ∧ last.label = "not" ∧ last.detail = "rejected"))
      state
      ((complexArray (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (RootWorld E State) Option) (ε := Error E))
        traced element array) (state, []))

/-- A selected predicate returning native false rejects the input before
zero, selected complex, conversion, or non-Bool negation can run.  The
descriptor's intrinsic concrete bit does not override the actual query.
Invariant: base/complex.jl:1155-1160. -/
def ComplexArrayFalsePredicate : Prop :=
  ∀ (E State Tag Array NotBool : Type) (Value : Tag → Type)
      (ops : ArrayComplexOps (RootM E State) Tag Value Array NotBool)
      (element : ArrayElementType Tag) (array : Array) (state : State),
    let selected := { ops with isConcrete := fun _ => pure (.boolean false) }
    (complexArray (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT State Option) (ε := Error E)) selected element array) state =
      some (.error RootArrayAbstractError, state)

/-- A native true type query followed by an array zero value selecting this
same fallback at every depth diverges before conversion.  No finite loop bound,
fabricated error, or cached result changes the Julia call's behavior.  The
intrinsic metadata bit is immaterial to the selected query's actual result.
Invariant: base/complex.jl:1155-1160. -/
def ComplexArrayCycleDiverges : Prop :=
  ∀ (E State : Type) (concreteMetadata : Bool)
      (complexOther : Sigma (fun _ : Bool => Unit) → RootM E State (Sigma (fun _ : Bool => Unit)))
      (convert : AbstractArrayType Bool → Unit → RootM E State (Sigma (fun _ : Bool => Unit)))
      (state : State),
    let element : ArrayElementType Bool := ⟨false, concreteMetadata⟩
    let ops : ArrayComplexOps (RootM E State) Bool (fun _ => Unit) Unit Empty :=
      { isConcrete := fun _ => pure (.boolean true)
        notOther := Empty.elim
        zero := fun _ => pure ⟨true, ()⟩
        complexTarget := fun _ => .inherited element ()
        complexOther, convert }
    (complexArray (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT State Option) (ε := Error E)) ops element ()) state = none

def IntegerComplexRecursiveEffectsReasonable : Prop := IntegerComplexRecursiveEffects

theorem IntegerComplexRecursiveEffectsReasonable_weaken :
    IntegerComplexRecursiveEffects → IntegerComplexRecursiveEffectsReasonable := by
  intro h
  apply h

def FiniteComplexRecursiveEffectsReasonable : Prop := FiniteComplexRecursiveEffects

theorem FiniteComplexRecursiveEffectsReasonable_weaken :
    FiniteComplexRecursiveEffects → FiniteComplexRecursiveEffectsReasonable := by
  intro h
  apply h

def NaNComplexRecursiveEffectsReasonable : Prop := NaNComplexRecursiveEffects

theorem NaNComplexRecursiveEffectsReasonable_weaken :
    NaNComplexRecursiveEffects → NaNComplexRecursiveEffectsReasonable := by
  intro h
  apply h

def InfiniteComplexRecursiveEffectsReasonable : Prop := InfiniteComplexRecursiveEffects

theorem InfiniteComplexRecursiveEffectsReasonable_weaken :
    InfiniteComplexRecursiveEffects → InfiniteComplexRecursiveEffectsReasonable := by
  intro h
  apply h

def ZeroComplexRecursiveEffectsReasonable : Prop := ZeroComplexRecursiveEffects

theorem ZeroComplexRecursiveEffectsReasonable_weaken :
    ZeroComplexRecursiveEffects → ZeroComplexRecursiveEffectsReasonable := by
  intro h
  apply h

def OneComplexRecursiveEffectsReasonable : Prop := OneComplexRecursiveEffects

theorem OneComplexRecursiveEffectsReasonable_weaken :
    OneComplexRecursiveEffects → OneComplexRecursiveEffectsReasonable := by
  intro h
  apply h

def RealTypeQueryRecursiveEffectsReasonable : Prop := RealTypeQueryRecursiveEffects

theorem RealTypeQueryRecursiveEffectsReasonable_weaken :
    RealTypeQueryRecursiveEffects → RealTypeQueryRecursiveEffectsReasonable := by
  intro h
  apply h

def ComplexRealConversionRecursiveEffectsReasonable : Prop :=
  ComplexRealConversionRecursiveEffects

theorem ComplexRealConversionRecursiveEffectsReasonable_weaken :
    ComplexRealConversionRecursiveEffects → ComplexRealConversionRecursiveEffectsReasonable := by
  intro h
  apply h

def ComplexArrayRecursiveEffectsReasonable : Prop := ComplexArrayRecursiveEffects

theorem ComplexArrayRecursiveEffectsReasonable_weaken :
    ComplexArrayRecursiveEffects → ComplexArrayRecursiveEffectsReasonable := by
  intro h
  apply h


private theorem rootChain_append {E State : Type} {initial middle final : State}
    {xs ys : List (RootReceipt E State)}
    (hx : RootStateChain initial middle xs) (hy : RootStateChain middle final ys) :
    RootStateChain initial final (xs ++ ys) := by
  induction xs generalizing initial with
  | nil =>
      have h : middle = initial := hx
      subst middle
      exact hy
  | cons receipt rest ih =>
      exact ⟨hx.1, ih (initial := receipt.after) hx.2⟩

private theorem rootObserveBind_eval {E State A B : Type}
    (label : String) (action : RootM E State A)
    (next : A → RootM E (RootWorld E State) B)
    (state : State) (history : List (RootReceipt E State)) :
    (rootObserve label action >>= next) (state, history) =
      match action state with
      | none => none
      | some (.error error, after) =>
          some (.error error,
            (after, history ++ [⟨label, "", some error, state, after⟩]))
      | some (.ok value, after) =>
          next value (after, history ++ [⟨label, "", none, state, after⟩]) := by
  cases h : action state with
  | none => simp [rootObserve, rootObserveInfo, bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.pure, StateT.bind, StateT.pure, Option.bind, h]
  | some result =>
      rcases result with ⟨outcome, after⟩
      cases outcome <;> simp [rootObserve, rootObserveInfo, bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.pure, StateT.bind, StateT.pure, Option.bind, h]

private theorem rootAudit_map {E State A B : Type} (f : A → B)
    (first : String) (last : List String)
    (localError : Error E → RootReceipt E State → Prop)
    (initial final : State) (history : List (RootReceipt E State))
    (outcome : Except (Error E) A)
    (h : RootRecursiveAudit first last localError initial
      (some (outcome, (final, history)))) :
    RootRecursiveAudit first last localError initial
      (some (outcome.map f, (final, history))) := by
  cases outcome <;> exact h

private theorem rootAudit_cons {E State A : Type}
    (first : String) (last : List String)
    (localError : Error E → RootReceipt E State → Prop)
    (receipt : RootReceipt E State) (final : State)
    (history : List (RootReceipt E State)) (outcome : Except (Error E) A)
    (hlabel : receipt.label = first) (hfailure : receipt.failure = none)
    (h : RootRecursiveAudit first last localError receipt.after
      (some (outcome, (final, history)))) :
    RootRecursiveAudit first last localError receipt.before
      (some (outcome, (final, receipt :: history))) := by
  rcases h with ⟨hchain, ⟨head, tail, hhistory, hfirst⟩, hresult⟩
  refine ⟨⟨rfl, hchain⟩, ⟨receipt, history, rfl, hlabel⟩, ?_⟩
  cases outcome with
  | ok value =>
      rcases hresult with ⟨hsuccess, lastReceipt, hlast, hallowed⟩
      refine ⟨?_, ⟨lastReceipt, ?_, hallowed⟩⟩
      · intro call hcall
        rcases List.mem_cons.mp hcall with rfl | hcall
        · exact hfailure
        · exact hsuccess call hcall
      · rw [hhistory] at hlast ⊢
        simpa using hlast
  | error error =>
      rcases hresult with ⟨earlier, lastReceipt, hhistory', hsuccess, herror⟩
      refine ⟨receipt :: earlier, lastReceipt, ?_, ?_, herror⟩
      · simp only [hhistory', List.cons_append]
      · intro call hcall
        rcases List.mem_cons.mp hcall with rfl | hcall
        · exact hfailure
        · exact hsuccess call hcall

private def rootTypeQuerySuffix {E State Tag : Type}
    (initial : State) (beforeLog : List (RootReceipt E State))
    (result : Except (Error E) Tag × RootWorld E State) : Prop :=
  ∃ suffix, result.2.2 = beforeLog ++ suffix ∧
    RootRecursiveAudit "zero" ["real"] RootNoLocalError initial
      (some (result.1, (result.2.1, suffix)))

private theorem rootTypeQuery_suffix {E State Tag : Type} {Value : Tag → Type}
    (ops : RealTypeQueryOps (RootM E State) Tag Value)
    (target : Sigma Value → RealTypeQueryTarget Tag)
    (typeObject : Tag → Sigma Value) :
    let traced : RealTypeQueryOps (RootM E (RootWorld E State)) Tag Value :=
      { zero := fun tag => rootObserve "zero" (ops.zero tag)
        real := fun value => rootObserve "real" (ops.real value) }
    ∀ t world result,
      realTypeQueryFull
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (RootWorld E State) Option) (ε := Error E))
        traced target typeObject t world = some result →
      rootTypeQuerySuffix world.1 world.2 result := by
  dsimp only
  apply realTypeQueryFull.fixpoint_induct
    (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT (RootWorld E State) Option) (ε := Error E))
    (motive := fun (recursive : Tag → RootM E (RootWorld E State) Tag) => ∀ t world result,
      recursive t world = some result → rootTypeQuerySuffix world.1 world.2 result)
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : Tag) (run : RootM E (RootWorld E State) Tag) =>
        ∀ world result, run world = some result → rootTypeQuerySuffix world.1 world.2 result)
      (fun _ => Lean.Order.admissible_pi_apply
        (P := fun (world : RootWorld E State) (o : Option (Except (Error E) Tag × RootWorld E State)) =>
          ∀ result, o = some result → rootTypeQuerySuffix world.1 world.2 result)
        (fun _ => Lean.Order.admissible_pi _ (fun result => Lean.Order.Option.admissible_eq_some _ result)))
  · intro recursive ih t world result hrun
    rcases world with ⟨state, beforeLog⟩
    change
      (rootObserve "zero" (ops.zero t) >>= fun zero =>
        (match target zero with
          | .inherited next => do
              let tag ← recursive next
              pure (typeObject tag)
          | .selectedOther => rootObserve "real" (ops.real zero)) >>= fun value =>
            pure value.1) (state, beforeLog) = some result at hrun
    rw [rootObserveBind_eval] at hrun
    cases hzero : ops.zero t state with
    | none => simp [hzero] at hrun
    | some zeroResult =>
        rcases zeroResult with ⟨zeroOutcome, afterZero⟩
        cases zeroOutcome with
        | error error =>
            simp only [hzero, Option.some.injEq] at hrun
            subst result
            refine ⟨[⟨"zero", "", some error, state, afterZero⟩], rfl, ?_⟩
            dsimp only [RootRecursiveAudit, RootStateChain]
            refine ⟨⟨rfl, rfl⟩, ⟨_, [], rfl, rfl⟩, [], _, rfl, ?_, Or.inl rfl⟩
            simp
        | ok zero =>
            simp only [hzero] at hrun
            cases htarget : target zero with
            | inherited next =>
                rw [htarget] at hrun
                let receipt : RootReceipt E State := ⟨"zero", "", none, state, afterZero⟩
                have hmap : ∀ (action : RootM E (RootWorld E State) Tag) world,
                    (action >>= fun tag => pure (typeObject tag).1) world =
                      match action world with
                      | none => none
                      | some (.error error, final) => some (.error error, final)
                      | some (.ok tag, final) => some (.ok (typeObject tag).1, final) := by
                  intro action world
                  cases h : action world with
                  | none => simp [bind, ExceptT.bind, ExceptT.mk, StateT.bind, Option.bind, h]
                  | some pair =>
                      obtain ⟨outcome, after⟩ := pair
                      cases outcome <;> simp [bind, pure, ExceptT.bind, ExceptT.bindCont,
                        ExceptT.mk, ExceptT.pure, StateT.bind, StateT.pure, Option.bind, h]
                simp only [bind_assoc, pure_bind] at hrun
                rw [hmap] at hrun
                generalize hrecursive : recursive next (afterZero, beforeLog ++
                  [⟨"zero", "", none, state, afterZero⟩]) = recursiveRun at hrun
                cases recursiveRun with
                | none => cases hrun
                | some recursiveResult =>
                    obtain ⟨suffix, hhistory, haudit⟩ := ih next _ _ hrecursive
                    rcases recursiveResult with ⟨outcome, final, history⟩
                    dsimp only at hhistory haudit
                    cases outcome with
                    | error error =>
                        cases hrun
                        refine ⟨receipt :: suffix, ?_, ?_⟩
                        · simpa only [List.append_assoc, List.singleton_append] using hhistory
                        · exact rootAudit_cons "zero" ["real"] RootNoLocalError
                            receipt final suffix (.error error) rfl rfl haudit
                    | ok tag =>
                        cases hrun
                        refine ⟨receipt :: suffix, ?_, ?_⟩
                        · simpa only [List.append_assoc, List.singleton_append] using hhistory
                        · exact rootAudit_cons "zero" ["real"] RootNoLocalError
                            receipt final suffix (.ok (typeObject tag).1) rfl rfl
                            (rootAudit_map (fun value => (typeObject value).1)
                              "zero" ["real"] RootNoLocalError afterZero final suffix (.ok tag) haudit)
            | selectedOther =>
                rw [htarget, rootObserveBind_eval] at hrun
                cases hreal : ops.real zero afterZero with
                | none => simp [hreal] at hrun
                | some realResult =>
                    rcases realResult with ⟨realOutcome, afterReal⟩
                    cases realOutcome with
                    | error error =>
                        simp only [hreal, Option.some.injEq] at hrun
                        subst result
                        refine ⟨[⟨"zero", "", none, state, afterZero⟩,
                          ⟨"real", "", some error, afterZero, afterReal⟩], ?_, ?_⟩
                        · simp only [List.append_assoc, List.singleton_append]
                        · dsimp only [RootRecursiveAudit, RootStateChain]
                          refine ⟨⟨rfl, rfl, rfl⟩, ⟨_, [_], rfl, rfl⟩,
                            [_], _, rfl, ?_, Or.inl rfl⟩
                          simp
                    | ok value =>
                        simp only [hreal] at hrun
                        change some (.ok value.1,
                          (afterReal, (beforeLog ++ [⟨"zero", "", none, state, afterZero⟩]) ++
                            [⟨"real", "", none, afterZero, afterReal⟩])) = some result at hrun
                        cases hrun
                        refine ⟨[⟨"zero", "", none, state, afterZero⟩,
                          ⟨"real", "", none, afterZero, afterReal⟩], ?_, ?_⟩
                        · simp only [List.append_assoc, List.singleton_append]
                        · dsimp only [RootRecursiveAudit, RootStateChain]
                          refine ⟨⟨rfl, rfl, rfl⟩, ⟨_, [_], rfl, rfl⟩, ?_, _, rfl, ?_⟩
                          · simp
                          · simp

-- This statement quantifies abstract runtime carriers and has no numeric input binder.

theorem RealTypeQueryRecursiveEffectsReasonable_proven :
    RealTypeQueryRecursiveEffectsReasonable := by
  intro E State Tag Value ops target typeObject t state
  cases hrun : realTypeQueryFull
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT (RootWorld E State) Option) (ε := Error E))
      ({ zero := fun tag => rootObserve "zero" (ops.zero tag)
         real := fun value => rootObserve "real" (ops.real value) } :
        RealTypeQueryOps (RootM E (RootWorld E State)) Tag Value)
      target typeObject t (state, []) with
  | none => simp only [hrun, RootRecursiveAudit]
  | some result =>
      obtain ⟨suffix, hhistory, haudit⟩ := rootTypeQuery_suffix ops target typeObject t (state, []) result hrun
      simp only [List.nil_append] at hhistory
      rcases result with ⟨outcome, final, history⟩
      change history = suffix at hhistory
      subst history
      simpa only [hrun] using haudit

theorem RealTypeQueryRecursiveEffects_proven : RealTypeQueryRecursiveEffects :=
  RealTypeQueryRecursiveEffectsReasonable_proven


private theorem rootObserveInfoBind_eval {E State A B : Type}
    (label : String) (info : A → String) (action : RootM E State A)
    (next : A → RootM E (RootWorld E State) B)
    (state : State) (history : List (RootReceipt E State)) :
    (rootObserveInfo label info action >>= next) (state, history) =
      match action state with
      | none => none
      | some (.error error, after) =>
          some (.error error,
            (after, history ++ [⟨label, "", some error, state, after⟩]))
      | some (.ok value, after) =>
          next value (after, history ++ [⟨label, info value, none, state, after⟩]) := by
  cases h : action state with
  | none => simp [rootObserveInfo, bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.pure, StateT.bind, StateT.pure, Option.bind, h]
  | some result =>
      rcases result with ⟨outcome, after⟩
      cases outcome <;> simp [rootObserveInfo, bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.pure, StateT.bind, StateT.pure, Option.bind, h]

private theorem rootAudit_terminal {E State A : Type}
    (first : String) (lastLabels : List String)
    (localError : Error E → RootReceipt E State → Prop)
    (initial : State) (earlier : List (RootReceipt E State))
    (last : RootReceipt E State) (outcome : Except (Error E) A)
    (hchain : RootStateChain initial last.before earlier)
    (hfirst : ∃ head tail, earlier ++ [last] = head :: tail ∧ head.label = first)
    (hgood : ∀ receipt ∈ earlier, receipt.failure = none)
    (hresult : match outcome with
      | .ok _ => last.failure = none ∧ last.label ∈ lastLabels
      | .error error => last.failure = some error ∨
          (last.failure = none ∧ localError error last)) :
    RootRecursiveAudit first lastLabels localError initial
      (some (outcome, (last.after, earlier ++ [last]))) := by
  refine ⟨rootChain_append hchain ⟨rfl, rfl⟩, hfirst, ?_⟩
  cases outcome with
  | ok value =>
      refine ⟨?_, last, by simp, hresult.2⟩
      intro receipt hreceipt
      rcases List.mem_append.mp hreceipt with hreceipt | hreceipt
      · exact hgood receipt hreceipt
      · have heq : receipt = last := by simpa using hreceipt
        subst receipt
        exact hresult.1
  | error error => exact ⟨earlier, last, rfl, hgood, hresult⟩

private theorem rootAudit_prependTwo {E State A : Type}
    (first : String) (lastLabels : List String)
    (localError : Error E → RootReceipt E State → Prop)
    (a b : RootReceipt E State) (final : State) (history : List (RootReceipt E State))
    (outcome : Except (Error E) A) (hab : b.before = a.after)
    (hfirst : a.label = first) (ha : a.failure = none) (hb : b.failure = none)
    (h : RootRecursiveAudit first lastLabels localError b.after
      (some (outcome, (final, history)))) :
    RootRecursiveAudit first lastLabels localError a.before
      (some (outcome, (final, a :: b :: history))) := by
  rcases h with ⟨hchain, ⟨head, tail, hhistory, hhead⟩, houtcome⟩
  refine ⟨⟨rfl, hab, hchain⟩, ⟨a, b :: history, rfl, hfirst⟩, ?_⟩
  cases outcome with
  | ok value =>
      rcases houtcome with ⟨hgood, last, hlast, hallowed⟩
      refine ⟨?_, last, ?_, hallowed⟩
      · intro receipt hreceipt
        rcases List.mem_cons.mp hreceipt with rfl | hreceipt
        · exact ha
        rcases List.mem_cons.mp hreceipt with rfl | hreceipt
        · exact hb
        · exact hgood receipt hreceipt
      · rw [hhistory] at hlast ⊢
        simpa using hlast
  | error error =>
      rcases houtcome with ⟨earlier, last, hhistory', hgood, herror⟩
      refine ⟨a :: b :: earlier, last, ?_, ?_, herror⟩
      · simp only [hhistory', List.cons_append]
      · intro receipt hreceipt
        rcases List.mem_cons.mp hreceipt with rfl | hreceipt
        · exact ha
        rcases List.mem_cons.mp hreceipt with rfl | hreceipt
        · exact hb
        · exact hgood receipt hreceipt

private def rootConversionError {E State : Type}
    (error : Error E) (last : RootReceipt E State) : Prop :=
  (last.label = "makeInexact") ∨
  (last.label = "isreal" ∧ last.detail = "rejected" ∧ error = .typeError "if") ∨
  (last.label = "construct" ∧ last.detail = "rejected" ∧
    error = .typeError "T(real(z))::T")

private def rootConversionSuffix {E State T : Type}
    (world : RootWorld E State) (result : Except (Error E) T × RootWorld E State) : Prop :=
  ∃ suffix, result.2.2 = world.2 ++ suffix ∧
    RootRecursiveAudit "isreal" ["construct"] rootConversionError world.1
      (some (result.1, (result.2.1, suffix)))

private theorem rootConversionBind_run {E State A B : Type}
    (action : RootM E State A) (next : A → RootM E State B) (state : State) :
    (action >>= next) state = match action state with
    | none => none
    | some (.error error, after) => some (.error error, after)
    | some (.ok value, after) => next value after := by
  cases h : action state with
  | none => simp [bind, ExceptT.bind, ExceptT.mk, StateT.bind, Option.bind, h]
  | some result =>
      obtain ⟨outcome, after⟩ := result
      cases outcome <;> simp [bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
        StateT.bind, StateT.pure, Option.bind, h]

private theorem rootConversionPure {E S A : Type} (value : A) (state : S) :
    (pure value : RootM E S A) state = some (.ok value, state) := rfl

private theorem rootConversionThrow {E S A : Type} (error : Error E) (state : S) :
    (throwThe (Error E) error : RootM E S A) state = some (.error error, state) := rfl

private theorem rootConversion_suffix {E State A T NotBool NotT Name : Type}
    (ops : RealConversionOps (RootM E State) A T NotBool NotT)
    (target : A → PredicateTarget A)
    (failure : ConversionFailureOps (RootM E State) E A Name)
    (parts : ComponentOps (RootM E State) A)
    (isrealCall : Complex A → RootM E State (Checked Bool NotBool)) :
    let traced : RealConversionOps (RootM E (RootWorld E State)) A T NotBool NotT :=
      { isreal := match ops.isreal with
          | .inherited call => .inherited (fun value => rootObserveInfo "isreal" MiddleCheckedInfo (call value))
          | .selectedCustom call => .selectedCustom (fun value => rootObserveInfo "isreal" MiddleCheckedInfo (call value))
        construct := fun value => rootObserveInfo "construct" EarlyGetterCheckedResultInfo (ops.construct value)
        typeName := ops.typeName }
    let tracedFailure : ConversionFailureOps (RootM E (RootWorld E State)) E A Name :=
      { nameOf := rootObserve "nameof" failure.nameOf
        makeInexact := fun name value => rootObserve "makeInexact" (failure.makeInexact name value) }
    ∀ z world result,
      realFromComplexFull (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (RootWorld E State) Option) (ε := Error E))
        traced target tracedFailure z (rootObservedParts parts)
        (fun value => rootObserveInfo "isreal" MiddleCheckedInfo (isrealCall value)) world = some result →
      rootConversionSuffix world result := by
  dsimp only
  apply realFromComplexFull.fixpoint_induct
    (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT (RootWorld E State) Option) (ε := Error E))
    (motive := fun (recursive : Complex A → RootM E (RootWorld E State) T) => ∀ z world result,
      recursive z world = some result → rootConversionSuffix world result)
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : Complex A) (run : RootM E (RootWorld E State) T) =>
        ∀ world result, run world = some result → rootConversionSuffix world result)
      (fun _ => Lean.Order.admissible_pi_apply
        (P := fun (world : RootWorld E State) (o : Option (Except (Error E) T × RootWorld E State)) =>
          ∀ result, o = some result → rootConversionSuffix world result)
        (fun _ => Lean.Order.admissible_pi _ (fun result => Lean.Order.Option.admissible_eq_some _ result)))
  · intro recursive ih z world result hrun
    rcases world with ⟨state, beforeLog⟩
    simp only [realFromComplex, rootObservedParts, isRealComplex] at hrun
    rw [rootObserveInfoBind_eval] at hrun
    cases hcondition : isrealCall z state with
    | none => simp [hcondition] at hrun
    | some conditionResult =>
        rcases conditionResult with ⟨conditionOutcome, afterCondition⟩
        cases conditionOutcome with
        | error error =>
            simp only [hcondition, Option.some.injEq] at hrun
            subst result
            refine ⟨[⟨"isreal", "", some error, state, afterCondition⟩], rfl, ?_⟩
            refine rootAudit_terminal "isreal" ["construct"] rootConversionError state []
              ⟨"isreal", "", some error, state, afterCondition⟩ _ ?_ ?_ ?_ ?_
            · rfl
            · exact ⟨_, [], rfl, rfl⟩
            · simp
            · exact Or.inl rfl
        | ok condition =>
            simp only [hcondition] at hrun
            cases condition with
            | rejected value =>
                simp [assertChecked, MiddleCheckedInfo, rootConversionBind_run, rootConversionThrow] at hrun
                subst result
                refine ⟨[⟨"isreal", "rejected", none, state, afterCondition⟩], rfl, ?_⟩
                refine rootAudit_terminal "isreal" ["construct"] rootConversionError state []
                  ⟨"isreal", "rejected", none, state, afterCondition⟩ _ ?_ ?_ ?_ ?_
                · rfl
                · exact ⟨_, [], rfl, rfl⟩
                · simp
                · exact Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
            | accepted condition =>
                cases condition with
                | false =>
                    simp only [assertChecked, pure_bind, Bool.false_eq_true, if_false, if_true,
                      MiddleCheckedInfo] at hrun
                    rw [rootObserveBind_eval] at hrun
                    cases hname : failure.nameOf afterCondition with
                    | none => simp [hname] at hrun
                    | some nameResult =>
                        rcases nameResult with ⟨nameOutcome, afterName⟩
                        cases nameOutcome with
                        | error error =>
                            simp only [hname, Option.some.injEq] at hrun
                            subst result
                            refine ⟨[⟨"isreal", "false", none, state, afterCondition⟩,
                              ⟨"nameof", "", some error, afterCondition, afterName⟩],
                              by simp only [List.append_assoc, List.cons_append, List.nil_append], ?_⟩
                            refine rootAudit_terminal "isreal" ["construct"] rootConversionError state [⟨"isreal", "false", none, state, afterCondition⟩]
                              ⟨"nameof", "", some error, afterCondition, afterName⟩ _ ?_ ?_ ?_ ?_
                            · exact ⟨rfl, rfl⟩
                            · exact ⟨_, [_], rfl, rfl⟩
                            · simp
                            · exact Or.inl rfl
                        | ok name =>
                            simp only [hname] at hrun
                            rw [rootObserveBind_eval] at hrun
                            cases hmake : failure.makeInexact name z afterName with
                            | none => simp [hmake] at hrun
                            | some makeResult =>
                                rcases makeResult with ⟨makeOutcome, afterMake⟩
                                cases makeOutcome with
                                | error error =>
                                    simp only [hmake, Option.some.injEq] at hrun
                                    subst result
                                    refine ⟨[⟨"isreal", "false", none, state, afterCondition⟩,
                                      ⟨"nameof", "", none, afterCondition, afterName⟩,
                                      ⟨"makeInexact", "", some error, afterName, afterMake⟩],
                                      by simp only [List.append_assoc, List.cons_append, List.nil_append], ?_⟩
                                    refine rootAudit_terminal "isreal" ["construct"] rootConversionError state [⟨"isreal", "false", none, state, afterCondition⟩, ⟨"nameof", "", none, afterCondition, afterName⟩]
                                      ⟨"makeInexact", "", some error, afterName, afterMake⟩ _ ?_ ?_ ?_ ?_
                                    · exact ⟨rfl, rfl, rfl⟩
                                    · exact ⟨_, [_, _], rfl, rfl⟩
                                    · simp
                                    · exact Or.inl rfl
                                | ok thrown =>
                                    simp [hmake, rootConversionThrow] at hrun
                                    subst result
                                    refine ⟨[⟨"isreal", "false", none, state, afterCondition⟩,
                                      ⟨"nameof", "", none, afterCondition, afterName⟩,
                                      ⟨"makeInexact", "", none, afterName, afterMake⟩],
                                      by simp only [List.append_assoc, List.cons_append, List.nil_append], ?_⟩
                                    refine rootAudit_terminal "isreal" ["construct"] rootConversionError state [⟨"isreal", "false", none, state, afterCondition⟩, ⟨"nameof", "", none, afterCondition, afterName⟩]
                                      ⟨"makeInexact", "", none, afterName, afterMake⟩ _ ?_ ?_ ?_ ?_
                                    · exact ⟨rfl, rfl, rfl⟩
                                    · exact ⟨_, [_, _], rfl, rfl⟩
                                    · simp
                                    · exact Or.inr ⟨rfl, Or.inl rfl⟩
                | true =>
                    simp only [assertChecked, pure_bind, Bool.false_eq_true, if_false, if_true,
                      MiddleCheckedInfo] at hrun
                    rw [rootObserveBind_eval] at hrun
                    cases hreal : parts.real z afterCondition with
                    | none => simp [hreal] at hrun
                    | some realResult =>
                        rcases realResult with ⟨realOutcome, afterReal⟩
                        cases realOutcome with
                        | error error =>
                            simp only [hreal, Option.some.injEq] at hrun
                            subst result
                            refine ⟨[⟨"isreal", "true", none, state, afterCondition⟩,
                              ⟨"real", "", some error, afterCondition, afterReal⟩],
                              by simp only [List.append_assoc, List.cons_append, List.nil_append], ?_⟩
                            refine rootAudit_terminal "isreal" ["construct"] rootConversionError state [⟨"isreal", "true", none, state, afterCondition⟩]
                              ⟨"real", "", some error, afterCondition, afterReal⟩ _ ?_ ?_ ?_ ?_
                            · exact ⟨rfl, rfl⟩
                            · exact ⟨_, [_], rfl, rfl⟩
                            · simp
                            · exact Or.inl rfl
                        | ok real =>
                            simp only [hreal] at hrun
                            cases htarget : target real with
                            | inherited next =>
                                simp only [htarget, bind_assoc, pure_bind, bind_pure, List.append_assoc, List.cons_append, List.nil_append] at hrun
                                cases hr : recursive next
                                    (afterReal, (beforeLog ++ [⟨"isreal", "true", none, state, afterCondition⟩]) ++
                                      [⟨"real", "", none, afterCondition, afterReal⟩]) with
                                | none =>
                                    have hnone := hrun.symm.trans (by
                                      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hr)
                                    cases hnone
                                | some recursiveResult =>
                                    obtain ⟨suffix, hhistory, haudit⟩ := ih next _ recursiveResult hr
                                    rcases recursiveResult with ⟨outcome, final, history⟩
                                    have hresult : result = (outcome, (final, history)) := by
                                      exact Option.some.inj (hrun.symm.trans (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hr))
                                    subst result
                                    refine ⟨⟨"isreal", "true", none, state, afterCondition⟩ ::
                                      ⟨"real", "", none, afterCondition, afterReal⟩ :: suffix, ?_, ?_⟩
                                    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hhistory
                                    · exact rootAudit_prependTwo "isreal" ["construct"] rootConversionError
                                        _ _ _ _ _ rfl rfl rfl rfl haudit
                            | selectedOther =>
                                simp only [htarget] at hrun
                                rw [rootObserveInfoBind_eval] at hrun
                                cases hc : ops.construct real afterReal with
                                | none => simp [hc] at hrun
                                | some constructResult =>
                                    rcases constructResult with ⟨constructOutcome, afterConstruct⟩
                                    cases constructOutcome with
                                    | error error =>
                                        simp only [hc, Option.some.injEq] at hrun
                                        subst result
                                        refine ⟨[⟨"isreal", "true", none, state, afterCondition⟩,
                                          ⟨"real", "", none, afterCondition, afterReal⟩,
                                          ⟨"construct", "", some error, afterReal, afterConstruct⟩],
                                          by simp only [List.append_assoc, List.cons_append, List.nil_append], ?_⟩
                                        refine rootAudit_terminal "isreal" ["construct"] rootConversionError state [⟨"isreal", "true", none, state, afterCondition⟩, ⟨"real", "", none, afterCondition, afterReal⟩]
                                          ⟨"construct", "", some error, afterReal, afterConstruct⟩ _ ?_ ?_ ?_ ?_
                                        · exact ⟨rfl, rfl, rfl⟩
                                        · exact ⟨_, [_, _], rfl, rfl⟩
                                        · simp
                                        · exact Or.inl rfl
                                    | ok checked =>
                                        simp only [hc] at hrun
                                        cases checked with
                                        | accepted value =>
                                            simp [assertChecked, rootConversionPure, EarlyGetterCheckedResultInfo] at hrun
                                            subst result
                                            refine ⟨[⟨"isreal", "true", none, state, afterCondition⟩,
                                              ⟨"real", "", none, afterCondition, afterReal⟩,
                                              ⟨"construct", "accepted", none, afterReal, afterConstruct⟩],
                                              by simp only [List.append_assoc, List.cons_append, List.nil_append], ?_⟩
                                            refine rootAudit_terminal "isreal" ["construct"] rootConversionError state [⟨"isreal", "true", none, state, afterCondition⟩, ⟨"real", "", none, afterCondition, afterReal⟩]
                                              ⟨"construct", "accepted", none, afterReal, afterConstruct⟩ _ ?_ ?_ ?_ ?_
                                            · exact ⟨rfl, rfl, rfl⟩
                                            · exact ⟨_, [_, _], rfl, rfl⟩
                                            · simp
                                            · exact ⟨rfl, by simp⟩
                                        | rejected value =>
                                            simp [assertChecked, rootConversionThrow, EarlyGetterCheckedResultInfo] at hrun
                                            subst result
                                            refine ⟨[⟨"isreal", "true", none, state, afterCondition⟩,
                                              ⟨"real", "", none, afterCondition, afterReal⟩,
                                              ⟨"construct", "rejected", none, afterReal, afterConstruct⟩],
                                              by simp only [List.append_assoc, List.cons_append, List.nil_append], ?_⟩
                                            refine rootAudit_terminal "isreal" ["construct"] rootConversionError state [⟨"isreal", "true", none, state, afterCondition⟩, ⟨"real", "", none, afterCondition, afterReal⟩]
                                              ⟨"construct", "rejected", none, afterReal, afterConstruct⟩ _ ?_ ?_ ?_ ?_
                                            · exact ⟨rfl, rfl, rfl⟩
                                            · exact ⟨_, [_, _], rfl, rfl⟩
                                            · simp
                                            · exact Or.inr ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩

theorem ComplexRealConversionRecursiveEffectsReasonable_proven :
    ComplexRealConversionRecursiveEffectsReasonable := by
  intro E State A T NotBool NotT Name ops target failure parts isrealCall z state
  dsimp only
  cases hrun : realFromComplexFull (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT (RootWorld E State) Option) (ε := Error E))
      { isreal := match ops.isreal with
          | .inherited call => .inherited (fun value => rootObserveInfo "isreal" MiddleCheckedInfo (call value))
          | .selectedCustom call => .selectedCustom (fun value => rootObserveInfo "isreal" MiddleCheckedInfo (call value))
        construct := fun value => rootObserveInfo "construct" EarlyGetterCheckedResultInfo (ops.construct value)
        typeName := ops.typeName }
      target
      { nameOf := rootObserve "nameof" failure.nameOf
        makeInexact := fun name value => rootObserve "makeInexact" (failure.makeInexact name value) }
      z (rootObservedParts parts)
      (fun value => rootObserveInfo "isreal" MiddleCheckedInfo (isrealCall value)) (state, []) with
  | none => simp [hrun, RootRecursiveAudit]
  | some result =>
      obtain ⟨suffix, hhistory, haudit⟩ :=
        rootConversion_suffix ops target failure parts isrealCall z (state, []) result hrun
      simp only [List.nil_append] at hhistory
      rcases result with ⟨outcome, final, history⟩
      change history = suffix at hhistory
      subst history
      exact haudit

theorem ComplexRealConversionRecursiveEffects_proven : ComplexRealConversionRecursiveEffects :=
  ComplexRealConversionRecursiveEffectsReasonable_proven

private theorem rootFirst_append {E State : Type} (label : String)
    {left : List (RootReceipt E State)} (right : List (RootReceipt E State))
    (h : ∃ head tail, left = head :: tail ∧ head.label = label) :
    ∃ head tail, left ++ right = head :: tail ∧ head.label = label := by
  rcases h with ⟨head, tail, rfl, hhead⟩
  exact ⟨head, tail ++ right, rfl, hhead⟩

private theorem rootGood_append {E State : Type} {left right : List (RootReceipt E State)}
    (hl : ∀ receipt ∈ left, receipt.failure = none)
    (hr : ∀ receipt ∈ right, receipt.failure = none) :
    ∀ receipt ∈ left ++ right, receipt.failure = none := by
  intro receipt hreceipt
  rcases List.mem_append.mp hreceipt with hreceipt | hreceipt
  · exact hl receipt hreceipt
  · exact hr receipt hreceipt

private theorem rootAudit_prepend {E State A : Type}
    (first : String) (lastLabels : List String)
    (localError : Error E → RootReceipt E State → Prop)
    (initial middle final : State) (left right : List (RootReceipt E State))
    (outcome : Except (Error E) A)
    (hchain : RootStateChain initial middle left)
    (hfirst : ∃ head tail, left = head :: tail ∧ head.label = first)
    (hgood : ∀ receipt ∈ left, receipt.failure = none)
    (h : RootRecursiveAudit first lastLabels localError middle
      (some (outcome, (final, right)))) :
    RootRecursiveAudit first lastLabels localError initial
      (some (outcome, (final, left ++ right))) := by
  refine ⟨rootChain_append hchain h.1, rootFirst_append first right hfirst, ?_⟩
  cases outcome with
  | ok value =>
      refine ⟨rootGood_append hgood h.2.2.1, ?_⟩
      obtain ⟨last, hlast, hallowed⟩ := h.2.2.2
      exact ⟨last, by simp [List.getLast?_append, hlast], hallowed⟩
  | error error =>
      rcases h.2.2 with ⟨earlier, last, hhistory, hsuccess, herror⟩
      exact ⟨left ++ earlier, last, by simp only [hhistory, List.append_assoc],
        rootGood_append hgood hsuccess, herror⟩

private def rootArrayError {E State : Type}
    (error : Error E) (last : RootReceipt E State) : Prop :=
  (error = RootArrayAbstractError ∧
    ((last.label = "isconcretetype" ∧ last.detail = "false") ∨
     (last.label = "not" ∧ last.detail = "true"))) ∨
  (error = .typeError "if" ∧ last.label = "not" ∧ last.detail = "rejected")

private def rootArrayConcreteInfo {Other : Type} : PredicateValue Other → String
  | .boolean true => "true"
  | .boolean false => "false"
  | .other _ => "other"

private def rootArrayNotInfo {Other : Type} : Checked Bool Other → String
  | .accepted true => "true"
  | .accepted false => "false"
  | .rejected _ => "rejected"

private def rootArrayTrace {E State Tag Array NotBool : Type} {Value : Tag → Type}
    (ops : ArrayComplexOps (RootM E State) Tag Value Array NotBool) :
    ArrayComplexOps (RootM E (RootWorld E State)) Tag Value Array NotBool where
  isConcrete := fun tag => rootObserveInfo "isconcretetype" rootArrayConcreteInfo (ops.isConcrete tag)
  notOther := fun value => rootObserveInfo "not" rootArrayNotInfo (ops.notOther value)
  zero := fun tag => rootObserve "zero" (ops.zero tag)
  complexTarget := ops.complexTarget
  complexOther := fun value => rootObserve "complex" (ops.complexOther value)
  convert := fun target value => rootObserve "convert" (ops.convert target value)

private def rootArraySuffix {E State Tag : Type} {Value : Tag → Type}
    (world : RootWorld E State)
    (result : Except (Error E) (Sigma Value) × RootWorld E State) : Prop :=
  ∃ suffix, result.2.2 = world.2 ++ suffix ∧
    RootRecursiveAudit "isconcretetype" ["convert"] rootArrayError world.1
      (some (result.1, (result.2.1, suffix)))

private theorem rootArray_convert {E State Tag Array NotBool : Type} {Value : Tag → Type}
    (ops : ArrayComplexOps (RootM E State) Tag Value Array NotBool)
    (array : Array) (converted : Sigma Value) (initial current : State)
    (beforeLog calls : List (RootReceipt E State))
    (hchain : RootStateChain initial current calls)
    (hfirst : ∃ head tail, calls = head :: tail ∧ head.label = "isconcretetype")
    (hgood : ∀ receipt ∈ calls, receipt.failure = none)
    (result : Except (Error E) (Sigma Value) × RootWorld E State)
    (hrun : rootObserve "convert" (ops.convert ⟨converted.1⟩ array)
      (current, beforeLog ++ calls) = some result) :
    rootArraySuffix (initial, beforeLog) result := by
  cases hc : ops.convert ⟨converted.1⟩ array current with
  | none => simp [rootObserve, rootObserveInfo, hc] at hrun
  | some convertedResult =>
      rcases convertedResult with ⟨outcome, after⟩
      cases outcome with
      | error error =>
          simp only [rootObserve, rootObserveInfo, hc, Option.some.injEq] at hrun
          subst result
          let receipt : RootReceipt E State := ⟨"convert", "", some error, current, after⟩
          refine ⟨calls ++ [receipt], by simp only [List.append_assoc, receipt], ?_⟩
          exact rootAudit_terminal "isconcretetype" ["convert"] rootArrayError initial calls receipt
            (.error error) hchain (rootFirst_append _ _ hfirst) hgood (Or.inl rfl)
      | ok value =>
          simp only [rootObserve, rootObserveInfo, hc, Option.some.injEq] at hrun
          subst result
          let receipt : RootReceipt E State := ⟨"convert", "", none, current, after⟩
          refine ⟨calls ++ [receipt], by simp only [List.append_assoc, receipt], ?_⟩
          exact rootAudit_terminal "isconcretetype" ["convert"] rootArrayError initial calls receipt
            (.ok value) hchain (rootFirst_append _ _ hfirst) hgood ⟨rfl, by simp [receipt]⟩

private theorem rootArray_inner {E State Tag Array NotBool : Type} {Value : Tag → Type}
    (ops : ArrayComplexOps (RootM E State) Tag Value Array NotBool)
    (recursive : ArrayElementType Tag → Array → RootM E (RootWorld E State) (Sigma Value))
    (ih : ∀ element array world result,
      recursive element array world = some result → rootArraySuffix world result)
    (array : Array) (zero : Sigma Value) (initial current : State)
    (beforeLog calls : List (RootReceipt E State))
    (hchain : RootStateChain initial current calls)
    (hfirst : ∃ head tail, calls = head :: tail ∧ head.label = "isconcretetype")
    (hgood : ∀ receipt ∈ calls, receipt.failure = none)
    (result : Except (Error E) (Sigma Value) × RootWorld E State)
    (hrun : (do
      let converted ← match ops.complexTarget zero with
        | .inherited element next => recursive element next
        | .selectedOther => rootObserve "complex" (ops.complexOther zero)
      rootObserve "convert" (ops.convert ⟨converted.1⟩ array))
        (current, beforeLog ++ calls) = some result) :
    rootArraySuffix (initial, beforeLog) result := by
  cases ht : ops.complexTarget zero with
  | inherited element next =>
      simp only [ht] at hrun
      rw [rootConversionBind_run] at hrun
      cases hr : recursive element next (current, beforeLog ++ calls) with
      | none => simp [hr] at hrun
      | some innerResult =>
          obtain ⟨suffix, hhistory, haudit⟩ := ih element next _ innerResult hr
          rcases innerResult with ⟨outcome, afterInner, history⟩
          dsimp only at hhistory haudit
          cases outcome with
          | error error =>
              simp only [hr, Option.some.injEq] at hrun
              subst result
              refine ⟨calls ++ suffix, ?_, ?_⟩
              · simpa only [List.append_assoc] using hhistory
              · exact rootAudit_prepend "isconcretetype" ["convert"] rootArrayError
                  initial current afterInner calls suffix (.error error) hchain hfirst hgood haudit
          | ok converted =>
              simp only [hr] at hrun
              rw [hhistory] at hrun
              rw [List.append_assoc] at hrun
              exact rootArray_convert ops array converted initial afterInner beforeLog (calls ++ suffix)
                (rootChain_append hchain haudit.1) (rootFirst_append _ suffix hfirst)
                (rootGood_append hgood haudit.2.2.1) result hrun
  | selectedOther =>
      simp only [ht] at hrun
      rw [rootObserveBind_eval] at hrun
      cases hc : ops.complexOther zero current with
      | none => simp [hc] at hrun
      | some innerResult =>
          rcases innerResult with ⟨outcome, afterInner⟩
          cases outcome with
          | error error =>
              simp only [hc, Option.some.injEq] at hrun
              subst result
              let receipt : RootReceipt E State := ⟨"complex", "", some error, current, afterInner⟩
              refine ⟨calls ++ [receipt], by simp only [List.append_assoc, receipt], ?_⟩
              exact rootAudit_terminal "isconcretetype" ["convert"] rootArrayError initial calls receipt
                (.error error) hchain (rootFirst_append _ _ hfirst) hgood (Or.inl rfl)
          | ok converted =>
              simp only [hc] at hrun
              let receipt : RootReceipt E State := ⟨"complex", "", none, current, afterInner⟩
              have hrun' : rootObserve "convert" (ops.convert ⟨converted.1⟩ array)
                  (afterInner, beforeLog ++ (calls ++ [receipt])) = some result := by
                simpa only [List.append_assoc] using hrun
              exact rootArray_convert ops array converted initial afterInner beforeLog (calls ++ [receipt])
                (rootChain_append hchain ⟨rfl, rfl⟩) (rootFirst_append _ _ hfirst)
                (rootGood_append hgood (by simp [receipt])) result hrun'

private theorem rootArray_zero {E State Tag Array NotBool : Type} {Value : Tag → Type}
    (ops : ArrayComplexOps (RootM E State) Tag Value Array NotBool)
    (recursive : ArrayElementType Tag → Array → RootM E (RootWorld E State) (Sigma Value))
    (ih : ∀ element array world result,
      recursive element array world = some result → rootArraySuffix world result)
    (tag : Tag) (array : Array) (initial current : State)
    (beforeLog calls : List (RootReceipt E State))
    (hchain : RootStateChain initial current calls)
    (hfirst : ∃ head tail, calls = head :: tail ∧ head.label = "isconcretetype")
    (hgood : ∀ receipt ∈ calls, receipt.failure = none)
    (result : Except (Error E) (Sigma Value) × RootWorld E State)
    (hrun : (do
      let zero ← rootObserve "zero" (ops.zero tag)
      let converted ← match ops.complexTarget zero with
        | .inherited element next => recursive element next
        | .selectedOther => rootObserve "complex" (ops.complexOther zero)
      rootObserve "convert" (ops.convert ⟨converted.1⟩ array))
        (current, beforeLog ++ calls) = some result) :
    rootArraySuffix (initial, beforeLog) result := by
  rw [rootObserveBind_eval] at hrun
  cases hz : ops.zero tag current with
  | none => simp [hz] at hrun
  | some zeroResult =>
      rcases zeroResult with ⟨outcome, afterZero⟩
      cases outcome with
      | error error =>
          simp only [hz, Option.some.injEq] at hrun
          subst result
          let receipt : RootReceipt E State := ⟨"zero", "", some error, current, afterZero⟩
          refine ⟨calls ++ [receipt], by simp only [List.append_assoc, receipt], ?_⟩
          exact rootAudit_terminal "isconcretetype" ["convert"] rootArrayError initial calls receipt
            (.error error) hchain (rootFirst_append _ _ hfirst) hgood (Or.inl rfl)
      | ok zero =>
          simp only [hz] at hrun
          let receipt : RootReceipt E State := ⟨"zero", "", none, current, afterZero⟩
          apply rootArray_inner ops recursive ih array zero initial afterZero beforeLog (calls ++ [receipt])
            (rootChain_append hchain ⟨rfl, rfl⟩) (rootFirst_append _ _ hfirst)
            (rootGood_append hgood (by simp [receipt])) result
          simpa only [List.append_assoc] using hrun

private theorem rootArray_suffix {E State Tag Array NotBool : Type} {Value : Tag → Type}
    (ops : ArrayComplexOps (RootM E State) Tag Value Array NotBool) :
    ∀ element array world result,
      complexArray (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (RootWorld E State) Option) (ε := Error E))
        (rootArrayTrace ops) element array world = some result → rootArraySuffix world result := by
  apply complexArray.fixpoint_induct
    (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT (RootWorld E State) Option) (ε := Error E))
    (motive := fun (recursive : ArrayElementType Tag → Array → RootM E (RootWorld E State) (Sigma Value)) =>
      ∀ element array world result,
      recursive element array world = some result → rootArraySuffix world result)
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : ArrayElementType Tag) (f : Array → RootM E (RootWorld E State) (Sigma Value)) =>
        ∀ array world result, f array world = some result → rootArraySuffix world result)
      (fun _ => Lean.Order.admissible_pi_apply
        (P := fun (_ : Array) (f : RootM E (RootWorld E State) (Sigma Value)) =>
          ∀ world result, f world = some result → rootArraySuffix world result)
        (fun _ => Lean.Order.admissible_pi_apply
          (P := fun (world : RootWorld E State)
            (o : Option (Except (Error E) (Sigma Value) × RootWorld E State)) =>
            ∀ result, o = some result → rootArraySuffix world result)
          (fun _ => Lean.Order.admissible_pi _ (fun result => Lean.Order.Option.admissible_eq_some _ result))))
  · intro recursive ih element array world result hrun
    rcases world with ⟨state, beforeLog⟩
    change
      (do
        let concrete ← rootObserveInfo "isconcretetype" rootArrayConcreteInfo (ops.isConcrete element.tag)
        let condition ← match concrete with
          | .boolean value => pure (!value)
          | .other value => do
              let negated ← rootObserveInfo "not" rootArrayNotInfo (ops.notOther value)
              assertChecked (E := E) "if" negated
        if condition then throwThe (Error E) RootArrayAbstractError else
          let zero ← rootObserve "zero" (ops.zero element.tag)
          let converted ← match ops.complexTarget zero with
            | .inherited nextElement nextArray => recursive nextElement nextArray
            | .selectedOther => rootObserve "complex" (ops.complexOther zero)
          rootObserve "convert" (ops.convert ⟨converted.1⟩ array)) (state, beforeLog) = some result at hrun
    rw [rootObserveInfoBind_eval] at hrun
    cases hc : ops.isConcrete element.tag state with
    | none => simp [hc] at hrun
    | some concreteResult =>
        rcases concreteResult with ⟨outcome, afterConcrete⟩
        cases outcome with
        | error error =>
            simp only [hc, Option.some.injEq] at hrun
            subst result
            refine ⟨[⟨"isconcretetype", "", some error, state, afterConcrete⟩], rfl, ?_⟩
            refine rootAudit_terminal "isconcretetype" ["convert"] rootArrayError state []
              ⟨"isconcretetype", "", some error, state, afterConcrete⟩ _ ?_ ?_ ?_ ?_
            · rfl
            · exact ⟨_, [], rfl, rfl⟩
            · simp
            · exact Or.inl rfl
        | ok concrete =>
            simp only [hc] at hrun
            cases concrete with
            | boolean value =>
                cases value with
                | false =>
                    have hresult : result = (.error RootArrayAbstractError,
                        (afterConcrete, beforeLog ++ [⟨"isconcretetype", "false", none, state, afterConcrete⟩])) := by
                      simpa [pure_bind, rootConversionThrow, rootArrayConcreteInfo] using hrun.symm
                    subst result
                    refine ⟨[⟨"isconcretetype", "false", none, state, afterConcrete⟩], rfl, ?_⟩
                    refine rootAudit_terminal "isconcretetype" ["convert"] rootArrayError state []
                      ⟨"isconcretetype", "false", none, state, afterConcrete⟩ _ ?_ ?_ ?_ ?_
                    · rfl
                    · exact ⟨_, [], rfl, rfl⟩
                    · simp
                    · exact Or.inr ⟨rfl, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
                | true =>
                    apply rootArray_zero ops recursive ih element.tag array state afterConcrete beforeLog
                      [⟨"isconcretetype", "true", none, state, afterConcrete⟩]
                      ⟨rfl, rfl⟩ ⟨_, [], rfl, rfl⟩ (by simp) result
                    simpa only [pure_bind, Bool.not_true, Bool.false_eq_true, if_false,
                      rootArrayConcreteInfo, List.append_assoc] using hrun
            | other value =>
                simp only [rootArrayConcreteInfo] at hrun
                rw [rootObserveInfoBind_eval] at hrun
                cases hn : ops.notOther value afterConcrete with
                | none => simp [hn] at hrun
                | some notResult =>
                    rcases notResult with ⟨notOutcome, afterNot⟩
                    cases notOutcome with
                    | error error =>
                        simp only [hn, Option.some.injEq] at hrun
                        subst result
                        refine ⟨[⟨"isconcretetype", "other", none, state, afterConcrete⟩,
                          ⟨"not", "", some error, afterConcrete, afterNot⟩],
                          by simp only [List.append_assoc, List.cons_append, List.nil_append], ?_⟩
                        refine rootAudit_terminal "isconcretetype" ["convert"] rootArrayError state [⟨"isconcretetype", "other", none, state, afterConcrete⟩]
                          ⟨"not", "", some error, afterConcrete, afterNot⟩ _ ?_ ?_ ?_ ?_
                        · exact ⟨rfl, rfl⟩
                        · exact ⟨_, [_], rfl, rfl⟩
                        · simp
                        · exact Or.inl rfl
                    | ok checked =>
                        simp only [hn] at hrun
                        cases checked with
                        | rejected value =>
                            have hresult : result = (.error (.typeError "if"),
                                (afterNot, (beforeLog ++ [⟨"isconcretetype", "other", none, state, afterConcrete⟩]) ++
                                  [⟨"not", "rejected", none, afterConcrete, afterNot⟩])) := by
                              simpa [assertChecked, rootConversionBind_run, pure_bind, rootConversionThrow, rootArrayNotInfo] using hrun.symm
                            subst result
                            refine ⟨[⟨"isconcretetype", "other", none, state, afterConcrete⟩,
                              ⟨"not", "rejected", none, afterConcrete, afterNot⟩],
                              by simp only [List.append_assoc, List.cons_append, List.nil_append], ?_⟩
                            refine rootAudit_terminal "isconcretetype" ["convert"] rootArrayError state [⟨"isconcretetype", "other", none, state, afterConcrete⟩]
                              ⟨"not", "rejected", none, afterConcrete, afterNot⟩ _ ?_ ?_ ?_ ?_
                            · exact ⟨rfl, rfl⟩
                            · exact ⟨_, [_], rfl, rfl⟩
                            · simp
                            · exact Or.inr ⟨rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩
                        | accepted value =>
                            cases value with
                            | true =>
                                have hresult : result = (.error RootArrayAbstractError,
                                    (afterNot, (beforeLog ++ [⟨"isconcretetype", "other", none, state, afterConcrete⟩]) ++
                                      [⟨"not", "true", none, afterConcrete, afterNot⟩])) := by
                                  simpa [assertChecked, pure_bind, rootConversionThrow, rootArrayNotInfo] using hrun.symm
                                subst result
                                refine ⟨[⟨"isconcretetype", "other", none, state, afterConcrete⟩,
                                  ⟨"not", "true", none, afterConcrete, afterNot⟩],
                                  by simp only [List.append_assoc, List.cons_append, List.nil_append], ?_⟩
                                refine rootAudit_terminal "isconcretetype" ["convert"] rootArrayError state [⟨"isconcretetype", "other", none, state, afterConcrete⟩]
                                  ⟨"not", "true", none, afterConcrete, afterNot⟩ _ ?_ ?_ ?_ ?_
                                · exact ⟨rfl, rfl⟩
                                · exact ⟨_, [_], rfl, rfl⟩
                                · simp
                                · exact Or.inr ⟨rfl, Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
                            | false =>
                                apply rootArray_zero ops recursive ih element.tag array state afterNot beforeLog
                                  [⟨"isconcretetype", "other", none, state, afterConcrete⟩,
                                    ⟨"not", "false", none, afterConcrete, afterNot⟩]
                                  ⟨rfl, rfl, rfl⟩ ⟨_, [_], rfl, rfl⟩ (by simp) result
                                simpa only [assertChecked, pure_bind, Bool.false_eq_true, if_false,
                                  rootArrayNotInfo, List.append_assoc, List.cons_append, List.nil_append] using hrun

theorem ComplexArrayRecursiveEffectsReasonable_proven : ComplexArrayRecursiveEffectsReasonable := by
  intro E State Tag Array NotBool Value ops element array state
  change RootRecursiveAudit "isconcretetype" ["convert"] rootArrayError state
    (complexArray (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT (RootWorld E State) Option) (ε := Error E))
      (rootArrayTrace ops) element array (state, []))
  cases hrun : complexArray (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT (RootWorld E State) Option) (ε := Error E))
      (rootArrayTrace ops) element array (state, []) with
  | none => trivial
  | some result =>
      obtain ⟨suffix, hhistory, haudit⟩ := rootArray_suffix ops element array (state, []) result hrun
      simp only [List.nil_append] at hhistory
      rcases result with ⟨outcome, final, history⟩
      change history = suffix at hhistory
      subst history
      exact haudit

theorem ComplexArrayRecursiveEffects_proven : ComplexArrayRecursiveEffects :=
  ComplexArrayRecursiveEffectsReasonable_proven
end JuliaLean.Proofs.base.complex.Models2Group9
