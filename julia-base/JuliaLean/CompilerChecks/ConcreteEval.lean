import JuliaLean.CompilerChecks.Effects
import JuliaLean.CompilerChecks.SemanticEffects
import JuliaLean.Registry.Types

/-!
Concrete-evaluation eligibility and constant-result effects. Sources are pinned to
`f755f49a9e41380d7da126b3c1db9fe7f83dd027`. In particular, this revision still
contains the successful-concrete-evaluation taint loss fixed by PR 64574.

The mutation-free type query is an explicit metadata parameter. Its semantic
contract below refers to the existing runtime `Obj` and `Heap`, independently of
compiler lattice operations. This file does not claim to prove the runtime's
computation of the mutation-free datatype flag.
-/
namespace JuliaLean.CompilerChecks

/-- Prerequisites read by `_concrete_eval_eligible`,
`Compiler/src/abstractinterpretation.jl:1060-1104`. Argument constness is the
result of `is_all_const_arg`, not an assumption about mutable object contents. -/
structure ConcreteEvalContext where
  checkBoundsOff : Bool
  hasProof : Bool
  hasFunction : Bool
  allConstArgs : Bool
  interpreterNonoverlayed : Bool
  mayOptimize : Bool
  hasConditional : Bool
  disableSemiConcrete : Bool
  deriving Repr

inductive EvalMode where
  | none | concrete | semiConcrete
  deriving DecidableEq, Repr

/-- `_concrete_eval_eligible`,
`Compiler/src/abstractinterpretation.jl:1060-1104`. Remark emission is omitted. -/
def concreteEvalEligible (e : Effects) (c : ConcreteEvalContext) : EvalMode :=
  if c.checkBoundsOff && !isNothrow e then .none
  else if c.hasProof && isFoldable e true then
    if c.hasFunction && c.allConstArgs &&
        (c.interpreterNonoverlayed || isNonoverlayed e || isConsistentOverlay e) then
      .concrete
    else if c.mayOptimize && !c.hasConditional && !c.disableSemiConcrete then
      .semiConcrete
    else .none
  else .none

/-- The constant/QuoteNode tail of `abstract_eval_special_value`,
`Compiler/src/abstractinterpretation.jl:3353-3358`. The query is applied to the
runtime type after unwrapping the QuoteNode. -/
def specialValueEffects (mutationFree : Bool) : Effects :=
  EFFECTS_TOTAL.update (inaccessiblememonly :=
    some (if mutationFree then ALWAYS_TRUE else ALWAYS_FALSE))

/-- Successful `_concrete_eval_call`,
`Compiler/src/abstractinterpretation.jl:1158-1159` at the pinned revision.
Neither the incoming effects nor the returned value's mutation freedom is used. -/
def concreteResultEffects (_incoming : Effects) (_mutationFree : Bool) : Effects :=
  EFFECTS_TOTAL

/-- Post-fix `5eacc98edce18485e49c5243092e337e4cae5ae8`,
`Compiler/src/abstractinterpretation.jl:1158-1166`. Kept separate from the pin. -/
def concreteResultEffectsPostFix (incoming : Effects) (mutationFree : Bool) : Effects :=
  if mutationFree then EFFECTS_TOTAL
  else EFFECTS_TOTAL.update (inaccessiblememonly := some incoming.inaccessiblememonly)

/-- Smoke check of the source effect-bit transformer. This is not a runtime
semantic soundness property. -/
def SpecialValueTaintSound (transform : Bool → Effects) : Prop :=
  ∀ (H : Heap) (v : Obj) (free : JuliaLean.C.Val → Bool),
    MutationQuerySound free → ReachesMutable H v →
    isInaccessiblememonly (transform (free (JuliaLean.typeOf H v))) = false

/-- Smoke check that the source transformer retains a taint bit. It does not
establish any runtime effect claim. -/
def ConcreteResultTaintSound (transform : Effects → Bool → Effects) : Prop :=
  ∀ (incoming : Effects) (H : Heap) (v : Obj) (free : JuliaLean.C.Val → Bool),
    MutationQuerySound free → ReachesMutable H v →
    isInaccessiblememonly incoming = false →
    isInaccessiblememonly (transform incoming (free (JuliaLean.typeOf H v))) = false

private theorem mutationQuery_false (free : JuliaLean.C.Val → Bool)
    (H : Heap) (v : Obj) (sound : MutationQuerySound free)
    (reaches : ReachesMutable H v) : free (JuliaLean.typeOf H v) = false := by
  cases h : free (JuliaLean.typeOf H v) with
  | false => rfl
  | true => exact False.elim (sound H v h reaches)

theorem specialValueTaintSound : SpecialValueTaintSound specialValueEffects := by
  intro H v free sound reaches
  rw [mutationQuery_false free H v sound reaches]
  rfl

/-- A constant-false type query is conservative on every heap and value. -/
theorem conservativeMutationQuery : MutationQuerySound (fun _ => false) := by
  intro H v h
  cases h

/-- Gate-level obligation, independent of the runtime's effect inference. -/
def EligibilityRequiresConsistency : Prop :=
  ∀ (e : Effects) (c : ConcreteEvalContext),
    concreteEvalEligible e c ≠ .none → isConsistent e = true

theorem eligibilityRequiresConsistency : EligibilityRequiresConsistency := by
  intro e c h
  unfold concreteEvalEligible at h
  split at h
  · exact False.elim (h rfl)
  · split at h
    · rename_i selected
      have fold : isFoldable e true = true := (Bool.and_eq_true_iff.mp selected).2
      simp only [isFoldable, Bool.and_eq_true] at fold
      exact fold.1.1.1.1
    · exact False.elim (h rfl)


/-- Pinned successful concrete evaluation loses taint for every result,
including an existing mutable object. The witness uses the shared runtime heap. -/
theorem concreteResultTaintSound_refuted : ¬ ConcreteResultTaintSound concreteResultEffects := by
  intro h
  let refType := JuliaLean.C.Val.datatype "Base.RefValue" [JuliaLean.int64Type]
  let H : Heap := { cells := #[.mut refType #[JuliaLean.mkInt 0]] }
  have reaches : ReachesMutable H (.ref 0) :=
    .reference 0 (.mut refType #[JuliaLean.mkInt 0]) rfl (by decide)
  have bad := h (EFFECTS_TOTAL.update (inaccessiblememonly := some ALWAYS_FALSE))
    H (.ref 0) (fun _ => false) conservativeMutationQuery reaches (by rfl)
  change true = false at bad
  cases bad

/-- Constant-result taint contract for the pinned compiler. -/
def SpecialValueTaintSoundCurrent : Prop := SpecialValueTaintSound specialValueEffects

theorem specialValueTaintSoundCurrent : SpecialValueTaintSoundCurrent :=
  specialValueTaintSound

/-- Successful-concrete-result contract for the pinned compiler. -/
def ConcreteResultTaintSoundCurrent : Prop := ConcreteResultTaintSound concreteResultEffects

theorem concreteResultTaintSoundCurrent_refuted : ¬ ConcreteResultTaintSoundCurrent :=
  concreteResultTaintSound_refuted

def expressionEffectsSoundCurrent : Prop :=
  ExpressionEffectsSound specialValueEffects concreteResultEffects

theorem expressionEffectsSoundCurrent_refuted : ¬ expressionEffectsSoundCurrent :=
  mutableGlobalRead_effects_refutes specialValueEffects concreteResultEffects true false (by rfl)

def expressionFoldableSoundCurrent : Prop :=
  ExpressionFoldableSound specialValueEffects concreteResultEffects

theorem expressionFoldableSoundCurrent_refuted : ¬ expressionFoldableSoundCurrent :=
  mutableGlobalRead_foldable_refutes specialValueEffects concreteResultEffects true false (by rfl)

/-- The same full-domain properties with only the concrete-success branch
changed to the source at fix5eacc98. These remain general proof obligations. -/
def expressionEffectsSoundPostFix : Prop :=
  ExpressionEffectsSound specialValueEffects concreteResultEffectsPostFix

def expressionFoldableSoundPostFix : Prop :=
  ExpressionFoldableSound specialValueEffects concreteResultEffectsPostFix

namespace SectionFirstConcreteProof

open JuliaLean

mutual
private theorem val_beq_reflexive (v : JuliaLean.C.Val) : JuliaLean.C.Val.beq v v = true := by
  cases v with
  | datatype name params => simp [C.Val.beq, val_list_beq_reflexive params]
  | union a b => simp [C.Val.beq, val_beq_reflexive a, val_beq_reflexive b]
  | intersect a b => simp [C.Val.beq, val_beq_reflexive a, val_beq_reflexive b]
  | typeeq t => exact val_beq_reflexive t
  | typeegal t => exact val_beq_reflexive t
  | unionall id name lo hi body => simp [C.Val.beq, val_beq_reflexive body]
  | typevar id name lo hi => simp [C.Val.beq]
  | vararg t n => simp [C.Val.beq, val_opt_beq_reflexive t, val_opt_beq_reflexive n]
  | bottom => rfl
  | typeapp a b => simp [C.Val.beq, val_beq_reflexive a, val_beq_reflexive b]
  | long n => simp [C.Val.beq]
  | symbol name => simp [C.Val.beq]
  | bits ty n => simp [C.Val.beq, val_beq_reflexive ty]
  | imm ty fields => simp [C.Val.beq, val_beq_reflexive ty, val_list_beq_reflexive fields]
  | mutableRef ty addr => simp [C.Val.beq]
  | module name => simp [C.Val.beq]
termination_by sizeOf v

private theorem val_list_beq_reflexive (values : List JuliaLean.C.Val) :
    JuliaLean.C.Val.beqList values values = true := by
  cases values with
  | nil => rfl
  | cons first rest => simp [C.Val.beqList, val_beq_reflexive first, val_list_beq_reflexive rest]
termination_by sizeOf values

private theorem val_opt_beq_reflexive (value : Option JuliaLean.C.Val) :
    JuliaLean.C.Val.beqOpt value value = true := by
  cases value with
  | none => rfl
  | some v => exact val_beq_reflexive v
termination_by sizeOf value
end

private theorem val_beq_self (v : JuliaLean.C.Val) : (v == v) = true := val_beq_reflexive v

mutual
private theorem obj_beq_reflexive (v : Obj) : Obj.beq v v = true := by
  cases v with
  | type ty => exact val_beq_self ty
  | bits ty bits => simp [Obj.beq, val_beq_self]
  | fn name => simp [Obj.beq]
  | imm ty fields => simp [Obj.beq, val_beq_self, obj_list_beq_reflexive fields]
  | ref address => simp [Obj.beq]
termination_by sizeOf v

private theorem obj_list_beq_reflexive (values : List Obj) : Obj.beqList values values = true := by
  cases values with
  | nil => rfl
  | cons first rest => simp [Obj.beqList, obj_beq_reflexive first, obj_list_beq_reflexive rest]
termination_by sizeOf values
end

private theorem obj_beq_self (v : Obj) : (v == v) = true := obj_beq_reflexive v

open JuliaLean JuliaLean.CompilerChecks

private theorem legalGlobalState_refl (s : ExecState) : LegalGlobalState s s := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro address cell present
  refine ⟨cell, present, ?_⟩
  cases cell <;> exact ⟨rfl, rfl⟩

private theorem effectSubexpression_trans {small middle large : EffectExpr}
    (first : EffectSubexpression small middle)
    (second : EffectSubexpression middle large) : EffectSubexpression small large := by
  induction second with
  | self => exact first
  | helper _ ih => exact .helper ih
  | field _ ih => exact .field ih

private theorem expressionMetadata_subexpression {base : ExecState}
    {large small : EffectExpr} {free : JuliaLean.C.Val → Bool}
    (metadata : ExpressionMetadataWF base large free)
    (subexpression : EffectSubexpression small large) : ExpressionMetadataWF base small free := by
  intro e s s' v sub legal run query
  exact metadata e s s' v (effectSubexpression_trans sub subexpression) legal run query

private theorem constantMutationFree_noReach (free : JuliaLean.C.Val → Bool)
    (heap : Heap) (v : Obj)
    (metadata : free (typeOf heap v) = true → ¬ ReachesMutable heap v)
    (claim : constantMutationFree free heap v = true) : ¬ ReachesMutable heap v := by
  cases v with
  | type ty => intro reaches; cases reaches
  | bits ty value => exact metadata claim
  | fn name => exact metadata claim
  | imm ty fields => exact metadata claim
  | ref address => exact metadata claim

private theorem runtime_pure_run {α : Type} (v : α) (s : ExecState) :
    (pure v : R α).run s = (.ok v, s) := rfl

private theorem runtime_throw_run {α : Type} (err : Err) (s : ExecState) :
    (throw err : R α).run s = (.error err, s) := rfl

private theorem runtime_get_run (s : ExecState) :
    (get : R ExecState).run s = (.ok s, s) := rfl

private theorem runtime_bind_run {α β : Type} (m : R α) (f : α → R β) (s : ExecState) :
    (m >>= f).run s =
      match m.run s with
      | (.ok v, s') => (f v).run s'
      | (.error err, s') => (.error err, s') := by
  change ExceptT.bindCont f (m s).1 (m s).2 =
    match m s with
    | (.ok v, s') => f v s'
    | (.error err, s') => (.error err, s')
  cases m s with
  | mk result state => cases result <;> rfl

private theorem executeEffectExpr_field (body : EffectExpr) (selector : FieldSelector)
    (s : ExecState) :
    executeEffectExpr (.field body selector) s =
      match executeEffectExpr body s with
      | (.ok v, s') => (runField v selector).run s'
      | (.error err, s') => (.error err, s') := by
  unfold executeEffectExpr
  change ((evalEffectExpr body >>= fun v => runField v selector).run s) = _
  rw [runtime_bind_run]
  cases h : (evalEffectExpr body).run s with
  | mk result state => cases result <;> rfl

/-- A field read preserves the entire runtime state on successful and throwing
paths, for every represented receiver and every integer selector. -/
private theorem getfieldIdx_preserves_state (v : Obj) (i : Int) (bounds : Bool)
    (s : ExecState) :
    ((getfieldIdx v i bounds).run s).2 = s := by
  cases v <;>
    simp only [getfieldIdx, throwBoundsError, runtime_bind_run,
      runtime_get_run, runtime_throw_run]
  all_goals repeat first | rfl | split

/-- Named field lookup also preserves state, including metadata failures. -/
private theorem getfieldSym_preserves_state (v : Obj) (name : String) (s : ExecState) :
    ((getfieldSym v name).run s).2 = s := by
  simp only [getfieldSym, runtime_bind_run, runtime_get_run]
  repeat first
    | exact getfieldIdx_preserves_state _ _ _ _
    | rfl
    | split

private theorem runField_preserves_state (v : Obj) (selector : FieldSelector) (s : ExecState) :
    ((runField v selector).run s).2 = s := by
  cases selector with
  | index i => exact getfieldIdx_preserves_state v i true s
  | symbol name => exact getfieldSym_preserves_state v name s

/-- Every expression in the complete supplied grammar preserves the entire
state, including expressions outside the supported layout domain. -/
private theorem executeEffectExpr_preserves_state (e : EffectExpr) (s : ExecState) :
    (executeEffectExpr e s).2 = s := by
  induction e with
  | constant v => rfl
  | quoted v => rfl
  | helper body ih => exact ih
  | field body selector ih =>
    change ((evalEffectExpr body >>= fun v => runField v selector).run s).2 = s
    rw [runtime_bind_run]
    change ((evalEffectExpr body).run s).2 = s at ih
    cases h : (evalEffectExpr body).run s with
    | mk result after =>
      rw [h] at ih
      dsimp only at ih
      subst after
      cases result with
      | error err => rfl
      | ok v => exact runField_preserves_state v selector s

/-- Independent runtime strengthening of every inferred `:effect_free` claim:
the effect holds unconditionally, under either concrete-result transformer. -/
private theorem allExpressions_effectFree (base : ExecState) (e : EffectExpr) :
    SemanticEffectFree base e := by
  intro s _
  exact congrArg ExecState.heap (executeEffectExpr_preserves_state e s)

private theorem executeEffectExpr_eq_result_state (e : EffectExpr) (s : ExecState) :
    executeEffectExpr e s = ((executeEffectExpr e s).1, s) := by
  apply Prod.ext
  · rfl
  · exact executeEffectExpr_preserves_state e s

/-- A valid immutable-field index produces a value, independently of the heap. -/
private theorem immutable_getfield_success (ty : JuliaLean.C.Val) (fields : List Obj)
    (i : Int) (s : ExecState) (lo : 1 ≤ i) (hi : i ≤ Int.ofNat fields.length) :
    ∃ v, (getfieldIdx (.imm ty fields) i).run s = (.ok v, s) := by
  have lower : ¬ i < 1 := by omega
  have upper : ¬ i > Int.ofNat fields.length := by omega
  refine ⟨fields[(i - 1).toNat]!, ?_⟩
  simp only [getfieldIdx, lower, upper, decide_false, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte]
  rfl

/-- The inferred nothrow bit for a supported direct field read is justified by
the actual runtime operation, rather than by running the inference checker. -/
private theorem constantFieldNothrow_sound (s : ExecState) (v : Obj)
    (selector : FieldSelector) (supported : SupportedFieldReceiver s v selector)
    (claim : constantFieldNothrow s v selector = true) :
    ∃ value, (runField v selector).run s = (.ok value, s) := by
  cases v with
  | type ty => simp [constantFieldNothrow] at claim
  | bits ty bits => simp [constantFieldNothrow] at claim
  | fn name => simp [constantFieldNothrow] at claim
  | ref addr => simp [constantFieldNothrow] at claim
  | imm ty fields =>
    cases selector with
    | index i =>
      have bounds : 1 ≤ i ∧ i ≤ Int.ofNat fields.length := by
        simpa [constantFieldNothrow, constantFieldIndex, constantFieldCount] using claim
      exact immutable_getfield_success ty fields i s bounds.1 bounds.2
    | symbol name =>
      unfold SupportedFieldReceiver at supported
      split at supported <;> simp_all

open JuliaLean JuliaLean.CompilerChecks

private theorem supportedReference_reachesMutable (s : ExecState) (address : Nat)
    (selector : FieldSelector)
    (supported : SupportedFieldReceiver s (.ref address) selector) :
    ReachesMutable s.heap (.ref address) := by
  rcases supported with ⟨T, fields, present, size, _⟩ | ⟨fields, present, size, _⟩
  · exact .reference address _ present (by change 0 < fields.size; omega)
  · exact .reference address _ present (by change 0 < fields.size; omega)

private theorem immutable_getfield_result_independent (ty : JuliaLean.C.Val)
    (fields : List Obj) (i : Int) (s₁ s₂ : ExecState) :
    ((getfieldIdx (.imm ty fields) i).run s₁).1 =
      ((getfieldIdx (.imm ty fields) i).run s₂).1 := by
  simp only [getfieldIdx]
  split <;> rfl

/-- A successful immutable field read returns an actual member of its stored
field list, never the fallback value of an out-of-range list lookup. -/
private theorem immutable_getfield_success_member (ty : JuliaLean.C.Val)
    (fields : List Obj) (i : Int) (s after : ExecState) (value : Obj)
    (run : (getfieldIdx (.imm ty fields) i).run s = (.ok value, after)) :
    value ∈ fields := by
  simp only [getfieldIdx] at run
  split at run
  · change ((Except.error (.exc boundsErrorType
        "BoundsError: attempt to access Tuple/struct field out of bounds") : Except Err Obj), s) =
      (.ok value, after) at run
    cases run
  · rename_i valid
    have bound : (i - 1).toNat < fields.length := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at valid
      have lower : ¬ i < 1 := fun h => valid (Or.inl h)
      have upper : ¬ i > Int.ofNat fields.length := fun h => valid (Or.inr h)
      apply (Int.toNat_lt (by omega : 0 ≤ i - 1)).2
      change i - 1 < Int.ofNat fields.length
      omega
    change ((Except.ok fields[(i - 1).toNat]! : Except Err Obj), s) =
      (.ok value, after) at run
    cases run
    rw [getElem!_pos fields (i - 1).toNat bound]
    exact List.getElem_mem bound

/-- For an immutable integer-index read the static nothrow test is also
complete: every actual successful read has passed precisely those bounds. -/
private theorem immutable_getfield_success_nothrow (ty : JuliaLean.C.Val)
    (fields : List Obj) (i : Int) (s after : ExecState) (value : Obj)
    (run : (getfieldIdx (.imm ty fields) i).run s = (.ok value, after)) :
    constantFieldNothrow s (.imm ty fields) (.index i) = true := by
  simp only [getfieldIdx] at run
  split at run
  · change ((Except.error (.exc boundsErrorType
        "BoundsError: attempt to access Tuple/struct field out of bounds") : Except Err Obj), s) =
      (.ok value, after) at run
    cases run
  · rename_i valid
    simp only [Bool.or_eq_true, decide_eq_true_eq] at valid
    have lower : ¬ i < 1 := fun h => valid (Or.inl h)
    have upper : ¬ i > Int.ofNat fields.length := fun h => valid (Or.inr h)
    change decide (1 ≤ i ∧ i ≤ Int.ofNat fields.length) = true
    apply decide_eq_true
    omega

/-- Mutable reachability of a field result originates in its receiver. This is
the runtime provenance fact needed to carry taint through immutable tuples. -/
private theorem runField_reaches_receiver (s after : ExecState) (v value : Obj)
    (selector : FieldSelector) (supported : SupportedFieldReceiver s v selector)
    (run : (runField v selector).run s = (.ok value, after))
    (reaches : ReachesMutable s.heap value) : ReachesMutable s.heap v := by
  cases v with
  | type ty => cases supported
  | bits ty bits => cases supported
  | fn name => cases supported
  | ref address => exact supportedReference_reachesMutable s address selector supported
  | imm ty fields =>
    cases selector with
    | index i =>
      exact .field ty fields value
        (immutable_getfield_success_member ty fields i s after value run) reaches
    | symbol name =>
      unfold SupportedFieldReceiver at supported
      split at supported <;> simp_all

private theorem runField_noReach_result (s after : ExecState) (v value : Obj)
    (selector : FieldSelector) (supported : SupportedFieldReceiver s v selector)
    (run : (runField v selector).run s = (.ok value, after))
    (noReach : ¬ ReachesMutable s.heap v) : ¬ ReachesMutable s.heap value := by
  intro reaches
  exact noReach (runField_reaches_receiver s after v value selector supported run reaches)

/-- A successful read of a fixed supported immutable receiver replays exactly
in every state. No condition on the second state's heap is needed. -/
private theorem immutable_runField_replay (base s : ExecState) (ty : JuliaLean.C.Val)
    (fields : List Obj) (selector : FieldSelector) (value : Obj) (after : ExecState)
    (supported : SupportedFieldReceiver base (.imm ty fields) selector)
    (run : (runField (.imm ty fields) selector).run base = (.ok value, after)) :
    (runField (.imm ty fields) selector).run s = (.ok value, s) := by
  cases selector with
  | index i =>
    apply Prod.ext
    · change ((getfieldIdx (.imm ty fields) i).run s).1 = (.ok value : Except Err Obj)
      exact (immutable_getfield_result_independent ty fields i s base).trans
        (congrArg Prod.fst run)
    · exact runField_preserves_state (.imm ty fields) (.index i) s
  | symbol name =>
    unfold SupportedFieldReceiver at supported
    split at supported <;> simp_all

/-- A sound mutation-freedom query cannot label a supported Ref/Box receiver
mutation-free. This obligation talks about runtime reachability, not effect bits. -/
private theorem supportedReference_query_false (free : JuliaLean.C.Val → Bool)
    (s : ExecState) (address : Nat) (selector : FieldSelector)
    (supported : SupportedFieldReceiver s (.ref address) selector)
    (metadata : free (typeOf s.heap (.ref address)) = true →
      ¬ ReachesMutable s.heap (.ref address)) :
    free (typeOf s.heap (.ref address)) = false := by
  cases h : free (typeOf s.heap (.ref address)) with
  | false => rfl
  | true => exact False.elim (metadata h (supportedReference_reachesMutable s address selector supported))

/-- The local consistency claim licenses complete outcome equality, including
errors, across all states.  Supported mutable receivers cannot receive that
claim; their source branch is conditional on argument-memory independence. -/
private theorem selectedGetfield_consistent (free : JuliaLean.C.Val → Bool)
    (base : ExecState) (v : Obj) (selector : FieldSelector)
    (supported : SupportedFieldReceiver base v selector)
    (metadata : free (typeOf base.heap v) = true → ¬ ReachesMutable base.heap v)
    (claim : isConsistent (selectedGetfieldEffects free base v selector) = true) :
    ∀ s₁ s₂, ((runField v selector).run s₁).1 = ((runField v selector).run s₂).1 := by
  cases v with
  | type ty => cases supported
  | bits ty bits => cases supported
  | fn name => cases supported
  | ref address =>
    have falseQuery := supportedReference_query_false free base address selector supported metadata
    simp [selectedGetfieldEffects, constantMutationFree, falseQuery, Effects.update,
      isConsistent, EFFECTS_TOTAL, ALWAYS_TRUE, CONSISTENT_IF_INACCESSIBLEMEMONLY] at claim
    exact False.elim ((by decide : ¬ ((1 : UInt8) <<< 2 = 0)) claim)
  | imm ty fields =>
    cases selector with
    | index i => exact immutable_getfield_result_independent ty fields i
    | symbol name =>
      unfold SupportedFieldReceiver at supported
      split at supported <;> simp_all

/-- The field effect-free claim holds on the entire raw runtime carrier. -/
private theorem selectedGetfield_effectFree (v : Obj) (selector : FieldSelector)
    (s : ExecState) : ((runField v selector).run s).2.heap = s.heap :=
  congrArg ExecState.heap (runField_preserves_state v selector s)

/-- The precise local nothrow claim always produces a successful runtime value. -/
private theorem selectedGetfield_nothrow (free : JuliaLean.C.Val → Bool) (s : ExecState)
    (v : Obj) (selector : FieldSelector)
    (supported : SupportedFieldReceiver s v selector)
    (claim : isNothrow (selectedGetfieldEffects free s v selector) = true) :
    ∃ value, (runField v selector).run s = (.ok value, s) := by
  exact constantFieldNothrow_sound s v selector supported claim

private theorem immutable_directField_noAccess (ty : JuliaLean.C.Val) (fields : List Obj)
    (selector : FieldSelector) (s : ExecState) (address : Nat) :
    ¬ GlobalFieldAccess (.field (.constant (.imm ty fields)) selector) s address := by
  intro access
  cases access with
  | receiver access => cases access
  | read receiver _ _ =>
    change ((Except.ok (.imm ty fields) : Except Err Obj), s) =
      (.ok (.ref address), _) at receiver
    cases receiver

private theorem helper_noAccess {base : ExecState} {body : EffectExpr}
    (noAccess : SemanticInaccessiblememonly base body) :
    SemanticInaccessiblememonly base (.helper body) := by
  intro s address legal access
  cases access with
  | helper inner => exact noAccess s address legal inner

private theorem immutableReceiver_field_noAccess (base : ExecState) (body : EffectExpr)
    (ty : JuliaLean.C.Val) (fields : List Obj) (selector : FieldSelector)
    (noAccess : SemanticInaccessiblememonly base body)
    (returns : ∀ s, LegalGlobalState base s →
      executeEffectExpr body s = (.ok (.imm ty fields), s)) :
    SemanticInaccessiblememonly base (.field body selector) := by
  intro s address legal access
  cases access with
  | receiver inner => exact noAccess s address legal inner
  | read receiver _ _ =>
    rw [returns s legal] at receiver
    cases receiver

private theorem immutableReceiver_field_uniform (base : ExecState) (body : EffectExpr)
    (ty : JuliaLean.C.Val) (fields : List Obj) (index : Int)
    (returns : ∀ s, LegalGlobalState base s →
      executeEffectExpr body s = (.ok (.imm ty fields), s)) :
    ∀ s, LegalGlobalState base s →
      (executeEffectExpr (.field body (.index index)) s).1 =
        (executeEffectExpr (.field body (.index index)) base).1 := by
  intro s legal
  rw [executeEffectExpr_field, executeEffectExpr_field,
    returns s legal, returns base (legalGlobalState_refl base)]
  exact immutable_getfield_result_independent ty fields index s base

/-- An unconditional local memory-independence claim excludes every modeled
global field access, including a path which throws. -/
private theorem selectedGetfield_inaccessiblememonly (free : JuliaLean.C.Val → Bool)
    (base : ExecState) (v : Obj) (selector : FieldSelector)
    (supported : SupportedFieldReceiver base v selector)
    (metadata : free (typeOf base.heap v) = true → ¬ ReachesMutable base.heap v)
    (claim : isInaccessiblememonly (selectedGetfieldEffects free base v selector) = true) :
    ∀ s address, ¬ GlobalFieldAccess (.field (.constant v) selector) s address := by
  cases v with
  | type ty => cases supported
  | bits ty bits => cases supported
  | fn name => cases supported
  | ref address =>
    have falseQuery := supportedReference_query_false free base address selector supported metadata
    simp [selectedGetfieldEffects, constantMutationFree, falseQuery, Effects.update,
      isInaccessiblememonly, EFFECTS_TOTAL, ALWAYS_TRUE, INACCESSIBLEMEM_OR_ARGMEMONLY] at claim
    exact False.elim ((by decide : ¬ ((1 : UInt8) <<< 1 = 0)) claim)
  | imm ty fields => exact immutable_directField_noAccess ty fields selector

open JuliaLean CompilerChecks

/-- Proof-only normal form for effects whose result is independent of global memory. -/
private def regularEffects (memory nothrow : Bool) : Effects :=
  EFFECTS_TOTAL.update
    (inaccessiblememonly := some (if memory then ALWAYS_TRUE else ALWAYS_FALSE))
    (nothrow := some nothrow)

/-- Proof-only normal form for the unresolved conditional consistency case. -/
private def conditionalEffects : Effects :=
  EFFECTS_TOTAL.update
    (consistent := some CONSISTENT_IF_INACCESSIBLEMEMONLY)
    (inaccessiblememonly := some ALWAYS_FALSE) (nothrow := some false)

/-- Proof-only normal form obtained when the conditional promise is discharged negatively. -/
private def inconsistentEffects : Effects :=
  EFFECTS_TOTAL.update (consistent := some ALWAYS_FALSE)
    (inaccessiblememonly := some ALWAYS_FALSE) (nothrow := some false)

private def ExactKnown (base : ExecState) (e : EffectExpr) (known : Option Obj) : Prop :=
  ∀ v, known = some v → ∀ s, LegalGlobalState base s →
    executeEffectExpr e s = (.ok v, s)

private def UniformOutcome (base : ExecState) (e : EffectExpr) : Prop :=
  ∀ s, LegalGlobalState base s →
    (executeEffectExpr e s).1 = (executeEffectExpr e base).1

private def BaseNoReach (base : ExecState) (e : EffectExpr) : Prop :=
  ∀ v, executeEffectExpr e base = (.ok v, base) → ¬ ReachesMutable base.heap v

private def AlwaysSucceeds (base : ExecState) (e : EffectExpr) : Prop :=
  ∀ s, LegalGlobalState base s → ∃ v, executeEffectExpr e s = (.ok v, s)

private inductive EffectInvariant (base : ExecState) (e : EffectExpr) : Effects → Prop
  | regular (memory nothrow : Bool)
      (uniform : UniformOutcome base e)
      (access : SemanticInaccessiblememonly base e)
      (taint : memory = true → BaseNoReach base e)
      (success : nothrow = true → AlwaysSucceeds base e) :
      EffectInvariant base e (regularEffects memory nothrow)
  | conditional : EffectInvariant base e conditionalEffects
  | inconsistent : EffectInvariant base e inconsistentEffects
  | unknown : EffectInvariant base e EFFECTS_UNKNOWN

private theorem execute_constant (v : Obj) (s : ExecState) :
    executeEffectExpr (.constant v) s = (.ok v, s) := by
  exact runtime_pure_run v s

private theorem execute_quoted (v : Obj) (s : ExecState) :
    executeEffectExpr (.quoted v) s = (.ok v, s) := by
  exact runtime_pure_run v s

private theorem execute_helper (body : EffectExpr) (s : ExecState) :
    executeEffectExpr (.helper body) s = executeEffectExpr body s := rfl

private theorem execute_field (body : EffectExpr) (selector : FieldSelector)
    (s : ExecState) :
    executeEffectExpr (.field body selector) s =
      match executeEffectExpr body s with
      | (.ok v, s') => (runField v selector).run s'
      | (.error err, s') => (.error err, s') := by
  exact executeEffectExpr_field body selector s

private theorem adjust_regular (memory nothrow : Bool) :
    adjustClosedEffects (regularEffects memory nothrow) = regularEffects memory nothrow := by
  cases memory <;> cases nothrow <;> decide

private theorem adjust_conditional :
    adjustClosedEffects conditionalEffects = inconsistentEffects := by decide

private theorem adjust_inconsistent :
    adjustClosedEffects inconsistentEffects = inconsistentEffects := by decide

private theorem adjust_unknown : adjustClosedEffects EFFECTS_UNKNOWN = EFFECTS_UNKNOWN := by decide

private theorem foldable_regular (memory nothrow : Bool) :
    isFoldable (regularEffects memory nothrow) true = true := by
  cases memory <;> cases nothrow <;> decide

private theorem foldable_inconsistent : isFoldable inconsistentEffects true = false := by decide

private theorem foldable_unknown : isFoldable EFFECTS_UNKNOWN true = false := by decide

private theorem merge_regular (m n m' n' : Bool) :
    mergeEffects (regularEffects m n) (regularEffects m' n') =
      regularEffects (m && m') (n && n') := by
  cases m <;> cases n <;> cases m' <;> cases n' <;> decide

private theorem merge_regular_unknown (m n : Bool) :
    mergeEffects (regularEffects m n) EFFECTS_UNKNOWN = EFFECTS_UNKNOWN := by
  cases m <;> cases n <;> decide

private theorem merge_conditional_unknown :
    mergeEffects conditionalEffects EFFECTS_UNKNOWN = EFFECTS_UNKNOWN := by decide

private theorem merge_inconsistent_unknown :
    mergeEffects inconsistentEffects EFFECTS_UNKNOWN = EFFECTS_UNKNOWN := by decide

private theorem merge_unknown_unknown :
    mergeEffects EFFECTS_UNKNOWN EFFECTS_UNKNOWN = EFFECTS_UNKNOWN := by decide

private theorem selected_immutable (free : C.Val → Bool) (base : ExecState)
    (ty : C.Val) (fields : List Obj) (selector : FieldSelector) :
    selectedGetfieldEffects free base (.imm ty fields) selector =
      regularEffects true (constantFieldNothrow base (.imm ty fields) selector) := by
  rfl

private theorem merge_conditional_regular (n : Bool) :
    mergeEffects conditionalEffects (regularEffects true n) = conditionalEffects := by
  cases n <;> decide

private theorem merge_inconsistent_regular (n : Bool) :
    mergeEffects inconsistentEffects (regularEffects true n) = inconsistentEffects := by
  cases n <;> decide

private theorem merge_unknown_regular (n : Bool) :
    mergeEffects EFFECTS_UNKNOWN (regularEffects true n) = EFFECTS_UNKNOWN := by
  cases n <;> decide

private theorem selected_ref (free : C.Val → Bool) (base : ExecState)
    (address : Nat) (selector : FieldSelector)
    (query : free (typeOf base.heap (.ref address)) = false) :
    selectedGetfieldEffects free base (.ref address) selector =
      EFFECTS_TOTAL.update (consistent := some CONSISTENT_IF_INACCESSIBLEMEMONLY)
        (inaccessiblememonly := some INACCESSIBLEMEM_OR_ARGMEMONLY)
        (nothrow := some false) := by
  simp [selectedGetfieldEffects, constantMutationFree, query, constantFieldNothrow]

private theorem merge_regular_ref (n : Bool) :
    mergeEffects (regularEffects false n)
      (EFFECTS_TOTAL.update (consistent := some CONSISTENT_IF_INACCESSIBLEMEMONLY)
        (inaccessiblememonly := some INACCESSIBLEMEM_OR_ARGMEMONLY)
        (nothrow := some false)) = conditionalEffects := by
  cases n <;> decide

private theorem merge_conditional_ref :
    mergeEffects conditionalEffects
      (EFFECTS_TOTAL.update (consistent := some CONSISTENT_IF_INACCESSIBLEMEMONLY)
        (inaccessiblememonly := some INACCESSIBLEMEM_OR_ARGMEMONLY)
        (nothrow := some false)) = conditionalEffects := by decide

private theorem merge_inconsistent_ref :
    mergeEffects inconsistentEffects
      (EFFECTS_TOTAL.update (consistent := some CONSISTENT_IF_INACCESSIBLEMEMONLY)
        (inaccessiblememonly := some INACCESSIBLEMEM_OR_ARGMEMONLY)
        (nothrow := some false)) = inconsistentEffects := by decide

private theorem merge_unknown_ref :
    mergeEffects EFFECTS_UNKNOWN
      (EFFECTS_TOTAL.update (consistent := some CONSISTENT_IF_INACCESSIBLEMEMONLY)
        (inaccessiblememonly := some INACCESSIBLEMEM_OR_ARGMEMONLY)
        (nothrow := some false)) = EFFECTS_UNKNOWN := by decide

private theorem exactKnown_none (base : ExecState) (e : EffectExpr) :
    ExactKnown base e none := by
  intro v impossible
  cases impossible

private theorem uniform_success (base : ExecState) (e : EffectExpr) (v : Obj)
    (uniform : UniformOutcome base e)
    (run : executeEffectExpr e base = (.ok v, base)) :
    ∀ s, LegalGlobalState base s → executeEffectExpr e s = (.ok v, s) := by
  intro s legal
  rw [executeEffectExpr_eq_result_state]
  rw [uniform s legal, run]

private theorem concrete_regular (m n free : Bool) :
    concreteResultEffectsPostFix (regularEffects m n) free =
      regularEffects (if free then true else m) true := by
  cases m <;> cases n <;> cases free <;> decide

private theorem leaf_invariant (base : ExecState) (free : C.Val → Bool) (v : Obj)
    (e : EffectExpr) (run : ∀ s, executeEffectExpr e s = (.ok v, s))
    (noAccess : ∀ s a, ¬ GlobalFieldAccess e s a)
    (metadata : ExpressionMetadataWF base e free) :
    ExactKnown base e (some v) ∧
      EffectInvariant base e (specialValueEffects (free (typeOf base.heap v))) := by
  constructor
  · intro result equal s legal
    cases equal
    exact run s
  · change EffectInvariant base e (regularEffects (free (typeOf base.heap v)) true)
    apply EffectInvariant.regular
    · intro s legal
      rw [run s, run base]
    · intro s a legal
      exact noAccess s a
    · intro query result executed
      have eq : result = v := by
        have := (run base).symm.trans executed
        cases this
        rfl
      subst result
      exact metadata e base base v (.self e) (legalGlobalState_refl base) (run base) query
    · intro truth s legal
      exact ⟨v, run s⟩

private def PostInvariant (base : ExecState) (free : C.Val → Bool) (e : EffectExpr) : Prop :=
  let result := inferEffectExpr specialValueEffects concreteResultEffectsPostFix free base e
  ExactKnown base e result.1 ∧ EffectInvariant base e result.2

private theorem helper_invariant (base : ExecState) (free : C.Val → Bool)
    (body : EffectExpr) (metadata : ExpressionMetadataWF base body free)
    (ih : PostInvariant base free body) : PostInvariant base free (.helper body) := by
  unfold PostInvariant at ih ⊢
  cases inferred : inferEffectExpr specialValueEffects concreteResultEffectsPostFix free base body with
  | mk known effects =>
    rw [inferred] at ih
    rcases ih with ⟨exactKnown, invariant⟩
    cases invariant with
    | regular memory nothrow uniform access taint success =>
      change inferEffectExpr specialValueEffects concreteResultEffectsPostFix free base body =
        (known, regularEffects memory nothrow) at inferred
      simp only [inferEffectExpr, inferred, adjust_regular, foldable_regular, ↓reduceIte]
      cases executed : executeEffectExpr body base with
      | mk outcome after =>
        have state : after = base := by
          simpa [executed] using executeEffectExpr_preserves_state body base
        subst after
        cases outcome with
        | ok value =>
          simp only [concrete_regular]
          have returns := uniform_success base body value uniform executed
          constructor
          · intro result equal s legal
            cases equal
            exact returns s legal
          · apply EffectInvariant.regular
            · exact uniform
            · exact helper_noAccess access
            · intro memoryClaim result run
              change executeEffectExpr body base = (.ok result, base) at run
              have eq : result = value := by
                have := executed.symm.trans run
                cases this
                rfl
              subst result
              cases query : constantMutationFree free base.heap value with
              | false =>
                have oldMemory : memory = true := by simpa [query] using memoryClaim
                exact taint oldMemory value executed
              | true =>
                apply constantMutationFree_noReach free base.heap value
                · exact metadata body base base value (.self body)
                    (legalGlobalState_refl base) executed
                · exact query
            · intro truth s legal
              exact ⟨value, returns s legal⟩
        | error err =>
          constructor
          · exact exactKnown_none base (.helper body)
          · exact EffectInvariant.regular (e := .helper body) memory nothrow uniform
              (helper_noAccess access) taint success
    | conditional =>
      simp only [inferEffectExpr, inferred]
      exact ⟨exactKnown, EffectInvariant.inconsistent⟩
    | inconsistent =>
      simp only [inferEffectExpr, inferred]
      exact ⟨exactKnown, EffectInvariant.inconsistent⟩
    | unknown =>
      simp only [inferEffectExpr, inferred]
      exact ⟨exactKnown, EffectInvariant.unknown⟩

private theorem field_immutable_known (base : ExecState) (body : EffectExpr)
    (ty : C.Val) (fields : List Obj) (selector : FieldSelector)
    (supported : SupportedFieldReceiver base (.imm ty fields) selector)
    (returns : ∀ s, LegalGlobalState base s →
      executeEffectExpr body s = (.ok (.imm ty fields), s)) :
    ExactKnown base (.field body selector)
      (match (runField (.imm ty fields) selector).run base with
       | (.ok value, _) => some value | (.error _, _) => none) := by
  cases run : (runField (.imm ty fields) selector).run base with
  | mk outcome after =>
    cases outcome with
    | error err => exact exactKnown_none base (.field body selector)
    | ok value =>
      intro result equal s legal
      cases equal
      rw [execute_field, returns s legal]
      exact immutable_runField_replay base s ty fields selector value after supported run

private theorem field_immutable_regular (base : ExecState) (free : C.Val → Bool)
    (body : EffectExpr) (ty : C.Val) (fields : List Obj) (selector : FieldSelector)
    (memory nothrow : Bool)
    (supported : SupportedFieldReceiver base (.imm ty fields) selector)
    (returns : ∀ s, LegalGlobalState base s →
      executeEffectExpr body s = (.ok (.imm ty fields), s))
    (access : SemanticInaccessiblememonly base body)
    (taint : memory = true → BaseNoReach base body) :
    EffectInvariant base (.field body selector)
      (mergeEffects (regularEffects memory nothrow)
        (selectedGetfieldEffects free base (.imm ty fields) selector)) := by
  rw [selected_immutable, merge_regular]
  simp only [Bool.and_true]
  apply EffectInvariant.regular
  · cases selector with
    | index index => exact immutableReceiver_field_uniform base body ty fields index returns
    | symbol name =>
      unfold SupportedFieldReceiver at supported
      split at supported <;> simp_all
  · exact immutableReceiver_field_noAccess base body ty fields selector access returns
  · intro claim value run
    rw [execute_field, returns base (legalGlobalState_refl base)] at run
    exact runField_noReach_result base base (.imm ty fields) value selector supported run
      (taint claim (.imm ty fields) (returns base (legalGlobalState_refl base)))
  · intro claim s legal
    have fieldClaim : constantFieldNothrow base (.imm ty fields) selector = true :=
      by cases nothrow <;> simp_all
    obtain ⟨value, run⟩ := constantFieldNothrow_sound base (.imm ty fields) selector
      supported fieldClaim
    refine ⟨value, ?_⟩
    rw [execute_field, returns s legal]
    exact immutable_runField_replay base s ty fields selector value base supported run

private theorem field_unknown_invariant (base : ExecState) (body : EffectExpr)
    (selector : FieldSelector) (effects : Effects)
    (invariant : EffectInvariant base body effects) :
    EffectInvariant base (.field body selector) (mergeEffects effects EFFECTS_UNKNOWN) := by
  cases invariant with
  | regular memory nothrow uniform access taint success =>
    change EffectInvariant base (.field body selector)
      (mergeEffects (regularEffects memory nothrow) EFFECTS_UNKNOWN)
    rw [merge_regular_unknown]
    exact EffectInvariant.unknown
  | conditional =>
    change EffectInvariant base (.field body selector) (mergeEffects conditionalEffects EFFECTS_UNKNOWN)
    rw [merge_conditional_unknown]
    exact EffectInvariant.unknown
  | inconsistent =>
    change EffectInvariant base (.field body selector) (mergeEffects inconsistentEffects EFFECTS_UNKNOWN)
    rw [merge_inconsistent_unknown]
    exact EffectInvariant.unknown
  | unknown =>
    rw [merge_unknown_unknown]
    exact EffectInvariant.unknown

private theorem field_immutable_invariant (base : ExecState) (free : C.Val → Bool)
    (body : EffectExpr) (ty : C.Val) (fields : List Obj) (selector : FieldSelector)
    (effects : Effects)
    (supported : SupportedFieldReceiver base (.imm ty fields) selector)
    (returns : ∀ s, LegalGlobalState base s →
      executeEffectExpr body s = (.ok (.imm ty fields), s))
    (invariant : EffectInvariant base body effects) :
    EffectInvariant base (.field body selector)
      (mergeEffects effects (selectedGetfieldEffects free base (.imm ty fields) selector)) := by
  cases invariant with
  | regular memory nothrow uniform access taint success =>
    exact field_immutable_regular base free body ty fields selector memory nothrow
      supported returns access taint
  | conditional =>
    change EffectInvariant base (.field body selector)
      (mergeEffects conditionalEffects (selectedGetfieldEffects free base (.imm ty fields) selector))
    rw [selected_immutable, merge_conditional_regular]
    exact EffectInvariant.conditional
  | inconsistent =>
    change EffectInvariant base (.field body selector)
      (mergeEffects inconsistentEffects (selectedGetfieldEffects free base (.imm ty fields) selector))
    rw [selected_immutable, merge_inconsistent_regular]
    exact EffectInvariant.inconsistent
  | unknown =>
    rw [selected_immutable, merge_unknown_regular]
    exact EffectInvariant.unknown

private theorem field_reference_invariant (base : ExecState) (free : C.Val → Bool)
    (body : EffectExpr) (address : Nat) (selector : FieldSelector) (effects : Effects)
    (supported : SupportedFieldReceiver base (.ref address) selector)
    (query : free (typeOf base.heap (.ref address)) = false)
    (returns : executeEffectExpr body base = (.ok (.ref address), base))
    (invariant : EffectInvariant base body effects) :
    EffectInvariant base (.field body selector)
      (mergeEffects effects (selectedGetfieldEffects free base (.ref address) selector)) := by
  rw [selected_ref free base address selector query]
  cases invariant with
  | regular memory nothrow uniform access taint success =>
    have memoryFalse : memory = false := by
      cases memory with
      | false => rfl
      | true =>
        exact False.elim ((taint rfl (.ref address) returns)
          (supportedReference_reachesMutable base address selector supported))
    subst memory
    change EffectInvariant base (.field body selector)
      (mergeEffects (regularEffects false nothrow)
        (EFFECTS_TOTAL.update (consistent := some CONSISTENT_IF_INACCESSIBLEMEMONLY)
          (inaccessiblememonly := some INACCESSIBLEMEM_OR_ARGMEMONLY) (nothrow := some false)))
    rw [merge_regular_ref]
    exact EffectInvariant.conditional
  | conditional =>
    change EffectInvariant base (.field body selector)
      (mergeEffects conditionalEffects
        (EFFECTS_TOTAL.update (consistent := some CONSISTENT_IF_INACCESSIBLEMEMONLY)
          (inaccessiblememonly := some INACCESSIBLEMEM_OR_ARGMEMONLY) (nothrow := some false)))
    rw [merge_conditional_ref]
    exact EffectInvariant.conditional
  | inconsistent =>
    change EffectInvariant base (.field body selector)
      (mergeEffects inconsistentEffects
        (EFFECTS_TOTAL.update (consistent := some CONSISTENT_IF_INACCESSIBLEMEMONLY)
          (inaccessiblememonly := some INACCESSIBLEMEM_OR_ARGMEMONLY) (nothrow := some false)))
    rw [merge_inconsistent_ref]
    exact EffectInvariant.inconsistent
  | unknown =>
    rw [merge_unknown_ref]
    exact EffectInvariant.unknown

private theorem field_invariant (base : ExecState) (free : C.Val → Bool)
    (body : EffectExpr) (selector : FieldSelector)
    (metadata : ExpressionMetadataWF base body free)
    (supported : SupportedEffectExpr base (.field body selector))
    (ih : PostInvariant base free body) : PostInvariant base free (.field body selector) := by
  unfold PostInvariant at ih ⊢
  cases inferred : inferEffectExpr specialValueEffects concreteResultEffectsPostFix free base body with
  | mk known effects =>
    rw [inferred] at ih
    rcases ih with ⟨exactKnown, invariant⟩
    cases known with
    | none =>
      simp only [inferEffectExpr, inferred]
      exact ⟨exactKnown_none base (.field body selector),
        field_unknown_invariant base body selector effects invariant⟩
    | some value =>
      have returns := exactKnown value rfl
      have atBase := returns base (legalGlobalState_refl base)
      have supportedValue := supported.2 base base value (legalGlobalState_refl base) atBase
      cases value with
      | type ty => cases supportedValue
      | bits ty bits => cases supportedValue
      | fn name => cases supportedValue
      | imm ty fields =>
        simp only [inferEffectExpr, inferred]
        exact ⟨field_immutable_known base body ty fields selector supportedValue returns,
          field_immutable_invariant base free body ty fields selector effects
            supportedValue returns invariant⟩
      | ref address =>
        have query := supportedReference_query_false free base address selector supportedValue
          (metadata body base base (.ref address) (.self body) (legalGlobalState_refl base) atBase)
        simp only [inferEffectExpr, inferred]
        exact ⟨exactKnown_none base (.field body selector),
          field_reference_invariant base free body address selector effects supportedValue
            query atBase invariant⟩

private theorem postInvariant (base : ExecState) (free : C.Val → Bool)
    (e : EffectExpr) : ExpressionMetadataWF base e free → SupportedEffectExpr base e →
      PostInvariant base free e := by
  induction e with
  | constant value =>
    intro metadata supported
    exact leaf_invariant base free value (.constant value) (execute_constant value)
      (by intro s a access; cases access) metadata
  | quoted value =>
    intro metadata supported
    exact leaf_invariant base free value (.quoted value) (execute_quoted value)
      (by intro s a access; cases access) metadata
  | helper body ih =>
    intro metadata supported
    have bodyMetadata := expressionMetadata_subexpression metadata
      (EffectSubexpression.helper (EffectSubexpression.self body))
    exact helper_invariant base free body bodyMetadata (ih bodyMetadata supported)
  | field body selector ih =>
    intro metadata supported
    have bodyMetadata := expressionMetadata_subexpression metadata
      (EffectSubexpression.field (EffectSubexpression.self body))
    exact field_invariant base free body selector bodyMetadata supported
      (ih bodyMetadata supported.1)

private theorem invariant_foldable_uniform (base : ExecState) (e : EffectExpr)
    (effects : Effects) (invariant : EffectInvariant base e effects)
    (claim : isFoldable (adjustClosedEffects effects) true = true) :
    UniformOutcome base e := by
  cases invariant with
  | regular memory nothrow uniform access taint success => exact uniform
  | conditional =>
    change isFoldable (adjustClosedEffects conditionalEffects) true = true at claim
    rw [adjust_conditional, foldable_inconsistent] at claim
    cases claim
  | inconsistent =>
    change isFoldable (adjustClosedEffects inconsistentEffects) true = true at claim
    rw [adjust_inconsistent, foldable_inconsistent] at claim
    cases claim
  | unknown =>
    rw [adjust_unknown, foldable_unknown] at claim
    cases claim

/-- Every foldable post-fix expression has the same complete runtime outcome,
including errors, in every permitted global state. This is stronger than
successful-return consistency and does not assume a successful compilation. -/
private theorem postFix_foldable_uniform (base : ExecState) (e : EffectExpr)
    (free : C.Val → Bool) (metadata : ExpressionMetadataWF base e free)
    (supported : SupportedEffectExpr base e)
    (foldable : isFoldable
      (inferredClosedEffects specialValueEffects concreteResultEffectsPostFix free base e)
      true = true) :
    ∀ runtime, LegalGlobalState base runtime →
      (executeEffectExpr e runtime).1 = (executeEffectExpr e base).1 := by
  exact invariant_foldable_uniform base e _
    (postInvariant base free e metadata supported).2 foldable

/-- A `Const` produced by the post-fix inference denotes the exact value returned
in every legal runtime state, including when it contains aliases to mutable data. -/
private theorem postFix_known_exact (base : ExecState) (e : EffectExpr)
    (free : C.Val → Bool) (metadata : ExpressionMetadataWF base e free)
    (supported : SupportedEffectExpr base e) (value : Obj)
    (known : (inferEffectExpr specialValueEffects concreteResultEffectsPostFix free base e).1 =
      some value) :
    ∀ runtime, LegalGlobalState base runtime →
      executeEffectExpr e runtime = (.ok value, runtime) := by
  exact (postInvariant base free e metadata supported).1 value known

private theorem uniform_consistent (base : ExecState) (e : EffectExpr)
    (uniform : UniformOutcome base e) : SemanticConsistent base e := by
  intro first second firstAfter secondAfter firstValue secondValue firstLegal secondLegal
    firstRun secondRun
  have equal := (uniform first firstLegal).trans (uniform second secondLegal).symm
  rw [firstRun, secondRun] at equal
  have values : firstValue = secondValue := Except.ok.inj equal
  subst secondValue
  exact obj_beq_self firstValue

private theorem successful_nothrow (base : ExecState) (e : EffectExpr)
    (success : AlwaysSucceeds base e) : SemanticNothrow base e := by
  intro s after ty msg legal throws
  obtain ⟨value, run⟩ := success s legal
  rw [run] at throws
  cases throws

private def EffectsSoundAt (base : ExecState) (e : EffectExpr) (effects : Effects) : Prop :=
  (isConsistent effects = true → SemanticConsistent base e) ∧
  (isEffectFree effects = true → SemanticEffectFree base e) ∧
  (isInaccessiblememonly effects = true → SemanticInaccessiblememonly base e) ∧
  (isNothrow effects = true → SemanticNothrow base e)

private theorem invariant_sound (base : ExecState) (e : EffectExpr) (effects : Effects)
    (invariant : EffectInvariant base e effects) :
    EffectsSoundAt base e (adjustClosedEffects effects) := by
  cases invariant with
  | regular memory nothrow uniform access taint success =>
    change EffectsSoundAt base e (adjustClosedEffects (regularEffects memory nothrow))
    rw [adjust_regular]
    refine ⟨fun _ => uniform_consistent base e uniform,
      fun _ => allExpressions_effectFree base e, fun _ => access, ?_⟩
    intro claim
    change nothrow = true at claim
    exact successful_nothrow base e (success claim)
  | conditional =>
    change EffectsSoundAt base e (adjustClosedEffects conditionalEffects)
    rw [adjust_conditional]
    refine ⟨?_, fun _ => allExpressions_effectFree base e, ?_, ?_⟩
    all_goals intro claim; change false = true at claim; cases claim
  | inconsistent =>
    change EffectsSoundAt base e (adjustClosedEffects inconsistentEffects)
    rw [adjust_inconsistent]
    refine ⟨?_, fun _ => allExpressions_effectFree base e, ?_, ?_⟩
    all_goals intro claim; change false = true at claim; cases claim
  | unknown =>
    rw [adjust_unknown]
    refine ⟨?_, fun _ => allExpressions_effectFree base e, ?_, ?_⟩
    all_goals intro claim; change false = true at claim; cases claim

/-- The exact registered post-fix soundness target. The induction simultaneously
tracks exact constants, complete outcomes, global field access, and mutable
reachability of successful base results; no semantic conclusion is a premise. -/
private theorem postFix_effects_full : expressionEffectsSoundPostFix := by
  intro base e free metadata supported
  exact invariant_sound base e _ (postInvariant base free e metadata supported).2

private theorem postFix_foldable_full : expressionFoldableSoundPostFix := by
  intro base e free metadata supported foldable compileAfter value compiled runtime legal
  refine ⟨runtime, value, ?_, obj_beq_self value⟩
  have uniform := postFix_foldable_uniform base e free metadata supported foldable runtime legal
  rw [executeEffectExpr_eq_result_state, uniform, compiled]

end SectionFirstConcreteProof

namespace SectionFirstConcreteBounds

private def intBound (n : Int) : Prop := n.natAbs ≤ 2 ^ 31
private def natBound (n : Nat) : Prop := n ≤ 2 ^ 31
private instance (n : Int) : Decidable (intBound n) :=
  inferInstanceAs (Decidable (n.natAbs ≤ 2 ^ 31))
private instance (n : Nat) : Decidable (natBound n) :=
  inferInstanceAs (Decidable (n ≤ 2 ^ 31))

/-- Raw IEEE storage, equivalent to the supplied format-specific exponent rule. -/
private def ieeeBound (raw : Int) (fractionBits exponentBits bias : Nat) : Prop :=
  let field := ((raw / (2 ^ fractionBits : Int)) % (2 ^ exponentBits : Int)).toNat
  field = 2 ^ exponentBits - 1 ∨
  raw % (2 ^ (fractionBits + exponentBits) : Int) = 0 ∨
  2 * ((field : Int) - bias).natAbs + 2 ≤ bias

private def scalarBound (ty : JuliaLean.C.Val) (raw : Int) : Prop :=
  if ty == (.datatype "Core.Float16" [] : JuliaLean.C.Val) then ieeeBound raw 10 5 15
  else if ty == (.datatype "Core.Float32" [] : JuliaLean.C.Val) then ieeeBound raw 23 8 127
  else if ty == (.datatype "Core.Float64" [] : JuliaLean.C.Val) then ieeeBound raw 52 11 1023
  else intBound raw

mutual
private def cvalBound : JuliaLean.C.Val → Prop
  | .datatype _ parameters => natBound parameters.length ∧ cvalsBound parameters
  | .union a b | .intersect a b | .typeapp a b => cvalBound a ∧ cvalBound b
  | .typeeq a | .typeegal a => cvalBound a
  | .unionall n _ lower upper body =>
      natBound n ∧ cvalBound lower ∧ cvalBound upper ∧ cvalBound body
  | .typevar n _ lower upper => natBound n ∧ cvalBound lower ∧ cvalBound upper
  | .vararg element count => cvalOptBound element ∧ cvalOptBound count
  | .long n => intBound n
  | .bits ty raw => cvalBound ty ∧ scalarBound ty raw
  | .imm ty fields => cvalBound ty ∧ natBound fields.length ∧ cvalsBound fields
  | .mutableRef ty address => cvalBound ty ∧ natBound address.toNat
  | .bottom | .symbol _ | .module _ => True
termination_by value => sizeOf value
private def cvalsBound : List JuliaLean.C.Val → Prop
  | [] => True
  | value :: tail => cvalBound value ∧ cvalsBound tail
termination_by values => sizeOf values
private def cvalOptBound : Option JuliaLean.C.Val → Prop
  | none => True
  | some value => cvalBound value
termination_by value => sizeOf value
end

mutual
private def objectBound : Obj → Prop
  | .type ty => cvalBound ty
  | .bits ty raw => cvalBound ty ∧ scalarBound ty raw
  | .fn _ => True
  | .imm ty fields => cvalBound ty ∧ natBound fields.length ∧ objectsBound fields
  | .ref address => natBound address
termination_by value => sizeOf value
private def objectsBound : List Obj → Prop
  | [] => True
  | value :: tail => objectBound value ∧ objectsBound tail
termination_by values => sizeOf values
end

private def cellBound : HeapCell → Prop
  | .mut ty fields | .mem ty fields =>
      cvalBound ty ∧ natBound fields.size ∧ objectsBound fields.toList
private def heapBound (heap : Heap) : Prop :=
  natBound heap.cells.size ∧
  (∀ cell ∈ heap.cells.toList, cellBound cell) ∧
  natBound heap.fnTypes.size ∧
  ∀ name ty, heap.fnTypes.get? name = some ty → cvalBound ty
private def typesBound (types : JuliaLean.C.Types) : Prop :=
  natBound types.names.length ∧ natBound types.layouts.length ∧
  (∀ name ∈ types.names, cvalBound name.wrapper ∧ cvalOptBound name.super) ∧
  ∀ layout ∈ types.layouts, cvalBound layout.dt
/-- Include numerical data in dispatch caches even though field execution does
not inspect them. Types are inferred from the existing state projections.
The structural size supplies more descent steps than any branch of the map. -/
private def cacheBounds (state : ExecState) : Prop :=
  natBound state.builtTables.size ∧
  (∀ name table, state.builtTables.get? name = some table →
    let rec treeBound (fuel : Nat) (tree : _ := table.defs) : Prop :=
      match fuel, tree with
      | 0, _ => True
      | fuel + 1, .entries entries =>
          natBound entries.length ∧ ∀ entry ∈ entries,
            cvalBound entry.sig ∧ cvalOptBound entry.simplesig ∧
            natBound entry.guardsigs.length ∧ cvalsBound entry.guardsigs ∧
            natBound entry.minWorld ∧ natBound entry.maxWorld ∧ natBound entry.func
      | fuel + 1, .memory pairs =>
          natBound pairs.length ∧ ∀ pair ∈ pairs,
            (match pair.1 with | .typename _ => True | .val value => cvalBound value) ∧
            treeBound fuel pair.2
      | fuel + 1, .level arg1 targ name1 tname linear rest =>
          natBound arg1.length ∧
          (∀ pair ∈ arg1,
            (match pair.1 with | .typename _ => True | .val value => cvalBound value) ∧
            treeBound fuel pair.2) ∧
          natBound targ.length ∧
          (∀ pair ∈ targ,
            (match pair.1 with | .typename _ => True | .val value => cvalBound value) ∧
            treeBound fuel pair.2) ∧
          natBound name1.length ∧
          (∀ pair ∈ name1,
            (match pair.1 with | .typename _ => True | .val value => cvalBound value) ∧
            treeBound fuel pair.2) ∧
          natBound tname.length ∧
          (∀ pair ∈ tname,
            (match pair.1 with | .typename _ => True | .val value => cvalBound value) ∧
            treeBound fuel pair.2) ∧
          natBound linear.length ∧
          (∀ entry ∈ linear,
            cvalBound entry.sig ∧ cvalOptBound entry.simplesig ∧
            natBound entry.guardsigs.length ∧ cvalsBound entry.guardsigs ∧
            natBound entry.minWorld ∧ natBound entry.maxWorld ∧ natBound entry.func) ∧
          treeBound fuel rest
    treeBound (sizeOf table.defs) table.defs ∧
    natBound table.methods.size ∧
    (∀ method ∈ table.methods.toList,
      natBound method.uid ∧ intBound method.ret ∧ cvalBound method.sig ∧
      natBound method.primaryWorld ∧ natBound method.deletedWorld ∧
      natBound method.dispatchStatus ∧ natBound method.interferences.length ∧
      ∀ id ∈ method.interferences, natBound id) ∧
    natBound table.worldCounter) ∧
  natBound state.lookupCache.size ∧
  (∀ name result, state.lookupCache.get? name = some result →
    match result with | .method label => intBound label | .nomethod | .ambiguous => True) ∧
  natBound state.selectedBodies.size ∧ natBound state.usedBodyKeys.size
private def stateBound (state : ExecState) : Prop :=
  heapBound state.heap ∧ typesBound state.types ∧
  natBound state.fieldNames.size ∧
  (∀ name fields, state.fieldNames.get? name = some fields → natBound fields.length) ∧
  natBound state.typeFlags.length ∧
  (∀ item ∈ state.typeFlags, cvalBound item.1 ∧ natBound item.2) ∧
  objectBound state.selfObj ∧ natBound state.nextId ∧ cacheBounds state
private def selectorBound : FieldSelector → Prop
  | .index i => intBound i
  | .symbol _ => True
private def expressionBound : EffectExpr → Prop
  | .constant value | .quoted value => objectBound value
  | .helper body => expressionBound body
  | .field receiver selector => expressionBound receiver ∧ selectorBound selector
private def effectsBound (effects : Effects) : Prop :=
  natBound effects.consistent.toNat ∧ natBound effects.effect_free.toNat ∧
  natBound effects.reset_safe.toNat ∧ natBound effects.inaccessiblememonly.toNat ∧
  natBound effects.noub.toNat ∧ natBound effects.nonoverlayed.toNat

private instance (effects : Effects) : Decidable (effectsBound effects) := by
  unfold effectsBound
  infer_instance

private def consistentBound (base : ExecState) (e : EffectExpr) : Prop :=
  ∀ s₁ s₂ s₁' s₂' v₁ v₂,
    stateBound s₁ → stateBound s₂ →
    LegalGlobalState base s₁ → LegalGlobalState base s₂ →
    executeEffectExpr e s₁ = (.ok v₁, s₁') →
    executeEffectExpr e s₂ = (.ok v₂, s₂') → (v₁ == v₂) = true
private def effectFreeBound (base : ExecState) (e : EffectExpr) : Prop :=
  ∀ s, stateBound s → LegalGlobalState base s →
    (executeEffectExpr e s).2.heap = s.heap
private def inaccessibleBound (base : ExecState) (e : EffectExpr) : Prop :=
  ∀ s a, stateBound s → natBound a → LegalGlobalState base s →
    ¬ GlobalFieldAccess e s a
private def nothrowBound (base : ExecState) (e : EffectExpr) : Prop :=
  ∀ s s' ty msg, stateBound s → LegalGlobalState base s →
    executeEffectExpr e s ≠ (.error (.exc ty msg), s')

private def effectsSoundBound (quote : Bool → Effects)
    (concrete : Effects → Bool → Effects) : Prop :=
  ∀ base e free, stateBound base → expressionBound e →
    ExpressionMetadataWF base e free → SupportedEffectExpr base e →
    let effects := inferredClosedEffects quote concrete free base e
    (isConsistent effects = true → consistentBound base e) ∧
    (isEffectFree effects = true → effectFreeBound base e) ∧
    (isInaccessiblememonly effects = true → inaccessibleBound base e) ∧
    (isNothrow effects = true → nothrowBound base e)
private def foldableSoundBound (quote : Bool → Effects)
    (concrete : Effects → Bool → Effects) : Prop :=
  ∀ base e free, stateBound base → expressionBound e →
    ExpressionMetadataWF base e free → SupportedEffectExpr base e →
    isFoldable (inferredClosedEffects quote concrete free base e) true = true →
    ∀ compileAfter value, executeEffectExpr e base = (.ok value, compileAfter) →
      ∀ runtime, stateBound runtime → LegalGlobalState base runtime →
        ∃ runtimeAfter runtimeValue,
          executeEffectExpr e runtime = (.ok runtimeValue, runtimeAfter) ∧
          (value == runtimeValue) = true

private theorem effectsSoundBound_weaken (quote : Bool → Effects)
    (concrete : Effects → Bool → Effects) :
    ExpressionEffectsSound quote concrete → effectsSoundBound quote concrete := by
  intro h base e free _ _ metadata supported
  apply And.intro
  · intro consistent s₁ s₂ s₁' s₂' v₁ v₂ _ _ legal₁ legal₂ run₁ run₂
    apply (h base e free metadata supported).1 consistent
      s₁ s₂ s₁' s₂' v₁ v₂ legal₁ legal₂ run₁ run₂
  · apply And.intro
    · intro effectfree s _ legal
      apply (h base e free metadata supported).2.1 effectfree s legal
    · apply And.intro
      · intro inaccessible s a _ _ legal
        apply (h base e free metadata supported).2.2.1 inaccessible s a legal
      · intro nothrow s s' ty msg _ legal
        apply (h base e free metadata supported).2.2.2 nothrow s s' ty msg legal

private theorem foldableSoundBound_weaken (quote : Bool → Effects)
    (concrete : Effects → Bool → Effects) :
    ExpressionFoldableSound quote concrete → foldableSoundBound quote concrete := by
  intro h base e free _ _ metadata supported foldable after value run runtime _ legal
  apply h base e free metadata supported foldable after value run runtime legal

private theorem intObject_bound (n : Int) (hn : intBound n) :
    objectBound (JuliaLean.mkInt n) := by
  change objectBound (.bits JuliaLean.int64Type n)
  simp only [objectBound]
  refine ⟨?_, ?_⟩
  · simp [JuliaLean.int64Type, JuliaLean.C.longType, cvalBound, cvalsBound, natBound]
  · exact hn

private theorem globalHeap_bound (n : Int) (hn : intBound n) :
    heapBound (mutableGlobalState n false).heap := by
  refine ⟨(show natBound 1 by decide), ?_, (show natBound 0 by decide), ?_⟩
  · intro cell member
    change cell ∈ [.mut (.datatype "Base.RefValue" [JuliaLean.int64Type])
      #[JuliaLean.mkInt n]] at member
    simp only [List.mem_singleton] at member
    subst cell
    simp only [cellBound, JuliaLean.int64Type, JuliaLean.C.longType, cvalBound,
      cvalsBound, objectsBound]
    change (natBound 1 ∧ (natBound 0 ∧ True) ∧ True) ∧
      natBound 1 ∧ objectBound (JuliaLean.mkInt n) ∧ True
    exact ⟨⟨by decide, ⟨by decide, True.intro⟩, True.intro⟩,
      by decide, intObject_bound n hn, True.intro⟩
  · intro name ty present
    change ({} : Std.HashMap String JuliaLean.C.Val).get? name = some ty at present
    simp at present

private theorem globalState_bound (n : Int) (hn : intBound n) :
    stateBound (mutableGlobalState n false) := by
  refine ⟨globalHeap_bound n hn, ?_, (show natBound 0 by decide), ?_,
    (show natBound 0 by decide), ?_, ?_, (show natBound 2000000000 by decide), ?_⟩
  · change typesBound ⟨[], []⟩
    simp [typesBound, natBound]
  · intro name fields present
    change ({} : Std.HashMap String (List String)).get? name = some fields at present
    simp at present
  · intro item member
    change item ∈ ([] : List (JuliaLean.C.Val × Nat)) at member
    cases member
  · change objectBound JuliaLean.nothingObj
    simp only [JuliaLean.nothingObj, JuliaLean.nothingType, objectBound, cvalBound,
      cvalsBound, objectsBound]
    change (natBound 0 ∧ True) ∧ natBound 0 ∧ True
    exact ⟨⟨by decide, True.intro⟩, by decide, True.intro⟩
  · have emptyBound : natBound 0 := by decide
    refine ⟨emptyBound, ?_, emptyBound, ?_, emptyBound, emptyBound⟩
    · intro name table present
      change ({} : Std.HashMap String _).get? name = some table at present
      simp at present
    · intro name result present
      change ({} : Std.HashMap String _).get? name = some result at present
      simp at present

private theorem globalRead_bound : expressionBound (mutableGlobalRead true) := by
  simp [expressionBound, selectorBound, mutableGlobalRead, objectBound,
    intBound, natBound] <;> decide

end SectionFirstConcreteBounds

open SectionFirstConcreteBounds

/-- The original source-bit contract, with every numerical input restricted. -/
def ConcreteResultTaintSoundCurrentReasonable : Prop :=
  ∀ (incoming : Effects) (H : Heap) (v : Obj) (free : JuliaLean.C.Val → Bool),
    effectsBound incoming → heapBound H → objectBound v →
    MutationQuerySound free → ReachesMutable H v →
    isInaccessiblememonly incoming = false →
    isInaccessiblememonly (concreteResultEffects incoming
      (free (JuliaLean.typeOf H v))) = false

theorem ConcreteResultTaintSoundCurrentReasonable_weaken :
    ConcreteResultTaintSoundCurrent → ConcreteResultTaintSoundCurrentReasonable := by
  intro h incoming H v free _ _ _ sound reaches taint
  apply h incoming H v free sound reaches taint

theorem ConcreteResultTaintSoundCurrentReasonable_refuted :
    ¬ ConcreteResultTaintSoundCurrentReasonable := by
  intro h
  let refType := JuliaLean.C.Val.datatype "Base.RefValue" [JuliaLean.int64Type]
  let H : Heap := { cells := #[.mut refType #[JuliaLean.mkInt 0]] }
  have reaches : ReachesMutable H (.ref 0) :=
    .reference 0 (.mut refType #[JuliaLean.mkInt 0]) rfl (by decide)
  have hheap : heapBound H := (globalState_bound 0 (by decide)).1
  have bad := h (EFFECTS_TOTAL.update (inaccessiblememonly := some ALWAYS_FALSE))
    H (.ref 0) (fun _ => false)
    (by decide) hheap (by simpa only [objectBound] using (show natBound 0 by decide))
    conservativeMutationQuery reaches (by rfl)
  change true = false at bad
  cases bad

def expressionEffectsSoundCurrentReasonable : Prop :=
  effectsSoundBound specialValueEffects concreteResultEffects

theorem expressionEffectsSoundCurrentReasonable_weaken :
    expressionEffectsSoundCurrent → expressionEffectsSoundCurrentReasonable := by
  intro h
  apply effectsSoundBound_weaken specialValueEffects concreteResultEffects h

theorem expressionEffectsSoundCurrentReasonable_refuted :
    ¬ expressionEffectsSoundCurrentReasonable := by
  intro h
  have b₀ := globalState_bound 0 (by decide)
  have b₁ := globalState_bound 1 (by decide)
  have claim := (h (mutableGlobalState 0 false) (mutableGlobalRead true)
    (fun _ => false) b₀ globalRead_bound
    (conservativeExpressionMetadata _ _) (mutableGlobalRead_supported true false)).1 (by rfl)
  have bad := claim (mutableGlobalState 0 false) (mutableGlobalState 1 false)
    (mutableGlobalState 0 false) (mutableGlobalState 1 false)
    (JuliaLean.mkInt 0) (JuliaLean.mkInt 1) b₀ b₁
    (mutableGlobalState_legal 0 0 false) (mutableGlobalState_legal 0 1 false)
    (mutableGlobalRead_exec true 0 false) (mutableGlobalRead_exec true 1 false)
  change false = true at bad
  cases bad

def expressionFoldableSoundCurrentReasonable : Prop :=
  foldableSoundBound specialValueEffects concreteResultEffects

theorem expressionFoldableSoundCurrentReasonable_weaken :
    expressionFoldableSoundCurrent → expressionFoldableSoundCurrentReasonable := by
  intro h
  apply foldableSoundBound_weaken specialValueEffects concreteResultEffects h

theorem expressionFoldableSoundCurrentReasonable_refuted :
    ¬ expressionFoldableSoundCurrentReasonable := by
  intro h
  obtain ⟨after, value, returned, equal⟩ :=
    h (mutableGlobalState 0 false) (mutableGlobalRead true) (fun _ => false)
      (globalState_bound 0 (by decide)) globalRead_bound
      (conservativeExpressionMetadata _ _) (mutableGlobalRead_supported true false) (by rfl)
      (mutableGlobalState 0 false) (JuliaLean.mkInt 0) (mutableGlobalRead_exec true 0 false)
      (mutableGlobalState 1 false) (globalState_bound 1 (by decide))
      (mutableGlobalState_legal 0 1 false)
  rw [mutableGlobalRead_exec true 1 false] at returned
  cases returned
  change false = true at equal
  cases equal

def expressionEffectsSoundPostFixReasonable : Prop :=
  effectsSoundBound specialValueEffects concreteResultEffectsPostFix

theorem expressionEffectsSoundPostFixReasonable_weaken :
    expressionEffectsSoundPostFix → expressionEffectsSoundPostFixReasonable := by
  intro h
  apply effectsSoundBound_weaken specialValueEffects concreteResultEffectsPostFix h

def expressionFoldableSoundPostFixReasonable : Prop :=
  foldableSoundBound specialValueEffects concreteResultEffectsPostFix

theorem expressionFoldableSoundPostFixReasonable_weaken :
    expressionFoldableSoundPostFix → expressionFoldableSoundPostFixReasonable := by
  intro h
  apply foldableSoundBound_weaken specialValueEffects concreteResultEffectsPostFix h


theorem expressionEffectsSoundPostFixReasonable_proven :
    expressionEffectsSoundPostFixReasonable := by
  apply expressionEffectsSoundPostFixReasonable_weaken
  apply SectionFirstConcreteProof.postFix_effects_full

theorem expressionFoldableSoundPostFixReasonable_proven :
    expressionFoldableSoundPostFixReasonable := by
  apply expressionFoldableSoundPostFixReasonable_weaken
  apply SectionFirstConcreteProof.postFix_foldable_full

theorem expressionEffectsSoundPostFix_proven : expressionEffectsSoundPostFix :=
  SectionFirstConcreteProof.postFix_effects_full

theorem expressionFoldableSoundPostFix_proven : expressionFoldableSoundPostFix :=
  SectionFirstConcreteProof.postFix_foldable_full

def effectEntries : List JuliaLean.Registry.Entry :=
  [ { id := "compiler-special-value-mutable-taint"
      juliaFile := "Compiler/src/abstractinterpretation.jl"
      juliaFns := ["abstract_eval_special_value"]
      statement := "Constant values exposing mutable heap memory taint inaccessiblememonly."
      source := "invariant; Compiler/src/abstractinterpretation.jl:3353-3358; Compiler/src/typeutils.jl mutation-free query contract"
      status := .proven, prop := ``SpecialValueTaintSoundCurrent
      thm := some ``specialValueTaintSoundCurrent
      notes := "RESTATING: source-bit smoke check, not a semantic effect proof." }
  , { id := "compiler-concrete-result-mutable-taint"
      juliaFile := "Compiler/src/abstractinterpretation.jl"
      juliaFns := ["_concrete_eval_call"]
      statement := "Successful concrete evaluation retains incoming global-memory taint for mutable results."
      source := "effect-analysis invariant; Compiler/src/abstractinterpretation.jl:1138-1161"
      status := .refuted, refutationEvidence := .modelCounterexample
      prop := ``ConcreteResultTaintSoundCurrent
      thm := some ``concreteResultTaintSoundCurrent_refuted
      rprop := some ``ConcreteResultTaintSoundCurrentReasonable
      rweaken := some ``ConcreteResultTaintSoundCurrentReasonable_weaken
      rstatus := .refuted
      rthm := some ``ConcreteResultTaintSoundCurrentReasonable_refuted
      issue := "JuliaLang/julia#64412; PR64574"
      notes := "RESTATING: source-bit smoke check. Pinned f755f49 precedes fix5eacc98; semantic refutations are registered separately." }
  , { id := "compiler-concrete-eligibility-consistency"
      juliaFile := "Compiler/src/abstractinterpretation.jl"
      juliaFns := ["_concrete_eval_eligible"]
      statement := "Every enabled concrete or semi-concrete evaluation requires a consistent effect claim."
      source := "Compiler/src/abstractinterpretation.jl:1060-1104; Compiler/src/effects.jl:339-344"
      status := .proven, prop := ``EligibilityRequiresConsistency
      thm := some ``eligibilityRequiresConsistency
      notes := "RESTATING: source eligibility gate smoke check; does not justify the inferred effect claims." }
  , { id := "compiler-expression-effects-runtime"
      juliaFile := "Compiler/src/abstractinterpretation.jl"
      juliaFns := ["abstract_eval_special_value", "_concrete_eval_call", "getfield_effects", "adjust_effects"]
      statement := "Every claimed consistency, absence of writes, absence of global memory access and absence of Julia exceptions holds for actual shared-runtime execution of every supported expression in every legal global state."
      source := "Compiler/src/effects.jl:44-131; abstractinterpretation.jl:1138-1160,3353-3358; tfuncs.jl:2935-2992; typeinfer.jl:668-715"
      status := .refuted, refutationEvidence := .modelCounterexample
      prop := ``expressionEffectsSoundCurrent
      thm := some ``expressionEffectsSoundCurrent_refuted
      rprop := some ``expressionEffectsSoundCurrentReasonable
      rweaken := some ``expressionEffectsSoundCurrentReasonable_weaken
      rstatus := .refuted
      rthm := some ``expressionEffectsSoundCurrentReasonable_refuted
      issue := "JuliaLang/julia#64412; PR64574"
      notes := "Actual getfieldIdx execution returns 0 at compilation and 1 after global heap mutation. Pinned f755f49 is pre-fix." }
  , { id := "compiler-concrete-eligibility-global-state"
      juliaFile := "Compiler/src/abstractinterpretation.jl"
      juliaFns := ["_concrete_eval_eligible", "_concrete_eval_call", "getfield_effects", "adjust_effects"]
      statement := "A successful compile-time result of every expression inferred foldable is reusable in every legal runtime global state."
      source := "Compiler/src/effects.jl:44-131,339-344; Compiler/src/abstractinterpretation.jl:1060-1104"
      status := .refuted, refutationEvidence := .modelCounterexample
      prop := ``expressionFoldableSoundCurrent
      thm := some ``expressionFoldableSoundCurrent_refuted
      rprop := some ``expressionFoldableSoundCurrentReasonable
      rweaken := some ``expressionFoldableSoundCurrentReasonable_weaken
      rstatus := .refuted
      rthm := some ``expressionFoldableSoundCurrentReasonable_refuted
      issue := "JuliaLang/julia#64412; PR64574"
      notes := "No assumed runtime-consistency premise. Same full-domain property is refuted on pre-52531 and pinned pre-64412 source projections." }
  , { id := "compiler-expression-effects-runtime-post-64412"
      juliaFile := "Compiler/src/abstractinterpretation.jl"
      juliaFns := ["abstract_eval_special_value", "_concrete_eval_call", "getfield_effects", "adjust_effects"]
      statement := "After fix5eacc98 all four inferred effect claims hold for every supported expression and legal global state under actual shared-runtime execution."
      source := "5eacc98edce18485e49c5243092e337e4cae5ae8:Compiler/src/abstractinterpretation.jl:1158-1166; Compiler/src/effects.jl:44-131"
      status := .proven
      prop := ``expressionEffectsSoundPostFix
      thm := some ``expressionEffectsSoundPostFix_proven
      rprop := some ``expressionEffectsSoundPostFixReasonable
      rweaken := some ``expressionEffectsSoundPostFixReasonable_weaken
      rstatus := .proven
      rthm := some ``expressionEffectsSoundPostFixReasonable_proven
      notes := "The proof assumes sound datatype mutation metadata and covers all four effect claims in the modeled expression fragment." }
  , { id := "compiler-foldable-global-state-post-64412"
      juliaFile := "Compiler/src/abstractinterpretation.jl"
      juliaFns := ["_concrete_eval_call", "getfield_effects", "adjust_effects"]
      statement := "After fix5eacc98 every successful compile-time foldable result is reusable across every legal global state."
      source := "5eacc98edce18485e49c5243092e337e4cae5ae8:Compiler/src/abstractinterpretation.jl:1158-1166; Compiler/src/effects.jl:339-344"
      status := .proven
      prop := ``expressionFoldableSoundPostFix
      thm := some ``expressionFoldableSoundPostFix_proven
      rprop := some ``expressionFoldableSoundPostFixReasonable
      rweaken := some ``expressionFoldableSoundPostFixReasonable_weaken
      rstatus := .proven
      rthm := some ``expressionFoldableSoundPostFixReasonable_proven }
  ]

end JuliaLean.CompilerChecks
