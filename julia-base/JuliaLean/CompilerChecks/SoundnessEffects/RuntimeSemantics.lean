import JuliaLean.CompilerChecks.ConcreteEval

/-!
Runtime properties of the supplied closed-expression grammar.  These proofs
execute the shared runtime in `JuliaLean/src/dispatch.lean:346-379`; they do not
replace it with an evaluator defined from the compiler's effect bits.

The source promises are `Compiler/src/effects.jl:44-131` and the selected
`getfield_effects` branch at `Compiler/src/tfuncs.jl:2935-2992`.
-/
namespace JuliaLean.CompilerChecks.SoundnessEffects

open JuliaLean JuliaLean.CompilerChecks

theorem legalGlobalState_refl (s : ExecState) : LegalGlobalState s s := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro address cell present
  refine ⟨cell, present, ?_⟩
  cases cell <;> exact ⟨rfl, rfl⟩

theorem effectSubexpression_trans {small middle large : EffectExpr}
    (first : EffectSubexpression small middle)
    (second : EffectSubexpression middle large) : EffectSubexpression small large := by
  induction second with
  | self => exact first
  | helper _ ih => exact .helper ih
  | field _ ih => exact .field ih

theorem expressionMetadata_subexpression {base : ExecState}
    {large small : EffectExpr} {free : JuliaLean.C.Val → Bool}
    (metadata : ExpressionMetadataWF base large free)
    (subexpression : EffectSubexpression small large) : ExpressionMetadataWF base small free := by
  intro e s s' v sub legal run query
  exact metadata e s s' v (effectSubexpression_trans sub subexpression) legal run query

theorem constantMutationFree_noReach (free : JuliaLean.C.Val → Bool)
    (heap : Heap) (v : Obj)
    (metadata : free (typeOf heap v) = true → ¬ ReachesMutable heap v)
    (claim : constantMutationFree free heap v = true) : ¬ ReachesMutable heap v := by
  cases v with
  | type ty => intro reaches; cases reaches
  | bits ty value => exact metadata claim
  | fn name => exact metadata claim
  | imm ty fields => exact metadata claim
  | ref address => exact metadata claim

theorem runtime_pure_run {α : Type} (v : α) (s : ExecState) :
    (pure v : R α).run s = (.ok v, s) := rfl

theorem runtime_throw_run {α : Type} (err : Err) (s : ExecState) :
    (throw err : R α).run s = (.error err, s) := rfl

theorem runtime_get_run (s : ExecState) :
    (get : R ExecState).run s = (.ok s, s) := rfl

theorem runtime_bind_run {α β : Type} (m : R α) (f : α → R β) (s : ExecState) :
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

theorem executeEffectExpr_field (body : EffectExpr) (selector : FieldSelector)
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
theorem getfieldIdx_preserves_state (v : Obj) (i : Int) (bounds : Bool)
    (s : ExecState) :
    ((getfieldIdx v i bounds).run s).2 = s := by
  cases v <;>
    simp only [getfieldIdx, throwBoundsError, runtime_bind_run,
      runtime_get_run, runtime_throw_run]
  all_goals repeat first | rfl | split

/-- Named field lookup also preserves state, including metadata failures. -/
theorem getfieldSym_preserves_state (v : Obj) (name : String) (s : ExecState) :
    ((getfieldSym v name).run s).2 = s := by
  simp only [getfieldSym, runtime_bind_run, runtime_get_run]
  repeat first
    | exact getfieldIdx_preserves_state _ _ _ _
    | rfl
    | split

theorem runField_preserves_state (v : Obj) (selector : FieldSelector) (s : ExecState) :
    ((runField v selector).run s).2 = s := by
  cases selector with
  | index i => exact getfieldIdx_preserves_state v i true s
  | symbol name => exact getfieldSym_preserves_state v name s

/-- Every expression in the complete supplied grammar preserves the entire
state, including expressions outside the supported layout domain. -/
theorem executeEffectExpr_preserves_state (e : EffectExpr) (s : ExecState) :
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
theorem allExpressions_effectFree (base : ExecState) (e : EffectExpr) :
    SemanticEffectFree base e := by
  intro s _
  exact congrArg ExecState.heap (executeEffectExpr_preserves_state e s)

theorem executeEffectExpr_eq_result_state (e : EffectExpr) (s : ExecState) :
    executeEffectExpr e s = ((executeEffectExpr e s).1, s) := by
  apply Prod.ext
  · rfl
  · exact executeEffectExpr_preserves_state e s

/-- A valid immutable-field index produces a value, independently of the heap. -/
theorem immutable_getfield_success (ty : JuliaLean.C.Val) (fields : List Obj)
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
theorem constantFieldNothrow_sound (s : ExecState) (v : Obj)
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

/-- Evaluation derivations with an explicit finite step count.  Field reads use
the supplied runtime; all intermediate expression states are preserved.  This
relation contains no inference or effect-bit premise. -/
inductive EffectEvaluation : EffectExpr → ExecState → Nat → Except Err Obj → Prop where
  | constant (v : Obj) (s : ExecState) :
      EffectEvaluation (.constant v) s 1 (.ok v)
  | quoted (v : Obj) (s : ExecState) :
      EffectEvaluation (.quoted v) s 1 (.ok v)
  | helper {body s steps result} :
      EffectEvaluation body s steps result →
      EffectEvaluation (.helper body) s (steps + 1) result
  | field_error {body selector s steps err} :
      EffectEvaluation body s steps (.error err) →
      EffectEvaluation (.field body selector) s (steps + 1) (.error err)
  | field_ok {body selector s steps value result} :
      EffectEvaluation body s steps (.ok value) →
      (runField value selector).run s = (result, s) →
      EffectEvaluation (.field body selector) s (steps + 1) result

/-- Number of expression nodes in the allocation-free grammar. -/
def expressionNodes : EffectExpr → Nat
  | .constant _ | .quoted _ => 1
  | .helper body | .field body _ => expressionNodes body + 1

/-- Every execution has a finite operational derivation, including executions
that throw.  This settles termination only for the supplied finite grammar. -/
theorem allExpressions_terminate (e : EffectExpr) (s : ExecState) :
    ∃ result, EffectEvaluation e s (expressionNodes e) result ∧
      executeEffectExpr e s = (result, s) := by
  induction e with
  | constant v => exact ⟨.ok v, .constant v s, rfl⟩
  | quoted v => exact ⟨.ok v, .quoted v s, rfl⟩
  | helper body ih =>
    obtain ⟨result, evaluation, run⟩ := ih
    exact ⟨result, .helper evaluation, run⟩
  | field body selector ih =>
    obtain ⟨result, evaluation, run⟩ := ih
    change (evalEffectExpr body).run s = (result, s) at run
    cases result with
    | error err =>
      refine ⟨.error err, .field_error evaluation, ?_⟩
      change ((evalEffectExpr body >>= fun v => runField v selector).run s) = _
      rw [runtime_bind_run, run]
    | ok value =>
      have fieldRun : (runField value selector).run s =
          (((runField value selector).run s).1, s) :=
        Prod.ext rfl (runField_preserves_state value selector s)
      refine ⟨((runField value selector).run s).1, .field_ok evaluation fieldRun, ?_⟩
      change ((evalEffectExpr body >>= fun v => runField v selector).run s) = _
      rw [runtime_bind_run, run]
      exact fieldRun

/-- Conversely, these independent operational derivations agree with the actual
shared evaluator; termination was not obtained by choosing arbitrary results. -/
theorem EffectEvaluation_agrees {e : EffectExpr} {s : ExecState} {n : Nat}
    {result : Except Err Obj} (evaluation : EffectEvaluation e s n result) :
    executeEffectExpr e s = (result, s) := by
  induction evaluation with
  | constant v s => rfl
  | quoted v s => rfl
  | helper evaluation ih => exact ih
  | field_error evaluation ih =>
    change (evalEffectExpr _).run _ = _ at ih
    change ((evalEffectExpr _ >>= fun v => runField v _).run _) = _
    rw [runtime_bind_run, ih]
  | field_ok evaluation fieldRun ih =>
    change (evalEffectExpr _).run _ = _ at ih
    change ((evalEffectExpr _ >>= fun v => runField v _).run _) = _
    rw [runtime_bind_run, ih]
    exact fieldRun

end JuliaLean.CompilerChecks.SoundnessEffects
