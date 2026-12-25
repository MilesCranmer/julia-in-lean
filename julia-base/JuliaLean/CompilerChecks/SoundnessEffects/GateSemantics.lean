import JuliaLean.CompilerChecks.SoundnessEffects.RuntimeSemantics

/-!
Semantic replacement for the eligibility-bit smoke check.  The specification
asks whether a result actually returned at compile time remains valid at run
time; it does not assume the consistency inference is sound.

The gate is the supplied mirror of
`Compiler/src/abstractinterpretation.jl:1060-1104`, and the pinned concrete-result
transformer is at `:1158-1159`.  This is the already documented pre-64412 failure,
not a claim to have discovered a new Julia defect.
-/
namespace JuliaLean.CompilerChecks.SoundnessEffects

open JuliaLean JuliaLean.CompilerChecks

/-- Runtime safety of the concrete mode selected by the actual eligibility
gate, for every supported expression and every legal global mutation. -/
def ConcreteEligibilityRuntimeSafe (transform : Effects → Bool → Effects) : Prop :=
  ∀ base e free context,
    ExpressionMetadataWF base e free → SupportedEffectExpr base e →
    concreteEvalEligible
      (inferredClosedEffects specialValueEffects transform free base e) context =
        .concrete →
    ∀ after value, executeEffectExpr e base = (.ok value, after) →
      ∀ runtime, LegalGlobalState base runtime →
        ∃ runtimeAfter runtimeValue,
          executeEffectExpr e runtime = (.ok runtimeValue, runtimeAfter) ∧
          (value == runtimeValue) = true

def CurrentConcreteEligibilityRuntimeSafe : Prop :=
  ConcreteEligibilityRuntimeSafe concreteResultEffects

theorem concreteEligible_requires_foldable (effects : Effects) (context : ConcreteEvalContext)
    (eligible : concreteEvalEligible effects context ≠ .none) :
    isFoldable effects true = true := by
  unfold concreteEvalEligible at eligible
  split at eligible
  · exact False.elim (eligible rfl)
  · split at eligible
    · rename_i selected
      exact (Bool.and_eq_true_iff.mp selected).2
    · exact False.elim (eligible rfl)

/-- This is a logical bridge to the substantive runtime foldability theorem;
its premise is never presented as an independently established soundness fact. -/
theorem concreteEligibilityRuntimeSafe_of_foldable (transform : Effects → Bool → Effects)
    (sound : ExpressionFoldableSound specialValueEffects transform) :
    ConcreteEligibilityRuntimeSafe transform := by
  intro base e free context metadata supported eligible
  have enabled : concreteEvalEligible
      (inferredClosedEffects specialValueEffects transform free base e) context ≠ .none := by
    rw [eligible]
    decide
  exact sound base e free metadata supported
    (concreteEligible_requires_foldable _ context enabled)

/-- The real gate admits the supplied mutable-global witness.  Actual runtime
reads return 0 and 1 on the two legal heaps, so reusing 0 is invalid. -/
theorem CurrentConcreteEligibilityRuntimeSafe_refuted :
    ¬ CurrentConcreteEligibilityRuntimeSafe := by
  intro safe
  let context : ConcreteEvalContext :=
    ⟨false, true, true, true, true, true, false, false⟩
  have eligible : concreteEvalEligible
      (inferredClosedEffects specialValueEffects concreteResultEffects (fun _ => false)
        (mutableGlobalState 0) (mutableGlobalRead true)) context = .concrete := by
    rfl
  obtain ⟨after, value, run, equal⟩ :=
    safe (mutableGlobalState 0) (mutableGlobalRead true) (fun _ => false) context
      (conservativeExpressionMetadata _ _) (mutableGlobalRead_supported true)
      eligible (mutableGlobalState 0) (mkInt 0) (mutableGlobalRead_exec true 0)
      (mutableGlobalState 1) (mutableGlobalState_legal 0 1)
  rw [mutableGlobalRead_exec true 1] at run
  cases run
  change false = true at equal
  cases equal

end JuliaLean.CompilerChecks.SoundnessEffects
