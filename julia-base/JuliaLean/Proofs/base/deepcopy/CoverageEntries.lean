import JuliaLean.Proofs.base.deepcopy.MethodRows
import JuliaLean.Registry.Types
import JuliaLean.Reasonable

namespace JuliaLean.DictsCov

open JuliaLean.Registry
open JuliaLean.Reasonable

def DeepcopyWeakRegistered : Prop := DeepcopyRows.DeepcopyWeakRegistered

theorem deepcopyWeakRegistered_refuted : ¬ DeepcopyWeakRegistered :=
  DeepcopyRows.deepcopyWeakRegistered_refuted

def DeepcopyWeakRegisteredReasonable : Prop :=
  DeepcopyRows.Property32 ∧ DeepcopyRows.Property62 ∧
    ∀ y, ReasonableInt (y.id : Int) → ReasonableInt (y.fields.length : Int) →
      DeepcopyRows.deepcopyWeak = .ok y → y.registered = true

theorem DeepcopyWeakRegisteredReasonable_weaken :
    DeepcopyWeakRegistered → DeepcopyWeakRegisteredReasonable :=
  fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun y _ _ => h3 y⟩

theorem DeepcopyWeakRegisteredReasonable_refuted : ¬ DeepcopyWeakRegisteredReasonable := by
  intro h
  have hy := h.2.2 { DeepcopyRows.weakInput with registered := false, fields := [some 107] }
    (by decide) (by decide)
  have hw : DeepcopyRows.deepcopyWeak =
      .ok { DeepcopyRows.weakInput with registered := false, fields := [some 107] } := rfl
  exact Bool.noConfusion (hy hw)

/-- Registry entries of this area. -/
def coreEntries : List Entry := [
  { id := "dictscov-deepcopy-weakref", juliaFile := "base/deepcopy.jl"
    juliaFns := ["deepcopy(@nospecialize x)", "deepcopy_internal(@nospecialize(x), stackdict::IdDict)"]
    statement := "deepcopy of a WeakRef returns a registered weak reference whose value is cleared when its copied referent is collected."
    source := "deepcopy docstring base/deepcopy.jl:11-17; WeakRef docstring base/gcutils.jl:9-10"
    status := .refuted, prop := ``DeepcopyWeakRegistered,
    thm := some ``deepcopyWeakRegistered_refuted,
    rprop := some ``DeepcopyWeakRegisteredReasonable,
    rweaken := some ``DeepcopyWeakRegisteredReasonable_weaken,
    rstatus := .refuted, rthm := some ``DeepcopyWeakRegisteredReasonable_refuted,
    issue := "#62597"
    notes := "Both versions: the generic mutable-object path allocates an unregistered WeakRef, so GC frees the copied referent without clearing the copied WeakRef field. P0." }
]

end JuliaLean.DictsCov
