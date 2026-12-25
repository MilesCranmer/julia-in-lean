import JuliaLean.base.reinterpretarray
import JuliaLean.Registry.Types
import JuliaLean.Reasonable.Array

namespace JuliaLean.Proofs.base.reinterpretarray.ExtendedContracts

open JuliaLean.base.reinterpretarray JuliaLean.Registry
open JuliaLean.Reasonable (ReasonableArray ReasonableInt axesTotalLength)

private def ReinterpretAt {T S P A : Type} (target : TypeLayout)
    (a : ReinterpretArray S P (ArrayInput A)) : Prop :=
  let res := m191_reinterpretReshapedParent (T := T) target ArrayInput.size ArrayInput.axes a
  (target.alignedSize = a.source.alignedSize → target.id = a.source.id →
    res = .ok (.parent a.parent)) ∧
  (target.alignedSize = a.target.alignedSize ∨ target.alignedSize = a.source.alignedSize ∨
      a.target.alignedSize = a.source.alignedSize →
    ∀ nested, res ≠ .ok (.nested nested)) ∧
  (target.alignedSize ≠ a.target.alignedSize → target.alignedSize ≠ a.source.alignedSize →
    a.target.alignedSize ≠ a.source.alignedSize → ∀ parent, res ≠ .ok (.parent parent))

def ReinterpretParent : Prop := ∀ {T S P A : Type} target (a : ReinterpretArray S P (ArrayInput A)),
  ReinterpretAt (T := T) target a

def ReinterpretParentReasonable : Prop := ∀ {T S P A : Type} target (a : ReinterpretArray S P (ArrayInput A)),
  let axes := a.parent.axes.map fun ax => (ax.first.val, ax.first.val + ax.length.val - 1)
  ReasonableArray axes (axesTotalLength axes) → ReasonableInt target.alignedSize.val →
  ReasonableInt a.target.alignedSize.val → ReasonableInt a.source.alignedSize.val →
  ReinterpretAt (T := T) target a

theorem reinterpretParent_proven : ReinterpretParent := by
  intro T S P A target a
  unfold ReinterpretAt m191_reinterpretReshapedParent
  refine ⟨?_, ?_, ?_⟩
  · intro hsize hid
    simp [hsize, hid, m145_reinterpretReshapeIdentity, pure, Except.pure]
  · intro he nested
    have hroute : (target.alignedSize == a.target.alignedSize ||
        target.alignedSize == a.source.alignedSize || a.target.alignedSize == a.source.alignedSize) = true := by
      rcases he with h | h | h <;> simp [h]
    simp only [hroute, if_true]
    split
    · simp [pure, Except.pure]
    · cases m188_reinterpretReshape (T := T) (S := S) target a.source a.parent <;>
        simp [bind, Except.bind, pure, Except.pure]
  · intro ht hs hp parent
    simp only [beq_iff_eq, Bool.or_eq_true, ht, hs, hp, or_self, if_false]
    cases m379_sizeReshaped ArrayInput.size divInt a <;> simp [bind, Except.bind]
    cases m393_axesReshaped ArrayInput.axes divInt a <;> simp [bind, Except.bind]
    split <;> simp_all [bind, Except.bind, pure, Except.pure]

theorem reinterpretParent_weaken : ReinterpretParent → ReinterpretParentReasonable := by
  intro h T S P A t a axes _ _ _ _
  exact h (T := T) t a

theorem reinterpretParent_reasonable : ReinterpretParentReasonable := reinterpretParent_weaken reinterpretParent_proven

def entries : List Entry := [
  { id := "reinterpretarray-reshape-original-parent-recovery", juliaFile := "base/reinterpretarray.jl",
    juliaFns := ["reinterpret(::typeof(reshape), ::Type{T}, ::ReshapedReinterpretArray)"],
    source := "base/reinterpretarray.jl:191-194",
    statement := "Matching aligned sizes allow collapsing to the original parent. Returning to the parent's type recovers that original object; three distinct sizes require a nested view or an error.",
    status := .proven, prop := ``ReinterpretParent, thm := some ``reinterpretParent_proven,
    rprop := some ``ReinterpretParentReasonable, rstatus := .proven,
    rweaken := some ``reinterpretParent_weaken, rthm := some ``reinterpretParent_reasonable }
]

end JuliaLean.Proofs.base.reinterpretarray.ExtendedContracts
