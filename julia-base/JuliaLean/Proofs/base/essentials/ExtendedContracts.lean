import JuliaLean.Proofs.base.essentials
import JuliaLean.Registry.Types
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.essentials.ExtendedContracts

open JuliaLean.BootCov.Types JuliaLean.BootCov JuliaLean.Registry
open JuliaLean.Reasonable (ReasonableInt)

private def RenameAt (next old : Nat) (name ctor : String) (lb ub : JType) (abstractType : Bool) : Prop :=
  let v := JType.tvar old name lb ub
  let fresh := JType.tvar next name lb ub
  old < next →
    renameUnionall next (.unionAll v (.dt ctor abstractType [v])) =
      .ok (.unionAll fresh (.dt ctor abstractType [fresh]), next + 1) ∧
    (∀ ty, (∀ v b, ty ≠ .unionAll v b) → renameUnionall next ty = .ok (ty, next))

def RenameBoundVariable : Prop := ∀ next old name ctor lb ub a, RenameAt next old name ctor lb ub a

def RenameBoundVariableReasonable : Prop := ∀ next old name ctor lb ub a,
  ReasonableInt (Int.ofNat next) → ReasonableInt (Int.ofNat old) → RenameAt next old name ctor lb ub a

theorem renameBoundVariable_proven : RenameBoundVariable := by
  intro next old name ctor lb ub a _
  exact ⟨renameUnionall_spec.2.1 next old name lb ub ctor a, renameUnionall_spec.1 next⟩

theorem renameBoundVariable_weaken : RenameBoundVariable → RenameBoundVariableReasonable :=
  fun h next old name ctor lb ub a _ _ => h next old name ctor lb ub a

theorem renameBoundVariable_reasonable : RenameBoundVariableReasonable :=
  renameBoundVariable_weaken renameBoundVariable_proven

def entries : List Entry := [
  { id := "essentials-unionall-fresh-variable-preserves-bounds", juliaFile := "base/essentials.jl",
    juliaFns := ["rename_unionall"], source := "base/essentials.jl:573-582",
    statement := "Renaming a one-binder type gives its binder and use the same fresh identity, preserves the variable name and bounds, and leaves non-UnionAll inputs unchanged.",
    status := .proven, prop := ``RenameBoundVariable, thm := some ``renameBoundVariable_proven,
    rprop := some ``RenameBoundVariableReasonable, rstatus := .proven,
    rweaken := some ``renameBoundVariable_weaken, rthm := some ``renameBoundVariable_reasonable }
]

end JuliaLean.Proofs.base.essentials.ExtendedContracts
