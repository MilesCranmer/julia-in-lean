import JuliaLean.base.mpfr
import JuliaLean.Registry.Types
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.mpfr.ExtendedContracts

open JuliaLean JuliaLean.base.mpfr JuliaLean.Registry
open JuliaLean.Reasonable (ReasonableInt)

private def PointerAt {Mem P Q Ref Order : Type} (ops : BigFloatPointerOps Mem P Q Ref Order)
    (memory : Mem) : Prop :=
  let ctor := bigFloatFromMemory ops memory
  (∀ d, ctor = .ok d → d.d = memory) ∧
  (∀ e, unsafeConvertBigFloatRef ops ⟨memory⟩ = .error e ↔ ctor = .error e) ∧
  (∀ ref, unsafeConvertBigFloatRef ops ⟨memory⟩ = .ok ref → ctor = .ok ⟨memory⟩)

def MemoryConstructor : Prop := ∀ {Mem P Q Ref Order : Type} (ops : BigFloatPointerOps Mem P Q Ref Order) d,
  PointerAt ops d

def MemoryConstructorReasonable : Prop := ∀ {Mem P Q Ref Order : Type}
    (ops : BigFloatPointerOps Mem P Q Ref Order) d,
  ReasonableInt ops.offsetD → ReasonableInt ops.offsetP → PointerAt ops d

theorem memoryConstructor_proven : MemoryConstructor := by
  intro Mem P Q Ref Order ops d
  unfold PointerAt bigFloatFromMemory
  cases h : unsafeConvertBigFloatRef ops ⟨d⟩ with
  | error e => simp [bind, Except.bind]
  | ok ptr => simp [bind, Except.bind, pure, Except.pure]

theorem memoryConstructor_weaken : MemoryConstructor → MemoryConstructorReasonable := by
  intro h Mem P Q Ref Order ops d _ _
  exact h ops d

theorem memoryConstructor_reasonable : MemoryConstructorReasonable :=
  memoryConstructor_weaken memoryConstructor_proven

def entries : List Entry := [
  { id := "mpfr-memory-constructor-initialization-and-identity", juliaFile := "base/mpfr.jl",
    juliaFns := ["_BigFloat(::Memory{Limb})"], source := "base/mpfr.jl:149-152,219-228",
    statement := "The memory-backed constructor retains the original allocation on success and returns the pointer-initialization error on failure.",
    status := .proven, prop := ``MemoryConstructor, thm := some ``memoryConstructor_proven,
    rprop := some ``MemoryConstructorReasonable, rstatus := .proven,
    rweaken := some ``memoryConstructor_weaken, rthm := some ``memoryConstructor_reasonable }
]

end JuliaLean.Proofs.base.mpfr.ExtendedContracts
