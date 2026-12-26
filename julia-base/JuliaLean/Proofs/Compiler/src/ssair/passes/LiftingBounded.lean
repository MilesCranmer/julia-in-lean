import JuliaLean.Proofs.Compiler.src.ssair.passes.Lifting

/-!
The checks of `Lifting.lean` for `sroa_pass!`, for all IR of its family, by kernel evaluation. The five members where
`Core.ifelse` can take a value with an undefined field fail an assertion of `sroa_pass!`; `keeps` and
`yes` allow that, and `assertionsSmall` says that no other member does.
-/

namespace JuliaLean.Proofs.Compiler.src.ssair.passes.Lifting

open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR
open JuliaLean.Compiler.ssair.passes.Immutable
open JuliaLean.Proofs.Compiler.src.ssair.passes.Run

theorem of_chunks {p : IRCode → Bool} (h₁ : (family.take 32).all p = true)
    (h₂ : ((family.drop 32).take 32).all p = true) (h₃ : ((family.drop 32).drop 32).all p = true) :
    ∀ ir ∈ family, p ir = true := by
  have h : family.all p = true := by
    rw [← List.take_append_drop 32 family, List.all_append, h₁, ← List.take_append_drop 32 (family.drop 32),
      List.all_append, h₂, h₃]; rfl
  exact List.all_eq_true.mp h

/-- Exactly five members fail an assertion of `sroa_pass!`. -/
def AssertionsSmall : Prop := (family.filter fun ir => failsAssert (sroaPass ir true)).length = 5
theorem assertionsSmall : AssertionsSmall := by unfold AssertionsSmall; decide +kernel

def sroaOK (ir : IRCode) : Bool := valid ir && keeps ir (sroaThen ir true)
/-- With the change, `sroa_pass!` keeps the runs. -/
def SroaSmall : Prop := ∀ ir ∈ family, sroaOK ir = true
theorem sroaOK_1 : (family.take 32).all sroaOK = true := by decide +kernel
theorem sroaOK_2 : ((family.drop 32).take 32).all sroaOK = true := by decide +kernel
theorem sroaOK_3 : ((family.drop 32).drop 32).all sroaOK = true := by decide +kernel
theorem sroaSmall : SroaSmall := of_chunks sroaOK_1 sroaOK_2 sroaOK_3

def sroaCountsOK (ir : IRCode) : Bool := yes (sroaExact ir true)
/-- The use counts are exact after the loop of `sroa_pass!` with the change. -/
def SroaCountsSmall : Prop := ∀ ir ∈ family, sroaCountsOK ir = true
theorem sroaCountsOK_1 : (family.take 32).all sroaCountsOK = true := by decide +kernel
theorem sroaCountsOK_2 : ((family.drop 32).take 32).all sroaCountsOK = true := by decide +kernel
theorem sroaCountsOK_3 : ((family.drop 32).drop 32).all sroaCountsOK = true := by decide +kernel
theorem sroaCountsSmall : SroaCountsSmall := of_chunks sroaCountsOK_1 sroaCountsOK_2 sroaCountsOK_3

end JuliaLean.Proofs.Compiler.src.ssair.passes.Lifting
