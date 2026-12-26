import JuliaLean.Proofs.Compiler.src.ssair.passes.Lifting

/-!
The checks of `Lifting.lean` for all IR of its family, by kernel evaluation. The five members where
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

def adceOK (ir : IRCode) : Bool := okAnd (adceThen ir) (sameRuns ir)
/-- `adce_pass!` keeps the runs, and never fails. -/
def AdceSmall : Prop := ∀ ir ∈ family, adceOK ir = true
theorem adceOK_1 : (family.take 32).all adceOK = true := by decide +kernel
theorem adceOK_2 : ((family.drop 32).take 32).all adceOK = true := by decide +kernel
theorem adceOK_3 : ((family.drop 32).drop 32).all adceOK = true := by decide +kernel
theorem adceSmall : AdceSmall := of_chunks adceOK_1 adceOK_2 adceOK_3

def adceCountsOK (ir : IRCode) : Bool := okAnd (adceExact ir) id
/-- The use counts are exact at the end of `adce_pass!`. -/
def AdceCountsSmall : Prop := ∀ ir ∈ family, adceCountsOK ir = true
theorem adceCountsOK_1 : (family.take 32).all adceCountsOK = true := by decide +kernel
theorem adceCountsOK_2 : ((family.drop 32).take 32).all adceCountsOK = true := by decide +kernel
theorem adceCountsOK_3 : ((family.drop 32).drop 32).all adceCountsOK = true := by decide +kernel
theorem adceCountsSmall : AdceCountsSmall := of_chunks adceCountsOK_1 adceCountsOK_2 adceCountsOK_3

def adceTwiceOK (ir : IRCode) : Bool := okAnd (twice adceThen ir) id
/-- A second `adce_pass!` changes nothing. -/
def AdceTwiceSmall : Prop := ∀ ir ∈ family, adceTwiceOK ir = true
theorem adceTwiceOK_1 : (family.take 32).all adceTwiceOK = true := by decide +kernel
theorem adceTwiceOK_2 : ((family.drop 32).take 32).all adceTwiceOK = true := by decide +kernel
theorem adceTwiceOK_3 : ((family.drop 32).drop 32).all adceTwiceOK = true := by decide +kernel
theorem adceTwiceSmall : AdceTwiceSmall := of_chunks adceTwiceOK_1 adceTwiceOK_2 adceTwiceOK_3

def bothOK (ir : IRCode) : Bool := keeps ir (do adceThen (← sroaPass ir true))
/-- `sroa_pass!` with the change and then `adce_pass!` keep the runs. -/
def BothSmall : Prop := ∀ ir ∈ family, bothOK ir = true
theorem bothOK_1 : (family.take 32).all bothOK = true := by decide +kernel
theorem bothOK_2 : ((family.drop 32).take 32).all bothOK = true := by decide +kernel
theorem bothOK_3 : ((family.drop 32).drop 32).all bothOK = true := by decide +kernel
theorem bothSmall : BothSmall := of_chunks bothOK_1 bothOK_2 bothOK_3

end JuliaLean.Proofs.Compiler.src.ssair.passes.Lifting
