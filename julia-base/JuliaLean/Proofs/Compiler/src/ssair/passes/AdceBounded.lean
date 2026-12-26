import JuliaLean.Proofs.Compiler.src.ssair.passes.LiftingBounded

/-! The checks of `Lifting.lean` for `adce_pass!`, for all IR of the family, by kernel evaluation. They are
in their own file because the kernel needs much memory for them. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.passes.Lifting

open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR
open JuliaLean.Compiler.ssair.passes.Immutable
open JuliaLean.Proofs.Compiler.src.ssair.passes.Run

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
