import JuliaLean.Codegen.AllocOpt.Model
import JuliaLean.Reasonable

namespace JuliaLean.Codegen.AllocOpt

open JuliaLean.Registry
open JuliaLean.Reasonable

/-- A memcpy-only reference field is invisible to `hasRef`: the known bits load
keeps the allocation live, the memcpy causes only `addrescaped`, and the pass
therefore chooses an untracked byte-buffer stack allocation. -/
def memcpyReferenceCounterexample : Program :=
  { layout := [.objref, .bits]
    uses :=
      [ .load (some 1) .bits
      , .memcpyIn [.object 7, .bits 99]
      , .safepoint
      , .memcpyOut 0 ] }

/-- The current classifier and optimizer choose `moveToStack` for the memcpy
counterexample. -/
theorem memcpyReferenceCounterexample_movesToStack :
    decideTransform (analyze memcpyReferenceCounterexample) = .moveToStack := by
  decide

/-- The child copied into the stack buffer has no explicit root. -/
theorem stackPointersRooted_refuted :
    ¬ StackPointersRooted := by
  intro h
  have rootChoice := h memcpyReferenceCounterexample
    memcpyReferenceCounterexample_movesToStack
    [.object 7, .bits 99] (by simp [memcpyReferenceCounterexample])
    7 (by simp)
  have noTrackedSlots : (analyze memcpyReferenceCounterexample).hasRef = false := by
    decide
  rw [noTrackedSlots] at rootChoice
  simp [memcpyReferenceCounterexample] at rootChoice

/-- The original heap allocation traces object 7; the transformed byte buffer
does not, so copying the field out after a safepoint observes different data. -/
theorem observableBehaviorPreserved_refuted :
    ¬ ObservableBehaviorPreserved := by
  intro h
  have result := h memcpyReferenceCounterexample
  have original :
      observeOriginal memcpyReferenceCounterexample = some (.object 7) := by
    decide
  have transformed :
      observeTransformed memcpyReferenceCounterexample = some (.bits 0) := by
    decide
  rw [original, transformed] at result
  cases result

def StackPointersRootedReasonable : Prop :=
  ∀ program : Program,
    ReasonableInt (program.layout.length : Int) →
    ReasonableInt (program.uses.length : Int) →
    ProgramStackPointersRooted program

theorem StackPointersRootedReasonable_weaken :
    StackPointersRooted → StackPointersRootedReasonable :=
  fun h program _ _ => h program

theorem StackPointersRootedReasonable_refuted :
    ¬ StackPointersRootedReasonable := by
  intro h
  have rootChoice := h memcpyReferenceCounterexample (by decide) (by decide)
    memcpyReferenceCounterexample_movesToStack
    [.object 7, .bits 99] (by simp [memcpyReferenceCounterexample])
    7 (by simp)
  have noTrackedSlots : (analyze memcpyReferenceCounterexample).hasRef = false := by
    decide
  rw [noTrackedSlots] at rootChoice
  simp [memcpyReferenceCounterexample] at rootChoice

def ObservableBehaviorPreservedReasonable : Prop :=
  ∀ program : Program,
    ReasonableInt (program.layout.length : Int) →
    ReasonableInt (program.uses.length : Int) →
    observeOriginal program = observeTransformed program

theorem ObservableBehaviorPreservedReasonable_weaken :
    ObservableBehaviorPreserved → ObservableBehaviorPreservedReasonable :=
  fun h program _ _ => h program

theorem ObservableBehaviorPreservedReasonable_refuted :
    ¬ ObservableBehaviorPreservedReasonable := by
  intro h
  have result := h memcpyReferenceCounterexample (by decide) (by decide)
  have original :
      observeOriginal memcpyReferenceCounterexample = some (.object 7) := by
    decide
  have transformed :
      observeTransformed memcpyReferenceCounterexample = some (.bits 0) := by
    decide
  rw [original, transformed] at result
  cases result

/-- `splitOnStack` gives every source field its own cell at the same offset, so
all reads, including out-of-range reads, are preserved. -/
theorem splitFieldsPreserveReads_proven : SplitFieldsPreserveReads := by
  intro fields offset
  rfl

def entries : List Entry :=
  [ { id := "codegen-allocopt-observable-behavior"
      juliaFile := "src/llvm-alloc-opt.cpp"
      juliaFns := ["Optimizer::optimizeAll", "Optimizer::moveToStack"]
      source := "Semantic-preservation obligation for the transformation choices in src/llvm-alloc-opt.cpp:222-338 at f755f49."
      statement := "For every modeled use graph, executing before and after AllocOpt has the same observable result."
      status := .refuted
      prop := ``ObservableBehaviorPreserved
      thm := some ``observableBehaviorPreserved_refuted
      rprop := some ``ObservableBehaviorPreservedReasonable
      rweaken := some ``ObservableBehaviorPreservedReasonable_weaken
      rstatus := .refuted
      rthm := some ``ObservableBehaviorPreservedReasonable_refuted
      refutationEvidence := .runtime
      issue := "bugs/codegen-allocopt-observable-behavior.yaml"
      notes := "CONFIRMED: `unsafe_load(::Ptr{ProbeCopyBox})` lowers to `gc_alloc_obj` plus `llvm.memcpy`. AllocOpt changes that allocation to `[2 x i64]` because memcpy marks only `addrescaped`, so a forced collection finalizes and overwrites the copied child before `unsafe_store!` memcpy-copies it out. See repro/codegen-allocopt-observable-behavior.jl." }
    , { id := "codegen-allocopt-stack-pointer-rooted"
        juliaFile := "src/llvm-alloc-helpers.cpp"
        juliaFns := ["jl_alloc::runEscapeAnalysis", "Optimizer::moveToStack"]
        source := "GC-rooting obligation from src/llvm-alloc-helpers.cpp:188-384 and src/llvm-alloc-opt.cpp:314-338 at f755f49."
        statement := "Every modeled object copied into a stack-promoted allocation is covered by tracked stack slots, an explicit preserve, or a ccall root."
        status := .refuted
        prop := ``StackPointersRooted
        thm := some ``stackPointersRooted_refuted
        rprop := some ``StackPointersRootedReasonable
        rweaken := some ``StackPointersRootedReasonable_weaken
        rstatus := .refuted
        rthm := some ``StackPointersRootedReasonable_refuted
        refutationEvidence := .runtime
        issue := "bugs/codegen-allocopt-observable-behavior.yaml"
        notes := "CONFIRMED by repro/codegen-allocopt-observable-behavior.jl: optimized IR uses an untracked `[2 x i64]` alloca for an object with an `Any` field, and the child is collected while the stack copy remains live." }
    , { id := "codegen-allocopt-split-field-reads"
        juliaFile := "src/llvm-alloc-opt.cpp"
        juliaFns := ["Optimizer::splitOnStack"]
        source := "Field-read preservation obligation for src/llvm-alloc-opt.cpp:1112-1458 at f755f49."
        statement := "For every field list and offset, reading the split representation returns the source field at that offset."
        status := .proven
        prop := ``SplitFieldsPreserveReads
        thm := some ``splitFieldsPreserveReads_proven
        notes := "The proof covers all field lists and offsets in the modeled split representation." }
  ]

end JuliaLean.Codegen.AllocOpt
