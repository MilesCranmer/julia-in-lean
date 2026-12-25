import JuliaLean.Proofs.base.genericmemory
import JuliaLean.base.array
import JuliaLean.Reasonable.Array

namespace JuliaLean.Proofs.base.genericmemory.ExtendedContracts

open JuliaLean JuliaLean.Registry JuliaLean.Reasonable JuliaLean.base.genericmemory

private abbrev CopyError := JuliaLean.base.array.Error

private def checkedWholeCopy {M Ref : Type} (length : M → I64)
    (ref : M → I64 → Except CopyError Ref) (transfer : Ref → Ref → I64 → Except CopyError Unit)
    (dest src : M) : Except CopyError M :=
  let bounds := fun m (i : I64) =>
    if 1 ≤ i.val ∧ i.val ≤ (length m).val then .ok () else .error .bounds
  copytoMemory (fun m => .ok (length m))
    (JuliaLean.base.array.copytoImpl
      (fun n : I64 => .ok (decide (n.val = 0))) (fun n => .ok (decide (0 < n.val)))
      (fun m => .ok (length m)) (fun m => .ok (length m)) bounds bounds
      (fun a b => .ok (a.val - b.val)) (fun a b => .ok (a.val - b.val))
      (fun a b => .ok (a + b.val)) (fun a b => .ok (a + b.val))
      (fun a b => .ok (decide (a.val ≤ b))) (fun a b => .ok (decide (a.val ≤ b)))
      (fun _ _ => .error .bounds) (fun _ _ => .error .bounds) pure pure pure
      ref ref transfer) dest src

private def WholeCopyAt {M Ref : Type} (length : M → I64)
    (ref : M → I64 → Except CopyError Ref) (transfer : Ref → Ref → I64 → Except CopyError Unit)
    (dest src : M) : Prop :=
  ((length src).val = 0 → checkedWholeCopy length ref transfer dest src = .ok dest) ∧
  (0 < (length src).val → (length dest).val < (length src).val →
    checkedWholeCopy length ref transfer dest src = .error .bounds) ∧
  (0 < (length src).val → (length src).val ≤ (length dest).val →
    ∀ d s, ref dest 1 = .ok d → ref src 1 = .ok s →
      transfer d s (length src) = .ok () → checkedWholeCopy length ref transfer dest src = .ok dest)

def WholeCopy : Prop := ∀ {M Ref : Type} (length : M → I64) ref transfer dest src,
  WholeCopyAt (Ref := Ref) length ref transfer dest src

def WholeCopyReasonable : Prop := ∀ {M Ref : Type} (length : M → I64) ref transfer dest src,
  ReasonableAxis 1 (length dest).val → ReasonableAxis 1 (length src).val →
  WholeCopyAt (Ref := Ref) length ref transfer dest src

private theorem valOne : (1 : I64).val = 1 := by decide
private theorem valArrayOne : JuliaLean.base.array.one.val = 1 := by decide

theorem wholeCopy_proven : WholeCopy := by
  intro M Ref length ref transfer dest src
  refine ⟨?_, ?_, ?_⟩
  · intro empty
    simp [checkedWholeCopy, copytoMemory, copytoMemoryOffsets, JuliaLean.base.array.copytoImpl,
      empty, bind, Except.bind, pure, Except.pure]
  · intro positive tooShort
    have nonzero := Int.ne_of_gt positive
    by_cases valid : 1 ≤ (length dest).val
    · simp [checkedWholeCopy, copytoMemory, copytoMemoryOffsets, JuliaLean.base.array.copytoImpl,
        nonzero, positive, valid, valOne, valArrayOne, show ¬ (length src).val ≤ (length dest).val by omega,
        bind, Except.bind, pure, Except.pure]
    · simp [checkedWholeCopy, copytoMemory, copytoMemoryOffsets, JuliaLean.base.array.copytoImpl,
        nonzero, positive, valid, valOne, bind, Except.bind, pure, Except.pure]
  · intro positive fits d s destRef srcRef copied
    have nonzero := Int.ne_of_gt positive
    have validDest : 1 ≤ (length dest).val := by omega
    have validSrc : 1 ≤ (length src).val := by omega
    simp [checkedWholeCopy, copytoMemory, copytoMemoryOffsets, JuliaLean.base.array.copytoImpl,
      nonzero, positive, validDest, validSrc, fits, valOne, valArrayOne, destRef, srcRef, copied,
      bind, Except.bind, pure, Except.pure]

theorem wholeCopy_weaken : WholeCopy → WholeCopyReasonable :=
  fun p {_ _} length ref transfer dest src _ _ => p length ref transfer dest src

theorem wholeCopy_reasonable : WholeCopyReasonable := wholeCopy_weaken wholeCopy_proven

private def ColonAt {M P T Ptr Token : Type}
    (copy : MemoryCopyOps Option M P I64 I64 I64 I64 Ptr Token)
    (length : M → Option I64) (allocate : I64 → Option M) (sameStorage : M → M → Bool)
    (a result : M) (n : I64) : Prop :=
  length a = some n →
  (∀ fresh, allocate n = some fresh → length fresh = some n ∧ sameStorage a fresh = false) →
  getindexMemoryColon (T := T) copy length allocate a = some result →
    length result = some n ∧ sameStorage a result = false

def Colon : Prop := ∀ {M P T Ptr Token : Type}
  (copy : MemoryCopyOps Option M P I64 I64 I64 I64 Ptr Token) length allocate sameStorage a result n,
  ColonAt (T := T) copy length allocate sameStorage a result n

def ColonReasonable : Prop := ∀ {M P T Ptr Token : Type}
  (copy : MemoryCopyOps Option M P I64 I64 I64 I64 Ptr Token) length allocate sameStorage a result n,
  ReasonableAxis 1 n.val → ColonAt (T := T) copy length allocate sameStorage a result n

theorem colon_proven : Colon := by
  intro M P T Ptr Token copy length allocate sameStorage a result n
  exact memoryCopyPreservesExtent_proven copy length allocate sameStorage a result n

theorem colon_weaken : Colon → ColonReasonable :=
  fun p {_ _ _ _ _} copy length allocate sameStorage a result n _ =>
    p copy length allocate sameStorage a result n

theorem colon_reasonable : ColonReasonable := colon_weaken colon_proven

def entries : List Entry := [
  { id := "memory-copyto-whole-bounds", juliaFile := "base/genericmemory.jl"
    juliaFns := ["copyto!(dest::Memory, src::Memory)"]
    statement := "Whole-memory copy skips empty inputs, rejects too-short destinations before copying, and returns its destination on success."
    source := "base/genericmemory.jl:265-267; base/array.jl:299-315", status := .proven
    prop := ``WholeCopy, thm := some ``wholeCopy_proven, rprop := some ``WholeCopyReasonable
    rweaken := some ``wholeCopy_weaken, rstatus := .proven, rthm := some ``wholeCopy_reasonable },
  { id := "memory-colon-copy-extent", juliaFile := "base/genericmemory.jl"
    juliaFns := ["getindex(A::Memory, c::Colon)"]
    statement := "Whole-memory colon indexing returns separately allocated storage of the original extent, assuming the allocation boundary supplies fresh storage."
    source := "base/genericmemory.jl:257-263,322", status := .proven
    prop := ``Colon, thm := some ``colon_proven, rprop := some ``ColonReasonable
    rweaken := some ``colon_weaken, rstatus := .proven, rthm := some ``colon_reasonable }
]

end JuliaLean.Proofs.base.genericmemory.ExtendedContracts
