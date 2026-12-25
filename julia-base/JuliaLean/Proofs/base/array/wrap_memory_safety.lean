import JuliaLean.base.array
import JuliaLean.Registry.Types
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.array.wrap_memory_safety
open JuliaLean JuliaLean.base.array

def WrapMemoryInBounds : Prop :=
  ∀ (capacity : I) (dims : List I),
    0 ≤ capacity.val → capacity.val < 2 ^ 63 - 1 →
    ∀ result,
      wrapMemoryDims (m := Except Error) pure
        (fun memory : I => pure (memory, one))
        (wrapCheck Prod.fst id Prod.snd checkedDims)
        (fun ref dimensions => pure (ref, dimensions)) capacity dims = .ok result →
      (∀ dimension ∈ result.2, 0 ≤ dimension.val) ∧
      ((result.2.map (fun dimension => dimension.val)).prod ≤ capacity.val)

theorem wrapMemoryInBounds_refuted : ¬ WrapMemoryInBounds := by
  intro h
  have bad := h (JInt.wrap .i64 1) [JInt.wrap .i64 (-1)]
    (by decide) (by decide)
    ((JInt.wrap .i64 1, one), [JInt.wrap .i64 (-1)]) rfl
  have impossible := bad.1 (JInt.wrap .i64 (-1)) (by simp)
  change 0 ≤ (-1 : Int) at impossible
  omega

open JuliaLean.Registry

end JuliaLean.Proofs.base.array.wrap_memory_safety

namespace JuliaLean.Proofs.base.array.Part2

open JuliaLean JuliaLean.base.array JuliaLean.Reasonable
open JuliaLean.Proofs.base.array
open JuliaLean.src.genericmemory_c (DictLayout unsetCell boxedDictLayout)

private abbrev reasonableNat (n : Nat) : Prop := ReasonableInt (n : Int)

open JuliaLean.Proofs.base.array.wrap_memory_safety

def WrapMemoryInBoundsReasonable : Prop :=
  ∀ (capacity : I) (dims : List I),
    ReasonableJInt capacity → reasonableNat dims.length →
    (∀ d ∈ dims, ReasonableJInt d) →
    0 ≤ capacity.val → capacity.val < 2 ^ 63 - 1 →
    ∀ result,
      wrapMemoryDims (m := Except Error) pure
        (fun memory : I => pure (memory, one))
        (wrapCheck Prod.fst id Prod.snd checkedDims)
        (fun ref dimensions => pure (ref, dimensions)) capacity dims = .ok result →
      (∀ dimension ∈ result.2, 0 ≤ dimension.val) ∧
      ((result.2.map (fun dimension => dimension.val)).prod ≤ capacity.val)

theorem WrapMemoryInBoundsReasonable_weaken :
    WrapMemoryInBounds → WrapMemoryInBoundsReasonable := by
  intro h capacity dims _ _ _ hn hb result hr
  apply h capacity dims hn hb result hr

theorem WrapMemoryInBoundsReasonable_refuted : ¬ WrapMemoryInBoundsReasonable := by
  intro h
  have bad := h (JInt.wrap .i64 1) [JInt.wrap .i64 (-1)]
    (by decide) (by decide)
    (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        subst d; decide)
    (by decide) (by decide)
    ((JInt.wrap .i64 1, one), [JInt.wrap .i64 (-1)]) rfl
  have impossible := bad.1 (JInt.wrap .i64 (-1)) (by simp)
  change 0 ≤ (-1 : Int) at impossible
  omega

end JuliaLean.Proofs.base.array.Part2

namespace JuliaLean.Proofs.base.array.wrap_memory_safety

open JuliaLean.Registry

def entries : List Entry := [
  { id := "memsafety-array-wrap-memory", juliaFile := "base/array.jl"
    juliaFns := ["wrap(::Type{Array}, ::Memory, dims)", "wrap(::Type{Array}, ::Memory, length)", "wrap(::Type{Array}, ::Memory)"]
    statement := "Wrapping Memory produces an Array with nonnegative dimensions whose element count fits the underlying allocation."
    source := "base/array.jl:3236-3274; base/boot.jl:813"
    rprop := some ``JuliaLean.Proofs.base.array.Part2.WrapMemoryInBoundsReasonable,
    rweaken := some ``JuliaLean.Proofs.base.array.Part2.WrapMemoryInBoundsReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.array.Part2.WrapMemoryInBoundsReasonable_refuted,
    status := .refuted, prop := ``WrapMemoryInBounds
    thm := some ``wrapMemoryInBounds_refuted
    issue := "none found (queries: wrap Array negative; Base.wrap negative dims; wrap Memory negative length; wrap checked_dims)"
    notes := "A negative singleton dimension bypasses the Memory constructor's dimension check; covered by multidimcov-wrap-negative-length." }
]
end JuliaLean.Proofs.base.array.wrap_memory_safety
