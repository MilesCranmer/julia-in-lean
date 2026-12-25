import JuliaLean.Proofs.base.sort

namespace JuliaLean.Proofs.base.sort.LegacyRetirement

open JuliaLean JuliaLean.Registry JuliaLean.base.sort JuliaLean.Proofs.base.sort

theorem insertionSortStable_proven : InsertionSortStable := by
  intro V α _ storage elements lawful numeric pivot compare vector keywords ordered lower nonempty upper
  obtain ⟨less, strict, rfl⟩ := effect_pure_cases ordered
  obtain ⟨result, returned, outcome⟩ :=
    insertion_window lawful strict vector lower nonempty upper
  refine ⟨result, ?_, (effectWindowOutcome_pure less true _ _ _ _).mpr outcome⟩
  rw [sourceSortWindow_insertion, returned]
  rfl

theorem scratchQuickSortStable_proven : ScratchQuickSortStable := by
  constructor
  · intro V α _ storage elements lawful numeric pivot compare next stable ordered validPivot nextSort
    obtain ⟨less, strict, rfl⟩ := effect_pure_cases ordered
    simp only [effectWindowOutcome_pure] at nextSort ⊢
    exact scratchQuick_window lawful numeric pivot next stable strict validPivot nextSort
  · intro V α _ storage elements lawful numeric pivot compare ordered validPivot
    obtain ⟨less, strict, rfl⟩ := effect_pure_cases ordered
    simp only [effectWindowOutcome_pure]
    apply scratchQuick_window lawful numeric pivot .insertion true strict validPivot
    intro vector keywords lower nonempty upper
    obtain ⟨result, returned, outcome⟩ := insertionSortStable_proven V α storage elements lawful
      numeric pivot (pureCompare less) vector keywords (effectNegTrans_pure strict)
      lower nonempty upper
    exact ⟨result, keywords.scratch, returned,
      (effectWindowOutcome_pure less true _ _ _ _).mp outcome⟩

def entries : List Entry := [
  { id := "sort-insertionsort-stable", juliaFile := "base/sort.jl",
    juliaFns := ["_sort!(v,::InsertionSortAlg,o,kw)"],
    statement := "For every strict weak order and one-based vector storage obeying Base indexing laws, InsertionSort returns the stable sorted permutation of its window and preserves elements outside the window.",
    source := "base/sort.jl:807-821,835-852; InsertionSort docstring",
    status := .proven, prop := ``JuliaLean.Proofs.base.sort.InsertionSortStable,
    thm := some ``insertionSortStable_proven },
  { id := "sort-scratchquicksort-stable", juliaFile := "base/sort.jl",
    juliaFns := ["_sort!(v,::ScratchQuickSort,o,kw)", "partition!"],
    statement := "For every strict weak order and pivot rule selecting within the current window, target-free ScratchQuickSort returns a sorted permutation, preserves outside elements, and is stable when its small-window algorithm is stable, including the default InsertionSort.",
    source := "base/sort.jl:1051-1073,1088-1222; ScratchQuickSort docstring",
    status := .proven, prop := ``JuliaLean.Proofs.base.sort.ScratchQuickSortStable,
    thm := some ``scratchQuickSortStable_proven }
]

end JuliaLean.Proofs.base.sort.LegacyRetirement
