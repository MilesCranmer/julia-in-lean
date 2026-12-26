import JuliaLean.Proofs.Compiler.src.ssair.tarjan.Reducible
import JuliaLean.Proofs.Compiler.src.ssair.tarjan.Checks
import JuliaLean.Proofs.Compiler.src.ssair.domtree.Props

/-! The bounded checks of `Compiler/src/ssair/tarjan.jl` by kernel evaluation, the open general
statements, `kill_cfg_edge!`, and the counterexample with a catch block in an irreducible loop. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.tarjan

open JuliaLean.Compiler.ssair JuliaLean.Proofs.Compiler.src.ssair.domtree

/-- `CFGReachability(cfg, domtree)` gives the right state on `newCFGs`. -/
def NewSmall : Prop := ∀ c ∈ newCFGs, newOK c = true

/-- Any two `kill_edge!` calls are right on the CFGs with 1 or 2 blocks, and any one on the
irreducible CFGs of `killCFGs`. -/
def KillEdgeSmall : Prop :=
  (∀ c ∈ smallCFGs12, killsOK 2 c = true) ∧ ∀ c ∈ killCFGs, killsOK 1 c = true

/-- `NewSmall` for every CFG (open). -/
def NewAll : Prop := ∀ succs zp, ValidCFG succs zp → newOK (succs, zp) = true

/-- `KillEdgeSmall` for every CFG and any number of calls (open for irreducible CFGs). -/
def KillEdgeAll : Prop := ∀ depth succs zp, ValidSimpleCFG succs zp → killsOK depth (succs, zp) = true

/-- `kill_cfg_edge!` deletes one edge from both lists, and nothing else. -/
def KillCfgEdgeSpec : Prop :=
  ∀ (blocks : Blocks) (f t : Int), CFGOk blocks → Edge blocks f t →
    ∃ blocks', killCfgEdge! blocks f t = .ok blocks' ∧ blocks'.size = blocks.size ∧
      CFGOk blocks' ∧ ∀ x y, Edge blocks' x y ↔ Edge blocks x y ∧ ¬ (x = f ∧ y = t)

/-- `kill_edge!` returns for every edge of every CFG whose unreachable blocks have no edge into
a reachable one. -/
def KillEdgeReturns : Prop :=
  ∀ succs zp f t, ValidSimpleCFG succs zp → noDeadEdges (mkBlocks succs zp) = true →
    t ∈ succs.getD (f - 1).toNat [] →
    jmIs (rebuild (mkBlocks succs zp)) (fun r =>
      jmIs (reachKillEdge! r (mkBlocks succs zp) f t) fun _ => true) = true

theorem new_1 : (smallCFGs12 ++ slice3 [2]).all newOK = true := by decide +kernel
theorem new_2 : (slice3 [2, 3] ++ lower3).all newOK = true := by decide +kernel
theorem new_3 : (branchCFGs ++ onEntry irr3 ++ onEntry irrLarge).all newOK = true := by decide +kernel

theorem newSmall_proven : NewSmall := by
  intro c hc
  simp only [newCFGs, List.mem_append] at hc
  rcases hc with (((((h | h) | h) | h) | h) | h) | h
  · exact List.all_eq_true.mp new_1 c (List.mem_append_left _ h)
  · exact List.all_eq_true.mp new_1 c (List.mem_append_right _ h)
  · exact List.all_eq_true.mp new_2 c (List.mem_append_left _ h)
  · exact List.all_eq_true.mp new_2 c (List.mem_append_right _ h)
  · exact List.all_eq_true.mp new_3 c (List.mem_append_left _ (List.mem_append_left _ h))
  · exact List.all_eq_true.mp new_3 c (List.mem_append_left _ (List.mem_append_right _ h))
  · exact List.all_eq_true.mp new_3 c (List.mem_append_right _ h)

theorem kill_12 : smallCFGs12.all (killsOK 2) = true := by decide +kernel
theorem kill_12' : smallCFGs12.all (killsOK 1) = true := by decide +kernel
theorem kill_3 : (onEntry irr3).all (killsOK 1) = true := by decide +kernel
theorem kill_4 : (onEntry (irrLarge.take 12)).all (killsOK 1) = true := by decide +kernel
theorem kill_5 : (onEntry (irrLarge.drop 12)).all (killsOK 1) = true := by decide +kernel

theorem killEdgeSmall_proven : KillEdgeSmall := by
  refine ⟨fun c hc => List.all_eq_true.mp kill_12 c hc, fun c hc => ?_⟩
  simp only [killCFGs, List.mem_append] at hc
  rcases hc with (h | h) | h
  · exact List.all_eq_true.mp kill_12' c h
  · exact List.all_eq_true.mp kill_3 c h
  · rw [← List.take_append_drop 12 irrLarge, onEntry, List.map_append] at h
    rcases List.mem_append.mp h with h | h
    · exact List.all_eq_true.mp kill_4 c h
    · exact List.all_eq_true.mp kill_5 c h

theorem killCfgEdgeSpec_proven : KillCfgEdgeSpec := fun _ _ _ ok h => killCfgEdge_spec ok h

/-- Block 1 enters the loop {2, 3, 4} at 2 and at 3, and 4 is the catch block of an `:enter` at
the end of 2. -/
def catchCex : List (List Int) := [[3, 2], [4, 3], [2, 5], [3], []]

/-- `kill_edge!(1, 2)` recomputes the loop, and `_bb_externally_reachable` reads `scc[0]` for the
virtual predecessor of block 4. -/
theorem catchCex_throws :
    (match rebuild (mkBlocks catchCex [1, 4]) with
     | .ok r => match reachKillEdge! r (mkBlocks catchCex [1, 4]) 1 2 with
       | .error e => e == "julia:BoundsError"
       | .ok _ => false
     | .error _ => false) = true := by decide +kernel

theorem killEdgeReturns_refuted : ¬ KillEdgeReturns := by
  intro h
  have hv : ValidSimpleCFG catchCex [1, 4] := by unfold ValidSimpleCFG ValidCFG; decide +kernel
  have := h catchCex [1, 4] 1 2 hv (by decide +kernel) (by decide +kernel)
  have hf : jmIs (rebuild (mkBlocks catchCex [1, 4])) (fun r =>
      jmIs (reachKillEdge! r (mkBlocks catchCex [1, 4]) 1 2) fun _ => true) = false := by decide +kernel
  rw [hf] at this
  exact Bool.false_ne_true this

end JuliaLean.Proofs.Compiler.src.ssair.tarjan
