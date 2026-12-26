import JuliaLean.Proofs.Compiler.src.ssair.tarjan.Reducible
import JuliaLean.Proofs.Compiler.src.ssair.tarjan.BoundedNew
import JuliaLean.Proofs.Compiler.src.ssair.tarjan.BoundedKill
import JuliaLean.Proofs.Compiler.src.ssair.tarjan.BoundedKillLarge
import JuliaLean.Proofs.Compiler.src.ssair.tarjan.BoundedCatch
import JuliaLean.Proofs.Compiler.src.ssair.domtree.Props

/-! The bounded checks of `Compiler/src/ssair/tarjan.jl` by kernel evaluation, the open general
statements, and `kill_cfg_edge!`. -/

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
a reachable one (open). -/
def KillEdgeReturns : Prop :=
  ∀ succs zp f t, ValidSimpleCFG succs zp → noDeadEdges (mkBlocks succs zp) = true →
    t ∈ succs.getD (f - 1).toNat [] →
    jmIs (rebuild (mkBlocks succs zp)) (fun r =>
      jmIs (reachKillEdge! r (mkBlocks succs zp) f t) fun _ => true) = true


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


theorem killEdgeSmall_proven : KillEdgeSmall := by
  refine ⟨fun c hc => List.all_eq_true.mp kill_12 c hc, fun c hc => ?_⟩
  simp only [killCFGs, List.mem_append] at hc
  rcases hc with ((h | h) | h) | h
  · exact List.all_eq_true.mp kill_12' c h
  · exact List.all_eq_true.mp kill_3 c h
  · rw [← List.take_append_drop 12 irrLarge, onEntry, List.map_append] at h
    rcases List.mem_append.mp h with h | h
    · exact List.all_eq_true.mp kill_4 c h
    · exact List.all_eq_true.mp kill_5 c h
  · rw [← List.take_append_drop 17 catchCFGs] at h
    rcases List.mem_append.mp h with h | h
    · exact List.all_eq_true.mp kill_6 c h
    · exact List.all_eq_true.mp kill_7 c h

theorem killCfgEdgeSpec_proven : KillCfgEdgeSpec := fun _ _ _ ok h => killCfgEdge_spec ok h

end JuliaLean.Proofs.Compiler.src.ssair.tarjan
