import JuliaLean.Compiler.src.ssair.tarjan
import JuliaLean.Proofs.Compiler.src.inferencestate.TryCatchTerm

/-!
Reachability and dominance by paths, and the general statement about `kill_edge!` on reducible
CFGs. The definitions do not use any function of `Compiler/src/ssair/tarjan.jl`.
-/

namespace JuliaLean.Proofs.Compiler.src.ssair.tarjan

open JuliaLean.Compiler.ssair JuliaLean.Proofs.Compiler.src.inferencestate

/-- The predecessor list of block `y`. -/
def predsAt (blocks : Blocks) (y : Int) : List Int :=
  ((at? blocks y).map (·.preds.toList)).getD []

/-- The successor list of block `x`. -/
def succsAt (blocks : Blocks) (x : Int) : List Int :=
  ((at? blocks x).map (·.succs.toList)).getD []

/-- The edges between real blocks. The virtual predecessor 0 is not a block. -/
def Edge (blocks : Blocks) (x y : Int) : Prop := x ≠ 0 ∧ x ∈ predsAt blocks y

/-- A path over the edges `E` leads from block 1 to the block. -/
inductive Path (E : Int → Int → Prop) : Int → Prop
  | start : Path E 1
  | step {x y} : Path E x → E x y → Path E y

/-- Every path from block 1 to `b` goes through `a`. -/
def Dom (E : Int → Int → Prop) (a b : Int) : Prop :=
  a = 1 ∨ ¬ Path (fun x y => E x y ∧ y ≠ a) b

/-- Predecessor and successor lists say the same, name blocks, and have no repeated block
(`cfg_delete_edge!` assumes that too). -/
structure CFGOk (blocks : Blocks) : Prop where
  nonempty : 1 ≤ blocks.size
  match_ : ∀ x y, x ≠ 0 → (y ∈ succsAt blocks x ↔ x ∈ predsAt blocks y)
  nodupP : ∀ y, (predsAt blocks y).Nodup
  nodupS : ∀ x, (succsAt blocks x).Nodup

/-- `dominates(domtree, a, b)` answers dominance in the CFG with the edges `E`. -/
def DomtreeOK (E : Int → Int → Prop) (dt : GenericDomTree) : Prop :=
  ∀ a b, Path E a → Path E b → ∃ r, dominates dt a b = .ok r ∧ (r = true ↔ Dom E a b)

/-- The CFG is reducible: the blocks can be numbered so that the number grows along every edge
that does not lead back to a dominator of its source. -/
def Reducible (E : Int → Int → Prop) : Prop :=
  ∃ rank : Int → Nat, ∀ x y, Path E x → E x y → ¬ Dom E y x → rank x < rank y

/-- The state `CFGReachability(cfg, domtree)` gives for a reducible CFG: `scc[b]` is 0 exactly for
the unreachable blocks, and no reachable block is in an irreducible loop. -/
structure StateOK (blocks : Blocks) (reach : CFGReachability) : Prop where
  size : reach.scc.size = blocks.size
  live : ∀ b s, at? reach.scc b = some s → (s ≠ 0 ↔ Path (Edge blocks) b)
  loops : ∀ b, Path (Edge blocks) b → at? reach.irreducible b = some (some false)
  idle : reach.worklist = #[]

/-- A sequence of calls `kill_edge!(reach, cfg, from, to)`. -/
def killAll (blocks : Blocks) (reach : CFGReachability) : List (Int × Int) → JM (Blocks × CFGReachability)
  | [] => pure (blocks, reach)
  | (f, t) :: ks => do
    let s ← reachKillEdge! reach blocks f t
    killAll s.blocks s.reach ks

/-- After any sequence of `kill_edge!` calls for distinct edges of a reducible CFG, in any order,
no call has failed, and `bb_unreachable(b)` is true exactly when no path from block 1 leads to `b`
over the edges that are left. No edge may lead from an unreachable block to a reachable one, and
the domtree must be right for the CFG at the start; both hold for the IR of irinterp. -/
def KillEdgesReducible : Prop :=
  ∀ (blocks : Blocks) (reach : CFGReachability) (ks : List (Int × Int)),
    CFGOk blocks → StateOK blocks reach → DomtreeOK (Edge blocks) reach.domtree →
    Reducible (Edge blocks) →
    (∀ x y, Edge blocks x y → Path (Edge blocks) y → Path (Edge blocks) x) →
    ks.Nodup → (∀ k ∈ ks, Edge blocks k.1 k.2) →
    ∃ blocks' reach', killAll blocks reach ks = .ok (blocks', reach') ∧
      ∀ b : Int, 1 ≤ b → b ≤ blocks.size → ∃ r, reachUnreachable reach' b = .ok r ∧
        (r = true ↔ ¬ Path (fun x y => Edge blocks x y ∧ (x, y) ∉ ks) b)

end JuliaLean.Proofs.Compiler.src.ssair.tarjan
