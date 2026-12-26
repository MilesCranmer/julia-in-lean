import JuliaLean.Compiler.src.ssair.tarjan
import JuliaLean.Proofs.Compiler.src.ssair.domtree.Checks

/-!
Reference definitions and Boolean checks for `Compiler/src/ssair/tarjan.jl`: reachability from
block 1, the strongly connected components of the CFG without its back edges, and the CFG that is
left when an edge is deleted. They use plain graph searches and none of the model's functions.
-/

namespace JuliaLean.Proofs.Compiler.src.ssair.tarjan

open JuliaLean.Compiler.ssair JuliaLean.Proofs.Compiler.src.ssair.domtree

/-- The successors of `x`. -/
def succsOf (blocks : Blocks) (x : Int) : List Int := specEdges blocks false x

/-- The blocks reachable from block 1. -/
def liveBlocks (blocks : Blocks) : List Int := reachAvoid blocks false (-1)

/-- The forward edges out of `x`: those that do not lead to a dominator of `x`. `I` holds the
dominance, by definition, of the CFG the domtree was built for. -/
def fwdEdges (I : DomInfo) (blocks : Blocks) (x : Int) : List Int :=
  (succsOf blocks x).filter fun y => !I.dom y x

/-- `reach` is right for `blocks`:

* `bb_unreachable` is true exactly for the blocks that no path from block 1 reaches;
* two reachable blocks have the same `scc` exactly when each reaches the other over forward edges,
  and `scc` is the number of a block of that component;
* `irreducible` is true exactly for the blocks of a component with more than one block. -/
def reachOK (I : DomInfo) (blocks : Blocks) (reach : CFGReachability) : Bool :=
  let ids := blockIds blocks
  let live := liveBlocks blocks
  let fwd := live.map fun a => (a, layers (fwdEdges I blocks) (-1) (blocks.size + 1) [a])
  let same := fun a b => (fwd.find? (·.1 == a)).any (·.2.contains b) &&
    (fwd.find? (·.1 == b)).any (·.2.contains a)
  let scc := fun (b : Int) => reach.scc.getD (b - 1).toNat (-7)
  reach.scc.size == blocks.size && reach.irreducible.size == blocks.size &&
  reach.worklist.isEmpty && reach.stack.isEmpty &&
  ids.all (fun b => jmIs (reachUnreachable reach b) (· == !live.contains b)) &&
  live.all fun a =>
    live.contains (scc a) && same a (scc a) &&
    live.all (fun b => (scc a == scc b) == same a b) &&
    jmIs (bbInIrreducibleLoop reach a) (· == live.any fun b => b != a && same a b)

/-- The successor lists after deleting `f -> t` and then every edge out of a block that this
makes unreachable. -/
def prune (blocks : Blocks) (f t : Int) : List (List Int) :=
  let before := liveBlocks blocks
  let cut := (blockIds blocks).map fun b =>
    if b == f then (succsOf blocks b).erase t else succsOf blocks b
  let live := layers (fun x => cut.getD (x - 1).toNat []) (-1) (blocks.size + 1) [1]
  (blockIds blocks).map fun b => if live.contains b || !before.contains b then cut.getD (b - 1).toNat [] else []

/-- `CFGReachability` built from scratch for `blocks`. -/
def rebuild (blocks : Blocks) : JM CFGReachability := do
  CFGReachability.new blocks (← constructDomtree blocks)

/-- `kill_edge!(f, t)` returns, and then

* the CFG is `prune blocks f t`, with the predecessor lists that belong to it;
* `block_callback` ran once for every block that became unreachable, and for no other one;
* the state is right (`reachOK`).

If `f` is unreachable, nothing changes.

With `depth` > 0 the same holds after a second deletion of any edge, and so on. -/
def killOK (I : DomInfo) (catches : List Int) : Nat → Blocks → CFGReachability → Bool
  | 0, _, _ => true
  | depth + 1, blocks, reach =>
    (blockIds blocks).all fun f => (succsOf blocks f).all fun t =>
      jmIs (reachKillEdge! reach blocks f t) fun s =>
        if !(liveBlocks blocks).contains f then
          s.blocks == blocks && s.reach == reach && s.log.isEmpty else
        let want := prune blocks f t
        let gone := (blockIds blocks).filter fun b =>
          (liveBlocks blocks).contains b && !(liveBlocks s.blocks).contains b
        s.blocks.toList.map (·.succs.toList) == want &&
        s.blocks.toList.map (isortInt ·.preds.toList) ==
          (mkBlocks want catches).toList.map (·.preds.toList) &&
        isortInt (s.log.toList.filterMap fun | .block b => some b | .edge _ _ => none) == gone &&
        reachOK I s.blocks s.reach &&
        killOK I catches depth s.blocks s.reach

/-- No edge leads from an unreachable block to a reachable one. -/
def noDeadEdges (blocks : Blocks) : Bool :=
  let live := liveBlocks blocks
  (blockIds blocks).all fun b => live.contains b || (succsOf blocks b).all fun t => !live.contains t

/-- No catch block (a block other than 1 with the virtual predecessor 0) is in an irreducible
loop. -/
def catchesOK (I : DomInfo) (blocks : Blocks) (catches : List Int) : Bool :=
  catches.all fun c => c == 1 || !(liveBlocks blocks).contains c ||
    (liveBlocks blocks).all fun b => b == c ||
      !((layers (fwdEdges I blocks) (-1) (blocks.size + 1) [c]).contains b &&
        (layers (fwdEdges I blocks) (-1) (blocks.size + 1) [b]).contains c)

/-- `CFGReachability(cfg, domtree)` returns the right state. -/
def newOK (c : List (List Int) × List Int) : Bool :=
  let blocks := mkBlocks c.1 c.2
  jmIs (rebuild blocks) (reachOK (domInfo blocks false) blocks)

/-- Every sequence of `depth` deletions is right, if the CFG has what `kill_edge!` needs. -/
def killsOK (depth : Nat) (c : List (List Int) × List Int) : Bool :=
  let blocks := mkBlocks c.1 c.2
  let I := domInfo blocks false
  !noDeadEdges blocks || !catchesOK I blocks c.2 ||
    jmIs (rebuild blocks) (killOK I c.2 depth blocks)

/-- CFGs of 4 to 6 blocks with irreducible loops, found with a search on the real functions. For
each, some `kill_edge!` runs `tarjan!`, and among them it splits a component, makes a part of one
unreachable, and proves a block reachable that it first took for unreachable (the action of
`scan_subgraph!` in `tarjan!`). -/
def irrLarge : List (List (List Int)) :=
  [[[4, 3], [3], [4], [2]], [[4], [3], [3, 2], [3, 2]], [[4, 2], [4, 3], [2], [2]],
   [[2, 3], [3, 4], [2, 3], [2, 4]], [[3, 2], [3, 4], [2], [3, 2]], [[4, 3], [4], [4, 2], [3]],
   [[2, 4], [4], [2], [4, 3]], [[3, 4], [1, 4], [2], [4, 3]],
   [[3, 4], [3, 5], [4], [2, 3], [4]], [[4, 3], [3, 1], [5], [3, 1], [4, 2]],
   [[2, 4], [3], [5], [1, 2], [4]], [[4, 2], [4], [2, 4], [5, 4], [3]],
   [[2, 3], [4], [5, 2], [5, 3], [4]], [[2, 4], [5], [2, 1], [5], [3, 4]],
   [[3, 2], [5], [5], [2], [4, 3]], [[5, 2], [3], [4, 5], [2], [4]],
   [[3, 5], [4, 3], [3, 4], [5], [2]],
   [[5, 2], [6], [4, 2], [3, 6], [5, 6], [3, 2]], [[4], [5, 3], [6], [3, 6], [2, 4], [3, 2]]]

/-- The 3-block CFGs with an irreducible loop: block 1 branches to 2 and 3, which reach each
other; with every choice of the other edges of 2 and 3, and both orders of the branch. -/
def irr3 : List (List (List Int)) :=
  [[2, 3], [3, 2]].flatMap fun a => [[3], [1, 3], [2, 3], [1, 2, 3]].flatMap fun b =>
    [[2], [1, 2], [2, 3], [1, 2, 3]].map fun c => [a, b, c]

def onEntry (l : List (List (List Int))) : List (List (List Int) × List Int) := l.map (·, [1])

/-- The CFGs of the check of `CFGReachability(cfg, domtree)`: every CFG with 1 or 2 blocks, the
3-block CFGs whose block 1 goes on to 2 or to 2 and 3, `lower3`, `branchCFGs`, and the two lists
above. -/
def newCFGs : List (List (List Int) × List Int) :=
  smallCFGs12 ++ slice3 [2] ++ slice3 [2, 3] ++ lower3 ++ branchCFGs ++ onEntry irr3 ++
    onEntry irrLarge

/-- The CFGs of the check of `kill_edge!`: every CFG with 1 or 2 blocks and the irreducible ones
above. The reducible case is proven for all CFGs. -/
def killCFGs : List (List (List Int) × List Int) :=
  smallCFGs12 ++ onEntry irr3 ++ onEntry irrLarge

end JuliaLean.Proofs.Compiler.src.ssair.tarjan
