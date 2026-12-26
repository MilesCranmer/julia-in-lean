import JuliaLean.Proofs.Compiler.src.ssair.domtree.Checks

/-!
The properties of `Compiler/src/ssair/domtree.jl` and of the CFG edits of
`Compiler/src/ssair/ir.jl` it relies on. Each property comes twice: over the small CFGs of
`smallCFGs` (proven by exhaustive kernel evaluation, see the `Bounded*` files) and over every
CFG (open). The checks they use are in `Checks.lean`, the definitions in `Spec.lean`.
-/

namespace JuliaLean.Proofs.Compiler.src.ssair.domtree

open JuliaLean.Compiler.ssair

/-- A CFG in the form `compute_basic_blocks` gives (Compiler/src/ssair/ir.jl:109-150), as
successor lists: at least one block, every successor a block, the virtual predecessor on block
1 and possibly on other blocks (catch blocks). Successor lists may repeat a block (an `:enter`
whose catch block is the next block). Predecessor lists are derived in the order of
`mkBlocks`; the dominator code takes a minimum or a set over them, so their order should not
matter, but the general statements below are only about this order. -/
def ValidCFG (succs : List (List Int)) (zp : List Int) : Prop :=
  succs ≠ [] ∧ (∀ l ∈ succs, ∀ x ∈ l, 1 ≤ x ∧ x ≤ succs.length) ∧ 1 ∈ zp ∧
    ∀ z ∈ zp, 1 ≤ z ∧ z ≤ succs.length

/-- As `ValidCFG`, and no successor list repeats a block, which `cfg_delete_edge!` and
`kill_edge!` assume ("Assumes that blocks appear at most once in preds and succs",
Compiler/src/ssair/ir.jl:24). -/
def ValidSimpleCFG (succs : List (List Int)) (zp : List Int) : Prop :=
  ValidCFG succs zp ∧ ∀ l ∈ succs, l.Nodup

/-! ### Over the small CFGs (bounded) -/

def ConstructDomtreeSmall : Prop := ∀ c ∈ smallCFGs, constructOK (mkBlocks c.1 c.2) false = true
def ConstructPostdomtreeSmall : Prop := ∀ c ∈ smallCFGs, constructOK (mkBlocks c.1 c.2) true = true
def InsertEdgeSmall : Prop := ∀ c ∈ smallCFGs, insertOK (mkBlocks c.1 c.2) = true
def DeleteEdgeSoundSmall : Prop := ∀ c ∈ smallCFGs, deleteSoundOK (mkBlocks c.1 c.2) = true
def CompressWorklistSmall : Prop := ∀ c ∈ smallCFGs, compressOK (mkBlocks c.1 c.2) = true
def NaiveIdomsSmall : Prop := ∀ c ∈ smallCFGs, naiveOK (mkBlocks c.1 c.2) = true
def RenameNodesSmall : Prop := ∀ c ∈ smallCFGs, renameOK (mkBlocks c.1 c.2) = true
def KillEdgeSmall : Prop := ∀ c ∈ smallCFGs, killOK (mkBlocks c.1 c.2) = true
def CfgEditSmall : Prop := ∀ c ∈ smallCFGs, cfgEditOK (mkBlocks c.1 c.2) = true
def DeleteEdgeRebuildSmall : Prop := ∀ c ∈ smallCFGs, deleteRebuildAllOK (mkBlocks c.1 c.2) = true
def OnSemiPathSmall : Prop := ∀ c ∈ smallCFGs, onSemiPathAllOK (mkBlocks c.1 c.2) = true
def RenameIdentitySmall : Prop := ∀ c ∈ smallCFGs, renameIdOK (mkBlocks c.1 c.2) = true

/-! ### Over every CFG (open) -/

def ConstructDomtreeAll : Prop :=
  ∀ succs zp, ValidCFG succs zp → constructOK (mkBlocks succs zp) false = true
def ConstructPostdomtreeAll : Prop :=
  ∀ succs zp, ValidCFG succs zp → constructOK (mkBlocks succs zp) true = true
def InsertEdgeAll : Prop :=
  ∀ succs zp, ValidSimpleCFG succs zp → insertOK (mkBlocks succs zp) = true
def DeleteEdgeSoundAll : Prop :=
  ∀ succs zp, ValidSimpleCFG succs zp → deleteSoundOK (mkBlocks succs zp) = true
def CompressWorklistAll : Prop :=
  ∀ succs zp, ValidCFG succs zp → compressOK (mkBlocks succs zp) = true
def NaiveIdomsAll : Prop :=
  ∀ succs zp, ValidCFG succs zp → naiveOK (mkBlocks succs zp) = true
def RenameNodesAll : Prop :=
  ∀ succs zp, ValidCFG succs zp → renameOK (mkBlocks succs zp) = true
def KillEdgeAll : Prop :=
  ∀ succs zp, ValidSimpleCFG succs zp → killOK (mkBlocks succs zp) = true
def CfgEditAll : Prop :=
  ∀ succs zp, ValidSimpleCFG succs zp → cfgEditOK (mkBlocks succs zp) = true

/-- The dynamic edge deletion gives the same tree as a rebuild from scratch, for every edge of
every CFG. -/
def DeleteEdgeMatchesRebuild : Prop :=
  ∀ succs zp f t, ValidSimpleCFG succs zp → t ∈ succs.getD (f - 1).toNat [] →
    deleteRebuildOK (mkBlocks succs zp) f t = true

/-- The test before the partial update of `domtree_delete_edge!` ("Otherwise, any path through this
edge has already passed through `to`", Compiler/src/ssair/domtree.jl:538-539) never skips an
update that is needed: when `f` lies on a semidominator path of `t` (by definition),
`dominates(domtree, t, f)` is false. Before JuliaLang/julia#64518 the test was
`on_semidominator_path(domtree, f, t)`, which could miss such a path. -/
def OnSemiPathComplete : Prop :=
  ∀ succs zp f t, ValidSimpleCFG succs zp → t ∈ succs.getD (f - 1).toNat [] →
    onSemiPathOK (mkBlocks succs zp) f t = true

/-- `rename_nodes!` with the identity renaming (every block kept, unreachable ones too) returns
and leaves `idoms_bb` unchanged, for every CFG. -/
def RenameNodesIdentity : Prop :=
  ∀ succs zp, ValidCFG succs zp →
    renameIdOK (mkBlocks succs zp) = true

/-! ### Refuted -/

/-- `naive_idoms(blocks)` returns (does not throw) for every CFG. -/
def NaiveIdomsReturns : Prop :=
  ∀ succs zp, ValidCFG succs zp → jmIs (naiveIdoms (mkBlocks succs zp) false) (fun _ => true) = true

end JuliaLean.Proofs.Compiler.src.ssair.domtree
