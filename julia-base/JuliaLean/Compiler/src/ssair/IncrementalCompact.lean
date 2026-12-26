import JuliaLean.Compiler.src.ssair.IRCode

/-!
Source-mirrored model of `IncrementalCompact` (`Compiler/src/ssair/ir.jl`), the data structure with
which every optimizer pass rewrites IR, over the statements of `IRCode.lean`:
`compute_basic_blocks`, `CFGTransformState!`, the constructor for whole-function compaction, the
insertion, deletion and replacement of statements while compacting, the use counts, `process_node!`,
`kill_edge_terminator!`, `iterate_compact`, `finish` and `compact!`, and `dominates_ssa`.

Modelling choices (see also `IRCode.lean`):

* `Compact` is a value, and every function is a state transformer (`CM`). A Julia exception is
  `julia:<Exception>` and loses the state.
* Julia shares vectors between places. The model stores each vector once:
  - The `preds` and `succs` of the blocks of `compact.ir.cfg` are those of `result_bbs`. The
    vector of blocks is shared too when all blocks are reachable or CFG transforms are disabled
    (`sharedBBs`). Then `finish_current_bb!` also changes the ranges in `compact.ir.cfg`.
  - `bb_rename_pred` and `bb_rename_succ` are one vector, except in the state that
    `cfg_simplify!` makes (`sharedRename`).
* Julia rewrites the operands of an `Expr` and the edges of a `PhiNode` in place, so the old
  statement in `compact.ir` changes too. The model leaves it alone. The two differ only for a
  program that reads or replaces a new node that is already compacted, by its `OldSSAValue`. A program that puts one `Expr` object into the IR twice is not modelled.
* `result.stmt` starts with unassigned slots. `result` has `none` for such a slot. Its flag and line
  are 0, as `InstructionStream(len)` and `resize!` set them.
* `pending_perm` is the heap of `slot2ssa.lean` with entries `(idx, -pos)`, because that heap is
  ordered by the negated second number.

Left out:

* The constructor for inlining, which shares a parent's `result`, and the two offsets of
  `just_fixup!` that only inlining passes.
* `recompute_newinst_flag` for a new instruction without flags (see `NewInstruction`).
* The statements `GlobalRef` and `BindingPartition` of `process_node!`.
* The callbacks of `simple_dce!`, and the check that `should_check_ssa_counts()` turns on, which
  is `oracleCheck`.
-/

namespace JuliaLean.Compiler.ssair.IR

open JuliaLean.Compiler.Optimize

/-! ## `compute_basic_blocks` -/

/-- `basic_blocks_starts(stmts)`: the `BitSet` is a sorted list. The destinations of jumps and
the edges of φ-nodes are statement numbers here.

Julia source: Compiler/src/ssair/ir.jl:46-95 @ 66a914b83c971861d1ff169732955a965a517586
```julia
@inline function basic_blocks_starts(stmts::Vector{Any})
    jump_dests = BitSet()
    push!(jump_dests, 1) # function entry point
    phis_start = 1 # with only φ-nodes and deleted statements (`nothing`) from here to `idx`
    # First go through and compute jump destinations
    for idx in 1:length(stmts)
        stmt = stmts[idx]
        # Terminators
        if isa(stmt, GotoIfNot)
            push!(jump_dests, idx+1)
            push!(jump_dests, stmt.dest)
        elseif isa(stmt, ReturnNode)
            idx < length(stmts) && push!(jump_dests, idx+1)
        elseif isa(stmt, GotoNode)
            # This is a fake dest to force the next stmt to start a bb
            idx < length(stmts) && push!(jump_dests, idx+1)
            push!(jump_dests, stmt.label)
        elseif isa(stmt, EnterNode)
            # :enter starts/ends a BB
            push!(jump_dests, idx)
            push!(jump_dests, idx+1)
            # The catch block is a jump dest
            if stmt.catch_dest != 0
                push!(jump_dests, stmt.catch_dest)
            end
        elseif isa(stmt, Expr)
            if stmt.head === :leave
                # :leave terminates a BB
                push!(jump_dests, idx+1)
            end
        end
        if isa(stmt, PhiNode)
            # An edge names the last statement of its block. If that block falls through, nothing
            # else shows where the block of the φ-node starts.
            for edge in stmt.edges
                phis_start <= edge+1 <= idx && push!(jump_dests, Int(edge)+1)
            end
        elseif stmt !== nothing
            phis_start = idx+1
        end
    end
    # and add one more basic block start after the last statement
    for i = length(stmts):-1:1
        if stmts[i] !== nothing
            push!(jump_dests, i+1)
            break
        end
    end
    return jump_dests
end
```
-/
def basicBlocksStarts (stmts : Array Stmt) : JM (List Int) := do
  let n : Int := stmts.size
  let (dests, _) ← (irange 1 n).foldlM (init := (([1] : List Int), (1 : Int))) fun (dests, phisStart) idx => do
    let stmt ← aget stmts idx
    let dests := match stmt with
      | .gotoifnot _ dest => bsInsert dest (bsInsert (idx + 1) dests)
      | .ret _ => if idx < n then bsInsert (idx + 1) dests else dests
      | .goto label => bsInsert label (if idx < n then bsInsert (idx + 1) dests else dests)
      | .enter catchDest _ =>
        let dests := bsInsert (idx + 1) (bsInsert idx dests)
        if catchDest != 0 then bsInsert catchDest dests else dests
      | .leave _ => bsInsert (idx + 1) dests
      | _ => dests
    return match stmt with
      | .phi edges _ => (edges.foldl (fun dests edge =>
          if phisStart ≤ edge + 1 ∧ edge + 1 ≤ idx then bsInsert (edge + 1) dests else dests) dests, phisStart)
      | s => (dests, if s.isNothing then phisStart else idx + 1)
  match (irange 1 n).reverse.find? fun i => !(stmts.getD (i - 1).toNat .nothing).isNothing with
  | some i => return bsInsert (i + 1) dests
  | none => return dests

/-- `push!(blocks[i].preds, p)`. -/
def pushPred (blocks : Array SBlock) (i p : Int) : JM (Array SBlock) := do
  let b ← aget blocks i
  aset blocks i { b with preds := b.preds.push p }

/-- `push!(blocks[i].succs, s)`. -/
def pushSucc (blocks : Array SBlock) (i s : Int) : JM (Array SBlock) := do
  let b ← aget blocks i
  aset blocks i { b with succs := b.succs.push s }

/-- `compute_basic_blocks(stmts)`

Julia source: Compiler/src/ssair/ir.jl:97-153 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function compute_basic_blocks(stmts::Vector{Any})
    # Compute ranges
    bb_starts = basic_blocks_starts(stmts) # ::BitSet and already sorted
    pop!(bb_starts, 1)
    basic_block_index = Int[bb for bb in bb_starts]
    blocks = Vector{BasicBlock}(undef, length(basic_block_index))
    let first = 1
        for (i, last) in enumerate(basic_block_index)
            blocks[i] = BasicBlock(StmtRange(first, last - 1))
            first = last
        end
    end
    # Compute successors/predecessors
    for (num, b) in enumerate(blocks)
        if b.stmts.start == 1
            push!(b.preds, 0) # the entry block has a virtual predecessor
        end
        terminator = stmts[last(b.stmts)]
        if isa(terminator, ReturnNode)
            # return never has any successors
            continue
        end
        if isa(terminator, GotoNode)
            block′ = block_for_inst(basic_block_index, terminator.label)
            push!(blocks[block′].preds, num)
            push!(b.succs, block′)
            continue
        end
        # Conditional Branch
        if isa(terminator, GotoIfNot)
            block′ = block_for_inst(basic_block_index, terminator.dest)
            if block′ == num + 1
                # This GotoIfNot acts like a noop - treat it as such.
                # We will drop it during SSA renaming
            else
                push!(blocks[block′].preds, num)
                push!(b.succs, block′)
            end
        elseif isa(terminator, EnterNode)
            # :enter gets a virtual edge to the exception handler and
            # the exception handler gets a virtual edge from outside
            # the function.
            if terminator.catch_dest != 0
                block′ = block_for_inst(basic_block_index, terminator.catch_dest)
                push!(blocks[block′].preds, num)
                push!(blocks[block′].preds, 0)
                push!(b.succs, block′)
            end
        end
        # statement fall-through
        if num + 1 <= length(blocks)
            push!(blocks[num + 1].preds, num)
            push!(b.succs, num + 1)
        end
    end
    return CFG(blocks, basic_block_index)
end
```
-/
def computeBasicBlocks (stmts : Array Stmt) : JM SCFG := do
  let starts ← basicBlocksStarts stmts
  let index := (starts.erase 1).toArray
  let (blocks, _) := index.foldl (init := ((#[] : Array SBlock), (1 : Int))) fun (bs, first) last =>
    (bs.push ⟨first, last - 1, #[], #[]⟩, last)
  let nblocks : Int := blocks.size
  let blocks ← (irange 1 nblocks).foldlM (init := blocks) fun blocks num => do
    let b ← aget blocks num
    let blocks ← if b.first == 1 then pushPred blocks num 0 else pure blocks
    let fallThrough := fun blocks => do
      if num + 1 ≤ nblocks then pushSucc (← pushPred blocks (num + 1) num) num (num + 1)
      else pure blocks
    match ← aget stmts b.last with
    | .ret _ => pure blocks
    | .goto label => do
      let b' ← searchsortedfirstLe index label
      pushSucc (← pushPred blocks b' num) num b'
    | .gotoifnot _ dest => do
      let b' ← searchsortedfirstLe index dest
      if b' == num + 1 then fallThrough blocks
      else fallThrough (← pushSucc (← pushPred blocks b' num) num b')
    | .enter catchDest _ =>
      if catchDest != 0 then do
        let b' ← searchsortedfirstLe index catchDest
        fallThrough (← pushSucc (← pushPred (← pushPred blocks b' num) b' 0) num b')
      else fallThrough blocks
    | _ => fallThrough blocks
  return { blocks, index }

/-- The statement part of `inflate_ir!`: jumps and φ-node edges name blocks instead of statements.

Julia source: Compiler/src/ssair/legacy.jl:25-41 @ 66a914b83c971861d1ff169732955a965a517586
```julia
    for i = 1:length(code)
        stmt = code[i]
        # Translate statement edges to bb_edges
        if isa(stmt, GotoNode)
            code[i] = GotoNode(block_for_inst(cfg, stmt.label))
        elseif isa(stmt, GotoIfNot)
            code[i] = GotoIfNot(stmt.cond, block_for_inst(cfg, stmt.dest))
        elseif isa(stmt, PhiNode)
            code[i] = PhiNode(Int32[block_for_inst(cfg, Int(edge)) for edge in stmt.edges], stmt.values)
        elseif isa(stmt, EnterNode)
            code[i] = EnterNode(stmt, stmt.catch_dest == 0 ? 0 : block_for_inst(cfg, stmt.catch_dest))
        end
    end
    nstmts = length(code)
    ssavaluetypes = ci.ssavaluetypes
    if !isa(ssavaluetypes, Vector{Any})
        ssavaluetypes = Any[ Any for _ = 1:ssavaluetypes::Int ]
```
-/
def inflate (code : Array Inst) (argtypes : Array Ty) : JM IRCode := do
  let cfg ← computeBasicBlocks (code.map (·.stmt))
  let stmts ← code.mapM fun i => do
    let s ← match i.stmt with
      | .goto label => return { i with stmt := .goto (← blockForInst cfg label) }
      | .gotoifnot c dest => pure (.gotoifnot c (← blockForInst cfg dest))
      | .phi edges values => pure (.phi (← edges.mapM (blockForInst cfg)) values)
      | .enter d s => pure (.enter (← if d == 0 then pure 0 else blockForInst cfg d) s)
      | s => pure s
    return { i with stmt := s }
  return { stmts, argtypes, cfg }

/-! ## The state -/

/-- An entry of `ssa_rename`: the value that replaces the old SSA value, and whether it is wrapped
in `Refined`.

Julia source: Compiler/src/ssair/ir.jl:1588-1591 @ 66a914b83c971861d1ff169732955a965a517586
```julia
struct Refined
    val::Any
    Refined(@nospecialize(val)) = new(val)
end
```
-/
structure Rename where
  val : Opnd
  refined : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- `struct CFGTransformState`. The `domtree_cache` is scratch space. With `sharedRename`,
`renamePred` is not used.

Julia source: Compiler/src/ssair/ir.jl:803-813 @ 66a914b83c971861d1ff169732955a965a517586
```julia
struct CFGTransformState
    cfg_transforms_enabled::Bool
    fold_constant_branches::Bool
    result_bbs::Vector{BasicBlock}
    bb_rename_pred::Vector{Int}
    bb_rename_succ::Vector{Int}
    domtree::Union{Nothing, DomTree}
    # Scratch buffers reused for the in-place domtree updates performed while
    # killing edges. Non-`nothing` exactly when `domtree` is.
    domtree_cache::Union{Nothing, DomTreeCache}
end
```
-/
structure CFGTransformState where
  enabled : Bool
  foldConstantBranches : Bool
  resultBBs : Array SBlock
  renamePred : Array Int
  renameSucc : Array Int
  domtree : Option GenericDomTree
  /-- `bb_rename_pred === bb_rename_succ`. -/
  sharedRename : Bool := true
  /-- `result_bbs === compact.ir.cfg.blocks`. -/
  sharedBBs : Bool
  deriving Inhabited

/-- `bb_rename_pred`. -/
def CFGTransformState.pred (t : CFGTransformState) : Array Int :=
  if t.sharedRename then t.renameSucc else t.renamePred

/-- `CFGTransformState!(blocks, allow_cfg_transforms)`

Julia source: Compiler/src/ssair/ir.jl:815-865 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# N.B.: Takes ownership of the CFG array
function CFGTransformState!(blocks::Vector{BasicBlock}, allow_cfg_transforms::Bool=false)
    if allow_cfg_transforms
        bb_rename = Vector{Int}(undef, length(blocks))
        cur_bb = 1
        dfs = DFS(blocks)
        for i = 1:length(bb_rename)
            if i != 1 && dfs.to_pre[i] == 0 # if i is unreachable
                bb_rename[i] = -1
            else
                bb_rename[i] = cur_bb
                cur_bb += 1
            end
        end
        for i = 1:length(bb_rename)
            bb_rename[i] == -1 && continue
            preds, succs = blocks[i].preds, blocks[i].succs
            # Rename preds
            for j = 1:length(preds)
                if preds[j] != 0
                    preds[j] = bb_rename[preds[j]]
                end
            end
            # Dead blocks get removed from the predecessor list
            filter!(x::Int->x≠-1, preds)
            # Rename succs
            for j = 1:length(succs)
                succs[j] = bb_rename[succs[j]]
            end
        end
        if cur_bb - 1 == length(blocks)
            # Every block is reachable, so the renaming is the identity: keep the array
            result_bbs = blocks
        else
            let blocks = blocks, bb_rename = bb_rename
                result_bbs = BasicBlock[blocks[i] for i = 1:length(blocks) if bb_rename[i] != -1]
            end
        end
        # Reuse the same cache for the initial construction and any later
        # in-place updates while killing edges during compaction.
        domtree_cache = DomTreeCache()
        # TODO: This could be done by just renaming the domtree
        domtree = construct_domtree(result_bbs; cache=domtree_cache)
    else
        bb_rename = Vector{Int}()
        result_bbs = blocks
        domtree = nothing
        domtree_cache = nothing
    end
    return CFGTransformState(allow_cfg_transforms, allow_cfg_transforms, result_bbs, bb_rename, bb_rename, domtree, domtree_cache)
end
```
-/
def CFGTransformState.make (blocks : Array SBlock) (allow : Bool := false) : JM CFGTransformState := do
  if !allow then
    return { enabled := false, foldConstantBranches := false, resultBBs := blocks,
             renamePred := #[], renameSucc := #[], domtree := none, sharedBBs := true }
  let n : Int := blocks.size
  let dfs ← DFS (SCFG.domBlocks { blocks, index := #[] })
  let (rename, curBB) ← (irange 1 n).foldlM (init := ((#[] : Array Int), (1 : Int))) fun (r, cur) i => do
    if i != 1 && (← aget dfs.toPre i) == 0 then return (r.push (-1), cur)
    else return (r.push cur, cur + 1)
  let blocks ← (irange 1 n).foldlM (init := blocks) fun blocks i => do
    if (← aget rename i) == -1 then return blocks
    let b ← aget blocks i
    let preds ← b.preds.mapM fun p => if p != 0 then aget rename p else pure p
    let succs ← b.succs.mapM (aget rename)
    aset blocks i { b with preds := preds.filter (· != -1), succs }
  let all := curBB - 1 == n
  let resultBBs := if all then blocks else
    ((blocks.zip rename).filter fun (_, r) => r != -1).map (·.1)
  let domtree ← constructDomtree (SCFG.domBlocks { blocks := resultBBs, index := #[] })
  return { enabled := true, foldConstantBranches := true, resultBBs, renamePred := #[],
           renameSucc := rename, domtree := some domtree, sharedBBs := all }

/-- `mutable struct IncrementalCompact`

Julia source: Compiler/src/ssair/ir.jl:867-889 @ 66a914b83c971861d1ff169732955a965a517586
```julia
mutable struct IncrementalCompact
    ir::IRCode
    result::InstructionStream

    cfg_transform::CFGTransformState
    ssa_rename::Vector{Any}

    used_ssas::Vector{Int}
    late_fixup::Vector{Int}
    perm::Vector{Int}
    new_nodes_idx::Int
    # This supports insertion while compacting
    new_new_nodes::NewNodeStream  # New nodes that were before the compaction point at insertion time
    new_new_used_ssas::Vector{Int}
    pending_nodes::NewNodeStream  # New nodes that were after the compaction point at insertion time
    pending_perm::Vector{Int} # pending_nodes.info[pending_perm] is in min-heap order by pos

    # State
    idx::Int
    result_idx::Int
    active_bb::Int
    active_result_bb::Int
    renamed_new_nodes::Bool
```
-/
structure Compact where
  ir : IRCode
  result : Array (Option Inst)
  cfg : CFGTransformState
  ssaRename : Array Rename
  usedSsas : Array Int
  lateFixup : Array Int := #[]
  perm : Array Int
  newNodesIdx : Int := 1
  newNewNodes : Array NewInst := #[]
  newNewUsedSsas : Array Int := #[]
  pendingNodes : Array NewInst := #[]
  /-- A heap of `(idx, -pos)`. -/
  pendingPerm : Array (Int × Int) := #[]
  idx : Int := 1
  resultIdx : Int := 1
  activeBB : Int := 1
  activeResultBB : Int := 1
  renamedNewNodes : Bool := false
  deriving Inhabited

/-- State transformers of a `Compact`. -/
abbrev CM := StateT Compact JM

/-- `new_node_order(info, stmt, idx)`. The middle component is a `Bool` in Julia.

Julia source: Compiler/src/ssair/ir.jl:411-418 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Sort key giving the order in which the new nodes of an `IRCode` are placed when materialized:
# by position, with `attach_after` nodes after the statement at that position,
# and by insertion index `idx` among nodes with the same position. But a `PhiNode` goes
# before the other nodes with its position, even if it was inserted later, because it has
# to be at the start of its block. (This is not done for the `pending_nodes` of an
# `IncrementalCompact`.)
new_node_order(info::NewNodeInfo, @nospecialize(stmt), idx::Int) =
    (2info.pos + info.attach_after, !isa(stmt, PhiNode), idx)
```
-/
def newNodeOrder (info : NewNodeInfo) (stmt : Stmt) (idx : Int) : Int × Int × Int :=
  (2 * info.pos + (if info.attachAfter then 1 else 0), if stmt.isPhi then 0 else 1, idx)

/-- `isless` of two such tuples. -/
def orderLt (a b : Int × Int × Int) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))

/-- Insertion into a list sorted by the keys. The keys end in the index, so no two are equal, and
every correct sort gives the same list. -/
def orderInsert (x : (Int × Int × Int) × Int) :
    List ((Int × Int × Int) × Int) → List ((Int × Int × Int) × Int)
  | [] => [x]
  | y :: ys => if orderLt x.1 y.1 then x :: y :: ys else y :: orderInsert x ys

/-- `sort!(collect(eachindex(info)); by=...)` of the constructor. -/
def newNodePerm (nodes : Array NewInst) : Array Int :=
  let keyed := nodes.toList.zipIdx.map fun (n, i) =>
    (newNodeOrder n.info n.inst.stmt ((i : Int) + 1), (i : Int) + 1)
  ((keyed.foldl (fun l x => orderInsert x l) []).map (·.2)).toArray

/-- `IncrementalCompact(code, cfg_transform)`

Julia source: Compiler/src/ssair/ir.jl:891-908 @ 66a914b83c971861d1ff169732955a965a517586
```julia
    function IncrementalCompact(code::IRCode, cfg_transform::CFGTransformState)
        (; info, stmts) = code.new_nodes
        perm = sort!(collect(eachindex(info)); by=i::Int->new_node_order(info[i], stmts[i][:stmt], i))
        new_len = length(code.stmts) + length(info)
        result = InstructionStream(new_len)
        code.debuginfo.codelocs = result.line
        used_ssas = fill(0, new_len)
        new_new_used_ssas = Vector{Int}()
        ssa_rename = Any[SSAValue(i) for i = 1:new_len]
        late_fixup = Vector{Int}()
        new_new_nodes = NewNodeStream()
        pending_nodes = NewNodeStream()
        pending_perm = Int[]
        return new(code, result, cfg_transform, ssa_rename, used_ssas, late_fixup, perm, 1,
            new_new_nodes, new_new_used_ssas, pending_nodes, pending_perm,
            1, 1, 1, 1, false)
    end

```
-/
def Compact.make (code : IRCode) (cfg : CFGTransformState) : Compact :=
  let newLen := code.stmts.size + code.newNodes.size
  { ir := code
    result := Array.replicate newLen none
    cfg
    ssaRename := (Array.range newLen).map fun (i : Nat) => { val := .ssa ((i : Int) + 1) }
    usedSsas := Array.replicate newLen 0
    perm := newNodePerm code.newNodes }

/-- `IncrementalCompact(code, allow_cfg_transforms)`

Julia source: Compiler/src/ssair/ir.jl:926-928 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function IncrementalCompact(code::IRCode, allow_cfg_transforms::Bool=false)
    return IncrementalCompact(code, CFGTransformState!(code.cfg.blocks, allow_cfg_transforms))
end
```
-/
def Compact.new (code : IRCode) (allow : Bool := false) : JM Compact :=
  return Compact.make code (← CFGTransformState.make code.cfg.blocks allow)

/-- `compact.ir.cfg.blocks[i]`. Its `preds` and `succs` are current only with `sharedBBs`; no
function reads them otherwise. -/
def Compact.irBlock (c : Compact) (i : Int) : JM SBlock :=
  aget (if c.cfg.sharedBBs then c.cfg.resultBBs else c.ir.cfg.blocks) i

/-- `compact.result[i]` when a field of it is read. `getindex(::Instruction, ::Symbol)` has its own
exception for an index that is out of bounds; writing to such an index is a `BoundsError`. -/
def Compact.res (c : Compact) (i : Int) : JM Inst := do
  unless 1 ≤ i ∧ i ≤ c.result.size do throw "julia:InvalidIRError"
  match ← aget c.result i with
  | some inst => return inst
  | none => throw "julia:UndefRefError"

/-- `compact.result[i][:stmt] = ...` and the like, on an assigned slot. -/
def modRes (i : Int) (f : Inst → Inst) : CM Unit := do
  let c ← get
  let _ ← aget c.result i
  let inst ← c.res i
  set { c with result := ← aset c.result i (some (f inst)) }

def setResStmt (i : Int) (s : Stmt) : CM Unit := modRes i ({ · with stmt := s })

/-- `@assert b` -/
def jassert (b : Bool) : CM Unit := unless b do throw "julia:AssertionError"

/-- `resize!(compact, nnewnodes)`

Julia source: Compiler/src/ssair/ir.jl:1894-1902 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function resize!(compact::IncrementalCompact, nnewnodes::Int)
    old_length = length(compact.result)
    resize!(compact.result, nnewnodes)
    resize!(compact.used_ssas, nnewnodes)
    for i in (old_length + 1):nnewnodes
        compact.used_ssas[i] = 0
    end
    return compact
end
```
-/
def Compact.resize (c : Compact) (n : Int) : Compact :=
  let n := n.toNat
  let old := c.result.size
  let used := ssair.resize c.usedSsas n 0
  { c with result := ssair.resize c.result n none
           usedSsas := used.mapIdx fun i u => if old ≤ i then 0 else u }

/-! ## Reading statements and types -/

/-- `ssa_rename[id]::Int` -/
def renamedInt : Rename → JM Int
  | ⟨.lit (.int n), false⟩ => pure n
  | _ => throw "julia:TypeError"

/-- `compact[SSAValue(id)]`, `compact[OldSSAValue(id)]` and `compact[NewSSAValue(id)]`. An entry of
`ssa_rename` is an `Int` only if the statement was replaced by an integer constant. So for a
compacted `OldSSAValue` the typeassert fails, or the constant is used as an index.

Julia source: Compiler/src/ssair/ir.jl:935-966 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function getindex(compact::IncrementalCompact, ssa::SSAValue)
    (1 ≤ ssa.id < compact.result_idx) || throw(InvalidIRError())
    return compact.result[ssa.id]
end

function getindex(compact::IncrementalCompact, ssa::OldSSAValue)
    id = ssa.id
    (id ≥ 1) || throw(InvalidIRError())
    if id < compact.idx
        new_idx = compact.ssa_rename[id]::Int
        return compact.result[new_idx]
    elseif id <= length(compact.ir.stmts)
        return compact.ir.stmts[id]
    end
    id -= length(compact.ir.stmts)
    if id <= length(compact.ir.new_nodes)
        return compact.ir.new_nodes.stmts[id]
    end
    id -= length(compact.ir.new_nodes)
    (id ≤ length(compact.pending_nodes.stmts)) || throw(InvalidIRError())
    return compact.pending_nodes.stmts[id]
end

function getindex(compact::IncrementalCompact, ssa::NewSSAValue)
    if ssa.id < 0
        stmts = compact.new_new_nodes.stmts
        (-ssa.id ≤ length(stmts)) || throw(InvalidIRError())
        return stmts[-ssa.id]
    else
        return compact[SSAValue(ssa.id)]
    end
end
```
-/
def Compact.get (c : Compact) : Opnd → JM Inst
  | .ssa id => if 1 ≤ id ∧ id < c.resultIdx then c.res id else throw "julia:InvalidIRError"
  | .old id => do
    unless id ≥ 1 do throw "julia:InvalidIRError"
    if id < c.idx then c.res (← renamedInt (← aget c.ssaRename id))
    else if id ≤ c.ir.stmts.size then aget c.ir.stmts id
    else
      let id := id - c.ir.stmts.size
      if id ≤ c.ir.newNodes.size then return (← aget c.ir.newNodes id).inst
      let id := id - c.ir.newNodes.size
      unless id ≤ c.pendingNodes.size do throw "julia:InvalidIRError"
      return (← aget c.pendingNodes id).inst
  | .new id =>
    if id < 0 then
      if -id ≤ c.newNewNodes.size then return (← aget c.newNewNodes (-id)).inst
      else throw "julia:InvalidIRError"
    else if 1 ≤ id ∧ id < c.resultIdx then c.res id
    else throw "julia:InvalidIRError"
  | _ => throw "julia:MethodError"

/-- `types(compact)[OldSSAValue(id)]`

Julia source: Compiler/src/ssair/ir.jl:1202-1218 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function getindex(view::TypesView, v::OldSSAValue)
    id = v.id
    ir = view.ir.ir
    stmts = ir.stmts
    (id ≥ 1) || throw(InvalidIRError())
    if id <= length(stmts)
        return stmts[id][:type]
    end
    id -= length(stmts)
    if id <= length(ir.new_nodes)
        return ir.new_nodes.stmts[id][:type]
    end
    id -= length(ir.new_nodes)
    stmts = view.ir.pending_nodes.stmts
    (id ≤ length(stmts)) || throw(InvalidIRError())
    return stmts[id][:type]
end
```
-/
def Compact.typeOld (c : Compact) (id : Int) : JM Ty := do
  unless id ≥ 1 do throw "julia:InvalidIRError"
  if id ≤ c.ir.stmts.size then return (← aget c.ir.stmts id).ty
  let id := id - c.ir.stmts.size
  if id ≤ c.ir.newNodes.size then return (← aget c.ir.newNodes id).inst.ty
  let id := id - c.ir.newNodes.size
  unless id ≤ c.pendingNodes.size do throw "julia:InvalidIRError"
  return (← aget c.pendingNodes id).inst.ty

/-- `types(compact)[SSAValue(idx)]`

Julia source: Compiler/src/ssair/ir.jl:1343-1367 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function getindex(view::TypesView, idx::Int)
    (idx ≥ 1) || throw(InvalidIRError())
    if isa(view.ir, IncrementalCompact) && idx < view.ir.result_idx
        return view.ir.result[idx][:type]
    elseif isa(view.ir, IncrementalCompact) && view.ir.renamed_new_nodes
        if idx <= length(view.ir.result)
            return view.ir.result[idx][:type]
        else
            idx -= length(view.ir.result)
            stmts = view.ir.new_new_nodes.stmts
            (idx ≤ length(stmts)) || throw(InvalidIRError())
            return stmts[idx][:type]
        end
    else
        ir = isa(view.ir, IncrementalCompact) ? view.ir.ir : view.ir
        if idx <= length(ir.stmts)
            return ir.stmts[idx][:type]
        else
            idx -= length(ir.stmts)
            stmts = ir.new_nodes.stmts
            (idx ≤ length(stmts)) || throw(InvalidIRError())
            return stmts[idx][:type]
        end
    end
end
```
-/
def Compact.typeSSA (c : Compact) (idx : Int) : JM Ty := do
  unless idx ≥ 1 do throw "julia:InvalidIRError"
  if idx < c.resultIdx then return (← c.res idx).ty
  else if c.renamedNewNodes then
    if idx ≤ c.result.size then return (← c.res idx).ty
    let idx := idx - c.result.size
    unless idx ≤ c.newNewNodes.size do throw "julia:InvalidIRError"
    return (← aget c.newNewNodes idx).inst.ty
  else
    if idx ≤ c.ir.stmts.size then return (← aget c.ir.stmts idx).ty
    let idx := idx - c.ir.stmts.size
    unless idx ≤ c.ir.newNodes.size do throw "julia:InvalidIRError"
    return (← aget c.ir.newNodes idx).inst.ty

/-- `argextype(x, compact)`

Julia source: Compiler/src/optimize.jl:571-574 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function argextype(@nospecialize(x), compact::IncrementalCompact, sptypes::Vector{VarState} = compact.ir.sptypes)
    isa(x, AnySSAValue) && return types(compact)[x]
    return argextype(x, compact, sptypes, compact.ir.argtypes)
end
```
-/
def Compact.argextype (c : Compact) : Opnd → JM Ty
  | .ssa id => c.typeSSA id
  | .old id => c.typeOld id
  | .new id => return (← c.get (.new id)).ty
  | x => c.ir.argextype x

/-! ## Use counts -/

/-- `counts[i] += d`. -/
def bump (counts : Array Int) (i d : Int) : JM (Array Int) := do
  aset counts i ((← aget counts i) + d)

def bumpUsed (i d : Int) : CM Unit := do
  let c ← get
  set { c with usedSsas := ← bump c.usedSsas i d }

def bumpNewNew (i d : Int) : CM Unit := do
  let c ← get
  set { c with newNewUsedSsas := ← bump c.newNewUsedSsas i d }

def pushLateFixup (i : Int) : CM Unit :=
  modify fun c => { c with lateFixup := c.lateFixup.push i }

/-- `_count_added_node!(compact, val)`

Julia source: Compiler/src/ssair/ir.jl:1053-1063 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function _count_added_node!(compact::IncrementalCompact, @nospecialize(val))
    if isa(val, SSAValue)
        compact.used_ssas[val.id] += 1
        return false
    elseif isa(val, NewSSAValue)
        @assert val.id < 0 # Newly added nodes should be canonicalized
        compact.new_new_used_ssas[-val.id] += 1
        return true
    end
    return false
end
```
-/
def countAddedVal (val : Opnd) : CM Bool :=
  match val with
  | .ssa id => do bumpUsed id 1; return false
  | .new id => do jassert (id < 0); bumpNewNew (-id) 1; return true
  | _ => pure false

/-- `count_added_node!(compact, v)`: whether `v` uses a `NewSSAValue`. An `OldSSAValue` is not
counted, and does not ask for a late fixup.

Julia source: Compiler/src/ssair/ir.jl:1065-1071 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function count_added_node!(compact::IncrementalCompact, @nospecialize(v))
    needs_late_fixup = false
    for ops in userefs(v)
        needs_late_fixup |= _count_added_node!(compact, ops[])
    end
    return needs_late_fixup
end
```
-/
def countAddedNode (v : Stmt) : CM Bool :=
  v.ops.foldlM (fun needs val => return (← countAddedVal val) || needs) false

/-- `kill_current_use!(compact, val)`

Julia source: Compiler/src/ssair/ir.jl:1220-1229 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function kill_current_use!(compact::IncrementalCompact, @nospecialize(val))
    if isa(val, SSAValue)
        @assert compact.used_ssas[val.id] >= 1
        compact.used_ssas[val.id] -= 1
    elseif isa(val, NewSSAValue)
        @assert val.id < 0
        @assert compact.new_new_used_ssas[-val.id] >= 1
        compact.new_new_used_ssas[-val.id] -= 1
    end
end
```
-/
def killCurrentUse (val : Opnd) : CM Unit :=
  match val with
  | .ssa id => do jassert ((← aget (← get).usedSsas id) ≥ 1); bumpUsed id (-1)
  | .new id => do
    jassert (id < 0)
    jassert ((← aget (← get).newNewUsedSsas (-id)) ≥ 1)
    bumpNewNew (-id) (-1)
  | _ => pure ()

/-- `kill_current_uses!(compact, stmt)`

Julia source: Compiler/src/ssair/ir.jl:1231-1235 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function kill_current_uses!(compact::IncrementalCompact, @nospecialize(stmt))
    for ops in userefs(stmt)
        kill_current_use!(compact, ops[])
    end
end
```
-/
def killCurrentUses (stmt : Stmt) : CM Unit := stmt.ops.forM killCurrentUse

/-- `find_ssavalue_uses1(compact)`: the uses that the statements really have. Julia reads one slot
more than `result_idx - 1`, if it is assigned.

Julia source: Compiler/src/ssair/ir.jl:1285-1317 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function find_ssavalue_uses1(compact::IncrementalCompact)
    body1, body2 = compact.result.stmt, compact.new_new_nodes.stmts.stmt
    nvals = length(compact.used_ssas)
    nvalsnew = length(compact.new_new_used_ssas)
    nbody1 = compact.result_idx
    nbody2 = length(body2)

    uses = zeros(Int, nvals)
    usesnew = zeros(Int, nvalsnew)
    function increment_uses(ssa::AnySSAValue)
        if isa(ssa, NewSSAValue)
            usesnew[-ssa.id] += 1
        elseif isa(ssa, SSAValue)
            uses[ssa.id] += 1
        end
    end

    for line in 1:(nbody1 + nbody2)
        # index into the right body
        if line <= nbody1
            isassigned(body1, line) || continue
            e = body1[line]
        else
            line -= nbody1
            isassigned(body2, line) || continue
            e = body2[line]
        end

        foreach_anyssa(increment_uses, e)
    end

    return (uses, usesnew)
end
```
-/
def Compact.findUses (c : Compact) : JM (Array Int × Array Int) := do
  let count := fun (acc : Array Int × Array Int) (s : Stmt) =>
    s.ops.foldlM (init := acc) fun (uses, usesnew) (v : Opnd) => match v with
      | .new id => return (uses, ← bump usesnew (-id) 1)
      | .ssa id => return (← bump uses id 1, usesnew)
      | _ => pure (uses, usesnew)
  let acc := (Array.replicate c.usedSsas.size 0, Array.replicate c.newNewUsedSsas.size 0)
  let acc ← (c.result.extract 0 c.resultIdx.toNat).foldlM (init := acc) fun acc i => match i with
    | some i => count acc i.stmt
    | none => pure acc
  c.newNewNodes.foldlM (init := acc) fun acc n => count acc n.inst.stmt

/-- `_oracle_check(compact)` finds nothing wrong.

Julia source: Compiler/src/ssair/ir.jl:1319-1332 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function _oracle_check(compact::IncrementalCompact)
    (observed_used_ssas, observed_used_newssas) = find_ssavalue_uses1(compact)
    for i = 1:length(observed_used_ssas)
        if observed_used_ssas[i] != compact.used_ssas[i]
            return (observed_used_ssas, observed_used_newssas, SSAValue(i))
        end
    end
    for i = 1:length(observed_used_newssas)
        if observed_used_newssas[i] != compact.new_new_used_ssas[i]
            return (observed_used_ssas, observed_used_newssas, NewSSAValue(i))
        end
    end
    return (nothing, nothing, 0)
end
```
-/
def Compact.oracleCheck (c : Compact) : JM Bool := do
  let (uses, usesnew) ← c.findUses
  return uses == c.usedSsas && usesnew == c.newNewUsedSsas

/-! ## Finishing a block -/

/-- `finish_current_bb!(compact, active_bb, old_result_idx, unreachable)`

Julia source: Compiler/src/ssair/ir.jl:1906-1941 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function finish_current_bb!(compact::IncrementalCompact, active_bb::Int,
                            old_result_idx::Int=compact.result_idx, unreachable::Bool=false)
    (;result_bbs, cfg_transforms_enabled, bb_rename_succ) = compact.cfg_transform
    if compact.active_result_bb > length(result_bbs)
        #@assert compact.bb_rename[active_bb] == -1
        return true
    end
    bb = result_bbs[compact.active_result_bb]
    # If this was the last statement in the BB and we decided to skip it, insert a
    # dummy `nothing` node, to prevent changing the structure of the CFG
    skipped = false
    if !cfg_transforms_enabled || active_bb == 0 || active_bb > length(bb_rename_succ) || bb_rename_succ[active_bb] != -1
        if compact.result_idx == first(bb.stmts)
            length(compact.result) < old_result_idx && resize!(compact, old_result_idx)
            node = compact.result[old_result_idx]
            if unreachable
                node[:stmt], node[:type], node[:line] = ReturnNode(), Union{}, NoLineUpdate
            else
                node[:stmt], node[:type], node[:line], node[:flag] = nothing, Nothing, NoLineUpdate, IR_FLAGS_EFFECTS
            end
            compact.result_idx = old_result_idx + 1
        elseif cfg_transforms_enabled && compact.result_idx - 1 == first(bb.stmts)
            # Optimization: If this BB consists of only a branch, eliminate this bb
        end
        result_bbs[compact.active_result_bb] = BasicBlock(bb, StmtRange(first(bb.stmts), compact.result_idx-1))
        compact.active_result_bb += 1
    else
        skipped = true
    end
    if compact.active_result_bb <= length(result_bbs)
        new_bb = result_bbs[compact.active_result_bb]
        result_bbs[compact.active_result_bb] = BasicBlock(new_bb,
            StmtRange(compact.result_idx, last(new_bb.stmts)))
    end
    return skipped
end
```
-/
def finishCurrentBB (activeBB : Int) (oldResultIdx? : Option Int := none) (unreachable : Bool := false) :
    CM Bool := do
  let c ← get
  let oldResultIdx := oldResultIdx?.getD c.resultIdx
  if c.activeResultBB > c.cfg.resultBBs.size then return true
  let bb ← aget c.cfg.resultBBs c.activeResultBB
  let mut skipped := false
  let keep ← if !c.cfg.enabled || activeBB == 0 || activeBB > c.cfg.renameSucc.size then pure true
    else pure ((← aget c.cfg.renameSucc activeBB) != -1)
  if keep then
    if c.resultIdx == bb.first then
      if c.result.size < oldResultIdx then set (c.resize oldResultIdx)
      let c ← get
      -- `node[:flag]` keeps its old value for an unreachable block.
      let flag := match ← aget c.result oldResultIdx with
        | some i => i.flag
        | none => IR_FLAG_NULL
      let node : Inst := if unreachable then ⟨.ret none, .bottom, flag, 0⟩
        else ⟨.nothing, .nothing, IR_FLAGS_EFFECTS, 0⟩
      set { c with result := ← aset c.result oldResultIdx (some node), resultIdx := oldResultIdx + 1 }
    let c ← get
    let bbs ← aset c.cfg.resultBBs c.activeResultBB { bb with last := c.resultIdx - 1 }
    set { c with cfg := { c.cfg with resultBBs := bbs }, activeResultBB := c.activeResultBB + 1 }
  else skipped := true
  let c ← get
  if c.activeResultBB ≤ c.cfg.resultBBs.size then
    let newBB ← aget c.cfg.resultBBs c.activeResultBB
    let bbs ← aset c.cfg.resultBBs c.activeResultBB { newBB with first := c.resultIdx }
    set { c with cfg := { c.cfg with resultBBs := bbs } }
  return skipped

/-- `did_just_finish_bb(compact)`

Julia source: Compiler/src/ssair/ir.jl:1154-1160 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function did_just_finish_bb(compact)
    result_idx = compact.result_idx
    result_bbs = compact.cfg_transform.result_bbs
    (compact.active_result_bb == length(result_bbs) + 1) ||
    (result_idx == first(result_bbs[compact.active_result_bb].stmts) &&
     compact.active_result_bb != 1)
end
```
-/
def Compact.didJustFinishBB (c : Compact) : JM Bool := do
  if c.activeResultBB == c.cfg.resultBBs.size + 1 then return true
  return c.resultIdx == (← aget c.cfg.resultBBs c.activeResultBB).first && c.activeResultBB != 1

/-- `maybe_reopen_bb!(compact)`

Julia source: Compiler/src/ssair/ir.jl:1162-1168 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function maybe_reopen_bb!(compact)
    if did_just_finish_bb(compact)
        compact.active_result_bb -= 1
        return true
    end
    return false
end
```
-/
def maybeReopenBB : CM Bool := do
  let c ← get
  if ← c.didJustFinishBB then
    set { c with activeResultBB := c.activeResultBB - 1 }
    return true
  return false

/-! ## Inserting, replacing and deleting statements -/

/-- `add_inst!(compact.new_new_nodes, pos, attach_after)` with the instruction, and
`push!(compact.new_new_used_ssas, 0)`. Returns the `NewSSAValue`. -/
def addNewNew (inst : Inst) (pos : Int) (attachAfter : Bool) : CM Opnd := do
  modify fun c => { c with newNewNodes := c.newNewNodes.push ⟨inst, ⟨pos, attachAfter⟩⟩
                           newNewUsedSsas := c.newNewUsedSsas.push 0 }
  return .new (-(← get).newNewNodes.size)

/-- `add_pending!(compact, pos, attach_after)` with the instruction, and the `OldSSAValue` that
`insert_node!` makes for it.

Julia source: Compiler/src/ssair/ir.jl:1073-1077 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function add_pending!(compact::IncrementalCompact, pos::Int, attach_after::Bool)
    node = add_inst!(compact.pending_nodes, pos, attach_after)
    heappush!(compact.pending_perm, length(compact.pending_nodes), By(x::Int->compact.pending_nodes.info[x].pos))
    return node
end
```
-/
def addPending (inst : Inst) (pos : Int) (attachAfter : Bool) : CM Opnd := do
  let c ← get
  let pendingNodes := c.pendingNodes.push ⟨inst, ⟨pos, attachAfter⟩⟩
  let pendingPerm ← heappush c.pendingPerm (pendingNodes.size, -pos)
  let os := Opnd.old (c.ir.stmts.size + c.ir.newNodes.size + pendingNodes.size)
  set { c with pendingNodes, pendingPerm, ssaRename := c.ssaRename.push { val := os }
               usedSsas := c.usedSsas.push 0 }
  return os

/-- The line of a slot of `result`, also of an unassigned one. -/
def Compact.resLine (c : Compact) (i : Int) : JM Int := do
  match ← aget c.result i with
  | some inst => return inst.line
  | none => return 0

/-- `insert_node!(compact, before, newinst, attach_after)`

Julia source: Compiler/src/ssair/ir.jl:1095-1152 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function insert_node!(compact::IncrementalCompact, @nospecialize(before), newinst::NewInstruction, attach_after::Bool=false)
    newflag = recompute_newinst_flag(newinst, compact)
    if isa(before, SSAValue)
        if before.id < compact.result_idx
            count_added_node!(compact, newinst.stmt)
            newline = something(newinst.line, compact.result[before.id][:line])
            node = add_inst!(compact.new_new_nodes, before.id, attach_after)
            node = inst_from_newinst!(node, newinst, newline, newflag)
            push!(compact.new_new_used_ssas, 0)
            return NewSSAValue(-node.idx)
        else
            newline = something(newinst.line, compact.ir.stmts[before.id][:line])
            node = add_pending!(compact, before.id, attach_after)
            inst_from_newinst!(node, newinst, newline, newflag)
            os = OldSSAValue(length(compact.ir.stmts) + length(compact.ir.new_nodes) + length(compact.pending_nodes))
            push!(compact.ssa_rename, os)
            push!(compact.used_ssas, 0)
            return os
        end
    elseif isa(before, OldSSAValue)
        pos = before.id
        if pos < compact.idx
            renamed = compact.ssa_rename[pos]::AnySSAValue
            count_added_node!(compact, newinst.stmt)
            newline = something(newinst.line, compact.result[renamed.id][:line])
            node = add_inst!(compact.new_new_nodes, renamed.id, attach_after)
            node = inst_from_newinst!(node, newinst, newline, newflag)
            push!(compact.new_new_used_ssas, 0)
            return NewSSAValue(-node.idx)
        else
            if pos > length(compact.ir.stmts)
                #@assert attach_after
                info = compact.pending_nodes.info[pos - length(compact.ir.stmts) - length(compact.ir.new_nodes)]
                pos, attach_after = info.pos, info.attach_after
            end
            newline = something(newinst.line, compact.ir.stmts[pos][:line])
            node = add_pending!(compact, pos, attach_after)
            inst_from_newinst!(node, newinst, newline, newflag)
            os = OldSSAValue(length(compact.ir.stmts) + length(compact.ir.new_nodes) + length(compact.pending_nodes))
            push!(compact.ssa_rename, os)
            push!(compact.used_ssas, 0)
            return os
        end
    elseif isa(before, NewSSAValue)
        # As above, new_new_nodes must get counted. We don't visit them during our compact,
        # so they're immediately considered reified.
        count_added_node!(compact, newinst.stmt)
        # TODO: This is incorrect and does not maintain ordering among the new nodes
        before_entry = compact.new_new_nodes.info[-before.id]
        newline = something(newinst.line, compact.new_new_nodes.stmts[-before.id][:line])
        new_entry = add_inst!(compact.new_new_nodes, before_entry.pos, attach_after)
        new_entry = inst_from_newinst!(new_entry, newinst, newline, newflag)
        push!(compact.new_new_used_ssas, 0)
        return NewSSAValue(-new_entry.idx)
    else
        error("Unsupported")
    end
end
```
-/
def insertNode (before : Opnd) (n : NewInstruction) (attachAfter : Bool := false) : CM Opnd := do
  let c ← get
  let mk := fun (line : Int) => ({ stmt := n.stmt, ty := n.ty, flag := n.flag, line := n.line.getD line } : Inst)
  match before with
  | .ssa id =>
    if id < c.resultIdx then
      let _ ← countAddedNode n.stmt
      addNewNew (mk (← (← get).resLine id)) id attachAfter
    else addPending (mk (← aget c.ir.stmts id).line) id attachAfter
  | .old pos =>
    if pos < c.idx then
      let renamed ← match (← aget c.ssaRename pos) with
        | ⟨.ssa id, false⟩ | ⟨.old id, false⟩ | ⟨.new id, false⟩ => pure id
        | _ => throw "julia:TypeError"
      let _ ← countAddedNode n.stmt
      addNewNew (mk (← (← get).resLine renamed)) renamed attachAfter
    else
      let ⟨pos, attachAfter⟩ : NewNodeInfo ← if pos > c.ir.stmts.size then
          pure (← aget c.pendingNodes (pos - c.ir.stmts.size - c.ir.newNodes.size)).info
        else pure ⟨pos, attachAfter⟩
      addPending (mk (← aget c.ir.stmts pos).line) pos attachAfter
  | .new id =>
    let _ ← countAddedNode n.stmt
    let entry ← aget (← get).newNewNodes (-id)
    addNewNew (mk entry.inst.line) entry.info.pos attachAfter
  | _ => throw "julia:ErrorException"

/-- `insert_node_here!(compact, newinst, reverse_affinity)`. Returns the id of the `SSAValue`.

Julia source: Compiler/src/ssair/ir.jl:1170-1185 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function insert_node_here!(compact::IncrementalCompact, newinst::NewInstruction, reverse_affinity::Bool=false)
    newline = newinst.line::NTuple{3,Int32}
    result_idx = compact.result_idx
    refinish = reverse_affinity && maybe_reopen_bb!(compact)
    if result_idx > length(compact.result)
        @assert result_idx == length(compact.result) + 1
        resize!(compact, result_idx)
    end
    newflag = recompute_newinst_flag(newinst, compact)
    inst_from_newinst!(compact.result[result_idx], newinst, newline, newflag)
    count_added_node!(compact, newinst.stmt) && push!(compact.late_fixup, result_idx)
    compact.result_idx = result_idx + 1
    inst = SSAValue(result_idx)
    refinish && finish_current_bb!(compact, 0)
    return inst
end
```
-/
def insertNodeHere (n : NewInstruction) (reverseAffinity : Bool := false) : CM Int := do
  let some line := n.line | throw "julia:TypeError"
  let resultIdx := (← get).resultIdx
  let refinish ← if reverseAffinity then maybeReopenBB else pure false
  if resultIdx > (← get).result.size then
    jassert (resultIdx == (← get).result.size + 1)
    modify (·.resize resultIdx)
  let c ← get
  set { c with result := ← aset c.result resultIdx (some ⟨n.stmt, n.ty, n.flag, line⟩) }
  if ← countAddedNode n.stmt then pushLateFixup resultIdx
  modify fun c => { c with resultIdx := resultIdx + 1 }
  if refinish then let _ ← finishCurrentBB 0
  return resultIdx

/-- `compact[ssa] = v` for an `SSAValue` or a `NewSSAValue`. Julia compares mutable statements by
identity, so it goes on for an equal copy of an `Expr`. That only repeats a late fixup.

Julia source: Compiler/src/ssair/ir.jl:1237-1246 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function setindex!(compact::IncrementalCompact, @nospecialize(v), ssa::Union{SSAValue, NewSSAValue})
    (compact[ssa][:stmt] === v) && return compact
    # Kill count for current uses
    kill_current_uses!(compact, compact[ssa][:stmt])
    compact[ssa][:stmt] = v
    # Add count for new use
    count_added_node!(compact, v) && isa(ssa, SSAValue) && push!(compact.late_fixup, ssa.id)
    return compact
end

```
-/
def setSSA (ssa : Opnd) (v : Stmt) : CM Unit := do
  let old ← (← get).get ssa
  if old.stmt == v then return
  killCurrentUses old.stmt
  match ssa with
  | .ssa id => setResStmt id v
  | .new id =>
    if id < 0 then
      let c ← get
      let n ← aget c.newNewNodes (-id)
      set { c with newNewNodes := ← aset c.newNewNodes (-id) { n with inst := { n.inst with stmt := v } } }
    else setResStmt id v
  | _ => throw "julia:MethodError"
  if ← countAddedNode v then
    if let .ssa id := ssa then pushLateFixup id

/-- `compact[OldSSAValue(id)] = v`. See `Compact.get` for the typeassert.

Julia source: Compiler/src/ssair/ir.jl:1247-1269 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function setindex!(compact::IncrementalCompact, @nospecialize(v), idx::OldSSAValue)
    id = idx.id
    if id < compact.idx
        new_idx = compact.ssa_rename[id]::Int
        (compact.result[new_idx][:stmt] === v) && return compact
        kill_current_uses!(compact, compact.result[new_idx][:stmt])
        compact.result[new_idx][:stmt] = v
        count_added_node!(compact, v) && push!(compact.late_fixup, new_idx)
        return compact
    elseif id <= length(compact.ir.stmts)  # ir.stmts, new_nodes, and pending_nodes uses aren't counted yet, so no need to adjust
        compact.ir.stmts[id][:stmt] = v
        return compact
    end
    id -= length(compact.ir.stmts)
    if id <= length(compact.ir.new_nodes)
        compact.ir.new_nodes.stmts[id][:stmt] = v
        return compact
    end
    id -= length(compact.ir.new_nodes)
    compact.pending_nodes.stmts[id][:stmt] = v
    return compact
end

```
-/
def setOld (id : Int) (v : Stmt) : CM Unit := do
  let c ← get
  if id < c.idx then
    let i ← renamedInt (← aget c.ssaRename id)
    let old ← c.res i
    if old.stmt == v then return
    killCurrentUses old.stmt
    setResStmt i v
    if ← countAddedNode v then pushLateFixup i
  else if id ≤ c.ir.stmts.size + c.ir.newNodes.size then
    set { c with ir := ← c.ir.modify id ({ · with stmt := v }) }
  else
    let k := id - c.ir.stmts.size - c.ir.newNodes.size
    let n ← aget c.pendingNodes k
    set { c with pendingNodes := ← aset c.pendingNodes k { n with inst := { n.inst with stmt := v } } }

/-- `compact[idx::Int] = v`

Julia source: Compiler/src/ssair/ir.jl:1270-1277 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function setindex!(compact::IncrementalCompact, @nospecialize(v), idx::Int)
    if idx < compact.result_idx
        compact[SSAValue(idx)] = v
    else
        compact.ir.stmts[idx][:stmt] = v
    end
    return compact
end
```
-/
def setIdx (idx : Int) (v : Stmt) : CM Unit := do
  let c ← get
  if idx < c.resultIdx then setSSA (.ssa idx) v
  else
    let i ← aget c.ir.stmts idx
    set { c with ir := { c.ir with stmts := ← aset c.ir.stmts idx { i with stmt := v } } }

/-- `delete_inst_here!(compact)`

Julia source: Compiler/src/ssair/ir.jl:1187-1200 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function delete_inst_here!(compact::IncrementalCompact)
    # If we already closed this bb, reopen it for our modification
    refinish = maybe_reopen_bb!(compact)

    # Delete the statement, update refcounts etc
    compact[SSAValue(compact.result_idx-1)] = nothing

    # Pretend that we never compacted this statement in the first place
    compact.result_idx -= 1

    refinish && finish_current_bb!(compact, 0)

    return nothing
end
```
-/
def deleteInstHere : CM Unit := do
  let refinish ← maybeReopenBB
  setSSA (.ssa ((← get).resultIdx - 1)) .nothing
  modify fun c => { c with resultIdx := c.resultIdx - 1 }
  if refinish then let _ ← finishCurrentBB 0

/-! ## Renumbering -/

/-- `mark_refined!()`: the call of a `Refiner`. -/
def markRefined (resultIdx : Int) : CM Unit :=
  modRes resultIdx fun i => { i with flag := i.flag ||| IR_FLAG_REFINED }

/-- `renumber_ssa2(val::SSAValue, ...)`

Julia source: Compiler/src/ssair/ir.jl:1433-1453 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function renumber_ssa2(val::SSAValue, ssanums::Vector{Any}, used_ssas::Vector{Int},
        new_new_used_ssas::Vector{Int}, do_rename_ssa::Bool, mark_refined!::Union{Refiner, Nothing})
    id = val.id
    if do_rename_ssa
        if id > length(ssanums)
            return val
        end
        val = ssanums[id]
    end
    if isa(val, Refined)
        val = val.val
        mark_refined! !== nothing && mark_refined!()
    end
    if isa(val, SSAValue)
        used_ssas[val.id] += 1
    elseif isa(val, NewSSAValue)
        @assert val.id < 0
        new_new_used_ssas[-val.id] += 1
    end
    return val
end
```
-/
def renumberSSA (id : Int) (doRename : Bool) (resultIdx : Int) : CM Opnd := do
  let c ← get
  let r : Rename ← if doRename then
      if id > c.ssaRename.size then return .ssa id
      aget c.ssaRename id
    else pure { val := .ssa id }
  if r.refined then markRefined resultIdx
  match r.val with
  | .ssa id => bumpUsed id 1
  | .new id => jassert (id < 0); bumpNewNew (-id) 1
  | _ => pure ()
  return r.val

/-- `renumber_ssa2(val::NewSSAValue, ...)`

Julia source: Compiler/src/ssair/ir.jl:1455-1464 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function renumber_ssa2(val::NewSSAValue, ssanums::Vector{Any}, used_ssas::Vector{Int},
        new_new_used_ssas::Vector{Int}, do_rename_ssa::Bool, mark_refined!::Union{Refiner, Nothing})
    if val.id < 0
        new_new_used_ssas[-val.id] += 1
        return val
    else
        used_ssas[val.id] += 1
        return SSAValue(val.id)
    end
end
```
-/
def renumberNew (id : Int) : CM Opnd := do
  if id < 0 then bumpNewNew (-id) 1; return .new id
  else bumpUsed id 1; return .ssa id

/-- `renumber_ssa2!(stmt, ...)`

Julia source: Compiler/src/ssair/ir.jl:1466-1482 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function renumber_ssa2!(@nospecialize(stmt), ssanums::Vector{Any}, used_ssas::Vector{Int}, new_new_used_ssas::Vector{Int}, late_fixup::Vector{Int}, result_idx::Int, do_rename_ssa::Bool, mark_refined!::Union{Refiner, Nothing})
    urs = userefs(stmt)
    for op in urs
        val = op[]
        if isa(val, OldSSAValue) || isa(val, NewSSAValue)
            push!(late_fixup, result_idx)
        end
        if isa(val, Union{SSAValue, NewSSAValue})
            val = renumber_ssa2(val, ssanums, used_ssas, new_new_used_ssas, do_rename_ssa, mark_refined!)
        end
        if isa(val, OldSSAValue) || isa(val, NewSSAValue)
            push!(late_fixup, result_idx)
        end
        op[] = val
    end
    return urs[]
end
```
-/
def renumberStmt (stmt : Stmt) (resultIdx : Int) (doRename : Bool) : CM Stmt :=
  stmt.mapOps fun val => do
    let needsFixup := fun (v : Opnd) => match v with | .old _ | .new _ => true | _ => false
    if needsFixup val then pushLateFixup resultIdx
    let val ← match val with
      | .ssa id => renumberSSA id doRename resultIdx
      | .new id => renumberNew id
      | v => pure v
    if needsFixup val then pushLateFixup resultIdx
    return val

/-- `_already_inserted_ssa(compact, processed_idx, phi_arg, old)`

Julia source: Compiler/src/ssair/passes.jl:362-376 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function _already_inserted_ssa(compact::IncrementalCompact, processed_idx::Int,
                               phi_arg::Int, old::OldSSAValue)
    id = old.id
    if id <= length(compact.ir.stmts)
        return id <= processed_idx
    end
    id -= length(compact.ir.stmts)
    if id <= length(compact.ir.new_nodes)
        return _already_inserted_ssa(compact, processed_idx, phi_arg,
                                     OldSSAValue(compact.ir.new_nodes.info[id].pos))
    end
    id -= length(compact.ir.new_nodes)
    @assert id <= length(compact.pending_nodes)
    return !(id in compact.pending_perm)
end
```
-/
def Compact.alreadyInserted (c : Compact) (processedIdx id : Int) : JM Bool := do
  if id ≤ c.ir.stmts.size then return id ≤ processedIdx
  let id := id - c.ir.stmts.size
  if id ≤ c.ir.newNodes.size then
    -- The position of a new node is an original statement, so the recursion ends here.
    return (← aget c.ir.newNodes id).info.pos ≤ processedIdx
  let id := id - c.ir.newNodes.size
  if id > c.pendingNodes.size then throw "julia:AssertionError"
  return !(c.pendingPerm.any (·.1 == id))

/-- `process_phinode_value(old_values, i, ...)`

Julia source: Compiler/src/ssair/ir.jl:1394-1431 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function process_phinode_value(old_values::Vector{Any}, i::Int, late_fixup::Vector{Int},
                               already_inserted, result_idx::Int,
                               ssa_rename::Vector{Any}, used_ssas::Vector{Int},
                               new_new_used_ssas::Vector{Int},
                               do_rename_ssa::Bool,
                               mark_refined!::Union{Refiner, Nothing})
    val = old_values[i]
    if isa(val, SSAValue)
        if do_rename_ssa
            if !already_inserted(i, OldSSAValue(val.id))
                push!(late_fixup, result_idx)
                val = OldSSAValue(val.id)
            else
                val = renumber_ssa2(val, ssa_rename, used_ssas, new_new_used_ssas, do_rename_ssa, mark_refined!)
            end
        else
            used_ssas[val.id] += 1
        end
    elseif isa(val, OldSSAValue)
        if !already_inserted(i, val)
            push!(late_fixup, result_idx)
        else
            # Always renumber these. do_rename_ssa applies only to actual SSAValues
            val = renumber_ssa2(SSAValue(val.id), ssa_rename, used_ssas, new_new_used_ssas, true, mark_refined!)
        end
    elseif isa(val, NewSSAValue)
        if val.id < 0
            new_new_used_ssas[-val.id] += 1
        else
            @assert do_rename_ssa
            val = SSAValue(val.id)
        end
    end
    if isa(val, NewSSAValue)
        push!(late_fixup, result_idx)
    end
    return val
end
```
-/
def processPhiValue (processedIdx resultIdx : Int) (doRename : Bool) (val : Opnd) : CM Opnd := do
  let val ← match val with
    | .ssa id =>
      if doRename then
        if !(← (← get).alreadyInserted processedIdx id) then
          pushLateFixup resultIdx
          pure (.old id)
        else renumberSSA id doRename resultIdx
      else do bumpUsed id 1; pure (.ssa id)
    | .old id =>
      if !(← (← get).alreadyInserted processedIdx id) then
        pushLateFixup resultIdx
        pure (.old id)
      else renumberSSA id true resultIdx
    | .new id =>
      if id < 0 then do bumpNewNew (-id) 1; pure (.new id)
      else do jassert doRename; pure (.ssa id)
    | v => pure v
  if let .new _ := val then pushLateFixup resultIdx
  return val

/-- `process_phinode_values(old_values, ...)`

Julia source: Compiler/src/ssair/ir.jl:1380-1392 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function process_phinode_values(old_values::Vector{Any}, late_fixup::Vector{Int},
                                already_inserted, result_idx::Int,
                                ssa_rename::Vector{Any}, used_ssas::Vector{Int},
                                new_new_used_ssas::Vector{Int},
                                do_rename_ssa::Bool,
                                mark_refined!::Union{Refiner, Nothing})
    values = Vector{Any}(undef, length(old_values))
    for i = 1:length(old_values)
        isassigned(old_values, i) || continue
        values[i] = process_phinode_value(old_values, i, late_fixup, already_inserted, result_idx, ssa_rename, used_ssas, new_new_used_ssas, do_rename_ssa, mark_refined!)
    end
    return values
end
```
-/
def processPhiValues (processedIdx resultIdx : Int) (doRename : Bool)
    (values : List (Option Opnd)) : CM (List (Option Opnd)) :=
  values.mapM fun v => match v with
    | none => pure none
    | some v => some <$> processPhiValue processedIdx resultIdx doRename v

/-! ## Killing an edge -/

/-- Where `CompactPeekIterator` found a statement. -/
inductive PeekLoc where
  | stmt (i : Int)
  | newNode (i : Int)
  | pending (i : Int)
  deriving Repr, DecidableEq

/-- `entry_at_idx(entry, idx, start_idx, false)`

Julia source: Compiler/src/ssair/ir.jl:1989-1998 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function entry_at_idx(entry::NewNodeInfo, idx::Int, start_idx::Int, include_stmts_before_start::Bool)
    if entry.attach_after
        if !include_stmts_before_start
            entry.pos >= start_idx || return false
        end
        return entry.pos == idx - 1
    else
        return entry.pos == idx
    end
end
```
-/
def entryAtIdx (e : NewNodeInfo) (idx start : Int) : Bool :=
  if e.attachAfter then start ≤ e.pos && e.pos == idx - 1 else e.pos == idx

/-- `iterate(it::CompactPeekIterator, (idx, aidx, bidx))` for an iterator with an `end_idx`.

Julia source: Compiler/src/ssair/ir.jl:2000-2030 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function iterate(it::CompactPeekIterator, (idx, aidx, bidx)::NTuple{3, Int}=(it.start_idx, it.compact.new_nodes_idx, 1))
    if it.end_idx > 0 && idx > it.end_idx
        return nothing
    end

    # TODO: Take advantage of the fact that these arrays are sorted
    # TODO: this return value design is horrible
    compact = it.compact
    if compact.new_nodes_idx <= length(compact.perm)
        new_nodes = compact.ir.new_nodes
        for eidx in aidx:length(compact.perm)
            if entry_at_idx(new_nodes.info[compact.perm[eidx]], idx, it.start_idx, it.include_stmts_before_start)
                entry = new_nodes.stmts[compact.perm[eidx]]
                return (entry[:stmt], (idx, eidx+1, bidx))
            end
        end
    end
    if !isempty(compact.pending_perm)
        for eidx in bidx:length(compact.pending_perm)
            if entry_at_idx(compact.pending_nodes.info[compact.pending_perm[eidx]], idx, it.start_idx, it.include_stmts_before_start)
                entry = compact.pending_nodes.stmts[compact.pending_perm[eidx]]
                return (entry[:stmt], (idx, aidx, eidx+1))
            end
        end
    end
    idx > length(compact.ir.stmts) && return nothing
    return (compact.ir.stmts[idx][:stmt], (idx + 1, aidx, bidx))
end

# the returned Union{Nothing, Pair{Pair{Int,Int},Any}} cannot be stack allocated,
# so we inline this function into the caller
```
-/
def Compact.peek (c : Compact) (start stop : Int) (st : Int × Int × Int) :
    JM (Option (PeekLoc × Stmt × (Int × Int × Int))) := do
  let (idx, aidx, bidx) := st
  if stop > 0 && idx > stop then return none
  let firstAt := fun (nodes : Array NewInst) (ks : List (Int × Int)) =>
    ks.findSomeM? fun (e, k) => do
      let n ← aget nodes k
      return if entryAtIdx n.info idx start then some (e, k, n.inst.stmt) else none
  if c.newNodesIdx ≤ c.perm.size then
    let ks ← (irange aidx c.perm.size).mapM fun e => return (e, ← aget c.perm e)
    if let some (e, k, s) := ← firstAt c.ir.newNodes ks then
      return some (.newNode k, s, (idx, e + 1, bidx))
  if !c.pendingPerm.isEmpty then
    let ks ← (irange bidx c.pendingPerm.size).mapM fun e => return (e, (← aget c.pendingPerm e).1)
    if let some (e, k, s) := ← firstAt c.pendingNodes ks then
      return some (.pending k, s, (idx, aidx, e + 1))
  if idx > c.ir.stmts.size then return none
  return some (.stmt idx, (← aget c.ir.stmts idx).stmt, (idx + 1, aidx, bidx))

/-- Changes the statement at a `PeekLoc`, as Julia does by changing the vectors of a `PhiNode`. -/
def setPeek (loc : PeekLoc) (s : Stmt) : CM Unit := do
  let c ← get
  match loc with
  | .stmt i => set { c with ir := ← c.ir.modify i ({ · with stmt := s }) }
  | .newNode i => set { c with ir := ← c.ir.modify (c.ir.stmts.size + i) ({ · with stmt := s }) }
  | .pending i =>
    let n ← aget c.pendingNodes i
    set { c with pendingNodes := ← aset c.pendingNodes i { n with inst := { n.inst with stmt := s } } }

/-- Deletes the entry of the first edge from `frm`, with `findfirst` and two `deleteat!`. -/
def deletePhiEdge (frm : Int) (edges : List Int) (values : List (Option Opnd)) : Stmt :=
  match edges.findIdx? (· == frm) with
  | some i => .phi (edges.eraseIdx i) (values.eraseIdx i)
  | none => .phi edges values

/-- The loop over the φ-nodes of a block that is already (partly) compacted. -/
def killPhiEdgesDone (frm : Int) : List Int → CM Unit
  | [] => pure ()
  | idx :: rest => do
    match (← (← get).res idx).stmt with
    | .phi edges values => setResStmt idx (deletePhiEdge frm edges values); killPhiEdgesDone frm rest
    | s => if s.isNothing then killPhiEdgesDone frm rest

/-- The loop over the φ-nodes of a block that is not compacted yet. -/
def killPhiEdgesAhead (frm start stop : Int) : Nat → (Int × Int × Int) → CM Unit
  | 0, _ => throw "outOfBudget"
  | fuel + 1, st => do
    match ← (← get).peek start stop st with
    | none => pure ()
    | some (loc, s, st) =>
      if !s.isValidPhiblock then return
      if let .phi edges values := s then setPeek loc (deletePhiEdge frm edges values)
      killPhiEdgesAhead frm start stop fuel st

/-- `findfirst(x -> x == v, xs)`, as an index from 1. -/
def findfirst? (xs : Array Int) (v : Int) : Option Int :=
  (xs.findIdx? (· == v)).map fun i => (i : Int) + 1

/-- `result_bbs[i]`, changed. -/
def modBB (i : Int) (f : SBlock → SBlock) : CM Unit := do
  let c ← get
  let bbs ← aset c.cfg.resultBBs i (f (← aget c.cfg.resultBBs i))
  set { c with cfg := { c.cfg with resultBBs := bbs } }

/-- `kill_edge_terminator!(compact, active_bb, from, to)`

Julia source: Compiler/src/ssair/ir.jl:1508-1586 @ 66a914b83c971861d1ff169732955a965a517586
```julia
"""
    kill_edge_terminator!(compact::IncrementalCompact, active_bb::Int, from::Int, to::Int)

Kill a CFG edge while compacting a terminator in `active_bb`. Assumes all PhiNode
block statements in `to` have already been processed, so the active BB may only
scan the compacted prefix when `to == active_bb`. `from` and `to` are non-renamed indices.
"""
function kill_edge_terminator!(compact::IncrementalCompact, active_bb::Int, from::Int, to::Int)
    # Note: We recursively kill as many edges as are obviously dead.
    (; bb_rename_pred, bb_rename_succ, result_bbs, domtree, domtree_cache) = compact.cfg_transform
    preds = result_bbs[bb_rename_succ[to]].preds
    succs = result_bbs[bb_rename_pred[from]].succs
    deleteat!(preds, findfirst(x::Int->x==bb_rename_pred[from], preds)::Int)
    deleteat!(succs, findfirst(x::Int->x==bb_rename_succ[to], succs)::Int)
    if domtree !== nothing
        domtree_delete_edge!(domtree, result_bbs, bb_rename_pred[from], bb_rename_succ[to];
                             cache=domtree_cache::DomTreeCache)
    end
    # Check if the block is now dead
    if length(preds) == 0 || (domtree !== nothing && bb_unreachable(domtree, bb_rename_succ[to]))
        to_succs = result_bbs[bb_rename_succ[to]].succs
        for succ in copy(to_succs)
            new_succ = findfirst(x::Int->x==succ, bb_rename_pred)
            new_succ === nothing && continue
            kill_edge_terminator!(compact, active_bb, to, new_succ)
        end
        empty!(preds)
        empty!(to_succs)
        if to < active_bb
            # Kill all statements in the block
            stmts = result_bbs[bb_rename_succ[to]].stmts
            for stmt in stmts
                compact.result[stmt][:stmt] = nothing
            end
            compact.result[last(stmts)][:stmt] = ReturnNode()
        else
            # Tell compaction to not schedule this block. A value of -2 here
            # indicates that the block is not to be scheduled, but there should
            # still be an (unreachable) BB inserted into the final IR to avoid
            # disturbing the BB numbering.
            bb_rename_succ[to] = -2
        end
    else
        # Remove this edge from all phi nodes in `to` block
        # NOTE: It is possible for `to` to contain only `nothing` statements,
        #       so we must be careful to stop at its last statement
        if to <= active_bb
            bb = result_bbs[bb_rename_succ[to]]
            stmts = compacted_stmt_range(compact, bb, active_bb, to)
            idx = first(stmts)
            while idx <= last(stmts)
                stmt = compact.result[idx][:stmt]
                if stmt === nothing
                    idx += 1
                    continue
                end
                isa(stmt, PhiNode) || break
                i = findfirst(x::Int32->x==bb_rename_pred[from], stmt.edges)
                if i !== nothing
                    deleteat!(stmt.edges, i)
                    deleteat!(stmt.values, i)
                end
                idx += 1
            end
        else
            stmts = compact.ir.cfg.blocks[to].stmts
            for stmt in CompactPeekIterator(compact, first(stmts), last(stmts))
                is_valid_phiblock_stmt(stmt) || break
                isa(stmt, PhiNode) || continue
                i = findfirst(x::Int32->x==from, stmt.edges)
                if i !== nothing
                    deleteat!(stmt.edges, i)
                    deleteat!(stmt.values, i)
                end
            end
        end
    end
    nothing
end
```
Every call deletes an edge or throws, so one more than the number of edges is enough fuel. -/
def killEdgeTerminator : Nat → Int → Int → Int → CM Unit
  | 0, _, _, _ => throw "outOfBudget"
  | fuel + 1, activeBB, frm, to => do
    let c ← get
    let toR ← aget c.cfg.renameSucc to
    let preds := (← aget c.cfg.resultBBs toR).preds
    let frmR ← aget c.cfg.pred frm
    let _ ← aget c.cfg.resultBBs frmR
    let i ← findfirstInt preds frmR
    modBB toR fun b => { b with preds := b.preds.eraseIdxIfInBounds i }
    let succs := (← aget (← get).cfg.resultBBs frmR).succs
    let j ← findfirstInt succs toR
    modBB frmR fun b => { b with succs := b.succs.eraseIdxIfInBounds j }
    let c ← get
    if let some dt := c.cfg.domtree then
      let dt ← domtreeDeleteEdge! dt (SCFG.domBlocks ⟨c.cfg.resultBBs, #[]⟩) frmR toR
      set { c with cfg := { c.cfg with domtree := some dt } }
    let c ← get
    let toBB ← aget c.cfg.resultBBs toR
    let dead ← if toBB.preds.isEmpty then pure true else match c.cfg.domtree with
      | some dt => bbUnreachable dt toR
      | none => pure false
    if dead then
      for succ in toBB.succs do
        let c ← get
        match findfirst? c.cfg.pred succ with
        | none => pure ()
        | some newSucc => killEdgeTerminator fuel activeBB to newSucc
      modBB toR fun b => { b with preds := #[], succs := #[] }
      if to < activeBB then
        let bb ← aget (← get).cfg.resultBBs (← aget (← get).cfg.renameSucc to)
        for i in irange bb.first bb.last do setResStmt i .nothing
        setResStmt bb.last (.ret none)
      else
        let c ← get
        set { c with cfg := { c.cfg with renameSucc := ← aset c.cfg.renameSucc to (-2) } }
    else if to ≤ activeBB then
      let bb ← aget (← get).cfg.resultBBs (← aget (← get).cfg.renameSucc to)
      -- `compacted_stmt_range`
      let resultIdx := (← get).resultIdx
      let last := if to == activeBB then resultIdx - 1 else bb.last
      killPhiEdgesDone (← aget (← get).cfg.pred frm) (irange bb.first last)
    else
      let c ← get
      let bb ← c.irBlock to
      let fuel := (bb.last - bb.first + 2).toNat + c.perm.size + c.pendingPerm.size + 1
      killPhiEdgesAhead frm bb.first bb.last fuel (bb.first, c.newNodesIdx, 1)

/-- The number of edges is a bound on the calls of `kill_edge_terminator!`. -/
def Compact.killFuel (c : Compact) : Nat := edgeCount (SCFG.domBlocks ⟨c.cfg.resultBBs, #[]⟩) + 1

/-! ## Processing a statement -/

/-- `may_replace_phi(values, phi_bb, idx)`

Julia source: Compiler/src/ssair/ir.jl:1862-1876 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function may_replace_phi(values::Vector{Any}, phi_bb::BasicBlock, idx::Int)
    length(values) == 1 || return false
    isassigned(values, 1) || return false
    length(phi_bb.preds) == 1 || return false

    # Don't remove the phi node if it is before the definition of its value
    # because doing so can create forward references. This should only
    # happen with dead loops, but can cause problems when optimization
    # passes look at all code, dead or not. This check should be
    # unnecessary when DCE can remove those dead loops entirely, so this is
    # just to be safe.
    v = values[1]
    before_def = isa(v, OldSSAValue)
    return !before_def
end
```
-/
def mayReplacePhi (values : List (Option Opnd)) (phiBB : SBlock) : Option Opnd :=
  match values with
  | [some v] =>
    if phiBB.preds.size == 1 then
      match v with
      | .old _ => none
      | v => some v
    else none
  | _ => none

def setRename (idx : Int) (r : Rename) : CM Unit := do
  let c ← get
  set { c with ssaRename := ← aset c.ssaRename idx r }

/-- The value of `bb_rename_succ` for a jump target, which must not be a dead block. -/
def renameLabel (l : Int) : CM Int := do
  let label ← aget (← get).cfg.renameSucc l
  jassert (label > 0)
  return label

/-- `process_node!(compact, result_idx, inst, idx, processed_idx, active_bb, do_rename_ssa)`

Julia source: Compiler/src/ssair/ir.jl:1604-1860 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function process_node!(compact::IncrementalCompact, result_idx::Int, inst::Instruction, idx::Int, processed_idx::Int, active_bb::Int, do_rename_ssa::Bool)
    stmt = inst[:stmt]
    (; result, ssa_rename, late_fixup, used_ssas, new_new_used_ssas) = compact
    (; cfg_transforms_enabled, fold_constant_branches, bb_rename_succ, bb_rename_pred, result_bbs) = compact.cfg_transform
    mark_refined! = Refiner(result.flag, result_idx)
    already_inserted_phi_arg = already_inserted_ssa(compact, processed_idx)
    if stmt === nothing
        ssa_rename[idx] = stmt
    elseif isa(stmt, OldSSAValue)
        ssa_rename[idx] = ssa_rename[stmt.id]
    elseif isa(stmt, GotoNode) && cfg_transforms_enabled
        stmt.label < 0 && (println(stmt); println(compact))
        label = bb_rename_succ[stmt.label]
        @assert label > 0
        ssa_rename[idx] = SSAValue(result_idx)
        result[result_idx][:stmt] = GotoNode(label)
        result_idx += 1
    elseif isa(stmt, GlobalRef)
        # Fold GlobalRef inline only when it is a world1_constant,
        # otherwise it should be a BindingPartition before this transformation.
        total_flags = IR_FLAG_CONSISTENT | IR_FLAG_EFFECT_FREE | IR_FLAG_NOTHROW
        flag = result[result_idx][:flag]
        if has_flag(flag, total_flags) && world1_const(stmt)
            ssa_rename[idx] = stmt
        else
            ssa_rename[idx] = SSAValue(result_idx)
            result[result_idx][:stmt] = stmt
            result_idx += 1
        end
    elseif isa(stmt, Core.BindingPartition)
        # A constant binding can be moved into argument position.
        total_flags = IR_FLAG_CONSISTENT | IR_FLAG_EFFECT_FREE | IR_FLAG_NOTHROW
        flag = result[result_idx][:flag]
        if has_flag(flag, total_flags)
            ssa_rename[idx] = stmt
        else
            ssa_rename[idx] = SSAValue(result_idx)
            result[result_idx][:stmt] = stmt
            result_idx += 1
        end
    elseif isa(stmt, GotoNode)
        ssa_rename[idx] = SSAValue(result_idx)
        result[result_idx][:stmt] = stmt
        result_idx += 1
    elseif isa(stmt, GotoIfNot) && cfg_transforms_enabled
        stmt = renumber_ssa2!(stmt, ssa_rename, used_ssas, new_new_used_ssas, late_fixup, result_idx, do_rename_ssa, mark_refined!)::GotoIfNot
        result[result_idx][:stmt] = stmt
        cond = stmt.cond
        if fold_constant_branches
            if !isa(cond, Bool)
                condT = widenconditional(argextype(cond, compact))
                isa(condT, Const) || @goto bail
                kill_current_use!(compact, cond)
                cond = condT.val
                isa(cond, Bool) || @goto bail
            end
            if cond
                ssa_rename[idx] = nothing
                result[result_idx][:stmt] = nothing
                kill_edge_terminator!(compact, active_bb, active_bb, stmt.dest)
                # Don't increment result_idx => Drop this statement
            else
                label = bb_rename_succ[stmt.dest]
                @assert label > 0
                ssa_rename[idx] = SSAValue(result_idx)
                result[result_idx][:stmt] = GotoNode(label)
                kill_edge_terminator!(compact, active_bb, active_bb, active_bb+1)
                result_idx += 1
            end
        else
            @label bail
            label = bb_rename_succ[stmt.dest]
            @assert label > 0
            ssa_rename[idx] = SSAValue(result_idx)
            result[result_idx][:stmt] = GotoIfNot(cond, label)
            result_idx += 1
        end
    elseif cfg_transforms_enabled && isa(stmt, EnterNode)
        stmt = renumber_ssa2!(stmt, ssa_rename, used_ssas, new_new_used_ssas, late_fixup, result_idx, do_rename_ssa, mark_refined!)::EnterNode
        if stmt.catch_dest != 0
            label = bb_rename_succ[stmt.catch_dest]
            @assert label > 0
            result[result_idx][:stmt] = EnterNode(stmt, label)
        else
            result[result_idx][:stmt] = stmt
        end
        ssa_rename[idx] = SSAValue(result_idx)
        result_idx += 1
    elseif isa(stmt, Expr)
        stmt = renumber_ssa2!(stmt, ssa_rename, used_ssas, new_new_used_ssas, late_fixup, result_idx, do_rename_ssa, mark_refined!)::Expr
        if isexpr(stmt, :throw_undef_if_not)
            cond = stmt.args[2]
            if isa(cond, Bool) && cond === true
                # cond was folded to true - this statement
                # is dead.
                ssa_rename[idx] = nothing
                return result_idx
            end
        elseif isexpr(stmt, :leave)
            let i = 1
                while i <= length(stmt.args)
                    if stmt.args[i] === nothing
                        deleteat!(stmt.args, i)
                    else
                        i += 1
                    end
                end
            end
            if isempty(stmt.args)
                # This :leave is dead
                ssa_rename[idx] = nothing
                return result_idx
            end
        end
        typ = inst[:type]
        if isa(typ, Const) && is_inlineable_constant(typ.val)
            ssa_rename[idx] = quoted(typ.val)
        else
            ssa_rename[idx] = SSAValue(result_idx)
        end
        result[result_idx][:stmt] = stmt
        result_idx += 1
    elseif isa(stmt, PiNode)
        # As an optimization, we eliminate any trivial pinodes. For performance, we use ===
        # type equality. We may want to consider using == in either a separate pass or if
        # performance turns out ok
        stmt = renumber_ssa2!(stmt, ssa_rename, used_ssas, new_new_used_ssas, late_fixup, result_idx, do_rename_ssa, mark_refined!)::PiNode
        pi_val = stmt.val
        if isa(pi_val, SSAValue)
            if stmt.typ === result[pi_val.id][:type]
                used_ssas[pi_val.id] -= 1
                ssa_rename[idx] = pi_val
                return result_idx
            end
        elseif isa(pi_val, Argument)
            if stmt.typ === compact.ir.argtypes[pi_val.n]
                ssa_rename[idx] = pi_val
                return result_idx
            end
        elseif !isa(pi_val, AnySSAValue) && !isa(pi_val, GlobalRef) && !isa(pi_val, Core.BindingPartition)
            pi_val′ = isa(pi_val, QuoteNode) ? pi_val.value : pi_val
            stmttyp = stmt.typ
            if isa(stmttyp, Const) ? pi_val′ === stmttyp.val : typeof(pi_val′) === stmttyp
                ssa_rename[idx] = pi_val
                return result_idx
            end
        end
        ssa_rename[idx] = SSAValue(result_idx)
        result[result_idx][:stmt] = stmt
        result_idx += 1
    elseif isa(stmt, ReturnNode) || isa(stmt, UpsilonNode) || isa(stmt, GotoIfNot) || isa(stmt, EnterNode)
        ssa_rename[idx] = SSAValue(result_idx)
        result[result_idx][:stmt] = renumber_ssa2!(stmt, ssa_rename, used_ssas, new_new_used_ssas, late_fixup, result_idx, do_rename_ssa, mark_refined!)
        result_idx += 1
    elseif isa(stmt, PhiNode)
        # N.B.: For PhiNodes, this needs to be at the top, since PhiNodes
        # can self-reference.
        ssa_rename[idx] = SSAValue(result_idx)
        if cfg_transforms_enabled
            # Rename phi node edges
            let bb_rename_pred=bb_rename_pred
                map!(i::Int32->i == 0 ? 0 : bb_rename_pred[i], stmt.edges, stmt.edges)
            end

            # Remove edges and values associated with dead blocks. Entries in
            # `values` can be undefined when the phi node refers to something
            # that is not defined. (This is not a sign that the compiler is
            # unintentionally leaving some entries in `values` uninitialized.)
            # For example, consider a reference to a variable that is only
            # defined if some branch is taken.
            #
            # In order to leave undefined values undefined (undefined-ness is
            # not a value we can copy), we copy only the edges and (defined)
            # values we want to keep to new arrays initialized with undefined
            # elements.

            edges = Vector{Int32}(undef, length(stmt.edges))
            values = Vector{Any}(undef, length(stmt.values))
            new_index = 1
            for old_index in 1:length(stmt.edges)
                if stmt.edges[old_index] > 0
                    edges[new_index] = stmt.edges[old_index]
                    if isassigned(stmt.values, old_index)
                        values[new_index] = stmt.values[old_index]
                    end
                    new_index += 1
                end
            end
            resize!(edges, new_index-1)
            resize!(values, new_index-1)
        else
            edges = stmt.edges
            values = stmt.values
        end

        values = process_phinode_values(values, late_fixup, already_inserted_phi_arg, result_idx, ssa_rename, used_ssas, new_new_used_ssas, do_rename_ssa, mark_refined!)

        # Quick egality check for PhiNode that may be replaced with its incoming
        # value without needing to set the `Refined` flag. We can't do the actual
        # refinement check, because we do not have access to the lattice here.
        # Users may call `reprocess_phi_node!` inside the compaction loop to
        # revisit PhiNodes with the proper lattice refinement check.
        if may_replace_phi(values, cfg_transforms_enabled ?
                result_bbs[bb_rename_succ[active_bb]] :
                compact.ir.cfg.blocks[active_bb], idx) && argextype(values[1], compact) === inst[:type]
            # There's only one predecessor left - just replace it
            v = values[1]
            @assert !isa(v, NewSSAValue)
            if isa(v, SSAValue)
                used_ssas[v.id] -= 1
            end
            ssa_rename[idx] = v
        else
            result[result_idx][:stmt] = PhiNode(edges, values)
            result_idx += 1
        end
    elseif isa(stmt, PhiCNode)
        ssa_rename[idx] = SSAValue(result_idx)
        values = stmt.values
        if cfg_transforms_enabled
            # Filter arguments that come from dead blocks
            values = Any[]
            for value in stmt.values
                if isa(value, SSAValue)
                    blk = block_for_inst(compact.ir.cfg, value.id)
                    if bb_rename_pred[blk] < 0
                        continue
                    end
                end
                push!(values, value)
            end
        end
        result[result_idx][:stmt] = PhiCNode(process_phinode_values(values, late_fixup, already_inserted_phi_arg, result_idx, ssa_rename, used_ssas, new_new_used_ssas, do_rename_ssa, mark_refined!))
        result_idx += 1
    else
        if isa(stmt, SSAValue)
            # identity assign, replace uses of this ssa value with its result
            if do_rename_ssa
                stmt = ssa_rename[stmt.id]
            end
        elseif isa(stmt, NewSSAValue)
            if stmt.id > 0
                # Negative ids reference new_new_nodes and must remain NewSSAValue.
                stmt = SSAValue(stmt.id)
            end
        else
            # Constant assign, replace uses of this ssa value with its result
        end
        if has_flag(inst, IR_FLAG_REFINED) && !isa(stmt, Refined)
            # If we're compacting away an instruction that was marked as refined,
            # leave a marker in the ssa_rename, so we can taint any users.
            stmt = Refined(stmt)
        end
        ssa_rename[idx] = stmt
    end
    return result_idx
end
```
-/
def processNode (resultIdx : Int) (inst : Inst) (idx processedIdx activeBB : Int) (doRename : Bool) :
    CM Int := do
  let stmt := inst.stmt
  let enabled := (← get).cfg.enabled
  let keep := fun (s : Stmt) => do
    setRename idx { val := .ssa resultIdx }
    setResStmt resultIdx s
    return resultIdx + 1
  -- Here `ssa_rename[idx]` changes first, so a statement that uses itself finds the new value.
  let keepRenumbered := do
    setRename idx { val := .ssa resultIdx }
    setResStmt resultIdx (← renumberStmt stmt resultIdx doRename)
    return resultIdx + 1
  match stmt with
  | .val (.lit .nothing) => setRename idx { val := .lit .nothing }; return resultIdx
  | .val (.old id) => setRename idx (← aget (← get).ssaRename id); return resultIdx
  | .goto l => if enabled then keep (.goto (← renameLabel l)) else keep stmt
  | .gotoifnot _ dest =>
    if !enabled then return ← keepRenumbered
    let stmt ← renumberStmt stmt resultIdx doRename
    let .gotoifnot cond _ := stmt | throw "julia:TypeError"
    setResStmt resultIdx stmt
    let bail := fun (cond : Opnd) => do keep (.gotoifnot cond (← renameLabel dest))
    if !(← get).cfg.foldConstantBranches then return ← bail cond
    let cond ← match cond with
      | .lit (.bool _) => pure cond
      | _ => match ← (← get).argextype cond with
        | .const v => killCurrentUse cond; pure (.lit v)
        | _ => return ← bail cond
    match cond with
    | .lit (.bool true) =>
      setRename idx { val := .lit .nothing }
      setResStmt resultIdx .nothing
      killEdgeTerminator (← get).killFuel activeBB activeBB dest
      return resultIdx
    | .lit (.bool false) =>
      let _ ← keep (.goto (← renameLabel dest))
      killEdgeTerminator (← get).killFuel activeBB activeBB (activeBB + 1)
      return resultIdx + 1
    | cond => bail cond
  | .enter dest _ =>
    if !enabled then return ← keepRenumbered
    let stmt ← renumberStmt stmt resultIdx doRename
    if dest != 0 then
      let .enter _ scope := stmt | throw "julia:TypeError"
      keep (.enter (← renameLabel dest) scope)
    else keep stmt
  | .expr .. | .leave _ | .throwUndefIfNot _ =>
    let stmt ← renumberStmt stmt resultIdx doRename
    let stmt ← match stmt with
      | .throwUndefIfNot (.lit (.bool true)) =>
        setRename idx { val := .lit .nothing }
        setResStmt resultIdx stmt
        return resultIdx
      | .leave args => match args.filter (· != .lit .nothing) with
        | [] =>
          setRename idx { val := .lit .nothing }
          setResStmt resultIdx (.leave [])
          return resultIdx
        | args => pure (.leave args)
      | s => pure s
    let resultIdx ← keep stmt
    if let .const v := inst.ty then
      if v.inlineable then setRename idx { val := .lit v }
    return resultIdx
  | .pi .. =>
    let stmt ← renumberStmt stmt resultIdx doRename
    let .pi v typ := stmt | throw "julia:TypeError"
    match v with
    | .ssa id =>
      if typ == (← (← get).res id).ty then
        bumpUsed id (-1)
        setRename idx { val := v }
        return resultIdx
    | .arg n =>
      if typ == (← aget (← get).ir.argtypes n) then
        setRename idx { val := v }
        return resultIdx
    | .lit l =>
      if (match typ with | .const l' => l == l' | t => l.typeof == t) then
        setRename idx { val := v }
        return resultIdx
    | _ => pure ()
    keep stmt
  | .ret _ | .upsilon _ => keepRenumbered
  | .phi edges values =>
    setRename idx { val := .ssa resultIdx }
    let (edges, values) ← if enabled then do
        let pred := (← get).cfg.pred
        let edges ← edges.mapM fun (i : Int) => if i == 0 then pure 0 else aget pred i
        -- `stmt.values` is as long as `stmt.edges`
        let kept := (edges.zip values).filter fun (e, _) => e > 0
        pure (kept.map (·.1), kept.map (·.2))
      else pure (edges, values)
    let values ← processPhiValues processedIdx resultIdx doRename values
    let c ← get
    let phiBB ← if enabled then aget c.cfg.resultBBs (← aget c.cfg.renameSucc activeBB) else c.irBlock activeBB
    match mayReplacePhi values phiBB with
    | some v =>
      if (← c.argextype v) == inst.ty then
        match v with
        | .new _ => throw "julia:AssertionError"
        | .ssa id => bumpUsed id (-1)
        | _ => pure ()
        setRename idx { val := v }
        return resultIdx
    | none => pure ()
    setResStmt resultIdx (.phi edges values)
    return resultIdx + 1
  | .phic values =>
    setRename idx { val := .ssa resultIdx }
    let c ← get
    let values ← if enabled then
        values.filterM fun (v : Option Opnd) => match v with
          | some (.ssa id) => return (← aget c.cfg.pred (← blockForInst c.ir.cfg id)) ≥ 0
          | none => throw "julia:UndefRefError"
          | _ => pure true
      else pure values
    setResStmt resultIdx (.phic (← processPhiValues processedIdx resultIdx doRename values))
    return resultIdx + 1
  | .val v =>
    let r : Rename ← match v with
      | .ssa id => if doRename then aget (← get).ssaRename id else pure { val := v }
      | .new id => pure { val := if id > 0 then .ssa id else v }
      | v => pure { val := v }
    setRename idx (if hasFlag inst.flag IR_FLAG_REFINED then { r with refined := true } else r)
    return resultIdx

/-- `reprocess_phi_node!(𝕃ₒ, compact, phi, old_idx)`, with `⊑` of the lattice as an argument.

Julia source: Compiler/src/ssair/ir.jl:1878-1892 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function reprocess_phi_node!(𝕃ₒ::AbstractLattice, compact::IncrementalCompact, phi::PhiNode, old_idx::Int)
    phi_bb = compact.active_result_bb
    did_just_finish_bb(compact) && (phi_bb -= 1)
    may_replace_phi(phi.values, compact.cfg_transform.result_bbs[phi_bb], compact.idx) || return false

    # There's only one predecessor left - just replace it
    v = phi.values[1]
    if !⊑(𝕃ₒ, compact[compact.ssa_rename[old_idx]][:type], argextype(v, compact))
        v = Refined(v)
    end
    compact.ssa_rename[old_idx] = v

    delete_inst_here!(compact)
    return true
end
```
-/
def reprocessPhiNode (le : Ty → Ty → Bool) (values : List (Option Opnd)) (oldIdx : Int) : CM Bool := do
  let c ← get
  let phiBB := if ← c.didJustFinishBB then c.activeResultBB - 1 else c.activeResultBB
  match mayReplacePhi values (← aget c.cfg.resultBBs phiBB) with
  | none => return false
  | some v =>
    let renamed ← aget c.ssaRename oldIdx
    if renamed.refined then throw "julia:MethodError"
    let refined := !le (← c.get renamed.val).ty (← c.argextype v)
    setRename oldIdx { val := v, refined }
    deleteInstHere
    return true

/-! ## The iteration -/

/-- `stmts_awaiting_insertion(compact, idx)`

Julia source: Compiler/src/ssair/ir.jl:1949-1957 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function stmts_awaiting_insertion(compact::IncrementalCompact, idx::Int)

    new_node_waiting = compact.new_nodes_idx <= length(compact.perm) &&
        compact.ir.new_nodes.info[compact.perm[compact.new_nodes_idx]].pos <= idx
    pending_node_waiting = !isempty(compact.pending_perm) &&
        compact.pending_nodes.info[compact.pending_perm[1]].pos <= idx

    return new_node_waiting || pending_node_waiting
end
```
-/
def Compact.stmtsAwaitingInsertion (c : Compact) (idx : Int) : JM Bool := do
  let newNode ← if c.newNodesIdx ≤ c.perm.size then
      pure (decide ((← aget c.ir.newNodes (← aget c.perm c.newNodesIdx)).info.pos ≤ idx))
    else pure false
  let pending ← if c.pendingPerm.isEmpty then pure false else
    pure (decide ((← aget c.pendingNodes (← aget c.pendingPerm 1).1).info.pos ≤ idx))
  return newNode || pending

/-- `process_newnode!(compact, new_idx, new_node_entry, new_node_info, idx, active_bb, do_rename_ssa)`

Julia source: Compiler/src/ssair/ir.jl:1959-1973 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function process_newnode!(compact::IncrementalCompact, new_idx::Int, new_node_entry::Instruction, new_node_info::NewNodeInfo, idx::Int, active_bb::Int, do_rename_ssa::Bool)
    old_result_idx = compact.result_idx
    bb = compact.ir.cfg.blocks[active_bb]
    node = compact.result[old_result_idx]
    node[] = new_node_entry
    result_idx = process_node!(compact, old_result_idx, node, new_idx, idx - 1, active_bb, do_rename_ssa)
    compact.result_idx = result_idx
    # If this instruction has reverse affinity and we were at the end of a basic block,
    # finish it now.
    if new_node_info.attach_after && idx == last(bb.stmts)+1 && !stmts_awaiting_insertion(compact, idx-1)
        active_bb += 1
        finish_current_bb!(compact, active_bb, old_result_idx)
    end
    return (old_result_idx, result_idx, active_bb)
end
```
-/
def processNewNode (newIdx : Int) (node : NewInst) (idx activeBB : Int) (doRename : Bool) :
    CM (Int × Int × Int) := do
  let c ← get
  let oldResultIdx := c.resultIdx
  let bb ← c.irBlock activeBB
  set { c with result := ← aset c.result oldResultIdx (some node.inst) }
  let resultIdx ← processNode oldResultIdx node.inst newIdx (idx - 1) activeBB doRename
  modify fun c => { c with resultIdx := resultIdx }
  if node.info.attachAfter && idx == bb.last + 1 && !(← (← get).stmtsAwaitingInsertion (idx - 1)) then
    let _ ← finishCurrentBB (activeBB + 1) (some oldResultIdx)
    return (oldResultIdx, resultIdx, activeBB + 1)
  return (oldResultIdx, resultIdx, activeBB)

/-- Whether a new node comes next: `info.attach_after ? info.pos == idx - 1 : info.pos == idx`. -/
def NewNodeInfo.isNext (info : NewNodeInfo) (idx : Int) : Bool :=
  if info.attachAfter then info.pos == idx - 1 else info.pos == idx

/-- `while compact.new_nodes_idx <= length(compact.perm) ... end` for a dead block. -/
def dropNewNodes (last : Int) : Nat → CM Unit
  | 0 => throw "outOfBudget"
  | fuel + 1 => do
    let c ← get
    if c.newNodesIdx ≤ c.perm.size then
      if (← aget c.ir.newNodes (← aget c.perm c.newNodesIdx)).info.pos ≤ last then
        set { c with newNodesIdx := c.newNodesIdx + 1 }
        dropNewNodes last fuel

/-- `while !isempty(compact.pending_perm) ... end` for a dead block. -/
def dropPending (last : Int) : Nat → CM Unit
  | 0 => throw "outOfBudget"
  | fuel + 1 => do
    let c ← get
    if !c.pendingPerm.isEmpty then
      if (← aget c.pendingNodes (← aget c.pendingPerm 1).1).info.pos ≤ last then
        let (_, pendingPerm) ← heappop c.pendingPerm
        set { c with pendingPerm }
        dropPending last fuel

/-- `iterate_compact(compact)`: the next `old_idx => result_idx`, or `none` at the end. Every
`@goto restart` is a recursive call.

Julia source: Compiler/src/ssair/ir.jl:2038-2119 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function iterate_compact(compact::IncrementalCompact)
    # Create label to dodge recursion so that we don't stack overflow
    @label restart

    idx = compact.idx
    active_bb = compact.active_bb

    old_result_idx = compact.result_idx
    if idx > length(compact.ir.stmts) && (compact.new_nodes_idx > length(compact.perm))
        return nothing
    end
    if length(compact.result) < old_result_idx
        resize!(compact, old_result_idx)
    end
    bb = compact.ir.cfg.blocks[active_bb]
    (; cfg_transforms_enabled, bb_rename_succ) = compact.cfg_transform
    if cfg_transforms_enabled && active_bb > 1 && active_bb <= length(bb_rename_succ) && bb_rename_succ[active_bb] <= -1
        # Dead block, so kill the entire block.
        compact.idx = last(bb.stmts)
        # Pop any remaining insertion nodes, also those attached after the last statement
        while compact.new_nodes_idx <= length(compact.perm)
            entry = compact.ir.new_nodes.info[compact.perm[compact.new_nodes_idx]]
            entry.pos <= compact.idx || break
            compact.new_nodes_idx += 1
        end
        while !isempty(compact.pending_perm)
            info = compact.pending_nodes.info[compact.pending_perm[1]];
            info.pos <= compact.idx || break
            heappop!(compact.pending_perm, By(x::Int -> compact.pending_nodes.info[x].pos))
        end
        # Move to next block
        compact.idx += 1
        compact.active_bb += 1
        if finish_current_bb!(compact, active_bb, old_result_idx, true)
            return iterate_compact(compact)
        else
            return Pair{Int,Int}(compact.idx-1, old_result_idx)
        end
    end
    if compact.new_nodes_idx <= length(compact.perm) &&
        (info = compact.ir.new_nodes.info[compact.perm[compact.new_nodes_idx]];
         info.attach_after ? info.pos == idx - 1 : info.pos == idx)
        new_idx = compact.perm[compact.new_nodes_idx]
        compact.new_nodes_idx += 1
        new_node_entry = compact.ir.new_nodes.stmts[new_idx]
        new_node_info = compact.ir.new_nodes.info[new_idx]
        new_idx += length(compact.ir.stmts)
        (old_result_idx, result_idx, active_bb) =
                process_newnode!(compact, new_idx, new_node_entry, new_node_info, idx, active_bb, true)
        compact.active_bb = active_bb
        old_result_idx == result_idx && @goto restart
        return Pair{Int,Int}(new_idx, old_result_idx)
    elseif !isempty(compact.pending_perm) &&
        (info = compact.pending_nodes.info[compact.pending_perm[1]];
         info.attach_after ? info.pos == idx - 1 : info.pos == idx)
        new_idx = heappop!(compact.pending_perm, By(x::Int -> compact.pending_nodes.info[x].pos))
        new_node_entry = compact.pending_nodes.stmts[new_idx]
        new_node_info = compact.pending_nodes.info[new_idx]
        new_idx += length(compact.ir.stmts) + length(compact.ir.new_nodes)
        (old_result_idx, result_idx, active_bb) =
                process_newnode!(compact, new_idx, new_node_entry, new_node_info, idx, active_bb, false)
        compact.active_bb = active_bb
        old_result_idx == result_idx && @goto restart
        return Pair{Int,Int}(new_idx, old_result_idx)
    end
    # This will get overwritten in future iterations if
    # result_idx is not, incremented, but that's ok and expected
    compact.result[old_result_idx] = compact.ir.stmts[idx]
    result_idx = process_node!(compact, old_result_idx, compact.ir.stmts[idx], idx, idx, active_bb, true)
    compact.result_idx = result_idx
    if idx == last(bb.stmts) && !stmts_awaiting_insertion(compact, idx)
        finish_current_bb!(compact, active_bb, old_result_idx)
        active_bb += 1
    end
    compact.idx = idx + 1
    compact.active_bb = active_bb
    if old_result_idx == compact.result_idx
        @goto restart
    end
    @assert isassigned(compact.result.stmt, old_result_idx)
    return Pair{Int,Int}(compact.idx-1, old_result_idx)
end
```
-/
def iterateCompact : Nat → CM (Option (Int × Int))
  | 0 => throw "outOfBudget"
  | fuel + 1 => do
    let c ← get
    let idx := c.idx
    let activeBB := c.activeBB
    let oldResultIdx := c.resultIdx
    if idx > c.ir.stmts.size && c.newNodesIdx > c.perm.size then return none
    if c.result.size < oldResultIdx then set (c.resize oldResultIdx)
    let c ← get
    let bb ← c.irBlock activeBB
    let dead ← if c.cfg.enabled && activeBB > 1 && activeBB ≤ c.cfg.renameSucc.size then
        pure (decide ((← aget c.cfg.renameSucc activeBB) ≤ -1))
      else pure false
    if dead then
      dropNewNodes bb.last (c.perm.size + 1)
      dropPending bb.last (c.pendingPerm.size + 1)
      modify fun c => { c with idx := bb.last + 1, activeBB := c.activeBB + 1 }
      if ← finishCurrentBB activeBB (some oldResultIdx) true then return ← iterateCompact fuel
      else return some ((← get).idx - 1, oldResultIdx)
    let next? : Option Int ← if c.newNodesIdx ≤ c.perm.size then do
        let k ← aget c.perm c.newNodesIdx
        pure (if (← aget c.ir.newNodes k).info.isNext idx then some k else none)
      else pure none
    if let some k := next? then
      set { c with newNodesIdx := c.newNodesIdx + 1 }
      let newIdx := k + c.ir.stmts.size
      let (old, new, activeBB) ← processNewNode newIdx (← aget c.ir.newNodes k) idx activeBB true
      modify fun c => { c with activeBB }
      if old == new then return ← iterateCompact fuel
      return some (newIdx, old)
    let nextPending ← if c.pendingPerm.isEmpty then pure false else
      pure ((← aget c.pendingNodes (← aget c.pendingPerm 1).1).info.isNext idx)
    if nextPending then
      let ((k, _), pendingPerm) ← heappop c.pendingPerm
      set { c with pendingPerm }
      let newIdx := k + c.ir.stmts.size + c.ir.newNodes.size
      let (old, new, activeBB) ← processNewNode newIdx (← aget c.pendingNodes k) idx activeBB false
      modify fun c => { c with activeBB }
      if old == new then return ← iterateCompact fuel
      return some (newIdx, old)
    let inst ← aget c.ir.stmts idx
    set { c with result := ← aset c.result oldResultIdx (some inst) }
    let resultIdx ← processNode oldResultIdx inst idx idx activeBB true
    modify fun c => { c with resultIdx }
    let activeBB ← if idx == bb.last && !(← (← get).stmtsAwaitingInsertion idx) then do
        let _ ← finishCurrentBB activeBB (some oldResultIdx)
        pure (activeBB + 1)
      else pure activeBB
    modify fun c => { c with idx := idx + 1, activeBB }
    if oldResultIdx == (← get).resultIdx then return ← iterateCompact fuel
    return some (idx, oldResultIdx)

/-- Every step of `iterate_compact` uses up a statement or a new node, or skips a block. -/
def Compact.iterFuel (c : Compact) : Nat :=
  c.ir.stmts.size + c.perm.size + c.pendingPerm.size + c.ir.cfg.blocks.size + 2

/-- `iterate(compact)` -/
def next : CM (Option (Int × Int)) := do iterateCompact (← get).iterFuel

/-! ## Finishing -/

/-- `fixup_node(compact, val, true)` for a value. `ssa_rename` of a pending node that is not
compacted yet is its own `OldSSAValue`, on which Julia recurses for ever; the model runs out of
fuel.

Julia source: Compiler/src/ssair/ir.jl:2165-2210 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function fixup_node(compact::IncrementalCompact, @nospecialize(stmt), reify_new_nodes::Bool)
    if isa(stmt, PhiNode)
        (node, needs_fixup) = fixup_phinode_values!(compact, stmt.values, reify_new_nodes)
        return FixedNode(PhiNode(stmt.edges, node), needs_fixup)
    elseif isa(stmt, PhiCNode)
        (node, needs_fixup) = fixup_phinode_values!(compact, stmt.values, reify_new_nodes)
        return FixedNode(PhiCNode(node), needs_fixup)
    elseif isa(stmt, NewSSAValue)
        @assert stmt.id < 0
        if reify_new_nodes
            val = SSAValue(length(compact.result) - stmt.id)
            return FixedNode(val, false)
        else
            return FixedNode(stmt, true)
        end
    elseif isa(stmt, OldSSAValue)
        node = compact.ssa_rename[stmt.id]
        if isa(node, Refined)
            node = node.val
        end
        needs_fixup = false
        if isa(node, NewSSAValue)
            (;node, needs_fixup) = fixup_node(compact, node, reify_new_nodes)
        end
        if isa(node, SSAValue)
            compact.used_ssas[node.id] += 1
        elseif isa(node, NewSSAValue)
            compact.new_new_used_ssas[-node.id] += 1
        elseif isa(node, OldSSAValue)
            return fixup_node(compact, node, reify_new_nodes)
        end
        return FixedNode(node, needs_fixup)
    else
        urs = userefs(stmt)
        fixup = false
        for ur in urs
            val = ur[]
            if isa(val, Union{NewSSAValue, OldSSAValue})
                (;node, needs_fixup) = fixup_node(compact, val, reify_new_nodes)
                fixup |= needs_fixup
                ur[] = node
            end
        end
        return FixedNode(urs[], fixup)
    end
end
```
-/
def fixupVal : Nat → Opnd → CM Opnd
  | 0, _ => throw "julia:StackOverflowError"
  | fuel + 1, v => do
    let reify := fun (id : Int) => do
      jassert (id < 0)
      return Opnd.ssa ((← get).result.size - id)
    match v with
    | .new id => reify id
    | .old id =>
      let node ← match (← aget (← get).ssaRename id).val with
        | .new id => reify id
        | v => pure v
      match node with
      | .ssa id => bumpUsed id 1; return node
      | .old _ => fixupVal fuel node
      | _ => return node
    | v => return v

/-- `fixup_node(compact, stmt, true)`. The call of `fixup_phinode_values!` for a φ-node is the
same loop over the operands. -/
def fixupStmt (s : Stmt) : CM Stmt := do
  let fuel := (← get).ssaRename.size + 1
  s.mapOps (fixupVal fuel)

/-- `just_fixup!(compact)`

Julia source: Compiler/src/ssair/ir.jl:2212-2242 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function just_fixup!(compact::IncrementalCompact, new_new_nodes_offset::Union{Int, Nothing} = nothing, late_fixup_offset::Union{Int, Nothing} = nothing)
    if new_new_nodes_offset === late_fixup_offset === nothing # only do this appending in non_dce_finish!
        resize!(compact.used_ssas, length(compact.result))
        append!(compact.used_ssas, compact.new_new_used_ssas)
        empty!(compact.new_new_used_ssas)
    end
    off = late_fixup_offset === nothing ? 1 : (late_fixup_offset+1)
    set_off = off
    for i in off:length(compact.late_fixup)
        idx = compact.late_fixup[i]
        stmt = compact.result[idx][:stmt]
        (;node, needs_fixup) = fixup_node(compact, stmt, late_fixup_offset === nothing)
        (stmt === node) || (compact.result[idx][:stmt] = node)
        if needs_fixup
            compact.late_fixup[set_off] = idx
            set_off += 1
        end
    end
    if late_fixup_offset !== nothing
        resize!(compact.late_fixup, set_off-1)
    end
    off = new_new_nodes_offset === nothing ? 1 : (new_new_nodes_offset+1)
    for idx in off:length(compact.new_new_nodes)
        new_node = compact.new_new_nodes.stmts[idx]
        stmt = new_node[:stmt]
        (;node) = fixup_node(compact, stmt, late_fixup_offset === nothing)
        if node !== stmt
            new_node[:stmt] = node
        end
    end
end
```
-/
def justFixup : CM Unit := do
  modify fun c => { c with
    usedSsas := ssair.resize c.usedSsas c.result.size 0 ++ c.newNewUsedSsas, newNewUsedSsas := #[] }
  let c ← get
  c.lateFixup.forM fun idx => do
    setResStmt idx (← fixupStmt (← (← get).res idx).stmt)
  (irange 1 c.newNewNodes.size).forM fun idx => do
    let s ← fixupStmt (← aget (← get).newNewNodes idx).inst.stmt
    let c ← get
    let n ← aget c.newNewNodes idx
    set { c with newNewNodes := ← aset c.newNewNodes idx { n with inst := { n.inst with stmt := s } } }

/-- `maybe_erase_unused!(callback, compact, idx, in_worklist, extra_worklist)`. The worklist is a
list with its last entry first. Returns it, and whether the statement was erased.

Julia source: Compiler/src/ssair/ir.jl:2123-2145 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function maybe_erase_unused!(callback::Function, compact::IncrementalCompact, idx::Int,
    in_worklist::Bool, extra_worklist::Vector{Int})
    nresult = length(compact.result)
    inst = idx ≤ nresult ? compact.result[idx] : compact.new_new_nodes.stmts[idx-nresult]
    stmt = inst[:stmt]
    stmt === nothing && return false
    inst[:type] === Bottom && return false
    if !has_flag(inst, IR_FLAGS_REMOVABLE)
        add_flag!(inst, IR_FLAG_UNUSED)
        return false
    end
    foreachssa(stmt) do val::SSAValue
        if compact.used_ssas[val.id] == 1
            if val.id < idx || in_worklist
                push!(extra_worklist, val.id)
            end
        end
        compact.used_ssas[val.id] -= 1
        callback(val)
    end
    inst[:stmt] = nothing
    return true
end
```
-/
def maybeEraseUnused (idx : Int) (inWorklist : Bool) (worklist : List Int) : CM (Bool × List Int) := do
  let c ← get
  let nresult : Int := c.result.size
  let inst ← if idx ≤ nresult then c.res idx else (·.inst) <$> aget c.newNewNodes (idx - nresult)
  let modInst := fun (f : Inst → Inst) => do
    if idx ≤ nresult then modRes idx f else
      let c ← get
      let n ← aget c.newNewNodes (idx - nresult)
      set { c with newNewNodes := ← aset c.newNewNodes (idx - nresult) { n with inst := f n.inst } }
  if inst.stmt.isNothing || inst.ty == .bottom then return (false, worklist)
  if !hasFlag inst.flag IR_FLAGS_REMOVABLE then
    modInst fun i => { i with flag := i.flag ||| IR_FLAG_UNUSED }
    return (false, worklist)
  let worklist ← inst.stmt.ops.foldlM (init := worklist) fun worklist v => match v with
    | .ssa id => do
      let push := (← aget (← get).usedSsas id) == 1 && (id < idx || inWorklist)
      bumpUsed id (-1)
      return if push then id :: worklist else worklist
    | _ => pure worklist
  modInst fun i => { i with stmt := .nothing }
  return (true, worklist)

/-- `while !isempty(extra_worklist) ... end` -/
def dceWorklist : Nat → List Int → CM Unit
  | _, [] => pure ()
  | 0, _ => throw "outOfBudget"
  | fuel + 1, idx :: worklist => do
    let (_, worklist) ← maybeEraseUnused idx true worklist
    dceWorklist fuel worklist

/-- `simple_dce!(compact)`. A statement is erased once, and then puts at most its operands on the
worklist, so the number of operands is enough fuel.

Julia source: Compiler/src/ssair/ir.jl:2245-2256 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function simple_dce!(callback::T, compact::IncrementalCompact) where {T<:Function}
    # Perform simple DCE for unused values
    @assert isempty(compact.new_new_used_ssas) # just_fixup! wasn't run?
    extra_worklist = Int[]
    for (idx, nused) in Iterators.enumerate(compact.used_ssas)
        nused == 0 || continue
        maybe_erase_unused!(callback, compact, idx, false, extra_worklist)
    end
    while !isempty(extra_worklist)
        maybe_erase_unused!(callback, compact, pop!(extra_worklist), true, extra_worklist)
    end
end
```
-/
def simpleDCE : CM Unit := do
  let c ← get
  jassert c.newNewUsedSsas.isEmpty
  let nops := (c.result.toList.filterMap id ++ c.newNewNodes.toList.map (·.inst)).foldl
    (fun n i => n + i.stmt.ops.length) 0
  let worklist ← (irange 1 c.usedSsas.size).foldlM (init := []) fun worklist idx => do
    if (← aget (← get).usedSsas idx) == 0 then return (← maybeEraseUnused idx false worklist).2
    else return worklist
  dceWorklist (nops + 1) worklist

/-- `non_dce_finish!(compact)`

Julia source: Compiler/src/ssair/ir.jl:2260-2271 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function non_dce_finish!(compact::IncrementalCompact)
    result_idx = compact.result_idx
    resize!(compact.result, result_idx - 1)
    just_fixup!(compact)
    if !did_just_finish_bb(compact)
        # Finish the bb now
        finish_current_bb!(compact, 0)
    end
    resize!(compact.cfg_transform.result_bbs, compact.active_result_bb-1)
    compact.renamed_new_nodes = true
    nothing
end
```
-/
def nonDceFinish : CM Unit := do
  modify fun c => { c with result := ssair.resize c.result (c.resultIdx - 1).toNat none }
  justFixup
  if !(← (← get).didJustFinishBB) then let _ ← finishCurrentBB 0
  modify fun c => { c with
    cfg := { c.cfg with resultBBs := ssair.resize c.cfg.resultBBs (c.activeResultBB - 1).toNat default }
    renamedNewNodes := true }

/-- `complete(compact)`

Julia source: Compiler/src/ssair/ir.jl:2279-2299 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function complete(compact::IncrementalCompact)
    result_bbs = compact.cfg_transform.result_bbs
    cfg = CFG(result_bbs, Int[first(result_bbs[i].stmts) for i in 2:length(result_bbs)])
    if should_check_ssa_counts()
        oracle_check(compact)
    end

    # trim trailing undefined statements due to copy propagation
    nundef = 0
    for i in length(compact.result):-1:1
        if isassigned(compact.result.stmt, i)
            break
        end
        nundef += 1
    end
    if nundef > 0
        resize!(compact.result, length(compact.result) - nundef)
    end

    return IRCode(compact.ir, compact.result, cfg, compact.new_new_nodes)
end
```
The slots below `result_idx` are all assigned, so there is nothing to trim (an unassigned slot
throws here). -/
def Compact.complete (c : Compact) : JM IRCode := do
  let bbs := c.cfg.resultBBs
  let stmts ← c.result.mapM fun i => match i with
    | some i => pure i
    | none => throw "julia:UndefRefError"
  return { stmts, argtypes := c.ir.argtypes, newNodes := c.newNewNodes
           cfg := { blocks := bbs, index := (bbs.extract 1 bbs.size).map (·.first) } }

/-- `finish(compact)`

Julia source: Compiler/src/ssair/ir.jl:2273-2277 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function finish(compact::IncrementalCompact)
    non_dce_finish!(compact)
    simple_dce!(compact)
    return complete(compact)
end
```
-/
def finish : CM IRCode := do
  nonDceFinish
  simpleDCE
  (← get).complete

/-- `for _ in compact; end`, with an action after every step. `Compact.iterFuel` steps are enough
if the action adds no statement. -/
def forCompact (body : Int → Int → CM Unit) : Nat → CM Unit
  | 0 => throw "outOfBudget"
  | fuel + 1 => do
    match ← next with
    | none => pure ()
    | some (oldIdx, idx) => body oldIdx idx; forCompact body fuel

/-- `compact!(code, allow_cfg_transforms)`

Julia source: Compiler/src/ssair/ir.jl:2301-2306 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function compact!(code::IRCode, allow_cfg_transforms::Bool=false)
    compact = IncrementalCompact(code, allow_cfg_transforms)
    # Just run through the iterator without any processing
    for _ in compact; end # _ isa Pair{Int, Any}
    return finish(compact)
end
```
-/
def compact! (code : IRCode) (allow : Bool := false) : JM IRCode := do
  let c ← Compact.new code allow
  (do forCompact (fun _ _ => pure ()) c.iterFuel; finish : CM IRCode).run' c

/-! ## Dominance between SSA values -/

/-- `block_for_inst(compact, idx)` for an `SSAValue`: `searchsortedfirst` on
`result_bbs[1:active_result_bb]`. Once the last block is finished, `active_result_bb` is one more
than the number of blocks, and the search (`@inbounds`) can read past the end of the vector. What
it finds there is undefined. The model throws the `UndefRefError` that the pinned Julia gives.

Julia source: Compiler/src/ssair/ir.jl:968-976 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function block_for_inst(compact::IncrementalCompact, idx::SSAValue)
    id = idx.id
    if id < compact.result_idx # if ssa within result
        return searchsortedfirst(compact.cfg_transform.result_bbs, BasicBlock(StmtRange(id, id)),
            1, compact.active_result_bb, bb_ordering())-1
    else
        return block_for_inst(compact.ir.cfg, id)
    end
end
```
-/
def Compact.blockForSSA (c : Compact) (id : Int) : JM Int := do
  if id < c.resultIdx then
    let bbs := c.cfg.resultBBs
    let rec go : Nat → Int → Int → JM Int
      | 0, _, _ => outOfBudget
      | fuel + 1, lo, len =>
        if len ≤ 0 then pure (lo - 1) else do
          let half := len / 2
          let m := lo + half
          if m > bbs.size then throw "julia:UndefRefError"
          if (← aget bbs m).first ≤ id then go fuel (m + 1) (len - (half + 1))
          else go fuel lo half
    go (bbs.size + 3) 1 c.activeResultBB
  else blockForInst c.ir.cfg id

/-- `block_for_inst(compact, idx)` for a `NewSSAValue`

Julia source: Compiler/src/ssair/ir.jl:988-995 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function block_for_inst(compact::IncrementalCompact, idx::NewSSAValue)
    if idx.id > 0
        @assert idx.id < compact.result_idx
        return block_for_inst(compact, SSAValue(idx.id))
    else
        return block_for_inst(compact, SSAValue(compact.new_new_nodes.info[-idx.id].pos))
    end
end
```
-/
def Compact.blockForNew (c : Compact) (id : Int) : JM Int := do
  if id > 0 then
    unless id < c.resultIdx do throw "julia:AssertionError"
    c.blockForSSA id
  else c.blockForSSA (← aget c.newNewNodes (-id)).info.pos

/-- `block_for_inst(compact, idx)` for an `OldSSAValue`. See `Compact.get` for the typeassert.

Julia source: Compiler/src/ssair/ir.jl:978-986 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function block_for_inst(compact::IncrementalCompact, idx::OldSSAValue)
    id = idx.id
    if id < compact.idx # if ssa within result
        id = compact.ssa_rename[id]::Int
        return block_for_inst(compact, SSAValue(id))
    else
        return block_for_inst(compact.ir.cfg, id)
    end
end
```
-/
def Compact.blockForOld (c : Compact) (id : Int) : JM Int := do
  if id < c.idx then c.blockForSSA (← renamedInt (← aget c.ssaRename id))
  else blockForInst c.ir.cfg id

/-- `dominates_ssa(compact, domtree, x, y)`. An `OldSSAValue` that is compacted throws (see
`Compact.get`).

Julia source: Compiler/src/ssair/ir.jl:997-1051 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function dominates_ssa(compact::IncrementalCompact, domtree::DomTree, x::AnySSAValue, y::AnySSAValue)
    xb = block_for_inst(compact, x)
    yb = block_for_inst(compact, y)
    if xb == yb
        if isa(compact[x][:stmt], PhiNode)
            if isa(compact[y][:stmt], PhiNode)
                # A node dominates another only if it dominates all uses of that note.
                # Usually that is not a distinction. However, for phi nodes, the use
                # occurs on the edge to the predecessor block. Thus, by definition, for
                # any other PhiNode in the same BB there must be (at least) one edge
                # that this phi node does not dominate.
                return false
            end
        end
        xinfo = yinfo = nothing
        if isa(x, OldSSAValue)
            x′ = compact.ssa_rename[x.id]::SSAValue
        elseif isa(x, NewSSAValue)
            if x.id > 0
                x′ = SSAValue(x.id)
            else
                xinfo = compact.new_new_nodes.info[-x.id]
                x′ = SSAValue(xinfo.pos)
            end
        else
            x′ = x
        end
        if isa(y, OldSSAValue)
            y′ = compact.ssa_rename[y.id]::SSAValue
        elseif isa(y, NewSSAValue)
            if y.id > 0
                y′ = SSAValue(y.id)
            else
                yinfo = compact.new_new_nodes.info[-y.id]
                y′ = SSAValue(yinfo.pos)
            end
        else
            y′ = y
        end
        if x′.id == y′.id
            if xinfo !== nothing && yinfo !== nothing
                # Both are `compact.new_new_nodes` entries (`NewSSAValue(-idx)`),
                # which are placed in `new_node_order` by the next compaction.
                return new_node_order(xinfo, compact[x][:stmt], -x.id) <
                    new_node_order(yinfo, compact[y][:stmt], -y.id)
            elseif xinfo !== nothing
                return !xinfo.attach_after
            elseif yinfo !== nothing
                return yinfo.attach_after
            end
        end
        return x′.id < y′.id
    end
    return dominates(domtree, xb, yb)
end
```
-/
def Compact.dominatesSSA (c : Compact) (dt : GenericDomTree) (x y : Opnd) : JM Bool := do
  let block := fun (v : Opnd) => match v with
    | .ssa id => c.blockForSSA id
    | .new id => c.blockForNew id
    | .old id => c.blockForOld id
    | _ => throw "julia:TypeError"
  let xb ← block x
  let yb ← block y
  if xb == yb then
    if (← c.get x).stmt.isPhi then
      if (← c.get y).stmt.isPhi then return false
    let place := fun (v : Opnd) => do match v with
      | .ssa id => return (id, (none : Option NewNodeInfo))
      | .new id =>
        if id > 0 then return (id, none)
        else let info := (← aget c.newNewNodes (-id)).info; return (info.pos, some info)
      | .old id => match ← aget c.ssaRename id with
        | ⟨.ssa id, false⟩ => return (id, none)
        | _ => throw "julia:TypeError"
      | _ => throw "julia:TypeError"
    let (x', xinfo) ← place x
    let (y', yinfo) ← place y
    let num := fun (v : Opnd) => match v with | .new id => -id | _ => 0
    if x' == y' then
      match xinfo, yinfo with
      | some xi, some yi =>
        return orderLt (newNodeOrder xi (← c.get x).stmt (num x)) (newNodeOrder yi (← c.get y).stmt (num y))
      | some xi, none => return !xi.attachAfter
      | none, some yi => return yi.attachAfter
      | none, none => pure ()
    return x' < y'
  dominates dt xb yb

end JuliaLean.Compiler.ssair.IR
