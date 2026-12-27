import JuliaLean.Compiler.src.inferencestate
import JuliaLean.Compiler.src.ssair.IRCode

/-!
Model of `cfg_simplify!` (`Compiler/src/ssair/passes.jl`) at
66a914b83c971861d1ff169732955a965a517586, on the IR of `ssair/IRCode.lean`.

Every definition of the pass takes a `Version`. `.pinned` is the code at the pinned commit.
`.fixed` adds a proposed change to the loop that chooses the blocks to drop (JuliaLang/julia #66077):

* it keeps one block of a cycle of empty blocks. The pinned loop drops them all, and the
  numbering loop then never ends;
* it looks through the blocks that are already dropped when it compares the predecessors of an
  empty block with the edges of the φ nodes. The pinned code gives a φ node two edges from the
  same block when a branch reaches it directly and also through two empty blocks.

What the model leaves out:

* What `IRCode.lean` leaves out: globals, nested `Expr`s, most types.
* Pending new nodes: the result is only right for an IR without them, which `cfg_simplify!` needs too.
* The use counts of the compaction, and with them `simple_dce!` in `finish`, which erases unused
  statements that are free of effects. The difftest clears the flags, so nothing is erased.
* In the compaction, statements that `process_node!` handles only for types: `PiNode`,
  `:throw_undef_if_not`, and an `Expr` whose type is a `Const`. They throw `unmodelled`.

Loops take fuel. `outOfBudget` is a model failure, and for the pinned version also the hang.
-/

namespace JuliaLean.Compiler.ssair.passes

open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR JuliaLean.Compiler.inferencestate

/-- The code at the pinned commit, or the proposed fix. -/
inductive Version where
  | pinned
  | fixed
  deriving Repr, DecidableEq

/-- `typemin(Int)`. -/
def typeminInt : Int := -9223372036854775808

/-- `length(bb.stmts)` -/
def SBlock.len (b : SBlock) : Nat := (b.last - b.first + 1).toNat

/-- `ir[SSAValue(last(bbs[i].stmts))]` -/
def lastInst (ir : IRCode) (i : Int) : JM Inst := do ir.get (← aget ir.cfg.blocks i).last

def jassert (b : Bool) : JM Unit := unless b do throw "julia:AssertionError"

/-- `is_bb_empty(ir, bb)`

Julia source: Compiler/src/ssair/passes.jl:2337-2344 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function is_bb_empty(ir::IRCode, bb::BasicBlock)
    isempty(bb.stmts) && return true
    if length(bb.stmts) == 1
        stmt = ir[SSAValue(first(bb.stmts))][:stmt]
        return stmt === nothing || isa(stmt, GotoNode)
    end
    return false
end
```
-/
def isBBEmpty (ir : IRCode) (bb : SBlock) : JM Bool := do
  if SBlock.len bb == 0 then return true
  if SBlock.len bb == 1 then
    match (← ir.get bb.first).stmt with
    | .val (.lit .nothing) | .goto _ => return true
    | _ => return false
  return false

/-- `is_legal_bb_drop(ir, bbidx, bb)`

Julia source: Compiler/src/ssair/passes.jl:2347-2354 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function is_legal_bb_drop(_ir::IRCode, bbidx::Int, bb::BasicBlock)
    # For the time being, don't drop the first bb, because it has special predecessor semantics.
    bbidx == 1 && return false
    # The same holds for a catch block. Without it, the `:enter` would lead straight to the
    # successor, whose φ nodes can't take a value from there, only `PhiCNode`s can.
    0 in bb.preds && return false
    return true
end
```
-/
def isLegalBBDrop (bbidx : Int) (bb : SBlock) : Bool :=
  if bbidx == 1 then false
  else if bb.preds.contains 0 then false
  else true

/-- `kill_edge!(bbs, from, to)` on the blocks of an `IRCode`. -/
def killEdgeIR (ir : IRCode) (frm to : Int) : JM IRCode := do
  let bbs := ir.cfg.domBlocks
  let (bbs, _) ← killEdge (fun _ _ _ s => pure s) (edgeCount bbs + 1) bbs frm to ()
  let blocks := (ir.cfg.blocks.zip bbs).map fun (b, e) => { b with preds := e.preds, succs := e.succs }
  return { ir with cfg := { ir.cfg with blocks } }

/-- The loop of `legalize_bb_drop_pred!` that finds the block that falls through. The list is
`dropped_bbs[1:dbi]` in reverse. -/
def lastFallthrough (blocks : Array SBlock) : List Int → Int → JM Int
  | [], last => pure last
  | d :: ds, last => do
    if d == last && (← aget blocks last).preds.contains (last - 1) then
      lastFallthrough blocks ds (last - 1)
    else return last

/-- `legalize_bb_drop_pred!(ir, bb, bbidx, bbs, dropped_bbs)`. `bbs` are the blocks of `ir`.

Julia source: Compiler/src/ssair/passes.jl:2356-2388 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function legalize_bb_drop_pred!(ir::IRCode, bb::BasicBlock, bbidx::Int, bbs::Vector{BasicBlock}, dropped_bbs::Vector{Int})
    (bbidx-1) in bb.preds || return true
    last_fallthrough = bbidx-1
    dbi = length(dropped_bbs)
    while dbi != 0 && dropped_bbs[dbi] == last_fallthrough && (last_fallthrough-1 in bbs[last_fallthrough].preds)
        last_fallthrough -= 1
        dbi -= 1
    end
    last_fallthrough_term_ssa = SSAValue(last(bbs[last_fallthrough].stmts))
    terminator = ir[last_fallthrough_term_ssa][:stmt]
    if isa(terminator, GotoIfNot)
        if terminator.dest != bbidx
            # The previous terminator's destination matches our fallthrough.
            # If we're also a fallthrough terminator, then we just have
            # to delete the GotoIfNot.
            our_terminator = ir[SSAValue(last(bb.stmts))][:stmt]
            if terminator.dest != (isa(our_terminator, GotoNode) ? our_terminator.label : bbidx + 1)
                return false
            end
        end
        ir[last_fallthrough_term_ssa] = nothing
        kill_edge!(bbs, last_fallthrough, terminator.dest)
    elseif isa(terminator, GotoNode)
        return true
    elseif isterminator(terminator)
        return false
    end
    # Hack, but effective. If we have a predecessor with a fall-through terminator, change the
    # instruction numbering to merge the blocks now such that below processing will properly
    # update it.
    bbs[last_fallthrough] = BasicBlock(first(bbs[last_fallthrough].stmts):last(bb.stmts), bbs[last_fallthrough].preds, bbs[last_fallthrough].succs)
    return true
end
```
-/
def legalizeBBDropPred (ir : IRCode) (bb : SBlock) (bbidx : Int) (dropped : Array Int) :
    JM (Bool × IRCode) := do
  unless bb.preds.contains (bbidx - 1) do return (true, ir)
  let last ← lastFallthrough ir.cfg.blocks dropped.toList.reverse (bbidx - 1)
  let termSSA := (← aget ir.cfg.blocks last).last
  let terminator := (← ir.get termSSA).stmt
  let merge := fun (ir : IRCode) => do
    let l ← aget ir.cfg.blocks last
    let blocks ← aset ir.cfg.blocks last { l with last := bb.last }
    return (true, { ir with cfg := { ir.cfg with blocks } })
  match terminator with
  | .gotoifnot _ dest =>
    if dest != bbidx then
      let ours ← match (← ir.get bb.last).stmt with
        | .goto label => pure label
        | _ => pure (bbidx + 1)
      if dest != ours then return (false, ir)
    let ir ← ir.modify termSSA ({ · with stmt := .nothing })
    merge (← killEdgeIR ir last dest)
  | .goto _ => return (true, ir)
  | t => if t.isTerminator then return (false, ir) else merge ir

/-- The loop of `follow_map`. -/
def followMapLoop (map : Array Int) : Nat → Int → JM Int
  | 0, _ => outOfBudget
  | fuel + 1, idx => do
    let next ← aget map idx
    if next != 0 then followMapLoop map fuel next else return idx

/-- `follow_map(map, idx)`

Julia source: Compiler/src/ssair/passes.jl:2390-2395 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function follow_map(map::Vector{Int}, idx::Int)
    while map[idx] ≠ 0
        idx = map[idx]
    end
    return idx
end
```
-/
def followMap (map : Array Int) (idx : Int) : JM Int := followMapLoop map (map.size + 1) idx

/-- The loop of `ascend_eliminated_preds`. -/
def ascendLoop (blocks : Array SBlock) : Nat → Int → JM Int
  | 0, _ => outOfBudget
  | fuel + 1, pred => do
    if pred == 1 then return pred
    let b ← aget blocks pred
    if b.preds.size == 1 && b.succs.size == 1 then ascendLoop blocks fuel (← aget b.preds 1)
    else return pred

/-- `ascend_eliminated_preds(bbs, pred)`

Julia source: Compiler/src/ssair/passes.jl:2397-2403 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function ascend_eliminated_preds(bbs::Vector{BasicBlock}, pred::Int)
    pred == 0 && return pred
    while pred != 1 && length(bbs[pred].preds) == 1 && length(bbs[pred].succs) == 1
        pred = bbs[pred].preds[1]
    end
    return pred
end
```
-/
def ascendEliminatedPreds (blocks : Array SBlock) (pred : Int) : JM Int :=
  if pred == 0 then pure pred else ascendLoop blocks (blocks.size + 1) pred

/-- `undropped_preds!(preds, bbs, dropped_bbs, bb)` of the proposed fix: the blocks that lead to
`bb` once the blocks in `dropped_bbs` are gone. The result is appended to `preds`. -/
def undroppedPreds (blocks : Array SBlock) (dropped : Array Int) :
    Nat → Array Int → Int → JM (Array Int)
  | 0, _, _ => outOfBudget
  | fuel + 1, preds, bb => do
    if !dropped.contains bb then return preds.push (← ascendEliminatedPreds blocks bb)
    (← aget blocks bb).preds.toList.foldlM (undroppedPreds blocks dropped fuel) preds

/-- `target` of the proposed fix: the first block after the dropped ones on the way from `succ`,
or `idx`. -/
def dropTarget (blocks : Array SBlock) (dropped : Array Int) (idx : Int) : Nat → Int → JM Int
  | 0, _ => outOfBudget
  | fuel + 1, target => do
    if target != idx && dropped.contains target then
      dropTarget blocks dropped idx fuel (← aget (← aget blocks target).succs 1)
    else return target

/-- Whether a φ node at the start of the statements has an edge with `f edge`. The search stops at
the first statement that is neither a `PhiNode` nor `nothing`. -/
def phiEdgeAny (ir : IRCode) (f : Int → JM Bool) : List Int → JM Bool
  | [] => return false
  | i :: is => do
    match (← ir.get i).stmt with
    | .val (.lit .nothing) => phiEdgeAny ir f is
    | .phi edges _ => if ← edges.anyM f then return true else phiEdgeAny ir f is
    | _ => return false

/-- What the first loop of `cfg_simplify!` changes. -/
structure MergeState where
  ir : IRCode
  mergeInto : Array Int
  mergedSucc : Array Int
  dropped : Array Int
  deriving Inhabited

/-- One turn of the first loop of `cfg_simplify!`. A cycle of empty blocks gives `none` as target in
the fixed version, and `continue`s.

Julia source: Compiler/src/ssair/passes.jl:2456-2508 @ 66a914b83c971861d1ff169732955a965a517586
```julia
    # Walk the CFG from the entry block and aggressively combine blocks
    for (idx, bb) in enumerate(bbs)
        if length(bb.succs) == 1
            succ = bb.succs[1]
            if length(bbs[succ].preds) == 1 && succ != 1
                # Can't merge blocks with a non-GotoNode terminator, even if they
                # only have one successor, because it would not be legal to have that
                # terminator in the middle of a basic block.
                terminator = ir[SSAValue(last(bb.stmts))][:stmt]
                if !isa(terminator, GotoNode) && isterminator(terminator)
                    continue
                end
                # Prevent cycles by making sure we don't end up back at `idx`
                # by following what is to be merged into `succ`
                if follow_map(merged_succ, succ) != idx
                    merge_into[succ] = idx
                    merged_succ[idx] = succ
                end
            elseif merge_into[idx] == 0 && is_bb_empty(ir, bb) && is_legal_bb_drop(ir, idx, bb)
                # If this BB is empty, we can still merge it as long as none of our successor's phi nodes
                # reference our predecessors.
                #
                # This is for situations like:
                #   #1 - ...
                #        goto #3 if not ...
                #   #2 - (empty)
                #   #3 - ϕ(#2 => true, #1 => false)
                #
                # where we rely on the empty basic block to disambiguate the ϕ-node's value

                found_interference = false
                preds = Int[ascend_eliminated_preds(bbs, pred) for pred in bb.preds]
                for idx in bbs[succ].stmts
                    stmt = ir[SSAValue(idx)][:stmt]
                    stmt === nothing && continue
                    isa(stmt, PhiNode) || break
                    for edge in stmt.edges
                        edge = ascend_eliminated_preds(bbs, Int(edge))
                        for pred in preds
                            if pred == edge
                                found_interference = true
                                @goto done
                            end
                        end
                    end
                end
                @label done
                found_interference && continue
                legalize_bb_drop_pred!(ir, bb, idx, bbs, dropped_bbs) || continue
                push!(dropped_bbs, idx)
            end
        end
    end
```
-/
def mergeStep (v : Version) (s : MergeState) (idx : Int) : JM MergeState := do
  let bb ← aget s.ir.cfg.blocks idx
  if bb.succs.size != 1 then return s
  let succ ← aget bb.succs 1
  let sb ← aget s.ir.cfg.blocks succ
  if sb.preds.size == 1 && succ != 1 then
    let terminator := (← s.ir.get bb.last).stmt
    let isGoto := match terminator with | .goto _ => true | _ => false
    if !isGoto && terminator.isTerminator then return s
    if (← followMap s.mergedSucc succ) != idx then
      return { s with mergeInto := ← aset s.mergeInto succ idx,
                      mergedSucc := ← aset s.mergedSucc idx succ }
    return s
  if (← aget s.mergeInto idx) == 0 && (← isBBEmpty s.ir bb) && isLegalBBDrop idx bb then
    let blocks := s.ir.cfg.blocks
    let interference ← match v with
      | .pinned => do
        let preds ← bb.preds.toList.mapM (ascendEliminatedPreds blocks)
        phiEdgeAny s.ir (fun edge => return preds.contains (← ascendEliminatedPreds blocks edge))
          (irange sb.first sb.last)
      | .fixed => do
        let fuel := blocks.size + 1
        let target ← dropTarget blocks s.dropped idx fuel succ
        if target == idx then return s
        let preds ← bb.preds.toList.foldlM (undroppedPreds blocks s.dropped fuel) #[]
        let tb ← aget blocks target
        phiEdgeAny s.ir
          (fun edge => return (← undroppedPreds blocks s.dropped fuel #[] edge).any preds.contains)
          (irange tb.first tb.last)
    if interference then return s
    let (legal, ir) ← legalizeBBDropPred s.ir bb idx s.dropped
    if !legal then return { s with ir }
    return { s with ir, dropped := s.dropped.push idx }
  return s

/-- The first loop of `cfg_simplify!`, over all blocks. -/
def mergeBlocks (v : Version) (ir : IRCode) : JM MergeState :=
  let n := ir.cfg.blocks.size
  (irange 1 n).foldlM (mergeStep v) ⟨ir, .replicate n 0, .replicate n 0, #[]⟩

/-! ## New block numbers -/

/-- The mutable state of the numbering loop: the worklist, `bb_rename_succ` and `max_bb_num`. -/
structure RenameState where
  worklist : BSBMP
  rename : Array Int
  maxBB : Int
  deriving Repr, BEq

/-- `while merged_succ[curr] != 0`: walk the chain of merged blocks and return its end. -/
def walkMerged (mergedSucc : Array Int) : Nat → Array Int → Int → JM (Array Int × Int)
  | 0, _, _ => outOfBudget
  | fuel + 1, rename, curr => do
    let next ← aget mergedSucc curr
    if next != 0 then
      let rename ← if (← aget rename curr) == 0 then aset rename curr typeminInt else pure rename
      walkMerged mergedSucc fuel rename next
    else return (rename, curr)

/-- `while !isempty(searchsorted(dropped_bbs, ncurr))`: pass over the dropped blocks. -/
def passDropped (m : MergeState) : Nat → Array Int → Int → JM (Array Int × Int)
  | 0, _, _ => outOfBudget
  | fuel + 1, rename, ncurr => do
    if m.dropped.contains ncurr then
      let succ ← aget (← aget m.ir.cfg.blocks ncurr).succs 1
      passDropped m fuel (← aset rename ncurr (-succ)) (ncurr + 1)
    else return (rename, ncurr)

/-- `if bb_rename_succ[succ] == 0; push!(worklist, succ); end` -/
def schedule (s : RenameState) (succ : Int) : JM RenameState := do
  if (← aget s.rename succ) == 0 then return { s with worklist := s.worklist.push succ }
  return s

/-- `while true`: number `curr` and the blocks it falls through to. Returns the last block.

Julia source: Compiler/src/ssair/passes.jl:2529-2577 @ 66a914b83c971861d1ff169732955a965a517586
```julia
            curr = i
            while true
                @assert bb_rename_succ[curr] == 0
                bb_rename_succ[curr] = max_bb_num
                max_bb_num += 1
                # Now walk the chain of blocks we merged.
                # If we end in something that may fall through,
                # we have to schedule that block next
                while merged_succ[curr] != 0
                    if bb_rename_succ[curr] == 0
                        bb_rename_succ[curr] = typemin(Int)
                    end
                    curr = merged_succ[curr]
                end
                terminator = ir[SSAValue(bbs[curr].stmts[end])][:stmt]

                if isa(terminator, GotoIfNot)
                    if bb_rename_succ[terminator.dest] == 0
                        push!(worklist, terminator.dest)
                    end
                elseif isa(terminator, EnterNode)
                    catchbb = terminator.catch_dest
                    if catchbb ≠ 0
                        if bb_rename_succ[catchbb] == 0
                            push!(worklist, catchbb)
                        end
                    end
                elseif isa(terminator, GotoNode) || isa(terminator, ReturnNode)
                    # No implicit fall through. Schedule from work list.
                    break
                else
                    is_bottom = ir[SSAValue(bbs[curr].stmts[end])][:type] === Union{}
                    if is_bottom && !isa(terminator, PhiNode) && terminator !== nothing
                        # If this is a regular statement (not PhiNode/GotoNode/GotoIfNot
                        # or the `nothing` special case deletion marker),
                        # and the type is Union{}, then this may be a terminator.
                        # Ordinarily we normalize with ReturnNode(), but this is not
                        # required. In any case, we do not fall through, so we
                        # do not need to schedule the fall-through block.
                        break
                    end
                end
                ncurr = curr + 1
                while !isempty(searchsorted(dropped_bbs, ncurr))
                    bb_rename_succ[ncurr] = -bbs[ncurr].succs[1]
                    ncurr += 1
                end
                curr = ncurr
            end
```
-/
def numberChain (m : MergeState) : Nat → RenameState → Int → JM (RenameState × Int)
  | 0, _, _ => outOfBudget
  | fuel + 1, s, curr => do
    jassert ((← aget s.rename curr) == 0)
    let s := { s with rename := ← aset s.rename curr s.maxBB, maxBB := s.maxBB + 1 }
    let (rename, curr) ← walkMerged m.mergedSucc (m.mergedSucc.size + 1) s.rename curr
    let s := { s with rename }
    let last ← lastInst m.ir curr
    let next : Option RenameState ← match last.stmt with
      | .gotoifnot _ dest => some <$> schedule s dest
      | .enter catchbb _ => some <$> if catchbb != 0 then schedule s catchbb else pure s
      | .goto _ | .ret _ => pure none
      | t => pure (if last.ty == .bottom && !t.isPhi && !t.isNothing then none else some s)
    match next with
    | none => return (s, curr)
    | some s =>
      let (rename, ncurr) ← passDropped m (m.dropped.size + 1) s.rename (curr + 1)
      numberChain m fuel { s with rename } ncurr

/-- `while !isempty(worklist)`

Julia source: Compiler/src/ssair/passes.jl:2515-2526 @ 66a914b83c971861d1ff169732955a965a517586
```julia
    while !isempty(worklist)
        i = popfirst!(worklist)
        # Drop blocks that will be merged away
        if merge_into[i] != 0
            bb_rename_succ[i] = typemin(Int)
        end
        # Mark dropped blocks for fixup
        if !isempty(searchsorted(dropped_bbs, i))
            succ = bbs[i].succs[1]
            push!(worklist, succ)
            bb_rename_succ[i] = -succ
        end
```
-/
def renameLoop (m : MergeState) : Nat → RenameState → JM RenameState
  | 0, _ => outOfBudget
  | fuel + 1, s => do
    let (empty, worklist) ← s.worklist.isempty
    if empty then return { s with worklist }
    let (i, worklist) ← worklist.popfirst
    let s := { s with worklist }
    let s ← if (← aget m.mergeInto i) != 0 then
        pure { s with rename := ← aset s.rename i typeminInt }
      else pure s
    let s ← if m.dropped.contains i then do
        let succ ← aget (← aget m.ir.cfg.blocks i).succs 1
        pure { s with worklist := s.worklist.push succ, rename := ← aset s.rename i (-succ) }
      else pure s
    let s ← if (← aget s.rename i) == 0 then do
        let (s, curr) ← numberChain m (m.ir.cfg.blocks.size + 1) s i
        (← aget m.ir.cfg.blocks curr).succs.toList.foldlM schedule s
      else pure s
    renameLoop m fuel s

/-- The state before the loop: block 1 on the worklist. -/
def renameStart (n : Nat) : RenameState := ⟨(BSBMP.new n).push 1, Array.replicate n 0, 1⟩

/-- Fuel for `renameLoop`. A turn numbers a block, or shrinks the worklist, or replaces a dropped
block by its successor. -/
def renameFuel (m : MergeState) : Nat :=
  let n := m.ir.cfg.blocks.size
  (n + 2) * (n + 2) * (n + 2)

/-- One pass over the dropped blocks. Returns `resolved_all`. -/
def fixupPass (mergeInto : Array Int) (rename : Array Int) (dropped : List Int) :
    JM (Array Int × Bool) :=
  dropped.foldlM (init := (rename, true)) fun (rename, resolved) bb => do
    let obb ← aget rename bb
    if obb < 0 && obb != typeminInt then
      let nsucc ← aget rename (-obb)
      let nsucc ← if nsucc == typeminInt then pure (-(← aget mergeInto (-obb))) else pure nsucc
      return (← aset rename bb nsucc, false)
    return (rename, resolved)

/-- `while !resolved_all`

Julia source: Compiler/src/ssair/passes.jl:2587-2603 @ 66a914b83c971861d1ff169732955a965a517586
```julia
    # Fixup dropped BBs
    resolved_all = false
    while !resolved_all
        # TODO: There are faster ways to do this
        resolved_all = true
        for bb in dropped_bbs
            obb = bb_rename_succ[bb]
            if obb < 0 && obb != typemin(Int)
                nsucc = bb_rename_succ[-obb]
                if nsucc == typemin(Int)
                    nsucc = -merge_into[-obb]
                end
                bb_rename_succ[bb] = nsucc
                resolved_all = false
            end
        end
    end
```
-/
def fixupLoop (mergeInto : Array Int) (dropped : List Int) : Nat → Array Int → JM (Array Int)
  | 0, _ => outOfBudget
  | fuel + 1, rename => do
    let (rename, resolved) ← fixupPass mergeInto rename dropped
    if resolved then return rename else fixupLoop mergeInto dropped fuel rename

/-- `# Drop remaining unvisited bbs`: the new `bb_rename_succ` and `bb_rename_pred`.

Julia source: Compiler/src/ssair/passes.jl:2605-2614 @ 66a914b83c971861d1ff169732955a965a517586
```julia
    # Drop remaining unvisited bbs
    bb_rename_pred = zeros(Int, length(bbs))
    for i = 1:length(bbs)
        if bb_rename_succ[i] == 0
            bb_rename_succ[i] = -2
            bb_rename_pred[i] = -2
        elseif bb_rename_succ[i] == typemin(Int)
            bb_rename_succ[i] = -2
        end
    end
```
-/
def dropUnvisited (rename : Array Int) : Array Int × Array Int :=
  (rename.map fun r => if r == 0 || r == typeminInt then -2 else r,
   rename.map fun r => if r == 0 then -2 else 0)

/-- `# Compute map from new to old blocks`

Julia source: Compiler/src/ssair/passes.jl:2616-2622 @ 66a914b83c971861d1ff169732955a965a517586
```julia
    # Compute map from new to old blocks
    result_bbs = zeros(Int, max_bb_num-1)
    for (o, bb) in enumerate(bb_rename_succ)
        bb > 0 || continue
        isempty(searchsorted(dropped_bbs, o)) || continue
        result_bbs[bb] = o
    end
```
-/
def resultBBs (dropped : Array Int) (rename : Array Int) (maxBB : Int) : JM (Array Int) :=
  (irange 1 rename.size).foldlM (init := Array.replicate (maxBB - 1).toNat 0) fun res o => do
    let bb ← aget rename o
    if !(bb > 0) || dropped.contains o then return res
    aset res bb o

/-- What the inner loop of `# Figure out how predecessors should be renamed` finds. -/
inductive PredKind where
  | unreachable
  | multi
  | block (pred : Int)

/-- `while pred !== 1 && !isempty(searchsorted(dropped_bbs, pred))` -/
def findPred (m : MergeState) : Nat → Int → JM PredKind
  | 0, _ => outOfBudget
  | fuel + 1, pred => do
    if pred != 1 && m.dropped.contains pred then
      let preds := (← aget m.ir.cfg.blocks pred).preds
      if preds.size == 0 then return .unreachable
      if preds.size > 1 then return .multi
      findPred m fuel (← aget preds 1)
    else return .block pred

/-- `# Figure out how predecessors should be renamed`

Julia source: Compiler/src/ssair/passes.jl:2624-2659 @ 66a914b83c971861d1ff169732955a965a517586
```julia
    # Figure out how predecessors should be renamed
    for i = 1:length(bbs)
        if merged_succ[i] != 0
            # Block `i` is merged into its sole successor, so it is no longer a
            # predecessor. It stays 0 (or -2 if unreachable): compaction takes a
            # negative value to mean that the block's statements are dropped.
            continue
        end
        pred = i
        is_unreachable = false
        is_multi = false
        while pred !== 1 && !isempty(searchsorted(dropped_bbs, pred))
            preds = bbs[pred].preds
            if length(preds) == 0
                is_unreachable = true
                break
            elseif length(preds) > 1
                # This block has multiple predecessors - the only way this is
                # legal is if we proved above that our successors don't have
                # any phi nodes that would interfere with the renaming. Mark
                # this specially.
                is_multi = true
                break
            end
            @assert length(preds) == 1
            pred = preds[1]
        end
        if is_unreachable
            @assert bb_rename_pred[i] == -2
        elseif is_multi
            bb_rename_pred[i] = -3
        else
            bbnum = follow_map(merge_into, pred)
            bb_rename_pred[i] = bb_rename_succ[bbnum]
        end
    end
```
-/
def renamePreds (m : MergeState) (renameSucc renamePred : Array Int) : JM (Array Int) :=
  (irange 1 m.ir.cfg.blocks.size).foldlM (init := renamePred) fun renamePred i => do
    if (← aget m.mergedSucc i) != 0 then return renamePred
    match ← findPred m (m.dropped.size + 1) i with
    | .unreachable => do jassert ((← aget renamePred i) == -2); return renamePred
    | .multi => aset renamePred i (-3)
    | .block pred => do aset renamePred i (← aget renameSucc (← followMap m.mergeInto pred))

/-- The merged blocks from `ms` on: `while ms != 0; ...; ms = merged_succ[ms]; end`. -/
def mergedChain (mergedSucc : Array Int) : Nat → Int → JM (List Int)
  | 0, _ => outOfBudget
  | fuel + 1, ms => do
    if ms == 0 then return []
    return ms :: (← mergedChain mergedSucc fuel (← aget mergedSucc ms))

/-- `compute_succs(merged_succ, bbs, result_bbs, bb_rename_succ, i)`

Julia source: Compiler/src/ssair/passes.jl:2405-2409 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Compute (renamed) successors and predecessors given (renamed) block
function compute_succs(merged_succ::Vector{Int}, bbs::Vector{BasicBlock}, result_bbs::Vector{Int}, bb_rename_succ::Vector{Int}, i::Int)
    orig_bb = follow_map(merged_succ, result_bbs[i])
    return Int[bb_rename_succ[i] for i in bbs[orig_bb].succs]
end
```
-/
def computeSuccs (m : MergeState) (resultBBs renameSucc : Array Int) (i : Int) : JM (Array Int) := do
  let orig ← followMap m.mergedSucc (← aget resultBBs i)
  (← aget m.ir.cfg.blocks orig).succs.mapM (aget renameSucc)

/-- The loop of `compute_preds`. -/
def computePredsLoop (blocks : Array SBlock) (renamePred : Array Int) :
    Nat → List Int → Array Int → JM (Array Int)
  | 0, _, _ => outOfBudget
  | _ + 1, [], res => pure res
  | fuel + 1, pred :: preds, res => do
    if pred == 0 then return ← computePredsLoop blocks renamePred fuel preds (res.push 0)
    let r ← aget renamePred pred
    if r == -2 then computePredsLoop blocks renamePred fuel preds res
    else if r == -3 then
      computePredsLoop blocks renamePred fuel ((← aget blocks pred).preds.toList ++ preds) res
    else do
      jassert (r > 0)
      computePredsLoop blocks renamePred fuel preds (res.push r)

/-- `compute_preds(bbs, result_bbs, bb_rename_pred, i)`. Without a cycle of dropped blocks, the
loop takes every edge at most once, because a dropped block has one successor.

Julia source: Compiler/src/ssair/passes.jl:2411-2431 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function compute_preds(bbs::Vector{BasicBlock}, result_bbs::Vector{Int}, bb_rename_pred::Vector{Int}, i::Int)
    orig_bb = result_bbs[i]
    preds = copy(bbs[orig_bb].preds)
    res = Int[]
    while !isempty(preds)
        pred = popfirst!(preds)
        if pred == 0
            push!(res, 0)
            continue
        end
        r = bb_rename_pred[pred]
        r == -2 && continue
        if r == -3
            prepend!(preds, bbs[pred].preds)
        else
            @assert r > 0
            push!(res, r)
        end
    end
    return res
end
```
-/
def computePreds (blocks : Array SBlock) (resultBBs renamePred : Array Int) (i : Int) :
    JM (Array Int) := do
  let orig ← aget resultBBs i
  let fuel := edgeCount (SCFG.domBlocks ⟨blocks, #[]⟩) + 1
  computePredsLoop blocks renamePred fuel (← aget blocks orig).preds.toList #[]

/-- The loop of `add_preds!`. -/
def addPredsLoop (blocks : Array SBlock) (renamePred : Array Int) :
    Nat → List Int → List Int → JM (List Int)
  | 0, _, _ => outOfBudget
  | _ + 1, [], all => pure all
  | fuel + 1, old :: preds, all => do
    if old == 0 then return ← addPredsLoop blocks renamePred fuel preds (all ++ [0])
    let new ← aget renamePred old
    if new > 0 && !all.contains new then addPredsLoop blocks renamePred fuel preds (all ++ [new])
    else if new == -3 then
      addPredsLoop blocks renamePred fuel ((← aget blocks old).preds.toList ++ preds) all
    else addPredsLoop blocks renamePred fuel preds all

/-- `add_preds!(all_new_preds, bbs, bb_rename_pred, old_edge)`

Julia source: Compiler/src/ssair/passes.jl:2433-2448 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function add_preds!(all_new_preds::Vector{Int32}, bbs::Vector{BasicBlock}, bb_rename_pred::Vector{Int}, old_edge::Int32)
    preds = copy(bbs[old_edge].preds)
    while !isempty(preds)
        old_edge′ = popfirst!(preds)
        if old_edge′ == 0
            push!(all_new_preds, old_edge′)
            continue
        end
        new_edge = bb_rename_pred[old_edge′]
        if new_edge > 0 && new_edge ∉ all_new_preds
            push!(all_new_preds, Int32(new_edge))
        elseif new_edge == -3
            prepend!(preds, bbs[old_edge′].preds)
        end
    end
end
```
-/
def addPreds (blocks : Array SBlock) (renamePred : Array Int) (oldEdge : Int) : JM (List Int) := do
  let fuel := edgeCount (SCFG.domBlocks ⟨blocks, #[]⟩) + 1
  addPredsLoop blocks renamePred fuel (← aget blocks oldEdge).preds.toList []

/-- What `cfg_simplify!` knows before the compaction. -/
structure Plan where
  m : MergeState
  renameSucc : Array Int
  renamePred : Array Int
  resultBBs : Array Int
  blocks : Array SBlock
  deriving Inhabited

/-- The new blocks, before the double edges are removed.

Julia source: Compiler/src/ssair/passes.jl:2661-2682 @ 66a914b83c971861d1ff169732955a965a517586
```julia
    # Compute new block lengths
    result_bbs_lengths = zeros(Int, max_bb_num-1)
    for (idx, orig_bb) in enumerate(result_bbs)
        ms = orig_bb
        while ms != 0
            result_bbs_lengths[idx] += length(bbs[ms].stmts)
            ms = merged_succ[ms]
        end
    end

    # Compute statement indices the new blocks start at
    bb_starts = Vector{Int}(undef, 1+length(result_bbs_lengths))
    bb_starts[1] = 1
    for i = 1:length(result_bbs_lengths)
        bb_starts[i+1] = bb_starts[i] + result_bbs_lengths[i]
    end

    cresult_bbs = BasicBlock[
        BasicBlock(StmtRange(bb_starts[i], bb_starts[i+1]-1),
                   compute_preds(bbs, result_bbs, bb_rename_pred, i),
                   compute_succs(merged_succ, bbs, result_bbs, bb_rename_succ, i))
        for i = 1:length(result_bbs)]
```
-/
def newBlocks (m : MergeState) (renameSucc renamePred resultBBs : Array Int) : JM (Array SBlock) := do
  let lengths ← resultBBs.mapM fun orig => do
    let chain ← mergedChain m.mergedSucc (m.mergedSucc.size + 1) orig
    chain.foldlM (init := (0 : Int)) fun (n : Int) ms => return n + (SBlock.len (← aget m.ir.cfg.blocks ms) : Int)
  let starts := lengths.foldl (init := #[1]) fun (starts : Array Int) n => starts.push (starts.back! + n)
  (irange 1 resultBBs.size).toArray.mapM fun i => do
    return { first := ← aget starts i, last := (← aget starts (i + 1)) - 1,
             preds := ← computePreds m.ir.cfg.blocks resultBBs renamePred i,
             succs := ← computeSuccs m resultBBs renameSucc i }

/-- One turn of `# Fixup terminators for any blocks that would have caused double edges`.

Julia source: Compiler/src/ssair/passes.jl:2684-2703 @ 66a914b83c971861d1ff169732955a965a517586
```julia
    # Fixup terminators for any blocks that would have caused double edges
    for (bbidx, new_bb) in enumerate(cresult_bbs)
        @assert length(new_bb.succs) <= 2
        length(new_bb.succs) <= 1 && continue
        if new_bb.succs[1] == new_bb.succs[2]
            old_bb2 = findfirst(x::Int->x==bbidx, bb_rename_pred)::Int
            terminator = ir[SSAValue(last(bbs[old_bb2].stmts))]
            @assert terminator[:stmt] isa GotoIfNot
            # N.B.: The dest will be renamed in process_node! below
            terminator[:stmt] = GotoNode(terminator[:stmt].dest::Int)
            pop!(new_bb.succs)
            new_succ = cresult_bbs[new_bb.succs[1]]
            for (i, nsp) in enumerate(new_succ.preds)
                if nsp == bbidx
                    deleteat!(new_succ.preds, i)
                    break
                end
            end
        end
    end
```
-/
def fixDoubleEdge (p : Plan) (bbidx : Int) : JM Plan := do
  let bb ← aget p.blocks bbidx
  jassert (bb.succs.size ≤ 2)
  if bb.succs.size ≤ 1 then return p
  let s1 ← aget bb.succs 1
  if s1 != (← aget bb.succs 2) then return p
  let old ← findfirstInt p.renamePred bbidx
  let term := (← aget p.m.ir.cfg.blocks (old + 1)).last
  match (← p.m.ir.get term).stmt with
  | .gotoifnot _ dest => do
    let ir ← p.m.ir.modify term ({ · with stmt := .goto dest })
    let blocks ← aset p.blocks bbidx { bb with succs := #[s1] }
    let nb ← aget blocks s1
    let preds := match nb.preds.findIdx? (· == bbidx) with
      | some i => nb.preds.eraseIdxIfInBounds i
      | none => nb.preds
    return { p with m := { p.m with ir }, blocks := ← aset blocks s1 { nb with preds } }
  | _ => throw "julia:AssertionError"

/-- The numbering loop and the fixup of the dropped blocks: `bb_rename_succ` and `max_bb_num`. -/
def renameSuccs (m : MergeState) : JM (Array Int × Int) := do
  let s ← renameLoop m (renameFuel m) (renameStart m.ir.cfg.blocks.size)
  let rename ← fixupLoop m.mergeInto m.dropped.toList (m.dropped.size + 2) s.rename
  return (rename, s.maxBB)

/-- `cfg_simplify!` up to the compaction. -/
def simplifyPlan (v : Version) (ir : IRCode) : JM Plan := do
  let m ← mergeBlocks v ir
  let (rename, maxBB) ← renameSuccs m
  let (renameSucc, renamePred) := dropUnvisited rename
  let resultBBs ← resultBBs m.dropped renameSucc maxBB
  let renamePred ← renamePreds m renameSucc renamePred
  let blocks ← newBlocks m renameSucc renamePred resultBBs
  (irange 1 blocks.size).foldlM fixDoubleEdge ⟨m, renameSucc, renamePred, resultBBs, blocks⟩

/-! ## The compaction -/

/-- The state of the compaction: the new statements and `ssa_rename`. -/
structure EmitState where
  result : Array Stmt
  ssaRename : Array Opnd

/-- `renumber_ssa2(val, ssa_rename, ...)` for an operand, without the use counts. -/
def renumber (s : EmitState) : Opnd → JM Opnd
  | .ssa id => if id > s.ssaRename.size then pure (.ssa id) else aget s.ssaRename id
  | v => pure v

/-- `process_phinode_value(phi.values, ...)`. A value whose statement is not in the result yet
stays an `OldSSAValue`, which `finish` renames. -/
def phiValue (s : EmitState) (inserted : Int → Bool) : Opnd → JM Opnd
  | .ssa id => if inserted id then renumber s (.ssa id) else pure (.old id)
  | v => pure v

/-- The new edges and values of a φ node, for the edges and values in `ev`.

Julia source: Compiler/src/ssair/passes.jl:2736-2776 @ 66a914b83c971861d1ff169732955a965a517586
```julia
                        new_edge = bb_rename_pred[old_edge]
                        if new_edge > 0
                            push!(edges, new_edge)
                            if isassigned(phi.values, old_index)
                                val = process_phinode_value(phi.values, old_index, late_fixup, already_inserted, compact.result_idx, ssa_rename, used_ssas, new_new_used_ssas, true, nothing)
                                push!(values, val)
                            else
                                resize!(values, length(values)+1)
                            end
                        elseif new_edge == 0
                            @assert length(phi.edges) == 1
                            if isassigned(phi.values, old_index)
                                val = process_phinode_value(phi.values, old_index, late_fixup, already_inserted, compact.result_idx, ssa_rename, used_ssas, new_new_used_ssas, true, nothing)
                                push!(edges, -1)
                                push!(values, val)
                            end
                        elseif new_edge == -3
                            # Multiple predecessors, we need to expand out this phi
                            all_new_preds = Int32[]
                            add_preds!(all_new_preds, bbs, bb_rename_pred, old_edge)
                            append!(edges, all_new_preds)
                            np = length(all_new_preds)
                            if np > 0
                                if isassigned(phi.values, old_index)
                                    val = process_phinode_value(phi.values, old_index, late_fixup, already_inserted, compact.result_idx, ssa_rename, used_ssas, new_new_used_ssas, true, nothing)
                                    for p in 1:np
                                        push!(values, val)
                                        p > 2 && count_added_node!(compact, val)
                                    end
                                else
                                    resize!(values, length(values)+np)
                                end
                            end
                        end
                    end
                    if length(edges) == 0 || (length(edges) == 1 && !isassigned(values, 1))
                        compact.result[compact.result_idx][:stmt] = nothing
                    elseif length(edges) == 1 && !bb_start
                        compact.result[compact.result_idx][:stmt] = values[1]
                    else
                        @assert bb_start
```
-/
def emitPhiEdges (p : Plan) (s : EmitState) (inserted : Int → Int → Bool) (nedges : Nat) :
    List (Int × Option Opnd) → List Int → List (Option Opnd) → JM (List Int × List (Option Opnd))
  | [], edges, values => pure (edges, values)
  | (oldEdge, val) :: ev, edges, values => do
    let newEdge ← aget p.renamePred oldEdge
    if newEdge > 0 then
      let val ← val.mapM (phiValue s (inserted oldEdge))
      emitPhiEdges p s inserted nedges ev (edges ++ [newEdge]) (values ++ [val])
    else if newEdge == 0 then
      jassert (nedges == 1)
      match val with
      | some val =>
        let val ← phiValue s (inserted oldEdge) val
        emitPhiEdges p s inserted nedges ev (edges ++ [-1]) (values ++ [some val])
      | none => emitPhiEdges p s inserted nedges ev edges values
    else if newEdge == -3 then
      let all ← addPreds p.m.ir.cfg.blocks p.renamePred oldEdge
      let val ← if all.isEmpty then pure none else val.mapM (phiValue s (inserted oldEdge))
      emitPhiEdges p s inserted nedges ev (edges ++ all) (values ++ all.map fun _ => val)
    else emitPhiEdges p s inserted nedges ev edges values

/-- `label = bb_rename_succ[l]; @assert label > 0` -/
def newLabel (p : Plan) (l : Int) : JM Int := do
  let label ← aget p.renameSucc l
  jassert (label > 0)
  return label

/-- `process_node!(compact, result_idx, node, i, i, ms, true)`
(Compiler/src/ssair/ir.jl:1604-1860) for the statements of this model, and the assignment of
`nothing` when it drops the statement. Returns the new statement and `ssa_rename[i]`. -/
def emitNode (p : Plan) (s : EmitState) (resultIdx i : Int) (stmt : Stmt) : JM (Stmt × Opnd) := do
  let me := Opnd.ssa resultIdx
  match stmt with
  | .val v => return (.nothing, ← renumber s v)
  | .goto l => return (.goto (← newLabel p l), me)
  | .gotoifnot c d => do
    let c ← renumber s c
    return (.gotoifnot c (← newLabel p d), me)
  | .enter d scope => do
    let scope ← scope.mapM (renumber s)
    return (.enter (← if d != 0 then newLabel p d else pure 0) scope, me)
  | .expr f args => return (.expr f (← args.mapM (renumber s)), me)
  | .leave args => do
    let args := (← args.mapM (renumber s)).filter (· != .lit .nothing)
    if args.isEmpty then return (.nothing, .lit .nothing)
    return (.leave args, me)
  -- Here Julia sets `ssa_rename[i]` before it reads the operand
  | .ret v => return (.ret (← v.mapM (renumber { s with ssaRename := ← aset s.ssaRename i me })), me)
  | .upsilon v =>
    return (.upsilon (← v.mapM (renumber { s with ssaRename := ← aset s.ssaRename i me })), me)
  | .phic vs => do
    let vs ← vs.filterM fun
      | some (.ssa id) => return !((← aget p.renamePred (← ssair.blockForInst p.m.ir.cfg id)) < 0)
      | _ => return true
    -- `already_inserted_ssa(compact, i)` compares the statement numbers
    return (.phic (← vs.mapM (·.mapM (phiValue s (· < i)))), me)
  | .pi .. | .throwUndefIfNot _ | .phi .. => throw "unmodelled"

/-- One statement of the loop over `old_bb_stmts`.

Julia source: Compiler/src/ssair/passes.jl:2716-2791 @ 66a914b83c971861d1ff169732955a965a517586
```julia
                compact.result[compact.result_idx] = node
                stmt = node[:stmt]
                if isa(stmt, GotoNode) && merged_succ[ms] != 0
                    # If we merged a basic block, we need remove the trailing GotoNode (if any)
                    compact.result[compact.result_idx][:stmt] = nothing
                elseif isa(stmt, PhiNode)
                    phi = stmt
                    (; ssa_rename, late_fixup, used_ssas, new_new_used_ssas) = compact
                    ssa_rename[i] = SSAValue(compact.result_idx)
                    already_inserted = function (branch::Int, val::OldSSAValue)
                        if val.id in old_bb_stmts
                            return val.id <= i
                        end
                        return 0 < bb_rename_pred[phi.edges[branch]] < idx
                    end
                    edges = Int32[]
                    values = Any[]
                    sizehint!(edges, length(phi.edges)); sizehint!(values, length(phi.values))
                    for old_index in 1:length(phi.edges)
                        old_edge = phi.edges[old_index]
                        new_edge = bb_rename_pred[old_edge]
                        if new_edge > 0
                            push!(edges, new_edge)
                            if isassigned(phi.values, old_index)
                                val = process_phinode_value(phi.values, old_index, late_fixup, already_inserted, compact.result_idx, ssa_rename, used_ssas, new_new_used_ssas, true, nothing)
                                push!(values, val)
                            else
                                resize!(values, length(values)+1)
                            end
                        elseif new_edge == 0
                            @assert length(phi.edges) == 1
                            if isassigned(phi.values, old_index)
                                val = process_phinode_value(phi.values, old_index, late_fixup, already_inserted, compact.result_idx, ssa_rename, used_ssas, new_new_used_ssas, true, nothing)
                                push!(edges, -1)
                                push!(values, val)
                            end
                        elseif new_edge == -3
                            # Multiple predecessors, we need to expand out this phi
                            all_new_preds = Int32[]
                            add_preds!(all_new_preds, bbs, bb_rename_pred, old_edge)
                            append!(edges, all_new_preds)
                            np = length(all_new_preds)
                            if np > 0
                                if isassigned(phi.values, old_index)
                                    val = process_phinode_value(phi.values, old_index, late_fixup, already_inserted, compact.result_idx, ssa_rename, used_ssas, new_new_used_ssas, true, nothing)
                                    for p in 1:np
                                        push!(values, val)
                                        p > 2 && count_added_node!(compact, val)
                                    end
                                else
                                    resize!(values, length(values)+np)
                                end
                            end
                        end
                    end
                    if length(edges) == 0 || (length(edges) == 1 && !isassigned(values, 1))
                        compact.result[compact.result_idx][:stmt] = nothing
                    elseif length(edges) == 1 && !bb_start
                        compact.result[compact.result_idx][:stmt] = values[1]
                    else
                        @assert bb_start
                        compact.result[compact.result_idx][:stmt] = PhiNode(edges, values)
                    end
                else
                    ri = process_node!(compact, compact.result_idx, node, i, i, ms, true)
                    if ri == compact.result_idx
                        # process_node! wanted this statement dropped. We don't do this,
                        # but we still need to erase the node
                        compact.result[compact.result_idx][:stmt] = nothing
                    end
                end
                # We always increase the result index to ensure a predictable
                # placement of the resulting nodes.
                compact.result_idx += 1
            end
            ms = merged_succ[ms]
```
-/
def emitStmt (p : Plan) (idx ms : Int) (bbStart : Bool) (s : EmitState) (i : Int) : JM EmitState := do
  let bb ← aget p.m.ir.cfg.blocks ms
  let stmt := (← p.m.ir.get i).stmt
  let merged := (← aget p.m.mergedSucc ms) != 0
  let resultIdx : Int := s.result.size + 1
  -- `compact.result` has the length of the old statements. A bad CFG can repeat a block.
  if resultIdx > p.m.ir.stmts.size then throw "julia:BoundsError"
  match stmt, merged with
  | .goto _, true => return { s with result := s.result.push .nothing }
  | .phi oldEdges oldValues, _ => do
    let s := { s with ssaRename := ← aset s.ssaRename i (.ssa resultIdx) }
    let inserted := fun edge id =>
      if bb.first ≤ id ∧ id ≤ bb.last then decide (id ≤ i)
      else match aget p.renamePred edge with
        | .ok e => decide (0 < e ∧ e < idx)
        | .error _ => false
    let (edges, values) ← emitPhiEdges p s inserted oldEdges.length (oldEdges.zip oldValues) [] []
    let stmt : Stmt ← match edges, values with
      | [], _ | [_], none :: _ => pure .nothing
      | [_], [some v] => if !bbStart then pure (.val v) else pure (.phi edges values)
      | _, _ => do jassert bbStart; pure (.phi edges values)
    return { s with result := s.result.push stmt }
  | stmt, _ => do
    let (stmt, rename) ← emitNode p s resultIdx i stmt
    return ⟨s.result.push stmt, ← aset s.ssaRename i rename⟩

/-- `fixup_node(compact, OldSSAValue(id), ...)`: rename a value that had to wait. Julia then counts
the use, which throws when the value was never renamed and its number is too large now. -/
def fixupOld (rename : Array Opnd) (size : Nat) : Nat → Opnd → JM Opnd
  | 0, _ => outOfBudget
  | fuel + 1, .old id => do
    match ← aget rename id with
    | .ssa id => if 1 ≤ id ∧ id ≤ size then return .ssa id else throw "julia:BoundsError"
    | v => fixupOld rename size fuel v
  | _, v => pure v

/-- The statements of the new blocks in order, and the late fixup of `finish(compact)`. -/
def emit (p : Plan) : JM (Array Stmt) := do
  let n := p.m.ir.stmts.size
  let mut s : EmitState := ⟨#[], (irange 1 n).toArray.map .ssa⟩
  for idx in irange 1 p.resultBBs.size do
    let chain ← mergedChain p.m.mergedSucc (p.m.mergedSucc.size + 1) (← aget p.resultBBs idx)
    let mut bbStart := true
    for ms in chain do
      let bb ← aget p.m.ir.cfg.blocks ms
      s ← (irange bb.first bb.last).foldlM (emitStmt p idx ms bbStart) s
      bbStart := false
  s.result.mapM (Stmt.mapOps (fixupOld s.ssaRename s.result.size (n + 1)))

/-- `cfg_simplify!(ir)`: the new statements and blocks. -/
def cfgSimplify (v : Version) (ir : IRCode) : JM (Array Stmt × Array SBlock) := do
  let p ← simplifyPlan v ir
  return (← emit p, p.blocks)

end JuliaLean.Compiler.ssair.passes
