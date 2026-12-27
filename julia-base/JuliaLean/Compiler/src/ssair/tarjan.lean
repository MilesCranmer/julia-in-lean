import JuliaLean.Compiler.src.ssair.domtree

/-!
Source-mirrored model of `Compiler/src/ssair/tarjan.jl` at
66a914b83c971861d1ff169732955a965a517586: Tarjan's SCC algorithm over the CFG without its
reducible back edges, and the incremental reachability update when an edge is deleted.

Modelling choices (see also `JuliaLean/Compiler/src/ssair/ir.lean`):

* `CFGReachability` and the blocks are values. Functions return what Julia mutates.
* `irreducible` starts as `BitVector(undef, n)`. An entry that was never written is `none`, and
  reading it is the model failure `undefRead`, not a Julia outcome.
* The two callbacks of `kill_edge!` become a log of calls in the order Julia makes them. The
  callbacks of the only caller (`Compiler/src/ssair/irinterp.jl:150-153`) change statements,
  never the CFG or the reachability state.
* Loops take fuel. Running out is `outOfBudget`, a model failure.
-/

namespace JuliaLean.Compiler.ssair

/-- `struct SCCStackItem`. `Int32` fields are `Int`: they are block numbers and stack indices.

Julia source: Compiler/src/ssair/tarjan.jl:5-17 @ 66a914b83c971861d1ff169732955a965a517586
```julia
struct SCCStackItem
    v::Int32
    # which child of `v` to scan
    child::Int32
    # the location of `parent` in the stack
    parent::Int32
    # the index in the (pre-order traversal of the) DFS tree
    preorder::Int32
    # the minimum node (by pre-order index) reachable from any node in the DFS sub-tree rooted at `v`
    minpreorder::Int32
    # whether this node is reachable from BasicBlock #1
    live::Bool
end
```
-/
structure SCCStackItem where
  v : Int
  child : Int
  parent : Int
  preorder : Int
  minpreorder : Int
  live : Bool
  deriving Repr, BEq, Inhabited

/-- `struct CFGReachability`

Julia source: Compiler/src/ssair/tarjan.jl:31-38 @ 66a914b83c971861d1ff169732955a965a517586
```julia
struct CFGReachability
    irreducible::BitVector # BBNumber -> Bool
    scc::Vector{Int}       # BBNumber -> SCCNumber
    domtree::DomTree

    _worklist::Vector{Int}       # for node removal
    _stack::Vector{SCCStackItem} # for Tarjan's SCC algorithm
end
```
-/
structure CFGReachability where
  irreducible : Array (Option Bool)
  scc : Array Int
  domtree : GenericDomTree
  worklist : Array Int
  stack : Array SCCStackItem
  deriving Repr, BEq, Inhabited

/-- `typemax(Int)÷2`, the offset that marks a node as "maybe dead". -/
def maybeDead : Int := 4611686018427387903

/-- `bb_unreachable(reach, bb)`

Julia source: Compiler/src/ssair/tarjan.jl:56-56 @ 66a914b83c971861d1ff169732955a965a517586
```julia
bb_unreachable(reach::CFGReachability, bb::Int) = reach.scc[bb] == 0
```
-/
def reachUnreachable (reach : CFGReachability) (bb : Int) : JM Bool :=
  (fun s => s == 0) <$> aget reach.scc bb

/-- `bb_in_irreducible_loop(reach, bb)`

Julia source: Compiler/src/ssair/tarjan.jl:58-58 @ 66a914b83c971861d1ff169732955a965a517586
```julia
bb_in_irreducible_loop(reach::CFGReachability, bb::Int) = reach.irreducible[bb]
```
-/
def bbInIrreducibleLoop (reach : CFGReachability) (bb : Int) : JM Bool := do
  match ← aget reach.irreducible bb with
  | some b => pure b
  | none => throw "undefRead"

/-- `_bb_externally_reachable(reach, cfg, bb; filter)`. The model checks `@assert` too.

Julia source: Compiler/src/ssair/tarjan.jl:65-76 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function _bb_externally_reachable(reach::CFGReachability, cfg::CFG, bb::Int; filter)
    (; scc) = reach
    bb == 1 && return true
    for pred in cfg.blocks[bb].preds
        pred == 0 && continue # virtual edge does not count
        scc[pred] <= 0 && continue
        !filter(pred, bb) && continue
        @assert scc[pred] != scc[bb]
        return true
    end
    return false
end
```
-/
def bbExternallyReachable (scc : Array Int) (blocks : Blocks) (bb : Int)
    (filter : Int → Int → JM Bool) : JM Bool := do
  if bb == 1 then return true
  go (← aget blocks bb).preds.toList
where
  go : List Int → JM Bool
    | [] => pure false
    | pred :: preds => do
      if pred == 0 then go preds
      else if (← aget scc pred) ≤ 0 then go preds
      else if !(← filter pred bb) then go preds
      else if (← aget scc pred) == (← aget scc bb) then throw "julia:AssertionError"
      else pure true

/-- `scan_subgraph!(reach, cfg, root, filter, action)`. Both closures the file passes only read
and write `scc`, so the model threads `scc` through them. Its worklist is the top of
`reach._worklist`, which it leaves as it found it, so the model uses a local list.

Julia source: Compiler/src/ssair/tarjan.jl:209-222 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function scan_subgraph!(reach::CFGReachability, cfg::CFG, root::Int, filter, action)
    worklist = reach._worklist
    start_len = length(worklist)

    push!(worklist, root)
    while length(worklist) > start_len
        v = pop!(worklist)
        for succ in cfg.blocks[v].succs
            !filter(v, succ) && continue
            action(succ)
            push!(worklist, succ)
        end
    end
end
```
-/
def scanSubgraph! (blocks : Blocks) (filter : Array Int → Int → Int → JM Bool)
    (action : Array Int → Int → JM (Array Int)) :
    Nat → List Int → Array Int → JM (Array Int)
  | _, [], scc => pure scc
  | 0, _ :: _, _ => outOfBudget
  | fuel + 1, v :: worklist, scc => do
    let (worklist, scc) ← (← aget blocks v).succs.toList.foldlM (init := (worklist, scc))
      fun (worklist, scc) succ => do
        if !(← filter scc v succ) then return (worklist, scc)
        return (succ :: worklist, ← action scc succ)
    scanSubgraph! blocks filter action fuel worklist scc

/-- The number of edges of the CFG, which bounds the loops. -/
def succCount (blocks : Blocks) : Nat := blocks.foldl (fun acc b => acc + b.succs.size) 0

/-- The inner `while true` loop of `tarjan!` (lines 153-167), which pops one finished SCC.
Returns the new state; Julia's `item` ends up as the popped item of `v`. -/
def popSCC! (blocks : Blocks) (filter : Int → Int → JM Bool) (v : Int) (live hasOne : Bool) :
    Nat → CFGReachability → JM CFGReachability
  | 0, _ => outOfBudget
  | fuel + 1, reach => do
    let item ← aget reach.stack reach.stack.size
    let reach := { reach with stack := reach.stack.pop }
    let reach ← if live then do
        let scc ← aset reach.scc item.v v
        let scc ← scanSubgraph! blocks
          (fun scc pred x => do
            if !(← filter pred x) then return false
            return decide ((← aget scc x) > maybeDead))
          (fun scc x => do aset scc x ((← aget scc x) - maybeDead))
          (succCount blocks + 2) [item.v] scc
        pure { reach with scc }
      else
        pure { reach with
          scc := ← aset reach.scc item.v (v + maybeDead), worklist := reach.worklist.push item.v }
    let reach := { reach with irreducible := ← aset reach.irreducible item.v (some !hasOne) }
    if item.v == v then return reach
    popSCC! blocks filter v live hasOne fuel reach

/-- The main `while true` loop of `tarjan!` (lines 117-180). -/
def tarjanLoop! (blocks : Blocks) (filter : Int → Int → JM Bool) :
    Nat → CFGReachability → (cursor preorderId : Int) → JM CFGReachability
  | 0, _, _, _ => outOfBudget
  | fuel + 1, reach, cursor, preorderId => do
    let item ← aget reach.stack cursor
    let v := item.v
    let bb ← aget blocks v
    if item.child ≤ bb.succs.size then
      let item' := { item with child := item.child + 1 }
      let reach := { reach with stack := ← aset reach.stack cursor item' }
      let succ ← aget bb.succs item.child
      if !(← filter v succ) then
        tarjanLoop! blocks filter fuel reach cursor preorderId
      else
        let s ← aget reach.scc succ
        if s < 0 then
          let childPreorder := (← aget reach.stack (-s)).preorder
          let item' := { item' with minpreorder := min item.minpreorder childPreorder }
          let reach := { reach with stack := ← aset reach.stack cursor item' }
          tarjanLoop! blocks filter fuel reach cursor preorderId
        else if s == 0 then
          let preorderId := preorderId + 1
          let live ← if item.live then pure true
            else bbExternallyReachable reach.scc blocks succ filter
          let stack := reach.stack.push ⟨succ, 1, cursor, preorderId, preorderId, live⟩
          let reach := { reach with stack, scc := ← aset reach.scc succ (-(stack.size : Int)) }
          tarjanLoop! blocks filter fuel reach stack.size preorderId
        else
          tarjanLoop! blocks filter fuel reach cursor preorderId
    else
      let finish (reach : CFGReachability) : JM CFGReachability := do
        let parent ← aget reach.stack item.parent
        let parent := { parent with minpreorder := min parent.minpreorder item.minpreorder }
        let reach := { reach with stack := ← aset reach.stack item.parent parent }
        tarjanLoop! blocks filter fuel reach item.parent preorderId
      if item.minpreorder == item.preorder then
        let hasOne := (← aget reach.stack reach.stack.size).v == v
        let reach ← popSCC! blocks filter v item.live hasOne (reach.stack.size + 1) reach
        if item.parent == 0 then return reach
        finish reach
      else if item.live then
        let parent ← aget reach.stack item.parent
        finish { reach with stack := ← aset reach.stack item.parent { parent with live := true } }
      else finish reach

/-- The last loop of `tarjan!` (lines 184-197): keep the new worklist entries that are still
marked "maybe dead", and set their `scc` to 0. -/
def filterWorklist (scc : Array Int) : List Int → JM (Array Int × List Int)
  | [] => pure (scc, [])
  | w :: ws => do
    if w == 1 then throw "julia:AssertionError"
    let s ← aget scc w
    if s ≤ 0 then throw "julia:AssertionError"
    if s > maybeDead then
      let (scc, ws) ← filterWorklist (← aset scc w 0) ws
      return (scc, w :: ws)
    else filterWorklist scc ws

/-- `tarjan!(reach, cfg; root, filter)`. The result is `none` where Julia returns the `scc`
vector instead of a `Bool` (line 95); no caller reaches that.

Julia source: Compiler/src/ssair/tarjan.jl:92-201 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function tarjan!(reach::CFGReachability, cfg::CFG; root::Int=1,
    filter = (from::Int,to::Int)->true,
)
    (; scc, irreducible) = reach
    scc[root] != 0 && return scc
    live = _bb_externally_reachable(reach, cfg, root; filter)

    # the original algorithm has a separate stack and worklist (unrelated to `reach._worklist`)
    # here we use a single combined stack for improved memory/cache efficiency
    stack = reach._stack
    push!(stack, SCCStackItem(
        root, # v
        1,    # child
        0,    # parent
        1,    # preorder
        1,    # minpreorder
        live, # live
    ))
    scc[root] = -1
    cursor = length(stack)

    # worklist length before any new unreachable nodes are added
    worklist_len = length(reach._worklist)

    # last (pre-order) DFS label assigned to a node
    preorder_id = 1
    while true
        (; v, child, minpreorder, live) = item = stack[cursor]

        bb = cfg.blocks[v]
        if child <= length(bb.succs) # queue next child
            stack[cursor] = item = SCCStackItem(item; child=child+1)
            succ = bb.succs[child]

            # ignore any edges that don't pass the filter
            !filter(convert(Int, v), succ) && continue

            if scc[succ] < 0
                # next child is already in DFS tree
                child_preorder = stack[-scc[succ]].preorder

                # only need to update `minpreorder` for `v`
                stack[cursor] = SCCStackItem(item;
                                             minpreorder=min(minpreorder, child_preorder))
            elseif scc[succ] == 0
                # next child is a new element in DFS tree
                preorder_id += 1
                live = live || _bb_externally_reachable(reach, cfg, succ; filter)
                push!(stack, SCCStackItem(
                    succ,        # v
                    1,           # child
                    cursor,      # parent (index in stack)
                    preorder_id, # preorder
                    preorder_id, # minpreorder
                    live,        # live
                ))
                scc[succ] = -length(stack)
                cursor = length(stack)
            else end # next child is a resolved SCC (do nothing)
        else # v's children are processed, finalize v
            if item.minpreorder == item.preorder
                has_one_element = stack[end].v == v
                while true
                    item = pop!(stack)
                    if live
                        scc[item.v] = v
                        scan_subgraph!(reach, cfg, convert(Int, item.v),
                            #= filter =# (pred,x)->(filter(pred, x) && scc[x] > typemax(Int)÷2),
                            #= action =# (x)->(scc[x] -= typemax(Int)÷2;),
                        )
                    else # this offset marks a node as 'maybe-dead'
                        scc[item.v] = v + typemax(Int)÷2
                        push!(reach._worklist, item.v)
                    end
                    irreducible[item.v] = !has_one_element
                    (item.v == v) && break
                end
                item.parent == 0 && break # all done
            elseif live
                stack[item.parent] = SCCStackItem(stack[item.parent]; live=true)
            end

            # update `minpreorder` for parent
            parent = stack[item.parent]
            minpreorder = min(parent.minpreorder, item.minpreorder)
            stack[item.parent] = SCCStackItem(parent; minpreorder)

            cursor = item.parent
        end
    end

    worklist = reach._worklist

    # filter the worklist, leaving any nodes not proven to be reachable from BB #1
    n_popped = 0
    for i = (worklist_len + 1):length(worklist)
        @assert worklist[i] != 1
        @assert scc[worklist[i]] > 0
        if scc[worklist[i]] > typemax(Int)÷2
            # node is unreachable, enqueue it
            scc[worklist[i]] = 0
            worklist[i - n_popped] = worklist[i]
        else
            n_popped += 1
        end
    end
    resize!(worklist, length(worklist) - n_popped)

    return length(worklist) > worklist_len # if true, a (newly) unreachable node was enqueued
end
```
-/
def tarjan! (reach : CFGReachability) (blocks : Blocks) (root : Int)
    (filter : Int → Int → JM Bool) : JM (CFGReachability × Option Bool) := do
  if (← aget reach.scc root) != 0 then return (reach, none)
  let live ← bbExternallyReachable reach.scc blocks root filter
  let stack := reach.stack.push ⟨root, 1, 0, 1, 1, live⟩
  let reach := { reach with stack, scc := ← aset reach.scc root (-1) }
  let worklistLen := reach.worklist.size
  let reach ← tarjanLoop! blocks filter (succCount blocks + blocks.size + 1) reach stack.size 1
  let (scc, new) ← filterWorklist reach.scc (reach.worklist.toList.drop worklistLen)
  let worklist := reach.worklist.extract 0 worklistLen ++ new.toArray
  return ({ reach with scc, worklist }, some (decide (worklist.size > worklistLen)))

/-- The edge filter of both callers: drop the reducible back edges. -/
def notBackedge (domtree : GenericDomTree) (frm to : Int) : JM Bool :=
  (fun b => !b) <$> dominates domtree to frm

/-- `CFGReachability(cfg, domtree)`

Julia source: Compiler/src/ssair/tarjan.jl:40-54 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function CFGReachability(cfg::CFG, domtree::DomTree)
    n_blocks = length(cfg.blocks)
    reachability = CFGReachability(
        BitVector(undef, n_blocks), # irreducible
        zeros(Int, n_blocks),       # scc
        domtree,                    # domtree
        Int[],                      # _worklist
        SCCStackItem[],             # _stack
    )
    tarjan!(reachability, cfg;
        # reducible back-edges don't need to be considered for reachability
        filter = (from::Int,to::Int)->!dominates(domtree, to, from)
    )
    return reachability
end
```
-/
def CFGReachability.new (blocks : Blocks) (domtree : GenericDomTree) : JM CFGReachability := do
  let n := blocks.size
  let reach := ⟨Array.replicate n none, Array.replicate n 0, domtree, #[], #[]⟩
  return (← tarjan! reach blocks 1 (notBackedge domtree)).1

/-- `enqueue_if_unreachable!(reach, cfg, bb)`

Julia source: Compiler/src/ssair/tarjan.jl:224-260 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function enqueue_if_unreachable!(reach::CFGReachability, cfg::CFG, bb::Int)
    (; domtree, scc) = reach
    @assert scc[bb] != 0

    bb == 1 && return false
    if bb_in_irreducible_loop(reach, bb)
        # irreducible CFG
        # this requires a full scan of the irreducible loop

        # any reducible back-edges do not need to be considered as part of reachability
        # (very important optimization, since it means reducible CFGs will have no SCCs)
        filter = (from::Int, to::Int)->!dominates(domtree, to, from)

        scc′ = scc[bb]
        scc[bb] = 0
        scan_subgraph!(reach, cfg, bb, # set this SCC to 0
            #= filter =# (pred,x)->(filter(pred, x) && scc[x] == scc′),
            #= action =# (x)->(scc[x] = 0;),
        )

        # re-compute the SCC's for this portion of the CFG, adding any freshly
        # unreachable nodes to `reach._worklist`
        return tarjan!(reach, cfg; root=bb, filter)
    else
        # target is a reducible CFG node
        # this node lives iff it still has an incoming forward edge
        for pred in cfg.blocks[bb].preds
            # virtual edge does not count - if the enter is dead, that edge is
            # not taken.
            pred == 0 && continue
            !dominates(domtree, bb, pred) && return false # forward-edge
        end
        scc[bb] = 0
        push!(reach._worklist, bb)
        return true
    end
end
```
-/
def enqueueIfUnreachable! (reach : CFGReachability) (blocks : Blocks) (bb : Int) :
    JM (CFGReachability × Bool) := do
  if (← aget reach.scc bb) == 0 then throw "julia:AssertionError"
  if bb == 1 then return (reach, false)
  if ← bbInIrreducibleLoop reach bb then
    let filter := notBackedge reach.domtree
    let scc' ← aget reach.scc bb
    let scc ← aset reach.scc bb 0
    let scc ← scanSubgraph! blocks
      (fun scc pred x => do
        if !(← filter pred x) then return false
        return (← aget scc x) == scc')
      (fun scc x => aset scc x 0)
      (succCount blocks + 2) [bb] scc
    let (reach, r) ← tarjan! { reach with scc } blocks bb filter
    return (reach, r.getD true)
  else
    if ← forwardEdge (← aget blocks bb).preds.toList then return (reach, false)
    return ({ reach with scc := ← aset reach.scc bb 0, worklist := reach.worklist.push bb }, true)
where
  /-- Whether some predecessor is a forward edge. -/
  forwardEdge : List Int → JM Bool
    | [] => pure false
    | pred :: preds => do
      if pred == 0 then forwardEdge preds
      else if !(← dominates reach.domtree bb pred) then pure true
      else forwardEdge preds

/-- `kill_cfg_edge!(cfg, from, to)`

Julia source: Compiler/src/ssair/tarjan.jl:262-267 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function kill_cfg_edge!(cfg::CFG, from::Int, to::Int)
    preds, succs = cfg.blocks[to].preds, cfg.blocks[from].succs
    deleteat!(preds, findfirst(x::Int->x==from, preds)::Int)
    deleteat!(succs, findfirst(x::Int->x==to, succs)::Int)
    return nothing
end
```
-/
def killCfgEdge! (blocks : Blocks) (frm to : Int) : JM Blocks := do
  let preds := (← aget blocks to).preds
  let succs := (← aget blocks frm).succs
  let i ← findfirstInt preds frm
  let blocks ← aset blocks to { (← aget blocks to) with preds := preds.eraseIdxIfInBounds i }
  let j ← findfirstInt succs to
  aset blocks frm { (← aget blocks frm) with succs := succs.eraseIdxIfInBounds j }

/-- A callback of `kill_edge!`: `edge_callback(from, to)` or `block_callback(bb)`. -/
inductive KillEvent where
  | edge (frm to : Int)
  | block (bb : Int)
  deriving Repr, BEq, DecidableEq

/-- The state of `kill_edge!`: the reachability, the blocks and the callbacks made so far. -/
structure KillState where
  reach : CFGReachability
  blocks : Blocks
  log : Array KillEvent
  deriving Repr, BEq

/-- The body of the `for succ in cfg.blocks[node].succs` loop of `kill_edge!`. -/
def killSucc! (node : Int) (s : KillState) (succ : Int) : JM KillState := do
  let b ← aget s.blocks succ
  let i ← findfirstInt b.preds node
  let s := { s with blocks := ← aset s.blocks succ { b with preds := b.preds.eraseIdxIfInBounds i } }
  if (← aget s.reach.scc succ) == 0 then return s
  let (reach, enqueued) ← enqueueIfUnreachable! s.reach s.blocks succ
  let s := { s with reach }
  if enqueued then return s
  return { s with log := s.log.push (.edge node succ) }

/-- The `while !isempty(reach._worklist)` loop of `kill_edge!`. -/
def killLoop! : Nat → KillState → JM KillState
  | 0, s => if s.reach.worklist.isEmpty then pure s else outOfBudget
  | fuel + 1, s => do
    if s.reach.worklist.isEmpty then return s
    let node : Int ← aget s.reach.worklist s.reach.worklist.size
    let s := { s with reach := { s.reach with worklist := s.reach.worklist.pop } }
    if (← aget s.reach.scc node) != (0 : Int) || node == 1 then throw "julia:AssertionError"
    let s := { s with log := s.log.push (.block node) }
    let s ← (← aget s.blocks node).succs.toList.foldlM (killSucc! node) s
    let b ← aget s.blocks node
    killLoop! fuel { s with blocks := ← aset s.blocks node { b with succs := #[] } }

/-- `kill_edge!(reach, cfg, from, to, edge_callback, block_callback)`

Julia source: Compiler/src/ssair/tarjan.jl:278-314 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function kill_edge!(reach::CFGReachability, cfg::CFG, from::Int, to::Int,
                    edge_callback=nothing, block_callback=nothing)
    (reach.scc[from] == 0) && return # source is already unreachable
    @assert reach.scc[to] != 0

    # delete (from → to) edge
    kill_cfg_edge!(cfg, from, to)

    # check for unreachable target
    enqueued = enqueue_if_unreachable!(reach, cfg, to)
    if !enqueued && edge_callback !== nothing
        edge_callback(from, to)
    end
    while !isempty(reach._worklist)
        node = convert(Int, pop!(reach._worklist))

        # already marked unreachable, just need to notify
        @assert reach.scc[node] == 0 && node != 1
        if block_callback !== nothing
            block_callback(node)
        end

        for succ in cfg.blocks[node].succs
            # delete (node → succ) edge
            preds = cfg.blocks[succ].preds
            deleteat!(preds, findfirst(x::Int->x==node, preds)::Int)

            # check for newly unreachable target
            reach.scc[succ] == 0 && continue
            enqueued = enqueue_if_unreachable!(reach, cfg, succ)
            if !enqueued && edge_callback !== nothing
                edge_callback(node, succ)
            end
        end
        empty!(cfg.blocks[node].succs)
    end
end
```
Each block enters the worklist at most once, so one unit of fuel per block is enough. -/
def reachKillEdge! (reach : CFGReachability) (blocks : Blocks) (frm to : Int) : JM KillState := do
  if (← aget reach.scc frm) == 0 then return ⟨reach, blocks, #[]⟩
  if (← aget reach.scc to) == 0 then throw "julia:AssertionError"
  let blocks ← killCfgEdge! blocks frm to
  let (reach, enqueued) ← enqueueIfUnreachable! reach blocks to
  let log := if enqueued then #[] else #[.edge frm to]
  killLoop! blocks.size ⟨reach, blocks, log⟩

end JuliaLean.Compiler.ssair
