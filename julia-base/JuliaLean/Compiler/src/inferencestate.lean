import JuliaLean.Compiler.src.ssair.ir

/-!
Source-mirrored model of parts of `Compiler/src/inferencestate.jl` at
fde6b21ac586989298989da029d63d1825c4ae6a:

* `ComputeTryCatch`, which computes the current handler and the current exception of every
  statement, and `gethandler`;
* the worklist `BitSetBoundedMinPrioritySet`;
* the def-use map `TwoPhaseDefUseMap` and its `TwoPhaseVectorView`.

Modelling choices (see also `JuliaLean/Compiler/src/ssair/ir.lean`):

* A statement keeps only what `ComputeTryCatch` reads (`TCStmt`). A `Handler` is its `enter_idx`.
* With `bbs`, a block is its first and last statement and whether it has successors.
* A `BitSet` is the sorted list of its elements. Only elements of at least 0 are modelled (the
  users store statement and block numbers), so its `offset` stays 0.
* Loops take fuel. Running out is `outOfBudget`, a model failure.
-/

namespace JuliaLean.Compiler.inferencestate

open JuliaLean.Compiler.ssair

/-! ## `ComputeTryCatch` -/

/-- What `ComputeTryCatch` reads of a statement. The tokens of `:leave` are SSA ids, or `none`
for `nothing`. Every statement it does not look at is `other`. -/
inductive TCStmt where
  | goto (label : Int)
  | gotoIfNot (dest : Int)
  | ret (hasVal : Bool)
  | enter (catchDest : Int)
  | leave (args : List (Option Int))
  | popException (tok : Int)
  | nothing
  | other
  deriving Repr, BEq, DecidableEq, Inhabited

/-- What `ComputeTryCatch` reads of a `BasicBlock`: `first(stmts)`, `last(stmts)` and
`isempty(succs)`. -/
structure TCBlock where
  first : Int
  last : Int
  noSuccs : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- `struct HandlerInfo`

Julia source: Compiler/src/inferencestate.jl:255-258 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
struct HandlerInfo{T<:Handler}
    handlers::Vector{T}
    handler_at::Vector{Tuple{Int,Int}} # tuple of current (handler, exception stack) value at the pc
end
```
A handler is the statement number of its `:enter` (`get_enter_idx`). -/
structure HandlerInfo where
  handlers : Array Int
  handlerAt : Array (Int × Int)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- `gethandler(handler_info, pc)`, as the `:enter` statement of the handler.

Julia source: Compiler/src/inferencestate.jl:520-524 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function gethandler(handler_info::HandlerInfo, pc::Int)
    handler_idx = handler_info.handler_at[pc][1]
    handler_idx == 0 && return nothing
    return handler_info.handlers[handler_idx]
end
```
-/
def gethandler (info : HandlerInfo) (pc : Int) : JM (Option Int) := do
  let handlerIdx := (← aget info.handlerAt pc).1
  if handlerIdx == 0 then return none
  return some (← aget info.handlers handlerIdx)

/-- The statement a jump target stands for: itself, or with `bbs` the start of that block. -/
def target (bbs : Option (Array TCBlock)) (l : Int) : JM Int :=
  match bbs with
  | none => pure l
  | some bs => (·.first) <$> aget bs l

/-- The first loop (lines 574-589): number the handlers, and record each one at the start of its
`try` and `catch` blocks. `pc` is the number of the first statement of the list. -/
def scanEnters (bbs : Option (Array TCBlock)) (n : Nat) :
    Int → List TCStmt → Option HandlerInfo → JM (Option HandlerInfo)
  | _, [], info => pure info
  | pc, stmt :: rest, info =>
    match stmt with
    | .enter catchDest => do
      let ⟨handlers, handlerAt⟩ := info.getD ⟨#[], Array.replicate n (0, 0)⟩
      let l ← if catchDest != 0 then target bbs catchDest else pure 0
      let handlers := handlers.push pc
      let handlerId : Int := handlers.size
      let handlerAt ← aset handlerAt (pc + 1) (handlerId, 0)
      let handlerAt ← if l != 0 then aset handlerAt l (0, handlerId) else pure handlerAt
      scanEnters bbs n (pc + 1) rest (some ⟨handlers, handlerAt⟩)
    | _ => scanEnters bbs n (pc + 1) rest info

/-- The mutable state of the second loop: `handler_at`, `reached` and the stack `ip` (its top
is the head). -/
structure Walk where
  handlerAt : Array (Int × Int)
  reached : Array Bool
  ip : List Int
  deriving Repr, BEq, Inhabited

/-- The number of handlers a `:leave` ends: its tokens, without the deleted ones. -/
def countLeave (code : Array TCStmt) : List (Option Int) → JM Nat
  | [] => pure 0
  | none :: args => countLeave code args
  | some id :: args => do
    match ← aget code id with
    | .nothing => countLeave code args
    | .enter _ => (· + 1) <$> countLeave code args
    | _ => throw "julia:AssertionError"

/-- `for _ = 1:l; cur_hand = handler_at[get_enter_idx(handlers[cur_hand])][1]; end` -/
def leaveHandlers (handlers : Array Int) (handlerAt : Array (Int × Int)) : Nat → Int → JM Int
  | 0, cur => pure cur
  | l + 1, cur => do
    let enterIdx ← aget handlers cur
    leaveHandlers handlers handlerAt l (← aget handlerAt enterIdx).1

/-- The `if isa(stmt, GotoNode) ... end` chain (lines 611-659). `none` is the `break` of a
`ReturnNode`; otherwise the new state, the next `pc`, the new `bb` and `cur_stacks`. -/
def transfer (code : Array TCStmt) (bbs : Option (Array TCBlock)) (handlers : Array Int)
    (pc bb : Int) (cur : Int × Int) (w : Walk) : TCStmt → JM (Option (Walk × Int × Int × (Int × Int)))
  | .goto label => do
    let bb := if bbs.isSome then label else bb
    return some (w, ← target bbs label, bb, cur)
  | .gotoIfNot dest => do
    let l ← target bbs dest
    if ← aget w.reached l then
      if (← aget w.handlerAt l) != cur then throw "julia:AssertionError"
      return some (w, pc + 1, bb, cur)
    else
      let w := { w with
        handlerAt := ← aset w.handlerAt l cur, reached := ← aset w.reached l true, ip := dest :: w.ip }
      return some (w, pc + 1, bb, cur)
  | .ret hasVal =>
    if hasVal && cur.1 != 0 then throw "julia:AssertionError" else pure none
  | .enter catchDest => do
    let l ← if catchDest != 0 then target bbs catchDest else pure 0
    let w ← if l != 0 then do
        if ← aget w.reached l then throw "julia:AssertionError"
        pure { w with
          handlerAt := ← aset w.handlerAt l (cur.1, (← aget w.handlerAt l).2),
          reached := ← aset w.reached l true, ip := catchDest :: w.ip }
      else pure w
    if ← aget w.reached (pc + 1) then throw "julia:AssertionError"
    return some (w, pc + 1, bb, ((← aget w.handlerAt (pc + 1)).1, cur.2))
  | .leave args => do
    let l ← countLeave code args
    return some (w, pc + 1, bb, (← leaveHandlers handlers w.handlerAt l cur.1, cur.2))
  | .popException tok => do
    return some (w, pc + 1, bb, (cur.1, (← aget w.handlerAt tok).2))
  | .nothing | .other => pure (some (w, pc + 1, bb, cur))

/-- The end-of-block test (lines 661-665). `none` is its `break`, otherwise the new `bb`. -/
def blockEnd (bbs : Option (Array TCBlock)) (pc bb : Int) (stmt : TCStmt) : JM (Option Int) := do
  match bbs with
  | none => return some bb
  | some bs =>
    -- `bb` already is the target block when `stmt` is a `GotoNode`; Julia reads it all the same
    let b ← aget bs bb
    let isGoto := match stmt with | .goto _ => true | _ => false
    if pc == b.last && !isGoto then
      if b.noSuccs then return none
      return some (bb + 1)
    return some bb

/-- One pass of the inner `while true` (lines 607-674). The result is the new state and, unless
the loop breaks, the `pc` and `bb` of the next pass. -/
def visit (code : Array TCStmt) (bbs : Option (Array TCBlock)) (handlers : Array Int)
    (pc bb : Int) (w : Walk) : JM (Walk × Option (Int × Int)) := do
  let cur ← aget w.handlerAt pc
  let stmt ← aget code pc
  match ← transfer code bbs handlers pc bb cur w stmt with
  | none => return (w, none)
  | some (w, next, bb, cur) =>
    match ← blockEnd bbs pc bb stmt with
    | none => return (w, none)
    | some bb =>
      if next > code.size then return (w, none)
      if ← aget w.reached next then
        if (← aget w.handlerAt next) != cur then throw "julia:AssertionError"
        return (w, none)
      let w := { w with
        handlerAt := ← aset w.handlerAt next cur, reached := ← aset w.reached next true }
      return (w, some (next, bb))

/-- The inner `while true` loop. -/
def run (code : Array TCStmt) (bbs : Option (Array TCBlock)) (handlers : Array Int) :
    Nat → Int → Int → Walk → JM Walk
  | 0, _, _, _ => outOfBudget
  | fuel + 1, pc, bb, w => do
    match ← visit code bbs handlers pc bb w with
    | (w, none) => return w
    | (w, some (pc, bb)) => run code bbs handlers fuel pc bb w

/-- The outer `while !isempty(ip)` loop. -/
def drain (code : Array TCStmt) (bbs : Option (Array TCBlock)) (handlers : Array Int) :
    Nat → Walk → JM Walk
  | 0, w => match w.ip with
    | [] => pure w
    | _ :: _ => outOfBudget
  | fuel + 1, w =>
    match w.ip with
    | [] => pure w
    | p :: ip => do
      let pc ← target bbs p
      drain code bbs handlers fuel (← run code bbs handlers (code.size + 1) pc p { w with ip })

/-- `(::ComputeTryCatch{Handler})(code, bbs)`

Julia source: Compiler/src/inferencestate.jl:560-681 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function (::ComputeTryCatch{Handler})(code::Vector{Any}, bbs::Union{Vector{BasicBlock},Nothing}=nothing) where Handler
    # The goal initially is to record the frame like this for the state at exit:
    # 1: (enter 3) # == 0
    # 3: (expr)    # == 1
    # 3: (leave %1) # == 1
    # 4: (expr)    # == 0
    # then we can find all `try`s by walking backwards from :enter statements,
    # and all `catch`es by looking at the statement after the :enter
    n = length(code)
    handler_info = nothing

    # give a number to the handler of each :enter statement and record it at the start of
    # the try and catch blocks
    for pc = 1:n
        stmt = code[pc]
        if isa(stmt, EnterNode)
            (;handlers, handler_at) = handler_info =
                (handler_info === nothing ? HandlerInfo{Handler}(Handler[], fill((0, 0), n)) : handler_info)
            l = stmt.catch_dest
            (bbs !== nothing) && (l != 0) && (l = first(bbs[l].stmts))
            push!(handlers, Handler(stmt, pc))
            handler_id = length(handlers)
            handler_at[pc + 1] = (handler_id, 0)
            if l != 0
                handler_at[l] = (0, handler_id)
            end
        end
    end

    if handler_info === nothing
        return nothing
    end

    # Now follow control flow from the entry. A :leave or :pop_exception restores the state at
    # its :enter, so that state has to be known by then. It is, whatever the order of the visits,
    # because the only way into a try or catch block is through its :enter.
    (;handlers, handler_at) = handler_info
    ip = Int[1] # reached, but not visited yet (with `bbs`, these are blocks)
    reached = fill(false, n) # whether `handler_at` is final
    reached[1] = true
    while !isempty(ip)
        # make progress on the active ip set
        pc = pop!(ip)
        (bbs !== nothing) && (bb = pc; pc = first(bbs[bb].stmts))
        while true # inner loop optimizes the common case where it can run straight from pc to pc + 1
            pc´ = pc + 1 # next program-counter (after executing instruction)
            cur_stacks = handler_at[pc]
            stmt = code[pc]
            if isa(stmt, GotoNode)
                pc´ = stmt.label
                (bbs !== nothing) && (bb = pc´; pc´ = first(bbs[bb].stmts))
            elseif isa(stmt, GotoIfNot)
                l = stmt.dest::Int
                (bbs !== nothing) && (l = first(bbs[l].stmts))
                if reached[l]
                    @assert handler_at[l] == cur_stacks "unbalanced try/catch"
                else
                    handler_at[l] = cur_stacks
                    reached[l] = true
                    push!(ip, stmt.dest)
                end
            elseif isa(stmt, ReturnNode)
                @assert !isdefined(stmt, :val) || cur_stacks[1] == 0 "unbalanced try/catch"
                break
            elseif isa(stmt, EnterNode)
                l = stmt.catch_dest
                (bbs !== nothing) && (l != 0) && (l = first(bbs[l].stmts))
                # We assigned a handler number above. Here we just merge that
                # with our current handler information.
                if l != 0
                    @assert !reached[l] "unbalanced try/catch"
                    handler_at[l] = (cur_stacks[1], handler_at[l][2])
                    reached[l] = true
                    push!(ip, stmt.catch_dest)
                end
                @assert !reached[pc´] "unbalanced try/catch"
                cur_stacks = (handler_at[pc´][1], cur_stacks[2])
            elseif isa(stmt, Expr)
                head = stmt.head
                if head === :leave
                    l = 0
                    for j = 1:length(stmt.args)
                        arg = stmt.args[j]
                        if arg === nothing
                            continue
                        else
                            enter_stmt = code[(arg::SSAValue).id]
                            if enter_stmt === nothing
                                continue
                            end
                            @assert isa(enter_stmt, EnterNode) "malformed :leave"
                        end
                        l += 1
                    end
                    cur_hand = cur_stacks[1]
                    for _ = 1:l
                        cur_hand = handler_at[get_enter_idx(handlers[cur_hand])][1]
                    end
                    cur_stacks = (cur_hand, cur_stacks[2])
                elseif head === :pop_exception
                    cur_stacks = (cur_stacks[1], handler_at[(stmt.args[1]::SSAValue).id][2])
                end
            end

            if bbs !== nothing && pc == last(bbs[bb].stmts) && !isa(stmt, GotoNode)
                # a block that ends with a call that throws can have no successors
                isempty(bbs[bb].succs) && break
                bb += 1
            end
            pc´ > n && break # can't proceed with the fast-path fall-through
            if reached[pc´] # already visited, or about to be
                @assert handler_at[pc´] == cur_stacks "unbalanced try/catch"
                break
            end
            handler_at[pc´] = cur_stacks
            reached[pc´] = true
            pc = pc´
        end
    end

    return handler_info
end
```
Each statement is reached at most once, so `length(code) + 1` passes of either loop are enough
(`computeTryCatch_terminates`). -/
def computeTryCatch (code : Array TCStmt) (bbs : Option (Array TCBlock) := none) :
    JM (Option HandlerInfo) := do
  match ← scanEnters bbs code.size 1 code.toList none with
  | none => return none
  | some ⟨handlers, handlerAt⟩ =>
    let reached ← aset (Array.replicate code.size false) 1 true
    let w ← drain code bbs handlers (code.size + 1) ⟨handlerAt, reached, [1]⟩
    return some ⟨handlers, w.handlerAt⟩

/-! ## `BitSetBoundedMinPrioritySet` -/

/-- `push!(::BitSet, x)` on the sorted list of the elements. -/
def bitsetInsert (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x == y then y :: ys else y :: bitsetInsert x ys

/-- `mutable struct BitSetBoundedMinPrioritySet`

Julia source: Compiler/src/inferencestate.jl:6-13 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
mutable struct BitSetBoundedMinPrioritySet <: AbstractSet{Int}
    elems::BitSet
    min::Int
    # Stores whether min is exact or a lower bound
    # If exact, it is not set in elems
    min_exact::Bool
    max::Int
end
```
-/
structure BSBMP where
  elems : List Int
  min : Int
  minExact : Bool
  max : Int
  deriving Repr, BEq, DecidableEq

/-- `BitSetBoundedMinPrioritySet(max)`

Julia source: Compiler/src/inferencestate.jl:15-19 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function BitSetBoundedMinPrioritySet(max::Int)
    bs = BitSet()
    bs.offset = 0
    BitSetBoundedMinPrioritySet(bs, max+1, true, max)
end
```
-/
def BSBMP.new (max : Int) : BSBMP := ⟨[], max + 1, true, max⟩

/-- `_advance_bsbmp!(bsbmp)`. `_bits_findnext(bits, m)` is the least element that is at least
`m`, or -1.

Julia source: Compiler/src/inferencestate.jl:21-28 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
@noinline function _advance_bsbmp!(bsbmp::BitSetBoundedMinPrioritySet)
    @assert !bsbmp.min_exact
    bsbmp.min = _bits_findnext(bsbmp.elems.bits, bsbmp.min)::Int
    bsbmp.min < 0 && (bsbmp.min = bsbmp.max + 1)
    bsbmp.min_exact = true
    delete!(bsbmp.elems, bsbmp.min)
    return nothing
end
```
-/
def BSBMP.advance (s : BSBMP) : JM BSBMP := do
  if s.minExact then throw "julia:AssertionError"
  let min := (s.elems.find? (s.min ≤ ·)).getD (-1)
  let min := if min < 0 then s.max + 1 else min
  return { s with min, minExact := true, elems := s.elems.erase min }

/-- `isempty(bsbmp)`

Julia source: Compiler/src/inferencestate.jl:30-37 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function isempty(bsbmp::BitSetBoundedMinPrioritySet)
    if bsbmp.min > bsbmp.max
        return true
    end
    bsbmp.min_exact && return false
    _advance_bsbmp!(bsbmp)
    return bsbmp.min > bsbmp.max
end
```
-/
def BSBMP.isempty (s : BSBMP) : JM (Bool × BSBMP) := do
  if s.min > s.max then return (true, s)
  if s.minExact then return (false, s)
  let s ← s.advance
  return (decide (s.min > s.max), s)

/-- `popfirst!(bsbmp)`

Julia source: Compiler/src/inferencestate.jl:39-46 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function popfirst!(bsbmp::BitSetBoundedMinPrioritySet)
    bsbmp.min_exact || _advance_bsbmp!(bsbmp)
    m = bsbmp.min
    m > bsbmp.max && throw(ArgumentError("BitSetBoundedMinPrioritySet must be non-empty"))
    bsbmp.min = m+1
    bsbmp.min_exact = false
    return m
end
```
-/
def BSBMP.popfirst (s : BSBMP) : JM (Int × BSBMP) := do
  let s ← if s.minExact then pure s else s.advance
  let m := s.min
  if m > s.max then throw "julia:ArgumentError"
  return (m, { s with min := m + 1, minExact := false })

/-- `push!(bsbmp, idx)`

Julia source: Compiler/src/inferencestate.jl:48-59 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function push!(bsbmp::BitSetBoundedMinPrioritySet, idx::Int)
    if idx <= bsbmp.min
        if bsbmp.min_exact && bsbmp.min < bsbmp.max && idx != bsbmp.min
            push!(bsbmp.elems, bsbmp.min)
        end
        bsbmp.min = idx
        bsbmp.min_exact = true
        return nothing
    end
    push!(bsbmp.elems, idx)
    return nothing
end
```
-/
def BSBMP.push (s : BSBMP) (idx : Int) : BSBMP :=
  if idx ≤ s.min then
    let elems := if s.minExact && s.min < s.max && idx != s.min then bitsetInsert s.min s.elems
      else s.elems
    { s with elems, min := idx, minExact := true }
  else { s with elems := bitsetInsert idx s.elems }

/-- `in(idx, bsbmp)`

Julia source: Compiler/src/inferencestate.jl:61-66 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function in(idx::Int, bsbmp::BitSetBoundedMinPrioritySet)
    if bsbmp.min_exact && idx == bsbmp.min
        return true
    end
    return idx in bsbmp.elems
end
```
-/
def BSBMP.mem (s : BSBMP) (idx : Int) : Bool :=
  if s.minExact && idx == s.min then true else s.elems.contains idx

/-- `iterate(bsbmp, s...)`, as the list of the values a `for` loop sees.

Julia source: Compiler/src/inferencestate.jl:68-68 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
iterate(bsbmp::BitSetBoundedMinPrioritySet, s...) = iterate(bsbmp.elems, s...)
```
-/
def BSBMP.iterated (s : BSBMP) : List Int := s.elems

/-- `append!(bsbmp, itr)`

Julia source: Compiler/src/inferencestate.jl:70-74 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function append!(bsbmp::BitSetBoundedMinPrioritySet, itr)
    for val in itr
        push!(bsbmp, val)
    end
end
```
-/
def BSBMP.append (s : BSBMP) (itr : List Int) : BSBMP := itr.foldl BSBMP.push s

/-! ## `TwoPhaseDefUseMap` -/

/-- `mutable struct TwoPhaseVectorView`. `range` is kept as its first element, the only part the
methods read. `data` is shared with the map in Julia, so `TPDUM.push` writes it back.

Julia source: Compiler/src/inferencestate.jl:76-80 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
mutable struct TwoPhaseVectorView <: AbstractVector{Int}
    const data::Vector{Int}
    count::Int
    const range::UnitRange{Int}
end
```
-/
structure TPView where
  data : Array Int
  count : Int
  first : Int
  deriving Repr, BEq, DecidableEq

/-- `getindex(tpvv, i)`. The `@inbounds` read is checked in the model.

Julia source: Compiler/src/inferencestate.jl:82-85 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function getindex(tpvv::TwoPhaseVectorView, i::Int)
    checkbounds(tpvv, i)
    @inbounds tpvv.data[first(tpvv.range) + i - 1]
end
```
-/
def TPView.getindex (v : TPView) (i : Int) : JM Int :=
  if 1 ≤ i ∧ i ≤ v.count then
    match aget v.data (v.first + i - 1) with
    | .ok x => pure x
    | .error _ => throw "unsafe:out-of-bounds"
  else throw "julia:BoundsError"

/-- `push!(tpvv, v)`

Julia source: Compiler/src/inferencestate.jl:86-90 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function push!(tpvv::TwoPhaseVectorView, v::Int)
    tpvv.count += 1
    tpvv.data[first(tpvv.range) + tpvv.count - 1] = v
    return nothing
end
```
-/
def TPView.push (t : TPView) (v : Int) : JM TPView := do
  let count := t.count + 1
  return { t with count, data := ← aset t.data (t.first + count - 1) v }

/-- `mutable struct TwoPhaseDefUseMap`

Julia source: Compiler/src/inferencestate.jl:110-114 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
mutable struct TwoPhaseDefUseMap <: AbstractVector{TwoPhaseVectorView}
    ssa_uses::Vector{Int}
    data::Vector{Int}
    complete::Bool
end
```
-/
structure TPDUM where
  ssaUses : Array Int
  data : Array Int
  complete : Bool
  deriving Repr, BEq, DecidableEq

/-- `TwoPhaseDefUseMap(nssas)`

Julia source: Compiler/src/inferencestate.jl:128-133 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function TwoPhaseDefUseMap(nssas::Int)
    ssa_uses = zeros(Int, nssas)
    data = Int[]
    complete = false
    return TwoPhaseDefUseMap(ssa_uses, data, complete)
end
```
-/
def TPDUM.new (nssas : Nat) : TPDUM := ⟨Array.replicate nssas 0, #[], false⟩

/-- The loop of `complete!`: the first index of each range, and the total. -/
def completeStarts (cumsum : Int) : List Int → List Int × Int
  | [] => ([], cumsum)
  | c :: cs => let (starts, total) := completeStarts (cumsum + c) cs; ((cumsum + 1) :: starts, total)

/-- `complete!(tpdum)`. A negative total would make `resize!` throw.

Julia source: Compiler/src/inferencestate.jl:116-126 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function complete!(tpdum::TwoPhaseDefUseMap)
    cumsum = 0
    for i = 1:length(tpdum.ssa_uses)
        this_val = cumsum + 1
        cumsum += tpdum.ssa_uses[i]
        tpdum.ssa_uses[i] = this_val
    end
    resize!(tpdum.data, cumsum)
    fill!(tpdum.data, 0)
    tpdum.complete = true
end
```
-/
def TPDUM.complete! (t : TPDUM) : JM TPDUM := do
  let (starts, cumsum) := completeStarts 0 t.ssaUses.toList
  if cumsum < 0 then throw "julia:ArgumentError"
  return ⟨starts.toArray, Array.replicate cumsum.toNat 0, true⟩

/-- `count!(tpdum, arg)`

Julia source: Compiler/src/inferencestate.jl:135-138 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function count!(tpdum::TwoPhaseDefUseMap, arg::SSAValue)
    @assert !tpdum.complete
    tpdum.ssa_uses[arg.id] += 1
end
```
-/
def TPDUM.count! (t : TPDUM) (arg : Int) : JM TPDUM := do
  if t.complete then throw "julia:AssertionError"
  return { t with ssaUses := ← aset t.ssaUses arg ((← aget t.ssaUses arg) + 1) }

/-- The `range` that `kill_def_use!` and `getindex` compute for `def`. -/
def TPDUM.range (t : TPDUM) (d : Int) : JM (Int × Int) := do
  let first ← aget t.ssaUses d
  let last ← if d == t.ssaUses.size then pure (t.data.size : Int)
    else (fun x => x - 1) <$> aget t.ssaUses (d + 1)
  return (first, last)

/-- `findfirst(idx->data[idx] == use, range)`, as the index into `data`. -/
def findUse (data : Array Int) (use : Int) : List Int → JM (Option Int)
  | [] => pure none
  | i :: is => do if (← aget data i) == use then return some i else findUse data use is

/-- The `while idx < lastindex(range)` loop of `kill_def_use!`. `lastindex(range)` is the length
of the range, not its last element, which is how Julia compares it with an index into `data`. -/
def shiftUses (last : Int) : Nat → Int → Array Int → JM (Int × Array Int)
  | 0, idx, data => if idx < last then outOfBudget else pure (idx, data)
  | fuel + 1, idx, data =>
    if idx < last then do
      let ndata ← aget data (idx + 1)
      if ndata == 0 then return (idx, data)
      shiftUses last fuel (idx + 1) (← aset data idx ndata)
    else pure (idx, data)

/-- `kill_def_use!(tpdum, def, use)`

Julia source: Compiler/src/inferencestate.jl:140-157 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function kill_def_use!(tpdum::TwoPhaseDefUseMap, def::Int, use::Int)
    if !tpdum.complete
        tpdum.ssa_uses[def] -= 1
    else
        range = tpdum.ssa_uses[def]:(def == length(tpdum.ssa_uses) ? length(tpdum.data) : (tpdum.ssa_uses[def + 1] - 1))
        # TODO: Sorted
        useidx = findfirst(idx->tpdum.data[idx] == use, range)
        @assert useidx !== nothing
        idx = range[useidx]
        while idx < lastindex(range)
            ndata = tpdum.data[idx+1]
            ndata == 0 && break
            tpdum.data[idx] = ndata
            idx += 1
        end
        tpdum.data[idx] = 0
    end
end
```
-/
def TPDUM.kill! (t : TPDUM) (d use : Int) : JM TPDUM := do
  if !t.complete then
    return { t with ssaUses := ← aset t.ssaUses d ((← aget t.ssaUses d) - 1) }
  let (first, last) ← t.range d
  match ← findUse t.data use (irange first last) with
  | none => throw "julia:AssertionError"
  | some idx =>
    let lastindex := ((irange first last).length : Int)
    let (idx, data) ← shiftUses lastindex t.data.size idx t.data
    return { t with data := ← aset data idx 0 }

/-- The loop of `getindex(tpdum, idx)`: the number of leading non-zero entries. -/
def countUses (data : Array Int) : List Int → JM Int
  | [] => pure 0
  | i :: is => do if (← aget data i) == 0 then return 0 else return (← countUses data is) + 1

/-- `getindex(tpdum, idx)`

Julia source: Compiler/src/inferencestate.jl:161-171 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function getindex(tpdum::TwoPhaseDefUseMap, idx::Int)
    @assert tpdum.complete
    range = tpdum.ssa_uses[idx]:(idx == length(tpdum.ssa_uses) ? length(tpdum.data) : (tpdum.ssa_uses[idx + 1] - 1))
    # TODO: Make logarithmic
    nelems = 0
    for i in range
        tpdum.data[i] == 0 && break
        nelems += 1
    end
    return TwoPhaseVectorView(tpdum.data, nelems, range)
end
```
-/
def TPDUM.getindex (t : TPDUM) (idx : Int) : JM TPView := do
  if !t.complete then throw "julia:AssertionError"
  let (first, last) ← t.range idx
  return ⟨t.data, ← countUses t.data (irange first last), first⟩

/-- `push!(tpdum[def], use)`, the call of `populate_def_use_map!`
(`Compiler/src/ssair/irinterp.jl:348`). -/
def TPDUM.push (t : TPDUM) (d use : Int) : JM TPDUM := do
  return { t with data := (← (← t.getindex d).push use).data }

/-- The elements of the view `tpdum[def]`, as iteration gives them. -/
def TPDUM.uses (t : TPDUM) (d : Int) : JM (List Int) := do
  let v ← t.getindex d
  (irange 1 v.count).mapM v.getindex

end JuliaLean.Compiler.inferencestate
