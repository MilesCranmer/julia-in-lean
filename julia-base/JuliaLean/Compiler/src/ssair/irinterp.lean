import JuliaLean.Compiler.src.inferencestate
import JuliaLean.Compiler.src.ssair.IRCode
import JuliaLean.Compiler.src.ssair.tarjan

/-!
Model of `Compiler/src/ssair/irinterp.jl` at 66a914b83c971861d1ff169732955a965a517586: semi-concrete
evaluation. It runs abstract interpretation again over optimized IR, with better argument types.
The pieces of `Compiler/src/inferencestate.jl` it uses (`TwoPhaseDefUseMap`,
`BitSetBoundedMinPrioritySet`) are in `JuliaLean/Compiler/src/inferencestate.lean`, the reachability
update in `JuliaLean/Compiler/src/ssair/tarjan.lean`, and the IR in
`JuliaLean/Compiler/src/ssair/IRCode.lean`.

Modelling choices:

* The lattice and the transfer function of a statement are a parameter, `Interp`. `Interp.call`
  gives the type of an expression from the types of its operands, and the flags of its effects. What
  is modelled is the order of the visits, the def-use map, the flags and the changes to the CFG.
* `Interp.call` throws `julia:ErrorException` for an expression that `reprocess_instruction!` does
  not handle. `headAction` lists the heads it handles.
* `kill_edge!` makes a log of its callbacks (see `tarjan.lean`). `IRSV.killEdge` runs them in that
  order. The one thing `update_phi!` reads of the CFG is whether `to` has predecessors, which is
  computed for the time of the call.
* `:invoke` and `concrete_eval_invoke`, `curridx`, call infos, worlds, edges, the call stack, line
  numbers and `LimitedAccuracy` are left out.
* `REFINED` on a `GotoNode` would make Julia replace it by a constant. No pass sets it there, and the
  model throws `unmodelled`.
* The loop of phase 2 takes fuel, because it can run forever. Running out is `outOfBudget`.
-/

namespace JuliaLean.Compiler.ssair.irinterp

open JuliaLean.Compiler.Optimize hiding Stmt
open JuliaLean.Compiler.inferencestate
open JuliaLean.Compiler.ssair.IR

/-- The lattice (`tmerge`, `⊑`, `tmeet` of `typeinf_lattice(interp)`), and
`abstract_eval_statement_expr` as the type and `flags_for_effects(effects)`. `isCall f` says whether
an `Expr` with this head and callee is a `:call`. -/
structure Interp where
  call : Int → List Ty → JM (Ty × UInt32)
  isCall : Int → Bool
  tmerge : Ty → Ty → Ty
  le : Ty → Ty → Bool
  tmeet : Ty → Ty → Ty

/-- What the modelled code uses of `IRInterpretationState`. `reach` is the field `reachability` of
the `LazyCFGReachability`, `none` before the first `get!`. `ssaRefined` is a `BitSet`, as the sorted
list of its elements.

Julia source: Compiler/src/inferencestate.jl:463-481 @ 66a914b83c971861d1ff169732955a965a517586
```julia
mutable struct IRInterpretationState{I<:AbstractInterpreter}
    const spec_info::SpecInfo
    const ir::IRCode
    const mi::MethodInstance
    valid_worlds::WorldRange
    curridx::Int
    time_caches::Float64
    time_paused::UInt64
    const argtypes_refined::Vector{Bool}
    const sptypes::Vector{VarState}
    const tpdum::TwoPhaseDefUseMap
    const ssa_refined::BitSet
    const lazyreachability::LazyCFGReachability
    const tasks::Vector{WorkThunk}
    const edges::Vector{Any}
    callstack::Vector{Union{InferenceState{I},IRInterpretationState{I}}}
    frameid::Int
    parentid::Int
    interp::AbstractInterpreter # see comment on `InferenceState.interp`
```
-/
structure IRSV where
  ir : IRCode
  argtypesRefined : Array Bool
  tpdum : TPDUM
  ssaRefined : List Int
  reach : Option CFGReachability

/-- The part of the constructor that sets the modelled fields, for a `mi` of a `Method`.

Julia source: Compiler/src/inferencestate.jl:487-502 @ 66a914b83c971861d1ff169732955a965a517586
```julia
        curridx = 1
        given_argtypes = Vector{Any}(undef, length(argtypes))
        for i = 1:length(given_argtypes)
            given_argtypes[i] = widenslotwrapper(argtypes[i])
        end
        if isa(mi.def, Method)
            argtypes_refined = Bool[!⊑(optimizer_lattice(interp), ir.argtypes[i], given_argtypes[i])
                for i = 1:length(given_argtypes)]
        else
            argtypes_refined = Bool[false for _ = 1:length(given_argtypes)]
        end
        empty!(ir.argtypes)
        append!(ir.argtypes, given_argtypes)
        tpdum = TwoPhaseDefUseMap(length(ir.stmts))
        ssa_refined = BitSet()
        lazyreachability = LazyCFGReachability(ir)
```
`widenslotwrapper` does nothing on the types of the model. -/
def IRSV.new (I : Interp) (ir : IRCode) (given : Array Ty) : JM IRSV := do
  let refined ← (List.range given.size).mapM fun (i : Nat) => do
    return !(I.le (← aget ir.argtypes (i + 1)) (← aget given (i + 1)))
  return ⟨{ ir with argtypes := given }, refined.toArray, TPDUM.new ir.stmts.size, [], none⟩

def Ty.widenconst : Ty → Ty
  | .const v => v.typeof
  | t => t

/-- `maybe_extract_const_bool(t)` on types without `Conditional`. -/
def constBool : Ty → Option Bool
  | .const (.bool b) => some b
  | _ => none

/-! ## Killing blocks and edges -/

/-- `kill_block!(ir, bb)`

Julia source: Compiler/src/ssair/irinterp.jl:98-109 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function kill_block!(ir::IRCode, bb::Int)
    # Kill the entire block
    stmts = ir.cfg.blocks[bb].stmts
    for bidx = stmts
        inst = ir[SSAValue(bidx)]
        inst[:stmt] = nothing
        inst[:type] = Bottom
        inst[:flag] = IR_FLAGS_REMOVABLE
    end
    ir[SSAValue(last(stmts))][:stmt] = ReturnNode()
    return
end
```
-/
def killBlock (ir : IRCode) (bb : Int) : JM IRCode := do
  let b ← aget ir.cfg.blocks bb
  let ir ← (irange b.first b.last).foldlM (fun (ir : IRCode) i => ir.modify i fun inst =>
    { inst with stmt := .nothing, ty := .bottom, flag := IR_FLAGS_REMOVABLE }) ir
  ir.modify b.last fun inst => { inst with stmt := .ret none }

/-- The loop over the statements of `update_phi!`. -/
def updatePhis (frm : Int) : List Int → IRSV → JM IRSV
  | [], s => pure s
  | sidx :: rest, s => do
    let stmt := (← s.ir.get sidx).stmt
    if !stmt.isValidPhiblock then return s
    match stmt with
    | .phi edges values =>
      match edges.findIdx? (· == frm) with
      | some eidx =>
        let ir ← s.ir.modify sidx fun inst =>
          { inst with stmt := .phi (edges.eraseIdx eidx) (values.eraseIdx eidx) }
        updatePhis frm rest { s with ir, ssaRefined := bitsetInsert sidx s.ssaRefined }
      | none => updatePhis frm rest s
    | _ => updatePhis frm rest s

/-- `update_phi!(irsv, from, to)`. `noPreds` is `length(ir.cfg.blocks[to].preds) == 0`.

Julia source: Compiler/src/ssair/irinterp.jl:112-131 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function update_phi!(irsv::IRInterpretationState, from::Int, to::Int)
    ir = irsv.ir
    if length(ir.cfg.blocks[to].preds) == 0
        kill_block!(ir, to)
    end
    for sidx = ir.cfg.blocks[to].stmts
        stmt = ir[SSAValue(sidx)][:stmt]
        # irinterp may already have replaced an earlier `PhiNode` by its constant value
        is_valid_phiblock_stmt(stmt) || break
        isa(stmt, PhiNode) || continue
        for (eidx, edge) in enumerate(stmt.edges)
            if edge == from
                deleteat!(stmt.edges, eidx)
                deleteat!(stmt.values, eidx)
                push!(irsv.ssa_refined, sidx)
                break
            end
        end
    end
end
```
-/
def updatePhi (s : IRSV) (noPreds : Bool) (frm to : Int) : JM IRSV := do
  let s ← if noPreds then (fun ir => { s with ir }) <$> killBlock s.ir to else pure s
  let b ← aget s.ir.cfg.blocks to
  updatePhis frm (irange b.first b.last) s

/-- The callbacks of `kill_edge!(…, frm, to, …)` in order. `preds` are the blocks before the call,
and `dead` the blocks whose callback already came. All edges out of those are gone. -/
def runKillLog (preds : Blocks) (frm to : Int) : List KillEvent → List Int → IRSV → JM IRSV
  | [], _, s => pure s
  | .block b :: rest, dead, s => do
    let ir ← killBlock s.ir b
    runKillLog preds frm to rest (b :: dead) { s with ir }
  | .edge f t :: rest, dead, s => do
    let noPreds := (← aget preds t).preds.all fun p => dead.contains p || (p == frm && t == to)
    runKillLog preds frm to rest dead (← updatePhi s noPreds f t)

/-- `get!(x::LazyCFGReachability)`

Julia source: Compiler/src/inferencestate.jl:178-182 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function get!(x::LazyCFGReachability)
    isdefined(x, :reachability) && return x.reachability
    domtree = construct_domtree(x.ir)
    return x.reachability = CFGReachability(x.ir.cfg, domtree)
end
```
-/
def IRSV.getReach (s : IRSV) : JM CFGReachability :=
  match s.reach with
  | some r => pure r
  | none => do
    let blocks := s.ir.cfg.domBlocks
    CFGReachability.new blocks (← constructDomtree blocks)

/-- The CFG with the predecessors and successors of `blocks`. -/
def withBlocks (cfg : SCFG) (blocks : Blocks) : SCFG :=
  { cfg with blocks := (cfg.blocks.zip blocks).map fun (sb, b) =>
      { sb with preds := b.preds, succs := b.succs } }

/-- `kill_edge!(irsv, from, to)`

Julia source: Compiler/src/ssair/irinterp.jl:150-153 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function kill_edge!(irsv::IRInterpretationState, from::Int, to::Int)
    kill_edge!(get!(irsv.lazyreachability), irsv.ir.cfg, from, to,
               update_phi!(irsv), kill_block!(irsv.ir))
end
```
-/
def IRSV.killEdge (s : IRSV) (frm to : Int) : JM IRSV := do
  let reach ← s.getReach
  let blocks := s.ir.cfg.domBlocks
  let k ← reachKillEdge! reach blocks frm to
  let s := { s with reach := some k.reach, ir := { s.ir with cfg := withBlocks s.ir.cfg k.blocks } }
  runKillLog blocks frm to k.log.toList [] s

/-- `kill_terminator_edges!(irsv, term_idx, bb)`

Julia source: Compiler/src/ssair/irinterp.jl:134-148 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function kill_terminator_edges!(irsv::IRInterpretationState, term_idx::Int, bb::Int=block_for_inst(irsv.ir, term_idx))
    ir = irsv.ir
    stmt = ir[SSAValue(term_idx)][:stmt]
    if isa(stmt, GotoIfNot)
        kill_edge!(irsv, bb, stmt.dest)
        kill_edge!(irsv, bb, bb+1)
    elseif isa(stmt, GotoNode)
        kill_edge!(irsv, bb, stmt.label)
    elseif isa(stmt, ReturnNode)
        # Nothing to do
    else
        @assert !isa(stmt, EnterNode)
        kill_edge!(irsv, bb, bb+1)
    end
end
```
-/
def IRSV.killTerminatorEdges (s : IRSV) (termIdx bb : Int) : JM IRSV := do
  match (← s.ir.get termIdx).stmt with
  | .gotoifnot _ dest => do
    let s ← s.killEdge bb dest
    s.killEdge bb (bb + 1)
  | .goto label => s.killEdge bb label
  | .ret _ => pure s
  | .enter .. => throw "julia:AssertionError"
  | _ => s.killEdge bb (bb + 1)

/-! ## `reprocess_instruction!` -/

/-- What `reprocess_instruction!` does with an `Expr`. -/
inductive HeadAction where
  | infer
  | invoke
  | undefCheck
  | keep
  | error
  deriving Repr, BEq, DecidableEq

/-- The head test of `reprocess_instruction!`. `Interp.call` stands for `infer` and `invoke`, and
throws for `error`.

Julia source: Compiler/src/ssair/irinterp.jl:184-230 @ 66a914b83c971861d1ff169732955a965a517586
```julia
        if (head === :call || head === :foreigncall || head === :foreignglobal || head === :new || head === :splatnew ||
            head === :static_parameter || head === :isdefined || head === :boundscheck)
            @assert isempty(irsv.tasks) # TODO: this whole function needs to be converted to a stackless design to be a valid AbsIntState, but this should work here for now
            result = abstract_eval_statement_expr(interp, stmt, StatementState(nothing, false), irsv)
            reverse!(irsv.tasks)
            while true
                if length(irsv.callstack) > irsv.frameid
                    typeinf(interp, irsv.callstack[irsv.frameid + 1])
                elseif !doworkloop(interp, irsv)
                    break
                end
            end
            @assert length(irsv.callstack) == irsv.frameid && isempty(irsv.tasks)
            result isa Future && (result = result[])
            (; rt, effects) = result
            add_flag!(inst, flags_for_effects(effects))
        elseif head === :invoke  # COMBAK: || head === :invoke_modifyfield (similar to call, but for args[2:end])
            rt, (nothrow, noub) = abstract_eval_invoke_inst(interp, inst, irsv)
            if nothrow
                add_flag!(inst, IR_FLAG_NOTHROW)
            end
            if noub
                add_flag!(inst, IR_FLAG_NOUB)
            end
        elseif head === :throw_undef_if_not
            condval = maybe_extract_const_bool(argextype(stmt.args[2], ir))
            condval isa Bool || return false
            if condval
                inst[:stmt] = nothing
                # We simplified the IR, but we did not update the type
                return false
            end
            rt = Union{}
        elseif head === :gc_preserve_begin ||
               head === :gc_preserve_end
            return false
        elseif head === :leave
            return false
        elseif head === :(=)
            # a store (which should be to a global at this point) is not refinable
            return false
        else
            Core.println(stmt)
            error("reprocess_instruction!: unhandled expression found")
        end
    elseif isa(stmt, PhiNode)
        rt = abstract_eval_phi_stmt(interp, stmt, idx, irsv)
```
-/
def headAction (head : String) : HeadAction :=
  if head == "call" || head == "foreigncall" || head == "foreignglobal" || head == "new" ||
      head == "splatnew" || head == "static_parameter" || head == "isdefined" ||
      head == "boundscheck" then .infer
  else if head == "invoke" then .invoke
  else if head == "throw_undef_if_not" then .undefCheck
  else if head == "gc_preserve_begin" || head == "gc_preserve_end" then .keep
  else if head == "leave" then .keep
  else if head == "=" then .keep
  else .error

def IRSV.modify (s : IRSV) (idx : Int) (f : Inst → Inst) : JM IRSV := do
  return { s with ir := ← s.ir.modify idx f }

def Inst.addFlag (inst : Inst) (flag : UInt32) : Inst := { inst with flag := inst.flag ||| flag }
def Inst.subFlag (inst : Inst) (flag : UInt32) : Inst := { inst with flag := inst.flag &&& ~~~flag }

/-- `abstract_eval_phi(interp, phi, …)` (Compiler/src/abstractinterpretation.jl:4052-4063):
unassigned values are skipped. -/
def evalPhi (I : Interp) (ir : IRCode) : Ty → List (Option Opnd) → JM Ty
  | rt, [] => pure rt
  | rt, none :: vs => evalPhi I ir rt vs
  | rt, some v :: vs => do evalPhi I ir (I.tmerge rt (← ir.argextype v)) vs

/-- The end of `reprocess_instruction!`, for the new type `rt`: update the type, and replace the
statement by its value if that is allowed. The result says whether the uses have to be visited.

Julia source: Compiler/src/ssair/irinterp.jl:248-271 @ 66a914b83c971861d1ff169732955a965a517586
```julia
    else
        rt = argextype(stmt, irsv.ir)
    end
    @assert !(rt isa LimitedAccuracy)
    if rt !== nothing
        if has_flag(inst, IR_FLAG_UNUSED)
            # Don't bother checking the type if we know it's unused
            if has_flag(inst, IR_FLAGS_REMOVABLE)
                inst[:stmt] = nothing
            end
            return false
        end
        if isa(rt, Const)
            inst[:type] = rt
            if is_inlineable_constant(rt.val) && has_flag(inst, IR_FLAGS_REMOVABLE)
                inst[:stmt] = quoted(rt.val)
            end
            return true
        elseif !⊑(typeinf_lattice(interp), inst[:type], rt)
            inst[:type] = rt
            return true
        end
    end
    return false
```
-/
def IRSV.refineType (I : Interp) (s : IRSV) (idx : Int) (rt : Ty) : JM (Bool × IRSV) := do
  let inst ← s.ir.get idx
  if hasFlag inst.flag IR_FLAG_UNUSED then
    if hasFlag inst.flag IR_FLAGS_REMOVABLE then
      return (false, ← s.modify idx fun inst => { inst with stmt := .nothing })
    return (false, s)
  match rt with
  | .const v =>
    let s ← s.modify idx fun inst => { inst with ty := rt }
    if v.inlineable && hasFlag inst.flag IR_FLAGS_REMOVABLE then
      return (true, ← s.modify idx fun inst => { inst with stmt := .val (.lit v) })
    return (true, s)
  | _ =>
    if !(I.le inst.ty rt) then return (true, ← s.modify idx fun inst => { inst with ty := rt })
    return (false, s)

/-- `reprocess_instruction!(interp, inst, idx, bb, irsv)`. The end of the function is
`IRSV.refineType`, and the test of the head of an `Expr` is `headAction`.

Julia source: Compiler/src/ssair/irinterp.jl:155-183 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function reprocess_instruction!(interp::AbstractInterpreter, inst::Instruction, idx::Int,
                                bb::Union{Int,Nothing}, irsv::IRInterpretationState)
    ir = irsv.ir
    stmt = inst[:stmt]
    if isa(stmt, GotoIfNot)
        cond = stmt.cond
        condval = maybe_extract_const_bool(argextype(cond, ir))
        if condval isa Bool
            if isa(cond, SSAValue)
                kill_def_use!(irsv.tpdum, cond, idx)
            end
            if bb === nothing
                bb = block_for_inst(ir, idx)
            end
            add_flag!(inst, IR_FLAG_NOTHROW)
            if condval
                inst[:stmt] = nothing
                kill_edge!(irsv, bb, stmt.dest)
            else
                inst[:stmt] = GotoNode(stmt.dest)
                kill_edge!(irsv, bb, bb+1)
            end
            return true
        end
        return false
    end
    rt = nothing
    if isa(stmt, Expr)
        head = stmt.head
```
-/
def IRSV.reprocess (I : Interp) (s : IRSV) (idx : Int) (bb : Option Int) : JM (Bool × IRSV) := do
  let inst ← s.ir.get idx
  match inst.stmt with
  | .gotoifnot cond dest =>
    match constBool (← s.ir.argextype cond) with
    | some condval => do
      let s ← match cond with
        | .ssa d => (fun tpdum => { s with tpdum }) <$> s.tpdum.kill! d idx
        | _ => pure s
      let bb ← match bb with
        | some bb => pure bb
        | none => s.ir.blockForInst idx
      let s ← s.modify idx (Inst.addFlag · IR_FLAG_NOTHROW)
      if condval then
        let s ← s.modify idx fun inst => { inst with stmt := .nothing }
        return (true, ← s.killEdge bb dest)
      else
        let s ← s.modify idx fun inst => { inst with stmt := .goto dest }
        return (true, ← s.killEdge bb (bb + 1))
    | none => return (false, s)
  | .expr f args => do
    let (rt, flags) ← I.call f (← args.mapM s.ir.argextype)
    let s ← s.modify idx (Inst.addFlag · flags)
    s.refineType I idx rt
  | .throwUndefIfNot cond => do
    match constBool (← s.ir.argextype cond) with
    | none => return (false, s)
    | some true => return (false, ← s.modify idx fun inst => { inst with stmt := .nothing })
    | some false => s.refineType I idx .bottom
  | .leave _ => return (false, s)
  | .phi _ values => do s.refineType I idx (← evalPhi I s.ir .bottom values)
  | .upsilon (some v) => do s.refineType I idx (← s.ir.argextype v)
  | .upsilon none => throw "julia:UndefRefError"
  | .phic _ | .enter .. | .ret _ => return (false, s)
  | .pi v typ => do s.refineType I idx (I.tmeet (← s.ir.argextype v) (Ty.widenconst typ))
  | .val v => do
    if inst.stmt.isNothing then return (false, s)
    s.refineType I idx (← s.ir.argextype v)
  | .goto _ => throw "unmodelled: a refined GotoNode"

/-! ## `BBScanner` -/

/-- `struct BBScanner`, without the `ir`.

Julia source: Compiler/src/ssair/irinterp.jl:274-278 @ 66a914b83c971861d1ff169732955a965a517586
```julia
struct BBScanner
    ir::IRCode
    bb_ip::BitSetBoundedMinPrioritySet
    scanned::BitSet # blocks already visited by `scan!`
end
```
-/
structure BBScanner where
  bbIp : BSBMP
  scanned : List Int
  deriving Repr, BEq, DecidableEq

/-- `BBScanner(ir)`

Julia source: Compiler/src/ssair/irinterp.jl:280-285 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function BBScanner(ir::IRCode)
    bbs = ir.cfg.blocks
    bb_ip = BitSetBoundedMinPrioritySet(length(bbs))
    push!(bb_ip, 1)
    return BBScanner(ir, bb_ip, BitSet())
end
```
-/
def BBScanner.new (nblocks : Nat) : BBScanner := ⟨(BSBMP.new nblocks).push 1, []⟩

/-- `restart!(scanner)`

Julia source: Compiler/src/ssair/irinterp.jl:287-291 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function restart!(scanner::BBScanner)
    empty!(scanner.scanned)
    push!(scanner.bb_ip, 1)
    return scanner
end
```
-/
def BBScanner.restart (sc : BBScanner) : BBScanner := ⟨sc.bbIp.push 1, []⟩

/-- `scanned_or_enqueue!(scanner, succ)`

Julia source: Compiler/src/ssair/irinterp.jl:294-298 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function scanned_or_enqueue!(scanner::BBScanner, succ::Int)
    succ in scanner.scanned && return true
    push!(scanner.bb_ip, succ)
    return false
end
```
-/
def BBScanner.scannedOrEnqueue (sc : BBScanner) (succ : Int) : Bool × BBScanner :=
  if sc.scanned.contains succ then (true, sc) else (false, { sc with bbIp := sc.bbIp.push succ })

/-- The blocks `process_terminator!` looks at, in order. -/
def termSuccs (stmt : Stmt) (bb : Int) : List Int :=
  match stmt with
  | .ret _ => []
  | .goto label => [label]
  | .gotoifnot _ dest => [dest, bb + 1]
  | .enter dest _ => if dest != 0 then [dest, bb + 1] else [bb + 1]
  | _ => [bb + 1]

/-- `scanned_or_enqueue!` for each block of a list, with `|=` of the results. -/
def BBScanner.enqueueAll : BBScanner → List Int → Bool × BBScanner
  | sc, [] => (false, sc)
  | sc, succ :: succs =>
    let (b, sc) := sc.scannedOrEnqueue succ
    let (b', sc) := sc.enqueueAll succs
    (b || b', sc)

/-- `process_terminator!(stmt, bb, scanner)`. The cases for the statement are `termSuccs`.

Julia source: Compiler/src/ssair/irinterp.jl:300-323 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Enqueue the not-yet-scanned successors of `bb`. Returns whether any successor
# had already been scanned, i.e., whether control can flow back to a block that
# `scan!` has already processed.
function process_terminator!(@nospecialize(stmt), bb::Int, scanner::BBScanner)
    if isa(stmt, ReturnNode)
        return false
    elseif isa(stmt, GotoNode)
        return scanned_or_enqueue!(scanner, stmt.label)
    elseif isa(stmt, GotoIfNot)
        backedge = scanned_or_enqueue!(scanner, stmt.dest)
        backedge |= scanned_or_enqueue!(scanner, bb+1)
        return backedge
    elseif isa(stmt, EnterNode)
        dest = stmt.catch_dest
        backedge = false
        if dest ≠ 0
            backedge |= scanned_or_enqueue!(scanner, dest)
        end
        backedge |= scanned_or_enqueue!(scanner, bb+1)
        return backedge
    else
        return scanned_or_enqueue!(scanner, bb+1)
    end
end
```
-/
def BBScanner.processTerminator (sc : BBScanner) (stmt : Stmt) (bb : Int) : Bool × BBScanner :=
  sc.enqueueAll (termSuccs stmt bb)

/-- How the loop over the statements of a block ends: `return true`, `return false`, or on to the
next block. -/
inductive ScanEnd where
  | ret (b : Bool)
  | next
  deriving Repr, BEq, DecidableEq

section
variable {σ : Type} (irOf : σ → IRCode) (callback : (idx lstmt bb : Int) → σ → JM (Option Bool × σ))
  (forwardsOnly : Bool)

/-- The loop over the statements of a block in `scan!`. -/
def scanStmts (bb lstmt : Int) : List Int → BBScanner → σ → JM (ScanEnd × BBScanner × σ)
  | [], sc, s => pure (.next, sc, s)
  | idx :: rest, sc, s => do
    match ← callback idx lstmt bb s with
    | (none, s) => return (.ret true, sc, s)
    | (some false, s) => return (.next, sc, s)
    | (some true, s) =>
      if idx == lstmt then
        let (back, sc) := sc.processTerminator (← (irOf s).get idx).stmt bb
        if back && forwardsOnly then return (.ret false, sc, s)
        scanStmts bb lstmt rest sc s
      else scanStmts bb lstmt rest sc s

/-- `scan!(callback, scanner, forwards_only)`. The callback threads a state that holds the IR.

Julia source: Compiler/src/ssair/irinterp.jl:325-342 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function scan!(callback, scanner::BBScanner, forwards_only::Bool)
    (; bb_ip, ir, scanned) = scanner
    bbs = ir.cfg.blocks
    while !isempty(bb_ip)
        bb = popfirst!(bb_ip)
        push!(scanned, bb)
        stmts = bbs[bb].stmts
        lstmt = last(stmts)
        for idx = stmts
            inst = ir[SSAValue(idx)]
            ret = callback(inst, lstmt, bb)
            ret === nothing && return true
            ret::Bool || break
            idx == lstmt && process_terminator!(inst[:stmt], bb, scanner) && forwards_only && return false
        end
    end
    return true
end
```
-/
def scan : Nat → BBScanner → σ → JM (Bool × BBScanner × σ)
  | 0, _, _ => outOfBudget
  | fuel + 1, sc, s => do
    let (empty, bbIp) ← sc.bbIp.isempty
    if empty then return (true, { sc with bbIp }, s)
    let (bb, bbIp) ← bbIp.popfirst
    let sc : BBScanner := ⟨bbIp, bitsetInsert bb sc.scanned⟩
    let b ← aget (irOf s).cfg.blocks bb
    match ← scanStmts irOf callback forwardsOnly bb b.last (irange b.first b.last) sc s with
    | (.ret r, sc, s) => return (r, sc, s)
    | (.next, sc, s) => scan fuel sc s

end

/-- Enough fuel for `scan`. A block can come back once for every block that is popped later
(`compiler-irinterp-scan-once`). -/
def scanFuel (ir : IRCode) : Nat := 2 * (ir.cfg.blocks.size + 1) * (ir.cfg.blocks.size + 1)

/-- The callback of `populate_def_use_map!`. -/
def populateStep (idx _lstmt _bb : Int) (s : IRSV) : JM (Option Bool × IRSV) := do
  let tpdum ← (← s.ir.get idx).stmt.ops.foldlM (fun (t : TPDUM) v => match v with
    | .ssa d => t.push d idx
    | _ => pure t) s.tpdum
  return (some true, { s with tpdum })

/-- `populate_def_use_map!(tpdum, scanner)`

Julia source: Compiler/src/ssair/irinterp.jl:344-354 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function populate_def_use_map!(tpdum::TwoPhaseDefUseMap, scanner::BBScanner)
    scan!(scanner, false) do inst::Instruction, lstmt::Int, bb::Int
        for ur in userefs(inst[:stmt])
            val = ur[]
            if isa(val, SSAValue)
                push!(tpdum[val.id], inst.idx)
            end
        end
        return true
    end
end
```
-/
def populateDefUseMap (sc : BBScanner) (s : IRSV) : JM IRSV := do
  return (← scan IRSV.ir populateStep false (scanFuel s.ir) sc s).2.2

/-- `is_all_const_call(stmt, interp, irsv)`

Julia source: Compiler/src/ssair/irinterp.jl:358-365 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function is_all_const_call(@nospecialize(stmt), interp::AbstractInterpreter, irsv::IRInterpretationState)
    isexpr(stmt, :call) || return false
    @inbounds for i = 2:length(stmt.args)
        argtype = abstract_eval_value(interp, stmt.args[i], StatementState(nothing, false), irsv)
        is_const_argtype(argtype) || return false
    end
    return true
end
```
-/
def isAllConstCall (I : Interp) (ir : IRCode) (stmt : Stmt) : JM Bool :=
  match stmt with
  | .expr f args => if I.isCall f then go args else pure false
  | _ => pure false
where
  go : List Opnd → JM Bool
    | [] => pure true
    | v :: vs => do
      match ← ir.argextype v with
      | .const _ => go vs
      | _ => pure false

/-! ## `ir_abstract_constant_propagation` -/

/-- The state of the two scans: `irsv`, `stmt_ip` (used in the second scan) and `all_rets`. -/
structure ScanState where
  sv : IRSV
  stmtIp : BSBMP
  rets : List Int

def checkRet (stmt : Stmt) (idx : Int) (rets : List Int) : List Int :=
  match stmt with
  | .ret (some _) => rets ++ [idx]
  | _ => rets

/-- The first loop over `userefs(stmt)`: whether a use is refined, and `count!`. -/
def countUses1 (s : IRSV) : List Opnd → TPDUM → Bool → JM (TPDUM × Bool)
  | [], t, r => pure (t, r)
  | .arg n :: vs, t, r => do countUses1 s vs t (r || (← aget s.argtypesRefined n))
  | .ssa d :: vs, t, r => do countUses1 s vs (← t.count! d) (r || s.ssaRefined.contains d)
  | _ :: vs, t, r => countUses1 s vs t r

/-- The first half of the callback of the first scan: take `IR_FLAG_REFINED` off, count the uses,
and see whether an operand or the statement itself is refined. -/
def fastEnter (I : Interp) (idx : Int) (inst : Inst) (s : IRSV) : JM (Bool × IRSV) := do
  let (s, anyRefined) ← if hasFlag inst.flag IR_FLAG_REFINED then
      pure (← s.modify idx (Inst.subFlag · IR_FLAG_REFINED), true)
    else pure (s, ← isAllConstCall I s.ir inst.stmt)
  let (tpdum, anyRefined) ← countUses1 s inst.stmt.ops s.tpdum anyRefined
  if inst.stmt.isPhi && s.ssaRefined.contains idx then
    return (true, { s with tpdum, ssaRefined := s.ssaRefined.erase idx })
  return (anyRefined, { s with tpdum })

/-- The end of the callback of the first scan, for a statement that does not return: the rest of the
block is not reached. -/
def IRSV.stopBlock (s : IRSV) (idx lstmt bb : Int) : JM IRSV := do
  let s ← s.killTerminatorEdges lstmt bb
  if idx == lstmt then return s
  let s ← (irange (idx + 1) (lstmt - 1)).foldlM (fun (s : IRSV) idx2 =>
    s.modify idx2 fun inst => { inst with stmt := .nothing }) s
  s.modify lstmt fun inst => { inst with stmt := .ret none }

/-- `isa(stmt, PhiNode) || stmt === nothing || isterminator(stmt)` -/
def isTerminatorOrPhi (stmt : Stmt) : Bool := stmt.isPhi || stmt.isNothing || stmt.isTerminator

/-- The part of the callback of the first scan after `reprocess_instruction!`, which returned `r`.
The result says whether the scan of the block goes on. -/
def fastLeave (ext : Option (List Int)) (idx lstmt bb : Int) (inst : Inst) (r : Bool) (s : IRSV) :
    JM (Bool × IRSV) := do
  let (typ, s) ← if r || (ext.getD []).contains idx then
      pure ((← s.ir.get idx).ty, { s with ssaRefined := bitsetInsert idx s.ssaRefined })
    else pure (inst.ty, s)
  if typ == .bottom && !isTerminatorOrPhi inst.stmt then return (false, ← s.stopBlock idx lstmt bb)
  return (true, s)

/-- The callback of the first scan ("Fast path").

Julia source: Compiler/src/ssair/irinterp.jl:383-432 @ 66a914b83c971861d1ff169732955a965a517586
```julia
        irsv.curridx = idx
        stmt = inst[:stmt]
        typ = inst[:type]
        flag = inst[:flag]
        any_refined = false
        if has_flag(flag, IR_FLAG_REFINED)
            any_refined = true
            sub_flag!(inst, IR_FLAG_REFINED)
        elseif is_all_const_call(stmt, interp, irsv)
            # force reinference on calls with all constant arguments
            any_refined = true
        end
        for ur in userefs(stmt)
            val = ur[]
            if isa(val, Argument)
                any_refined |= irsv.argtypes_refined[val.n]
            elseif isa(val, SSAValue)
                any_refined |= val.id in ssa_refined
                count!(tpdum, val)
            end
        end
        if isa(stmt, PhiNode) && idx in ssa_refined
            any_refined = true
            delete!(ssa_refined, idx)
        end
        check_ret!(stmt, idx)
        is_terminator_or_phi = (isa(stmt, PhiNode) || stmt === nothing || isterminator(stmt))
        if typ === Bottom && !(idx == lstmt && is_terminator_or_phi)
            return true
        end
        if (any_refined && reprocess_instruction!(interp, inst, idx, bb, irsv)) ||
            (externally_refined !== nothing && idx in externally_refined)
            push!(ssa_refined, idx)
            typ = inst[:type]
        end
        if typ === Bottom && !is_terminator_or_phi
            kill_terminator_edges!(irsv, lstmt, bb)
            if idx != lstmt
                for idx2 in (idx+1:lstmt-1)
                    ir[SSAValue(idx2)] = nothing
                end
                ir[SSAValue(lstmt)][:stmt] = ReturnNode()
            end
            return false
        end
        return true
    end

    if !completed_scan
        # Slow path
```
-/
def fastStep (I : Interp) (ext : Option (List Int)) (idx lstmt bb : Int) (st : ScanState) :
    JM (Option Bool × ScanState) := do
  let s := st.sv
  let inst ← s.ir.get idx
  let stmt := inst.stmt
  let (anyRefined, s) ← fastEnter I idx inst s
  let rets := checkRet stmt idx st.rets
  if inst.ty == .bottom && !(idx == lstmt && isTerminatorOrPhi stmt) then
    return (some true, { st with sv := s, rets })
  let (r, s) ← if anyRefined then s.reprocess I idx (some bb) else pure (false, s)
  let (go, s) ← fastLeave ext idx lstmt bb inst r s
  return (some go, { st with sv := s, rets })

/-- The loop over `userefs(stmt)` in the second scan. -/
def countUses2 (s : IRSV) (idx : Int) : List Opnd → TPDUM → BSBMP → JM (TPDUM × BSBMP)
  | [], t, ip => pure (t, ip)
  | .arg n :: vs, t, ip => do
    countUses2 s idx vs t (if ← aget s.argtypesRefined n then ip.push idx else ip)
  | .ssa d :: vs, t, ip => do countUses2 s idx vs (← t.count! d) ip
  | _ :: vs, t, ip => countUses2 s idx vs t ip

/-- The callback of the second scan ("Slow Path Phase 1.A").

Julia source: Compiler/src/ssair/irinterp.jl:439-459 @ 66a914b83c971861d1ff169732955a965a517586
```julia
            stmt = inst[:stmt]
            flag = inst[:flag]
            if has_flag(flag, IR_FLAG_REFINED)
                sub_flag!(inst, IR_FLAG_REFINED)
                push!(stmt_ip, idx)
            end
            check_ret!(stmt, idx)
            for ur in userefs(stmt)
                val = ur[]
                if isa(val, Argument)
                    if irsv.argtypes_refined[val.n]
                        push!(stmt_ip, idx)
                    end
                elseif isa(val, SSAValue)
                    count!(tpdum, val)
                end
            end
            return true
        end

        # Slow Path Phase 1.B: Assemble def-use map
```
-/
def slowStep (idx _lstmt _bb : Int) (st : ScanState) : JM (Option Bool × ScanState) := do
  let s := st.sv
  let inst ← s.ir.get idx
  let (s, stmtIp) ← if hasFlag inst.flag IR_FLAG_REFINED then
      pure (← s.modify idx (Inst.subFlag · IR_FLAG_REFINED), st.stmtIp.push idx)
    else pure (s, st.stmtIp)
  let (tpdum, stmtIp) ← countUses2 s idx inst.stmt.ops s.tpdum stmtIp
  return (some true, ⟨{ s with tpdum }, stmtIp, checkRet inst.stmt idx st.rets⟩)

/-- One step of the loop of phase 2: the new state, or `none` when `stmt_ip` is empty.

Julia source: Compiler/src/ssair/irinterp.jl:473-480 @ 66a914b83c971861d1ff169732955a965a517586
```julia
        while !isempty(stmt_ip)
            idx = popfirst!(stmt_ip)
            irsv.curridx = idx
            inst = ir[SSAValue(idx)]
            if reprocess_instruction!(interp, inst, idx, nothing, irsv)
                append!(stmt_ip, tpdum[idx])
            end
        end
```
-/
def convergeStep (I : Interp) (stmtIp : BSBMP) (s : IRSV) : JM (Option (BSBMP × IRSV)) := do
  let (empty, stmtIp) ← stmtIp.isempty
  if empty then return none
  let (idx, stmtIp) ← stmtIp.popfirst
  let (again, s) ← s.reprocess I idx none
  if again then return some (stmtIp.append (← s.tpdum.uses idx), s)
  return some (stmtIp, s)

def converge (I : Interp) : Nat → BSBMP → IRSV → JM IRSV
  | 0, stmtIp, s => do
    if (← stmtIp.isempty).1 then return s else outOfBudget
  | fuel + 1, stmtIp, s => do
    match ← convergeStep I stmtIp s with
    | none => return s
    | some (stmtIp, s) => converge I fuel stmtIp s

/-- The worklist that phase 2 starts with: the uses of the values that the first scan refined. -/
def seedUses (s : IRSV) (stmtIp : BSBMP) : JM BSBMP :=
  s.ssaRefined.foldlM (fun (ip : BSBMP) val => do
    return (← s.tpdum.uses val).foldl
      (fun ip use => if s.ssaRefined.contains use then ip else ip.push use) ip) stmtIp

/-- The slow path.

Julia source: Compiler/src/ssair/irinterp.jl:434-481 @ 66a914b83c971861d1ff169732955a965a517586
```julia

        # Slow Path Phase 1.A: Complete use scanning
        scan!(scanner, false) do inst::Instruction, lstmt::Int, bb::Int
            idx = inst.idx
            irsv.curridx = idx
            stmt = inst[:stmt]
            flag = inst[:flag]
            if has_flag(flag, IR_FLAG_REFINED)
                sub_flag!(inst, IR_FLAG_REFINED)
                push!(stmt_ip, idx)
            end
            check_ret!(stmt, idx)
            for ur in userefs(stmt)
                val = ur[]
                if isa(val, Argument)
                    if irsv.argtypes_refined[val.n]
                        push!(stmt_ip, idx)
                    end
                elseif isa(val, SSAValue)
                    count!(tpdum, val)
                end
            end
            return true
        end

        # Slow Path Phase 1.B: Assemble def-use map
        complete!(tpdum); restart!(scanner)
        populate_def_use_map!(tpdum, scanner)

        # Slow Path Phase 2: Use def-use map to converge cycles.
        # TODO: It would be possible to return to the fast path after converging
        #       each cycle, but that's somewhat complicated.
        for val in ssa_refined
            for use in tpdum[val]
                if !(use in ssa_refined)
                    push!(stmt_ip, use)
                end
            end
        end
        while !isempty(stmt_ip)
            idx = popfirst!(stmt_ip)
            irsv.curridx = idx
            inst = ir[SSAValue(idx)]
            if reprocess_instruction!(interp, inst, idx, nothing, irsv)
                append!(stmt_ip, tpdum[idx])
            end
        end
    end
```
-/
def slowPath (I : Interp) (fuel : Nat) (sc : BBScanner) (st : ScanState) : JM ScanState := do
  let st := { st with stmtIp := BSBMP.new st.sv.ir.stmts.size }
  let (_, sc, st) ← scan (·.sv.ir) slowStep false (scanFuel st.sv.ir) sc st
  let s := { st.sv with tpdum := ← st.sv.tpdum.complete! }
  let s ← populateDefUseMap sc.restart s
  let stmtIp ← seedUses s st.stmtIp
  return { st with sv := ← converge I fuel stmtIp s }

/-- The type of the returned value.

Julia source: Compiler/src/ssair/irinterp.jl:483-494 @ 66a914b83c971861d1ff169732955a965a517586
```julia
    ultimate_rt = Bottom
    for idx in all_rets
        bb = block_for_inst(ir.cfg, idx)
        if bb != 1 && length(ir.cfg.blocks[bb].preds) == 0
            # Could have discovered this block is dead after the initial scan
            continue
        end
        inst = ir[SSAValue(idx)][:stmt]::ReturnNode
        rt = argextype(inst.val, ir)
        ultimate_rt = tmerge(typeinf_lattice(interp), ultimate_rt, rt)
    end

```
-/
def ultimateRt (I : Interp) (ir : IRCode) : List Int → Ty → JM Ty
  | [], rt => pure rt
  | idx :: rest, rt => do
    let bb ← ir.blockForInst idx
    if bb != 1 && (← aget ir.cfg.blocks bb).preds.size == 0 then ultimateRt I ir rest rt
    else
      match (← ir.get idx).stmt with
      | .ret (some v) => do ultimateRt I ir rest (I.tmerge rt (← ir.argextype v))
      | .ret none => throw "julia:UndefRefError"
      | _ => throw "julia:TypeError"

/-- `nothrow` and `noub`: every statement but `nothing` has the flag.

Julia source: Compiler/src/ssair/irinterp.jl:496-507 @ 66a914b83c971861d1ff169732955a965a517586
```julia
    for idx = 1:length(ir.stmts)
        if ir[SSAValue(idx)][:stmt] === nothing
            # skip `nothing` statement, which might be inserted as a dummy node,
            # e.g. by `finish_current_bb!` without explicitly marking it as `:nothrow`
            continue
        end
        flag = ir[SSAValue(idx)][:flag]
        nothrow &= has_flag(flag, IR_FLAG_NOTHROW)
        noub &= has_flag(flag, IR_FLAG_NOUB)
        (nothrow | noub) || break
    end

```
-/
def allFlags (ir : IRCode) (flag : UInt32) : Bool :=
  ir.stmts.all fun inst => inst.stmt.isNothing || hasFlag inst.flag flag

structure Result where
  rt : Ty
  nothrow : Bool
  noub : Bool
  sv : IRSV

/-- `ir_abstract_constant_propagation(interp, irsv; externally_refined)`. The parts between are
`fastStep` and `slowPath`. `maybe_singleton_const` does nothing on the types of the model that a
return can have.

Julia source: Compiler/src/ssair/irinterp.jl:367-382 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function ir_abstract_constant_propagation(interp::AbstractInterpreter, irsv::IRInterpretationState;
        externally_refined::Union{Nothing,BitSet} = nothing)
    (; ir, tpdum, ssa_refined) = irsv

    @assert isempty(ir.new_nodes) "IRCode should be compacted before irinterp"

    all_rets = Int[]
    scanner = BBScanner(ir)

    check_ret!(@nospecialize(stmt), idx::Int) = isa(stmt, ReturnNode) && isdefined(stmt, :val) && push!(all_rets, idx)

    # Fast path: Scan both use counts and refinement in one single pass of
    #            of the instructions. In the absence of backedges, this will
    #            converge.
    completed_scan = scan!(scanner, true) do inst::Instruction, lstmt::Int, bb::Int
        idx = inst.idx
```
-/
def irAbstractConstantPropagation (I : Interp) (fuel : Nat) (sv : IRSV)
    (ext : Option (List Int) := none) : JM Result := do
  if !sv.ir.newNodes.isEmpty then throw "julia:AssertionError"
  let sc := BBScanner.new sv.ir.cfg.blocks.size
  let (completed, sc, st) ← scan (·.sv.ir) (fastStep I ext) true (scanFuel sv.ir) sc
    ⟨sv, BSBMP.new 0, []⟩
  let st ← if completed then pure st else slowPath I fuel sc st
  let ir := st.sv.ir
  return ⟨← ultimateRt I ir st.rets .bottom, allFlags ir IR_FLAG_NOTHROW, allFlags ir IR_FLAG_NOUB,
    st.sv⟩

/-! ## A small interpreter

Julia's lattice on `Any`, `Union{}`, `Int`, `Bool`, `Union{Bool,Int}` and their constants, and the
result of `abstract_eval_statement_expr` for seven calls. The difftest compares each of these
functions with Julia. On `Nothing` and on `Lit.big` they are not Julia's. -/

/-- `tmerge(typeinf_lattice(interp), a, b)`. -/
def tmergeTy (a b : Ty) : Ty :=
  if a == .bottom then b else if b == .bottom then a else if a == b then a
  else
    match Ty.widenconst a, Ty.widenconst b with
    | .int, .int => .int
    | .bool, .bool => .bool
    | .int, .bool | .bool, .int | .intBool, .int | .intBool, .bool | .int, .intBool
    | .bool, .intBool | .intBool, .intBool => .intBool
    | x, y => if x == y then x else .any

/-- `⊑(typeinf_lattice(interp), a, b)`. -/
def leTy (a b : Ty) : Bool :=
  if a == .bottom || b == .any || a == b then true
  else
    match b with
    | .const _ => false
    | .intBool => Ty.widenconst a == .int || Ty.widenconst a == .bool
    | _ => Ty.widenconst a == b

/-- `tmeet(typeinf_lattice(interp), a, b)` for a type `b` that is `Int` or `Bool`. -/
def tmeetTy (a b : Ty) : Ty :=
  if leTy a b then a else if leTy b a then b else .bottom

/-- `flags_for_effects(EFFECTS_TOTAL)`, and without `IR_FLAG_NOTHROW`. -/
def FLAGS_TOTAL : UInt32 := 0x6478
def FLAGS_MAYTHROW : UInt32 := 0x6458

/-- Both operands are `Int`, or both are `Bool`. -/
def sameBits (a b : Ty) : Bool :=
  Ty.widenconst a == Ty.widenconst b && (Ty.widenconst a == .int || Ty.widenconst a == .bool)

/-- The calls: `===`, `not_int`, `Core.ifelse`, `add_int`, `slt_int`, `checked_sdiv_int` and
`typeassert(x, Int)`. Integers are unbounded: the difftest stays far from `typemax(Int)`. -/
def callTy (f : Int) (args : List Ty) : JM (Ty × UInt32) :=
  if args.contains .bottom then pure (.bottom, 0) else
  let bits (a b : Ty) (k : Ty) : Ty × UInt32 := (k, if sameBits a b then FLAGS_TOTAL else FLAGS_MAYTHROW)
  match f, args with
  | 0, [.const a, .const b] => pure (.const (.bool (a == b)), FLAGS_TOTAL)
  | 0, [a, b] =>
    if (tmeetTy (Ty.widenconst a) (Ty.widenconst b)) == .bottom then pure (.const (.bool false), FLAGS_TOTAL)
    else pure (.bool, FLAGS_TOTAL)
  | 1, [.const (.bool b)] => pure (.const (.bool !b), FLAGS_TOTAL)
  | 1, [.const (.int n)] => pure (.const (.int (-n - 1)), FLAGS_TOTAL)
  | 1, [a] => pure (a, if a == .int || a == .bool then FLAGS_TOTAL else FLAGS_MAYTHROW)
  | 2, [c, x, y] =>
    match c with
    | .const (.bool b) => pure (if b then x else y, FLAGS_TOTAL)
    | .bool => pure (tmergeTy x y, FLAGS_TOTAL)
    | .any | .intBool => pure (tmergeTy x y, FLAGS_MAYTHROW)
    | _ => pure (.bottom, FLAGS_MAYTHROW)
  | 3, [.const (.int a), .const (.int b)] => pure (.const (.int (a + b)), FLAGS_TOTAL)
  | 3, [.const (.bool a), .const (.bool b)] => pure (.const (.bool (a != b)), FLAGS_TOTAL)
  | 3, [.const _, .const _] => pure (.bottom, FLAGS_MAYTHROW)
  | 3, [a, b] => pure (bits a b (Ty.widenconst a))
  | 4, [.const (.int a), .const (.int b)] => pure (.const (.bool (decide (a < b))), FLAGS_TOTAL)
  | 4, [.const (.bool a), .const (.bool b)] => pure (.const (.bool (!a && b)), FLAGS_TOTAL)
  | 4, [.const _, .const _] => pure (.bottom, FLAGS_MAYTHROW)
  | 4, [a, b] => pure (bits a b .bool)
  | 5, [.const (.int a), .const (.int b)] =>
    pure (if b == 0 then (.bottom, FLAGS_MAYTHROW) else (.const (.int (a.tdiv b)), FLAGS_TOTAL))
  | 5, [.const (.bool a), .const (.bool b)] =>
    pure (if b then .const (.bool a) else .bottom, if b && !a then FLAGS_TOTAL else FLAGS_MAYTHROW)
  | 5, [.const _, .const _] => pure (.bottom, FLAGS_MAYTHROW)
  | 5, [a, .const (.int b)] =>
    pure (Ty.widenconst a, if a == .int && b != 0 && b != -1 then FLAGS_TOTAL else FLAGS_MAYTHROW)
  | 5, [a, _] => pure (Ty.widenconst a, FLAGS_MAYTHROW)
  | 6, [a] =>
    if Ty.widenconst a == .int then pure (a, FLAGS_TOTAL)
    else pure (if a == .any || a == .intBool then .int else .bottom, FLAGS_MAYTHROW)
  | _, _ => throw "unmodelled: call"

def smallInterp : Interp where
  call := callTy
  isCall := fun _ => true
  tmerge := tmergeTy
  le := leTy
  tmeet := tmeetTy

end JuliaLean.Compiler.ssair.irinterp
