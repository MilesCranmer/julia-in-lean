# Differential test of the Lean model of Compiler/src/ssair/irinterp.jl against the pinned Julia
# (66a914b83c971861d1ff169732955a965a517586), and of Julia against concrete runs of the IR.
#
# Run from julia-base, after `lake build compilerdiff`:
#     $JULIA difftest/compiler/irinterp.jl --cases 50000 --seed 1
#
# A case is a random `IRCode` in SSA form, the types of its arguments, and narrower types for them.
# The statement types start as a fixpoint for the wide arguments, and some are then widened. The
# real `ir_abstract_constant_propagation` runs on it. Compared are the returned type, `nothrow` and
# `noub`, every statement with its type and flags, the predecessors and successors of the blocks,
# the def-use map and `ssa_refined`, or the exception. With `--tf 1`, the calls of the transfer
# functions, `tmerge`, `⊑` and `tmeet` are compared one by one first.
#
# Checks on Julia alone (ORACLE lines):
#   sound      Random runs of the IR on arguments of the narrow types: every value computed is in
#              the type of its statement, no killed block runs, the returned value is in the
#              returned type, and `nothrow` is not claimed when the run throws.
#   uses lost  Uses in live blocks that the def-use map misses after the slow path. All come from
#              two bugs: compiler-inferencestate-defuse-kill-loses-uses and
#              compiler-irinterp-scan-once. With both fixed there were none in 60000 cases.
#   stale      Live statements with an operand that got narrower, or a φ that lost an edge, whose
#              type would get narrower too if they were visited again. This is the precision loss
#              compiler-irinterp-fixpoint.
#   errors     `Hang` is compiler-irinterp-terminates, `UndefRefError` is
#              compiler-irinterp-dead-catch-return, and `BoundsError` is compiler-irinterp-scan-once.
#
# Runs (seed, cases, agreement), with --cases 60000 --tf 1:
#   Julia 1.15.0-DEV.1496 (66a914b83c):
#   seed 1  63263 of 63263 agree; 20844 slow paths, 58281 blocks killed, 25 hangs, oracle bad 0
#   seed 2  63263 of 63263 agree; 20742 slow paths, 58133 blocks killed, 37 hangs, oracle bad 0
#   seed 3  63263 of 63263 agree; 20546 slow paths, 57888 blocks killed, 32 hangs, oracle bad 0
#   seed 4  63263 of 63263 agree

include(joinpath(@__DIR__, "common.jl"))
using .CFGSer
using Random
const CC = Base.Compiler
const SSA = Core.SSAValue
const Arg = Core.Argument
const Undef = Val(:undef)

## Running the compiler on a hand-made IRCode

const interp = CC.NativeInterpreter()
dummy(a, b, c) = a
const W = Base.get_world_counter()
const MI = CC.specialize_method(only(Base._methods_by_ftype(Tuple{typeof(dummy),Any,Any,Any}, -1, W)))
const SPEC = CC.SpecInfo(CC.retrieve_code_info(MI, W))

function mkir(code, types, flags, cfg, argtypes)
    n = length(code)
    s = CC.InstructionStream(code, types, CC.CallInfo[CC.NoCallInfo() for _ in 1:n], zeros(Int32, 3n), flags)
    return CC.IRCode(s, cfg, CC.DebugInfoStream(s.line), argtypes, Expr[], CC.VarState[])
end
# Phase 2 of `ir_abstract_constant_propagation` can loop forever (compiler-irinterp-terminates). So
# the driver runs the function from the pinned source file with one added line that counts the steps
# of that loop, and stops it after `LIMIT` steps. The model has the same limit as its fuel.
const LIMIT = 5000
struct Hang <: Exception end
let file = joinpath(Sys.BINDIR, Base.DATAROOTDIR, "julia", "Compiler", "src", "ssair", "irinterp.jl"), src = read(file, String)
    start = findfirst("function ir_abstract_constant_propagation(", src)
    body = src[first(start):end]
    loop = "            idx = popfirst!(stmt_ip)\n"
    count(loop, body) == 1 || error("the source of ir_abstract_constant_propagation changed")
    body = replace(body, "function ir_abstract_constant_propagation(" => "function counted_irinterp(",
                   loop => "            (steps[] += 1) > $LIMIT && throw(hang)\n" * loop)
    Core.eval(CC, :(const steps = Base.RefValue(0)))
    Core.eval(CC, :(const hang = $(Hang())))
    Base.include_string(CC, body, "irinterp.jl")
end
state(ir, argtypes) = CC.IRInterpretationState(interp, SPEC, ir, MI, argtypes, UInt(1), W)

const OPS = [("egal", Core.:(===), 2), ("not", Core.Intrinsics.not_int, 1), ("ifelse", Core.ifelse, 3),
             ("add", Core.Intrinsics.add_int, 2), ("slt", Core.Intrinsics.slt_int, 2),
             ("sdiv", Core.Intrinsics.checked_sdiv_int, 2), ("assertInt", Core.typeassert, 1)]
const OPID = Dict(string(nameof(f)) => (name, f, n) for (name, f, n) in OPS)
callx(f, args) = f === Core.typeassert ?
    Expr(:call, GlobalRef(Core, :typeassert), args[1], GlobalRef(Core, :Int)) :
    Expr(:call, GlobalRef(f isa Core.IntrinsicFunction ? Core.Intrinsics : Core, nameof(f)), args...)
opof(ex) = OPID[string(ex.args[1].name)]
opargs(ex) = ex.args[2:1+opof(ex)[3]]

const TFCACHE = Dict{Any,Any}()
function tf(f, ts)
    get!(TFCACHE, (f, ts)) do
        at = Any[Core.Const(dummy), ts...]
        while length(at) < 4; push!(at, Any); end
        ex = callx(f, Any[Arg(i + 1) for i in eachindex(ts)])
        cfg = CC.CFG([CC.BasicBlock(CC.StmtRange(1, 2), [0], Int[])], Int[])
        ir = mkir(Any[ex, Core.ReturnNode(nothing)], Any[Any, Any], UInt32[0, 0], cfg, copy(at))
        r = CC.abstract_eval_statement_expr(interp, ex, CC.StatementState(nothing, false), state(ir, at))
        r isa CC.Future && (r = r[])
        (r.rt, CC.flags_for_effects(r.effects))
    end
end

const L = CC.typeinf_lattice(interp)
const BI = Union{Bool,Int}
const TOTAL = CC.flags_for_effects(CC.EFFECTS_TOTAL)
merge_(a, b) = CC.tmerge(L, a, b)
le(a, b) = CC.:⊑(L, a, b)
meet(a, b) = CC.tmeet(L, a, b)

## Generators

const CONSTS = Any[-1, 0, 1, 2, 3, true, false]
widetype(rng) = rand(rng, Any[Int, Int, Bool, Bool, BI, Any, Core.Const(1), Core.Const(true)])
function narrow(rng, t)
    rand(rng) < 0.3 && return t
    cs = [x for x in Any[Int, Bool, BI, map(Core.Const, CONSTS)..., map(Core.Const, CONSTS)...] if le(x, t)]
    return rand(rng, cs)
end

function reachable(succs, without=0)
    seen = falses(length(succs)); without == 1 && return seen
    seen[1] = true; work = [1]
    while !isempty(work)
        for b in succs[pop!(work)]
            (seen[b] || b == without) || (seen[b] = true; push!(work, b))
        end
    end
    return seen
end

# Terminators, in `IRCode` form (labels are block numbers). `:enter` is alone in its block.
function random_terms(rng)
    n = rand(rng, 1:rand(rng, (4, 7, 10)))
    enters = rand(rng) < 0.25
    while true
        terms = Any[nothing for _ in 1:n]; succs = [Int[] for _ in 1:n]; bad = false
        for b in 1:n
            r = rand(rng); t = n == 1 ? 0 : rand(rng, 2:n)
            if n == 1 || (b == n && r < 0.7) || r < 0.1
                terms[b] = :ret
            elseif b == n || r < 0.3
                terms[b] = Core.GotoNode(t); succs[b] = [t]
            elseif r < 0.75 && t != b + 1
                terms[b] = Core.GotoIfNot(nothing, t); succs[b] = [t, b + 1]
            elseif enters && r < 0.85 && b > 1 && t != b + 1
                terms[b] = Core.EnterNode(t); succs[b] = [t, b + 1]
            else
                succs[b] = [b + 1]
            end
        end
        # an `:enter` is alone in its block, so a catch block cannot end in one
        any(t -> t isa Core.EnterNode && terms[t.catch_dest] isa Core.EnterNode, terms) && continue
        all(reachable(succs)) && return terms, succs
    end
end

"""A random IRCode. Returns `(code, types, flags, blocks, wide)`; `code` still shares nothing."""
function random_ir(rng)
    terms, succs = random_terms(rng)
    n = length(terms)
    preds = [Int[] for _ in 1:n]; push!(preds[1], 0)
    for b in 1:n, s in succs[b]; push!(preds[s], b); end
    catches = Set(t.catch_dest for t in terms if t isa Core.EnterNode)
    for c in catches; push!(preds[c], 0); end
    dom = [reachable(succs, a) for a in 1:n]          # !dom[a][b]: a dominates b
    # layout: number of φs, body statements and whether the terminator is a statement
    code = Any[]; ranges = UnitRange{Int}[]; kind = Symbol[]
    for b in 1:n
        first_ = length(code) + 1
        if terms[b] isa Core.EnterNode && !(b in catches)
            push!(code, terms[b]); push!(kind, :enter)
        else
            if !(b in catches) && b > 1
                for _ in 1:rand(rng, 0:3); push!(code, nothing); push!(kind, rand(rng) < 0.9 ? :phi : :nothing); end
            end
            for _ in 1:rand(rng, 0:3)
                r = rand(rng)
                push!(code, nothing)
                push!(kind, r < 0.72 ? :call : r < 0.8 ? :pi : r < 0.86 ? :val : r < 0.92 ? :undefcheck :
                            r < 0.95 ? :leave : :nothing)
            end
            if terms[b] !== nothing && !(terms[b] isa Core.EnterNode)
                push!(code, nothing); push!(kind, :term)
            elseif length(code) < first_
                push!(code, nothing); push!(kind, :call)
            end
        end
        push!(ranges, first_:length(code))
        kind[end] in (:phi, :pi, :val) && (kind[end] = :call)
    end
    hasval(i) = kind[i] in (:phi, :call, :pi, :val)
    values(b, upto) = [i for c in 1:n for i in ranges[c] if hasval(i) && ((c == b && i <= upto) || (c != b && !dom[c][b]))]
    lit() = rand(rng, CONSTS)
    function operand(b, upto; p=0.7)
        vs = values(b, upto)
        r = rand(rng)
        !isempty(vs) && r < p && return SSA(rand(rng) < 0.5 ? maximum(vs) : rand(rng, vs))
        return r < 0.9 ? Arg(rand(rng, 2:4)) : lit()
    end
    enters = [i for i in eachindex(kind) if kind[i] === :enter]
    for b in 1:n, i in ranges[b]
        k = kind[i]
        if k === :enter
            continue
        elseif k === :phi
            edges = Int32[]; vals = Vector{Any}(undef, 0)
            for p in shuffle(rng, preds[b])
                push!(edges, p)
                if rand(rng) < 0.05; resize!(vals, length(vals) + 1)
                else push!(vals, operand(p, last(ranges[p]); p=0.65)); end
            end
            code[i] = Core.PhiNode(edges, vals)
        elseif k === :call
            f, m = rand(rng, OPS)[2:3]
            code[i] = callx(f, Any[operand(b, i - 1) for _ in 1:m])
        elseif k === :pi
            code[i] = Core.PiNode(operand(b, i - 1), rand(rng, (Int, Bool)))
        elseif k === :val
            v = operand(b, i - 1)
            code[i] = v isa Arg ? 5 : v
        elseif k === :undefcheck
            code[i] = Expr(:throw_undef_if_not, :x, operand(b, i - 1))
        elseif k === :leave
            code[i] = isempty(enters) ? nothing : Expr(:leave, SSA(rand(rng, enters)))
        elseif k === :term
            t = terms[b]
            code[i] = t === :ret ? (rand(rng) < 0.1 ? Core.ReturnNode() : Core.ReturnNode(operand(b, i - 1))) :
                      t isa Core.GotoIfNot ? Core.GotoIfNot(operand(b, i - 1), t.dest) : t
        end
    end
    wide = Any[Core.Const(dummy), widetype(rng), widetype(rng), widetype(rng)]
    types = initial_types(code, wide)
    flags = UInt32[]
    usedby = Set{Int}(v.id for s in code for v in operands(s) if v isa SSA)
    for i in eachindex(code)
        s = code[i]
        fl = Meta.isexpr(s, :call) ? tf(opof(s)[2], Any[argt(x, types, wide) for x in opargs(s)])[2] :
             Meta.isexpr(s, :throw_undef_if_not) ||
             (s isa Core.GotoIfNot && !le(argt(s.cond, types, wide), Bool)) ? TOTAL & ~CC.IR_FLAG_NOTHROW : TOTAL
        rand(rng) < 0.04 && (fl &= ~CC.IR_FLAG_NOUB)
        rand(rng) < 0.04 && (fl &= ~CC.IR_FLAG_EFFECT_FREE)
        # the passes refine calls, π-nodes and φ-nodes, never a terminator
        hasval(i) && rand(rng) < 0.05 && (fl |= CC.IR_FLAG_REFINED)
        !(i in usedby) && hasval(i) && rand(rng) < 0.5 && (fl |= CC.IR_FLAG_UNUSED)
        push!(flags, fl)
        # `Union{}` stays only on a terminator, since inference ends the block at such a statement
        t = types[i]
        if s isa Union{Core.GotoNode,Core.GotoIfNot,Core.ReturnNode,Core.EnterNode}
            types[i] = s isa Core.ReturnNode && !isdefined(s, :val) ? Union{} : Any
        elseif t === Union{}
            types[i] = rand(rng) < 0.3 ? Union{} : rand(rng, Any[Any, BI])
        elseif rand(rng) < 0.12
            types[i] = rand(rng, Any[x for x in Any[Int, Bool, BI, Any] if le(t, x)])
        end
    end
    blocks = [(preds[b], succs[b], ranges[b]) for b in 1:n]
    return code, types, flags, blocks, wide
end

function operands(s)
    out = Any[]
    for ur in CC.userefs(s); push!(out, ur[]); end
    return out
end
argt(v, types, args) = v isa SSA ? types[v.id] : v isa Arg ? args[v.n] : Core.Const(v)

function step_type(s, types, args)
    if s isa Core.PhiNode
        t = Union{}
        for j in eachindex(s.values)
            isassigned(s.values, j) && (t = merge_(t, argt(s.values[j], types, args)))
        end
        return t
    elseif Meta.isexpr(s, :call)
        return tf(opof(s)[2], Any[argt(x, types, args) for x in opargs(s)])[1]
    elseif s isa Core.PiNode
        return meet(argt(s.val, types, args), s.typ)
    elseif s === nothing || Meta.isexpr(s, :leave) || Meta.isexpr(s, :throw_undef_if_not)
        return Nothing
    elseif s isa Union{Core.GotoNode,Core.GotoIfNot,Core.ReturnNode,Core.EnterNode}
        return Any
    else
        return argt(s, types, args)
    end
end

function initial_types(code, args)
    types = Any[Union{} for _ in code]
    changed = true
    while changed
        changed = false
        for i in eachindex(code)
            t = merge_(types[i], step_type(code[i], types, args))
            le(t, types[i]) || (types[i] = t; changed = true)
        end
    end
    return types
end

## Encoding

jb(b) = b ? "true" : "false"
enc_const(v) = v isa Bool ? jb(v) : string(v)
function enc_type(t)
    t isa Core.Const && return t.val isa Union{Bool,Int} ? enc_const(t.val) :
        t.val === nothing ? "\"N\"" : "\"?$(t.val)\""
    t === Union{} && return "\"0\""; t === Int && return "\"I\""; t === Bool && return "\"B\""
    t === BI && return "\"BI\""; t === Any && return "\"A\""; t === Nothing && return "\"N\""
    return "\"?$t\""
end
enc_val(v) = v isa SSA ? ja(["\"s\"", v.id]) : v isa Arg ? ja(["\"a\"", v.n]) : enc_const(v)
function enc_stmt(s)
    s === nothing && return "[\"n\"]"
    s isa Core.GotoNode && return ja(["\"g\"", s.label])
    s isa Core.GotoIfNot && return ja(["\"i\"", enc_val(s.cond), s.dest])
    s isa Core.ReturnNode && return isdefined(s, :val) ? ja(["\"r\"", enc_val(s.val)]) : "[\"r\"]"
    s isa Core.EnterNode && return ja(["\"e\"", s.catch_dest])
    s isa Core.PhiNode && return ja(["\"p\"", ja(s.edges),
        ja([isassigned(s.values, j) ? enc_val(s.values[j]) : "null" for j in eachindex(s.values)])])
    s isa Core.PiNode && return ja(["\"pi\"", enc_val(s.val), enc_type(s.typ)])
    Meta.isexpr(s, :call) && return ja(["\"c\"", "\"$(opof(s)[1])\"", map(enc_val, opargs(s))...])
    Meta.isexpr(s, :throw_undef_if_not) && return ja(["\"u\"", enc_val(s.args[2])])
    Meta.isexpr(s, :leave) && return ja(["\"l\"", enc_val(s.args[1])])
    return ja(["\"v\"", enc_val(s)])
end

## Concrete runs

struct Thrown end
const EXTERN = Dict{Any,Any}()
hasvalue(t, v) = le(Core.Const(v), t)
sample(rng, t) = (cs = [v for v in Any[CONSTS..., 7, "x"] if hasvalue(t, v)]; rand(rng, cs))

"""Run `code` on `args`. Returns the values seen per statement, the blocks run and the outcome."""
function run_ir(rng, code, blocks, args)
    vals = Vector{Any}(undef, length(code)); seen = Tuple{Int,Any}[]; ran = Set{Int}()
    val(v) = v isa SSA ? (isassigned(vals, v.id) ? vals[v.id] : Undef) : v isa Arg ? args[v.n] : v
    b = 1; from = 0; handlers = Int[]
    for _ in 1:60
        push!(ran, b)
        range = blocks[b][3]; next = b + 1; new = Pair{Int,Any}[]
        for i in range
            s = code[i]
            s isa Core.PhiNode || continue
            j = findfirst(==(from), s.edges)
            push!(new, i => (j === nothing || !isassigned(s.values, j)) ? Undef : val(s.values[j]))
        end
        for (i, v) in new
            vals[i] = v
            v === Undef || push!(seen, (i, v))
        end
        for i in range
            s = code[i]
            if Meta.isexpr(s, :call) || s isa Union{Core.PiNode,Int,Bool,SSA}
                xs = Any[val(x) for x in (Meta.isexpr(s, :call) ? opargs(s) : s isa Core.PiNode ? Any[s.val] : Any[s])]
                any(x -> x === Undef, xs) && return seen, ran, :undef
                v = if Meta.isexpr(s, :call)
                    name, f, _ = opof(s)
                    try
                        name == "assertInt" ? Core.typeassert(xs[1], Int) :
                            f isa Core.IntrinsicFunction && !(typeof(xs[1]) in (Int, Bool) && all(x -> typeof(x) === typeof(xs[1]), xs)) ?
                            throw(TypeError(:x, Int, xs)) : f(xs...)
                    catch
                        return seen, ran, Thrown()
                    end
                elseif s isa Core.PiNode
                    xs[1] isa s.typ || return seen, ran, :badpi
                    xs[1]
                else xs[1] end
                vals[i] = v; push!(seen, (i, v))
            elseif Meta.isexpr(s, :throw_undef_if_not)
                c = val(s.args[2]); c === Undef && return seen, ran, :undef
                c === true || return seen, ran, c === false ? Thrown() : :badcond
            elseif s isa Core.GotoNode
                next = s.label
            elseif s isa Core.GotoIfNot
                c = val(s.cond); c === Undef && return seen, ran, :undef
                c isa Bool || return seen, ran, Thrown()
                c || (next = s.dest)
            elseif s isa Core.EnterNode
                rand(rng) < 0.3 && (next = s.catch_dest)     # an exception inside, seen from outside
            elseif s isa Core.ReturnNode
                isdefined(s, :val) || return seen, ran, :unreachable
                v = val(s.val)
                return seen, ran, v === Undef ? :undef : Some(v)
            end
        end
        from = b; b = next
    end
    return seen, ran, :fuel
end

## Cases

mutable struct Stats
    lost::Int;     slow::Int; killed::Int; stale::Int; stalerec::Vector{String}; errs::Dict{String,Int}; runs::Int; bad::Vector{String}
end

copystmt(s) = s isa Core.PhiNode ? CC.copy(s) : s isa Expr ? copy(s) : s

function case!(io, st, id, rng)
    code, types, flags, blocks, wide = random_ir(rng)
    given = Any[wide[1], (narrow(rng, t) for t in wide[2:4])...]
    ext = rand(rng) < 0.1 ? sort!(unique!(rand(rng, 1:length(code), 2))) : nothing
    bbs = CC.BasicBlock[CC.BasicBlock(CC.StmtRange(first(r), last(r)), copy(p), copy(s)) for (p, s, r) in blocks]
    cfg = CC.CFG(bbs, Int[first(b[3]) for b in blocks[2:end]])
    ir = mkir(Any[copystmt(s) for s in code], copy(types), copy(flags), cfg, copy(wide))
    input = ("c" => ja(map(enc_stmt, code)), "t" => ja(map(enc_type, types)), "f" => ja(map(Int, flags)),
             "b" => ja([ja([ja(p), ja(s), first(r), last(r)]) for (p, s, r) in blocks]),
             "w" => ja(map(enc_type, wide[2:4])), "g" => ja(map(enc_type, given[2:4])),
             "x" => ext === nothing ? "null" : ja(ext))
    irsv = state(ir, copy(given))
    exp = try
        CC.steps[] = 0
        rt, (nothrow, noub) = CC.counted_irinterp(interp, irsv;
            externally_refined = ext === nothing ? nothing : BitSet(ext))
        oracle!(st, rng, code, types, blocks, given, irsv, rt, nothrow, () -> jo(input...))
        jo("rt" => enc_type(rt), "nt" => jb(nothrow), "nu" => jb(noub),
           "c" => ja([enc_stmt(ir.stmts.stmt[i]) for i in eachindex(code)]),
           "t" => ja(map(enc_type, ir.stmts.type)), "f" => ja(map(Int, ir.stmts.flag)),
           "b" => enc_blocks(ir.cfg.blocks), "r" => ja(collect(irsv.ssa_refined)),
           "du" => ja([ja(irsv.tpdum.ssa_uses), ja(irsv.tpdum.data), jb(irsv.tpdum.complete)]))
    catch e
        e isa InterruptException && rethrow()
        k = string(nameof(typeof(e)), e isa BoundsError ? e.i : "")
        st.errs[k] = get(st.errs, k, 0) + 1
        length(filter(b -> startswith(b, "throws $k"), st.bad)) < 2 && !(k == "Hang" || k == "UndefRefError" || startswith(k, "BoundsError")) &&
            push!(st.bad, "throws $k $(sprint(showerror, e, catch_backtrace())[1:min(end,1500)]) " * jo(input...))
        errj(e)
    end
    println(io, jo("id" => id, "ii" => "\"run\"", input..., "exp" => exp))
end

function oracle!(st, rng, code, types0, blocks, given, irsv, rt, nothrow, input)
    ir = irsv.ir; types = ir.stmts.type; n = length(blocks)
    live = reachable([copy(b.succs) for b in ir.cfg.blocks])
    st.killed += count(!, live)
    if irsv.tpdum.complete
        st.slow += 1
        for b in 1:n, i in blocks[b][3]
            live[b] || continue
            for v in operands(ir.stmts.stmt[i])
                v isa SSA && !(i in irsv.tpdum[v.id]) && (st.lost += 1)
            end
        end
    end
    stale = Int[]
    for b in 1:n, i in blocks[b][3]
        s = ir.stmts.stmt[i]
        (live[b] && (s isa Core.PhiNode || Meta.isexpr(s, :call))) || continue
        CC.has_flag(ir.stmts.flag[i], CC.IR_FLAG_UNUSED) && continue
        types[i] === Union{} && continue
        # only statements with an operand, or a list of edges, that changed
        nedges = s isa Core.PhiNode && length(s.edges) != length(code[i].edges)
        (nedges || any(v -> v isa SSA ? types[v.id] != types0[v.id] : v isa Arg && irsv.argtypes_refined[v.n],
                       operands(s))) || continue
        le(types[i], step_type(s, types, given)) || push!(stale, i)
    end
    if !isempty(stale)
        st.stale += 1
        length(st.stalerec) < 3 && push!(st.stalerec, "$stale " * input())
    end
    for _ in 1:3
        args = Any[dummy, (sample(rng, t) for t in given[2:4])...]
        seen, ran, out = run_ir(rng, code, blocks, args)
        st.runs += 1
        for (i, v) in seen
            hasvalue(types[i], v) || push!(st.bad, "sound: statement $i got $v args $args " * input())
        end
        all(b -> live[b], ran) || push!(st.bad, "sound: ran a killed block $(sort!(collect(ran))) " * input())
        out isa Some && !hasvalue(rt, something(out)) && push!(st.bad, "sound: returned $(something(out)) not in $rt " * input())
        out isa Thrown && nothrow && push!(st.bad, "sound: nothrow but throws, args $args " * input())
    end
end

function tfcases!(io, id)
    S = Any[map(Core.Const, CONSTS)..., Core.Const(5), Int, Bool, BI, Any, Union{}]
    case(op, args, exp) = println(io, jo("id" => (id += 1), "ii" => "\"$op\"", "args" => ja(map(enc_type, args)), "exp" => exp))
    for (name, f, n) in OPS, ts in Iterators.product(ntuple(_ -> S, n)...)
        t, fl = tf(f, Any[ts...])
        case(name, ts, ja([enc_type(t), Int(fl)]))
    end
    for a in S, b in S
        case("merge", (a, b), enc_type(merge_(a, b)))
        case("le", (a, b), jb(le(a, b)))
        b in (Int, Bool) && case("meet", (a, b), enc_type(meet(a, b)))
    end
    return id
end

function main(args)
    opts = Dict("cases" => "2000", "seed" => "1", "show" => "5", "tf" => "0", "lean" => "1",
                "exe" => joinpath(@__DIR__, "..", "..", ".lake", "build", "bin", "compilerdiff"))
    for i in 1:2:length(args)
        opts[args[i][3:end]] = args[i+1]
    end
    rng = Xoshiro(parse(Int, opts["seed"]))
    st = Stats(0, 0, 0, 0, String[], Dict{String,Int}(), 0, String[])
    dir = mktempdir(); file = joinpath(dir, "cases.jsonl"); id = 0
    open(file, "w") do io
        opts["tf"] == "1" && (id = tfcases!(io, id))
        for _ in 1:parse(Int, opts["cases"]); case!(io, st, id += 1, rng); end
    end
    show = parse(Int, opts["show"])
    for k in unique!([first(split(b)) for b in st.bad])
        l = sort!(filter(startswith(k), st.bad); by=length)
        println("ORACLE $k $(length(l)) times")
        foreach(l -> println("ORACLE ", first(l, 4000)), first(l, show))
    end
    foreach(l -> println("STALE ", first(l, 3000)), first(st.stalerec, min(show, 2)))
    println("ORACLE slow path=$(st.slow) blocks killed=$(st.killed) runs=$(st.runs) stale=$(st.stale) uses lost=$(st.lost) errors=$(st.errs) bad=$(length(st.bad))")
    opts["lean"] == "1" || return 0
    agree = 0; answered = 0; bad = String[]
    for line in eachline(pipeline(`$(opts["exe"])`; stdin=file))
        answered += 1
        occursin("\"agree\":true", line) ? (agree += 1) : push!(bad, line)
    end
    foreach(l -> println("DISAGREE ", first(l, 3000)), first(bad, show))
    println("SEED $(opts["seed"]) AGREE $agree/$answered of $id")
    return isempty(bad) && isempty(st.bad) && answered == id ? 0 : 1
end

exit(main(ARGS))
