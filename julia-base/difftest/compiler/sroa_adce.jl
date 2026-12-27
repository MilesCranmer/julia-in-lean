# Differential test of the Lean models of `sroa_pass!` for immutable values and of `adce_pass!`
# (JuliaLean/Compiler/src/ssair/passes/Immutable.lean and Adce.lean) against the pinned Julia
# (66a914b83c971861d1ff169732955a965a517586).
#
# Run from julia-base, after `lake build compilerdiff`:
#     $JULIA difftest/compiler/sroa_adce.jl --cases 50000 --seed 1 [--show 1] [--lean false]
#
# Each case is a random CFG with branches and loops, over calls of `tuple`, `:new` (also with a missing
# field), `getfield`, `===`, `isa`, `isdefined`, `Core.ifelse`, `typeassert`, π- and φ-nodes, and
# opaque calls. A small interpreter runs the IR on some random inputs. The types and flags of the
# statements come from the values it sees there, sometimes widened, so they are right for these runs.
#
# `--lift true` makes more `ifelse`s, undefined fields, and φ-nodes with one edge.
#
# Then `sroa_pass!` and `adce_pass!` run, each on the input and one after the other. Three things
# are checked for each pass:
# * The model returns the same IR, or throws the same exception.
# * `verify_ir` accepts the result, and it does the same opaque calls with the same values as before.
# * Each value is in the type of its statement. The exception is a φ-node that `adce_pass!` narrowed: other
#   values can reach it, but then none of its uses may run.
# It also counts, without failing, the results that a second run of the pass changes, and those where
# `Core.ifelse` gets an undefined value that it does not take. Such code can crash: see
# bugs/compiler-passes-sroa-ifelse-phi-undef.yaml.
#
# Runs (seed, cases, agreement):
# * 1, 60000 programs: 170466 of 170466
# * 2, 60000 programs: 170470 of 170470
# * 3, 60000 programs, `--swap true --lift true`: 174935 of 174935
# * 4, 60000 programs, `--lift true`: 174932 of 174932

include(joinpath(@__DIR__, "common.jl"))
using .CFGSer: ja, jo, errj
using Random
using Core: SSAValue, Argument, GotoNode, GotoIfNot, ReturnNode, PhiNode, PiNode, Const
const CC = Base.Compiler
const OPTS = Dict{String,String}(ARGS[i][3:end] => ARGS[i+1] for i in 1:2:length(ARGS)-1)
const CASES = parse(Int, get(OPTS, "cases", "2000"))
const SEED = parse(Int, get(OPTS, "seed", "1"))
const SHOW = parse(Int, get(OPTS, "show", "1"))
const LIFT = parse(Bool, get(OPTS, "lift", "false"))
const LEAN = parse(Bool, get(OPTS, "lean", "true"))

struct Pr; a; b; Pr(@nospecialize a) = new(a); Pr(@nospecialize(a), @nospecialize(b)) = new(a, b); end
const Tup = Tuple{Any,Any}
function obs end   # an opaque call
function askb end  # gives a `Bool`
function asku end  # gives any value
const ATOMS = (Nothing => 1, Bool => 2, Int => 4, Tup => 16, Pr => 32)
const REMOVABLE = CC.IR_FLAGS_REMOVABLE

mask(@nospecialize v)::Int = v === nothing ? 1 : v isa Bool ? 2 : v isa Int ? 4 : v isa Tup ? 16 : 32
unmask(m) = Union{(T for (T, k) in ATOMS if m & k != 0)...}

## Interpreter

struct Undef end
const UNDEF = Undef()
const SEP = :sep
same(a, b) = length(a) == length(b) && all(i -> a[i] === b[i], eachindex(a))

mutable struct Run
    events::Vector{Any}
    undef::Bool     # an undefined value was used
    loose::Bool     # the value that a `Core.ifelse` did not take was undefined
    seen            # callback for the value of each statement
end

istoken(@nospecialize x) = x isa Union{CC.UndefToken,CC.SkipToken}
hastoken(@nospecialize s) = s isa Expr ? any(istoken, s.args) :
    s isa PhiNode ? any(j -> isassigned(s.values, j) && istoken(s.values[j]), eachindex(s.values)) :
    s isa Union{PiNode,ReturnNode} && isdefined(s, :val) ? istoken(s.val) : istoken(s)

"Whether the value has more than 30 parts. In a loop it can grow quickly."
big(@nospecialize v) = parts(v, 0) > 30
function parts(@nospecialize(v), n::Int)::Int
    n > 30 && return n
    v isa Tup && return parts(v[1], parts(v[2], n + 1))
    v isa Pr && return parts(v.a, isdefined(v, :b) ? parts(v.b, n + 1) : n + 1)
    return n + 1
end

"""Run `ir` (without new nodes). The k-th ask gives `inputs[k]`."""
function trace(code, blocks, inputs, seen=(i, v, args) -> nothing)
    env = Dict{Int,Any}(); r = Run(Any[], false, false, seen)
    asked = 0; bb = 1; prev = 0; steps = 0
    raw(@nospecialize x) = istoken(x) ? UNDEF : x isa SSAValue ? get(env, x.id, UNDEF) : x isa QuoteNode ? x.value : x isa Argument ? inputs[x.n] : x
    value(@nospecialize x) = (v = raw(x); v === UNDEF && (r.undef = true); v)
    log(what, args) = (push!(r.events, what); append!(r.events, args); push!(r.events, SEP))
    finish(@nospecialize x) = (push!(r.events, x); r)
    while true
        next = bb + 1; inphi = true; phis = Pair{Int,Any}[]
        for i in blocks[bb]
            (steps += 1) > 300 && return finish(:long)
            s = code[i]
            if s isa PhiNode
                inphi || return finish(:late_phi)
                k = findall(==(prev), s.edges)
                length(k) > 1 && return finish(:double_edge)
                push!(phis, i => isempty(k) || !isassigned(s.values, k[1]) ? UNDEF : raw(s.values[k[1]]))
                continue
            elseif s !== nothing && inphi
                inphi = false
                for (j, v) in phis; env[j] = v; v === UNDEF || seen(j, v, nothing); end
            end
            if s isa GotoNode
                next = s.label
            elseif s isa GotoIfNot
                c = value(s.cond)
                c isa Bool || return finish(:bad_cond)
                c || (next = s.dest)
            elseif s isa ReturnNode
                return isdefined(s, :val) ? (push!(r.events, :return); finish(value(s.val))) : finish(:unreachable)
            elseif s isa PiNode
                env[i] = v = raw(s.val); v === UNDEF || seen(i, v, nothing)
            elseif s isa Expr
                f = s.head === :call ? s.args[1] : s.head
                if f === Core.ifelse
                    # The branch that is not taken can be undefined
                    c = value(s.args[2])
                    r.undef && return r
                    c isa Bool || (seen(i, UNDEF, nothing); return finish(TypeError))
                    raw(s.args[c ? 4 : 3]) === UNDEF && (r.loose = true)
                    env[i] = v = raw(s.args[c ? 3 : 4]); v === UNDEF || seen(i, v, nothing)
                    continue
                end
                args = Any[value(x) for x in s.args[2:end]]
                r.undef && return r
                f isa QuoteNode && (f = f.value)
                v = try
                    f === obs ? (log(:obs, args); inputs[mod1(asked += 1, end)]) :
                    f === askb ? (log(:askb, args); mask(inputs[mod1(asked += 1, end)]) % 3 == 1) :
                    f === asku ? (log(:asku, args); inputs[mod1(asked += 1, end)]) :
                    f === :new ? Pr(args...) :
                    f === :throw_undef_if_not ? (args[1] ? nothing : throw(UndefRefError())) :
                    f(args...)
                catch e
                    seen(i, UNDEF, args)
                    return finish(typeof(e))
                end
                big(v) && return finish(:long)
                env[i] = v; seen(i, v, args)
            else
                env[i] = v = raw(s); v === UNDEF || seen(i, v, nothing)
            end
            r.undef && return r
        end
        if inphi
            for (j, v) in phis; env[j] = v; v === UNDEF || seen(j, v, nothing); end
        end
        next > length(blocks) && return finish(:falls_off)
        prev, bb = bb, next
    end
end

## Generator

struct Prog
    code::Vector{Any}
    types::Vector{Any}
    flags::Vector{UInt32}
    blocks::Vector{UnitRange{Int}}
    preds::Vector{Vector{Int}}
    succs::Vector{Vector{Int}}
end

pick(rng, @nospecialize xs) = xs[rand(rng, 1:length(xs))]
const LITS = Any[nothing, nothing, true, false, 1, 2]
simplelit(rng) = pick(rng, LITS)
quotedpr(rng) = QuoteNode(rand(rng) < 0.7 ? Pr(simplelit(rng), simplelit(rng)) : Pr(simplelit(rng)))
function input(rng, depth=1)
    r = rand(rng)
    (depth == 0 || r < 0.55) && return simplelit(rng)
    r < 0.75 ? (input(rng, 0), input(rng, 0)) : r < 0.95 ? Pr(input(rng, depth - 1), input(rng, 0)) : Pr(input(rng, 0))
end

"Successors of each block. Every block is reachable, and a block comes after its dominators."
function skeleton(rng)
    while true
        n = rand(rng, 1:8)
        kinds = map(1:n) do b
            b == n && return rand(rng) < 0.8 ? (:return, 0) : (:goto, rand(rng, 1:n))
            r = rand(rng); t = rand(rng, min(2, n):n)
            r < 0.5 && t != b + 1 ? (:cond, t) : r < 0.68 ? (:goto, t) : r < 0.74 ? (:return, 0) : (:fall, 0)
        end
        succs = [k === :cond ? [t, b + 1] : k === :goto ? [t] : k === :fall ? [b + 1] : Int[] for (b, (k, t)) in enumerate(kinds)]
        any(s -> 1 in s, succs) && continue
        preds = [[p for p in 1:n if b in succs[p]] for b in 1:n]
        bbs = [CC.BasicBlock(CC.StmtRange(b, b), b == 1 ? [0; preds[b]] : preds[b], succs[b]) for b in 1:n]
        dt = CC.construct_domtree(bbs)
        all(b -> !CC.bb_unreachable(dt, b) && dt.idoms_bb[b] < b, 2:n) || continue
        any(b -> kinds[b][1] === :return, 1:n) || continue
        return kinds, preds, succs, dt
    end
end

function random_prog(rng)
    kinds, preds, succs, dt = skeleton(rng); n = length(kinds)
    code = Any[]; blocks = UnitRange{Int}[]; phis = Int[]
    for b in 1:n
        lo = length(code) + 1
        np = isempty(preds[b]) ? 0 : length(preds[b]) == 1 ? rand(rng, LIFT ? (0, 1) : (0, 0, 0, 1)) : rand(rng, 0:3)
        append!(code, fill(:phi, np)); append!(code, fill(:stmt, rand(rng, (kinds[b][1] === :fall && np == 0) + 0:4)))
        kinds[b][1] === :fall || push!(code, :term)
        push!(blocks, lo:length(code))
    end
    N = length(code); blockof = [findfirst(r -> i in r, blocks) for i in 1:N]; tops = copy(code)
    isval(i) = tops[i] !== :term
    "values that dominate position `at` of block `b`"
    defs(b, at) = [i for i in 1:N if isval(i) && (blockof[i] == b ? i < at : CC.dominates(dt, blockof[i], b))]
    function operand(b, at; want=0)
        ds = defs(b, at)
        (isempty(ds) || rand(rng) < 0.12) && return rand(rng) < 0.5 ? simplelit(rng) : Argument(rand(rng, 1:2))
        if want != 0
            ws = filter(i -> code[i] isa Expr && (code[i].head === :new || code[i].args[1] === tuple) || tops[i] === :phi, ds)
            isempty(ws) || return SSAValue(pick(rng, ws))
        end
        # prefer near ones
        rand(rng) < 0.5 && return SSAValue(pick(rng, ds[max(1, end - 3):end]))
        return SSAValue(pick(rng, ds))
    end
    # A third of the programs are mostly comparisons and `ifelse`s of φ-nodes.
    focus = rand(rng) < 0.33
    tests = rand(rng, Bool)
    for b in 1:n, i in blocks[b]
        op(; kw...) = operand(b, i; kw...)
        t = code[i]
        if t === :term
            k, d = kinds[b]
            if k === :cond
                # The condition is a comparison just before, if there is one.
                ds = [j for j in defs(b, i) if code[j] isa Expr && code[j].args[1] in (askb, ===, isa, isdefined)]
                code[i] = GotoIfNot(isempty(ds) ? Argument(3) : SSAValue(rand(rng) < 0.8 ? ds[end] : pick(rng, ds)), d)
            else
                code[i] = k === :goto ? GotoNode(d) : ReturnNode(op())
            end
        elseif t === :stmt
            r = rand(rng)
            tests && rand(rng) < 0.4 && (r = 0.72 + 0.19 * rand(rng))
            focus && rand(rng) < 0.7 && (r = 0.72 + 0.19 * rand(rng))
            if LIFT && (q = rand(rng)) < 0.5
                # Mostly `ifelse`s, and structs with an undefined field
                code[i] = q < 0.12 ? Expr(:new, Pr, op()) : q < 0.18 ? Expr(:new, Pr, op(), op()) :
                    q < 0.34 ? Expr(:call, Core.ifelse, cond(rng, code, defs(b, i)), op(want=1), op(want=1)) :
                    Expr(:call, getfield, op(want=1), 2)
                continue
            end
            code[i] = r < 0.12 ? Expr(:call, obs, i, op(), op()) :
                r < 0.17 ? Expr(:call, askb, i) : r < 0.24 ? Expr(:call, asku, i) :
                r < 0.36 ? Expr(:call, tuple, op(), op()) :
                r < 0.5 ? (rand(rng) < 0.75 ? Expr(:new, Pr, op(), op()) : Expr(:new, Pr, op())) :
                r < 0.72 ? Expr(:call, getfield, op(want=1), rand(rng, 1:2)) :
                r < 0.77 ? Expr(:call, ===, op(want=1), rand(rng) < 0.8 ? simplelit(rng) : op()) :
                r < 0.83 ? Expr(:call, isa, op(want=1), unmask(rand(rng) < 0.7 ? pick(rng, (1, 2, 4, 16, 32)) : pick(rng, (3, 5, 48, 36, 17)))) :
                r < 0.86 ? Expr(:call, isdefined, op(want=1), rand(rng, 1:2)) :
                r < 0.91 ? Expr(:call, Core.ifelse, rand(rng) < 0.9 ? cond(rng, code, defs(b, i)) : op(), op(want=1), op(want=1)) :
                r < 0.95 ? Expr(:call, typeassert, op(want=1), unmask(pick(rng, (1, 4, 16, 32, 33)))) :
                r < 0.99 ? PiNode(op(want=1), Any) : rand(rng, Bool) ? nothing : op()
        end
    end
    tests = focus ? 2 : rand(rng, 0:2)
    for i in 1:N
        code[i] === :phi || continue
        ps = shuffle(rng, preds[blockof[i]])
        vals = Vector{Any}(undef, length(ps))
        for (j, p) in enumerate(ps)
            r = rand(rng)
            r < 0.04 && continue
            # often a comparison or an `ifelse`, which may use this φ-node
            cs = r < 0.35 * tests ? [k for k in defs(p, last(blocks[p]) + 1) if code[k] isa Expr && code[k].args[1] in (===, isa, isdefined, Core.ifelse)] : Int[]
            isempty(cs) || (vals[j] = SSAValue(pick(rng, cs)); continue)
            vals[j] = r < 0.1 ? quotedpr(rng) : r < 0.3 ? simplelit(rng) : operand(p, last(blocks[p]) + 1; want=rand(rng, 0:1))
        end
        code[i] = PhiNode(Int32.(ps), vals)
    end
    return code, blocks, preds, succs
end
cond(rng, code, ds) = (cs = [j for j in ds if code[j] isa Expr && code[j].args[1] in (askb, ===, isa, isdefined)];
    isempty(cs) ? Argument(3) : SSAValue(pick(rng, cs)))

"Fit the types and flags to what the runs show. Reads of a value that is no struct become `obs`."
function typed(rng, code, blocks, preds, succs, inputs)
    N = length(code); vals = [Any[] for _ in 1:N]; firstarg = zeros(Int, N); throws = falses(N)
    for round in 1:6
        foreach(empty!, vals); fill!(firstarg, 0); fill!(throws, false)
        look(i, @nospecialize(v), args) = begin
            args isa Vector{Any} && !isempty(args) && (firstarg[i] |= mask(args[1]))
            v === UNDEF ? (throws[i] = true) : any(w -> w === v, vals[i]) || push!(vals[i], v)
        end
        foreach(inp -> trace(code, blocks, inp, look), inputs)
        bad = false
        for i in 1:N
            s = code[i]
            Meta.isexpr(s, :call) && s.args[1] === getfield || continue
            m = firstarg[i]
            (m & ~48 != 0 || m == 48) && (code[i] = Expr(:call, obs, i, s.args[2]); bad = true)
        end
        bad || break
        round == 6 && return nothing
    end
    # Give reads of a value that is a struct only here a π-node.
    out = Any[]; types = Any[]; flags = UInt32[]; rename = zeros(Int, N); bl = UnitRange{Int}[]
    widen(m) = (r = rand(rng); r < 0.65 ? unmask(m) : r < 0.8 ? Any : unmask(m | pick(rng, (1, 2, 4, 16, 32))))
    function typ(i)
        vs = vals[i]
        isempty(vs) && return rand(rng, (Any, Int, Pr, Union{Nothing,Pr}))
        m = reduce(|, map(mask, vs); init=0)
        r = rand(rng)
        if code[i] isa PhiNode && rand(rng) < 0.5 && !(m in (1, 2, 4, 16, 32) && rand(rng, Bool))
            count_ones(m) > 1 && return unmask(m)
            t = unmask(m | pick(rng, (1, 2, 4, 32)))
            return t === Nothing ? Const(nothing) : t
        end
        if length(vs) == 1 && m & 48 == 0 && (r < 0.6 || m == 1)
            return m == 1 && r > 0.8 ? Any : Const(only(vs))
        end
        t = widen(m)
        return t === Nothing ? Const(nothing) : t
    end
    # A known condition makes compaction drop blocks. Mostly avoid this: see JuliaLang/julia#66042.
    conds = Set(s.cond.id for s in code if s isa GotoIfNot && s.cond isa SSAValue)
    fold = rand(rng) < 0.1
    add(s, t, f) = (push!(out, s); push!(types, t); push!(flags, f); length(out))
    alltypes = Any[!fold && i in conds ? Bool : typ(i) for i in 1:N]
    for b in blocks
        lo = length(out) + 1
        for i in b
            s = code[i]; t = alltypes[i]; f = UInt32(0)
            if s isa Expr
                g = s.args[1]
                if g in (tuple, getfield, ===, isa, isdefined, Core.ifelse, typeassert) || s.head === :new
                    f = throws[i] ? UInt32(0) : REMOVABLE
                    if g === tuple
                        t = Tup
                    elseif s.head === :new
                        t = Pr
                    elseif g === getfield && firstarg[i] in (16, 32)
                        S = unmask(firstarg[i]); x = s.args[2]
                        xt = x isa SSAValue ? CC.widenconst(alltypes[x.id]) : Any
                        if x isa SSAValue && xt !== S
                            k = add(PiNode(x, S), S, REMOVABLE)
                            s = Expr(:call, getfield, OldRef(k), s.args[3])
                        end
                    end
                end
            elseif s isa PiNode
                f = REMOVABLE; s = PiNode(s.val, t)
            elseif s isa PhiNode
                f = REMOVABLE
            elseif s isa Union{GotoNode,GotoIfNot,ReturnNode}
                t = Any
            else
                f = REMOVABLE; t = s === nothing ? Const(nothing) : t
            end
            rename[i] = add(s, t, f)
        end
        push!(bl, lo:length(out))
    end
    re(@nospecialize x) = x isa SSAValue ? SSAValue(rename[x.id]) : x isa OldRef ? SSAValue(x.id) : x
    for i in eachindex(out)
        s = out[i]
        out[i] = s isa Expr ? Expr(s.head, map(re, s.args)...) : s isa PiNode ? PiNode(re(s.val), s.typ) :
            s isa GotoIfNot ? GotoIfNot(re(s.cond), s.dest) : s isa ReturnNode ? ReturnNode(re(s.val)) :
            s isa PhiNode ? (vs = Vector{Any}(undef, length(s.values));
                for j in eachindex(vs); isassigned(s.values, j) && (vs[j] = re(s.values[j])); end; PhiNode(s.edges, vs)) : re(s)
    end
    return Prog(out, types, flags, bl, preds, succs)
end
struct OldRef; id::Int; end

const ARGT = Any[Any, Any, Bool]
copyphi(v) = (w = Vector{Any}(undef, length(v)); for j in eachindex(v); isassigned(v, j) && (w[j] = v[j]); end; w)
copystmt(@nospecialize s) = s isa Expr ? Expr(s.head, s.args...) : s isa PhiNode ? PhiNode(copy(s.edges), copyphi(s.values)) : s
function make_ir(p::Prog)
    N = length(p.code); lines = zeros(Int32, 3N)
    foreach(i -> lines[3i-2] = i + 100, 1:N)
    is = CC.InstructionStream(Any[copystmt(s) for s in p.code], copy(p.types), CC.CallInfo[CC.NoCallInfo() for _ in 1:N], lines, copy(p.flags))
    bbs = [CC.BasicBlock(CC.StmtRange(first(r), last(r)), b == 1 ? [0; p.preds[b]] : copy(p.preds[b]), copy(p.succs[b])) for (b, r) in enumerate(p.blocks)]
    cfg = CC.CFG(bbs, Int[first(r) for r in p.blocks[2:end]])
    return CC.IRCode(is, cfg, CC.DebugInfoStream(lines), copy(ARGT), Expr[], CC.VarState[])
end
function copy_ir(ir)
    ir = CC.copy(ir)
    map!(copystmt, ir.stmts.stmt, ir.stmts.stmt); map!(copystmt, ir.new_nodes.stmts.stmt, ir.new_nodes.stmts.stmt)
    return ir
end

function verify_error(ir)
    err = Pipe(); msg = nothing
    Base.link_pipe!(err; reader_supports_async=true, writer_supports_async=true)
    try
        redirect_stdio(() -> CC.verify_ir(ir), stderr=err, stdout=err)
    catch
        msg = ""
    end
    close(err.in)
    text = read(err, String)
    return msg === nothing ? nothing : String(first(split(text, '\n')))
end
ok(ir) = try redirect_stdio(() -> CC.verify_ir(ir, false), stderr=devnull, stdout=devnull); true catch; false end

ranges(ir) = [first(b.stmts):last(b.stmts) for b in ir.cfg.blocks]

"A generated program, its inputs, and its runs (without those that use undefined values)."
function gen(rng)
    while true
        code, blocks, preds, succs = random_prog(rng)
        inputs = [begin
            v = Any[input(rng) for _ in 1:12]; v[3] = rand(rng, Bool); v end for _ in 1:16]
        p = typed(rng, code, blocks, preds, succs, inputs)
        p === nothing && continue
        runs = [(inp, trace(p.code, p.blocks, inp)) for inp in inputs]
        filter!(x -> !x[2].undef, runs)
        return p, runs
    end
end

hastype(@nospecialize(v), @nospecialize(t)) = t isa Const ? v === t.val : v isa CC.widenconst(t)

# `adce_pass!` narrows a φ-node to the types of its uses. Other values can still reach it, but then no
# use may run. So these φ-nodes are exempt, and their uses are not.
narrowed(ir, i) = ir.stmts.stmt[i] isa PhiNode && CC.has_flag(ir.stmts.flag[i], CC.IR_FLAG_REFINED)

"The first difference between the runs before and `ir`, or `nothing`."
function differs(runs, ir)
    ok(ir) || return "verify_ir: $(verify_error(ir))"
    c = CC.compact!(copy_ir(ir)); rs = ranges(c); loose = false
    for (inp, r) in runs
        badtype = 0
        q = trace(c.stmts.stmt, rs, inp, (i, @nospecialize(v), args) -> v === UNDEF || c.stmts.stmt[i] === nothing || hastype(v, c.stmts.type[i]) || narrowed(c, i) || (badtype = i))
        badtype == 0 || r.events[end] === :long || return "a value is not in the type of its statement"
        r.events[end] === :long && (n = min(length(r.events), length(q.events)) - 1;
            same(r.events[1:n], q.events[1:n]) && continue)
        q.undef && return "undef used"
        same(r.events, q.events) || return "another trace"
        q.loose && !r.loose && (loose = true)
    end
    loose && count!("Core.ifelse gets an undefined value")
    return nothing
end

function attempt(f)
    try
        return f(), nothing
    catch e
        e isa InterruptException && rethrow()
        return nothing, e
    end
end

function show_ir(io, ir)
    for (b, bb) in enumerate(ir.cfg.blocks)
        println(io, "  #$b preds=$(bb.preds) succs=$(bb.succs)")
        for i in bb.stmts
            for k in 1:length(ir.new_nodes)
                ir.new_nodes.info[k].pos == i && println(io, "    new %$(length(ir.stmts)+k) = $(ir.new_nodes.stmts.stmt[k]) :: $(ir.new_nodes.stmts.type[k]) $(ir.new_nodes.info[k].attach_after ? "after" : "before") ")
            end
            println(io, "    %$i = $(ir.stmts.stmt[i]) :: $(ir.stmts.type[i]) f=$(ir.stmts.flag[i])")
        end
    end
end

## Encoding, as in compact.jl

enclit(@nospecialize x) = x === nothing ? "null" : x isa Bool ? (x ? "true" : "false") : x isa Int ? string(x) :
    istoken(x) ? ja(["\"t\"", enclit(x isa CC.UndefToken)]) :
    x isa Pr ? (isdefined(x, :b) ? ja(["\"p\"", enclit(x.a), enclit(x.b)]) : ja(["\"p\"", enclit(x.a)])) : error("literal $x")
encv(@nospecialize x) = x isa SSAValue ? ja(["\"s\"", x.id]) : x isa Argument ? ja(["\"a\"", x.n]) :
    x isa QuoteNode ? enclit(x.value) : enclit(x)
const NAMES = Dict{Any,Int}(obs => 1, askb => 2, asku => 3, getfield => 12, isdefined => 13, tuple => 20, (===) => 21, Core.ifelse => 22)
function encs(@nospecialize s)
    s isa GotoNode && return ja(["\"g\"", s.label])
    s isa GotoIfNot && return ja(["\"gn\"", encv(s.cond), s.dest])
    s isa ReturnNode && return ja(["\"r\"", isdefined(s, :val) ? encv(s.val) : "\"u\""])
    s isa PiNode && return ja(["\"pi\"", encv(s.val), enct(s.typ)])
    s isa PhiNode && return ja(["\"phi\"", ja(Int.(s.edges)),
        ja([isassigned(s.values, j) ? encv(s.values[j]) : "\"u\"" for j in eachindex(s.values)])])
    s isa Expr || return ja(["\"v\"", encv(s)])
    s.head === :throw_undef_if_not && return ja(["\"t\"", encv(s.args[2])])
    s.head === :new && return ja(["\"x\"", 10, ja([encv(x) for x in s.args[2:end]])])
    f = s.args[1]
    (f === isa || f === typeassert) && return ja(["\"x\"", (f === isa ? 100 : 200) + typebits(s.args[3]), ja([encv(s.args[2])])])
    return ja(["\"x\"", NAMES[f], ja([encv(x) for x in s.args[2:end]])])
end
typebits(@nospecialize T) = sum((k for (A, k) in ATOMS if A <: T); init=0)
function enct(@nospecialize t)
    t === Any && return "\"any\""
    t isa Const && return ja(["\"c\"", enclit(t.val)])
    t isa CC.PartialStruct && return enct(t.typ)
    m = typebits(t)
    return m == 0 ? "\"bot\"" : m == 1 ? "\"not\"" : m == 2 ? "\"bool\"" : m == 4 ? "\"int\"" : m == 16 ? "\"tup\"" :
        m == 32 ? "\"str\"" : string(m)
end
enci(i) = ja([encs(i[:stmt]), enct(i[:type]), Int(i[:flag]), i[:line][1]])
encn(ns, k) = ja([enci(ns.stmts[k]), ns.info[k].pos, enclit(ns.info[k].attach_after)])
encb(b) = ja([first(b.stmts), last(b.stmts), ja(b.preds), ja(b.succs)])
codeof(ir) = ja([enci(ir.stmts[i]) for i in 1:length(ir.stmts)])
newof(ir) = ja([encn(ir.new_nodes, k) for k in 1:length(ir.new_nodes)])
encir(ir) = jo("s" => codeof(ir), "b" => ja(map(encb, ir.cfg.blocks)), "i" => ja(ir.cfg.index), "n" => newof(ir))

const counts = Dict{String,Int}()
const smallest = Dict{String,Any}()
count!(k) = counts[k] = get(counts, k, 0) + 1

"One pass on a copy of `ir`: the case for the model, the result, and what is wrong with it."
function step(pass, ir, runs)
    head = ("ic" => "\"$pass\"", "args" => ja(map(enct, ARGT)), "code" => codeof(ir),
        "b" => ja(map(encb, ir.cfg.blocks)), "new" => newof(ir), "swap" => enclit(SWAP))
    out, e = attempt(() -> pass === :sroa ? (CC.sroa_pass!(copy_ir(ir)), true) : Tuple(CC.adce_pass!(copy_ir(ir))))
    e === nothing || return (head..., "exp" => errj(e)), nothing, "throws $(nameof(typeof(e))) $(e isa AssertionError ? e.msg : "")"
    res, made = out
    # An `ifelse` with a pruned value, whose other value is undefined or pruned too, becomes a token.
    # The interpreter reads a token as an undefined value. No run may use it.
    wrong = differs(runs, res)
    any(hastoken, [res.stmts.stmt; res.new_nodes.stmts.stmt]) && count!("$pass: a token in the result")
    if wrong === nothing
        # The pass must have nothing to do on its own result. This is counted, but not a failure.
        out2, e = attempt(() -> (x = CC.compact!(CC.compact!(copy_ir(res), pass === :adce), pass === :adce);
            a = encir(x); a == encir(CC.compact!(pass === :sroa ? CC.sroa_pass!(x) : CC.adce_pass!(x)[1], pass === :adce))))
        if out2 !== true
            k = e === nothing ? "$pass: a second run changes the IR" : "$pass: a second run throws"
            count!(k)
            haskey(smallest, k) && length(smallest[k][1].stmts) <= length(ir.stmts) || (smallest[k] = (copy_ir(ir), copy_ir(res)))
        end
    end
    return (head..., "exp" => pass === :sroa ? encir(res) : ja([encir(res), enclit(made)])), res, wrong
end

# `--swap true` changes `lift_comparison_leaves!` so that it calls `finish_phi_nest!` before it
# replaces the comparison (see bugs/compiler-passes-lift-comparison-loop.yaml).
const SWAP = parse(Bool, get(OPTS, "swap", "false"))
if SWAP
    let src = read(joinpath(Sys.BINDIR, Base.DATAROOTDIR, "julia", "Compiler", "src", "ssair", "passes.jl"), String)
        from = first(findfirst("function lift_comparison_leaves!(@specialize(tfunc)", src))
        old = "    compact[idx] = (lifted_val::LiftedValue).val\n\n"; last = "    finish_phi_nest!(compact, nest)\n"
        at = findnext(old * last, src, from)
        Core.eval(CC, Meta.parse(src[from:prevind(src, first(at))] * last * old * "end", 1)[1])
    end
end

function main()
    rng = Xoshiro(SEED)
    exe = joinpath(@__DIR__, "..", "..", ".lake", "build", "bin", "compilerdiff")
    p = LEAN ? open(`$exe`, "r+") : nothing
    agree = 0; bad = String[]; n = 0
    reader = LEAN ? (@async for line in eachline(p.out)
        occursin("\"agree\":true", line) ? (agree += 1) : push!(bad, line)
    end) : nothing
    seen = 0
    while seen < CASES
        seed = rand(rng, UInt64)
        prog, runs = gen(Xoshiro(seed)); ir = make_ir(prog)
        ok(ir) || (count!("invalid input"); continue)
        seen += 1
        function go(name, pass, ir)
            c, res, wrong = step(pass, ir, runs); n += 1
            LEAN && println(p.in, jo("id" => "\"$seen:$name\"", c...))
            if wrong === nothing
                count!("$name: right")
            else
                k = "$name: " * replace(wrong, r"\d+" => "N"); count!(k)
                if !haskey(smallest, k) || length(smallest[k][1].stmts) > length(ir.stmts)
                    smallest[k] = (ir, res)
                end
            end
            return wrong === nothing ? res : nothing
        end
        out = go("sroa", :sroa, ir)
        out === nothing || (length(out.new_nodes) > 0 && count!("sroa: new nodes"); go("adce after sroa", :adce, out))
        # `adce_pass!` needs the `typeassert`s in the form that `sroa_pass!` gives them.
        any(s -> Meta.isexpr(s, :call) && s.args[1] === typeassert, prog.code) || go("adce", :adce, ir)
        seen % 100 == 0 && yield()
    end
    if LEAN
        close(p.in); wait(reader)
        foreach(l -> println("DISAGREE ", first(l, 20000)), first(sort!(bad; by=length), SHOW))
    end
    for (k, (ir, res)) in smallest
        SHOW > 0 || break
        println("=== ", k); show_ir(stdout, ir)
        res === nothing || (println(" after:"); show_ir(stdout, res))
    end
    foreach(((k, v),) -> println("COUNT ", rpad(k, 60), v), sort(collect(counts)))
    println("SEED $SEED ", LEAN ? "AGREE $agree of $n" : "no model")
    return LEAN && agree != n ? 1 : 0
end

abspath(PROGRAM_FILE) == @__FILE__() && exit(main())
