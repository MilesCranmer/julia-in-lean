# Differential test of the Lean model of `IncrementalCompact` (Compiler/src/ssair/ir.jl), in
# JuliaLean/Compiler/src/ssair/IncrementalCompact.lean, against the pinned Julia
# (66a914b83c971861d1ff169732955a965a517586).
#
# Run from julia-base, after `lake build compilerdiff`:
#     $JULIA difftest/compiler/compact.jl --cases 30000 --seed 1
#
# Two kinds of cases:
# * `cbb`: `compute_basic_blocks` of a random statement list.
# * `run`: a random valid `IRCode`, random `insert_node!` calls on it, and compaction with random
#   operations between the steps: insertions (`insert_node!` before every kind of SSA value,
#   `insert_node_here!`), deletions, replacements, `reprocess_phi_node!`, and reads. Constant
#   conditions make compaction kill edges. What every step returns, the counters, and whether
#   the use counts are right is compared, for a part of the cases the whole state too, then the
#   state at the end, the IR after `finish`, and the IR after one more `compact!`.
#
# An operation that throws ends the case, and the type of the exception is compared.
#
# Runs (seed, cases, agreement):
#   1, 40000, 40000 of 40000
#   2, 40000, 40000 of 40000

include(joinpath(@__DIR__, "common.jl"))
using .CFGSer: ja, jo, errj
using Random
using Core: SSAValue, Argument, GotoNode, GotoIfNot, ReturnNode, EnterNode, PhiNode, PhiCNode,
    UpsilonNode, PiNode, Const
const CC = Base.Compiler
const Old = CC.OldSSAValue
const New = CC.NewSSAValue
const REMOVABLE = CC.IR_FLAGS_REMOVABLE

## Encoding

const BigT = NTuple{64,Int}
mkbig(n) = ntuple(i -> n, 64)
const FS = (identity, +, string)

enclit(@nospecialize x) = x === nothing ? "null" : x isa Bool ? (x ? "true" : "false") :
    x isa Int ? string(x) : x isa BigT ? ja(["\"b\"", x[1]]) : error("literal $x")
encv(@nospecialize x) = x isa SSAValue ? ja(["\"s\"", x.id]) : x isa Old ? ja(["\"o\"", x.id]) :
    x isa New ? ja(["\"n\"", x.id]) : x isa Argument ? ja(["\"a\"", x.n]) :
    x isa QuoteNode ? enclit(x.value) : enclit(x)
encopt(x, f) = isdefined(x, f) ? encv(getfield(x, f)) : "\"u\""
encvals(vs) = ja([isassigned(vs, i) ? encv(vs[i]) : "\"u\"" for i in eachindex(vs)])
function encs(@nospecialize s)
    s isa GotoNode && return ja(["\"g\"", s.label])
    s isa GotoIfNot && return ja(["\"gn\"", encv(s.cond), s.dest])
    s isa ReturnNode && return ja(["\"r\"", encopt(s, :val)])
    s isa EnterNode && return ja(["\"e\"", s.catch_dest, encopt(s, :scope)])
    s isa PiNode && return ja(["\"pi\"", encv(s.val), enct(s.typ)])
    s isa PhiNode && return ja(["\"phi\"", ja(Int.(s.edges)), encvals(s.values)])
    s isa PhiCNode && return ja(["\"pc\"", encvals(s.values)])
    s isa UpsilonNode && return ja(["\"up\"", encopt(s, :val)])
    if s isa Expr
        s.head === :call && return ja(["\"x\"", findfirst(==(s.args[1]), FS), ja(map(encv, s.args[2:end]))])
        s.head === :leave && return ja(["\"l\"", ja(map(encv, s.args))])
        s.head === :throw_undef_if_not && return ja(["\"t\"", encv(s.args[2])])
        error("expr $s")
    end
    return ja(["\"v\"", encv(s)])
end
enct(@nospecialize t) = t === Any ? "\"any\"" : t === Union{} ? "\"bot\"" : t === Nothing ? "\"not\"" :
    t === Bool ? "\"bool\"" : t === Int ? "\"int\"" : t === BigT ? "\"big\"" :
    ja(["\"c\"", enclit((t::Const).val)])
enci(i) = ja([encs(i[:stmt]), enct(i[:type]), Int(i[:flag]), i[:line][1]])
encn(ns, k) = ja([enci(ns.stmts[k]), ns.info[k].pos, enclit(ns.info[k].attach_after)])
encnew(n::CC.NewInstruction) = ja([encs(n.stmt), enct(n.type), Int(n.flag), n.line === nothing ? "null" : n.line[1]])
encb(b) = ja([first(b.stmts), last(b.stmts), ja(b.preds), ja(b.succs)])
encir(ir) = jo("s" => ja([enci(ir.stmts[i]) for i in 1:length(ir.stmts)]), "b" => ja(map(encb, ir.cfg.blocks)),
    "i" => ja(ir.cfg.index), "n" => ja([encn(ir.new_nodes, k) for k in 1:length(ir.new_nodes)]))
encr(@nospecialize r) = r isa CC.Refined ? ja([encv(r.val), "true"]) : ja([encv(r), "false"])
encstate(c) = jo(
    "r" => ja([isassigned(c.result.stmt, i) ? enci(c.result[i]) : "\"undef\"" for i in 1:c.result_idx-1]),
    "rn" => ja(map(encr, c.ssa_rename)), "u" => ja(c.used_ssas), "nu" => ja(c.new_new_used_ssas),
    "lf" => ja(c.late_fixup), "p" => ja(c.perm),
    "nn" => ja([encn(c.new_new_nodes, k) for k in 1:length(c.new_new_nodes)]),
    "pn" => ja([encn(c.pending_nodes, k) for k in 1:length(c.pending_nodes)]),
    "pp" => ja(c.pending_perm), "b" => ja(map(encb, c.cfg_transform.result_bbs)),
    "br" => ja(c.cfg_transform.bb_rename_succ),
    "st" => ja([c.idx, c.result_idx, c.active_bb, c.active_result_bb, c.new_nodes_idx]))

## Random IR

pick(rng, xs) = xs[rand(rng, 1:length(xs))]
lit(rng) = pick(rng, Any[nothing, true, false, 1, 2, 3, mkbig(1)])
const TYPES = Any[Any, Any, Int, Bool, Nothing, BigT, Const(1), Const(true), Const(false), Const(nothing),
    Const(mkbig(2)), Union{}]
const ARGT = Any[Any, Bool, Int, Const(3)]
flag(rng) = (r = rand(rng); UInt32(r < 0.5 ? REMOVABLE : r < 0.6 ? CC.IR_FLAGS_EFFECTS : r < 0.65 ? REMOVABLE | CC.IR_FLAG_REFINED : 0))

"Random successor lists in the shape of terminators: `(kind, target)` per block."
function skeleton(rng)
    n = rand(rng, 1:7)
    kinds = Tuple{Symbol,Int}[]
    for b in 1:n
        r = rand(rng)
        t = rand(rng) < 0.05 ? 1 : rand(rng, min(2, n):n)
        push!(kinds, b == n ? (r < 0.2 ? (:goto, t) : r < 0.3 ? (:unreachable, 0) : (:return, 0)) :
            r < 0.45 && t != b + 1 ? (:gotoifnot, t) : r < 0.6 ? (:goto, t) : r < 0.68 ? (:return, 0) :
            r < 0.78 && t != b + 1 && t != 1 ? (:enter, t) : r < 0.83 ? (:leave, 0) : r < 0.86 ? (:throw, 0) : (:fall, 0))
    end
    return kinds
end

struct Gen; rng::Xoshiro; ir::CC.IRCode; dt; end

"SSA values that may be used at statement `at` of block `b` (`at` may be one past the end)."
function defs(g::Gen, b, at, ids=1:length(g.ir.stmts))
    ir = g.ir
    filter(collect(ids)) do i
        s = ir.stmts.stmt[i]
        (s isa Union{GotoNode,GotoIfNot,ReturnNode,UpsilonNode,Nothing,EnterNode} || Meta.isexpr(s, :leave)) && return false
        bi = CC.block_for_inst(ir.cfg, i)
        bi == b ? i < at : CC.dominates(g.dt, bi, b)
    end
end
function operand(g::Gen, b, at; extra=Any[])
    rng = g.rng; r = rand(rng)
    ds = defs(g, b, at)
    r < 0.15 && return lit(rng)
    r < 0.3 && return Argument(rand(rng, 1:length(ARGT)))
    r < 0.45 && !isempty(extra) && return pick(rng, extra)
    return isempty(ds) ? Argument(rand(rng, 1:length(ARGT))) : SSAValue(pick(rng, ds))
end
call(rng, f) = Expr(:call, FS[rand(rng, 1:3)], Any[f() for _ in 1:rand(rng, 0:2)]...)
function simple(rng, f)
    r = rand(rng)
    r < 0.7 ? call(rng, f) : r < 0.85 ? PiNode(f(), pick(rng, TYPES)) :
        r < 0.9 ? Expr(:throw_undef_if_not, :x, f()) : r < 0.95 ? (rand(rng, Bool) ? nothing : f()) : UpsilonNode(f())
end

function random_ir(rng)
    kinds = skeleton(rng); n = length(kinds)
    code = Any[]; blocks = CC.BasicBlock[]; nphis = Int[]
    for (b, (k, _)) in enumerate(kinds)
        lo = length(code) + 1
        np = rand(rng, (0, 0, 1, 1, 2)); nb = rand(rng, 0:3)
        (k in (:fall, :throw) && np + nb == 0) && (nb = 1)
        append!(code, fill(nothing, np + nb + !(k in (:fall, :throw))))
        push!(nphis, np)
        push!(blocks, CC.BasicBlock(CC.StmtRange(lo, length(code)), Int[], Int[]))
    end
    edge(a, b) = (push!(blocks[a].succs, b); push!(blocks[b].preds, a))
    push!(blocks[1].preds, 0)
    for (b, (k, t)) in enumerate(kinds)
        k in (:return, :unreachable, :throw) && continue
        k === :fall || k === :leave || edge(b, t)
        k === :enter && push!(blocks[t].preds, 0)
        k === :goto || edge(b, b + 1)
    end
    N = length(code)
    types = Any[pick(rng, TYPES) for _ in 1:N]; flags = UInt32[flag(rng) for _ in 1:N]
    lines = zeros(Int32, 3N); foreach(i -> lines[3i-2] = rand(rng, 1:50), 1:N)
    is = CC.InstructionStream(code, types, CC.CallInfo[CC.NoCallInfo() for _ in 1:N], lines, flags)
    cfg = CC.CFG(blocks, Int[first(blocks[i].stmts) for i in 2:n])
    ir = CC.IRCode(is, cfg, CC.DebugInfoStream(lines), copy(ARGT), Expr[], CC.VarState[])
    g = Gen(rng, ir, CC.construct_domtree(blocks))
    # mark statement slots so that `defs` sees values everywhere, then fill them in
    for i in 1:N; code[i] = Expr(:call, FS[1]); end
    enters = Int[]
    for (b, (k, t)) in enumerate(kinds)
        l = last(blocks[b].stmts)
        c = rand(rng)
        k === :gotoifnot && (code[l] = GotoIfNot(c < 0.25 ? false : c < 0.45 ? true : operand(g, b, l), t))
        k === :goto && (code[l] = GotoNode(t))
        k === :return && (code[l] = ReturnNode(operand(g, b, l)))
        k === :unreachable && (code[l] = ReturnNode())
        k === :enter && (code[l] = c < 0.7 ? EnterNode(t) : EnterNode(t, operand(g, b, l)); push!(enters, l))
        k === :leave && (code[l] = Expr(:leave))
        # A terminator is not removable in real IR. `simple_dce!` would erase it.
        k in (:fall, :throw) || rand(rng) < 0.03 || (flags[l] = 0)
        k in (:return, :unreachable) || k in (:fall, :throw) || (types[l] = Any)
        k === :throw && (types[l] = Union{})
        b < n && k !== :throw && l == last(blocks[b].stmts) && types[l] === Union{} && k === :fall && (types[l] = Any)
    end
    ups = Int[]
    for b in 1:n
        lo = first(blocks[b].stmts); hi = last(blocks[b].stmts)
        catchb = any(((k, t),) -> k === :enter && t == b, kinds)
        body = hi - !(kinds[b][1] in (:fall, :throw))
        for i in lo:body
            if i < lo + nphis[b]
                if catchb
                    code[i] = PhiCNode(Any[])
                else
                    ps = [p for p in blocks[b].preds if b == 1 || p != 0]
                    rand(rng) < 0.15 && !isempty(ps) && deleteat!(ps, rand(rng, 1:length(ps)))
                    shuffle!(rng, ps)
                    vals = Vector{Any}(undef, length(ps))
                    for (j, p) in enumerate(ps)
                        rand(rng) < 0.07 && continue
                        vals[j] = p == 0 ? lit(rng) : operand(g, p, last(blocks[p].stmts) + 1)
                    end
                    code[i] = PhiNode(Int32.(ps), vals)
                end
            else
                code[i] = simple(rng, () -> operand(g, b, i))
                code[i] isa UpsilonNode && push!(ups, i)
                code[i] isa Union{UpsilonNode} && types[i] isa Const && (types[i] = Any)
            end
            types[i] === Union{} && code[i] === nothing && (types[i] = Nothing)
        end
    end
    # A `PhiCNode` takes upsilons from anywhere, a `leave` takes `:enter`s that dominate it.
    for i in 1:N
        s = code[i]
        s isa PhiCNode && !isempty(ups) && append!(s.values, Any[SSAValue(pick(rng, ups)) for _ in 1:rand(rng, 0:2)])
        if Meta.isexpr(s, :leave)
            b = CC.block_for_inst(cfg, i)
            es = [e for e in enters if (eb = CC.block_for_inst(cfg, e); eb != b && CC.dominates(g.dt, eb, b))]
            append!(s.args, isempty(es) ? Any[nothing] : Any[SSAValue(pick(rng, es))])
        end
    end
    return g
end

newinst(rng, @nospecialize(s), line=rand(rng, Bool) ? nothing : (Int32(rand(rng, 51:99)), Int32(0), Int32(0))) =
    CC.NewInstruction(s, s isa UpsilonNode ? Any : pick(rng, TYPES), CC.NoCallInfo(), line, flag(rng))

"Random `insert_node!`s on the IR before compaction, and uses of the new nodes."
function pre!(g::Gen, log, pre)
    rng = g.rng; ir = g.ir; N = length(ir.stmts)
    for _ in 1:rand(rng, (0, 0, 1, 2, 3, 4))
        b = rand(rng, 1:length(ir.cfg.blocks)); st = ir.cfg.blocks[b].stmts
        pos = rand(rng, st); after = rand(rng) < 0.4
        after && pos == last(st) && CC.isterminator(ir.stmts.stmt[pos]) && rand(rng) < 0.95 && (after = false)
        news = [SSAValue(N + k) for k in 1:length(ir.new_nodes) if ir.new_nodes.info[k].pos < pos && CC.block_for_inst(ir, N + k) == b]
        if rand(rng) < 0.25
            pos = first(st)
            ps = [p for p in ir.cfg.blocks[b].preds if p != 0]
            after = rand(rng) < 0.3 && ir.stmts.stmt[pos] isa PhiNode
            s = PhiNode(Int32.(ps), Any[rand(rng) < 0.2 ? SSAValue(N + rand(rng, 1:length(ir.new_nodes)+1)) :
                                        operand(g, p, last(ir.cfg.blocks[p].stmts) + 1) for p in ps])
        else
            s = simple(rng, () -> operand(g, b, pos + after; extra=news))
        end
        n = newinst(rng, s)
        push!(pre, ja(["\"ins\"", pos, encnew(n), enclit(after)]))
        id = CC.insert_node!(ir, SSAValue(pos), n, after).id
        push!(log, string(id))
        # use it later in the block, or in a φ-node that takes a value from the block
        for i in pos+1:last(st)
            t = ir.stmts.stmt[i]
            rand(rng) < 0.3 || continue
            t = t isa GotoIfNot ? GotoIfNot(SSAValue(id), t.dest) : t isa ReturnNode && isdefined(t, :val) ? ReturnNode(SSAValue(id)) :
                Meta.isexpr(t, :call) ? Expr(:call, t.args..., SSAValue(id)) : continue
            s isa UpsilonNode && continue
            push!(pre, ja(["\"set\"", i, encs(t)]))
            ir.stmts.stmt[i] = t
        end
        for i in 1:N
            t = ir.stmts.stmt[i]
            j = t isa PhiNode ? findfirst(==(b), t.edges) : nothing
            (j === nothing || s isa UpsilonNode || rand(rng) < 0.5) && continue
            t = PhiNode(copy(t.edges), copy(t.values)); t.values[j] = SSAValue(id)
            push!(pre, ja(["\"set\"", i, encs(t)]))
            ir.stmts.stmt[i] = t
        end
        if s isa UpsilonNode
            for i in 1:N
                t = ir.stmts.stmt[i]
                t isa PhiCNode && rand(rng) < 0.5 || continue
                t = PhiCNode(push!(copy(t.values), SSAValue(id)))
                push!(pre, ja(["\"set\"", i, encs(t)]))
                ir.stmts.stmt[i] = t
            end
        end
    end
end

## Operations while compacting

used(c) = try
    ja([enclit(CC._oracle_check(c)[1] === nothing), c.idx, c.result_idx, c.active_bb, c.active_result_bb])
catch e
    errj(e)
end

"A value that a statement in the result may use now, or (`pending`) one that is inserted later on."
function cval(rng, c, pending=false)
    r = rand(rng)
    r < 0.2 && return lit(rng)
    r < 0.4 && return Argument(rand(rng, 1:length(ARGT)))
    r < 0.55 && length(c.new_new_nodes) > 0 && return New(-rand(rng, 1:length(c.new_new_nodes)))
    if pending && r < 0.8
        return Old(rand(rng, 1:length(c.ssa_rename)))
    end
    ds = [i for i in 1:c.result_idx-1 if !(c.result.stmt[i] isa Union{GotoNode,GotoIfNot,ReturnNode,UpsilonNode,Nothing})]
    return isempty(ds) ? Argument(1) : SSAValue(pick(rng, ds))
end

"Whether the new or pending node `id` is already compacted. Its old statement shares memory with the result."
function done(c, id)
    id -= length(c.ir.stmts); id <= 0 && return false
    id <= length(c.ir.new_nodes) && return id in c.perm[1:c.new_nodes_idx-1]
    id -= length(c.ir.new_nodes)
    return id <= length(c.pending_nodes) && !(id in c.pending_perm)
end

"The operation, its encoding, and what it returns (encoded)."
function random_op(rng, c, old, wild)
    N = length(c.ir.stmts); r = rand(rng); last_ = c.result_idx - 1
    last_ < 1 && return nothing
    line = (Int32(rand(rng, 51:99)), Int32(0), Int32(0))
    before() = (q = rand(rng); q < 0.4 ? SSAValue(rand(rng, 1:last_)) :
        q < 0.75 && c.idx <= N ? Old(rand(rng, c.idx:N)) :
        q < 0.85 && length(c.new_new_nodes) > 0 ? New(-rand(rng, 1:length(c.new_new_nodes))) :
        q < 0.95 && !isempty(c.pending_perm) ? Old(N + length(c.ir.new_nodes) + pick(rng, c.pending_perm)) :
        wild ? pick(rng, Any[Old(rand(rng, 1:N)), SSAValue(rand(rng, 1:N))]) : SSAValue(last_))
    if r < 0.2
        n = newinst(rng, simple(rng, () -> cval(rng, c)), line); rev = rand(rng, Bool)
        return ja(["\"here\"", encnew(n), enclit(rev)]), () -> string(CC.insert_node_here!(c, n, rev).id)
    elseif r < 0.6
        b = before()
        n = newinst(rng, simple(rng, () -> cval(rng, c, b isa Old)))
        after = rand(rng, Bool)
        return ja(["\"ins\"", encv(b), encnew(n), enclit(after)]), () -> encv(CC.insert_node!(c, b, n, after))
    elseif r < 0.68
        CC.isterminator(c.result.stmt[last_]) && !wild && return nothing
        return ja(["\"del\""]), () -> (CC.delete_inst_here!(c); "null")
    elseif r < 0.85
        x = pick(rng, Any[SSAValue(rand(rng, 1:last_)), Old(rand(rng, 1:N)), rand(rng, 1:N), New(-rand(rng, 1:length(c.new_new_nodes)+1))])
        x isa Old && x.id < c.idx && !wild && return nothing
        x isa Old && done(c, x.id) && return nothing
        x isa New && -x.id > length(c.new_new_nodes) && !wild && return nothing
        t = try x isa Int ? (x < c.result_idx ? c.result.stmt[x] : c.ir.stmts.stmt[x]) : c[x][:stmt] catch; nothing end
        if t isa GotoIfNot
            s = GotoIfNot(rand(rng, Bool), t.dest)
        elseif CC.isterminator(t) || t isa Union{PhiNode,PhiCNode,UpsilonNode}
            return nothing
        else
            s = rand(rng) < 0.3 ? nothing : call(rng, () -> x isa Old || (x isa Int && x >= c.result_idx) ?
                (rand(rng, Bool) ? lit(rng) : Argument(2)) : cval(rng, c))
        end
        s isa Expr && encs(s) == encs(t) && return nothing
        return ja(["\"set\"", encv(x), encs(s)]), () -> (c[x] = s; "null")
    elseif r < 0.92
        c.result.stmt[last_] isa PhiNode || return nothing
        return ja(["\"re\""]), () -> enclit(CC.reprocess_phi_node!(CC.SimpleInferenceLattice.instance, c, c.result.stmt[last_], old))
    else
        q = rand(rng)
        x, y = (rand(rng) < 0.5 && length(c.new_new_nodes) > 0 ? New(-rand(rng, 1:length(c.new_new_nodes))) :
            SSAValue(rand(rng, 1:last_)) for _ in 1:2)
        # `block_for_inst` reads past the end of `result_bbs` once the last block is finished.
        q < 0.6 && c.active_result_bb > length(c.cfg_transform.result_bbs) && return nothing
        q < 0.6 && return ja(["\"dom\"", encv(x), encv(y)]), () -> enclit(CC.dominates_ssa(c, CC.construct_domtree(c.cfg_transform.result_bbs), x, y))
        rand(rng) < 0.3 && (x = Old(rand(rng, 1:length(c.ssa_rename)+1)))
        x isa Old && done(c, x.id) && return nothing
        q < 0.8 && return ja(["\"ty\"", encv(x)]), () -> enct(CC.argextype(x, c))
        return ja(["\"get\"", encv(x)]), () -> enci(c[x])
    end
end

mutable struct Stats; counts::Dict{String,Int}; end
count!(st, k) = (st.counts[k] = get(st.counts, k, 0) + 1)
ok(f) = try f(); true catch e; e isa InterruptException && rethrow(); false end
valid(ir) = ok(() -> CC.verify_ir(ir, false))

function run_case(rng, st)
    g = random_ir(rng); ir = g.ir
    code = ja([enci(ir.stmts[i]) for i in 1:length(ir.stmts)]); bs = ja(map(encb, ir.cfg.blocks))
    log = String[]; pre = String[]; ops = String[]
    pre!(g, log, pre)
    allow = rand(rng) < 0.6; full = rand(rng) < 0.1
    v0 = valid(ir)
    count!(st, v0 ? "valid input" : "invalid input")
    head = ("ic" => "\"run\"", "args" => ja(map(enct, ARGT)), "code" => code, "b" => bs, "cfg" => enclit(allow),
        "full" => enclit(full), "pre" => ja(pre))
    done(what) = (count!(st, what); (head..., "ops" => ja(ops), "exp" => ja(log)))
    script = rand(rng) < 0.6; wild = script && rand(rng) < 0.15
    c = try CC.IncrementalCompact(ir, allow) catch e
        e isa InterruptException && rethrow(); push!(log, errj(e)); return done("constructor throws")
    end
    snap() = full ? encstate(c) : "null"
    while true
        x = try CC.iterate_compact(c) catch e
            e isa InterruptException && rethrow(); push!(log, errj(e)); return done("step throws $(nameof(typeof(e)))")
        end
        push!(log, ja([x === nothing ? "null" : ja([x.first, x.second]), used(c), snap()]))
        x === nothing && break
        step = String[]
        while script && rand(rng) < 0.3 && length(ops) < 40
            op = random_op(rng, c, x.first, wild)
            op === nothing && continue
            push!(step, op[1])
            r = try op[2]() catch e
                e isa InterruptException && rethrow(); push!(log, errj(e)); push!(ops, ja(step))
                return done("operation throws $(nameof(typeof(e)))")
            end
            push!(log, ja([r, used(c), snap()]))
        end
        push!(ops, ja(step))
    end
    push!(log, encstate(c))
    ir2 = try CC.finish(c) catch e
        e isa InterruptException && rethrow(); push!(log, errj(e)); return done("finish throws $(nameof(typeof(e)))")
    end
    push!(log, ja([encir(ir2), used(c)]))
    what = "$(v0 ? "valid" : "invalid") $(script ? "script" : "plain") $(allow ? "cfg" : "nocfg"): "
    v0 && count!(st, what * "output " * (valid(ir2) ? "valid" : "INVALID"))
    v0 && count!(st, what * "counts " * (startswith(used(c), "[true") ? "right" : "WRONG"))
    one = encir(ir2)
    ir3 = try CC.compact!(ir2, allow) catch e
        e isa InterruptException && rethrow(); push!(log, errj(e)); return done("second throws $(nameof(typeof(e)))")
    end
    push!(log, encir(ir3))
    v0 && !script && count!(st, what * "second " * (one == log[end] ? "same" : "DIFFERENT"))
    return done("complete")
end

function cbb_case(rng, st)
    n = rand(rng, 1:14)
    code = Any[]
    for i in 1:n
        r = rand(rng); t = rand(rng, 1:n)
        push!(code, r < 0.15 ? GotoIfNot(true, t) : r < 0.25 ? GotoNode(t) : r < 0.32 ? ReturnNode(1) :
            r < 0.4 ? EnterNode(rand(rng, 0:n)) : r < 0.45 ? Expr(:leave, SSAValue(t)) :
            r < 0.6 ? (k = rand(rng, 0:2); PhiNode(Int32[rand(rng, 1:n) for _ in 1:k], Any[1 for _ in 1:k])) :
            r < 0.75 ? nothing : Expr(:call, FS[1]))
    end
    exp = try cfg = CC.compute_basic_blocks(copy(code)); ja([ja(map(encb, cfg.blocks)), ja(cfg.index)]) catch e
        e isa InterruptException && rethrow(); errj(e)
    end
    count!(st, "cbb")
    return ("ic" => "\"cbb\"", "code" => ja(map(encs, code)), "exp" => exp)
end

function main(args)
    opts = Dict("cases" => "2000", "seed" => "1", "show" => "5",
                "exe" => joinpath(@__DIR__, "..", "..", ".lake", "build", "bin", "compilerdiff"))
    for i in 1:2:length(args)
        opts[args[i][3:end]] = args[i+1]
    end
    rng = Xoshiro(parse(Int, opts["seed"])); n = parse(Int, opts["cases"])
    st = Stats(Dict{String,Int}())
    p = open(`$(opts["exe"])`, "r+")
    agree = 0; bad = String[]
    reader = @async for line in eachline(p.out)
        occursin("\"agree\":true", line) ? (agree += 1) : push!(bad, line)
    end
    for id in 1:n
        seed = rand(rng, UInt64); r = Xoshiro(seed)
        println(p.in, jo("id" => "\"$id:$seed\"", (rand(r) < 0.15 ? cbb_case(r, st) : run_case(r, st))...))
        yield()
    end
    close(p.in); wait(reader)
    foreach(l -> println("DISAGREE ", first(l, 60000)), first(sort!(bad; by=length), parse(Int, opts["show"])))
    foreach(((k, v),) -> println("COUNT ", rpad(k, 50), v), sort!(collect(st.counts)))
    println("SEED $(opts["seed"]) AGREE $agree of $n")
    return isempty(bad) && agree == n ? 0 : 1
end

abspath(PROGRAM_FILE) == @__FILE__() && exit(main(ARGS))
