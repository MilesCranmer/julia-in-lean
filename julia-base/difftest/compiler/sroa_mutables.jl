# Differential test of the Lean model of SROA for mutable objects
# (JuliaLean/Compiler/src/ssair/passes/Mutable.lean) against the pinned Julia
# (66a914b83c971861d1ff169732955a965a517586).
#
# Run from julia-base, after `lake build compilerdiff`:
#     $JULIA difftest/compiler/sroa_mutables.jl --cases 50000 --seed 1 [--show 1]
#
# Each case is a random CFG with one allocation of a mutable struct that has one to three fields. The
# allocation can leave fields undefined. Half of the cases go through `sroa_mutables!`, the others
# through `try_resolve_finalizer!`. The statements and the inserted nodes are compared, or the type
# of the exception. Some cases are not
# valid: a use without the allocation, uses out of order, or an unreachable predecessor.
#
# The script also runs the valid IR before and after the pass on random paths. After `sroa_mutables!`
# each load and `isdefined` must give the same value as before (a difference is a failure). For the
# finalizer it counts the results that do not call it exactly once after the last use, for each
# registration on a path that returns (known: JuliaLang/julia #65809, #66088).
#
# Runs (seed, cases, agreement):
#   Julia 1.15.0-DEV.1496 (66a914b83c):
#   seed 1  60000 of 60000 agree, no wrong value; 8259 inlined finalizers are right, 502 wrong
#   seed 2  60000 of 60000 agree, no wrong value; 8263 inlined finalizers are right, 457 wrong

using Random
const CC = Base.Compiler
const OPTS = Dict{String,String}(ARGS[i][3:end] => ARGS[i+1] for i in 1:2:length(ARGS))
const CASES = parse(Int, get(OPTS, "cases", "20000"))
const SEED = parse(Int, get(OPTS, "seed", "1"))
const SHOW = parse(Int, get(OPTS, "show", "1"))
const BATCH = 10_000

mutable struct F1; a; F1() = new(); end
mutable struct F2; a; b; F2() = new(); end
mutable struct F3; a; b; c; F3() = new(); end
const TYPES = (F1, F2, F3)
const NOTHROW = CC.IR_FLAG_NOTHROW

## Generator

struct Case
    ir::CC.IRCode
    alloc::Int
    nfields::Int
    uses::Vector{CC.SSAUse}
    defs::Vector{Int}
    finalizer::Int # or 0
    valid::Bool
end

function make_ir(code, types, blocks)
    src = copy((Meta.@lower 1 + 1).args[1])
    n = length(code)
    src.code = Any[nothing for _ in 1:n]
    src.ssavaluetypes = Any[Any for _ in 1:n]
    src.debuginfo = Core.DebugInfo(:none)
    src.ssaflags = zeros(UInt32, n)
    ir = CC.inflate_ir(src)
    for i in 1:n
        ir.stmts.stmt[i] = code[i]
        ir.stmts.type[i] = types[i]
    end
    empty!(ir.argtypes); append!(ir.argtypes, Any[Any, Any, Any])
    return CC.IRCode(ir, ir.stmts, CC.CFG(blocks, Int[first(b.stmts) for b in blocks[2:end]]), ir.new_nodes)
end

function random_case(rng, fin)
    n = rand(rng, 1:7)
    succs = map(1:n) do i
        r = rand(rng); d = rand(rng, max(1, min(2, n)):n)
        d == 1 && return Int[] # block 1 has no predecessors
        i == n ? (r < 0.7 ? Int[] : [d]) :
            r < 0.45 ? (d == i + 1 ? [d] : [d, i + 1]) : r < 0.65 ? [d] : r < 0.93 ? [i + 1] : Int[]
    end
    preds = [[p for p in 1:n if b in succs[p]] for b in 1:n]
    pushfirst!(preds[1], 0)
    domtree = CC.construct_domtree([CC.BasicBlock(CC.StmtRange(1, 0), preds[i], succs[i]) for i in 1:n])
    reachable = [i for i in 1:n if !CC.bb_unreachable(domtree, i)]
    home = rand(rng) < 0.6 ? 1 : rand(rng, reachable)
    nf = rand(rng, 1:3); ninit = rand(rng, Bool) ? nf : rand(rng, 0:nf)
    invalid = rand(rng) < 0.05
    code = Any[]; types = Any[]; ranges = UnitRange{Int}[]; flags = UInt32[]
    add(@nospecialize(stmt), @nospecialize(type)=Any; flag=rand(rng) < (fin ? 0.93 : 0.7) ? NOTHROW : zero(NOTHROW)) =
        (push!(code, stmt); push!(types, type); push!(flags, flag); length(code))
    uses = CC.SSAUse[]; defs = Int[]; alloc = 0; finalizer = 0; valid = true
    finhome = fin ? rand(rng, reachable) : 0
    for i in 1:n
        start = length(code) + 1
        inside = i != home && i in reachable && CC.dominates(domtree, home, i)
        function body(ok)
            for _ in 1:rand(rng, 0:5)
                r = rand(rng); f = rand(rng) < 0.02 ? nf + 1 : rand(rng, 1:nf)
                field = rand(rng) < 0.02 ? Core.Argument(3) : f
                if !ok && !invalid
                    add(Expr(:call, :obs, length(code) + 1))
                    continue
                end
                ok || (valid = false)
                id = length(code) + 1
                if r < 0.45
                    add(Expr(:call, getfield, :obj, field)); push!(uses, CC.GetfieldUse(id))
                elseif r < 0.8
                    add(Expr(:call, setfield!, :obj, field, 100 + id)); push!(defs, id)
                elseif r < 0.88
                    add(Expr(:call, isdefined, :obj, field), Bool); push!(uses, CC.IsdefinedUse(id))
                else
                    add(Expr(:call, :obs, id))
                end
            end
        end
        body(inside)
        if i == home
            alloc = add(Expr(:new, TYPES[nf], Any[10k for k in 1:ninit]...), TYPES[nf])
            body(true)
        end
        if i == finhome
            i == home || inside || (valid = false)
            finalizer = add(Expr(:call, Core.finalizer, Core.Argument(2), :obj), Nothing)
            push!(uses, CC.FinalizerUse(finalizer))
            body(i == home || inside)
        end
        s = succs[i]
        if length(s) == 2
            add(Core.GotoIfNot(Core.Argument(3), s[1]); flag=NOTHROW)
        elseif length(s) == 1 && s[1] != i + 1
            add(Core.GotoNode(s[1]); flag=NOTHROW)
        elseif isempty(s)
            add(Core.ReturnNode(nothing), Union{}; flag=NOTHROW)
        elseif length(code) < start
            add(nothing, Nothing; flag=NOTHROW)
        end
        push!(ranges, start:length(code))
    end
    for stmt in code
        stmt isa Expr && replace!(stmt.args, :obj => Core.SSAValue(alloc))
    end
    # Some fields store an earlier load
    for d in defs
        loads = [u.idx for u in uses if u.kind === :getfield && u.idx < d]
        (isempty(loads) || fin) && continue
        i = findfirst(r -> d in r, ranges)
        ok = [l for l in loads if (j = findfirst(r -> l in r, ranges); j == i || (j in reachable && i in reachable && CC.dominates(domtree, j, i)))]
        isempty(ok) || rand(rng) < 0.8 || (code[d].args[4] = Core.SSAValue(rand(rng, ok)))
    end
    # `sroa_pass!` finds the uses in order, and `compute_live_ins` needs that
    rand(rng) < 0.05 && (shuffle!(rng, uses); shuffle!(rng, defs); valid &= issorted(uses; by=u -> u.idx))
    # The pass has no value for an edge from an unreachable block
    valid &= all(p -> p == 0 || p in reachable, Iterators.flatten(preds[reachable]))
    blocks = [CC.BasicBlock(CC.StmtRange(first(ranges[i]), last(ranges[i])), preds[i], succs[i]) for i in 1:n]
    ir = make_ir(code, types, blocks)
    ir.stmts.flag .= flags
    return Case(ir, alloc, nf, uses, defs, finalizer, valid)
end

## Serialization

ja(xs) = "[" * join(xs, ",") * "]"
eop(@nospecialize(x)) = x isa Core.SSAValue ? string(x.id) : x === nothing ? "[\"n\"]" :
    x isa Bool ? "[\"b\",$x]" : x isa Int ? "[\"l\",$x]" : x isa Core.Argument ? "[\"a\",$(x.n)]" :
    error("operand $x")
function estmt(@nospecialize(s))
    s isa Core.GotoNode && return "[\"g\",$(s.label)]"
    s isa Core.GotoIfNot && return "[\"i\",$(eop(s.cond)),$(s.dest)]"
    s isa Core.ReturnNode && return "[\"r\",$(eop(s.val))]"
    s isa Core.PhiNode && return "[\"p\",$(ja(s.edges)),$(ja(eop(s.values[i]) for i in eachindex(s.values)))]"
    if Meta.isexpr(s, :new)
        return "[\"x\",10,$(ja(map(eop, s.args[2:end])))]"
    elseif Meta.isexpr(s, :call)
        f = s.args[1]
        k = f === setfield! ? 11 : f === getfield ? 12 : f === isdefined ? 13 : f === Core.finalizer ? 14 :
            f === :obs ? 2 : f === Core.Argument(2) ? 15 : error("callee $f")
        return "[\"x\",$k,$(ja(map(eop, k == 15 ? s.args : s.args[2:end])))]"
    end
    return "[\"v\",$(eop(s))]"
end
eblocks(ir) = ja([ja([first(b.stmts), last(b.stmts), ja(b.preds), ja(b.succs)]) for b in ir.cfg.blocks])
estmts(ir) = ja([estmt(ir.stmts.stmt[i]) for i in 1:length(ir.stmts)])
enodes(ir) = ja([ja([info.pos, info.attach_after, estmt(ir.new_nodes.stmts.stmt[i])]) for (i, info) in enumerate(ir.new_nodes.info)])

## The pass

const INLINING = CC.InliningState(CC.NativeInterpreter())
function apply(c::Case)
    ir = CC.copy(c.ir)
    ir.stmts.stmt .= [s isa Expr ? copy(s) : s for s in ir.stmts.stmt]
    du = CC.SSADefUse(copy(c.uses), copy(c.defs))
    if c.finalizer != 0
        CC.try_resolve_finalizer!(ir, c.alloc, c.finalizer, du, INLINING, CC.LazyDomtree(ir),
            CC.LazyPostDomtree(ir), CC.NoCallInfo())
    else
        used = zeros(Int, length(ir.stmts)); used[c.alloc] = length(c.uses) + length(c.defs)
        defuses = IdDict{Int,Tuple{CC.SPCSet,CC.SSADefUse}}(c.alloc => (CC.SPCSet(), du))
        CC.sroa_mutables!(ir, defuses, used, CC.LazyDomtree(ir), nothing)
    end
    return ir
end

## Running the IR

# The nodes of each block in the order of `compact!`, with the φ nodes first (JuliaLang/julia #66102)
function schedule(ir)
    n = length(ir.stmts)
    order = [Int[] for _ in ir.cfg.blocks]
    key(k) = (info = ir.new_nodes.info[k]; (2info.pos + info.attach_after, !(ir.new_nodes.stmts.stmt[k] isa Core.PhiNode), k))
    perm = sort!(collect(eachindex(ir.new_nodes.info)); by=key)
    at = 1
    for (b, block) in enumerate(ir.cfg.blocks), i in block.stmts
        while at <= length(perm) && key(perm[at])[1] <= 2i
            push!(order[b], n + perm[at]); at += 1
        end
        push!(order[b], i)
        while at <= length(perm) && key(perm[at])[1] <= 2i + 1
            push!(order[b], n + perm[at]); at += 1
        end
    end
    # A terminator stays at the end
    for (b, block) in enumerate(ir.cfg.blocks)
        t = last(block.stmts)
        CC.isterminator(ir.stmts.stmt[t]) && push!(deleteat!(order[b], findfirst(==(t), order[b])), t)
    end
    return order
end

"""
Run `ir` with the branch results `bits`. Returns the events: the loads with their results, and what
happens to the finalizer. `before` are the statements of the IR before the pass.
"""
function run_ir(ir, order, bits, before)
    n = length(ir.stmts); env = Dict{Int,Any}(); mem = Dict{Tuple{Int,Int},Any}(); object = 0
    loads = Any[]; life = Any[]; b = 1; prev = 0; k = 0
    value(@nospecialize(x)) = x isa Core.SSAValue ? get(env, x.id, :unset) : x
    for _ in 1:25
        next = b + 1
        for i in order[b]
            stmt = i <= n ? ir.stmts.stmt[i] : ir.new_nodes.stmts.stmt[i-n]
            old = i <= n ? before[i] : nothing
            f = Meta.isexpr(stmt, :call) ? stmt.args[1] : nothing
            if Meta.isexpr(stmt, :new)
                object += 1
                foreach(k -> mem[(object, k-1)] = value(stmt.args[k]), 2:length(stmt.args))
                env[i] = object
            elseif f === setfield!
                env[i] = mem[(object, value(stmt.args[3]))] = value(stmt.args[4])
            elseif f === getfield
                haskey(mem, (object, stmt.args[3])) || return push!(loads, (i, :throws)), nothing
                env[i] = mem[(object, stmt.args[3])]
            elseif f === isdefined
                env[i] = haskey(mem, (object, stmt.args[3]))
            elseif f === Core.finalizer
                push!(life, (:register, object))
            elseif f === Core.Argument(2)
                push!(life, (:run, value(stmt.args[2])))
            elseif stmt isa Core.PhiNode
                at = findfirst(==(prev), stmt.edges)
                env[i] = at === nothing ? :unset : value(stmt.values[at])
            elseif stmt isa Core.GotoNode
                next = stmt.label
            elseif stmt isa Core.GotoIfNot
                bits[mod1(k += 1, length(bits))] || (next = stmt.dest)
            elseif stmt isa Core.ReturnNode
                return loads, push!(life, (:return, object))
            else
                env[i] = value(stmt)
            end
            if Meta.isexpr(old, :call) && old.args[1] in (getfield, isdefined)
                push!(loads, (i, env[i])); push!(life, (:use, object))
            elseif Meta.isexpr(old, :call) && old.args[1] === setfield!
                push!(life, (:use, object))
            elseif Meta.isexpr(old, :call) && old.args[1] === Core.finalizer && stmt === nothing
                push!(life, (:register, object))
            end
        end
        prev, b = b, next
    end
    return loads, nothing
end

"""What is wrong with the calls of the finalizer on a path that returns, or `nothing`."""
function check_life(life)
    for o in unique!(Any[o for (what, o) in life if what === :register || what === :run])
        events = [what for (what, p) in life if p == o]
        registers = count(==(:register), events); runs = count(==(:run), events)
        registers == 0 && return "runs without a registration"
        runs > registers && return "runs too often"
        runs < registers && return "does not run"
        registers == 1 || continue
        at = findfirst(==(:run), events)
        at < findfirst(==(:register), events) && return "runs before the registration"
        :use in events[at:end] && return "runs before the last use"
    end
    return nothing
end

function check(rng, c, after, counts)
    before = c.ir.stmts.stmt
    any(s -> Meta.isexpr(s, :call) && s.args[1] in (getfield, setfield!, isdefined) && !(s.args[3] isa Int && s.args[3] <= c.nfields), before) && return nothing
    inlined = c.finalizer != 0 && !isempty(after.new_nodes.info)
    o1, o2 = schedule(c.ir), schedule(after)
    wrong = nothing
    for _ in 1:10
        bits = rand(rng, Bool, 13)
        l1, _ = run_ir(c.ir, o1, bits, before)
        l2, life = run_ir(after, o2, bits, before)
        l1 == l2 || return "another value: $l1 $l2"
        inlined && wrong === nothing && life !== nothing && (wrong = check_life(life))
    end
    inlined && (key = something(wrong, "is right"); counts[key] = get(counts, key, 0) + 1)
    return nothing
end

function show_case(c, after)
    println("alloc %", c.alloc, " uses ", c.uses, " defs ", c.defs)
    for (i, b) in enumerate(c.ir.cfg.blocks)
        println("  #", i, " preds ", b.preds, " succs ", b.succs)
        for s in b.stmts
            println("    %", s, " = ", c.ir.stmts.stmt[s], "   ->   ", after.stmts.stmt[s])
        end
    end
    println("  new: ", collect(zip(after.new_nodes.info, after.new_nodes.stmts.stmt)))
end

function main()
    rng = Xoshiro(SEED); kinds = Dict{String,Int}(); life = Dict{String,Int}()
    exe = get(OPTS, "exe", joinpath(@__DIR__, "..", "..", ".lake", "build", "bin", "compilerdiff"))
    file = joinpath(mktempdir(), "cases.jsonl"); bad = String[]; agree = 0; wrong = 0; total = 0
    while total < CASES
        open(file, "w") do io
            for _ in 1:min(BATCH, CASES - total)
                total += 1
                c = random_case(rng, rand(rng, Bool))
                key = c.finalizer != 0 ? "finalizer" : "fields"
                exp = try
                    out = apply(c)
                    changed = out.stmts.stmt != c.ir.stmts.stmt
                    if c.valid
                        msg = check(rng, c, out, life)
                        if msg !== nothing
                            wrong += 1
                            wrong <= SHOW && (println("WRONG ", msg); show_case(c, out))
                        end
                    end
                    key *= changed ? " changed" : " same"
                    isempty(out.new_nodes.info) || (key *= " with new nodes")
                    "{\"s\":$(estmts(out)),\"n\":$(enodes(out))}"
                catch e
                    e isa InterruptException && rethrow()
                    e isa ErrorException && rethrow()
                    key *= " " * string(nameof(typeof(e)))
                    "{\"err\":\"$(nameof(typeof(e)))\"}"
                end
                kinds[c.valid ? key : key * " (invalid)"] = get(kinds, c.valid ? key : key * " (invalid)", 0) + 1
                case = "\"ps\":\"$(c.finalizer != 0 ? "fin" : "mut")\",\"s\":$(estmts(c.ir)),\"b\":$(eblocks(c.ir))," *
                    "\"nt\":$(ja([i for i in 1:length(c.ir.stmts) if c.ir.stmts.flag[i] & NOTHROW != 0]))," *
                    "\"u\":$(ja(["[\"$(u.kind)\",$(u.idx)]" for u in c.uses])),\"d\":$(ja(c.defs))," *
                    "\"a\":$(c.alloc),\"f\":$(c.finalizer),\"nf\":$(c.nfields)"
                println(io, "{\"id\":\"", replace(case, "\"" => "'"), "\",", case, ",\"exp\":", exp, "}")
            end
        end
        for line in eachline(pipeline(`$exe`; stdin=file))
            occursin("\"agree\":true", line) ? (agree += 1) : push!(bad, line)
        end
    end
    rm(file)
    foreach(l -> println("DISAGREE ", first(l, 3000)), first(sort!(bad; by=length), SHOW))
    foreach(((k, v),) -> println("KIND ", k, " = ", v), sort!(collect(kinds)))
    foreach(((k, v),) -> println("INLINED FINALIZER ", k, " = ", v), sort!(collect(life)))
    println("SEED $SEED AGREE $agree of $total, WRONG VALUES $wrong")
    exit(agree == total && wrong == 0 ? 0 : 1)
end
main()
