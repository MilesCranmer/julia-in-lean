# Random IR checks of `cfg_simplify!` (Compiler/src/ssair/passes.jl). No Lean is needed.
#
#     $JULIA difftest/compiler/cfg_simplify_props.jl --cases 20000 --seed 1 [--source passes.jl]
#         [--sorted true|false] [--enter true|false] [--fold 0.5] [--show 1]
#         [--throwing 0.3] [--domsort slot2ssa.jl]
#
# `--source` takes a path to a `passes.jl`. The script then checks the functions from `is_bb_empty`
# to the end of `cfg_simplify!` of that file, with everything else from the running Julia. By
# default it reads the `passes.jl` of the running Julia.
#
# Each case is a random `IRCode` that `verify_ir` accepts. The checks are:
#   - the pass returns. Every `while` loop gets a counter, and too many turns count as a hang;
#   - `verify_ir` accepts the result;
#   - the result has the same trace. A small interpreter runs the IR before and after the pass on
#     the same random branch results, and compares the calls, their arguments and the return.
#
# `--sorted true` puts the blocks in the order that `domsort_ssa!` gives, as in real IR, and then
# compacts. In a part of these cases (`--fold 0.5`) some branches are then made constant, and
# `compact!(ir, true)` removes the dead edges, as in `adce_pass!`. `--sorted false` keeps the random order. By default both run, with and without `:enter`.
# `--throwing p` gives a block that falls through, with probability `p`, a last call of type
# `Union{}`. The block keeps its successor. `irinterp` leaves such blocks behind.
# `--domsort` loads `domsort_ssa!` from a `slot2ssa.jl`, for a pass that calls it.
# Not covered: `:leave`, `UpsilonNode` and `PhiCNode`, and pending new nodes.
# Run it under a memory cap. The exit code is 1 when a check fails.

using Random
const CC = Base.Compiler

const OPTS = Dict{String,String}(ARGS[i][3:end] => ARGS[i+1] for i in 1:2:length(ARGS))
const CASES = parse(Int, get(OPTS, "cases", "20000"))
const SEED = parse(Int, get(OPTS, "seed", "1"))
const SHOW = parse(Int, get(OPTS, "show", "1"))
const FOLD = parse(Float64, get(OPTS, "fold", "0.5"))
const THROWING = parse(Float64, get(OPTS, "throwing", "0"))
if haskey(OPTS, "domsort")
    let s = read(OPTS["domsort"], String)
        Core.eval(CC, Meta.parse(s, first(findfirst("function domsort_ssa!(", s)))[1])
    end
end
const SOURCE = get(OPTS, "source",
    joinpath(Sys.BINDIR, Base.DATAROOTDIR, "julia", "Compiler", "src", "ssair", "passes.jl"))

## Load the pass from a file

const GAS = Ref(0)
function gas!(line)
    (GAS[] += 1) > 20_000 && error("HANG in the loop at $line")
    return nothing
end

function load_pass(path)
    lines = readlines(path)
    from = findfirst(startswith("function is_bb_empty("), lines)
    at = findfirst(startswith("function cfg_simplify!("), lines)
    to = at - 1 + findfirst(==("end"), lines[at:end])
    # Empty lines keep the line numbers right
    code = Meta.parseall("\n"^(from - 1) * join(lines[from:to], "\n"); filename=path)
    names = Symbol[]
    for ex in code.args
        Meta.isexpr(ex, (:function, :(=))) || continue
        sig = ex.args[1]
        while Meta.isexpr(sig, (:where, :(::))); sig = sig.args[1]; end
        Meta.isexpr(sig, :call) && push!(names, sig.args[1])
    end
    rename(x, line) = x
    rename(x::Symbol, line) = x in names ? Symbol("checked_", x) : x
    function rename(x::Expr, line)
        args = Any[]
        for a in x.args
            a isa LineNumberNode && (line = a.line)
            push!(args, rename(a, line))
        end
        if x.head === :while
            pushfirst!(args[2].args, :($gas!($line)))
        end
        return Expr(x.head, args...)
    end
    for ex in code.args
        Core.eval(CC, rename(ex, 0))
    end
    return Base.invokelatest(getfield, CC, Symbol("checked_", :cfg_simplify!))
end
const PASS = load_pass(SOURCE)

## Generator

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
    return CC.IRCode(ir, ir.stmts, CC.CFG(blocks, Int[first(b.stmts) for b in blocks[2:end]]), ir.new_nodes)
end

"""
A random IR. Calls are `obs(id, values...)` and `ask(id)`, whose result a branch uses. The callee
is a `Symbol`, which only the interpreter below understands.
"""
function random_ir(rng, enter)
    n = rand(rng, 2:11)
    pempty = rand(rng, (0.3, 0.6, 0.8))
    kinds = Symbol[]; dests = Int[]
    # Often most branches go to a few blocks.
    targets = rand(rng, Bool) ? (2:n) : rand(rng, 2:n, 3)
    # Sometimes these are a chain of empty blocks that ends in a block with φ nodes.
    chain = n >= 6 && rand(rng) < 0.4 ? shuffle(rng, 2:n-1)[1:rand(rng, 3:4)] : Int[]
    isempty(chain) || (targets = chain)
    for i in 1:n
        r = rand(rng); d = rand(rng, targets)
        kind = i == n ? (r < 0.6 ? :return : :goto) :
            r < 0.42 ? :cond : r < 0.65 ? :goto : r < 0.88 ? :fall :
            r < 0.93 ? (enter ? :enter : :cond) : r < 0.97 ? :return : :throws
        at = findfirst(==(i), chain)
        if at !== nothing && at < length(chain)
            d = chain[at+1]; kind = d == i + 1 && rand(rng, Bool) ? :fall : :goto
        end
        if at === nothing && !isempty(chain) && i + 1 == chain[end] && rand(rng) < 0.7
            # This block reaches the φ nodes directly, and maybe also through the chain
            d = rand(rng, chain[1:end-1]); kind = :cond
        end
        kind in (:cond, :enter) && d == i + 1 && (kind = :fall)
        push!(kinds, kind); push!(dests, d)
    end
    succs = [k === :goto ? [d] : k === :fall ? [i + 1] : k in (:cond, :enter) ? [d, i + 1] : Int[]
             for (i, (k, d)) in enumerate(zip(kinds, dests))]
    catches = [dests[i] for i in 1:n if kinds[i] === :enter]
    from = [[p for p in 1:n if b in succs[p]] for b in 1:n]
    code = Any[]; types = Any[]; ranges = UnitRange{Int}[]; phis = Tuple{Int,Int}[]
    values = Tuple{Int,Int}[] # block and statement of each value
    add(@nospecialize(stmt), @nospecialize(type)=Any) = (push!(code, stmt); push!(types, type); length(code))
    for i in 1:n
        start = length(code) + 1
        ends_chain = !isempty(chain) && i == chain[end]
        if ends_chain || (!(i in chain) && rand(rng) >= pempty)
            if i != 1 && !(i in catches) && !isempty(from[i])
                for _ in 1:rand(rng, ends_chain ? (1:2) : (0:2))
                    id = add(nothing); push!(phis, (id, i)); push!(values, (i, id))
                end
            end
            for _ in 1:rand(rng, 0:2)
                push!(values, (i, add(:obs)))
            end
        end
        k = kinds[i]
        if k === :cond
            id = length(code) + 1
            add(Expr(:call, :ask, id)); add(Core.GotoIfNot(Core.SSAValue(id), dests[i]))
        elseif k === :goto
            add(Core.GotoNode(dests[i]))
        elseif k === :enter
            add(Core.EnterNode(dests[i]))
        elseif k === :return
            add(Core.ReturnNode(length(code) + 1), Union{})
        elseif k === :throws
            add(:obs, Union{})
        elseif THROWING > 0 && rand(rng) < THROWING
            add(:obs, Union{})
        elseif length(code) < start || rand(rng) < 0.1
            add(nothing, Nothing)
        end
        push!(ranges, start:length(code))
    end
    blocks = map(1:n) do i
        preds = i == 1 ? [0] : Int[]
        for p in from[i]
            push!(preds, p)
            kinds[p] === :enter && succs[p][1] == i && push!(preds, 0)
        end
        CC.BasicBlock(CC.StmtRange(first(ranges[i]), last(ranges[i])), preds, copy(succs[i]))
    end
    domtree = CC.construct_domtree(blocks)
    dominates(a, b) = !CC.bb_unreachable(domtree, b) && CC.dominates(domtree, a, b)
    for (id, b) in phis
        edges = shuffle!(rng, Int32.(from[b])); vals = Any[]
        for p in edges
            usable = [v for (d, v) in values if dominates(d, Int(p))]
            push!(vals, !isempty(usable) && rand(rng) < 0.4 ? Core.SSAValue(rand(rng, usable)) : 1000id + p)
        end
        code[id] = Core.PhiNode(edges, vals)
    end
    for i in 1:n, id in ranges[i]
        code[id] === :obs || continue
        usable = [v for (d, v) in values if d == i ? v < id : dominates(d, i)]
        args = Any[id]
        isempty(usable) || append!(args, Core.SSAValue(rand(rng, usable)) for _ in 1:2)
        code[id] = Expr(:call, :obs, args...)
    end
    return make_ir(code, types, blocks)
end

"""Make some branches of `ir` constant. Return `false` if there is none."""
function fold_branches!(rng, ir)
    folded = false
    for i in eachindex(ir.stmts.stmt)
        stmt = ir.stmts.stmt[i]
        stmt isa Core.GotoIfNot && rand(rng) < 0.3 || continue
        ir.stmts.stmt[i] = Core.GotoIfNot(rand(rng, Bool), stmt.dest)
        folded = true
    end
    return folded
end

# `compact!` itself throws for some dead loops. This case is not about `cfg_simplify!`.
const FOLD_ERRORS = Dict{String,Any}()
function fold_ir(ir)
    before = CC.copy(ir)
    try
        return CC.compact!(ir, true)
    catch e
        msg = first(sprint(showerror, e), 100)
        old = get(FOLD_ERRORS, msg, (0, before))
        FOLD_ERRORS[msg] = (old[1] + 1, length(before.stmts) < length(old[2].stmts) ? before : old[2])
        return nothing
    end
end

## Interpreter

"""
The trace of `ir`: its calls with their results or arguments, and how it ends. The k-th `ask`
gives `bits[k]`. In an `:enter` region some `obs` calls throw, which depends on the trace alone.
"""
function trace(ir, bits)
    env = Dict{Int,Any}(); events = Any[]; handlers = Int[]
    asked = 0; steps = 0; bb = 1; prev = 0
    value(@nospecialize(x)) = x isa Core.SSAValue ? get(env, x.id, :undef) : x
    finish(x) = push!(events, x)
    while true
        next = 0; thrown = false
        range = ir.cfg.blocks[bb].stmts
        # φ nodes read their values at the same time
        phi = Dict{Int,Any}(); inphis = true
        for i in range
            (steps += 1) > 3000 && return finish(:spins)
            stmt = ir.stmts.stmt[i]
            if stmt isa Core.PhiNode
                inphis || return finish(:late_phi)
                at = findall(==(prev), stmt.edges)
                length(at) > 1 && return finish(:double_edge)
                phi[i] = isempty(at) || !isassigned(stmt.values, at[1]) ? :undef : value(stmt.values[at[1]])
                continue
            elseif inphis && stmt !== nothing
                inphis = false; merge!(env, phi)
            end
            if Meta.isexpr(stmt, :call)
                args = map(value, stmt.args[2:end])
                if stmt.args[1] === :ask
                    env[i] = bits[mod1(asked += 1, length(bits))]
                    push!(events, (:ask, args[1], env[i]))
                else
                    push!(events, (:obs, args...))
                    env[i] = (:result, length(events))
                    ir.stmts.type[i] === Union{} && isempty(handlers) && return finish(:throws)
                    if !isempty(handlers) && (ir.stmts.type[i] === Union{} || hash((length(events), bits)) % 3 == 0)
                        next = pop!(handlers); thrown = true
                        break
                    end
                end
            elseif stmt isa Core.GotoIfNot
                cond = value(stmt.cond)
                cond isa Bool || return finish((:bad_cond, cond))
                cond || (next = stmt.dest)
            elseif stmt isa Core.GotoNode
                next = stmt.label
            elseif stmt isa Core.EnterNode
                push!(handlers, stmt.catch_dest); length(handlers) > 5 && popfirst!(handlers)
            elseif stmt isa Core.ReturnNode
                return finish((:return, isdefined(stmt, :val) ? value(stmt.val) : :unreachable))
            else
                env[i] = value(stmt)
            end
            length(events) >= 80 && return events
        end
        inphis && merge!(env, phi)
        next == 0 && (next = bb + 1)
        next > length(ir.cfg.blocks) && return finish(:falls_off)
        prev = thrown ? 0 : bb
        bb = next
    end
end

## Checks

function verify_error(ir)
    err = Pipe()
    msg = nothing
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

function check(rng, before)
    ir = CC.copy(before); GAS[] = 0
    after = try
        PASS(ir)
    catch e
        return "throws: " * first(sprint(showerror, e), 150), nothing
    end
    msg = verify_error(after)
    msg === nothing || return "verify_ir: " * msg, after
    for _ in 1:12
        bits = rand(rng, Bool, 23)
        trace(before, bits) == trace(after, bits) || return "another trace", after
    end
    return nothing, after
end

function show_ir(ir)
    for (i, b) in enumerate(ir.cfg.blocks)
        println("    #", i, "  preds ", b.preds, "  succs ", b.succs)
        for s in b.stmts
            println("      %", s, " = ", ir.stmts.stmt[s], ir.stmts.type[s] === Union{} ? "::Union{}" : "")
        end
    end
end

function run(rng, sorted, enter)
    counts = Dict{String,Int}(); smallest = Dict{String,Any}()
    used = skipped = 0
    while used < CASES
        ir = random_ir(rng, enter)
        if sorted
            ir = CC.compact!(CC.domsort_ssa!(ir, CC.construct_domtree(ir)))
            rand(rng) < FOLD && verify_error(ir) === nothing && fold_branches!(rng, ir) && (ir = fold_ir(ir))
        end
        if ir === nothing || verify_error(ir) !== nothing
            skipped += 1
            skipped > 10CASES && error("the generator makes too much bad IR")
            continue
        end
        used += 1
        result, after = check(rng, ir)
        result === nothing && continue
        kind = replace(result, r"(?<!at )\d+" => "N")
        counts[kind] = get(counts, kind, 0) + 1
        old = get(smallest, kind, nothing)
        if old === nothing || length(ir.stmts) < length(old[1].stmts)
            smallest[kind] = (ir, after)
        end
    end
    println("sorted=$sorted enter=$enter: ", used - sum(values(counts); init=0), " of $used pass ($skipped invalid inputs skipped)")
    for (kind, c) in sort!(collect(counts); by=last, rev=true)
        println("  ", c, "  ", kind)
        if SHOW > 0
            println("  before:"); show_ir(smallest[kind][1])
            smallest[kind][2] === nothing || (println("  after:"); show_ir(smallest[kind][2]))
        end
    end
    return isempty(counts)
end

flags(key) = haskey(OPTS, key) ? (parse(Bool, OPTS[key]),) : (true, false)
function main()
    println("Julia ", VERSION, " ", Base.GIT_VERSION_INFO.commit_short, ", seed ", SEED, ", ", SOURCE)
    ok = true
    for sorted in flags("sorted"), enter in flags("enter")
        ok &= run(Xoshiro(SEED), sorted, enter)
    end
    exit(ok ? 0 : 1)
end
abspath(PROGRAM_FILE) == @__FILE__() && main()
