# Property search on Julia itself, with the sequences of methodseq.jl. No model is involved.
#
# Run from julia-base:
#     $JULIA difftest/compiler/methodseq_props.jl --cases 20000 --seed 1 [--known 0] [--current 1]
#
# After each change to the table, with an empty dispatch cache:
#   order:   the lookup of a dispatch tuple gives the applicable method that is more specific than
#            every other applicable one, and none if there is no such method. `newer` wins between
#            equal signatures. This does not mention the order of definition otherwise.
#   edges:   for a caller that is still valid, each recorded lookup still gives the recorded
#            methods, and no ambiguity that is not marked (as `verify_call` in reinfer.jl asks).
#   invoke:  the same for an `invoke` edge.
#   latest:  METHOD_SIG_LATEST_ONLY on a MethodInstance is right.
#   record:  `interferences` and METHOD_SIG_NO_LOSERS agree with `jl_type_morespecific`.
#   range:   a lookup gives the same answer at both ends and in the middle of its world range.
# With `--known 1` (the default) failures with one of the recorded causes are only counted: `-replaced`
# and `-beaten` are the bug gf-insertion-invalidates-changed-calls. `-imprecise` means that a recorded
# lookup changed, but no concrete call that was tried goes to a wrong method.
#
# Runs on 66a914b83c, 20000 cases each. Both exit with 1, since not every cause is filtered:
#   seed 4, --current 1: known 94, edges-imprecise 32.
#   seed 5, --current 0: known 133, edges-imprecise 24, latest 53 and latest-del 2 (the shortest are
#     gf-latest-only-is-latest), edges 1 and order 1 (`typeintersect` loses a tuple that is in both
#     types), range 5 (all with a variable `T<:Union{}`, a type without values).
# gf-deletion-invalidates-changed-calls was not found here, but by calling compiled code.

include(joinpath(@__DIR__, "methodseq.jl"))

same_type(@nospecialize(a), @nospecialize(b)) = types_equal(a, b)
# `a` is more specific than `b`, where the newer one of two equal signatures wins
beats(a::Method, b::Method) = same_type(a.sig, b.sig) ? a.primary_world > b.primary_world : morespecific(a.sig, b.sig)

mutable struct Found
    counts::Dict{String,Int}
    cases::Dict{String,Tuple{Int,String}}   # the shortest case of each kind
    stale::Bool                             # whether this case already lost an invalidation
    current::Bool                           # look up in the current world only
end
function report!(f::Found, kind, id, q::Seq, what)
    f.stale |= startswith(kind, r"edges|invoke|latest")
    f.counts[kind] = get(f.counts, kind, 0) + 1
    text = join(q.log, "\n    ") * "\n    => " * what
    if !haskey(f.cases, kind) || length(f.cases[kind][2]) > length(text)
        f.cases[kind] = (id, text)
    end
end

# The two recorded causes: `is_replacing` skips the old winner `m` because of another method `m2`
# that covers the call, although `m` beats `m2`.
function hidden_by_beaten(q::Seq, T::Method, @nospecialize(t))
    app = [m for m in q.live if !empty_intersection(m.sig, t) && m !== T]
    replaced = beaten = false
    for m in app, m2 in app
        m === m2 && continue
        (beats(T, m) || !beats(m, T)) || continue
        beats(m, m2) || continue
        if same_type(m.sig, m2.sig)
            replaced = true
        elseif beats(m2, T)
            beaten = true
        end
    end
    return replaced ? "-replaced" : beaten ? "-beaten" : ""
end

const LEAF = (Int, Int8, Bool, String, Float64, Core.TypeEgal{Int})
const CONCRETE = Any[Tuple{typeof(callee),c...} for n in 1:3 for c in Iterators.product(ntuple(_ -> LEAF, n)...)]
function winner(q::Seq, @nospecialize(t))
    app = [m for m in q.live if subtype(t, m.sig)]
    win = filter(m -> all(x -> x === m || beats(m, x), app), app)
    return isempty(app) ? missing : isempty(win) ? nothing : only(win)
end
# Is there a concrete call of type `t` that the recorded methods get wrong? A lookup can report an
# ambiguity that no call has, or drop a method for a better reason than before.
function wrong_call(q::Seq, @nospecialize(t), rec, marked)
    for c in CONCRETE
        subtype(c, t) || continue
        w = winner(q, c)
        (w === missing || (w === nothing ? marked : any(x -> x === w, rec))) || return c
    end
    return nothing
end

names(q::Seq, ms) = Set(findfirst(x -> x === m, q.ms) - 1 for m in ms)

function check!(f::Found, id, q::Seq, last, tuples)
    w = world_counter()
    before = [mi.dispatch_status for mi in q.mis]
    for t in tuples
        app = [m for m in q.live if subtype(t, m.sig)]
        win = filter(m -> all(x -> x === m || beats(m, x), app), app)
        ms, lo, hi, amb = lookup(q.mt, t, -1, false, w)
        got = amb || length(ms) != 1 ? nothing : ms[1].method
        exp = isempty(win) ? nothing : only(win)
        got === exp || report!(f, "order", id, q, "$t: got $(got === nothing ? got : names(q, [got])), expected $(exp === nothing ? exp : names(q, [exp]))")
        isempty(app) == isempty(lookup(q.mt, t, -1, true, w)[1]) || report!(f, "order-empty", id, q, "$t")
    end
    for (k, c) in enumerate(q.cis)
        c.max_world == typemax(UInt) || continue
        edges = collect(Any, c.edges); i = 1; marked = false
        while i <= length(edges)
            e = edges[i]
            if e isa Core.PossiblyAmbiguous
                marked = true; i += 1; continue
            elseif e isa Core.CodeInstance
                e.max_world == typemax(UInt) || report!(f, "chain", id, q, "caller $k")
                i += 1
            elseif e isa Int || e isa Core.MethodInstance
                t, rec, n = e isa Int ? (edges[i+1], Any[x.def for x in edges[i+2:i+1+abs(e)]], 2 + abs(e)) :
                            (e.specTypes, Any[e.def], 1)
                ms, _, _, amb = lookup(q.mt, t, -1, false, w)
                now = Any[m.method for m in ms]
                if (Set(now) != Set(rec) || (amb && !marked)) && !(amb && marked && issubset(now, rec))
                    tag = last === nothing ? "" : hidden_by_beaten(q, last, t)
                    call = wrong_call(q, t, rec, marked)
                    call === nothing && (tag = "-imprecise")
                    report!(f, "edges" * (last === nothing ? "-del" : "") * tag, id, q,
                            "caller $(k-1): $t had $(names(q, rec)) marked=$marked, now $(names(q, now)) amb=$amb, call $call")
                end
                i += n
            elseif edges[i+1] isa Core.MethodInstance
                m = ccall(:jl_gf_invoke_lookup_worlds, Any, (Any, Any, UInt, Ptr{UInt}, Ptr{UInt}), e, q.mt, w,
                          Ref(typemin(UInt)), Ref(typemax(UInt)))
                if m === nothing || m.method !== edges[i+1].def
                    tag = last === nothing ? "-del" : hidden_by_beaten(q, last, e)
                    report!(f, "invoke" * tag, id, q, "caller $(k-1): $e had $(names(q, [edges[i+1].def])), now $(m === nothing ? m : names(q, [m.method]))")
                end
                i += 2
            else
                i += 2 # the lookup of a missing backedge follows it as a count
            end
            marked = false
        end
    end
    for (mi, s) in zip(q.mis, before)
        s == 0x2 && mi.def in q.ms || continue
        ms, lo, _, amb = lookup(q.mt, mi.specTypes, -1, false, w)
        if amb || length(ms) != 1 || ms[1].method !== mi.def
            tag = last === nothing ? "-del" : hidden_by_beaten(q, last, mi.specTypes)
            report!(f, "latest" * tag, id, q, "$mi amb=$amb now $(names(q, [m.method for m in ms]))")
        end
    end
    foreach((mi, s) -> @atomic(mi.dispatch_status = s), q.mis, before)
    for a in q.live
        ints = Any[a.interferences[k] for k in 1:length(a.interferences) if isassigned(a.interferences, k)]
        losers = false
        for b in q.live
            a === b && continue
            empty_intersection(a.sig, b.sig) || empty_intersection(b.sig, a.sig) ? continue : nothing
            ab = beats(a, b); ba = beats(b, a)
            losers |= ab
            rec = any(x -> x === b, ints)
            rec == !ab || report!(f, "record", id, q, "$(names(q, [b])) in interferences of $(names(q, [a])): $rec, morespecific: $ab, $ba")
        end
        losers && a.dispatch_status & 0x4 != 0 && report!(f, "no-losers", id, q, "$(names(q, [a]))")
    end
end

# The order of the matches is not part of the answer.
answer(ms, flag) = ms === nothing ? nothing : (Set(Any[(m.method, m.fully_covers) for m in ms]), flag)

show_answer(q, ans) = ans === nothing ? "nothing" : "$(names(q, first.(collect(ans[1])))) amb=$(ans[2])"

function check_ranges!(f::Found, id, q::Seq, seen)
    now = world_counter()
    for (t, lim, amb, w0, ans, lo, hi) in seen
        lo <= w0 <= hi || report!(f, "range-bounds", id, q, "$t world $(world(q, w0)): $(world(q, lo)):$(world(q, hi))")
        for w in unique((max(lo, q.w0), (max(lo, q.w0) + w0) >> 1, (w0 + min(hi, now)) >> 1, min(hi, now)))
            # `max` is a promise only until the next change
            hi == typemax(UInt) && w > w0 && continue
            f.current && w < now && continue
            ms, _, _, flag = lookup(q.mt, t, lim, amb, w)
            now_ans = answer(ms, flag)
            now_ans == ans || report!(f, "range", id, q, "$t lim=$lim amb=$amb at $(world(q, w0)) range $(world(q, lo)):$(world(q, hi)) differs at $(world(q, w)): $(show_answer(q, ans)) and $(show_answer(q, now_ans))")
        end
    end
end

function props_case(g::Gen, s::Ser, id::Int, f::Found)
    rng = g.rng
    f.stale = false
    slots = rand(rng, SLOTS, rand(rng, 2:6))
    new_table(name) = ccall(:jl_new_method_table, Any, (Any, Any), name, @__MODULE__)
    dmt = new_table(:callers)
    dummies = Method[define(dmt, Any[typeof(caller), Val{k}], Any[]) for k in 1:6]
    q = Seq(new_table(:table), world_counter(), [], [], [], 0, [], dummies, [], [], [])
    seen = Any[]
    tuples = unique(Any[Tuple{typeof(callee),(rand(rng, (Int, Int, Int, Bool, String, Float64, Core.TypeEgal{Int})) for _ in 1:rand(rng, 1:3))...} for _ in 1:4])
    for _ in 1:rand(rng, 4:14)
        r = rand(rng)
        last = nothing
        if r < 0.45 || isempty(q.live)
            ps, tvs = parts(g, slots)
            m = try define(q.mt, ps, tvs) catch e
                e isa Union{TypeError,ErrorException,ArgumentError} || rethrow()
                continue
            end
            push!(q.ms, m); push!(q.live, m); last = m
            push!(q.log, "define $(length(q.ms) - 1): $(m.sig)")
        elseif r < 0.5
            t = rand(rng, q.live).sig; tvs = Any[]
            while t isa UnionAll
                push!(tvs, t.var); t = t.body
            end
            m = define(q.mt, Any[t.parameters...], tvs)
            push!(q.ms, m); push!(q.live, m); last = m
            push!(q.log, "define $(length(q.ms) - 1): $(m.sig)")
        elseif r < 0.62
            m = popat!(q.live, rand(rng, eachindex(q.live)))
            Base.delete_method(m)
            push!(q.log, "delete $(findfirst(x -> x === m, q.ms) - 1)")
        else
            add_caller!(g, q, s, slots)
            continue
        end
        check!(f, id, q, last, tuples)
        for t in tuples[1:min(2, end)]
            lim = rand(rng, (-1, 0, 1, 2)); amb = rand(rng, Bool); w = world_counter()
            ms, lo, hi, flag = lookup(q.mt, t, lim, amb, w)
            push!(seen, (t, lim, amb, w, answer(ms, flag), lo, hi))
        end
        t = query(g, slots, q.live); lim = rand(rng, (-1, 0, 1, 2, 3)); amb = rand(rng, Bool)
        w = f.current ? world_counter() : rand(rng, q.w0+1:world_counter())
        ms, lo, hi, flag = lookup(q.mt, t, lim, amb, w)
        push!(seen, (t, lim, amb, w, answer(ms, flag), lo, hi))
        # Report a lost invalidation once: later checks would find it again.
        f.stale && break
    end
    check_ranges!(f, id, q, seen)
    ccall(:jl_eqtable_pop, Any, (Any, Any, Any, Ptr{Cint}), Core.methodtable.backedges, typeof(callee).name, nothing, C_NULL)
    return
end

function props_main(args=ARGS)
    opts = Dict("known" => "1", "current" => "0", parse_args(args)...)
    known = opts["known"]; current = opts["current"] == "1"
    n = parse(Int, opts["cases"]); seed = parse(Int, opts["seed"])
    f = Found(Dict(), Dict(), false, current); s = new_ser()
    fixed = Base.get_world_counter()
    for id in 1:n
        Base.invoke_in_world(fixed, props_case, Gen(Random.Xoshiro(seed * 1000000 + id), 2), s, id, f)
    end
    bad = 0
    for kind in sort!(collect(keys(f.counts)))
        isknown = known == "1" && (endswith(kind, "-replaced") || endswith(kind, "-beaten"))
        isknown || (bad += 1)
        println(isknown ? "KNOWN " : "FAILED ", kind, " ", f.counts[kind], "\n    ", isknown ? "" : f.cases[kind][2])
    end
    println("SEED $seed CASES $n KINDS $bad")
    return bad == 0 ? 0 : 1
end

abspath(PROGRAM_FILE) == @__FILE__() && exit(props_main())
