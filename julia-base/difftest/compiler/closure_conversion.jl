# Differential test of the closure conversion model
# (JuliaLean/JuliaLowering/src/closure_conversion.lean) against JuliaLowering itself.
#
#     julia difftest/compiler/closure_conversion.jl [--cases N] [--seed S] [--mode M]
#
# Each case desugars a program with JuliaLowering and sends the desugared tree to `compilerdiff`,
# which runs the models of `resolve_scopes` and `convert_closures`. Compared are the output tree,
# every field of every binding (old and new), and the variables of every lambda. When a pass
# throws, the message is compared.
#
# Counters in the names of closure types are written as `?` on both sides.
#
# Modes: `fn`, `top` and `real` as in scope_analysis.jl, and `clos` (programs with many closures:
# nested, in loops, recursive, with several methods, keywords, typed captures, static parameters,
# opaque closures, `@isdefined`, `@goto` and `try`).
#
# Each case also checks `resolved` of the output (`closures-all-resolved` in the registry).
#
# Runs, Julia 1.15.0-DEV.1496 (66a914b83c), 0 differ and 0 not answered in each:
#   clos  seed 1 36000 agree; seed 4 36000 agree
#   fn    seed 2 14984 agree
#   top   seed 3 19545 agree
#   real  42487 agree (--cases 100000)

include("scope_analysis.jl")

leafstr(v::Integer) = string(v)
leafstr(v::GlobalRef) = string(v.name)
leafmod(e, v::Module) = v
leafmod(e, v::GlobalRef) = v.mod

function cctree(I, names, e)
    h = JL.head(e); v = e.value
    h === :lambdabindings && return Raw(js((string(h), v.scope_id, v.self)))
    h === :bindingid && return Raw(js((string(h), v)))
    if e.children === nothing
        m = leafmod(e, v)
        s = leafstr(v)
        return Raw(js((string(h), h === :symbol ? get(names, s, s) : s, m === nothing ? nothing : modid!(I, m))))
    end
    Raw(js((string(h), Raw[cctree(I, names, c) for c in e.children])))
end

"The name of a closure type with `?` for each counter, or an error if the name has another form."
function typename(name, stack)
    f = first(stack); self = last(stack)
    counter = occursin('#', f) ? "\\d+" : "\\Q$f\\E##\\d+"
    anon = self in ("#anon#", "#->#")
    base = startswith(self, '#') ? self : "#" * self
    occursin(Regex(string("^", anon ? "#$counter" : "\\Q$base\\E", "#", counter, "\$")), name) || error("type name $name of $stack")
    return (anon ? "#?" : base) * "#?"
end

function cccode(e)
    e isa StackOverflowError && return "fuel"
    e isa JL.LoweringError || return "internal"
    occursin("top level code was found outside any top level context", e.msg) && return "closure-in-generated"
    errcode(e)
end

"Everything that the pass leaves behind."
function converted(I, scopes, c, st)
    names = Dict{String,String}()
    for (ck, ci) in c.closure_infos
        n = JL.get_binding(c, ci.type_name).name
        names[n] = typename(n, c.closure_bindings[ck].name_stack)
    end
    infos = values(c.closure_infos)
    isempty(infos) || bump("with closures")
    any(ci -> !isempty(ci.field_inds), infos) && bump("with fields")
    any(ci -> !isempty(ci.capt_sp), infos) && bump("with captured static parameters")
    any(b -> JL.is_boxed(b), c.bindings.info) && bump("with boxes")
    any(b -> JL.is_boxed(b) && b.type !== nothing, c.bindings.info) && bump("with typed boxes")
    bs = Raw[Raw(js((get(names, b.name, b.name), string(b.kind), b.mod === nothing ? nothing : modid!(I, b.mod),
        b.lambda_id, join(getfield(b, f) ? '1' : '0' for f in BFLAGS),
        b.type === nothing ? nothing : cctree(I, names, b.type)))) for b in c.bindings.info]
    capts = [s.locals_capt === nothing ? nothing : sort!([(k, v) for (k, v) in s.locals_capt])
              for s in scopes]
    js((bs, capts, cctree(I, names, st)))
end

function cccase(id, st1, soft; op="closures")
    w = Base.get_world_counter()
    ctx2, st2 = try
        JL.expand_forms_2(st1, w)
    catch
        bump("desugaring error"); return nothing
    end
    I = Ids()
    ctxl = layer!(I, ctx2.layer)
    T = tree(I, st2)
    inits = Raw[binding(I, b) for b in ctx2.bindings.info]
    defined = [(modid!(I, m), n) for (m, n) in I.names if JL.is_defined_and_owned_global(m, Symbol(n), w)]
    layers = [(modid!(I, l.mod), l.escaped !== nothing) for l in I.order]
    c3, s3 = try JL.resolve_scopes(ctx2, st2, false, soft) catch e
        e isa InterruptException && rethrow()
        bump("scope error"); nothing, errcode(e)
    end
    ex = c3 === nothing ? js(("err", s3)) : try
        converted(I, c3.scopes, JL.convert_closures(c3, s3)...)
    catch e
        e isa InterruptException && rethrow()
        c = cccode(e); bump("closure error " * c); js(("err", c))
    end
    return string("{\"id\":", id, ",\"sc\":\"", op, "\",\"soft\":", js(soft), ",\"ctx\":", ctxl,
        ",\"layers\":", js(layers), ",\"defined\":", js(defined), ",\"init\":", js(inits),
        ",\"tree\":", T.s, ",\"exp\":", ex, "}")
end

include("closure_gen.jl")
if abspath(PROGRAM_FILE) == @__FILE__()
    difftest(cccase, () -> MODE == "clos" ? ((ClosureGen, ClosureGen.program(), rand(Bool)) for _ in 1:CASES) : programs())
end
