# 1. Non-finite Float64 / Float32 coefficients in `c * x` are juxtaposed into identifiers
for (c, expected_bad) in Any[(Inf, :Infx), (NaN, :NaNx), (Inf32, :Inf32x), (NaN32, :NaN32x)]
    ex = Expr(:call, :*, c, :x)
    s = string(ex)
    r = repr(ex)
    p = Meta.parse(s)
    ev = eval(Meta.parse(r))
    println("ex = Expr(:call, :*, ", repr(c), ", :x) => string=", repr(s),
            " Meta.parse=", repr(p), " eval(Meta.parse(repr))=", repr(ev))
    @assert p === expected_bad && ev === expected_bad
end

ex_neginf = Expr(:call, :*, -Inf, :x)
s_neginf = string(ex_neginf)
p_neginf = Meta.parse(s_neginf)
println("ex = Expr(:call, :*, -Inf, :x) => string=", repr(s_neginf), " Meta.parse=", repr(p_neginf))

# 2. Operator/keyword RHS symbols produce unparseable syntax
ex_in = Expr(:call, :*, 2, :in)
r_in = repr(ex_in)
err_in = try; Meta.parse(r_in); catch e; e; end
println("ex = Expr(:call, :*, 2, :in) => repr=", repr(r_in), " parse => ", typeof(err_in))

ex_plus = Expr(:call, :*, 2, :+)
r_plus = repr(ex_plus)
err_plus = try; Meta.parse(r_plus); catch e; e; end
println("ex = Expr(:call, :*, 2, :+) => repr=", repr(r_plus), " parse => ", typeof(err_plus))

# 3. Empty symbol RHS crashes string()/repr() with BoundsError
ex_empty = Expr(:call, :*, 2, Symbol(""))
err_empty = try; string(ex_empty); catch e; e; end
println("ex = Expr(:call, :*, 2, Symbol(\"\")) => string threw ", typeof(err_empty), ": ", err_empty)

if p_neginf == :(-Infx) &&
   err_in isa Meta.ParseError &&
   err_plus isa Meta.ParseError &&
   err_empty isa BoundsError
    println("REPRODUCED show-expr-nonfinite-scalar-mul")
end
