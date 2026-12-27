# `new(a;)` sets one field, but lowering counts the empty list after the `;` as a second field.
r = try
    include_string(Main, """
    struct X; a; b; X(a) = new(a;); end
    (Base.datatype_min_ninitialized(X), isdefined(X(1), :b))""")
catch e
    e isa LoadError ? e.error : e
end
println(r isa Exception ? first(split(sprint(showerror, r), '\n')) : r)
r isa ErrorException && occursin("invalid struct allocation", r.msg) && println("REPRODUCED lowering-new-semicolon-min-initialized")
