# Source: base/range.jl:1445; base/int.jl:96; base/range.jl:401-403.
id = "search-ranges-relations-char-reverse"
function witness(a, b)
    r = a:typemin(Int64):b
    q = reverse(r)
    before = collect(r)
    after = collect(q)
    println("endpoints=", (Int(a), Int(b)), " step=", step(r),
            " original=", repr(before), " reversed=", repr(after))
    isempty(r) && length(r) == 0 && !isempty(q) && length(q) == 1 &&
        after == [b] && after != reverse(before)
end
println("Julia ", VERSION)
matches = witness('a', 'z') & witness(Char(0), Char(1))
println((matches ? "REPRODUCED " : "NOT_REPRODUCED ") * id)
