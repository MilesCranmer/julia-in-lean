using Dates

function main()
    println("Julia ",VERSION)
    ok = false
    try
        p = Quarter(4)
        q = canonicalize(p)
        converted = Year(p)
        println("input=",p,"; canonical=",q,"; Year_conversion=",converted)
        ok = Dates.periods(q) == Dates.Period[Quarter(4)] && converted == Year(1)
    catch err
        println("unexpected: ",typeof(err),": ",err)
    end
    println((ok ? "REPRODUCED " : "NOT_REPRODUCED ") * "dates-periods-quarter-coarsening")
end
main()
