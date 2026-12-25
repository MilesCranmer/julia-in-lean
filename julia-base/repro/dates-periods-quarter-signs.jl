using Dates

function main()
    println("Julia ",VERSION)
    ok = false
    try
        p = Dates.CompoundPeriod(Year(1),Quarter(-4))
        q = canonicalize(p)
        println("input=",p,"; canonical=",q)
        ok = Dates.periods(q) == Dates.Period[Year(1),Quarter(-4)] && Year(Quarter(-4)) == Year(-1)
    catch err
        println("unexpected: ",typeof(err),": ",err)
    end
    println((ok ? "REPRODUCED " : "NOT_REPRODUCED ") * "dates-periods-quarter-signs")
end
main()
