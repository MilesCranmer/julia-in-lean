using Dates

function main()
    println("Julia ",VERSION)
    ok = false
    try
        p = Dates.CompoundPeriod(Year(typemax(Int64)),Month(12))
        q = canonicalize(p)
        println("input=",p,"; canonical=",q)
        before = 12*BigInt(typemax(Int64))+12
        after = 12*BigInt(typemin(Int64))
        ok = Dates.periods(q) == Dates.Period[Year(typemin(Int64))] && before != after
    catch err
        println("unexpected: ",typeof(err),": ",err)
    end
    println((ok ? "REPRODUCED " : "NOT_REPRODUCED ") * "dates-periods-calendar-duration")
end
main()
