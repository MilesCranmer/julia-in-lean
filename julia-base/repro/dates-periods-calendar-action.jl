using Dates

function main()
    println("Julia ",VERSION)
    ok = false
    try
        d = Date(2020,2,29)
        p = Dates.CompoundPeriod(Year(1),Month(-12))
        q = canonicalize(p)
        a = d+p
        b = d+q
        println("input=",d,"; compound=",p,"; canonical=",q,"; direct=",a,"; canonical_action=",b)
        ok = isempty(Dates.periods(q)) && a == Date(2020,2,28) && b == Date(2020,2,29) && a != b
    catch err
        println("unexpected: ",typeof(err),": ",err)
    end
    println((ok ? "REPRODUCED " : "NOT_REPRODUCED ") * "dates-periods-calendar-action")
end
main()
