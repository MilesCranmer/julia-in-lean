using Dates

function main()
    println("Julia ",VERSION)
    ok = false
    try
        d = Date(2000,1,1)
        n = Day(typemax(Int64))
        a = d+n
        println("input_days=",Dates.value(d),"; result_days=",Dates.value(a))
        ok = Dates.value(d) == 730120 && Dates.value(a) == -9223372036854045689 && a < d
    catch err
        println("unexpected: ",typeof(err),": ",err)
    end
    println((ok ? "REPRODUCED " : "NOT_REPRODUCED ") * "dates-arithmetic-day-monotone")
end
main()
