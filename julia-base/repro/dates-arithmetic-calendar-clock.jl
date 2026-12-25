using Dates

function main()
    println("Julia ",VERSION)
    ok = false
    try
        d = DateTime(2000,1,1,12,34,56,789)
        a = d+Year(typemax(Int64))
        before = (hour(d),minute(d),second(d),millisecond(d))
        after = (hour(a),minute(a),second(a),millisecond(a))
        println("input_raw=",Dates.value(d),"; result_raw=",Dates.value(a),"; before=",before,"; after=",after)
        ok = Dates.value(d) == 63082413296789 && Dates.value(a) == 63050915312789 && after == (23,8,32,789) && after != before
    catch err
        println("unexpected: ",typeof(err),": ",err)
    end
    println((ok ? "REPRODUCED " : "NOT_REPRODUCED ") * "dates-arithmetic-calendar-clock")
end
main()
