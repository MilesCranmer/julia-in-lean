using Dates

function main()
    println("Julia ",VERSION)
    ok = false
    try
        t = Time(1)
        n = Nanosecond(typemax(Int64))
        a = t + n
        b = a - n
        println("input_ns=",Dates.value(t),"; first_ns=",Dates.value(a),"; result_ns=",Dates.value(b))
        ok = Dates.value(a) == 4363145224191 && Dates.value(b) == 5126290448384 && b != t
    catch err
        println("unexpected: ",typeof(err),": ",err)
    end
    println((ok ? "REPRODUCED " : "NOT_REPRODUCED ") * "dates-arithmetic-time-inverse")
end
main()
