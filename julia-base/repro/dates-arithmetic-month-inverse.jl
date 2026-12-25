using Dates

function main()
    println("Julia ",VERSION)
    ok = false
    try
        d = Date(2015,1,31)
        a = d + Month(1)
        b = a - Month(1)
        println("input=",d,"; first=",a,"; result=",b)
        ok = a == Date(2015,2,28) && b == Date(2015,1,28) && b != d
    catch err
        println("unexpected: ",typeof(err),": ",err)
    end
    println((ok ? "REPRODUCED " : "NOT_REPRODUCED ") * "dates-arithmetic-month-inverse")
end
main()
