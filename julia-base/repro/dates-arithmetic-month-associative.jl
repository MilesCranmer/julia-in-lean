using Dates

function main()
    println("Julia ",VERSION)
    ok = false
    try
        d = Date(2015,1,29)
        a = (d + Month(1)) + Month(1)
        b = d + Month(2)
        println("input=",d,"; sequential=",a,"; combined=",b)
        ok = a == Date(2015,3,28) && b == Date(2015,3,29) && a != b
    catch err
        println("unexpected: ",typeof(err),": ",err)
    end
    println((ok ? "REPRODUCED " : "NOT_REPRODUCED ") * "dates-arithmetic-month-associative")
end
main()
