using Dates

function main()
    println("Julia ",VERSION)
    ok = false
    try
        d = Date(2000,1,1)
        n = typemin(Int64)
        a = d+Month(12*n)
        b = d+Year(n)
        println("year_count=",n,"; scaled_month_count=",12*n,"; months_raw=",Dates.value(a),"; years_raw=",Dates.value(b))
        ok = 12*n == 0 && Dates.value(a) == 730120 && Dates.value(b) == 6986704317918222795 && a != b
    catch err
        println("unexpected: ",typeof(err),": ",err)
    end
    println((ok ? "REPRODUCED " : "NOT_REPRODUCED ") * "dates-arithmetic-month-year-consistency")
end
main()
