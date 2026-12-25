using Dates

let d = Date(1, 1, 1), format = dateformat"YYYY-Udd"
    text = Dates.format(d, format)
    failure = try
        parse(Date, text, format)
        nothing
    catch error
        error
    end
    println("input = ", d, "; output = ", text)
    println("parse result = ", failure isa Exception ? nameof(typeof(failure)) : failure)
    if text == "0001-January01" && failure isa ArgumentError
        println("REPRODUCED dates-format-adjacent-named-roundtrip")
    end
end
