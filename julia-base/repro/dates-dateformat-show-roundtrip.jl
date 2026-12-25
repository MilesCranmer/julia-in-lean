using Dates

locale = Dates.DateLocale(
    ["M$i" for i in 1:12],
    ["m$i" for i in 1:12],
    ["D$i" for i in 1:7],
    ["d$i" for i in 1:7],
)
localized = DateFormat("U d", locale)
localized_repr = repr(localized)
localized_restored = eval(Meta.parse(localized_repr))
d = Date(2026, 1, 2)
original_text = Dates.format(d, localized)
restored_text = Dates.format(d, localized_restored)

quoted = DateFormat("y\"m")
quoted_repr = repr(quoted)
quoted_parse = try
    Meta.parse(quoted_repr)
catch err
    err
end

println("localized DateFormat repr = ", repr(localized_repr))
println("original formatted date = ", repr(original_text))
println("restored formatted date = ", repr(restored_text))
println("quoted DateFormat repr = ", repr(quoted_repr))
println("parsing quoted repr = ", quoted_parse isa Exception ? nameof(typeof(quoted_parse)) : repr(quoted_parse))

if original_text != restored_text && quoted_parse isa Base.Meta.ParseError
    println("REPRODUCED dates-dateformat-show-roundtrip")
end
