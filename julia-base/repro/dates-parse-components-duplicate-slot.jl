using Dates

# 1. Repeated Month directives (`u` and `m`): second overwrites first
c_month = Dates.parse_components("Jan 2", DateFormat("u m"))
println("Dates.parse_components(\"Jan 2\", DateFormat(\"u m\")) = ", c_month, " (expected Any[Month(1), Month(2)])")

# 2. Repeated Year directives (`yyyy-yyyy`): second overwrites first
c_year = Dates.parse_components("2020-2024", DateFormat("yyyy-yyyy"))
println("Dates.parse_components(\"2020-2024\", DateFormat(\"yyyy-yyyy\")) = ", c_year, " (expected Any[Year(2020), Year(2024)])")

# 3. Repeated Hour directives (`H I`): second overwrites first
c_hour = Dates.parse_components("14 02", DateFormat("H I"))
println("Dates.parse_components(\"14 02\", DateFormat(\"H I\")) = ", c_hour, " (expected Any[Hour(14), Hour(2)])")

# 4. Also check tryparsenext_core directly
vals, pos, n = Dates.tryparsenext_core("2020-2024", 1, 9, DateFormat("yyyy-yyyy"), true)
println("Dates.tryparsenext_core(\"2020-2024\", ...) = ", (vals, pos, n), " (expected ((2020, 2024), 10, 2))")

if c_month == Any[Month(2), Month(2)] &&
   c_year == Any[Year(2024), Year(2024)] &&
   c_hour == Any[Hour(2), Hour(2)] &&
   vals == (2024, 2024)
    println("REPRODUCED dates-parse-components-duplicate-slot")
end
