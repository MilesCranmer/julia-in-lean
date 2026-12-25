using Dates

y = Int64(300_000_000)
validation = Dates.validargs(DateTime, y, Int64(1), Int64(1), Int64(0), Int64(0), Int64(0), Int64(0))
dt = DateTime(y, 1, 1)
println("requested year = ", y)
println("validargs = ", validation)
println("constructed = ", dt)
println("year = ", year(dt))
validation === nothing && year(dt) != y && println("REPRODUCED dates-constructor-overflow")

show_try(label, f) = println(label, ": ", try repr(f()) catch e; first(sprint(showerror, e), 200) end)
a = DateTime(1, 1, 1)
show_try("a + Year(300_000_000)", () -> a + Year(300_000_000))
show_try("(value(a), value(b), hour, minute, second, millisecond)", () -> begin
    b = a + Year(300_000_000)
    (Dates.value(a), Dates.value(b), hour(b), minute(b), second(b), millisecond(b))
end)
show_try("year(a + Year(300_000_000))", () -> year(a + Year(300_000_000)))
show_try("DateTime(300_000_001, 1, 1)", () -> DateTime(300_000_001, 1, 1))
show_try("Date(1, 1, 1) + Year(300_000_000)", () -> Date(1, 1, 1) + Year(300_000_000))
