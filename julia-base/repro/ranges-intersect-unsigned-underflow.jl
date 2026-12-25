# Reproducer for ranges-intersect-unsigned-underflow
# intersect(::AbstractUnitRange{<:Unsigned}, ::StepRange{<:Unsigned}) and
# intersect(::StepRange{<:Unsigned}, ::StepRange{<:Unsigned}) perform wrapping
# unsigned subtraction on small UInt / UInt8 values.

r1, s1 = UInt(5):UInt(10), UInt(2):UInt(3):UInt(11)
t1 = intersect(r1, s1)
println("1) intersect(UInt(5):UInt(10), UInt(2):UInt(3):UInt(11)) = ", repr(t1),
        " collect=", collect(t1), " expected=", intersect(collect(r1), collect(s1)))

r2, s2 = 0x00:0x00, 0x02:0x03:0x08
t2 = intersect(r2, s2)
println("2) intersect(0x00:0x00, 0x02:0x03:0x08) = ", repr(t2),
        " collect=", collect(t2), " expected=", intersect(collect(r2), collect(s2)))

r3, s3 = UInt(1):UInt(2):UInt(5), UInt(2):UInt(2):UInt(6)
t3 = intersect(r3, s3)
println("3) intersect(UInt(1):UInt(2):UInt(5), UInt(2):UInt(2):UInt(6)) = ", repr(t3),
        " length=", length(t3), " expected_length=0")

r4, s4 = UInt(0):UInt(3):UInt(9), UInt(1):UInt(3):UInt(10)
t4 = intersect(r4, s4)
println("4) intersect(UInt(0):UInt(3):UInt(9), UInt(1):UInt(3):UInt(10)) = ", repr(t4),
        " collect=", collect(t4), " expected=", intersect(collect(r4), collect(s4)))

if (UInt(6) in t1 && !(UInt(6) in s1)) &&
   !isempty(t2) && isempty(intersect(collect(r2), collect(s2))) &&
   length(t3) == 9223372036854775808 &&
   collect(t4) == UInt[1, 4, 7]
    println("REPRODUCED ranges-intersect-unsigned-underflow")
end
