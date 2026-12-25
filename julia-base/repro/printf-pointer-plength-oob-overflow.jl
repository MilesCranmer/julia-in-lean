# Reproducer for printf-pointer-plength-oob-overflow
# Printf.plength(::Spec{Pointer}, x) reserves only max(width, 2*sizeof(x) + 2) bytes,
# while ptrfmt preserves '+'/' ' sign flags and sets precision = 8 for sizeof(x) != 8.
# Thus %+p / % p on a 64-bit pointer writes 1 byte past the 18-byte buffer via @inbounds
# (leaking an uninitialized byte), and %p on UInt8/Int8/UInt16/Int16/Bool throws BoundsError.

using Printf

# 1. Verify @inbounds out-of-bounds write with --check-bounds=yes and corrupt output with --check-bounds=auto
code = """
using Printf
s = @sprintf("%+p", Ptr{Nothing}(UInt(0x1234)))
println(repr(s))
"""
bounds_yes_oob = false
for flag in ("--check-bounds=yes", "--check-bounds=auto")
    out = IOBuffer()
    run(pipeline(ignorestatus(`$(Base.julia_cmd()) --startup-file=no $flag -e $code`), stdout=out, stderr=out))
    text = String(take!(out))
    lines = filter(l -> !isempty(strip(l)) && !startswith(l, "Precompiling") && !startswith(strip(l), "1 dependency") && !startswith(strip(l), "✓") && !startswith(strip(l), "Info:"), split(text, '\n'))
    shown = isempty(lines) ? "" : first(lines)
    println(flag, " %+p(0x1234): ", shown)
    if flag == "--check-bounds=yes"
        global bounds_yes_oob = occursin("BoundsError", text) && occursin("18-element", text) && occursin("[19]", text)
    end
end

# 2. Direct @sprintf("%+p", Ptr{Nothing}(0x1234)) corrupts the final digit (expected "+0x0000000000001234")
s_plus = @sprintf("%+p", Ptr{Nothing}(UInt(0x1234)))
s_space = @sprintf("% p", Ptr{Nothing}(UInt(0x1234)))
println("direct @sprintf(\"%+p\", 0x1234) == \"+0x0000000000001234\": ", s_plus == "+0x0000000000001234",
        " (len=", ncodeunits(s_plus), ", last byte=0x", string(codeunit(s_plus, ncodeunits(s_plus)), base=16, pad=2), ")")
println("direct @sprintf(\"% p\", 0x1234) == \" 0x0000000000001234\": ", s_space == " 0x0000000000001234",
        " (len=", ncodeunits(s_space), ", last byte=0x", string(codeunit(s_space, ncodeunits(s_space)), base=16, pad=2), ")")

# 3. Narrow integers (sizeof < 4) throw BoundsError even under default bounds checking
narrow_oob = true
for x in (UInt8(1), Int8(1), UInt16(1), Int16(1), true)
    res = try
        @sprintf("%p", x)
    catch e
        e
    end
    println("@sprintf(\"%p\", ", typeof(x), "(", repr(x), ")) => ", typeof(res),
            res isa Exception ? ": " * sprint(showerror, res) : "")
    global narrow_oob &= (res isa BoundsError)
end

(bounds_yes_oob && narrow_oob) && println("REPRODUCED printf-pointer-plength-oob-overflow")
