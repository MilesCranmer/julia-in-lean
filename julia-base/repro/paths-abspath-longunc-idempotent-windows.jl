if VERSION < v"1.14.0-DEV"
    include(joinpath(@__DIR__, "windows-path-harness-1.13.2.jl"))
    const WPH = WindowsPathHarness113
else
    include(joinpath(@__DIR__, "windows-path-harness.jl"))
    const WPH = WindowsPathHarness
end

path = "\\\\?\\UNC\\\\a\\b"
first = WPH.abspath(path)
second = WPH.abspath(first)
normalized_first = WPH.normpath(first)
expected = "\\\\?\\UNC\\a\\b"

println("input = ", repr(path))
println("first abspath = ", repr(first))
println("second abspath = ", repr(second))
println("normpath(first abspath) = ", repr(normalized_first))
println("expected fixed point = ", repr(expected))

if WPH.isabspath(path) && first == expected && second == expected * "\\" &&
   normalized_first == expected * "\\"
    println("REPRODUCED paths-abspath-longunc-idempotent-windows")
end
