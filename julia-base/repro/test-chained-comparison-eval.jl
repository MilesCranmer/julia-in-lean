using Test

# Capture Test results inside a custom AbstractTestSet so we inspect exact Error/Pass outcomes
mutable struct CaptureTS <: Test.AbstractTestSet
    results::Vector{Any}
    CaptureTS() = new(Any[])
    CaptureTS(::AbstractString) = new(Any[])
end
Test.record(ts::CaptureTS, r) = (push!(ts.results, r); r)
Test.finish(ts::CaptureTS) = ts

# 1. Chained broadcast comparisons evaluate cleanly to `true` in Julia, but crash inside `@test`
actual_bcast_lt = (1 .< 2 .< 3)
actual_bcast_eq = (1 .== 1 .== 1)
ts1 = @testset CaptureTS begin
    @test 1 .< 2 .< 3
    @test 1 .== 1 .== 1
end
println("actual (1 .< 2 .< 3) = ", actual_bcast_lt, "; @test result = ", typeof(ts1.results[1]), " (", ts1.results[1].test_type, "): ", first(split(ts1.results[1].value, '\n')))
println("actual (1 .== 1 .== 1) = ", actual_bcast_eq, "; @test result = ", typeof(ts1.results[2]), " (", ts1.results[2].test_type, "): ", first(split(ts1.results[2].value, '\n')))

# 2. Chained comparisons short-circuit in Julia, but `@test` eagerly evaluates all operands
actual_sc = !(2 < 1 < Int[][1])
ts2 = @testset CaptureTS begin
    @test !(2 < 1 < Int[][1])
end
println("actual !(2 < 1 < Int[][1]) = ", actual_sc, "; @test result = ", typeof(ts2.results[1]), " (", ts2.results[1].test_type, "): ", first(split(ts2.results[1].value, '\n')))

if actual_bcast_lt === true && actual_bcast_eq === true && actual_sc === true &&
   ts1.results[1] isa Test.Error && occursin("UndefVarError", ts1.results[1].value) &&
   ts1.results[2] isa Test.Error && occursin("UndefVarError", ts1.results[2].value) &&
   ts2.results[1] isa Test.Error && occursin("BoundsError", ts2.results[1].value)
    println("REPRODUCED test-chained-comparison-eval")
end
