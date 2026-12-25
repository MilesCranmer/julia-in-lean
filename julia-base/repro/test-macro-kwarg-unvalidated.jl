using Test

mutable struct CaptureTSKw <: Test.AbstractTestSet
    results::Vector{Any}
    CaptureTSKw() = new(Any[])
    CaptureTSKw(::AbstractString) = new(Any[])
end
Test.record(ts::CaptureTSKw, r) = (push!(ts.results, r); r)
Test.finish(ts::CaptureTSKw) = ts

# 1. Invalid non-assignment syntax silently passes failing tests as Broken / Skipped
ts = @testset CaptureTSKw begin
    @test 1 == 2 broken(true)
    @test 1 == 2 broken && true
    @test 1 == 2 skip(true)
end
println("@test 1 == 2 broken(true)   => ", typeof(ts.results[1]), " (", ts.results[1].test_type, ")")
println("@test 1 == 2 broken && true => ", typeof(ts.results[2]), " (", ts.results[2].test_type, ")")
println("@test 1 == 2 skip(true)     => ", typeof(ts.results[3]), " (", ts.results[3].test_type, ")")

# 2. Bare symbol crashes with FieldError / ErrorException on kw.args instead of invalid test macro call
err_sym = try
    @eval @test 1 == 1 foo
    nothing
catch e
    e isa LoadError ? e.error : e
end
println("@test 1 == 1 foo            => ", typeof(err_sym), ": ", err_sym)

# 3. 0-arg call broken() crashes with BoundsError on kw.args[2]
err_empty = try
    @eval @test 1 == 2 broken()
    nothing
catch e
    e isa LoadError ? e.error : e
end
println("@test 1 == 2 broken()       => ", typeof(err_empty), ": ", err_empty)

if ts.results[1] isa Test.Broken && ts.results[1].test_type === :test &&
   ts.results[2] isa Test.Broken && ts.results[2].test_type === :test &&
   ts.results[3] isa Test.Broken && ts.results[3].test_type === :skipped &&
   (err_sym isa FieldError || (err_sym isa ErrorException && occursin("no field args", err_sym.msg))) &&
   err_empty isa BoundsError
    println("REPRODUCED test-macro-kwarg-unvalidated")
end
