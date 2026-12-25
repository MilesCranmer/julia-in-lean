x, y = Float16(-2047), Float16(4096)   # exact quotient -2047/4096 ≈ -0.49976
q = try div(x, y, RoundNearestTiesAway) catch e; e end
r = try rem(x, y, RoundNearestTiesAway) catch e; e end
println("div: ", repr(q), "  rem: ", repr(r))
println("Float32 reference div: ", div(Float32(x), Float32(y), RoundNearestTiesAway))

x2, y2 = reinterpret(Float16, 0xcfff), Float16(64)
q2 = try div(x2, y2, RoundNearestTiesAway) catch e; e end
r2 = try rem(x2, y2, RoundNearestTiesAway) catch e; e end
r2_shown = r2 isa Exception ? string(nameof(typeof(r2))) : repr(r2)
q32 = div(Float32(x2), Float32(y2), RoundNearestTiesAway)
println("reasonable div: ", repr(q2), "  rem: ", r2_shown)
println("reasonable Float32 div: ", repr(q32), "; signbit = ", signbit(q32))
(q isa Float16 && q != 0 && q2 isa Float16 && q2 != 0) &&
    println("REPRODUCED div-float16-ties-away-quotient")
