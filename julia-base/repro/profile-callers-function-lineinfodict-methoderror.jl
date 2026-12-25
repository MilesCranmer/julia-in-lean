using Profile

sf_sin = Base.StackTraces.StackFrame(:sin, Symbol("trig.jl"), 10, nothing, false, false, 0)
sf_caller = Base.StackTraces.StackFrame(:my_caller, Symbol("app.jl"), 20, nothing, false, false, 0)
lidict = Profile.LineInfoDict(UInt64(100) => [sf_sin], UInt64(200) => [sf_caller])
data = UInt64[100, 200, 0]

# String form accepts LineInfoDict (the type returned by Profile.retrieve())
by_str = Profile.callers("sin", data, lidict)
println("callers(\"sin\", data, lidict) => ", by_str)

# Function form with LineInfoFlatDict works
flat_data, flat_dict = Profile.flatten(data, lidict)
by_fn_flat = Profile.callers(sin, flat_data, flat_dict)
println("callers(sin, flat_data, flat_dict) => ", by_fn_flat)

# Function form with LineInfoDict (as returned by Profile.retrieve()) throws MethodError
err = try
    Profile.callers(sin, data, lidict)
    nothing
catch e
    e
end
println("callers(sin, data, lidict) => ", typeof(err), ": ", err)

if by_str == [(1, sf_caller)] && by_fn_flat == [(1, sf_caller)] && err isa MethodError
    println("REPRODUCED profile-callers-function-lineinfodict-methoderror")
end
