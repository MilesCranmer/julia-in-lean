using Pkg
const V = Pkg.Types

# Control: unmatched string returns nothing when throw=false
ctrl = V.semver_spec("not-a-version"; throw=false)
println("semver_spec(\"not-a-version\"; throw=false) => ", repr(ctrl))

# Bug: matched-but-invalid specs STILL THROW even with throw=false,
# and "< 0" / "< 0.0" crash with internal InexactError(:trunc, (UInt32, -1)).
cases = ["< 0", "< 0.0", "< 0.0.0", "0.0.0", "9999999999"]
errs = Dict{String, Any}()
for s in cases
    errs[s] = try
        res = V.semver_spec(s; throw=false)
        println("semver_spec(", repr(s), "; throw=false) => ", repr(res))
        nothing
    catch e
        println("semver_spec(", repr(s), "; throw=false) THREW ", typeof(e), ": ", e)
        e
    end
end

if ctrl === nothing &&
   errs["< 0"] isa InexactError &&
   errs["< 0.0"] isa InexactError &&
   errs["< 0.0.0"] isa ErrorException &&
   errs["0.0.0"] isa ErrorException &&
   errs["9999999999"] isa InexactError
    println("REPRODUCED pkg-semver-spec-nothrow-throws")
end
