cases = [
    ("StepRangeLen constructor", () -> map(AbstractFloat, Base.StepRangeLen(1.0, 0.25, 3))),
    ("floating colon range", () -> map(AbstractFloat, 1.0:0.25:1.5)),
    ("Real colon range", () -> map(Real, 1.0:0.25:1.5)),
    ("collected range", () -> map(AbstractFloat, collect(1.0:0.25:1.5))),
    ("dense vector", () -> map(AbstractFloat, [1.0, 1.25, 1.5])),
]

function main()
expected_errors = ("StepRangeLen constructor", "floating colon range")
reproduced = true
for (name, f) in cases
    try
        result = f()
        println(name, ": ", repr(result))
        reproduced &= !(name in expected_errors)
    catch err
        println(name, ": ", typeof(err), ": ", sprint(showerror, err))
        reproduced &= name in expected_errors && err isa TypeError
    end
end

reproduced || error("unexpected map behavior")
println("REPRODUCED abstractarray-map-abstractfloat-steprangelen-typeerror")
end
main()
