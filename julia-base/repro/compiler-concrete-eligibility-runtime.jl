# Concrete evaluation drops the effect that marks a mutable result (JuliaLang/julia#64412).
# pick returns an existing global Ref, and the surrounding function reads its field.
# The check looks for a stale result, not only for wrong compiler effect bits.

module ConcreteEligibilityRuntimeCheck
const A = Ref(0)
const B = Ref(2)
pick(x::Bool) = x ? A : B
k() = pick(true)[]
f() = k()

function check()
    first = f()
    A[] = 1
    second = f()
    current = A[]
    println("Julia ", VERSION, ": before=", first, ", after=", second,
            ", current=", current)
    first == 0 && second == 0 && current == 1
end
end

id = "compiler-concrete-eligibility-runtime"
try
    reproduced = ConcreteEligibilityRuntimeCheck.check()
    println(reproduced ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
catch err
    println("Check raised ", typeof(err), ": ", sprint(showerror, err))
    println("NOT_REPRODUCED $id")
end
