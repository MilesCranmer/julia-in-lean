# A method of a local function in an inner scope captures a variable of that scope. The closure is
# made at the first method, when the variable has no value.
function t()
    f(x) = 1
    let c = 2
        f() = c
    end
    return (f(1), f())
end
r = try
    t()
catch e
    first(split(sprint(showerror, e), '\n'))
end
println("(f(1), f()) = ", r)
r == (1, 2) || println("REPRODUCED closures-method-in-inner-scope")
