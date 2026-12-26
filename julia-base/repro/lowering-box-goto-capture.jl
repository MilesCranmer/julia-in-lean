# A closure in a `@goto` loop keeps an old value of the variable.
function f()
    local x
    fs = []
    i = 0
    @label start
    i += 1
    x = i
    push!(fs, () -> x)
    i < 3 && @goto start
    return [g() for g in fs]
end
r = f()
println("closures over one shared x: ", r)
r == [1, 2, 3] && println("REPRODUCED lowering-box-goto-capture")
