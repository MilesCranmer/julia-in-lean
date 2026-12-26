# A closure in a loop keeps an old value of a variable declared outside the loop.
function f()
    local x
    fs = []
    for i in 1:3
        x = i
        push!(fs, () -> x)
    end
    return [g() for g in fs]
end
r = f()
println("closures over one shared x: ", r)
r == [1, 2, 3] && println("REPRODUCED lowering-box-loop-capture")
