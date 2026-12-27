# With a keyword in the call, a variable that is an argument is read after the later arguments ran.
plain(a, b) = (a, b)
withkw(a, b; k=0) = (a, b)
function run()
    n = 1
    next() = (n += 1)
    r1 = plain(n, next())
    n = 1
    r2 = withkw(n, next())
    n = 1
    r3 = withkw(n, next(); k=1)
    return r1, r2, r3
end
r1, r2, r3 = run()
println("plain(n, next()) = ", r1)
println("withkw(n, next()) = ", r2)
println("withkw(n, next(); k=1) = ", r3)
r1 == r2 == (1, 2) && r3 == (2, 2) && println("REPRODUCED lowering-kwcall-argument-read-late")
