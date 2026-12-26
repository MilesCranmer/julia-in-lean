# `export x, y` in one statement leaves old answers behind. `export x; export y` does not.
module C; export y; const y = 2; end
module A; const y = 1; end
module B; using ..A, ..C; end
@eval A import ..B: y as x      # `B.y` is `C.y`

module Reader
import ..A
f() = A.x
end
before = Reader.f()

@eval A export x, y             # now `B.y` is ambiguous, so `A.x` is not defined anymore
name = isdefined(A, :x)
code = try Reader.f() catch err; err end
println("before the export: f() = ", before)
println("after the export:  isdefined(A, :x) = ", name, ", f() = ", repr(code))

# The same for a name that should become defined.
module P; const y = 1; end
module Q; end
@assert !isdefined(Q, :x)
@eval Q using ..P
@eval P import ..Q: y as x      # `Q.y` is not defined yet
@eval P export x, y
println("isdefined(P, :x) = ", isdefined(P, :x), ", isdefined(Q, :x) = ", isdefined(Q, :x))

if before === 2 && !name && code === 2 && isdefined(P, :x) && !isdefined(Q, :x)
    println("REPRODUCED module-export-several-names-stale-import")
end
