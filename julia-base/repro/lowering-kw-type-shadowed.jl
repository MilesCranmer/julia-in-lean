# The declared type of a keyword is evaluated again in each call, in the scope of the method. There an
# argument can have the name that the type uses.
struct Color; name::String; end
f(; Color="red", c::Color=Color("blue")) = c
g(Color; c::Color=Main.Color("blue")) = c
h(; Color::Color=Main.Color("blue")) = Color
val(f) = try f() catch e; typeof(e) end
r1 = val(() -> f(c=Color("green")))
r2 = val(() -> g(1; c=Color("green")))
r3 = val(() -> h(Color=Color("green")))
println("other keyword: ", r1)
println("positional argument: ", r2)
println("the keyword itself: ", r3)
(r1 isa Type || r2 isa Type || r3 isa Type) && println("REPRODUCED lowering-kw-type-shadowed")
