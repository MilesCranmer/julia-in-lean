c = `echo hi`
sub_vec = split("A=1 B=2")
println("typeof(split(\"A=1 B=2\")) = ", typeof(sub_vec))
println("setenv(c, split(\"A=1 B=2\")).env => ", repr(setenv(c, sub_vec).env))

e1 = try
    addenv(c, sub_vec; inherit=false)
    nothing
catch e
    e
end
println("addenv(c, split(\"A=1 B=2\")) => ", typeof(e1), ": ", first(split(sprint(showerror, e1), '\n')))

immd = Base.ImmutableDict("A" => "1")
println("setenv(c, ImmutableDict(\"A\"=>\"1\")).env => ", repr(setenv(c, immd).env))
e2 = try
    addenv(c, immd; inherit=false)
    nothing
catch e
    e
end
println("addenv(c, ImmutableDict(\"A\"=>\"1\")) => ", typeof(e2), ": ", first(split(sprint(showerror, e2), '\n')))

idd = IdDict("A" => "1")
e3 = try
    addenv(c, idd; inherit=false)
    nothing
catch e
    e
end
println("addenv(c, IdDict(\"A\"=>\"1\")) => ", typeof(e3), ": ", first(split(sprint(showerror, e3), '\n')))

if setenv(c, sub_vec).env == ["A=1", "B=2"] &&
   e1 isa MethodError && e2 isa MethodError && e3 isa MethodError
    println("REPRODUCED cmd-addenv-substring-vector-methoderror")
end
