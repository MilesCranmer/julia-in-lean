sub = SubString("/tmp/a", 1)
strp = strip("/tmp/a ")

r_str = relpath("/tmp/a")
r_two = relpath(sub, ".")
println("relpath(\"/tmp/a\") == relpath(SubString(\"/tmp/a\", 1), \".\") => ", r_str == r_two)

e1 = try
    relpath(sub)
    nothing
catch e
    e
end
println("relpath(SubString(\"/tmp/a\", 1)) => ", typeof(e1), ": ", first(split(sprint(showerror, e1), '\n')))

e2 = try
    relpath(strp)
    nothing
catch e
    e
end
println("relpath(strip(\"/tmp/a \")) => ", typeof(e2), ": ", first(split(sprint(showerror, e2), '\n')))

if r_str == r_two && e1 isa MethodError && e2 isa MethodError
    println("REPRODUCED path-relpath-abstractstring-default-methoderror")
end
