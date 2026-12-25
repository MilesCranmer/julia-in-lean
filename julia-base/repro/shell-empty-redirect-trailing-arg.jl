function parse_only(input)
    try
        return Base.shell_parse(input)
    catch err
        return err
    end
end

for input in ("echo > ''", "echo > '' x")
    result = parse_only(input)
    print("Base.shell_parse(", repr(input), ") => ")
    if result isa Exception
        println(typeof(result), ": ", sprint(showerror, result))
    else
        println(result)
    end
end

bare = parse_only("echo > ''")
trailing = parse_only("echo > '' x")
if bare isa ErrorException && occursin("redirect operator without filename", sprint(showerror, bare)) &&
        trailing isa Tuple && occursin("cmd_interpolate", sprint(show, trailing[1]))
    println("REPRODUCED shell-empty-redirect-trailing-arg")
end
