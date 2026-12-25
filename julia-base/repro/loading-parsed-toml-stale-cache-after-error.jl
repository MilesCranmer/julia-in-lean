dir = mktempdir()
path = joinpath(dir, "Project.toml")
write(path, "")
println("initial: ", Base.parsed_toml(path))
sleep(1.1)
write(path, "@\n")

results = map(1:2) do attempt
    result = try
        Base.parsed_toml(path)
    catch e
        e
    end
    println("refresh ", attempt, ": ", result isa Exception ? (typeof(result), sprint(showerror, result)) : result)
    result
end
results[1] isa Exception && results[2] isa AbstractDict || error("the second read did not return stale data")
println("REPRODUCED loading-parsed-toml-stale-cache-after-error")
