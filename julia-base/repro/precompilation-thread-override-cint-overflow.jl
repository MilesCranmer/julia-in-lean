using Pkg

root = mktempdir()
try
    package_dir = joinpath(root, "ProbePkg")
    env_dir = joinpath(root, "env")
    mkpath(joinpath(package_dir, "src"))
    mkpath(env_dir)
    uuid = "2c7a7b43-a902-4a8c-8f2f-c6d8c2027301"
    write(joinpath(package_dir, "Project.toml"), "name = \"ProbePkg\"\nuuid = \"$uuid\"\nversion = \"0.1.0\"\n")
    write(joinpath(package_dir, "src", "ProbePkg.jl"), "module ProbePkg\nf() = 1\nend\n")
    Pkg.activate(env_dir; io=devnull)
    Pkg.develop(PackageSpec(path=package_dir); io=devnull)
    ENV["JULIA_PRECOMPILE_THREADS"] = "2147483648"
    ENV["JULIA_NUM_PRECOMPILE_TASKS"] = "2"

    caught = nothing
    try
        Pkg.precompile(; io=devnull)
    catch err
        caught = err
    end
    if caught isa InexactError
        println("REPRODUCED precompilation-thread-override-cint-overflow")
        println("Pkg.precompile threw ", typeof(caught), ": ", sprint(showerror, caught))
    elseif caught === nothing
        println("NO REPRODUCTION on ", VERSION, ": Pkg.precompile completed")
    else
        throw(caught)
    end
finally
    rm(root; recursive=true, force=true)
end
