mktempdir() do root
    file = joinpath(root, "entry")
    write(file, "payload")
    target = file * "/"
    relative = relpath(target, root)
    resolved = joinpath(root, relative)

    println("target suffix = ", repr("entry/"))
    println("relpath(target, root) = ", repr(relative))
    println("isdirpath(target) = ", isdirpath(target))
    println("isdirpath(resolved) = ", isdirpath(resolved))
    println("read(resolved, String) = ", repr(read(resolved, String)))
    try
        read(target, String)
    catch err
        println("read(target, String) = ", nameof(typeof(err)))
    end
    isdirpath(target) && !isdirpath(resolved) || error("relpath kept the trailing separator")
    println("REPRODUCED paths-relpath-trailing-separator")
end
