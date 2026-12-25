println("JULIA ", VERSION, " COMMIT ", Base.GIT_VERSION_INFO.commit)

let
    err1 = nothing
    try
        Base.AsyncGenerator(batch -> [a[1] + 1 for a in batch], 1:4; batch_size=2)
    catch e
        err1 = e
    end

    err2 = nothing
    try
        Base.AsyncGenerator(identity, 1:4; batch_size=nothing)
    catch e
        err2 = e
    end

    # Control: AsyncCollector accepts batch_size=2, and AsyncGenerator works without batch_size
    res_ctrl = collect(Base.AsyncGenerator(x -> x + 1, 1:4; ntasks=2))
    c_ctrl = Base.AsyncCollector(batch -> [a[1] + 1 for a in batch], Dict{Int,Any}(), 1:4; batch_size=2)

    println("AsyncGenerator(...; batch_size=2)       => ", typeof(err1), ": ", sprint(showerror, err1))
    println("AsyncGenerator(...; batch_size=nothing) => ", typeof(err2), ": ", sprint(showerror, err2))
    println("control AsyncGenerator without batch_size => ", res_ctrl)
    println("control AsyncCollector with batch_size=2  => batch_size=", c_ctrl.batch_size)

    if err1 isa MethodError && err2 isa MethodError && res_ctrl == [2, 3, 4, 5] && c_ctrl.batch_size == 2
        println("REPRODUCED asyncmap-asyncgenerator-batch-size-kwarg")
    end
end
