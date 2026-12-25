# Base-only guarded recursion; no fields of the wrapper are modified.
function check_once_process_reentry()
    holder = Ref{Any}()
    calls = Ref(0)
    inner = Ref(0)
    once = Base.OncePerProcess{Int}() do
        calls[] += 1
        if calls[] == 1
            inner[] = holder[]()
            inner[] + 10
        else
            1
        end
    end
    holder[] = once
    outer = once()
    cached = once()
    println("calls=", calls[], " inner=", inner[], " outer=", outer,
            " cached=", cached)
    calls[] == 2 && inner[] == 1 && outer == 11 && cached == 11
end

id = "extbase-once-process-reentry"
matched = try
    check_once_process_reentry()
catch error
    println("unexpected_exception=", typeof(error))
    false
end
println(matched ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
