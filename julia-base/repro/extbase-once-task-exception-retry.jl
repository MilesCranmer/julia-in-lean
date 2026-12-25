# Base-only check of the unconditional OncePerTask exactly-once wording.
# Expected: the first exception leaves no cache entry; the next call retries.
function check_once_task_retry()
    calls = Ref(0)
    first_error = ErrorException("first initialization failed")
    once = Base.OncePerTask{Int}() do
        calls[] += 1
        calls[] == 1 && throw(first_error)
        17
    end
    caught = try
        once()
        nothing
    catch error
        error
    end
    second = once()
    third = once()
    println("calls=", calls[], " original_exception=", caught === first_error,
            " second=", second, " cached=", third)
    calls[] == 2 && caught === first_error && second == 17 && third == 17
end

id = "extbase-once-task-exception-retry"
matched = try
    check_once_task_retry()
catch error
    println("unexpected_exception=", typeof(error))
    false
end
println(matched ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
