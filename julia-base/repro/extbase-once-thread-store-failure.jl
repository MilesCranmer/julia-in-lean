# Each child process is stopped after a time limit, so this script terminates.
# A timeout means that the call did not finish within the limit. The slot state it
# leaves behind never changes, so the call would wait forever.
const check_id = "extbase-once-thread-store-failure"

function child_case(bad_value)
    calls = Ref(0)
    once = Base.OncePerThread{Int}() do
        calls[] += 1
        bad_value ? 1.5 : 17
    end
    tid = Threads.threadid()
    if bad_value
        caught = try
            once[tid]
            nothing
        catch error
            error
        end
        reference = try
            Int(1.5)
            nothing
        catch error
            error
        end
        exact_error = caught isa InexactError &&
            sprint(showerror, caught) == sprint(showerror, reference)
        println("FIRST_CONVERSION_ERROR=", exact_error, " CALLS=", calls[])
        flush(stdout)
        exact_error || return
        try
            once[tid]
            println("SECOND_RETURNED")
        catch error
            println("SECOND_THROWN=", typeof(error))
        end
        flush(stdout)
    else
        first = once[tid]
        second = once[tid]
        println("CONTROL_FIRST=", first, " CONTROL_SECOND=", second, " CALLS=", calls[])
        flush(stdout)
    end
end

function run_bounded(mode; seconds=3.0)
    mktemp() do path, output
        command = `$(Base.julia_cmd()) --startup-file=no --threads=1,0 $(@__FILE__) $mode`
        process = run(pipeline(command, stdout=output, stderr=output); wait=false)
        deadline = time() + seconds
        while process_running(process) && time() < deadline
            sleep(0.02)
        end
        timed_out = process_running(process)
        if timed_out
            kill(process, Base.SIGKILL)
        end
        wait(process)
        flush(output)
        seekstart(output)
        text = read(output, String)
        (timed_out, text, process.exitcode)
    end
end

function parent_check()
    control_timeout, control_text, control_exit = run_bounded("control")
    bad_timeout, bad_text, bad_exit = run_bounded("bad")
    print("control: ", control_text)
    print("bad: ", bad_text)
    println("second_call_timeout=", bad_timeout, " bound_seconds=3.0")
    !control_timeout && control_exit == 0 &&
        occursin("CONTROL_FIRST=17 CONTROL_SECOND=17 CALLS=1", control_text) &&
        bad_timeout && occursin("FIRST_CONVERSION_ERROR=true CALLS=1", bad_text) &&
        !occursin("SECOND_RETURNED", bad_text) && !occursin("SECOND_THROWN", bad_text)
end

if !isempty(ARGS)
    child_case(ARGS[1] == "bad")
else
    matched = try
        parent_check()
    catch error
        println("unexpected_exception=", typeof(error))
        false
    end
    println(matched ? "REPRODUCED $check_id" : "NOT_REPRODUCED $check_id")
end
