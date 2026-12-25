using Logging

function capture(level)
    out = Pipe()
    err = Pipe()
    redirect_stdout(out) do
        redirect_stderr(err) do
            logger = SimpleLogger()
            Logging.handle_message(logger, level, "message", Main, :group, :id, "demo.jl", 1)
        end
    end
    close(out.in)
    close(err.in)
    return String(read(out)), String(read(err))
end

info_out, info_err = capture(Info)
warn_out, warn_err = capture(Warn)
println("Info message on stdout = ", occursin("message", info_out))
println("Info message on stderr = ", occursin("message", info_err))
println("Warn message on stdout = ", occursin("message", warn_out))
println("Warn message on stderr = ", occursin("message", warn_err))

if isempty(info_out) && occursin("message", info_err) && isempty(warn_out) && occursin("message", warn_err)
    println("REPRODUCED logging-simplelogger-default-info-stderr")
end
