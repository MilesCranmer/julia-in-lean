using Logging

# Control: maxlog=0 emits 0 times on both ConsoleLogger and SimpleLogger.
io_c0 = IOBuffer()
with_logger(ConsoleLogger(io_c0)) do
    for _ in 1:3
        @warn "zero_console" _id=:z_c maxlog=0
    end
end
out_c0 = String(take!(io_c0))

io_s0 = IOBuffer()
with_logger(SimpleLogger(io_s0)) do
    for _ in 1:3
        @warn "zero_simple" _id=:z_s maxlog=0
    end
end
out_s0 = String(take!(io_s0))

# Bug: maxlog=-1 emits ONCE on both ConsoleLogger and SimpleLogger (more than maxlog=0!).
io_cn = IOBuffer()
with_logger(ConsoleLogger(io_cn)) do
    for _ in 1:3
        @warn "neg_console" _id=:n_c maxlog=-1
    end
end
out_cn = String(take!(io_cn))

io_sn = IOBuffer()
with_logger(SimpleLogger(io_sn)) do
    for _ in 1:3
        @warn "neg_simple" _id=:n_s maxlog=-1
    end
end
out_sn = String(take!(io_sn))

println("ConsoleLogger maxlog=0  emitted: ", !isempty(out_c0))
println("SimpleLogger  maxlog=0  emitted: ", !isempty(out_s0))
println("ConsoleLogger maxlog=-1 emitted: ", !isempty(out_cn), " (output: ", repr(out_cn), ")")
println("SimpleLogger  maxlog=-1 emitted: ", !isempty(out_sn), " (output: ", repr(out_sn), ")")

if isempty(out_c0) && isempty(out_s0) && !isempty(out_cn) && !isempty(out_sn)
    println("REPRODUCED logging-negative-maxlog-emits-once")
end
