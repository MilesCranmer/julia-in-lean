# Each call runs in a child process capped at 60 seconds. A fixed implementation
# may attempt to allocate the enormous mathematical result before rejecting it.
println("GMP ", Base.GMP.version(), ", Culong = ", Culong)

expressions = (
    "BigInt(4) ^ (big(1) << 63)",
    "BigInt(16) ^ (big(1) << 62)",
    "Base.checked_pow(4, big(1) << 63)",
)
reproduced = true
for expression in expressions
    output = IOBuffer()
    command = `timeout 60 $(Base.julia_cmd()) --startup-file=no -e "println($expression)"`
    process = run(pipeline(ignorestatus(command), stdout=output, stderr=output))
    result = strip(String(take!(output)))
    println(expression, " => ", result, " (child exit ", process.exitcode, ")")
    global reproduced &= process.exitcode == 0 && result == "1"
end
reproduced && println("REPRODUCED bignums-gmp-pow-trailing-zero-uint-wrap")
