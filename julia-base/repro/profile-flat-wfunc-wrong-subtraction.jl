using Profile

fname = "compute_matrix_eigenvalue"  # 25 characters
sf = Base.StackTraces.StackFrame(Symbol(fname), Symbol("f.jl"), 1, nothing, false, false, 0)
lidict = Dict{UInt64, Vector{Base.StackTraces.StackFrame}}(UInt64(100) => [sf])
data = UInt64[100, 1, 1, 100, 1, 0, 0, 100, 1, 1, 101, 1, 0, 0]

# In an 80-column terminal: ntext = 57, maxfile = 6, maxfunc = 25 + 25 = 50 (6 + 50 = 56 <= 57).
# Both file and full function name easily fit, yet wfunc = ntext - maxfunc = 7 truncates to 7 chars.
io = IOBuffer()
Profile.print(IOContext(io, :displaysize => (24, 80)), data, lidict; format=:flat)
out80 = String(take!(io))
println("80-col output:")
println(out80)

# Control: in a 120-column terminal, ntext = 97, wfunc = 97 - 50 = 47 >= 25 (not truncated).
io2 = IOBuffer()
Profile.print(IOContext(io2, :displaysize => (24, 120)), data, lidict; format=:flat)
out120 = String(take!(io2))
println("120-col contains full name: ", occursin(fname, out120))
println("80-col contains full name:  ", occursin(fname, out80))
println("80-col contains truncated:  ", occursin("comput…", out80))

if !occursin(fname, out80) && occursin("comput…", out80) && occursin(fname, out120)
    println("REPRODUCED profile-flat-wfunc-wrong-subtraction")
end
