function run_checkbounds(expr::String)
    cmd = `$(Base.julia_cmd()) --startup-file=no --history-file=no --check-bounds=yes -e $expr`
    out = IOBuffer()
    err = IOBuffer()
    p = run(pipeline(ignorestatus(cmd), stdout=out, stderr=err))
    errlines = split(strip(String(take!(err))), '\n')
    firstline = isempty(errlines) ? "" : errlines[1]
    return p.exitcode, firstline
end

s1, t1 = Base.Sort.make_scratch(Int64[], Float32, 25)
s2, t2 = Base.Sort.make_scratch(Int64[], Int8, 31)
println("make_scratch(Int64[], Float32, 25) => length(s)=", length(s1), ", length(t)=", length(t1))
println("make_scratch(Int64[], Int8, 31) => length(s)=", length(s2), ", length(t)=", length(t2))

c1, e1 = run_checkbounds("partialsort!(Float32.(25:-1:1), 10; scratch=Int64[])")
println("--check-bounds=yes partialsort!(Float32.(25:-1:1), 10; scratch=Int64[]): exit=", c1, " | ", e1)

c2, e2 = run_checkbounds("partialsort!(Int8.(25:-1:1), 10; scratch=Int64[])")
println("--check-bounds=yes partialsort!(Int8.(25:-1:1), 10; scratch=Int64[]): exit=", c2, " | ", e2)

c3, e3 = run_checkbounds("partialsort!(Int8.(31:-1:1), 10; scratch=Int64[])")
println("--check-bounds=yes partialsort!(Int8.(31:-1:1), 10; scratch=Int64[]): exit=", c3, " | ", e3)

ok = length(t1) == 24 && length(t2) == 24 &&
     c1 != 0 && occursin("BoundsError", e1) &&
     c2 != 0 && occursin("BoundsError", e2) &&
     c3 != 0 && occursin("BoundsError", e3)

println(ok ? "REPRODUCED sort-make-scratch-div-oob" : "NOT_REPRODUCED sort-make-scratch-div-oob")
