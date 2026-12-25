# Reproducer for reducedim-findminmax-rind-extra-dims-oob
# Base.findminmax! only checks axes(Rval, i) == axes(Rind, i) for i = 1:ndims(A),
# allowing Rind with ndims(Rind) > ndims(A) and a 0-length trailing dimension
# (e.g. 1x0 Matrix) to reach @inbounds Rind[1] read/write past a 0-element buffer.

function run_checkbounds(expr::String)
    cmd = `$(Base.julia_cmd()) --startup-file=no --history-file=no --check-bounds=yes -e $expr`
    p = Pipe()
    proc = run(pipeline(ignorestatus(cmd), stdout=p, stderr=p))
    close(p.in)
    out = read(p, String)
    return proc.exitcode, out
end

code1, out1 = run_checkbounds("findmin!([0], zeros(Int, 1, 0), [3, 1, 2])")
code2, out2 = run_checkbounds("findmax!([0], zeros(Int, 1, 0), [3, 1, 2])")
code3, out3 = run_checkbounds("findmin!(zeros(Int, 1, 2), zeros(CartesianIndex{2}, 1, 2, 0), [3 4; 1 2])")

println("--check-bounds=yes findmin! 1x0: exit=", code1, " | ", first(split(strip(out1), '\n')))
println("--check-bounds=yes findmax! 1x0: exit=", code2, " | ", first(split(strip(out2), '\n')))
println("--check-bounds=yes findmin! 1x2x0: exit=", code3, " | ", first(split(strip(out3), '\n')))

# Under default bounds checking, mismatched 1x2 Rind is also silently accepted:
rv = [0]
ri = zeros(Int, 1, 2)
res = findmin!(rv, ri, [3, 1, 2])
println("default findmin!([0], zeros(Int, 1, 2), [3, 1, 2]) => ", repr(res))

oob1 = code1 != 0 && occursin("BoundsError", out1) && occursin("1×0", out1)
oob2 = code2 != 0 && occursin("BoundsError", out2) && occursin("1×0", out2)
oob3 = code3 != 0 && occursin("BoundsError", out3) && occursin("1×2×0", out3)
mismatch_accepted = res == ([1], [2 0])

if oob1 && oob2 && oob3 && mismatch_accepted
    println("REPRODUCED reducedim-findminmax-rind-extra-dims-oob")
else
    println("NOT REPRODUCED")
end
