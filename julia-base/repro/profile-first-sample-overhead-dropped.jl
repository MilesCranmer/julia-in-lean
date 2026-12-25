using Profile

# Construct ordinary 1-sample and 2-sample CPU profile buffers with valid metadata.
sf_leaf = Base.StackTraces.StackFrame(:inner_work, Symbol("work.jl"), 10, nothing, false, false, 0)
sf_root = Base.StackTraces.StackFrame(:outer_call, Symbol("work.jl"), 20, nothing, false, false, 0)
lidict = Dict{UInt64, Vector{Base.StackTraces.StackFrame}}(
    UInt64(100) => [sf_leaf],
    UInt64(200) => [sf_root],
)

# 1-sample buffer: leaf=100, root=200, metadata (thread=1, task=1, cycle=100, sleep=1, 0, 0)
data1 = UInt64[100, 200, 1, 1, 100, 1, 0, 0]
lilist1, n1, m1, totalshots1, _, _ = Profile.parse_flat(
    Base.StackTraces.StackFrame, data1, lidict, false, 1:10, typemin(UInt):typemax(UInt))
root1, _, _ = Profile.tree!(
    Profile.StackFrameTree{Base.StackTraces.StackFrame}(), data1, lidict, false, :off,
    1:10, typemin(UInt):typemax(UInt))
caller_node = root1.down[sf_root]
leaf_node = caller_node.down[sf_leaf]

println("1-sample parse_flat: totalshots=", totalshots1, " counts=", n1, " overheads=", m1, " sum(m)=", sum(m1))
println("1-sample tree!: root.count=", root1.count, " root.overhead=", root1.overhead,
        " caller.flat_count=", caller_node.flat_count,
        " leaf.overhead=", leaf_node.overhead, " leaf.flat_count=", leaf_node.flat_count)

# 2-sample buffer: both samples execute sf_leaf as leaf
data2 = UInt64[100, 1, 1, 100, 1, 0, 0, 100, 1, 1, 101, 1, 0, 0]
io = IOBuffer()
Profile.print(IOContext(io, :displaysize => (24, 120)), data2, lidict; format=:flat)
flat_out = String(take!(io))
println("2-sample flat print:")
println(flat_out)

_, n2, m2, totalshots2, _, _ = Profile.parse_flat(
    Base.StackTraces.StackFrame, data2, lidict, false, 1:10, typemin(UInt):typemax(UInt))
println("2-sample parse_flat: totalshots=", totalshots2, " counts=", n2, " overheads=", m2, " sum(m)=", sum(m2))

if totalshots1 == 1 && sum(m1) == 0 &&
   root1.count == 1 && root1.overhead == 1 &&
   caller_node.flat_count == 0 && leaf_node.overhead == 0 && leaf_node.flat_count == 0 &&
   totalshots2 == 2 && n2 == [2] && m2 == [1]
    println("REPRODUCED profile-first-sample-overhead-dropped")
end
