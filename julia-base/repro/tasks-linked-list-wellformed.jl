# Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027
# The documented intrusive element field types allow this small value.
mutable struct StaleNextNode
    next::Union{StaleNextNode,Nothing}
    queue::Any
end

q = Base.IntrusiveLinkedList{StaleNextNode}()
other = Base.IntrusiveLinkedList{StaleNextNode}()
b = StaleNextNode(nothing, nothing)
push!(other, b)
a = StaleNextNode(b, nothing)

@assert q.head === nothing && q.tail === nothing
push!(q, a)  # succeeds: only a.queue is checked

# Expected: q is a well-formed chain whose stored tail is its final reachable
# node, and no node belongs to two lists.
# Actual behavior: traversal visits a, b, while q.tail is still a;
# b is still owned by and reachable from other.
first_item = iterate(q)
second_item = iterate(q, first_item[2])
@assert first_item[1] === a
@assert second_item[1] === b
@assert iterate(q, second_item[2]) === nothing
@assert q.tail === a
@assert b.queue === other && other.head === b && other.tail === b
println("push succeeded; traversal ends at b, stored tail is a, and b remains in other")
