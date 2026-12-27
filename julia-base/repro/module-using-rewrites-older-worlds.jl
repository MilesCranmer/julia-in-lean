# A second `using` changes what a name means in a world that a running task still uses.
module A
export x
global x = 1
end

module B
export x   # exported, but not defined
end

module M end

requests = Channel{Nothing}(0)
answers = Channel{Any}(2)
function serve()
    for _ in requests
        put!(answers, try getglobal(M, :x) catch err; err end)
    end
end

w1 = Base.get_world_counter()
@eval M using ..A
w2 = Base.get_world_counter()
task = @async serve()   # runs in world w2

# Code that still runs in the world before `using ..A` asks for the name.
old = Base.invoke_in_world(w1, isdefined, M, :x)
@eval M using ..B       # changes nothing for `M.x`
w3 = Base.get_world_counter()
put!(requests, nothing)
in_task = take!(answers)
close(requests)
in_w2 = Base.invoke_in_world(w2, isdefined, M, :x)
in_w3 = Base.invoke_in_world(w3, isdefined, M, :x)
println("isdefined(M, :x) before `using ..A`: ", old)
println("isdefined(M, :x) after `using ..A`:  ", in_w2)
println("isdefined(M, :x) after `using ..B`:  ", in_w3)
println("a task started after `using ..A` reads ", repr(in_task))

if !old && !in_w2 && in_w3 && in_task isa UndefVarError
    println("REPRODUCED module-using-rewrites-older-worlds")
end
