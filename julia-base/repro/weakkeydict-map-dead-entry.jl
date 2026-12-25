function insert_ephemeral!(dict)
    key = Ref(1)
    reference = WeakRef(key)
    dict[key] = 7
    return reference
end

dict = WeakKeyDict{Any,Int}()
reference = insert_ephemeral!(dict)
for _ in 1:20
    GC.gc(true)
    reference.value === nothing && break
end
reference.value === nothing || error("ephemeral key was not collected")

visible_entries = collect(dict)
calls = Ref(0)
map!(values(dict)) do value
    calls[] += 1
    value + 1
end

println("visible entries before map! = ", visible_entries)
println("map! calls = ", calls[])
println("visible entries after map! = ", collect(dict))

if isempty(visible_entries) && calls[] == 1 && isempty(collect(dict))
    println("REPRODUCED weakkeydict-map-dead-entry")
end
