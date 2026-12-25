key = Ref(1)
dict = WeakKeyDict{Any,Int}(key => 7)
result = sizehint!(dict, 10)

println("result type = ", typeof(result))
println("returned WeakKeyDict = ", result === dict)
println("visible entries unchanged = ", collect(dict))

if result === dict.ht && result !== dict && collect(dict) == [key => 7]
    println("REPRODUCED weakkeydict-sizehint-return")
end
