x, y = [1], [1]
identity_set = IdSet{Any}([x])
value_set = Set{Any}([y])

idset_first = identity_set == value_set
set_first = value_set == identity_set
issetequal_idset_first = issetequal(identity_set, value_set)
issetequal_set_first = issetequal(value_set, identity_set)

println("x === y = ", x === y, ", isequal(x, y) = ", isequal(x, y))
println("IdSet == Set = ", idset_first)
println("Set == IdSet = ", set_first)
println("issetequal(IdSet, Set) = ", issetequal_idset_first)
println("issetequal(Set, IdSet) = ", issetequal_set_first)

if idset_first != set_first && issetequal_idset_first != issetequal_set_first
    println("REPRODUCED iddicts-idset-set-equality-asymmetric")
end
