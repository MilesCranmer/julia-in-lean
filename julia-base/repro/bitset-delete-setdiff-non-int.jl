# Reproducer for bitset-delete-setdiff-non-int
# delete!(::BitSet, n::Integer) has no fallback for non-Integer values, causing
# delete!, setdiff, setdiff!, and pop! on BitSet to throw MethodError on Float64/String
# even though `in` and `intersect!` handle those values.

bs = BitSet([1, 2])

in_2f  = 2.0 in bs
in_15f = 1.5 in bs
in_str = "a" in bs
inter_f = intersect!(copy(bs), [1.5, 2.0])
inter_a = intersect!(copy(bs), Any[1, "a"])

err_del_f  = try; delete!(copy(bs), 2.0); nothing; catch e; e; end
err_del_s  = try; delete!(copy(bs), "a"); nothing; catch e; e; end
err_sd_f   = try; setdiff(bs, [1.5, 2.0]); nothing; catch e; e; end
err_sd_a   = try; setdiff(bs, Any[1, "a"]); nothing; catch e; e; end
err_sdi_f  = try; setdiff!(copy(bs), [1.5, 2.0]); nothing; catch e; e; end
err_pop_f  = try; pop!(copy(bs), 2.0); nothing; catch e; e; end

ref_sd_f = setdiff(Set([1, 2]), [1.5, 2.0])
ref_sd_a = setdiff(Set([1, 2]), Any[1, "a"])

println("2.0 in bs = ", in_2f, ", 1.5 in bs = ", in_15f, ", \"a\" in bs = ", in_str)
println("intersect!(copy(bs), [1.5, 2.0])  => ", repr(inter_f))
println("intersect!(copy(bs), Any[1, \"a\"]) => ", repr(inter_a))
println("delete!(copy(bs), 2.0)            => ", typeof(err_del_f), ": ", first(split(sprint(showerror, err_del_f), '\n')))
println("delete!(copy(bs), \"a\")            => ", typeof(err_del_s), ": ", first(split(sprint(showerror, err_del_s), '\n')))
println("setdiff(bs, [1.5, 2.0])           => ", typeof(err_sd_f), ": ", first(split(sprint(showerror, err_sd_f), '\n')))
println("setdiff(bs, Any[1, \"a\"])          => ", typeof(err_sd_a), ": ", first(split(sprint(showerror, err_sd_a), '\n')))
println("setdiff!(copy(bs), [1.5, 2.0])    => ", typeof(err_sdi_f), ": ", first(split(sprint(showerror, err_sdi_f), '\n')))
println("pop!(copy(bs), 2.0)               => ", typeof(err_pop_f), ": ", first(split(sprint(showerror, err_pop_f), '\n')))
println("setdiff(Set([1, 2]), [1.5, 2.0])  => ", repr(ref_sd_f))
println("setdiff(Set([1, 2]), Any[1, \"a\"]) => ", repr(ref_sd_a))

if in_2f && !in_15f && !in_str && inter_f == BitSet([2]) && inter_a == BitSet([1]) &&
   err_del_f isa MethodError && err_del_s isa MethodError &&
   err_sd_f isa MethodError && err_sd_a isa MethodError &&
   err_sdi_f isa MethodError && err_pop_f isa MethodError &&
   ref_sd_f == Set([1]) && ref_sd_a == Set([2])
    println("REPRODUCED bitset-delete-setdiff-non-int")
else
    println("NOT REPRODUCED")
end
