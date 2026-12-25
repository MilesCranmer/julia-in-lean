v_dup = [1, 1, missing]
t_dup = (1, 1, missing)
v_oob = [1, 4, missing]
t_oob = (1, 4, missing)
t_32  = ntuple(i -> i == 32 ? missing : 1, 32)

r_vdup = isperm(v_dup)
r_tdup = isperm(t_dup)
r_voob = isperm(v_oob)
r_toob = isperm(t_oob)
r_t32  = isperm(t_32)

println("isperm([1, 1, missing]) = ", repr(r_vdup))
println("isperm((1, 1, missing)) = ", repr(r_tdup))
println("isperm([1, 4, missing]) = ", repr(r_voob))
println("isperm((1, 4, missing)) = ", repr(r_toob))
println("isperm(32-tuple (1,...,1,missing)) = ", repr(r_t32))

if r_vdup === false && r_tdup === missing &&
        r_voob === false && r_toob === missing &&
        r_t32 === false
    println("REPRODUCED combinatorics-isperm-tuple-missing")
end
