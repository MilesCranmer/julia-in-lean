using Pkg
const V = Pkg.Types

# Wildcard lower bound with 1- or 2-component upper bound:
r12 = V.VersionRange("* - 1.2")
s12 = string(r12)
r12_rt = V.VersionRange(s12)

r1 = V.VersionRange("* - 1")
s1 = string(r1)
r1_rt = V.VersionRange(s1)

println("r12 = ", repr(r12), " -> string = ", repr(s12), " -> reparsed = ", repr(r12_rt))
println("v\"1.2.5\" in r12 = ", v"1.2.5" in r12, ", in reparsed = ", v"1.2.5" in r12_rt)
println("r1  = ", repr(r1),  " -> string = ", repr(s1),  " -> reparsed = ", repr(r1_rt))
println("v\"1.3.0\" in r1  = ", v"1.3.0" in r1,  ", in reparsed = ", v"1.3.0" in r1_rt)

# Control: explicit lower bound round-trips accurately
ctrl = V.VersionRange("0.5 - 1.2")
ctrl_rt = V.VersionRange(string(ctrl))
println("control = ", repr(ctrl), " -> string = ", repr(string(ctrl)), " -> equal = ", ctrl == ctrl_rt)

if s12 == "0 -1.2.0" && (v"1.2.5" in r12) && !(v"1.2.5" in r12_rt) &&
   s1 == "0 -1.0.0" && (v"1.3.0" in r1) && !(v"1.3.0" in r1_rt) &&
   ctrl == ctrl_rt
    println("REPRODUCED pkg-versionrange-wildcard-lower-print-roundtrip")
end
