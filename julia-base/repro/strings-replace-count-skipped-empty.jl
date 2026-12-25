# Reproducer for strings-replace-count-skipped-empty
# In Base._replace_finish / Base._replace_once (base/strings/util.jl:1053-1104),
# an empty match immediately following a non-empty match is skipped (no replacement
# is written), yet `n` is still incremented and checked against `count`, consuming
# a replacement slot without performing a replacement.

r1_all = replace("ab", "a" => "X", "" => "Y")
r1_c2  = replace("ab", "a" => "X", "" => "Y"; count=2)
println("replace(\"ab\", \"a\"=>\"X\", \"\"=>\"Y\")           = ", repr(r1_all))
println("replace(\"ab\", \"a\"=>\"X\", \"\"=>\"Y\"; count=2)  = ", repr(r1_c2))

r2_all = replace("abc", "a" => "X", "c" => "Z", "" => "Y")
r2_c2  = replace("abc", "a" => "X", "c" => "Z", "" => "Y"; count=2)
println("replace(\"abc\", \"a\"=>\"X\", \"c\"=>\"Z\", \"\"=>\"Y\")          = ", repr(r2_all))
println("replace(\"abc\", \"a\"=>\"X\", \"c\"=>\"Z\", \"\"=>\"Y\"; count=2) = ", repr(r2_c2))

r3_all = replace("aba", r"a*" => "X")
r3_c2  = replace("aba", r"a*" => "X"; count=2)
println("replace(\"aba\", r\"a*\"=>\"X\")          = ", repr(r3_all))
println("replace(\"aba\", r\"a*\"=>\"X\"; count=2) = ", repr(r3_c2))

# Control: count=3 completes all 2 replacements on "ab", "abc", and "aba"
r1_c3 = replace("ab", "a" => "X", "" => "Y"; count=3)
r2_c3 = replace("abc", "a" => "X", "c" => "Z", "" => "Y"; count=3)
r3_c3 = replace("aba", r"a*" => "X"; count=3)
println("replace(\"ab\", \"a\"=>\"X\", \"\"=>\"Y\"; count=3)  = ", repr(r1_c3))
println("replace(\"abc\", \"a\"=>\"X\", \"c\"=>\"Z\", \"\"=>\"Y\"; count=3) = ", repr(r2_c3))
println("replace(\"aba\", r\"a*\"=>\"X\"; count=3) = ", repr(r3_c3))

if r1_all == "XbY" && r1_c2 == "Xb" && r1_c3 == "XbY" &&
   r2_all == "XbZ" && r2_c2 == "Xbc" && r2_c3 == "XbZ" &&
   r3_all == "XbX" && r3_c2 == "Xba" && r3_c3 == "XbX"
    println("REPRODUCED strings-replace-count-skipped-empty")
end
