using REPL

println("JULIA ", VERSION, " COMMIT ", Base.GIT_VERSION_INFO.commit)

# 1. All candidates exceed edit distance 3, yet levsort returns a distance-9 match
cands1 = [REPL.AccessibleBinding(:a), REPL.AccessibleBinding(:b)]
res1 = REPL.levsort("zzzzzzzzz", cands1)
d1 = [REPL.levenshtein("zzzzzzzzz", c.name) for c in res1]
println("levsort(\"zzzzzzzzz\", [:a, :b]) => ", [c.name for c in res1], " distances=", d1)

# 2. One exact match + one distance-9 candidate: levsort includes the distance-9 candidate too
cands2 = [REPL.AccessibleBinding(:abc), REPL.AccessibleBinding(:zzzzzzzzz)]
res2 = REPL.levsort("abc", cands2)
d2 = [REPL.levenshtein("abc", c.name) for c in res2]
println("levsort(\"abc\", [:abc, :zzzzzzzzz]) => ", [c.name for c in res2], " distances=", d2)

# 3. User-visible impact in REPL help corrections (`?zzzzzzzzz`)
io = IOBuffer()
REPL.repl_corrections(io, "zzzzzzzzzzzz", Base)
corr = String(take!(io))
println("repl_corrections(\"zzzzzzzzzzzz\") => ", repr(corr))

if length(res1) == 1 && d1 == [9] &&
   length(res2) == 2 && d2 == [0, 9] &&
   occursin("Perhaps you meant ", corr)
    println("REPRODUCED repl-docview-levsort-off-by-one")
end
