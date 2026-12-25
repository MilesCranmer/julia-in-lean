# Base-only confirmation of the full keyword cross-mode sandwich refutation.
# This shares the overflow fallback mechanism of the supplied RoundDigitsNonzero
# candidate; it is reported as an additional relation, not a novelty claim.
println("Julia ", VERSION, " commit=", Base.GIT_VERSION_INFO.commit)
id = "roundints-round-keyword-sandwich"
x = floatmax(Float16)
lo = floor(x; sigdigits=1, base=2)
y = round(x, RoundNearest; sigdigits=1, base=2)
hi = ceil(x; sigdigits=1, base=2)
println("x=", x, " floor=", lo, " nearest=", y, " ceil=", hi)
matches = reinterpret(UInt16,x) == 0x7bff && isequal(lo,Float16(32768)) &&
          isequal(y,Float16(0)) && isequal(hi,Float16(Inf)) && !(lo <= y <= hi)
println(matches ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
for mode in (RoundNearest, RoundNearestTiesAway, RoundNearestTiesUp, RoundFromZero)
    println(mode, " => ", round(x,mode;sigdigits=1,base=2))
end
