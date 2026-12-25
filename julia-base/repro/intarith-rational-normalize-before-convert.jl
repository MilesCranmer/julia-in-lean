# Rational{T}(num, den) converts the reduced numerator to T before moving the
# denominator sign onto it, so a numerator of -typemin(T) throws even though
# the normalized value num//den fits T.
r = try
    Rational{Int8}(Int16(128), Int16(-1))
catch e
    e
end
println("Rational{Int8}(Int16(128), Int16(-1)) = ", repr(r), "  (expected -128//1)")
println("-128//1 fits Int8: ", Int16(-128) >= typemin(Int8))
if r isa InexactError
    println("REPRODUCED intarith-rational-normalize-before-convert")
end
