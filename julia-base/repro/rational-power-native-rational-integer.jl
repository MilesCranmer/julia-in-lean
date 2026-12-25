# Existing registry property: rational-power-native-rational-integer.
# Variable exponent dispatch is essential; a literal exponent uses literal_pow.
# The first case is the smaller, supplied counterexample. The other cases are
# additional instances of the same property, not additional property findings.
id = "rational-power-native-rational-integer"
cases = (
    ("eager square", Int8(12)//Int8(1), Int8(0), :square_overflow),
    ("eager square at exponent one", Int8(12)//Int8(1), Int8(1), :square_overflow),
    ("eager inverse square at exponent minus one", Int8(12)//Int8(1), Int8(-1), :square_overflow),
    ("eager denominator square", Int8(1)//Int8(12), Int8(0), :square_overflow),
    ("unsigned eager square", UInt8(16)//UInt8(1), UInt8(0), :unsigned_square),
    ("unsigned exponent one", UInt8(16)//UInt8(1), UInt8(1), :unsigned_square),
    ("signed zero and minimum exponent", Int8(0)//Int8(1), typemin(Int8), :domain),
    ("unsigned zero and minimum exponent", UInt8(0)//UInt8(1), typemin(Int8), :unsigned_overflow),
)
println("Julia ", VERSION, " commit ", Base.GIT_VERSION_INFO.commit)
matched = true
for (label, x, n, expected) in cases
    observed = try
        x ^ n
    catch e
        e
    end
    println(label, ": ", repr(x), " exponent: ", repr(n))
    println("observed: ", observed isa Exception ? sprint(showerror, observed) : repr(observed))
    ok = if expected === :square_overflow
        observed isa OverflowError && observed.msg == "12 * 12 overflowed for type Int8"
    elseif expected === :unsigned_square
        observed isa OverflowError && observed.msg == "16 * 16 overflowed for type UInt8"
    elseif expected === :domain
        # The Lean model records the DomainError class, not its message.
        observed isa DomainError && observed.val == n
    else
        observed isa OverflowError && observed.msg == "cannot negate unsigned number"
    end
    global matched = matched && ok
end
println(matched ? "REPRODUCED " * id : "NOT_REPRODUCED " * id)
