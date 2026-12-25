using SHA

# 1. Stateful SHAKE_128_CTX / SHAKE_256_CTX digest!(ctx) falls through to digest!(::SHA3_CTX),
#    padding with 0x06/0x86 (SHA-3) instead of 0x1f/0x9f (FIPS 202 SHAKE).
ctx128 = SHAKE_128_CTX()
update!(ctx128, b"abc")
d128_stateful = digest!(ctx128)
d128_func = shake128(b"abc", UInt(16))

ctx256 = SHAKE_256_CTX()
update!(ctx256, b"abc")
d256_stateful = digest!(ctx256)
d256_func = shake256(b"abc", UInt(32))

println("SHAKE_128 digest!(ctx) = ", bytes2hex(d128_stateful))
println("shake128(b\"abc\", 16)  = ", bytes2hex(d128_func))
println("SHAKE_256 digest!(ctx) = ", bytes2hex(d256_stateful))
println("shake256(b\"abc\", 32)  = ", bytes2hex(d256_func))

# 2. 3-arg digest!(ctx::SHAKE, d, p) forgets `ctx.used = true` when d <= blocklen(T).
ctx3 = SHAKE_128_CTX()
update!(ctx3, b"abc")
buf1 = Vector{UInt8}(undef, 16)
buf2 = Vector{UInt8}(undef, 16)
GC.@preserve buf1 digest!(ctx3, UInt(16), pointer(buf1))
used_after = ctx3.used
GC.@preserve buf2 digest!(ctx3, UInt(16), pointer(buf2))
update_succeeded = try
    update!(ctx3, b"more")
    true
catch
    false
end
println("after digest!(ctx3, 16, p): used=", used_after,
        " 1st==2nd? ", buf1 == buf2,
        " update! after digest! succeeded? ", update_succeeded)

if d128_stateful != d128_func && d256_stateful != d256_func &&
   bytes2hex(d128_func) == "5881092dd818bf5cf8a3ddb793fbcba7" &&
   !used_after && buf1 != buf2 && update_succeeded
    println("REPRODUCED sha-shake-digest-wrong-domain-padding")
end
