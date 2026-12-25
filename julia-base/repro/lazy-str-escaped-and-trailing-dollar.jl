println("JULIA ", VERSION, " COMMIT ", Base.GIT_VERSION_INFO.commit)

x = 42

# 1. Escaped dollar `\$` is not recognized: leaves `\` and interpolates `x`
s_esc = String(lazy"a\$x")
s_reg = "a\$x"

# 2. Trailing / lone `$` silently interpolates `nothing` instead of throwing a syntax error
s_trail = String(lazy"cost$")
s_lone = String(lazy"$")

println("lazy\"a\\\$x\"   => ", repr(s_esc), " (regular string: ", repr(s_reg), ")")
println("lazy\"cost\$\"  => ", repr(s_trail))
println("lazy\"\$\"      => ", repr(s_lone))

if s_esc == "a\\42" && s_reg == "a\$x" && s_trail == "costnothing" && s_lone == "nothing"
    println("REPRODUCED lazy-str-escaped-and-trailing-dollar")
end
