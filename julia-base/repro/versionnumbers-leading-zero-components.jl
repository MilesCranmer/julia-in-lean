cases = ("01.2.3", "1.02.3", "1.2.03", "1.2.3-01")
for text in cases
    println(text, " => ", repr(tryparse(VersionNumber, text)))
end
all(text -> tryparse(VersionNumber, text) !== nothing, cases) || error("a leading zero was rejected")
println("REPRODUCED versionnumbers-leading-zero-components")
