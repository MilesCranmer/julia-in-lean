s = repeat("\"", 82)
buf = IOBuffer()
show(IOContext(buf, :color => false), MIME"text/plain"(), s; limit=20)
shown = String(take!(buf))
width = textwidth(shown)
println(repr(shown), " textwidth=", width)
fragment = repr("\"")
shown == fragment * " ⋯ 80 bytes ⋯ " * fragment && width > 20 &&
    println("REPRODUCED showcov-strings-limited")
