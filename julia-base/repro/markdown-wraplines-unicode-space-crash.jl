using Markdown

s = Base.AnnotatedString("a\u00a0" * "x"^10 * "α y")
e_wrap = try
    Markdown.wraplines(s, 8)
    nothing
catch e
    e
end
println("Markdown.wraplines(AnnotatedString(\"a\\u00a0\" * \"x\"^10 * \"α y\"), 8) => ",
        typeof(e_wrap), ": ", first(split(sprint(showerror, e_wrap), '\n')))

md = Markdown.parse("a\u00a0" * "x"^80 * "α y")
e_term = try
    repr("text/plain", md)
    nothing
catch e
    e
end
println("repr(\"text/plain\", Markdown.parse(\"a\\u00a0\" * \"x\"^80 * \"α y\")) => ",
        e_term === nothing ? "OK (1.13 terminline replaced NBSP before wraplines)" :
        string(typeof(e_term), ": ", first(split(sprint(showerror, e_term), '\n'))))

if e_wrap isa StringIndexError
    println("REPRODUCED markdown-wraplines-unicode-space-crash")
end
