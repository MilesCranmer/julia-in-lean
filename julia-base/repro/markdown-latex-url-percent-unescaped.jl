using Markdown

source = "[space](https://example.com/a%20b)"
control_source = "[space](https://example.com/ab)"
rendered = Markdown.latex(Markdown.parse(source))
control = Markdown.latex(Markdown.parse(control_source))

println("source = ", repr(source))
println("rendered = ", repr(rendered))
println("control = ", repr(control))
if rendered == "\\href{https://example.com/a%20b}{space}\n\n" &&
        control == "\\href{https://example.com/ab}{space}\n\n"
    println("REPRODUCED markdown-latex-url-percent-unescaped")
end
