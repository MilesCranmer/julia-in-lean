using Markdown

source = "text[^note]\n\n[^note]: explanation\n"
control_source = "text[^1]\n\n[^1]: explanation\n"
rendered = Markdown.latex(Markdown.parse(source))
control = Markdown.latex(Markdown.parse(control_source))

println("source = ", repr(source))
println("rendered = ", repr(rendered))
println("numeric control = ", repr(control))
if occursin("\\footnotemark[note]", rendered) && occursin("\\footnotetext[note]", rendered) &&
        occursin("\\footnotemark[1]", control)
    println("REPRODUCED markdown-latex-nonnumeric-footnote")
end
