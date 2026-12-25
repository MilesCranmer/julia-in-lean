using Markdown

source = "| a\\\\|b | c |\n| --- | --- | --- |\n| d | e | f |\n"
control_source = "| a\\|b | c |\n| --- | --- |\n| d | e |\n"
parsed = Markdown.parse(source)
control = Markdown.parse(control_source)
rendered = Markdown.html(parsed)
control_rendered = Markdown.html(control)

println("source = ", repr(source))
println("first element = ", nameof(typeof(only(parsed.content))))
println("html = ", repr(rendered))
println("one-backslash control element = ", nameof(typeof(only(control.content))))
println("one-backslash control html = ", repr(control_rendered))
if !(only(parsed.content) isa Markdown.Table) && only(control.content) isa Markdown.Table
    println("REPRODUCED markdown-table-even-backslash-pipe")
end
