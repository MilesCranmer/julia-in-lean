using Markdown

println("JULIA ", VERSION, " COMMIT ", Base.GIT_VERSION_INFO.commit)

let
    f_block = Markdown.Footnote("<b>1</b>", [Markdown.Paragraph(["body"])])
    h_block = Markdown.html(f_block)

    f_inline = Markdown.MD(Markdown.Paragraph([Markdown.Footnote("<b>1</b>", nothing)]))
    h_inline = Markdown.html(f_inline)

    println("block Footnote html  => ", repr(h_block))
    println("inline Footnote html => ", repr(h_inline))

    # Attribute `id`/`href` IS escaped (`&lt;b&gt;1&lt;/b&gt;`), while visible text emits raw `<b>1</b>`
    if occursin("id=\"footnote-&lt;b&gt;1&lt;/b&gt;\"", h_block) &&
       occursin("<p class=\"footnote-title\"><b>1</b></p>", h_block) &&
       occursin("href=\"#footnote-&lt;b&gt;1&lt;/b&gt;\"", h_inline) &&
       occursin(">[<b>1</b>]</a>", h_inline)
        println("REPRODUCED markdown-html-footnote-id-unescaped")
    end
end
