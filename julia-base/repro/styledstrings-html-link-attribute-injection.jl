using StyledStrings

link = "https://example.com/\" onclick=\"alert(1)&x=2"
styled = AnnotatedString("click", [(1:5, :link, link)])
html = sprint(show, MIME"text/html"(), styled)

println("link = ", repr(link))
println("html = ", repr(html))
println("injected onclick attribute = ", occursin(" onclick=\"alert(1)", html))

if occursin("<a href=\"https://example.com/\" onclick=\"alert(1)&x=2\">", html)
    println("REPRODUCED styledstrings-html-link-attribute-injection")
end
