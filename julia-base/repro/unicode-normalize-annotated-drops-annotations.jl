using Unicode
using Base: AnnotatedString, annotations

source = AnnotatedString("e\u0301", [(1:3, :style, :bold)])
expected = AnnotatedString("é", [(1:2, :style, :bold)])

by_form = Unicode.normalize(source, :NFC)
by_keyword = Unicode.normalize(source; compose=true)
control = uppercase(source)

println("source type       = ", typeof(source), " value = ", repr(source), " annotations = ", collect(annotations(source)))
println("NFC type          = ", typeof(by_form), " value = ", repr(by_form))
println("compose type      = ", typeof(by_keyword), " value = ", repr(by_keyword))
println("expected type     = ", typeof(expected), " value = ", repr(expected), " annotations = ", collect(annotations(expected)))
println("uppercase control = ", typeof(control), " annotations = ", collect(annotations(control)))

if by_form == "é" && by_keyword == "é" && !isequal(by_form, expected) && control isa AnnotatedString
    println("REPRODUCED unicode-normalize-annotated-drops-annotations")
end
