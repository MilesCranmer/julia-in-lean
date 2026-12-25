# Reproducer for annotatedstring-replace-function-drops-annotations
# replace(str::AnnotatedString, pat => f) drops all annotations on any
# AnnotatedString returned by the replacement function f, whereas replacing
# with the exact same AnnotatedString directly preserves them.

using Base: AnnotatedString, AnnotatedIOBuffer, annotations

s = AnnotatedString("hello world", [(1:5, :face, :bold)])
repl = AnnotatedString("HI", [(1:2, :face, :red)])

r_const = replace(s, "hello" => repl)
r_fn    = replace(s, "hello" => _ -> repl)

println("constant replacement: ", repr(r_const), " annots=", annotations(r_const))
println("function replacement: ", repr(r_fn),    " annots=", annotations(r_fn))

# Same bug with regex pattern and with AnnotatedIOBuffer output form
r_re_const = replace(s, r"hello" => repl)
r_re_fn    = replace(s, r"hello" => _ -> repl)
println("regex constant:       ", repr(r_re_const), " annots=", annotations(r_re_const))
println("regex function:       ", repr(r_re_fn),    " annots=", annotations(r_re_fn))

aio = AnnotatedIOBuffer()
replace(aio, s, "hello" => _ -> repl)
r_aio = read(seekstart(aio), AnnotatedString)
println("AnnotatedIOBuffer fn: ", repr(r_aio), " annots=", annotations(r_aio))

if String(r_const) == "HI world" && annotations(r_const) == [(region=1:2, label=:face, value=:red)] &&
   String(r_fn) == "HI world" && isempty(annotations(r_fn)) &&
   annotations(r_re_const) == [(region=1:2, label=:face, value=:red)] && isempty(annotations(r_re_fn)) &&
   isempty(annotations(r_aio))
    println("REPRODUCED annotatedstring-replace-function-drops-annotations")
end
