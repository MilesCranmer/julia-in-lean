# Reproducer for printf-string-annotatedstring-reinterpret-crash
# Printf.fmt(::Spec{<:Strings}) calls writechar(buf, pos, c) on each character c of
# str = string(arg). For AnnotatedString / SubString{AnnotatedString}, string(arg) returns
# arg unchanged, so c is an AnnotatedChar (non-isbits) and reinterpret(UInt32, c) throws ArgumentError.

using Printf
using Base: AnnotatedString, AnnotatedChar
using StyledStrings: @styled_str

function show_call(label, f)
    try
        r = f()
        println(label, " => ", repr(r))
        return (:ok, r)
    catch e
        println(label, " => ", typeof(e), ": ", sprint(showerror, e))
        return (:err, e)
    end
end

bad = true
for (label, f) in (
    ("@sprintf(\"%s\", AnnotatedString(\"hello\"))", () -> @sprintf("%s", AnnotatedString("hello"))),
    ("@sprintf(\"%s\", styled\"{red:hello}\")", () -> @sprintf("%s", styled"{red:hello}")),
    ("@sprintf(\"%s\", SubString(AnnotatedString(\"hello\"), 2, 4))", () -> @sprintf("%s", SubString(AnnotatedString("hello"), 2, 4))),
    ("@sprintf(\"%.3s\", AnnotatedString(\"hello\"))", () -> @sprintf("%.3s", AnnotatedString("hello"))),
    ("@sprintf(\"%10s\", AnnotatedString(\"hello\"))", () -> @sprintf("%10s", AnnotatedString("hello"))),
)
    k, e = show_call(label, f)
    global bad &= (k === :err && e isa ArgumentError && occursin("reinterpret", sprint(showerror, e)))
end

# Control: %c on AnnotatedChar works because fmt(::Spec{<:Chars}) converts via Char(first(arg))
k_c, r_c = show_call("@sprintf(\"%c\", AnnotatedChar('a', [(:face, :red)]))",
                     () -> @sprintf("%c", AnnotatedChar('a', [(:face, :red)])))
bad &= (k_c === :ok && r_c == "a")

bad && println("REPRODUCED printf-string-annotatedstring-reinterpret-crash")
