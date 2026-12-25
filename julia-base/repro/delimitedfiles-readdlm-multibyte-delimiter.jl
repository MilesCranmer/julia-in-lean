# Reproducer for delimitedfiles-readdlm-multibyte-delimiter
# DelimitedFiles.dlm_parse hardcodes `idx - 2` for the end byte of a cell before
# a delimiter, comment character, or eol, assuming a 1-byte ASCII character.
# For any multi-byte UTF-8 delimiter (explicit non-ASCII Char or default Unicode
# whitespace like U+00A0 NBSP), the delimiter bytes are included in the cell.

using DelimitedFiles

r_sec = readdlm(IOBuffer("1§2\n3§4\n"), '§')
println("readdlm(\"1§2\\n3§4\\n\", '§') = ", repr(r_sec))

r_sec_str = readdlm(IOBuffer("a§b\nc§d\n"), '§', String)
println("readdlm(\"a§b\\nc§d\\n\", '§', String) = ", repr(r_sec_str))

r_quoted = readdlm(IOBuffer("\"a\"§\"b\"\n"), '§', String)
println("readdlm(\"\\\"a\\\"§\\\"b\\\"\\n\", '§', String) = ", repr(r_quoted))

r_empty = readdlm(IOBuffer("§b\n"), '§', String)
println("readdlm(\"§b\\n\", '§', String) = ", repr(r_empty))

r_nbsp = readdlm(IOBuffer("a\u00a0b\nc\u00a0d\n"), String)
println("readdlm(\"a\\u00a0b\\nc\\u00a0d\\n\", String) = ", repr(r_nbsp))

written = sprint(io -> writedlm(io, ["a" "b"], '§'))
rt = readdlm(IOBuffer(written), '§', String)
println("writedlm([\"a\" \"b\"], '§') => ", repr(written), " => readdlm => ", repr(rt))

r_comment = readdlm(IOBuffer("a,b§comment\n"), ',', String; comments=true, comment_char='§')
println("readdlm(\"a,b§comment\\n\", ',', String; comments=true, comment_char='§') = ", repr(r_comment))

r_eol = readdlm(IOBuffer("a,b\u2028c,d\u2028"), ',', String, '\u2028')
println("readdlm(\"a,b\\u2028c,d\\u2028\", ',', String, '\\u2028') = ", repr(r_eol))

if r_sec == Any["1§" 2; "3§" 4] &&
   r_sec_str == ["a§" "b"; "c§" "d"] &&
   r_quoted == ["a\"" "b"] &&
   r_empty == ["§" "b"] &&
   r_nbsp == ["a\u00a0" "b"; "c\u00a0" "d"] &&
   rt != ["a" "b"] &&
   r_comment == ["a" "b§"] &&
   r_eol == ["a" "b\u2028"; "c" "d\u2028"]
    println("REPRODUCED delimitedfiles-readdlm-multibyte-delimiter")
end
