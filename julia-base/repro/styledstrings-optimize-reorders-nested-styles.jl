using StyledStrings

s1 = styled"{blue:{red:b}}"
s2 = styled"{red:a}{blue:{red:b}}"

a1 = [(a.label, a.value) for a in Base.annotations(s1, 1)]
a2 = [(a.label, a.value) for a in Base.annotations(s2, 2)]
f1 = StyledStrings.getface(s1[1]).foreground
f2 = StyledStrings.getface(s2[2]).foreground
ansi1 = sprint(io -> print(IOContext(io, :color => true), s1))
ansi2 = sprint(io -> print(IOContext(io, :color => true), s2))

println("styled\"{blue:{red:b}}\" annotations on 'b': ", a1, " fg=", f1, " ansi=", repr(ansi1))
println("styled\"{red:a}{blue:{red:b}}\" annotations on 'b': ", a2, " fg=", f2, " ansi=", repr(ansi2))

s3 = styled"{k=1:a}{k=2:{k=1:b}}"
a3 = [(a.label, a.value) for a in Base.annotations(s3, 2)]
println("styled\"{k=1:a}{k=2:{k=1:b}}\" annotations on 'b': ", a3)

if a1 == [(:face, :blue), (:face, :red)] &&
   a2 == [(:face, :red), (:face, :blue)] &&
   f1 == StyledStrings.SimpleColor(:red) &&
   f2 == StyledStrings.SimpleColor(:blue) &&
   a3 == [(:k, "1"), (:k, "2")]
    println("REPRODUCED styledstrings-optimize-reorders-nested-styles")
end
