using Base: AnnotatedString, AnnotatedIOBuffer

s = AnnotatedString("a", [(1:1, :k, missing)])

err1 = try
    io = AnnotatedIOBuffer()
    write(io, s)
    write(io, s)
    nothing
catch e
    e
end
println("AnnotatedIOBuffer adjacent writes with missing value => ", typeof(err1), ": ", err1)

err2 = try
    replace(AnnotatedString("aa"), "a" => AnnotatedString("b", [(1:1, :k, missing)]))
    nothing
catch e
    e
end
println("replace(::AnnotatedString) with missing value => ", typeof(err2), ": ", err2)

if err1 isa TypeError && err1.expected === Bool && err1.got === missing &&
   err2 isa TypeError && err2.expected === Bool && err2.got === missing
    println("REPRODUCED annotatediobuffer-insert-annotations-missing-crash")
end
