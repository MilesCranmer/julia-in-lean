struct UTF32String <: AbstractString
    chars::Vector{Char}
end

Base.ncodeunits(s::UTF32String) = length(s.chars)
Base.codeunit(::UTF32String) = UInt32
Base.codeunit(s::UTF32String, i::Integer) = UInt32(s.chars[i])
Base.isvalid(s::UTF32String, i::Integer) = 1 <= i <= length(s.chars)
Base.getindex(s::UTF32String, i::Integer) = s.chars[i]
Base.iterate(s::UTF32String, i::Integer=1) =
    i > length(s.chars) ? nothing : (s.chars[i], i + 1)

wide = UTF32String(['é', 'x', 'z'])
needle = "éx"
forward = findnext(needle, wide, 1)
println("UTF-8 needle in UTF-32 haystack => ", forward)
@assert forward == 1:3

reverse = findnext(UTF32String(['é', 'x']), "éxz", 1)
println("UTF-32 needle in UTF-8 haystack => ", reverse)
@assert reverse == 1:2
try
    "éxz"[reverse]
    error("invalid UTF-8 boundary unexpectedly sliced")
catch err
    err isa StringIndexError || rethrow()
    println("slice error => ", typeof(err))
end
println("REPRODUCED strings-search-mixed-encoding-stop-index")
