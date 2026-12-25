# Reproducer for delimitedfiles-readdlm-trailing-space-eof
# With the default whitespace delimiter (ign_adj_dlm = true), DelimitedFiles.readdlm
# treats trailing whitespace at EOF without a final newline as starting a phantom
# empty column, widening the matrix and degrading Matrix{Float64} to Matrix{Any}
# (or throwing an error when a numeric element type T is specified).

using DelimitedFiles

m_nl  = readdlm(IOBuffer("1 2\n3 4 \n"))
m_eof = readdlm(IOBuffer("1 2\n3 4 "))
println("readdlm(\"1 2\\n3 4 \\n\") = ", repr(m_nl), " :: ", typeof(m_nl), " size=", size(m_nl))
println("readdlm(\"1 2\\n3 4 \")   = ", repr(m_eof), " :: ", typeof(m_eof), " size=", size(m_eof))

s_nl  = readdlm(IOBuffer("1 2 \n"))
s_eof = readdlm(IOBuffer("1 2 "))
println("readdlm(\"1 2 \\n\") = ", repr(s_nl), " :: ", typeof(s_nl), " size=", size(s_nl))
println("readdlm(\"1 2 \")   = ", repr(s_eof), " :: ", typeof(s_eof), " size=", size(s_eof))

typed_ok = readdlm(IOBuffer("1 2 \n"), Float64)
typed_err = try
    readdlm(IOBuffer("1 2 "), Float64)
catch e
    e
end
println("readdlm(\"1 2 \\n\", Float64) = ", repr(typed_ok))
println("readdlm(\"1 2 \", Float64)   => ", typeof(typed_err), ": ", sprint(showerror, typed_err))

if size(m_nl) == (2, 2) && m_nl isa Matrix{Float64} &&
   size(m_eof) == (2, 3) && m_eof == Any[1 2 ""; 3 4 ""] &&
   size(s_nl) == (1, 2) && size(s_eof) == (1, 3) &&
   typed_err isa ErrorException
    println("REPRODUCED delimitedfiles-readdlm-trailing-space-eof")
end
