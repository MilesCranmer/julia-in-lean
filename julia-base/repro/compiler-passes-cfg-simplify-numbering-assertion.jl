# An assertion of cfg_simplify! fails while the compiler works on valid code. The loop that numbers
# the blocks (Compiler/src/ssair/passes.jl:2529-2577) goes from a block to the one it falls through to,
# and does not check that this block has no number yet. The compiler prints an internal error. The call
# runs in a child process to read that text. Its result is still right.
id = "compiler-passes-cfg-simplify-numbering-assertion"
code = """
@noinline ask(x) = Base.inferencebarrier(x)::Bool
@noinline obs(x) = (push!(LOG, x); nothing)
const LOG = Any[]
Base.@constprop :aggressive @inline function f(a, b, c, n)
    ask(a) && @goto five
    @goto six
    @label four
    obs(4)
    @label five
    obs(5)
    ask(c) && @goto four
    ask(b) && return n + 1
    @label six
    obs(6)
    @goto four
end
g(a, b, c) = f(a, b, c, 3)
println(g(false, true, false))
"""
err = IOBuffer()
out = IOBuffer()
run(pipeline(ignorestatus(`$(Base.julia_cmd()) --startup-file=no -e $code`); stdout=out, stderr=err))
text = String(take!(err))
println("result: ", strip(String(take!(out))))
# 1.13 fails to print the assertion, so this looks for the variable in it
wanted = r"^(Internal error|AssertionError|MethodError).*"m
foreach(m -> println(m.match), eachmatch(wanted, text))
bad = occursin("Internal error", text) && occursin("bb_rename_succ", text) && occursin("cfg_simplify!", text)
println(bad ? "REPRODUCED $id" : "NOT REPRODUCED $id")
