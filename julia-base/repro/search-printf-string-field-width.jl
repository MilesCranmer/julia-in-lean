using Printf
const P = if isempty(ARGS)
    Printf
else
    scope = Module(:PrintfCheck)
    Base.include(scope, abspath(only(ARGS)))
    Base.invokelatest(getfield, scope, :Printf)
end
println("Printf source: ", isempty(ARGS) ? "runtime stdlib" : "supplied source")
id = "search-printf-string-field-width"
actual = P.format(P.Format("%*.*s"), 3, 1, "界")
macro_actual = @sprintf("%*.*s", 3, 1, "界")
expected = "   "
println("Julia ", VERSION, "; actual=", repr(actual), "; macro=", repr(macro_actual), "; expected=", repr(expected))
println(actual == "  " && macro_actual == actual && textwidth(actual) < 3 ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
