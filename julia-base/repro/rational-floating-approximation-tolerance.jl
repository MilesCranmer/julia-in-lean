# Pinned model returns 127//1 for rationalize(Int8,128.0;tol=0).
# Checks the witness used by the Lean refutation.
function main()
    id = "rational-floating-approximation-tolerance"
    println("Julia ",VERSION)
    matched = try
        x = 128.0
        r = rationalize(Int8,x;tol=0.0)
        println("result=",r,", error=",abs(Rational{BigInt}(x)-Rational{BigInt}(r)))
        r == Int8(127)//Int8(1) && Rational{BigInt}(r) != Rational{BigInt}(x)
    catch e
        println(typeof(e), ": ", sprint(showerror,e))
        false
    end
    println(matched ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
end
main()
