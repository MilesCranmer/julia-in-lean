# Default round on unsigned rational infinity raises OverflowError.
# Checks the witness used by the Lean refutation.
function main()
    id = "rational-default-rounding-selected"
    println("Julia ",VERSION)
    matched = try
        try
            println("result=",round(UInt8(1)//UInt8(0)))
            false
        catch e
            println(typeof(e), ": ", sprint(showerror,e))
            e isa OverflowError
        end
    catch e
        println(typeof(e), ": ", sprint(showerror,e))
        false
    end
    println(matched ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
end
main()
