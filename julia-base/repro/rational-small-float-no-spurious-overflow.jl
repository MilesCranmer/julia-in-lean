# Float16 conversion through Float32 double-rounds the supplied witness.
# Checks the witness used by the Lean refutation.
function main()
    id = "rational-small-float-no-spurious-overflow"
    println("Julia ",VERSION)
    matched = try
        q = Int32(16801791)//Int32(16777216)
        a = Float16(q)
        b = setprecision(BigFloat,256) do
            Float16(BigFloat(numerator(q))/BigFloat(denominator(q)))
        end
        println("actual bits=",reinterpret(UInt16,a),", exact-round bits=",reinterpret(UInt16,b))
        reinterpret(UInt16,a) == 15362 && reinterpret(UInt16,b) == 15361
    catch e
        println(typeof(e), ": ", sprint(showerror,e))
        false
    end
    println(matched ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
end
main()
