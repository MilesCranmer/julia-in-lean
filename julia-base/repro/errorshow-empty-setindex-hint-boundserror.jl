function reproduce()
    ex = MethodError(setindex!, ())
    direct_error = try
        Base.nonsetable_type_hint_handler(IOBuffer(), ex, Any[], Any[])
        nothing
    catch err
        err
    end
    println("direct handler: ", direct_error isa Exception ? "threw $(typeof(direct_error))" : "returned normally")

    io = IOBuffer()
    showerror_error = try
        showerror(io, ex)
        nothing
    catch err
        err
    end
    println("public showerror: ", showerror_error isa Exception ? "threw $(typeof(showerror_error))" : "returned normally")
    println("rendered MethodError: ", repr(String(take!(io))))

    if direct_error isa BoundsError && showerror_error === nothing
        println("REPRODUCED errorshow-empty-setindex-hint-boundserror")
    end
end

reproduce()
