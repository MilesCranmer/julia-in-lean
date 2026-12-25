println("JULIA ", VERSION, " COMMIT ", Base.GIT_VERSION_INFO.commit)

let
    as_sub = Base.AnnotatedString(SubString("abcdef", 5, 6), [(1:2, :a, 1)])
    as_str = Base.AnnotatedString("ef", [(1:2, :a, 1)])

    err_match = nothing
    try
        match(r"e", as_sub)
    catch e
        err_match = e
    end

    err_prefix = nothing
    try
        chopprefix(as_sub, r"e")
    catch e
        err_prefix = e
    end

    err_suffix = nothing
    try
        chopsuffix(as_sub, r"f")
    catch e
        err_suffix = e
    end

    ctrl = match(r"e", as_str)

    println("match(r\"e\", AnnotatedString(SubString))      => ", typeof(err_match), " f=", err_match.f, " args=", typeof.(err_match.args))
    println("chopprefix(AnnotatedString(SubString), r\"e\") => ", typeof(err_prefix))
    println("chopsuffix(AnnotatedString(SubString), r\"f\") => ", typeof(err_suffix))
    println("control match(r\"e\", AnnotatedString(String)) => ", typeof(ctrl), " offset=", ctrl.offset, " ncodeunits=", ncodeunits(ctrl.match))

    if err_match isa MethodError && err_match.f === Base._annotatedmatch &&
       err_prefix isa MethodError && err_suffix isa MethodError &&
       ctrl isa RegexMatch && ctrl.offset == 1 && ncodeunits(ctrl.match) == 1
        println("REPRODUCED regex-match-annotated-substring-methoderror")
    end
end
