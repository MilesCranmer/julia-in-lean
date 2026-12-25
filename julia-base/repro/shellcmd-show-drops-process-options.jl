configured = Cmd(`echo`; ignorestatus=true, detach=true)
shown = repr(configured)
restored = eval(Meta.parse(shown))

configured_detach = configured.flags & Base.UV_PROCESS_DETACHED != 0
restored_detach = restored.flags & Base.UV_PROCESS_DETACHED != 0

println("configured repr = ", repr(shown))
println("ignorestatus: configured=", configured.ignorestatus,
        ", restored=", restored.ignorestatus)
println("detach: configured=", configured_detach, ", restored=", restored_detach)

if configured.ignorestatus && configured_detach &&
        !restored.ignorestatus && !restored_detach
    println("REPRODUCED shellcmd-show-drops-process-options")
end
