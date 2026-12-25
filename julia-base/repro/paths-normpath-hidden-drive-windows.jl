if VERSION < v"1.14.0-DEV"
    include(joinpath(@__DIR__, "windows-path-harness-1.13.2.jl"))
    const WPH = WindowsPathHarness113
else
    include(joinpath(@__DIR__, "windows-path-harness.jl"))
    const WPH = WindowsPathHarness
end

path = "./C:"
normalized = WPH.normpath(path)
renormalized = WPH.normpath(normalized)
path_drive = WPH.splitdrive(path)[1]
normalized_drive = WPH.splitdrive(normalized)[1]
path_isdir = WPH.isdirpath(path)
normalized_isdir = WPH.isdirpath(normalized)

canonical_path = "./C:/x"
canonical_normalized = WPH.normpath(canonical_path)
canonical_was_absolute = WPH.isabspath(canonical_path)
canonical_is_absolute = WPH.isabspath(canonical_normalized)

println("normpath(\"./C:\") = ", repr(normalized))
println("normpath(normpath(\"./C:\")) = ", repr(renormalized))
println("drives before/after = ", repr((path_drive, normalized_drive)))
println("isdirpath before/after = ", repr((path_isdir, normalized_isdir)))
println("normpath(\"./C:/x\") = ", repr(canonical_normalized))
println("isabspath before/after = ", repr((canonical_was_absolute, canonical_is_absolute)))

if normalized == "C:" && renormalized == "C:." &&
   path_drive == "" && normalized_drive == "C:" &&
   !path_isdir && normalized_isdir &&
   !canonical_was_absolute && canonical_normalized == "C:\\x" && canonical_is_absolute
    println("REPRODUCED paths-normpath-hidden-drive-windows")
end
