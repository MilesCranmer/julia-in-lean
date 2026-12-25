if VERSION < v"1.14.0-DEV"
    harness = joinpath(@__DIR__, "windows-path-harness-1.13.2.jl")
    module_name = "WindowsPathHarness113"
else
    harness = joinpath(@__DIR__, "windows-path-harness.jl")
    module_name = "WindowsPathHarness"
end

source = read(harness, String)
source = replace(source, "cwd = pwd()" => "cwd = raw\"C:\\a\""; count=1)
include_string(Main, source, harness)
WPH = getfield(Main, Symbol(module_name))

if VERSION < v"1.14.0-DEV"
    @eval WPH function relpath(path::String, startpath::String = ".")
        isempty(path) && throw(ArgumentError("`path` must be non-empty"))
        isempty(startpath) && throw(ArgumentError("`startpath` must be non-empty"))
        path == startpath && return "."
        path_drive, path_without_drive = splitdrive(path)
        startpath_drive, startpath_without_drive = splitdrive(startpath)
        isempty(startpath_drive) && (startpath_drive = path_drive)
        uppercase(path_drive) == uppercase(startpath_drive) || return abspath(path)
        path_arr = split(abspath(path_drive * path_without_drive), path_separator_re)
        start_arr = split(abspath(path_drive * startpath_without_drive), path_separator_re)
        i = 0
        while i < min(length(path_arr), length(start_arr))
            i += 1
            if path_arr[i] != start_arr[i]
                i -= 1
                break
            end
        end
        pathpart = join(path_arr[i+1:something(findlast(x -> !isempty(x), path_arr), 0)], path_separator)
        prefix_num = something(findlast(x -> !isempty(x), start_arr), 0) - i - 1
        if prefix_num >= 0
            prefix = ".." * path_separator
            relative = isempty(pathpart) ? prefix^prefix_num * ".." :
                prefix^prefix_num * ".." * path_separator * pathpart
        else
            relative = pathpart
        end
        isempty(relative) ? "." : relative
    end
end

relative = WPH.relpath("..", "/")
absolute_start = WPH.abspath("/")
joined = WPH.joinpath(absolute_start, relative)
resolved = WPH.abspath(joined)
expected = WPH.abspath("..")

println("relpath(\"..\", \"/\") = ", repr(relative))
println("abspath(\"/\") = ", repr(absolute_start))
println("joinpath(start, relative) = ", repr(joined))
println("resolved = ", repr(resolved))
println("expected = ", repr(expected))

if relative == "C:" && resolved != expected && expected == "C:\\"
    println("REPRODUCED paths-relpath-drive-root-subdir")
end
