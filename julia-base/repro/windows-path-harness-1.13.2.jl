# Windows path harness for Julia commit 45b6d15e34bbd2003a31acce0b1847b63dad029c.
# Definitions below are copied verbatim from base/path.jl lines 30-57, 101,
# 136, 149-164, 183, 205, 258-274, 278-320, 346, 390-422, 430, and 448-460.
# The module wrapper is new. The copied definitions are the Windows branches,
# so they can be exercised on a non-Windows host without any other source edit.

module WindowsPathHarness113

const path_separator    = "\\"
const path_separator_re = r"[/\\]+"sa
const path_absolute_re  = r"^(?:[A-Za-z]+:)?[/\\]"sa
const path_directory_re = r"(?:^|[/\\])\.{0,2}$"sa
const path_dir_splitter = r"^(.*?)([/\\]+)([^/\\]*)$"sa
const path_ext_splitter = r"^((?:.*[/\\])?(?:\.|[^/\\\.])[^/\\]*?)(\.[^/\\\.]*|)$"sa

const splitdrive_re = let
    # Slash in either direction.
    S = raw"[\\/]"
    # Not a slash in either direction.
    N = raw"[^\\/]"
    # Drive letter, e.g. `C:`
    drive = "$(N):"
    # UNC path, e.g. `\\server\share`
    unc = "$(S)$(S)$(N)+$(S)$(N)+"
    # Long drive letter, e.g. `\\?\C:`
    long_drive = "$(S)$(S)\\?$(S)$(drive)"
    # Long UNC path, e.g. `\\?\UNC\server\share`
    long_unc = "$(S)$(S)\\?$(S)UNC$(S)$(N)+$(S)$(N)+"
    # Need to match the long patterns first so they get priority.
    Regex("^($long_unc|$long_drive|$unc|$drive|)(.*)\$", "sa")
end

function splitdrive(path::String)
    m = match(splitdrive_re, path)::AbstractMatch
    String(something(m.captures[1])), String(something(m.captures[2]))
end

isabspath(path::AbstractString) = occursin(path_absolute_re, path)

isdirpath(path::String) = occursin(path_directory_re, splitdrive(path)[2])

function splitdir(path::String)
    a, b = splitdrive(path)
    _splitdir_nodrive(a,b)
end

# Common splitdir functionality without splitdrive, needed for splitpath.
_splitdir_nodrive(path::String) = _splitdir_nodrive("", path)
function _splitdir_nodrive(a::String, b::String)
    m = match(path_dir_splitter,b)
    m === nothing && return (a,b)
    cs = m.captures
    getcapture(cs, i) = cs[i]::AbstractString
    c1, c2, c3 = getcapture(cs, 1), getcapture(cs, 2), getcapture(cs, 3)
    a = string(a, isempty(c1) ? c2[1] : c1)
    a, String(c3)
end

dirname(path::AbstractString) = splitdir(path)[1]

basename(path::AbstractString) = splitdir(path)[2]

function splitpath(p::String)
    drive, p = splitdrive(p)
    out = String[]
    isempty(p) && (pushfirst!(out,p))  # "" means the current directory.
    while !isempty(p)
        dir, base = _splitdir_nodrive(p)
        dir == p && (pushfirst!(out, dir); break)  # Reached root node.
        if !isempty(base)  # Skip trailing '/' in basename
            pushfirst!(out, base)
        end
        p = dir
    end
    if !isempty(drive)  # Tack the drive back on to the first element.
        out[1] = drive*out[1]  # Note that length(out) is always >= 1.
    end
    return out
end

function joinpath(paths::Union{Tuple, AbstractVector})::String
    assertstring(x) = x isa AbstractString || throw(ArgumentError("path component is not a string: $(repr(x))"))

    isempty(paths) && throw(ArgumentError("collection of path components must be non-empty"))
    assertstring(paths[1])
    result_drive, result_path = splitdrive(paths[1])

    p_path = ""
    for i in firstindex(paths)+1:lastindex(paths)
        assertstring(paths[i])
        p_drive, p_path = splitdrive(paths[i])

        if startswith(p_path, ('\\', '/'))
            # second path is absolute
            if !isempty(p_drive) || !isempty(result_drive)
                result_drive = p_drive
            end
            result_path = p_path
            continue
        elseif !isempty(p_drive) && p_drive != result_drive
            if lowercase(p_drive) != lowercase(result_drive)
                # different drives, ignore the first path entirely
                result_drive = p_drive
                result_path = p_path
                continue
            end
        end

        # second path is relative to the first
        if !isempty(result_path) && result_path[end] ∉ ('\\', '/')
            result_path *= "\\"
        end

        result_path = result_path * p_path
    end

    # add separator between UNC and non-absolute path
    if !isempty(p_path) && result_path[1] ∉ ('\\', '/') && !isempty(result_drive) && result_drive[end] != ':'
        return result_drive * "\\" * result_path
    end

    return result_drive * result_path
end

joinpath(paths::AbstractString...)::String = joinpath(paths)

function normpath(path::String)
    isabs = isabspath(path)
    isdir = isdirpath(path)
    drive, path = splitdrive(path)
    parts = split(path, path_separator_re; keepempty=false)
    filter!(!=("."), parts)
    while true
        clean = true
        for j = 1:length(parts)-1
            if parts[j] != ".." && parts[j+1] == ".."
                deleteat!(parts, j:j+1)
                clean = false
                break
            end
        end
        clean && break
    end
    if isabs
        while !isempty(parts) && parts[1] == ".."
            popfirst!(parts)
        end
    elseif isempty(parts)
        push!(parts, ".")
    end
    path = join(parts, path_separator)
    if isabs
        path = path_separator*path
    end
    if isdir && !isdirpath(path)
        path *= path_separator
    end
    string(drive,path)
end

normpath(a::AbstractString, b::AbstractString...) = normpath(joinpath(a,b...))

function abspath(a::String)::String
    if !isabspath(a)
        cwd = pwd()
        a_drive, a_nodrive = splitdrive(a)
        if a_drive != "" && lowercase(splitdrive(cwd)[1]) != lowercase(a_drive)
            cwd = a_drive * path_separator
            a = joinpath(cwd, a_nodrive)
        else
            a = joinpath(cwd, a)
        end
    end
    return normpath(a)
end

end
