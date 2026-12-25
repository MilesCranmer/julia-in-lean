# Windows path harness for Julia commit f755f49a9e41380d7da126b3c1db9fe7f83dd027.
# Definitions below are copied verbatim from base/path.jl lines 32-147, 200-223,
# 255-330, 395-410, 415-461, 487, 516-538, 555-587, 595, 613-625, and 921-959.
# The module wrapper is new. Windows branch conditions at lines 207 and 927 are
# set to true so the pinned Windows code can be exercised on a non-Windows host.

module WindowsPathHarness

const path_separator    = "\\"
@inline isseparator(c::Char) = c === '/' || c === '\\'
@inline isseparator(c::UInt8) = c === UInt8('/') || c === UInt8('\\')

@inline isdriveletter(c::Char) = isascii(c) && isdriveletter(UInt8(c))
@inline function isdriveletter(c::UInt8)
    UInt8('A') <= c <= UInt8('Z') ||
    UInt8('a') <= c <= UInt8('z')
end

function _split_longunc(s::String)::Tuple{String, String}
    # Long UNC path, e.g. `\\?\UNC\server\share`
    # Based on previous implementation matching with regex
    # S = raw"[\\/]"; N = raw"[^\\/]";
    # r"^$(S)$(S)\?$(S)UNC$(S)$(N)+$(S)$(N)+"sa

    if (ncodeunits(s) >= 11 &&
        isseparator(codeunit(s, 1)) &&
        isseparator(codeunit(s, 2)) &&
        codeunit(s, 3) === UInt8('?') &&
        isseparator(codeunit(s, 4)) &&
        codeunit(s, 5) === UInt8('U') &&
        codeunit(s, 6) === UInt8('N') &&
        codeunit(s, 7) === UInt8('C') &&
        isseparator(codeunit(s, 8))
    )
        # Ensure we have [sequence of non-separator] - single separator - [sequence of non-separator].
        # Since the prefix raw"\\?\UNC\" is always 8 codeunits, we start at index 9.
        i = findnext(isseparator, s, 9)
        if (!isnothing(i) &&
            i >= 10 && # implies !isseparator(s[9])
            ncodeunits(s) > i && # Need something after the separator
            !isseparator(codeunit(s, i+1)) # Consecutive separators does not count
        )
            # Stop just before next separator if it exists,
            # otherwise the whole string is a drive
            j = something(findnext(isseparator, s, i+1), lastindex(s)+1)
            return s[1:prevind(s, j)], s[j:end]
        end
    end
    return "", s
end

function _split_longdriveletter(s::String)::Tuple{String, String}
    # Long drive letter, e.g. `\\?\C:`
    # Based on implementation matching with regex
    # S = raw"[\\/]"; N = raw"[^\\/]"; drive = "$(N):";
    # r"$(S)$(S)\?$(S)$(drive)"sa
    if (ncodeunits(s) >= 6 &&
        isseparator(codeunit(s, 1)) &&
        isseparator(codeunit(s, 2)) &&
        codeunit(s, 3) === UInt8('?') &&
        isseparator(codeunit(s, 4)) &&
        !isseparator(codeunit(s, 5)) && # Any ascii char except separators passes as the drive letter
        codeunit(s, 6) == UInt8(':') # This effectively limits codeunit(s, 5) to ascii
    )
        return s[1:6], s[nextind(s, 6):end]
    end
    return "", s
end

function _split_uncpath(s::String)::Tuple{String, String}
    # UNC path, e.g. `\\server\share`
    # Based on previous implementation matching with regex
    # S = raw"[\\/]"; N = raw"[^\\/]";
    # r"$(S)$(S)$(N)+$(S)$(N)+"sa
    if (ncodeunits(s) >= 5 && # Not shorter than `\\a\b`
        isseparator(codeunit(s, 1)) &&
        isseparator(codeunit(s, 2))
    )
        # Ensure we have [sequence of non-separator] - single separator - [sequence of non-separator].
        # Since the prefix raw"\\" is always 2 codeunits, we start at index 3.
        i = findnext(isseparator, s, 3)
        if (!isnothing(i) &&
            i >= 4 && # implies !isseparator(s[3])
            ncodeunits(s) > i && # Need something after the separator
            !isseparator(codeunit(s, i+1)) # Consecutive separators does not count
        )
            # Stop just before next separator if it exists,
            # otherwise the whole string is a drive
            j = something(findnext(isseparator, s, i+1), lastindex(s)+1)
            return s[1:prevind(s, j)], s[j:end]
        end
    end
    return "", s
end

function splitdrive(path::String)::Tuple{String, String}
    if !isempty(path)
        # Fast return if path does not contain a drive
        if !isseparator(codeunit(path, 1)) && (codeunit(path, 1) < 0x80)
            # Drive letter, e.g. `C:`
            # Any ascii char except separators passes as the drive letter
            colonind = nextind(path, 1)
            if checkbounds(Bool, path, colonind) && path[colonind] === ':'
                return path[1:colonind], path[colonind+1:end]
            end
        elseif ncodeunits(path) >= 2 && isseparator(codeunit(path, 2))
            # All other drive types must start with two separators

            # Long UNC path, e.g. `\\?\UNC\server\share`
            drive, rest = _split_longunc(path)
            !isempty(drive) && return drive, rest

            # Long drive letter, e.g. `\\?\C:`
            drive, rest = _split_longdriveletter(path)
            !isempty(drive) && return drive, rest

            # UNC path, e.g. `\\server\share`
            drive, rest = _split_uncpath(path)
            !isempty(drive) && return drive, rest
        end
    end

    return "", path
end

function isabspath(path::String)
    isempty(path) && return false
    # Paths starting with "/" are considered absolute also on windows
    # This captures e.g. UNC paths, but does not guarantee a valid path.
    # Also note that isabspath(x) does not imply !isempty(splitdrive(x)[1])
    isseparator(codeunit(path, 1) ) && return true

    @static if true
        # the letter before : in e.g. "C:\" must be a valid drive letter.
        # This differs from `splitdrive`, where any non-separator single codeunit char is
        # accepted.
        firstsep = findfirst(isseparator, codeunits(path))
        if (!isnothing(firstsep) &&
            firstsep >= 3 &&
            codeunit(path, firstsep-1) == UInt(':')
        )
            for b in codeunits(path)[1:firstsep-2]
                !isdriveletter(b) && return false
            end
            return true
        end
    end
    return false
end

function isdirpath(path::String)::Bool
    # Reimplements occursin(r"(?:^|/)\.{0,2}$"sa, splitdrive(path)[2])

    _, after_last_separator = _splitdir_nodrive("", splitdrive(path)[2])
    return after_last_separator in ("", ".", "..")
end

function splitdir(path::String)
    a, b = splitdrive(path)
    _splitdir_nodrive(a,b)
end

# Common splitdir functionality without splitdrive, needed for splitpath.
_splitdir_nodrive(path::String) = _splitdir_nodrive("", path)
function _splitdir_nodrive(drive::String, path::String)::Tuple{String, String}
    lastsepind = findlast(isseparator, path)

    isnothing(lastsepind) && return drive, path

    dir = path[1:something(findprev(!isseparator, path, lastsepind), 1)]
    tail = path[nextind(path, lastsepind):end]

    return drive * dir, tail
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

        if !isempty(p_path) && isseparator(first(p_path))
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
        if !isempty(result_path) && !isseparator(result_path[end])
            result_path *= "\\"
        end

        result_path = result_path * p_path
    end

    # add separator between UNC and non-absolute path
    if (!isempty(p_path) &&
        !isseparator(result_path[1]) &&
        !isempty(result_drive) &&
        result_drive[end] != ':'
    )
        return result_drive * "\\" * result_path
    end

    return result_drive * result_path
end

joinpath(paths::AbstractString...)::String = joinpath(paths)

function _split_at_separators(path::AbstractString; keepempty = true)
    # Equivalent to Base.split(path, r"/+"sa; keepempty) (r"[\\/]+"sa on windows)
    # Since there is no split between consecutive separators, keepempty
    # only has an effect on strings starting or ending with separators.
    out = String[]
    start = 1

    while true
        nextsep = findnext(isseparator, path, start)

        stop = isnothing(nextsep) ? lastindex(path) : prevind(path, nextsep)

        substr = String(view(path, start:stop))
        if keepempty || !isempty(substr)
            push!(out, substr)
        end

        isnothing(nextsep) && break

        start = something(findnext(!isseparator, path, nextsep+1), nextind(path, lastindex(path)))
    end
    return out
end

function normpath(path::String)
    isabs = isabspath(path)
    isdir = isdirpath(path)
    drive, path = splitdrive(path)
    parts = _split_at_separators(path, keepempty = false)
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

@noinline function abspath(a::String)::String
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

function relpath(path::String, startpath::String = ".")
    isempty(path) && throw(ArgumentError("`path` must be non-empty"))
    isempty(startpath) && throw(ArgumentError("`startpath` must be non-empty"))
    curdir = "."
    pardir = ".."
    path == startpath && return curdir
    if true
        path_drive, path_without_drive = splitdrive(path)
        startpath_drive, startpath_without_drive = splitdrive(startpath)
        isempty(startpath_drive) && (startpath_drive = path_drive) # by default assume same as path drive
        uppercase(path_drive) == uppercase(startpath_drive) || return abspath(path) # if drives differ return first path
        path_arr  = _split_at_separators(abspath(path_drive * path_without_drive))
        start_arr = _split_at_separators(abspath(path_drive * startpath_without_drive))
    else
        path_arr  = _split_at_separators(abspath(path))
        start_arr = _split_at_separators(abspath(startpath))
    end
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
        prefix = pardir * path_separator
        relpath_ = isempty(pathpart)     ?
            (prefix^prefix_num) * pardir :
            (prefix^prefix_num) * pardir * path_separator * pathpart
    else
        relpath_ = pathpart
    end
    return isempty(relpath_) ? curdir :  relpath_
end
relpath(path::AbstractString, startpath::AbstractString) =
    relpath(String(path)::String, String(startpath)::String)

end
