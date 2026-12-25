const ID = "rooting-libgit2-blame-hunk-lifetime"
const TARGET = "target-rooting-path.txt"
const REPLACEMENT = "replacement-rooting-path.txt"

using LibGit2

function build_repository()
    dir = mktempdir()
    repo = LibGit2.init(dir)
    signature = LibGit2.Signature("Rooting Audit", "audit@example.invalid", round(time(); digits=0), 0)
    for path in (TARGET, REPLACEMENT)
        write(joinpath(dir, path), "$path\n")
        LibGit2.add!(repo, path)
    end
    LibGit2.commit(repo, "rooting lifetime fixture"; author=signature, committer=signature)
    return dir, repo
end

function collect_owner(owner::WeakRef)
    for round in 1:12
        junk = [fill(UInt8(i % 256), 1024) for i in 1:10_000]
        GC.gc(true)
        empty!(junk)
        GC.gc(true)
        yield()
        owner.value === nothing && return
    end
    error("native owner remained reachable")
end

@noinline function detached_hunk(repo)
    blame = LibGit2.GitBlame(repo, TARGET)
    value = blame[1]
    return value, WeakRef(blame)
end

function blame_scenario()
    dir, repo = build_repository()
    try
        value, owner = detached_hunk(repo)
        collect_owner(owner)
        replacements = [LibGit2.GitBlame(repo, REPLACEMENT) for i in 1:2_000]
        GC.gc(true)
        return unsafe_string(value.orig_path)
    finally
        close(repo)
        rm(dir; recursive=true, force=true)
    end
end

function diff_text(path)
    return """diff --git a/$path b/$path
index 1234567..abcdef0 100644
--- a/$path
+++ b/$path
@@ -1 +1 @@
-old
+new
"""
end

@noinline function detached_delta()
    diff = LibGit2.GitDiff(diff_text(TARGET))
    value = diff[1]
    return value, WeakRef(diff)
end

function diff_scenario()
    value, owner = detached_delta()
    collect_owner(owner)
    replacements = [LibGit2.GitDiff(diff_text(REPLACEMENT)) for i in 1:2_000]
    GC.gc(true)
    return unsafe_string(value.new_file.path)
end

@noinline function detached_index_entry(repo)
    index = LibGit2.GitIndex(repo)
    for i in 1:LibGit2.count(index)
        value = index[i]
        unsafe_string(value.path) == TARGET && return value, WeakRef(index)
    end
    error("target index entry not found")
end

function index_scenario()
    dir, repo = build_repository()
    try
        value, owner = detached_index_entry(repo)
        collect_owner(owner)
        index = LibGit2.GitIndex(repo)
        LibGit2.remove!(index, TARGET)
        LibGit2.write!(index)
        close(index)
        replacements = [LibGit2.GitIndex(repo) for i in 1:2_000]
        GC.gc(true)
        return unsafe_string(value.path)
    finally
        close(repo)
        rm(dir; recursive=true, force=true)
    end
end

function status_path(value::LibGit2.StatusEntry)
    pointer_value = value.index_to_workdir != C_NULL ? value.index_to_workdir : value.head_to_index
    pointer_value == C_NULL && error("status entry has no delta")
    path_pointer = unsafe_load(pointer_value).new_file.path
    return path_pointer == C_NULL ? "<NULL>" : unsafe_string(path_pointer)
end

@noinline function detached_status_entry(repo)
    status = LibGit2.GitStatus(repo)
    for i in 1:length(status)
        value = status[i]
        status_path(value) == TARGET && return value, WeakRef(status)
    end
    error("target status entry not found")
end

function status_scenario()
    dir, repo = build_repository()
    try
        write(joinpath(dir, TARGET), "modified target\n")
        value, owner = detached_status_entry(repo)
        collect_owner(owner)
        write(joinpath(dir, TARGET), "$TARGET\n")
        write(joinpath(dir, REPLACEMENT), "modified replacement\n")
        replacements = [LibGit2.GitStatus(repo) for i in 1:2_000]
        GC.gc(true)
        return status_path(value)
    finally
        close(repo)
        rm(dir; recursive=true, force=true)
    end
end

const SCENARIOS = Dict(
    "BlameHunk" => blame_scenario,
    "DiffDelta/DiffFile" => diff_scenario,
    "IndexEntry" => index_scenario,
    "StatusEntry" => status_scenario,
)

function child_command(name::String, gcthreads::Bool)
    base = Base.julia_cmd()
    args = gcthreads ? `--gcthreads=2` : ``
    return `$base --startup-file=no --history-file=no $args $(@__FILE__) --scenario $name`
end

function run_child(name::String, gcthreads::Bool)
    output = IOBuffer()
    process = run(pipeline(ignorestatus(child_command(name, gcthreads)), stdout=output, stderr=output))
    text = String(take!(output))
    changed_line = findfirst(line -> startswith(line, "SCENARIO_CHANGED"), split(text, '\n'))
    setup_error = occursin("SCENARIO_ERROR", text)
    crashed = !success(process) && !setup_error
    if changed_line !== nothing
        detail = split(text, '\n')[changed_line]
        return true, detail
    elseif crashed
        detail = occursin("signal 11", text) ? "signal 11 (Segmentation fault)" : "child process crashed"
        return true, detail
    end
    detail = isempty(strip(text)) ? "no output" : chomp(text)
    return false, detail
end

function main()
    if "--scenario" in ARGS
        name = ARGS[findfirst(==("--scenario"), ARGS) + 1]
        try
            observed = SCENARIOS[name]()
            if observed == TARGET
                println("SCENARIO_UNCHANGED $name observed=$(repr(observed))")
            else
                println("SCENARIO_CHANGED $name observed=$(repr(observed))")
            end
        catch error
            println("SCENARIO_ERROR $name ", sprint(showerror, error))
            exit(2)
        end
        return
    end

    confirmed = String[]
    blame_confirmed = false
    for name in ("BlameHunk", "DiffDelta/DiffFile", "IndexEntry", "StatusEntry")
        normal, normal_detail = run_child(name, false)
        threaded, threaded_detail = run_child(name, true)
        println("EVIDENCE $name normal: $normal_detail")
        println("EVIDENCE $name gcthreads=2: $threaded_detail")
        if normal && threaded
            push!(confirmed, name)
        end
        if name == "BlameHunk"
            blame_confirmed = normal && threaded
        end
    end
    println("CONFIRMED TYPES ", join(sort!(confirmed), ", "))
    println(blame_confirmed ? "REPRODUCED $ID" : "NOT REPRODUCED $ID")
end

main()
