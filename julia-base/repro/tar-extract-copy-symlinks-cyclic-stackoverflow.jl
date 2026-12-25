# Reproducer for tar-extract-copy-symlinks-cyclic-stackoverflow
# Tar.extract(...; copy_symlinks=true) promises that cyclic symlinks are skipped,
# but Tar.link_target recurses without cycle detection on symlinks like `a -> a/b`
# (or mutual cycles `a -> b/x`, `b -> a/y`), overflowing the stack.

import Tar

function run_extract_cyclic(setup_fn, label)
    mktempdir() do src
        setup_fn(src)
        io = IOBuffer()
        Tar.create(src, io)
        seekstart(io)
        mktempdir() do dst
            # Run on a Task with bounded stack so StackOverflowError triggers deterministically
            # without exhausting host memory on unlimited-stack Linux environments.
            t = Task(() -> Tar.extract(io, dst; copy_symlinks=true))
            schedule(t)
            try
                fetch(t)
                println(label, " => OK")
                return false
            catch e
                inner = e isa TaskFailedException ? e.task.exception : e
                println(label, " => ", typeof(inner))
                return inner isa StackOverflowError
            end
        end
    end
end

bad = true
bad &= run_extract_cyclic(d -> symlink("a/b", joinpath(d, "a")),
                          "Tar.extract(copy_symlinks=true) on self-cycle a -> a/b")
bad &= run_extract_cyclic(d -> (symlink("b/x", joinpath(d, "a")); symlink("a/y", joinpath(d, "b"))),
                          "Tar.extract(copy_symlinks=true) on mutual cycle a -> b/x, b -> a/y")

# Control: simple direct cycle without suffix (`a -> a`) is skipped cleanly
ctrl = mktempdir() do src
    symlink("a", joinpath(src, "a"))
    io = IOBuffer()
    Tar.create(src, io)
    seekstart(io)
    mktempdir() do dst
        Tar.extract(io, dst; copy_symlinks=true)
        files = readdir(dst)
        println("Control direct cycle a -> a => extracted=", files)
        isempty(files)
    end
end
bad &= ctrl

bad && println("REPRODUCED tar-extract-copy-symlinks-cyclic-stackoverflow")
