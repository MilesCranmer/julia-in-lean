# Reproducer for tar-hardlink-implicit-dir-overwrite-typeerror
# When a tarball contains file "a", then nested file "a/c" (implicitly replacing file "a"
# with a directory), and then hardlink "b" -> "a", Tar.read_tarball's `paths` dict still
# records paths["a"] as a file size. Consequently:
# - Tar.tree_hash crashes with TypeError (expected Tar.GitLeaf, got Tar.GitTree)
# - Tar.rewrite crashes with TypeError (expected Tar.RewriteEntry, got Tar.RewriteTree)
# - Tar.extract bypasses its hardlink-to-directory rejection and copies directory "a" to "b".

import Tar

io = IOBuffer()
Tar.write_tarball(io, Tar.Header("a", :file, 0o644, 5, ""), IOBuffer("hello"))
Tar.write_tarball(io, Tar.Header("a/c", :file, 0o644, 5, ""), IOBuffer("world"))
Tar.write_tarball(io, Tar.Header("b", :hardlink, 0o644, 0, "a"), nothing)
write(io, zeros(UInt8, 1024))

seekstart(io)
e_hash = try
    Tar.tree_hash(io)
catch e
    e
end
println("Tar.tree_hash => ", typeof(e_hash), ": ", sprint(showerror, e_hash))

seekstart(io)
e_rew = try
    Tar.rewrite(io, IOBuffer())
catch e
    e
end
println("Tar.rewrite   => ", typeof(e_rew), ": ", sprint(showerror, e_rew))

seekstart(io)
ext_dir_copied = mktempdir() do dst
    Tar.extract(io, dst; set_permissions=false)
    b_is_dir = isdir(joinpath(dst, "b"))
    bc_exists = isfile(joinpath(dst, "b", "c"))
    println("Tar.extract(set_permissions=false) => isdir(b)=", b_is_dir, ", isfile(b/c)=", bc_exists)
    b_is_dir && bc_exists
end

# Control: when directory "a" is explicitly declared before hardlink "b" -> "a", read_tarball rejects it
io_ctrl = IOBuffer()
Tar.write_tarball(io_ctrl, Tar.Header("a", :directory, 0o755, 0, ""), nothing)
Tar.write_tarball(io_ctrl, Tar.Header("a/c", :file, 0o644, 5, ""), IOBuffer("world"))
Tar.write_tarball(io_ctrl, Tar.Header("b", :hardlink, 0o644, 0, "a"), nothing)
write(io_ctrl, zeros(UInt8, 1024))
seekstart(io_ctrl)
e_ctrl = try
    Tar.tree_hash(io_ctrl)
catch e
    e
end
println("Control explicit dir \"a\" => ", typeof(e_ctrl), ": ", first(split(sprint(showerror, e_ctrl), '\n')))

bad = (e_hash isa TypeError) && (e_rew isa TypeError) && ext_dir_copied &&
      (e_ctrl isa ErrorException) && occursin("directory target", e_ctrl.msg)
bad && println("REPRODUCED tar-hardlink-implicit-dir-overwrite-typeerror")
