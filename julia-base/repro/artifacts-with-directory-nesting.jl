using Artifacts

original = Artifacts.ARTIFACTS_DIR_OVERRIDE[]
mktempdir() do outer
    mktempdir() do inner
        before, during, after = Artifacts.with_artifacts_directory(outer) do
            before = only(Artifacts.artifacts_dirs())
            during = Artifacts.with_artifacts_directory(inner) do
                only(Artifacts.artifacts_dirs())
            end
            after = only(Artifacts.artifacts_dirs())
            (before, during, after)
        end
        println("outer active before nested call = ", before == outer)
        println("inner active during nested call = ", during == inner)
        println("outer restored after nested call = ", after == outer)
        if before == outer && during == inner && after != outer
            println("REPRODUCED artifacts-with-directory-nesting")
        end
    end
end
println("original restored after outer call = ", Artifacts.ARTIFACTS_DIR_OVERRIDE[] == original)
