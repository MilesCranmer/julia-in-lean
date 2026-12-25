using REPL

println("JULIA ", VERSION, " COMMIT ", Base.GIT_VERSION_INFO.commit)

let
    s1 = Base.AnnotatedString("hello", [(1:5, :a, 1)])
    s2 = Base.AnnotatedString("hello", [(1:3, :b, 2)])
    merged = REPL.StylingPasses.merge_annotations([s1, s2])
    ann_merged = Base.annotations(merged)

    pass = REPL.StylingPasses.SyntaxHighlightPass()
    applied = REPL.StylingPasses.apply_styling_passes(
        "x = 1",
        REPL.StylingPasses.StylingPass[pass],
        REPL.StylingPasses.StylingContext(1),
    )
    ann_applied = Base.annotations(applied)

    println("merge_annotations([s1, s2]) count=", length(ann_merged), " annots=", ann_merged)
    println("apply_styling_passes(\"x = 1\", [SyntaxHighlightPass()]) count=", length(ann_applied), " annots=", ann_applied)

    if length(ann_merged) == 3 && ann_merged[1] == ann_merged[2] &&
       length(ann_applied) == 4 && ann_applied[1:2] == ann_applied[3:4]
        println("REPRODUCED repl-stylingpasses-merge-annotations-duplicates")
    end
end
