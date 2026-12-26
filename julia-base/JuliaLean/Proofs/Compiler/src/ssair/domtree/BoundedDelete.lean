import JuliaLean.Proofs.Compiler.src.ssair.domtree.Fast

/-! Exhaustive kernel evaluation (`fast_decide`) of `DeleteEdgeSoundSmall`, `DeleteEdgeRebuildSmall` and
`OnSemiPathSmall` over `smallCFGs`, one
slice at a time so that each kernel check stays small. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.domtree

open JuliaLean.Compiler.ssair

theorem deleteEdgeSound_12 : (smallCFGs12.all fun c => deleteSoundOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem deleteEdgeSound_3_0 : ((slice3 []).all fun c => deleteSoundOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem deleteEdgeSound_3_1 : ((slice3 [3]).all fun c => deleteSoundOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem deleteEdgeSound_3_2 : ((slice3 [2]).all fun c => deleteSoundOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem deleteEdgeSound_3_3 : ((slice3 [2, 3]).all fun c => deleteSoundOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem deleteEdgeSound_3_4 : ((slice3 [1]).all fun c => deleteSoundOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem deleteEdgeSound_3_5 : ((slice3 [1, 3]).all fun c => deleteSoundOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem deleteEdgeSound_3_6 : ((slice3 [1, 2]).all fun c => deleteSoundOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem deleteEdgeSound_3_7 : ((slice3 [1, 2, 3]).all fun c => deleteSoundOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem deleteEdgeSound_lower : (lower3.all fun c => deleteSoundOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem deleteEdgeSound_branch : (branchCFGs.all fun c => deleteSoundOK (mkBlocks c.1 c.2)) = true := by fast_decide

theorem deleteEdgeSoundSmall_proven : DeleteEdgeSoundSmall :=
  smallCFGs_of_slices (fun c => deleteSoundOK (mkBlocks c.1 c.2)) deleteEdgeSound_12
    deleteEdgeSound_3_0 deleteEdgeSound_3_1 deleteEdgeSound_3_2 deleteEdgeSound_3_3 deleteEdgeSound_3_4 deleteEdgeSound_3_5 deleteEdgeSound_3_6 deleteEdgeSound_3_7 deleteEdgeSound_lower deleteEdgeSound_branch

theorem deleteRebuild_12 : (smallCFGs12.all fun c => deleteRebuildAllOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem deleteRebuild_3_0 : ((slice3 []).all fun c => deleteRebuildAllOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem deleteRebuild_3_1 : ((slice3 [3]).all fun c => deleteRebuildAllOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem deleteRebuild_3_2 : ((slice3 [2]).all fun c => deleteRebuildAllOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem deleteRebuild_3_3 : ((slice3 [2, 3]).all fun c => deleteRebuildAllOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem deleteRebuild_3_4 : ((slice3 [1]).all fun c => deleteRebuildAllOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem deleteRebuild_3_5 : ((slice3 [1, 3]).all fun c => deleteRebuildAllOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem deleteRebuild_3_6 : ((slice3 [1, 2]).all fun c => deleteRebuildAllOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem deleteRebuild_3_7 : ((slice3 [1, 2, 3]).all fun c => deleteRebuildAllOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem deleteRebuild_lower : (lower3.all fun c => deleteRebuildAllOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem deleteRebuild_branch : (branchCFGs.all fun c => deleteRebuildAllOK (mkBlocks c.1 c.2)) = true := by fast_decide

theorem deleteEdgeRebuildSmall_proven : DeleteEdgeRebuildSmall :=
  smallCFGs_of_slices (fun c => deleteRebuildAllOK (mkBlocks c.1 c.2)) deleteRebuild_12
    deleteRebuild_3_0 deleteRebuild_3_1 deleteRebuild_3_2 deleteRebuild_3_3 deleteRebuild_3_4 deleteRebuild_3_5 deleteRebuild_3_6 deleteRebuild_3_7 deleteRebuild_lower deleteRebuild_branch

theorem onSemiPath_12 : (smallCFGs12.all fun c => onSemiPathAllOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem onSemiPath_3_0 : ((slice3 []).all fun c => onSemiPathAllOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem onSemiPath_3_1 : ((slice3 [3]).all fun c => onSemiPathAllOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem onSemiPath_3_2 : ((slice3 [2]).all fun c => onSemiPathAllOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem onSemiPath_3_3 : ((slice3 [2, 3]).all fun c => onSemiPathAllOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem onSemiPath_3_4 : ((slice3 [1]).all fun c => onSemiPathAllOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem onSemiPath_3_5 : ((slice3 [1, 3]).all fun c => onSemiPathAllOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem onSemiPath_3_6 : ((slice3 [1, 2]).all fun c => onSemiPathAllOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem onSemiPath_3_7 : ((slice3 [1, 2, 3]).all fun c => onSemiPathAllOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem onSemiPath_lower : (lower3.all fun c => onSemiPathAllOK (mkBlocks c.1 c.2)) = true := by fast_decide
theorem onSemiPath_branch : (branchCFGs.all fun c => onSemiPathAllOK (mkBlocks c.1 c.2)) = true := by fast_decide

theorem onSemiPathSmall_proven : OnSemiPathSmall :=
  smallCFGs_of_slices (fun c => onSemiPathAllOK (mkBlocks c.1 c.2)) onSemiPath_12
    onSemiPath_3_0 onSemiPath_3_1 onSemiPath_3_2 onSemiPath_3_3 onSemiPath_3_4 onSemiPath_3_5 onSemiPath_3_6 onSemiPath_3_7 onSemiPath_lower onSemiPath_branch

end JuliaLean.Proofs.Compiler.src.ssair.domtree
