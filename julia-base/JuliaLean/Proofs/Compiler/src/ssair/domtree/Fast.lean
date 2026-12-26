import JuliaLean.Proofs.KernelFast
import JuliaLean.Proofs.Compiler.src.ssair.domtree.Props

/-!
The `kernel_fast` versions of the model of `Compiler/src/ssair/domtree.jl` and of the checks of
`Checks.lean`. The bounded proofs evaluate these versions (`fast_decide`).
-/

open JuliaLean.Compiler.ssair JuliaLean.Proofs.KernelFast JuliaLean.Proofs.Compiler.src.ssair.domtree

namespace JuliaLean.Compiler.ssair

/-! The primitives of the Compiler models. -/

noncomputable def irangeF (a b : Int) : List Int :=
  Nat.rec (motive := fun _ => Int → List Int) (fun _ => []) (fun _ ih a => a :: ih (iadd a (Int.ofNat 1)))
    (itoNat (iadd (isub b a) (Int.ofNat 1))) a
@[kfast] theorem irange_fast : @irange = irangeF := by
  funext a b
  have : ∀ n (a : Int), (List.range n).map (fun (i : Nat) => a + (i : Int)) =
      Nat.rec (motive := fun _ => Int → List Int) (fun _ => []) (fun _ ih a => a :: ih (iadd a (Int.ofNat 1))) n a := by
    intro n; induction n with
    | zero => intro a; rfl
    | succ n ih =>
      intro a
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      show _ = a :: _
      rw [← ih]
      congr 1
      · simp
      · apply List.map_congr_left; intro i _; rw [← add_int]; simp; omega
  unfold irange irangeF
  rw [this, ← add_int, ← sub_int, ← toNat_eq]; rfl
noncomputable def agetF {α : Type} (a : Array α) (i : Int) : JM α :=
  Int.rec (motive := fun _ => JM α)
    (fun n => Nat.rec (motive := fun _ => JM α) (.error "julia:BoundsError")
      (fun n _ => Option.rec (motive := fun _ => JM α) (.error "julia:BoundsError") (fun x => .ok x) (lget a.1 n)) n)
    (fun _ => .error "julia:BoundsError") i
@[kfast] theorem aget_fast : @aget = @agetF := by
  funext α a i
  unfold aget agetF
  cases i with
  | negSucc n => rw [dite_eq_right_of_eq_false (eq_false (by omega))]; rfl
  | ofNat n => cases n with
    | zero => rw [dite_eq_right_of_eq_false (eq_false (by simp))]; rfl
    | succ n =>
      have hn : ((Int.ofNat (n + 1)) - 1).toNat = n := by simp
      show _ = Option.rec (motive := fun _ => JM α) _ _ (lget a.toList n)
      rw [← get?_eq]
      by_cases h : n < a.size
      · rw [dite_eq_left_of_eq_true (eq_true ⟨by simp; omega, by rw [hn]; exact h⟩)]
        rw [List.getElem?_eq_getElem (by simpa using h)]
        simp; rfl
      · rw [dite_eq_right_of_eq_false (eq_false (by rw [hn]; intro hh; exact h hh.2))]
        rw [List.getElem?_eq_none (by simpa using h)]; rfl
noncomputable def asetF {α : Type} (a : Array α) (i : Int) (v : α) : JM (Array α) :=
  Int.rec (motive := fun _ => JM (Array α))
    (fun n => Nat.rec (motive := fun _ => JM (Array α)) (.error "julia:BoundsError")
      (fun n _ => Bool.rec (motive := fun _ => JM (Array α)) (.error "julia:BoundsError") (.ok ⟨lset a.1 v n⟩)
        (Nat.ble (Nat.succ n) (llen a.1))) n)
    (fun _ => .error "julia:BoundsError") i
@[kfast] theorem aset_fast : @aset = @asetF := by
  funext α a i v
  unfold aset asetF
  cases i with
  | negSucc n => rw [ite_eq_right (by omega)]; rfl
  | ofNat n => cases n with
    | zero => rw [ite_eq_right (by simp)]; rfl
    | succ n =>
      have hn : ((Int.ofNat (n + 1)) - 1).toNat = n := by simp
      show _ = Bool.rec (motive := fun _ => JM (Array α)) _ _ (Nat.ble (Nat.succ n) (llen a.toList))
      rw [← asize, ite_and, ite_ile, hn, ite_nlt, aset!]
      have : ible 1 (Int.ofNat (n+1)) = true := by rw [ible_iff]; simp; omega
      rw [this]; rfl
end JuliaLean.Compiler.ssair

/-! The model. -/

kernel_fast typemaxInt outOfBudget resize findfirstInt cfgInsertEdge cfgDeleteEdge edgeCount
  DFSTree.new DFSTree.resize DFSTree.length dfsEdges dfsPushChildren dfsLoop dfsFuel DFS!
kernel_fast DomTreeNode.new GenericDomTree.new domEdges sncaCompress sncaCompressWorklistLoop
  sncaCompressWorklist sncaEdgeLoop sncaSemiLoop idomWalk idomLoop idomsBBLoop SNCA!
kernel_fast updateLevelLoop updateLevel! computeDomtreeNodes! updateDomtree! constructDomtree
  constructPostdomtree bbUnreachable isParent domtreeInsertEdge! dominates domtreeDeleteEdge!
kernel_fast renameNodesDFS! renameNodes! dominatedLoop dominated ncdLevelLoop ncdLoop
  nearestCommonDominator bsInsert bsInter naiveSweep naiveFixpoint naivePick naiveIdoms
/-! The checks. -/

kernel_fast mkBlocks blockIds specEdges layer layers reachAvoid candidates domInfo
  DomInfo.reachable DomInfo.dom DomInfo.isIdom DomInfo.idomOK DomInfo.isNCD isortInt
kernel_fast jmIs idomAt levelAt childrenAt treeOK constructOK insertOK deleteSoundOK
  deleteRebuildOK succsAt allEdges deleteRebuildAllOK predsAt sdomDef onSdomPathDef onSemiPathOK
  onSemiPathAllOK
kernel_fast sncaSemisWith sncaKey
@[kfast] theorem dec_key (a b : List (Int × Int) × List Int) : decide (a = b) = (a == b) := by
  by_cases h : a = b <;> simp [h]
kernel_fast compressOK hasOnlyVirtualPred naiveOK dropUnreachable renameCFG treeKey renameOK
  renameIdOK
kernel_fast subsetsOf cfgsOver slice3 killOK cfgEditOK
