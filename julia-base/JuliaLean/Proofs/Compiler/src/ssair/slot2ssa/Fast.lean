import JuliaLean.Proofs.Compiler.src.ssair.domtree.Fast
import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.Both
import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.CatchLoop
import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.Heap
import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.Pruned.Common

/-!
The `kernel_fast` versions of the model of `Compiler/src/ssair/slot2ssa.jl` and of the checks of
`Checks`, `Ssa`, `Sem`, `Both`, `Heap` and `CatchLoop`. The bounded proofs evaluate these versions (`fast_decide`).
-/

open JuliaLean.Compiler.ssair JuliaLean.Proofs.KernelFast JuliaLean.Proofs.Compiler.src.ssair.domtree

/-! The model. -/

kernel_fast IRV.boolLit IRV.isExpr phiValAt urefGet phiValSet urefSet userefsRelevant urefAdvance
  urefIterate IRV.opBound userefsFold.go userefsFold
kernel_fast SCFG.domBlocks searchsortedfirstLe.go searchsortedfirstLe blockForInst SIR.insert
  SIR.stmtAt SIR.setNewStmt isValidPhiblockStmt firstInsertForBB.go firstInsertForBB isTerminator
  pushDef pushUse scanEntry scanSlotDefUse
kernel_fast renumberSsa ssamap renumberSsa! newToRegular makeSsa! typForValCheck DefV.toIRV
  fixupSlot! fixemup! renameUses! fixupUses!
kernel_fast liveMerge livePreds liveWorklist computeLiveIns heapLt percolateDown.go percolateDown
  percolateUp.go percolateUp heappop heappush heapify
kernel_fast idfSuccLoop idfWorklist idfHeapLoop iteratedDominanceFrontier renameIncomingEdge
  renameOutgoingEdge renamePhinodeEdges domsortSchedule streamGet domsortBlock domsortSsa!
kernel_fast phicGet phicSet varIn newUndefNode phicLoop phiInsertLoop idfSlotsLoop
  renameExistingPhi storeUpsilons renameStmts edgeUpsilons renameVisit renameLoop convertStmt
  bbIdxIter constructSsaBody! constructSsa! slot2regSsa

/-! The checks. `ssaOps`, `irvMentions` and `==` on `Tm` recurse on trees, which `kernel_fast` does
not handle, so their fast versions are written by hand. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.slot2ssa

/-- A recursor call on `IRV` for a function that depends only on the operands of a node. `f` gives
the value of the constructors without operands. -/
noncomputable def irvRec {R L : Type} (f : IRV → R) (expr : String → L → R) (gin : R → R) (opt : R → R)
    (phi phic : L → R) (nil : L) (cons : R → L → L) (skip : L → L) (none' : R) (pi : R → R) (v : IRV) : R :=
  (IRV.rec (motive_1 := fun _ => R) (motive_2 := fun _ => L) (motive_3 := fun _ => R × (L → L))
    (motive_4 := fun _ => L) (motive_5 := fun _ => L) (motive_6 := fun _ => L)
    (f .nothing) (f .undefTok) (fun n => f (.slot n)) (fun n => f (.ssa n)) (fun n => f (.newssa n))
    (fun n => f (.arg n)) (fun n => f (.glob n)) (fun n => f (.sym n)) (fun n => f (.lit n))
    (fun n => f (.quot n)) (fun h _ ih => expr h ih) (fun l => f (.goto l)) (fun _ _ ih => gin ih)
    (fun _ ih => opt ih.1) (fun _ _ ih => opt ih.1) (fun n => f (.newvar n)) (fun _ _ ih => phi ih)
    (fun _ ih => phic ih) (fun _ ih => opt ih.1) (fun _ _ ih => pi ih)
    (fun _ ih => ih) (none', skip) (fun _ ih => (ih, cons ih)) (fun _ ih => ih)
    nil (fun _ _ h t => cons h t) nil (fun _ _ h t => h.2 t) v)

/-- Proof by the recursor of `IRV`. -/
theorem irv_ind {P : IRV → Prop} {PL : List IRV → Prop} {PO : List (Option IRV) → Prop}
    (atom : ∀ v, (∀ h a, v ≠ .expr h a) → (∀ c d, v ≠ .gotoifnot c d) → (∀ o, v ≠ .ret o) →
      (∀ c o, v ≠ .enter c o) → (∀ e a, v ≠ .phi e a) → (∀ a, v ≠ .phic a) → (∀ o, v ≠ .upsilon o) →
      (∀ w t, v ≠ .pinode w t) → P v)
    (expr : ∀ h l, PL l → P (.expr h ⟨l⟩)) (gin : ∀ c d, P c → P (.gotoifnot c d))
    (ret0 : P (.ret none)) (ret : ∀ v, P v → P (.ret (some v)))
    (enter0 : ∀ c, P (.enter c none)) (enter : ∀ c v, P v → P (.enter c (some v)))
    (phi : ∀ e l, PO l → P (.phi e ⟨l⟩)) (phic : ∀ l, PO l → P (.phic ⟨l⟩))
    (ups0 : P (.upsilon none)) (ups : ∀ v, P v → P (.upsilon (some v)))
    (pi : ∀ v t, P v → P (.pinode v t))
    (nil : PL []) (cons : ∀ v l, P v → PL l → PL (v :: l))
    (onil : PO []) (onone : ∀ l, PO l → PO (none :: l)) (ocons : ∀ v l, P v → PO l → PO (some v :: l))
    (v : IRV) : P v :=
  IRV.rec (motive_1 := P) (motive_2 := fun a => PL a.toList)
    (motive_3 := fun o => match o with | none => True | some v => P v)
    (motive_4 := fun a => PO a.toList) (motive_5 := PL) (motive_6 := PO)
    (atom _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
    (atom _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
    (fun _ => atom _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
    (fun _ => atom _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
    (fun _ => atom _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
    (fun _ => atom _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
    (fun _ => atom _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
    (fun _ => atom _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
    (fun _ => atom _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
    (fun _ => atom _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
    (fun h a ih => expr h a.toList ih)
    (fun _ => atom _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
    (fun c d ih => gin c d ih)
    (fun o ih => match o, ih with | none, _ => ret0 | some v, ih => ret v ih)
    (fun c o ih => match o, ih with | none, _ => enter0 c | some v, ih => enter c v ih)
    (fun _ => atom _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
    (fun e a ih => phi e a.toList ih) (fun a ih => phic a.toList ih)
    (fun o ih => match o, ih with | none, _ => ups0 | some v, ih => ups v ih)
    (fun v t ih => pi v t ih) (fun _ ih => ih) trivial (fun _ ih => ih) (fun _ ih => ih)
    nil (fun v l h t => cons v l h t) onil
    (fun o l h t => match o, h with | none, _ => onone l t | some v, h => ocons v l h t) v

noncomputable def ssaOpsF : IRV → List Int :=
  irvRec (fun v => match v with | .ssa n => [n] | _ => [])
    (fun _ l => l) (fun r => r) (fun r => r) (fun _ => []) (fun l => l) [] (fun r l => lapp r l) (fun l => l) []
    (fun r => r)

@[kfast] theorem ssaOps_fast : ssaOps = ssaOpsF := by
  funext v
  induction v using irv_ind (PL := fun l => ssaOpsList l = ssaOpsF (.expr "" ⟨l⟩))
    (PO := fun l => ssaOpsOpts l = ssaOpsF (.phic ⟨l⟩)) with
  | atom v h1 h2 h3 h4 h5 h6 h7 h8 => cases v <;> first | rfl | (simp at *)
  | expr h l ih => rw [ssaOps, ih]; rfl
  | gin c d ih => rw [ssaOps, ih]; rfl
  | ret0 => rfl
  | ret v ih => rw [ssaOps, ih]; rfl
  | enter0 => rfl
  | enter c v ih => rw [ssaOps, ih]; rfl
  | phi e l ih => rfl
  | phic l ih => rw [ssaOps, ih]
  | ups0 => rfl
  | ups v ih => rw [ssaOps, ih]; rfl
  | pi v t ih => rw [ssaOps, ih]; rfl
  | nil => rfl
  | cons v l h t => rw [ssaOpsList, h, t, append_eq]; rfl
  | onil => rfl
  | onone l h => rw [ssaOpsOpts, h]; rfl
  | ocons v l h t => rw [ssaOpsOpts, h, t, append_eq]; rfl

noncomputable def irvMentionsF (t : Int) : IRV → Bool :=
  irvRec (fun v => match v with | .ssa n => ibeq n t | _ => false)
    (fun _ l => l) (fun r => r) (fun r => r) (fun l => l) (fun l => l) false (fun r l => cond' r true l) (fun l => l) false
    (fun r => r)

@[kfast] theorem irvMentions_fast (t : Int) : irvMentions t = irvMentionsF t := by
  funext v
  induction v using irv_ind (PL := fun l => mentionsList t l = irvMentionsF t (.expr "" ⟨l⟩))
    (PO := fun l => mentionsOpts t l = irvMentionsF t (.phic ⟨l⟩)) with
  | atom v h1 h2 h3 h4 h5 h6 h7 h8 => cases v <;> first | rfl | (simp at *; done) | (rw [irvMentions, beq_int]; rfl)
  | expr h l ih => rw [irvMentions, ih]; rfl
  | gin c d ih => rw [irvMentions, ih]; rfl
  | ret0 => rfl
  | ret v ih => rw [irvMentions, ih]; rfl
  | enter0 => rfl
  | enter c v ih => rw [irvMentions, ih]; rfl
  | phi e l ih => rw [irvMentions, ih]; rfl
  | phic l ih => rw [irvMentions, ih]
  | ups0 => rfl
  | ups v ih => rw [irvMentions, ih]; rfl
  | pi v t ih => rw [irvMentions, ih]; rfl
  | nil => rfl
  | cons v l h t => rw [mentionsList, h, t, or_eq]; rfl
  | onil => rfl
  | onone l h => rw [mentionsOpts, h]; rfl
  | ocons v l h t => rw [mentionsOpts, h, t, or_eq]; rfl

noncomputable def tmBeqF : Tm → Tm → Bool :=
  Tm.rec (motive := fun _ => Tm → Bool)
    (fun x t => Tm.rec (motive := fun _ => Bool) (fun y => x == y) (fun _ => false) (fun _ _ _ _ => false) t)
    (fun n t => Tm.rec (motive := fun _ => Bool) (fun _ => false) (fun m => ibeq n m) (fun _ _ _ _ => false) t)
    (fun _ _ hf hx t => Tm.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => false)
      (fun g y _ _ => cond' (hf g) (hx y) false) t)
theorem tmBeq_eq (a b : Tm) : instBEqTm.beq a b = tmBeqF a b := by
  induction a generalizing b with
  | s x => cases b <;> rfl
  | a n => cases b <;> first | rfl | (simp only [instBEqTm.beq, beq_int]; rfl)
  | app f x hf hx => cases b <;> first | rfl | (simp only [instBEqTm.beq, hf, hx, and_eq]; rfl)
@[kfast] theorem tmBeq_fast (a b : Tm) : (a == b) = tmBeqF a b := tmBeq_eq a b
end JuliaLean.Proofs.Compiler.src.ssair.slot2ssa

open JuliaLean.Proofs.Compiler.src.ssair.slot2ssa

@[kfast] theorem defvBeq (a b : DefV) : (a == b) = instBEqDefV.beq a b := rfl
kernel_fast instBEqDefV.beq
kernel_fast allPats predsOf succsOf slice3b
kernel_fast termFor patStmts defIn ssaCase readsAssigned Place.before blockOf stmtPlace nodePlace
  defPlace domUse ssaPropsOK
kernel_fast boolTm stop evalAtom evalRhs setSsa execStmt blockInsts splitPhis evalPhis execList
  runBlocks stuckTm runIR sameOutcome oracles semFuel slot2regParts domsortSemOK constructSemOK
  argEntryOK ssaOK semOK
kernel_fast inDF dfSet idfDef sameSet nodupInt patDefs patUses patLists blockOfStmt ueUse hasDef
  liveDef mkSCFG reachableBlocks perms idfOK prunedOK
kernel_fast inputOK bothOK bothOKPart newNodeUsed phisUsed juliaSuccChoices juliaCFGs cfg3
kernel_fast isHeap pairLt isortPair samePerm heapInputs tagged heapOK
kernel_fast catchLoopCase catchLoopLive catchLoopIROK catchLoopOK
