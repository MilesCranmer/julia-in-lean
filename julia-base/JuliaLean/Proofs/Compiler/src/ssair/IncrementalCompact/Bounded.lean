import JuliaLean.Proofs.Compiler.src.ssair.IncrementalCompact.Family

/-! The bounded properties of `IncrementalCompact`, by kernel evaluation, and the refuted ones. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.IncrementalCompact

open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR

/-- The CFGs of the 3-block checks: every way in which three blocks can end, without a jump to
block 1. -/
def shapes : List (List End) := ends 3 2

/-- Four 3-block CFGs for the checks with a new node: a diamond, a loop, and two branches with a
known condition. -/
def newShapes : List (List End) :=
  [[.branch none 3, .goto 3, .ret], [.goto 2, .branch none 2, .ret],
   [.branch (some true) 3, .goto 3, .ret], [.branch (some false) 3, .goto 3, .ret]]

def newIRs : List IRCode := (newShapes.map (mkIR .pred)).flatMap withNews

/-- `compact!` without CFG transforms is right. -/
def PlainSmall : Prop := ∀ es ∈ shapes, plainOK (mkIR .pred es) = true

/-- `compact!` with CFG transforms is right, or throws where `kill_edge!` comes to a dead block
twice. -/
def TransformSmall : Prop := ∀ es ∈ shapes, (transformOK (mkIR .pred es) || deadTwice es) = true

/-- `compact!` with CFG transforms loses and invents no edge. -/
def EdgesSmall : Prop := ∀ es ∈ shapes, (edgesOK es || deadTwice es) = true

/-- New nodes get to their places. -/
def NewNodesSmall : Prop :=
  (∀ ir ∈ newIRs, plainOK ir = true) ∧ ∀ ir ∈ newIRs, transformOK ir = true

/-- A second `compact!` of the result of two rounds changes nothing. -/
def TwiceSmall : Prop :=
  ∀ es ∈ shapes, okAnd (compact! (mkIR .entry es)) twiceOK = true

theorem all_of_chunks {α : Type} {l : List α} {p : α → Bool} (n : Nat)
    (h₁ : (l.take n).all p = true) (h₂ : (l.drop n).all p = true) : ∀ a ∈ l, p a = true := by
  intro a ha
  rw [← List.take_append_drop n l] at ha
  rcases List.mem_append.mp ha with h | h
  · exact List.all_eq_true.mp h₁ a h
  · exact List.all_eq_true.mp h₂ a h

theorem plain_1 : (shapes.take 54).all (fun es => plainOK (mkIR .pred es)) = true := by decide +kernel
theorem plain_2 : (shapes.drop 54).all (fun es => plainOK (mkIR .pred es)) = true := by decide +kernel
theorem plainSmall : PlainSmall := all_of_chunks 54 plain_1 plain_2

theorem transform_1 :
    (shapes.take 54).all (fun es => transformOK (mkIR .pred es) || deadTwice es) = true := by decide +kernel
theorem transform_2 :
    (shapes.drop 54).all (fun es => transformOK (mkIR .pred es) || deadTwice es) = true := by decide +kernel
theorem transformSmall : TransformSmall := all_of_chunks 54 transform_1 transform_2

theorem edgesSmall : EdgesSmall := by
  have h : shapes.all (fun es => edgesOK es || deadTwice es) = true := by decide +kernel
  exact List.all_eq_true.mp h

theorem newNodes_1 : (newIRs.take 35).all plainOK = true := by decide +kernel
theorem newNodes_2 : (newIRs.drop 35).all plainOK = true := by decide +kernel
theorem newNodes_3 : (newIRs.take 35).all transformOK = true := by decide +kernel
theorem newNodes_4 : (newIRs.drop 35).all transformOK = true := by decide +kernel
theorem newNodesSmall : NewNodesSmall :=
  ⟨all_of_chunks 35 newNodes_1 newNodes_2, all_of_chunks 35 newNodes_3 newNodes_4⟩

theorem twice_1 :
    (shapes.take 54).all (fun es => okAnd (compact! (mkIR .entry es)) twiceOK) = true := by decide +kernel
theorem twice_2 :
    (shapes.drop 54).all (fun es => okAnd (compact! (mkIR .entry es)) twiceOK) = true := by decide +kernel
theorem twiceSmall : TwiceSmall := all_of_chunks 54 twice_1 twice_2

/-! ## Refuted -/

/-- IR that `verify_ir` accepts, with the blocks in an order that compaction can handle. -/
def Valid (ir : IRCode) : Prop := wellFormed (flatten ir) = true ∧ ordered (flatten ir) = true

/-- `compact!` with CFG transforms does not change what the IR does. -/
def TransformKeepsRuns : Prop :=
  ∀ ir out, Valid ir → compact! ir true = .ok out → sameRuns 2 4 ir out = true

/-- `compact!` with CFG transforms does not throw. -/
def TransformReturns : Prop := ∀ ir, Valid ir → okAnd (compact! ir true) (fun _ => true) = true

/-- The use counts are exact after every step of `compact!` with CFG transforms. -/
def TransformCounts : Prop :=
  ∀ ir counts out, Valid ir → runExact ir true = .ok (counts, out) → counts = true

/-- `compact!` gives well formed IR. -/
def PlainWellFormed : Prop :=
  ∀ ir out, Valid ir → compact! ir = .ok out → wellFormed out = true

theorem of_okAnd_false {α : Type} {x : JM α} {p : α → Bool} (h : ∀ a, x = .ok a → p a = true)
    (ok : okAnd x (fun _ => true) = true) (bad : okAnd x p = false) : False := by
  cases x with
  | error e => simp [okAnd] at ok
  | ok a => simp [okAnd, h a rfl] at bad

/-- A loop whose header is block 1. The φ-node has the value 0 for the function entry. -/
def entryLoop : IRCode := mkIR .pred [.branch none 1, .ret]

theorem transformKeepsRuns_refuted : ¬ TransformKeepsRuns := fun h =>
  of_okAnd_false (fun out => h entryLoop out ⟨by decide +kernel, by decide +kernel⟩)
    (by decide +kernel) (by decide +kernel)

/-- Block 1 always goes to 3. The dead block 2 is a loop. -/
def deadLoop : IRCode := mkIR .pred [.branch (some false) 3, .branch none 2, .ret]

theorem transformReturns_refuted : ¬ TransformReturns := fun h =>
  absurd (h deadLoop ⟨by decide +kernel, by decide +kernel⟩) (by decide +kernel)

/-- The back edge of block 2 is never taken, and its φ entry uses a value of block 1. -/
def deadBackEdge : IRCode := mkIR .entry [.goto 2, .branch (some true) 2, .ret]

theorem transformCounts_refuted : ¬ TransformCounts := fun h =>
  of_okAnd_false (p := (·.1)) (fun (c, out) => h deadBackEdge c out ⟨by decide +kernel, by decide +kernel⟩)
    (by decide +kernel) (by decide +kernel)

/-- A loop φ-node (statement 2) that uses, over the back edge, the new node attached after it. -/
def attachAfterPhi : IRCode :=
  { stmts := #[⟨.goto 2, .any, 0, 0⟩, ⟨.phi [1, 2] [some (.lit (.int 1)), some (.ssa 6)], .any, 0, 0⟩,
      ⟨.expr 10 [.ssa 2], .any, 0, 0⟩, ⟨.gotoifnot (.arg 2) 2, .any, 0, 0⟩, ⟨.ret (some (.ssa 2)), .any, 0, 0⟩]
    argtypes := #[.any, .bool, .int]
    cfg := ⟨#[⟨1, 1, #[0], #[2]⟩, ⟨2, 4, #[1, 2], #[2, 3]⟩, ⟨5, 5, #[2], #[]⟩], #[2, 5]⟩
    newNodes := #[⟨⟨.expr 30 [.ssa 2], .any, 0, 0⟩, ⟨2, true⟩⟩] }

theorem plainWellFormed_refuted : ¬ PlainWellFormed := fun h =>
  of_okAnd_false (fun out => h attachAfterPhi out ⟨by decide +kernel, by decide +kernel⟩)
    (by decide +kernel) (by decide +kernel)

end JuliaLean.Proofs.Compiler.src.ssair.IncrementalCompact
