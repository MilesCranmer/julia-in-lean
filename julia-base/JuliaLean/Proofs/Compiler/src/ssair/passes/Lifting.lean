import JuliaLean.Proofs.Compiler.src.ssair.passes.Run

/-!
Properties of `sroa_pass!` for immutable values and of `adce_pass!`: what the IR does before and
after, for every IR (`SroaKeepsRuns`, refuted) and for a family of small IR (kernel evaluation).

`swap = true` is `lift_comparison_leaves!` with one change: it calls `finish_phi_nest!` before it
replaces the comparison. `swap = false` is the pinned code.
-/

namespace JuliaLean.Proofs.Compiler.src.ssair.passes.Lifting

open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR
open JuliaLean.Compiler.Optimize hiding Stmt
open JuliaLean.Compiler.ssair.passes.Immutable
open JuliaLean.Compiler.ssair.passes.Mutable (fNew fGetfield fIsdefined)
open JuliaLean.Compiler.ssair.passes.Adce (adcePass adceBody)
open JuliaLean.Proofs.Compiler.src.ssair.IncrementalCompact (wellFormed flatten ordered exact)
open JuliaLean.Proofs.Compiler.src.ssair.passes.Run

/-- A statement that can be deleted if nothing uses it. -/
def pure' (s : Stmt) (t : Ty) : Inst := ⟨s, t, IR_FLAGS_REMOVABLE, 0⟩
def stmt (s : Stmt) (t : Ty := .any) : Inst := ⟨s, t, 0, 0⟩
def int (n : Int) : Opnd := .lit (.int n)
def null : Opnd := .lit .nothing
def maybeInt : Ty := .union 5

/-- `x = 1; while true; x = f(x); obs(x); ask() && return; end`, where `f` is a comparison. `x` is
statement 2 in `args`. -/
def loopOf (f : Int) (args : List Opnd) : IRCode := build [] [
  ([stmt .nothing .nothing], [2]),
  ([pure' (.phi [1, 2] [some (int 1), some (.ssa 3)]) (.union 6),
    pure' (.expr f args) .bool,
    stmt (.expr 1 [.ssa 3]),
    stmt (.expr 2 []) .bool,
    stmt (.gotoifnot (.ssa 5) 2)], [2, 3]),
  ([stmt (.ret (some null))], [])]

/-- `loopOf` for `x = x isa Bool` -/
def loopIR : IRCode := loopOf (fIsa + 2) [.ssa 2]

/-- `ifelse(c, Pr(x, 2), Pr(x)).b` -/
def undefIR : IRCode := build [.any, .bool] [
  ([pure' (.expr fNew [.arg 1, int 2]) .str,
    pure' (.expr fNew [.arg 1]) .str,
    pure' (.expr fIfelse [.arg 2, .ssa 1, .ssa 2]) .str,
    stmt (.expr fGetfield [.ssa 3, int 2]),
    stmt (.ret (some (.ssa 4)))], [])]

/-- A loop where `x` gets the last `y` through a φ-node with one edge. -/
def singleIR : IRCode := build [] [
  ([stmt .nothing .nothing], [2]),
  ([pure' (.phi [1, 3] [some (int 1), some null]) maybeInt,
    pure' (.phi [1, 3] [some null, some (.ssa 8)]) maybeInt,
    pure' (.expr fEgal [.ssa 2, null]) .bool,
    pure' (.expr fEgal [.ssa 3, null]) .bool,
    stmt (.expr 1 [.ssa 4, .ssa 5]),
    stmt (.goto 3)], [3]),
  ([pure' (.phi [2] [some (.ssa 2)]) (.union 7),
    stmt (.expr 2 []) .bool,
    stmt (.gotoifnot (.ssa 9) 2)], [2, 4]),
  ([stmt (.ret (some null))], [])]

/-! ## The family of the bounded checks -/

/-- Where two values meet. The use of `x` comes after. -/
inductive Shape where
  /-- `if c; x = a; else x = b; end` -/
  | diamond
  /-- `x = Core.ifelse(c, a, b)` -/
  | ifelse
  /-- `x = a; while true; use(x); ask() || break; x = b; end` -/
  | loop
  /-- `loop`, where the use reads the `x` of the last turn, or `nothing` in the first turn. `b` goes
  through a π-node. -/
  | nested
  deriving DecidableEq, Repr

/-- How the value `x` is used. The use starts at statement `k`. -/
inductive Use where
  | fields
  | tests
  deriving DecidableEq, Repr

def useOf (u : Use) (x : Opnd) (k : Int) : List Inst := match u with
  | .fields => [pure' (.expr fGetfield [x, int 1]) .any, stmt (.expr fGetfield [x, int 2]),
      stmt (.expr 1 [.ssa k, .ssa (k + 1)])]
  | .tests => [pure' (.expr fEgal [x, null]) .bool, pure' (.expr (fIsa + 32) [x]) .bool,
      stmt (.expr 1 [.ssa k, .ssa (k + 1)])]

/-- The values that meet: a full `Pr`, one without its second field, a constant, and `nothing`. The
first two hold `v`. In a loop this is what the use read in this turn. -/
def leaf (v : Opnd) : Fin 4 → Inst
  | 0 => pure' (.expr fNew [v, int 2]) .str
  | 1 => pure' (.expr fNew [v]) .str
  | 2 => pure' (.pi (.lit (.pr .nothing (.bool true))) .str) .str
  | 3 => pure' (.pi null maybePr) maybePr
where maybePr := .union 33

def mkIR (s : Shape) (u : Use) (a b : Fin 4) : IRCode :=
  let t := if u == .fields then .str else .union 33
  let phi := fun edges (values : List Opnd) => pure' (.phi edges (values.map some)) t
  match s with
  | .diamond => build [.any, .bool] [
      ([stmt (.gotoifnot (.arg 2) 3)], [3, 2]),
      ([leaf (.arg 1) a, stmt (.goto 4)], [4]),
      ([leaf (.arg 1) b], [4]),
      (phi [2, 3] [.ssa 2, .ssa 4] :: useOf u (.ssa 5) 6 ++ [stmt (.ret (some (.ssa 5)))], [])]
  | .ifelse => build [.any, .bool] [
      ([leaf (.arg 1) a, leaf (.arg 1) b, pure' (.expr fIfelse [.arg 2, .ssa 1, .ssa 2]) t] ++
        useOf u (.ssa 3) 4 ++ [stmt (.ret (some null))], [])]
  | .loop => build [.any, .bool] [
      ([leaf (.arg 1) a], [2]),
      (phi [1, 3] [.ssa 1, .ssa 8] :: useOf u (.ssa 2) 3 ++
        [stmt (.expr 2 []) .bool, stmt (.gotoifnot (.ssa 6) 4)], [4, 3]),
      ([leaf (.ssa 3) b, stmt (.goto 2)], [2]),
      ([stmt (.ret (some null))], [])]
  | .nested => build [.any, .bool] [
      ([leaf (.arg 1) a], [2]),
      ([phi [1, 3] [.ssa 1, .ssa 10], phi [1, 3] [null, .ssa 2]] ++ useOf u (.ssa 3) 4 ++
        [stmt (.expr 2 []) .bool, stmt (.gotoifnot (.ssa 7) 4)], [4, 3]),
      ([leaf (.ssa 4) b, pure' (.pi (.ssa 9) .any) .any, stmt (.goto 2)], [2]),
      ([stmt (.ret (some null))], [])]

/-- The cases: both uses, where `fields` needs that both values are a `Pr`. -/
def cases : List (Shape × Use × Fin 4 × Fin 4) :=
  [Shape.diamond, .ifelse, .loop, .nested].flatMap fun s => [Use.fields, .tests].flatMap fun u =>
    [0, 1, 2, 3].flatMap fun a => ([0, 1, 2, 3].filter fun b =>
      u == .tests || (s != .nested && a != 3 && b != 3)).map fun b => (s, u, a, b)

/-- The arguments and answers of the runs that are compared. -/
def inputs : List (List Val × List Val) :=
  let t := Val.lit (.bool true); let f := Val.lit (.bool false)
  [true, false].flatMap fun c => [[t, t, t, t, t, f], [t, f]].map fun ans =>
    ([.lit (.int 5), .lit (.bool c)], ans)

/-- Both do the same on all `inputs`, and `a` does not use undefined values. -/
def sameRuns (a b : IRCode) : Bool :=
  inputs.all fun (args, ans) => let r := run a args ans 9; definedRun r && r == run b args ans 9

def okAnd {α : Type} (x : JM α) (p : α → Bool) : Bool := match x with | .ok a => p a | .error _ => false

/-- `a = d ? nothing : Pr(1, 2); b = ifelse(c, a, Pr(1, 3)); b === nothing || use(b.b)` -/
def undefPhiIR : IRCode := build [.bool, .bool] [
  ([stmt (.gotoifnot (.arg 1) 3)], [3, 2]),
  ([stmt (.goto 4)], [4]),
  ([pure' (.expr fNew [int 1, int 2]) .str], [4]),
  ([pure' (.phi [2, 3] [some null, some (.ssa 3)]) (.union 33),
    pure' (.expr fNew [int 1, int 3]) .str,
    pure' (.expr fIfelse [.arg 2, .ssa 4, .ssa 5]) (.union 33),
    pure' (.expr fEgal [.ssa 6, null]) .bool,
    stmt (.gotoifnot (.ssa 7) 6)], [6, 5]),
  ([stmt (.ret (some null))], []),
  ([pure' (.pi (.ssa 6) .str) .str,
    stmt (.expr fGetfield [.ssa 10, int 2]),
    stmt (.ret (some (.ssa 11)))], [])]

def valid (ir : IRCode) := wellFormed (flatten ir) && ordered (flatten ir)

/-- The family, and loops where a comparison uses its own last result. -/
def family : List IRCode := (cases.map fun (s, u, a, b) => mkIR s u a b) ++
  [loopIR, loopOf (fIsa + 4) [.ssa 2], loopOf fEgal [.ssa 2, .lit (.bool false)], loopOf fEgal [int 1, .ssa 2]]

/-- `x` gives IR that does the same as `ir`, or an assertion fails, which leaves `ir` as it was. -/
def keeps (ir : IRCode) (x : JM IRCode) : Bool := match x with
  | .ok out => sameRuns ir out
  | .error e => e == "julia:AssertionError"

def sroaThen (ir : IRCode) (swap : Bool) : JM IRCode := do compact! (← sroaPass ir swap)
def adceThen (ir : IRCode) : JM IRCode := do compact! (← adcePass ir).1 true

/-- The use counts are exact after the loop of `sroa_pass!`, and at the end of `adce_pass!`. -/
def sroaExact (ir : IRCode) (swap : Bool) : JM Bool := do
  let c ← Compact.new ir
  let domtree ← constructDomtree (SCFG.domBlocks ir.cfg)
  let n := ir.stmts.size + 1
  return exact (← (sroaLoop swap domtree (4 * n * n) {}).run c).2
def adceExact (ir : IRCode) : JM Bool := do
  let c ← Compact.new ir true
  return exact (← (adceBody.run { phiUses := Array.replicate ir.stmts.size 0 }).run c).2

/-- A second run of `f` gives the same statements. -/
def twice (f : IRCode → JM IRCode) (ir : IRCode) : JM Bool := do
  let a ← compact! (← f ir) true
  return decide ((← f a).stmts.toList = a.stmts.toList)

/-- `x` is `true`, or an assertion fails. -/
def yes (x : JM Bool) : Bool := match x with | .ok b => b | .error e => e == "julia:AssertionError"

/-! ## Every IR -/

/-- `sroa_pass!` keeps what the IR does, for IR that uses no undefined value on the run. -/
def SroaKeeps (swap : Bool) : Prop := ∀ (ir : IRCode) (args ans : List Val) (n : Nat) (out : IRCode),
  valid ir = true → sroaThen ir swap = .ok out → definedRun (run ir args ans n) = true →
    run out args ans n = run ir args ans n
def SroaKeepsRuns : Prop := SroaKeeps false
def SroaKeepsRunsSwapped : Prop := SroaKeeps true

/-- With the change, no `Core.ifelse` in the result evaluates an undefined value, if none does in `ir`. -/
def SroaIfelseDefined : Prop := ∀ (ir : IRCode) (args ans : List Val) (n : Nat) (out : IRCode),
  valid ir = true → sroaThen ir true = .ok out → definedRun (run ir args ans n true) = true →
    definedRun (run out args ans n true) = true

/-- No assertion of `sroa_pass!` fails. -/
def SroaNoAssertion : Prop := ∀ ir, valid ir = true → sroaPass ir ≠ .error "julia:AssertionError"

/-- The same for IR without `Core.ifelse`. -/
def SroaNoAssertionPhi : Prop := ∀ ir, valid ir = true →
  (∀ i ∈ ir.stmts.toList, ∀ args, i.stmt ≠ .expr fIfelse args) → sroaPass ir ≠ .error "julia:AssertionError"

/-- `adce_pass!` keeps what the IR does. The input has no `typeassert`: `adce_pass!` needs them in the
form that `sroa_pass!` gives them. -/
def AdceKeepsRuns : Prop := ∀ (ir : IRCode) (args ans : List Val) (n : Nat) (out : IRCode),
  valid ir = true → (∀ i ∈ ir.stmts.toList, ∀ f args, i.stmt = .expr f args → f < fTypeassert) →
    adceThen ir = .ok out → definedRun (run ir args ans n) = true → run out args ans n = run ir args ans n

theorem sroaKeepsRuns_refuted : ¬ SroaKeepsRuns := by
  intro h
  let ans : List Val := [.lit .nothing, .lit (.bool false), .lit .nothing, .lit (.bool true)]
  have hv : valid loopIR = true := by decide +kernel
  have hd : definedRun (run loopIR [] ans 5) = true := by decide +kernel
  have hw : okAnd (sroaThen loopIR false) (fun out => run out [] ans 5 != run loopIR [] ans 5) = true := by
    decide +kernel
  match hs : sroaThen loopIR false with
  | .ok out =>
    rw [hs] at hw
    exact absurd (h loopIR [] ans 5 out hv hs hd) (by simpa [okAnd] using hw)
  | .error e => rw [hs] at hw; exact absurd hw (by simp [okAnd])

theorem sroaIfelseDefined_refuted : ¬ SroaIfelseDefined := by
  intro h
  let args : List Val := [.lit (.bool true), .lit (.bool false)]
  have hv : valid undefPhiIR = true := by decide +kernel
  have hd : definedRun (run undefPhiIR args [] 5 true) = true := by decide +kernel
  have hw : okAnd (sroaThen undefPhiIR true) (fun out => !definedRun (run out args [] 5 true)) = true := by
    decide +kernel
  match hs : sroaThen undefPhiIR true with
  | .ok out =>
    rw [hs] at hw
    have := h undefPhiIR args [] 5 out hv hs hd
    simp [okAnd, this] at hw
  | .error e => rw [hs] at hw; exact absurd hw (by simp [okAnd])

def failsAssert (x : JM IRCode) : Bool := match x with | .error e => e == "julia:AssertionError" | _ => false

theorem of_failsAssert {x : JM IRCode} (h : failsAssert x = true) : x = .error "julia:AssertionError" := by
  match x with
  | .error e => rw [beq_iff_eq.mp h]
  | .ok _ => exact absurd h (by simp [failsAssert])

theorem sroaNoAssertion_refuted : ¬ SroaNoAssertion := fun h =>
  h undefIR (by decide +kernel) (of_failsAssert (by decide +kernel))

def isIfelse (i : Inst) : Bool := match i.stmt with | .expr f _ => f == fIfelse | _ => false

theorem sroaNoAssertionPhi_refuted : ¬ SroaNoAssertionPhi := by
  intro h
  refine h singleIR (by decide +kernel) ?_ (of_failsAssert (by decide +kernel))
  have ha : singleIR.stmts.toList.all (fun i => !isIfelse i) = true := by decide +kernel
  intro i hi args e
  have := List.all_eq_true.mp ha i hi
  simp [isIfelse, e] at this

/-! ## Cycles of φ-nodes -/

/-- `a, b = 1, _1; while ask(); a, b = b, a; end; return used ? a : nothing` -/
def cycleIR (used : Bool) : IRCode := build [.any] [
  ([stmt .nothing .nothing], [2]),
  ([pure' (.phi [1, 2] [some (int 1), some (.ssa 3)]) .any,
    pure' (.phi [1, 2] [some (.arg 1), some (.ssa 2)]) .any,
    stmt (.expr 2 []) .bool,
    stmt (.gotoifnot (.ssa 4) 2)], [2, 3]),
  ([stmt (.ret (some (if used then .ssa 2 else null)))], [])]

def phiCount (ir : IRCode) : Nat := (ir.stmts.toList.filter (·.stmt.isPhi)).length

/-- `adce_pass!` deletes a cycle of φ-nodes that nothing else uses, and keeps one that a `return` uses. -/
def PhiCycles : Prop :=
  okAnd (adceThen (cycleIR false)) (phiCount · == 0) = true ∧ okAnd (adceThen (cycleIR true)) (phiCount · == 2) = true

theorem phiCycles : PhiCycles := ⟨by decide +kernel, by decide +kernel⟩

end JuliaLean.Proofs.Compiler.src.ssair.passes.Lifting
