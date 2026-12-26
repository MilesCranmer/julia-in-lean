import JuliaLean.Compiler.src.inferencestate

/-!
The current handler and the current exception of a statement, defined by the paths that lead to
it. Nothing here uses the algorithm of `ComputeTryCatch`.

A path state is a statement with two stacks of `:enter` statements, innermost first: the handlers
that are active, and the caught exceptions. `Step` is one step of control flow.
-/

namespace JuliaLean.Proofs.Compiler.src.inferencestate

open JuliaLean.Compiler.ssair JuliaLean.Compiler.inferencestate

/-- `a[i]`, 1-based, or `none` out of range. -/
def at? {α : Type} (a : Array α) (i : Int) : Option α :=
  if 1 ≤ i then a[(i - 1).toNat]? else none

/-- The first statement of a jump target: the statement itself, or that of the block. -/
def startOf (bbs : Option (Array TCBlock)) (l : Int) : Option Int :=
  match bbs with
  | none => some l
  | some bs => (at? bs l).map (·.first)

/-- Control flow never goes on from `pc` to the next statement: `pc` ends a block without
successors, such as one that ends with a call that throws. -/
def Stops (bbs : Option (Array TCBlock)) (pc : Int) : Prop :=
  ∃ bs b B, bbs = some bs ∧ at? bs b = some B ∧ B.last = pc ∧ B.noSuccs = true

/-- Whether a token of `:leave` is an `:enter` that is still there. -/
def isLiveToken (code : Array TCStmt) : Option Int → Bool
  | none => false
  | some t => match at? code t with
    | some (.enter _) => true
    | _ => false

/-- The number of handlers `:leave` ends. -/
def liveTokens (code : Array TCStmt) (args : List (Option Int)) : Nat :=
  (args.filter (isLiveToken code)).length

/-- A point on a path: the statement, the active handlers and the caught exceptions, innermost
first. Both stacks hold the `:enter` statements. -/
structure PathState where
  pc : Int
  handlers : List Int
  exceptions : List Int

/-- One step of control flow. -/
inductive Step (code : Array TCStmt) (bbs : Option (Array TCBlock)) : PathState → PathState → Prop
  | goto {pc h e l t} : at? code pc = some (.goto l) → startOf bbs l = some t →
      Step code bbs ⟨pc, h, e⟩ ⟨t, h, e⟩
  | branch {pc h e l t} : at? code pc = some (.gotoIfNot l) → startOf bbs l = some t →
      Step code bbs ⟨pc, h, e⟩ ⟨t, h, e⟩
  | noBranch {pc h e l} : at? code pc = some (.gotoIfNot l) → ¬ Stops bbs pc →
      Step code bbs ⟨pc, h, e⟩ ⟨pc + 1, h, e⟩
  /-- Into the `try` block: the `:enter` is the innermost handler. -/
  | enterTry {pc h e c} : at? code pc = some (.enter c) → ¬ Stops bbs pc →
      Step code bbs ⟨pc, h, e⟩ ⟨pc + 1, pc :: h, e⟩
  /-- Into the `catch` block: the handler is gone, and its exception is the current one. -/
  | enterCatch {pc h e c t} : at? code pc = some (.enter c) → c ≠ 0 → startOf bbs c = some t →
      Step code bbs ⟨pc, h, e⟩ ⟨t, h, pc :: e⟩
  | leave {pc h e args} : at? code pc = some (.leave args) → ¬ Stops bbs pc →
      liveTokens code args ≤ h.length →
      Step code bbs ⟨pc, h, e⟩ ⟨pc + 1, h.drop (liveTokens code args), e⟩
  /-- Restore the exceptions to what they were at the `:enter` `tok`. -/
  | popException {pc h tok e₁ e₂} : at? code pc = some (.popException tok) → ¬ Stops bbs pc →
      Step code bbs ⟨pc, h, e₁ ++ tok :: e₂⟩ ⟨pc + 1, h, e₂⟩
  | nothing {pc h e} : at? code pc = some .nothing → ¬ Stops bbs pc →
      Step code bbs ⟨pc, h, e⟩ ⟨pc + 1, h, e⟩
  | other {pc h e} : at? code pc = some .other → ¬ Stops bbs pc →
      Step code bbs ⟨pc, h, e⟩ ⟨pc + 1, h, e⟩

/-- The path states control flow reaches from the first statement. -/
inductive Reachable (code : Array TCStmt) (bbs : Option (Array TCBlock)) : PathState → Prop
  | start : Reachable code bbs ⟨1, [], []⟩
  | step {s s'} : Reachable code bbs s → Step code bbs s s' → Reachable code bbs s'

/-- Every `:enter` has its own `catch` block, which is not the `try` block of an `:enter` and not
the start of the code. The conditions include `:enter`s in dead code. -/
structure OwnBlocks (code : Array TCStmt) (bbs : Option (Array TCBlock)) : Prop where
  catch_ne_start : ∀ p c, at? code p = some (.enter c) → c ≠ 0 → startOf bbs c ≠ some 1
  catch_ne_try : ∀ p c t q d, at? code p = some (.enter c) → c ≠ 0 → startOf bbs c = some t →
    at? code q = some (.enter d) → t ≠ q + 1
  catch_inj : ∀ p c q d t, at? code p = some (.enter c) → c ≠ 0 → startOf bbs c = some t →
    at? code q = some (.enter d) → d ≠ 0 → startOf bbs d = some t → p = q

/-- With `bbs`, the blocks are consecutive ranges of statements that start at statement 1. -/
def BlocksOK (n : Nat) : Option (Array TCBlock) → Prop
  | none => True
  | some bs =>
    (∃ B, at? bs 1 = some B ∧ B.first = 1) ∧
    (∀ b B, at? bs b = some B → 1 ≤ B.first ∧ B.first ≤ B.last ∧ B.last ≤ n) ∧
    (∀ b B, at? bs b = some B → B.last < n →
      ∃ B', at? bs (b + 1) = some B' ∧ B'.first = B.last + 1) ∧
    (∀ b B b' B' pc, at? bs b = some B → at? bs b' = some B' → B.first ≤ pc → pc ≤ B.last →
      B'.first ≤ pc → pc ≤ B'.last → b = b')

/-- The innermost `:enter` of a stack is what the index `i` into `handlers` stands for; the index
0 stands for none. -/
def IsInnermost (handlers : Array Int) (i : Int) : List Int → Prop
  | [] => i = 0
  | k :: _ => i ≠ 0 ∧ at? handlers i = some k

/-- `:pop_exception` names a caught exception, on every path to it. -/
def PopsCaught (code : Array TCStmt) (bbs : Option (Array TCBlock)) : Prop :=
  ∀ pc h e tok, Reachable code bbs ⟨pc, h, e⟩ → at? code pc = some (.popException tok) → tok ∈ e

/-- `ComputeTryCatch` gives, at every statement and for every path to it, the innermost active
handler and the innermost caught exception. So all paths to a statement agree on them. This holds
for every input on which `ComputeTryCatch` returns, if each `:enter` has its own blocks and each
`:pop_exception` names a caught exception. -/
def HandlersMatchPaths : Prop :=
  ∀ (code : Array TCStmt) (bbs : Option (Array TCBlock)) (info : HandlerInfo),
    BlocksOK code.size bbs → OwnBlocks code bbs → PopsCaught code bbs →
    computeTryCatch code bbs = .ok (some info) →
    ∀ pc h e, Reachable code bbs ⟨pc, h, e⟩ → pc ≤ code.size →
      gethandler info pc = .ok h.head? ∧
      ∃ a b, at? info.handlerAt pc = some (a, b) ∧
        IsInnermost info.handlers a h ∧ IsInnermost info.handlers b e

/-- Code that lowering and the optimizer produce, in terms of its paths. -/
structure WellFormed (code : Array TCStmt) (bbs : Option (Array TCBlock)) : Prop where
  blocks : BlocksOK code.size bbs
  own : OwnBlocks code bbs
  /-- Every `:enter`, also in dead code, is followed by a statement and names a `catch` block. -/
  enter : ∀ pc c, at? code pc = some (.enter c) →
    pc + 1 ≤ code.size ∧ ¬ Stops bbs pc ∧
      (c ≠ 0 → ∃ t, startOf bbs c = some t ∧ 1 ≤ t ∧ t ≤ code.size)
  /-- Jumps go to a statement. -/
  jump : ∀ pc h e l, Reachable code bbs ⟨pc, h, e⟩ →
    at? code pc = some (.goto l) ∨ at? code pc = some (.gotoIfNot l) →
    ∃ t, startOf bbs l = some t ∧ 1 ≤ t ∧ t ≤ code.size
  /-- `:leave` ends handlers that are active, and its tokens are `:enter`s or deleted ones. -/
  leave : ∀ pc h e args, Reachable code bbs ⟨pc, h, e⟩ → at? code pc = some (.leave args) →
    liveTokens code args ≤ h.length ∧
      ∀ t, some t ∈ args → at? code t = some .nothing ∨ ∃ c, at? code t = some (.enter c)
  pop : PopsCaught code bbs
  /-- A value is returned outside of any `try` block. -/
  ret : ∀ pc h e, Reachable code bbs ⟨pc, h, e⟩ → at? code pc = some (.ret true) → h = []
  /-- All paths to a statement agree on the innermost handler and exception. -/
  agree : ∀ pc h e h' e', Reachable code bbs ⟨pc, h, e⟩ → Reachable code bbs ⟨pc, h', e'⟩ →
    h.head? = h'.head? ∧ e.head? = e'.head?

/-- `ComputeTryCatch` returns on well-formed code: no assertion fails and no index is out of
bounds, whatever the order in which it visits the statements. -/
def NoThrowOnWellFormed : Prop :=
  ∀ (code : Array TCStmt) (bbs : Option (Array TCBlock)), WellFormed code bbs →
    ∃ r, computeTryCatch code bbs = .ok r

/-- `ComputeTryCatch` terminates on every input, also on malformed code: the model's loops, which
get `length(code) + 1` passes each, never run out. -/
def Terminates : Prop :=
  ∀ (code : Array TCStmt) (bbs : Option (Array TCBlock)),
    computeTryCatch code bbs ≠ .error "outOfBudget"

/-- The result is `nothing` exactly when there is no `:enter`. -/
def NothingIffNoEnter : Prop :=
  ∀ (code : Array TCStmt) (bbs : Option (Array TCBlock)) (r : Option HandlerInfo),
    computeTryCatch code bbs = .ok r →
    (r = none ↔ ∀ pc c, at? code pc ≠ some (.enter c))

end JuliaLean.Proofs.Compiler.src.inferencestate
