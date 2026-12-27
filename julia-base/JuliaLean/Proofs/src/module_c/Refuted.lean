import JuliaLean.src.module_c

/-!
Properties of binding resolution that do not hold at the pinned commit. Each one is refuted by a
short script that a differential test and a Julia reproducer confirm.
-/

namespace JuliaLean.Proofs.src.module_c

open JuliaLean.C.Module

/-- Run a script. The result is `none` if a step runs out of budget or into undefined behaviour. -/
def runClean (fuel : Nat) : List Op → St → Option St
  | [], s => some s
  | op :: ops, s =>
    match op.run fuel s with
    | .ok _ s | .error (.jl _) s | .error (.assertion _) s => runClean fuel ops s
    | .error _ _ => none

/-- What a user sees when reading a name. -/
inductive Answer where
  | undefined
  | ambiguous
  | const (v : Restr)
  /-- The global with its own storage that the name stands for. -/
  | global (b : BId)
  deriving DecidableEq, Repr

/-- Read `b` in the world `w`. -/
def answer (fuel : Nat) (s : St) (b : BId) (w : Nat) : Option Answer :=
  match (do allocBinding b; walk b (← getPartition fuel b w) w fuel : M (BId × Part)) s with
  | .ok (b', p) _ => some <|
    if p.kind = .failed then .ambiguous
    else if p.kind.isGlobal then .global b'
    else if p.kind.isDefinedConstant then .const p.restr
    else .undefined
  | .error _ _ => none

/-- Steps that only ask about names. -/
def isQuery : Op → Bool
  | .lookupName .. | .isdefined .. | .moduleOf .. => true
  | _ => false

/-- What a name means now does not depend on the names that were looked up before. -/
def LookupOrderIrrelevant : Prop :=
  ∀ (fuel n w : Nat) (ops : List Op) (s s' : St) (b : BId) (x y : Answer),
    w + ops.length < typemaxWorld →
    runClean fuel ops (St.init n w) = some s →
    runClean fuel (ops.filter (!isQuery ·)) (St.init n w) = some s' →
    answer fuel s b s.world = some x → answer fuel s' b s'.world = some y → x = y

/-- Each implicit partition that is valid now is what resolution without cached answers gives. -/
def NoStaleImport : Prop :=
  ∀ (fuel n w : Nat) (ops : List Op) (s s' : St) (b : BId) (v : Binding) (p : Part)
    (rest : List Part) (r : Resolution),
    w + ops.length < typemaxWorld →
    runClean fuel ops (St.init n w) = some s →
    s.find? b = some v → v.parts = p :: rest → p.maxW = typemaxWorld → p.kind.isImplicit = true →
    resolveImplicit fuel b [] s.world false s = .ok r s' →
    p.kind = r.kind ∧ p.restr = r.restr

/-- `using` does not change what names mean in older worlds. -/
def UsingKeepsOldWorlds : Prop :=
  ∀ (fuel n w : Nat) (ops : List Op) (s s' : St) (to src : Nat) (reexport : Bool) (b : BId)
    (world : Nat) (x y : Answer),
    w + ops.length < typemaxWorld →
    runClean fuel ops (St.init n w) = some s →
    runClean fuel [.addUsing to src reexport] s = some s' →
    w ≤ world → world ≤ s.world →
    answer fuel s b world = some x → answer fuel s' b world = some y → x = y

/-- The `assert`s of `src/module.c` hold. -/
def AssertsHold : Prop :=
  ∀ (fuel n w : Nat) (ops : List Op) (s : St),
    w + ops.length < typemaxWorld →
    runClean fuel ops (St.init n w) = some s → s.failedAsserts = []

/-- A deprecated name stays deprecated when its module gets another `using`. -/
def UsingKeepsDeprecation : Prop :=
  ∀ (fuel n w : Nat) (ops : List Op) (s s₁ s₂ s₃ : St) (b : BId) (src : Nat) (reexport : Bool)
    (p : Part),
    w + ops.length + 2 < typemaxWorld →
    runClean fuel ops (St.init n w) = some s →
    runClean fuel [.deprecate b 1] s = some s₁ →
    runClean fuel [.addUsing b.mod src reexport] s₁ = some s₂ →
    getPartition fuel b s₂.world s₂ = .ok p s₃ → p.flags.deprecated = true

/-- Module 0 defines and exports `x`, module 1 reexports it, and modules 2 and 3 use module 1. The first
lookup in module 2 changes the answer in module 3. -/
def orderOps : List Op :=
  [.declGlobal ⟨0, 0⟩ (some 0) true, .declPublic 0 [0] true, .addUsing 1 0 true,
   .addUsing 2 1 false, .addUsing 3 1 false, .lookupName ⟨2, 0⟩ 0]

def getD (x : Option St) : St := x.getD (St.init 0 0)

theorem lookupOrderIrrelevant_refuted : ¬ LookupOrderIrrelevant := by
  intro h
  have := h 8 4 1 orderOps (getD (runClean 8 orderOps (St.init 4 1)))
    (getD (runClean 8 (orderOps.filter (!isQuery ·)) (St.init 4 1))) ⟨3, 0⟩ .undefined
    (.global ⟨0, 0⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  exact absurd this (by decide)

/-- Module 2 looks `x` up before it uses module 1, which reexports `x` from module 0. -/
def staleOps : List Op :=
  [.declGlobal ⟨0, 0⟩ (some 0) true, .declPublic 0 [0] true, .addUsing 1 0 true,
   .lookupName ⟨2, 0⟩ 0, .addUsing 2 1 false]

def chainOf (s : St) (b : BId) : List Part := ((s.find? b).getD {}).parts

def okD {α : Type} (d : α) : EStateM.Result Err St α → α × St
  | .ok a s => (a, s)
  | .error _ s => (d, s)

def isOk {α : Type} : EStateM.Result Err St α → Bool
  | .ok .. => true
  | .error .. => false

theorem eq_okD {α : Type} (d : α) {r : EStateM.Result Err St α} (h : isOk r = true) :
    r = .ok (okD d r).1 (okD d r).2 := by
  cases r <;> first | rfl | cases h

theorem noStaleImport_refuted : ¬ NoStaleImport := by
  intro h
  let s := getD (runClean 8 staleOps (St.init 3 1))
  let r := okD {} (resolveImplicit 8 ⟨2, 0⟩ [] s.world false s)
  have := h 8 3 1 staleOps s r.2 ⟨2, 0⟩ ((s.find? ⟨2, 0⟩).getD {})
    ((chainOf s ⟨2, 0⟩).headD default) (chainOf s ⟨2, 0⟩).tail r.1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (eq_okD _ (by decide +kernel))
  exact absurd this.1 (by decide +kernel)

/-- Module 2 uses module 0, which defines and exports `x`. Module 1 only exports it. The
only lookup in module 2 is in the world before the `using`, as from a task that is still running there. -/
def oldWorldOps : List Op :=
  [.declGlobal ⟨0, 0⟩ (some 0) true, .declPublic 0 [0] true, .declPublic 1 [0] true,
   .addUsing 2 0 false, .lookupName ⟨2, 0⟩ 1]

theorem usingKeepsOldWorlds_refuted : ¬ UsingKeepsOldWorlds := by
  intro h
  let s := getD (runClean 8 oldWorldOps (St.init 3 1))
  have := h 8 3 1 oldWorldOps s (getD (runClean 8 [.addUsing 2 1 false] s)) 2 1 false ⟨2, 0⟩ s.world
    (.global ⟨0, 0⟩) .undefined
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact absurd this (by decide)

/-- Module 0 uses module 1, which exports and defines `x`. -/
def depOps : List Op :=
  [.declGlobal ⟨1, 0⟩ (some 0) true, .declPublic 1 [0] true, .declPublic 2 [0] true, .addUsing 0 1 false]

theorem usingKeepsDeprecation_refuted : ¬ UsingKeepsDeprecation := by
  intro h
  let s := getD (runClean 8 depOps (St.init 3 1))
  let s₁ := getD (runClean 8 [.deprecate ⟨0, 0⟩ 1] s)
  let s₂ := getD (runClean 8 [.addUsing 0 2 false] s₁)
  let q := okD default (getPartition 8 ⟨0, 0⟩ s₂.world s₂)
  have := h 8 3 1 depOps s s₁ s₂ q.2 ⟨0, 0⟩ 2 false q.1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (eq_okD _ (by decide +kernel))
  exact absurd this (by decide +kernel)

/-- The access that code compiled now for a read of `b` relies on. -/
def access (fuel : Nat) (s : St) (b : BId) : Option (Load × Option BId) :=
  match (do walkBindingPartition fuel b (← getPartition fuel b s.world) s.world false :
      M ((Nat × Nat) × LeafAccess)) s with
  | .ok (_, leaf) _ => some (bindingAccessKey leaf)
  | .error _ _ => none

/-- Code of a method that reads a name stays valid only while a read of the name does the same as when it
was compiled. -/
def ReadersInvalidated : Prop :=
  ∀ (fuel n w i : Nat) (ops ops' : List Op) (s s' : St) (m m' : Method') (x y : Load × Option BId),
    w + ops.length + ops'.length + 1 < typemaxWorld → .call i ∉ ops' →
    runClean fuel (ops ++ [.call i]) (St.init n w) = some s → runClean fuel ops' s = some s' →
    s.methods[i]? = some m → s'.methods[i]? = some m' → m'.valid = true →
    access fuel s m.ref = some x → access fuel s' m.ref = some y → x = y

/-- Module 1 gets `y` (name 1) from module 2, and module 0 imports it as `x` (name 0). Module 0 also has its own
`y`. Module 3 reads `x` of module 0. -/
def readerOps : List Op :=
  [.constant ⟨2, 1⟩ (some 2), .declPublic 2 [1] true, .constant ⟨0, 1⟩ (some 1), .addUsing 1 0 false,
   .addUsing 1 2 false, .importName 0 1 0 1 false true, .method 3 ⟨0, 0⟩]

/-- `export x, y` in module 0 makes `y` ambiguous in module 1, so `x` is not defined anymore. -/
theorem readersInvalidated_refuted : ¬ ReadersInvalidated := by
  intro h
  let s := getD (runClean 8 (readerOps ++ [.call 0]) (St.init 4 1))
  let s' := getD (runClean 8 [.declPublic 0 [0, 1] true] s)
  have := h 8 4 1 0 readerOps [.declPublic 0 [0, 1] true] s s' (s.methods.headD default)
    (s'.methods.headD default) (.const (.val 2) true, none) (.unknown true, none)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact absurd this (by decide)

/-- Module 0 deprecates `x` before it is defined, and module 3 imports it. -/
def assertOps : List Op :=
  [.deprecate ⟨0, 0⟩ 1, .addUsing 0 1 false, .importName 2 0 0 0 false false]

theorem assertsHold_refuted : ¬ AssertsHold := by
  intro h
  have := h 8 3 1 assertOps (getD (runClean 8 assertOps (St.init 3 1)))
    (by decide +kernel) (by decide +kernel)
  exact absurd this (by decide +kernel)

/-- No operation fails with an `AssertionError`. -/
def NoAssertionError : Prop :=
  ∀ (fuel n w : Nat) (ops : List Op) (op : Op) (s s' : St) (msg : String),
    w + ops.length + 1 < typemaxWorld → runClean fuel ops (St.init n w) = some s →
    op.run fuel s ≠ .error (.assertion msg) s'

/-- Module 1 defines `x` (name 0). Module 0 imports it as `y` (name 1) and exports that. Module 1 uses
module 0. -/
def throwOps : List Op :=
  [.declGlobal ⟨1, 0⟩ none true, .importName 0 1 1 0 false false, .declPublic 0 [1] true,
   .addUsing 1 0 false]

def assertionOf {α : Type} : EStateM.Result Err St α → Option (String × St)
  | .error (.assertion m) s => some (m, s)
  | _ => none

theorem eq_assertion {α : Type} {r : EStateM.Result Err St α} (h : (assertionOf r).isSome = true) :
    ∃ m s, r = .error (.assertion m) s := by
  unfold assertionOf at h
  split at h
  · exact ⟨_, _, rfl⟩
  · cases h

/-- `export x, y` in module 1 fails. -/
theorem noAssertionError_refuted : ¬ NoAssertionError := by
  intro h
  let s := getD (runClean 8 throwOps (St.init 2 1))
  obtain ⟨m, s', e⟩ := eq_assertion
    (show (assertionOf ((Op.declPublic 1 [0, 1] true).run 8 s)).isSome = true by decide +kernel)
  exact h 8 2 1 throwOps _ s s' m (by decide +kernel) (by decide +kernel) e

end JuliaLean.Proofs.src.module_c
