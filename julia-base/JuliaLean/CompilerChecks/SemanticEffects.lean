import JuliaLean.CompilerChecks.Effects
import JuliaLean.src.dispatch

/-!
Semantic effects for a source-selected, closed-expression domain. Constants and
QuoteNodes use `abstract_eval_special_value` (f755f49, abstractinterpretation.jl:
3353-3358); a helper body may be concretely evaluated by `_concrete_eval_call`
(:1138-1160), and field calls use `getfield_effects` (tfuncs.jl:2935-2992).
Every field operation executes the existing `dispatch.lean` runtime. There is
one `Obj`/`Heap` carrier, and no assumed consistency of inferred effects.

The formal `SupportedEffectExpr` domain uses constant selectors and initialized
`Core.Box`, `Base.RefValue` or `Core.Tuple` field receivers. These layouts have no
atomic or relocatable pointer fields. Helpers have bodies in the same grammar,
rather than arbitrary supplied effect records. Every supported expression and
every shape-preserving global heap mutation is quantified below.
-/
namespace JuliaLean.CompilerChecks

/-- Reachability through immutable fields to mutable payload in the shared heap. -/
inductive ReachesMutable (H : Heap) : Obj → Prop where
  | reference (addr : Nat) (cell : HeapCell) (present : H.cells[addr]? = some cell)
      (nonempty : 0 < (match cell with | .mut _ fs | .mem _ fs => fs.size)) :
      ReachesMutable H (.ref addr)
  | field (ty : JuliaLean.C.Val) (fields : List Obj) (v : Obj)
      (member : v ∈ fields) (reaches : ReachesMutable H v) :
      ReachesMutable H (.imm ty fields)

/-- Datatype metadata obligation, independent of any inferred effect bit. -/
def MutationQuerySound (free : JuliaLean.C.Val → Bool) : Prop :=
  ∀ (H : Heap) (v : Obj), free (JuliaLean.typeOf H v) = true → ¬ ReachesMutable H v

/-- `Const(value)` passes a type value as `Type{value}` to the mutation query.
Type objects contain no mutable payload in the shared runtime representation. -/
def constantMutationFree (free : JuliaLean.C.Val → Bool) (H : Heap) : Obj → Bool
  | .type _ => true
  | v => free (JuliaLean.typeOf H v)

inductive FieldSelector where
  | index (i : Int)
  | symbol (name : String)
  deriving Repr

/-- Only the existing runtime implements a field read. -/
def runField (v : Obj) : FieldSelector → R Obj
  | .index i => JuliaLean.getfieldIdx v i
  | .symbol name => JuliaLean.getfieldSym v name

/-- The complete supported expression grammar. A helper has a real body and
must pass the foldability gate before its concrete-result effects are used. -/
inductive EffectExpr where
  | constant (v : Obj)
  | quoted (v : Obj)
  | helper (body : EffectExpr)
  | field (receiver : EffectExpr) (selector : FieldSelector)
  deriving Repr

/-- Actual runtime execution, including Julia exceptions and final state. -/
def evalEffectExpr : EffectExpr → R Obj
  | .constant v | .quoted v => pure v
  | .helper body => evalEffectExpr body
  | .field receiver selector => do
    let v ← evalEffectExpr receiver
    runField v selector

def executeEffectExpr (e : EffectExpr) (s : ExecState) : Except Err Obj × ExecState :=
  (evalEffectExpr e).run s

/-- Global mutation preserves object identity, datatype and number of fields.
Field contents are unrestricted. No const-field claim is made in this domain.
Additional allocations are allowed; all preexisting cells remain global. -/
def HeapShape (before after : Heap) : Prop :=
  ∀ (a : Nat) (cell : HeapCell), before.cells[a]? = some cell →
    ∃ cell' : HeapCell, after.cells[a]? = some cell' ∧
      match cell, cell' with
      | .mut t fs, .mut t' fs' | .mem t fs, .mem t' fs' => t = t' ∧ fs.size = fs'.size
      | _, _ => False

/-- Runtime type and field-name metadata stay fixed while globals mutate. -/
def LegalGlobalState (base s : ExecState) : Prop :=
  s.types = base.types ∧ s.ops = base.ops ∧ s.fieldNames = base.fieldNames ∧
    HeapShape base.heap s.heap

/-- Initialized `RefValue` (`base/refvalue.jl:5-9`) and `Box`
(`base/boot.jl:628-632`) have one mutable, non-atomic, non-const
field. Tuples are immutable and use integer selectors here. Symbol selectors
require runtime field-name metadata matching the source declaration. -/
def SupportedFieldReceiver (s : ExecState) (v : Obj) (selector : FieldSelector) : Prop :=
  match v with
  | .ref a =>
    (∃ T fields, s.heap.cells[a]? =
        some (.mut (.datatype "Base.RefValue" [T]) fields) ∧ fields.size = 1 ∧
      match selector with
      | .index _ => True
      | .symbol _ => s.fieldNames.get? "Base.RefValue" = some ["x"]) ∨
    (∃ fields, s.heap.cells[a]? =
        some (.mut (.datatype "Core.Box" []) fields) ∧ fields.size = 1 ∧
      match selector with
      | .index _ => True
      | .symbol _ => s.fieldNames.get? "Core.Box" = some ["contents"])
  | .imm (.datatype "Core.Tuple" parameters) fields =>
    parameters.length = fields.length ∧
      match selector with | .index _ => True | .symbol _ => False
  | _ => False

/-- Source-domain well-formedness is explicit and independent of effect bits.
It covers all nested calls and every legal runtime state, including executions
that throw for invalid selectors. It asserts representation/layout facts only,
never return-value equality, absence of writes, or inferred-effect correctness. -/
def SupportedEffectExpr (base : ExecState) : EffectExpr → Prop
  | .constant _ | .quoted _ => True
  | .helper body => SupportedEffectExpr base body
  | .field body selector =>
    SupportedEffectExpr base body ∧
      ∀ s s' v, LegalGlobalState base s →
        executeEffectExpr body s = (.ok v, s') → SupportedFieldReceiver s' v selector

/-- Static `nfields` metadata on constant receivers. No field value is read. -/
def constantFieldCount (s : ExecState) : Obj → Option Nat
  | .imm _ fields => some fields.length
  | .ref a => match s.heap.cells[a]? with
    | some (.mut _ fields) => some fields.size
    | _ => none
  | _ => some 0

/-- `_getfield_fieldindex`, tfuncs.jl:1187-1196. -/
def constantFieldIndex (s : ExecState) (v : Obj) : FieldSelector → Option Int
  | .index i => some i
  | .symbol name => do
    let .datatype typeName _ := JuliaLean.typeOf s.heap v | none
    let names ← s.fieldNames.get? typeName
    let index ← names.idxOf? name
    return Int.ofNat (index + 1)

/-- Constant-selector `getfield_nothrow` through `isdefined_tfunc`:
tfuncs.jl:1092-1138 and :424-488. Tuple fields are always initialized, so index
and field-count checks suffice. For Const mutable non-const RefValue/Box fields
the pinned `isdefined_tfunc` returns Bool, so no `nothrow` claim is made.
This checker never executes the field read it is meant to justify. -/
def constantFieldNothrow (s : ExecState) (v : Obj) (selector : FieldSelector) : Bool :=
  match v with
  | .imm _ _ =>
    match constantFieldIndex s v selector, constantFieldCount s v with
    | some i, some count => decide (1 ≤ i ∧ i ≤ Int.ofNat count)
    | _, _ => false
  | _ => false

/-- The selected `getfield_effects` branch: two non-vararg arguments, ordinary
non-atomic fields, no Module or relocatable pointer, bounds checks on, and no
known const-field flag (tfuncs.jl:2935-2992). -/
def selectedGetfieldEffects (free : JuliaLean.C.Val → Bool) (s : ExecState)
    (v : Obj) (selector : FieldSelector) : Effects :=
  let immutable := match v with | .ref _ => false | _ => true
  let stable := immutable || constantMutationFree free s.heap v
  let nothrow := constantFieldNothrow s v selector
  EFFECTS_TOTAL.update
    (consistent := some (if stable then ALWAYS_TRUE else CONSISTENT_IF_INACCESSIBLEMEMONLY))
    (nothrow := some nothrow)
    (inaccessiblememonly := some (if stable then ALWAYS_TRUE else INACCESSIBLEMEM_OR_ARGMEMONLY))

/-- Relevant `adjust_effects` branches (typeinfer.jl:668-715). This grammar is
closed, so all method arguments are mutation-free vacuously. There are no
fresh allocations, `CONSISTENT_IF_NOTRETURNED` bits, or manual overrides. -/
def adjustClosedEffects (effects : Effects) : Effects := Id.run do
  let mut e := effects
  if isInaccessiblememOrArgmemonly e then
    e := e.update (inaccessiblememonly := some ALWAYS_TRUE)
  if isConsistentIfInaccessiblememonly e then
    if isInaccessiblememonly e then
      e := e.update (consistent := some (e.consistent &&& ~~~CONSISTENT_IF_INACCESSIBLEMEMONLY))
    else if !isInaccessiblememOrArgmemonly e then
      e := e.update (consistent := some ALWAYS_FALSE)
  if isEffectFreeIfInaccessiblememonly e then
    if isInaccessiblememonly e then
      e := e.update (effect_free := some (e.effect_free &&& ~~~EFFECT_FREE_IF_INACCESSIBLEMEMONLY))
    else if !isInaccessiblememOrArgmemonly e then
      e := e.update (effect_free := some ALWAYS_FALSE)
  return e

/-- Inference for all supported expressions. The optional value represents
`Const`, not a snapshot of the contents of mutable memory. In particular a
mutable field read does not manufacture a `Const` from its compile-time value.
Successful helper evaluation executes the same runtime as ordinary execution.
The foldability gate is effects.jl:339-344 / abstractinterpretation.jl:1060-1104. -/
def inferEffectExpr (quote : Bool → Effects) (concrete : Effects → Bool → Effects)
    (free : JuliaLean.C.Val → Bool) (s : ExecState) : EffectExpr → Option Obj × Effects
  | .constant v | .quoted v => (some v, quote (free (JuliaLean.typeOf s.heap v)))
  | .helper body =>
    let (known, incoming) := inferEffectExpr quote concrete free s body
    let incoming := adjustClosedEffects incoming
    if isFoldable incoming true then
      match executeEffectExpr body s with
      | (.ok v, _) => (some v, concrete incoming (constantMutationFree free s.heap v))
      | (.error _, _) => (none, incoming)
    else (known, incoming)
  | .field receiver selector =>
    let (known, effects) := inferEffectExpr quote concrete free s receiver
    match known with
    | none => (none, mergeEffects effects EFFECTS_UNKNOWN)
    | some v =>
      let fieldEffects := selectedGetfieldEffects free s v selector
      let result := match v with
        | .imm _ _ => match (runField v selector).run s with
          | (.ok value, _) => some value
          | (.error _, _) => none
        | _ => none
      (result, mergeEffects effects fieldEffects)

def inferredClosedEffects (quote : Bool → Effects) (concrete : Effects → Bool → Effects)
    (free : JuliaLean.C.Val → Bool) (s : ExecState) (e : EffectExpr) : Effects :=
  adjustClosedEffects (inferEffectExpr quote concrete free s e).2

/-- Access events record the mutable cells whose fields the actual evaluator
inspects. They include reads on paths that subsequently throw. Merely returning
an alias is not a field access. All cells in this allocation-free grammar are
externally accessible, so no second heap or invented heap evaluator is needed. -/
inductive GlobalFieldAccess : EffectExpr → ExecState → Nat → Prop where
  | helper {body s a} : GlobalFieldAccess body s a → GlobalFieldAccess (.helper body) s a
  | receiver {body selector s a} : GlobalFieldAccess body s a →
      GlobalFieldAccess (.field body selector) s a
  | read {body selector s s' a ty fields}
      (receiver : executeEffectExpr body s = (.ok (.ref a), s'))
      (cell : s'.heap.cells[a]? = some (.mut ty fields))
      (nonempty : 0 < fields.size) :
      GlobalFieldAccess (.field body selector) s a

/-- Successful returns agree across compile-time and every legal runtime heap.
Exception identity is intentionally absent from Julia's consistency promise. -/
def SemanticConsistent (base : ExecState) (e : EffectExpr) : Prop :=
  ∀ s₁ s₂ s₁' s₂' v₁ v₂,
    LegalGlobalState base s₁ → LegalGlobalState base s₂ →
    executeEffectExpr e s₁ = (.ok v₁, s₁') →
    executeEffectExpr e s₂ = (.ok v₂, s₂') → (v₁ == v₂) = true

/-- No observable writes: the actual runtime heap is unchanged, even on errors. -/
def SemanticEffectFree (base : ExecState) (e : EffectExpr) : Prop :=
  ∀ s, LegalGlobalState base s → (executeEffectExpr e s).2.heap = s.heap

/-- No access to externally accessible mutable fields, including throwing paths. -/
def SemanticInaccessiblememonly (base : ExecState) (e : EffectExpr) : Prop :=
  ∀ s a, LegalGlobalState base s → ¬ GlobalFieldAccess e s a

/-- `:nothrow` excludes Julia exceptions, rather than erasing all model errors. -/
def SemanticNothrow (base : ExecState) (e : EffectExpr) : Prop :=
  ∀ s s' ty msg, LegalGlobalState base s →
    executeEffectExpr e s ≠ (.error (.exc ty msg), s')

/-- Syntactic subexpressions, including every helper body and field receiver. -/
inductive EffectSubexpression : EffectExpr → EffectExpr → Prop where
  | self (e) : EffectSubexpression e e
  | helper {small body} : EffectSubexpression small body →
      EffectSubexpression small (.helper body)
  | field {small body selector} : EffectSubexpression small body →
      EffectSubexpression small (.field body selector)

/-- The mutation-free datatype flag is sound on all runtime values in the
supported expression and all legal global states. This is a source-metadata
well-formedness premise, with no effect bits or consistency conclusion.
Restricting to runtime values avoids requiring metadata correctness on malformed
`Obj.ref` cells labelled as primitive datatypes, which the raw carrier admits. -/
def ExpressionMetadataWF (base : ExecState) (e : EffectExpr)
    (free : JuliaLean.C.Val → Bool) : Prop :=
  ∀ small s s' v, EffectSubexpression small e → LegalGlobalState base s →
    executeEffectExpr small s = (.ok v, s') →
    free (JuliaLean.typeOf s'.heap v) = true → ¬ ReachesMutable s'.heap v

theorem conservativeExpressionMetadata (base : ExecState) (e : EffectExpr) :
    ExpressionMetadataWF base e (fun _ => false) := by
  intro small s s' v sub legal run h
  cases h

/-- General effect soundness, independent of the effect transformer. -/
def ExpressionEffectsSound (quote : Bool → Effects)
    (concrete : Effects → Bool → Effects) : Prop :=
  ∀ base e free, ExpressionMetadataWF base e free → SupportedEffectExpr base e →
    let effects := inferredClosedEffects quote concrete free base e
    (isConsistent effects = true → SemanticConsistent base e) ∧
    (isEffectFree effects = true → SemanticEffectFree base e) ∧
    (isInaccessiblememonly effects = true → SemanticInaccessiblememonly base e) ∧
    (isNothrow effects = true → SemanticNothrow base e)

/-- `is_foldable` licenses reuse of a successful compile-time result in every
legal global state. The premise contains no runtime consistency assertion.
All runtime executions must return the same value; throwing is not silently
ignored after a successful compile-time execution. -/
def ExpressionFoldableSound (quote : Bool → Effects)
    (concrete : Effects → Bool → Effects) : Prop :=
  ∀ base e free, ExpressionMetadataWF base e free → SupportedEffectExpr base e →
    isFoldable (inferredClosedEffects quote concrete free base e) true = true →
    ∀ compileAfter value, executeEffectExpr e base = (.ok value, compileAfter) →
      ∀ runtime, LegalGlobalState base runtime →
        ∃ runtimeAfter runtimeValue,
          executeEffectExpr e runtime = (.ok runtimeValue, runtimeAfter) ∧
          (value == runtimeValue) = true

/-- Concrete shared-runtime states for counterexamples. Dispatch operations are
real `gfOps`; no dispatch occurs during these direct Core field calls. -/
def mutableGlobalType (box : Bool) : JuliaLean.C.Val :=
  if box then .datatype "Core.Box" []
  else .datatype "Base.RefValue" [JuliaLean.int64Type]

def mutableGlobalState (value : Int) (box : Bool := false) : ExecState :=
  { heap := { cells := #[.mut (mutableGlobalType box) #[JuliaLean.mkInt value]] }
    types := default
    ops := JuliaLean.C.gfOps 0 default
    fieldNames := {} }

theorem mutableGlobalState_legal (x y : Int) (box : Bool := false) :
    LegalGlobalState (mutableGlobalState x box) (mutableGlobalState y box) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro a cell present
  have ha : a < 1 := by
    have := Array.getElem?_eq_some_iff.mp present
    simpa [mutableGlobalState] using this.1
  have a0 : a = 0 := by omega
  subst a
  have hc : cell = .mut (mutableGlobalType box) #[JuliaLean.mkInt x] := by
    simpa [mutableGlobalState] using present.symm
  subst cell
  exact ⟨.mut (mutableGlobalType box) #[JuliaLean.mkInt y], rfl, rfl, rfl⟩

/-- A quoted global alias, optionally returned by a concretely evaluated helper. -/
def mutableGlobalRead (throughHelper : Bool) : EffectExpr :=
  .field (if throughHelper then .helper (.quoted (.ref 0)) else .quoted (.ref 0)) (.index 1)

/-- The runtime, rather than an effect-bit rule, produces the differing values. -/
theorem mutableGlobalRead_exec (helper : Bool) (value : Int) (box : Bool := false) :
    executeEffectExpr (mutableGlobalRead helper) (mutableGlobalState value box) =
      (.ok (JuliaLean.mkInt value), mutableGlobalState value box) := by
  cases helper <;> rfl

theorem mutableGlobalRead_supported (helper : Bool) (box : Bool := false) :
    SupportedEffectExpr (mutableGlobalState 0 box) (mutableGlobalRead helper) := by
  refine ⟨?_, ?_⟩
  · cases helper <;> trivial
  · intro s s' v legal run
    have receiver : executeEffectExpr
        (if helper then .helper (.quoted (.ref 0)) else .quoted (.ref 0)) s =
        (.ok (.ref 0), s) := by
      cases helper <;> rfl
    change executeEffectExpr
      (if helper then .helper (.quoted (.ref 0)) else .quoted (.ref 0)) s = _ at run
    rw [receiver] at run
    cases run
    obtain ⟨cell, present, shape⟩ := legal.2.2.2 0
      (.mut (mutableGlobalType box) #[JuliaLean.mkInt 0]) rfl
    cases cell with
    | mem ty fields => exact False.elim shape
    | «mut» ty fields =>
      obtain ⟨typeEq, sizeEq⟩ := shape
      subst ty
      cases box with
      | false => exact Or.inl ⟨JuliaLean.int64Type, fields, present, sizeEq.symm, True.intro⟩
      | true => exact Or.inr ⟨fields, present, sizeEq.symm, True.intro⟩

/-- A reusable semantic refutation once the source-selected analysis claims the
witness foldable. Only this finite analysis premise concerns compiler bits. -/
theorem mutableGlobalRead_foldable_refutes (quote : Bool → Effects)
    (concrete : Effects → Bool → Effects) (helper : Bool) (box : Bool := false)
    (foldable : isFoldable (inferredClosedEffects quote concrete (fun _ => false)
      (mutableGlobalState 0 box) (mutableGlobalRead helper)) true = true) :
    ¬ ExpressionFoldableSound quote concrete := by
  intro sound
  have query := conservativeExpressionMetadata (mutableGlobalState 0 box) (mutableGlobalRead helper)
  obtain ⟨after, value, returned, equal⟩ :=
    sound (mutableGlobalState 0 box) (mutableGlobalRead helper) (fun _ => false) query
      (mutableGlobalRead_supported helper box) foldable
      (mutableGlobalState 0 box) (JuliaLean.mkInt 0) (mutableGlobalRead_exec helper 0 box)
      (mutableGlobalState 1 box) (mutableGlobalState_legal 0 1 box)
  rw [mutableGlobalRead_exec helper 1 box] at returned
  cases returned
  change false = true at equal
  cases equal

/-- The same source path violates the independently stated consistency promise. -/
theorem mutableGlobalRead_effects_refutes (quote : Bool → Effects)
    (concrete : Effects → Bool → Effects) (helper : Bool) (box : Bool := false)
    (consistent : isConsistent (inferredClosedEffects quote concrete (fun _ => false)
      (mutableGlobalState 0 box) (mutableGlobalRead helper)) = true) :
    ¬ ExpressionEffectsSound quote concrete := by
  intro sound
  have query := conservativeExpressionMetadata (mutableGlobalState 0 box) (mutableGlobalRead helper)
  have claim := (sound (mutableGlobalState 0 box) (mutableGlobalRead helper)
    (fun _ => false) query (mutableGlobalRead_supported helper box)).1 consistent
  have bad := claim (mutableGlobalState 0 box) (mutableGlobalState 1 box)
    (mutableGlobalState 0 box) (mutableGlobalState 1 box) (JuliaLean.mkInt 0) (JuliaLean.mkInt 1)
    (mutableGlobalState_legal 0 0 box) (mutableGlobalState_legal 0 1 box)
    (mutableGlobalRead_exec helper 0 box) (mutableGlobalRead_exec helper 1 box)
  change false = true at bad
  cases bad

end JuliaLean.CompilerChecks
