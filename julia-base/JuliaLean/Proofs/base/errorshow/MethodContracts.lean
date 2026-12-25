import JuliaLean.base.errorshow
import JuliaLean.Reasonable
import JuliaLean.Registry.Types

namespace JuliaLean.ErrorShow.MethodContracts

open JuliaLean JuliaLean.base.errorshow JuliaLean.base.show JuliaLean.Reasonable JuliaLean.Registry

private abbrev Stream := JIO Unit Unit
private abbrev Reflect (m : Type → Type) := MethodReflection (m := m) Unit Unit Unit Unit
private abbrev Printers (m : Type → Type) := MethodPrinters (m := m) (Io := Unit) (V := Unit) Unit Unit Unit Unit
private abbrev Hints (m : Type → Type) := ErrorHintOps (m := m) (Io := Unit) (V := Unit) (Ty := Unit)
  Unit Unit Unit Unit Unit Unit Unit Unit
private abbrev Undef (m : Type → Type) := UndefinedHintOps (m := m) (Io := Unit) (V := Unit)
  Unit Unit Unit Unit Unit Unit Unit Unit Unit
private abbrev Candidate (m : Type → Type) := CandidateOps (m := m) (Io := Unit) (V := Unit) (Ty := Unit)
  Unit Unit Unit Unit Unit Unit Unit Unit
private abbrev Backtrace (m : Type → Type) := BacktraceOps m Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit
private abbrev tiny (n : Nat) : Prop := ReasonableInt (n : Int)

private def ambiguity (allow : Nat → Prop) : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf ShowError m]
    (p : IOPrims m Unit Unit) (a : AnyOps Unit Unit) (r : Reflect m) (s : Printers m)
    (io : Stream) (args : List Unit) (ms : List Unit) (world : Culong),
    allow args.length → allow ms.length → ms.length > 1 →
    r.methodsIncludingAmbiguous () (typesof r.coreTypeof r.tupleType args) = pure (some ms) →
    showMethodError p a r s io ⟨(), .inl args, world⟩ =
      s.showAmbiguous io ms () (typesof r.coreTypeof r.tupleType args)

def AmbiguityDispatch : Prop := ambiguity (fun _ => True)
def AmbiguityDispatchReasonable : Prop := ambiguity tiny

private theorem ambiguity_proven (allow : Nat → Prop) : ambiguity allow := by
  intro m _ _ _ p a r s io args ms w _ _ hmany hmethods
  simp [showMethodError, hmethods, hmany]

theorem ambiguityFull : AmbiguityDispatch := ambiguity_proven _
theorem ambiguitySmall : AmbiguityDispatchReasonable := ambiguity_proven _
theorem ambiguityWeaken (h : AmbiguityDispatch) : AmbiguityDispatchReasonable := by
  intro m _ _ _ p a r s io args ms w _ _ hm hr
  exact h m p a r s io args ms w trivial trivial hm hr

/-- The Bool expectation branch keeps the actual value's type, regardless of the error context. -/
def BooleanTypeError : Prop :=
  ∀ (m : Type → Type) [Monad m] [MonadExceptOf ShowError m]
    (p : IOPrims m Unit Unit) (t : TypeOps m Unit) (io : Stream) (e : TypeError Unit Unit)
    (showType : Stream → Unit → m Unit) (repr : Unit → m Bytes) (hint : Stream → TypeError Unit Unit → m Unit),
    t.egal e.expected t.bool = true →
    showTypeError p t (fun _ => false) (fun _ => none) (fun _ => ()) showType (fun _ _ => pure ())
      repr repr repr hint io e = (do
      printStr p io "TypeError: "
      printAll p io [printStr p io "non-boolean (", showType io (), printStr p io ") used in boolean context"]
      hint io e)

theorem booleanTypeError_proven : BooleanTypeError := by
  intro m _ _ p t io e printer repr hint h
  simp [showTypeError, h]

/-- These three effects occur before deciding which suggestions can be printed. -/
def UncoloredAmbiguousHeader : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf ShowError m]
    (p : IOPrims m Unit Unit) (t : TypeOps m Unit) (io : Stream)
    (signature : Stream → Unit → m Unit) (tuple : Stream → String → Unit → Bool → m Unit),
    showAmbiguous p t (fun (_ : Unit) => false) (fun _ => ()) (fun _ => ()) signature tuple
      (fun _ (_ : Unit) _ => pure ()) (fun _ => ()) (fun _ _ => ()) (fun _ => false)
      (fun _ _ => false) io [] () () = (do
      printStr p io "MethodError: "
      signature io ()
      tuple io "" () false
      printAll p io [printStr p io " is ambiguous.\n\nCandidates:", printStr p io "\n"])

theorem uncoloredAmbiguousHeader_proven : UncoloredAmbiguousHeader := by
  intro m _ _ _ p t io sig tuple
  simp [showAmbiguous]

private def builtinCandidates (allow : Nat → Prop) : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf ShowError m]
    [MonadExceptOf JuliaLean.base.path.PathError m] [∀ a, Lean.Order.CCPO (m a)] [Lean.Order.MonoBind m]
    (p : IOPrims m Unit Unit) (a : AnyOps Unit Unit) (o : Candidate m) (b : Backtrace m)
    (colors : ColorStore m Unit) (symbol : Unit → m String) (io : Stream)
    (ex : MethodError Unit Unit) (keywords : List (Unit × Unit)) (dt : Unit) (params : List Unit),
    allow keywords.length → allow params.length →
    let r := o.diff.runtime
    let ty := match ex.arguments with
      | .inr ty => ty
      | .inl args => typesof o.reflection.coreTypeof o.reflection.tupleType args
    r.asDatatype (r.unwrap ty) = some dt → o.diff.liftRuntime (r.parameters dt) = pure params →
    o.reflection.isBuiltin ex.function = true → showMethodCandidates p a o b colors symbol io ex keywords = pure ()

def BuiltinCandidates : Prop := builtinCandidates (fun _ => True)
def BuiltinCandidatesReasonable : Prop := builtinCandidates tiny

set_option maxHeartbeats 1000000 in
private theorem builtinCandidates_proven (allow : Nat → Prop) : builtinCandidates allow := by
  intro m _ _ _ _ _ _ p a o b colors symbol io ex kw dt params _ _ r ty hdt hp hb
  simp only [r, ty] at hdt hp
  simp only [showMethodCandidates, diagnosticDatatype, hdt, pure_bind, hp, hb, ↓reduceIte]

theorem builtinFull : BuiltinCandidates := builtinCandidates_proven _
theorem builtinSmall : BuiltinCandidatesReasonable := builtinCandidates_proven _
theorem builtinWeaken (h : BuiltinCandidates) : BuiltinCandidatesReasonable := by
  intro m _ _ _ _ _ _ p a o b colors sym io ex kw dt ps _ _
  exact h m p a o b colors sym io ex kw dt ps trivial trivial

/-- The customary propertynames method suppresses inference of custom properties. -/
def DefaultPropertyNames : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf ShowError m]
    (o : Hints m) (type meth : Unit),
    o.whichPropertynames type = pure meth → o.whichPropertynames o.diff.runtime.any = pure meth →
    o.methodEqual meth meth = true → propertynamesBytype o type = pure none

theorem defaultPropertyNames_proven : DefaultPropertyNames := by
  intro m _ _ _ o ty mt h1 h2 hm
  simp [propertynamesBytype, h1, h2, hm]

private def unknownFields (allow : Nat → Prop) : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf ShowError m]
    (p : IOPrims m Unit Unit) (o : Hints m) (io : Stream) (ty : Unit) (field : String),
    allow field.utf8ByteSize →
    o.diff.liftRuntime (JuliaLean.base.runtime_internals.fieldcountNoerror o.diff.runtime ty) = pure none →
    fieldErrorListfieldsHintHandler p o io ty field = pure ()

def UnknownFields : Prop := unknownFields (fun _ => True)
def UnknownFieldsReasonable : Prop := unknownFields tiny

private theorem unknownFields_proven (allow : Nat → Prop) : unknownFields allow := by
  intro m _ _ _ p o io ty field _ h
  simp [fieldErrorListfieldsHintHandler, h]

theorem unknownFieldsFull : UnknownFields := unknownFields_proven _
theorem unknownFieldsSmall : UnknownFieldsReasonable := unknownFields_proven _
theorem unknownFieldsWeaken (h : UnknownFields) : UnknownFieldsReasonable := by
  intro m _ _ _ p o io ty field _ he
  exact h m p o io ty field trivial he

private def unknownScope (allow : Nat → Prop) : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf ShowError m]
    [∀ a, Lean.Order.CCPO (m a)] [Lean.Order.MonoBind m]
    (p : IOPrims m Unit Unit) (o : Undef m) (io : Stream) (name : String) (scope : Bytes) (w : Culong),
    allow name.utf8ByteSize → allow scope.length →
    undefVarErrorHint p o io ⟨name, some (.other scope), w⟩ = undefVarErrorHint p o io ⟨name, none, w⟩

def UnknownScope : Prop := unknownScope (fun _ => True)
def UnknownScopeReasonable : Prop := unknownScope tiny

private theorem unknownScope_proven (allow : Nat → Prop) : unknownScope allow := by
  intro m _ _ _ _ _ p o io name scope w _ _
  rfl

theorem unknownScopeFull : UnknownScope := unknownScope_proven _
theorem unknownScopeSmall : UnknownScopeReasonable := unknownScope_proven _
theorem unknownScopeWeaken (h : UnknownScope) : UnknownScopeReasonable := by
  intro m _ _ _ _ _ p o io name scope w _ _
  exact h m p o io name scope w trivial trivial

private def noModuleWarnings (allow : Nat → Prop) : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf ShowError m]
    [∀ a, Lean.Order.CCPO (m a)] [Lean.Order.MonoBind m]
    (p : IOPrims m Unit Unit) (o : Undef m) (io : Stream) (name : String),
    allow name.utf8ByteSize → o.activeModule = pure () → o.newGroups = pure () → o.groupsPairs () = pure [] →
    undefVarErrorWarnfor p o (moduleListNext []) io name = pure false

def NoModuleWarnings : Prop := noModuleWarnings (fun _ => True)
def NoModuleWarningsReasonable : Prop := noModuleWarnings tiny

private theorem noModuleWarnings_proven (allow : Nat → Prop) : noModuleWarnings allow := by
  intro m _ _ _ _ _ p o io name _ ha hg hp
  have hc : collectUndefinedWarnings p o (moduleListNext (m := m) []) io () () name none false = pure false := by
    rw [collectUndefinedWarnings.eq_def]
    simp [moduleListNext]
  simp [undefVarErrorWarnfor, ha, hg, hp, hc]

theorem noModuleWarningsFull : NoModuleWarnings := noModuleWarnings_proven _
theorem noModuleWarningsSmall : NoModuleWarningsReasonable := noModuleWarnings_proven _
theorem noModuleWarningsWeaken (h : NoModuleWarnings) : NoModuleWarningsReasonable := by
  intro m _ _ _ _ _ p o io name _ ha hg hp
  exact h m p o io name trivial ha hg hp

private def cachedColor (allow : Nat → Prop) : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf ShowError m]
    [∀ a, Lean.Order.CCPO (m a)] [Lean.Order.MonoBind m]
    (store : ColorStore m Unit) (eq : Unit → Unit → Bool) (s : ColorState Unit) (entry : Unit × Sym),
    allow s.taken → store.get = pure s → s.dict.find? (fun e => eq e.1 ()) = some entry →
    (∀ (x : Sym) (h : ShowError → m Sym), tryCatchThe ShowError (pure x) h = pure x) →
    get_stacktrace_color store eq () = (do store.lock; store.unlock; pure entry.2)

def CachedColor : Prop := cachedColor (fun _ => True)
def CachedColorReasonable : Prop := cachedColor tiny

private theorem cachedColor_proven (allow : Nat → Prop) : cachedColor allow := by
  intro m _ _ _ _ _ store eq s e _ hget hfind hcatch
  simp [get_stacktrace_color, hget, hfind, hcatch]

theorem cachedColorFull : CachedColor := cachedColor_proven _
theorem cachedColorSmall : CachedColorReasonable := cachedColor_proven _
theorem cachedColorWeaken (h : CachedColor) : CachedColorReasonable := by
  intro m _ _ _ _ _ s eq cs e _ hg hf hc
  exact h m s eq cs e trivial hg hf hc

private def topLevelIP (allow : Int → Prop) : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf ShowError m]
    (p : IOPrims m Unit Unit) (io : Stream) (printType : Stream → Unit → m Unit)
    (codeText modText : Unit → m String) (intText : Clong → m String)
    (stmt : Culong) (out : Clong), allow stmt.val →
    JInt.convert "convert" .i64 stmt.val = .ok out →
    showInterpreterIP p (fun (_ : Unit) => ()) (fun _ => ()) (fun _ => ()) (fun _ => stmt)
      (fun _ => true) printType codeText modText intText io () = (do
        printType io ()
        let md ← modText ()
        printStr p io (" in top-level CodeInfo for " ++ md ++ " at statement " ++ (← intText out)))

def TopLevelInterpreter : Prop := topLevelIP (fun _ => True)
def TopLevelInterpreterReasonable : Prop := topLevelIP ReasonableInt

private theorem topLevelIP_proven (allow : Int → Prop) : topLevelIP allow := by
  intro m _ _ _ p io pty code md num stmt out _ hs
  simp [showInterpreterIP, hs, ofJl]

theorem interpreterFull : TopLevelInterpreter := topLevelIP_proven _
theorem interpreterSmall : TopLevelInterpreterReasonable := topLevelIP_proven _
theorem interpreterWeaken (h : TopLevelInterpreter) : TopLevelInterpreterReasonable := by
  intro m _ _ _ p io pty code md num stmt out _ hs
  exact h m p io pty code md num stmt out trivial hs

def entries : List Entry := [
  { id := "errorshow-extended-cached-color", juliaFile := "base/errorshow.jl"
    juliaFns := ["get_stacktrace_color"]
    statement := "A cache hit returns the stored color, releases the lock and leaves the color cycler untouched."
    source := "base/errorshow.jl:887-889", status := .proven, prop := ``CachedColor, thm := some ``cachedColorFull
    rprop := some ``CachedColorReasonable, rweaken := some ``cachedColorWeaken
    rstatus := .proven, rthm := some ``cachedColorSmall },
  { id := "errorshow-extended-top-level-interpreter", juliaFile := "base/errorshow.jl"
    juliaFns := ["show(::IO, ::InterpreterIP)"]
    statement := "Top-level CodeInfo output shows the module and the checked machine-integer statement, omitting the code renderer."
    source := "base/errorshow.jl:1439-1446", status := .proven, prop := ``TopLevelInterpreter, thm := some ``interpreterFull
    rprop := some ``TopLevelInterpreterReasonable, rweaken := some ``interpreterWeaken
    rstatus := .proven, rthm := some ``interpreterSmall },
  { id := "errorshow-extended-ambiguity-dispatch", juliaFile := "base/errorshow.jl"
    juliaFns := ["showerror(::IO, ::MethodError)"]
    statement := "An ambiguous ordinary call delegates directly to the ambiguity renderer with the original method list and argument types."
    source := "base/errorshow.jl:260-273", status := .proven, prop := ``AmbiguityDispatch, thm := some ``ambiguityFull
    rprop := some ``AmbiguityDispatchReasonable, rweaken := some ``ambiguityWeaken
    rstatus := .proven, rthm := some ``ambiguitySmall },
  { id := "errorshow-extended-bool-typeerror", juliaFile := "base/errorshow.jl"
    juliaFns := ["showerror(::IO, ::TypeError)"]
    statement := "For a Bool expectation the renderer prints the actual value's type in the boolean-context message, then calls the hint."
    source := "base/errorshow.jl:78-105", status := .proven, prop := ``BooleanTypeError, thm := some ``booleanTypeError_proven },
  { id := "errorshow-extended-ambiguity-header", juliaFile := "base/errorshow.jl"
    juliaFns := ["showerror_ambiguous"]
    statement := "With no possible fix and no available candidates, ambiguity output prints the signature, call and header without a candidate body."
    source := "base/errorshow.jl:420-446", status := .proven, prop := ``UncoloredAmbiguousHeader
    thm := some ``uncoloredAmbiguousHeader_proven },
  { id := "errorshow-extended-builtin-candidates", juliaFile := "base/errorshow.jl"
    juliaFns := ["show_method_candidates"]
    statement := "For a built-in callable, candidate display stops without printing after successful argument-type inspection."
    source := "base/errorshow.jl:656-669", status := .proven, prop := ``BuiltinCandidates, thm := some ``builtinFull
    rprop := some ``BuiltinCandidatesReasonable, rweaken := some ``builtinWeaken
    rstatus := .proven, rthm := some ``builtinSmall },
  { id := "errorshow-extended-default-propertynames", juliaFile := "base/errorshow.jl"
    juliaFns := ["_propertynames_bytype"]
    statement := "The default propertynames method suppresses custom property-name inference."
    source := "base/errorshow.jl:1566-1573", status := .proven, prop := ``DefaultPropertyNames
    thm := some ``defaultPropertyNames_proven },
  { id := "errorshow-extended-unknown-fields", juliaFile := "base/errorshow.jl"
    juliaFns := ["fielderror_listfields_hint_handler"]
    statement := "A type without a definite field count emits no field-list hint."
    source := "base/errorshow.jl:1550-1552", status := .proven, prop := ``UnknownFields, thm := some ``unknownFieldsFull
    rprop := some ``UnknownFieldsReasonable, rweaken := some ``unknownFieldsWeaken
    rstatus := .proven, rthm := some ``unknownFieldsSmall },
  { id := "errorshow-extended-unknown-scope", juliaFile := "base/errorshow.jl"
    juliaFns := ["UndefVarError_hint"]
    statement := "A scope outside the recognized module, local or static-parameter cases emits the same hints as an absent scope."
    source := "base/errorshow.jl:1586-1649", status := .proven, prop := ``UnknownScope, thm := some ``unknownScopeFull
    rprop := some ``UnknownScopeReasonable, rweaken := some ``unknownScopeWeaken
    rstatus := .proven, rthm := some ``unknownScopeSmall },
  { id := "errorshow-extended-no-module-warnings", juliaFile := "base/errorshow.jl"
    juliaFns := ["_UndefVarError_warnfor"]
    statement := "Searching no modules with empty warning groups emits no diagnostic and returns false."
    source := "base/errorshow.jl:1651-1696", status := .proven, prop := ``NoModuleWarnings, thm := some ``noModuleWarningsFull
    rprop := some ``NoModuleWarningsReasonable, rweaken := some ``noModuleWarningsWeaken
    rstatus := .proven, rthm := some ``noModuleWarningsSmall }
]

end JuliaLean.ErrorShow.MethodContracts
