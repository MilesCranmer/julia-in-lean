import JuliaLean.base.errorshow
import JuliaLean.Reasonable
import JuliaLean.Registry.Types

namespace JuliaLean.ErrorShow.TypeContracts

open JuliaLean JuliaLean.base.errorshow JuliaLean.base.show JuliaLean.Reasonable JuliaLean.Registry

private abbrev Diff (m : Type → Type) :=
  TypeDiffOps (m := m) (Io := Unit) (V := Unit) (Ty := Unit) Unit Unit Unit Unit Unit Unit
private abbrev Comparison (m : Type → Type) :=
  CompareOps (m := m) (Io := Unit) (V := Unit) (Ty := Unit) Unit Unit Unit Unit Unit Unit
private abbrev Candidates (m : Type → Type) :=
  CandidateOps (m := m) (Io := Unit) (V := Unit) (Ty := Unit) Unit Unit Unit Unit Unit Unit Unit Unit
private abbrev Stream := JIO Unit Unit

/-- Without a DataType or TypeEq signature, comparison stops at the whole type. -/
def NonDatatypeDiff : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf ShowError m]
    [∀ a, Lean.Order.CCPO (m a)] [Lean.Order.MonoBind m]
    (p : IOPrims m Unit Unit) (o : Diff m) (io : Stream) (sig called : Unit) (color topLevel : Bool),
    o.runtime.asDatatype sig = none → o.runtime.isTypeEq sig = false →
    showNamedtupleDiff p o io sig called color topLevel = pure false ∧
    descendParams o io sig called = pure none ∧
    showTypeDiff p o io sig called color topLevel = showTypeMismatch p o io sig color topLevel

theorem nonDatatypeDiff_proven : NonDatatypeDiff := by
  intro m _ _ _ _ _ p o io sig called color top hdata heq
  have hn : showNamedtupleDiff p o io sig called color top = pure false := by
    rw [showNamedtupleDiff.eq_def]
    simp [hdata]
  have hd : descendParams o io sig called = pure none := by
    simp [descendParams, hdata, heq]
  refine ⟨hn, hd, ?_⟩
  rw [showTypeDiff.eq_def]
  simp [hn, hd]

/-- Distinct type names are styled as one object without visiting their parameters. -/
def DifferentDatatypeName : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf ShowError m]
    [∀ a, Lean.Order.CCPO (m a)] [Lean.Order.MonoBind m]
    (p : IOPrims m Unit Unit) (o : Comparison m) (io : Stream) (a b : Unit) (color : String),
    o.diff.runtime.egalName (o.diff.runtime.nameOf a) (o.diff.runtime.nameOf b) = false →
    printWithCompareDatatype p o io a b color =
      o.styled io [fun out => o.printValue out (o.diff.runtime.datatypeValue a)] color false

def DifferentDatatypeNameReasonable : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf ShowError m]
    [∀ a, Lean.Order.CCPO (m a)] [Lean.Order.MonoBind m]
    (p : IOPrims m Unit Unit) (o : Comparison m) (io : Stream) (a b : Unit) (color : String),
    ReasonableInt (color.utf8ByteSize : Int) →
    o.diff.runtime.egalName (o.diff.runtime.nameOf a) (o.diff.runtime.nameOf b) = false →
    printWithCompareDatatype p o io a b color =
      o.styled io [fun out => o.printValue out (o.diff.runtime.datatypeValue a)] color false

theorem differentDatatypeName_proven : DifferentDatatypeName := by
  intro m _ _ _ _ _ p o io a b color h
  rw [printWithCompareDatatype.eq_def]
  simp [h]

theorem differentDatatypeName_weaken (h : DifferentDatatypeName) : DifferentDatatypeNameReasonable := by
  intro m _ _ _ _ _ p o io a b c _ hn
  exact h m p o io a b c hn

theorem differentDatatypeName_reasonable : DifferentDatatypeNameReasonable :=
  differentDatatypeName_weaken differentDatatypeName_proven

/-- An undefined module needs no resolution or parent lookup. -/
def NoModuleResolution : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf ShowError m]
    [∀ a, Lean.Order.CCPO (m a)] [Lean.Order.MonoBind m] (o : Diff m) (name : Unit),
    o.moduleDefined name = false → resolvesToSelf o name = pure true

theorem noModuleResolution_proven : NoModuleResolution := by
  intro m _ _ _ _ _ o name h
  simp [resolvesToSelf, h]

private def noShadowedMethods (restrict : Nat → Prop) : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf ShowError m]
    [∀ a, Lean.Order.CCPO (m a)] [Lean.Order.MonoBind m]
    (p : IOPrims m Unit Unit) (o : Candidates m) (signature : Unit → Unit) (io : Stream) (f : Unit)
    (args : List Unit), restrict args.length → o.reflection.methods f = pure [] →
    showShadowedTypeHint p o signature io f args = pure ()

def NoShadowedMethods : Prop := noShadowedMethods (fun _ => True)
def NoShadowedMethodsReasonable : Prop := noShadowedMethods (fun n => ReasonableInt (n : Int))

private theorem noShadowedMethods_proven (restrict : Nat → Prop) : noShadowedMethods restrict := by
  intro m _ _ _ _ _ p o signature io f args _ h
  simp [showShadowedTypeHint, h]

theorem noShadow_proven : NoShadowedMethods := noShadowedMethods_proven _
theorem noShadow_reasonable : NoShadowedMethodsReasonable := noShadowedMethods_proven _
theorem noShadow_weaken (h : NoShadowedMethods) : NoShadowedMethodsReasonable := by
  intro m _ _ _ _ _ p o s io f a _ hn
  exact h m p o s io f a trivial hn

def entries : List Entry := [
  { id := "errorshow-extended-nondatatype-diff", juliaFile := "base/errorshow.jl"
    juliaFns := ["show_type_diff", "show_namedtuple_diff", "descend_params"]
    statement := "A signature that is neither DataType nor TypeEq never descends into parameters or prints NamedTuple syntax."
    source := "base/errorshow.jl:466-493,513-574", status := .proven
    prop := ``NonDatatypeDiff, thm := some ``nonDatatypeDiff_proven },
  { id := "errorshow-extended-different-datatype-name", juliaFile := "base/errorshow.jl"
    juliaFns := ["print_with_compare(::IO, ::DataType, ::DataType, ::Symbol)"]
    statement := "Distinct DataType names style the whole left type as a single mismatch."
    source := "base/errorshow.jl:215-233", status := .proven
    prop := ``DifferentDatatypeName, thm := some ``differentDatatypeName_proven
    rprop := some ``DifferentDatatypeNameReasonable, rweaken := some ``differentDatatypeName_weaken
    rstatus := .proven, rthm := some ``differentDatatypeName_reasonable },
  { id := "errorshow-extended-no-module-resolution", juliaFile := "base/errorshow.jl"
    juliaFns := ["_resolves_to_self"]
    statement := "A TypeName with undefined module resolves to itself without looking up a binding or parent module."
    source := "base/errorshow.jl:592-601", status := .proven
    prop := ``NoModuleResolution, thm := some ``noModuleResolution_proven },
  { id := "errorshow-extended-no-shadowed-methods", juliaFile := "base/errorshow.jl"
    juliaFns := ["show_shadowed_type_hint"]
    statement := "A callable with no methods emits no type-shadowing hints, regardless of the argument types."
    source := "base/errorshow.jl:603-654", status := .proven
    prop := ``NoShadowedMethods, thm := some ``noShadow_proven
    rprop := some ``NoShadowedMethodsReasonable, rweaken := some ``noShadow_weaken
    rstatus := .proven, rthm := some ``noShadow_reasonable }
]

end JuliaLean.ErrorShow.TypeContracts
