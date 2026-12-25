import JuliaLean.base.gcutils
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.gcutils

open JuliaLean JuliaLean.Registry JuliaLean.base.gcutils JuliaLean.base.expr

def PreserveExpansion : Prop :=
  ∀ (L : Type) (names : List String) (body : Value L),
    GC.preserve (names.map Value.symbol ++ [body]) =
      .ok (.expr "escape" [.expr "gc_preserve" (body :: names.map Value.symbol)])

def PreserveRejectsNonSymbols : Prop :=
  ∀ (L : Type) (names : List String) (bad : Value L) (tail : List (Value L))
    (body : Value L),
    (∀ name, bad ≠ .symbol name) →
    GC.preserve (names.map Value.symbol ++ bad :: tail ++ [body]) =
      .error (.errorException "Preserved variable must be a symbol")

def PreserveEmptyArguments : Prop :=
  ∀ L : Type, GC.preserve ([] : List (Value L)) =
    .error (.boundsError [] (JInt.lit .i64 0))

theorem validatePreservedSymbols_valid (L : Type) (names : List String) :
    GC.validatePreservedSymbols (names.map (Value.symbol (L := L))) = .ok () := by
  induction names with
  | nil => rfl
  | cons name names ih => simpa [GC.validatePreservedSymbols] using ih

theorem validatePreservedSymbols_invalid (L : Type) (names : List String)
    (bad : Value L) (tail : List (Value L)) (h : ∀ name, bad ≠ .symbol name) :
    GC.validatePreservedSymbols (names.map Value.symbol ++ bad :: tail) =
      .error (.errorException "Preserved variable must be a symbol") := by
  induction names with
  | nil =>
    cases bad <;> simp_all [GC.validatePreservedSymbols]
  | cons name names ih => simpa [GC.validatePreservedSymbols] using ih

theorem preserveExpansion_proven : PreserveExpansion := by
  intro L names body
  simp [GC.preserve, validatePreservedSymbols_valid, base.expr.esc, base.expr.mkExpr,
    bind, Except.bind, pure, Except.pure]

theorem preserveRejectsNonSymbols_proven : PreserveRejectsNonSymbols := by
  intro L names bad tail body h
  have hargs : names.map Value.symbol ++ bad :: tail ++ [body] =
      (names.map Value.symbol ++ bad :: tail) ++ [body] := by
    simp [List.append_assoc]
  have hdrop : (names.map Value.symbol ++ bad :: tail ++ [body]).dropLast =
      names.map Value.symbol ++ bad :: tail := by
    rw [hargs, List.dropLast_concat]
  unfold GC.preserve
  simp only [hdrop, validatePreservedSymbols_invalid L names bad tail h,
    bind, Except.bind]

theorem preserveEmptyArguments_proven : PreserveEmptyArguments := by
  intro L
  rfl

def FinalizerReturnsObject : Prop :=
  ∀ (O F TS P T MO : Type) (ops : GcOps Jl O F TS P T MO JlError)
    (f : F) (object returned : O),
    (finalizer ops f object = .ok returned → returned = object) ∧
    (finalizerPointer ops f object = .ok returned → returned = object)

theorem finalizerReturnsObject_proven : FinalizerReturnsObject := by
  intro O F TS P T MO ops f object returned
  constructor
  · intro h
    cases hc : checkMutable ops object <;>
      cases hr : ops.registerFinalizer f object <;>
      simp_all [finalizer, bind, Except.bind, pure, Except.pure]
  · intro h
    cases hc : checkMutable ops object with
    | error error => simp [finalizerPointer, hc, bind, Except.bind] at h
    | ok value =>
      cases ht : ops.currentThreadState with
      | error error => simp [finalizerPointer, hc, ht, bind, Except.bind] at h
      | ok state =>
        cases hp : ops.registerPointerFinalizer state object f <;>
          simp_all [finalizerPointer, bind, Except.bind, pure, Except.pure]

theorem enableFinalizersBool_true
    {m : Type → Type} [Monad m] {O F TS P T MO E : Type}
    (ops : GcOps m O F TS P T MO E) :
    GC.enableFinalizersBool ops true = GC.enableFinalizers ops := rfl

theorem enableFinalizersBool_false
    {m : Type → Type} [Monad m] {O F TS P T MO E : Type}
    (ops : GcOps m O F TS P T MO E) :
    GC.enableFinalizersBool ops false = GC.disableFinalizers ops := rfl

theorem gcActiveImplNative_null
    (jlCstrToString : JuliaLean.base.pointer.Ptr (JInt .u8) →
      JuliaLean.base.strings.string.CStringOutcome (List UInt8)) :
    GC.gcActiveImplNative (fun _ => ⟨JInt.lit .u64 0⟩) jlCstrToString =
      .juliaError (.jl (.argumentError "cannot convert NULL to string")) := rfl

def entries : List Entry := [
  { id := "gcutils-preserve-expansion", juliaFile := "base/gcutils.jl",
    juliaFns := ["@preserve"],
    statement := "For every list of protected variable names and every body expression, @preserve emits one escaped gc_preserve expression with the body first and the variables in their original order.",
    source := "base/gcutils.jl:237-243 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``PreserveExpansion, thm := some ``preserveExpansion_proven },
  { id := "gcutils-preserve-rejects-nonsymbol", juliaFile := "base/gcutils.jl",
    juliaFns := ["@preserve"],
    statement := "A protected argument that is not a Symbol raises the exact preserved-variable ErrorException after any preceding valid variables, regardless of the later arguments or body.",
    source := "base/gcutils.jl:237-243 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``PreserveRejectsNonSymbols,
    thm := some ``preserveRejectsNonSymbols_proven },
  { id := "gcutils-preserve-empty-arguments", juliaFile := "base/gcutils.jl",
    juliaFns := ["@preserve"],
    statement := "Expanding @preserve with no arguments raises BoundsError when it reads the absent body.",
    source := "base/gcutils.jl:237-243 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``PreserveEmptyArguments,
    thm := some ``preserveEmptyArguments_proven },
  { id := "gcutils-finalizer-returns-object", juliaFile := "base/gcutils.jl",
    juliaFns := ["finalizer(f,o)", "finalizer(f::Ptr{Cvoid},o)"],
    statement := "Whenever either finalizer registration method returns successfully, it returns the original object, independently of the runtime registration result.",
    source := "base/gcutils.jl:87-98 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``FinalizerReturnsObject,
    thm := some ``finalizerReturnsObject_proven }
]

end JuliaLean.Proofs.base.gcutils
