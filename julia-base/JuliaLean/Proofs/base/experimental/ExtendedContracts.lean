import JuliaLean.base.experimental
import JuliaLean.Registry.Types
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.experimental.ExtendedContracts

open JuliaLean.base.experimental (ErrorHintOps registerErrorHintIdDict showErrorHintsIdDict)
open JuliaLean.src.identity_runtime (M Word World Error)
open JuliaLean.Registry
open JuliaLean.Reasonable (ReasonableInt)

private def RegistrationAt (calls : JuliaLean.base.iddict.Callees) (registry : Word)
    (typename : Word → Word) (empty : Unit → M Word) (push : Word → Word → Word → M Unit)
    (ty handler : Word) (w : World) : Prop :=
  let lookup := JuliaLean.base.iddict.getBangCallable calls empty registry (typename ty)
  let register := registerErrorHintIdDict calls registry typename empty push handler ty
  (∀ err w', lookup w = some (.error err, w') → register w = some (.error err, w')) ∧
  (∀ vec w', lookup w = some (.ok vec, w') → register w = push vec ty handler w')

def NativeRegistration : Prop := ∀ calls registry typename empty push ty handler w,
  RegistrationAt calls registry typename empty push ty handler w

def NativeRegistrationReasonable : Prop := ∀ calls registry typename empty push ty handler w,
  RegistrationAt calls registry typename empty push ty handler w

theorem nativeRegistration_proven : NativeRegistration := by
  intro calls registry typename empty push ty handler w
  unfold RegistrationAt registerErrorHintIdDict JuliaLean.base.experimental.registerErrorHintNative
  constructor
  · intro e w' h; simp [bind, JuliaLean.base.iterators.bind, h]
  · intro vec w' h; simp [bind, JuliaLean.base.iterators.bind, h]

theorem nativeRegistration_weaken : NativeRegistration → NativeRegistrationReasonable := id
theorem nativeRegistration_reasonable : NativeRegistrationReasonable := nativeRegistration_proven

private def HintAt {H IO A : Type} (calls : JuliaLean.base.iddict.Callees) (registry : Word)
    (typename : Word → Word) (empty : M Word) (decode : Word → M (List (Word × H)))
    (ops : ErrorHintOps M Word H IO Error A) (io : IO) (e : Error) (args : List A) (w : World) : Prop :=
  ∀ w', ops.hintsDisabled w = some (.ok true, w') →
    showErrorHintsIdDict calls registry typename empty decode ops io e args w = some (.ok (), w')

def NativeHintsDisabled : Prop := ∀ {H IO A : Type} calls registry typename empty
    (decode : Word → M (List (Word × H))) ops (io : IO) e (args : List A) w,
  HintAt calls registry typename empty decode ops io e args w

def NativeHintsDisabledReasonable : Prop := ∀ {H IO A : Type} calls registry typename empty
    (decode : Word → M (List (Word × H))) ops (io : IO) e (args : List A) w,
  ReasonableInt args.length → HintAt calls registry typename empty decode ops io e args w

theorem nativeHintsDisabled_proven : NativeHintsDisabled := by
  intro H IO A calls registry typename empty decode ops io e args w w' h
  simp [showErrorHintsIdDict, JuliaLean.base.experimental.showErrorHints, bind,
    JuliaLean.base.iterators.bind, h, pure, JuliaLean.base.iterators.ret]

theorem nativeHintsDisabled_weaken : NativeHintsDisabled → NativeHintsDisabledReasonable := by
  intro h H IO A c r t z d ops i e args w _
  exact h c r t z d ops i e args w

theorem nativeHintsDisabled_reasonable : NativeHintsDisabledReasonable :=
  nativeHintsDisabled_weaken nativeHintsDisabled_proven

def entries : List Entry := [
  { id := "experimental-hint-registration-native-identity-lookup", juliaFile := "base/experimental.jl",
    juliaFns := ["register_error_hint"], source := "base/experimental.jl:331-337",
    statement := "Registration looks up or allocates the handler vector by TypeName identity, propagates lookup failures, and appends the original exception type and handler to the returned vector.",
    status := .proven, prop := ``NativeRegistration, thm := some ``nativeRegistration_proven,
    rprop := some ``NativeRegistrationReasonable, rstatus := .proven,
    rweaken := some ``nativeRegistration_weaken, rthm := some ``nativeRegistration_reasonable },
  { id := "experimental-disabled-hints-skip-native-lookup", juliaFile := "base/experimental.jl",
    juliaFns := ["show_error_hints"], source := "base/experimental.jl:354-374",
    statement := "Disabled error hints return without reading the identity dictionary or running a handler.",
    status := .proven, prop := ``NativeHintsDisabled, thm := some ``nativeHintsDisabled_proven,
    rprop := some ``NativeHintsDisabledReasonable, rstatus := .proven,
    rweaken := some ``nativeHintsDisabled_weaken, rthm := some ``nativeHintsDisabled_reasonable }
]

end JuliaLean.Proofs.base.experimental.ExtendedContracts
