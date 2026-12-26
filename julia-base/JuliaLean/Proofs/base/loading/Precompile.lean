import JuliaLean.base.loading
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.loading.Models2Group4

open JuliaLean JuliaLean.base.loading JuliaLean.base.loading.Models2Group4

/-- Observe the existing loading effect carrier without altering its
exception representation or losing the world attached to a failure.
Julia source: base/loading.jl:5563-5569. -/
-- Source: base/loading.jl:5557-5569 @ 66a914b83c971861d1ff169732955a965a517586
-- """
--     isprecompilable(f, argtypes::Tuple{Vararg{Any}})
-- 
-- Check, as far as is possible without actually compiling, if the given
-- function `f` can be compiled for the argument tuple (of types) `argtypes`.
-- """
-- function isprecompilable(@nospecialize(f), @nospecialize(argtypes::Tuple))
--     isprecompilable(Tuple{Core.Typeof(f), argtypes...})
-- end
-- 
-- function isprecompilable(@nospecialize(argt::Type))
--     ccall(:jl_is_compilable, Int32, (Any,), hint_call_signature(argt)) != 0
-- end
-- /Source
def observePrecompilable {E W A : Type}
    (action : ExceptT (LErr E) (StateT W Option) A) (world : W) :
    Option (Except (LErr E) A × W) :=
  StateT.run (ExceptT.run action) world

/-- Distinguish runtime type-construction values, the native C Int32
result, and an arbitrary custom method result. These are observation tags.
Julia source: base/loading.jl:5563-5569. -/
-- Source: base/loading.jl:5557-5569 @ 66a914b83c971861d1ff169732955a965a517586
-- """
--     isprecompilable(f, argtypes::Tuple{Vararg{Any}})
-- 
-- Check, as far as is possible without actually compiling, if the given
-- function `f` can be compiled for the argument tuple (of types) `argtypes`.
-- """
-- function isprecompilable(@nospecialize(f), @nospecialize(argtypes::Tuple))
--     isprecompilable(Tuple{Core.Typeof(f), argtypes...})
-- end
-- 
-- function isprecompilable(@nospecialize(argt::Type))
--     ccall(:jl_is_compilable, Int32, (Any,), hint_call_signature(argt)) != 0
-- end
-- /Source
inductive PrecompilableKind where
  | value
  | int32
  | returned

/-- Native C results retain their fixed-width carrier. Type construction
and arbitrary custom returns preserve their entire runtime value domains.
Julia source: base/loading.jl:5563-5569. -/
-- Source: base/loading.jl:5557-5569 @ 66a914b83c971861d1ff169732955a965a517586
-- """
--     isprecompilable(f, argtypes::Tuple{Vararg{Any}})
-- 
-- Check, as far as is possible without actually compiling, if the given
-- function `f` can be compiled for the argument tuple (of types) `argtypes`.
-- """
-- function isprecompilable(@nospecialize(f), @nospecialize(argtypes::Tuple))
--     isprecompilable(Tuple{Core.Typeof(f), argtypes...})
-- end
-- 
-- function isprecompilable(@nospecialize(argt::Type))
--     ccall(:jl_is_compilable, Int32, (Any,), hint_call_signature(argt)) != 0
-- end
-- /Source
def PrecompilableResponse (L : Type) : PrecompilableKind → Type
  | .value => PrecompilableValue L
  | .int32 => JInt .i32
  | .returned => DispatchValue (PrecompilableValue L)

/-- Requests retain exact native type parameters, splat grouping and
function identities. Separate final Base and custom requests make selection
observable. No request stands for Typeof or the entire wrapper body.
Julia source: base/loading.jl:5563-5569. -/
-- Source: base/loading.jl:5557-5569 @ 66a914b83c971861d1ff169732955a965a517586
-- """
--     isprecompilable(f, argtypes::Tuple{Vararg{Any}})
-- 
-- Check, as far as is possible without actually compiling, if the given
-- function `f` can be compiled for the argument tuple (of types) `argtypes`.
-- """
-- function isprecompilable(@nospecialize(f), @nospecialize(argtypes::Tuple))
--     isprecompilable(Tuple{Core.Typeof(f), argtypes...})
-- end
-- 
-- function isprecompilable(@nospecialize(argt::Type))
--     ccall(:jl_is_compilable, Int32, (Any,), hint_call_signature(argt)) != 0
-- end
-- /Source
inductive PrecompilableRequest (L : Type) : PrecompilableKind → Type where
  | customTypeof (function : PrecompilableValue L) : PrecompilableRequest L .value
  | typeApplication (typeConstructor : PrecompilableValue L)
      (parameters : List (PrecompilableValue L)) : PrecompilableRequest L .value
  | splat (iteration : PrecompilableValue L)
      (arguments : List (PrecompilableValue L)) : PrecompilableRequest L .value
  | query (signature : PrecompilableValue L) : PrecompilableRequest L .int32
  | custom (signature : PrecompilableValue L) : PrecompilableRequest L .returned

/-- One actual primitive or selected method observation includes its
complete result or exception and both worlds. Witnesses are subsequently
checked against actual observations, not accepted as correctness premises.
Julia source: base/loading.jl:5563-5569. -/
-- Source: base/loading.jl:5557-5569 @ 66a914b83c971861d1ff169732955a965a517586
-- """
--     isprecompilable(f, argtypes::Tuple{Vararg{Any}})
-- 
-- Check, as far as is possible without actually compiling, if the given
-- function `f` can be compiled for the argument tuple (of types) `argtypes`.
-- """
-- function isprecompilable(@nospecialize(f), @nospecialize(argtypes::Tuple))
--     isprecompilable(Tuple{Core.Typeof(f), argtypes...})
-- end
-- 
-- function isprecompilable(@nospecialize(argt::Type))
--     ccall(:jl_is_compilable, Int32, (Any,), hint_call_signature(argt)) != 0
-- end
-- /Source
structure PrecompilableEvent (W L : Type) where
  kind : PrecompilableKind
  request : PrecompilableRequest L kind
  before : W
  outcome : Except (LErr (PrecompilableValue L)) (PrecompilableResponse L kind)
  after : W

/-- Read a successful earlier runtime value without manufacturing a
default for an absent, failed or differently typed observation.
Julia source: base/loading.jl:5563-5569. -/
-- Source: base/loading.jl:5557-5569 @ 66a914b83c971861d1ff169732955a965a517586
-- """
--     isprecompilable(f, argtypes::Tuple{Vararg{Any}})
-- 
-- Check, as far as is possible without actually compiling, if the given
-- function `f` can be compiled for the argument tuple (of types) `argtypes`.
-- """
-- function isprecompilable(@nospecialize(f), @nospecialize(argtypes::Tuple))
--     isprecompilable(Tuple{Core.Typeof(f), argtypes...})
-- end
-- 
-- function isprecompilable(@nospecialize(argt::Type))
--     ccall(:jl_is_compilable, Int32, (Any,), hint_call_signature(argt)) != 0
-- end
-- /Source
def precompilableValueAt {W L : Type}
    (events : List (PrecompilableEvent W L)) (slot : Nat) : Option (PrecompilableValue L) :=
  match events[slot]? with
  | some ⟨.value, _, _, .ok value, _⟩ => some value
  | _ => none

/-- Custom Core.Typeof contributes an effectful observation. Selected
Base does so only for a type-valued argument; its ordinary typeof branch is
pure. This is source dispatch metadata, not a selected-callee result law.
Julia source: base/loading.jl:5563-5569; base/boot.jl:297-309. -/
-- Source: base/loading.jl:5557-5569 @ 66a914b83c971861d1ff169732955a965a517586
-- """
--     isprecompilable(f, argtypes::Tuple{Vararg{Any}})
-- 
-- Check, as far as is possible without actually compiling, if the given
-- function `f` can be compiled for the argument tuple (of types) `argtypes`.
-- """
-- function isprecompilable(@nospecialize(f), @nospecialize(argtypes::Tuple))
--     isprecompilable(Tuple{Core.Typeof(f), argtypes...})
-- end
-- 
-- function isprecompilable(@nospecialize(argt::Type))
--     ccall(:jl_is_compilable, Int32, (Any,), hint_call_signature(argt)) != 0
-- end
-- /Source
def precompilableHasTypeofCall {W L : Type}
    (core : JuliaLean.base.boot.CoreOps W (PrecompilableLeaf L))
    (typeOfSelection : PrecompilableValue L → PrecompilableSelection)
    (function : PrecompilableValue L) : Bool :=
  match typeOfSelection function with
  | .base => core.isa function (JuliaLean.base.boot.coreV core "Type")
  | .custom => true

/-- Independent source-slot and argument constraints. Selected custom Core.Typeof contributes an unrestricted effectful value.
Selected Base on a type value requires one Type or TypeEgal application;
selected Base on any other value contributes its native typeof result. The following splat preserves
every original tuple field, including invalid parameters. The final request
must use the preceding signature and its actual Base/custom selection.
Every causal reference is strictly earlier than its request slot.
Julia documentation: base/boot.jl:297-309.
Julia source: base/loading.jl:5563-5569. -/
-- Source: base/loading.jl:5557-5569 @ 66a914b83c971861d1ff169732955a965a517586
-- """
--     isprecompilable(f, argtypes::Tuple{Vararg{Any}})
-- 
-- Check, as far as is possible without actually compiling, if the given
-- function `f` can be compiled for the argument tuple (of types) `argtypes`.
-- """
-- function isprecompilable(@nospecialize(f), @nospecialize(argtypes::Tuple))
--     isprecompilable(Tuple{Core.Typeof(f), argtypes...})
-- end
-- 
-- function isprecompilable(@nospecialize(argt::Type))
--     ccall(:jl_is_compilable, Int32, (Any,), hint_call_signature(argt)) != 0
-- end
-- /Source
def PrecompilableRequestAllowed {W L : Type}
    (core : JuliaLean.base.boot.CoreOps W (PrecompilableLeaf L))
    (typeOfSelection : PrecompilableValue L → PrecompilableSelection)
    (selection : PrecompilableValue L → PrecompilableSelection)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (events : List (PrecompilableEvent W L)) (slot : Nat)
    {kind : PrecompilableKind} (request : PrecompilableRequest L kind) : Prop :=
  match request with
  | .customTypeof actualFunction =>
      typeOfSelection function = .custom ∧ slot = 0 ∧ actualFunction = function
  | .typeApplication typeConstructor parameters =>
      typeOfSelection function = .base ∧
      core.isa function (JuliaLean.base.boot.coreV core "Type") = true ∧
      slot = 0 ∧ parameters = [function] ∧
      typeConstructor = JuliaLean.base.boot.coreV core
        (if core.hasFreeTypevars function then "Type" else "TypeEgal")
  | .splat iteration arguments =>
      slot = (if precompilableHasTypeofCall core typeOfSelection function then 1 else 0) ∧
      iteration = .leaf (.inl PrecompilableBuiltin.baseIterate) ∧
      ∃ functionType,
        ((precompilableHasTypeofCall core typeOfSelection function = true ∧
            precompilableValueAt events 0 = some functionType) ∨
         (precompilableHasTypeofCall core typeOfSelection function = false ∧
            functionType = .leaf (core.typeOf function))) ∧
        arguments = [.leaf (.inl PrecompilableBuiltin.coreApplyType),
          .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", functionType]),
          .leaf (core.tuple argtypes.values)]
  | .query signature =>
      slot = (if precompilableHasTypeofCall core typeOfSelection function then 2 else 1) ∧
      precompilableValueAt events (slot - 1) = some signature ∧ selection signature = .base
  | .custom signature =>
      slot = (if precompilableHasTypeofCall core typeOfSelection function then 2 else 1) ∧
      precompilableValueAt events (slot - 1) = some signature ∧ selection signature = .custom

/-- World continuity retains mutations before all errors. An empty
prefix has the same incoming and outgoing world.
Julia source: base/loading.jl:5563-5569. -/
-- Source: base/loading.jl:5557-5569 @ 66a914b83c971861d1ff169732955a965a517586
-- """
--     isprecompilable(f, argtypes::Tuple{Vararg{Any}})
-- 
-- Check, as far as is possible without actually compiling, if the given
-- function `f` can be compiled for the argument tuple (of types) `argtypes`.
-- """
-- function isprecompilable(@nospecialize(f), @nospecialize(argtypes::Tuple))
--     isprecompilable(Tuple{Core.Typeof(f), argtypes...})
-- end
-- 
-- function isprecompilable(@nospecialize(argt::Type))
--     ccall(:jl_is_compilable, Int32, (Any,), hint_call_signature(argt)) != 0
-- end
-- /Source
inductive PrecompilableWorldChain {W L : Type} :
    W → W → List (PrecompilableEvent W L) → Prop where
  | empty (world : W) : PrecompilableWorldChain (L := L) world world []
  | step (event : PrecompilableEvent W L) (finalWorld : W)
      (events : List (PrecompilableEvent W L))
      (following : PrecompilableWorldChain event.after finalWorld events) :
      PrecompilableWorldChain event.before finalWorld (event :: events)

/-- Each event occupies its unique allowed source slot. No operation
can appear after the selected unary query or custom method.
Julia source: base/loading.jl:5563-5569. -/
-- Source: base/loading.jl:5557-5569 @ 66a914b83c971861d1ff169732955a965a517586
-- """
--     isprecompilable(f, argtypes::Tuple{Vararg{Any}})
-- 
-- Check, as far as is possible without actually compiling, if the given
-- function `f` can be compiled for the argument tuple (of types) `argtypes`.
-- """
-- function isprecompilable(@nospecialize(f), @nospecialize(argtypes::Tuple))
--     isprecompilable(Tuple{Core.Typeof(f), argtypes...})
-- end
-- 
-- function isprecompilable(@nospecialize(argt::Type))
--     ccall(:jl_is_compilable, Int32, (Any,), hint_call_signature(argt)) != 0
-- end
-- /Source
def PrecompilableCallOrder {W L : Type}
    (core : JuliaLean.base.boot.CoreOps W (PrecompilableLeaf L))
    (typeOfSelection : PrecompilableValue L → PrecompilableSelection)
    (selection : PrecompilableValue L → PrecompilableSelection)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (events : List (PrecompilableEvent W L)) : Prop :=
  ∀ slot event, events[slot]? = some event →
    PrecompilableRequestAllowed core typeOfSelection selection function argtypes events slot event.request

/-- Only a successful event may precede another source operation.
Its result kind and slot are checked independently by the request protocol.
Julia source: base/loading.jl:5563-5569. -/
-- Source: base/loading.jl:5557-5569 @ 66a914b83c971861d1ff169732955a965a517586
-- """
--     isprecompilable(f, argtypes::Tuple{Vararg{Any}})
-- 
-- Check, as far as is possible without actually compiling, if the given
-- function `f` can be compiled for the argument tuple (of types) `argtypes`.
-- """
-- function isprecompilable(@nospecialize(f), @nospecialize(argtypes::Tuple))
--     isprecompilable(Tuple{Core.Typeof(f), argtypes...})
-- end
-- 
-- function isprecompilable(@nospecialize(argt::Type))
--     ccall(:jl_is_compilable, Int32, (Any,), hint_call_signature(argt)) != 0
-- end
-- /Source
def PrecompilableSucceeded {W L : Type} (event : PrecompilableEvent W L) : Prop :=
  match event.outcome with
  | .ok _ => True
  | .error _ => False

/-- The terminal outcome is an unchanged exception, the mathematical
nonzero classification of the final signed Int32 C result, or the exact
arbitrary custom return. A successful type construction cannot terminate
the wrapper early. No Bool coercion is imposed on a custom result.
Julia source: base/loading.jl:5563-5569. -/
-- Source: base/loading.jl:5557-5569 @ 66a914b83c971861d1ff169732955a965a517586
-- """
--     isprecompilable(f, argtypes::Tuple{Vararg{Any}})
-- 
-- Check, as far as is possible without actually compiling, if the given
-- function `f` can be compiled for the argument tuple (of types) `argtypes`.
-- """
-- function isprecompilable(@nospecialize(f), @nospecialize(argtypes::Tuple))
--     isprecompilable(Tuple{Core.Typeof(f), argtypes...})
-- end
-- 
-- function isprecompilable(@nospecialize(argt::Type))
--     ccall(:jl_is_compilable, Int32, (Any,), hint_call_signature(argt)) != 0
-- end
-- /Source
def PrecompilableLastResult {W L : Type} (event : PrecompilableEvent W L)
    (result : Except (LErr (PrecompilableValue L)) (DispatchValue (PrecompilableValue L))) : Prop :=
  match event with
  | ⟨_, _, _, .error error, _⟩ => result = .error error
  | ⟨.int32, _, _, .ok code, _⟩ =>
      ∃ value, result = .ok (.bool value) ∧ (value = true ↔ code.val ≠ 0)
  | ⟨.returned, _, _, .ok value, _⟩ => result = .ok value
  | _ => False

/-- An independent finite protocol requires a successful prefix, exact
source arguments and continuous worlds before its one legal terminal event.
All invalid tuple fields and native failures remain in the input domain.
Julia source: base/loading.jl:5563-5569. -/
-- Source: base/loading.jl:5557-5569 @ 66a914b83c971861d1ff169732955a965a517586
-- """
--     isprecompilable(f, argtypes::Tuple{Vararg{Any}})
-- 
-- Check, as far as is possible without actually compiling, if the given
-- function `f` can be compiled for the argument tuple (of types) `argtypes`.
-- """
-- function isprecompilable(@nospecialize(f), @nospecialize(argtypes::Tuple))
--     isprecompilable(Tuple{Core.Typeof(f), argtypes...})
-- end
-- 
-- function isprecompilable(@nospecialize(argt::Type))
--     ccall(:jl_is_compilable, Int32, (Any,), hint_call_signature(argt)) != 0
-- end
-- /Source
def PrecompilableTerminal {W L : Type}
    (core : JuliaLean.base.boot.CoreOps W (PrecompilableLeaf L))
    (typeOfSelection : PrecompilableValue L → PrecompilableSelection)
    (selection : PrecompilableValue L → PrecompilableSelection)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (world : W)
    (result : Except (LErr (PrecompilableValue L)) (DispatchValue (PrecompilableValue L)))
    (finalWorld : W) (events : List (PrecompilableEvent W L)) : Prop :=
  events.length ≤ 3 ∧ PrecompilableCallOrder core typeOfSelection selection function argtypes events ∧
  PrecompilableWorldChain world finalWorld events ∧
  ∃ («prefix» : List (PrecompilableEvent W L)) (last : PrecompilableEvent W L),
    events = «prefix» ++ [last] ∧
    (∀ event, event ∈ «prefix» → PrecompilableSucceeded event) ∧
    PrecompilableLastResult last result

/-- The C query on the signature that `hint_call_signature` returns.
Julia source: base/loading.jl:5567-5569. -/
def precompilableQuery {X Y D CI CF Version L : Type}
    (o : LOps X Y (PrecompilableValue L) D CI CF Version)
    (ops : PrecompilableCompilerOps o) (signature : PrecompilableValue L) : LM o (JInt .i32) := do
  ops.isCompilable (← ops.hintCallSignature signature)

private theorem isprecompilable_type_query {X Y D CI CF Version L : Type}
    (o : LOps X Y (PrecompilableValue L) D CI CF Version)
    (ops : PrecompilableCompilerOps o) (signature : PrecompilableValue L) :
    isprecompilable_type o ops signature =
      (precompilableQuery o ops signature >>= fun code => pure (code.val != 0)) := by
  unfold isprecompilable_type precompilableQuery
  simp only [bind_assoc]

/-- Interpret only a single recorded primitive or selected request.
This is not an expected-result function for the wrapper or its signature
helper. It uses the existing Core adapter and typed C interface unchanged.
Julia source: base/loading.jl:5563-5569. -/
-- Source: base/loading.jl:5557-5569 @ 66a914b83c971861d1ff169732955a965a517586
-- """
--     isprecompilable(f, argtypes::Tuple{Vararg{Any}})
-- 
-- Check, as far as is possible without actually compiling, if the given
-- function `f` can be compiled for the argument tuple (of types) `argtypes`.
-- """
-- function isprecompilable(@nospecialize(f), @nospecialize(argtypes::Tuple))
--     isprecompilable(Tuple{Core.Typeof(f), argtypes...})
-- end
-- 
-- function isprecompilable(@nospecialize(argt::Type))
--     ccall(:jl_is_compilable, Int32, (Any,), hint_call_signature(argt)) != 0
-- end
-- /Source
def precompilableRequestAction {X Y D CI CF Version L : Type}
    (o : LOps X Y (PrecompilableValue L) D CI CF Version)
    (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
    (typeOfOps : PrecompilableTypeofOps o)
    (dispatch : PrecompilableDispatch o)
    {kind : PrecompilableKind} (request : PrecompilableRequest L kind) :
    LM o (PrecompilableResponse L kind) :=
  match request with
  | .customTypeof function => typeOfOps.custom function
  | .typeApplication typeConstructor parameters =>
      liftPrecompilableCore o (core.applyType typeConstructor parameters)
  | .splat iteration arguments =>
      liftPrecompilableCore o (core.applyIterate iteration arguments)
  | .query signature => precompilableQuery o dispatch.compiler signature
  | .custom signature => dispatch.custom signature

/-- Verify each event against its actual primitive observation. An
existential trace cannot invent results, turn a failure into success, or
forge a before/after world; all call implementations are universally quantified.
Julia source: base/loading.jl:5563-5569. -/
-- Source: base/loading.jl:5557-5569 @ 66a914b83c971861d1ff169732955a965a517586
-- """
--     isprecompilable(f, argtypes::Tuple{Vararg{Any}})
-- 
-- Check, as far as is possible without actually compiling, if the given
-- function `f` can be compiled for the argument tuple (of types) `argtypes`.
-- """
-- function isprecompilable(@nospecialize(f), @nospecialize(argtypes::Tuple))
--     isprecompilable(Tuple{Core.Typeof(f), argtypes...})
-- end
-- 
-- function isprecompilable(@nospecialize(argt::Type))
--     ccall(:jl_is_compilable, Int32, (Any,), hint_call_signature(argt)) != 0
-- end
-- /Source
def PrecompilableActualEvents {X Y D CI CF Version L : Type}
    (o : LOps X Y (PrecompilableValue L) D CI CF Version)
    (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
    (typeOfOps : PrecompilableTypeofOps o)
    (dispatch : PrecompilableDispatch o)
    (events : List (PrecompilableEvent (World X D CI CF) L)) : Prop :=
  ∀ event, event ∈ events →
    observePrecompilable (precompilableRequestAction o core typeOfOps dispatch event.request) event.before =
      some (event.outcome, event.after)

/-- A reached prefix contains only actual successful earlier calls.
A later divergence cannot be reached after an earlier error. The length
excludes any already-completed final query/custom call.
Julia source: base/loading.jl:5563-5569. -/
-- Source: base/loading.jl:5557-5569 @ 66a914b83c971861d1ff169732955a965a517586
-- """
--     isprecompilable(f, argtypes::Tuple{Vararg{Any}})
-- 
-- Check, as far as is possible without actually compiling, if the given
-- function `f` can be compiled for the argument tuple (of types) `argtypes`.
-- """
-- function isprecompilable(@nospecialize(f), @nospecialize(argtypes::Tuple))
--     isprecompilable(Tuple{Core.Typeof(f), argtypes...})
-- end
-- 
-- function isprecompilable(@nospecialize(argt::Type))
--     ccall(:jl_is_compilable, Int32, (Any,), hint_call_signature(argt)) != 0
-- end
-- /Source
def PrecompilableReachedPrefix {X Y D CI CF Version L : Type}
    (o : LOps X Y (PrecompilableValue L) D CI CF Version)
    (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
    (typeOfOps : PrecompilableTypeofOps o)
    (dispatch : PrecompilableDispatch o)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (world middle : World X D CI CF)
    (events : List (PrecompilableEvent (World X D CI CF) L)) : Prop :=
  events.length < (if precompilableHasTypeofCall core typeOfOps.selection function then 3 else 2) ∧
  PrecompilableCallOrder core typeOfOps.selection dispatch.selection function argtypes events ∧
  PrecompilableWorldChain world middle events ∧
  (∀ event, event ∈ events → PrecompilableSucceeded event) ∧
  PrecompilableActualEvents o core typeOfOps dispatch events

/-- Divergence originates in a genuinely reached native Typeof
application, type-application splat, C query or selected custom method.
Earlier worlds and values satisfy the same independent source protocol.
Julia source: base/loading.jl:5563-5569. -/
-- Source: base/loading.jl:5557-5569 @ 66a914b83c971861d1ff169732955a965a517586
-- """
--     isprecompilable(f, argtypes::Tuple{Vararg{Any}})
-- 
-- Check, as far as is possible without actually compiling, if the given
-- function `f` can be compiled for the argument tuple (of types) `argtypes`.
-- """
-- function isprecompilable(@nospecialize(f), @nospecialize(argtypes::Tuple))
--     isprecompilable(Tuple{Core.Typeof(f), argtypes...})
-- end
-- 
-- function isprecompilable(@nospecialize(argt::Type))
--     ccall(:jl_is_compilable, Int32, (Any,), hint_call_signature(argt)) != 0
-- end
-- /Source
def PrecompilableDivergence {X Y D CI CF Version L : Type}
    (o : LOps X Y (PrecompilableValue L) D CI CF Version)
    (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
    (typeOfOps : PrecompilableTypeofOps o)
    (dispatch : PrecompilableDispatch o)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (world : World X D CI CF) : Prop :=
  ∃ («prefix» : List (PrecompilableEvent (World X D CI CF) L)) (middle : World X D CI CF)
      (kind : PrecompilableKind) (request : PrecompilableRequest L kind),
    PrecompilableReachedPrefix o core typeOfOps dispatch function argtypes world middle «prefix» ∧
    PrecompilableRequestAllowed core typeOfOps.selection dispatch.selection function argtypes «prefix» «prefix».length request ∧
    observePrecompilable (precompilableRequestAction o core typeOfOps dispatch request) middle = none

/-- Independent raw-Core observation law for the representation adapter.
The expected side inspects only action world, not another invocation of the
adapter. This detects changes to any successful value, exact exception
payload, failure world or divergence and is conjoined in all public properties.
Julia source: base/loading.jl:5563-5569; base/boot.jl:297-309. -/
-- Source: base/loading.jl:5557-5569 @ 66a914b83c971861d1ff169732955a965a517586
-- """
--     isprecompilable(f, argtypes::Tuple{Vararg{Any}})
-- 
-- Check, as far as is possible without actually compiling, if the given
-- function `f` can be compiled for the argument tuple (of types) `argtypes`.
-- """
-- function isprecompilable(@nospecialize(f), @nospecialize(argtypes::Tuple))
--     isprecompilable(Tuple{Core.Typeof(f), argtypes...})
-- end
-- 
-- function isprecompilable(@nospecialize(argt::Type))
--     ccall(:jl_is_compilable, Int32, (Any,), hint_call_signature(argt)) != 0
-- end
-- /Source
def PrecompilableCoreAdapterCorrect : Prop :=
  ∀ (X Y D CI CF Version L A : Type)
      (o : LOps X Y (PrecompilableValue L) D CI CF Version)
      (action : JuliaLean.base.boot.CoreM (World X D CI CF) (PrecompilableLeaf L) A)
      (world : World X D CI CF),
    match action world with
    | none => observePrecompilable (liftPrecompilableCore o action) world = none
    | some (.ok (value, finalWorld)) =>
        observePrecompilable (liftPrecompilableCore o action) world = some (.ok value, finalWorld)
    | some (.error (error, finalWorld)) =>
        observePrecompilable (liftPrecompilableCore o action) world =
          some (.error (.ext error), finalWorld)

/-- Full-domain source protocol over all bounded native argument tuples,
including invalid parameters/Varargs, all function/type values and all native
worlds. Core and compiler/custom operations have no correctness-law premise.
The independent event language fixes Typeof selection, exact splat identities,
grouping and field order, fail-fast errors/worlds, final dispatch and the native
nonzero result or unchanged custom return. Each witness is verified against
actual primitive observations; divergence has exactly a reached-call origin.
This covers the signature helper, the lossless Core adapter and actual reuse
of installed isprecompilable_type. Obsolete pure adapters are never consulted.
Julia source: base/loading.jl:5563-5569. -/
-- Source: base/loading.jl:5557-5569 @ 66a914b83c971861d1ff169732955a965a517586
-- """
--     isprecompilable(f, argtypes::Tuple{Vararg{Any}})
-- 
-- Check, as far as is possible without actually compiling, if the given
-- function `f` can be compiled for the argument tuple (of types) `argtypes`.
-- """
-- function isprecompilable(@nospecialize(f), @nospecialize(argtypes::Tuple))
--     isprecompilable(Tuple{Core.Typeof(f), argtypes...})
-- end
-- 
-- function isprecompilable(@nospecialize(argt::Type))
--     ccall(:jl_is_compilable, Int32, (Any,), hint_call_signature(argt)) != 0
-- end
-- /Source
def IsPrecompilableFunctionCorrect : Prop :=
  PrecompilableCoreAdapterCorrect ∧
  ∀ (X Y D CI CF Version L : Type)
      (o : LOps X Y (PrecompilableValue L) D CI CF Version)
      (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
      (typeOfOps : PrecompilableTypeofOps o)
      (dispatch : PrecompilableDispatch o)
      (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
      (world : World X D CI CF),
    (∀ result finalWorld,
      observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world =
        some (result, finalWorld) →
      ∃ events,
        PrecompilableTerminal core typeOfOps.selection dispatch.selection function argtypes world result finalWorld events ∧
        PrecompilableActualEvents o core typeOfOps dispatch events) ∧
    (observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = none ↔
      PrecompilableDivergence o core typeOfOps dispatch function argtypes world)

/-- Reuse the independent native-signature event protocol with a final
selected unary precompile call. The witness compiler record is universally
quantified observation metadata: selection is always custom in this trace
encoding, so its C-query branch is unreachable and contributes no premise.
Actual event observations fix the final target to ops.unary. Every successful
return, exception and mutation world is preserved, and divergence has a
reached-call origin. No selected-precompile correctness law is assumed.
Julia source: base/loading.jl:5576-5578. -/
-- Source: base/loading.jl:5576-5578 @ 66a914b83c971861d1ff169732955a965a517586
-- function precompile(@nospecialize(f), @nospecialize(argtypes::Tuple))
--     precompile(Tuple{Core.Typeof(f), argtypes...})
-- end
-- /Source
def PrecompileFunctionCorrect : Prop :=
  PrecompilableCoreAdapterCorrect ∧
  ∀ (X Y D CI CF Version L Method : Type)
      (o : LOps X Y (PrecompilableValue L) D CI CF Version)
      (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
      (typeOfOps : PrecompilableTypeofOps o)
      (witnessCompiler : PrecompilableCompilerOps o)
      (ops : PrecompileForwardOps o Method)
      (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
      (world : World X D CI CF),
    let observed : PrecompilableDispatch o :=
      { compiler := witnessCompiler, selection := fun _ => .custom, custom := ops.unary }
    (∀ result finalWorld,
      observePrecompilable (precompileFunction o core typeOfOps ops function argtypes) world =
        some (result, finalWorld) →
      ∃ events,
        PrecompilableTerminal core typeOfOps.selection observed.selection function argtypes world result finalWorld events ∧
        PrecompilableActualEvents o core typeOfOps observed events) ∧
    (observePrecompilable (precompileFunction o core typeOfOps ops function argtypes) world = none ↔
      PrecompilableDivergence o core typeOfOps observed function argtypes world)

/-- The same independent source protocol fixes the final selected
precompile call to the exact constructed signature and original Method.
Changing the Method, its ordering or either signature input is detectable
over arbitrary selected callees. The custom tag here denotes the open
selected-call observation; it does not exclude selection of a Base method.
The universally quantified witness compiler is unreachable observation
metadata, not a required law or a callee implementation supplied to the model.
Julia source: base/loading.jl:5600-5602. -/
-- Source: base/loading.jl:5600-5602 @ 66a914b83c971861d1ff169732955a965a517586
-- function precompile(@nospecialize(f), @nospecialize(argtypes::Tuple), m::Method)
--     precompile(Tuple{Core.Typeof(f), argtypes...}, m)
-- end
-- /Source
def PrecompileFunctionMethodCorrect : Prop :=
  PrecompilableCoreAdapterCorrect ∧
  ∀ (X Y D CI CF Version L Method : Type)
      (o : LOps X Y (PrecompilableValue L) D CI CF Version)
      (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
      (typeOfOps : PrecompilableTypeofOps o)
      (witnessCompiler : PrecompilableCompilerOps o)
      (ops : PrecompileForwardOps o Method)
      (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
      (method : Method) (world : World X D CI CF),
    let observed : PrecompilableDispatch o :=
      { compiler := witnessCompiler, selection := fun _ => .custom,
        custom := fun signature => ops.withMethod signature method }
    (∀ result finalWorld,
      observePrecompilable (precompileFunctionMethod o core typeOfOps ops function argtypes method) world =
        some (result, finalWorld) →
      ∃ events,
        PrecompilableTerminal core typeOfOps.selection observed.selection function argtypes world result finalWorld events ∧
        PrecompilableActualEvents o core typeOfOps observed events) ∧
    (observePrecompilable (precompileFunctionMethod o core typeOfOps ops function argtypes method) world = none ↔
      PrecompilableDivergence o core typeOfOps observed function argtypes world)

def IsPrecompilableFunctionCorrectReasonable : Prop :=
  PrecompilableCoreAdapterCorrect ∧
  ∀ (X Y D CI CF Version L : Type)
      (o : LOps X Y (PrecompilableValue L) D CI CF Version)
      (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
      (typeOfOps : PrecompilableTypeofOps o)
      (dispatch : PrecompilableDispatch o)
      (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
      (world : World X D CI CF),
    JuliaLean.Reasonable.ReasonableInt argtypes.values.length →
    (∀ result finalWorld,
      observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world =
        some (result, finalWorld) →
      ∃ events,
        PrecompilableTerminal core typeOfOps.selection dispatch.selection function argtypes world result finalWorld events ∧
        PrecompilableActualEvents o core typeOfOps dispatch events) ∧
    (observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = none ↔
      PrecompilableDivergence o core typeOfOps dispatch function argtypes world)

theorem IsPrecompilableFunctionCorrectReasonable_weaken :
    IsPrecompilableFunctionCorrect → IsPrecompilableFunctionCorrectReasonable := by
  intro h
  apply And.intro
  · apply h.1
  · intro X Y D CI CF Version L o core typeOfOps dispatch function argtypes world harity
    apply h.2

def PrecompileFunctionCorrectReasonable : Prop :=
  PrecompilableCoreAdapterCorrect ∧
  ∀ (X Y D CI CF Version L Method : Type)
      (o : LOps X Y (PrecompilableValue L) D CI CF Version)
      (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
      (typeOfOps : PrecompilableTypeofOps o)
      (witnessCompiler : PrecompilableCompilerOps o)
      (ops : PrecompileForwardOps o Method)
      (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
      (world : World X D CI CF),
    JuliaLean.Reasonable.ReasonableInt argtypes.values.length →
    let observed : PrecompilableDispatch o :=
      { compiler := witnessCompiler, selection := fun _ => .custom, custom := ops.unary }
    (∀ result finalWorld,
      observePrecompilable (precompileFunction o core typeOfOps ops function argtypes) world =
        some (result, finalWorld) →
      ∃ events,
        PrecompilableTerminal core typeOfOps.selection observed.selection function argtypes world result finalWorld events ∧
        PrecompilableActualEvents o core typeOfOps observed events) ∧
    (observePrecompilable (precompileFunction o core typeOfOps ops function argtypes) world = none ↔
      PrecompilableDivergence o core typeOfOps observed function argtypes world)

theorem PrecompileFunctionCorrectReasonable_weaken :
    PrecompileFunctionCorrect → PrecompileFunctionCorrectReasonable := by
  intro h
  apply And.intro
  · apply h.1
  · intro X Y D CI CF Version L Method o core typeOfOps witnessCompiler ops function argtypes world harity
    apply h.2

def PrecompileFunctionMethodCorrectReasonable : Prop :=
  PrecompilableCoreAdapterCorrect ∧
  ∀ (X Y D CI CF Version L Method : Type)
      (o : LOps X Y (PrecompilableValue L) D CI CF Version)
      (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
      (typeOfOps : PrecompilableTypeofOps o)
      (witnessCompiler : PrecompilableCompilerOps o)
      (ops : PrecompileForwardOps o Method)
      (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
      (method : Method) (world : World X D CI CF),
    JuliaLean.Reasonable.ReasonableInt argtypes.values.length →
    let observed : PrecompilableDispatch o :=
      { compiler := witnessCompiler, selection := fun _ => .custom,
        custom := fun signature => ops.withMethod signature method }
    (∀ result finalWorld,
      observePrecompilable (precompileFunctionMethod o core typeOfOps ops function argtypes method) world =
        some (result, finalWorld) →
      ∃ events,
        PrecompilableTerminal core typeOfOps.selection observed.selection function argtypes world result finalWorld events ∧
        PrecompilableActualEvents o core typeOfOps observed events) ∧
    (observePrecompilable (precompileFunctionMethod o core typeOfOps ops function argtypes method) world = none ↔
      PrecompilableDivergence o core typeOfOps observed function argtypes world)

theorem PrecompileFunctionMethodCorrectReasonable_weaken :
    PrecompileFunctionMethodCorrect → PrecompileFunctionMethodCorrectReasonable := by
  intro h
  apply And.intro
  · apply h.1
  · intro X Y D CI CF Version L Method o core typeOfOps witnessCompiler ops function argtypes method world harity
    apply h.2

private theorem protocols_precomp_bind {E W A B : Type}
    (action : ExceptT (LErr E) (StateT W Option) A)
    (next : A → ExceptT (LErr E) (StateT W Option) B) (world : W) :
    observePrecompilable (action >>= next) world =
      match observePrecompilable action world with
      | none => none
      | some (.error error, after) => some (.error error, after)
      | some (.ok value, after) => observePrecompilable (next value) after := by
  unfold observePrecompilable
  simp only [ExceptT.run, StateT.run, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
    StateT.bind, Option.bind]
  cases action world with
  | none => rfl
  | some pair => rcases pair with ⟨result, after⟩; cases result <;> rfl

private theorem protocols_precomp_map {E W A B : Type} (f : A → B)
    (action : ExceptT (LErr E) (StateT W Option) A) (world : W) :
    observePrecompilable (f <$> action) world =
      (observePrecompilable action world).map (fun (result, after) => (result.map f, after)) := by
  simp only [observePrecompilable, ExceptT.run, StateT.run, Functor.map, ExceptT.map,
    ExceptT.mk, Bind.bind, StateT.bind, StateT.mk, Option.bind]
  cases action world with
  | none => rfl
  | some pair => rcases pair with ⟨result, after⟩; cases result <;> rfl

private theorem protocols_precomp_pure {E W A : Type} (value : A) (world : W) :
    observePrecompilable (pure value : ExceptT (LErr E) (StateT W Option) A) world =
      some (.ok value, world) := rfl

private theorem protocols_precomp_adapter : PrecompilableCoreAdapterCorrect := by
  intro X Y D CI CF Version L A o action world
  unfold observePrecompilable liftPrecompilableCore
  simp only [ExceptT.run, ExceptT.mk, StateT.run, StateT.mk, Bind.bind, Option.bind, Pure.pure]
  cases action world with
  | none => rfl
  | some result => cases result <;> rfl

private theorem protocols_precomp_typeof {X Y D CI CF Version L : Type}
    (o : LOps X Y (PrecompilableValue L) D CI CF Version)
    (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
    (function : PrecompilableValue L) :
    liftPrecompilableCore o (JuliaLean.base.boot.Typeof core function) =
      (if core.isa function (JuliaLean.base.boot.coreV core "Type") then
        liftPrecompilableCore o (core.applyType
          (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal"))
          [function])
       else pure (.leaf (core.typeOf function))) := by
  unfold JuliaLean.base.boot.Typeof
  cases core.isa function (JuliaLean.base.boot.coreV core "Type") <;>
    cases core.hasFreeTypevars function <;> rfl

private theorem protocols_precomp_chain_cons {W L : Type} {before after : W}
    {event : PrecompilableEvent W L} {rest : List (PrecompilableEvent W L)}
    (h : PrecompilableWorldChain before after (event :: rest)) :
    before = event.before ∧ PrecompilableWorldChain event.after after rest := by
  cases h with
  | step event after rest following => exact ⟨rfl, following⟩

private theorem precompChainStep {W L : Type} {before after : W}
    {event : PrecompilableEvent W L} {rest : List (PrecompilableEvent W L)}
    (h : before = event.before)
    (following : PrecompilableWorldChain event.after after rest) :
    PrecompilableWorldChain before after (event :: rest) := by
  rw [h]
  exact .step event after rest following

local macro "build_precomp_chain" : tactic =>
  `(tactic| repeat (first | exact PrecompilableWorldChain.empty _ |
    apply precompChainStep <;> try rfl))

private theorem protocols_precomp_chain_nil {W L : Type} {before after : W}
    (h : PrecompilableWorldChain (L := L) before after []) : before = after := by
  cases h
  rfl

private theorem protocols_precomp_initial_custom {W L : Type}
    (core : JuliaLean.base.boot.CoreOps W (PrecompilableLeaf L))
    (typeOfSelection selection : PrecompilableValue L → PrecompilableSelection)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (events : List (PrecompilableEvent W L)) (event : PrecompilableEvent W L)
    (selected : typeOfSelection function = .custom)
    (allowed : PrecompilableRequestAllowed core typeOfSelection selection function argtypes events 0 event.request) :
    ∃ (before after : W) (outcome : Except (LErr (PrecompilableValue L)) (PrecompilableValue L)),
      event = ⟨.value, .customTypeof function, before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request <;>
    simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, selected] at allowed
  all_goals refine ⟨before, after, outcome, ?_⟩
  all_goals simp_all

private theorem protocols_precomp_initial_type {W L : Type}
    (core : JuliaLean.base.boot.CoreOps W (PrecompilableLeaf L))
    (typeOfSelection selection : PrecompilableValue L → PrecompilableSelection)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (events : List (PrecompilableEvent W L)) (event : PrecompilableEvent W L)
    (selected : typeOfSelection function = .base)
    (isType : core.isa function (JuliaLean.base.boot.coreV core "Type") = true)
    (allowed : PrecompilableRequestAllowed core typeOfSelection selection function argtypes events 0 event.request) :
    ∃ (before after : W) (outcome : Except (LErr (PrecompilableValue L)) (PrecompilableValue L)),
      event = ⟨.value, .typeApplication
        (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal"))
        [function], before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request <;>
    simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, selected, isType] at allowed
  all_goals refine ⟨before, after, outcome, ?_⟩
  all_goals simp_all

private theorem protocols_precomp_initial_value {W L : Type}
    (core : JuliaLean.base.boot.CoreOps W (PrecompilableLeaf L))
    (typeOfSelection selection : PrecompilableValue L → PrecompilableSelection)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (events : List (PrecompilableEvent W L)) (event : PrecompilableEvent W L)
    (selected : typeOfSelection function = .base)
    (isType : core.isa function (JuliaLean.base.boot.coreV core "Type") = false)
    (allowed : PrecompilableRequestAllowed core typeOfSelection selection function argtypes events 0 event.request) :
    ∃ (before after : W) (outcome : Except (LErr (PrecompilableValue L)) (PrecompilableValue L)),
      event = ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate))
        [.leaf (.inl PrecompilableBuiltin.coreApplyType),
          .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", .leaf (core.typeOf function)]),
          .leaf (core.tuple argtypes.values)], before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request <;>
    simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, selected, isType] at allowed
  all_goals refine ⟨before, after, outcome, ?_⟩
  all_goals simp_all

private theorem protocols_precomp_splat_after {W L : Type}
    (core : JuliaLean.base.boot.CoreOps W (PrecompilableLeaf L))
    (typeOfSelection selection : PrecompilableValue L → PrecompilableSelection)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (events : List (PrecompilableEvent W L)) (functionType : PrecompilableValue L)
    (event : PrecompilableEvent W L)
    (hasFirst : precompilableHasTypeofCall core typeOfSelection function = true)
    (prior : precompilableValueAt events 0 = some functionType)
    (allowed : PrecompilableRequestAllowed core typeOfSelection selection function argtypes events 1 event.request) :
    ∃ (before after : W) (outcome : Except (LErr (PrecompilableValue L)) (PrecompilableValue L)),
      event = ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate))
        [.leaf (.inl PrecompilableBuiltin.coreApplyType),
          .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", functionType]),
          .leaf (core.tuple argtypes.values)], before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases request <;> simp [PrecompilableRequestAllowed, hasFirst, prior] at allowed
  all_goals refine ⟨before, after, outcome, ?_⟩
  all_goals simp_all

private theorem protocols_precomp_final_query {W L : Type}
    (core : JuliaLean.base.boot.CoreOps W (PrecompilableLeaf L))
    (typeOfSelection selection : PrecompilableValue L → PrecompilableSelection)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (events : List (PrecompilableEvent W L)) (signature : PrecompilableValue L)
    (event : PrecompilableEvent W L) (hasFirst : Bool)
    (has : precompilableHasTypeofCall core typeOfSelection function = hasFirst)
    (prior : precompilableValueAt events (if hasFirst then 1 else 0) = some signature)
    (selected : selection signature = .base)
    (allowed : PrecompilableRequestAllowed core typeOfSelection selection function argtypes events
      (if hasFirst then 2 else 1) event.request) :
    ∃ (before after : W) (outcome : Except (LErr (PrecompilableValue L)) (JInt .i32)),
      event = ⟨.int32, .query signature, before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases hasFirst <;> cases request <;>
    simp [PrecompilableRequestAllowed, has, prior] at allowed
  all_goals try solve | simp_all
  all_goals refine ⟨before, after, outcome, ?_⟩
  all_goals simp_all

private theorem protocols_precomp_final_custom {W L : Type}
    (core : JuliaLean.base.boot.CoreOps W (PrecompilableLeaf L))
    (typeOfSelection selection : PrecompilableValue L → PrecompilableSelection)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (events : List (PrecompilableEvent W L)) (signature : PrecompilableValue L)
    (event : PrecompilableEvent W L) (hasFirst : Bool)
    (has : precompilableHasTypeofCall core typeOfSelection function = hasFirst)
    (prior : precompilableValueAt events (if hasFirst then 1 else 0) = some signature)
    (selected : selection signature = .custom)
    (allowed : PrecompilableRequestAllowed core typeOfSelection selection function argtypes events
      (if hasFirst then 2 else 1) event.request) :
    ∃ (before after : W) (outcome : Except (LErr (PrecompilableValue L))
      (DispatchValue (PrecompilableValue L))),
      event = ⟨.returned, .custom signature, before, outcome, after⟩ := by
  rcases event with ⟨kind, request, before, outcome, after⟩
  cases hasFirst <;> cases request <;>
    simp [PrecompilableRequestAllowed, has, prior] at allowed
  all_goals try solve | simp_all
  all_goals refine ⟨before, after, outcome, ?_⟩
  all_goals simp_all

private theorem protocols_precomp_terminal_custom_stage2 {X Y D CI CF Version L : Type}
    (o : LOps X Y (PrecompilableValue L) D CI CF Version)
    (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
    (typeOfOps : PrecompilableTypeofOps o) (dispatch : PrecompilableDispatch o)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (world : World X D CI CF)
    (selected : typeOfOps.selection function = .custom)
    (w1 : World X D CI CF) (v0 : PrecompilableValue L)
    (h0 : observePrecompilable (typeOfOps.custom function) world = some (.ok v0, w1))
    (w2 : World X D CI CF) (v1 : PrecompilableValue L)
    (h1 : observePrecompilable (liftPrecompilableCore o (core.applyIterate (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)])) w1 = some (.ok v1, w2))
    (result : Except (LErr (PrecompilableValue L)) (DispatchValue (PrecompilableValue L)))
    (finalWorld : World X D CI CF)
    (observed : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world =
      some (result, finalWorld)) :
    ∃ events, PrecompilableTerminal core typeOfOps.selection dispatch.selection function argtypes world result finalWorld events ∧
      PrecompilableActualEvents o core typeOfOps dispatch events := by
  cases finalSelected : dispatch.selection v1 with
  | base =>
      cases h2 : observePrecompilable (precompilableQuery o dispatch.compiler v1) w2 with
      | none =>
          have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = none := by
            simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isprecompilable_type_query, finalSelected, h0, h1, h2]
          rw [run] at observed
          cases observed
      | some pair =>
          rcases pair with ⟨outcome, w3⟩
          cases outcome with
          | error error =>
              have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.error error, w3) := by
                simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isprecompilable_type_query, finalSelected, h0, h1, h2]
              rw [run] at observed
              injection observed with pairEq
              injection pairEq with resultEq worldEq
              subst result finalWorld
              refine ⟨[⟨.value, .customTypeof function, world, .ok v0, w1⟩, ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, .ok v1, w2⟩, ⟨.int32, .query v1, w2, .error error, w3⟩], ?_, ?_⟩
              · refine ⟨by simp, ?_, ?_, ?_⟩
                ·
                  intro slot event atSlot
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, finalSelected]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, finalSelected]
                      | succ slot =>
                          cases slot with
                          | zero =>
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                              subst event
                              simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, finalSelected]
                          | succ slot =>
                              simp at atSlot
                ·
                  build_precomp_chain
                · refine ⟨[⟨.value, .customTypeof function, world, .ok v0, w1⟩, ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, .ok v1, w2⟩], ⟨.int32, .query v1, w2, .error error, w3⟩, rfl, ?_, ?_⟩
                  · intro event member
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                    rcases member with rfl | rfl
                    all_goals trivial
                  · rfl
              ·
                intro event member
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                rcases member with rfl | rfl | rfl
                · exact h0
                · exact h1
                · exact h2
          | ok v2 =>
              have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.ok (.bool (v2.val != 0)), w3) := by
                simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isprecompilable_type_query, finalSelected, h0, h1, h2]
              rw [run] at observed
              injection observed with pairEq
              injection pairEq with resultEq worldEq
              subst result finalWorld
              refine ⟨[⟨.value, .customTypeof function, world, .ok v0, w1⟩, ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, .ok v1, w2⟩, ⟨.int32, .query v1, w2, .ok v2, w3⟩], ?_, ?_⟩
              · refine ⟨by simp, ?_, ?_, ?_⟩
                ·
                  intro slot event atSlot
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, finalSelected]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, finalSelected]
                      | succ slot =>
                          cases slot with
                          | zero =>
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                              subst event
                              simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, finalSelected]
                          | succ slot =>
                              simp at atSlot
                ·
                  build_precomp_chain
                · refine ⟨[⟨.value, .customTypeof function, world, .ok v0, w1⟩, ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, .ok v1, w2⟩], ⟨.int32, .query v1, w2, .ok v2, w3⟩, rfl, ?_, ?_⟩
                  · intro event member
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                    rcases member with rfl | rfl
                    all_goals trivial
                  · refine ⟨_, rfl, ?_⟩
                    simp
              ·
                intro event member
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                rcases member with rfl | rfl | rfl
                · exact h0
                · exact h1
                · exact h2
  | custom =>
      cases h2 : observePrecompilable (dispatch.custom v1) w2 with
      | none =>
          have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = none := by
            simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isprecompilable_type_query, finalSelected, h0, h1, h2]
          rw [run] at observed
          cases observed
      | some pair =>
          rcases pair with ⟨outcome, w3⟩
          cases outcome with
          | error error =>
              have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.error error, w3) := by
                simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isprecompilable_type_query, finalSelected, h0, h1, h2]
              rw [run] at observed
              injection observed with pairEq
              injection pairEq with resultEq worldEq
              subst result finalWorld
              refine ⟨[⟨.value, .customTypeof function, world, .ok v0, w1⟩, ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, .ok v1, w2⟩, ⟨.returned, .custom v1, w2, .error error, w3⟩], ?_, ?_⟩
              · refine ⟨by simp, ?_, ?_, ?_⟩
                ·
                  intro slot event atSlot
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, finalSelected]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, finalSelected]
                      | succ slot =>
                          cases slot with
                          | zero =>
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                              subst event
                              simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, finalSelected]
                          | succ slot =>
                              simp at atSlot
                ·
                  build_precomp_chain
                · refine ⟨[⟨.value, .customTypeof function, world, .ok v0, w1⟩, ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, .ok v1, w2⟩], ⟨.returned, .custom v1, w2, .error error, w3⟩, rfl, ?_, ?_⟩
                  · intro event member
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                    rcases member with rfl | rfl
                    all_goals trivial
                  · rfl
              ·
                intro event member
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                rcases member with rfl | rfl | rfl
                · exact h0
                · exact h1
                · exact h2
          | ok v2 =>
              have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.ok v2, w3) := by
                simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isprecompilable_type_query, finalSelected, h0, h1, h2]
              rw [run] at observed
              injection observed with pairEq
              injection pairEq with resultEq worldEq
              subst result finalWorld
              refine ⟨[⟨.value, .customTypeof function, world, .ok v0, w1⟩, ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, .ok v1, w2⟩, ⟨.returned, .custom v1, w2, .ok v2, w3⟩], ?_, ?_⟩
              · refine ⟨by simp, ?_, ?_, ?_⟩
                ·
                  intro slot event atSlot
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, finalSelected]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, finalSelected]
                      | succ slot =>
                          cases slot with
                          | zero =>
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                              subst event
                              simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, finalSelected]
                          | succ slot =>
                              simp at atSlot
                ·
                  build_precomp_chain
                · refine ⟨[⟨.value, .customTypeof function, world, .ok v0, w1⟩, ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, .ok v1, w2⟩], ⟨.returned, .custom v1, w2, .ok v2, w3⟩, rfl, ?_, ?_⟩
                  · intro event member
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                    rcases member with rfl | rfl
                    all_goals trivial
                  · rfl
              ·
                intro event member
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                rcases member with rfl | rfl | rfl
                · exact h0
                · exact h1
                · exact h2

private theorem protocols_precomp_terminal_custom_stage1 {X Y D CI CF Version L : Type}
    (o : LOps X Y (PrecompilableValue L) D CI CF Version)
    (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
    (typeOfOps : PrecompilableTypeofOps o) (dispatch : PrecompilableDispatch o)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (world : World X D CI CF)
    (selected : typeOfOps.selection function = .custom)
    (w1 : World X D CI CF) (v0 : PrecompilableValue L)
    (h0 : observePrecompilable (typeOfOps.custom function) world = some (.ok v0, w1))
    (result : Except (LErr (PrecompilableValue L)) (DispatchValue (PrecompilableValue L)))
    (finalWorld : World X D CI CF)
    (observed : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world =
      some (result, finalWorld)) :
    ∃ events, PrecompilableTerminal core typeOfOps.selection dispatch.selection function argtypes world result finalWorld events ∧
      PrecompilableActualEvents o core typeOfOps dispatch events := by
  cases h1 : observePrecompilable (liftPrecompilableCore o (core.applyIterate (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)])) w1 with
  | none =>
      have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = none := by
        simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isprecompilable_type_query, h0, h1]
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w2⟩
      cases outcome with
      | error error =>
          have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.error error, w2) := by
            simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isprecompilable_type_query, h0, h1]
          rw [run] at observed
          injection observed with pairEq
          injection pairEq with resultEq worldEq
          subst result finalWorld
          refine ⟨[⟨.value, .customTypeof function, world, .ok v0, w1⟩, ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, .error error, w2⟩], ?_, ?_⟩
          · refine ⟨by simp, ?_, ?_, ?_⟩
            ·
              intro slot event atSlot
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected]
              | succ slot =>
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected]
                  | succ slot =>
                      simp at atSlot
            ·
              build_precomp_chain
            · refine ⟨[⟨.value, .customTypeof function, world, .ok v0, w1⟩], ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, .error error, w2⟩, rfl, ?_, ?_⟩
              · intro event member
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                rcases member with rfl
                all_goals trivial
              · rfl
          ·
            intro event member
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl
            · exact h0
            · exact h1
      | ok v1 =>
          exact protocols_precomp_terminal_custom_stage2 o core typeOfOps dispatch function argtypes world selected w1 v0 h0 w2 v1 h1 result finalWorld observed

private theorem protocols_precomp_terminal_custom {X Y D CI CF Version L : Type}
    (o : LOps X Y (PrecompilableValue L) D CI CF Version)
    (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
    (typeOfOps : PrecompilableTypeofOps o) (dispatch : PrecompilableDispatch o)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (world : World X D CI CF)
    (selected : typeOfOps.selection function = .custom)
    (result : Except (LErr (PrecompilableValue L)) (DispatchValue (PrecompilableValue L)))
    (finalWorld : World X D CI CF)
    (observed : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world =
      some (result, finalWorld)) :
    ∃ events, PrecompilableTerminal core typeOfOps.selection dispatch.selection function argtypes world result finalWorld events ∧
      PrecompilableActualEvents o core typeOfOps dispatch events := by
  cases h0 : observePrecompilable (typeOfOps.custom function) world with
  | none =>
      have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = none := by
        simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isprecompilable_type_query, h0]
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w1⟩
      cases outcome with
      | error error =>
          have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.error error, w1) := by
            simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isprecompilable_type_query, h0]
          rw [run] at observed
          injection observed with pairEq
          injection pairEq with resultEq worldEq
          subst result finalWorld
          refine ⟨[⟨.value, .customTypeof function, world, .error error, w1⟩], ?_, ?_⟩
          · refine ⟨by simp, ?_, ?_, ?_⟩
            ·
              intro slot event atSlot
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected]
              | succ slot =>
                  simp at atSlot
            ·
              build_precomp_chain
            · refine ⟨[], ⟨.value, .customTypeof function, world, .error error, w1⟩, rfl, ?_, ?_⟩
              · intro event member
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              · rfl
          ·
            intro event member
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
            rcases member with rfl
            · exact h0
      | ok v0 =>
          exact protocols_precomp_terminal_custom_stage1 o core typeOfOps dispatch function argtypes world selected w1 v0 h0 result finalWorld observed

private theorem protocols_precomp_divergence_forward_custom_stage2 {X Y D CI CF Version L : Type}
    (o : LOps X Y (PrecompilableValue L) D CI CF Version)
    (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
    (typeOfOps : PrecompilableTypeofOps o) (dispatch : PrecompilableDispatch o)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (world : World X D CI CF)
    (selected : typeOfOps.selection function = .custom)
    (w1 : World X D CI CF) (v0 : PrecompilableValue L)
    (h0 : observePrecompilable (typeOfOps.custom function) world = some (.ok v0, w1))
    (w2 : World X D CI CF) (v1 : PrecompilableValue L)
    (h1 : observePrecompilable (liftPrecompilableCore o (core.applyIterate (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)])) w1 = some (.ok v1, w2))
    (divergent : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = none) :
    PrecompilableDivergence o core typeOfOps dispatch function argtypes world := by
  cases finalSelected : dispatch.selection v1 with
  | base =>
      cases h2 : observePrecompilable (precompilableQuery o dispatch.compiler v1) w2 with
      | none =>
          refine ⟨[⟨.value, .customTypeof function, world, .ok v0, w1⟩, ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, .ok v1, w2⟩], w2, .int32, .query v1, ?_, ?_, ?_⟩
          · refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · simp [precompilableHasTypeofCall, selected]
            ·
              intro slot event atSlot
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, finalSelected]
              | succ slot =>
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, finalSelected]
                  | succ slot =>
                      simp at atSlot
            ·
              build_precomp_chain
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl
              all_goals trivial
            ·
              intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl
              · exact h0
              · exact h1
          · simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, finalSelected]
          · exact h2
      | some pair =>
          rcases pair with ⟨outcome, w3⟩
          cases outcome with
          | error error =>
              have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.error error, w3) := by
                simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isprecompilable_type_query, finalSelected, h0, h1, h2]
              rw [run] at divergent
              cases divergent
          | ok v2 =>
              have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.ok (.bool (v2.val != 0)), w3) := by
                simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isprecompilable_type_query, finalSelected, h0, h1, h2]
              rw [run] at divergent
              cases divergent
  | custom =>
      cases h2 : observePrecompilable (dispatch.custom v1) w2 with
      | none =>
          refine ⟨[⟨.value, .customTypeof function, world, .ok v0, w1⟩, ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, .ok v1, w2⟩], w2, .returned, .custom v1, ?_, ?_, ?_⟩
          · refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · simp [precompilableHasTypeofCall, selected]
            ·
              intro slot event atSlot
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, finalSelected]
              | succ slot =>
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, finalSelected]
                  | succ slot =>
                      simp at atSlot
            ·
              build_precomp_chain
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl
              all_goals trivial
            ·
              intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl
              · exact h0
              · exact h1
          · simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, finalSelected]
          · exact h2
      | some pair =>
          rcases pair with ⟨outcome, w3⟩
          cases outcome with
          | error error =>
              have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.error error, w3) := by
                simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isprecompilable_type_query, finalSelected, h0, h1, h2]
              rw [run] at divergent
              cases divergent
          | ok v2 =>
              have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.ok v2, w3) := by
                simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isprecompilable_type_query, finalSelected, h0, h1, h2]
              rw [run] at divergent
              cases divergent

private theorem protocols_precomp_divergence_forward_custom_stage1 {X Y D CI CF Version L : Type}
    (o : LOps X Y (PrecompilableValue L) D CI CF Version)
    (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
    (typeOfOps : PrecompilableTypeofOps o) (dispatch : PrecompilableDispatch o)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (world : World X D CI CF)
    (selected : typeOfOps.selection function = .custom)
    (w1 : World X D CI CF) (v0 : PrecompilableValue L)
    (h0 : observePrecompilable (typeOfOps.custom function) world = some (.ok v0, w1))
    (divergent : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = none) :
    PrecompilableDivergence o core typeOfOps dispatch function argtypes world := by
  cases h1 : observePrecompilable (liftPrecompilableCore o (core.applyIterate (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)])) w1 with
  | none =>
      refine ⟨[⟨.value, .customTypeof function, world, .ok v0, w1⟩], w1, .value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [precompilableHasTypeofCall, selected]
        ·
          intro slot event atSlot
          cases slot with
          | zero =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
              subst event
              simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected]
          | succ slot =>
              simp at atSlot
        ·
          build_precomp_chain
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl
          all_goals trivial
        ·
          intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl
          · exact h0
      · simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected]
      · exact h1
  | some pair =>
      rcases pair with ⟨outcome, w2⟩
      cases outcome with
      | error error =>
          have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.error error, w2) := by
            simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isprecompilable_type_query, h0, h1]
          rw [run] at divergent
          cases divergent
      | ok v1 =>
          exact protocols_precomp_divergence_forward_custom_stage2 o core typeOfOps dispatch function argtypes world selected w1 v0 h0 w2 v1 h1 divergent

private theorem protocols_precomp_divergence_forward_custom {X Y D CI CF Version L : Type}
    (o : LOps X Y (PrecompilableValue L) D CI CF Version)
    (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
    (typeOfOps : PrecompilableTypeofOps o) (dispatch : PrecompilableDispatch o)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (world : World X D CI CF)
    (selected : typeOfOps.selection function = .custom)
    (divergent : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = none) :
    PrecompilableDivergence o core typeOfOps dispatch function argtypes world := by
  cases h0 : observePrecompilable (typeOfOps.custom function) world with
  | none =>
      refine ⟨[], world, .value, .customTypeof function, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [precompilableHasTypeofCall, selected]
        ·
          intro slot event atSlot
          simp at atSlot
        ·
          exact .empty _
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
        ·
          intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
      · simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected]
      · exact h0
  | some pair =>
      rcases pair with ⟨outcome, w1⟩
      cases outcome with
      | error error =>
          have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.error error, w1) := by
            simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isprecompilable_type_query, h0]
          rw [run] at divergent
          cases divergent
      | ok v0 =>
          exact protocols_precomp_divergence_forward_custom_stage1 o core typeOfOps dispatch function argtypes world selected w1 v0 h0 divergent

private theorem protocols_precomp_terminal_type_stage2 {X Y D CI CF Version L : Type}
    (o : LOps X Y (PrecompilableValue L) D CI CF Version)
    (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
    (typeOfOps : PrecompilableTypeofOps o) (dispatch : PrecompilableDispatch o)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (world : World X D CI CF)
    (selected : typeOfOps.selection function = .base)
    (isType : core.isa function (JuliaLean.base.boot.coreV core "Type") = true)
    (w1 : World X D CI CF) (v0 : PrecompilableValue L)
    (h0 : observePrecompilable (liftPrecompilableCore o (core.applyType (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal")) [function])) world = some (.ok v0, w1))
    (w2 : World X D CI CF) (v1 : PrecompilableValue L)
    (h1 : observePrecompilable (liftPrecompilableCore o (core.applyIterate (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)])) w1 = some (.ok v1, w2))
    (result : Except (LErr (PrecompilableValue L)) (DispatchValue (PrecompilableValue L)))
    (finalWorld : World X D CI CF)
    (observed : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world =
      some (result, finalWorld)) :
    ∃ events, PrecompilableTerminal core typeOfOps.selection dispatch.selection function argtypes world result finalWorld events ∧
      PrecompilableActualEvents o core typeOfOps dispatch events := by
  cases finalSelected : dispatch.selection v1 with
  | base =>
      cases h2 : observePrecompilable (precompilableQuery o dispatch.compiler v1) w2 with
      | none =>
          have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = none := by
            simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, finalSelected, h0, h1, h2]
          rw [run] at observed
          cases observed
      | some pair =>
          rcases pair with ⟨outcome, w3⟩
          cases outcome with
          | error error =>
              have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.error error, w3) := by
                simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, finalSelected, h0, h1, h2]
              rw [run] at observed
              injection observed with pairEq
              injection pairEq with resultEq worldEq
              subst result finalWorld
              refine ⟨[⟨.value, .typeApplication (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal")) [function], world, .ok v0, w1⟩, ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, .ok v1, w2⟩, ⟨.int32, .query v1, w2, .error error, w3⟩], ?_, ?_⟩
              · refine ⟨by simp, ?_, ?_, ?_⟩
                ·
                  intro slot event atSlot
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
                      | succ slot =>
                          cases slot with
                          | zero =>
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                              subst event
                              simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
                          | succ slot =>
                              simp at atSlot
                ·
                  build_precomp_chain
                · refine ⟨[⟨.value, .typeApplication (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal")) [function], world, .ok v0, w1⟩, ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, .ok v1, w2⟩], ⟨.int32, .query v1, w2, .error error, w3⟩, rfl, ?_, ?_⟩
                  · intro event member
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                    rcases member with rfl | rfl
                    all_goals trivial
                  · rfl
              ·
                intro event member
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                rcases member with rfl | rfl | rfl
                · exact h0
                · exact h1
                · exact h2
          | ok v2 =>
              have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.ok (.bool (v2.val != 0)), w3) := by
                simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, finalSelected, h0, h1, h2]
              rw [run] at observed
              injection observed with pairEq
              injection pairEq with resultEq worldEq
              subst result finalWorld
              refine ⟨[⟨.value, .typeApplication (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal")) [function], world, .ok v0, w1⟩, ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, .ok v1, w2⟩, ⟨.int32, .query v1, w2, .ok v2, w3⟩], ?_, ?_⟩
              · refine ⟨by simp, ?_, ?_, ?_⟩
                ·
                  intro slot event atSlot
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
                      | succ slot =>
                          cases slot with
                          | zero =>
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                              subst event
                              simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
                          | succ slot =>
                              simp at atSlot
                ·
                  build_precomp_chain
                · refine ⟨[⟨.value, .typeApplication (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal")) [function], world, .ok v0, w1⟩, ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, .ok v1, w2⟩], ⟨.int32, .query v1, w2, .ok v2, w3⟩, rfl, ?_, ?_⟩
                  · intro event member
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                    rcases member with rfl | rfl
                    all_goals trivial
                  · refine ⟨_, rfl, ?_⟩
                    simp
              ·
                intro event member
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                rcases member with rfl | rfl | rfl
                · exact h0
                · exact h1
                · exact h2
  | custom =>
      cases h2 : observePrecompilable (dispatch.custom v1) w2 with
      | none =>
          have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = none := by
            simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, finalSelected, h0, h1, h2]
          rw [run] at observed
          cases observed
      | some pair =>
          rcases pair with ⟨outcome, w3⟩
          cases outcome with
          | error error =>
              have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.error error, w3) := by
                simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, finalSelected, h0, h1, h2]
              rw [run] at observed
              injection observed with pairEq
              injection pairEq with resultEq worldEq
              subst result finalWorld
              refine ⟨[⟨.value, .typeApplication (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal")) [function], world, .ok v0, w1⟩, ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, .ok v1, w2⟩, ⟨.returned, .custom v1, w2, .error error, w3⟩], ?_, ?_⟩
              · refine ⟨by simp, ?_, ?_, ?_⟩
                ·
                  intro slot event atSlot
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
                      | succ slot =>
                          cases slot with
                          | zero =>
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                              subst event
                              simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
                          | succ slot =>
                              simp at atSlot
                ·
                  build_precomp_chain
                · refine ⟨[⟨.value, .typeApplication (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal")) [function], world, .ok v0, w1⟩, ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, .ok v1, w2⟩], ⟨.returned, .custom v1, w2, .error error, w3⟩, rfl, ?_, ?_⟩
                  · intro event member
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                    rcases member with rfl | rfl
                    all_goals trivial
                  · rfl
              ·
                intro event member
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                rcases member with rfl | rfl | rfl
                · exact h0
                · exact h1
                · exact h2
          | ok v2 =>
              have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.ok v2, w3) := by
                simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, finalSelected, h0, h1, h2]
              rw [run] at observed
              injection observed with pairEq
              injection pairEq with resultEq worldEq
              subst result finalWorld
              refine ⟨[⟨.value, .typeApplication (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal")) [function], world, .ok v0, w1⟩, ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, .ok v1, w2⟩, ⟨.returned, .custom v1, w2, .ok v2, w3⟩], ?_, ?_⟩
              · refine ⟨by simp, ?_, ?_, ?_⟩
                ·
                  intro slot event atSlot
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
                      | succ slot =>
                          cases slot with
                          | zero =>
                              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                              subst event
                              simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
                          | succ slot =>
                              simp at atSlot
                ·
                  build_precomp_chain
                · refine ⟨[⟨.value, .typeApplication (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal")) [function], world, .ok v0, w1⟩, ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, .ok v1, w2⟩], ⟨.returned, .custom v1, w2, .ok v2, w3⟩, rfl, ?_, ?_⟩
                  · intro event member
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                    rcases member with rfl | rfl
                    all_goals trivial
                  · rfl
              ·
                intro event member
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                rcases member with rfl | rfl | rfl
                · exact h0
                · exact h1
                · exact h2

private theorem protocols_precomp_terminal_type_stage1 {X Y D CI CF Version L : Type}
    (o : LOps X Y (PrecompilableValue L) D CI CF Version)
    (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
    (typeOfOps : PrecompilableTypeofOps o) (dispatch : PrecompilableDispatch o)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (world : World X D CI CF)
    (selected : typeOfOps.selection function = .base)
    (isType : core.isa function (JuliaLean.base.boot.coreV core "Type") = true)
    (w1 : World X D CI CF) (v0 : PrecompilableValue L)
    (h0 : observePrecompilable (liftPrecompilableCore o (core.applyType (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal")) [function])) world = some (.ok v0, w1))
    (result : Except (LErr (PrecompilableValue L)) (DispatchValue (PrecompilableValue L)))
    (finalWorld : World X D CI CF)
    (observed : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world =
      some (result, finalWorld)) :
    ∃ events, PrecompilableTerminal core typeOfOps.selection dispatch.selection function argtypes world result finalWorld events ∧
      PrecompilableActualEvents o core typeOfOps dispatch events := by
  cases h1 : observePrecompilable (liftPrecompilableCore o (core.applyIterate (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)])) w1 with
  | none =>
      have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = none := by
        simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, h0, h1]
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w2⟩
      cases outcome with
      | error error =>
          have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.error error, w2) := by
            simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, h0, h1]
          rw [run] at observed
          injection observed with pairEq
          injection pairEq with resultEq worldEq
          subst result finalWorld
          refine ⟨[⟨.value, .typeApplication (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal")) [function], world, .ok v0, w1⟩, ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, .error error, w2⟩], ?_, ?_⟩
          · refine ⟨by simp, ?_, ?_, ?_⟩
            ·
              intro slot event atSlot
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType]
              | succ slot =>
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType]
                  | succ slot =>
                      simp at atSlot
            ·
              build_precomp_chain
            · refine ⟨[⟨.value, .typeApplication (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal")) [function], world, .ok v0, w1⟩], ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, .error error, w2⟩, rfl, ?_, ?_⟩
              · intro event member
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                rcases member with rfl
                all_goals trivial
              · rfl
          ·
            intro event member
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl
            · exact h0
            · exact h1
      | ok v1 =>
          exact protocols_precomp_terminal_type_stage2 o core typeOfOps dispatch function argtypes world selected isType w1 v0 h0 w2 v1 h1 result finalWorld observed

private theorem protocols_precomp_terminal_type {X Y D CI CF Version L : Type}
    (o : LOps X Y (PrecompilableValue L) D CI CF Version)
    (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
    (typeOfOps : PrecompilableTypeofOps o) (dispatch : PrecompilableDispatch o)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (world : World X D CI CF)
    (selected : typeOfOps.selection function = .base)
    (isType : core.isa function (JuliaLean.base.boot.coreV core "Type") = true)
    (result : Except (LErr (PrecompilableValue L)) (DispatchValue (PrecompilableValue L)))
    (finalWorld : World X D CI CF)
    (observed : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world =
      some (result, finalWorld)) :
    ∃ events, PrecompilableTerminal core typeOfOps.selection dispatch.selection function argtypes world result finalWorld events ∧
      PrecompilableActualEvents o core typeOfOps dispatch events := by
  cases h0 : observePrecompilable (liftPrecompilableCore o (core.applyType (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal")) [function])) world with
  | none =>
      have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = none := by
        simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, h0]
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w1⟩
      cases outcome with
      | error error =>
          have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.error error, w1) := by
            simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, h0]
          rw [run] at observed
          injection observed with pairEq
          injection pairEq with resultEq worldEq
          subst result finalWorld
          refine ⟨[⟨.value, .typeApplication (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal")) [function], world, .error error, w1⟩], ?_, ?_⟩
          · refine ⟨by simp, ?_, ?_, ?_⟩
            ·
              intro slot event atSlot
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType]
              | succ slot =>
                  simp at atSlot
            ·
              build_precomp_chain
            · refine ⟨[], ⟨.value, .typeApplication (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal")) [function], world, .error error, w1⟩, rfl, ?_, ?_⟩
              · intro event member
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              · rfl
          ·
            intro event member
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
            rcases member with rfl
            · exact h0
      | ok v0 =>
          exact protocols_precomp_terminal_type_stage1 o core typeOfOps dispatch function argtypes world selected isType w1 v0 h0 result finalWorld observed

private theorem protocols_precomp_divergence_forward_type_stage2 {X Y D CI CF Version L : Type}
    (o : LOps X Y (PrecompilableValue L) D CI CF Version)
    (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
    (typeOfOps : PrecompilableTypeofOps o) (dispatch : PrecompilableDispatch o)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (world : World X D CI CF)
    (selected : typeOfOps.selection function = .base)
    (isType : core.isa function (JuliaLean.base.boot.coreV core "Type") = true)
    (w1 : World X D CI CF) (v0 : PrecompilableValue L)
    (h0 : observePrecompilable (liftPrecompilableCore o (core.applyType (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal")) [function])) world = some (.ok v0, w1))
    (w2 : World X D CI CF) (v1 : PrecompilableValue L)
    (h1 : observePrecompilable (liftPrecompilableCore o (core.applyIterate (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)])) w1 = some (.ok v1, w2))
    (divergent : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = none) :
    PrecompilableDivergence o core typeOfOps dispatch function argtypes world := by
  cases finalSelected : dispatch.selection v1 with
  | base =>
      cases h2 : observePrecompilable (precompilableQuery o dispatch.compiler v1) w2 with
      | none =>
          refine ⟨[⟨.value, .typeApplication (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal")) [function], world, .ok v0, w1⟩, ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, .ok v1, w2⟩], w2, .int32, .query v1, ?_, ?_, ?_⟩
          · refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · simp [precompilableHasTypeofCall, selected, isType]
            ·
              intro slot event atSlot
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
              | succ slot =>
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
                  | succ slot =>
                      simp at atSlot
            ·
              build_precomp_chain
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl
              all_goals trivial
            ·
              intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl
              · exact h0
              · exact h1
          · simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
          · exact h2
      | some pair =>
          rcases pair with ⟨outcome, w3⟩
          cases outcome with
          | error error =>
              have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.error error, w3) := by
                simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, finalSelected, h0, h1, h2]
              rw [run] at divergent
              cases divergent
          | ok v2 =>
              have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.ok (.bool (v2.val != 0)), w3) := by
                simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, finalSelected, h0, h1, h2]
              rw [run] at divergent
              cases divergent
  | custom =>
      cases h2 : observePrecompilable (dispatch.custom v1) w2 with
      | none =>
          refine ⟨[⟨.value, .typeApplication (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal")) [function], world, .ok v0, w1⟩, ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, .ok v1, w2⟩], w2, .returned, .custom v1, ?_, ?_, ?_⟩
          · refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · simp [precompilableHasTypeofCall, selected, isType]
            ·
              intro slot event atSlot
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
              | succ slot =>
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
                  | succ slot =>
                      simp at atSlot
            ·
              build_precomp_chain
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl
              all_goals trivial
            ·
              intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl
              · exact h0
              · exact h1
          · simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
          · exact h2
      | some pair =>
          rcases pair with ⟨outcome, w3⟩
          cases outcome with
          | error error =>
              have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.error error, w3) := by
                simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, finalSelected, h0, h1, h2]
              rw [run] at divergent
              cases divergent
          | ok v2 =>
              have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.ok v2, w3) := by
                simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, finalSelected, h0, h1, h2]
              rw [run] at divergent
              cases divergent

private theorem protocols_precomp_divergence_forward_type_stage1 {X Y D CI CF Version L : Type}
    (o : LOps X Y (PrecompilableValue L) D CI CF Version)
    (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
    (typeOfOps : PrecompilableTypeofOps o) (dispatch : PrecompilableDispatch o)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (world : World X D CI CF)
    (selected : typeOfOps.selection function = .base)
    (isType : core.isa function (JuliaLean.base.boot.coreV core "Type") = true)
    (w1 : World X D CI CF) (v0 : PrecompilableValue L)
    (h0 : observePrecompilable (liftPrecompilableCore o (core.applyType (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal")) [function])) world = some (.ok v0, w1))
    (divergent : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = none) :
    PrecompilableDivergence o core typeOfOps dispatch function argtypes world := by
  cases h1 : observePrecompilable (liftPrecompilableCore o (core.applyIterate (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)])) w1 with
  | none =>
      refine ⟨[⟨.value, .typeApplication (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal")) [function], world, .ok v0, w1⟩], w1, .value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [precompilableHasTypeofCall, selected, isType]
        ·
          intro slot event atSlot
          cases slot with
          | zero =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
              subst event
              simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType]
          | succ slot =>
              simp at atSlot
        ·
          build_precomp_chain
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl
          all_goals trivial
        ·
          intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl
          · exact h0
      · simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType]
      · exact h1
  | some pair =>
      rcases pair with ⟨outcome, w2⟩
      cases outcome with
      | error error =>
          have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.error error, w2) := by
            simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, h0, h1]
          rw [run] at divergent
          cases divergent
      | ok v1 =>
          exact protocols_precomp_divergence_forward_type_stage2 o core typeOfOps dispatch function argtypes world selected isType w1 v0 h0 w2 v1 h1 divergent

private theorem protocols_precomp_divergence_forward_type {X Y D CI CF Version L : Type}
    (o : LOps X Y (PrecompilableValue L) D CI CF Version)
    (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
    (typeOfOps : PrecompilableTypeofOps o) (dispatch : PrecompilableDispatch o)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (world : World X D CI CF)
    (selected : typeOfOps.selection function = .base)
    (isType : core.isa function (JuliaLean.base.boot.coreV core "Type") = true)
    (divergent : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = none) :
    PrecompilableDivergence o core typeOfOps dispatch function argtypes world := by
  cases h0 : observePrecompilable (liftPrecompilableCore o (core.applyType (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal")) [function])) world with
  | none =>
      refine ⟨[], world, .value, .typeApplication (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal")) [function], ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [precompilableHasTypeofCall, selected, isType]
        ·
          intro slot event atSlot
          simp at atSlot
        ·
          exact .empty _
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
        ·
          intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
      · simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType]
      · exact h0
  | some pair =>
      rcases pair with ⟨outcome, w1⟩
      cases outcome with
      | error error =>
          have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.error error, w1) := by
            simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, h0]
          rw [run] at divergent
          cases divergent
      | ok v0 =>
          exact protocols_precomp_divergence_forward_type_stage1 o core typeOfOps dispatch function argtypes world selected isType w1 v0 h0 divergent

private theorem protocols_precomp_terminal_value_stage1 {X Y D CI CF Version L : Type}
    (o : LOps X Y (PrecompilableValue L) D CI CF Version)
    (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
    (typeOfOps : PrecompilableTypeofOps o) (dispatch : PrecompilableDispatch o)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (world : World X D CI CF)
    (selected : typeOfOps.selection function = .base)
    (isType : core.isa function (JuliaLean.base.boot.coreV core "Type") = false)
    (w1 : World X D CI CF) (v0 : PrecompilableValue L)
    (h0 : observePrecompilable (liftPrecompilableCore o (core.applyIterate (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", .leaf (core.typeOf function)]), .leaf (core.tuple argtypes.values)])) world = some (.ok v0, w1))
    (result : Except (LErr (PrecompilableValue L)) (DispatchValue (PrecompilableValue L)))
    (finalWorld : World X D CI CF)
    (observed : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world =
      some (result, finalWorld)) :
    ∃ events, PrecompilableTerminal core typeOfOps.selection dispatch.selection function argtypes world result finalWorld events ∧
      PrecompilableActualEvents o core typeOfOps dispatch events := by
  cases finalSelected : dispatch.selection v0 with
  | base =>
      cases h1 : observePrecompilable (precompilableQuery o dispatch.compiler v0) w1 with
      | none =>
          have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = none := by
            simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, finalSelected, h0, h1]
          rw [run] at observed
          cases observed
      | some pair =>
          rcases pair with ⟨outcome, w2⟩
          cases outcome with
          | error error =>
              have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.error error, w2) := by
                simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, finalSelected, h0, h1]
              rw [run] at observed
              injection observed with pairEq
              injection pairEq with resultEq worldEq
              subst result finalWorld
              refine ⟨[⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", .leaf (core.typeOf function)]), .leaf (core.tuple argtypes.values)], world, .ok v0, w1⟩, ⟨.int32, .query v0, w1, .error error, w2⟩], ?_, ?_⟩
              · refine ⟨by simp, ?_, ?_, ?_⟩
                ·
                  intro slot event atSlot
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
                      | succ slot =>
                          simp at atSlot
                ·
                  build_precomp_chain
                · refine ⟨[⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", .leaf (core.typeOf function)]), .leaf (core.tuple argtypes.values)], world, .ok v0, w1⟩], ⟨.int32, .query v0, w1, .error error, w2⟩, rfl, ?_, ?_⟩
                  · intro event member
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                    rcases member with rfl
                    all_goals trivial
                  · rfl
              ·
                intro event member
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                rcases member with rfl | rfl
                · exact h0
                · exact h1
          | ok v1 =>
              have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.ok (.bool (v1.val != 0)), w2) := by
                simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, finalSelected, h0, h1]
              rw [run] at observed
              injection observed with pairEq
              injection pairEq with resultEq worldEq
              subst result finalWorld
              refine ⟨[⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", .leaf (core.typeOf function)]), .leaf (core.tuple argtypes.values)], world, .ok v0, w1⟩, ⟨.int32, .query v0, w1, .ok v1, w2⟩], ?_, ?_⟩
              · refine ⟨by simp, ?_, ?_, ?_⟩
                ·
                  intro slot event atSlot
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
                      | succ slot =>
                          simp at atSlot
                ·
                  build_precomp_chain
                · refine ⟨[⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", .leaf (core.typeOf function)]), .leaf (core.tuple argtypes.values)], world, .ok v0, w1⟩], ⟨.int32, .query v0, w1, .ok v1, w2⟩, rfl, ?_, ?_⟩
                  · intro event member
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                    rcases member with rfl
                    all_goals trivial
                  · refine ⟨_, rfl, ?_⟩
                    simp
              ·
                intro event member
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                rcases member with rfl | rfl
                · exact h0
                · exact h1
  | custom =>
      cases h1 : observePrecompilable (dispatch.custom v0) w1 with
      | none =>
          have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = none := by
            simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, finalSelected, h0, h1]
          rw [run] at observed
          cases observed
      | some pair =>
          rcases pair with ⟨outcome, w2⟩
          cases outcome with
          | error error =>
              have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.error error, w2) := by
                simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, finalSelected, h0, h1]
              rw [run] at observed
              injection observed with pairEq
              injection pairEq with resultEq worldEq
              subst result finalWorld
              refine ⟨[⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", .leaf (core.typeOf function)]), .leaf (core.tuple argtypes.values)], world, .ok v0, w1⟩, ⟨.returned, .custom v0, w1, .error error, w2⟩], ?_, ?_⟩
              · refine ⟨by simp, ?_, ?_, ?_⟩
                ·
                  intro slot event atSlot
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
                      | succ slot =>
                          simp at atSlot
                ·
                  build_precomp_chain
                · refine ⟨[⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", .leaf (core.typeOf function)]), .leaf (core.tuple argtypes.values)], world, .ok v0, w1⟩], ⟨.returned, .custom v0, w1, .error error, w2⟩, rfl, ?_, ?_⟩
                  · intro event member
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                    rcases member with rfl
                    all_goals trivial
                  · rfl
              ·
                intro event member
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                rcases member with rfl | rfl
                · exact h0
                · exact h1
          | ok v1 =>
              have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.ok v1, w2) := by
                simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, finalSelected, h0, h1]
              rw [run] at observed
              injection observed with pairEq
              injection pairEq with resultEq worldEq
              subst result finalWorld
              refine ⟨[⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", .leaf (core.typeOf function)]), .leaf (core.tuple argtypes.values)], world, .ok v0, w1⟩, ⟨.returned, .custom v0, w1, .ok v1, w2⟩], ?_, ?_⟩
              · refine ⟨by simp, ?_, ?_, ?_⟩
                ·
                  intro slot event atSlot
                  cases slot with
                  | zero =>
                      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                      subst event
                      simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
                  | succ slot =>
                      cases slot with
                      | zero =>
                          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                          subst event
                          simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
                      | succ slot =>
                          simp at atSlot
                ·
                  build_precomp_chain
                · refine ⟨[⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", .leaf (core.typeOf function)]), .leaf (core.tuple argtypes.values)], world, .ok v0, w1⟩], ⟨.returned, .custom v0, w1, .ok v1, w2⟩, rfl, ?_, ?_⟩
                  · intro event member
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                    rcases member with rfl
                    all_goals trivial
                  · rfl
              ·
                intro event member
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
                rcases member with rfl | rfl
                · exact h0
                · exact h1

private theorem protocols_precomp_terminal_value {X Y D CI CF Version L : Type}
    (o : LOps X Y (PrecompilableValue L) D CI CF Version)
    (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
    (typeOfOps : PrecompilableTypeofOps o) (dispatch : PrecompilableDispatch o)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (world : World X D CI CF)
    (selected : typeOfOps.selection function = .base)
    (isType : core.isa function (JuliaLean.base.boot.coreV core "Type") = false)
    (result : Except (LErr (PrecompilableValue L)) (DispatchValue (PrecompilableValue L)))
    (finalWorld : World X D CI CF)
    (observed : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world =
      some (result, finalWorld)) :
    ∃ events, PrecompilableTerminal core typeOfOps.selection dispatch.selection function argtypes world result finalWorld events ∧
      PrecompilableActualEvents o core typeOfOps dispatch events := by
  cases h0 : observePrecompilable (liftPrecompilableCore o (core.applyIterate (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", .leaf (core.typeOf function)]), .leaf (core.tuple argtypes.values)])) world with
  | none =>
      have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = none := by
        simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, h0]
      rw [run] at observed
      cases observed
  | some pair =>
      rcases pair with ⟨outcome, w1⟩
      cases outcome with
      | error error =>
          have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.error error, w1) := by
            simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, h0]
          rw [run] at observed
          injection observed with pairEq
          injection pairEq with resultEq worldEq
          subst result finalWorld
          refine ⟨[⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", .leaf (core.typeOf function)]), .leaf (core.tuple argtypes.values)], world, .error error, w1⟩], ?_, ?_⟩
          · refine ⟨by simp, ?_, ?_, ?_⟩
            ·
              intro slot event atSlot
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType]
              | succ slot =>
                  simp at atSlot
            ·
              build_precomp_chain
            · refine ⟨[], ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", .leaf (core.typeOf function)]), .leaf (core.tuple argtypes.values)], world, .error error, w1⟩, rfl, ?_, ?_⟩
              · intro event member
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              · rfl
          ·
            intro event member
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
            rcases member with rfl
            · exact h0
      | ok v0 =>
          exact protocols_precomp_terminal_value_stage1 o core typeOfOps dispatch function argtypes world selected isType w1 v0 h0 result finalWorld observed

private theorem protocols_precomp_divergence_forward_value_stage1 {X Y D CI CF Version L : Type}
    (o : LOps X Y (PrecompilableValue L) D CI CF Version)
    (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
    (typeOfOps : PrecompilableTypeofOps o) (dispatch : PrecompilableDispatch o)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (world : World X D CI CF)
    (selected : typeOfOps.selection function = .base)
    (isType : core.isa function (JuliaLean.base.boot.coreV core "Type") = false)
    (w1 : World X D CI CF) (v0 : PrecompilableValue L)
    (h0 : observePrecompilable (liftPrecompilableCore o (core.applyIterate (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", .leaf (core.typeOf function)]), .leaf (core.tuple argtypes.values)])) world = some (.ok v0, w1))
    (divergent : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = none) :
    PrecompilableDivergence o core typeOfOps dispatch function argtypes world := by
  cases finalSelected : dispatch.selection v0 with
  | base =>
      cases h1 : observePrecompilable (precompilableQuery o dispatch.compiler v0) w1 with
      | none =>
          refine ⟨[⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", .leaf (core.typeOf function)]), .leaf (core.tuple argtypes.values)], world, .ok v0, w1⟩], w1, .int32, .query v0, ?_, ?_, ?_⟩
          · refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · simp [precompilableHasTypeofCall, selected, isType]
            ·
              intro slot event atSlot
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
              | succ slot =>
                  simp at atSlot
            ·
              build_precomp_chain
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl
              all_goals trivial
            ·
              intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl
              · exact h0
          · simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
          · exact h1
      | some pair =>
          rcases pair with ⟨outcome, w2⟩
          cases outcome with
          | error error =>
              have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.error error, w2) := by
                simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, finalSelected, h0, h1]
              rw [run] at divergent
              cases divergent
          | ok v1 =>
              have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.ok (.bool (v1.val != 0)), w2) := by
                simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, finalSelected, h0, h1]
              rw [run] at divergent
              cases divergent
  | custom =>
      cases h1 : observePrecompilable (dispatch.custom v0) w1 with
      | none =>
          refine ⟨[⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", .leaf (core.typeOf function)]), .leaf (core.tuple argtypes.values)], world, .ok v0, w1⟩], w1, .returned, .custom v0, ?_, ?_, ?_⟩
          · refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · simp [precompilableHasTypeofCall, selected, isType]
            ·
              intro slot event atSlot
              cases slot with
              | zero =>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at atSlot
                  subst event
                  simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
              | succ slot =>
                  simp at atSlot
            ·
              build_precomp_chain
            · intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl
              all_goals trivial
            ·
              intro event member
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
              rcases member with rfl
              · exact h0
          · simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType, finalSelected]
          · exact h1
      | some pair =>
          rcases pair with ⟨outcome, w2⟩
          cases outcome with
          | error error =>
              have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.error error, w2) := by
                simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, finalSelected, h0, h1]
              rw [run] at divergent
              cases divergent
          | ok v1 =>
              have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.ok v1, w2) := by
                simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, finalSelected, h0, h1]
              rw [run] at divergent
              cases divergent

private theorem protocols_precomp_divergence_forward_value {X Y D CI CF Version L : Type}
    (o : LOps X Y (PrecompilableValue L) D CI CF Version)
    (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
    (typeOfOps : PrecompilableTypeofOps o) (dispatch : PrecompilableDispatch o)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (world : World X D CI CF)
    (selected : typeOfOps.selection function = .base)
    (isType : core.isa function (JuliaLean.base.boot.coreV core "Type") = false)
    (divergent : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = none) :
    PrecompilableDivergence o core typeOfOps dispatch function argtypes world := by
  cases h0 : observePrecompilable (liftPrecompilableCore o (core.applyIterate (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", .leaf (core.typeOf function)]), .leaf (core.tuple argtypes.values)])) world with
  | none =>
      refine ⟨[], world, .value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", .leaf (core.typeOf function)]), .leaf (core.tuple argtypes.values)], ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [precompilableHasTypeofCall, selected, isType]
        ·
          intro slot event atSlot
          simp at atSlot
        ·
          exact .empty _
        · intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
        ·
          intro event member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
      · simp [PrecompilableRequestAllowed, precompilableHasTypeofCall, precompilableValueAt, selected, isType]
      · exact h0
  | some pair =>
      rcases pair with ⟨outcome, w1⟩
      cases outcome with
      | error error =>
          have run : observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = some (.error error, w1) := by
            simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, h0]
          rw [run] at divergent
          cases divergent
      | ok v0 =>
          exact protocols_precomp_divergence_forward_value_stage1 o core typeOfOps dispatch function argtypes world selected isType w1 v0 h0 divergent

private theorem protocols_precomp_divergence_reverse_custom {X Y D CI CF Version L : Type}
    (o : LOps X Y (PrecompilableValue L) D CI CF Version)
    (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
    (typeOfOps : PrecompilableTypeofOps o) (dispatch : PrecompilableDispatch o)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L) (world : World X D CI CF)
    (selected : typeOfOps.selection function = .custom)
    (witness : PrecompilableDivergence o core typeOfOps dispatch function argtypes world) :
    observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = none := by
  rcases witness with ⟨events, middle, kind, request,
    ⟨bound, order, chain0, succeeded, actual⟩, allowed, divergent⟩
  have hasFirst : precompilableHasTypeofCall core typeOfOps.selection function = true := by
    simp [precompilableHasTypeofCall, selected]
  rw [hasFirst] at bound
  change events.length < 3 at bound
  cases events with
  | nil =>
      have middleEq := protocols_precomp_chain_nil chain0
      subst middle
      let probe : PrecompilableEvent (World X D CI CF) L :=
        ⟨kind, request, world, .error .typeError, world⟩
      obtain ⟨before, after, outcome, shaped⟩ := protocols_precomp_initial_custom core typeOfOps.selection dispatch.selection function argtypes _ probe selected (allowed)
      have hnext : observePrecompilable (typeOfOps.custom function) world = none := by
        have transported := congrArg
          (fun event : PrecompilableEvent (World X D CI CF) L =>
            observePrecompilable (precompilableRequestAction o core typeOfOps dispatch event.request)
              world = none) shaped
        exact Eq.mp transported divergent
      simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isprecompilable_type_query, hnext]
  | cons event0 rest1 =>
      obtain ⟨before0, w1, outcome0, eventEq0⟩ :=
        protocols_precomp_initial_custom core typeOfOps.selection dispatch.selection function argtypes _ event0 selected (order 0 event0 (by rfl))
      subst event0
      rcases protocols_precomp_chain_cons chain0 with ⟨beforeEq0, chain1⟩
      simp only [PrecompilableEvent.before] at beforeEq0
      subst before0
      have success0 := succeeded ⟨.value, .customTypeof function, world, outcome0, w1⟩ (by simp)
      have step0 := actual ⟨.value, .customTypeof function, world, outcome0, w1⟩ (by simp)
      cases outcome0 with
      | error error => cases success0
      | ok v0 =>
          have h0 : observePrecompilable (typeOfOps.custom function) world = some (.ok v0, w1) := by
            exact step0
          cases rest1 with
          | nil =>
              have middleEq := protocols_precomp_chain_nil chain1
              subst middle
              let probe : PrecompilableEvent (World X D CI CF) L :=
                ⟨kind, request, w1, .error .typeError, w1⟩
              obtain ⟨before, after, outcome, shaped⟩ := protocols_precomp_splat_after core typeOfOps.selection dispatch.selection function argtypes _ v0 probe (by simp [precompilableHasTypeofCall, selected]) (by rfl) (allowed)
              have hnext : observePrecompilable (liftPrecompilableCore o (core.applyIterate (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)])) w1 = none := by
                have transported := congrArg
                  (fun event : PrecompilableEvent (World X D CI CF) L =>
                    observePrecompilable (precompilableRequestAction o core typeOfOps dispatch event.request)
                      w1 = none) shaped
                exact Eq.mp transported divergent
              simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isprecompilable_type_query, h0, hnext]
          | cons event1 rest2 =>
              obtain ⟨before1, w2, outcome1, eventEq1⟩ :=
                protocols_precomp_splat_after core typeOfOps.selection dispatch.selection function argtypes _ v0 event1 (by simp [precompilableHasTypeofCall, selected]) (by rfl) (order 1 event1 (by rfl))
              subst event1
              rcases protocols_precomp_chain_cons chain1 with ⟨beforeEq1, chain2⟩
              simp only [PrecompilableEvent.before] at beforeEq1
              subst before1
              have success1 := succeeded ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, outcome1, w2⟩ (by simp)
              have step1 := actual ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, outcome1, w2⟩ (by simp)
              cases outcome1 with
              | error error => cases success1
              | ok v1 =>
                  have h1 : observePrecompilable (liftPrecompilableCore o (core.applyIterate (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)])) w1 = some (.ok v1, w2) := by
                    exact step1
                  cases rest2 with
                  | nil =>
                      cases finalSelected : dispatch.selection v1 with
                      | base =>
                          have middleEq := protocols_precomp_chain_nil chain2
                          subst middle
                          let probe : PrecompilableEvent (World X D CI CF) L :=
                            ⟨kind, request, w2, .error .typeError, w2⟩
                          obtain ⟨before, after, outcome, shaped⟩ := protocols_precomp_final_query core typeOfOps.selection dispatch.selection function argtypes _ v1 probe true (by simp [precompilableHasTypeofCall, selected]) (by rfl) finalSelected (allowed)
                          have hnext : observePrecompilable (precompilableQuery o dispatch.compiler v1) w2 = none := by
                            have transported := congrArg
                              (fun event : PrecompilableEvent (World X D CI CF) L =>
                                observePrecompilable (precompilableRequestAction o core typeOfOps dispatch event.request)
                                  w2 = none) shaped
                            exact Eq.mp transported divergent
                          simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isprecompilable_type_query, finalSelected, h0, h1, hnext]
                      | custom =>
                          have middleEq := protocols_precomp_chain_nil chain2
                          subst middle
                          let probe : PrecompilableEvent (World X D CI CF) L :=
                            ⟨kind, request, w2, .error .typeError, w2⟩
                          obtain ⟨before, after, outcome, shaped⟩ := protocols_precomp_final_custom core typeOfOps.selection dispatch.selection function argtypes _ v1 probe true (by simp [precompilableHasTypeofCall, selected]) (by rfl) finalSelected (allowed)
                          have hnext : observePrecompilable (dispatch.custom v1) w2 = none := by
                            have transported := congrArg
                              (fun event : PrecompilableEvent (World X D CI CF) L =>
                                observePrecompilable (precompilableRequestAction o core typeOfOps dispatch event.request)
                                  w2 = none) shaped
                            exact Eq.mp transported divergent
                          simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isprecompilable_type_query, finalSelected, h0, h1, hnext]
                  | cons event2 rest3 =>
                      simp only [List.length_cons] at bound
                      omega

private theorem protocols_precomp_divergence_reverse_type {X Y D CI CF Version L : Type}
    (o : LOps X Y (PrecompilableValue L) D CI CF Version)
    (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
    (typeOfOps : PrecompilableTypeofOps o) (dispatch : PrecompilableDispatch o)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L) (world : World X D CI CF)
    (selected : typeOfOps.selection function = .base)
    (isType : core.isa function (JuliaLean.base.boot.coreV core "Type") = true)
    (witness : PrecompilableDivergence o core typeOfOps dispatch function argtypes world) :
    observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = none := by
  rcases witness with ⟨events, middle, kind, request,
    ⟨bound, order, chain0, succeeded, actual⟩, allowed, divergent⟩
  have hasFirst : precompilableHasTypeofCall core typeOfOps.selection function = true := by
    simp [precompilableHasTypeofCall, selected, isType]
  rw [hasFirst] at bound
  change events.length < 3 at bound
  cases events with
  | nil =>
      have middleEq := protocols_precomp_chain_nil chain0
      subst middle
      let probe : PrecompilableEvent (World X D CI CF) L :=
        ⟨kind, request, world, .error .typeError, world⟩
      obtain ⟨before, after, outcome, shaped⟩ := protocols_precomp_initial_type core typeOfOps.selection dispatch.selection function argtypes _ probe selected isType (allowed)
      have hnext : observePrecompilable (liftPrecompilableCore o (core.applyType (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal")) [function])) world = none := by
        have transported := congrArg
          (fun event : PrecompilableEvent (World X D CI CF) L =>
            observePrecompilable (precompilableRequestAction o core typeOfOps dispatch event.request)
              world = none) shaped
        exact Eq.mp transported divergent
      simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, hnext]
  | cons event0 rest1 =>
      obtain ⟨before0, w1, outcome0, eventEq0⟩ :=
        protocols_precomp_initial_type core typeOfOps.selection dispatch.selection function argtypes _ event0 selected isType (order 0 event0 (by rfl))
      subst event0
      rcases protocols_precomp_chain_cons chain0 with ⟨beforeEq0, chain1⟩
      simp only [PrecompilableEvent.before] at beforeEq0
      subst before0
      have success0 := succeeded ⟨.value, .typeApplication (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal")) [function], world, outcome0, w1⟩ (by simp)
      have step0 := actual ⟨.value, .typeApplication (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal")) [function], world, outcome0, w1⟩ (by simp)
      cases outcome0 with
      | error error => cases success0
      | ok v0 =>
          have h0 : observePrecompilable (liftPrecompilableCore o (core.applyType (JuliaLean.base.boot.coreV core (if core.hasFreeTypevars function then "Type" else "TypeEgal")) [function])) world = some (.ok v0, w1) := by
            exact step0
          cases rest1 with
          | nil =>
              have middleEq := protocols_precomp_chain_nil chain1
              subst middle
              let probe : PrecompilableEvent (World X D CI CF) L :=
                ⟨kind, request, w1, .error .typeError, w1⟩
              obtain ⟨before, after, outcome, shaped⟩ := protocols_precomp_splat_after core typeOfOps.selection dispatch.selection function argtypes _ v0 probe (by simp [precompilableHasTypeofCall, selected, isType]) (by rfl) (allowed)
              have hnext : observePrecompilable (liftPrecompilableCore o (core.applyIterate (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)])) w1 = none := by
                have transported := congrArg
                  (fun event : PrecompilableEvent (World X D CI CF) L =>
                    observePrecompilable (precompilableRequestAction o core typeOfOps dispatch event.request)
                      w1 = none) shaped
                exact Eq.mp transported divergent
              simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, h0, hnext]
          | cons event1 rest2 =>
              obtain ⟨before1, w2, outcome1, eventEq1⟩ :=
                protocols_precomp_splat_after core typeOfOps.selection dispatch.selection function argtypes _ v0 event1 (by simp [precompilableHasTypeofCall, selected, isType]) (by rfl) (order 1 event1 (by rfl))
              subst event1
              rcases protocols_precomp_chain_cons chain1 with ⟨beforeEq1, chain2⟩
              simp only [PrecompilableEvent.before] at beforeEq1
              subst before1
              have success1 := succeeded ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, outcome1, w2⟩ (by simp)
              have step1 := actual ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)], w1, outcome1, w2⟩ (by simp)
              cases outcome1 with
              | error error => cases success1
              | ok v1 =>
                  have h1 : observePrecompilable (liftPrecompilableCore o (core.applyIterate (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", v0]), .leaf (core.tuple argtypes.values)])) w1 = some (.ok v1, w2) := by
                    exact step1
                  cases rest2 with
                  | nil =>
                      cases finalSelected : dispatch.selection v1 with
                      | base =>
                          have middleEq := protocols_precomp_chain_nil chain2
                          subst middle
                          let probe : PrecompilableEvent (World X D CI CF) L :=
                            ⟨kind, request, w2, .error .typeError, w2⟩
                          obtain ⟨before, after, outcome, shaped⟩ := protocols_precomp_final_query core typeOfOps.selection dispatch.selection function argtypes _ v1 probe true (by simp [precompilableHasTypeofCall, selected, isType]) (by rfl) finalSelected (allowed)
                          have hnext : observePrecompilable (precompilableQuery o dispatch.compiler v1) w2 = none := by
                            have transported := congrArg
                              (fun event : PrecompilableEvent (World X D CI CF) L =>
                                observePrecompilable (precompilableRequestAction o core typeOfOps dispatch event.request)
                                  w2 = none) shaped
                            exact Eq.mp transported divergent
                          simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, finalSelected, h0, h1, hnext]
                      | custom =>
                          have middleEq := protocols_precomp_chain_nil chain2
                          subst middle
                          let probe : PrecompilableEvent (World X D CI CF) L :=
                            ⟨kind, request, w2, .error .typeError, w2⟩
                          obtain ⟨before, after, outcome, shaped⟩ := protocols_precomp_final_custom core typeOfOps.selection dispatch.selection function argtypes _ v1 probe true (by simp [precompilableHasTypeofCall, selected, isType]) (by rfl) finalSelected (allowed)
                          have hnext : observePrecompilable (dispatch.custom v1) w2 = none := by
                            have transported := congrArg
                              (fun event : PrecompilableEvent (World X D CI CF) L =>
                                observePrecompilable (precompilableRequestAction o core typeOfOps dispatch event.request)
                                  w2 = none) shaped
                            exact Eq.mp transported divergent
                          simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, finalSelected, h0, h1, hnext]
                  | cons event2 rest3 =>
                      simp only [List.length_cons] at bound
                      omega

private theorem protocols_precomp_divergence_reverse_value {X Y D CI CF Version L : Type}
    (o : LOps X Y (PrecompilableValue L) D CI CF Version)
    (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
    (typeOfOps : PrecompilableTypeofOps o) (dispatch : PrecompilableDispatch o)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L) (world : World X D CI CF)
    (selected : typeOfOps.selection function = .base)
    (isType : core.isa function (JuliaLean.base.boot.coreV core "Type") = false)
    (witness : PrecompilableDivergence o core typeOfOps dispatch function argtypes world) :
    observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = none := by
  rcases witness with ⟨events, middle, kind, request,
    ⟨bound, order, chain0, succeeded, actual⟩, allowed, divergent⟩
  have hasFirst : precompilableHasTypeofCall core typeOfOps.selection function = false := by
    simp [precompilableHasTypeofCall, selected, isType]
  rw [hasFirst] at bound
  change events.length < 2 at bound
  cases events with
  | nil =>
      have middleEq := protocols_precomp_chain_nil chain0
      subst middle
      let probe : PrecompilableEvent (World X D CI CF) L :=
        ⟨kind, request, world, .error .typeError, world⟩
      obtain ⟨before, after, outcome, shaped⟩ := protocols_precomp_initial_value core typeOfOps.selection dispatch.selection function argtypes _ probe selected isType (allowed)
      have hnext : observePrecompilable (liftPrecompilableCore o (core.applyIterate (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", .leaf (core.typeOf function)]), .leaf (core.tuple argtypes.values)])) world = none := by
        have transported := congrArg
          (fun event : PrecompilableEvent (World X D CI CF) L =>
            observePrecompilable (precompilableRequestAction o core typeOfOps dispatch event.request)
              world = none) shaped
        exact Eq.mp transported divergent
      simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, hnext]
  | cons event0 rest1 =>
      obtain ⟨before0, w1, outcome0, eventEq0⟩ :=
        protocols_precomp_initial_value core typeOfOps.selection dispatch.selection function argtypes _ event0 selected isType (order 0 event0 (by rfl))
      subst event0
      rcases protocols_precomp_chain_cons chain0 with ⟨beforeEq0, chain1⟩
      simp only [PrecompilableEvent.before] at beforeEq0
      subst before0
      have success0 := succeeded ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", .leaf (core.typeOf function)]), .leaf (core.tuple argtypes.values)], world, outcome0, w1⟩ (by simp)
      have step0 := actual ⟨.value, .splat (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", .leaf (core.typeOf function)]), .leaf (core.tuple argtypes.values)], world, outcome0, w1⟩ (by simp)
      cases outcome0 with
      | error error => cases success0
      | ok v0 =>
          have h0 : observePrecompilable (liftPrecompilableCore o (core.applyIterate (.leaf (.inl PrecompilableBuiltin.baseIterate)) [.leaf (.inl PrecompilableBuiltin.coreApplyType), .leaf (core.tuple [JuliaLean.base.boot.coreV core "Tuple", .leaf (core.typeOf function)]), .leaf (core.tuple argtypes.values)])) world = some (.ok v0, w1) := by
            exact step0
          cases rest1 with
          | nil =>
              cases finalSelected : dispatch.selection v0 with
              | base =>
                  have middleEq := protocols_precomp_chain_nil chain1
                  subst middle
                  let probe : PrecompilableEvent (World X D CI CF) L :=
                    ⟨kind, request, w1, .error .typeError, w1⟩
                  obtain ⟨before, after, outcome, shaped⟩ := protocols_precomp_final_query core typeOfOps.selection dispatch.selection function argtypes _ v0 probe false (by simp [precompilableHasTypeofCall, selected, isType]) (by rfl) finalSelected (allowed)
                  have hnext : observePrecompilable (precompilableQuery o dispatch.compiler v0) w1 = none := by
                    have transported := congrArg
                      (fun event : PrecompilableEvent (World X D CI CF) L =>
                        observePrecompilable (precompilableRequestAction o core typeOfOps dispatch event.request)
                          w1 = none) shaped
                    exact Eq.mp transported divergent
                  simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, finalSelected, h0, hnext]
              | custom =>
                  have middleEq := protocols_precomp_chain_nil chain1
                  subst middle
                  let probe : PrecompilableEvent (World X D CI CF) L :=
                    ⟨kind, request, w1, .error .typeError, w1⟩
                  obtain ⟨before, after, outcome, shaped⟩ := protocols_precomp_final_custom core typeOfOps.selection dispatch.selection function argtypes _ v0 probe false (by simp [precompilableHasTypeofCall, selected, isType]) (by rfl) finalSelected (allowed)
                  have hnext : observePrecompilable (dispatch.custom v0) w1 = none := by
                    have transported := congrArg
                      (fun event : PrecompilableEvent (World X D CI CF) L =>
                        observePrecompilable (precompilableRequestAction o core typeOfOps dispatch event.request)
                          w1 = none) shaped
                    exact Eq.mp transported divergent
                  simp [isPrecompilableFunction, precompilableSignature, protocols_precomp_typeof, protocols_precomp_bind, protocols_precomp_map, Except.map, protocols_precomp_pure, JuliaLean.base.boot.tupleV, selected, isType, isprecompilable_type_query, finalSelected, h0, hnext]
          | cons event1 rest2 =>
              simp only [List.length_cons] at bound
              omega

private theorem protocols_precomp_body {X Y D CI CF Version L : Type}
    (o : LOps X Y (PrecompilableValue L) D CI CF Version)
    (core : JuliaLean.base.boot.CoreOps (World X D CI CF) (PrecompilableLeaf L))
    (typeOfOps : PrecompilableTypeofOps o) (dispatch : PrecompilableDispatch o)
    (function : PrecompilableValue L) (argtypes : PrecompilableArguments L)
    (world : World X D CI CF) :
    (∀ result finalWorld,
      observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world =
        some (result, finalWorld) →
      ∃ events,
        PrecompilableTerminal core typeOfOps.selection dispatch.selection function argtypes world result finalWorld events ∧
        PrecompilableActualEvents o core typeOfOps dispatch events) ∧
    (observePrecompilable (isPrecompilableFunction o core typeOfOps dispatch function argtypes) world = none ↔
      PrecompilableDivergence o core typeOfOps dispatch function argtypes world) := by
  cases selected : typeOfOps.selection function with
  | custom =>
      exact ⟨protocols_precomp_terminal_custom o core typeOfOps dispatch function argtypes world selected,
        protocols_precomp_divergence_forward_custom o core typeOfOps dispatch function argtypes world selected,
        protocols_precomp_divergence_reverse_custom o core typeOfOps dispatch function argtypes world selected⟩
  | base =>
      cases isType : core.isa function (JuliaLean.base.boot.coreV core "Type") with
      | false =>
          exact ⟨protocols_precomp_terminal_value o core typeOfOps dispatch function argtypes world selected isType,
            protocols_precomp_divergence_forward_value o core typeOfOps dispatch function argtypes world selected isType,
            protocols_precomp_divergence_reverse_value o core typeOfOps dispatch function argtypes world selected isType⟩
      | true =>
          exact ⟨protocols_precomp_terminal_type o core typeOfOps dispatch function argtypes world selected isType,
            protocols_precomp_divergence_forward_type o core typeOfOps dispatch function argtypes world selected isType,
            protocols_precomp_divergence_reverse_type o core typeOfOps dispatch function argtypes world selected isType⟩

theorem IsPrecompilableFunctionCorrect_proven : IsPrecompilableFunctionCorrect := by
  refine ⟨protocols_precomp_adapter, ?_⟩
  intro X Y D CI CF Version L o core typeOfOps dispatch function argtypes world
  exact protocols_precomp_body o core typeOfOps dispatch function argtypes world

theorem PrecompileFunctionCorrect_proven : PrecompileFunctionCorrect := by
  refine ⟨protocols_precomp_adapter, ?_⟩
  intro X Y D CI CF Version L Method o core typeOfOps witnessCompiler ops function argtypes world
  exact protocols_precomp_body o core typeOfOps
    { compiler := witnessCompiler, selection := fun _ => .custom, custom := ops.unary }
    function argtypes world

theorem PrecompileFunctionMethodCorrect_proven : PrecompileFunctionMethodCorrect := by
  refine ⟨protocols_precomp_adapter, ?_⟩
  intro X Y D CI CF Version L Method o core typeOfOps witnessCompiler ops function argtypes method world
  exact protocols_precomp_body o core typeOfOps
    { compiler := witnessCompiler, selection := fun _ => .custom,
      custom := fun signature => ops.withMethod signature method }
    function argtypes world

theorem IsPrecompilableFunctionCorrectReasonable_proven : IsPrecompilableFunctionCorrectReasonable :=
  IsPrecompilableFunctionCorrectReasonable_weaken IsPrecompilableFunctionCorrect_proven

theorem PrecompileFunctionCorrectReasonable_proven : PrecompileFunctionCorrectReasonable :=
  PrecompileFunctionCorrectReasonable_weaken PrecompileFunctionCorrect_proven

theorem PrecompileFunctionMethodCorrectReasonable_proven : PrecompileFunctionMethodCorrectReasonable :=
  PrecompileFunctionMethodCorrectReasonable_weaken PrecompileFunctionMethodCorrect_proven

end JuliaLean.Proofs.base.loading.Models2Group4
