/-!
The effects representation (`Compiler/src/effects.jl`) at Julia master
`f755f49a9e41380d7da126b3c1db9fe7f83dd027`.

`Effects` mirrors the ten effect fields with their `UInt8`/`Bool` representations
(`Compiler/src/effects.jl:132-166`), the effect-bit constants
(`Compiler/src/effects.jl:168-195`), the standard constants `EFFECTS_TOTAL`,
`EFFECTS_THROWS`, `EFFECTS_UNKNOWN`, `EFFECTS_MINIMAL`
(`Compiler/src/effects.jl:197-200`), the update constructor (`:202-224`),
`is_better_effects` (`:226-302`), `merge_effects`/`merge_effectbits` (`:304-324`), the
predicates (`:326-369`), `encode_effects`/`decode_effects` (`:372-397`) and
`is_foldable`/`is_foldable_nothrow`/`is_removable_if_unused`/`is_finalizer_inlineable`
(`:339-358`).

The semantics of the effect claims is documented by the `Effects` docstring
(`Compiler/src/effects.jl:44-131`) and `Base.@assume_effects`
(`base/experimental.jl`): `:consistent` means the method returns or terminates
consistently (egal results for egal inputs regardless of global state);
`:effect_free` means no externally semantically visible side effects;
`:inaccessiblememonly` means the method does not access or modify externally accessible
mutable memory; `:nothrow` means the method does not throw.
-/

namespace JuliaLean.CompilerChecks

/-- `Effects` (`Compiler/src/effects.jl:132-166`). The `UInt8` fields use the bit
constants below; `0x00` is `ALWAYS_TRUE`, `0x01` is `ALWAYS_FALSE`. -/
structure Effects where
  consistent : UInt8
  effect_free : UInt8
  reset_safe : UInt8
  nothrow : Bool
  terminates : Bool
  notaskstate : Bool
  inaccessiblememonly : UInt8
  noub : UInt8
  nonoverlayed : UInt8
  nortcall : Bool
  deriving Repr, BEq, DecidableEq

/-- `ALWAYS_TRUE` (`Compiler/src/effects.jl:168`). -/
def ALWAYS_TRUE : UInt8 := 0x00
/-- `ALWAYS_FALSE` (`Compiler/src/effects.jl:169`). -/
def ALWAYS_FALSE : UInt8 := 0x01
/-- `CONSISTENT_IF_NOTRETURNED` (`Compiler/src/effects.jl:172`). -/
def CONSISTENT_IF_NOTRETURNED : UInt8 := (0x01 : UInt8) <<< 1
/-- `CONSISTENT_IF_INACCESSIBLEMEMONLY` (`Compiler/src/effects.jl:173`). -/
def CONSISTENT_IF_INACCESSIBLEMEMONLY : UInt8 := (0x01 : UInt8) <<< 2
/-- `EFFECT_FREE_IF_INACCESSIBLEMEMONLY` (`Compiler/src/effects.jl:176`). -/
def EFFECT_FREE_IF_INACCESSIBLEMEMONLY : UInt8 := 0x02
/-- `EFFECT_FREE_GLOBALLY` (`Compiler/src/effects.jl:183`). -/
def EFFECT_FREE_GLOBALLY : UInt8 := 0x03
/-- `INACCESSIBLEMEM_OR_ARGMEMONLY` (`Compiler/src/effects.jl:186`). -/
def INACCESSIBLEMEM_OR_ARGMEMONLY : UInt8 := (0x01 : UInt8) <<< 1
/-- `NOUB_IF_NOINBOUNDS` (`Compiler/src/effects.jl:189`). -/
def NOUB_IF_NOINBOUNDS : UInt8 := (0x01 : UInt8) <<< 1
/-- `CONSISTENT_OVERLAY` (`Compiler/src/effects.jl:192`). -/
def CONSISTENT_OVERLAY : UInt8 := (0x01 : UInt8) <<< 1
/-- `RESET_SAFE_IF_INACCESSIBLEMEMONLY` (`Compiler/src/effects.jl:195`). -/
def RESET_SAFE_IF_INACCESSIBLEMEMONLY : UInt8 := (0x01 : UInt8) <<< 1

/-- `EFFECTS_TOTAL` (`Compiler/src/effects.jl:197`). -/
def EFFECTS_TOTAL : Effects :=
  ⟨ALWAYS_TRUE, ALWAYS_TRUE, ALWAYS_TRUE, true, true, true, ALWAYS_TRUE, ALWAYS_TRUE, ALWAYS_TRUE, true⟩

/-- `EFFECTS_THROWS` (`Compiler/src/effects.jl:198`). -/
def EFFECTS_THROWS : Effects :=
  ⟨ALWAYS_TRUE, ALWAYS_TRUE, ALWAYS_TRUE, false, true, true, ALWAYS_TRUE, ALWAYS_TRUE, ALWAYS_TRUE, true⟩

/-- `EFFECTS_UNKNOWN` (`Compiler/src/effects.jl:199`). -/
def EFFECTS_UNKNOWN : Effects :=
  ⟨ALWAYS_FALSE, ALWAYS_FALSE, ALWAYS_FALSE, false, false, false, ALWAYS_FALSE, ALWAYS_FALSE, ALWAYS_TRUE, false⟩

/-- `EFFECTS_MINIMAL` (`Compiler/src/effects.jl:200`). -/
def EFFECTS_MINIMAL : Effects :=
  ⟨ALWAYS_FALSE, ALWAYS_FALSE, ALWAYS_FALSE, false, false, false, ALWAYS_FALSE, ALWAYS_FALSE, ALWAYS_FALSE, false⟩

/-- The keyword update constructor (`Compiler/src/effects.jl:202-224`): `src` defaults
each field, overridden per name. Modeled as a function on named optional overrides to
keep call sites explicit. -/
def Effects.update (src : Effects) (consistent : Option UInt8 := none)
    (effect_free : Option UInt8 := none) (reset_safe : Option UInt8 := none)
    (nothrow : Option Bool := none) (terminates : Option Bool := none)
    (notaskstate : Option Bool := none) (inaccessiblememonly : Option UInt8 := none)
    (noub : Option UInt8 := none) (nonoverlayed : Option UInt8 := none)
    (nortcall : Option Bool := none) : Effects :=
  ⟨ consistent.getD src.consistent
  , effect_free.getD src.effect_free
  , reset_safe.getD src.reset_safe
  , nothrow.getD src.nothrow
  , terminates.getD src.terminates
  , notaskstate.getD src.notaskstate
  , inaccessiblememonly.getD src.inaccessiblememonly
  , noub.getD src.noub
  , nonoverlayed.getD src.nonoverlayed
  , nortcall.getD src.nortcall ⟩

/-- `merge_effectbits` on `UInt8` fields (`Compiler/src/effects.jl:318-323`). -/
def mergeEffectbitsU8 (old new : UInt8) : UInt8 :=
  if old == ALWAYS_FALSE || new == ALWAYS_FALSE then ALWAYS_FALSE else old ||| new

/-- `merge_effectbits` on `Bool` fields (`Compiler/src/effects.jl:324`). -/
def mergeEffectbitsBool (old new : Bool) : Bool := old && new

/-- `merge_effects` (`Compiler/src/effects.jl:304-316`). -/
def mergeEffects (old new : Effects) : Effects :=
  ⟨ mergeEffectbitsU8 old.consistent new.consistent
  , mergeEffectbitsU8 old.effect_free new.effect_free
  , mergeEffectbitsU8 old.reset_safe new.reset_safe
  , mergeEffectbitsBool old.nothrow new.nothrow
  , mergeEffectbitsBool old.terminates new.terminates
  , mergeEffectbitsBool old.notaskstate new.notaskstate
  , mergeEffectbitsU8 old.inaccessiblememonly new.inaccessiblememonly
  , mergeEffectbitsU8 old.noub new.noub
  , mergeEffectbitsU8 old.nonoverlayed new.nonoverlayed
  , mergeEffectbitsBool old.nortcall new.nortcall ⟩

/-- `is_consistent` (`Compiler/src/effects.jl:326`). -/
def isConsistent (effects : Effects) : Bool := effects.consistent == ALWAYS_TRUE
/-- `is_effect_free` (`Compiler/src/effects.jl:327`). -/
def isEffectFree (effects : Effects) : Bool := effects.effect_free == ALWAYS_TRUE
/-- `is_reset_safe` (`Compiler/src/effects.jl:328`). -/
def isResetSafe (effects : Effects) : Bool := effects.reset_safe == ALWAYS_TRUE
/-- `is_nothrow` (`Compiler/src/effects.jl:329`). -/
def isNothrow (effects : Effects) : Bool := effects.nothrow
/-- `is_terminates` (`Compiler/src/effects.jl:330`). -/
def isTerminates (effects : Effects) : Bool := effects.terminates
/-- `is_notaskstate` (`Compiler/src/effects.jl:331`). -/
def isNotaskstate (effects : Effects) : Bool := effects.notaskstate
/-- `is_inaccessiblememonly` (`Compiler/src/effects.jl:332`). -/
def isInaccessiblememonly (effects : Effects) : Bool := effects.inaccessiblememonly == ALWAYS_TRUE
/-- `is_noub` (`Compiler/src/effects.jl:333`). -/
def isNoub (effects : Effects) : Bool := effects.noub == ALWAYS_TRUE
/-- `is_noub_if_noinbounds` (`Compiler/src/effects.jl:334`). -/
def isNoubIfNoinbounds (effects : Effects) : Bool := effects.noub == NOUB_IF_NOINBOUNDS
/-- `is_nonoverlayed` (`Compiler/src/effects.jl:335`). -/
def isNonoverlayed (effects : Effects) : Bool := effects.nonoverlayed == ALWAYS_TRUE
/-- `is_nortcall` (`Compiler/src/effects.jl:336`). -/
def isNortcall (effects : Effects) : Bool := effects.nortcall

/-- `is_foldable` (`Compiler/src/effects.jl:339-344`). -/
def isFoldable (effects : Effects) (checkRtcall : Bool := false) : Bool :=
  isConsistent effects &&
  (isNoub effects || isNoubIfNoinbounds effects) &&
  isEffectFree effects &&
  isTerminates effects &&
  (!checkRtcall || isNortcall effects)

/-- `is_foldable_nothrow` (`Compiler/src/effects.jl:346-348`). -/
def isFoldableNothrow (effects : Effects) (checkRtcall : Bool := false) : Bool :=
  isFoldable effects checkRtcall && isNothrow effects

/-- `is_removable_if_unused` (`Compiler/src/effects.jl:351-354`). -/
def isRemovableIfUnused (effects : Effects) : Bool :=
  isEffectFree effects && isTerminates effects && isNothrow effects

/-- `is_finalizer_inlineable` (`Compiler/src/effects.jl:356-358`). -/
def isFinalizerInlineable (effects : Effects) : Bool :=
  isNothrow effects && isNotaskstate effects

/-- `is_consistent_if_notreturned` (`Compiler/src/effects.jl:360`). -/
def isConsistentIfNotreturned (effects : Effects) : Bool :=
  (effects.consistent &&& CONSISTENT_IF_NOTRETURNED) != 0

/-- `is_consistent_if_inaccessiblememonly` (`Compiler/src/effects.jl:361`). -/
def isConsistentIfInaccessiblememonly (effects : Effects) : Bool :=
  (effects.consistent &&& CONSISTENT_IF_INACCESSIBLEMEMONLY) != 0

/-- `is_effect_free_if_inaccessiblememonly` (`Compiler/src/effects.jl:363`). -/
def isEffectFreeIfInaccessiblememonly (effects : Effects) : Bool :=
  (effects.effect_free &&& EFFECT_FREE_IF_INACCESSIBLEMEMONLY) != 0

/-- `is_reset_safe_if_inaccessiblememonly` (`Compiler/src/effects.jl:365`). -/
def isResetSafeIfInaccessiblememonly (effects : Effects) : Bool :=
  (effects.reset_safe &&& RESET_SAFE_IF_INACCESSIBLEMEMONLY) != 0

/-- `is_inaccessiblemem_or_argmemonly` (`Compiler/src/effects.jl:367`). -/
def isInaccessiblememOrArgmemonly (effects : Effects) : Bool :=
  effects.inaccessiblememonly == INACCESSIBLEMEM_OR_ARGMEMONLY

/-- `is_consistent_overlay` (`Compiler/src/effects.jl:369`). -/
def isConsistentOverlay (effects : Effects) : Bool :=
  effects.nonoverlayed == CONSISTENT_OVERLAY

/-- `is_better_effects` (`Compiler/src/effects.jl:226-302`): `new` is strictly more
informative than `old` (each effect bit of `new` implies the corresponding bit of
`old`, and at least one is strictly better). -/
def isBetterEffects (new old : Effects) : Bool :=
  Id.run do
    let mut anyImproved := false
    -- :consistent
    if new.consistent == ALWAYS_TRUE then
      anyImproved := anyImproved || old.consistent != ALWAYS_TRUE
    else if (new.consistent &&& CONSISTENT_IF_NOTRETURNED) != 0 then
      if old.consistent == ALWAYS_TRUE then return false
      anyImproved := anyImproved || (old.consistent &&& CONSISTENT_IF_NOTRETURNED) == 0
    else if (new.consistent &&& CONSISTENT_IF_INACCESSIBLEMEMONLY) != 0 then
      if old.consistent == ALWAYS_TRUE then return false
      anyImproved := anyImproved || (old.consistent &&& CONSISTENT_IF_INACCESSIBLEMEMONLY) == 0
    else
      return false
    -- :effect_free
    if new.effect_free == ALWAYS_TRUE then
      anyImproved := anyImproved || old.effect_free != ALWAYS_TRUE
    else if new.effect_free == EFFECT_FREE_IF_INACCESSIBLEMEMONLY then
      if old.effect_free == ALWAYS_TRUE then return false
      anyImproved := anyImproved || old.effect_free != EFFECT_FREE_IF_INACCESSIBLEMEMONLY
    else if new.effect_free != old.effect_free then
      return false
    -- :reset_safe
    if new.reset_safe == ALWAYS_TRUE then
      anyImproved := anyImproved || old.reset_safe != ALWAYS_TRUE
    else if new.reset_safe == RESET_SAFE_IF_INACCESSIBLEMEMONLY then
      if old.reset_safe == ALWAYS_TRUE then return false
      anyImproved := anyImproved || old.reset_safe != RESET_SAFE_IF_INACCESSIBLEMEMONLY
    else if new.reset_safe != old.reset_safe then
      return false
    -- :nothrow
    if new.nothrow then
      anyImproved := anyImproved || !old.nothrow
    else if new.nothrow != old.nothrow then
      return false
    -- :terminates
    if new.terminates then
      anyImproved := anyImproved || !old.terminates
    else if new.terminates != old.terminates then
      return false
    -- :notaskstate
    if new.notaskstate then
      anyImproved := anyImproved || !old.notaskstate
    else if new.notaskstate != old.notaskstate then
      return false
    -- :inaccessiblememonly
    if new.inaccessiblememonly == ALWAYS_TRUE then
      anyImproved := anyImproved || old.inaccessiblememonly != ALWAYS_TRUE
    else if new.inaccessiblememonly == INACCESSIBLEMEM_OR_ARGMEMONLY then
      if old.inaccessiblememonly == ALWAYS_TRUE then return false
      anyImproved := anyImproved || old.inaccessiblememonly != INACCESSIBLEMEM_OR_ARGMEMONLY
    else if new.inaccessiblememonly != old.inaccessiblememonly then
      return false
    -- :noub
    if new.noub == ALWAYS_TRUE then
      anyImproved := anyImproved || old.noub != ALWAYS_TRUE
    else if new.noub == NOUB_IF_NOINBOUNDS then
      if old.noub == ALWAYS_TRUE then return false
      anyImproved := anyImproved || old.noub != NOUB_IF_NOINBOUNDS
    else if new.noub != old.noub then
      return false
    -- :nonoverlayed
    if new.nonoverlayed == ALWAYS_TRUE then
      anyImproved := anyImproved || old.nonoverlayed != ALWAYS_TRUE
    else if new.nonoverlayed == CONSISTENT_OVERLAY then
      if old.nonoverlayed == ALWAYS_TRUE then return false
      anyImproved := anyImproved || old.nonoverlayed != CONSISTENT_OVERLAY
    else if new.nonoverlayed != old.nonoverlayed then
      return false
    -- :nortcall
    if new.nortcall then
      anyImproved := anyImproved || !old.nortcall
    else if new.nortcall != old.nortcall then
      return false
    return anyImproved

/-- `encode_effects` (`Compiler/src/effects.jl:372-383`). -/
def encodeEffects (e : Effects) : UInt32 :=
  let b : Bool → UInt32 := fun x => if x then 1 else 0
  (e.consistent.toUInt32 <<< 0) |||
  (e.effect_free.toUInt32 <<< 3) |||
  (b e.nothrow <<< 5) |||
  (b e.terminates <<< 6) |||
  (b e.notaskstate <<< 7) |||
  (e.inaccessiblememonly.toUInt32 <<< 8) |||
  (e.noub.toUInt32 <<< 10) |||
  (e.nonoverlayed.toUInt32 <<< 12) |||
  (b e.nortcall <<< 14) |||
  (e.reset_safe.toUInt32 <<< 15)

/-- `decode_effects` (`Compiler/src/effects.jl:385-397`). -/
def decodeEffects (e : UInt32) : Effects :=
  ⟨ ((e >>> 0) &&& 0x07).toUInt8
  , ((e >>> 3) &&& 0x03).toUInt8
  , ((e >>> 15) &&& 0x03).toUInt8
  , ((e >>> 5) &&& 0x01) != 0
  , ((e >>> 6) &&& 0x01) != 0
  , ((e >>> 7) &&& 0x01) != 0
  , ((e >>> 8) &&& 0x03).toUInt8
  , ((e >>> 10) &&& 0x03).toUInt8
  , ((e >>> 12) &&& 0x03).toUInt8
  , ((e >>> 14) &&& 0x01) != 0 ⟩

end JuliaLean.CompilerChecks
