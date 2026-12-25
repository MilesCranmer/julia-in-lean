import JuliaLean.Proofs.base.intfuncs.BinaryGcd
import JuliaLean.Proofs.base.intfuncs.CustomPower
import JuliaLean.Proofs.base.intfuncs.DigitNegativeCertificate
import JuliaLean.Proofs.base.intfuncs.DigitCounting
import JuliaLean.Proofs.base.intfuncs.InvmodDispatch
import JuliaLean.Proofs.base.intfuncs.NativePower
import JuliaLean.Proofs.base.intfuncs.PowermodLoopCertificate
import JuliaLean.Proofs.base.intfuncs.PowermodOutcomeCertificate
import JuliaLean.Proofs.base.intfuncs.StringDispatch
import JuliaLean.Proofs.base.intfuncs.SquareRootTier
import JuliaLean.Proofs.base.intfuncs.RadixFormatting
import JuliaLean.Proofs.base.intfuncs.AppendDigits
import JuliaLean.Proofs.base.intfuncs.DecimalFormatting

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

open JuliaLean JuliaLean.base.intfuncs JuliaLean.base.intfuncs.Models2Group16
open JuliaLean.Reasonable

private def appendixReasonableDigit {C : Type} : DigitValue C → Prop
  | .native _ value => ReasonableJInt value
  | .boolean _ => True
  | .customUnsigned _ => True
  | .other _ => True

private def appendixReasonableDecimalTable (table : DecimalTable) : Prop :=
  ReasonableInt (table.handle : Int) ∧
  ReasonableInt ((table.memory.contents table.handle).length : Int) ∧
  ReasonableInt (table.memory.arrays.length : Int) ∧
  ReasonableInt (table.memory.memories.length : Int) ∧
  (∀ value, some value ∈ table.memory.contents table.handle → ReasonableJInt value) ∧
  (∀ (index : Nat) (header : JuliaLean.base.array.MutableVector),
    table.memory.arrays[index]? = some header →
    ReasonableJInt header.size ∧ ReasonableInt (header.reference.1 : Int) ∧
      ReasonableJInt header.reference.2) ∧
  (∀ (index : Nat) (slots : List (Option (JInt .u64))), table.memory.memories[index]? = some slots →
    ReasonableInt (slots.length : Int) ∧
    ∀ value, some value ∈ slots → ReasonableJInt value)

private def appendixReasonablePairs (table : FormattingPairs) : Prop :=
  ReasonableInt (table.cells.length : Int) ∧
  ReasonableInt (table.offset : Int) ∧ ReasonableJInt table.length ∧
  (∀ value ∈ table.cells, ReasonableJInt value)

private def appendixReasonableHeader (header : DecTableHeader) : Prop :=
  ReasonableJInt header.memoryAddress.address ∧
  ReasonableInt (header.memoryLength : Int) ∧
  ReasonableInt (header.offset : Int) ∧ ReasonableJInt header.length

def InvmodOpenDispatchProvenanceReasonable : Prop :=
  ∀ (W V Ty P State Other : Type) (ops : InvmodOps W V Ty P State Other)
      (n m : V) (world : W),
    match invmodInteger (observeInvmodOps ops) n m (world, []) with
    | none => True
    | some (.ok (value, (final, trace))) =>
        (∀ before event after, trace = before ++ event :: after → InvmodEventCausal n m before event) ∧
        InvmodCallAccounting trace ∧ InvmodWorldAccounting world final trace ∧ InvmodTerminal m trace (.ok value)
    | some (.error (error, (final, trace))) =>
        (∀ before event after, trace = before ++ event :: after → InvmodEventCausal n m before event) ∧
        InvmodCallAccounting trace ∧ InvmodWorldAccounting world final trace ∧ InvmodTerminal m trace (.error error)

def PowerNativeRingSpecificationReasonable : Prop :=
  ∀ (W : Type) (world : W) (t e : IntTy) (x : JInt t) (p : JInt e),
    ReasonableJInt x → ReasonableJInt p →
    let modulus : Int := 2 ^ t.bits
    let observed := JuliaLean.base.intfuncs.Models2Group16.powerBySquaring
      (powerBitsOps (World := W) t e) x p .baseStar world
    if 0 ≤ p.val then
      ∃ result, observed = some (.ok (result, world)) ∧
        (result.val - x.val ^ p.val.toNat) % modulus = 0
    else if (x.val - 1) % modulus = 0 ∨ (x.val + 1) % modulus = 0 then
      ∃ result, observed = some (.ok (result, world)) ∧
        (result.val * x.val ^ p.val.natAbs - 1) % modulus = 0
    else
      ∃ message, observed = some (.error (.jl (.domainError message), world))

def PowerCustomNativeAccountingReasonable : Prop :=
  ∀ (W : Type) (world : W) (t e : IntTy) (x : JInt t) (p : JInt e)
      (custom : JInt t → JInt t → JuliaLean.base.io.M W (JInt t)),
    ReasonableJInt x → ReasonableJInt p →
    let observedCustom : JInt t → JInt t →
        JuliaLean.base.io.M (W × List (PowerCustomEvent W t)) (JInt t) :=
      fun left right => observeArrayCall (PowerCustomEvent.mk left right)
        (custom left right)
    let budget := powerCustomCallBudget p.val.toNat
    let observed := JuliaLean.base.intfuncs.Models2Group16.powerBySquaring
      (powerBitsOps (World := W × List (PowerCustomEvent W t)) t e)
      x p (.custom observedCustom) (world, [])
    match observed with
    | none => ∃ left right current, custom left right current = none
    | some (.ok (result, (final, trace))) =>
        PowerCustomCausality x world final trace ∧
        trace.length = budget ∧ powerCustomErrors trace = [] ∧
        (trace ≠ [] → ∃ last, trace.getLast? = some last ∧
          last.observation.outcome = .ok result) ∧
        (trace = [] → result = x ∨ result.val = 1)
    | some (.error (error, (final, trace))) =>
        PowerCustomCausality x world final trace ∧ trace.length ≤ budget ∧
        ((trace = [] ∧ p.val < 0 ∧
          ∃ message, error = .jl (.domainError message)) ∨
         (powerCustomErrors trace = [error] ∧
          ∃ last, trace.getLast? = some last ∧
            last.observation.outcome = .error error))

def PowermodOpenLoopAccountingReasonable : Prop :=
  ∀ (W V Ty Other : Type) (ops : PowermodOps W V Ty Other) (x p m : V) (world : W),
    match powermodGeneric (observePowermodOps ops) x p m (world, []) with
    | none => True
    | some (.ok (_, (_, events))) =>
        ∃ batches : List (PowermodLoopBatch V),
          events = batches.flatMap (powermodBatchEvents (Other := Other))
    | some (.error (error, (_, events))) =>
        ∃ (batches : List (PowermodLoopBatch V)) (tail : List (PowermodLoopEvent V Other)),
          events = batches.flatMap (powermodBatchEvents (Other := Other)) ++ tail ∧
          PowermodLoopFailureTail error tail

def PowermodWholeOutcomeProvenanceReasonable : Prop :=
  ∀ (W V Ty Other : Type) (ops : PowermodOps W V Ty Other) (x p m : V) (world : W),
    match powermodGeneric (observePowermodOutcomeOps ops) x p m (world, []) with
    | none => True
    | some (.ok (value, (final, trace))) =>
        PowermodOutcomeWorlds world final trace ∧ powermodOutcomeErrors trace = [] ∧
        ∃ producer, (powermodOutcomeValues trace).getLast? = some (producer, value) ∧
          producer ∈ ["mod", "zero", "recursiveOther", "convert", "add"]
    | some (.error (error, (final, trace))) =>
        PowermodOutcomeWorlds world final trace ∧
        ((powermodOutcomeErrors trace = [error] ∧
          ∃ last, trace.getLast? = some last ∧ last.outcome = .error error) ∨
         (powermodOutcomeErrors trace = [] ∧
          (error = .foreignError "TypeError" "" ∨
           error = .jl (.methodError "powermod") ∨
           error = .jl (.methodError "_powermod_mi_legal"))))

def DigitNegativeOpenInvariantReasonable : Prop :=
  ∀ (W C : Type) (ops : DigitNegativeOps W C) (x b : DigitValue C) (world : W) (table : DecimalTable),
    appendixReasonableDigit x → appendixReasonableDigit b →
    appendixReasonableDecimalTable table →
    DigitDecimalExecution (digitsNegative (observeDigitNegativeOps (P := Unit) (S := Unit) ops) x b) world table
      (fun trace => 1 ≤ (digitCalls .notEqual trace).length ∧
        (∀ call, call ∈ [DigitCall.negBase, .floorDiv, .signed, .neg] → (digitCalls call trace).length ≤ 1) ∧
        (∀ before event after, trace = before ++ event :: after → DigitNegativeCausal x b before event))
      (DigitNegativeTerminal x)

def DigitPositiveOpenInvariantReasonable : Prop :=
  ∀ (W C P S : Type) (ops : DigitPositiveOps W C P S) (x b : DigitValue C) (world : W) (table : DecimalTable),
    appendixReasonableDigit x → appendixReasonableDigit b →
    appendixReasonableDecimalTable table →
    DigitDecimalExecution (digitsPositive (observeDigitPositiveOps ops) x b) world table
      (fun trace => DigitPositiveBudget trace ∧
        ∀ before event after, trace = before ++ event :: after → DigitPositiveCausal x b before event)
      DigitPositiveTerminal

def DigitDispatchAndDecimalInvariantReasonable : Prop :=
  ∀ (W C P S : Type) (ops : DigitDispatchOps W C P S) (decimal : Bool)
      (x originalBase : DigitValue C) (world : W) (table : DecimalTable),
    appendixReasonableDigit x → appendixReasonableDigit originalBase →
    appendixReasonableDecimalTable table →
    let base := if decimal then DigitValue.native .i64 (JuliaLean.base.int.lit .i64 10) else originalBase
    let observed := observeDigitDispatchOps ops
    DigitDecimalExecution (if decimal then digitsDecimal observed x else digitsZero observed x originalBase) world table
      (fun trace =>
        (digitCalls .lessBase trace).length = (if decimal then 0 else 1) ∧
        (digitCalls .greaterBase trace).length ≤ 1 ∧
        (digitCalls .negativeOverride trace).length + (digitCalls .positiveOverride trace).length ≤ 1 ∧
        (∀ before event after, trace = before ++ event :: after → DigitDispatchCausal decimal x base before event))
      (DigitDispatchTerminal x)

def FormattingOpenAccountingReasonable : Prop :=
  ∀ (W V : Type) (ops : FormattingOps W V) (fn : FormattingFunction)
      (x : V) (pad : JInt64) (neg : Bool) (world : FormattingWorld W),
    ReasonableJInt pad →
    let observed := match fn with
      | .binary => binUnsigned (observeFormattingOps ops) x pad neg ((world.1, []), world.2)
      | .octal => octUnsigned (observeFormattingOps ops) x pad neg ((world.1, []), world.2)
    match observed with
    | none => True
    | some (.ok (value, ((_, trace), _))) =>
        FormattingTraceInvariant fn x pad neg trace ∧ FormattingTerminal ops trace (.ok value)
    | some (.error (error, ((_, trace), _))) =>
        FormattingTraceInvariant fn x pad neg trace ∧ FormattingTerminal ops trace (.error error)

def AppendCDigitsPositionAndTableProvenanceReasonable : Prop :=
  ∀ (W V Iter State Buf Other : Type) (ops : FormattingAppendOps W V Iter State Buf Other)
      (length : JInt64) (digits : V) (buf : Buf) (pos : JInt64) (world : FormattingAppendWorld W),
    ReasonableJInt length → ReasonableJInt pos → appendixReasonablePairs world.2 →
    match appendCDigits (observeFormattingAppend ops) length digits buf pos ((world.1, []), world.2) with
    | none => True
    | some result =>
      let trace := match result with | .ok (_, ((_, t), _)) => t | .error (_, ((_, t), _)) => t
      let stores := formattingAppendStores trace
      FormattingAppendStoreBounds length buf pos stores ∧
      stores.map FormattingStoreEvent.position = (formattingPairPositions length pos).take stores.length ∧
      (∀ k first, k < length.val.toNat / 2 → stores[2*k]? = some first →
        ∃ cell ∈ first.tableBefore.cells,
          first.value = .inl (JuliaLean.base.int.remT .u8 cell) ∧
          ∀ second, stores[2*k+1]? = some second →
            second.value = .inl (JuliaLean.base.int.lit .u8 (cell.val / 256))) ∧
      (match result with
       | .ok (returned, _) => stores.length = length.val.toNat ∧
           (returned.val - pos.val - length.val) % (2 ^ 64 : Int) = 0 ∧
           ∀ event ∈ stores, event.result = .ok ()
       | .error (error, _) => ∀ event ∈ stores,
           event.result = .error error ∨ event.result = .ok ())

def AppendNineDigitsBranchAccountingReasonable : Prop :=
  ∀ (W V Iter State Buf Other : Type) (ops : FormattingAppendOps W V Iter State Buf Other)
      (digits : V) (buf : Buf) (pos : JInt64) (world : FormattingAppendWorld W),
    ReasonableJInt pos → appendixReasonablePairs world.2 →
    match appendNineDigits (observeFormattingAppend ops) digits buf pos ((world.1, []), world.2) with
    | none => True
    | some result =>
      let trace := match result with | .ok (_, ((_, t), _)) => t | .error (_, ((_, t), _)) => t
      let stores := formattingAppendStores trace
      FormattingAppendStoreBounds (JuliaLean.base.int.lit .i64 9) buf pos stores ∧
      (FormattingAppendEvent.zero digits (.ok true) ∈ trace →
        stores.map FormattingStoreEvent.position =
          ((List.range 9).map (fun (k : Nat) => JInt.wrap .i64 (pos.val + (k : Int)))).take stores.length ∧
        (∀ event ∈ stores, event.value = .inl (JuliaLean.base.int.lit .u8 0x30)) ∧
        (match result with
         | .ok (returned, _) => ∃ native, returned = .inl native ∧ stores.length = 9 ∧
             (native.val - pos.val - 9) % (2 ^ 64 : Int) = 0
         | .error _ => True)) ∧
      (match result with
       | .ok (returned, _) =>
           (stores.length = 9 ∧ ∃ native, returned = .inl native ∧
             (native.val - pos.val - 9) % (2 ^ 64 : Int) = 0) ∨
           (stores = [] ∧ trace.getLast? = some (.customC (JuliaLean.base.int.lit .i64 9)
             digits buf pos (.ok returned)))
       | .error (error, _) => ∀ event ∈ stores,
           event.result = .error error ∨ event.result = .ok ())

def AppendCDigitsFastSpanAccountingReasonable : Prop :=
  ∀ (W V Iter State Buf Other : Type) (ops : FormattingAppendOps W V Iter State Buf Other)
      (length : JInt64) (digits : V) (buf : Buf) (pos : JInt64) (world : FormattingAppendWorld W),
    ReasonableJInt length → ReasonableJInt pos → appendixReasonablePairs world.2 →
    match appendCDigitsFast (observeFormattingAppend ops) length digits buf pos ((world.1, []), world.2) with
    | none => True
    | some result =>
      let trace := match result with | .ok (_, ((_, t), _)) => t | .error (_, ((_, t), _)) => t
      let stores := formattingAppendStores trace
      FormattingAppendStoreBounds length buf pos stores ∧
      (match result with
       | .ok (returned, _) =>
           (returned.val - pos.val - length.val) % (2 ^ 64 : Int) = 0 ∧
           ∀ event ∈ stores, event.result = .ok ()
       | .error (error, _) => ∀ event ∈ stores,
           event.result = .error error ∨ event.result = .ok ())

def HexFormattingOpenAccountingReasonable : Prop :=
  ∀ (W V : Type) (ops : FormattingOps W V) (x : V) (pad : JInt64) (neg : Bool)
      (world : FormattingWorld W),
    ReasonableJInt pad →
    match hexUnsigned (observeFormattingOps ops) x pad neg ((world.1, []), world.2) with
    | none => True
    | some result =>
      let trace := match result with | .ok (_, ((_, t), _)) => t | .error (_, ((_, t), _)) => t
      let low := formattingLowInputs trace
      let shifts := formattingInputs .shift trace
      formattingInputs .top trace = [x] ∧
      low = (x :: formattingOutputs .shift trace).take low.length ∧
      shifts = low.take shifts.length ∧ shifts.length ≤ low.length ∧ low.length ≤ shifts.length + 1 ∧
      (trace.filterMap (fun event => match event with | .gt _ _ _ => some () | _ => none)).length ≤ 1 ∧
      (∀ value flag outcome, FormattingEvent.gt value flag outcome ∈ trace → flag = neg) ∧
      (∀ value n outcome, FormattingEvent.ge value n outcome ∈ trace → n.val = 2) ∧
      (∀ value n outcome, FormattingEvent.value .shift value (some (.byte n)) outcome ∈ trace → n.val = 8) ∧
      (∀ value n outcome, FormattingEvent.value .addNative value (some (.native n)) outcome ∈ trace → n.val = 3) ∧
      (∀ value n outcome, FormattingEvent.value .divNative value (some (.native n)) outcome ∈ trace → n.val = 4) ∧
      (∀ value n outcome, FormattingEvent.value .maxPad value (some (.native n)) outcome ∈ trace → n = pad) ∧
      (match result with
       | .ok (value, _) => formattingStringOutputs trace = [value] ∧ trace.filterMap formattingError = []
       | .error (error, _) => FormattingTerminal ops trace (.error error))

def DecOpenDispatchAccountingReasonable : Prop :=
  ∀ (W V Iter State : Type) (ops : DecOps W V Iter State)
      (x : V) (pad : JInt64) (neg : Bool) (world : DecWorld W),
    ReasonableJInt pad → appendixReasonableHeader world.1.2 →
    match decUnsigned (observeDecOps ops) x pad neg (((world.1.1, []), world.1.2), world.2) with
    | none => True
    | some (.ok (value, (((_, trace), _), _))) =>
        DecTraceInvariant x pad neg trace ∧ DecTerminal trace (.ok value)
    | some (.error (error, (((_, trace), _), _))) =>
        DecTraceInvariant x pad neg trace ∧ DecTerminal trace (.error error)

def StringIntegerDispatchProvenanceReasonable : Prop :=
  ∀ (W V S : Type) (ops : StringIntegerOps W V S) (n base pad : V) (world : W),
    WrapperExecution (stringInteger (observeStringIntegerOps ops) n base pad) world
      (fun trace => 1 ≤ trace.length ∧ trace.length ≤ 14 ∧
        (wrapperCalls .maxPad trace).length = 1 ∧ (wrapperCalls .equalBase trace).length ≤ 4 ∧
        (∀ call, call ≠ .equalBase → (wrapperCalls call trace).length ≤ 1) ∧
        (wrapperCalls .format trace).length + (wrapperCalls .general trace).length ≤ 1 ∧
        (∀ before event after, trace = before ++ event :: after → StringIntegerCausal n base pad before event))
      StringIntegerTerminal

theorem InvmodOpenDispatchProvenanceReasonable_weaken :
    InvmodOpenDispatchProvenance → InvmodOpenDispatchProvenanceReasonable := by
  intro h
  apply h

theorem InvmodOpenDispatchProvenanceReasonable_proven : InvmodOpenDispatchProvenanceReasonable :=
  InvmodOpenDispatchProvenanceReasonable_weaken invmodOpenDispatchProvenance_proven

theorem PowerNativeRingSpecificationReasonable_weaken :
    PowerNativeRingSpecification → PowerNativeRingSpecificationReasonable := by
  intro h W world t e x p hx hp
  apply h W world t e x p

theorem PowerNativeRingSpecificationReasonable_proven : PowerNativeRingSpecificationReasonable :=
  PowerNativeRingSpecificationReasonable_weaken PowerNativeRingSpecification_proven

theorem PowerCustomNativeAccountingReasonable_weaken :
    PowerCustomNativeAccounting → PowerCustomNativeAccountingReasonable := by
  intro h W world t e x p custom hx hp
  apply h W world t e x p custom

theorem PowerCustomNativeAccountingReasonable_proven : PowerCustomNativeAccountingReasonable :=
  PowerCustomNativeAccountingReasonable_weaken powerCustomNativeAccounting_proven

theorem PowermodOpenLoopAccountingReasonable_weaken :
    PowermodOpenLoopAccounting → PowermodOpenLoopAccountingReasonable := by
  intro h
  apply h

theorem PowermodOpenLoopAccountingReasonable_proven : PowermodOpenLoopAccountingReasonable :=
  PowermodOpenLoopAccountingReasonable_weaken PowermodOpenLoopAccounting_proven

theorem PowermodWholeOutcomeProvenanceReasonable_weaken :
    PowermodWholeOutcomeProvenance → PowermodWholeOutcomeProvenanceReasonable := by
  intro h
  apply h

theorem PowermodWholeOutcomeProvenanceReasonable_proven : PowermodWholeOutcomeProvenanceReasonable :=
  PowermodWholeOutcomeProvenanceReasonable_weaken PowermodWholeOutcomeProvenance_proven

theorem DigitNegativeOpenInvariantReasonable_weaken :
    DigitNegativeOpenInvariant → DigitNegativeOpenInvariantReasonable := by
  intro h W C ops x b world table hx hb ht
  apply h W C ops x b world table

theorem DigitNegativeOpenInvariantReasonable_proven : DigitNegativeOpenInvariantReasonable :=
  DigitNegativeOpenInvariantReasonable_weaken DigitNegativeOpenInvariant_proven

theorem DigitPositiveOpenInvariantReasonable_weaken :
    DigitPositiveOpenInvariant → DigitPositiveOpenInvariantReasonable := by
  intro h W C P S ops x b world table hx hb ht
  apply h W C P S ops x b world table

theorem DigitPositiveOpenInvariantReasonable_proven : DigitPositiveOpenInvariantReasonable :=
  DigitPositiveOpenInvariantReasonable_weaken digitPositiveOpenInvariant_proven

theorem DigitDispatchAndDecimalInvariantReasonable_weaken :
    DigitDispatchAndDecimalInvariant → DigitDispatchAndDecimalInvariantReasonable := by
  intro h W C P S ops decimal x originalBase world table hx hb ht
  apply h W C P S ops decimal x originalBase world table

theorem DigitDispatchAndDecimalInvariantReasonable_proven : DigitDispatchAndDecimalInvariantReasonable :=
  DigitDispatchAndDecimalInvariantReasonable_weaken digitDispatchAndDecimalInvariant_proven

theorem FormattingOpenAccountingReasonable_weaken :
    FormattingOpenAccounting → FormattingOpenAccountingReasonable := by
  intro h W V ops fn x pad neg world hp
  apply h W V ops fn x pad neg world
theorem FormattingOpenAccountingReasonable_proven : FormattingOpenAccountingReasonable :=
  FormattingOpenAccountingReasonable_weaken formattingOpenAccounting_proven


theorem AppendCDigitsPositionAndTableProvenanceReasonable_weaken :
    AppendCDigitsPositionAndTableProvenance → AppendCDigitsPositionAndTableProvenanceReasonable := by
  intro h W V Iter State Buf Other ops length digits buf pos world hl hp ht
  apply h W V Iter State Buf Other ops length digits buf pos world

theorem AppendCDigitsPositionAndTableProvenanceReasonable_proven :
    AppendCDigitsPositionAndTableProvenanceReasonable :=
  AppendCDigitsPositionAndTableProvenanceReasonable_weaken appendCDigitsPositionAndTableProvenance_proven

theorem AppendNineDigitsBranchAccountingReasonable_weaken :
    AppendNineDigitsBranchAccounting → AppendNineDigitsBranchAccountingReasonable := by
  intro h W V Iter State Buf Other ops digits buf pos world hp ht
  apply h W V Iter State Buf Other ops digits buf pos world

theorem AppendNineDigitsBranchAccountingReasonable_proven : AppendNineDigitsBranchAccountingReasonable :=
  AppendNineDigitsBranchAccountingReasonable_weaken appendNineDigitsBranchAccounting_proven

theorem AppendCDigitsFastSpanAccountingReasonable_weaken :
    AppendCDigitsFastSpanAccounting → AppendCDigitsFastSpanAccountingReasonable := by
  intro h W V Iter State Buf Other ops length digits buf pos world hl hp ht
  apply h W V Iter State Buf Other ops length digits buf pos world

theorem AppendCDigitsFastSpanAccountingReasonable_proven : AppendCDigitsFastSpanAccountingReasonable :=
  AppendCDigitsFastSpanAccountingReasonable_weaken appendCDigitsFastSpanAccounting_proven

theorem HexFormattingOpenAccountingReasonable_weaken :
    HexFormattingOpenAccounting → HexFormattingOpenAccountingReasonable := by
  intro h W V ops x pad neg world hp
  apply h W V ops x pad neg world

theorem HexFormattingOpenAccountingReasonable_proven : HexFormattingOpenAccountingReasonable :=
  HexFormattingOpenAccountingReasonable_weaken hexFormattingOpenAccounting_proven

theorem DecOpenDispatchAccountingReasonable_weaken :
    DecOpenDispatchAccounting → DecOpenDispatchAccountingReasonable := by
  intro h W V Iter State ops x pad neg world hp ht
  apply h W V Iter State ops x pad neg world

theorem DecOpenDispatchAccountingReasonable_proven : DecOpenDispatchAccountingReasonable :=
  DecOpenDispatchAccountingReasonable_weaken decOpenDispatchAccounting_proven

theorem StringIntegerDispatchProvenanceReasonable_weaken :
    StringIntegerDispatchProvenance → StringIntegerDispatchProvenanceReasonable := by
  intro h
  apply h

theorem StringIntegerDispatchProvenanceReasonable_proven : StringIntegerDispatchProvenanceReasonable :=
  StringIntegerDispatchProvenanceReasonable_weaken StringIntegerDispatchProvenance_proven

end JuliaLean.Proofs.base.intfuncs.Models2Group16

namespace JuliaLean.Proofs.base.intfuncs

open JuliaLean.Registry

def entriesModels2Group16WithTiers : List Entry :=
  (entriesModels2Group16).map fun entry =>
    match entry.id with
    | "intfuncs-invmod-integer-dispatch-provenance" => { entry with
        rprop := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.InvmodOpenDispatchProvenanceReasonable,
        rweaken := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.InvmodOpenDispatchProvenanceReasonable_weaken,
        rstatus := .proven,
        rthm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.InvmodOpenDispatchProvenanceReasonable_proven,
        status := .proven,
        thm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.invmodOpenDispatchProvenance_proven }
    | "intfuncs-power-native-ring" => { entry with
        rprop := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.PowerNativeRingSpecificationReasonable,
        rweaken := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.PowerNativeRingSpecificationReasonable_weaken,
        rstatus := .proven,
        rthm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.PowerNativeRingSpecificationReasonable_proven,
        status := .proven,
        thm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.PowerNativeRingSpecification_proven }
    | "intfuncs-power-custom-native-accounting" => { entry with
        rprop := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.PowerCustomNativeAccountingReasonable,
        rweaken := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.PowerCustomNativeAccountingReasonable_weaken,
        rstatus := .proven,
        rthm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.PowerCustomNativeAccountingReasonable_proven,
        status := .proven,
        thm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.powerCustomNativeAccounting_proven }
    | "intfuncs-powermod-open-loop-accounting" => { entry with
        rprop := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.PowermodOpenLoopAccountingReasonable,
        rweaken := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.PowermodOpenLoopAccountingReasonable_weaken,
        rstatus := .proven,
        rthm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.PowermodOpenLoopAccountingReasonable_proven,
        status := .proven,
        thm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.PowermodOpenLoopAccounting_proven }
    | "intfuncs-powermod-whole-outcome-provenance" => { entry with
        rprop := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.PowermodWholeOutcomeProvenanceReasonable,
        rweaken := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.PowermodWholeOutcomeProvenanceReasonable_weaken,
        rstatus := .proven,
        rthm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.PowermodWholeOutcomeProvenanceReasonable_proven,
        status := .proven,
        thm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.PowermodWholeOutcomeProvenance_proven }
    | "intfuncs-negative-digits-open-invariant" => { entry with
        rprop := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.DigitNegativeOpenInvariantReasonable,
        rweaken := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.DigitNegativeOpenInvariantReasonable_weaken,
        rstatus := .proven,
        rthm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.DigitNegativeOpenInvariantReasonable_proven,
        status := .proven,
        thm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.DigitNegativeOpenInvariant_proven }
    | "intfuncs-positive-digits-open-invariant" => { entry with
        rprop := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.DigitPositiveOpenInvariantReasonable,
        rweaken := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.DigitPositiveOpenInvariantReasonable_weaken,
        rstatus := .proven,
        rthm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.DigitPositiveOpenInvariantReasonable_proven,
        status := .proven,
        thm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.digitPositiveOpenInvariant_proven }
    | "intfuncs-digit-dispatch-decimal-invariant" => { entry with
        rprop := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.DigitDispatchAndDecimalInvariantReasonable,
        rweaken := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.DigitDispatchAndDecimalInvariantReasonable_weaken,
        rstatus := .proven,
        rthm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.DigitDispatchAndDecimalInvariantReasonable_proven,
        status := .proven,
        thm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.digitDispatchAndDecimalInvariant_proven }
    | "intfuncs-bin-oct-effect-accounting" => { entry with
        rprop := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.FormattingOpenAccountingReasonable,
        rweaken := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.FormattingOpenAccountingReasonable_weaken,
        rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.FormattingOpenAccountingReasonable_proven,
        status := .proven, thm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.formattingOpenAccounting_proven }
    | "intfuncs-append-c-positions-live-table" => { entry with
        rprop := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.AppendCDigitsPositionAndTableProvenanceReasonable,
        rweaken := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.AppendCDigitsPositionAndTableProvenanceReasonable_weaken,
        rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.AppendCDigitsPositionAndTableProvenanceReasonable_proven,
        status := .proven, thm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.appendCDigitsPositionAndTableProvenance_proven }
    | "intfuncs-append-nine-branch-accounting" => { entry with
        rprop := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.AppendNineDigitsBranchAccountingReasonable,
        rweaken := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.AppendNineDigitsBranchAccountingReasonable_weaken,
        rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.AppendNineDigitsBranchAccountingReasonable_proven,
        status := .proven, thm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.appendNineDigitsBranchAccounting_proven }
    | "intfuncs-append-fast-span-accounting" => { entry with
        rprop := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.AppendCDigitsFastSpanAccountingReasonable,
        rweaken := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.AppendCDigitsFastSpanAccountingReasonable_weaken,
        rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.AppendCDigitsFastSpanAccountingReasonable_proven,
        status := .proven, thm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.appendCDigitsFastSpanAccounting_proven }
    | "intfuncs-hex-effect-accounting" => { entry with
        rprop := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.HexFormattingOpenAccountingReasonable,
        rweaken := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.HexFormattingOpenAccountingReasonable_weaken,
        rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.HexFormattingOpenAccountingReasonable_proven,
        status := .proven, thm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.hexFormattingOpenAccounting_proven }
    | "intfuncs-dec-effect-accounting" => { entry with
        rprop := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.DecOpenDispatchAccountingReasonable,
        rweaken := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.DecOpenDispatchAccountingReasonable_weaken,
        rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.DecOpenDispatchAccountingReasonable_proven,
        status := .proven, thm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.decOpenDispatchAccounting_proven }
    | "intfuncs-string-integer-dispatch-provenance" => { entry with
        rprop := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.StringIntegerDispatchProvenanceReasonable,
        rweaken := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.StringIntegerDispatchProvenanceReasonable_weaken,
        rstatus := .proven,
        rthm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.StringIntegerDispatchProvenanceReasonable_proven,
        status := .proven,
        thm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.StringIntegerDispatchProvenance_proven }
    | "intfuncs-isqrt-native-floor" => { entry with
        rprop := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.IsqrtNativeFloorReasonable,
        rweaken := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.IsqrtNativeFloorReasonable_weaken,
        status := .proven,
        thm := some ``JuliaLean.Proofs.Search.roundints.isqrtNativeFloor_proven,
        rstatus := .proven,
        rthm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.IsqrtNativeFloorReasonable_proven }
    | "intfuncs-binary-gcd-internal" => { entry with
        rprop := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.BinaryGcdInternalInvariantReasonable,
        rweaken := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.BinaryGcdInternalInvariantReasonable_weaken,
        rstatus := .proven,
        rthm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.BinaryGcdInternalInvariantReasonable_proven,
        status := .proven,
        thm := some ``JuliaLean.Proofs.base.intfuncs.Models2Group16.BinaryGcdInternalInvariant_proven }
    | _ => entry

end JuliaLean.Proofs.base.intfuncs
