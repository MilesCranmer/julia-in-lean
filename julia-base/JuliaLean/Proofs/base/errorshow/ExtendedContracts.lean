import JuliaLean.base.errorshow
import JuliaLean.Proofs.base.errorshow.LayoutContracts
import JuliaLean.Proofs.base.errorshow.MethodContracts
import JuliaLean.Proofs.base.errorshow.RenderingContracts
import JuliaLean.Proofs.base.errorshow.SelectionContracts
import JuliaLean.Proofs.base.errorshow.TypeContracts
import JuliaLean.Registry.Types
import JuliaLean.Reasonable

namespace JuliaLean.ErrorShow.ExtendedContracts

open JuliaLean JuliaLean.base.errorshow JuliaLean.base.show JuliaLean.Reasonable

private abbrev Trace := EStateM ShowError (List Bytes)
private abbrev Stream := JIO Unit Unit
private abbrev small (n : Nat) : Prop := ReasonableInt (n : Int)

private def stream : Stream := .plain ()
private def recording : IOPrims Trace Unit Unit where
  write := fun _ bytes => modify (· ++ [bytes])
  lock := fun _ => pure ()
  unlock := fun _ => pure ()
  get := fun _ _ => none
  displaysize := fun _ => pure (i64 24, i64 80)

/-- The detailed ParseError branch never calls `repr` or prints the fallback wrapper. -/
def ParseDetail : Prop := ∀ (D : Type) (message : Bytes) (detail : D)
    (render : Stream → D → Trace Unit) (repr : Bytes → Trace Bytes),
  showParseError recording repr render stream message (some detail) = render stream detail

def ParseDetailReasonable : Prop := ∀ (D : Type) (message : Bytes) (detail : D)
    (render : Stream → D → Trace Unit) (repr : Bytes → Trace Bytes), small message.length →
  showParseError recording repr render stream message (some detail) = render stream detail

theorem parseDetail_proven : ParseDetail := fun _ _ _ _ _ => rfl

theorem parseDetail_weaken (h : ParseDetail) : ParseDetailReasonable := fun d msg x f r _ => h d msg x f r

theorem parseDetail_reasonable : ParseDetailReasonable := parseDetail_weaken parseDetail_proven

/-- A LoadError whose underlying display throws retains the partial output up to that error. -/
def LoadErrorFailure : Prop := ∀ (file : Bytes) (line : Clong) (err : ShowError) (prior : List Bytes) (nested : Bool),
  (showLoadErrorDefaultNative (Frame := Unit) recording (fun (_ : Unit) => nested)
    (fun _ _ _ _ => throwThe ShowError err) (fun _ => pure []) stream () file line).run prior =
      .error err (if nested then prior else prior ++ [lit "LoadError: "])

def LoadErrorFailureReasonable : Prop := ∀ (file : Bytes) (line : Clong) (err : ShowError) (prior : List Bytes) (nested : Bool),
  small file.length → ReasonableJInt line →
  (showLoadErrorDefaultNative (Frame := Unit) recording (fun (_ : Unit) => nested)
    (fun _ _ _ _ => throwThe ShowError err) (fun _ => pure []) stream () file line).run prior =
      .error err (if nested then prior else prior ++ [lit "LoadError: "])

theorem loadErrorFailure_proven : LoadErrorFailure := by
  intro file line err prior nested
  cases nested <;> rfl

theorem loadErrorFailure_weaken (h : LoadErrorFailure) : LoadErrorFailureReasonable := fun f l e p n _ _ => h f l e p n

theorem loadErrorFailure_reasonable : LoadErrorFailureReasonable := loadErrorFailure_weaken loadErrorFailure_proven

/-- The `FieldError` diagnostic reaches the registered hint after recording all field bytes. -/
def FieldHintOrdering : Prop := ∀ (prior : List Bytes) (wrapper field hint : Bytes),
  (showFieldError recording (fun io (_ : Unit) _ => printBytes recording io hint)
    (fun _ => pure wrapper) stream () field).run prior =
    .ok () (prior ++ [lit "FieldError: type " ++ wrapper ++ lit " has no field `" ++ field ++ lit "`", hint])

def FieldHintOrderingReasonable : Prop := ∀ (prior : List Bytes) (wrapper field hint : Bytes),
  small wrapper.length → small field.length →
  (showFieldError recording (fun io (_ : Unit) _ => printBytes recording io hint)
    (fun _ => pure wrapper) stream () field).run prior =
    .ok () (prior ++ [lit "FieldError: type " ++ wrapper ++ lit " has no field `" ++ field ++ lit "`", hint])

theorem fieldHintOrdering_proven : FieldHintOrdering := by
  intro prior wrapper field hint
  change EStateM.Result.ok () ((prior ++ [_]) ++ [hint]) = _
  simp only [List.append_assoc, List.singleton_append]

theorem fieldHintOrdering_weaken (h : FieldHintOrdering) : FieldHintOrderingReasonable := fun p w f i _ _ => h p w f i

theorem fieldHintOrdering_reasonable : FieldHintOrderingReasonable := fieldHintOrdering_weaken fieldHintOrdering_proven

/-- `Core.Typeof` is applied to each argument, and the order is preserved by `typesof`. -/
def TypesOfAppend : Prop := ∀ (A B : Type) (typeof : A → B) (pack : List B → B) (xs ys : List A),
  typesof typeof pack (xs ++ ys) = pack (xs.map typeof ++ ys.map typeof)

def TypesOfAppendReasonable : Prop :=
  ∀ (A B : Type) (typeof : A → B) (pack : List B → B) (xs ys : List A),
    small xs.length → small ys.length →
    typesof typeof pack (xs ++ ys) = pack (xs.map typeof ++ ys.map typeof)

theorem typesOfAppend_proven : TypesOfAppend := by
  intro A B typeof pack xs ys
  simp only [typesof, List.map_append]

theorem typesOfAppend_weaken (h : TypesOfAppend) : TypesOfAppendReasonable :=
  fun a b f p x y _ _ => h a b f p x y

theorem typesOfAppend_reasonable : TypesOfAppendReasonable := typesOfAppend_weaken typesOfAppend_proven

/-- Uncolored type formatting uses the existing stream and writes no color-control text. -/
def PlainTypeFormatting : Prop := ∀ (ty : Bytes) (prior : List Bytes) (color : String → Trace String),
  (showSeparator recording color stream false).run prior = .ok () (prior ++ [lit ", "]) ∧
  (showTypeMatch recording color (printBytes recording) stream ty false).run prior = .ok () (prior ++ [ty])

def PlainTypeFormattingReasonable : Prop := ∀ (ty : Bytes) (prior : List Bytes) (color : String → Trace String),
  small ty.length →
  (showSeparator recording color stream false).run prior = .ok () (prior ++ [lit ", "]) ∧
  (showTypeMatch recording color (printBytes recording) stream ty false).run prior = .ok () (prior ++ [ty])

theorem plainTypeFormatting_proven : PlainTypeFormatting := fun _ _ _ => ⟨rfl, rfl⟩

theorem plainTypeFormatting_weaken (h : PlainTypeFormatting) : PlainTypeFormattingReasonable := fun t p c _ => h t p c

theorem plainTypeFormatting_reasonable : PlainTypeFormattingReasonable := plainTypeFormatting_weaken plainTypeFormatting_proven

/-- The ExceptionStack has the same dimension and one-based indexing as its backing vector. -/
def StackShapeIndex : Prop := ∀ (E BT : Type) (xs : List (E × BT)) (i : Clong),
  exceptionStackShape xs = (JInt.wrap .i64 xs.length, ()) ∧
  (i.val ≤ 0 → exceptionStackGetindex xs i = .error .boundsError) ∧
  (0 < i.val → ∀ v, xs[(i.val - 1).toNat]? = some v → exceptionStackGetindex xs i = .ok v)

def StackShapeIndexReasonable : Prop := ∀ (E BT : Type) (xs : List (E × BT)) (i : Clong),
  small xs.length → ReasonableJInt i →
  exceptionStackShape xs = (JInt.wrap .i64 xs.length, ()) ∧
  (i.val ≤ 0 → exceptionStackGetindex xs i = .error .boundsError) ∧
  (0 < i.val → ∀ v, xs[(i.val - 1).toNat]? = some v → exceptionStackGetindex xs i = .ok v)

theorem stackShapeIndex_proven : StackShapeIndex := by
  intro E BT xs i
  refine ⟨rfl, ?_, ?_⟩
  · intro h
    simp [exceptionStackGetindex, h]
  · intro hi v hv
    rw [exceptionStackGetindex, if_neg (by omega), hv]

theorem stackShapeIndex_weaken (h : StackShapeIndex) : StackShapeIndexReasonable := fun e b x i _ _ => h e b x i

theorem stackShapeIndex_reasonable : StackShapeIndexReasonable := stackShapeIndex_weaken stackShapeIndex_proven

/-- An incomplete expression with a different head does not interpret its first argument. -/
def IncompleteHead : Prop := ∀ (head : String) (xs : List IncompleteInput),
  head ≠ "incomplete" → incompleteTag (.expression head xs) = "none"

def IncompleteHeadReasonable : Prop := ∀ (head : String) (xs : List IncompleteInput),
  small head.utf8ByteSize → small xs.length →
  head ≠ "incomplete" → incompleteTag (.expression head xs) = "none"

theorem incompleteHead_proven : IncompleteHead := by
  intro head xs hn
  rw [JuliaLean.base.errorshow.incompleteTag.eq_def]
  simp only [if_pos hn]

theorem incompleteHead_weaken (h : IncompleteHead) : IncompleteHeadReasonable := fun a b _ _ => h a b

theorem incompleteHead_reasonable : IncompleteHeadReasonable := incompleteHead_weaken incompleteHead_proven

private def observeBoundsTraversal (summary : Bytes) (visit : (Clong → Bytes → Trace Unit) → Trace Unit)
    (prior : List Bytes) : EStateM.Result ShowError (List Bytes) Unit :=
  (showBoundsErrorNative (R := Empty) (S := Empty) recording
    (fun (_ : Unit) => .enumerate visit) (fun io (_ : Unit) => printBytes recording io summary)
    (fun _ x => nomatch x) (fun _ x => nomatch x) (printBytes recording)
    (fun _ _ => pure ()) stream ⟨some (), some ()⟩).run prior

def BoundsTraversalFailure : Prop := ∀ (summary index : Bytes) (err : ShowError) (prior : List Bytes),
  observeBoundsTraversal summary (fun yield => do
    yield (i64 1) index
    throwThe ShowError err) prior =
    .error err (prior ++ [lit "BoundsError", lit ": attempt to access ", summary, lit " at index [", index])

def BoundsTraversalFailureReasonable : Prop := ∀ (summary index : Bytes) (err : ShowError) (prior : List Bytes),
  small summary.length → small index.length →
  observeBoundsTraversal summary (fun yield => do
    yield (i64 1) index
    throwThe ShowError err) prior =
    .error err (prior ++ [lit "BoundsError", lit ": attempt to access ", summary, lit " at index [", index])

theorem boundsTraversalFailure_proven : BoundsTraversalFailure := by
  intro summary index err prior
  change EStateM.Result.error err (((((prior ++ [_]) ++ [_]) ++ [summary]) ++ [_]) ++ [index]) = _
  simp only [List.append_assoc, List.singleton_append] <;> rfl

theorem boundsTraversalFailure_weaken (h : BoundsTraversalFailure) : BoundsTraversalFailureReasonable :=
  fun s i e p _ _ => h s i e p

theorem boundsTraversalFailure_reasonable : BoundsTraversalFailureReasonable :=
  boundsTraversalFailure_weaken boundsTraversalFailure_proven

def ExceptionStackLatestFirst : Prop := ∀ (old new : Bytes) (prior : List Bytes),
  (showExceptionStack recording (fun io actions _ _ => actions.forM fun f => f io) "red"
    (fun io e (_ : Option Unit) _ => printBytes recording io e)
    stream [(old, none), (new, none)]).run prior =
    .ok () (prior ++ [new, lit "\n", lit "\ncaused by: ", old])

def ExceptionStackLatestFirstReasonable : Prop := ∀ (old new : Bytes) (prior : List Bytes),
  small old.length → small new.length →
  (showExceptionStack recording (fun io actions _ _ => actions.forM fun f => f io) "red"
    (fun io e (_ : Option Unit) _ => printBytes recording io e)
    stream [(old, none), (new, none)]).run prior =
    .ok () (prior ++ [new, lit "\n", lit "\ncaused by: ", old])

theorem exceptionStackLatestFirst_proven : ExceptionStackLatestFirst := by
  intro old new prior
  change EStateM.Result.ok () ((((prior ++ [new]) ++ [_]) ++ [_]) ++ [old]) = _
  simp only [List.append_assoc, List.singleton_append] <;> rfl

theorem exceptionStackLatestFirst_weaken (h : ExceptionStackLatestFirst) : ExceptionStackLatestFirstReasonable :=
  fun o n p _ _ => h o n p

theorem exceptionStackLatestFirst_reasonable : ExceptionStackLatestFirstReasonable :=
  exceptionStackLatestFirst_weaken exceptionStackLatestFirst_proven

section

private abbrev HintOps := ErrorHintOps (m := Trace) (Io := Unit) (V := Unit) (Ty := Unit)
  Unit Unit Unit Unit Unit Unit Unit Unit

/-- The handler unconditionally reads the first argument type after recognizing setindex!. -/
theorem emptySetindex_witness (o : HintOps) (ex : MethodError Unit Unit)
    (hm : o.equal ex.function o.setindex = true) (prior : List Bytes) :
    (nonsetableTypeHintHandler recording o stream ex [] []).run prior =
      .error (.jl .boundsError) prior := by
  simp only [nonsetableTypeHintHandler, hm, ↓reduceIte]
  rfl

def SetindexHintTotal : Prop := ∀ (o : HintOps) (ex : MethodError Unit Unit) (args : List Unit),
  o.equal ex.function o.setindex = true →
  ∃ out, (nonsetableTypeHintHandler recording o stream ex args []).run [] = .ok () out

def SetindexHintTotalReasonable : Prop := ∀ (o : HintOps) (ex : MethodError Unit Unit) (args : List Unit),
  small args.length → o.equal ex.function o.setindex = true →
  ∃ out, (nonsetableTypeHintHandler recording o stream ex args []).run [] = .ok () out

theorem setindexHintTotal_weaken (h : SetindexHintTotal) : SetindexHintTotalReasonable := fun o e a _ => h o e a

/-- Any concrete Julia dispatch for a call to `setindex!()` reaches this branch. -/
theorem emptySetindex_not_total (o : HintOps) (ex : MethodError Unit Unit)
    (hm : o.equal ex.function o.setindex = true) :
    ¬ ∃ out, (nonsetableTypeHintHandler recording o stream ex [] []).run [] = .ok () out := by
  rw [emptySetindex_witness o ex hm]
  rintro ⟨out, impossible⟩
  cases impossible

theorem emptySetindex_refutes_full (o : HintOps) (ex : MethodError Unit Unit)
    (hm : o.equal ex.function o.setindex = true) : ¬ SetindexHintTotal :=
  fun h => emptySetindex_not_total o ex hm (h o ex [] hm)

theorem emptySetindex_refutes_reasonable (o : HintOps) (ex : MethodError Unit Unit)
    (hm : o.equal ex.function o.setindex = true) : ¬ SetindexHintTotalReasonable :=
  fun h => emptySetindex_not_total o ex hm (h o ex [] (by decide) hm)

private def emptySetindexRuntimeOps :
    JuliaLean.base.runtime_internals.TypeOps Unit Unit Unit Unit Unit Unit String where
  unwrap := fun _ => ()
  asDatatype := fun _ => none
  datatypeValue := fun _ => ()
  asUnion := fun _ => none
  isTypeEq := fun _ => false
  isTypeEgal := fun _ => false
  isAType := fun _ => false
  isTypeVar := fun _ => false
  typeParameter := fun _ => pure ()
  typeof := fun _ => ()
  coreTypeof := fun _ => pure ()
  egal := fun _ _ => true
  egalName := fun _ _ => true
  bottom := ()
  any := ()
  typeOfBottomType := ()
  coreTypeofBottom := ()
  kindTypes := []
  tupleName := ()
  namedTupleName := ()
  nameOf := fun _ => ()
  name := fun _ => ""
  module := fun _ => ()
  nameFlags := fun _ => JInt.wrap .u8 0
  dataFlags := fun _ => JInt.wrap .u16 0
  names := fun _ => []
  wrapper := fun _ => ()
  parameter := fun _ _ => pure ()
  parameters := fun _ => pure []
  symbolTuple := fun _ => none
  fieldtypes := fun _ => pure []
  isTuple := fun _ => false
  isVaTuple := fun _ => false
  isVararg := fun _ => false
  unwrapVararg := fun _ => ()
  tupleType := fun _ => pure ()
  asTypeCollection := fun _ => none
  rewrapUnionall := fun _ _ => pure ()
  hasInstance := fun _ => pure false
  layout := fun _ => ()
  isNull := fun _ => true
  loadLayout := fun _ => pure ⟨JInt.wrap .u32 0, JInt.wrap .u32 0, JInt.wrap .u32 0,
    JInt.wrap .i32 0, JInt.wrap .u16 0, JInt.wrap .u16 0⟩
  constFields := fun _ => ()
  atomicFields := fun _ => ()
  loadUInt32 := fun _ _ => pure (JInt.wrap .u32 0)
  nativeFieldIndex := fun _ _ _ => pure (JInt.wrap .i32 0)
  nfields := fun _ => pure (JInt.wrap .i64 0)
  coreSizeof := fun _ => pure (JInt.wrap .i64 0)
  applicable := fun _ _ => pure false
  isdefined := fun _ _ => pure false
  assertType := fun _ => pure ()
  typeintersect := fun _ _ => pure ()
  morespecific := fun _ _ => pure (JInt.wrap .i32 0)

private def emptySetindexDiffOps :
    TypeDiffOps (m := Trace) (Io := Unit) (V := Unit) (Ty := Unit) Unit Unit Unit Unit Unit Unit where
  runtime := emptySetindexRuntimeOps
  liftRuntime := fun _ => throwThe ShowError (.jl .boundsError)
  moduleDefined := fun _ => false
  parentModule := fun _ => pure ()
  moduleName := fun _ => pure ""
  moduleEqual := fun _ _ => true
  moduleValue := fun _ => ()
  globalBinding := fun _ _ => pure none
  alias := fun _ _ => pure none
  aliasEqual := fun _ _ => true
  printAlias := fun _ _ => pure ()
  printName := fun _ _ => pure ()
  printType := fun _ _ => pure ()
  printSymbol := fun _ _ => pure ()
  printModule := fun _ _ => pure ()
  textColor := fun _ => pure ""
  errorColor := pure ""

private def emptySetindexTypeOps : TypeOps Trace Unit where
  any := ()
  nothing := ()
  bool := ()
  pair := ()
  tuple := ()
  bitInteger := fun _ => ()
  eq := fun _ _ => pure true
  egal := fun _ _ => true
  subtype := fun _ _ => pure true
  fieldtype := fun _ _ => none
  parameter := fun _ _ => ()
  nonnothingtype := fun _ => pure ()
  nonmissingtype := fun _ => pure ()

private def emptySetindexHintOps : HintOps where
  diff := emptySetindexDiffOps
  types := emptySetindexTypeOps
  styled := fun _ _ _ _ => pure ()
  equal := fun _ _ => true
  isNumber := fun _ => false
  number := ()
  abstractString := ()
  abstractDict := ()
  valType := ()
  unionallType := ()
  setindex := ()
  add := ()
  replace := ()
  min := ()
  max := ()
  length := ()
  size := ()
  iterate := ()
  tupleType := fun _ => ()
  isIterable := fun _ => pure false
  hasmethod := fun _ _ => pure false
  iteratorSize := fun _ => pure .sizeUnknown
  stringType := fun _ => pure ""
  printValue := fun _ _ => pure ()
  fieldNames := fun _ => pure []
  whichPropertynames := fun _ => pure ()
  methodEqual := fun _ _ => true
  promoteValPropertynames := fun _ => pure ()

theorem emptySetindex_refuted : ¬ SetindexHintTotal :=
  emptySetindex_refutes_full emptySetindexHintOps ⟨(), .inl [], JInt.wrap .u64 0⟩ rfl

theorem emptySetindex_reasonable_refuted : ¬ SetindexHintTotalReasonable :=
  emptySetindex_refutes_reasonable emptySetindexHintOps ⟨(), .inl [], JInt.wrap .u64 0⟩ rfl

end

open JuliaLean.Registry

private def proven (id : String) (fns : List String) (lines statement : String)
    (prop thm rprop rweaken rthm : Lean.Name) : Entry :=
  { id, juliaFile := "base/errorshow.jl", juliaFns := fns, statement, source := "base/errorshow.jl:" ++ lines,
    status := .proven, prop, thm := some thm, rprop := some rprop, rweaken := some rweaken,
    rstatus := .proven, rthm := some rthm }

def entries : List Entry := [
  proven "errorshow-extended-bounds-traversal" ["showerror(::IO, ::BoundsError)"] "55-76"
    "A failing index iterator preserves already printed indices and propagates the exception without closing the bracket."
    ``BoundsTraversalFailure ``boundsTraversalFailure_proven ``BoundsTraversalFailureReasonable
    ``boundsTraversalFailure_weaken ``boundsTraversalFailure_reasonable,
  proven "errorshow-extended-stack-latest-first" ["show_exception_stack"] "1423-1436"
    "With two exceptions, the most recent is displayed before the caused-by separator and the earlier exception."
    ``ExceptionStackLatestFirst ``exceptionStackLatestFirst_proven ``ExceptionStackLatestFirstReasonable
    ``exceptionStackLatestFirst_weaken ``exceptionStackLatestFirst_reasonable,
  proven "errorshow-extended-parse-detail" ["showerror(::IO, ::Meta.ParseError)"] "38-44"
    "A present parse diagnostic bypasses the fallback wrapper and preserves its renderer's effects."
    ``ParseDetail ``parseDetail_proven ``ParseDetailReasonable ``parseDetail_weaken ``parseDetail_reasonable,
  proven "errorshow-extended-load-failure" ["showerror(::IO, ::LoadError, bt)", "showerror(::IO, ::LoadError)"] "115-120"
    "A failure of the nested renderer is preserved; only the nonnested prefix can already have been appended."
    ``LoadErrorFailure ``loadErrorFailure_proven ``LoadErrorFailureReasonable ``loadErrorFailure_weaken ``loadErrorFailure_reasonable,
  proven "errorshow-extended-field-hints" ["showerror(::IO, ::FieldError)"] "411-415"
    "The field bytes and type wrapper precede output from the registered hint."
    ``FieldHintOrdering ``fieldHintOrdering_proven ``FieldHintOrderingReasonable ``fieldHintOrdering_weaken ``fieldHintOrdering_reasonable,
  proven "errorshow-extended-typesof-order" ["typesof"] "211-213"
    "Type extraction preserves the order of each group of concatenated arguments."
    ``TypesOfAppend ``typesOfAppend_proven ``TypesOfAppendReasonable ``typesOfAppend_weaken ``typesOfAppend_reasonable,
  proven "errorshow-extended-uncolored-type" ["show_separator", "show_type_match"] "495-511"
    "Without color, separators and matched types write only their plain output to the stream."
    ``PlainTypeFormatting ``plainTypeFormatting_proven ``PlainTypeFormattingReasonable ``plainTypeFormatting_weaken ``plainTypeFormatting_reasonable,
  proven "errorshow-extended-stack-shape-index" ["size(::ExceptionStack)", "getindex(::ExceptionStack, ::Int)"] "1701-1702"
    "ExceptionStack has its backing vector's one-dimensional shape and one-based indexing."
    ``StackShapeIndex ``stackShapeIndex_proven ``StackShapeIndexReasonable ``stackShapeIndex_weaken ``stackShapeIndex_reasonable,
  proven "errorshow-extended-incomplete-head" ["incomplete_tag(::Expr)"] "1715-1733"
    "A non-incomplete expression returns :none without interpreting the arguments."
    ``IncompleteHead ``incompleteHead_proven ``IncompleteHeadReasonable ``incompleteHead_weaken ``incompleteHead_reasonable,
  { id := "errorshow-extended-empty-setindex-hint", juliaFile := "base/errorshow.jl"
    juliaFns := ["nonsetable_type_hint_handler"], source := "base/errorshow.jl:1468-1483"
    statement := "The setindex! hint handler accepts even a MethodError with no argument types."
    status := .refuted, refutationEvidence := .runtime
    prop := ``SetindexHintTotal, thm := some ``emptySetindex_refuted
    rprop := some ``SetindexHintTotalReasonable, rweaken := some ``setindexHintTotal_weaken
    rstatus := .refuted, rthm := some ``emptySetindex_reasonable_refuted
    issue := "none found (queries: issues/prs: nonsetable_type_hint_handler zero arguments; issues/prs: setindex! MethodError error hint BoundsError; issues/prs: show_error_hints empty arg_types)"
    notes := "Reproduced on Julia release and nightly: nonsetable_type_hint_handler throws BoundsError on MethodError(setindex!, ()) and showerror logs an internal BoundsError. Filed in bugs/errorshow-empty-setindex-hint-boundserror.yaml and repro/errorshow-empty-setindex-hint-boundserror.jl." }
] ++ TraceContracts.entries ++ LayoutContracts.entries ++ MethodContracts.entries ++
  RenderingContracts.entries ++ SelectionContracts.entries ++ TypeContracts.entries

end JuliaLean.ErrorShow.ExtendedContracts
