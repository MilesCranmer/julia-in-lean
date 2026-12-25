import JuliaLean.base.accumulate
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.accumulate.ExtendedContracts

open JuliaLean JuliaLean.Registry JuliaLean.Reasonable
open JuliaLean.base.accumulate

abbrev Effect (E W : Type) := ExceptT E (StateM W)

inductive MockFailure where
  | missing (name : String) (world : JInt .u64) (scope : String)
  deriving DecidableEq

def InferenceInitialization : Prop :=
  ∀ (W Op It X S Init R : Type)
    (iterate : It → Effect AccumulateError W (Option (X × S)))
    (isnothing : Init → Effect AccumulateError W Bool)
    (reduceFirst : Op → X → Effect AccumulateError W R)
    (apply : Op → Init → X → Effect AccumulateError W R)
    (op : Op) (values : It) (init : Init) before after x state,
    iterate values before = (.ok (some (x, state)), after) →
    (∀ w, isnothing init after = (.ok true, w) →
      Source.runF iterate isnothing reduceFirst apply op values init before = reduceFirst op x w) ∧
    (∀ w, isnothing init after = (.ok false, w) →
      Source.runF iterate isnothing reduceFirst apply op values init before = apply op init x w)

theorem inferenceInitialization_proven : InferenceInitialization := by
  intro W Op It X S Init R iterate isnothing reduceFirst apply op values init before after x state h
  constructor <;> intro w hw <;>
    simp [Source.runF, bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, StateT.bind, h, hw]

def IndependentInferenceStep : Prop :=
  (∀ (Op X R : Type) (apply : Op → R → X → Except MockFailure R)
    (op : Op) (initial : R) (world : JInt .u64),
    Source.runG apply (pure world) (fun name w scope => .error (.missing name w scope))
      op ([] : List X) initial = .error (.missing "k" world "local")) ∧
  (∀ (Op X R : Type) (apply : Op → R → X → Except MockFailure R)
    (op : Op) (initial : R) (world : JInt .u64) (x y : X) (a : R),
    apply op initial x = .ok a →
    Source.runG apply (pure world) (fun name w scope => .error (.missing name w scope))
      op [x, y] initial = apply op initial y)

theorem independentInferenceStep_proven : IndependentInferenceStep := by
  constructor
  · intros; rfl
  · intro Op X R apply op initial world x y a ha
    cases hy : apply op initial y <;>
      simp [Source.runG, List.forIn_cons, bind, Except.bind, pure, Except.pure, ha, hy]

def AccumulatorInferenceStep : Prop :=
  ∀ (Op X R : Type) (apply : Op → R → X → AccResult R)
    (op : Op) (initial : R) (x y : X) (a : R),
    apply op initial x = .ok a →
    Source.runH apply op [x, y] initial = apply op a y

theorem accumulatorInferenceStep_proven : AccumulatorInferenceStep := by
  intro Op X R apply op initial x y a ha
  cases hy : apply op a y <;>
    simp [Source.runH, List.forIn_cons, bind, Except.bind, pure, Except.pure, ha, hy]

private def initPacket (value : V) : Source.KeywordPacket V :=
  ⟨[("init", value)], by simp⟩

private def unexpectedPacket (value other : V) : Source.KeywordPacket V :=
  ⟨[("init", value), ("unknown", other)], by
    change (["init", "unknown"] : List String).Nodup
    decide⟩

def BangKeywordContract : Prop :=
  ∀ (Op B A D V : Type) (run : Op → B → A → Option D → Option V → AccResult B)
    (op : Op) (out : B) (input : A) (dims : Option D) (init other : V),
    Source.accumulateBangKeywords (":" ++ ·) run op out input dims (initPacket init) =
      run op out input dims (some init) ∧
    Source.accumulateBangKeywords (":" ++ ·) run op out input dims (unexpectedPacket init other) =
      .error (.julia (.argumentError "accumulate! does not support the keyword arguments [:unknown]"))

def BangKeywordContractReasonable : Prop :=
  ∀ (Op B A D V : Type) (run : Op → B → A → Option D → Option V → AccResult B)
    (op : Op) (out : B) (input : A) (dims : Option D) (init other : V)
    (inputAxes outputAxes : List (Int × Int)) (inputLen outputLen : Nat),
    ReasonableArray inputAxes inputLen → ReasonableArray outputAxes outputLen →
    Source.accumulateBangKeywords (":" ++ ·) run op out input dims (initPacket init) =
      run op out input dims (some init) ∧
    Source.accumulateBangKeywords (":" ++ ·) run op out input dims (unexpectedPacket init other) =
      .error (.julia (.argumentError "accumulate! does not support the keyword arguments [:unknown]"))

theorem bangKeyword_weaken : BangKeywordContract → BangKeywordContractReasonable :=
  fun h Op B A D V run op out input dims init other _ _ _ _ _ _ =>
    h Op B A D V run op out input dims init other

theorem bangKeyword_proven : BangKeywordContract := by
  intro Op B A D V run op out input dims init other
  exact ⟨rfl, rfl⟩

theorem bangKeyword_reasonable_proven : BangKeywordContractReasonable :=
  bangKeyword_weaken bangKeyword_proven

def ArrayKeywordContract : Prop :=
  ∀ (Op A B D V T It : Type)
    (iterator : Op → A → Source.KeywordPacket V → AccResult It)
    (collect : It → AccResult B) (promote : Op → A → Option V → AccResult T)
    (similar : A → T → AccResult B) (run : Op → B → A → Option D → Option V → AccResult B)
    (op : Op) (input : A) (dims : D) (init : V) (error : AccumulateError),
    promote op input (some init) = .error error →
    Source.accumulateKeywords (":" ++ ·) (fun _ => true)
      iterator collect promote similar run op input (some dims) (initPacket init) = .error error

theorem arrayKeyword_proven : ArrayKeywordContract := by
  intro Op A B D V T It iterator collect promote similar run op input dims init error h
  simp [Source.accumulateKeywords, initPacket, bind, Except.bind, pure, Except.pure, h]

def ArrayKeywordContractReasonable : Prop :=
  ∀ (Op A B D V T It : Type)
    (iterator : Op → A → Source.KeywordPacket V → AccResult It)
    (collect : It → AccResult B) (promote : Op → A → Option V → AccResult T)
    (similar : A → T → AccResult B) (run : Op → B → A → Option D → Option V → AccResult B)
    (op : Op) (input : A) (dims : D) (init : V) (error : AccumulateError)
    (axes : List (Int × Int)) (len : Nat),
    ReasonableArray axes len →
    promote op input (some init) = .error error →
    Source.accumulateKeywords (":" ++ ·) (fun _ => true)
      iterator collect promote similar run op input (some dims) (initPacket init) = .error error

theorem arrayKeyword_weaken : ArrayKeywordContract → ArrayKeywordContractReasonable :=
  fun h Op A B D V T It iterator collect promote similar run op input dims init error _ _ _ =>
    h Op A B D V T It iterator collect promote similar run op input dims init error

theorem arrayKeyword_reasonable_proven : ArrayKeywordContractReasonable :=
  arrayKeyword_weaken arrayKeyword_proven

open JuliaLean.base.promotion in
def InferenceBottom : Prop :=
  ∀ (V : Type) (typeOf : V → PType) (infer : PromoteOpMock → PType → PType)
    (rule : PType → PType → Option PType) (op input init : V),
    promoteOp tupleOrBottom infer .f [typeOf op, typeOf input, typeOf init] = .bottom →
    (Source.accumulatePromoteOp typeOf infer rule op input init).run = some (.ok .bottom)

open JuliaLean.base.promotion in
theorem inferenceBottom_proven : InferenceBottom := by
  intro V typeOf infer rule op input init h
  have bottomArg (f : PromoteOpMock) :
      promoteOp tupleOrBottom infer f [typeOf op, typeOf input, .bottom] = .bottom := by
    simp [promoteOp, tupleOrBottom, pIsBottom]
  simp only [Source.accumulatePromoteOp, h, bottomArg, promoteTypeValue, promoteType,
    promoteTypeDispatch_unfold, promoteTypeBottomBottom]
  simp [ExceptT.map, ExceptT.lift, ExceptT.run, ExceptT.mk, Functor.map, bottomArg]

private def pairwiseEmpty (Op A B L V : Type) (ops : Source.PairwiseOps AccResult Op A B L V)
    (op : Op) (out : B) (input : A) : Prop :=
  ∀ li lo, ops.inputIndices input = .ok li → ops.outputIndices out = .ok lo →
    ops.differ li lo = .ok false →
    ops.length li = .ok (JInt.lit .i64 0) →
    Source.accumulatePairwiseBang ops op out input = .ok out

def PairwiseEmpty : Prop :=
  ∀ Op A B L V ops op out input, pairwiseEmpty Op A B L V ops op out input

def PairwiseEmptyReasonable : Prop :=
  ∀ Op A B L V ops op out input (axes : List (Int × Int)),
    ReasonableArray axes 0 → pairwiseEmpty Op A B L V ops op out input

theorem pairwiseEmpty_weaken : PairwiseEmpty → PairwiseEmptyReasonable :=
  fun h Op A B L V ops op out input _ _ => h Op A B L V ops op out input

theorem pairwiseEmpty_proven : PairwiseEmpty := by
  intro Op A B L V ops op out input li lo hi ho hd hl
  simp [Source.accumulatePairwiseBang, bind, Except.bind, pure, Except.pure, hi, ho, hd, hl,
    show (JInt.lit .i64 0).val = 0 from rfl]

theorem pairwiseEmpty_reasonable_proven : PairwiseEmptyReasonable :=
  pairwiseEmpty_weaken pairwiseEmpty_proven

private def sliceFirstError (Op A B Axis Index Coord X Y Init : Type)
    (ops : Source.SliceOps AccResult Op A B Axis Index (List Coord) Coord X Y Init)
    (op : Op) (out : B) (input : A) (left right : List Coord) (axis : Axis)
    (init : Option Init) : Prop :=
  ∀ e, ops.first axis = .error e →
    Source.accumulateSlices ops op out input left axis right init = .error e

def SliceFirstError : Prop :=
  ∀ Op A B Axis Index Coord X Y Init ops op out input left right axis init,
    sliceFirstError Op A B Axis Index Coord X Y Init ops op out input left right axis init

def SliceFirstErrorReasonable : Prop :=
  ∀ Op A B Axis Index Coord X Y Init ops op out input left right axis init (axes : List (Int × Int)),
    ReasonableAxes axes →
    sliceFirstError Op A B Axis Index Coord X Y Init ops op out input left right axis init

theorem sliceFirstError_weaken : SliceFirstError → SliceFirstErrorReasonable :=
  fun h Op A B Axis Index Coord X Y Init ops op out input left right axis init _ _ =>
    h Op A B Axis Index Coord X Y Init ops op out input left right axis init

theorem sliceFirstError_proven : SliceFirstError := by
  intro Op A B Axis Index Coord X Y Init ops op out input left right axis init e h
  simp [Source.accumulateSlices, bind, Except.bind, h]

theorem sliceFirstError_reasonable_proven : SliceFirstErrorReasonable :=
  sliceFirstError_weaken sliceFirstError_proven

private def PairwiseRead (Op A B L V : Type) (ops : Source.PairwiseOps AccResult Op A B L V)
    (op : Op) (out : B) (input : A) (init : V) (start n : Source.NativeIndex) : Prop :=
  n.val < 128 → ∀ e, ops.load input start = .error e →
    Source.accumulatePairwiseLoop ops op out input init start n = .error e

def PairwiseInitialRead : Prop :=
  ∀ Op A B L V ops op out input init start n, PairwiseRead Op A B L V ops op out input init start n

def PairwiseInitialReadReasonable : Prop :=
  ∀ Op A B L V ops op out input init start n (axes : List (Int × Int)) len,
    ReasonableArray axes len → PairwiseRead Op A B L V ops op out input init start n

theorem pairwiseInitial_weaken : PairwiseInitialRead → PairwiseInitialReadReasonable :=
  fun h Op A B L V ops op out input init start n _ _ _ =>
    h Op A B L V ops op out input init start n

theorem pairwiseInitial_proven : PairwiseInitialRead := by
  intro Op A B L V ops op out input init start n hn e h
  have hn' : n.val.toNat < 128 := by omega
  unfold Source.accumulatePairwiseLoop
  rw [Source.pairwiseLoop]
  simp [hn', Source.pairwiseLeaf, bind, Except.bind, h]

theorem pairwiseInitial_reasonable_proven : PairwiseInitialReadReasonable :=
  pairwiseInitial_weaken pairwiseInitial_proven

private def dimFailure (Op A B D Axis Axes Index Coord X Y Init : Type)
    (ops : Source.DimensionOps AccResult Op A B D Axis Axes Index (List Coord) Coord X Y Init)
    (op : Op) (out : B) (input : A) (dim : D) (init : Option Init) : Prop :=
  ∀ ai ao, ops.positive dim = .ok true →
    ops.axes input = .ok ai → ops.outputAxes out = .ok ao →
    ops.axesEqual ao ai = .ok false →
    Source.accumulateDimension ops op out input dim init =
      .error (.dimensionMismatch "shape of B must match A")

def DimensionShapeMismatch : Prop :=
  ∀ Op A B D Axis Axes I Coord X Y Init ops op out input dim init,
    dimFailure Op A B D Axis Axes I Coord X Y Init ops op out input dim init

def DimensionShapeMismatchReasonable : Prop :=
  ∀ Op A B D Axis Axes I Coord X Y Init ops op out input dim init (axes : List (Int × Int)) len,
    ReasonableArray axes len →
    dimFailure Op A B D Axis Axes I Coord X Y Init ops op out input dim init

theorem dimensionMismatch_weaken : DimensionShapeMismatch → DimensionShapeMismatchReasonable :=
  fun h Op A B D Axis Axes I Coord X Y Init ops op out input dim init _ _ _ =>
    h Op A B D Axis Axes I Coord X Y Init ops op out input dim init

theorem dimensionMismatch_proven : DimensionShapeMismatch := by
  intro Op A B D Axis Axes I Coord X Y Init ops op out input dim init ai ao hp hi ho he
  simp [Source.accumulateDimension, bind, Except.bind, pure, Except.pure, hp, hi, ho, he] <;> rfl

theorem dimensionMismatch_reasonable_proven : DimensionShapeMismatchReasonable :=
  dimensionMismatch_weaken dimensionMismatch_proven

open JuliaLean.base.reduce JuliaLean.base.operators.Models2Group15 in
def TuplePrefixResults : Prop :=
  Source.accumulateTupleFold (fun _ n => .ok (.value n))
    (fun _ a b => .ok (.value (a - b))) ()
    (⟨[10, 3, 2], by decide⟩ : Arguments Int) (.initial) =
      (.ok [.value 10, .value 7, .value 5] :
        Except JuliaLean.base.tuple.TupleError (List (FoldInit Int))) ∧
  Source.accumulateTupleFold (fun _ _ => .error .typeError)
    (fun _ a b => .ok (.value (a - b))) ()
    (⟨[10, 3, 2], by decide⟩ : Arguments Int) (.value 20) =
      (.ok [.value 10, .value 7, .value 5] :
        Except JuliaLean.base.tuple.TupleError (List (FoldInit Int)))

theorem tuplePrefix_proven : TuplePrefixResults := ⟨rfl, rfl⟩

abbrev PartialScan := ExceptT AccumulateError Option

local instance : Lean.Order.MonoBind PartialScan :=
  Lean.Order.instMonoBindExceptT (m := Option) (ε := AccumulateError)

private def LinearCopy (Op A B D L S V : Type)
    (ops : Source.LinearScanOps PartialScan Op A B D L S V)
    (op : Op) (out : B) (initial : V) (input : A) (dim : D) : Prop :=
  ∀ li lo, (ops.positive dim).run = some (.ok true) →
    (ops.inputIndices input).run = some (.ok li) →
    (ops.outputIndices out).run = some (.ok lo) →
    (ops.equal li lo).run = some (.ok true) →
    (ops.greaterThanOne dim).run = some (.ok true) →
    (Source.accumulateLinearBang ops op out initial input dim).run = (ops.copy out input).run

def LinearHigherDimensionCopy : Prop :=
  ∀ Op A B D L S V ops op out initial input dim, LinearCopy Op A B D L S V ops op out initial input dim

def LinearHigherDimensionCopyReasonable : Prop :=
  ∀ Op A B D L S V ops op out initial input dim (axes : List (Int × Int)) len,
    ReasonableArray axes len → LinearCopy Op A B D L S V ops op out initial input dim

theorem linearCopy_weaken : LinearHigherDimensionCopy → LinearHigherDimensionCopyReasonable :=
  fun h Op A B D L S V ops op out initial input dim _ _ _ =>
    h Op A B D L S V ops op out initial input dim

theorem linearCopy_proven : LinearHigherDimensionCopy := by
  intro Op A B D L S V ops op out initial input dim li lo hp hi ho he hd
  dsimp only [ExceptT.run] at hp hi ho he hd ⊢
  simp [Source.accumulateLinearBang, bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
    Option.bind, hp, hi, ho, he, hd]

theorem linearCopy_reasonable_proven : LinearHigherDimensionCopyReasonable :=
  linearCopy_weaken linearCopy_proven

def entries : List Entry := [
  { id := "accumulate-pairwise-initial-read", juliaFile := "base/accumulate.jl"
    juliaFns := ["_accumulate_pairwise!"]
    statement := "A leaf's failed input read returns that error before any application or output store."
    source := "base/accumulate.jl:7-23", status := .proven
    prop := ``PairwiseInitialRead, thm := some ``pairwiseInitial_proven
    rprop := some ``PairwiseInitialReadReasonable, rweaken := some ``pairwiseInitial_weaken
    rstatus := .proven, rthm := some ``pairwiseInitial_reasonable_proven },
  { id := "accumulate-dimension-shape-mismatch", juliaFile := "base/accumulate.jl"
    juliaFns := ["_accumulate!(op, B, A, dims::Integer, init::Union{Nothing, Some})"]
    statement := "Different input and output axes raise DimensionMismatch before indexing or writing."
    source := "base/accumulate.jl:374-402", status := .proven
    prop := ``DimensionShapeMismatch, thm := some ``dimensionMismatch_proven
    rprop := some ``DimensionShapeMismatchReasonable, rweaken := some ``dimensionMismatch_weaken
    rstatus := .proven, rthm := some ``dimensionMismatch_reasonable_proven },
  { id := "accumulate-tuple-ordered-results", juliaFile := "base/accumulate.jl"
    juliaFns := ["accumulate(op, xs::Tuple; init = _InitialValue())"]
    statement := "Three subtraction prefixes retain their order and use reduce_first only for an absent init."
    source := "base/accumulate.jl:296-303", status := .proven
    prop := ``TuplePrefixResults, thm := some ``tuplePrefix_proven },
  { id := "accumulate-vector-higher-dimension-copy", juliaFile := "base/accumulate.jl"
    juliaFns := ["_accumulate1!"]
    statement := "A vector scan at a higher dimension copies the input without starting the scan iterator."
    source := "base/accumulate.jl:436-452", status := .proven
    prop := ``LinearHigherDimensionCopy, thm := some ``linearCopy_proven
    rprop := some ``LinearHigherDimensionCopyReasonable, rweaken := some ``linearCopy_weaken
    rstatus := .proven, rthm := some ``linearCopy_reasonable_proven },
  { id := "accumulate-inference-unreachable-init", juliaFile := "base/accumulate.jl"
    juliaFns := ["_accumulate_promote_op"]
    statement := "If the initialization inference returns Bottom, the later inference queries have impossible argument tuples and the result is Bottom."
    source := "base/accumulate.jl:455-491; base/promotion.jl:529-532,641-645", status := .proven
    prop := ``InferenceBottom, thm := some ``inferenceBottom_proven },
  { id := "accumulate-pairwise-empty-identity", juliaFile := "base/accumulate.jl"
    juliaFns := ["accumulate_pairwise!"]
    statement := "Matching empty linear index sets return the original output without reading an element or invoking the reducer."
    source := "base/accumulate.jl:25-36", status := .proven
    prop := ``PairwiseEmpty, thm := some ``pairwiseEmpty_proven
    rprop := some ``PairwiseEmptyReasonable, rweaken := some ``pairwiseEmpty_weaken
    rstatus := .proven, rthm := some ``pairwiseEmpty_reasonable_proven },
  { id := "accumulate-slice-first-index-error", juliaFile := "base/accumulate.jl"
    juliaFns := ["_accumulaten!(..., init::Nothing)", "_accumulaten!(..., init::Some)"]
    statement := "Errors obtaining the first axis index leave before either pass, for both initialization methods."
    source := "base/accumulate.jl:404-434", status := .proven
    prop := ``SliceFirstError, thm := some ``sliceFirstError_proven
    rprop := some ``SliceFirstErrorReasonable, rweaken := some ``sliceFirstError_weaken
    rstatus := .proven, rthm := some ``sliceFirstError_reasonable_proven },
  { id := "accumulate-bang-keyword-validation", juliaFile := "base/accumulate.jl"
    juliaFns := ["accumulate!(op, B, A; dims, kw...)"]
    statement := "An explicit init is passed through as Some; an unknown name is rejected, without listing init among the offending keys."
    source := "base/accumulate.jl:347-356", status := .proven
    prop := ``BangKeywordContract, thm := some ``bangKeyword_proven
    rprop := some ``BangKeywordContractReasonable, rweaken := some ``bangKeyword_weaken
    rstatus := .proven, rthm := some ``bangKeyword_reasonable_proven },
  { id := "accumulate-keyword-inference-failure", juliaFile := "base/accumulate.jl"
    juliaFns := ["accumulate(op, A; dims, kw...)"]
    statement := "With explicit dimensions and initialization, a result-type inference failure is preserved before any array allocation or scan."
    source := "base/accumulate.jl:281-294", status := .proven
    prop := ``ArrayKeywordContract, thm := some ``arrayKeyword_proven
    rprop := some ``ArrayKeywordContractReasonable, rweaken := some ``arrayKeyword_weaken
    rstatus := .proven, rthm := some ``arrayKeyword_reasonable_proven },
  { id := "accumulate-inference-initialization", juliaFile := "base/accumulate.jl"
    juliaFns := ["f(op, v, init)"]
    statement := "After the first iterator result, the initialization closure uses reduce_first only for nothing; both branches retain the shared state at the selected call."
    source := "base/accumulate.jl:461-464", status := .proven
    prop := ``InferenceInitialization, thm := some ``inferenceInitialization_proven },
  { id := "accumulate-inference-independent-step", juliaFile := "base/accumulate.jl"
    juliaFns := ["g(op, v, r)"]
    statement := "The independent inference closure keeps the original accumulator for both steps, and empty iteration raises UndefVarError with the current world age and local scope."
    source := "base/accumulate.jl:470-476; base/boot.jl:500-505", status := .proven
    prop := ``IndependentInferenceStep, thm := some ``independentInferenceStep_proven },
  { id := "accumulate-inference-accumulator-step", juliaFile := "base/accumulate.jl"
    juliaFns := ["h(op, v, r)"]
    statement := "The final inference closure passes the successful first result as the second call's accumulator, preserving any error from the second call."
    source := "base/accumulate.jl:481-486", status := .proven
    prop := ``AccumulatorInferenceStep, thm := some ``accumulatorInferenceStep_proven }
]

end JuliaLean.Proofs.base.accumulate.ExtendedContracts
