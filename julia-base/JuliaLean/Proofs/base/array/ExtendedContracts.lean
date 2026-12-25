import JuliaLean.Proofs.base.array.fill
import JuliaLean.Reasonable.Array
import JuliaLean.base.set

namespace JuliaLean.Proofs.base.array.ExtendedContracts

open JuliaLean JuliaLean.Registry JuliaLean.Reasonable
open JuliaLean.base.array JuliaLean.base.array.Models1Group13
open JuliaLean.Proofs.base.array.Models1Group13
open JuliaLean.base.array.ExtendedCopy

private theorem observeBind (action : NativeFillM World A)
    (next : A → NativeFillM World B) (before : World) :
    NativeFillObserve (action >>= next) before =
      match NativeFillObserve action before with
      | none => none
      | some (.error error) => some (.error error)
      | some (.ok (value, after)) => NativeFillObserve (next value) after := by
  simp only [NativeFillObserve, NativeCopyObserve, ExceptT.run, ExceptT.mk,
    bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.pure]
  rcases h : action before with _ | (error | ⟨error | (error | (error | value)), after⟩) <;>
    simp only [h, Option.bind] <;> rfl

def FillFirstDimFailure (State OtherType Dim : Type) (Values : OtherType → Type)
    (kind : NativeFillKind OtherType) (native : NativeFillBoundary State (NativeFillValue Values kind))
    (toInt : Dim → NativeFillM (NativeCopyWorld State) I) (value : NativeFillValue Values kind)
    (dim : Dim) (rest : List Dim) (before : NativeCopyWorld State) : Prop :=
  ∀ error, NativeFillObserve (toInt dim) before = some (.error error) →
    NativeFillObserve (nativeFillDimensions Values kind toInt (dim :: rest) native value) before =
      some (.error error)

def FillDimensions : Prop :=
  ∀ State OtherType Dim Values kind native toInt value dim rest before,
    FillFirstDimFailure State OtherType Dim Values kind native toInt value dim rest before

def FillDimensionsReasonable : Prop :=
  ∀ State OtherType Dim Values kind native toInt value dim rest before (dimension : Dim → Int),
    ReasonableShape ((dim :: rest).map dimension) →
    FillFirstDimFailure State OtherType Dim Values kind native toInt value dim rest before

theorem fillDimensions_weaken : FillDimensions → FillDimensionsReasonable :=
  fun h st ty d values kind native toInt value dim rest w _ _ =>
    h st ty d values kind native toInt value dim rest w

theorem fillDimensions_proven : FillDimensions := by
  intro State OtherType Dim Values kind native toInt value dim rest before error h
  cases kind <;> simp [nativeFillDimensions, fill585, List.mapM, List.mapM.loop, observeBind, h]

theorem fillDimensions_reasonable_proven : FillDimensionsReasonable :=
  fillDimensions_weaken fillDimensions_proven

private def constantFailure (State OtherType Dim : Type) (Values : OtherType → Type)
    (kind : NativeFillKind OtherType) (native : NativeFillBoundary State (NativeFillValue Values kind))
    (toInt : Dim → NativeFillM (NativeCopyWorld State) I) (dims : List Dim)
    (element : NativeFillM (NativeCopyWorld State) (NativeFillValue Values kind))
    (before : NativeCopyWorld State) : Prop :=
  ∀ error, NativeFillObserve (do
    let dims ← dims.mapM toInt
    nativeFillLift (nativeArrayUndef native.allocation dims)) before = some (.error error) →
    NativeFillObserve (nativeConstantDimensions Values kind toInt dims native element) before =
      some (.error error)

def ConstantDimensions : Prop :=
  ∀ State OtherType Dim Values kind native toInt dims element before,
    constantFailure State OtherType Dim Values kind native toInt dims element before

def ConstantDimensionsReasonable : Prop :=
  ∀ State OtherType Dim Values kind native toInt dims element before (dimension : Dim → Int),
    ReasonableShape (dims.map dimension) →
    constantFailure State OtherType Dim Values kind native toInt dims element before

theorem constantDimensions_weaken : ConstantDimensions → ConstantDimensionsReasonable :=
  fun h st ty d values kind native toInt dims element w _ _ =>
    h st ty d values kind native toInt dims element w

theorem constantDimensions_proven : ConstantDimensions := by
  intro State OtherType Dim Values kind native toInt dims element before error h
  cases kind <;> simp only [nativeConstantDimensions, constant637, observeBind, h]

theorem constantDimensions_reasonable_proven : ConstantDimensionsReasonable :=
  constantDimensions_weaken constantDimensions_proven

private def ByteFailure (State Value : Type) (t : IntTy)
    (native : NativeFillBoundary (NativeLiveState State (JInt t)) (JInt t))
    (isByte : Value → Bool)
    (convertByte : Value → NativeFillM (NativeLiveWorld State (JInt t)) Value)
    (convertCint : Value → NativeFillM (NativeLiveWorld State (JInt t)) (JInt .i32))
    (rank handle : Nat) (value : Value) (before : NativeLiveWorld State (JInt t)) : Prop :=
  isByte value = false → ∀ error,
    NativeFillObserve (convertByte value) before = some (.error error) →
    NativeFillObserve (nativeLiveFillByteInteger native isByte convertByte convertCint rank handle value)
      before = some (.error error)

def ByteConversionFailure : Prop :=
  ∀ State Value t native isByte convertByte convertCint rank handle value before,
    ByteFailure State Value t native isByte convertByte convertCint rank handle value before

def ByteConversionFailureReasonable : Prop :=
  ∀ (State Value : Type) (t : IntTy) native isByte convertByte convertCint rank handle value
    (before : NativeLiveWorld State (JInt t)),
    ReasonableArray ((before.other.headers rank handle).dimensions.map (fun d => (1, d.val)))
      (nativeCopyLength (.array ⟨handle, (before.other.headers rank handle).reference,
        (before.other.headers rank handle).dimensions⟩)).val.toNat →
    ByteFailure State Value t native isByte convertByte convertCint rank handle value before

theorem byteConversion_weaken : ByteConversionFailure → ByteConversionFailureReasonable :=
  fun h st ty t native isByte convertByte convertCint rank handle value before _ =>
    h st ty t native isByte convertByte convertCint rank handle value before

private theorem liveReadRef_observe (before : NativeLiveWorld State T) (rank id : Nat) :
    NativeFillObserve (nativeFillLift (nativeLiveReadRef rank id)) before =
      some (.ok ((before.other.headers rank id).reference, before)) := rfl

theorem byteConversion_proven : ByteConversionFailure := by
  intro State Value t native isByte convertByte convertCint rank handle value before test error h
  simp only [nativeLiveFillByteInteger, observeBind, liveReadRef_observe, test, Bool.false_eq_true,
    if_false, h]

theorem byteConversion_reasonable_proven : ByteConversionFailureReasonable :=
  byteConversion_weaken byteConversion_proven

private def EmptyCopyContract (D S DI SI DR SR M P TD TS V C N Ptr Token : Type)
    (dst : Endpoint (Except Error) D DI DR M P) (src : Endpoint (Except Error) S SI SR M P)
    (kernel : CopyKernel (Except Error) M P TD TS V C N Ptr Token)
    (nativeKernel : CopyKernel (Except Error) M P TD TS V C I Ptr Token)
    (zeroTest positive : N → Except Error Bool) (dFits : N → DR → Except Error Bool)
    (sFits : N → SR → Except Error Bool) (toInt : N → Except Error I)
    (check : Bool) (dest : D) (di : DI) (source : S) (si : SI) (n : N) : Prop :=
  zeroTest n = .ok true →
    unsafeCopy dst src zeroTest kernel check dest di source si n = .ok dest ∧
    checkedCopy dst src zeroTest positive dFits sFits toInt nativeKernel check dest di source si n =
      .ok dest

def EmptyCopy : Prop :=
  ∀ D S DI SI DR SR M P TD TS V C N Ptr Token dst src kernel nativeKernel
    zeroTest positive dFits sFits toInt check dest di source si n,
    EmptyCopyContract D S DI SI DR SR M P TD TS V C N Ptr Token dst src kernel nativeKernel
      zeroTest positive dFits sFits toInt check dest di source si n

def EmptyCopyReasonable : Prop :=
  ∀ D S DI SI DR SR M P TD TS V C N Ptr Token dst src kernel nativeKernel
    zeroTest positive dFits sFits toInt check dest di source si n
    (destAxes srcAxes : List (Int × Int)) (destLength srcLength : Nat),
    ReasonableArray destAxes destLength → ReasonableArray srcAxes srcLength →
    EmptyCopyContract D S DI SI DR SR M P TD TS V C N Ptr Token dst src kernel nativeKernel
      zeroTest positive dFits sFits toInt check dest di source si n

theorem emptyCopy_weaken : EmptyCopy → EmptyCopyReasonable :=
  fun h D S DI SI DR SR M P TD TS V C N Ptr Token dst src kernel nativeKernel
    zeroTest positive dFits sFits toInt check dest di source si n _ _ _ _ _ _ =>
      h D S DI SI DR SR M P TD TS V C N Ptr Token dst src kernel nativeKernel
        zeroTest positive dFits sFits toInt check dest di source si n

theorem emptyCopy_proven : EmptyCopy := by
  intro D S DI SI DR SR M P TD TS V C N Ptr Token dst src kernel nativeKernel
    zeroTest positive dFits sFits toInt check dest di source si n hn
  simp [unsafeCopy, checkedCopy, hn, bind, Except.bind, pure, Except.pure]

theorem emptyCopy_reasonable_proven : EmptyCopyReasonable :=
  emptyCopy_weaken emptyCopy_proven

private def WholeEmpty (D S M P TD TS V C Ptr Token : Type)
    (dst : Endpoint (Except Error) D I I M P) (src : Endpoint (Except Error) S I I M P)
    (kernel : CopyKernel (Except Error) M P TD TS V C I Ptr Token) (d : D) (s : S) : Prop :=
  ∀ di si, dst.first d = .ok di → src.first s = .ok si → src.length s = .ok zero →
    wholeCopy dst src kernel d s = .ok d

def WholeCopyEmpty : Prop :=
  ∀ D S M P TD TS V C Ptr Token dst src kernel d s,
    WholeEmpty D S M P TD TS V C Ptr Token dst src kernel d s

def WholeCopyEmptyReasonable : Prop :=
  ∀ D S M P TD TS V C Ptr Token dst src kernel d s (axes : List (Int × Int)),
    ReasonableArray axes 0 → WholeEmpty D S M P TD TS V C Ptr Token dst src kernel d s

theorem wholeCopyEmpty_weaken : WholeCopyEmpty → WholeCopyEmptyReasonable :=
  fun h D S M P TD TS V C Ptr Token dst src kernel d s _ _ =>
    h D S M P TD TS V C Ptr Token dst src kernel d s

theorem wholeCopyEmpty_proven : WholeCopyEmpty := by
  intro D S M P TD TS V C Ptr Token dst src kernel d s di si hd hs hn
  simp [wholeCopy, copyto2arg, checkedCopy, bind, Except.bind, pure, Except.pure, hd, hs, hn]

theorem wholeCopyEmpty_reasonable_proven : WholeCopyEmptyReasonable :=
  wholeCopyEmpty_weaken wholeCopyEmpty_proven

open JuliaLean.base.array.ExtendedSetter

private def CartesianConversion (State T X : Type)
    (native : NativeFillBoundary (NativeLiveState State T) T)
    (cast : X → Option T) (convert : X → NativeLiveM State T X)
    (checked : Bool) (rank handle : Nat) (x : X) (i j : I) (rest : List I)
    (before : NativeLiveWorld State T) : Prop :=
  cast x = none → ∀ error,
    NativeFillObserve (nativeFillLift (convert x)) before = some (.error error) →
    NativeFillObserve (nativeFillLift (setCartesian native cast convert checked rank handle x i j rest))
      before = some (.error error)

def CartesianConversionFailure : Prop :=
  ∀ State T X native cast convert checked rank handle x i j rest before,
    CartesianConversion State T X native cast convert checked rank handle x i j rest before

def CartesianConversionFailureReasonable : Prop :=
  ∀ (State T X : Type) native cast convert checked rank handle x i j rest (before : NativeLiveWorld State T),
    ReasonableAxes ((before.other.headers rank handle).dimensions.map (fun d => (1, d.val))) →
    CartesianConversion State T X native cast convert checked rank handle x i j rest before

theorem cartesianConversion_weaken :
    CartesianConversionFailure → CartesianConversionFailureReasonable :=
  fun h st t x native cast convert check rank handle value i j rest before _ =>
    h st t x native cast convert check rank handle value i j rest before

private theorem observeLift (action : NativeCopyM World A) (before : World) :
    NativeFillObserve (nativeFillLift action) before =
      NativeFillPromote (NativeCopyObserve action before) := by
  simp only [NativeFillObserve, NativeFillPromote, NativeCopyObserve, nativeFillLift,
    ExceptT.lift, ExceptT.run, ExceptT.mk, Functor.map, ExceptT.map,
    bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.pure]
  rcases h : action before with _ | (error | ⟨error | (error | value), after⟩) <;>
    simp only [h, Option.bind] <;> rfl

private theorem fillLift_bind (action : NativeCopyM World A)
    (next : A → NativeCopyM World B) (before : World) :
    NativeFillObserve (nativeFillLift (action >>= next)) before =
      match NativeFillObserve (nativeFillLift action) before with
      | none => none
      | some (.error error) => some (.error error)
      | some (.ok (value, after)) => NativeFillObserve (nativeFillLift (next value)) after := by
  simp only [observeLift, NativeCopyObserve,
    JuliaLean.Proofs.base.array.Completion3.nativeCopy_bind_run]
  rcases action.run.run before with _ | (error | ⟨error | (error | value), after⟩) <;> rfl

theorem cartesianConversion_proven : CartesianConversionFailure := by
  intro State T X native cast convert checked rank handle x i j rest before hx e h
  simp only [setCartesian, setindexCartesian, hx, fillLift_bind, observeBind, h]

theorem cartesianConversion_reasonable_proven : CartesianConversionFailureReasonable :=
  cartesianConversion_weaken cartesianConversion_proven

open JuliaLean.base.array.ExtendedCollection

private def ConstructorSizeFailure (State T A Dim Axes : Type)
    (alloc : NativeAllocationBoundary State T)
    (size : A → NativeCopyM (NativeCopyWorld State) (List Dim))
    (toInt : Dim → NativeCopyM (NativeCopyWorld State) I)
    (axes : A → NativeCopyM (NativeCopyWorld State) Axes)
    (same : List (JuliaLean.base.range.OneTo I) → Axes → NativeCopyM (NativeCopyWorld State) Bool)
    (showDest : List (JuliaLean.base.range.OneTo I) → String) (showSrc : Axes → String)
    (copy : NativeCopyArray T → A → NativeCopyM (NativeCopyWorld State) (NativeCopyArray T))
    (input : A) (before : NativeCopyWorld State) : Prop :=
  ∀ e, NativeFillObserve (nativeFillLift (size input)) before = some (.error e) →
    NativeFillObserve (nativeFillLift (copyConstructor alloc size toInt axes same showDest showSrc copy input))
      before = some (.error e)

def ConstructorSize : Prop :=
  ∀ State T A Dim Axes alloc size toInt axes same showDest showSrc copy input before,
    ConstructorSizeFailure State T A Dim Axes alloc size toInt axes same showDest showSrc copy input before

def ConstructorSizeReasonable : Prop :=
  ∀ State T A Dim Axes alloc size toInt axes same showDest showSrc copy input before
    (inputAxes : List (Int × Int)) len, ReasonableArray inputAxes len →
    ConstructorSizeFailure State T A Dim Axes alloc size toInt axes same showDest showSrc copy input before

theorem constructorSize_weaken : ConstructorSize → ConstructorSizeReasonable :=
  fun h st t a d ax alloc size toInt axes same showDest showSrc copy input before _ _ _ =>
    h st t a d ax alloc size toInt axes same showDest showSrc copy input before

theorem constructorSize_proven : ConstructorSize := by
  intro State T A Dim Axes alloc size toInt axes same showDest showSrc copy input before e h
  simp only [copyConstructor, fillLift_bind, observeBind, h]

theorem constructorSize_reasonable_proven : ConstructorSizeReasonable :=
  constructorSize_weaken constructorSize_proven

private def CollectAllocFailure (State T A Axis Region DestRegion : Type)
    (alloc : NativeAllocationBoundary State T)
    (axisLength : Axis → NativeCopyM (NativeCopyWorld State) I)
    (isEmpty : A → NativeCopyM (NativeCopyWorld State) Bool)
    (copyUnaliased : NativeCopyArray T → A → NativeCopyM (NativeCopyWorld State) (NativeCopyArray T))
    (cartesian : List Axis → NativeCopyM (NativeCopyWorld State) Region)
    (destCartesian : List (JuliaLean.base.range.OneTo I) → NativeCopyM (NativeCopyWorld State) DestRegion)
    (copyRegion : NativeCopyArray T → DestRegion → A → Region →
      NativeCopyM (NativeCopyWorld State) (NativeCopyArray T))
    (oneBased : Bool) (axes : List Axis) (a : A) (before : NativeCopyWorld State) : Prop :=
  ∀ e, NativeFillObserve (nativeFillLift (do
    let dims ← axes.mapM axisLength
    nativeArrayUndef alloc dims)) before = some (.error e) →
    NativeFillObserve (nativeFillLift
      (collectIndices alloc axisLength isEmpty copyUnaliased cartesian destCartesian copyRegion
        oneBased axes a)) before = some (.error e)

def CollectAllocation : Prop :=
  ∀ State T A Axis Region DestRegion alloc axisLength isEmpty copyUnaliased cartesian
    destCartesian copyRegion oneBased axes a before,
    CollectAllocFailure State T A Axis Region DestRegion alloc axisLength isEmpty copyUnaliased
      cartesian destCartesian copyRegion oneBased axes a before

def CollectAllocationReasonable : Prop :=
  ∀ State T A Axis Region DestRegion alloc axisLength isEmpty copyUnaliased cartesian
    destCartesian copyRegion oneBased axes a before (bounds : Axis → Int × Int),
    ReasonableAxes (List.map bounds axes) →
    CollectAllocFailure State T A Axis Region DestRegion alloc axisLength isEmpty copyUnaliased
      cartesian destCartesian copyRegion oneBased axes a before

theorem collectAlloc_weaken : CollectAllocation → CollectAllocationReasonable :=
  fun h st t a ax r dr alloc len empty copy cart destCart copyR oneBased axes input w _ _ =>
    h st t a ax r dr alloc len empty copy cart destCart copyR oneBased axes input w

theorem collectAlloc_proven : CollectAllocation := by
  intro State T A Axis Region DestRegion alloc len empty copy cart destCart copyR oneBased axes a w e h
  simp only [fillLift_bind, observeBind] at h
  cases first : NativeFillObserve (nativeFillLift (axes.mapM len)) w with
  | none => simp [first] at h
  | some obs =>
    cases obs with
    | error error =>
      simp only [first] at h
      simp only [collectIndices, fillLift_bind, observeBind, first, h]
    | ok pair =>
      rcases pair with ⟨dims, after⟩
      simp only [first] at h
      simp only [collectIndices, fillLift_bind, observeBind, first, h]

theorem collectAlloc_reasonable_proven : CollectAllocationReasonable :=
  collectAlloc_weaken collectAlloc_proven

open JuliaLean.base.array.ExtendedIndcopy

private def validWindow (count : I) (lo hi : JInt .u8) : Prop :=
  1 ≤ lo.val ∧ lo.val ≤ hi.val ∧ hi.val ≤ count.val

private def destinations (lo hi : JInt .u8) : List UnitIndexRange :=
  [.native one (JInt.wrap .i64 (hi.val - lo.val + 1))]

def UInt8IndcopyWindow : Prop :=
  ∀ (count : I) (lo hi : JInt .u8), validWindow count lo hi →
    copyTuple (fun r _ => .ok r) [count] [.uint8 lo hi] =
      .ok (destinations lo hi, [.uint8 lo hi])

def UInt8IndcopyWindowReasonable : Prop :=
  ∀ (count : I) (lo hi : JInt .u8), ReasonableArray [(1, count.val)] count.val.toNat →
    validWindow count lo hi →
    copyTuple (fun r _ => .ok r) [count] [.uint8 lo hi] =
      .ok (destinations lo hi, [.uint8 lo hi])

theorem uint8Indcopy_weaken : UInt8IndcopyWindow → UInt8IndcopyWindowReasonable :=
  fun h count lo hi _ => h count lo hi

theorem uint8Indcopy_witness (slice : UnitIndexRange → UnitIndexRange → Except Error UnitIndexRange) :
    copyTuple slice [JInt.lit .i64 2] [.uint8 (JInt.lit .u8 1) (JInt.lit .u8 2)] =
      .error (.typeError "typeassert") := rfl

theorem uint8Indcopy_reasonable_refuted : ¬ UInt8IndcopyWindowReasonable := by
  intro h
  have invalid := h (JInt.lit .i64 2) (JInt.lit .u8 1) (JInt.lit .u8 2)
    (by decide) (by unfold validWindow; decide)
  rw [uint8Indcopy_witness] at invalid
  cases invalid

theorem uint8Indcopy_refuted : ¬ UInt8IndcopyWindow :=
  fun h => uint8Indcopy_reasonable_refuted (uint8Indcopy_weaken h)

section VectorSets
open JuliaLean.base.set (DictRuntime SetModel emptySet)
open JuliaLean.base.dict (KeyConv)

abbrev SeenM (m : Type → Type) (K : Type) := StateT (SetModel K) m

private def containsSeen [Monad m] (runtime : DictRuntime K)
    (lift : JuliaLean.base.set.Result Bool → m Bool) (key : K) : SeenM m K Bool := do
  let seen ← get
  liftM (lift (JuliaLean.base.set.setIn runtime key seen))

private def markSeen [Monad m] (runtime : DictRuntime K)
    (lift : {A : Type} → JuliaLean.base.set.Result A → m A)
    (keyConv : KeyConv K K) (key : K) : SeenM m K Bool := do
  let present ← containsSeen runtime lift key
  if present then return false
  let seen ← get
  set (← liftM (lift (JuliaLean.base.set.setPush runtime keyConv key seen)))
  pure true

def unionVector {V : Type} [Monad m] (runtime : DictRuntime K)
    (lift : {A : Type} → JuliaLean.base.set.Result A → m A)
    (keyConv : KeyConv K K)
    (length : V → m I) (filter : (K → SeenM m K Bool) → V → SeenM m K Unit)
    (push : V → K → SeenM m K Unit)
    (mapfilter : (K → SeenM m K Bool) → (V → K → SeenM m K Unit) → X → V → SeenM m K Unit)
    (v : V) (itrs : List X) : m V := do
  let size ← length v
  let seen ← lift (JuliaLean.base.set.setSizehint runtime size true emptySet)
  (JuliaLean.base.array.grow filter push mapfilter (markSeen runtime lift keyConv) v itrs).run' seen

def shrinkVector {V : Type} [Monad m] (runtime : DictRuntime K)
    (lift : {A : Type} → JuliaLean.base.set.Result A → m A)
    (keyConv : KeyConv K K)
    (filter : (K → SeenM m K Bool) → V → SeenM m K V)
    (shrinker : List X → SeenM m K Unit) (v : V) (itrs : List X) : m V :=
  (do
    let _ ← filter (markSeen runtime lift keyConv) v
    shrinker itrs
    filter (containsSeen runtime lift) v).run' emptySet

def intersectRange {V : Type} [Monad m] [ForIn (SeenM m K) Iter K]
    (runtime : DictRuntime K) (lift : {A : Type} → JuliaLean.base.set.Result A → m A)
    (promote : V → Range → m Tag)
    (keyConv : Tag → KeyConv K K)
    (filtered : (K → SeenM m K Bool) → V → Iter)
    (rangeMember : Range → K → m Bool)
    (collect : Tag → (K → SeenM m K Bool) → Iter → SeenM m K Out)
    (v : V) (r : Range) : m Out := do
  let tag ← promote v r
  let common := filtered (fun key => liftM (rangeMember r key)) v
  (do
    for key in common do
      let seen ← get
      set (← liftM (lift (JuliaLean.base.set.setPush runtime (keyConv tag) key seen)))
    collect tag (fun key => do
      unless ← containsSeen runtime lift key do return false
      let seen ← get
      let (_, after) ← liftM (lift (JuliaLean.base.set.setPopKeyModel runtime key seen))
      set after
      pure true) common).run' emptySet

private abbrev SetError := Except Error

def UnionLengthError : Prop :=
  ∀ (K V X : Type) (runtime : DictRuntime K)
    (lift : {A : Type} → JuliaLean.base.set.Result A → SetError A)
    (keyConv : KeyConv K K)
    (length : V → SetError I)
    (filter : (K → SeenM SetError K Bool) → V → SeenM SetError K Unit)
    (push : V → K → SeenM SetError K Unit)
    (mapfilter : (K → SeenM SetError K Bool) → (V → K → SeenM SetError K Unit) → X → V → SeenM SetError K Unit)
    v xs e, length v = .error e →
    unionVector runtime lift keyConv length filter push mapfilter v xs = .error e

theorem unionLengthError_proven : UnionLengthError := by
  intro K V X runtime lift keyConv length filter push mapfilter v xs e h
  simp [unionVector, h, bind, Except.bind]

def ShrinkFirstFilterError : Prop :=
  ∀ (K V X : Type) (runtime : DictRuntime K)
    (lift : {A : Type} → JuliaLean.base.set.Result A → SetError A)
    (keyConv : KeyConv K K)
    (filter : (K → SeenM SetError K Bool) → V → SeenM SetError K V)
    (shrinker : List X → SeenM SetError K Unit) v xs e,
    (filter (markSeen runtime lift keyConv) v).run emptySet = .error e →
    shrinkVector runtime lift keyConv filter shrinker v xs = .error e

theorem shrinkFirstFilterError_proven : ShrinkFirstFilterError := by
  intro K V X runtime lift keyConv filter shrinker v xs e h
  change filter (markSeen runtime lift keyConv) v emptySet = .error e at h
  simp [shrinkVector, StateT.run', StateT.run, StateT.bind, bind, Except.bind, h]
  rfl

def IntersectPromotionFailure : Prop :=
  ∀ (K V R Tag Out : Type) (runtime : DictRuntime K)
    (lift : {A : Type} → JuliaLean.base.set.Result A → SetError A)
    (promote : V → R → SetError Tag)
    (keyConv : Tag → KeyConv K K)
    (filtered : (K → SeenM SetError K Bool) → V → List K)
    (member : R → K → SetError Bool)
    (collect : Tag → (K → SeenM SetError K Bool) → List K → SeenM SetError K Out) v r e,
    promote v r = .error e →
    intersectRange runtime lift promote keyConv filtered member collect v r = .error e

theorem intersectPromotionFailure_proven : IntersectPromotionFailure := by
  intro K V R Tag Out runtime lift promote keyConv filtered member collect v r e h
  simp [intersectRange, bind, Except.bind, h]

def UnionLengthErrorReasonable : Prop :=
  ∀ (K V X : Type) (runtime : DictRuntime K)
    (lift : {A : Type} → JuliaLean.base.set.Result A → SetError A)
    (keyConv : KeyConv K K) (length : V → SetError I)
    (filter : (K → SeenM SetError K Bool) → V → SeenM SetError K Unit)
    (push : V → K → SeenM SetError K Unit)
    (mapfilter : (K → SeenM SetError K Bool) → (V → K → SeenM SetError K Unit) → X → V → SeenM SetError K Unit)
    (axes : V → List (Int × Int)) (dataLen : V → Nat) v xs e,
    ReasonableArray (axes v) (dataLen v) → length v = .error e →
    unionVector runtime lift keyConv length filter push mapfilter v xs = .error e

def ShrinkFirstFilterErrorReasonable : Prop :=
  ∀ (K V X : Type) (runtime : DictRuntime K)
    (lift : {A : Type} → JuliaLean.base.set.Result A → SetError A)
    (keyConv : KeyConv K K)
    (filter : (K → SeenM SetError K Bool) → V → SeenM SetError K V)
    (shrinker : List X → SeenM SetError K Unit) (axes : V → List (Int × Int)) (dataLen : V → Nat)
    v xs e, ReasonableArray (axes v) (dataLen v) →
    (filter (markSeen runtime lift keyConv) v).run emptySet = .error e →
    shrinkVector runtime lift keyConv filter shrinker v xs = .error e

def IntersectPromotionFailureReasonable : Prop :=
  ∀ (K V R Tag Out : Type) (runtime : DictRuntime K)
    (lift : {A : Type} → JuliaLean.base.set.Result A → SetError A)
    (promote : V → R → SetError Tag) (keyConv : Tag → KeyConv K K)
    (filtered : (K → SeenM SetError K Bool) → V → List K)
    (member : R → K → SetError Bool)
    (collect : Tag → (K → SeenM SetError K Bool) → List K → SeenM SetError K Out)
    (axes : V → List (Int × Int)) (dataLen : V → Nat) v r e,
    ReasonableArray (axes v) (dataLen v) → promote v r = .error e →
    intersectRange runtime lift promote keyConv filtered member collect v r = .error e

theorem unionLengthError_weaken : UnionLengthError → UnionLengthErrorReasonable :=
  fun h k v x rt lift conv len filter push mapfilter _ _ a xs e _ =>
    h k v x rt lift conv len filter push mapfilter a xs e

theorem shrinkFirstFilterError_weaken : ShrinkFirstFilterError → ShrinkFirstFilterErrorReasonable :=
  fun h k v x rt lift conv filter shrinker _ _ a xs e _ =>
    h k v x rt lift conv filter shrinker a xs e

theorem intersectPromotionFailure_weaken : IntersectPromotionFailure → IntersectPromotionFailureReasonable :=
  fun h k v r tag out rt lift promote conv filtered member collect _ _ a range e _ =>
    h k v r tag out rt lift promote conv filtered member collect a range e

theorem unionLengthError_reasonable_proven : UnionLengthErrorReasonable :=
  unionLengthError_weaken unionLengthError_proven
theorem shrinkFirstFilterError_reasonable_proven : ShrinkFirstFilterErrorReasonable :=
  shrinkFirstFilterError_weaken shrinkFirstFilterError_proven
theorem intersectPromotionFailure_reasonable_proven : IntersectPromotionFailureReasonable :=
  intersectPromotionFailure_weaken intersectPromotionFailure_proven

end VectorSets

section CollectorInference
open JuliaLean.base.promotion
open JuliaLean.base.array.ExtendedInference (CollectOps)
open JuliaLean.base.array.Models1Group14 (FindallVectorRuntime)

def DefaultElementUnionAll : Prop :=
  ∀ (Iter : Type) (typeOf : Iter → PType) (upperBound : PType → Option PType)
    (itr : Iter) bound body,
    upperBound (.data tupleTypeName "Tuple" [typeOf itr] (some .any)) =
      some (.unionAll bound body) →
    ExtendedInference.defaultEltype id (fun _ => false) (fun _ => some none)
      typeOf upperBound (some itr) = some .any

theorem defaultElementUnionAll_proven : DefaultElementUnionAll := by
  intro Iter typeOf upperBound itr bound body h
  have hj : ExtendedInference.joinUnion (.unionAll bound body) = some .any := rfl
  simp [ExtendedInference.defaultEltype, bind, pure, Option.bind, h, hj]

private def InferenceFailure (Iter C Size Shape St E A Mem Ref : Type)
    (ops : CollectOps (Except Error) Iter C Size Shape St E A)
    (native : FindallVectorRuntime (Except Error) E PType A Mem Ref) (c : C) (itr : Iter) : Prop :=
  ∀ e size, ops.size itr = .ok size → ops.infer itr = .error e →
    ExtendedInference.collectGenerator ops native itr = .error e ∧
    ExtendedInference.collectUnknownSize ops c itr size = .error e ∧
    ExtendedInference.collectKnownSize ops c itr size = .error e

def CollectionInferenceFailure : Prop :=
  ∀ Iter C Size Shape St E A Mem Ref ops native c itr,
    InferenceFailure Iter C Size Shape St E A Mem Ref ops native c itr

def CollectionInferenceFailureReasonable : Prop :=
  ∀ Iter C Size Shape St E A Mem Ref ops native c itr (axes : List (Int × Int)) n,
    ReasonableArray axes n → InferenceFailure Iter C Size Shape St E A Mem Ref ops native c itr

theorem collectionInference_weaken : CollectionInferenceFailure → CollectionInferenceFailureReasonable :=
  fun h it c size shape st e a mem ref ops native cont itr _ _ _ =>
    h it c size shape st e a mem ref ops native cont itr

theorem collectionInference_proven : CollectionInferenceFailure := by
  intro Iter C Size Shape St E A Mem Ref ops native c itr e size hs he
  simp [ExtendedInference.collectGenerator, ExtendedInference.collectUnknownSize,
    ExtendedInference.collectKnownSize, bind, Except.bind, hs, he]

theorem collectionInference_reasonable_proven : CollectionInferenceFailureReasonable :=
  collectionInference_weaken collectionInference_proven

theorem collectKnownResultTypeFailure
    (ops : CollectOps (Except Error) Iter C Size Shape St E A)
    (c : C) (itr : Iter) (size : Size) (et : PType) (shape : Shape)
    (first : E) (state : St) (dest : A) (e : Error)
    (hi : ops.infer itr = .ok et)
    (hs : ops.shape itr size = .ok shape)
    (hf : ops.first itr = .ok (some (first, state)))
    (ha : ops.similarFor c (ops.typeOf first) itr size (some shape) = .ok dest)
    (ht : ops.resultType et dest = .error e) :
    ExtendedInference.collectKnownSize ops c itr size = .error e := by
  unfold ExtendedInference.collectKnownSize
  simp [bind, Except.bind, hi]
  change (do
    let shp ← ops.shape itr size
    match ← ops.first itr with
    | none => ops.similarFor c et itr size (some shp)
    | some (value, st) =>
      let dest ← ops.similarFor c (ops.typeOf value) itr size (some shp)
      let target ← ops.resultType et dest
      ops.assertResult (← ops.collectFirst dest value itr st) target) = .error e
  simp [bind, Except.bind, hs, hf, ha, ht]

end CollectorInference

private def RowConcatFailure (State T A : Type)
    (allocation : List A → NativeCopyM (NativeCopyWorld State) (NativeAllocationBoundary State T))
    (length : A → NativeCopyM (NativeCopyWorld State) I)
    (rows columns : NativeCopyArray T → I → I → A → NativeCopyM (NativeCopyWorld State) Unit)
    (dim : ExtendedCat.VectorDimension) (a : A) (rest : List A) (before : NativeCopyWorld State) :
    Prop :=
  ∀ e, NativeFillObserve (nativeFillLift (allocation (a :: rest))) before = some (.error e) →
    NativeFillObserve (nativeFillLift (ExtendedCat.vectors allocation length rows columns dim a rest))
      before = some (.error e)

def ConcatPromotionFailure : Prop :=
  ∀ State T A allocation length rows columns dim a rest before,
    RowConcatFailure State T A allocation length rows columns dim a rest before

def ConcatPromotionFailureReasonable : Prop :=
  ∀ State T A allocation length rows columns dim a rest before
    (axes : A → List (Int × Int)) (len : A → Nat),
    (∀ input ∈ a :: rest, ReasonableArray (axes input) (len input)) →
    RowConcatFailure State T A allocation length rows columns dim a rest before

theorem concatPromotion_weaken : ConcatPromotionFailure → ConcatPromotionFailureReasonable :=
  fun h st t a allocation length rows columns dim first rest before _ _ _ =>
    h st t a allocation length rows columns dim first rest before

theorem concatPromotion_proven : ConcatPromotionFailure := by
  intro State T A allocation length rows columns dim a rest before e h
  simp only [ExtendedCat.vectors, fillLift_bind, observeBind, h]

theorem concatPromotion_reasonable_proven : ConcatPromotionFailureReasonable :=
  concatPromotion_weaken concatPromotion_proven

section FindIn
open JuliaLean.base.array.Models1Group14 (FindallVectorRuntime)

private def FindInKeyFailure (A Set Keys K E Tag B Mem Ref : Type)
    (native : FindallVectorRuntime (Except Error) K Tag B Mem Ref)
    (keys : A → Except Error Keys) (keyType : Keys → Except Error Tag)
    (pairs : A → Except Error (List (K × E)))
    (contains : Set → E → Except Error Bool) (a : A) (set : Set) : Prop :=
  ∀ ks e, keys a = .ok ks → keyType ks = .error e →
    ExtendedSearch.findinSet native keys keyType pairs contains a set = .error e

def FindInKeyTypeFailure : Prop :=
  ∀ A Set Keys K E Tag B Mem Ref native keys keyType pairs contains a set,
    FindInKeyFailure A Set Keys K E Tag B Mem Ref native keys keyType pairs contains a set

def FindInKeyTypeFailureReasonable : Prop :=
  ∀ A Set Keys K E Tag B Mem Ref native keys keyType pairs contains a set (axes : List (Int × Int)) n,
    ReasonableArray axes n →
    FindInKeyFailure A Set Keys K E Tag B Mem Ref native keys keyType pairs contains a set

theorem findInKeyType_weaken : FindInKeyTypeFailure → FindInKeyTypeFailureReasonable :=
  fun h a s ks k e t b mem ref native keys keyType pairs contains input set _ _ _ =>
    h a s ks k e t b mem ref native keys keyType pairs contains input set

theorem findInKeyType_proven : FindInKeyTypeFailure := by
  intro A Set Keys K E Tag B Mem Ref native keys keyType pairs contains a set ks e hk h
  simp [ExtendedSearch.findinSet, bind, Except.bind, hk, h]

theorem findInKeyType_reasonable_proven : FindInKeyTypeFailureReasonable :=
  findInKeyType_weaken findInKeyType_proven

abbrev FindPartial := ExceptT Error Option

local instance : Lean.Order.MonoBind FindPartial :=
  Lean.Order.instMonoBindExceptT (m := Option) (ε := Error)

private def OrderedSearchFailure (V W VI WI K L VS WS E F Tag B Mem Ref : Type)
    (native : FindallVectorRuntime FindPartial K Tag B Mem Ref)
    (ops : ExtendedSearch.SortedOps FindPartial V W VI WI K L VS WS E F)
    (keyType : VI → FindPartial Tag) (v : V) (w : W) : Prop :=
  ∀ e, (ops.keys v).run = some (.error e) →
    (ExtendedSearch.sortedfindin native ops keyType v w).run = some (.error e)

def SortedSearchKeyFailure : Prop :=
  ∀ V W VI WI K L VS WS E F Tag B Mem Ref native ops keyType v w,
    OrderedSearchFailure V W VI WI K L VS WS E F Tag B Mem Ref native ops keyType v w

def SortedSearchKeyFailureReasonable : Prop :=
  ∀ V W VI WI K L VS WS E F Tag B Mem Ref native ops keyType v w
    (axes : List (Int × Int)) n, ReasonableArray axes n →
    OrderedSearchFailure V W VI WI K L VS WS E F Tag B Mem Ref native ops keyType v w

theorem sortedSearchFailure_weaken : SortedSearchKeyFailure → SortedSearchKeyFailureReasonable :=
  fun h v w vi wi k l vs ws e f tag b mem ref native ops keyType x y _ _ _ =>
    h v w vi wi k l vs ws e f tag b mem ref native ops keyType x y

theorem sortedSearchFailure_proven : SortedSearchKeyFailure := by
  intro V W VI WI K L VS WS E F Tag B Mem Ref native ops keyType v w e h
  dsimp only [ExceptT.run] at h ⊢
  simp [ExtendedSearch.sortedfindin, bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, Option.bind, h]

theorem sortedSearchFailure_reasonable_proven : SortedSearchKeyFailureReasonable :=
  sortedSearchFailure_weaken sortedSearchFailure_proven

private def SortedInputFailure (A Target E S F U B : Type)
    (left : ExtendedSearch.Cursor FindPartial A E S)
    (right : ExtendedSearch.Cursor FindPartial Target F U)
    (lt : E → E → FindPartial Bool) (rt : F → F → FindPartial Bool)
    (merge fallback : A → Target → FindPartial B) (a : A) (target : Target) : Prop :=
  ∀ e, (left.first a).run = some (.error e) →
    (ExtendedSearch.findallReal left right lt rt merge fallback a target).run = some (.error e)

def FindAllSortedInputFailure : Prop :=
  ∀ A Target E S F U B left right lt rt merge fallback a target,
    SortedInputFailure A Target E S F U B left right lt rt merge fallback a target

def FindAllSortedInputFailureReasonable : Prop :=
  ∀ A Target E S F U B left right lt rt merge fallback a target (axes : List (Int × Int)) n,
    ReasonableArray axes n →
    SortedInputFailure A Target E S F U B left right lt rt merge fallback a target

theorem findAllSortedInput_weaken : FindAllSortedInputFailure → FindAllSortedInputFailureReasonable :=
  fun h a target e s f u b left right lt rt merge fallback input values _ _ _ =>
    h a target e s f u b left right lt rt merge fallback input values

theorem findAllSortedInput_proven : FindAllSortedInputFailure := by
  intro A Target E S F U B left right lt rt merge fallback input target e h
  dsimp only [ExceptT.run] at h ⊢
  simp [ExtendedSearch.findallReal, ExtendedSearch.sorted, bind, ExceptT.bind,
    ExceptT.bindCont, ExceptT.mk, Option.bind, h]

theorem findAllSortedInput_reasonable_proven : FindAllSortedInputFailureReasonable :=
  findAllSortedInput_weaken findAllSortedInput_proven

end FindIn

private def FilterIteratorFailure (State T V D N Mod P Sym Ref : Type)
    (layout : LayoutBoundary (NativeGrowthWorld State T) V D N Mod P Sym Ref)
    (elementType : V) (native : NativeCopyOps (NativeGrowthState State T) T)
    (ccall : NativeMemmove) (alloc : NativeAllocationBoundary (NativeGrowthState State T) T)
    (access : NativeGrowthAccess State T) (refs : NativeGrowthReferenceOps State T)
    (each : Nat → NativeGrowthM State T (List T)) (test : T → NativeGrowthM State T Bool)
    (a : Nat) (before : NativeGrowthWorld State T) : Prop :=
  ∀ e, NativeFillObserve (nativeFillLift (each a)) before = some (.error e) →
    NativeFillObserve (nativeFillLift
      (ExtendedFilter.filterVector layout elementType native ccall alloc access refs each test a))
      before = some (.error e)

def FilterVectorStart : Prop :=
  ∀ State T V D N Mod P Sym Ref layout t native ccall alloc access refs each test a before,
    FilterIteratorFailure State T V D N Mod P Sym Ref layout t native ccall alloc access refs each test a before

def FilterVectorStartReasonable : Prop :=
  ∀ (State T V D N Mod P Sym Ref : Type) layout t native ccall alloc access refs each test a
    (before : NativeGrowthWorld State T),
    ReasonableAxis 1 (before.other.headers a).size.val →
    FilterIteratorFailure State T V D N Mod P Sym Ref layout t native ccall alloc access refs each test a before

theorem filterVectorStart_weaken : FilterVectorStart → FilterVectorStartReasonable :=
  fun h st t v d n mod p sym ref layout et native ccall alloc access refs each test a w _ =>
    h st t v d n mod p sym ref layout et native ccall alloc access refs each test a w

theorem filterVectorStart_proven : FilterVectorStart := by
  intro State T V D N Mod P Sym Ref layout t native ccall alloc access refs each test a before e h
  simp only [ExtendedFilter.filterVector, fillLift_bind, observeBind, h]

theorem filterVectorStart_reasonable_proven : FilterVectorStartReasonable :=
  filterVectorStart_weaken filterVectorStart_proven

theorem filterAbstractVectorIteratorFailure {A T : Type}
    (firstIndex lastIndex : A → Except Error I) (iterate : A → Except Error (List T))
    (set : A → T → I → Except Error Unit) (test : T → Except Error Bool)
    (nextIndex : A → I → Except Error I) (deleteRange : A → I → I → Except Error Unit)
    (a : A) (first : I) (e : Error)
    (hfirst : firstIndex a = .ok first) (hiter : iterate a = .error e) :
    ExtendedFilter.filterAbstractVector firstIndex lastIndex iterate set test nextIndex deleteRange a =
      .error e := by
  simp [ExtendedFilter.filterAbstractVector, hfirst, hiter, bind, Except.bind]

private def TypedRangeShapeFailure (State T Range Value : Type)
    (alloc : NativeAllocationBoundary (NativeGrowthState State T) T)
    (access : NativeGrowthAccess State T) (refs : NativeGrowthReferenceOps State T)
    (shape : Range → NativeGrowthM State T (Option I))
    (keys : Range → NativeGrowthM State T (List I))
    (get : Nat → I → NativeGrowthM State T Value)
    (cast : Value → Option T) (convert : Value → NativeGrowthM State T Value)
    (push : Nat → Value → NativeGrowthM State T Unit)
    (a : Nat) (range : Range) (before : NativeGrowthWorld State T) : Prop :=
  ∀ e, NativeFillObserve (nativeFillLift (shape range)) before = some (.error e) →
    NativeFillObserve (nativeFillLift
      (ExtendedRangeCollection.collectRange alloc access refs shape keys get cast convert push a range))
      before = some (.error e)

def RangeShapeFailure : Prop :=
  ∀ State T Range Value alloc access refs shape keys get cast convert push a range before,
    TypedRangeShapeFailure State T Range Value alloc access refs shape keys get cast convert push a range before

def RangeShapeFailureReasonable : Prop :=
  ∀ (State T Range Value : Type) alloc access refs shape keys get cast convert push a range
    (before : NativeGrowthWorld State T),
    ReasonableAxis 1 (before.other.headers a).size.val →
    TypedRangeShapeFailure State T Range Value alloc access refs shape keys get cast convert push a range before

theorem rangeShapeFailure_weaken : RangeShapeFailure → RangeShapeFailureReasonable :=
  fun h st t r v alloc access refs shape keys get cast convert push a range w _ =>
    h st t r v alloc access refs shape keys get cast convert push a range w

theorem rangeShapeFailure_proven : RangeShapeFailure := by
  intro State T Range Value alloc access refs shape keys get cast convert push a range before e h
  simp only [ExtendedRangeCollection.collectRange, fillLift_bind, observeBind, h]

theorem rangeShapeFailure_reasonable_proven : RangeShapeFailureReasonable :=
  rangeShapeFailure_weaken rangeShapeFailure_proven

private def ScatterLengthFailure (State T X Indices Input Key : Type)
    (native : NativeFillBoundary (NativeLiveState State T) T)
    (cast : X → Option T) (convert : X → NativeLiveM State T X)
    (length : Indices → NativeLiveM State T I) (inputLength : Input → NativeLiveM State T I)
    (bounds : Nat → Indices → NativeLiveM State T Unit)
    (unaliasInput : Nat → Input → NativeLiveM State T Input)
    (unaliasIndices : Nat → Indices → NativeLiveM State T Indices)
    (first : Indices → NativeLiveM State T I) (keys : Input → NativeLiveM State T (List Key))
    (getIndex : Indices → I → NativeLiveM State T I) (getValue : Input → Key → NativeLiveM State T X)
    (checked : Bool) (rank dest : Nat) (input : Input) (indices : Indices)
    (before : NativeLiveWorld State T) : Prop :=
  ∀ e, NativeFillObserve (nativeFillLift (length indices)) before = some (.error e) →
    NativeFillObserve (nativeFillLift (setScatter native cast convert length inputLength bounds
      unaliasInput unaliasIndices first keys getIndex getValue checked rank dest input indices))
      before = some (.error e)

def ScatterLength : Prop :=
  ∀ State T X Indices Input Key native cast convert length inputLength bounds
    unaliasInput unaliasIndices first keys getIndex getValue checked rank dest input indices before,
    ScatterLengthFailure State T X Indices Input Key native cast convert length inputLength bounds
      unaliasInput unaliasIndices first keys getIndex getValue checked rank dest input indices before

def ScatterLengthReasonable : Prop :=
  ∀ (State T X Indices Input Key : Type) native cast convert length inputLength bounds
    unaliasInput unaliasIndices first keys getIndex getValue checked rank dest input indices
    (before : NativeLiveWorld State T),
    ReasonableAxes ((before.other.headers rank dest).dimensions.map (fun d => (1, d.val))) →
    ScatterLengthFailure State T X Indices Input Key native cast convert length inputLength bounds
      unaliasInput unaliasIndices first keys getIndex getValue checked rank dest input indices before

theorem scatterLength_weaken : ScatterLength → ScatterLengthReasonable :=
  fun h st t x is input k native cast conv len ilen bounds unalias unaliasIx first keys getI getV
    check rank dest value indices before _ =>
    h st t x is input k native cast conv len ilen bounds unalias unaliasIx first keys getI getV
      check rank dest value indices before

theorem scatterLength_proven : ScatterLength := by
  intro State T X Indices Input Key native cast convert length inputLength bounds
    unaliasInput unaliasIndices first keys getIndex getValue checked rank dest input indices before e h
  simp only [setScatter, fillLift_bind, observeBind, h]

theorem scatterLength_reasonable_proven : ScatterLengthReasonable :=
  scatterLength_weaken scatterLength_proven

private def liveLength (world : NativeLiveWorld State T) (rank handle : Nat) : I :=
  let h := world.other.headers rank handle
  nativeCopyLength (.array ⟨handle, h.reference, h.dimensions⟩)

private theorem liveLength_observe (before : NativeLiveWorld State T) (rank id : Nat) :
    NativeFillObserve (nativeFillLift (nativeLiveLength rank id)) before =
      some (.ok (liveLength before rank id, before)) := rfl

private def ColonAssignEmpty (State T V D N Mod P Sym R : Type)
    (layout : LayoutBoundary (NativeLiveWorld State T) V D N Mod P Sym R)
    (elementType : V) (native : NativeCopyOps (NativeLiveState State T) T) (ccall : NativeMemmove)
    (destRank dest srcRank src : Nat) (before : NativeLiveWorld State T) : Prop :=
  liveLength before destRank dest = zero → liveLength before srcRank src = zero →
  NativeFillObserve (nativeFillLift (setColon layout elementType native ccall destRank dest srcRank src))
    before = some (.ok (dest, before))

def ColonEmpty : Prop :=
  ∀ State T V D N Mod P Sym R layout elementType native ccall destRank dest srcRank src before,
    ColonAssignEmpty State T V D N Mod P Sym R layout elementType native ccall destRank dest srcRank src before

def ColonEmptyReasonable : Prop :=
  ∀ (State T V D N Mod P Sym R : Type) layout elementType native ccall destRank dest srcRank src
    (before : NativeLiveWorld State T),
    ReasonableArray ((before.other.headers destRank dest).dimensions.map (fun d => (1, d.val))) 0 →
    ReasonableArray ((before.other.headers srcRank src).dimensions.map (fun d => (1, d.val))) 0 →
    ColonAssignEmpty State T V D N Mod P Sym R layout elementType native ccall destRank dest srcRank src before

theorem colonEmpty_weaken : ColonEmpty → ColonEmptyReasonable :=
  fun h st t v d n mod p sym r layout et native cc dr dest sr src w _ _ =>
    h st t v d n mod p sym r layout et native cc dr dest sr src w

theorem colonEmpty_proven : ColonEmpty := by
  intro State T V D N Mod P Sym R layout elementType native ccall destRank dest srcRank src before hd hs
  simp [setColon, fillLift_bind, observeBind, liveLength_observe, hd, hs,
    show zero.val = 0 from rfl] <;> rfl

theorem colonEmpty_reasonable_proven : ColonEmptyReasonable := colonEmpty_weaken colonEmpty_proven

private def SpliceIndexFailure (State T Input Index X : Type)
    (access : NativeGrowthAccess State T) (refs : NativeGrowthReferenceOps State T)
    (ops : ExtendedSplice.IndexOps (NativeGrowthM State T) Index (List X) X)
    (load : NativeGrowthRef T → NativeGrowthM State T T)
    (cast : X → Option T) (convert : X → NativeGrowthM State T X)
    (deleteOne : Nat → Index → NativeGrowthM State T Unit)
    (grow : Nat → Index → I → NativeGrowthM State T Unit)
    (a : Nat) (i : Index) (ins : List X) (before : NativeGrowthWorld State T) : Prop :=
  ∀ e, NativeFillObserve (nativeFillLift (ops.readIndex i)) before = some (.error e) →
    NativeFillObserve (nativeFillLift
      (ExtendedSplice.scalar access refs ops load cast convert deleteOne grow a i ins)) before =
      some (.error e)

def SpliceIndexConversion : Prop :=
  ∀ State T Input Index X access refs ops load cast convert deleteOne grow a i ins before,
    SpliceIndexFailure State T Input Index X access refs ops load cast convert deleteOne grow a i ins before

def SpliceIndexConversionReasonable : Prop :=
  ∀ (State T Input Index X : Type) access refs ops load cast convert deleteOne grow a i ins
    (before : NativeGrowthWorld State T),
    ReasonableAxis 1 (before.other.headers a).size.val →
    SpliceIndexFailure State T Input Index X access refs ops load cast convert deleteOne grow a i ins before

theorem spliceIndexConversion_weaken : SpliceIndexConversion → SpliceIndexConversionReasonable :=
  fun h st t inp idx x access refs ops load cast convert deleteOne grow a i ins w _ =>
    h st t inp idx x access refs ops load cast convert deleteOne grow a i ins w

theorem spliceIndexConversion_proven : SpliceIndexConversion := by
  intro State T Input Index X access refs ops load cast convert deleteOne grow a i ins w e h
  simp only [ExtendedSplice.scalar, fillLift_bind, observeBind, h]

theorem spliceIndexConversion_reasonable_proven : SpliceIndexConversionReasonable :=
  spliceIndexConversion_weaken spliceIndexConversion_proven

private def AppendTupleConversion (State T V D N Mod P Sym Ref Src X : Type)
    (layout : LayoutBoundary (NativeGrowthWorld State T) V D N Mod P Sym Ref)
    (elementType : V) (native : NativeCopyOps (NativeGrowthState State T) T)
    (ccall : NativeMemmove) (alloc : NativeAllocationBoundary (NativeGrowthState State T) T)
    (access : NativeGrowthAccess State T) (refs : NativeGrowthReferenceOps State T)
    (ops : ExtendedAppend.SourceOps (NativeGrowthM State T) Src X)
    (convert : X → NativeGrowthM State T X)
    (a : Nat) (items : List X) (before : NativeGrowthWorld State T) : Prop :=
  ∀ e, NativeFillObserve (nativeFillLift (ExtendedAppend.convertItems (Vector := Src)
    convert (.tuple items))) before = some (.error e) →
    NativeFillObserve (nativeFillLift (ExtendedAppend.append layout elementType native ccall alloc
      access refs ops convert a (.tuple items))) before = some (.error e) ∧
    NativeFillObserve (nativeFillLift (ExtendedAppend.prepend layout elementType native ccall alloc
      access refs ops convert a (.tuple items))) before = some (.error e)

def AppendTupleError : Prop :=
  ∀ State T V D N Mod P Sym Ref Src X layout t native ccall alloc access refs ops convert a items before,
    AppendTupleConversion State T V D N Mod P Sym Ref Src X layout t native ccall alloc
      access refs ops convert a items before

def AppendTupleErrorReasonable : Prop :=
  ∀ (State T V D N Mod P Sym Ref Src X : Type) layout t native ccall alloc access refs ops convert a items
    (before : NativeGrowthWorld State T),
    ReasonableAxis 1 (before.other.headers a).size.val →
    AppendTupleConversion State T V D N Mod P Sym Ref Src X layout t native ccall alloc
      access refs ops convert a items before

theorem appendTupleError_weaken : AppendTupleError → AppendTupleErrorReasonable :=
  fun h st t v d n mod p sym ref src x layout et native cc alloc access refs ops convert a items before _ =>
    h st t v d n mod p sym ref src x layout et native cc alloc access refs ops convert a items before

theorem appendTupleError_proven : AppendTupleError := by
  intro State T V D N Mod P Sym Ref Src X layout t native ccall alloc access refs ops convert a items before e h
  simp [ExtendedAppend.append, ExtendedAppend.prepend, appendVector, prependVector,
    ExtendedAppend.tupleTag, fillLift_bind, observeBind, h]

theorem appendTupleError_reasonable_proven : AppendTupleErrorReasonable :=
  appendTupleError_weaken appendTupleError_proven

private def FilterStyleFailure (State A E Mask Out V D N Mod P Sym Ref : Type)
    (layout : LayoutBoundary (NativeGrowthWorld State I) V D N Mod P Sym Ref)
    (t : V) (native : NativeCopyOps (NativeGrowthState State I) I) (ccall : NativeMemmove)
    (alloc : NativeAllocationBoundary (NativeGrowthState State I) I)
    (access : NativeGrowthAccess State I) (refs : NativeGrowthReferenceOps State I)
    (linear : A → NativeGrowthM State I Bool) (similarBool : A → NativeGrowthM State I Mask)
    (mapPredicate : (E → NativeGrowthM State I Bool) → Mask → A → NativeGrowthM State I Mask)
    (getMask : A → Mask → NativeGrowthM State I Out) (length : A → NativeGrowthM State I I)
    (each : A → NativeGrowthM State I (List I)) (get : A → I → NativeGrowthM State I E)
    (getIndices : A → Nat → NativeGrowthM State I Out)
    (test : E → NativeGrowthM State I Bool) (a : A) (before : NativeGrowthWorld State I) : Prop :=
  ∀ error, NativeFillObserve (nativeFillLift (linear a)) before = some (.error error) →
    NativeFillObserve (nativeFillLift (ExtendedFilter.filterAbstract layout t native ccall alloc
      access refs linear similarBool mapPredicate getMask length each get getIndices test a)) before =
      some (.error error)

def AbstractFilterStyleFailure : Prop :=
  ∀ State A E Mask Out V D N Mod P Sym Ref layout t native ccall alloc access refs linear similarBool
    mapPredicate getMask length each get getIndices test a before,
    FilterStyleFailure State A E Mask Out V D N Mod P Sym Ref layout t native ccall alloc
      access refs linear similarBool mapPredicate getMask length each get getIndices test a before

def AbstractFilterStyleFailureReasonable : Prop :=
  ∀ State A E Mask Out V D N Mod P Sym Ref layout t native ccall alloc access refs linear similarBool
    mapPredicate getMask length each get getIndices test a before (axes : List (Int × Int)) n,
    ReasonableArray axes n →
    FilterStyleFailure State A E Mask Out V D N Mod P Sym Ref layout t native ccall alloc
      access refs linear similarBool mapPredicate getMask length each get getIndices test a before

theorem abstractFilter_weaken : AbstractFilterStyleFailure → AbstractFilterStyleFailureReasonable :=
  fun h st a e mask out v d n mod p sym ref layout t native ccall alloc access refs linear similarBool
    mapPredicate getMask length each get getIndices test input before _ _ _ =>
      h st a e mask out v d n mod p sym ref layout t native ccall alloc access refs linear similarBool
        mapPredicate getMask length each get getIndices test input before

theorem abstractFilter_proven : AbstractFilterStyleFailure := by
  intro State A E Mask Out V D N Mod P Sym Ref layout t native ccall alloc access refs linear similarBool
    mapPredicate getMask length each get getIndices test input before e h
  simp only [ExtendedFilter.filterAbstract, filterAbstractArray, fillLift_bind, observeBind, h]

theorem abstractFilter_reasonable_proven : AbstractFilterStyleFailureReasonable :=
  abstractFilter_weaken abstractFilter_proven

private def IndcopyCountFailure (State T Dims Source X : Type)
    (alloc : NativeAllocationBoundary (NativeGrowthState State T) T)
    (access : NativeGrowthAccess State T) (refs : NativeGrowthReferenceOps State T)
    (sizeAt : Dims → I → NativeGrowthM State T I) (sizeLength : Dims → I)
    (count : Source → NativeGrowthM State T I) (indexAt : Source → I → NativeGrowthM State T X)
    (findin : X → I → I → NativeGrowthM State T X) (slice : X → X → NativeGrowthM State T X)
    (cast : X → Option T) (convert : X → NativeGrowthM State T X)
    (dims : Dims) (indices : Source) (before : NativeGrowthWorld State T) : Prop :=
  ∀ error, NativeFillObserve (nativeFillLift (count indices)) before = some (.error error) →
    NativeFillObserve (nativeFillLift (copyVector alloc access refs sizeAt sizeLength
      count indexAt findin slice cast convert dims indices)) before = some (.error error)

def IndcopyVectorCountFailure : Prop :=
  ∀ State T Dims Source X alloc access refs sizeAt sizeLength count indexAt findin slice cast convert dims indices before,
    IndcopyCountFailure State T Dims Source X alloc access refs sizeAt sizeLength
      count indexAt findin slice cast convert dims indices before

def IndcopyVectorCountFailureReasonable : Prop :=
  ∀ State T Dims Source X alloc access refs sizeAt sizeLength count indexAt findin slice cast convert dims indices before
    (axis : Dims → List (Int × Int)), ReasonableAxes (axis dims) →
    IndcopyCountFailure State T Dims Source X alloc access refs sizeAt sizeLength
      count indexAt findin slice cast convert dims indices before

theorem indcopyVector_weaken : IndcopyVectorCountFailure → IndcopyVectorCountFailureReasonable :=
  fun h st t d s x alloc access refs sizeAt sizeLength count indexAt findin slice cast convert dims indices w _ _ =>
    h st t d s x alloc access refs sizeAt sizeLength count indexAt findin slice cast convert dims indices w

theorem indcopyVector_proven : IndcopyVectorCountFailure := by
  intro State T Dims Source X alloc access refs sizeAt sizeLength count indexAt findin slice cast convert dims indices before e h
  simp only [copyVector, fillLift_bind, observeBind, h]

theorem indcopyVector_reasonable_proven : IndcopyVectorCountFailureReasonable :=
  indcopyVector_weaken indcopyVector_proven

theorem spliceStoreConversionFailure
    (access : NativeGrowthAccess State T) (refs : NativeGrowthReferenceOps State T)
    (cast : X → Option T) (convert : X → NativeGrowthM State T X)
    (handle : Nat) (index : I) (value : X) (before : NativeGrowthWorld State T)
    (hcast : cast value = none)
    (herr : NativeFillObserve (nativeFillLift (convert value)) before = some (.error error)) :
    NativeFillObserve
      (nativeFillLift (ExtendedSplice.storeScalar access refs cast convert handle index value))
      before = some (.error error) := by
  simp [ExtendedSplice.storeScalar, hcast, fillLift_bind, herr]

private def RangeSpliceBounds (State T Range Index Count Delta X : Type)
    (alloc : NativeAllocationBoundary (NativeGrowthState State T) T)
    (access : NativeGrowthAccess State T) (refs : NativeGrowthReferenceOps State T)
    (bounds : Nat → Range → NativeGrowthM State T Unit)
    (rangeCount : Range → NativeGrowthM State T Count) (countInt : Count → NativeGrowthM State T I)
    (insLength : List X → NativeGrowthM State T I) (length : Nat → NativeGrowthM State T I)
    (first last : Range → NativeGrowthM State T Index)
    (copySlice : Nat → Nat → Index → Count → NativeGrowthM State T Unit)
    (deleteRange : Nat → Range → NativeGrowthM State T Unit)
    (nearStart : Index → I → Index → NativeGrowthM State T Bool)
    (shorten : Count → I → NativeGrowthM State T (Option Delta))
    (extend : I → Count → NativeGrowthM State T (Option Delta))
    (deleteIndex : Index → Delta → NativeGrowthM State T Index)
    (succ : Index → NativeGrowthM State T Index) (writeIndex : Index → I → NativeGrowthM State T I)
    (grow delete : Nat → Index → Delta → NativeGrowthM State T Unit)
    (cast : X → Option T) (convert : X → NativeGrowthM State T X)
    (a : Nat) (r : Range) (ins : List X) (before : NativeGrowthWorld State T) : Prop :=
  ∀ e, NativeFillObserve (nativeFillLift (bounds a r)) before = some (.error e) →
    NativeFillObserve (nativeFillLift (ExtendedSplice.range alloc access refs bounds rangeCount countInt
      insLength length first last copySlice deleteRange nearStart shorten extend deleteIndex succ
      writeIndex grow delete cast convert a r ins)) before = some (.error e)

def RangeSpliceBoundsFailure : Prop :=
  ∀ State T Range Index Count Delta X alloc access refs bounds rangeCount countInt insLength length
    first last copySlice deleteRange nearStart shorten extend deleteIndex succ writeIndex grow delete
    cast convert a r ins before,
    RangeSpliceBounds State T Range Index Count Delta X alloc access refs bounds rangeCount countInt
      insLength length first last copySlice deleteRange nearStart shorten extend deleteIndex succ
      writeIndex grow delete cast convert a r ins before

def RangeSpliceBoundsFailureReasonable : Prop :=
  ∀ (State T Range Index Count Delta X : Type) alloc access refs bounds rangeCount countInt insLength length
    first last copySlice deleteRange nearStart shorten extend deleteIndex succ writeIndex grow delete
    cast convert a r ins (before : NativeGrowthWorld State T),
    ReasonableAxis 1 (before.other.headers a).size.val →
    RangeSpliceBounds State T Range Index Count Delta X alloc access refs bounds rangeCount countInt
      insLength length first last copySlice deleteRange nearStart shorten extend deleteIndex succ
      writeIndex grow delete cast convert a r ins before

theorem rangeSpliceBounds_weaken : RangeSpliceBoundsFailure → RangeSpliceBoundsFailureReasonable :=
  fun h st t r i n d x alloc access refs bounds rangeCount countInt insLength length first last
    copySlice deleteRange nearStart shorten extend deleteIndex succ writeIndex grow delete cast convert
    a range ins before _ =>
      h st t r i n d x alloc access refs bounds rangeCount countInt insLength length first last
        copySlice deleteRange nearStart shorten extend deleteIndex succ writeIndex grow delete cast convert
        a range ins before

theorem rangeSpliceBounds_proven : RangeSpliceBoundsFailure := by
  intro State T Range Index Count Delta X alloc access refs bounds rangeCount countInt insLength length
    first last copySlice deleteRange nearStart shorten extend deleteIndex succ writeIndex grow delete
    cast convert a r ins before e h
  simp only [ExtendedSplice.range, fillLift_bind, observeBind, h]

theorem rangeSpliceBounds_reasonable_proven : RangeSpliceBoundsFailureReasonable :=
  rangeSpliceBounds_weaken rangeSpliceBounds_proven

private def IntegerCatAllocation (State T X D Count : Type)
    (alloc : NativeAllocationBoundary (NativeGrowthState State T) T)
    (access : NativeGrowthAccess State T) (refs : NativeGrowthReferenceOps State T)
    (cast : X → Option T) (convert : X → NativeGrowthM State T X)
    (subOne : D → NativeGrowthM State T Count) (toInt : Count → NativeGrowthM State T I)
    (homogeneous : Bool) (n : D) (xs : TupleArgs X) (before : NativeGrowthWorld State T) : Prop :=
  ∀ e after,
    (Completion6.typedLiteral alloc access refs cast convert homogeneous xs).run.run before =
      some (.ok (.ok (.error e), after)) →
    (ExtendedCat.integers alloc access refs cast convert subOne toInt homogeneous n xs).run.run.run before =
      some (.ok (.ok (.error e), after))

def IntegerCatLiteralError : Prop :=
  ∀ State T X D Count alloc access refs cast convert subOne toInt homogeneous n xs before,
    IntegerCatAllocation State T X D Count alloc access refs cast convert subOne toInt homogeneous n xs before

theorem integerCatLiteralError_proven : IntegerCatLiteralError := by
  intro State T X D Count alloc access refs cast convert subOne toInt homogeneous n xs before e after h
  simp only [ExtendedCat.integers, ExceptT.run, ExceptT.mk, bind, ExceptT.bind,
    ExceptT.bindCont, ExceptT.lift, Functor.map, ExceptT.map] at h ⊢
  simp [h, Option.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure] <;> rfl

def IntegerCatLiteralErrorReasonable : Prop :=
  ∀ (State T X D Count : Type) alloc access refs cast convert subOne toInt homogeneous n
    (xs : TupleArgs X) before (rank : Int),
    ReasonableShape ([rank, Int.ofNat xs.values.length]) →
    IntegerCatAllocation State T X D Count alloc access refs cast convert subOne toInt homogeneous n xs before

theorem integerCatLiteralError_weaken : IntegerCatLiteralError → IntegerCatLiteralErrorReasonable :=
  fun h st t x d c alloc access refs cast convert subOne toInt hom n xs w _ _ =>
    h st t x d c alloc access refs cast convert subOne toInt hom n xs w

theorem integerCatLiteralError_reasonable_proven : IntegerCatLiteralErrorReasonable :=
  integerCatLiteralError_weaken integerCatLiteralError_proven

private def OffsetCopyDestinationFailure (D S DI SI DR SR M P TD TS V C N Ptr Token : Type)
    (dst : Endpoint (Except Error) D DI DR M P) (src : Endpoint (Except Error) S SI SR M P)
    (kernel : CopyKernel (Except Error) M P TD TS V C I Ptr Token)
    (zeroTest positive : N → Except Error Bool) (dFits : N → DR → Except Error Bool)
    (sFits : N → SR → Except Error Bool) (toInt : N → Except Error I)
    (dest : D) (di : DI) (source : S) (si : SI) (n : N) : Prop :=
  ∀ e, zeroTest n = .ok false → positive n = .ok true →
    dst.checkbounds dest di = .error e →
    checkedCopy dst src zeroTest positive dFits sFits toInt kernel true dest di source si n = .error e

def OffsetCopyDestinationBounds : Prop :=
  ∀ D S DI SI DR SR M P TD TS V C N Ptr Token dst src kernel zeroTest positive dFits sFits
    toInt dest di source si n,
    OffsetCopyDestinationFailure D S DI SI DR SR M P TD TS V C N Ptr Token dst src kernel
      zeroTest positive dFits sFits toInt dest di source si n

def OffsetCopyDestinationBoundsReasonable : Prop :=
  ∀ D S DI SI DR SR M P TD TS V C N Ptr Token dst src kernel zeroTest positive dFits sFits
    toInt dest di source si n (axes : D → List (Int × Int)) (length : D → Nat),
    ReasonableArray (axes dest) (length dest) →
    OffsetCopyDestinationFailure D S DI SI DR SR M P TD TS V C N Ptr Token dst src kernel
      zeroTest positive dFits sFits toInt dest di source si n

theorem copyDestinationBounds_weaken :
    OffsetCopyDestinationBounds → OffsetCopyDestinationBoundsReasonable :=
  fun h d s di si dr sr mem p td ts v c n ptr tok dst src kernel zeroTest positive dFits sFits
    toInt dest dx source sx count _ _ _ =>
      h d s di si dr sr mem p td ts v c n ptr tok dst src kernel zeroTest positive dFits sFits
        toInt dest dx source sx count

theorem copyDestinationBounds_proven : OffsetCopyDestinationBounds := by
  intro D S DI SI DR SR M P TD TS V C N Ptr Token dst src kernel zeroTest positive dFits sFits
    toInt dest di source si n e hzero hpos hd
  simp [checkedCopy, bind, Except.bind, pure, Except.pure, hzero, hpos, hd]

theorem copyDestinationBounds_reasonable_proven : OffsetCopyDestinationBoundsReasonable :=
  copyDestinationBounds_weaken copyDestinationBounds_proven

def entries : List Entry := [
  { id := "array-offset-copy-destination-bounds", juliaFile := "base/array.jl"
    juliaFns := ["_copyto_impl!"]
    statement := "When bounds checks are enabled, a positive count and an invalid destination offset fail before observing or converting the source."
    source := "base/array.jl:299-315", status := .proven
    prop := ``OffsetCopyDestinationBounds, thm := some ``copyDestinationBounds_proven
    rprop := some ``OffsetCopyDestinationBoundsReasonable, rweaken := some ``copyDestinationBounds_weaken
    rstatus := .proven, rthm := some ``copyDestinationBounds_reasonable_proven },
  { id := "array-integer-cat-literal-error", juliaFile := "base/array.jl"
    juliaFns := ["_cat(n::Integer, x::Integer...)"]
    statement := "A vector literal failure occurs before evaluation of the rank, construction of the dimension tuple, or reshaping."
    source := "base/array.jl:2363", status := .proven
    prop := ``IntegerCatLiteralError, thm := some ``integerCatLiteralError_proven
    rprop := some ``IntegerCatLiteralErrorReasonable, rweaken := some ``integerCatLiteralError_weaken
    rstatus := .proven, rthm := some ``integerCatLiteralError_reasonable_proven },
  { id := "array-splice-range-bounds-failure", juliaFile := "base/array.jl"
    juliaFns := ["splice!(a::Vector, r::AbstractUnitRange{<:Integer}, ins=_default_splice)"]
    statement := "A failed bounds check for the removed slice exits before allocating a result or observing replacements."
    source := "base/array.jl:2120-2146", status := .proven
    prop := ``RangeSpliceBoundsFailure, thm := some ``rangeSpliceBounds_proven
    rprop := some ``RangeSpliceBoundsFailureReasonable, rweaken := some ``rangeSpliceBounds_weaken
    rstatus := .proven, rthm := some ``rangeSpliceBounds_reasonable_proven },
  { id := "array-indcopy-vector-count-error", juliaFile := "base/array.jl"
    juliaFns := ["indcopy(sz::Dims, I::Vector)"]
    statement := "An error reading the input index count prevents both typed comprehensions and preserves the error state."
    source := "base/array.jl:2965-2974", status := .proven
    prop := ``IndcopyVectorCountFailure, thm := some ``indcopyVector_proven
    rprop := some ``IndcopyVectorCountFailureReasonable, rweaken := some ``indcopyVector_weaken
    rstatus := .proven, rthm := some ``indcopyVector_reasonable_proven },
  { id := "array-abstract-filter-index-style-error", juliaFile := "base/array.jl"
    juliaFns := ["filter(f, a::AbstractArray)"]
    statement := "Failure selecting the index style exits before either allocating scratch indices or building a mask."
    source := "base/array.jl:3027-3042", status := .proven
    prop := ``AbstractFilterStyleFailure, thm := some ``abstractFilter_proven
    rprop := some ``AbstractFilterStyleFailureReasonable, rweaken := some ``abstractFilter_weaken
    rstatus := .proven, rthm := some ``abstractFilter_reasonable_proven },
  { id := "array-append-prepend-tuple-conversion-error", juliaFile := "base/array.jl"
    juliaFns := ["append!(a::Vector{T}, items::Union{AbstractVector{<:T},Tuple})",
      "prepend!(a::Vector{T}, items::Union{AbstractVector{<:T},Tuple})"]
    statement := "Tuple conversion failure propagates with its effects before either growth operation or copy."
    source := "base/array.jl:1422-1428,1480-1493", status := .proven
    prop := ``AppendTupleError, thm := some ``appendTupleError_proven
    rprop := some ``AppendTupleErrorReasonable, rweaken := some ``appendTupleError_weaken
    rstatus := .proven, rthm := some ``appendTupleError_reasonable_proven },
  { id := "array-splice-scalar-index-error", juliaFile := "base/array.jl"
    juliaFns := ["splice!(a::Vector, i::Integer, ins=_default_splice)"]
    statement := "An initial index conversion failure propagates before reading the removed element or observing the insertion iterator."
    source := "base/array.jl:2065-2081", status := .proven
    prop := ``SpliceIndexConversion, thm := some ``spliceIndexConversion_proven
    rprop := some ``SpliceIndexConversionReasonable, rweaken := some ``spliceIndexConversion_weaken
    rstatus := .proven, rthm := some ``spliceIndexConversion_reasonable_proven },
  { id := "array-colon-assignment-empty-identity", juliaFile := "base/array.jl"
    juliaFns := ["setindex!(A::Array{T}, X::Array{T}, c::Colon)"]
    statement := "Assigning an empty source to an empty destination preserves the full world and returns the original destination."
    source := "base/array.jl:1088-1096", status := .proven
    prop := ``ColonEmpty, thm := some ``colonEmpty_proven
    rprop := some ``ColonEmptyReasonable, rweaken := some ``colonEmpty_weaken
    rstatus := .proven, rthm := some ``colonEmpty_reasonable_proven },
  { id := "array-scatter-index-count-error", juliaFile := "base/array.jl"
    juliaFns := ["setindex!(A::Array, X::AbstractArray, I::AbstractVector{Int})"]
    statement := "An error observing the number of destination indices precedes shape agreement, alias checks and native writes."
    source := "base/array.jl:1063-1075", status := .proven
    prop := ``ScatterLength, thm := some ``scatterLength_proven
    rprop := some ``ScatterLengthReasonable, rweaken := some ``scatterLength_weaken
    rstatus := .proven, rthm := some ``scatterLength_reasonable_proven },
  { id := "array-range-typed-comprehension-shape-failure", juliaFile := "base/array.jl"
    juliaFns := ["getindex(A::Array{S}, I::AbstractRange{Int})"]
    statement := "An error determining the typed comprehension's shape exits with its original error state before any source element read."
    source := "base/array.jl:1005-1007; src/julia-syntax.scm:3209-3248", status := .proven
    prop := ``RangeShapeFailure, thm := some ``rangeShapeFailure_proven
    rprop := some ``RangeShapeFailureReasonable, rweaken := some ``rangeShapeFailure_weaken
    rstatus := .proven, rthm := some ``rangeShapeFailure_reasonable_proven },
  { id := "array-native-filter-vector-iterator-failure", juliaFile := "base/array.jl"
    juliaFns := ["filter!(f, a::AbstractVector)"]
    statement := "On the native vector path, failure obtaining the iteration input leaves before any element store, resize or size hint."
    source := "base/array.jl:3061-3075", status := .proven
    prop := ``FilterVectorStart, thm := some ``filterVectorStart_proven
    rprop := some ``FilterVectorStartReasonable, rweaken := some ``filterVectorStart_weaken
    rstatus := .proven, rthm := some ``filterVectorStart_reasonable_proven },
  { id := "array-sorted-findin-key-failure", juliaFile := "base/array.jl"
    juliaFns := ["_sortedfindin(v::Union{AbstractArray, Tuple}, w)"]
    statement := "Failure reading left keys stops the sorted merge before computing right indices or allocating a result."
    source := "base/array.jl:2910-2950", status := .proven
    prop := ``SortedSearchKeyFailure, thm := some ``sortedSearchFailure_proven
    rprop := some ``SortedSearchKeyFailureReasonable, rweaken := some ``sortedSearchFailure_weaken
    rstatus := .proven, rthm := some ``sortedSearchFailure_reasonable_proven },
  { id := "array-findall-sorted-input-failure", juliaFile := "base/array.jl"
    juliaFns := ["findall(pred::Fix2{typeof(in),<:Union{Array{<:Real},Real}}, x::Array{<:Real})"]
    statement := "An error starting the input sortedness test short-circuits target iteration and both search routes."
    source := "base/array.jl:2952-2958", status := .proven
    prop := ``FindAllSortedInputFailure, thm := some ``findAllSortedInput_proven
    rprop := some ``FindAllSortedInputFailureReasonable, rweaken := some ``findAllSortedInput_weaken
    rstatus := .proven, rthm := some ``findAllSortedInput_reasonable_proven },
  { id := "array-findin-key-type-failure", juliaFile := "base/array.jl"
    juliaFns := ["_findin(a::Union{AbstractArray, Tuple}, b::AbstractSet)"]
    statement := "A key-type error prevents result allocation, pair iteration, and membership tests."
    source := "base/array.jl:2898-2904", status := .proven
    prop := ``FindInKeyTypeFailure, thm := some ``findInKeyType_proven
    rprop := some ``FindInKeyTypeFailureReasonable, rweaken := some ``findInKeyType_weaken
    rstatus := .proven, rthm := some ``findInKeyType_reasonable_proven },
  { id := "array-vector-cat-promotion-failure", juliaFile := "base/array.jl"
    juliaFns := ["hcat(A::Vector...)", "vcat(A::Vector...)"]
    statement := "Either vector concatenation preserves an error determining the promoted element type before inspecting shapes or allocating."
    source := "base/array.jl:2344,2361; base/abstractarray.jl:1905-1915", status := .proven
    prop := ``ConcatPromotionFailure, thm := some ``concatPromotion_proven
    rprop := some ``ConcatPromotionFailureReasonable, rweaken := some ``concatPromotion_weaken
    rstatus := .proven, rthm := some ``concatPromotion_reasonable_proven },
  { id := "array-default-eltype-unionall", juliaFile := "base/array.jl"
    juliaFns := ["default_eltype(itr)"]
    statement := "A UnionAll inferred iterator type gives Any as the default element type."
    source := "base/array.jl:821-831; base/promotion.jl:209-224", status := .proven
    prop := ``DefaultElementUnionAll, thm := some ``defaultElementUnionAll_proven },
  { id := "array-collector-inference-failure", juliaFile := "base/array.jl"
    juliaFns := ["collect(itr::Generator)", "_collect(c, itr, ::EltypeUnknown, isz::SizeUnknown)",
      "_collect(c, itr, ::EltypeUnknown, isz::Union{HasLength,HasShape})"]
    statement := "A default element-type inference error reaches the caller before collection allocates a result or starts iteration."
    source := "base/array.jl:833-873", status := .proven
    prop := ``CollectionInferenceFailure, thm := some ``collectionInference_proven
    rprop := some ``CollectionInferenceFailureReasonable, rweaken := some ``collectionInference_weaken
    rstatus := .proven, rthm := some ``collectionInference_reasonable_proven },
  { id := "array-vector-union-length-error", juliaFile := "base/array.jl"
    juliaFns := ["union!(v::AbstractVector{T}, itrs...)"]
    statement := "An error obtaining the vector's length stops the union before either set reservation or filtering."
    source := "base/array.jl:3180-3181", status := .proven
    prop := ``UnionLengthError, thm := some ``unionLengthError_proven
    rprop := some ``UnionLengthErrorReasonable, rweaken := some ``unionLengthError_weaken
    rstatus := .proven, rthm := some ``unionLengthError_reasonable_proven },
  { id := "array-vector-shrink-first-filter-error", juliaFile := "base/array.jl"
    juliaFns := ["_shrink!"]
    statement := "An error deduplicating the vector stops the operation before calling its shrinker or filtering against the final set."
    source := "base/array.jl:3186-3191", status := .proven
    prop := ``ShrinkFirstFilterError, thm := some ``shrinkFirstFilterError_proven
    rprop := some ``ShrinkFirstFilterErrorReasonable, rweaken := some ``shrinkFirstFilterError_weaken
    rstatus := .proven, rthm := some ``shrinkFirstFilterError_reasonable_proven },
  { id := "array-vector-range-intersect-promotion-error", juliaFile := "base/array.jl"
    juliaFns := ["intersect(v::AbstractVector, r::AbstractRange)"]
    statement := "An element-type promotion error stops membership tests, set construction, and collection."
    source := "base/array.jl:3210-3215", status := .proven
    prop := ``IntersectPromotionFailure, thm := some ``intersectPromotionFailure_proven
    rprop := some ``IntersectPromotionFailureReasonable, rweaken := some ``intersectPromotionFailure_weaken
    rstatus := .proven, rthm := some ``intersectPromotionFailure_reasonable_proven },
  { id := "array-indcopy-uint8-tuple-type", juliaFile := "base/array.jl"
    juliaFns := ["indcopy(sz::Dims, I::Tuple{Vararg{RangeIndex}})"]
    statement := "An in-bounds UInt8 unit-range index maps to consecutive destination indices and the entire original source range."
    source := "base/array.jl:2976-2986; base/abstractarray.jl:1664-1672", status := .refuted
    refutationEvidence := .runtime
    prop := ``UInt8IndcopyWindow, thm := some ``uint8Indcopy_refuted
    rprop := some ``UInt8IndcopyWindowReasonable, rweaken := some ``uint8Indcopy_weaken
    rstatus := .refuted, rthm := some ``uint8Indcopy_reasonable_refuted
    issue := "none found (queries: issues: JuliaLang/julia get UInt8 range TypeError indcopy; issues: JuliaLang/julia tuple range UInt8 get array; issues: JuliaLang/julia _findin UnitRange UInt8)"
    notes := "Reproduced on Julia release and nightly: get([10,20], (UInt8(1):UInt8(2),), 0) throws TypeError in indcopy. Filed in bugs/array-get-uint8-range-indcopy-typeerror.yaml and repro/array-get-uint8-range-indcopy-typeerror.jl." },
  { id := "array-collect-indices-allocation-failure", juliaFile := "base/array.jl"
    juliaFns := ["_collect_indices(::Tuple{}, A)", "_collect_indices(indsA::Tuple{Vararg{OneTo}}, A)",
      "_collect_indices(indsA, A)"]
    statement := "A failed dimension observation or destination allocation is preserved before emptiness checks or copying, for each axis-dispatch method."
    source := "base/array.jl:788-801", status := .proven
    prop := ``CollectAllocation, thm := some ``collectAlloc_proven
    rprop := some ``CollectAllocationReasonable, rweaken := some ``collectAlloc_weaken
    rstatus := .proven, rthm := some ``collectAlloc_reasonable_proven },
  { id := "array-copy-constructor-size-error", juliaFile := "base/array.jl"
    juliaFns := ["Array{T,N}(x::AbstractArray{S,N})"]
    statement := "A failure observing the source size keeps its effects and exits before any native destination allocation."
    source := "base/array.jl:664; base/abstractarray.jl:1184-1189", status := .proven
    prop := ``ConstructorSize, thm := some ``constructorSize_proven
    rprop := some ``ConstructorSizeReasonable, rweaken := some ``constructorSize_weaken
    rstatus := .proven, rthm := some ``constructorSize_reasonable_proven },
  { id := "array-cartesian-conversion-failure", juliaFile := "base/array.jl"
    juliaFns := ["setindex!(A::Array{T}, x, i1::Int, i2::Int, I::Int...)"]
    statement := "A failed element conversion reaches the caller before reading the current array header or issuing a store."
    source := "base/array.jl:1042-1053", status := .proven
    prop := ``CartesianConversionFailure, thm := some ``cartesianConversion_proven
    rprop := some ``CartesianConversionFailureReasonable, rweaken := some ``cartesianConversion_weaken
    rstatus := .proven, rthm := some ``cartesianConversion_reasonable_proven },
  { id := "array-mixed-whole-copy-empty", juliaFile := "base/array.jl"
    juliaFns := ["copyto!(dest::Array, src::Array)", "copyto!(dest::Array, src::Memory)",
      "copyto!(dest::Memory, src::Array)"]
    statement := "Copying an empty source returns the original destination after reading the two first indices and source length, without any element conversion."
    source := "base/array.jl:323-327", status := .proven
    prop := ``WholeCopyEmpty, thm := some ``wholeCopyEmpty_proven
    rprop := some ``WholeCopyEmptyReasonable, rweaken := some ``wholeCopyEmpty_weaken
    rstatus := .proven, rthm := some ``wholeCopyEmpty_reasonable_proven },
  { id := "array-mixed-copy-empty", juliaFile := "base/array.jl"
    juliaFns := ["unsafe_copyto!(dest::Array, doffs, src::Array, soffs, n)",
      "copyto!(dest::Array, doffs::Integer, src::Array, soffs::Integer, n::Integer)",
      "copyto!(dest::Array, doffs::Integer, src::Memory, soffs::Integer, n::Integer)",
      "copyto!(dest::Memory, doffs::Integer, src::Array, soffs::Integer, n::Integer)",
      "copyto!(dest::Array{T}, doffs::Integer, src::Array{T}, soffs::Integer, n::Integer) where {T}",
      "_copyto_impl!(dest::Union{Array,Memory}, doffs::Integer, src::Union{Array,Memory}, soffs::Integer, n::Integer)"]
    statement := "A zero count returns the original destination even when any offset would fail bounds checks or native Int conversion."
    source := "base/array.jl:276-315", status := .proven
    prop := ``EmptyCopy, thm := some ``emptyCopy_proven
    rprop := some ``EmptyCopyReasonable, rweaken := some ``emptyCopy_weaken
    rstatus := .proven, rthm := some ``emptyCopy_reasonable_proven },
  { id := "array-native-byte-conversion-failure", juliaFile := "base/array.jl"
    juliaFns := ["fill!(a::Union{Array{UInt8}, Array{Int8}}, x::Integer)"]
    statement := "A failing byte conversion retains its resulting world and suppresses the Cint conversion and memset."
    source := "base/array.jl:473-480", status := .proven
    prop := ``ByteConversionFailure, thm := some ``byteConversion_proven
    rprop := some ``ByteConversionFailureReasonable, rweaken := some ``byteConversion_weaken
    rstatus := .proven, rthm := some ``byteConversion_reasonable_proven },
  { id := "array-native-fill-first-dimension-error", juliaFile := "base/array.jl"
    juliaFns := ["fill(v, dims::NTuple{N, Integer}) where {N}"]
    statement := "An error converting the first dimension preserves its error state before any allocation or fill."
    source := "base/array.jl:585", status := .proven
    prop := ``FillDimensions, thm := some ``fillDimensions_proven
    rprop := some ``FillDimensionsReasonable, rweaken := some ``fillDimensions_weaken
    rstatus := .proven, rthm := some ``fillDimensions_reasonable_proven },
  { id := "array-native-constant-allocation-error", juliaFile := "base/array.jl"
    juliaFns := ["$fname(::Type{T}, dims::NTuple{N, Integer}) where {T,N}", "$fname(::Type{T}, dims::Tuple{}) where {T}"]
    statement := "Integer-shape or scalar allocation failure, including its post-error state, reaches the caller without evaluating zero/one or filling."
    source := "base/array.jl:637-646", status := .proven
    prop := ``ConstantDimensions, thm := some ``constantDimensions_proven
    rprop := some ``ConstantDimensionsReasonable, rweaken := some ``constantDimensions_weaken
    rstatus := .proven, rthm := some ``constantDimensions_reasonable_proven }
]

end JuliaLean.Proofs.base.array.ExtendedContracts
