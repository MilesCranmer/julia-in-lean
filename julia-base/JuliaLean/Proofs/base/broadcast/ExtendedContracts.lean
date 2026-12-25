import JuliaLean.base.broadcast
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.base.broadcast.ExtendedContracts

open JuliaLean JuliaLean.Reasonable

private def proven (id : String) (methods : List String) (source statement : String)
    (prop thm : Lean.Name) : Registry.Entry :=
  { id := "broadcast-" ++ id, juliaFile := "base/broadcast.jl", juliaFns := methods,
    source, statement, status := .proven, prop, thm := some thm }

private def reasonable (entry : Registry.Entry) (rprop rweaken rthm : Lean.Name) : Registry.Entry :=
  { entry with
    rprop := some rprop
    rweaken := some rweaken
    rstatus := .proven
    rthm := some rthm }

section Styles
open Style

/-- Without a reverse rule, a one-sided rule determines the combined style in either order. -/
def oneWayProp : Prop :=
  (∀ left right selected : Style, selected.kind ≠ .unknown →
    let forward := m468 left right () selected
    let reverse := m469 right left selected ()
    resultJoin left right (m130 left right) forward = .ok selected ∧
    resultJoin right left reverse (m130 left right) = .ok selected) ∧
  (∀ left right : Style, isArrayStyle left = false →
    resultJoin left right (m130 left right) (m467 left right () ()) = .ok m37) ∧
  resultJoin m37 (m132 () ()) m37 m37 = .ok m37

theorem oneWayProven : oneWayProp := by
  refine ⟨?_, ?_, rfl⟩
  · intro l r s known
    simp [m468, m469, resultJoin, m130, unknown, known]
  · intro l r hl
    simp [resultJoin, m130, m467, m37, unknown, hl]

/-- Distinct container-style parameters with no pair rule produce a conflict,
which retains precedence over any default array rank and a tuple input. -/
def conflictProp : Prop :=
  (∀ (A B : Type) (a : A) (b : B) (different : A ≠ B) (familyA familyB : String),
    let left := arrayStyle familyA
    let right := arrayStyle familyB
    let joined := m474 left right (m138 a b different) (m138 b a (Ne.symm different))
    resultJoin left right (m138 a b different) (m138 b a (Ne.symm different)) = .ok joined ∧
    ∀ n : Nat,
      m147 joined (defaultStyle (.fixed n)) = m111 n ∧
      m136 joined m49 = m111 n) ∧
  (∀ (a : Style) (n : Nat), a.rank = .fixed n →
    (m148 a (defaultStyle (.fixed n))).rank = .fixed n ∧
    (m148 a (defaultStyle (.fixed n))).family = a.family)

theorem conflictProven : conflictProp := by
  refine ⟨fun _ _ _ _ _ _ _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, ?_⟩
  intro a n hn
  exact ⟨hn, rfl⟩

def tuplePrecedenceProp : Prop :=
  (∀ (l : Style), l.rank = .fixed 0 → isArrayStyle l = true →
    resultJoin l m49 (m135 l m49) (m130 m49 l) = .ok tupleStyle ∧
    resultJoin m49 l (m130 m49 l) (m135 l m49) = .ok tupleStyle) ∧
  (∀ (l : Style), l.rank ≠ .fixed 0 → isArrayStyle l = true →
    resultJoin l m49 (m136 l m49) (m130 m49 l) = .ok l)

theorem tuplePrecedenceProven : tuplePrecedenceProp := by
  constructor
  · intro l _ _
    exact ⟨rfl, rfl⟩
  · intro l _ h
    have hk : l.kind ≠ .unknown := by
      intro e
      simp [isArrayStyle, e] at h
    simp [resultJoin, m136, m130, unknown, hk]

def styleEntries : List Registry.Entry := [
  proven "style-one-way-dispatch"
    ["BroadcastStyle(::Type{Union{}})", "BroadcastStyle(::BroadcastStyle, ::BroadcastStyle)",
     "BroadcastStyle(::Unknown, ::Unknown)", "result_join(::Any, ::Any, ::Unknown, ::Unknown)",
     "result_join(::Any, ::Any, ::Unknown, ::BroadcastStyle)",
     "result_join(::Any, ::Any, ::BroadcastStyle, ::Unknown)"]
    "base/broadcast.jl:37,130-133,462-469"
    "An unopposed style rule wins in either order; without a rule, non-array pairs and an all-Unknown pair retain Unknown."
    ``oneWayProp ``oneWayProven,
  proven "style-array-conflict-precedence"
    ["ArrayConflict(::Val)", "BroadcastStyle(::ArrayStyle, ::ArrayStyle)",
     "BroadcastStyle(::AbstractArrayStyle{Any}, ::DefaultArrayStyle)",
     "BroadcastStyle(::AbstractArrayStyle{N}, ::DefaultArrayStyle{N})",
     "result_join(::AbstractArrayStyle, ::AbstractArrayStyle, ::Unknown, ::Unknown)"]
    "base/broadcast.jl:105-111,137-149,470-475"
    "An unresolved container conflict survives a later default-rank or tuple input; the same-rank default rule preserves the specialized family and rank."
    ``conflictProp ``conflictProven,
  proven "style-tuple-rank-precedence"
    ["BroadcastStyle(::Type{<:Tuple})", "BroadcastStyle(::AbstractArrayStyle{0}, ::Style{Tuple})",
     "BroadcastStyle(::AbstractArrayStyle, ::Style{Tuple})"]
    "base/broadcast.jl:49,130,135-136,462-469"
    "A tuple wins over a scalar array style in both argument orders; other array styles take precedence over tuples."
    ``tuplePrecedenceProp ``tuplePrecedenceProven]

end Styles

section Shapes
open Shape

private def endpoints (axes : List Axis) : List (Int × Int) := axes.map fun a => (a.first, a.last)

private theorem emptyLeft (head : Dim) (tail : List Dim) : m525 head tail = .ok (head :: tail) := by
  induction tail generalizing head with
  | nil => rw [m525]; rfl
  | cons a rest ih => rw [m525]; simp [ih, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem emptyRight (head : Dim) (tail : List Dim) : m526 head tail = .ok (head :: tail) := by
  induction tail generalizing head with
  | nil => rw [m526]; rfl
  | cons a rest ih => rw [m526]; simp [ih, Bind.bind, Except.bind, Pure.pure, Except.pure]

private def AxisNeutral (axes : List Axis) : Prop :=
  let ds := axes.map Dim.axis
  let merge : List Dim → List Dim → Result (List Dim) := fun l r =>
    match l, r with
    | [], [] => .ok m524
    | [], h :: t => m525 h t
    | h :: t, [] => m526 h t
    | h :: t, k :: u => m527 bcs1 h t k u
  combineAxes (fun xs => .ok (xs.map Dim.axis)) merge axes [[]] = .ok (m521 ds) ∧
  combineAxes (fun xs => .ok (xs.map Dim.axis)) merge [] [axes] = .ok ds

def axesNeutralProp : Prop := ∀ axes, AxisNeutral axes

def axesNeutralRprop : Prop := ∀ axes, ReasonableAxes (endpoints axes) → AxisNeutral axes

theorem axesNeutralProven : axesNeutralProp := by
  intro axes
  cases axes with
  | nil => exact ⟨rfl, rfl⟩
  | cons a rest =>
    exact ⟨emptyRight (.axis a) (rest.map Dim.axis), emptyLeft (.axis a) (rest.map Dim.axis)⟩

theorem axesNeutralRweaken : axesNeutralProp → axesNeutralRprop := fun h a _ => h a

theorem axesNeutralRproven : axesNeutralRprop := axesNeutralRweaken axesNeutralProven

end Shapes

section LazyArrays
open Lazy Style

private abbrev Axes := List Shape.Axis

private def ConstructorErrors (restrict : Axes → Prop) : Prop :=
  (∀ (T A : Type) (f : T) (args : A) (call : Unit → Except Lazy.Error Nat),
    (m175 f args >>= call) = .error .tupleNotCallable) ∧
  (∀ (F A : Type) (f : F) (args : A) (axs : Axes), restrict axs →
    m185 (S := Style) .wrongType f args axs = .error .typeError) ∧
  (∀ (F A : Type) (f : F) (args : A) (axs : Axes) (s : Style)
      (err : Lazy.Error), restrict axs →
    m189 (.ok s) (fun f => .ok f) (fun args => .ok args)
      (fun _ : Axes => (.error err : Except Lazy.Error Axes)) f args axs = .error err)

def constructorErrorsProp : Prop := ConstructorErrors (fun _ => True)
def constructorErrorsRprop : Prop := ConstructorErrors (fun a => ReasonableAxes (endpoints a))

private theorem constructorErrorsGeneral (restrict : Axes → Prop) : ConstructorErrors restrict :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

theorem constructorErrorsProven : constructorErrorsProp := constructorErrorsGeneral _
theorem constructorErrorsRweaken : constructorErrorsProp → constructorErrorsRprop := by
  intro h
  exact ⟨h.1, fun _ _ f a x _ => h.2.1 _ _ f a x trivial,
    fun _ _ f a x s e _ => h.2.2 _ _ f a x s e trivial⟩
theorem constructorErrorsRproven : constructorErrorsRprop := constructorErrorsRweaken constructorErrorsProven

def assignedStyleProp : Prop :=
  ∀ s : AssignedStyle,
    (∃ val, m433 s = .ok val) ↔
    (∃ val, s = .assigned val ∧ m248 (fun _ => val) = val)

theorem assignedStyleProven : assignedStyleProp := by
  intro s
  cases s <;> simp [m433, m248]

def missingStyleProp : Prop :=
  ∀ s : AssignedStyle, (s = .nothing ∨ s = .unknown) →
    (∃ msg, m433 s = .error (.argumentError msg)) ∧
    (∀ call : Style → Except Lazy.Error Nat, (m249 s >>= call) = .error .argumentError)

theorem missingStyleProven : missingStyleProp := by
  intro s h
  rcases h with rfl | rfl <;> exact ⟨⟨_, rfl⟩, fun _ => rfl⟩

private def chooseIndexStyle (axs : Option Axes) : IndexStyle :=
  match axs with
  | some [_] => m262
  | _ => m263

private def IterationLaws (restrict : Axes → Prop) : Prop :=
  (∀ a : Shape.Axis, restrict [a] →
    m256 id (fun s (axs : Axes) =>
      match s, axs with
      | .linear, [first] => IndexSet.sole (m259 first)
      | _, xs => m257 xs)
      (chooseIndexStyle (some [a])) [a] = .sole a) ∧
  (∀ ax : Axes, restrict ax → ax.length ≠ 1 →
    m256 id (fun s (axs : Axes) =>
      match s, axs with
      | .linear, [first] => IndexSet.sole (m259 first)
      | _, xs => m257 xs)
      (chooseIndexStyle (some ax)) ax = .cartesian ax) ∧
  (∀ ax : Axes, restrict ax →
    m295 (fun xs : Axes => .ok (m268 xs.length)) id ax = .ok ax.length)

def iterationProp : Prop := IterationLaws (fun _ => True)
def iterationRprop : Prop := IterationLaws (fun a => ReasonableAxes (endpoints a))

theorem iterationProven : iterationProp := by
  refine ⟨fun _ _ => rfl, ?_, fun _ _ => rfl⟩
  intro ax _ h
  rcases ax with _ | ⟨a, _ | ⟨b, tail⟩⟩
  · rfl
  · exact False.elim (h rfl)
  · rfl

theorem iterationRweaken : iterationProp → iterationRprop := by
  intro h
  exact ⟨fun a _ => h.1 a trivial, fun a _ => h.2.1 a trivial, fun a _ => h.2.2 a trivial⟩
theorem iterationRproven : iterationRprop := iterationRweaken iterationProven

private def InstantiationLaws (restrict : Axes → Prop) : Prop :=
  (∀ a : Axes, restrict a →
    let bc : Broadcasted Style Unit Unit (Option Axes) := ⟨defaultStyle (.fixed 0), (), (), some a⟩
    m240 (m243 (m := Except Lazy.Error)) (m319 bc) = .ok a ∧
    ((m319 bc).axes = some a)) ∧
  (∀ a : Axes, restrict a →
    let bc : Broadcasted Style Unit Unit (Option Axes) := ⟨m49, (), (), none⟩
    m240 (m242 (fun _ => (.ok a : Except Lazy.Error Axes))) (m321 bc) = .ok a ∧
    ((m321 bc).axes = none)) ∧
  (∀ a : Axes, restrict a →
    ((Shape.m548 (m := StateT Nat (Except Lazy.Error)) a).run a.length) = .ok ((), a.length)) ∧
  (∀ (T R : Type) (f : T → R) (v : T), (m299 (f v)) = f (m299 v))

def instantiationProp : Prop := InstantiationLaws (fun _ => True)
def instantiationRprop : Prop := InstantiationLaws (fun a => ReasonableAxes (endpoints a))

theorem instantiationProven : instantiationProp :=
  ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem instantiationRweaken : instantiationProp → instantiationRprop := by
  intro h
  exact ⟨fun a _ => h.1 a trivial, fun a _ => h.2.1 a trivial,
    fun a _ => h.2.2.1 a trivial, h.2.2.2⟩

theorem instantiationRproven : instantiationRprop := instantiationRweaken instantiationProven

private def lazyEntries : List Registry.Entry := [
  reasonable (proven "constructors-failure-propagation"
    ["Broadcasted(style, ::Tuple, ::Tuple)", "Broadcasted{Style}(f, args, axes)",
     "Broadcasted{Style,Axes,F,Args}(f, args, axes)"]
    "base/broadcast.jl:175-191"
    "A tuple cannot be installed as a callable, a wrong style type is rejected, and an axes conversion error prevents installation of a typed wrapper."
    ``constructorErrorsProp ``constructorErrorsProven)
    ``constructorErrorsRprop ``constructorErrorsRweaken ``constructorErrorsRproven,
  proven "combine-styles-assignment"
    ["combine_styles(::Broadcasted)"] "base/broadcast.jl:248,433-436"
    "Value-level style combination succeeds exactly when a style is assigned to the wrapper."
    ``assignedStyleProp ``assignedStyleProven,
  proven "missing-style-rejected"
    ["BroadcastStyle(::Type{<:Broadcasted{S}}) where S<:Union{Nothing,Unknown}"]
    "base/broadcast.jl:249-250,433-436"
    "Missing or unknown styles reject lookup before a style consumer can run."
    ``missingStyleProp ``missingStyleProven,
  reasonable (proven "explicit-axis-iteration"
    ["_eachindex(::IndexLinear, ::Tuple{Any})", "IndexStyle(::Type{<:Broadcasted{<:Any,<:Tuple{Any}}})",
     "IndexStyle(::Type{<:Broadcasted{<:Any}})", "ndims(::Type{<:Broadcasted{<:Any,<:NTuple{N,Any}}})"]
    "base/broadcast.jl:255-268,295"
    "Rank-one iteration uses the original axis with its endpoints intact; other explicit ranks use Cartesian indices and report their axis count."
    ``iterationProp ``iterationProven) ``iterationRprop ``iterationRweaken ``iterationRproven,
  reasonable (proven "instantiate-bypass-axes"
    ["instantiate(x)", "instantiate(::Broadcasted{<:AbstractArrayStyle{0}})",
     "instantiate(::Broadcasted{Style{Tuple},Nothing})", "check_broadcast_shape(shp)"]
    "base/broadcast.jl:240-243,299,319-321,548"
    "Rank-zero and lazy tuple instantiation preserve axis storage while leaving axes readable; checking against no arguments has no effects."
    ``instantiationProp ``instantiationProven) ``instantiationRprop ``instantiationRweaken ``instantiationRproven]

end LazyArrays

private def shapeEntries : List Registry.Entry := [
  reasonable (proven "axes-empty-neutral"
    ["broadcast_shape(::Tuple)", "_bcs(::Tuple{}, ::Tuple{})"]
    "base/broadcast.jl:502-503,521-529"
    "An empty axis tuple is a two-sided identity for shape merging, preserving rank, endpoints, and axis types of the other input."
    ``axesNeutralProp ``axesNeutralProven) ``axesNeutralRprop ``axesNeutralRweaken ``axesNeutralRproven]

section Evaluation
open Material

def nullaryProp : Prop :=
  (∀ (F A I V R : Type) (f : F) (i : I) (read : Bool → A → I → Result V)
      (call : F → List V → Result R),
    Index.m675 read call (⟨(), f, [], ()⟩ : Expr Unit F (List A) Unit) i = call f []) ∧
  (∀ (A I V : Type) (i : I) (f : List V → V) (sample : A → I → Result V),
    m744 sample ⟨f, []⟩ i = .ok (f (m754 i))) ∧
  (∀ (F : Type) (f : F) (infer : F → JType → JType) (promote : JType → JType),
    m774 infer promote f m768 = promote (infer f (.tuple []))) ∧
  (∀ (R : Type) (f : List Int → Result R) (e : Error),
    f [] = .error e → m862 f [] = .error e)

theorem nullaryProven : nullaryProp := by
  refine ⟨?_, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ h => h⟩
  intro F A I V R f i read call
  simp [Index.m675, Index.gather, Index.m702, Index.m704, Pure.pure, Except.pure,
    Bind.bind, Except.bind]

private def ConstantIndexLaws (restrict : List Shape.Axis → Prop) : Prop :=
  ∀ (T : Type) (v : T) (a : List Shape.Axis) (i j : List Int), restrict a →
    (m922 (Index.m652 v i) = Index.m652 v j) ∧
    (m922 (Index.m654 v i) = Index.m654 v j)

def constantIndexProp : Prop := ConstantIndexLaws (fun _ => True)
def constantIndexRprop : Prop := ConstantIndexLaws (fun a => ReasonableAxes (endpoints a))

theorem constantIndexProven : constantIndexProp := fun _ _ _ _ _ _ => ⟨rfl, rfl⟩
theorem constantIndexRweaken : constantIndexProp → constantIndexRprop :=
  fun h t v a i j _ => h t v a i j trivial
theorem constantIndexRproven : constantIndexRprop := constantIndexRweaken constantIndexProven

def reservedProp : Prop :=
  ∀ (W L D R : Type) (ops : JuliaLean.base.boot.CoreOps W L) (arg : D) (w next : W) (value : R),
    m741 ops arg w ≠ some (.ok (value, next))

theorem reservedProven : reservedProp := by
  intro W L D R ops arg w next value h
  unfold m741 JuliaLean.base.boot.throwArgumentError at h
  simp only [Bind.bind, throw, throwThe, MonadExceptOf.throw] at h
  generalize JuliaLean.base.boot.ArgumentError ops
    (JuliaLean.base.boot.strV ops "broadcasting over dictionaries and `NamedTuple`s is reserved") w = built at h
  cases built with
  | none => simp [Option.bind] at h
  | some result =>
    cases result with
    | error err => simp [Option.bind] at h
    | ok pair => rcases pair with ⟨err, world⟩; simp [Option.bind] at h

private def PreprocessLaws (restrict : List Shape.Axis → Prop) : Prop :=
  (∀ (S F A : Type) (f : F) (s : S) (a : List Shape.Axis), restrict a →
    let bc : Expr S F (List A) (List Shape.Axis) := ⟨s, f, [], a⟩
    ∀ (D : Type) (preprocess : D → A → Result A) (dest : D),
      m1007 (preprocessTuple preprocess) dest bc = .ok bc) ∧
  (∀ (A : Type) (v : A) (a : List Shape.Axis), restrict a →
    m1008 (fun (_ : Unit) x => (.ok (m1002 x) : Result A))
      (fun x => .ok (Index.m672 x)) () v = .ok v)

def preprocessProp : Prop := PreprocessLaws (fun _ => True)
def preprocessRprop : Prop := PreprocessLaws (fun a => ReasonableAxes (endpoints a))

theorem preprocessProven : preprocessProp :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem preprocessRweaken : preprocessProp → preprocessRprop :=
  fun h => ⟨fun s f a fn style axs _ => h.1 s f a fn style axs trivial,
    fun t v a _ => h.2 t v a trivial⟩
theorem preprocessRproven : preprocessRprop := preprocessRweaken preprocessProven

private def ExecutionLaws (restrict : List Shape.Axis → Prop) : Prop :=
  (∀ (A : Type) (v : A) (axs : List Shape.Axis), restrict axs →
    let bc : Expr Style.AssignedStyle Unit A (List Shape.Axis) := ⟨.unknown, (), v, axs⟩
    m921 (fun x => .ok (Lazy.m319 x)) m943 bc = .error .argument) ∧
  (∀ (A : Type) (v : A) (axs : List Shape.Axis), restrict axs →
    JuliaLean.base.array.collect () (fun _ : A => Lazy.m296) (fun _ => axs.length)
      (fun _ _ trait n =>
        (.ok (match trait with | .unknown => some n) : Result (Option Nat))) v =
      .ok (some axs.length))

def executionProp : Prop := ExecutionLaws (fun _ => True)
def executionRprop : Prop := ExecutionLaws (fun a => ReasonableAxes (endpoints a))

theorem executionProven : executionProp := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem executionRweaken : executionProp → executionRprop :=
  fun h => ⟨fun t v a _ => h.1 t v a trivial, fun t v a _ => h.2 t v a trivial⟩
theorem executionRproven : executionRprop := executionRweaken executionProven

private def UnaryRange (restrict : Nat → Prop) : Prop :=
  ∀ (T Ref Step Offset : Type) (r : Range.RangeView T Ref Step Nat Offset), restrict r.len →
    let output := m859 (fun (_ : Unit) => Range.m1176) m922 () r
    output.len = r.len ∧ output.step = r.step ∧ output.ref = r.ref ∧ output.offset = r.offset

def unaryRangeProp : Prop := UnaryRange (fun _ => True)
def unaryRangeRprop : Prop := UnaryRange (fun n => ReasonableAxis 1 (Int.ofNat n))

theorem unaryRangeProven : unaryRangeProp := fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
theorem unaryRangeRweaken : unaryRangeProp → unaryRangeRprop :=
  fun h t ref s o r _ => h t ref s o r trivial
theorem unaryRangeRproven : unaryRangeRprop := unaryRangeRweaken unaryRangeProven

private def evaluationEntries : List Registry.Entry := [
  proven "nullary-evaluation"
    ["_getindex(::Tuple{}, I)", "_bc_eltypes(::Tuple{}, i)", "eltypes(::Tuple{})", "broadcast(f, x::Number...)"]
    "base/broadcast.jl:675-678,700-704,744-754,768,774-778,862"
    "An empty argument tuple calls the function without sampling operands; inference queries a zero-argument tuple rather than returning bottom, and scalar broadcast propagates the callable's exception."
    ``nullaryProp ``nullaryProven,
  reasonable (proven "constant-index-operands"
    ["_broadcast_getindex(::Ref{Type{T}}, I)", "_broadcast_getindex(::Tuple{Any}, I)"]
    "base/broadcast.jl:646-655"
    "Type references and singleton tuples supply index-independent values even when the output index changes rank."
    ``constantIndexProp ``constantIndexProven)
    ``constantIndexRprop ``constantIndexRweaken ``constantIndexRproven,
  proven "reserved-container-rejected" ["broadcastable(::Union{AbstractDict,NamedTuple})"]
    "base/broadcast.jl:736-741"
    "The reserved-container route throws before producing any broadcast argument."
    ``reservedProp ``reservedProven,
  reasonable (proven "preprocess-fixed-points"
    ["extrude(x)", "broadcast_unalias(::Nothing, src)", "preprocess_args(dest, ::Tuple{})"]
    "base/broadcast.jl:669-672,1002-1012"
    "Preprocessing without a destination preserves non-array operands, and preprocessing an empty argument tuple leaves the wrapper untouched."
    ``preprocessProp ``preprocessProven) ``preprocessRprop ``preprocessRweaken ``preprocessRproven,
  reasonable (proven "lazy-execution-routes"
    ["Base.IteratorEltype(::Type{<:Broadcasted})", "copy(::Broadcasted{<:Union{Nothing,Unknown}})"]
    "base/broadcast.jl:295-296,921,942-944; base/array.jl:771,855-861"
    "Lazy wrappers use the unknown element-type collection route with their shape rank; a wrapper without an assigned style cannot be materialized by copy."
    ``executionProp ``executionProven) ``executionRprop ``executionRweaken ``executionRproven,
  reasonable (proven "unary-range-preserves-representation"
    ["materialize(x)", "broadcasted(::DefaultArrayStyle{1}, ::typeof(+), ::AbstractRange)"]
    "base/broadcast.jl:859,921-922,1176"
    "Unary dotted plus returns a range with the original length, step, reference, and offset through materialization."
    ``unaryRangeProp ``unaryRangeProven) ``unaryRangeRprop ``unaryRangeRweaken ``unaryRangeRproven]

end Evaluation

section BitChunks
open Bits

private abbrev ChunkCheck := StateT Nat (Except Shape.Error)

private def ChunkLaws (restrict : List Shape.Axis → Prop) : Prop :=
  (∀ (A F : Type) (a : List Shape.Axis) (f : F) (args : A) (state : Nat), restrict a →
    let bc : Material.Expr Unit F A (List Shape.Axis) := ⟨(), f, args, a⟩
    (m1098 (H := Nat) (ε := Shape.Error) m1083 m1099 a bc).run state = .ok (false, state)) ∧
  (∀ (A : Type) (bad : A) (a : List Shape.Axis) (state : Nat), restrict a →
    (m1103 (H := Nat) (ε := Shape.Error) m1101 a true bad).run state = .ok (false, state) ∧
    (m1103 (H := Nat) (ε := Shape.Error) m1105 a false ()).run state = .ok (true, state)) ∧
  (∀ (A : Type) (args : List A) (a : List Shape.Axis) (state : Nat), restrict a →
    let bc : Material.Expr Unit Unit (List A) (List Shape.Axis) := ⟨(), (), args, a⟩
    (m1109 (fun (f : A → A) xs => (pure (xs.map f) : ChunkCheck (List A)))
      m1111 bc).run state = .ok (bc, state))

def chunkProp : Prop := ChunkLaws (fun _ => True)
def chunkRprop : Prop := ChunkLaws (fun a => ReasonableAxes (endpoints a))

theorem chunkProven : chunkProp := by
  refine ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => ⟨rfl, rfl⟩, ?_⟩
  intro A args a state _
  have h : args.map (@m1111 A) = args := by
    induction args with
    | nil => rfl
    | cons x xs ih => simp [m1111, ih]
  change (Except.ok ((⟨(), (), args.map (@m1111 A), a⟩ : Material.Expr Unit Unit (List A) _), state) :
    Except Shape.Error _) = .ok (⟨(), (), args, a⟩, state)
  rw [h]

theorem chunkRweaken : chunkProp → chunkRprop :=
  fun h => ⟨fun t f a fn args s _ => h.1 t f a fn args s trivial,
    fun t bad a s _ => h.2.1 t bad a s trivial, fun t args a s _ => h.2.2 t args a s trivial⟩
theorem chunkRproven : chunkRprop := chunkRweaken chunkProven

def packProp : Prop :=
  ∀ (flag : Bool) (i : Int) (state : Nat),
    let packed := m1116 (H := Nat) (ε := Shape.Error) m1113 flag ()
    let resample : ChunkCheck (UInt64 × Unit) := do
      let (word, rest) ← packed
      m1119 m1117 i word rest
    resample.run state = .ok ((if flag then UInt64.ofNat (2 ^ 64 - 1) else 0, ()), state)

theorem packProven : packProp := by
  intro flag i state
  cases flag <;> rfl

private def maskBounds (p m : List Bool) : ChunkCheck Unit :=
  if p.length = m.length then pure () else throw .boundsError

private def MaskLaws (restrict : List Bool → Prop) : Prop :=
  ∀ (p m : List Bool) (state : Nat), restrict p → restrict m →
    (p.length = m.length →
      (m1267 maskBounds p m).run state = .ok (m1261 p m, state) ∧
      (m1261 p m).parent = p ∧ (m1261 p m).mask = m) ∧
    (p.length ≠ m.length →
      (m1267 maskBounds p m).run state = .error .boundsError)

def maskProp : Prop := MaskLaws (fun _ => True)
def maskRprop : Prop := MaskLaws (fun a => ReasonableArray [(1, (a.length : Int))] a.length)

theorem maskProven : maskProp := by
  intro p m s _ _
  refine ⟨fun h => ⟨?_, rfl, rfl⟩, fun h => ?_⟩
  · unfold m1267 m1263 maskBounds
    rw [if_pos h]
    rfl
  · unfold m1267 m1263 maskBounds
    rw [if_neg h]
    rfl

theorem maskRweaken : maskProp → maskRprop := fun h p m s _ _ => h p m s trivial trivial
theorem maskRproven : maskRprop := maskRweaken maskProven

private def bitEntries : List Registry.Entry := [
  reasonable (proven "chunk-mode-route"
    ["_chunkop(f, args)", "ischunkedbroadcast(R, bc::Broadcasted, ::Nothing)",
     "ischunkedbroadcast(R, args)", "ischunkedbroadcast(R, args::Tuple{})", "liftfuncs(x)"]
    "base/broadcast.jl:1083,1098-1111"
    "An unsupported operator or trailing operand prevents chunk execution, even after a scalar argument; supported argument scanning ends successfully, and lifting preserves leaf values."
    ``chunkProp ``chunkProven) ``chunkRprop ``chunkRweaken ``chunkRproven,
  proven "chunk-scalar-packing"
    ["liftchunks(::Tuple{})", "ithchunk(i)"] "base/broadcast.jl:1113-1119"
    "A sole Boolean argument becomes one constant 64-bit word at every index; neither lifting nor indexing an empty tail adds a word."
    ``packProp ``packProven,
  reasonable (proven "bitmask-checked-construction"
    ["BitMaskedBitArray{N,M}(parent, mask)"] "base/broadcast.jl:1258-1267"
    "A checked masked vector view stores the original parent and mask when their lengths agree and rejects mismatched lengths before exposing a view."
    ``maskProp ``maskProven) ``maskRprop ``maskRweaken ``maskRproven]

end BitChunks

section DotSyntax
open Syntax

/-- Dotted lowering must preserve literal and spliced call targets, while the
colon and dotted-operator exceptions still apply to symbol call targets. -/
def dotCallsProp : Prop :=
  (∀ (isoperator : String → Bool), m1306 isoperator ":" = false ∧
    (isoperator ".+" = true → m1306 isoperator ".+" = false) ∧
    m1306 isoperator ".." = true) ∧
  (∀ (L : Type) (isoperator : String → Bool) (fn arg : L),
    let f := Value.other fn
    let a := Value.other arg
    m1304 fn = false ∧
    m1319 isoperator "call" [f, a] = .ok (.expr "call" [m1318 f, m1318 a]) ∧
    m1307 "$" [f] = false ∧
    m1319 isoperator "call" [.expr "$" [f], a] = .ok (.expr "call" [f, a])) ∧
  (∀ (L : Type) (isoperator : String → Bool) (arg : L),
    m1319 isoperator "call" [.symbol ":", .other arg] = .ok (.expr "call" [.symbol ":", .other arg]))

theorem dotCallsProven : dotCallsProp := by
  refine ⟨?_, ?_, ?_⟩
  · intro isoperator
    refine ⟨?_, ?_, ?_⟩
    · simp [m1306]
    · intro h
      simp [m1306, h]
      decide
    · simp [m1306]
  · intro L isoperator fn arg
    simp [m1304, m1307, m1318, m1319, dotSyntax, dottable, List.mapM_cons,
      Bind.bind, Except.bind, Pure.pure, Except.pure, syntaxArg]
  · intro L isoperator arg
    simp [m1319, dotSyntax, dottable, List.mapM_cons, Bind.bind, Except.bind,
      Pure.pure, Except.pure, syntaxArg]

def bindingProp : Prop :=
  ∀ (L : Type) (isoperator : String → Bool) (slot : String) (value body : L),
    let lhs := Value.symbol (Literal := L) slot
    let rhs := Value.other value
    let leaf := Value.other body
    m1309 "block" [leaf, .expr ".=" [lhs, rhs]] = .expr "block" [m1308 leaf, .expr "=" [lhs, rhs]] ∧
    m1319 isoperator "let" [.expr "=" [lhs, rhs], .expr "=" [lhs, leaf]] =
      .ok (.expr "let" [.expr "=" [lhs, rhs], .expr ".=" [lhs, leaf]])

theorem bindingProven : bindingProp := by
  intro L isoperator slot value body
  constructor
  · simp [m1309, m1308, undot]
  · have suffix : "=".endsWith "=" = true := by
      rw [String.endsWith_eq_endsWith_toSlice]
      exact String.Slice.endsWith_string_iff.mpr (by simp)
    have hPrefix : "=".startsWith "." = false := by
      apply String.startsWith_string_eq_false_iff.mpr
      decide
    simp [m1319, dotSyntax, finishDot, syntaxArg, undot, List.mapM_cons,
      Bind.bind, Except.bind, Pure.pure, Except.pure, suffix, hPrefix]

private def ArgumentFailure (restrict : List Shape.Axis → Prop) : Prop :=
  ∀ (A B F R : Type) (f : F) (first second : A) (rest : List A) (axs : List Shape.Axis)
    (convert : A → Except Lazy.Error B) (style : List B → Except Lazy.Error Style.Style)
    (invoke : Style.Style → F → List B → Except Lazy.Error R) (b : B) (e : Lazy.Error),
    restrict axs → convert first = .ok b → convert second = .error e →
    m1414 convert style invoke f first second rest = .error e

def argumentFailureProp : Prop := ArgumentFailure (fun _ => True)
def argumentFailureRprop : Prop := ArgumentFailure (fun a => ReasonableAxes (endpoints a))

theorem argumentFailureProven : argumentFailureProp := by
  intro A B F R f first second rest axs convert style invoke b e _ hfirst hsecond
  simp [m1414, hfirst, hsecond, Bind.bind, Except.bind]

theorem argumentFailureRweaken : argumentFailureProp → argumentFailureRprop :=
  fun h a b f r fn x y rest axs convert style invoke val e _ hx hy =>
    h a b f r fn x y rest axs convert style invoke val e trivial hx hy

theorem argumentFailureRproven : argumentFailureRprop := argumentFailureRweaken argumentFailureProven

private def syntaxEntries : List Registry.Entry := [
  proven "dot-call-targets"
    ["dottable(x)", "dottable(::Symbol)", "dottable(::Expr)", "__dot__(x)", "__dot__(::Expr)"]
    "base/broadcast.jl:1304-1307,1318-1327"
    "Literal and explicitly spliced callable targets stay undotted, as do colon calls and already-dotted operators."
    ``dotCallsProp ``dotCallsProven,
  proven "dot-local-bindings"
    ["undot(x)", "undot(::Expr)"] "base/broadcast.jl:1308-1317,1328-1329"
    "Dot lowering restores ordinary assignment in a let binder and keeps the body dotted; undot preserves non-expression leaves in a binding block."
    ``bindingProp ``bindingProven,
  reasonable (proven "broadcastable-argument-error-order"
    ["broadcasted(f::F, arg1, arg2, args...)"] "base/broadcast.jl:1414-1419"
    "A failed conversion of the second broadcast operand propagates before converting trailing arguments, choosing a style, or constructing a lazy expression."
    ``argumentFailureProp ``argumentFailureProven)
    ``argumentFailureRprop ``argumentFailureRweaken ``argumentFailureRproven]

end DotSyntax

def entries : List Registry.Entry :=
  styleEntries ++ shapeEntries ++ lazyEntries ++ evaluationEntries ++ bitEntries ++ syntaxEntries

end JuliaLean.base.broadcast.ExtendedContracts
