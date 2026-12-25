import JuliaLean.Proofs.base.multidimensional.except_decidability

namespace JuliaLean.Proofs.base.multidimensional
namespace Models1Group5
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5

/-- Machine-constructible tuple arity, not an arbitrary no-overflow bound on a lazy array. -/
def TupleFits {α : Type} (xs : List α) : Prop :=
  (xs.length : Int) ≤ IntTy.max .i64

/-- Mathematical representability of a stored Julia Int coordinate. -/
def IntFits (z : Int) : Prop :=
  IntTy.min .i64 ≤ z ∧ z ≤ IntTy.max .i64

def MathematicalCoords (xs : CI) : List Int := xs.map (fun x => x.val)
def InputValues (xs : List JuliaLean.base.tuple.Index) : List Int :=
  xs.map JuliaLean.base.tuple.Index.value

/-- A successful constructor preserves the mathematical coordinates. Failure is allowed
exactly when a stored coordinate cannot be represented. This specification does not call
another constructor, tuple conversion, or field-assignment model. -/
def ConstructorOutcome (values : List Int) (outcome : Result CI) : Prop :=
  match outcome with
  | .ok index => MathematicalCoords index = values
  | .error (.inexactError _) => ∃ z ∈ values, ¬IntFits z
  | .error _ => False

/-- Documented integer tuple and vararg constructors preserve all coordinates, or reject
an unrepresentable Int64 field. Bool, all ten BitInteger types, and the existing BigInt-value
interface are quantified without value restrictions. The source family also permits custom
Integer dispatch; that case is not covered.
Source: base/multidimensional.jl:75-82; doc/src/manual/arrays.md:802-820. -/
def IntegerConstructorsCorrect : Prop :=
  ∀ xs : List JuliaLean.base.tuple.Index, TupleFits xs →
    ConstructorOutcome (InputValues xs) (constructIntegers xs) ∧
    ConstructorOutcome (InputValues xs) (constructTuple xs) ∧
    ConstructorOutcome (InputValues xs) (constructVarargs xs) ∧
    ConstructorOutcome (InputValues xs) (constructSizedVarargs xs)

/-- Rank and component conditions characterize padding independently of its implementation. -/
def PaddingOutcome (rank : Int) (values : List Int) (outcome : Result CI) : Prop :=
  if (values.length : Int) > rank then
    ∃ message, outcome = .error (.argumentError message)
  else
    match outcome with
    | .ok index =>
        (index.length : Int) = rank ∧
        (∀ (k : Nat) (z : Int), values[k]? = some z → (MathematicalCoords index)[k]? = some z) ∧
        (∀ k : Nat, values.length ≤ k → k < index.length →
          (MathematicalCoords index)[k]? = some 1)
    | .error (.inexactError _) => ∃ z ∈ values, ¬IntFits z
    | .error _ => False

/-- Fixed-rank construction preserves supplied coordinates, fills missing coordinates with 1,
and rejects an overlong tuple before any coordinate conversion. Nonnegative Int rank is the
CartesianIndex type-arity invariant, not a successful-call assumption.
Source: base/multidimensional.jl:83-86; base/ntuple.jl:74-85. -/
def PaddedConstructorsCorrect : Prop :=
  ∀ (rank : I64) (xs : List JuliaLean.base.tuple.Index),
    0 ≤ rank.val → TupleFits xs →
    PaddingOutcome rank.val (InputValues xs) (constructPadded rank xs) ∧
    PaddingOutcome rank.val (InputValues xs) (constructSizedIntegers rank xs)

/-- The no-coordinate constructor has the requested valid rank and every coordinate is 1.
Source: base/multidimensional.jl:84-86. -/
def DefaultConstructorCorrect : Prop :=
  ∀ rank : I64, 0 ≤ rank.val →
    match constructDefault rank with
    | .ok index => (index.length : Int) = rank.val ∧ ∀ x ∈ index, x.val = 1
    | .error _ => False

/-- The mathematical coordinate sequence represented by a mixed argument. -/
def MixedValues : MixedArg → List Int
  | .scalar x => [x.value]
  | .cartesian index => MathematicalCoords index

/-- The flattened tuple must itself be representable by Julia's finite tuple arity.
No claim is made here for concatenations outside that existing tuple representation boundary. -/
def MixedTuplesFit (xs : List MixedArg) : Prop :=
  TupleFits xs ∧ TupleFits (xs.flatMap MixedValues)

/-- Mixed scalar and CartesianIndex construction preserves each contributed coordinate in
left-to-right order, including empty CartesianIndex arguments, or reports an unrepresentable
Int64 field. Source: base/multidimensional.jl:89-93; manual/arrays.md:802-820. -/
def MixedConstructorsCorrect : Prop :=
  ∀ xs : List MixedArg, MixedTuplesFit xs →
    ConstructorOutcome (xs.flatMap MixedValues) (constructMixed xs) ∧
    ConstructorOutcome (xs.flatMap MixedValues) (constructMixedTuple xs)

/-- Indexing returns the indicated coordinate; Int conversion errors precede tuple bounds
errors. Its expected coordinate is read from the pre-existing input value, independently of
any getindex implementation. Source: base/multidimensional.jl:105; base/tuple.jl:33-34. -/
def CoordinatesCorrect : Prop :=
  ∀ (index : CI) (i : JuliaLean.base.tuple.Index), TupleFits index →
    match coordinates index i with
    | .ok value =>
        ∃ k : Nat, (k : Int) + 1 = i.value ∧ index[k]? = some value
    | .error .boundsError =>
        IntFits i.value ∧ (i.value < 1 ∨ (index.length : Int) < i.value)
    | .error (.inexactError _) => ¬IntFits i.value
    | .error _ => False

/-- First and last coordinate indices delimit exactly the positions where coordinate lookup
succeeds, including the empty rank-zero interval.
Source: base/multidimensional.jl:105-107; base/tuple.jl:29-34. -/
def CoordinateIndexBoundsCorrect : Prop :=
  ∀ index : CI, TupleFits index →
    (firstCoordinateIndex index).val = 1 ∧
    (lastCoordinateIndex index).val = (index.length : Int) ∧
    ∀ i : I64,
      ((firstCoordinateIndex index).val ≤ i.val ∧ i.val ≤ (lastCoordinateIndex index).val) ↔
      ∃ value, coordinates index (.integer .i64 i) = .ok value

/-- A mathematical splice of the replacement coordinates into the original coordinate sequence.
The source instead updates a tuple then dispatches its constructor and flattens nested indices. -/
def ReplacementValues (index : CI) (replacement : MixedArg) (j : Int) : List Int :=
  (MathematicalCoords index).take (j - 1).toNat ++
    MixedValues replacement ++ (MathematicalCoords index).drop j.toNat

/-- Invalid replacement positions fail before converting the replacement, including arbitrarily
large BigInt-value subscripts and replacements whose scalar coordinate is out of Int64 range.
Source: base/multidimensional.jl:114; base/tuple.jl:56-65. -/
def ReplacementBoundsCorrect : Prop :=
  ∀ (index : CI) (replacement : MixedArg) (j : JuliaLean.base.tuple.Index),
    TupleFits index → TupleFits (MixedValues replacement) →
    (j.value < 1 ∨ (index.length : Int) < j.value) →
    setCoordinate index replacement j = .error .boundsError

/-- A valid replacement preserves all surrounding coordinates and splices in the replacement's
coordinates, which can change rank for a CartesianIndex replacement. Unrepresentable scalar
replacement coordinates cause InexactError. Input and resulting flattened tuple arities are
within the represented Julia tuple boundary; arbitrary replacement object dispatch is not
claimed. Source: base/multidimensional.jl:89-93,114; base/tuple.jl:44-65. -/
def ReplacementCoordinatesCorrect : Prop :=
  ∀ (index : CI) (replacement : MixedArg) (j : JuliaLean.base.tuple.Index),
    TupleFits index → TupleFits (MixedValues replacement) →
    1 ≤ j.value → j.value ≤ (index.length : Int) →
    TupleFits (ReplacementValues index replacement j.value) →
    ConstructorOutcome (ReplacementValues index replacement j.value)
      (setCoordinate index replacement j)

/-- Zero and oneunit have the original rank and contain only the corresponding identity
coordinate, including rank zero. Source: base/multidimensional.jl:120-123. -/
def CoordinateIdentitiesCorrect : Prop :=
  ∀ index : CI, TupleFits index →
    (zeroFromValue index).length = index.length ∧
    (∀ z ∈ zeroFromValue index, z.val = 0) ∧
    (oneFromValue index).length = index.length ∧
    (∀ z ∈ oneFromValue index, z.val = 1)

theorem CoordinateIdentitiesCorrect_proven : CoordinateIdentitiesCorrect := by
  intro index _
  simp only [zeroFromValue, cartesianZeroValue, cartesianZeroType,
    oneFromValue, cartesianOneValue, cartesianOneType,
    List.length_map, List.length_range, List.mem_map]
  refine ⟨trivial, ?_, trivial, ?_⟩
  · rintro z ⟨_, _, rfl⟩; decide
  · rintro z ⟨_, _, rfl⟩; decide

/-- CartesianIndex comparison is decided by its largest differing coordinate. This independent
witness characterization avoids copying reverse(tuple) and tuple comparison from the model.
Equal-rank arguments are the source method's dispatch invariant.
Source: base/multidimensional.jl:141-142. -/
def ColexicographicOrderCorrect : Prop :=
  ∀ (a b : CI), TupleFits a → a.length = b.length →
    (less a b = true ↔
      ∃ (k : Nat) (x y : I64), k < a.length ∧
        a[k]? = some x ∧ b[k]? = some y ∧ x.val < y.val ∧
        ∀ j : Nat, k < j → j < a.length → a[j]? = b[j]?)

/-- A CartesianIndex is scalar for iteration; attempting to iterate it raises ErrorException.
Source: base/multidimensional.jl:37-39,174-177. -/
def CartesianIterationRejected : Prop :=
  ∀ index : CI, TupleFits index →
    ∃ message, iterateError index = .error (.errorException message)

theorem CartesianIterationRejected_proven : CartesianIterationRejected := by
  intro index _
  exact ⟨_, rfl⟩

/-- For a fixed coordinate sequence, hashing permutes the UInt64 seed. This is an independent
structural invariant of the seeded integer hash: xor-shifts and odd multiplications are
bijective; it asserts no injectivity of coordinate hashes. No proof is supplied.
Source: base/multidimensional.jl:149-156; base/hashing.jl:53-76. -/
def HashSeedInjective : Prop :=
  ∀ index : CI, TupleFits index → ∀ a b : JInt .u64,
    hashCoordinates index a = hashCoordinates index b ↔ a = b


/-- The mathematical value of a machine product is the unique representative in the promoted
integer range congruent to the exact product modulo 2^width. This relational description does
not use the implementation's promotion casts, binop, multiplication, or wrapping helper. -/
def PromotedProduct (t : IntTy) (a : Int) (x : I64) (p : Int) : Prop :=
  IntTy.min (t.promote .i64) ≤ p ∧ p ≤ IntTy.max (t.promote .i64) ∧
  (p - a * x.val) % ((2 : Int) ^ (t.promote .i64).bits) = 0

/-- On success, every output coordinate is the mathematical promoted machine product.
InexactError requires a promoted product that cannot be stored in an Int64 coordinate. -/
def ScalingOutcome {t : IntTy} (a : JInt t) (index : CI) (outcome : Result CI) : Prop :=
  match outcome with
  | .ok result =>
      result.length = index.length ∧
      ∀ (k : Nat) (x : I64), index[k]? = some x →
        ∃ y : I64, result[k]? = some y ∧ PromotedProduct t a.val x y.val
  | .error (.inexactError _) =>
      ∃ x ∈ index, ∃ p : Int, PromotedProduct t a.val x p ∧ ¬IntFits p
  | .error _ => False

/-- Scaling on either side preserves rank and computes every coordinate modulo the promoted
machine width, then checks that the product is representable as Int64. It covers all ten
BitInteger scalar types without restricting any coordinate or product values, including
unsigned promotion of negative coordinates. Source: base/multidimensional.jl:138-139;
base/int.jl:809-822,1092-1100; manual/integers-and-floating-point-numbers.md:231-249. -/
def BitIntegerScalingCorrect : Prop :=
  ∀ (t : IntTy) (a : JInt t) (index : CI), TupleFits index →
    ScalingOutcome a index (scaleBitsLeft a index) ∧
    ScalingOutcome a index (scaleBitsRight index a)


/-- Bool multiplication preserves the original coordinate sequence at true and annihilates
every coordinate at false, retaining rank and both multiplication orders. This independent
algebraic invariant includes every machine coordinate and the zero-dimensional index.
Source: base/multidimensional.jl:138-139; base/bool.jl:6. -/
def BooleanScalingCorrect : Prop :=
  ∀ (index : CI) (scalar : Bool), TupleFits index →
    ∃ result : CI, scaleBoolLeft scalar index = .ok result ∧
      scaleBoolRight index scalar = .ok result ∧ result.length = index.length ∧
      ∀ (k : Nat) (coordinate : I64), index[k]? = some coordinate →
        ∃ value : I64, result[k]? = some value ∧
          value.val = (if scalar then 1 else 0) * coordinate.val

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5

/-- Independent representability of an integer in a requested BitInteger type.
Julia source: base/multidimensional.jl:145-145 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/multidimensional.jl:145-145 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     convert(::Type{T}, index::CartesianIndex{1}) where {T<:Number} = convert(T, index[1])
-- /Source
def ConversionValueFits (target : IntTy) (value : Int) : Prop :=
  IntTy.min target ≤ value ∧ value ≤ IntTy.max target

/-- Numeric conversions preserve the sole coordinate exactly when the target can represent it, otherwise throwing InexactError. Bool succeeds only at 0 or 1 and returns the corresponding truth value. The rank-one source dispatch domain is represented by every singleton coordinate tuple; all ten BitInteger targets and every Int64 value are included without narrowing the domain.
Julia source: base/multidimensional.jl:145-145 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/multidimensional.jl:145-145 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     convert(::Type{T}, index::CartesianIndex{1}) where {T<:Number} = convert(T, index[1])
-- /Source
def CartesianNumericConversionsCorrect : Prop :=
  (∀ (target : IntTy) (coordinate : I64),
    match convertIndexBits target [coordinate] with
    | .ok value => value.val = coordinate.val
    | .error (.inexactError _) => ¬ ConversionValueFits target coordinate.val
    | .error _ => False) ∧
  (∀ coordinate : I64,
    match convertIndexBool [coordinate] with
    | .ok value => coordinate.val = if value then 1 else 0
    | .error (.inexactError _) => coordinate.val ≠ 0 ∧ coordinate.val ≠ 1
    | .error _ => False)

/-- Mathematical representability for the supported tuple field targets, independent of the conversion implementations and isa checks.
Julia source: base/essentials.jl:659-664 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/essentials.jl:659-664 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     function cvt1(n)
--         @inline
--         Tn = fieldtype(T, n)
--         xn = getfield(x, n, #=boundscheck=#false)
--         xn isa Tn && return xn
--         return convert(Tn, xn)
-- /Source
def TupleFieldValueFits (target : TupleScalarTarget) (value : Int) : Prop :=
  match target with
  | .bits t => ConversionValueFits t value
  | .boolean => value = 0 ∨ value = 1
  | .any => True

/-- Observable result type of one converted tuple field. Any preserves the original Int64 value type; fixed BitInteger and Bool targets produce their exact requested types.
Julia source: base/essentials.jl:659-664 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/essentials.jl:659-664 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     function cvt1(n)
--         @inline
--         Tn = fieldtype(T, n)
--         xn = getfield(x, n, #=boundscheck=#false)
--         xn isa Tn && return xn
--         return convert(Tn, xn)
-- /Source
def TupleFieldHasOutputType (target : TupleScalarTarget)
    (value : JuliaLean.base.tuple.Index) : Prop :=
  match target, value with
  | .bits requested, .integer actual _ => actual = requested
  | .boolean, .bool _ => True
  | .any, .integer actual _ => actual = .i64
  | _, _ => False

/-- Target tuple types must have constructible finite arity. This is a type-representation invariant, not a restriction on conversion success or coordinate values.
Julia source: base/essentials.jl:653-667 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/essentials.jl:653-667 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- function convert(::Type{T}, x::NTuple{N,Any}) where {N, T<:Tuple}
--     # First see if there could be any conversion of the input type that'd be a subtype of the output.
--     # If not, we'll throw an explicit MethodError (otherwise, it might throw a typeassert).
--     if typeintersect(NTuple{N,Any}, T) === Union{}
--         _tuple_error(T, x)
--     end
--     function cvt1(n)
--         @inline
--         Tn = fieldtype(T, n)
--         xn = getfield(x, n, #=boundscheck=#false)
--         xn isa Tn && return xn
--         return convert(Tn, xn)
--     end
--     return ntuple(cvt1, Val(N))::NTuple{N,Any}
-- end
-- /Source
def TupleTargetArityFits : TupleTarget64 → Prop
  | .tuple => True
  | .fixed fields => (fields.length : Int) ≤ IntTy.max .i64

/-- Independent fixed-tuple outcome: incompatible arity is MethodError before any component conversion; otherwise a successful result preserves ordered mathematical values and exact field types, while InexactError requires an unrepresentable corresponding input field. The expected answer uses positional observations and representability, not the implementation's zip/map or conversion body.
Julia source: base/essentials.jl:653-667 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/essentials.jl:653-667 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- function convert(::Type{T}, x::NTuple{N,Any}) where {N, T<:Tuple}
--     # First see if there could be any conversion of the input type that'd be a subtype of the output.
--     # If not, we'll throw an explicit MethodError (otherwise, it might throw a typeassert).
--     if typeintersect(NTuple{N,Any}, T) === Union{}
--         _tuple_error(T, x)
--     end
--     function cvt1(n)
--         @inline
--         Tn = fieldtype(T, n)
--         xn = getfield(x, n, #=boundscheck=#false)
--         xn isa Tn && return xn
--         return convert(Tn, xn)
--     end
--     return ntuple(cvt1, Val(N))::NTuple{N,Any}
-- end
-- /Source
def TupleFixedConversionOutcome (fields : List TupleScalarTarget) (index : CI)
    (outcome : Result (List JuliaLean.base.tuple.Index)) : Prop :=
  if fields.length ≠ index.length then
    outcome = .error (.methodError "convert")
  else
    match outcome with
    | .ok values =>
        values.map JuliaLean.base.tuple.Index.value = index.map (fun x => x.val) ∧
        ∀ (position : Nat) (field : TupleScalarTarget), fields[position]? = some field →
          ∃ value : JuliaLean.base.tuple.Index,
            values[position]? = some value ∧ TupleFieldHasOutputType field value
    | .error (.inexactError _) =>
        ∃ (position : Nat) (field : TupleScalarTarget) (coordinate : I64),
          fields[position]? = some field ∧ index[position]? = some coordinate ∧
            ¬ TupleFieldValueFits field coordinate.val
    | .error _ => False

/-- Tuple conversion preserves each coordinate and its requested type, with arity errors preceding scalar conversion errors. Tuple itself preserves all original Int64 field types. Includes rank zero, heterogeneous fields, every machine-sized tuple arity and all Int64 values; abstract/custom/Vararg target families remain a separately documented unclosed domain.
Julia source: base/multidimensional.jl:146-146 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/multidimensional.jl:146-146 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     convert(::Type{T}, index::CartesianIndex) where {T<:Tuple} = convert(T, index.I)
-- /Source
def CartesianTupleConversionsCorrect : Prop :=
  ∀ (target : TupleTarget64) (index : CI),
    TupleTargetArityFits target → (index.length : Int) ≤ IntTy.max .i64 →
    match target with
    | .fixed fields => TupleFixedConversionOutcome fields index (convertIndexTuple target index)
    | .tuple =>
      match convertIndexTuple target index with
      | .ok values =>
          values.map JuliaLean.base.tuple.Index.value = index.map (fun x => x.val) ∧
            ∀ value ∈ values, TupleFieldHasOutputType .any value
      | .error _ => False

/-- Concrete CartesianIndex element-type contract stated through coordinate inhabitation. Bottom means every value of the type has no components; Int64 means every Int64 value can occur as one of its components. This expected answer does not repeat the implementation's rank-zero conditional. All constructible fully known nonnegative type ranks are included; UnionAll and invalid rank metadata remain unclosed.
Julia source: base/multidimensional.jl:109-109 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/multidimensional.jl:109-109 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     eltype(::Type{T}) where {T<:CartesianIndex} = eltype(fieldtype(T, :I))
-- /Source
def ConcreteCartesianEltypeCorrect : Prop :=
  ∀ rank : Nat, (rank : Int) ≤ IntTy.max .i64 →
    (cartesianEltypeKnown rank = .bottom ↔
      ∀ index : CI, index.length = rank → index = []) ∧
    (cartesianEltypeKnown rank = .atom "Int64" ↔
      ∀ coordinate : I64, ∃ index : CI, index.length = rank ∧ coordinate ∈ index)

theorem ConcreteCartesianEltypeCorrect_proven : ConcreteCartesianEltypeCorrect := by
  intro rank _
  unfold cartesianEltypeKnown concreteInt64TupleEltype concreteIndexFieldI
  by_cases h : rank = 0
  · subst h
    simp only [↓reduceIte]
    refine ⟨?_, ?_⟩
    · exact ⟨fun _ index hlen => List.eq_nil_of_length_eq_zero hlen, fun _ => trivial⟩
    · constructor
      · intro h; cases h
      · intro H
        obtain ⟨index, hlen, hmem⟩ := H (int 0)
        rw [List.eq_nil_of_length_eq_zero hlen] at hmem
        cases hmem
  · simp only [h, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · constructor
      · intro h'; cases h'
      · intro H
        have h1 := H (List.replicate rank (int 0)) (List.length_replicate ..)
        have h2 := congrArg List.length h1
        rw [List.length_replicate, List.length_nil] at h2
        exact False.elim (h h2)
    · refine ⟨fun _ coordinate => ⟨List.replicate rank coordinate, List.length_replicate .., ?_⟩, fun _ => trivial⟩
      exact List.mem_replicate.mpr ⟨h, rfl⟩


open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies

/-- The represented built-in region domain. Only the tuple rank is machine-bounded;
component cardinalities and their product are mathematical and unrestricted. Custom
OrdinalRange subtypes and nonstandard range axes are outside this tagged boundary. -/
def RegionDomain (region : Region64) : Prop :=
  TupleFits region ∧ ∀ axis ∈ region, RangeConstructible axis

/-- Exact mathematical count of a directed integer progression. -/
def ProgressionCount (start stride stop : Int) : Nat :=
  if (0 < stride ∧ start ≤ stop) ∨ (stride < 0 ∧ stop ≤ start) then
    (stop - start).natAbs / stride.natAbs + 1
  else 0

/-- Independent endpoint geometry of the normalized integer progression.
The last endpoint is the final member when nonempty and the adjacent excluded integer
when empty. No range constructor, stop-normalization model, or wrapping model is called. -/
def NormalizedProgression (start stride stop : Int) (axis : OrdinalRange64) : Prop :=
  let n := ProgressionCount start stride stop
  (rangeFirst axis).val = start ∧ (rangeStep axis).val = stride ∧
  rangeCardinality axis = n ∧
  (if n = 0 then (rangeLast axis).val = start - (if 0 < stride then 1 else -1)
   else (rangeLast axis).val = start + ((n - 1 : Nat) : Int) * stride)

/-- A mathematical mixed-radix position in a rectangle, with the first coordinate fastest.
Only specifications use this relation; no model enumerates a lazy range into a Lean list. -/
def RegionPosition : Region64 → CI → Nat → Prop
  | [], [], n => n = 0
  | axis :: axes, coordinate :: coordinates, n =>
      ∃ digit tailPosition : Nat,
        digit < rangeCardinality axis ∧
        coordinate.val = (rangeFirst axis).val + (digit : Int) * (rangeStep axis).val ∧
        RegionPosition axes coordinates tailPosition ∧
        n = digit + rangeCardinality axis * tailPosition
  | _, _, _ => False

/-- Exact cardinality of the mathematical rectangle, including rank-zero cardinality 1. -/
def RegionCardinality (region : Region64) : Nat :=
  (region.map rangeCardinality).prod

/-- A CartesianIndex size tuple produces one-based unit axes whose cardinalities are the
nonnegative parts of the supplied machine dimensions. Rank zero is included. No condition
bounds the product of the dimensions. Source: base/multidimensional.jl:213-249,304-311. -/
def RegionFromIndexCorrect : Prop :=
  ∀ dimensions : CI, TupleFits dimensions →
    match regionFromIndex dimensions with
    | .ok region =>
        RegionDomain region ∧ region.length = dimensions.length ∧
        ∀ (k : Nat) (dimension : I64), dimensions[k]? = some dimension →
          ∃ stop : I64,
            region[k]? = some (.oneTo ⟨stop⟩) ∧ stop.val = max 0 dimension.val ∧
            (regionFirst region)[k]? = some (int 1) ∧
            (regionLast region)[k]? = some stop ∧
            (regionStep region)[k]? = some (int 1)
    | .error _ => False

/-- Colon construction yields the full rectangular product of the inclusive per-coordinate
intervals, including empty intervals and all Int64 endpoint values. The range type remains
UnitRange rather than being silently changed to OneTo or StepRange.
Source: base/multidimensional.jl:324-351; base/range.jl:428-441. -/
def ColonRegionCorrect : Prop :=
  ∀ (lo hi : CI), TupleFits lo → lo.length = hi.length →
    match colonRegion lo hi with
    | .ok region =>
        RegionDomain region ∧ region.length = lo.length ∧
        ∀ (k : Nat) (a b : I64), lo[k]? = some a → hi[k]? = some b →
          ∃ raw : JuliaLean.base.range.UnitRange I64,
            region[k]? = some (.unit raw) ∧
            NormalizedProgression a.val 1 b.val (.unit raw) ∧
            (regionFirst region)[k]? = some a ∧
            (regionLast region)[k]? = some raw.stop ∧
            (regionStep region)[k]? = some (int 1)
    | .error _ => False

/-- A zero component of the explicit Cartesian stride raises ArgumentError, even when that
component would describe an empty or singleton interval. With nonzero strides, every output
axis has exactly the mathematical progression and retains StepRange type.
Source: base/multidimensional.jl:324-353; base/range.jl:344-398. -/
def SteppedColonRegionCorrect : Prop :=
  ∀ (lo strides hi : CI), TupleFits lo →
    lo.length = strides.length → lo.length = hi.length →
    if strides.any (fun s => s.val == 0) then
      ∃ message, steppedColonRegion lo strides hi = .error (.jl (.argumentError message))
    else
      match steppedColonRegion lo strides hi with
      | .ok region =>
          RegionDomain region ∧ region.length = lo.length ∧
          ∀ (k : Nat) (a s b : I64), lo[k]? = some a → strides[k]? = some s → hi[k]? = some b →
            ∃ raw : JuliaLean.base.range.StepRange I64 I64,
              region[k]? = some (.stepped raw) ∧
              NormalizedProgression a.val s.val b.val (.stepped raw) ∧
              (regionFirst region)[k]? = some a ∧
              (regionLast region)[k]? = some raw.stop ∧
              (regionStep region)[k]? = some s
      | .error _ => False

/-- Region membership is exactly membership in the independently defined mathematical
rectangle. The mixed-radix witness enforces all coordinates jointly and preserves wrong-rank
false, empty products, and the singleton rank-zero product.
Source: base/multidimensional.jl:216-225,505-506. -/
def RegionMembershipCorrect : Prop :=
  ∀ (region : Region64) (index : CI), RegionDomain region → TupleFits index →
    ∃ answer : Bool, regionContains index region = .ok answer ∧
      (answer = true ↔ ∃ position : Nat, RegionPosition region index position)

/-- The generic CartesianIndex-state iterator starts at mathematical position zero and returns
nothing exactly for an empty rectangle. The public 0D dispatch is separately the existing Bool
state method at line 486; this statement names the generic source method's CI-state closure.
Source: base/multidimensional.jl:216-225,445-451. -/
def StoredIterationFirstCorrect : Prop :=
  ∀ region : Region64, RegionDomain region →
    match iterateStoredFirst region with
    | .ok none => RegionCardinality region = 0
    | .ok (some (index, state)) => state = index ∧ RegionPosition region index 0
    | .error _ => False

/-- Given a valid mathematical iterator state, the next generic iteration is the next
column-major point, or terminates immediately after the final point. The state validity
premise is the iteration protocol's representation invariant, not a correctness law about
an earlier model call. There is no bound on the number of represented points.
Source: base/multidimensional.jl:216-225,452-483. -/
def StoredIterationNextCorrect : Prop :=
  ∀ (region : Region64) (state : CI) (position : Nat),
    RegionDomain region → RegionPosition region state position →
    match iterateStoredNext region state with
    | .ok none => position + 1 = RegionCardinality region
    | .ok (some (index, nextState)) =>
        nextState = index ∧ RegionPosition region index (position + 1)
    | .error _ => False

/-- Generic reverse iteration starts at the last mathematical column-major point and returns
nothing precisely for an empty rectangle. Public rank-zero Bool state dispatch remains the
separate source method at 610. Source: base/multidimensional.jl:572-578. -/
def StoredReverseFirstCorrect : Prop :=
  ∀ region : Region64, RegionDomain region →
    match reverseStoredFirst region with
    | .ok none => RegionCardinality region = 0
    | .ok (some (index, state)) =>
        state = index ∧ 0 < RegionCardinality region ∧
        RegionPosition region index (RegionCardinality region - 1)
    | .error _ => False

/-- Generic reverse iteration visits the immediately preceding mathematical point and
terminates at position zero. Source: base/multidimensional.jl:579-607. -/
def StoredReverseNextCorrect : Prop :=
  ∀ (region : Region64) (state : CI) (position : Nat),
    RegionDomain region → RegionPosition region state position →
    match reverseStoredNext region state with
    | .ok none => position = 0
    | .ok (some (index, nextState)) =>
        nextState = index ∧ 0 < position ∧ RegionPosition region index (position - 1)
    | .error _ => False

/-- A represented range's signed machine count. Ordinary UnitRange and StepRange lengths
are congruent to their mathematical cardinalities. An unchecked OneTo keeps its actual stop,
including negative values reachable through axes of a huge range. -/
def MachineAxisCount (axis : OrdinalRange64) (count : I64) : Prop :=
  match axis with
  | .oneTo raw => count = raw.stop
  | .unit _ | .stepped _ =>
      (count.val - (rangeCardinality axis : Int)) % ((2 : Int) ^ 64) = 0

/-- Sizes report the signed machine count of each stored axis, retaining overflow rather
than adding a no-overflow precondition or silently using an unbounded Nat length.
Source: base/multidimensional.jl:488; base/range.jl:794-830. -/
def RegionSizeCorrect : Prop :=
  ∀ region : Region64, RegionDomain region →
    match regionSize region with
    | .ok dimensions =>
        dimensions.length = region.length ∧
        ∀ (k : Nat) (axis : OrdinalRange64), region[k]? = some axis →
          ∃ dimension : I64, dimensions[k]? = some dimension ∧ MachineAxisCount axis dimension
    | .error _ => False

/-- The observed first and last points bracket the entire nonempty mathematical rectangle;
coordinatewise differences equal (cardinality−1) times the reported stride. Every input,
including empty rectangles, retains its full rank. Singleton/empty-axis strides are
additionally checked by the constructor geometry properties when the source stride is given.
Source: base/multidimensional.jl:491-494; documented rectangle at 216-225. -/
def RegionEndpointGeometry : Prop :=
  ∀ region : Region64, RegionDomain region →
    (regionFirst region).length = region.length ∧
    (regionLast region).length = region.length ∧
    (regionStep region).length = region.length ∧
    (0 < RegionCardinality region →
      RegionPosition region (regionFirst region) 0 ∧
      RegionPosition region (regionLast region) (RegionCardinality region - 1)) ∧
    ∀ (k : Nat) (axis : OrdinalRange64) (a b s : I64),
      region[k]? = some axis → (regionFirst region)[k]? = some a →
      (regionLast region)[k]? = some b → (regionStep region)[k]? = some s →
      s.val ≠ 0 ∧
      (0 < rangeCardinality axis →
        b.val - a.val = ((rangeCardinality axis - 1 : Nat) : Int) * s.val)

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5

/-- The exact constructor length/offset checks plus the same CartesianIndex{N} field ranks and finite Int64 tuple arity. No restriction on coordinates, stride values, or arithmetic overflow is imposed. The range is lazy, so no length-times-rank allocation bound is added.
Julia source: base/range.jl:534-544 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/range.jl:534-544 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--         if T <: Integer && !isinteger(ref + step)
--             throw(ArgumentError("StepRangeLen{<:Integer} cannot have non-integer step"))
--         end
--         len = convert(L, len)
--         len >= zero(len) || throw(ArgumentError("length cannot be negative, got $len"))
--         offset = convert(L, offset)
--         L1 = oneunit(typeof(len))
--         L1 <= offset <= max(L1, len) || throw(ArgumentError("StepRangeLen: offset must be in [1,$len], got $offset"))
--         return new(ref, step, len, offset)
--     end
-- end
-- /Source
def CartesianLineConstructible (r : CartesianStepRange64) : Prop :=
  0 ≤ r.len.val ∧ 1 ≤ r.offset.val ∧ r.offset.val ≤ max 1 r.len.val ∧
    r.ref.length = r.step.length ∧ (r.ref.length : Int) ≤ IntTy.max .i64

/-- Mathematical signed residue for an Int64 coordinate. This specification uses unbounded integer arithmetic only in the property and never calls a JInt/model arithmetic operation. It describes documented modular machine arithmetic, including every overflow. Documentation: doc/src/manual/integers-and-floating-point-numbers.md:231-249.
Julia source: base/int.jl:86-89 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/int.jl:86-89 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- (-)(x::BitInteger)                    = neg_int(x)
-- (-)(x::T, y::T) where {T<:BitInteger} = sub_int(x, y)
-- (+)(x::T, y::T) where {T<:BitInteger} = add_int(x, y)
-- (*)(x::T, y::T) where {T<:BitInteger} = mul_int(x, y)
-- /Source
def lineSignedResidue (z : Int) : Int :=
  (z + (2 : Int)^63) % ((2 : Int)^64) - (2 : Int)^63

/-- Independent indexed sequence of mathematical coordinate values, using one final signed residue per coordinate. It does not call unsafeAt, indexAt, first/last, scalar range construction, findfirst, or membership. Nested wrapping subtraction, multiplication and addition agree with this single residue as arithmetic modulo 2^64.
Julia source: base/range.jl:986-989 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/range.jl:986-989 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- function unsafe_getindex(r::StepRangeLen{T}, i::Integer) where T
--     u = oftype(r.offset, i) - r.offset
--     convert(T, (r.ref + u*r.step))
-- end
-- /Source
def lineMathematicalValue (r : CartesianStepRange64) (n : Int) : List Int :=
  List.zipWith (fun reference stride =>
    lineSignedResidue (reference.val + (n - r.offset.val) * stride.val)) r.ref r.step

/-- Unproved membership contract for the closed same-rank StepRangeLen specialization. A valid line must return a Bool agreeing with existence of an indexed point in its mathematical modular sequence. Exceptions do not satisfy the promised predicate. The domain includes zero length, rank zero, all valid reference offsets, zero/negative strides, and every Int64 coordinate; no monotonicity or no-overflow premise is assumed. Source scalar findfirst or endpoint normalization can therefore falsify this statement. This is .todo, not a Julia bug claim.
Julia source: base/multidimensional.jl:193-208 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/multidimensional.jl:193-208 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     function Base.in(x::CartesianIndex{N}, r::AbstractRange{CartesianIndex{N}}) where {N}
--         isempty(r) && return false
--         f, st, l = first(r), step(r), last(r)
--         # The n-th element of the range is a CartesianIndex
--         # whose elements are the n-th along each dimension
--         # Find the first dimension along which the index is changing,
--         # so that n may be uniquely determined
--         for i in 1:N
--             iszero(st[i]) && continue
--             n = findfirst(==(x[i]), f[i]:st[i]:l[i])
--             isnothing(n) && return false
--             return r[n] == x
--         end
--         # if the step is zero, the elements are identical, so compare with the first
--         return x == f
--     end
-- /Source
def lineMembershipSpec : Prop :=
  ∀ (x : CI) (r : CartesianStepRange64), CartesianLineConstructible r →
    x.length = r.ref.length →
    match lineContains x r with
    | .ok answer =>
        answer = true ↔ ∃ n : Int, 1 ≤ n ∧ n ≤ r.len.val ∧
          x.map (fun coordinate => coordinate.val) = lineMathematicalValue r n
    | .error _ => False


open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.promotion

/-- Mathematical representational capability order for the supported range families: OneTo fixes both origin and stride, UnitRange permits arbitrary origin, and StepRange permits arbitrary origin and nonzero stride. This is an independent specification relation, not a model promotion dispatch or a numerical range containment test.
Julia source: base/range.jl:306-311 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/range.jl:306-311 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     AbstractUnitRange{T} <: OrdinalRange{T, T}
-- 
-- Supertype for ranges with a step size of [`oneunit(T)`](@ref) with elements of type `T`.
-- [`UnitRange`](@ref) and other types are subtypes of this.
-- """
-- abstract type AbstractUnitRange{T} <: OrdinalRange{T,T} end
-- /Source
-- Source: base/range.jl:314-321 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     StepRange{T, S} <: OrdinalRange{T, S}
-- 
-- Ranges with elements of type `T` with spacing of type `S`. The step
-- between each element is constant, and the range is defined in terms
-- of a `start` and `stop` of type `T` and a `step` of type `S`. Neither
-- `T` nor `S` should be floating point types. The syntax `a:b:c` with `b != 0`
-- and `a`, `b`, and `c` all integers creates a `StepRange`.
-- 
-- /Source
-- Source: base/range.jl:479-485 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     Base.OneTo(n)
-- 
-- Define an `AbstractUnitRange` that behaves like `1:n`, with the added
-- distinction that the lower limit is guaranteed (by the type system) to
-- be 1.
-- """
-- struct OneTo{T<:Integer} <: AbstractOneTo{T}
-- /Source
def PromotionRangeFits (source target : RangeType64) : Prop :=
  match source, target with
  | .oneTo, _ => True
  | .unitRange, .unitRange | .unitRange, .stepRange => True
  | .stepRange, .stepRange => True
  | _, _ => False

/-- An independent least-upper-bound contract for a promoted container type. It can detect either a too-restrictive result or unnecessary loss of OneTo/UnitRange structure, without repeating the source branch table.
Julia source: base/range.jl:1330-1337 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/range.jl:1330-1337 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- # promote eltype if at least one container wouldn't change, otherwise join container types.
-- el_same(::Type{T}, a::Type{<:AbstractArray{T,n}}, b::Type{<:AbstractArray{T,n}}) where {T,n}   = a # we assume a === b
-- el_same(::Type{T}, a::Type{<:AbstractArray{T,n}}, b::Type{<:AbstractArray{S,n}}) where {T,S,n} = a
-- el_same(::Type{T}, a::Type{<:AbstractArray{S,n}}, b::Type{<:AbstractArray{T,n}}) where {T,S,n} = b
-- el_same(::Type, a, b) = promote_typejoin(a, b)
-- 
-- promote_rule(a::Type{UnitRange{T1}}, b::Type{UnitRange{T2}}) where {T1,T2} =
--     el_same(promote_type(T1, T2), a, b)
-- /Source
-- Source: base/range.jl:1341-1350 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- promote_rule(a::Type{OneTo{T1}}, b::Type{OneTo{T2}}) where {T1,T2} =
--     el_same(promote_type(T1, T2), a, b)
-- OneTo{T}(r::OneTo{T}) where {T<:Integer} = r
-- OneTo{T}(r::OneTo) where {T<:Integer} = OneTo{T}(r.stop)
-- 
-- promote_rule(a::Type{OneTo{T1}}, ::Type{UR}) where {T1,UR<:AbstractUnitRange} =
--     promote_rule(UnitRange{T1}, UR)
-- 
-- promote_rule(a::Type{UnitRange{T1}}, ::Type{UR}) where {T1,UR<:AbstractUnitRange} =
--     promote_rule(a, UnitRange{eltype(UR)})
-- /Source
-- Source: base/range.jl:1361-1371 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- function promote_rule(::Type{StepRange{T1a,T1b}}, ::Type{StepRange{T2a,T2b}}) where {T1a,T1b,T2a,T2b}
--     Tb = promote_type(T1b, T2b)
--     # el_same only operates on array element type, so just promote second type parameter
--     el_same(promote_type(T1a, T2a), StepRange{T1a,Tb}, StepRange{T2a,Tb})
-- end
-- StepRange{T1,T2}(r::StepRange{T1,T2}) where {T1,T2} = r
-- StepRange{T}(r::StepRange{T}) where {T} = r
-- StepRange(r::StepRange) = r
-- 
-- promote_rule(a::Type{StepRange{T1a,T1b}}, ::Type{UR}) where {T1a,T1b,UR<:AbstractUnitRange} =
--     promote_rule(a, StepRange{eltype(UR), eltype(UR)})
-- /Source
def PromotionRangeLeast (left right result : RangeType64) : Prop :=
  PromotionRangeFits left result ∧ PromotionRangeFits right result ∧
    ∀ candidate, PromotionRangeFits left candidate → PromotionRangeFits right candidate →
      PromotionRangeFits result candidate

/-- Observe a resulting range type by its nominal constructor and exact Int64 type parameters. This specification independently inspects PType fields, rather than calling the model type encoder.
Julia source: base/range.jl:339-342 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/range.jl:339-342 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- struct StepRange{T,S} <: OrdinalRange{T,S}
--     start::T
--     step::S
--     stop::T
-- /Source
-- Source: base/range.jl:425-429 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- struct UnitRange{T<:Real} <: AbstractUnitRange{T}
--     start::T
--     stop::T
--     UnitRange{T}(start::T, stop::T) where {T<:Real} = new(start, unitrange_last(start, stop))
-- end
-- /Source
-- Source: base/range.jl:485-486 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- struct OneTo{T<:Integer} <: AbstractOneTo{T}
--     stop::T # invariant: stop >= zero(stop)
-- /Source
def PromotionRangeIdentity (tag : RangeType64) (value : PType) : Prop :=
  match value with
  | .data name wrapper parameters _ =>
      name.module = "Base" ∧
      match tag with
      | .oneTo => name.name = "OneTo" ∧ wrapper = "OneTo" ∧
          parameters = [primitivePType (.int .i64)]
      | .unitRange => name.name = "UnitRange" ∧ wrapper = "UnitRange" ∧
          parameters = [primitivePType (.int .i64)]
      | .stepRange => name.name = "StepRange" ∧ wrapper = "StepRange" ∧
          parameters = [primitivePType (.int .i64), primitivePType (.int .i64)]
  | _ => False

/-- Observe the fixed tuple output independently: exact Core.Tuple identity, unchanged rank, and the same promoted range identity at every field. The successful domain requires positive rank, so this observation cannot vacuously erase the promoted tag.
Julia source: base/indices.jl:492-495 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/indices.jl:492-495 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- function indices_promote_type(::Type{Tuple{R1,Vararg{R1,N}}}, ::Type{Tuple{R2,Vararg{R2,N}}}) where {R1,R2,N}
--     R = promote_type(R1, R2)
--     return Tuple{R, Vararg{R, N}}
-- end
-- /Source
def PromotionTupleIdentity (rank : Nat) (tag : RangeType64) (value : PType) : Prop :=
  match value with
  | .data name wrapper parameters _ =>
      name.module = "Core" ∧ name.name = "Tuple" ∧ wrapper = "Tuple" ∧
      parameters.length = rank ∧ ∀ parameter ∈ parameters, PromotionRangeIdentity tag parameter
  | _ => False

/-- Observe the CartesianIndex array element type independently of the model metadata constructor.
Julia source: base/multidimensional.jl:75-78 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/multidimensional.jl:75-78 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     struct CartesianIndex{N} <: AbstractCartesianIndex{N}
--         I::NTuple{N,Int}
--         CartesianIndex{N}(index::NTuple{N,Integer}) where {N} = new(index)
--     end
-- /Source
def PromotionElementIdentity (rank : Nat) (value : PType) : Prop :=
  match value with
  | .data name wrapper parameters _ =>
      name.module = "Base.IteratorsMD" ∧ name.name = "CartesianIndex" ∧
      wrapper = "CartesianIndex" ∧ parameters = [.parameter (toString rank)]
  | _ => False

/-- Observe the promoted CartesianIndices type, both parameters, and its AbstractArray element/rank metadata. No expected constructor body or result-producing promotion function appears here.
Julia source: base/multidimensional.jl:294-296 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/multidimensional.jl:294-296 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     struct CartesianIndices{N,R<:NTuple{N,OrdinalRangeInt}} <: AbstractArray{CartesianIndex{N},N}
--         indices::R
--     end
-- /Source
def PromotionCartesianIdentity (rank : Nat) (tag : RangeType64) (value : PType) : Prop :=
  match value with
  | .data name wrapper [.parameter observedRank, fields]
      (some (.data parentName parentWrapper [element, .parameter parentRank] _)) =>
      name.module = "Base.IteratorsMD" ∧ name.name = "CartesianIndices" ∧
      wrapper = "CartesianIndices" ∧ observedRank = toString rank ∧
      PromotionTupleIdentity rank tag fields ∧
      parentName.module = "Core" ∧ parentName.name = "AbstractArray" ∧
      parentWrapper = "AbstractArray" ∧ parentRank = toString rank ∧
      PromotionElementIdentity rank element
  | _ => False

/-- The actual selected-method type invariants: both fixed range-field tuples have the same explicit rank, and that nonnegative tuple arity is machine constructible. Empty and heterogeneous tuples are included; no range-value, cardinality, stride-value or no-overflow restriction is relevant to this type-level call.
Julia source: base/multidimensional.jl:355-356 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/multidimensional.jl:355-356 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     promote_rule(::Type{CartesianIndices{N,R1}}, ::Type{CartesianIndices{N,R2}}) where {N,R1,R2} =
--         CartesianIndices{N,Base.indices_promote_type(R1,R2)}
-- /Source
def CartesianPromotionDomain (rank : Nat) (left right : List RangeType64) : Prop :=
  (rank : Int) ≤ IntTy.max .i64 ∧ left.length = rank ∧ right.length = rank

/-- The dependency can match only nonempty tuples with one identical declared field type repeated throughout each input. This specification describes the input type domain directly, without calling the implementation parser.
Julia source: base/indices.jl:492-495 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/indices.jl:492-495 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- function indices_promote_type(::Type{Tuple{R1,Vararg{R1,N}}}, ::Type{Tuple{R2,Vararg{R2,N}}}) where {R1,R2,N}
--     R = promote_type(R1, R2)
--     return Tuple{R, Vararg{R, N}}
-- end
-- /Source
def CartesianPromotionHomogeneous (rank : Nat) (left right : List RangeType64) : Prop :=
  0 < rank ∧ ∃ leftTag rightTag,
    left = List.replicate rank leftTag ∧ right = List.replicate rank rightTag

/-- Independent total outcome contract. Success retains exact rank and nominal array/tuple/Int64 metadata, and chooses the least container family capable of representing both homogeneous inputs. Failure occurs exactly when the source tuple dispatch cannot match and preserves MethodError with both original argument types. This property concerns the selected equal-N promote_rule method, not outer promote_type same-type short-circuiting.
Julia source: base/multidimensional.jl:355-356 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/multidimensional.jl:355-356 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     promote_rule(::Type{CartesianIndices{N,R1}}, ::Type{CartesianIndices{N,R2}}) where {N,R1,R2} =
--         CartesianIndices{N,Base.indices_promote_type(R1,R2)}
-- /Source
-- Source: base/indices.jl:492-495 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- function indices_promote_type(::Type{Tuple{R1,Vararg{R1,N}}}, ::Type{Tuple{R2,Vararg{R2,N}}}) where {R1,R2,N}
--     R = promote_type(R1, R2)
--     return Tuple{R, Vararg{R, N}}
-- end
-- /Source
def CartesianPromotionOutcome (rank : Nat) (left right : List RangeType64)
    (result : Except (JuliaLean.base.indices.MethodError PType) PType) : Prop :=
  match result with
  | .ok promoted =>
      0 < rank ∧ ∃ leftTag rightTag outputTag,
        left = List.replicate rank leftTag ∧ right = List.replicate rank rightTag ∧
        PromotionRangeLeast leftTag rightTag outputTag ∧
        PromotionCartesianIdentity rank outputTag promoted
  | .error error =>
      ¬ CartesianPromotionHomogeneous rank left right ∧
      error.fn = "indices_promote_type" ∧
      error.args = [.value (PromotionMetadata.rangeTupleType left),
        .value (PromotionMetadata.rangeTupleType right)]

/-- Contract for the usable built-in specialization of the assigned source355 method. Quantification covers all supported fixed tuple type shapes of every constructible rank, including rank zero, both heterogeneous orders, and every pair of homogeneous range families. The generic method remains partial for custom/abstract field types.
Julia source: base/multidimensional.jl:355-356 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/multidimensional.jl:355-356 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     promote_rule(::Type{CartesianIndices{N,R1}}, ::Type{CartesianIndices{N,R2}}) where {N,R1,R2} =
--         CartesianIndices{N,Base.indices_promote_type(R1,R2)}
-- /Source
def CartesianPromotionCorrect : Prop :=
  ∀ (rank : Nat) (left right : List RangeType64), CartesianPromotionDomain rank left right →
    CartesianPromotionOutcome rank left right (promoteRegionType64 rank left right)

end Models1Group5
end JuliaLean.Proofs.base.multidimensional
