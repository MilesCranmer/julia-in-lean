import JuliaLean.Proofs.base.multidimensional.cartesian_arithmetic

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

abbrev OverlapObservationM (E S : Type) :=
  ExceptT (Sum (Sum Error JuliaLean.base.range.Exc) E) (StateT S Option)

local instance overlapObservationError {E S : Type} : MonadExceptOf Error (OverlapObservationM E S) where
  throw error := ExceptT.mk fun state => some (.error (.inl (.inl error)), state)
  tryCatch action handler := ExceptT.mk fun state =>
    match action.run state with
    | none => none
    | some (.ok value, state') => some (.ok value, state')
    | some (.error (.inl (.inl error)), state') => (handler error).run state'
    | some (.error error, state') => some (.error error, state')

local instance overlapObservationRangeError {E S : Type} :
    MonadExceptOf JuliaLean.base.range.Exc (OverlapObservationM E S) where
  throw error := ExceptT.mk fun state => some (.error (.inl (.inr error)), state)
  tryCatch action handler := ExceptT.mk fun state =>
    match action.run state with
    | none => none
    | some (.ok value, state') => some (.ok value, state')
    | some (.error (.inl (.inr error)), state') => (handler error).run state'
    | some (.error error, state') => some (.error error, state')

abbrev OverlapObservedError (E : Type) := Sum (Sum Error JuliaLean.base.range.Exc) E

inductive OverlapEvent (E V A U R C I O : Type) where
  | equal (left right : OverlapValue V) (result : Except (OverlapObservedError E) (RegionTruth O))
  | contains (value : OverlapValue V) (array : OverlapArray A U R)
      (result : Except (OverlapObservedError E) (RegionTruth O))
  | length (array : OverlapArray A U R) (result : Except (OverlapObservedError E) (OverlapValue V))
  | getindex (array : OverlapArray A U R) (index : I64)
      (result : Except (OverlapObservedError E) (OverlapValue V))
  | first (range : U) (result : Except (OverlapObservedError E) (OverlapValue V))
  | last (range : U) (result : Except (OverlapObservedError E) (OverlapValue V))
  | maximum (left right : OverlapValue V) (result : Except (OverlapObservedError E) (OverlapValue V))
  | minimum (left right : OverlapValue V) (result : Except (OverlapObservedError E) (OverlapValue V))
  | lessEqual (left right : OverlapValue V) (result : Except (OverlapObservedError E) (RegionTruth O))
  | intersect (left right : Sum U R) (result : Except (OverlapObservedError E) I)
  | isempty (intersection : I) (result : Except (OverlapObservedError E) (RegionTruth O))
  | logicalNot (value : O) (result : Except (OverlapObservedError E) (RegionTruth O))
  | selected (left right : List (OverlapIndex V A U R C))
      (result : Except (OverlapObservedError E) (RegionTruth O))

def observeOverlapAction {E S Event X : Type} (action : OverlapObservationM E S X)
    (event : Except (OverlapObservedError E) X → Event) :
    OverlapObservationM E (S × List (S × S × Event)) X :=
  ExceptT.mk fun (state, events) =>
    match action.run state with
    | none => none
    | some (result, state') => some (result, (state', events ++ [(state, state', event result)]))

def observeOverlapOps {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O) :
    OverlapOps (OverlapObservationM E (S × List (S × S × OverlapEvent E V A U R C I O)))
      V A U R C I O where
  equal := fun left right => observeOverlapAction (ops.equal left right) (.equal left right)
  contains := fun value array => observeOverlapAction (ops.contains value array) (.contains value array)
  length := fun array => observeOverlapAction (ops.length array) (.length array)
  getindex := fun array index => observeOverlapAction (ops.getindex array index) (.getindex array index)
  first := fun range => observeOverlapAction (ops.first range) (.first range)
  last := fun range => observeOverlapAction (ops.last range) (.last range)
  maximum := fun left right => observeOverlapAction (ops.maximum left right) (.maximum left right)
  minimum := fun left right => observeOverlapAction (ops.minimum left right) (.minimum left right)
  lessEqual := fun left right => observeOverlapAction (ops.lessEqual left right) (.lessEqual left right)
  intersect := fun left right => observeOverlapAction (ops.intersect left right) (.intersect left right)
  isempty := fun intersection => observeOverlapAction (ops.isempty intersection) (.isempty intersection)
  logicalNot := fun value => observeOverlapAction (ops.logicalNot value) (.logicalNot value)
  selected := fun left right => (ops.selected left right).map fun action =>
    observeOverlapAction action (.selected left right)

def overlapEntryHeads {V A U R C : Type} :
    OverlapEntry V A U R → OverlapIndex V A U R C × OverlapIndex V A U R C
  | .scalars left right => (.scalar left, .scalar right)
  | .scalarArray left right => (.scalar left, .array right)
  | .arrayScalar left right => (.array left, .scalar right)
  | .arrays left right => (.array left, .array right)

def overlapEventError {E V A U R C I O : Type} :
    OverlapEvent E V A U R C I O → Option (OverlapObservedError E)
  | .equal _ _ (.error error) | .contains _ _ (.error error)
  | .length _ (.error error) | .getindex _ _ (.error error)
  | .first _ (.error error) | .last _ (.error error)
  | .maximum _ _ (.error error) | .minimum _ _ (.error error)
  | .lessEqual _ _ (.error error) | .intersect _ _ (.error error)
  | .isempty _ (.error error) | .logicalNot _ (.error error)
  | .selected _ _ (.error error) => some error
  | _ => none

def overlapAssertedTruth {E V A U R C I O : Type} :
    OverlapEvent E V A U R C I O → Option (RegionTruth O)
  | .equal _ _ (.ok value) | .contains _ _ (.ok value)
  | .lessEqual _ _ (.ok value) | .logicalNot _ (.ok value) => some value
  | _ => none

def OverlapTruthIsBool {O : Type} : RegionTruth O → Prop
  | .bool _ => True
  | _ => False

def overlapArrayReceivers {V A U R C : Type} (inputs : List (OverlapIndex V A U R C)) :=
  inputs.filterMap fun input => match input with | .array array => some array | _ => none

def overlapUnitReceivers {V A U R C : Type} (inputs : List (OverlapIndex V A U R C)) :=
  inputs.filterMap fun input => match input with | .array (.unit range) => some range | _ => none

def overlapRangeTag {A U R : Type} : OverlapArray A U R → Option (Sum U R)
  | .unit reference => some (.inl reference)
  | .range reference => some (.inr reference)
  | .array _ => none

/-- Independent terminal-observation rules: source truth contexts reject all
non-Bools; membership/comparison false and an empty intersection stop at that
same event. A selected recursive return remains completely raw, with no final
Bool assertion. No runtime implementation is assumed. -/
def OverlapTerminalObservations {E V A U R C I O : Type}
    (events : List (OverlapEvent E V A U R C I O))
    (actual : Except (OverlapObservedError E) (RegionTruth O)) : Prop :=
  (∀ position event error, events[position]? = some event → overlapEventError event = some error →
    position + 1 = events.length ∧ actual = .error error) ∧
  (∀ position event value, events[position]? = some event → overlapAssertedTruth event = some value →
    ¬ OverlapTruthIsBool value → position + 1 = events.length ∧
      actual = .error (.inl (.inl .typeError))) ∧
  (∀ position value array, events[position]? = some (.contains value array (.ok (.bool false))) →
    position + 1 = events.length ∧ actual = .ok (.bool false)) ∧
  (∀ position left right, events[position]? = some (.lessEqual left right (.ok (.bool false))) →
    position + 1 = events.length ∧ actual = .ok (.bool false)) ∧
  (∀ position intersection, events[position]? = some (.isempty intersection (.ok (.bool true))) →
    position + 1 = events.length ∧ actual = .ok (.bool false)) ∧
  (∀ position intersection, events[position]? = some (.isempty intersection (.ok .missing)) →
    position + 1 = events.length ∧ actual = .error (.inl (.inl .typeError))) ∧
  (∀ position value, events[position]? = some (.logicalNot value (.ok (.bool false))) →
    position + 1 = events.length ∧ actual = .ok (.bool false)) ∧
  (∀ position left right result, events[position]? = some (.selected left right result) →
    position + 1 = events.length ∧ actual = result)

/-- Receiver, argument and data-flow preservation over the whole tuple pair.
All indexed reads use literal native one; intersection is evaluated before
isempty on its exact returned object, and unknown negation sees the exact
observed raw value. A custom recursive call receives equally advanced suffixes
of the original tails and occurs at most once. -/
def OverlapArgumentObservations {E V A U R C I O : Type}
    (entry : OverlapEntry V A U R) (leftTail rightTail : List (OverlapIndex V A U R C))
    (events : List (OverlapEvent E V A U R C I O)) : Prop :=
  let heads : OverlapIndex V A U R C × OverlapIndex V A U R C := overlapEntryHeads entry
  let left := heads.1 :: leftTail
  let right := heads.2 :: rightTail
  let arrays := overlapArrayReceivers (left ++ right)
  let units := overlapUnitReceivers (left ++ right)
  (events.filterMap (fun event => match event with | .selected _ _ _ => some () | _ => none)).length ≤ 1 ∧
  (∀ event ∈ events, match event with
    | .length receiver _ => receiver ∈ arrays
    | .getindex receiver index _ => receiver ∈ arrays ∧ index = int 1
    | .contains _ receiver _ => receiver ∈ arrays
    | .first receiver _ | .last receiver _ => receiver ∈ units
    | .selected a b _ => ∃ position, a = leftTail.drop position ∧ b = rightTail.drop position ∧
        a ≠ [] ∧ b ≠ []
    | _ => True) ∧
  (∀ position a b intersection,
    events[position]? = some (.intersect a b (.ok intersection)) →
    ∃ result, events[position + 1]? = some (.isempty intersection result)) ∧
  (∀ position intersection value,
    events[position]? = some (.isempty intersection (.ok (.other value))) →
    ∃ result, events[position + 1]? = some (.logicalNot value result))

/-- Full-domain observation contract for all four public overlap entries.
Arbitrary AbstractArray/Real/range methods, raw malformed returns, aliases,
nonstandard index one, custom recursive dispatch and all errors/state changes
are quantified with no correctness assumptions. Only actual tuple arities are
bounded. Source: base/multidimensional.jl:1158-1188. -/
def OverlapCompleteProtocol : Prop :=
  ∀ (E S V A U R C I O : Type)
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (entry : OverlapEntry V A U R) (leftTail rightTail : List (OverlapIndex V A U R C))
    (initial : S),
    ((leftTail.length + 1 : Nat) : Int) ≤ IntTy.max .i64 →
    ((rightTail.length + 1 : Nat) : Int) ≤ IntTy.max .i64 →
    match (overlapMethod (observeOverlapOps ops) entry leftTail rightTail).run (initial, []) with
    | none => True
    | some (result, (final, records)) =>
        RegionConversionStateThread initial final records ∧
        OverlapTerminalObservations (records.map fun record => record.2.2) result ∧
        OverlapArgumentObservations entry leftTail rightTail (records.map fun record => record.2.2)

/-- Mathematical value of any concrete Bool or BitInteger without invoking
native equality, promotion, wrapping or tuple recursion. -/
def overlapIntegerMathematical : Models1Group6.NativePrechecked.IntegerValue → Int
  | .bits _ value => value.val
  | .boolean value => if value then 1 else 0

/-- Complete native scalar tuple outcome. Any unequal common coordinate makes
the result false before a malformed tail can be reached. If all common values
agree, equal arities return true and unequal arities raise the precise existing
malformed-subarray ErrorException. No runtime operation or selected custom leaf
may be observed on this concrete grammar. All widths, signednesses, Bool and
machine extrema are included. -/
def OverlapNativeScalarsCorrect : Prop :=
  ∀ (E S V A U R C I O : Type)
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (leftHead rightHead : Models1Group6.NativePrechecked.IntegerValue)
    (leftTail rightTail : List Models1Group6.NativePrechecked.IntegerValue) (initial : S),
    ((leftTail.length + 1 : Nat) : Int) ≤ IntTy.max .i64 →
    ((rightTail.length + 1 : Nat) : Int) ≤ IntTy.max .i64 →
    let left := leftHead :: leftTail
    let right := rightHead :: rightTail
    let mismatch := (left.zip right).any fun pair =>
      decide (overlapIntegerMathematical pair.1 ≠ overlapIntegerMathematical pair.2)
    let expected : Except (OverlapObservedError E) (RegionTruth O) :=
      if mismatch then .ok (.bool false)
      else if left.length = right.length then .ok (.bool true)
      else .error (.inl (.inl (.errorException "malformed subarray")))
    (overlapMethod (observeOverlapOps ops) (.scalars (.native leftHead) (.native rightHead))
      (leftTail.map fun value => OverlapIndex.scalar (.native value))
      (rightTail.map fun value => OverlapIndex.scalar (.native value))).run (initial, []) =
        some (expected, (initial, []))

/-- The public head determines the first call and native subscript behavior,
independently of arbitrary subsequent tails. Left singleton success cannot read
right length; right length is observed only after the first comparison rejects
singleton status. Getter and membership origins are checked at their actual
adjacent events, retaining arbitrary returned objects and effects. -/
def OverlapEntryPrefix {E V A U R C I O : Type} (entry : OverlapEntry V A U R)
    (events : List (OverlapEvent E V A U R C I O))
    (actual : Except (OverlapObservedError E) (RegionTruth O)) : Prop :=
  match entry with
  | .scalars (.native _) (.native _) => True
  | .scalars left right => ∃ result, events[0]? = some (.equal left right result) ∧
      (result = .ok (.bool false) → events.length = 1 ∧ actual = .ok (.bool false))
  | .scalarArray value array | .arrayScalar array value =>
      ∃ result, events[0]? = some (.contains value array result)
  | .arrays left right =>
      ∃ leftResult, events[0]? = some (.length left leftResult) ∧
        (∀ result, events[1]? = some (.getindex left (int 1) result) →
          ∃ value, leftResult = .ok (.native value) ∧ overlapIntegerMathematical value = 1) ∧
        (∀ position value,
          events[position]? = some (.getindex left (int 1) (.ok value)) →
          (position = 1 ∨ position = 2) →
          ∃ result, events[position + 1]? = some (.contains value right result))

/-- Each public method's own initial branch is observed in full, without
replacing it by a recursive dispatch leaf. Arbitrary array indexing and
membership results remain unconstrained and can mutate shared state. This
covers both scalar/array orientations and the source1177 literal index-one
path on nonstandard arrays. -/
def OverlapOwnHeadProtocol : Prop :=
  ∀ (E S V A U R C I O : Type)
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (entry : OverlapEntry V A U R) (leftTail rightTail : List (OverlapIndex V A U R C))
    (initial : S),
    ((leftTail.length + 1 : Nat) : Int) ≤ IntTy.max .i64 →
    ((rightTail.length + 1 : Nat) : Int) ≤ IntTy.max .i64 →
    match (overlapMethod (observeOverlapOps ops) entry leftTail rightTail).run (initial, []) with
    | none => True
    | some (result, (_, records)) =>
        OverlapEntryPrefix entry (records.map fun record => record.2.2) result

/-- Erasing the entire untouched tail preserves the outcome when the initial
arrays both have a non-singleton native length. The observable premise records
only the two exact getter results and their original state transitions; no
purity or callee correctness law is assumed. This is the source's conservative
large-array shortcut, including zero and negative custom lengths. -/
def OverlapNonSingletonIgnoresTails : Prop :=
  ∀ (E S V A U R C I O : Type)
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (left right : OverlapArray A U R) (leftTail rightTail : List (OverlapIndex V A U R C))
    (initial middle final : S)
    (leftLength rightLength : Models1Group6.NativePrechecked.IntegerValue),
    ((leftTail.length + 1 : Nat) : Int) ≤ IntTy.max .i64 →
    ((rightTail.length + 1 : Nat) : Int) ≤ IntTy.max .i64 →
    overlapIntegerMathematical leftLength ≠ 1 → overlapIntegerMathematical rightLength ≠ 1 →
    (ops.length left).run initial = some (.ok (.native leftLength), middle) →
    (ops.length right).run middle = some (.ok (.native rightLength), final) →
    (overlapMethod (observeOverlapOps ops) (.arrays left right) leftTail rightTail).run (initial, []) =
      some (.ok (.bool true), (final,
        [(initial, middle, .length left (.ok (.native leftLength))),
         (middle, final, .length right (.ok (.native rightLength)))]))

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean.Registry

def entriesModels2Group3Overlap : List Entry := [
  { id := "multidimensional-overlap-complete-protocol", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_indicesmightoverlap(::Tuple{Real,Vararg{Any}}, ::Tuple{Real,Vararg{Any}})",
      "_indicesmightoverlap(::Tuple{Real,Vararg{Any}}, ::Tuple{AbstractArray,Vararg{Any}})",
      "_indicesmightoverlap(::Tuple{AbstractArray,Vararg{Any}}, ::Tuple{Real,Vararg{Any}})",
      "_indicesmightoverlap(::Tuple{AbstractArray,Vararg{Any}}, ::Tuple{AbstractArray,Vararg{Any}})"],
    statement := "All overlap entries preserve receiver identity, paired recursive suffixes, exact primitive arguments, raw selected returns, first terminal observations, exceptions and shared state across the full abstract input domain.",
    source := "base/multidimensional.jl:1158-1188",
    status := .todo, prop := ``Models2Group3.OverlapCompleteProtocol, thm := none,
    notes := "Full own recursion and all Real/Array/Range/UnitRange/Other branches are explicit. Only unfixed dispatch targets remain in ops; native Bool/BitInteger equality, min/max/order and known Bool/Missing negation are closed. No callee law." },
  { id := "multidimensional-overlap-native-scalars", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_indicesmightoverlap(::Tuple{Real,Vararg{Any}}, ::Tuple{Real,Vararg{Any}})"],
    statement := "Every native Bool/BitInteger scalar tuple pair returns false at a mathematical common-coordinate mismatch, otherwise true for equal arities or the exact malformed-subarray error for unequal arities, with no effects.",
    source := "base/multidimensional.jl:1158-1160,1170-1171; base/int.jl:577-589",
    status := .todo, prop := ``Models2Group3.OverlapNativeScalarsCorrect, thm := none,
    notes := "All widths/signednesses and machine extrema included; independent mathematical integer equality, no model equality oracle and no success or equal-length premise." },
  { id := "multidimensional-overlap-own-head", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_indicesmightoverlap Real/Real", "_indicesmightoverlap Real/AbstractArray", "_indicesmightoverlap AbstractArray/Real", "_indicesmightoverlap AbstractArray/AbstractArray"],
    statement := "Each source head body makes the exact first equality/membership/length call, retains both membership orientations and uses literal native index one with the exact returned value.",
    source := "base/multidimensional.jl:1170-1186",
    status := .todo, prop := ``Models2Group3.OverlapOwnHeadProtocol, thm := none,
    notes := "Arbitrary mutable arrays, nonstandard indexing, raw results and effectful callees; the selected public body itself is never a callback." },
  { id := "multidimensional-overlap-nonsingleton-tail", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_indicesmightoverlap(::Tuple{AbstractArray,Vararg{Any}}, ::Tuple{AbstractArray,Vararg{Any}})"],
    statement := "When both observed native lengths differ mathematically from one, the array shortcut returns true after exactly the two original length reads, retaining their state and ignoring all tails.",
    source := "base/multidimensional.jl:1177-1186",
    status := .proven, prop := ``Models2Group3.OverlapNonSingletonIgnoresTails, thm := some `JuliaLean.Proofs.base.multidimensional.Models2Group3.overlapNonSingletonIgnoresTails_proven,
    notes := "The two native length comparisons are closed for every Bool and BitInteger value. Arbitrary tails, shared-state mutations, and caller-supplied length observations remain included." }
]
end JuliaLean.Proofs.base.multidimensional

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
private theorem mapM_pure_fields {m : Type → Type} [Monad m] [LawfulMonad m]
    {A B : Type} (f : A → m B) (g : A → B) (xs : List A)
    (h : ∀ x ∈ xs, f x = pure (g x)) : xs.mapM f = pure (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, List.map_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
    simp

private theorem tupleMapDispatch_pure {m : Type → Type} [Monad m] [LawfulMonad m]
    {A B NotTuple : Type} (ops : TupleMapOps m A B NotTuple) (g : A → B)
    (hsel : ∀ f xs, ops.selected f xs = none)
    (values : List A) (h : ∀ x ∈ values, ops.element x = pure (g x)) :
    tupleMapDispatch ops values = pure (.inl (values.map g)) := by
  induction values with
  | nil => rw [tupleMapDispatch.eq_def]; rfl
  | cons a rest ih =>
    rw [tupleMapDispatch.eq_def]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hsel]
    by_cases h32 : 32 ≤ (a :: rest).length
    · simp only [h32, ↓reduceIte]
      rw [mapM_pure_fields ops.element g (a :: rest) h]
      simp
    · simp only [h32, ↓reduceIte]
      have ha := h a List.mem_cons_self
      cases rest with
      | nil => simp [ha]
      | cons b rest1 =>
        have hb := h b (List.mem_cons_of_mem a List.mem_cons_self)
        cases rest1 with
        | nil => simp [ha, hb]
        | cons c rest2 =>
          have hc := h c (List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
          cases rest2 with
          | nil => simp [ha, hb, hc]
          | cons d rest3 =>
            have hih := ih (fun y hy => h y (List.mem_cons_of_mem a hy))
            simp [ha, hih]
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies

private theorem nativeOuter_convert (range : OrdinalRange64) :
    nativeUtilityOuterOps.ordinal.convertRange range = pure (.inl range) := by
  rfl

private theorem nativeFields_inl {A B : Type} (values : List A) :
    regionNativeFields (values.map (Sum.inl : A → Sum A B)) = some values := by
  induction values with
  | nil => rfl
  | cons head tail ih => simp [regionNativeFields, ih]

private theorem nativeOuterConstruct (values : List OrdinalRange64) :
    constructOrdinalRegion nativeUtilityOuterOps values = pure (.inl values) := by
  cases values with
  | nil => rfl
  | cons head tail =>
    unfold constructOrdinalRegion
    simp only [nativeUtilityOuterOps]
    unfold regionFromOrdinalRanges
    rw [tupleMapDispatch_pure _ (Sum.inl : OrdinalRange64 → Sum OrdinalRange64 Empty)
      (by intro f xs; rfl) (head :: tail) (by intro range _; exact nativeOuter_convert range)]
    simp only [pure_bind, List.length_map, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      nativeFields_inl, List.isEmpty_cons]

theorem nativeSimdOuterCorrect_proven : NativeSimdOuterCorrect := by
  intro head tail _
  unfold simdOuterGeneric
  rw [nativeOuterConstruct]
  exact ⟨rfl, fun _ _ h => h⟩
private theorem overlapEqualOne (value : Models1Group6.NativePrechecked.IntegerValue) :
    Models1Group6.NativeOverlap.equal value (.bits .i64 (int 1)) =
      decide (overlapIntegerMathematical value = 1) := by
  cases value with
  | bits type value =>
    rw [Models1Group6.NativeOverlap.equal, JuliaLean.Proofs.base.int.eq_eq]
    rfl
  | boolean value => cases value <;> decide

theorem overlapNonSingletonIgnoresTails_proven : OverlapNonSingletonIgnoresTails := by
  intro E S V A U R C I O ops left right leftTail rightTail initial middle final leftLength rightLength _ _ hl hr hleft hright
  have hl' : Models1Group6.NativeOverlap.equal leftLength (.bits .i64 (int 1)) = false := by
    simp [overlapEqualOne, hl]
  have hr' : Models1Group6.NativeOverlap.equal rightLength (.bits .i64 (int 1)) = false := by
    simp [overlapEqualOne, hr]
  unfold overlapMethod overlapEntryDecision overlapArraysDecision observeOverlapOps observeOverlapAction
  simp only [ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
    StateT.bind, Option.bind, Pure.pure, ExceptT.pure, StateT.pure]
  change ops.length left initial = _ at hleft
  change ops.length right middle = _ at hright
  simp [hleft, hright, overlapEqual, hl', hr', Models1Group6.maskRequireBool,
    ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
    StateT.bind, Option.bind, Pure.pure, ExceptT.pure, StateT.pure]
end JuliaLean.Proofs.base.multidimensional.Models2Group3
