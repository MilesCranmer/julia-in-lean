import JuliaLean.Proofs.base.multidimensional.except_decidability
import JuliaLean.Proofs.base.multidimensional.cartesian_arithmetic

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

def MembershipTupleArity (index : CI) : Prop :=
  (index.length : Int) ≤ IntTy.max .i64

abbrev MembershipResult (UserError Value : Type) :=
  Except (Sum MembershipBaseError UserError) Value

abbrev MembershipEffects (State UserError : Type) :=
  ExceptT MembershipBaseError (ExceptT UserError (StateT State Option))

def membershipResult {E A : Type} :
    Except E (Except MembershipBaseError A) → MembershipResult E A
  | .ok (.ok value) => .ok value
  | .ok (.error error) => .error (.inl error)
  | .error error => .error (.inr error)

def membershipRun {S E A : Type} (action : MembershipEffects S E A) (state : S) :
    Option (MembershipResult E A × S) :=
  (action.run.run state).map fun (result, final) => (membershipResult result, final)

/-- Record actual argument/result and state observations, without requiring
any selected callee to obey a numerical or purity law. -/
def observeMembershipAction {S E Event A : Type} (action : MembershipEffects S E A)
    (event : MembershipResult E A → Event) :
    MembershipEffects (S × List (S × S × Event)) E A :=
  ExceptT.mk (ExceptT.mk fun (state, events) =>
    match action.run.run state with
    | none => none
    | some (result, state') =>
        some (result, (state', events ++ [(state, state', event (membershipResult result))])))

def membershipReply {S E A : Type} (reply : MembershipResult E A) (final : S) :
    MembershipEffects S E A :=
  ExceptT.mk (ExceptT.mk fun _ =>
    some ((match reply with
      | .ok value => .ok (.ok value)
      | .error (.inl error) => .ok (.error error)
      | .error (.inr error) => .error error), final))

inductive MembershipEvent (E R V S Q K O : Type) where
  | empty (range : R) (result : MembershipResult E (Sum Bool O))
  | first (range : R) (result : MembershipResult E (MembershipValue V))
  | step (range : R) (result : MembershipResult E (MembershipValue V))
  | last (range : R) (result : MembershipResult E (MembershipValue V))
  | component (value : V) (index : I64) (result : MembershipResult E (MembershipScalar S))
  | zero (value : S) (result : MembershipResult E (Sum Bool O))
  | colon (first stride last : MembershipScalar S) (result : MembershipResult E (MembershipRange Q))
  | findfirst (target : I64) (range : Q) (result : MembershipResult E (Option (MembershipIndex K)))
  | nothing (value : K) (result : MembershipResult E (Sum Bool O))
  | element (range : R) (index : MembershipIndex K) (result : MembershipResult E (MembershipValue V))
  | equalLeft (value : V) (index : CI) (result : MembershipResult E (Sum Bool O))
  | equalRight (index : CI) (value : V) (result : MembershipResult E (Sum Bool O))

def observeMembershipOps {W E R V S Q K O : Type}
    (ops : RangeMembershipOps (MembershipEffects W E) R V S Q K O) :
    RangeMembershipOps
      (MembershipEffects (W × List (W × W × MembershipEvent E R V S Q K O)) E)
      R V S Q K O where
  isempty := fun range => observeMembershipAction (ops.isempty range) (.empty range)
  first := fun range => observeMembershipAction (ops.first range) (.first range)
  step := fun range => observeMembershipAction (ops.step range) (.step range)
  last := fun range => observeMembershipAction (ops.last range) (.last range)
  otherGetindex := fun value index =>
    observeMembershipAction (ops.otherGetindex value index) (.component value index)
  otherIszero := fun value => observeMembershipAction (ops.otherIszero value) (.zero value)
  otherColon := fun first stride last =>
    observeMembershipAction (ops.otherColon first stride last) (.colon first stride last)
  otherFindfirst := fun target range =>
    observeMembershipAction (ops.otherFindfirst target range) (.findfirst target range)
  otherIsnothing := fun value =>
    observeMembershipAction (ops.otherIsnothing value) (.nothing value)
  getindex := fun range index =>
    observeMembershipAction (ops.getindex range index) (.element range index)
  otherEqualLeft := fun value index =>
    observeMembershipAction (ops.otherEqualLeft value index) (.equalLeft value index)
  otherEqualRight := fun index value =>
    observeMembershipAction (ops.otherEqualRight index value) (.equalRight index value)

def membershipEventError {E R V S Q K O : Type} :
    MembershipEvent E R V S Q K O → Option (Sum MembershipBaseError E)
  | .empty _ (.error error) => some error
  | .first _ (.error error) => some error
  | .step _ (.error error) => some error
  | .last _ (.error error) => some error
  | .component _ _ (.error error) => some error
  | .zero _ (.error error) => some error
  | .colon _ _ _ (.error error) => some error
  | .findfirst _ _ (.error error) => some error
  | .nothing _ (.error error) => some error
  | .element _ _ (.error error) => some error
  | .equalLeft _ _ (.error error) => some error
  | .equalRight _ _ (.error error) => some error
  | _ => none

def membershipGuardFailure {E R V S Q K O : Type} :
    MembershipEvent E R V S Q K O → Bool
  | .empty _ (.ok (.inr _)) => true
  | .zero _ (.ok (.inr _)) => true
  | .nothing _ (.ok (.inr _)) => true
  | _ => false

inductive MembershipObserver (R : Type) where
  | empty (range : R)
  | first (range : R)
  | step (range : R)
  | last (range : R)

def membershipObserverCalls {E R V S Q K O : Type}
    (events : List (MembershipEvent E R V S Q K O)) : List (MembershipObserver R) :=
  events.filterMap fun event => match event with
    | .empty range _ => some (.empty range)
    | .first range _ => some (.first range)
    | .step range _ => some (.step range)
    | .last range _ => some (.last range)
    | _ => none

def membershipComponentIndices {E R V S Q K O : Type}
    (events : List (MembershipEvent E R V S Q K O)) : List I64 :=
  events.filterMap fun event => match event with
    | .component _ index _ => some index
    | _ => none

def membershipElementCalls {E R V S Q K O : Type}
    (events : List (MembershipEvent E R V S Q K O)) : List (R × MembershipIndex K) :=
  events.filterMap fun event => match event with
    | .element range index _ => some (range, index)
    | _ => none

def MembershipStateThread {W Event : Type} (initial final : W)
    (records : List (W × W × Event)) : Prop :=
  (match records.head? with
   | none => final = initial
   | some record => record.1 = initial) ∧
  (∀ (record : W × W × Event), records.getLast? = some record → final = record.2.1) ∧
  (∀ (k : Nat) (left right : W × W × Event),
    records[k]? = some left → records[k + 1]? = some right → left.2.1 = right.1)

/-- At most one candidate element is fetched. Its comparison uses the
original queried CartesianIndex and preserves arbitrary equality returns.
Native returned indices compare by their stored coordinate sequence. -/
def MembershipFinalComparisons {E R V S Q K O : Type} (x : CI) (range : R)
    (events : List (MembershipEvent E R V S Q K O))
    (answer : MembershipResult E (Sum Bool O)) : Prop :=
  (membershipElementCalls events).length ≤ 1 ∧
  (∀ (k : Nat) (event : MembershipEvent E R V S Q K O), events[k]? = some event →
    match event with
    | .element actual found returned =>
        actual = range ∧
        (match returned with
         | .error _ => True
         | .ok (.cartesian fields) =>
             k + 1 = events.length ∧
             ∃ value : Bool, answer = .ok (.inl value) ∧ (value = true ↔ fields = x)
         | .ok (.other value) =>
             ∃ reply : MembershipResult E (Sum Bool O),
               events[k + 1]? = some (.equalLeft value x reply) ∧
               k + 2 = events.length ∧ answer = reply)
    | .equalLeft value actual returned =>
        actual = x ∧ k + 1 = events.length ∧ answer = returned ∧
        ∃ previous : Nat, previous + 1 = k ∧
          ∃ found : MembershipIndex K,
            events[previous]? = some (.element range found (.ok (.other value)))
    | .equalRight actual value returned =>
        actual = x ∧ k + 1 = events.length ∧ answer = returned ∧
        membershipElementCalls events = [] ∧
        events[1]? = some (.first range (.ok (.other value)))
    | _ => True)

/-- Independent traversal/effect invariants. Observer calls form the ordered
initial prefix. Custom component indices are in range and never decrease;
the pivot's stride may be observed twice, and at most four custom component
reads occur at a single coordinate. Every reached exception or bad control
predicate stops immediately. The first successful candidate comparison is
final, even when it returns a non-Bool value. -/
def MembershipObservation {W E R V S Q K O : Type} (x : CI) (range : R) (initial : W)
    (outcome : Option (MembershipResult E (Sum Bool O) ×
      (W × List (W × W × MembershipEvent E R V S Q K O)))) : Prop :=
  match outcome with
  | none => True
  | some (answer, (final, records)) =>
      let events := records.map (fun record => record.2.2)
      let observers := membershipObserverCalls events
      let components := membershipComponentIndices events
      MembershipStateThread initial final records ∧
      (∃ remainder, observers ++ remainder =
        [.empty range, .first range, .step range, .last range]) ∧
      (match events.head? with | some (.empty actual _) => actual = range | _ => False) ∧
      (∀ (k : Nat) (event : MembershipEvent E R V S Q K O), events[k]? = some event →
        (k ≥ 4 → observers = [.empty range, .first range, .step range, .last range]) ∧
        (∀ error : Sum MembershipBaseError E, membershipEventError event = some error →
          k + 1 = events.length ∧ answer = .error error) ∧
        (membershipGuardFailure event = true →
          k + 1 = events.length ∧ answer = .error (.inl (.inr Error.typeError))) ∧
        (match event with
         | .empty _ (.ok (.inl true)) | .nothing _ (.ok (.inl true)) |
             .findfirst _ _ (.ok none) =>
             k + 1 = events.length ∧ answer = .ok (.inl false)
         | .component _ index _ => 1 ≤ index.val ∧ index.val ≤ (x.length : Int)
         | .findfirst target _ _ =>
             ∃ position : I64,
               (membershipComponentIndices (events.take k)).getLast? = some position ∧
               ∃ offset : Nat, (offset : Int) + 1 = position.val ∧ x[offset]? = some target
         | _ => True)) ∧
      (∀ (k : Nat) (left right : I64), components[k]? = some left →
        components[k + 1]? = some right → left.val ≤ right.val) ∧
      (∀ index : I64, (components.filter (fun value => value.val == index.val)).length ≤ 4) ∧
      MembershipFinalComparisons x range events answer

/-- Full same-rank AbstractRange method domain. All selected callees are
arbitrary stateful actions with arbitrary Base/user exceptions and possible
nontermination; returned values need not match advertised eltypes. Only the
CartesianIndex's actual machine-constructible tuple arity is required.
Source: base/multidimensional.jl:193-208; doc/src/manual/arrays.md:800-820. -/
def RangeMembershipObservations : Prop :=
  ∀ (W E R V S Q K O : Type)
    (ops : RangeMembershipOps (MembershipEffects W E) R V S Q K O)
    (x : CI) (range : R) (initial : W), MembershipTupleArity x →
    MembershipObservation x range initial
      (membershipRun (cartesianRangeMembership (observeMembershipOps ops) x range) (initial, []))

/-- Empty ranges return false after the emptiness call's state changes, and
malformed emptiness values raise TypeError at the same point. Arbitrary later
callees cannot run or replace either result.
Source: base/multidimensional.jl:194. -/
def RangeMembershipEmptyGuard : Prop :=
  ∀ (W E R V S Q K O : Type)
    (ops : RangeMembershipOps (MembershipEffects W E) R V S Q K O)
    (x : CI) (range : R) (initial final : W), MembershipTupleArity x →
    (let emptyOps := { ops with isempty := fun _ => membershipReply (.ok (.inl true)) final }
     membershipRun (cartesianRangeMembership emptyOps x range) initial =
       some (.ok (.inl false), final)) ∧
    (∀ malformed : O,
      let badOps := { ops with isempty := fun _ => membershipReply (.ok (.inr malformed)) final }
      membershipRun (cartesianRangeMembership badOps x range) initial =
        some (.error (.inl (.inr Error.typeError)), final))

theorem RangeMembershipEmptyGuard_proven : RangeMembershipEmptyGuard := by
  intro W E R V S Q K O ops x range initial final _
  exact ⟨rfl, fun _ => rfl⟩

/-- With rank zero, the final x==first comparison preserves every possible
custom value or exception and its state, rather than asserting Bool or
silently replacing it by true/false. This uses concrete total selected callees,
not a correctness hypothesis on an arbitrary callee.
Source: base/multidimensional.jl:195,200-207. -/
def RangeMembershipZeroRankReplies : Prop :=
  ∀ (W E R V S Q K O : Type)
    (ops : RangeMembershipOps (MembershipEffects W E) R V S Q K O)
    (range : R) (first : V) (stride last : MembershipValue V)
    (initial final : W) (reply : MembershipResult E (Sum Bool O)),
    let zeroOps := { ops with
      isempty := fun _ => pure (.inl false)
      first := fun _ => pure (.other first)
      step := fun _ => pure stride
      last := fun _ => pure last
      otherEqualRight := fun _ _ => membershipReply reply final }
    membershipRun (cartesianRangeMembership zeroOps [] range) initial = some (reply, final)

theorem RangeMembershipZeroRankReplies_proven : RangeMembershipZeroRankReplies := by
  intro W E R V S Q K O ops range first stride last initial final reply
  cases reply with
  | ok value => rfl
  | error err => cases err <;> rfl

open JuliaLean.base.multidimensional.Models1Group5

/-- All fields and operations of this concrete StepRangeLen subtype are
installed Base models. The generic model above receives this one closed
instantiation in the independent modular-sequence property below. -/
def concreteMembershipOps :
    RangeMembershipOps (Except MembershipBaseError) CartesianStepRange64 Empty Empty Empty Empty Empty where
  isempty := fun range => do return .inl (← membershipLift (CartesianLine.isEmpty range))
  first := fun range => do return .cartesian (← membershipLift (CartesianLine.first range))
  step := fun range => pure (.cartesian (JuliaLean.base.range.step_StepRangeLen range))
  last := fun range => do return .cartesian (← membershipLift (CartesianLine.last range))
  otherGetindex := fun impossible _ => nomatch impossible
  otherIszero := fun impossible => nomatch impossible
  otherColon := fun first stride last =>
    match first, stride, last with
    | .native first, .native stride, .native last => do
        return .native (← membershipLift (RangeDependencies.makeStep first stride last))
    | .other impossible, _, _ => nomatch impossible
    | _, .other impossible, _ => nomatch impossible
    | _, _, .other impossible => nomatch impossible
  otherFindfirst := fun _ impossible => nomatch impossible
  otherIsnothing := fun impossible => nomatch impossible
  getindex := fun range index =>
    match index with
    | .native index => do return .cartesian (← membershipLift (CartesianLine.indexAt range index))
    | .other impossible => nomatch impossible
  otherEqualLeft := fun impossible _ => nomatch impossible
  otherEqualRight := fun _ impossible => nomatch impossible

/-- Exactly the stored constructor/rank invariants of this concrete subtype;
there is no coordinate-magnitude, monotonicity, or no-overflow precondition. -/
def MembershipLineValid (range : CartesianStepRange64) : Prop :=
  0 ≤ range.len.val ∧ 1 ≤ range.offset.val ∧ range.offset.val ≤ max 1 range.len.val ∧
  range.ref.length = range.step.length ∧ MembershipTupleArity range.ref

def membershipSignedResidue (value : Int) : Int :=
  (value + (2 : Int) ^ 63) % ((2 : Int) ^ 64) - (2 : Int) ^ 63

/-- One mathematical affine expression per coordinate, reduced once modulo
2^64. It invokes no indexing, range-construction, findfirst, or membership model. -/
def MembershipLinePoint (range : CartesianStepRange64) (position : Int) : List Int :=
  List.zipWith (fun (reference stride : I64) => membershipSignedResidue
    (reference.val + (position - range.offset.val) * stride.val)) range.ref range.step

private theorem membershipAffineProductBounds (stride position offset length : Int)
    (hstep : -2147483648 ≤ stride ∧ stride ≤ 2147483648)
    (hposition : 1 ≤ position ∧ position ≤ length)
    (hoffset : 1 ≤ offset ∧ offset ≤ length)
    (hlength : length ≤ 2147483648) :
    -(4611686018427387904 : Int) ≤ (position - offset) * stride ∧
      (position - offset) * stride ≤ 4611686018427387904 := by
  have hd : -2147483648 ≤ position - offset ∧ position - offset ≤ 2147483648 := by omega
  by_cases h : 0 ≤ stride
  · have hlo := Int.mul_le_mul_of_nonneg_right hd.1 h
    have hhi := Int.mul_le_mul_of_nonneg_right hd.2 h
    omega
  · have hp : 0 ≤ -stride := by omega
    have hlo := Int.mul_le_mul_of_nonneg_right hd.1 hp
    have hhi := Int.mul_le_mul_of_nonneg_right hd.2 hp
    simp only [Int.mul_neg] at hlo hhi
    omega

/-- With reasonable coordinates and length, every indexed affine point
fits in native Int, for either sign of the stride. -/
theorem membershipAffineFits (reference stride position offset length : Int)
    (href : -2147483648 ≤ reference ∧ reference ≤ 2147483648)
    (hstep : -2147483648 ≤ stride ∧ stride ≤ 2147483648)
    (hposition : 1 ≤ position ∧ position ≤ length)
    (hoffset : 1 ≤ offset ∧ offset ≤ length)
    (hlength : length ≤ 2147483648) :
    IntTy.min .i64 ≤ reference + (position - offset) * stride ∧
      reference + (position - offset) * stride ≤ IntTy.max .i64 := by
  have hproduct := membershipAffineProductBounds stride position offset length
    hstep hposition hoffset hlength
  change -9223372036854775808 ≤ _ ∧ _ ≤ 9223372036854775807
  omega

/-- The reasonable affine point agrees with the integer expression at every
position on the line, regardless of stride sign. -/
theorem membershipLinePointNoWrap (range : CartesianStepRange64) (position : Int)
    (valid : MembershipLineValid range)
    (href : ∀ x ∈ range.ref, -2147483648 ≤ (x : I64).val ∧ x.val ≤ 2147483648)
    (hstep : ∀ x ∈ range.step, -2147483648 ≤ (x : I64).val ∧ x.val ≤ 2147483648)
    (hposition : 1 ≤ position ∧ position ≤ range.len.val)
    (hlen : range.len.val ≤ 2147483648) :
    MembershipLinePoint range position =
      List.zipWith (fun (x y : I64) => x.val + (position - range.offset.val) * y.val)
        range.ref range.step := by
  have offsetBound := valid.2.2.1
  have offset : 1 ≤ range.offset.val ∧ range.offset.val ≤ range.len.val :=
    ⟨valid.2.1, by omega⟩
  have compare (xs ys : List I64)
      (hx : ∀ x ∈ xs, -2147483648 ≤ x.val ∧ x.val ≤ 2147483648)
      (hy : ∀ y ∈ ys, -2147483648 ≤ y.val ∧ y.val ≤ 2147483648) :
      List.zipWith (fun (x y : I64) =>
        membershipSignedResidue (x.val + (position - range.offset.val) * y.val)) xs ys =
      List.zipWith (fun (x y : I64) => x.val + (position - range.offset.val) * y.val) xs ys := by
    induction xs generalizing ys with
    | nil => rfl
    | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys =>
        have head :
            membershipSignedResidue (x.val + (position - range.offset.val) * y.val) =
              x.val + (position - range.offset.val) * y.val :=
          wrapInt_of_inRange .i64 _
            (membershipAffineFits x.val y.val position range.offset.val range.len.val
              (hx x List.mem_cons_self) (hy y List.mem_cons_self) hposition offset hlen)
        simp only [List.zipWith_cons_cons, head,
          ih ys (fun a ha => hx a (List.mem_cons_of_mem x ha))
            (fun b hb => hy b (List.mem_cons_of_mem y hb))]
  exact compare range.ref range.step href hstep

/-- Unchecked native indexing implements the modular affine point, including
when an intermediate offset difference or coordinate product wraps. -/
theorem membershipUnsafeAtPoint (range : CartesianStepRange64) (index : I64) :
    ∃ point, CartesianLine.unsafeAt range index = .ok point ∧
      point.map (fun coordinate => coordinate.val) = MembershipLinePoint range index.val := by
  let displacement := index - range.offset
  have same : JuliaLean.base.int.convert .i64 index = .ok index := by
    unfold JuliaLean.base.int.convert JInt.convert
    rw [dif_pos index.property]
  have indexed : CartesianLine.unsafeAt range index =
      .ok (cartesianAdd range.ref (CartesianLine.scaleInt64 displacement range.step)) := by
    change (do
      let position ← RangeDependencies.liftCore (JuliaLean.base.int.convert .i64 index)
      pure (cartesianAdd range.ref (CartesianLine.scaleInt64 (position - range.offset) range.step))) = _
    rw [same]
    rfl
  refine ⟨_, indexed, ?_⟩
  have castScale (fields : CI) :
      CartesianLine.scaleInt64 displacement fields =
        fields.map (JuliaLean.base.int.mulSame displacement) := by
    unfold CartesianLine.scaleInt64 cartesianInner
    induction fields with
    | nil => rfl
    | cons value rest ih =>
      rw [List.map_cons, List.mapM_cons, ih]
      rfl
  rw [castScale]
  unfold cartesianAdd MembershipLinePoint
  have values (xs ys : CI) :
      (List.zipWith (· + ·) xs
        (ys.map (JuliaLean.base.int.mulSame displacement))).map Subtype.val =
      List.zipWith (fun (x y : I64) => membershipSignedResidue
        (x.val + (index.val - range.offset.val) * y.val)) xs ys := by
    induction xs generalizing ys with
    | nil => rfl
    | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys =>
        have head : (x + JuliaLean.base.int.mulSame displacement y).val =
            membershipSignedResidue (x.val + (index.val - range.offset.val) * y.val) := by
          change wrapInt .i64 (x.val + (JuliaLean.base.int.mulSame displacement y).val) = _
          rw [JuliaLean.Proofs.base.int.mulSame_val]
          change wrapInt .i64 (x.val +
            wrapInt .i64 (wrapInt .i64 (index.val - range.offset.val) * y.val)) = _
          rw [JuliaLean.Proofs.base.int.wrapInt_mul_left, JuliaLean.Proofs.base.int.wrapInt_add_right]
          rfl
        simp only [List.map_cons, List.zipWith_cons_cons, head, ih ys]
  exact values range.ref range.step

/-- The native scalar search recovers the one-based position on either sign
of nonzero stride when subtraction and the returned key fit in Int64. -/
theorem membershipScalarFindFirstAt (r : JuliaLean.base.range.StepRange I64 I64)
    (x : I64) (n : Int)
    (nonempty : RangeDependencies.rangeIsEmpty (.stepped r) = false)
    (low : min r.start.val r.stop.val ≤ x.val)
    (high : x.val ≤ max r.start.val r.stop.val)
    (stride : r.step.val ≠ 0)
    (point : x.val - r.start.val = n * r.step.val)
    (differenceFits : IntTy.min .i64 < x.val - r.start.val ∧
      x.val - r.start.val ≤ IntTy.max .i64)
    (positionFits : 0 ≤ n ∧ n + 1 ≤ IntTy.max .i64) :
    CartesianLine.scalarFindFirst x r = .ok (some (int (n + 1))) := by
  let d := JuliaLean.base.int.sub x r.start
  have dVal : d.val = x.val - r.start.val :=
    (JuliaLean.Proofs.base.int.subWraps_proven .i64 x r.start).trans
      (wrapInt_of_inRange .i64 _ ⟨Int.le_of_lt differenceFits.1, differenceFits.2⟩)
  have below : JuliaLean.base.int.leSame (t := .i64)
      (JuliaLean.base.int.jmin r.start r.stop) x = true := by
    have value := JuliaLean.Proofs.base.int.jmin_val r.start r.stop
    exact (JuliaLean.Proofs.base.int.leSame_eq (t := .i64) _ x).trans
      ((congrArg (fun z : Int => decide (z ≤ x.val)) value).trans (decide_eq_true low))
  have above : JuliaLean.base.int.leSame (t := .i64)
      x (JuliaLean.base.int.jmax r.start r.stop) = true := by
    have value := JuliaLean.Proofs.base.int.jmax_val r.start r.stop
    exact (JuliaLean.Proofs.base.int.leSame_eq (t := .i64) x _).trans
      ((congrArg (fun z : Int => decide (x.val ≤ z)) value).trans (decide_eq_true high))
  have remainder : JuliaLean.base.int.remSame d r.step = .ok (int 0) := by
    simp only [JuliaLean.Proofs.base.int.remSame_eq, stride, ite_false, dVal, point, Int.mul_tmod_left]
    rfl
  have quotient : JuliaLean.base.int.divSame d r.step = .ok (int n) := by
    have notMin : d.val ≠ IntTy.min .i64 := by rw [dVal]; omega
    rw [JuliaLean.Proofs.base.int.divSame_eq]
    have valid : ¬ (r.step.val = 0 ∨
        (IntTy.i64.signed = true ∧ d.val = IntTy.i64.min ∧ r.step.val = -1)) :=
      fun h => h.elim stride (fun exceptional => notMin exceptional.2.1)
    rw [if_neg valid, dVal, point, Int.mul_tdiv_cancel n stride]
    rfl
  have increment : JuliaLean.base.int.add (int n) (int 1) = int (n + 1) := by
    apply Subtype.ext
    have nVal : (int n).val = n := wrapInt_of_inRange .i64 _ (by
      change -9223372036854775808 ≤ n ∧ _; omega)
    change (JuliaLean.base.int.add_int (int n) (int 1)).val = _
    rw [JuliaLean.Proofs.base.int.add_int_val, nVal]
    rfl
  have same : JuliaLean.base.int.convert .i64 (int (n + 1)) = .ok (int (n + 1)) := by
    unfold JuliaLean.base.int.convert JInt.convert
    rw [dif_pos (int (n + 1)).property]
  have zero : JuliaLean.base.int.eqSame (int 0) (int 0) = true := by decide
  unfold CartesianLine.scalarFindFirst JuliaLean.base.array.findfirstStepRange
  simp only [nonempty, Bool.false_eq_true, ite_false]
  erw [below, above]
  simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false]
  change (do
    if !(JuliaLean.base.int.eqSame
        (← RangeDependencies.liftCore (JuliaLean.base.int.remSame d r.step)) (int 0)) then
      return none
    return some (← RangeDependencies.liftCore (JuliaLean.base.int.convert .i64
      (JuliaLean.base.int.add (← RangeDependencies.liftCore (JuliaLean.base.int.divSame d r.step)) (int 1))))) = _
  simp only [remainder, quotient, RangeDependencies.liftCore, Except.mapError, Bind.bind,
    Except.bind, zero, Bool.not_true, Bool.false_eq_true, ite_false, increment, same,
    Pure.pure, Except.pure]

/-- A nonzero-stride search range with two aligned endpoints retains the
exact first and last Cartesian coordinates in the installed colon method. -/
theorem membershipScalarRangeAligned (start step stop : I64) (steps : Int)
    (stride : step.val ≠ 0) (count : 0 ≤ steps)
    (endpoint : stop.val - start.val = steps * step.val) :
    RangeDependencies.makeStep start step stop =
        .ok (⟨start, step, stop⟩ : JuliaLean.base.range.StepRange I64 I64) ∧
      RangeDependencies.rangeIsEmpty (.stepped ⟨start, step, stop⟩) = false := by
  let range : JuliaLean.base.range.StepRange I64 I64 := ⟨start, step, stop⟩
  have nonempty : RangeDependencies.rangeIsEmpty (.stepped range) = false := by
    change ((!JuliaLean.base.int.eqSame start stop) &&
      (JuliaLean.base.int.ltSame (int 0) step != JuliaLean.base.int.ltSame start stop)) = false
    simp only [JuliaLean.Proofs.base.int.eqSame_eq, Models1Group5.Topic9.scalar7_ltSame]
    change ((!decide (start.val = stop.val)) &&
      (decide (0 < step.val) != decide (start.val < stop.val))) = false
    by_cases zero : steps = 0
    · have equal : start.val = stop.val := by
        rw [zero, Int.zero_mul] at endpoint
        omega
      simp [equal]
    · have positive : 0 < steps := by omega
      by_cases rising : 0 < step.val
      · have h := Int.mul_pos positive rising
        have ordered : start.val < stop.val := by omega
        simp [ordered, rising]
      · have h := Int.mul_pos positive (show 0 < -step.val by omega)
        rw [Int.mul_neg] at h
        have ordered : ¬ start.val < stop.val := by omega
        simp [ordered, rising]
  have valid : RangeDependencies.RangeConstructible (.stepped range) := by
    refine ⟨stride, ?_⟩
    rw [if_neg (by simp [nonempty])]
    change (stop.val - start.val) % step.val = 0
    rw [endpoint]
    exact Int.emod_eq_zero_of_dvd ⟨steps, Int.mul_comm _ _⟩
  have normalized := Models1Group5.Topic9.step7_stop_normalized range valid
  refine ⟨?_, nonempty⟩
  change (do let last ← RangeDependencies.stepStop start step stop
             pure (JuliaLean.base.range.StepRange.mk start step last)) = .ok range
  rw [show RangeDependencies.stepStop start step stop = .ok stop from normalized]
  rfl

private theorem membershipScalarWindowBounds (first step last target q steps : Int)
    (nonzero : step ≠ 0) (endpoint : last - first = steps * step)
    (point : q * step = target - first) (count : 0 ≤ steps)
    (inside : min first last ≤ target ∧ target ≤ max first last) :
    0 ≤ q ∧ q ≤ steps := by
  obtain ⟨low, high⟩ := inside
  by_cases rising : 0 < step
  · have ordered : first ≤ last := by
      have := Int.mul_nonneg count (Int.le_of_lt rising)
      omega
    rw [Int.min_eq_left ordered] at low
    rw [Int.max_eq_right ordered] at high
    exact ⟨Int.le_of_mul_le_mul_right (by rw [Int.zero_mul, point]; omega) rising,
      Int.le_of_mul_le_mul_right (by rw [point]; omega) rising⟩
  · have falling : 0 < -step := by omega
    have ordered : last ≤ first := by
      have h := Int.mul_nonneg count (Int.le_of_lt falling)
      rw [Int.mul_neg] at h
      omega
    rw [Int.min_eq_right ordered] at low
    rw [Int.max_eq_left ordered] at high
    exact ⟨Int.le_of_mul_le_mul_right (by rw [Int.zero_mul, Int.mul_neg, point]; omega) falling,
      Int.le_of_mul_le_mul_right (by rw [Int.mul_neg, Int.mul_neg, point]; omega) falling⟩

/-- An aligned scalar range rejects targets outside the endpoint interval
or off its stride. Otherwise the installed search returns the exact key. -/
theorem membershipScalarFindFirstAligned (start step stop x : I64) (steps : Int)
    (stride : step.val ≠ 0) (count : 0 ≤ steps)
    (endpoint : stop.val - start.val = steps * step.val)
    (differenceFits : IntTy.min .i64 < x.val - start.val ∧
      x.val - start.val ≤ IntTy.max .i64)
    (positionFits : steps + 1 ≤ IntTy.max .i64) :
    let d := x.val - start.val
    CartesianLine.scalarFindFirst x ⟨start, step, stop⟩ =
      .ok (if (min start.val stop.val ≤ x.val ∧ x.val ≤ max start.val stop.val) ∧
              d.tmod step.val = 0 then
        some (int (d.tdiv step.val + 1)) else none) := by
  dsimp only
  let r : JuliaLean.base.range.StepRange I64 I64 := ⟨start, step, stop⟩
  let d := x.val - start.val
  let inside := min start.val stop.val ≤ x.val ∧ x.val ≤ max start.val stop.val
  obtain ⟨_, nonempty⟩ := membershipScalarRangeAligned start step stop steps stride count endpoint
  change CartesianLine.scalarFindFirst x r =
    .ok (if inside ∧ d.tmod step.val = 0 then some (int (d.tdiv step.val + 1)) else none)
  by_cases found : inside ∧ d.tmod step.val = 0
  · rw [ite_eq_left found]
    let q := d.tdiv step.val
    have product : q * step.val = d := Int.tdiv_mul_cancel_of_tmod_eq_zero found.2
    have position := membershipScalarWindowBounds _ _ _ _ _ _ stride endpoint product
      count found.1
    exact membershipScalarFindFirstAt r x q nonempty found.1.1 found.1.2 stride
      product.symm differenceFits ⟨position.1, by omega⟩
  · rw [ite_eq_right found]
    have lower : JuliaLean.base.int.leSame (t := .i64) (JuliaLean.base.int.jmin start stop) x =
        decide (min start.val stop.val ≤ x.val) :=
      (JuliaLean.Proofs.base.int.leSame_eq (t := .i64) _ x).trans
        (congrArg (fun z : Int => decide (z ≤ x.val)) (JuliaLean.Proofs.base.int.jmin_val start stop))
    have upper : JuliaLean.base.int.leSame (t := .i64) x (JuliaLean.base.int.jmax start stop) =
        decide (x.val ≤ max start.val stop.val) :=
      (JuliaLean.Proofs.base.int.leSame_eq (t := .i64) x _).trans
        (congrArg (fun z : Int => decide (x.val ≤ z)) (JuliaLean.Proofs.base.int.jmax_val start stop))
    unfold CartesianLine.scalarFindFirst JuliaLean.base.array.findfirstStepRange
    dsimp only [r]
    simp only [nonempty, Bool.false_eq_true, ite_false]
    erw [lower, upper]
    rw [← Bool.decide_and]
    by_cases bounded : inside
    · have gate : decide (min start.val stop.val ≤ x.val ∧ x.val ≤ max start.val stop.val) = true :=
        decide_eq_true bounded
      rw [gate]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      have notAligned : d.tmod step.val ≠ 0 := fun aligned => found ⟨bounded, aligned⟩
      have difference : (JuliaLean.base.int.sub x start).val = d :=
        (JuliaLean.Proofs.base.int.subWraps_proven .i64 x start).trans
          (wrapInt_of_inRange .i64 _ ⟨Int.le_of_lt differenceFits.1, differenceFits.2⟩)
      have remainder : JuliaLean.base.int.remSame (JuliaLean.base.int.sub x start) step =
          .ok (int (d.tmod step.val)) := by
        rw [JuliaLean.Proofs.base.int.remSame_eq, ite_eq_right stride, difference]
        rfl
      have residue : (int (d.tmod step.val)).val = d.tmod step.val := by
        change wrapInt .i64 (d.tmod step.val) = d.tmod step.val
        apply wrapInt_of_inRange
        have bounds := JuliaLean.Proofs.base.int.tmod_between d step.val
        by_cases sign : 0 ≤ d
        · have := bounds.1 sign
          change IntTy.min .i64 < d ∧ d ≤ IntTy.max .i64 at differenceFits
          change -9223372036854775808 ≤ _ ∧ _ ≤ 9223372036854775807
          have max : d ≤ 9223372036854775807 := differenceFits.2
          omega
        · have := bounds.2 (by omega)
          have min : -9223372036854775808 < d := differenceFits.1
          change -9223372036854775808 ≤ _ ∧ _ ≤ 9223372036854775807
          omega
      have zero : JuliaLean.base.int.eqSame (int (d.tmod step.val)) (int 0) = false := by
        rw [JuliaLean.Proofs.base.int.eqSame_eq, residue]
        exact decide_eq_false notAligned
      erw [remainder]
      simp only [RangeDependencies.liftCore, Except.mapError, Bind.bind, Except.bind]
      exact ite_eq_left (congrArg (! ·) zero)
    · have gate : decide (min start.val stop.val ≤ x.val ∧ x.val ≤ max start.val stop.val) = false :=
        decide_eq_false bounded
      rw [gate]
      rfl

/-- The scalar coordinate search on a reasonable Cartesian line cannot
overflow in endpoint separation, subtraction, division, or key conversion. -/
theorem membershipSearchAffineCoordinate (ref step target : I64) (len offset : Int)
    (refBound : -2147483648 ≤ ref.val ∧ ref.val ≤ 2147483648)
    (stepBound : -2147483648 ≤ step.val ∧ step.val ≤ 2147483648)
    (queryBound : -2147483648 ≤ target.val ∧ target.val ≤ 2147483648)
    (stride : step.val ≠ 0) (lenBound : 1 ≤ len ∧ len ≤ 2147483648)
    (offsetBound : 1 ≤ offset ∧ offset ≤ len) :
    let first := int (ref.val + (1 - offset) * step.val)
    let last := int (ref.val + (len - offset) * step.val)
    let d := target.val - first.val
    RangeDependencies.makeStep first step last = .ok ⟨first, step, last⟩ ∧
      CartesianLine.scalarFindFirst target ⟨first, step, last⟩ =
        .ok (if (min first.val last.val ≤ target.val ∧ target.val ≤ max first.val last.val) ∧
              d.tmod step.val = 0 then some (int (d.tdiv step.val + 1)) else none) := by
  dsimp only
  let first := int (ref.val + (1 - offset) * step.val)
  let last := int (ref.val + (len - offset) * step.val)
  have lo : first.val = ref.val + (1 - offset) * step.val :=
    wrapInt_of_inRange .i64 _ (membershipAffineFits _ _ _ _ _ refBound stepBound
      ⟨by omega, lenBound.1⟩ offsetBound lenBound.2)
  have hi : last.val = ref.val + (len - offset) * step.val :=
    wrapInt_of_inRange .i64 _ (membershipAffineFits _ _ _ _ _ refBound stepBound
      ⟨lenBound.1, Int.le_refl _⟩ offsetBound lenBound.2)
  have aligned : last.val - first.val = (len - 1) * step.val := by
    rw [hi, lo, Int.sub_mul, Int.sub_mul, Int.sub_mul]
    omega
  have differenceFits : IntTy.min .i64 < target.val - first.val ∧
      target.val - first.val ≤ IntTy.max .i64 := by
    have bounds := membershipAffineProductBounds step.val 1 offset len stepBound
      ⟨by omega, lenBound.1⟩ offsetBound lenBound.2
    rw [lo]
    change -9223372036854775808 < _ ∧ _ ≤ 9223372036854775807
    omega
  have positionFits : len - 1 + 1 ≤ IntTy.max .i64 := by
    change _ ≤ 9223372036854775807
    omega
  exact ⟨(membershipScalarRangeAligned first step last _ stride (by omega) aligned).1,
    membershipScalarFindFirstAligned first step last target (len - 1) stride (by omega)
      aligned differenceFits positionFits⟩

private theorem membershipScalarWindowAt (first step last q steps : Int)
    (endpoint : last - first = steps * step) (valid : 0 ≤ q ∧ q ≤ steps) :
    min first last ≤ first + q * step ∧ first + q * step ≤ max first last := by
  by_cases rising : 0 ≤ step
  · have nonnegative := Int.mul_nonneg valid.1 rising
    have upper := Int.mul_le_mul_of_nonneg_right valid.2 rising
    have ordered : first ≤ last := by omega
    rw [Int.min_eq_left ordered, Int.max_eq_right ordered]
    omega
  · have nonnegative := Int.mul_nonneg valid.1 (show 0 ≤ -step by omega)
    have upper := Int.mul_le_mul_of_nonneg_right valid.2 (show 0 ≤ -step by omega)
    rw [Int.mul_neg] at nonnegative
    rw [Int.mul_neg, Int.mul_neg] at upper
    have ordered : last ≤ first := by omega
    rw [Int.min_eq_right ordered, Int.max_eq_left ordered]
    omega

private theorem membershipScalarKeySpec (first step last target : I64) (len : Int)
    (nonzero : step.val ≠ 0) (count : 1 ≤ len ∧ len ≤ 2147483648)
    (endpoint : last.val - first.val = (len - 1) * step.val) :
    let d := target.val - first.val
    match (if (min first.val last.val ≤ target.val ∧ target.val ≤ max first.val last.val) ∧
              d.tmod step.val = 0 then some (int (d.tdiv step.val + 1)) else none) with
    | none => ¬ ∃ p : Int, 1 ≤ p ∧ p ≤ len ∧ target.val = first.val + (p - 1) * step.val
    | some key => 1 ≤ key.val ∧ key.val ≤ len ∧
        target.val = first.val + (key.val - 1) * step.val := by
  dsimp only
  let d := target.val - first.val
  let inside := min first.val last.val ≤ target.val ∧ target.val ≤ max first.val last.val
  by_cases gate : inside ∧ d.tmod step.val = 0
  · rw [ite_eq_left gate]
    let q := d.tdiv step.val
    have product : q * step.val = d := Int.tdiv_mul_cancel_of_tmod_eq_zero gate.2
    have bounds := membershipScalarWindowBounds _ _ _ _ _ _ nonzero endpoint product
      (by omega) gate.1
    have key : (int (q + 1)).val = q + 1 := wrapInt_of_inRange .i64 _ (by
      change -9223372036854775808 ≤ q + 1 ∧ q + 1 ≤ 9223372036854775807
      omega)
    change 1 ≤ (int (q + 1)).val ∧ (int (q + 1)).val ≤ len ∧
      target.val = first.val + ((int (q + 1)).val - 1) * step.val
    rw [key, Int.add_sub_cancel, product]
    dsimp [d]
    omega
  · rw [ite_eq_right gate]
    rintro ⟨p, low, high, point⟩
    apply gate
    refine ⟨?_, ?_⟩
    · dsimp only [inside]
      rw [point]
      exact membershipScalarWindowAt _ _ _ _ _ endpoint (by omega)
    · change (target.val - first.val).tmod step.val = 0
      have difference : target.val - first.val = (p - 1) * step.val := by omega
      rw [difference, Int.mul_tmod_left]

private theorem membershipSafeLookup (fields : CI) (k : Nat) :
    JuliaLean.base.tuple.safeGetindex fields ((k : Int) + 1) = fields[k]? := by
  have positive : 1 ≤ (k : Int) + 1 := by omega
  simp only [JuliaLean.base.tuple.safeGetindex, ite_eq_left positive, Int.add_sub_cancel,
    Int.toNat_natCast]

private theorem membershipCoordinateAtOfLookup (fields : CI) (index value : I64)
    (lookup : JuliaLean.base.tuple.safeGetindex fields index.val = some value) :
    CartesianLine.coordinateAt fields index = .ok value := by
  unfold CartesianLine.coordinateAt
  rw [lookup]

private theorem membershipCoordinateAtIndex (fields : CI) (k : Nat) (value : I64)
    (found : fields[k]? = some value) (fits : (k : Int) + 1 ≤ IntTy.max .i64) :
    CartesianLine.coordinateAt fields (int ((k : Int) + 1)) = .ok value := by
  have val : (int ((k : Int) + 1)).val = (k : Int) + 1 :=
    wrapInt_of_inRange .i64 _ ⟨by change -9223372036854775808 ≤ _; omega, fits⟩
  have lookup : JuliaLean.base.tuple.safeGetindex fields (int ((k : Int) + 1)).val =
      some value :=
    (congrArg (JuliaLean.base.tuple.safeGetindex fields) val).trans
      ((membershipSafeLookup fields k).trans found)
  exact membershipCoordinateAtOfLookup fields _ value lookup

/-- Select the same stored coordinate from the native indexed point and
from the mathematical affine expression. -/
theorem membershipUnsafeAtCoordinate (range : CartesianStepRange64) (index : I64)
    (k : Nat) (ref step : I64)
    (reference : range.ref[k]? = some ref) (stride : range.step[k]? = some step)
    (fits : (k : Int) + 1 ≤ IntTy.max .i64) :
    ∃ point,
      CartesianLine.unsafeAt range index = .ok point ∧
      CartesianLine.coordinateAt point (int ((k : Int) + 1)) =
        .ok (int (ref.val + (index.val - range.offset.val) * step.val)) := by
  obtain ⟨point, computed, values⟩ := membershipUnsafeAtPoint range index
  refine ⟨point, computed, ?_⟩
  have lookup := congrArg (fun fields : List Int => fields[k]?) values
  change (point.map (fun coordinate => coordinate.val))[k]? =
    (MembershipLinePoint range index.val)[k]? at lookup
  rw [List.getElem?_map, MembershipLinePoint, List.getElem?_zipWith, reference, stride] at lookup
  cases found : point[k]? with
  | none => rw [found] at lookup; cases lookup
  | some value =>
    rw [found] at lookup
    have exactValue : value = int (ref.val + (index.val - range.offset.val) * step.val) :=
      Subtype.ext (Option.some.inj lookup)
    rw [← exactValue]
    exact membershipCoordinateAtIndex point k value found fits

private theorem membershipCheckindexInRange (count index : I64)
    (inRange : 1 ≤ index.val ∧ index.val ≤ count.val) :
    JuliaLean.base.abstractarray.checkindexOneTo count index = true := by
  rw [Models1Group5.Topic9.scalar7_checkindex]
  have maxCount := count.property.2
  change count.val ≤ 9223372036854775807 at maxCount
  have modulus : ((2 : Int)^64) = 18446744073709551616 := by decide
  rw [modulus, Int.emod_eq_of_lt (by omega : 0 ≤ index.val - 1) (by omega),
    Int.emod_eq_of_lt (by omega : 0 ≤ count.val) (by omega)]
  exact decide_eq_true (by omega)

/-- Within the declared index interval the checked access returns the same
affine point as the unchecked access. -/
theorem membershipIndexAtPoint (range : CartesianStepRange64) (index : I64)
    (inRange : 1 ≤ index.val ∧ index.val ≤ range.len.val) :
    ∃ point, CartesianLine.indexAt range index = .ok point ∧
      point.map (fun coordinate => coordinate.val) = MembershipLinePoint range index.val := by
  obtain ⟨point, computed, values⟩ := membershipUnsafeAtPoint range index
  refine ⟨point, ?_, values⟩
  have checked : CartesianLine.checkbounds range index = .ok () := by
    unfold CartesianLine.checkbounds
    change (if !JuliaLean.base.abstractarray.checkindexOneTo range.len index then
      (Except.error (.jl .boundsError) : RegionResult Unit) else Except.ok ()) = _
    rw [membershipCheckindexInRange range.len index inRange]
    rfl
  change (do CartesianLine.checkbounds range index; CartesianLine.unsafeAt range index) = _
  rw [checked]
  exact computed

/-- If every stored stride is zero, every affine point is the same. -/
theorem membershipLinePointConstant (range : CartesianStepRange64) (p q : Int)
    (steps : ∀ value ∈ range.step, (value : I64).val = 0) :
    MembershipLinePoint range p = MembershipLinePoint range q := by
  unfold MembershipLinePoint
  generalize range.ref = refs
  revert steps
  generalize range.step = strides
  induction refs generalizing strides with
  | nil => intros; rfl
  | cons ref refs ih =>
    cases strides with
    | nil => intros; rfl
    | cons step strides =>
      intro steps
      have zero := steps step List.mem_cons_self
      simp only [List.zipWith_cons_cons, zero, Int.mul_zero,
        Int.add_zero, ih strides (fun value member => steps value (List.mem_cons_of_mem _ member))]

private theorem membershipAffinePositionUnique (reference stride offset p q : Int)
    (nonzero : stride ≠ 0)
    (equal : reference + (p - offset) * stride = reference + (q - offset) * stride) :
    p = q := by
  have products : (p - offset) * stride = (q - offset) * stride := by omega
  have displacements := Int.eq_of_mul_eq_mul_right nonzero products
  omega

/-- A nonzero stride in any coordinate makes the full affine point injective
on the reasonable line's index interval. -/
theorem membershipLinePointUnique (range : CartesianStepRange64) (p q : Int)
    (valid : MembershipLineValid range)
    (refs : ∀ x ∈ range.ref, -2147483648 ≤ (x : I64).val ∧ x.val ≤ 2147483648)
    (steps : ∀ x ∈ range.step, -2147483648 ≤ (x : I64).val ∧ x.val ≤ 2147483648)
    (pIn : 1 ≤ p ∧ p ≤ range.len.val) (qIn : 1 ≤ q ∧ q ≤ range.len.val)
    (lengthFits : range.len.val ≤ 2147483648)
    (k : Nat) (ref step : I64)
    (refAt : range.ref[k]? = some ref) (stepAt : range.step[k]? = some step)
    (nonzero : step.val ≠ 0)
    (equal : MembershipLinePoint range p = MembershipLinePoint range q) :
    p = q := by
  have atK := congrArg (fun fields : List Int => fields[k]?) equal
  change (MembershipLinePoint range p)[k]? = (MembershipLinePoint range q)[k]? at atK
  rw [membershipLinePointNoWrap range p valid refs steps pIn lengthFits,
    membershipLinePointNoWrap range q valid refs steps qIn lengthFits] at atK
  simp only [List.getElem?_zipWith, refAt, stepAt] at atK
  exact membershipAffinePositionUnique ref.val step.val range.offset.val p q nonzero
    (Option.some.inj atK)

private theorem membershipHitCoordinate (range : CartesianStepRange64) (x : CI)
    (p : Int) (k : Nat) (ref step target : I64)
    (valid : MembershipLineValid range)
    (refs : ∀ v ∈ range.ref, -2147483648 ≤ (v : I64).val ∧ v.val ≤ 2147483648)
    (steps : ∀ v ∈ range.step, -2147483648 ≤ (v : I64).val ∧ v.val ≤ 2147483648)
    (pIn : 1 ≤ p ∧ p ≤ range.len.val) (lengthFits : range.len.val ≤ 2147483648)
    (refAt : range.ref[k]? = some ref) (stepAt : range.step[k]? = some step)
    (targetAt : x[k]? = some target)
    (hit : x.map (fun coordinate => coordinate.val) = MembershipLinePoint range p) :
    target.val = ref.val + (p - range.offset.val) * step.val := by
  have atK := congrArg (fun fields : List Int => fields[k]?) hit
  change (x.map (fun coordinate => coordinate.val))[k]? =
    (MembershipLinePoint range p)[k]? at atK
  rw [membershipLinePointNoWrap range p valid refs steps pIn lengthFits] at atK
  simp only [List.getElem?_map, targetAt, List.getElem?_zipWith, refAt, stepAt] at atK
  exact Option.some.inj atK

private theorem membershipCartesianEqTrue (left right : CI) :
    cartesianEq left right = true ↔
      left.map (fun coordinate => coordinate.val) = right.map (fun coordinate => coordinate.val) := by
  rw [cartesianEq, beq_iff_eq]
  constructor
  · rintro rfl
    rfl
  · intro values
    induction left generalizing right with
    | nil => exact (List.map_eq_nil_iff.mp values.symm).symm
    | cons a left ih =>
      cases right with
      | nil => simp at values
      | cons b right =>
        simp only [List.map_cons, List.cons.injEq] at values ⊢
        exact ⟨Subtype.ext values.1, ih right values.2⟩

private abbrev MembershipAffineHit (range : CartesianStepRange64) (x : CI) : Prop :=
  ∃ p : Int, 1 ≤ p ∧ p ≤ range.len.val ∧
    x.map (fun coordinate => coordinate.val) = MembershipLinePoint range p

private theorem membershipPivotCandidate (range : CartesianStepRange64) (x : CI)
    (k : Nat) (ref step target : I64)
    (valid : MembershipLineValid range)
    (refs : ∀ v ∈ range.ref, -2147483648 ≤ (v : I64).val ∧ v.val ≤ 2147483648)
    (steps : ∀ v ∈ range.step, -2147483648 ≤ (v : I64).val ∧ v.val ≤ 2147483648)
    (query : -2147483648 ≤ target.val ∧ target.val ≤ 2147483648)
    (len : 1 ≤ range.len.val ∧ range.len.val ≤ 2147483648)
    (refAt : range.ref[k]? = some ref) (stepAt : range.step[k]? = some step)
    (targetAt : x[k]? = some target) (nonzero : step.val ≠ 0) :
    let first := int (ref.val + (1 - range.offset.val) * step.val)
    let last := int (ref.val + (range.len.val - range.offset.val) * step.val)
    RangeDependencies.makeStep first step last = .ok ⟨first, step, last⟩ ∧
      ∃ found, CartesianLine.scalarFindFirst target ⟨first, step, last⟩ = .ok found ∧
        match found with
        | none => ¬ MembershipAffineHit range x
        | some key =>
            ∃ point, CartesianLine.indexAt range key = .ok point ∧
              (cartesianEq point x = true ↔ MembershipAffineHit range x) := by
  dsimp only
  let first := int (ref.val + (1 - range.offset.val) * step.val)
  let last := int (ref.val + (range.len.val - range.offset.val) * step.val)
  have offset : 1 ≤ range.offset.val ∧ range.offset.val ≤ range.len.val := by
    exact ⟨valid.2.1, by have := valid.2.2.1; omega⟩
  have refBound := refs ref (List.mem_of_getElem? refAt)
  have stepBound := steps step (List.mem_of_getElem? stepAt)
  obtain ⟨colon, search⟩ := membershipSearchAffineCoordinate ref step target
    range.len.val range.offset.val refBound stepBound query nonzero len offset
  refine ⟨colon, _, search, ?_⟩
  have firstVal : first.val = ref.val + (1 - range.offset.val) * step.val :=
    wrapInt_of_inRange .i64 _ (membershipAffineFits _ _ _ _ _ refBound stepBound
      ⟨by omega, len.1⟩ offset len.2)
  have lastVal : last.val = ref.val + (range.len.val - range.offset.val) * step.val :=
    wrapInt_of_inRange .i64 _ (membershipAffineFits _ _ _ _ _ refBound stepBound
      ⟨len.1, Int.le_refl _⟩ offset len.2)
  have normalized (p : Int) : first.val + (p - 1) * step.val =
      ref.val + (p - range.offset.val) * step.val := by
    rw [firstVal, Int.sub_mul, Int.sub_mul, Int.sub_mul]
    omega
  have endpoint : last.val - first.val = (range.len.val - 1) * step.val := by
    have h := normalized range.len.val
    rw [lastVal]
    omega
  have spec := membershipScalarKeySpec first step last target range.len.val nonzero len endpoint
  dsimp only at spec
  revert spec
  generalize (if (min first.val last.val ≤ target.val ∧ target.val ≤ max first.val last.val) ∧
          (target.val - first.val).tmod step.val = 0 then
      some (int ((target.val - first.val).tdiv step.val + 1)) else none) = found
  cases found with
  | none =>
    intro noHit
    rintro ⟨p, low, high, hit⟩
    apply noHit
    exact ⟨p, low, high, (membershipHitCoordinate range x p k ref step target valid refs steps
      ⟨low, high⟩ len.2 refAt stepAt targetAt hit).trans (normalized p).symm⟩
  | some key =>
    rintro ⟨low, high, scalarHit⟩
    obtain ⟨point, index, values⟩ := membershipIndexAtPoint range key ⟨low, high⟩
    refine ⟨point, index, ?_⟩
    rw [membershipCartesianEqTrue, values]
    constructor
    · intro matchPoint
      exact ⟨key.val, low, high, matchPoint.symm⟩
    · rintro ⟨p, lo, hi, hit⟩
      have same := membershipHitCoordinate range x p k ref step target valid refs steps
        ⟨lo, hi⟩ len.2 refAt stepAt targetAt hit
      have keyEq := membershipAffinePositionUnique ref.val step.val range.offset.val p key.val
        nonzero (same.symm.trans (scalarHit.trans (normalized key.val)))
      rw [← keyEq]
      exact hit.symm

/-- Independent public membership candidate over every constructible concrete
StepRangeLen of CartesianIndex values. It includes empty and rank-zero ranges,
all reference offsets, zero/negative strides, and all coordinate extrema.
Source scalar search/overflow behavior is allowed to refute this unproved
promise; no overflow premise is inserted to hide such a counterexample.
Source: base/multidimensional.jl:193-208; base/range.jl:512-525,986-989;
doc/src/manual/integers-and-floating-point-numbers.md:231-249. -/
def RangeMembershipConcreteGeometry : Prop :=
  ∀ (x : CI) (range : CartesianStepRange64), MembershipLineValid range →
    x.length = range.ref.length →
    match cartesianRangeMembership concreteMembershipOps x range with
    | .ok (.inl answer) =>
        answer = true ↔ ∃ position : Int, 1 ≤ position ∧ position ≤ range.len.val ∧
          x.map (fun coordinate => coordinate.val) = MembershipLinePoint range position
    | .ok (.inr impossible) => nomatch impossible
    | .error _ => False

private theorem membershipNativeEmptyTest (range : CartesianStepRange64) :
    CartesianLine.isEmpty range = .ok (decide (range.len.val = 0)) := by
  change Except.ok (JuliaLean.base.int.eqSame range.len (int 0)) = _
  rw [JuliaLean.Proofs.base.int.eqSame_eq]
  rfl

private theorem membershipEmptyReturn {R V S Q K O : Type}
    (ops : RangeMembershipOps (Except MembershipBaseError) R V S Q K O)
    (x : CI) (range : R) (empty : ops.isempty range = .ok (.inl true)) :
    cartesianRangeMembership ops x range = .ok (.inl false) := by
  unfold cartesianRangeMembership
  rw [empty]
  rfl

private theorem membershipConcreteEmptyTest (range : CartesianStepRange64) (empty : Bool)
    (check : CartesianLine.isEmpty range = .ok empty) :
    concreteMembershipOps.isempty range = .ok (.inl empty) := by
  simp only [concreteMembershipOps, check, membershipLift, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

/-- Empty Cartesian lines reject any query before reading the endpoints. -/
theorem membershipNativeEmpty (x : CI) (range : CartesianStepRange64)
    (empty : range.len.val = 0) :
    cartesianRangeMembership concreteMembershipOps x range = .ok (.inl false) := by
  have check : CartesianLine.isEmpty range = .ok true :=
    (membershipNativeEmptyTest range).trans (congrArg Except.ok (decide_eq_true empty))
  exact membershipEmptyReturn concreteMembershipOps x range
    (membershipConcreteEmptyTest range true check)

private theorem membershipRankZeroReturn {R V S Q K O : Type}
    (ops : RangeMembershipOps (Except MembershipBaseError) R V S Q K O)
    (range : R) (stride last : MembershipValue V)
    (empty : ops.isempty range = .ok (.inl false))
    (firstRun : ops.first range = .ok (.cartesian []))
    (stepRun : ops.step range = .ok stride)
    (lastRun : ops.last range = .ok last) :
    cartesianRangeMembership ops [] range = .ok (.inl true) := by
  unfold cartesianRangeMembership
  rw [empty]
  change (do
    let first ← ops.first range
    let _ ← ops.step range
    let _ ← ops.last range
    membershipEqualRight ops [] first) = _
  rw [firstRun]
  change (do
    let _ ← ops.step range
    let _ ← ops.last range
    membershipEqualRight ops [] (.cartesian [])) = _
  rw [stepRun]
  change (do
    let _ ← ops.last range
    membershipEqualRight ops [] (.cartesian [])) = _
  rw [lastRun]
  rfl

private theorem membershipConcreteFirst (range : CartesianStepRange64) {fields : CI}
    (found : CartesianLine.first range = .ok fields) :
    concreteMembershipOps.first range = .ok (.cartesian fields) := by
  simp only [concreteMembershipOps, found, membershipLift, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

private theorem membershipConcreteLast (range : CartesianStepRange64) {fields : CI}
    (found : CartesianLine.last range = .ok fields) :
    concreteMembershipOps.last range = .ok (.cartesian fields) := by
  simp only [concreteMembershipOps, found, membershipLift, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

/-- At rank zero, a valid line contains the empty index exactly when it has
an element. The length determines the result regardless of the reference offset. -/
theorem membershipNativeRankZero (range : CartesianStepRange64)
    (valid : MembershipLineValid range) (rank : range.ref = []) :
    cartesianRangeMembership concreteMembershipOps [] range =
      .ok (.inl (decide (1 ≤ range.len.val))) := by
  by_cases empty : range.len.val = 0
  · rw [membershipNativeEmpty [] range empty, empty]
    rfl
  · have positive : 1 ≤ range.len.val := by have := valid.1; omega
    have check : CartesianLine.isEmpty range = .ok false :=
      (membershipNativeEmptyTest range).trans (congrArg Except.ok (decide_eq_false empty))
    have atEmpty (index : I64) : CartesianLine.unsafeAt range index = .ok [] := by
      obtain ⟨point, ran, observed⟩ := membershipUnsafeAtPoint range index
      have noFields : point = [] := by
        simp only [MembershipLinePoint, rank, List.zipWith_nil_left] at observed
        exact List.map_eq_nil_iff.mp observed
      rw [ran, noFields]
    have first : CartesianLine.first range = .ok [] := atEmpty (int 1)
    have last : CartesianLine.last range = .ok [] := atEmpty range.len
    rw [decide_eq_true positive]
    exact membershipRankZeroReturn concreteMembershipOps range _ _
      (membershipConcreteEmptyTest range false check) (membershipConcreteFirst range first)
      rfl (membershipConcreteLast range last)

private abbrev MembershipNativeOps :=
  RangeMembershipOps (Except MembershipBaseError) CartesianStepRange64 Empty Empty Empty Empty Empty

private def membershipScan {m : Type → Type} [Monad m] [MonadExceptOf MembershipBaseError m]
    {R V S Q K O : Type} (ops : RangeMembershipOps m R V S Q K O) (x : CI)
    (range : R) (first stride last : MembershipValue V) (positions : List Nat) :
    m (Sum Bool O) := do
  for position in positions do
    let index := JuliaLean.base.int.add (int position) (int 1)
    let component ← membershipComponent ops stride index
    let zero ← membershipBool (← membershipIszero ops component)
    if !zero then
      let target ← membershipLift (CartesianLine.coordinateAt x index)
      let firstComponent ← membershipComponent ops first index
      let stepComponent ← membershipComponent ops stride index
      let lastComponent ← membershipComponent ops last index
      let scalarRange ← membershipColon ops firstComponent stepComponent lastComponent
      let found ← membershipFindfirst ops target scalarRange
      match found with
      | none => return .inl false
      | some found =>
        let absent ← match found with
          | .native _ => pure false
          | .other value => do membershipBool (← ops.otherIsnothing value)
        if absent then return .inl false
        let value ← ops.getindex range found
        return ← membershipEqualLeft ops value x
  membershipEqualRight ops x first

private abbrev membershipNativeScan (ops : MembershipNativeOps) (x : CI)
    (range : CartesianStepRange64) (first stride last : CI) (positions : List Nat) :=
  membershipScan ops x range (.cartesian first) (.cartesian stride) (.cartesian last) positions

private theorem membershipScanPrelude {m : Type → Type} [Monad m]
    [MonadExceptOf MembershipBaseError m] {R V S Q K O : Type}
    (ops : RangeMembershipOps m R V S Q K O) (x : CI) (range : R) :
    cartesianRangeMembership ops x range = (do
      if ← membershipBool (← ops.isempty range) then return .inl false
      let first ← ops.first range
      let stride ← ops.step range
      let last ← ops.last range
      membershipScan ops x range first stride last (List.range x.length)) := rfl

private theorem membershipRunBind {W E A B : Type} (action : MembershipEffects W E A)
    (next : A → MembershipEffects W E B) (initial : W) :
    membershipRun (action >>= next) initial =
      match membershipRun action initial with
      | none => none
      | some (.error error, final) => some (.error error, final)
      | some (.ok value, final) => membershipRun (next value) final := by
  unfold membershipRun
  simp only [ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
    StateT.bind, Option.bind]
  cases action initial with
  | none => rfl
  | some pair =>
      obtain ⟨reply, final⟩ := pair
      cases reply with
      | error _ => rfl
      | ok reply =>
          cases reply <;> rfl

private theorem membershipRunObserve {W E Event A : Type}
    (action : MembershipEffects W E A) (emit : MembershipResult E A → Event)
    (initial : W) (past : List (W × W × Event)) :
    membershipRun (observeMembershipAction action emit) (initial, past) =
      (membershipRun action initial).map fun (reply, final) =>
        (reply, (final, past ++ [(initial, final, emit reply)])) := by
  unfold membershipRun observeMembershipAction
  simp only [ExceptT.run_mk]
  cases action.run.run initial with
  | none => rfl
  | some pair => obtain ⟨reply, final⟩ := pair; rfl

private inductive MembershipCallChain {W Event : Type} :
    W → W → List (W × W × Event) → Prop
  | nil (state : W) : MembershipCallChain state state []
  | cons (start next final : W) (event : Event) (tail : List (W × W × Event)) :
      MembershipCallChain next final tail →
      MembershipCallChain start final ((start, next, event) :: tail)

private theorem membershipCallChainAppend {W Event : Type} {start middle final : W}
    {before after : List (W × W × Event)}
    (first : MembershipCallChain start middle before) (next : MembershipCallChain middle final after) :
    MembershipCallChain start final (before ++ after) := by
  induction first with
  | nil _ => exact next
  | cons start middle _ event tail _ ih => exact .cons start middle final event _ (ih next)

private theorem membershipCallChainThread {W Event : Type} {initial final : W}
    {records : List (W × W × Event)} (chain : MembershipCallChain initial final records) :
    MembershipStateThread initial final records := by
  induction chain with
  | nil _ => simp [MembershipStateThread]
  | cons start next final event tail chain ih =>
      refine ⟨rfl, ?_, ?_⟩
      · intro record found
        cases tail with
        | nil => cases found; exact ih.1
        | cons head tail => exact ih.2.1 record found
      · intro i left right found later
        cases i with
        | zero =>
            cases found
            cases tail with
            | nil => cases later
            | cons head tail => cases later; exact ih.1.symm
        | succ i => exact ih.2.2 i left right found later

private def MembershipRecorded {W E Event A : Type}
    (action : MembershipEffects (W × List (W × W × Event)) E A)
    (trace : List Event → MembershipResult E A → Prop) : Prop :=
  ∀ initial past, match membershipRun action (initial, past) with
  | none => True
  | some (reply, (final, records)) =>
      ∃ fresh, records = past ++ fresh ∧ MembershipCallChain initial final fresh ∧
        trace (fresh.map fun record => record.2.2) reply

private theorem membershipRecordedObserve {W E Event A : Type}
    (action : MembershipEffects W E A) (emit : MembershipResult E A → Event) :
    MembershipRecorded (observeMembershipAction action emit) (fun events reply => events = [emit reply]) := by
  intro initial past
  rw [membershipRunObserve]
  cases membershipRun action initial with
  | none => trivial
  | some pair =>
      obtain ⟨reply, final⟩ := pair
      exact ⟨[(initial, final, emit reply)], rfl, .cons _ _ _ _ _ (.nil _), rfl⟩

private theorem membershipRecordedBind {W E Event A B : Type}
    {action : MembershipEffects (W × List (W × W × Event)) E A}
    {next : A → MembershipEffects (W × List (W × W × Event)) E B}
    {firstTrace : List Event → MembershipResult E A → Prop}
    {nextTrace : A → List Event → MembershipResult E B → Prop}
    {trace : List Event → MembershipResult E B → Prop}
    (first : MembershipRecorded action firstTrace)
    (rest : ∀ value, MembershipRecorded (next value) (nextTrace value))
    (failed : ∀ events error, firstTrace events (.error error) → trace events (.error error))
    (continued : ∀ before after value reply, firstTrace before (.ok value) →
      nextTrace value after reply → trace (before ++ after) reply) :
    MembershipRecorded (action >>= next) trace := by
  intro initial past
  rw [membershipRunBind]
  have traced := first initial past
  cases actual : membershipRun action (initial, past) with
  | none => trivial
  | some pair =>
      obtain ⟨reply, middle, records⟩ := pair
      rw [actual] at traced
      obtain ⟨before, assembly, chain, prefixTrace⟩ := traced
      cases reply with
      | error error => exact ⟨before, assembly, chain, failed _ error prefixTrace⟩
      | ok value =>
          dsimp only
          have traced := rest value middle records
          cases actual : membershipRun (next value) (middle, records) with
          | none => trivial
          | some pair =>
              obtain ⟨reply, final, allRecords⟩ := pair
              rw [actual] at traced
              obtain ⟨after, finished, path, suffixTrace⟩ := traced
              refine ⟨before ++ after, ?_, membershipCallChainAppend chain path, ?_⟩
              · rw [finished, assembly, List.append_assoc]
              · rw [List.map_append]
                exact continued _ _ _ _ prefixTrace suffixTrace

private theorem membershipRecordedWeaken {W E Event A : Type}
    {action : MembershipEffects (W × List (W × W × Event)) E A}
    {before after : List Event → MembershipResult E A → Prop}
    (proof : MembershipRecorded action before) (valid : ∀ events reply, before events reply → after events reply) :
    MembershipRecorded action after := by
  intro initial past
  have checked := proof initial past
  cases ran : membershipRun action (initial, past) with
  | none => trivial
  | some pair =>
      obtain ⟨reply, final, records⟩ := pair
      rw [ran] at checked
      obtain ⟨fresh, assembly, state, trace⟩ := checked
      exact ⟨fresh, assembly, state, valid _ _ trace⟩

private theorem membershipRecordedPure {W E Event A : Type} (value : A) :
    MembershipRecorded (W := W) (E := E) (Event := Event) (pure value)
      (fun events reply => events = [] ∧ reply = .ok value) :=
  fun initial _ => ⟨[], by simp, .nil initial, rfl, rfl⟩

private theorem membershipRecordedThrow {W E Event A : Type} (error : MembershipBaseError) :
    MembershipRecorded (W := W) (E := E) (Event := Event) (A := A) (throw error)
      (fun events reply => events = [] ∧ reply = .error (.inl error)) :=
  fun initial _ => ⟨[], by simp, .nil initial, rfl, rfl⟩

private theorem membershipRecordedCall {W E Event A B : Type}
    (action : MembershipEffects W E A) (emit : MembershipResult E A → Event)
    {next : A → MembershipEffects (W × List (W × W × Event)) E B}
    {valid : A → List Event → MembershipResult E B → Prop}
    {trace : List Event → MembershipResult E B → Prop}
    (proof : ∀ value, MembershipRecorded (next value) (valid value))
    (failed : ∀ error, trace [emit (.error error)] (.error error))
    (continued : ∀ value events reply, valid value events reply → trace (emit (.ok value) :: events) reply) :
    MembershipRecorded (observeMembershipAction action emit >>= next) trace := by
  apply membershipRecordedBind (membershipRecordedObserve action emit) proof
  · intro events error shape
    subst events
    exact failed error
  · intro before after value reply shape traced
    subst before
    exact continued value after reply traced

private inductive MembershipPreludeTrace {E R V S Q K O : Type} (range : R)
    (scan : MembershipValue V → MembershipValue V → MembershipValue V →
      List (MembershipEvent E R V S Q K O) → MembershipResult E (Sum Bool O) → Prop) :
    List (MembershipEvent E R V S Q K O) → MembershipResult E (Sum Bool O) → Prop
  | emptyError (error) : MembershipPreludeTrace range scan [.empty range (.error error)] (.error error)
  | emptyTrue : MembershipPreludeTrace range scan [.empty range (.ok (.inl true))] (.ok (.inl false))
  | emptyType (other : O) :
      MembershipPreludeTrace range scan [.empty range (.ok (.inr other))] (.error (.inl (.inr .typeError)))
  | firstError (error) : MembershipPreludeTrace range scan
      [.empty range (.ok (.inl false)), .first range (.error error)] (.error error)
  | stepError (first : MembershipValue V) (error) : MembershipPreludeTrace range scan
      [.empty range (.ok (.inl false)), .first range (.ok first), .step range (.error error)] (.error error)
  | lastError (first stride : MembershipValue V) (error) : MembershipPreludeTrace range scan
      [.empty range (.ok (.inl false)), .first range (.ok first), .step range (.ok stride),
        .last range (.error error)] (.error error)
  | complete {first stride last events reply} (tail : scan first stride last events reply) :
      MembershipPreludeTrace range scan
        (.empty range (.ok (.inl false)) :: .first range (.ok first) :: .step range (.ok stride) ::
          .last range (.ok last) :: events) reply

private theorem membershipRecordedPrelude {W E R V S Q K O : Type}
    (ops : RangeMembershipOps (MembershipEffects W E) R V S Q K O) (x : CI) (range : R)
    (scan : MembershipValue V → MembershipValue V → MembershipValue V →
      List (MembershipEvent E R V S Q K O) → MembershipResult E (Sum Bool O) → Prop)
    (tail : ∀ first stride last,
      MembershipRecorded (membershipScan (observeMembershipOps ops) x range first stride last (List.range x.length))
        (scan first stride last)) :
    MembershipRecorded (cartesianRangeMembership (observeMembershipOps ops) x range)
      (MembershipPreludeTrace range scan) := by
  rw [membershipScanPrelude]
  apply membershipRecordedCall (ops.isempty range) (.empty range)
    (valid := fun value events reply => MembershipPreludeTrace range scan (.empty range (.ok value) :: events) reply)
  · intro value
    cases value with
    | inr other =>
        intro initial past
        exact ⟨[], by simp, .nil initial, .emptyType other⟩
    | inl empty =>
        cases empty with
        | true =>
            intro initial past
            exact ⟨[], by simp, .nil initial, .emptyTrue⟩
        | false =>
            simp only [membershipBool, pure_bind, Bool.false_eq_true, if_false]
            apply membershipRecordedCall (ops.first range) (.first range)
              (valid := fun first events reply =>
                MembershipPreludeTrace range scan
                  (.empty range (.ok (.inl false)) :: .first range (.ok first) :: events) reply)
            · intro first
              apply membershipRecordedCall (ops.step range) (.step range)
                (valid := fun stride events reply =>
                  MembershipPreludeTrace range scan (.empty range (.ok (.inl false)) ::
                    .first range (.ok first) :: .step range (.ok stride) :: events) reply)
              · intro stride
                apply membershipRecordedCall (ops.last range) (.last range) (tail first stride)
                · exact MembershipPreludeTrace.lastError first stride
                · exact fun _ _ _ trace => MembershipPreludeTrace.complete trace
              · exact MembershipPreludeTrace.stepError first
              · exact fun _ _ _ traced => traced
            · exact MembershipPreludeTrace.firstError
            · exact fun _ _ _ traced => traced
  · exact MembershipPreludeTrace.emptyError
  · exact fun _ _ _ traced => traced

private inductive MembershipLookupTrace {E R V S Q K O : Type} (range : R) (x : CI)
    (found : MembershipIndex K) :
    List (MembershipEvent E R V S Q K O) → MembershipResult E (Sum Bool O) → Prop
  | failed (error) : MembershipLookupTrace range x found [.element range found (.error error)] (.error error)
  | native (fields : CI) : MembershipLookupTrace range x found
      [.element range found (.ok (.cartesian fields))] (.ok (.inl (cartesianEq fields x)))
  | custom (value : V) (reply : MembershipResult E (Sum Bool O)) :
      MembershipLookupTrace range x found
        [.element range found (.ok (.other value)), .equalLeft value x reply] reply

private theorem membershipRecordedLookup {W E R V S Q K O : Type}
    (ops : RangeMembershipOps (MembershipEffects W E) R V S Q K O)
    (x : CI) (range : R) (found : MembershipIndex K) :
    MembershipRecorded (do
      let value ← (observeMembershipOps ops).getindex range found
      membershipEqualLeft (observeMembershipOps ops) value x) (MembershipLookupTrace range x found) := by
  apply membershipRecordedCall (ops.getindex range found) (.element range found)
    (valid := fun value events reply =>
      MembershipLookupTrace range x found (.element range found (.ok value) :: events) reply)
  · intro value
    cases value with
    | cartesian fields =>
        intro initial past
        exact ⟨[], by simp, .nil initial, .native fields⟩
    | other value =>
        apply membershipRecordedWeaken (membershipRecordedObserve (ops.otherEqualLeft value x)
          (MembershipEvent.equalLeft (R := R) (S := S) (Q := Q) (K := K) value x))
        intro events reply shape
        subst events
        exact .custom value reply
  · exact MembershipLookupTrace.failed
  · exact fun _ _ _ traced => traced

private def MembershipFallbackTrace {E R V S Q K O : Type} (x : CI) (first : MembershipValue V)
    (events : List (MembershipEvent E R V S Q K O)) (reply : MembershipResult E (Sum Bool O)) : Prop :=
  match first with
  | .cartesian fields => events = [] ∧ reply = .ok (.inl (cartesianEq x fields))
  | .other value => events = [.equalRight x value reply]

private theorem membershipRecordedFallback {W E R V S Q K O : Type}
    (ops : RangeMembershipOps (MembershipEffects W E) R V S Q K O) (x : CI) (first : MembershipValue V) :
    MembershipRecorded (membershipEqualRight (observeMembershipOps ops) x first)
      (MembershipFallbackTrace x first) := by
  cases first with
  | cartesian fields => exact membershipRecordedPure (Sum.inl (cartesianEq x fields) : Sum Bool O)
  | other value =>
      exact membershipRecordedObserve (ops.otherEqualRight x value)
        (MembershipEvent.equalRight (R := R) (S := S) (Q := Q) (K := K) x value)

private inductive MembershipFoundTrace {E R V S Q K O : Type} (range : R) (x : CI) :
    Option (MembershipIndex K) → List (MembershipEvent E R V S Q K O) →
      MembershipResult E (Sum Bool O) → Prop
  | missing : MembershipFoundTrace range x none [] (.ok (.inl false))
  | native {index events reply} (trace : MembershipLookupTrace range x (.native index) events reply) :
      MembershipFoundTrace range x (some (.native index)) events reply
  | error (key : K) (error) : MembershipFoundTrace range x (some (.other key))
      [.nothing key (.error error)] (.error error)
  | malformed (key : K) (other : O) : MembershipFoundTrace range x (some (.other key))
      [.nothing key (.ok (.inr other))] (.error (.inl (.inr .typeError)))
  | absent (key : K) : MembershipFoundTrace range x (some (.other key))
      [.nothing key (.ok (.inl true))] (.ok (.inl false))
  | present {key events reply} (trace : MembershipLookupTrace range x (.other key) events reply) :
      MembershipFoundTrace range x (some (.other key)) (.nothing key (.ok (.inl false)) :: events) reply

private theorem membershipRecordedFound {W E R V S Q K O : Type}
    (ops : RangeMembershipOps (MembershipEffects W E) R V S Q K O)
    (x : CI) (range : R) (found : Option (MembershipIndex K)) :
    let observed := observeMembershipOps ops
    MembershipRecorded (match found with
      | none => pure (.inl false)
      | some found => do
          let absent ← match found with
            | .native _ => pure false
            | .other value => do membershipBool (← observed.otherIsnothing value)
          if absent then return .inl false
          let value ← observed.getindex range found
          membershipEqualLeft observed value x) (MembershipFoundTrace range x found) := by
  dsimp only
  cases found with
  | none =>
      intro initial past
      exact ⟨[], by simp, .nil initial, .missing⟩
  | some found =>
      cases found with
      | native index =>
          simp only [pure_bind, Bool.false_eq_true, if_false]
          exact membershipRecordedWeaken (membershipRecordedLookup ops x range (.native index))
            (fun _ _ trace => MembershipFoundTrace.native trace)
      | other key =>
          simp only [bind_assoc]
          apply membershipRecordedCall (ops.otherIsnothing key) (.nothing key)
            (valid := fun value events reply =>
              MembershipFoundTrace range x (some (.other key)) (.nothing key (.ok value) :: events) reply)
          · intro value
            cases value with
            | inr other =>
                intro initial past
                exact ⟨[], by simp, .nil initial, .malformed key other⟩
            | inl value =>
                cases value
                · simp only [membershipBool, pure_bind, Bool.false_eq_true, if_false]
                  exact membershipRecordedWeaken (membershipRecordedLookup ops x range (.other key))
                    (fun _ _ trace => MembershipFoundTrace.present trace)
                · intro initial past
                  exact ⟨[], by simp, .nil initial, .absent key⟩
          · exact MembershipFoundTrace.error key
          · exact fun _ _ _ traced => traced

private inductive MembershipFindTrace {E R V S Q K O : Type} (range : R) (x : CI) (target : I64) :
    MembershipRange Q → List (MembershipEvent E R V S Q K O) → MembershipResult E (Sum Bool O) → Prop
  | nativeError (scalar) (error : JuliaLean.base.range.Exc) :
      MembershipFindTrace range x target (.native scalar) [] (.error (.inl (.inl error)))
  | native {scalar found events reply} (trace : MembershipFoundTrace range x found events reply) :
      MembershipFindTrace range x target (.native scalar) events reply
  | customError (scalar : Q) (error) : MembershipFindTrace range x target (.other scalar)
      [.findfirst target scalar (.error error)] (.error error)
  | custom {scalar : Q} {found events reply} (trace : MembershipFoundTrace range x found events reply) :
      MembershipFindTrace range x target (.other scalar)
        (.findfirst target scalar (.ok found) :: events) reply

private theorem membershipRecordedFind {W E R V S Q K O : Type}
    (ops : RangeMembershipOps (MembershipEffects W E) R V S Q K O)
    (x : CI) (range : R) (target : I64) (scalar : MembershipRange Q) :
    let observed := observeMembershipOps ops
    MembershipRecorded (do
      let found ← membershipFindfirst observed target scalar
      match found with
      | none => pure (.inl false)
      | some found => do
          let absent ← match found with
            | .native _ => pure false
            | .other value => do membershipBool (← observed.otherIsnothing value)
          if absent then return .inl false
          let value ← observed.getindex range found
          membershipEqualLeft observed value x) (MembershipFindTrace range x target scalar) := by
  dsimp only
  cases scalar with
  | native scalar =>
      simp only [membershipFindfirst, membershipLift, bind_assoc]
      cases searched : CartesianLine.scalarFindFirst target scalar with
      | error error =>
          intro initial past
          exact ⟨[], by simp, .nil initial, .nativeError scalar error⟩
      | ok key =>
          simp only [pure_bind]
          exact membershipRecordedWeaken (membershipRecordedFound ops x range (key.map MembershipIndex.native))
            (fun _ _ trace => MembershipFindTrace.native trace)
  | other scalar =>
      exact membershipRecordedCall (ops.otherFindfirst target scalar) (.findfirst target scalar)
        (membershipRecordedFound ops x range) (MembershipFindTrace.customError scalar)
        (fun _ _ _ trace => MembershipFindTrace.custom trace)

private def MembershipComponentTrace {E R V S Q K O : Type}
    (value : MembershipValue V) (index : I64)
    (events : List (MembershipEvent E R V S Q K O)) (reply : MembershipResult E (MembershipScalar S)) : Prop :=
  match value with
  | .cartesian fields =>
      events = [] ∧ reply = match CartesianLine.coordinateAt fields index with
        | .ok coordinate => .ok (.native coordinate)
        | .error error => .error (.inl (.inl error))
  | .other value => events = [.component value index reply]

private theorem membershipRecordedComponent {W E R V S Q K O : Type}
    (ops : RangeMembershipOps (MembershipEffects W E) R V S Q K O)
    (value : MembershipValue V) (index : I64) :
    MembershipRecorded (membershipComponent (observeMembershipOps ops) value index)
      (MembershipComponentTrace value index) := by
  cases value with
  | cartesian fields =>
      intro initial past
      simp only [membershipComponent, membershipLift, MembershipComponentTrace]
      cases CartesianLine.coordinateAt fields index <;>
        exact ⟨[], by simp, .nil initial, rfl, rfl⟩
  | other value =>
      exact membershipRecordedObserve (ops.otherGetindex value index)
        (MembershipEvent.component (R := R) (Q := Q) (K := K) (O := O) value index)

private def MembershipZeroTrace {E R V S Q K O : Type} (value : MembershipScalar S)
    (events : List (MembershipEvent E R V S Q K O)) (reply : MembershipResult E (Sum Bool O)) : Prop :=
  match value with
  | .native coordinate =>
      events = [] ∧ reply = .ok (.inl (JuliaLean.base.int.eqSame coordinate (JuliaLean.base.int.zero coordinate)))
  | .other value => events = [.zero value reply]

private theorem membershipRecordedZero {W E R V S Q K O : Type}
    (ops : RangeMembershipOps (MembershipEffects W E) R V S Q K O)
    (value : MembershipScalar S) :
    MembershipRecorded (membershipIszero (observeMembershipOps ops) value) (MembershipZeroTrace value) := by
  cases value with
  | native coordinate =>
      exact membershipRecordedPure
        (Sum.inl (JuliaLean.base.int.eqSame coordinate (JuliaLean.base.int.zero coordinate)) : Sum Bool O)
  | other value =>
      exact membershipRecordedObserve (ops.otherIszero value)
        (MembershipEvent.zero (R := R) (V := V) (Q := Q) (K := K) value)

private def MembershipColonTrace {E R V S Q K O : Type}
    (first stride last : MembershipScalar S) (events : List (MembershipEvent E R V S Q K O))
    (reply : MembershipResult E (MembershipRange Q)) : Prop :=
  match first, stride, last with
  | .native a, .native b, .native c =>
      events = [] ∧ reply = match RangeDependencies.makeStep a b c with
        | .ok range => .ok (.native range)
        | .error error => .error (.inl (.inl error))
  | _, _, _ => events = [.colon first stride last reply]

private theorem membershipRecordedColon {W E R V S Q K O : Type}
    (ops : RangeMembershipOps (MembershipEffects W E) R V S Q K O)
    (first stride last : MembershipScalar S) :
    MembershipRecorded (membershipColon (observeMembershipOps ops) first stride last)
      (MembershipColonTrace first stride last) := by
  cases first <;> cases stride <;> cases last
  · rename_i a b c
    intro initial past
    simp only [membershipColon, membershipLift, MembershipColonTrace]
    cases RangeDependencies.makeStep a b c <;> exact ⟨[], by simp, .nil initial, rfl, rfl⟩
  all_goals
    exact membershipRecordedObserve _ (MembershipEvent.colon (R := R) (V := V) (K := K) (O := O) _ _ _)

private inductive MembershipTraceThen {E Event A B : Type}
    (first : List Event → MembershipResult E A → Prop)
    (next : A → List Event → MembershipResult E B → Prop) :
    List Event → MembershipResult E B → Prop
  | error {events error} (trace : first events (.error error)) :
      MembershipTraceThen first next events (.error error)
  | ok {before after value reply} (head : first before (.ok value)) (tail : next value after reply) :
      MembershipTraceThen first next (before ++ after) reply

private theorem membershipRecordedThen {W E Event A B : Type}
    {action : MembershipEffects (W × List (W × W × Event)) E A}
    {next : A → MembershipEffects (W × List (W × W × Event)) E B}
    {first : List Event → MembershipResult E A → Prop}
    {tail : A → List Event → MembershipResult E B → Prop}
    (head : MembershipRecorded action first) (rest : ∀ value, MembershipRecorded (next value) (tail value)) :
    MembershipRecorded (action >>= next) (MembershipTraceThen first tail) :=
  membershipRecordedBind head rest (fun _ _ => .error) (fun _ _ _ _ => .ok)

private def MembershipPivotTrace {E R V S Q K O : Type}
    (range : R) (x : CI) (index target : I64) (first stride last : MembershipValue V) :
    List (MembershipEvent E R V S Q K O) → MembershipResult E (Sum Bool O) → Prop :=
  MembershipTraceThen (MembershipComponentTrace first index) fun a =>
  MembershipTraceThen (MembershipComponentTrace stride index) fun b =>
  MembershipTraceThen (MembershipComponentTrace last index) fun c =>
  MembershipTraceThen (MembershipColonTrace a b c) fun scalar =>
  MembershipFindTrace range x target scalar

private theorem membershipRecordedPivot {W E R V S Q K O : Type}
    (ops : RangeMembershipOps (MembershipEffects W E) R V S Q K O)
    (x : CI) (range : R) (index target : I64) (first stride last : MembershipValue V) :
    let observed := observeMembershipOps ops
    MembershipRecorded (do
      let a ← membershipComponent observed first index
      let b ← membershipComponent observed stride index
      let c ← membershipComponent observed last index
      let scalar ← membershipColon observed a b c
      let found ← membershipFindfirst observed target scalar
      match found with
      | none => pure (.inl false)
      | some found => do
          let absent ← match found with
            | .native _ => pure false
            | .other value => do membershipBool (← observed.otherIsnothing value)
          if absent then return .inl false
          let value ← observed.getindex range found
          membershipEqualLeft observed value x)
      (MembershipPivotTrace range x index target first stride last) := by
  dsimp only
  unfold MembershipPivotTrace
  apply membershipRecordedThen (membershipRecordedComponent ops first index)
  intro a
  apply membershipRecordedThen (membershipRecordedComponent ops stride index)
  intro b
  apply membershipRecordedThen (membershipRecordedComponent ops last index)
  intro c
  exact membershipRecordedThen (membershipRecordedColon ops a b c) (membershipRecordedFind ops x range target)

private theorem membershipBindOk {E A B : Type} (value : A) (f : A → Except E B) :
    (Except.ok value >>= f) = f value := rfl

private theorem membershipBindError {E A B : Type} (error : E) (f : A → Except E B) :
    (Except.error error >>= f) = Except.error error := rfl

private theorem membershipBoolInl {O : Type} (value : Bool) :
    membershipBool (m := Except MembershipBaseError) (.inl value : Sum Bool O) = .ok value := rfl

private theorem membershipPure {E A : Type} (value : A) :
    (pure value : Except E A) = .ok value := rfl

private theorem membershipNativeScanStart (ops : MembershipNativeOps) (x : CI)
    (range : CartesianStepRange64) (first stride last : CI)
    (empty : ops.isempty range = .ok (.inl false))
    (firstRun : ops.first range = .ok (.cartesian first))
    (stepRun : ops.step range = .ok (.cartesian stride))
    (lastRun : ops.last range = .ok (.cartesian last)) :
    cartesianRangeMembership ops x range =
      membershipNativeScan ops x range first stride last (List.range x.length) := by
  rw [membershipScanPrelude, empty, firstRun, stepRun, lastRun]
  simp only [membershipBoolInl, membershipBindOk, Bool.false_eq_true, ite_false]

private theorem membershipNativePosition (k : Nat)
    (fits : (k : Int) + 1 ≤ IntTy.max .i64) :
    JuliaLean.base.int.add (int k) (int 1) = int ((k : Int) + 1) := by
  have val : (int (k : Int)).val = k := wrapInt_of_inRange .i64 _ (by
    change -9223372036854775808 ≤ (k : Int) ∧ (k : Int) ≤ IntTy.max .i64
    omega)
  apply Subtype.ext
  rw [Models1Group5.Topic9.scalar7_add_val, val]
  rfl

private def MembershipScanTrace {E R V S Q K O : Type} (range : R) (x : CI)
    (first stride last : MembershipValue V) :
    List Nat → List (MembershipEvent E R V S Q K O) → MembershipResult E (Sum Bool O) → Prop
  | [] => MembershipFallbackTrace x first
  | k :: rest =>
      let index := int ((k : Int) + 1)
      MembershipTraceThen (MembershipComponentTrace stride index) fun value =>
      MembershipTraceThen (MembershipZeroTrace value) fun zero =>
        match zero with
        | .inr _ => fun events reply => events = [] ∧ reply = .error (.inl (.inr .typeError))
        | .inl true => MembershipScanTrace range x first stride last rest
        | .inl false =>
            match x[k]? with
            | none => fun _ _ => False
            | some target => MembershipPivotTrace range x index target first stride last

private theorem membershipScanCons {m : Type → Type} [Monad m] [LawfulMonad m]
    [MonadExceptOf MembershipBaseError m] {R V S Q K O : Type}
    (ops : RangeMembershipOps m R V S Q K O) (x : CI) (range : R)
    (first stride last : MembershipValue V) (k : Nat) (rest : List Nat) :
    membershipScan ops x range first stride last (k :: rest) = (do
      let index := JuliaLean.base.int.add (int k) (int 1)
      let component ← membershipComponent ops stride index
      let zero ← membershipBool (← membershipIszero ops component)
      if zero then
        membershipScan ops x range first stride last rest
      else do
        let target ← membershipLift (CartesianLine.coordinateAt x index)
        let a ← membershipComponent ops first index
        let b ← membershipComponent ops stride index
        let c ← membershipComponent ops last index
        let scalar ← membershipColon ops a b c
        let found ← membershipFindfirst ops target scalar
        match found with
        | none => pure (.inl false)
        | some found => do
            let absent ← match found with
              | .native _ => pure false
              | .other value => do membershipBool (← ops.otherIsnothing value)
            if absent then return .inl false
            let value ← ops.getindex range found
            membershipEqualLeft ops value x) := by
  conv =>
    lhs
    unfold membershipScan
    rw [List.forIn_cons]
  simp only [bind_assoc]
  apply bind_congr
  intro component
  apply bind_congr
  intro answer
  apply bind_congr
  intro zero
  cases zero with
  | true => simp only [membershipScan, if_true, Bool.not_true, Bool.false_eq_true, if_false, pure_bind]
  | false =>
      simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false, bind_assoc]
      apply bind_congr
      intro target
      apply bind_congr
      intro a
      apply bind_congr
      intro b
      apply bind_congr
      intro c
      apply bind_congr
      intro scalar
      apply bind_congr
      intro found
      cases found with
      | none => simp only [pure_bind]
      | some found =>
          cases found with
          | native index => simp only [pure_bind, Bool.false_eq_true, if_false, bind_assoc, bind_pure]
          | other key =>
              simp only [bind_assoc]
              apply bind_congr
              intro value
              apply bind_congr
              intro absent
              cases absent <;> simp only [Bool.false_eq_true, if_false, if_true, pure_bind, bind_assoc, bind_pure]

private theorem membershipRecordedScanCons {W E R V S Q K O : Type}
    (ops : RangeMembershipOps (MembershipEffects W E) R V S Q K O) (x : CI) (range : R)
    (first stride last : MembershipValue V) (k : Nat) (rest : List Nat) (index target : I64)
    (position : JuliaLean.base.int.add (int k) (int 1) = index)
    (oneBased : int ((k : Int) + 1) = index) (lookup : x[k]? = some target)
    (reached : CartesianLine.coordinateAt x index = .ok target)
    (tail : MembershipRecorded (membershipScan (observeMembershipOps ops) x range first stride last rest)
      (MembershipScanTrace range x first stride last rest)) :
    MembershipRecorded (membershipScan (observeMembershipOps ops) x range first stride last (k :: rest))
      (MembershipScanTrace range x first stride last (k :: rest)) := by
  rw [membershipScanCons, position]
  simp only [bind_assoc, MembershipScanTrace, oneBased]
  apply membershipRecordedThen (membershipRecordedComponent ops stride index)
  intro component
  apply membershipRecordedThen (membershipRecordedZero ops component)
  intro zero
  cases zero with
  | inr _ =>
      intro initial past
      exact ⟨[], by simp, .nil initial, rfl, rfl⟩
  | inl empty =>
      cases empty
      · simp only [membershipBool, pure_bind, Bool.false_eq_true, if_false, reached, membershipLift, lookup]
        exact membershipRecordedPivot ops x range index target first stride last
      · simp only [membershipBool, pure_bind, if_true]
        exact tail

private theorem membershipRecordedScan {W E R V S Q K O : Type}
    (ops : RangeMembershipOps (MembershipEffects W E) R V S Q K O) (x : CI) (range : R)
    (first stride last : MembershipValue V) (positions : List Nat) (arity : MembershipTupleArity x)
    (inside : ∀ k ∈ positions, k < x.length) :
    MembershipRecorded (membershipScan (observeMembershipOps ops) x range first stride last positions)
      (MembershipScanTrace range x first stride last positions) := by
  induction positions with
  | nil => exact membershipRecordedFallback ops x first
  | cons k rest ih =>
      have valid := inside k List.mem_cons_self
      have fits : (k : Int) + 1 ≤ IntTy.max .i64 := by
        unfold MembershipTupleArity at arity
        omega
      let index := int ((k : Int) + 1)
      let target := x[k]
      have position : JuliaLean.base.int.add (int k) (int 1) = index := membershipNativePosition k fits
      have lookup : x[k]? = some target := getElem?_pos x k valid
      have reached : CartesianLine.coordinateAt x index = .ok target :=
        membershipCoordinateAtIndex x k target lookup fits
      exact membershipRecordedScanCons ops x range first stride last k rest index target
        position rfl lookup reached (ih (fun j member => inside j (List.mem_cons_of_mem k member)))

private def membershipStop {E R V S Q K O : Type} (event : MembershipEvent E R V S Q K O) :
    Option (MembershipResult E (Sum Bool O)) :=
  match membershipEventError event with
  | some error => some (.error error)
  | none =>
      if membershipGuardFailure event then some (.error (.inl (.inr .typeError)))
      else match event with
      | .empty _ (.ok (.inl true)) | .nothing _ (.ok (.inl true)) | .findfirst _ _ (.ok none) =>
          some (.ok (.inl false))
      | _ => none

private def MembershipContinues {E R V S Q K O : Type} (events : List (MembershipEvent E R V S Q K O)) : Prop :=
  ∀ event ∈ events, membershipStop event = none

private def MembershipStopsCorrectly {E R V S Q K O : Type}
    (events : List (MembershipEvent E R V S Q K O)) (reply : MembershipResult E (Sum Bool O)) : Prop :=
  ∀ i event, events[i]? = some event →
    ∀ stopped, membershipStop event = some stopped → i + 1 = events.length ∧ reply = stopped

private theorem membershipStopsAppend {E R V S Q K O : Type}
    {before after : List (MembershipEvent E R V S Q K O)} {reply : MembershipResult E (Sum Bool O)}
    (head : MembershipContinues before) (tail : MembershipStopsCorrectly after reply) :
    MembershipStopsCorrectly (before ++ after) reply := by
  intro i event found stopped answer
  by_cases inside : i < before.length
  · rw [List.getElem?_append_left inside] at found
    rw [head event (List.mem_of_getElem? found)] at answer
    cases answer
  · rw [List.getElem?_append_right (by omega)] at found
    obtain ⟨last, exactReply⟩ := tail _ event found stopped answer
    exact ⟨by simp only [List.length_append]; omega, exactReply⟩

private theorem membershipStopsSingleton {E R V S Q K O : Type}
    (event : MembershipEvent E R V S Q K O) (reply : MembershipResult E (Sum Bool O))
    (result : ∀ stopped, membershipStop event = some stopped → reply = stopped) :
    MembershipStopsCorrectly [event] reply := by
  intro i actual found stopped answer
  cases i with
  | zero => cases found; exact ⟨rfl, result stopped answer⟩
  | succ i => simp at found

private theorem membershipContinuesSingleton {E R V S Q K O : Type}
    {event : MembershipEvent E R V S Q K O} (result : membershipStop event = none) :
    MembershipContinues [event] := by
  intro actual member
  have same := List.mem_singleton.mp member
  subst actual
  exact result

private theorem membershipLookupStops {E R V S Q K O : Type}
    {range : R} {x : CI} {found : MembershipIndex K} {events : List (MembershipEvent E R V S Q K O)}
    {reply : MembershipResult E (Sum Bool O)} (trace : MembershipLookupTrace range x found events reply) :
    MembershipStopsCorrectly events reply := by
  cases trace with
  | failed error =>
      apply membershipStopsSingleton
      intro stopped eq
      exact Option.some.inj eq
  | native fields =>
      apply membershipStopsSingleton
      intro stopped impossible
      cases impossible
  | custom value reply =>
      apply membershipStopsAppend (before := [_]) (after := [_]) (membershipContinuesSingleton rfl)
      apply membershipStopsSingleton
      intro stopped eq
      cases reply with
      | ok _ => cases eq
      | error _ => exact Option.some.inj eq

private theorem membershipFoundStops {E R V S Q K O : Type}
    {range : R} {x : CI} {found : Option (MembershipIndex K)}
    {events : List (MembershipEvent E R V S Q K O)}
    {reply : MembershipResult E (Sum Bool O)} (trace : MembershipFoundTrace range x found events reply) :
    MembershipStopsCorrectly events reply := by
  cases trace with
  | missing => intro i event found; simp at found
  | native trace => exact membershipLookupStops trace
  | error key error => exact membershipStopsSingleton _ _ (fun _ eq => Option.some.inj eq)
  | malformed key other => exact membershipStopsSingleton _ _ (fun _ eq => Option.some.inj eq)
  | absent key => exact membershipStopsSingleton _ _ (fun _ eq => Option.some.inj eq)
  | present trace =>
      exact membershipStopsAppend (before := [_]) (membershipContinuesSingleton rfl) (membershipLookupStops trace)

private theorem membershipFindStops {E R V S Q K O : Type}
    {range : R} {x : CI} {target : I64} {scalar : MembershipRange Q}
    {events : List (MembershipEvent E R V S Q K O)}
    {reply : MembershipResult E (Sum Bool O)} (trace : MembershipFindTrace range x target scalar events reply) :
    MembershipStopsCorrectly events reply := by
  cases trace with
  | nativeError => intro i event found; simp at found
  | native trace => exact membershipFoundStops trace
  | customError scalar error => exact membershipStopsSingleton _ _ (fun _ eq => Option.some.inj eq)
  | @custom scalar found events reply trace =>
      cases found with
      | none =>
          cases trace
          exact membershipStopsSingleton _ _ (fun _ eq => Option.some.inj eq)
      | some found =>
          exact membershipStopsAppend (before := [_]) (membershipContinuesSingleton rfl) (membershipFoundStops trace)

private theorem membershipStopsThen {E R V S Q K O A : Type}
    {first : List (MembershipEvent E R V S Q K O) → MembershipResult E A → Prop}
    {next : A → List (MembershipEvent E R V S Q K O) → MembershipResult E (Sum Bool O) → Prop}
    {events : List (MembershipEvent E R V S Q K O)} {reply : MembershipResult E (Sum Bool O)}
    (trace : MembershipTraceThen first next events reply)
    (failed : ∀ events error, first events (.error error) → MembershipStopsCorrectly events (.error error))
    (clean : ∀ events value, first events (.ok value) → MembershipContinues events)
    (tail : ∀ value events reply, next value events reply → MembershipStopsCorrectly events reply) :
    MembershipStopsCorrectly events reply := by
  cases trace with
  | error trace => exact failed _ _ trace
  | ok head rest => exact membershipStopsAppend (clean _ _ head) (tail _ _ _ rest)

private theorem membershipComponentStops {E R V S Q K O : Type}
    (value : MembershipValue V) (index : I64) (events : List (MembershipEvent E R V S Q K O))
    (error : Sum MembershipBaseError E) (trace : MembershipComponentTrace value index events (.error error)) :
    MembershipStopsCorrectly events (.error error) := by
  cases value with
  | cartesian fields =>
      obtain ⟨rfl, _⟩ := trace
      intro i event found
      simp at found
  | other value =>
      change events = [.component value index (.error error)] at trace
      subst events
      exact membershipStopsSingleton _ _ (fun _ eq => Option.some.inj eq)

private theorem membershipComponentContinues {E R V S Q K O : Type}
    (value : MembershipValue V) (index : I64) (events : List (MembershipEvent E R V S Q K O))
    (scalar : MembershipScalar S) (trace : MembershipComponentTrace value index events (.ok scalar)) :
    MembershipContinues events := by
  cases value with
  | cartesian fields =>
      obtain ⟨rfl, _⟩ := trace
      simp [MembershipContinues]
  | other value =>
      change events = [.component value index (.ok scalar)] at trace
      subst events
      exact membershipContinuesSingleton rfl

private theorem membershipPivotStops {E R V S Q K O : Type}
    {range : R} {x : CI} {index target : I64} {first stride last : MembershipValue V}
    {events : List (MembershipEvent E R V S Q K O)} {reply : MembershipResult E (Sum Bool O)}
    (trace : MembershipPivotTrace range x index target first stride last events reply) :
    MembershipStopsCorrectly events reply := by
  unfold MembershipPivotTrace at trace
  apply membershipStopsThen trace (membershipComponentStops first index) (membershipComponentContinues first index)
  intro a events reply trace
  apply membershipStopsThen trace (membershipComponentStops stride index) (membershipComponentContinues stride index)
  intro b events reply trace
  apply membershipStopsThen trace (membershipComponentStops last index) (membershipComponentContinues last index)
  intro c events reply trace
  apply membershipStopsThen trace
  · intro events error trace
    cases a <;> cases b <;> cases c
    · obtain ⟨rfl, _⟩ := trace
      intro i event found
      simp at found
    all_goals
      unfold MembershipColonTrace at trace
      subst events
      exact membershipStopsSingleton _ _ (fun _ eq => Option.some.inj eq)
  · intro events value trace
    cases a <;> cases b <;> cases c
    · obtain ⟨rfl, _⟩ := trace
      simp [MembershipContinues]
    all_goals
      unfold MembershipColonTrace at trace
      subst events
      exact membershipContinuesSingleton rfl
  · intro scalar events reply trace
    exact membershipFindStops trace

private theorem membershipFallbackStops {E R V S Q K O : Type}
    (x : CI) (first : MembershipValue V) (events : List (MembershipEvent E R V S Q K O))
    (reply : MembershipResult E (Sum Bool O)) (trace : MembershipFallbackTrace x first events reply) :
    MembershipStopsCorrectly events reply := by
  cases first with
  | cartesian _ =>
      obtain ⟨rfl, _⟩ := trace
      intro i event found
      simp at found
  | other _ =>
      change events = [_] at trace
      subst events
      apply membershipStopsSingleton
      intro stopped found
      cases reply with
      | ok _ => cases found
      | error _ => exact Option.some.inj found

private theorem membershipScanStops {E R V S Q K O : Type}
    (range : R) (x : CI) (first stride last : MembershipValue V) (positions : List Nat)
    (events : List (MembershipEvent E R V S Q K O)) (reply : MembershipResult E (Sum Bool O))
    (trace : MembershipScanTrace range x first stride last positions events reply) :
    MembershipStopsCorrectly events reply := by
  induction positions generalizing events reply with
  | nil => exact membershipFallbackStops x first events reply trace
  | cons k rest ih =>
      let index := int ((k : Int) + 1)
      unfold MembershipScanTrace at trace
      apply membershipStopsThen trace (membershipComponentStops stride index) (membershipComponentContinues stride index)
      intro scalar events reply trace
      cases trace with
      | @error events error trace =>
          cases scalar with
          | native _ => exact False.elim (by cases trace.2)
          | other _ =>
              change events = [_] at trace
              subst events
              exact membershipStopsSingleton _ _ (fun _ eq => Option.some.inj eq)
      | @ok before after zero reply head tail =>
          cases zero with
          | inr other =>
              obtain ⟨rfl, rfl⟩ := tail
              rw [List.append_nil]
              cases scalar with
              | native _ => exact False.elim (by cases head.2)
              | other _ =>
                  change before = [_] at head
                  subst before
                  exact membershipStopsSingleton _ _ (fun _ eq => Option.some.inj eq)
          | inl zero =>
              have continues : MembershipContinues before := by
                cases scalar with
                | native _ => obtain ⟨rfl, _⟩ := head; simp [MembershipContinues]
                | other _ =>
                    change before = [_] at head
                    subst before
                    exact membershipContinuesSingleton (by cases zero <;> rfl)
              apply membershipStopsAppend continues
              cases zero with
              | true => exact ih _ _ tail
              | false =>
                  cases lookup : x[k]? with
                  | none => simp [lookup] at tail
                  | some target => exact membershipPivotStops (by simpa only [lookup] using tail)

private theorem membershipStopsPrepend {E R V S Q K O : Type}
    {head : MembershipEvent E R V S Q K O} {events : List (MembershipEvent E R V S Q K O)}
    {reply : MembershipResult E (Sum Bool O)} (clean : membershipStop head = none)
    (tail : MembershipStopsCorrectly events reply) : MembershipStopsCorrectly (head :: events) reply :=
  membershipStopsAppend (membershipContinuesSingleton clean) tail

private theorem membershipPreludeStops {E R V S Q K O : Type} (range : R) (x : CI)
    {events : List (MembershipEvent E R V S Q K O)} {reply : MembershipResult E (Sum Bool O)}
    (trace : MembershipPreludeTrace range (fun first stride last =>
      MembershipScanTrace range x first stride last (List.range x.length)) events reply) :
    MembershipStopsCorrectly events reply := by
  cases trace with
  | emptyError _ | emptyTrue | emptyType _ =>
      exact membershipStopsSingleton _ _ (fun _ eq => Option.some.inj eq)
  | firstError _ =>
      exact membershipStopsPrepend rfl (membershipStopsSingleton _ _ (fun _ eq => Option.some.inj eq))
  | stepError _ _ =>
      exact membershipStopsPrepend rfl (membershipStopsPrepend rfl
        (membershipStopsSingleton _ _ (fun _ eq => Option.some.inj eq)))
  | lastError _ _ _ =>
      exact membershipStopsPrepend rfl (membershipStopsPrepend rfl (membershipStopsPrepend rfl
        (membershipStopsSingleton _ _ (fun _ eq => Option.some.inj eq))))
  | complete tail =>
      exact membershipStopsPrepend rfl (membershipStopsPrepend rfl (membershipStopsPrepend rfl
        (membershipStopsPrepend rfl (membershipScanStops _ _ _ _ _ _ _ _ tail))))

private theorem membershipComponentIndicesAppend {E R V S Q K O : Type}
    (before after : List (MembershipEvent E R V S Q K O)) :
    membershipComponentIndices (before ++ after) =
      membershipComponentIndices before ++ membershipComponentIndices after :=
  List.filterMap_append

private theorem membershipComponentTraceIndices {E R V S Q K O : Type}
    (value : MembershipValue V) (index : I64) (events : List (MembershipEvent E R V S Q K O))
    (reply : MembershipResult E (MembershipScalar S)) (trace : MembershipComponentTrace value index events reply) :
    (∃ count : Nat, count ≤ 1 ∧ membershipComponentIndices events = List.replicate count index) ∧
    (∀ other, reply = .ok (.other other) → membershipComponentIndices events = [index]) := by
  cases value with
  | cartesian fields =>
      obtain ⟨rfl, reply⟩ := trace
      refine ⟨⟨0, by decide, rfl⟩, ?_⟩
      intro other equal
      rw [equal] at reply
      cases ran : CartesianLine.coordinateAt fields index <;> rw [ran] at reply <;> cases reply
  | other value =>
      change events = [.component value index reply] at trace
      subst events
      exact ⟨⟨1, by decide, rfl⟩, fun _ _ => rfl⟩

private def MembershipNotComparison {E R V S Q K O : Type}
    (event : MembershipEvent E R V S Q K O) : Prop :=
  match event with
  | .element _ _ _ | .equalLeft _ _ _ | .equalRight _ _ _ => False
  | _ => True

private theorem membershipNotComparisonNoElements {E R V S Q K O : Type}
    (events : List (MembershipEvent E R V S Q K O))
    (clean : ∀ event ∈ events, MembershipNotComparison event) :
    membershipElementCalls events = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro event member
  have valid := clean event member
  cases event <;> first | exact rfl | exact False.elim valid

private theorem membershipFinalClean {E R V S Q K O : Type}
    (x : CI) (range : R) (events : List (MembershipEvent E R V S Q K O))
    (reply : MembershipResult E (Sum Bool O))
    (clean : ∀ event ∈ events, MembershipNotComparison event) :
    MembershipFinalComparisons x range events reply := by
  refine ⟨by simp [membershipNotComparisonNoElements events clean], ?_⟩
  intro k event found
  have valid := clean event (List.mem_of_getElem? found)
  cases event <;> first | exact True.intro | exact False.elim valid

private theorem membershipFinalLookup {E R V S Q K O : Type}
    {x : CI} {range : R} {index : MembershipIndex K}
    {events : List (MembershipEvent E R V S Q K O)} {reply : MembershipResult E (Sum Bool O)}
    (trace : MembershipLookupTrace range x index events reply) (before : List (MembershipEvent E R V S Q K O))
    (clean : ∀ event ∈ before, MembershipNotComparison event) :
    MembershipFinalComparisons x range (before ++ events) reply := by
  have nativeListsEqual (fields query : CI)
      (same : fields.map (fun coordinate => coordinate.val) = query.map (fun coordinate => coordinate.val)) :
      fields = query := by
    induction fields generalizing query with
    | nil => exact (List.map_eq_nil_iff.mp same.symm).symm
    | cons head tail ih =>
        cases query with
        | nil => simp at same
        | cons other rest =>
            simp only [List.map_cons, List.cons.injEq] at same ⊢
            exact ⟨Subtype.ext same.1, ih _ same.2⟩
  have equality (fields : CI) : cartesianEq fields x = true ↔ fields = x := by
    rw [membershipCartesianEqTrue]
    exact ⟨nativeListsEqual fields x, fun equal => congrArg _ equal⟩
  have project : membershipElementCalls (before ++ events) =
      membershipElementCalls before ++ membershipElementCalls events := List.filterMap_append
  refine ⟨?_, ?_⟩
  · rw [project, membershipNotComparisonNoElements before clean, List.nil_append]
    cases trace <;> simp [membershipElementCalls]
  · intro k event found
    by_cases early : k < before.length
    · rw [List.getElem?_append_left early] at found
      have valid := clean event (List.mem_of_getElem? found)
      cases event <;> first | exact True.intro | exact False.elim valid
    · have later : before.length ≤ k := Nat.le_of_not_gt early
      rw [List.getElem?_append_right later] at found
      cases pos : k - before.length with
      | zero =>
          rw [pos] at found
          cases trace with
          | failed error => cases found; exact ⟨rfl, trivial⟩
          | native fields =>
              cases found
              exact ⟨rfl, by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
                _, rfl, equality fields⟩
          | custom value reply =>
              cases found
              refine ⟨rfl, reply, ?_, by simp only [List.length_append, List.length_cons, List.length_nil]; omega, rfl⟩
              rw [List.getElem?_append_right (by omega), show k + 1 - before.length = 1 by omega]
              rfl
      | succ j =>
          rw [pos] at found
          cases trace with
          | failed error => simp at found
          | native fields => simp at found
          | custom value reply =>
              cases j with
              | succ j => simp at found
              | zero =>
                  cases found
                  refine ⟨rfl, by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
                    rfl, before.length, by omega, index, ?_⟩
                  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
                  rfl

private theorem membershipComparisonPrefixAppend {E R V S Q K O : Type}
    {before after : List (MembershipEvent E R V S Q K O)}
    (head : ∀ event ∈ before, MembershipNotComparison event)
    (tail : ∀ event ∈ after, MembershipNotComparison event) :
    ∀ event ∈ before ++ after, MembershipNotComparison event :=
  fun event member => (List.mem_append.mp member).elim (head event) (tail event)

private theorem membershipFinalFound {E R V S Q K O : Type}
    {range : R} {x : CI} {index : Option (MembershipIndex K)}
    {events : List (MembershipEvent E R V S Q K O)} {reply : MembershipResult E (Sum Bool O)}
    (trace : MembershipFoundTrace range x index events reply) (before : List (MembershipEvent E R V S Q K O))
    (clean : ∀ event ∈ before, MembershipNotComparison event) :
    MembershipFinalComparisons x range (before ++ events) reply := by
  cases trace with
  | missing => simpa only [List.append_nil] using membershipFinalClean x range before _ clean
  | native trace => exact membershipFinalLookup trace before clean
  | error key error | malformed key other | absent key =>
      exact membershipFinalClean x range _ _
        (membershipComparisonPrefixAppend clean (fun _ member => List.mem_singleton.mp member ▸ trivial))
  | @present key _ _ trace =>
      simpa only [List.append_assoc, List.singleton_append] using
        membershipFinalLookup trace (before ++ [.nothing key (.ok (.inl false))])
          (membershipComparisonPrefixAppend clean (by simp [MembershipNotComparison]))

private theorem membershipFinalFind {E R V S Q K O : Type}
    {range : R} {x : CI} {target : I64} {scalar : MembershipRange Q}
    {events : List (MembershipEvent E R V S Q K O)} {reply : MembershipResult E (Sum Bool O)}
    (trace : MembershipFindTrace range x target scalar events reply) (before : List (MembershipEvent E R V S Q K O))
    (clean : ∀ event ∈ before, MembershipNotComparison event) :
    MembershipFinalComparisons x range (before ++ events) reply := by
  cases trace with
  | nativeError => simpa only [List.append_nil] using membershipFinalClean x range before _ clean
  | native trace => exact membershipFinalFound trace before clean
  | customError scalar error =>
      exact membershipFinalClean x range _ _
        (membershipComparisonPrefixAppend clean (fun _ member => List.mem_singleton.mp member ▸ trivial))
  | @custom scalar found _ _ trace =>
      simpa only [List.append_assoc, List.singleton_append] using
        membershipFinalFound trace (before ++ [.findfirst target scalar (.ok found)])
          (membershipComparisonPrefixAppend clean (by simp [MembershipNotComparison]))

private theorem membershipFinalThen {E R V S Q K O A : Type}
    {x : CI} {range : R}
    {first : List (MembershipEvent E R V S Q K O) → MembershipResult E A → Prop}
    {next : A → List (MembershipEvent E R V S Q K O) → MembershipResult E (Sum Bool O) → Prop}
    {events : List (MembershipEvent E R V S Q K O)} {reply : MembershipResult E (Sum Bool O)}
    (trace : MembershipTraceThen first next events reply) (before : List (MembershipEvent E R V S Q K O))
    (clean : ∀ event ∈ before, MembershipNotComparison event)
    (head : ∀ events reply, first events reply → ∀ event ∈ events, MembershipNotComparison event)
    (tail : ∀ value events reply, next value events reply →
      ∀ prefixEvents, (∀ event ∈ prefixEvents, MembershipNotComparison event) →
        MembershipFinalComparisons x range (prefixEvents ++ events) reply) :
    MembershipFinalComparisons x range (before ++ events) reply := by
  cases trace with
  | error trace =>
      exact membershipFinalClean x range _ _
        (membershipComparisonPrefixAppend clean (head _ _ trace))
  | ok front rest =>
      rw [← List.append_assoc]
      exact tail _ _ _ rest _ (membershipComparisonPrefixAppend clean (head _ _ front))

private theorem membershipComponentNoComparison {E R V S Q K O : Type}
    (value : MembershipValue V) (index : I64) (events : List (MembershipEvent E R V S Q K O))
    (reply : MembershipResult E (MembershipScalar S)) (trace : MembershipComponentTrace value index events reply) :
    ∀ event ∈ events, MembershipNotComparison event := by
  cases value with
  | cartesian fields =>
      obtain ⟨rfl, _⟩ := trace
      simp
  | other value =>
      change events = [.component value index reply] at trace
      subst events
      intro event member
      cases List.mem_singleton.mp member
      trivial

private theorem membershipPivotFinal {E R V S Q K O : Type}
    {x : CI} {range : R} {index target : I64} {first stride last : MembershipValue V}
    {events : List (MembershipEvent E R V S Q K O)} {reply : MembershipResult E (Sum Bool O)}
    (trace : MembershipPivotTrace range x index target first stride last events reply)
    (before : List (MembershipEvent E R V S Q K O))
    (clean : ∀ event ∈ before, MembershipNotComparison event) :
    MembershipFinalComparisons x range (before ++ events) reply := by
  unfold MembershipPivotTrace at trace
  apply membershipFinalThen trace before clean (membershipComponentNoComparison first index)
  intro a events reply trace past clean
  apply membershipFinalThen trace past clean (membershipComponentNoComparison stride index)
  intro b events reply trace past clean
  apply membershipFinalThen trace past clean (membershipComponentNoComparison last index)
  intro c events reply trace past clean
  apply membershipFinalThen trace past clean
  · intro events reply trace
    cases a <;> cases b <;> cases c
    · obtain ⟨rfl, _⟩ := trace
      simp
    all_goals
      unfold MembershipColonTrace at trace
      subst events
      intro event member
      cases List.mem_singleton.mp member
      trivial
  · intro scalar events reply trace past clean
    exact membershipFinalFind trace past clean

private theorem membershipFallbackFinal {E R V S Q K O : Type}
    (x : CI) (range : R) (first : MembershipValue V)
    (events before : List (MembershipEvent E R V S Q K O)) (reply : MembershipResult E (Sum Bool O))
    (trace : MembershipFallbackTrace x first events reply)
    (clean : ∀ event ∈ before, MembershipNotComparison event)
    (remember : before[1]? = some (.first range (.ok first))) :
    MembershipFinalComparisons x range (before ++ events) reply := by
  cases first with
  | cartesian fields =>
      obtain ⟨rfl, _⟩ := trace
      simpa only [List.append_nil] using membershipFinalClean x range before reply clean
  | other value =>
      change events = [.equalRight x value reply] at trace
      subst events
      have noElements : membershipElementCalls (before ++ [.equalRight x value reply]) = [] := by
        change List.filterMap _ (before ++ [_]) = []
        rw [List.filterMap_append]
        exact congrArg (· ++ []) (membershipNotComparisonNoElements before clean)
      refine ⟨by simp [noElements], ?_⟩
      intro k event found
      by_cases early : k < before.length
      · rw [List.getElem?_append_left early] at found
        have valid := clean event (List.mem_of_getElem? found)
        cases event <;> first | exact True.intro | exact False.elim valid
      · rw [List.getElem?_append_right (Nat.le_of_not_gt early)] at found
        cases pos : k - before.length with
        | zero =>
            rw [pos] at found
            cases found
            refine ⟨rfl, by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
              rfl, noElements, ?_⟩
            rw [List.getElem?_append_left ((List.getElem?_eq_some_iff.mp remember).1)]
            exact remember
        | succ j => simp [pos] at found

private theorem membershipScanFinal {E R V S Q K O : Type}
    (x : CI) (range : R) (first stride last : MembershipValue V) (positions : List Nat)
    (events before : List (MembershipEvent E R V S Q K O)) (reply : MembershipResult E (Sum Bool O))
    (trace : MembershipScanTrace range x first stride last positions events reply)
    (clean : ∀ event ∈ before, MembershipNotComparison event)
    (remember : before[1]? = some (.first range (.ok first))) :
    MembershipFinalComparisons x range (before ++ events) reply := by
  induction positions generalizing events before reply with
  | nil => exact membershipFallbackFinal x range first events before reply trace clean remember
  | cons k rest ih =>
      let index := int ((k : Int) + 1)
      unfold MembershipScanTrace at trace
      cases trace with
      | error trace =>
          exact membershipFinalClean x range _ _
            (membershipComparisonPrefixAppend clean (membershipComponentNoComparison stride index _ _ trace))
      | @ok head after scalar reply front tail =>
          have headClean := membershipComparisonPrefixAppend clean
            (membershipComponentNoComparison stride index _ _ front)
          rw [← List.append_assoc]
          cases tail with
          | error trace =>
              apply membershipFinalClean
              apply membershipComparisonPrefixAppend headClean
              cases scalar <;> simp [MembershipZeroTrace] at trace
              subst_vars
              intro event member
              cases List.mem_singleton.mp member
              trivial
          | @ok zeroEvents further zero reply trace more =>
              have zeroClean : ∀ event ∈ zeroEvents, MembershipNotComparison event := by
                cases scalar with
                | native scalar => obtain ⟨rfl, _⟩ := trace; simp
                | other scalar =>
                    change zeroEvents = [_] at trace
                    subst zeroEvents
                    intro event member
                    cases List.mem_singleton.mp member
                    trivial
              rw [← List.append_assoc]
              have clean := membershipComparisonPrefixAppend headClean zeroClean
              cases zero with
              | inr _ =>
                  obtain ⟨rfl, _⟩ := more
                  simpa only [List.append_nil] using membershipFinalClean x range _ _ clean
              | inl zero =>
                  cases zero with
                  | true =>
                      apply ih _ _ _ more clean
                      have inside := (List.getElem?_eq_some_iff.mp remember).1
                      rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
                        List.getElem?_append_left inside]
                      exact remember
                  | false =>
                      cases found : x[k]? with
                      | none => simp [found] at more
                      | some target => exact membershipPivotFinal (by simpa only [found] using more) _ clean

private theorem membershipPreludeFinal {E R V S Q K O : Type} (x : CI) (range : R)
    {events : List (MembershipEvent E R V S Q K O)} {reply : MembershipResult E (Sum Bool O)}
    (trace : MembershipPreludeTrace range (fun first stride last =>
      MembershipScanTrace range x first stride last (List.range x.length)) events reply) :
    MembershipFinalComparisons x range events reply := by
  cases trace with
  | @complete first stride last events reply tail =>
      exact membershipScanFinal x range first stride last _ events
        [.empty range (.ok (.inl false)), .first range (.ok first), .step range (.ok stride), .last range (.ok last)]
        reply tail (by simp [MembershipNotComparison]) rfl
  | emptyError _ | emptyTrue | emptyType _ | firstError _ | stepError _ _ | lastError _ _ _ =>
      apply membershipFinalClean
      simp [MembershipNotComparison]

private def MembershipCoordinateEvents {E R V S Q K O : Type}
    (index : I64) (budget : Nat) (events : List (MembershipEvent E R V S Q K O)) : Prop :=
  membershipObserverCalls events = [] ∧
  ∃ reads : Nat, reads ≤ budget ∧ membershipComponentIndices events = List.replicate reads index

private theorem membershipCoordinateAppend {E R V S Q K O : Type}
    {index : I64} {p q : Nat} {head tail : List (MembershipEvent E R V S Q K O)}
    (before : MembershipCoordinateEvents index p head) (after : MembershipCoordinateEvents index q tail) :
    MembershipCoordinateEvents index (p + q) (head ++ tail) := by
  obtain ⟨first, m, leM, eqM⟩ := before
  obtain ⟨last, n, leN, eqN⟩ := after
  refine ⟨?_, m + n, Nat.add_le_add leM leN, ?_⟩
  · unfold membershipObserverCalls at first last ⊢
    rw [List.filterMap_append, first, last]
    rfl
  · rw [membershipComponentIndicesAppend, eqM, eqN, List.replicate_append_replicate]

private theorem membershipCoordinateThen {E R V S Q K O A : Type}
    {index : I64} {p q : Nat}
    {first : List (MembershipEvent E R V S Q K O) → MembershipResult E A → Prop}
    {next : A → List (MembershipEvent E R V S Q K O) → MembershipResult E (Sum Bool O) → Prop}
    {events : List (MembershipEvent E R V S Q K O)} {reply : MembershipResult E (Sum Bool O)}
    (trace : MembershipTraceThen first next events reply)
    (head : ∀ events reply, first events reply → MembershipCoordinateEvents index p events)
    (tail : ∀ value events reply, next value events reply → MembershipCoordinateEvents index q events) :
    MembershipCoordinateEvents index (p + q) events := by
  cases trace with
  | error trace =>
      obtain ⟨observers, n, le, shape⟩ := head _ _ trace
      exact ⟨observers, n, by omega, shape⟩
  | ok first rest => exact membershipCoordinateAppend (head _ _ first) (tail _ _ _ rest)

private theorem membershipCoordinateComponent {E R V S Q K O : Type}
    (value : MembershipValue V) (index : I64) (events : List (MembershipEvent E R V S Q K O))
    (reply : MembershipResult E (MembershipScalar S)) (trace : MembershipComponentTrace value index events reply) :
    MembershipCoordinateEvents index 1 events := by
  refine ⟨?_, (membershipComponentTraceIndices value index events reply trace).1⟩
  cases value with
  | cartesian _ => exact trace.1 ▸ rfl
  | other _ => exact trace ▸ rfl

private theorem membershipCoordinateZero {E R V S Q K O : Type}
    (index : I64) (value : MembershipScalar S) (events : List (MembershipEvent E R V S Q K O))
    (reply : MembershipResult E (Sum Bool O)) (trace : MembershipZeroTrace value events reply) :
    MembershipCoordinateEvents index 0 events := by
  cases value with
  | native _ => exact trace.1 ▸ ⟨rfl, 0, Nat.le_refl _, rfl⟩
  | other _ => exact trace ▸ ⟨rfl, 0, Nat.le_refl _, rfl⟩

private theorem membershipCoordinateLookup {E R V S Q K O : Type} (index : I64)
    {range : R} {x : CI} {found : MembershipIndex K} {events : List (MembershipEvent E R V S Q K O)}
    {reply : MembershipResult E (Sum Bool O)} (trace : MembershipLookupTrace range x found events reply) :
    MembershipCoordinateEvents index 0 events := by
  cases trace <;> exact ⟨rfl, 0, Nat.le_refl _, rfl⟩

private theorem membershipCoordinateFound {E R V S Q K O : Type} (index : I64)
    {range : R} {x : CI} {found : Option (MembershipIndex K)}
    {events : List (MembershipEvent E R V S Q K O)} {reply : MembershipResult E (Sum Bool O)}
    (trace : MembershipFoundTrace range x found events reply) : MembershipCoordinateEvents index 0 events := by
  cases trace with
  | native trace => exact membershipCoordinateLookup index trace
  | @present key _ _ trace =>
      exact membershipCoordinateAppend (p := 0) (head := [.nothing key (.ok (.inl false))])
        ⟨rfl, 0, Nat.le_refl _, rfl⟩
        (membershipCoordinateLookup index trace)
  | _ => exact ⟨rfl, 0, Nat.le_refl _, rfl⟩

private theorem membershipCoordinateFind {E R V S Q K O : Type} (index : I64)
    {range : R} {x : CI} {target : I64} {scalar : MembershipRange Q}
    {events : List (MembershipEvent E R V S Q K O)} {reply : MembershipResult E (Sum Bool O)}
    (trace : MembershipFindTrace range x target scalar events reply) : MembershipCoordinateEvents index 0 events := by
  cases trace with
  | native trace => exact membershipCoordinateFound index trace
  | @custom scalar found _ _ trace =>
      exact membershipCoordinateAppend (p := 0) (head := [.findfirst target scalar (.ok found)])
        ⟨rfl, 0, Nat.le_refl _, rfl⟩
        (membershipCoordinateFound index trace)
  | _ => exact ⟨rfl, 0, Nat.le_refl _, rfl⟩

private theorem membershipCoordinatePivot {E R V S Q K O : Type}
    {range : R} {x : CI} {index target : I64} {first stride last : MembershipValue V}
    {events : List (MembershipEvent E R V S Q K O)} {reply : MembershipResult E (Sum Bool O)}
    (trace : MembershipPivotTrace range x index target first stride last events reply) :
    MembershipCoordinateEvents index 3 events := by
  unfold MembershipPivotTrace at trace
  apply membershipCoordinateThen (p := 1) (q := 2) trace (membershipCoordinateComponent first index)
  intro a events reply trace
  apply membershipCoordinateThen (p := 1) (q := 1) trace (membershipCoordinateComponent stride index)
  intro b events reply trace
  apply membershipCoordinateThen (p := 1) (q := 0) trace (membershipCoordinateComponent last index)
  intro c events reply trace
  apply membershipCoordinateThen (p := 0) (q := 0) trace
  · intro events reply trace
    cases a <;> cases b <;> cases c
    · exact trace.1 ▸ ⟨rfl, 0, Nat.le_refl _, rfl⟩
    all_goals exact trace ▸ ⟨rfl, 0, Nat.le_refl _, rfl⟩
  · exact fun _ _ _ trace => membershipCoordinateFind index trace

private def MembershipScanCoordinates {E R V S Q K O : Type}
    (lo hi : Nat) (events : List (MembershipEvent E R V S Q K O)) : Prop :=
  let indices := membershipComponentIndices events
  membershipObserverCalls events = [] ∧
  (∀ i ∈ indices, (lo : Int) + 1 ≤ i.val ∧ i.val ≤ (hi : Int)) ∧
  indices.Pairwise (fun left right => left.val ≤ right.val) ∧
  ∀ i : I64, (indices.filter (fun value => value.val == i.val)).length ≤ 4

private theorem membershipScanCoordinatesMono {E R V S Q K O : Type}
    {lo next hi : Nat} {events : List (MembershipEvent E R V S Q K O)}
    (order : lo ≤ next) (trace : MembershipScanCoordinates next hi events) :
    MembershipScanCoordinates lo hi events := by
  obtain ⟨observers, bounds, sorted, count⟩ := trace
  exact ⟨observers, fun j member => ⟨by have := (bounds j member).1; omega, (bounds j member).2⟩, sorted, count⟩

private theorem membershipScanCoordinatesPush {E R V S Q K O : Type}
    {k hi : Nat} {index : I64} {head tail : List (MembershipEvent E R V S Q K O)}
    (val : index.val = (k : Int) + 1) (inside : k < hi)
    (front : MembershipCoordinateEvents index 4 head)
    (rest : MembershipScanCoordinates (k + 1) hi tail) :
    MembershipScanCoordinates k hi (head ++ tail) := by
  obtain ⟨first, n, bound, shape⟩ := front
  obtain ⟨last, bounds, sorted, count⟩ := rest
  refine ⟨?_, ?_⟩
  · unfold membershipObserverCalls at first last ⊢
    rw [List.filterMap_append, first, last]
    rfl
  · rw [membershipComponentIndicesAppend, shape]
    refine ⟨?_, ?_, ?_⟩
    · intro i member
      rcases List.mem_append.mp member with member | member
      · have same := (List.mem_replicate.mp member).2
        subst i
        omega
      · have := bounds i member
        omega
    · apply List.pairwise_append.mpr
      refine ⟨?_, sorted, ?_⟩
      · exact List.pairwise_replicate.mpr (Or.inr (Int.le_refl _))
      · intro left leftMem right rightMem
        rw [(List.mem_replicate.mp leftMem).2]
        have := (bounds right rightMem).1
        omega
    · intro i
      rw [List.filter_append, List.filter_replicate]
      by_cases same : index.val = i.val
      · have empty : (membershipComponentIndices tail).filter (fun value => value.val == i.val) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro value member
          have := (bounds value member).1
          simp only [beq_iff_eq]
          omega
        simpa only [same, beq_self_eq_true, if_true, empty, List.append_nil, List.length_replicate] using bound
      · simp only [beq_iff_eq, if_neg same, List.nil_append]
        exact count i

private theorem membershipScanCoordinatesEmpty {E R V S Q K O : Type}
    (lo hi : Nat) (events : List (MembershipEvent E R V S Q K O))
    (observed : membershipObserverCalls events = []) (indices : membershipComponentIndices events = []) :
    MembershipScanCoordinates lo hi events := by
  refine ⟨observed, ?_⟩
  rw [indices]
  simp

private theorem membershipScanCoordinatesAt {E R V S Q K O : Type}
    (x : CI) (range : R) (first stride last : MembershipValue V) (positions : List Nat)
    (events : List (MembershipEvent E R V S Q K O)) (reply : MembershipResult E (Sum Bool O))
    (trace : MembershipScanTrace range x first stride last positions events reply)
    (arity : MembershipTupleArity x) (inside : ∀ k ∈ positions, k < x.length)
    (ordered : positions.Pairwise (· < ·)) (lo : Nat) (lower : ∀ k ∈ positions, lo ≤ k) :
    MembershipScanCoordinates lo x.length events := by
  induction positions generalizing events reply lo with
  | nil =>
      cases first with
      | cartesian fields =>
          obtain ⟨rfl, _⟩ := trace
          exact membershipScanCoordinatesEmpty _ _ _ rfl rfl
      | other value =>
          change events = [.equalRight x value reply] at trace
          subst events
          exact membershipScanCoordinatesEmpty _ _ _ rfl rfl
  | cons k rest ih =>
      have kInside := inside k List.mem_cons_self
      have kLower := lower k List.mem_cons_self
      let index := int ((k : Int) + 1)
      have fits : (k : Int) + 1 ≤ IntTy.max .i64 := by unfold MembershipTupleArity at arity; omega
      have val : index.val = (k : Int) + 1 :=
        wrapInt_of_inRange .i64 _ ⟨by change -9223372036854775808 ≤ _; omega, fits⟩
      have atCoordinate (events : List (MembershipEvent E R V S Q K O))
          (localReads : MembershipCoordinateEvents index 4 events) :
          MembershipScanCoordinates lo x.length events := by
        simpa only [List.append_nil] using membershipScanCoordinatesMono kLower
          (membershipScanCoordinatesPush val kInside localReads (membershipScanCoordinatesEmpty _ _ [] rfl rfl))
      unfold MembershipScanTrace at trace
      cases trace with
      | error traced =>
          obtain ⟨observed, n, le, eq⟩ := membershipCoordinateComponent stride index _ _ traced
          exact atCoordinate _ ⟨observed, n, by omega, eq⟩
      | @ok head after scalar reply headTrace tail =>
          have head := membershipCoordinateComponent stride index _ _ headTrace
          cases tail with
          | error traced =>
              obtain ⟨observed, n, le, eq⟩ := membershipCoordinateAppend head
                (membershipCoordinateZero index scalar _ _ traced)
              exact atCoordinate _ ⟨observed, n, by omega, eq⟩
          | @ok zeroEvents after zero reply zeroTrace restTrace =>
              rw [← List.append_assoc]
              have checked := membershipCoordinateAppend head (membershipCoordinateZero index scalar _ _ zeroTrace)
              cases zero with
              | inr _ =>
                  obtain ⟨rfl, _⟩ := restTrace
                  obtain ⟨observed, n, le, eq⟩ := checked
                  simpa only [List.append_nil] using atCoordinate _ ⟨observed, n, by omega, eq⟩
              | inl zero =>
                  cases zero with
                  | true =>
                      have saved := ih _ _ restTrace (fun j hj => inside j (List.mem_cons_of_mem _ hj))
                        (List.pairwise_cons.mp ordered).2 (k + 1) (List.pairwise_cons.mp ordered).1
                      obtain ⟨observed, n, le, eq⟩ := checked
                      exact membershipScanCoordinatesMono kLower
                        (membershipScanCoordinatesPush val kInside ⟨observed, n, by omega, eq⟩ saved)
                  | false =>
                      cases lookup : x[k]? with
                      | none => simp [lookup] at restTrace
                      | some target =>
                          have finish : MembershipPivotTrace range x index target first stride last after reply := by
                            simpa only [lookup] using restTrace
                          exact atCoordinate _ (membershipCoordinateAppend checked (membershipCoordinatePivot finish))

private def MembershipNoFind {E R V S Q K O : Type} (events : List (MembershipEvent E R V S Q K O)) : Prop :=
  ∀ target range reply, MembershipEvent.findfirst target range reply ∉ events

private def MembershipFindPositions {E R V S Q K O : Type}
    (x : CI) (events : List (MembershipEvent E R V S Q K O)) : Prop :=
  ∀ (i : Nat) target range reply, events[i]? = some (.findfirst target range reply) →
    ∃ position : I64, (membershipComponentIndices (events.take i)).getLast? = some position ∧
      ∃ k : Nat, (k : Int) + 1 = position.val ∧ x[k]? = some target

private theorem membershipNoFindAppend {E R V S Q K O : Type}
    {before after : List (MembershipEvent E R V S Q K O)}
    (head : MembershipNoFind before) (tail : MembershipNoFind after) : MembershipNoFind (before ++ after) := by
  intro target range reply found
  exact (List.mem_append.mp found).elim (head _ _ _) (tail _ _ _)

private theorem membershipFindPositionsOfNone {E R V S Q K O : Type}
    (x : CI) (events : List (MembershipEvent E R V S Q K O)) (noFind : MembershipNoFind events) :
    MembershipFindPositions x events := by
  intro i target range reply found
  exact False.elim (noFind _ _ _ (List.mem_of_getElem? found))

private theorem membershipComponentNoFind {E R V S Q K O : Type}
    (value : MembershipValue V) (index : I64) (events : List (MembershipEvent E R V S Q K O))
    (reply : MembershipResult E (MembershipScalar S)) (trace : MembershipComponentTrace value index events reply) :
    MembershipNoFind events := by
  cases value with
  | cartesian fields =>
      obtain ⟨rfl, _⟩ := trace
      simp [MembershipNoFind]
  | other value =>
      change events = [_] at trace
      subst events
      simp [MembershipNoFind]

private theorem membershipLookupNoFind {E R V S Q K O : Type}
    {range : R} {x : CI} {found : MembershipIndex K} {events : List (MembershipEvent E R V S Q K O)}
    {reply : MembershipResult E (Sum Bool O)} (trace : MembershipLookupTrace range x found events reply) :
    MembershipNoFind events := by
  cases trace <;> simp [MembershipNoFind]

private theorem membershipFoundNoFind {E R V S Q K O : Type}
    {range : R} {x : CI} {found : Option (MembershipIndex K)}
    {events : List (MembershipEvent E R V S Q K O)} {reply : MembershipResult E (Sum Bool O)}
    (trace : MembershipFoundTrace range x found events reply) : MembershipNoFind events := by
  cases trace with
  | native trace => exact membershipLookupNoFind trace
  | present trace => exact membershipNoFindAppend (before := [_]) (by simp [MembershipNoFind]) (membershipLookupNoFind trace)
  | _ => simp [MembershipNoFind]

private theorem membershipFindAt {E R V S Q K O : Type}
    {range : R} {x : CI} {target : I64} {scalar : MembershipRange Q}
    {events : List (MembershipEvent E R V S Q K O)} {reply : MembershipResult E (Sum Bool O)}
    (trace : MembershipFindTrace range x target scalar events reply)
    (before : List (MembershipEvent E R V S Q K O)) (clean : MembershipNoFind before)
    (position : ∀ other, scalar = .other other →
      ∃ i : I64, (membershipComponentIndices before).getLast? = some i ∧
        ∃ k : Nat, (k : Int) + 1 = i.val ∧ x[k]? = some target) :
    MembershipFindPositions x (before ++ events) := by
  have atRoot (other : Q) (ret : MembershipResult E (Option (MembershipIndex K)))
      (after : List (MembershipEvent E R V S Q K O)) (noFind : MembershipNoFind after)
      (point : ∃ i : I64, (membershipComponentIndices before).getLast? = some i ∧
        ∃ k : Nat, (k : Int) + 1 = i.val ∧ x[k]? = some target) :
      MembershipFindPositions x (before ++ .findfirst target other ret :: after) := by
    intro i actual scalar reply found
    by_cases earlier : i < before.length
    · rw [List.getElem?_append_left earlier] at found
      exact False.elim (clean _ _ _ (List.mem_of_getElem? found))
    · rw [List.getElem?_append_right (Nat.le_of_not_gt earlier)] at found
      cases place : i - before.length with
      | zero =>
          rw [place] at found
          cases found
          have same : i = before.length := by omega
          rw [same, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
          exact point
      | succ j =>
          rw [place] at found
          exact False.elim (noFind _ _ _ (List.mem_of_getElem? found))
  cases trace with
  | nativeError =>
      exact membershipFindPositionsOfNone x _ (membershipNoFindAppend clean (by simp [MembershipNoFind]))
  | native trace =>
      exact membershipFindPositionsOfNone x _ (membershipNoFindAppend clean (membershipFoundNoFind trace))
  | customError other error => exact atRoot other _ [] (by simp [MembershipNoFind]) (position other rfl)
  | @custom other found events reply trace =>
      exact atRoot other _ events (membershipFoundNoFind trace) (position other rfl)

private theorem membershipFindThen {E R V S Q K O A : Type}
    {x : CI} {first : List (MembershipEvent E R V S Q K O) → MembershipResult E A → Prop}
    {next : A → List (MembershipEvent E R V S Q K O) → MembershipResult E (Sum Bool O) → Prop}
    {events : List (MembershipEvent E R V S Q K O)} {reply : MembershipResult E (Sum Bool O)}
    (trace : MembershipTraceThen first next events reply) (before : List (MembershipEvent E R V S Q K O))
    (clean : MembershipNoFind before) (head : ∀ events reply, first events reply → MembershipNoFind events)
    (tail : ∀ front after value reply, first front (.ok value) → next value after reply →
      MembershipFindPositions x ((before ++ front) ++ after)) :
    MembershipFindPositions x (before ++ events) := by
  cases trace with
  | error trace => exact membershipFindPositionsOfNone x _ (membershipNoFindAppend clean (head _ _ trace))
  | ok front rest =>
      rw [← List.append_assoc]
      exact tail _ _ _ _ front rest

private theorem membershipComponentNativeOfNoReads {E R V S Q K O : Type}
    {value : MembershipValue V} {index : I64} {events : List (MembershipEvent E R V S Q K O)}
    {scalar : MembershipScalar S} (trace : MembershipComponentTrace value index events (.ok scalar))
    (empty : membershipComponentIndices events = []) : ∃ native, scalar = .native native := by
  cases scalar with
  | native value => exact ⟨value, rfl⟩
  | other value =>
      have found := (membershipComponentTraceIndices _ _ _ _ trace).2 value rfl
      rw [empty] at found
      cases found

private theorem membershipColonNoFind {E R V S Q K O : Type}
    (a b c : MembershipScalar S) (events : List (MembershipEvent E R V S Q K O))
    (reply : MembershipResult E (MembershipRange Q)) (trace : MembershipColonTrace a b c events reply) :
    MembershipNoFind events := by
  cases a <;> cases b <;> cases c
  · obtain ⟨rfl, _⟩ := trace
    simp [MembershipNoFind]
  all_goals
    unfold MembershipColonTrace at trace
    subst events
    simp [MembershipNoFind]

private theorem membershipColonNoReads {E R V S Q K O : Type}
    (a b c : MembershipScalar S) (events : List (MembershipEvent E R V S Q K O))
    (reply : MembershipResult E (MembershipRange Q)) (trace : MembershipColonTrace a b c events reply) :
    membershipComponentIndices events = [] := by
  cases a <;> cases b <;> cases c
  · exact trace.1.symm ▸ rfl
  all_goals exact trace.symm ▸ rfl

private theorem membershipPivotFindPositions {E R V S Q K O : Type}
    {range : R} {x : CI} {index target : I64} {first stride last : MembershipValue V}
    {events : List (MembershipEvent E R V S Q K O)} {reply : MembershipResult E (Sum Bool O)}
    (trace : MembershipPivotTrace range x index target first stride last events reply)
    (before : List (MembershipEvent E R V S Q K O)) (clean : MembershipNoFind before)
    (k : Nat) (oneBased : (k : Int) + 1 = index.val) (lookup : x[k]? = some target) :
    MembershipFindPositions x (before ++ events) := by
  unfold MembershipPivotTrace at trace
  apply membershipFindThen trace before clean (membershipComponentNoFind first index)
  intro aEvents after a reply aTrace trace
  have aClean := membershipNoFindAppend clean (membershipComponentNoFind first index _ _ aTrace)
  apply membershipFindThen trace _ aClean (membershipComponentNoFind stride index)
  intro bEvents after b reply bTrace trace
  have bClean := membershipNoFindAppend aClean (membershipComponentNoFind stride index _ _ bTrace)
  apply membershipFindThen trace _ bClean (membershipComponentNoFind last index)
  intro cEvents after c reply cTrace trace
  have cClean := membershipNoFindAppend bClean (membershipComponentNoFind last index _ _ cTrace)
  apply membershipFindThen trace _ cClean (membershipColonNoFind a b c)
  intro colonEvents after scalar reply colonTrace trace
  have colonClean := membershipNoFindAppend cClean (membershipColonNoFind a b c _ _ colonTrace)
  apply membershipFindAt trace _ colonClean
  intro other same
  refine ⟨index, ?_, k, oneBased, lookup⟩
  have combined := membershipCoordinateAppend
    (membershipCoordinateAppend (membershipCoordinateComponent first index _ _ aTrace)
      (membershipCoordinateComponent stride index _ _ bTrace))
    (membershipCoordinateComponent last index _ _ cTrace)
  obtain ⟨_, reads, _, indices⟩ := combined
  have positive : reads ≠ 0 := by
    intro empty
    rw [empty, membershipComponentIndicesAppend, membershipComponentIndicesAppend, List.replicate_zero,
      List.append_eq_nil_iff, List.append_eq_nil_iff] at indices
    obtain ⟨⟨aEmpty, bEmpty⟩, cEmpty⟩ := indices
    obtain ⟨av, rfl⟩ := membershipComponentNativeOfNoReads aTrace aEmpty
    obtain ⟨bv, rfl⟩ := membershipComponentNativeOfNoReads bTrace bEmpty
    obtain ⟨cv, rfl⟩ := membershipComponentNativeOfNoReads cTrace cEmpty
    subst scalar
    have impossible := colonTrace.2
    cases ran : RangeDependencies.makeStep av bv cv <;> rw [ran] at impossible <;> cases impossible
  rw [List.append_assoc before aEvents bEvents, List.append_assoc before (aEvents ++ bEvents) cEvents,
    membershipComponentIndicesAppend, membershipComponentIndicesAppend,
    membershipColonNoReads a b c _ _ colonTrace, List.append_nil, indices,
    List.getLast?_append, List.getLast?_replicate, if_neg positive]
  rfl

private theorem membershipZeroNoFind {E R V S Q K O : Type}
    (value : MembershipScalar S) (events : List (MembershipEvent E R V S Q K O))
    (reply : MembershipResult E (Sum Bool O)) (trace : MembershipZeroTrace value events reply) :
    MembershipNoFind events := by
  cases value with
  | native _ => obtain ⟨rfl, _⟩ := trace; simp [MembershipNoFind]
  | other _ => change events = [_] at trace; subst events; simp [MembershipNoFind]

private theorem membershipScanFindPositions {E R V S Q K O : Type}
    (x : CI) (range : R) (first stride last : MembershipValue V) (positions : List Nat)
    (events before : List (MembershipEvent E R V S Q K O)) (reply : MembershipResult E (Sum Bool O))
    (trace : MembershipScanTrace range x first stride last positions events reply)
    (arity : MembershipTupleArity x) (inside : ∀ k ∈ positions, k < x.length)
    (clean : MembershipNoFind before) :
    MembershipFindPositions x (before ++ events) := by
  induction positions generalizing events before reply with
  | nil =>
      apply membershipFindPositionsOfNone x _ (membershipNoFindAppend clean ?_)
      cases first with
      | cartesian _ => obtain ⟨rfl, _⟩ := trace; simp [MembershipNoFind]
      | other _ => change events = [_] at trace; subst events; simp [MembershipNoFind]
  | cons k rest ih =>
      let index := int ((k : Int) + 1)
      unfold MembershipScanTrace at trace
      apply membershipFindThen trace before clean (membershipComponentNoFind stride index)
      intro head after scalar reply firstTrace trace
      have checked := membershipNoFindAppend clean (membershipComponentNoFind stride index _ _ firstTrace)
      apply membershipFindThen trace _ checked (membershipZeroNoFind scalar)
      intro zeroEvents after zero reply zeroTrace finished
      have clean := membershipNoFindAppend checked (membershipZeroNoFind scalar _ _ zeroTrace)
      cases zero with
      | inr other =>
          obtain ⟨rfl, _⟩ := finished
          exact membershipFindPositionsOfNone x _ (membershipNoFindAppend clean (by simp [MembershipNoFind]))
      | inl zero =>
          cases zero with
          | true => exact ih _ _ _ finished (fun j member => inside j (List.mem_cons_of_mem k member)) clean
          | false =>
              cases lookup : x[k]? with
              | none => simp [lookup] at finished
              | some target =>
                  have position : (k : Int) + 1 = index.val := by
                    have inside := inside k List.mem_cons_self
                    unfold MembershipTupleArity at arity
                    exact (wrapInt_of_inRange .i64 ((k : Int) + 1)
                      ⟨by change -9223372036854775808 ≤ _; omega, by omega⟩).symm
                  exact membershipPivotFindPositions (by simpa only [lookup] using finished) _ clean k position lookup

private def MembershipPreludeLayout {E R V S Q K O : Type}
    (x : CI) (range : R) (events : List (MembershipEvent E R V S Q K O)) : Prop :=
  let expected := [.empty range, .first range, .step range, .last range]
  let observers := membershipObserverCalls events
  let components := membershipComponentIndices events
  (∃ rest, observers ++ rest = expected) ∧
  (match events.head? with | some (.empty actual _) => actual = range | _ => False) ∧
  (∀ i event, events[i]? = some event → i ≥ 4 → observers = expected) ∧
  (∀ value ∈ components, 1 ≤ value.val ∧ value.val ≤ (x.length : Int)) ∧
  components.Pairwise (fun left right => left.val ≤ right.val) ∧
  (∀ index : I64, (components.filter (fun value => value.val == index.val)).length ≤ 4) ∧
  MembershipFindPositions x events

private theorem membershipPreludeLayout {E R V S Q K O : Type} (x : CI) (range : R)
    {events : List (MembershipEvent E R V S Q K O)} {reply : MembershipResult E (Sum Bool O)}
    (trace : MembershipPreludeTrace range (fun first stride last =>
      MembershipScanTrace range x first stride last (List.range x.length)) events reply)
    (arity : MembershipTupleArity x) : MembershipPreludeLayout x range events := by
  cases trace with
  | @complete first stride last events reply tail =>
      have inRange : ∀ k ∈ List.range x.length, k < x.length := fun _ => List.mem_range.mp
      obtain ⟨obs, bounds, sorted, count⟩ :=
        membershipScanCoordinatesAt x range first stride last _ events reply tail arity
          inRange List.pairwise_lt_range 0 (fun _ _ => Nat.zero_le _)
      have exactObs :
          membershipObserverCalls (.empty range (.ok (.inl false)) ::
            .first range (.ok first) :: .step range (.ok stride) :: .last range (.ok last) :: events) =
          [.empty range, .first range, .step range, .last range] := by
        change _ :: _ :: _ :: _ :: membershipObserverCalls events = _
        rw [obs]
      refine ⟨⟨[], by rw [exactObs, List.append_nil]⟩, rfl,
        (fun _ _ _ _ => exactObs), bounds, sorted, count, ?_⟩
      exact membershipScanFindPositions x range first stride last _ events
        [.empty range (.ok (.inl false)), .first range (.ok first), .step range (.ok stride), .last range (.ok last)]
        reply tail arity inRange (by simp [MembershipNoFind])
  | emptyError _ | emptyTrue | emptyType _ | firstError _ | stepError _ _ | lastError _ _ _ =>
      refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · first | exact ⟨[.first range, .step range, .last range], rfl⟩ |
          exact ⟨[.step range, .last range], rfl⟩ | exact ⟨[.last range], rfl⟩ | exact ⟨[], rfl⟩
      · intro i event found late
        have lt := (List.getElem?_eq_some_iff.mp found).1
        simp only [List.length_cons, List.length_nil] at lt
        omega
      · simp [membershipComponentIndices]
      · exact List.Pairwise.nil
      · simp [membershipComponentIndices]
      · apply membershipFindPositionsOfNone
        simp [MembershipNoFind]

private theorem membershipStopFromError {E R V S Q K O : Type}
    (event : MembershipEvent E R V S Q K O) (error : Sum MembershipBaseError E)
    (detected : membershipEventError event = some error) : membershipStop event = some (.error error) := by
  simp only [membershipStop, detected]

private theorem membershipStopFromGuard {E R V S Q K O : Type}
    (event : MembershipEvent E R V S Q K O) (detected : membershipGuardFailure event = true) :
    membershipStop event = some (.error (.inl (.inr .typeError))) := by
  have clean : membershipEventError event = none := by
    cases event <;> rename_i reply <;> cases reply <;> try contradiction
    all_goals rename_i value; cases value <;> first | contradiction | rfl
  simp only [membershipStop, clean, detected, if_true]

theorem RangeMembershipObservations_proven : RangeMembershipObservations := by
  intro W E R V S Q K O ops x range initial arity
  have checked := membershipRecordedPrelude ops x range
    (fun first stride last => MembershipScanTrace range x first stride last (List.range x.length))
    (fun first stride last => membershipRecordedScan ops x range first stride last _ arity
      (fun _ member => List.mem_range.mp member)) initial []
  cases ran : membershipRun (cartesianRangeMembership (observeMembershipOps ops) x range) (initial, []) with
  | none => exact True.intro
  | some outcome =>
      obtain ⟨reply, final, records⟩ := outcome
      rw [ran] at checked
      obtain ⟨fresh, eq, chain, trace⟩ := checked
      simp only [List.nil_append] at eq
      subst records
      let events := fresh.map (fun record => record.2.2)
      obtain ⟨prefixOrder, first, complete, bounds, ordered, count, points⟩ :=
        membershipPreludeLayout x range trace arity
      have stops := membershipPreludeStops range x trace
      refine ⟨membershipCallChainThread chain, prefixOrder, first, ?_, ?_, count,
        membershipPreludeFinal x range trace⟩
      · intro i event found
        refine ⟨complete i event found, ?_, ?_, ?_⟩
        · exact fun error detected => stops i event found _ (membershipStopFromError event error detected)
        · exact fun detected => stops i event found _ (membershipStopFromGuard event detected)
        · cases event with
          | component value index result =>
              have member : index ∈ membershipComponentIndices events :=
                List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? found, rfl⟩
              exact bounds index member
          | findfirst target range returned =>
              cases returned with
              | error _ => exact points i target range _ found
              | ok candidate =>
                  cases candidate with
                  | none => exact stops i _ found _ rfl
                  | some _ => exact points i target range _ found
          | empty range returned | nothing range returned =>
              cases returned with
              | error _ => trivial
              | ok value =>
                  cases value with
                  | inr _ => trivial
                  | inl value =>
                      cases value with
                      | false => trivial
                      | true => exact stops i _ found _ rfl
          | _ => trivial
      · intro i left right readLeft readRight
        obtain ⟨insideL, sameL⟩ := List.getElem?_eq_some_iff.mp readLeft
        obtain ⟨insideR, sameR⟩ := List.getElem?_eq_some_iff.mp readRight
        rw [← sameL, ← sameR]
        exact List.pairwise_iff_getElem.mp ordered _ _ insideL insideR (by omega)

private theorem membershipNativeComponent (ops : MembershipNativeOps) (fields : CI)
    (index value : I64) (projection : CartesianLine.coordinateAt fields index = .ok value) :
    membershipComponent ops (.cartesian fields) index = .ok (.native value) := by
  change (do
    let selected ← membershipLift (m := Except MembershipBaseError)
      (CartesianLine.coordinateAt fields index)
    pure (.native selected : MembershipScalar Empty)) = _
  rw [projection]
  rfl

private theorem membershipNativeIsZero (ops : MembershipNativeOps) (value : I64) :
    membershipIszero ops (.native value) = .ok (.inl (decide (value.val = 0))) := by
  change (do
    let zero ← membershipLift (m := Except MembershipBaseError)
      ((JuliaLean.base.number.iszero
        (fun x => .ok (JuliaLean.base.int.zero x))
        (fun x y => .ok (JuliaLean.base.int.eqSame x y)) value).mapError
        JuliaLean.base.range.Exc.jl)
    pure (Sum.inl zero : Sum Bool Empty)) = _
  unfold JuliaLean.base.number.iszero
  change (Except.ok (Sum.inl (JuliaLean.base.int.eqSame value (int 0)) : Sum Bool Empty)) = _
  rw [JuliaLean.Proofs.base.int.eqSame_eq]
  rfl

set_option maxRecDepth 2048 in
private theorem membershipNativeBump (ops : MembershipNativeOps) (x : CI)
    (range : CartesianStepRange64) (first stride last : CI) (k : Nat) (rest : List Nat)
    (index step : I64) (position : JuliaLean.base.int.add (int k) (int 1) = index)
    (project : CartesianLine.coordinateAt stride index = .ok step) (zero : step.val = 0) :
    membershipNativeScan ops x range first stride last (k :: rest) =
      membershipNativeScan ops x range first stride last rest := by
  have component := membershipNativeComponent ops stride index step project
  have test := membershipNativeIsZero ops step
  rw [decide_eq_true zero] at test
  unfold membershipNativeScan membershipScan
  rw [List.forIn_cons]
  simp only [position, component, test, membershipBoolInl, membershipBindOk,
    membershipPure, Bool.not_true, Bool.false_eq_true, ite_false]

set_option maxRecDepth 2048 in
private theorem membershipNativePivot (ops : MembershipNativeOps) (x : CI)
    (range : CartesianStepRange64) (first stride last : CI) (k : Nat) (rest : List Nat)
    (index ref step stop target : I64) (position : JuliaLean.base.int.add (int k) (int 1) = index)
    (refAt : CartesianLine.coordinateAt first index = .ok ref)
    (stepAt : CartesianLine.coordinateAt stride index = .ok step)
    (lastAt : CartesianLine.coordinateAt last index = .ok stop)
    (targetAt : CartesianLine.coordinateAt x index = .ok target)
    (nonzero : step.val ≠ 0) (found : Option I64)
    (colon : RangeDependencies.makeStep ref step stop = .ok ⟨ref, step, stop⟩)
    (search : CartesianLine.scalarFindFirst target ⟨ref, step, stop⟩ = .ok found) :
    membershipNativeScan ops x range first stride last (k :: rest) =
      (match found with
      | none => .ok (.inl false)
      | some key => do
          let value ← ops.getindex range (.native key)
          membershipEqualLeft ops value x) := by
  have test := membershipNativeIsZero ops step
  rw [decide_eq_false nonzero] at test
  have makeRange : membershipColon ops (.native ref) (.native step) (.native stop) =
      .ok (.native ⟨ref, step, stop⟩) := by
    change (do
      let result ← membershipLift (m := Except MembershipBaseError)
        (RangeDependencies.makeStep ref step stop)
      pure (.native result : MembershipRange Empty)) = _
    rw [colon]
    rfl
  have findKey : membershipFindfirst ops target (.native ⟨ref, step, stop⟩) =
      .ok (found.map MembershipIndex.native) := by
    change (do
      let result ← membershipLift (m := Except MembershipBaseError)
        (CartesianLine.scalarFindFirst target ⟨ref, step, stop⟩)
      pure (result.map (MembershipIndex.native (OtherIndex := Empty)))) = _
    rw [search]
    rfl
  unfold membershipNativeScan membershipScan
  rw [List.forIn_cons]
  have targetValue : membershipLift (m := Except MembershipBaseError)
      (CartesianLine.coordinateAt x index) = .ok target := by rw [targetAt]; rfl
  simp only [position, membershipNativeComponent ops _ _ _ refAt,
    membershipNativeComponent ops _ _ _ stepAt, membershipNativeComponent ops _ _ _ lastAt,
    test, membershipBoolInl, membershipBindOk, membershipPure,
    Bool.not_false, ite_true, targetValue, makeRange, findKey]
  cases found with
  | none => rfl
  | some key =>
    simp only [Option.map_some, Bool.false_eq_true, ite_false, membershipBindOk]
    cases fetched : ops.getindex range (.native key) with
    | error error => simp only [fetched, membershipBindError]
    | ok value =>
      cases comparison : membershipEqualLeft ops value x <;>
        simp only [fetched, comparison, membershipBindOk, membershipBindError, membershipPure]

private theorem membershipNativeScanCorrect (range : CartesianStepRange64) (x first last : CI)
    (firstRun : CartesianLine.first range = .ok first)
    (lastRun : CartesianLine.last range = .ok last)
    (firstValues : first.map (fun coordinate => coordinate.val) = MembershipLinePoint range 1)
    (valid : MembershipLineValid range) (arity : x.length = range.ref.length)
    (query : ∀ v ∈ x, -2147483648 ≤ (v : I64).val ∧ v.val ≤ 2147483648)
    (refs : ∀ v ∈ range.ref, -2147483648 ≤ (v : I64).val ∧ v.val ≤ 2147483648)
    (steps : ∀ v ∈ range.step, -2147483648 ≤ (v : I64).val ∧ v.val ≤ 2147483648)
    (len : 1 ≤ range.len.val ∧ range.len.val ≤ 2147483648)
    (positions : List Nat) (inRange : ∀ k ∈ positions, k < x.length)
    (zerosOutside : ∀ (k : Nat) (step : I64), k ∉ positions →
      range.step[k]? = some step → step.val = 0) :
    ∃ answer, membershipNativeScan concreteMembershipOps x range first range.step last positions =
      .ok (.inl answer) ∧ (answer = true ↔ MembershipAffineHit range x) := by
  induction positions with
  | nil =>
    refine ⟨cartesianEq x first, rfl, ?_⟩
    have allZero (v : I64) (mem : v ∈ range.step) : v.val = 0 := by
      obtain ⟨k, lookup⟩ := List.mem_iff_getElem?.mp mem
      exact zerosOutside k v (by simp) lookup
    rw [membershipCartesianEqTrue, firstValues]
    constructor
    · intro equal
      exact ⟨1, by omega, len.1, equal⟩
    · rintro ⟨p, _, _, hit⟩
      exact hit.trans (membershipLinePointConstant range p 1 allZero)
  | cons k rest ih =>
    have kIn := inRange k List.mem_cons_self
    have refIn : k < range.ref.length := arity ▸ kIn
    have stepIn : k < range.step.length := valid.2.2.2.1 ▸ refIn
    let step := range.step[k]
    have stepAt : range.step[k]? = some step := List.getElem?_eq_getElem stepIn
    have fits : (k : Int) + 1 ≤ IntTy.max .i64 := by
      have rank := valid.2.2.2.2
      unfold MembershipTupleArity at rank
      omega
    let index := int ((k : Int) + 1)
    have position := membershipNativePosition k fits
    have stepRun : CartesianLine.coordinateAt range.step index = .ok step :=
      membershipCoordinateAtIndex range.step k step stepAt fits
    by_cases zero : step.val = 0
    · rw [membershipNativeBump concreteMembershipOps x range first range.step last k rest
        index step position stepRun zero]
      apply ih
      · exact fun j member => inRange j (List.mem_cons_of_mem _ member)
      · intro j s outside lookup
        by_cases atHead : j = k
        · subst j
          rw [stepAt] at lookup
          exact (Option.some.inj lookup) ▸ zero
        · exact zerosOutside j s (by simp [atHead, outside]) lookup
    · let ref := range.ref[k]
      let target := x[k]
      have refAt : range.ref[k]? = some ref := List.getElem?_eq_getElem refIn
      have targetAt : x[k]? = some target := List.getElem?_eq_getElem kIn
      have targetRun := membershipCoordinateAtIndex x k target targetAt fits
      obtain ⟨firstPoint, firstAccess, firstCoordinate⟩ :=
        membershipUnsafeAtCoordinate range (int 1) k ref step refAt stepAt fits
      obtain ⟨lastPoint, lastAccess, lastCoordinate⟩ :=
        membershipUnsafeAtCoordinate range range.len k ref step refAt stepAt fits
      have firstEq : firstPoint = first :=
        Except.ok.inj (firstAccess.symm.trans firstRun)
      have lastEq : lastPoint = last :=
        Except.ok.inj (lastAccess.symm.trans lastRun)
      rw [firstEq] at firstCoordinate
      rw [lastEq] at lastCoordinate
      obtain ⟨colon, found, search, spec⟩ := membershipPivotCandidate range x k ref step target
        valid refs steps (query target (List.mem_of_getElem? targetAt)) len refAt stepAt targetAt zero
      have scan := membershipNativePivot concreteMembershipOps x range first range.step last
        k rest index _ step _ target position firstCoordinate stepRun lastCoordinate targetRun
        zero found colon search
      cases found with
      | none =>
        refine ⟨false, scan, ?_⟩
        exact ⟨(fun h => Bool.noConfusion h), fun hit => False.elim (spec hit)⟩
      | some key =>
        obtain ⟨point, retrieved, correct⟩ := spec
        refine ⟨cartesianEq point x, scan.trans ?_, correct⟩
        have fetched : concreteMembershipOps.getindex range (.native key) =
            .ok (.cartesian point) := by
          change (do
            let result ← membershipLift (m := Except MembershipBaseError)
              (CartesianLine.indexAt range key)
            pure (MembershipValue.cartesian (OtherValue := Empty) result)) = _
          rw [retrieved]
          rfl
        change (do
          let value ← concreteMembershipOps.getindex range (.native key)
          membershipEqualLeft concreteMembershipOps value x) = _
        rw [fetched]
        rfl

/-- On a line whose coordinates and length fit the reasonable-input limits,
the installed Cartesian membership method decides membership in the affine sequence. -/
theorem membershipNativeGeometry (x : CI) (range : CartesianStepRange64)
    (valid : MembershipLineValid range) (arity : x.length = range.ref.length)
    (query : ∀ v ∈ x, -2147483648 ≤ (v : I64).val ∧ v.val ≤ 2147483648)
    (refs : ∀ v ∈ range.ref, -2147483648 ≤ (v : I64).val ∧ v.val ≤ 2147483648)
    (steps : ∀ v ∈ range.step, -2147483648 ≤ (v : I64).val ∧ v.val ≤ 2147483648)
    (len : range.len.val ≤ 2147483648) :
    ∃ answer, cartesianRangeMembership concreteMembershipOps x range = .ok (.inl answer) ∧
      (answer = true ↔ ∃ p : Int, 1 ≤ p ∧ p ≤ range.len.val ∧
        x.map (fun coordinate => coordinate.val) = MembershipLinePoint range p) := by
  by_cases empty : range.len.val = 0
  · refine ⟨false, membershipNativeEmpty x range empty, ?_⟩
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨p, low, high, _⟩
      omega
  · have positive : 1 ≤ range.len.val := by have := valid.1; omega
    have check : CartesianLine.isEmpty range = .ok false :=
      (membershipNativeEmptyTest range).trans (congrArg Except.ok (decide_eq_false empty))
    obtain ⟨first, firstRun, firstValues⟩ := membershipUnsafeAtPoint range (int 1)
    obtain ⟨last, lastRun, _⟩ := membershipUnsafeAtPoint range range.len
    have zerosOutside (k : Nat) (step : I64) (out : k ∉ List.range x.length)
        (lookup : range.step[k]? = some step) : step.val = 0 := by
      obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp lookup
      rw [← valid.2.2.2.1, ← arity] at inside
      exact False.elim (out (List.mem_range.mpr inside))
    obtain ⟨answer, scan, correct⟩ := membershipNativeScanCorrect range x first last
      firstRun lastRun firstValues valid arity query refs steps ⟨positive, len⟩ _
      (fun _ member => List.mem_range.mp member) zerosOutside
    refine ⟨answer, ?_, correct⟩
    rw [membershipNativeScanStart concreteMembershipOps x range first range.step last
      (membershipConcreteEmptyTest range false check) (membershipConcreteFirst range firstRun)
      rfl (membershipConcreteLast range lastRun)]
    exact scan

private theorem noPointOnRejectedLine (claimed : RangeMembershipConcreteGeometry)
    (x : CI) (line : CartesianStepRange64) (valid : MembershipLineValid line)
    (arity : x.length = line.ref.length)
    (rejected : cartesianRangeMembership concreteMembershipOps x line = .ok (.inl false)) :
    ¬ ∃ position : Int, 1 ≤ position ∧ position ≤ line.len.val ∧
      x.map (fun coordinate => coordinate.val) = MembershipLinePoint line position := by
  have h := claimed x line valid arity
  rw [rejected] at h
  exact fun witness => Bool.noConfusion (h.mpr witness)

/-- Wrapping from `typemax(Int)` to `typemin(Int)` makes the scalar search
range empty even though the concrete Cartesian `StepRangeLen` contains both
endpoints. -/
theorem RangeMembershipConcreteGeometry_refuted :
    ¬ RangeMembershipConcreteGeometry := by
  intro claimed
  let line : CartesianStepRange64 :=
    ⟨[int 9223372036854775807], [int 1], int 2, int 1⟩
  let query : CI := [int 9223372036854775807]
  have valid : MembershipLineValid line := by
    dsimp [MembershipLineValid, line]
    refine ⟨by decide, by decide, by decide, rfl, ?_⟩
    unfold MembershipTupleArity
    decide
  have evaluated :
      cartesianRangeMembership concreteMembershipOps query line = .ok (.inl false) := by
    decide
  have witness :
      ∃ position : Int, 1 ≤ position ∧ position ≤ line.len.val ∧
        query.map (fun coordinate => coordinate.val) = MembershipLinePoint line position := by
    refine ⟨1, by omega, by decide, ?_⟩
    dsimp [query, line, MembershipLinePoint, membershipSignedResidue]
    change [9223372036854775807] =
      [((9223372036854775807 + 9223372036854775808) %
        18446744073709551616) - 9223372036854775808]
    exact congrArg (fun x : Int => [x]) (by decide)
  exact noPointOnRejectedLine claimed query line valid rfl evaluated witness

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean.Registry

def entriesModels2Group3RangePublic : List Entry := [
  { id := "multidimensional-cartesian-range-membership-observations",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["Base.in(x::CartesianIndex{N}, r::AbstractRange{CartesianIndex{N}}) where {N}"],
    statement := "Range membership observes emptiness/first/step/last in order, scans coordinate positions without decreasing them, fetches at most one candidate, preserves original comparison operands and arbitrary equality returns, and stops at the first exception or non-Bool control predicate while retaining state.",
    source := "base/multidimensional.jl:193-208; doc/src/manual/arrays.md:800-820",
    status := .proven, prop := ``Models2Group3.RangeMembershipObservations,
    thm := some ``Models2Group3.RangeMembershipObservations_proven,
    notes := "All dispatch leaves, malformed eltype returns, user exceptions, and mutable effects are quantified without callee laws. Actual helper dependencies: membershipLift/Bool/Component/Iszero/Colon/Findfirst/EqualLeft/EqualRight." },
  { id := "multidimensional-cartesian-range-membership-empty-guard",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["Base.in(x::CartesianIndex{N}, r::AbstractRange{CartesianIndex{N}}) where {N}"],
    statement := "An empty range returns false immediately after the emptiness observation; a non-Bool emptiness value raises TypeError there, preserving its state changes and skipping every later callee.",
    source := "base/multidimensional.jl:194", status := .proven,
    prop := ``Models2Group3.RangeMembershipEmptyGuard, thm := some ``Models2Group3.RangeMembershipEmptyGuard_proven },
  { id := "multidimensional-cartesian-range-membership-zero-rank-replies",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["Base.in(x::CartesianIndex{N}, r::AbstractRange{CartesianIndex{N}}) where {N}"],
    statement := "Rank-zero nonempty membership preserves every value or exception returned by the final custom x==first comparison and its final state, without a fabricated Bool assertion.",
    source := "base/multidimensional.jl:195,200-207", status := .proven,
    prop := ``Models2Group3.RangeMembershipZeroRankReplies, thm := some ``Models2Group3.RangeMembershipZeroRankReplies_proven },
  { id := "multidimensional-cartesian-range-membership-native-geometry",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["Base.in(x::CartesianIndex{N}, r::AbstractRange{CartesianIndex{N}}) where {N}"],
    statement := "On every constructible native CartesianIndex StepRangeLen, membership returns a Bool matching existence of an indexed affine point modulo 2^64, including all offsets, zero/negative strides, rank zero, empty lengths, and overflowing coordinate arithmetic.",
    source := "base/multidimensional.jl:193-208; base/range.jl:512-525,986-989; doc/src/manual/integers-and-floating-point-numbers.md:231-249",
    status := .refuted, prop := ``Models2Group3.RangeMembershipConcreteGeometry,
    thm := some ``Models2Group3.RangeMembershipConcreteGeometry_refuted,
    issue := "No direct duplicate found; #59032 and #43336 (open, related). See bugs/multidimensional-cartesian-line-membership.yaml.",
    notes := "Refuted by a length-two StepRangeLen starting at typemax(Int) with step one: both Cartesian endpoints are stored, but each endpoint membership test returns false because the scalar search range wraps to typemin(Int) and is empty." }
]

end JuliaLean.Proofs.base.multidimensional
