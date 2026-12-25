import JuliaLean.base.abstractarray
import JuliaLean.base.array
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.abstractarray.ExtendedIndex

open JuliaLean JuliaLean.base.abstractarray JuliaLean.Reasonable

private def entry (span fn statement : String) (p h rp rw rh : Lean.Name) : Registry.Entry :=
  { id := "abstractarray-extended-" ++ span, juliaFile := "base/abstractarray.jl"
    juliaFns := [fn], statement, source := "base/abstractarray.jl:" ++ span
    status := .proven, prop := p, thm := some h
    rprop := some rp, rweaken := some rw, rstatus := .proven, rthm := some rh }

section Calcindex

private def calcStep (offsets inner products : List I64) (acc j : I64) : Result I64 := do
  let x ← tupleGet inner j
  let y ← tupleGet offsets j
  let p ← tupleGet products (j - int 1)
  return acc + (x + y) * p

private theorem forIn_calcStep (offsets inner products js : List I64) (acc : I64) :
    forIn js acc (fun j r => do
      let x ← tupleGet inner j
      let y ← tupleGet offsets j
      let p ← tupleGet products (j - int 1)
      return .yield (r + (x + y) * p)) = js.foldlM (calcStep offsets inner products) acc := by
  induction js generalizing acc with
  | nil => rfl
  | cons j js ih =>
    simp only [List.forIn_cons, List.foldlM_cons, calcStep]
    cases h₁ : tupleGet inner j <;>
      cases h₂ : tupleGet offsets j <;>
      cases h₃ : tupleGet products (j - int 1) <;>
      simp [h₁, h₂, h₃, Bind.bind, Except.bind, Pure.pure, Except.pure, ih]
    exact ih _

private def calcReference (offsets inner products : List I64) (nd : I64) : Result I64 := do
  let x ← tupleGet inner (int 1)
  let y ← tupleGet offsets (int 1)
  (JuliaLean.base.array.intRange (int 2) nd).foldlM (calcStep offsets inner products)
    (x + y + int 1)

private def Calcindex (reasonable : Bool) : Prop :=
  ∀ (offsets inner products : List I64) (nd : I64),
    (reasonable = true → ReasonableArray [(1, offsets.length)] offsets.length ∧
      ReasonableArray [(1, inner.length)] inner.length) →
    hvncatCalcIndex tupleGet tupleGet (fun lo hi => pure (JuliaLean.base.array.intRange lo hi))
      offsets inner products nd = calcReference offsets inner products nd

def calcindexProp : Prop := Calcindex false
def calcindexRprop : Prop := Calcindex true

theorem calcindexProven : calcindexProp := by
  intro offsets inner products nd _
  unfold hvncatCalcIndex calcReference
  simp only [pure_bind, bind_pure]
  cases h₁ : tupleGet inner (int 1) <;> cases h₂ : tupleGet offsets (int 1) <;>
    simp [h₁, h₂, forIn_calcStep, Bind.bind, Except.bind, Pure.pure, Except.pure]
  exact forIn_calcStep offsets inner products _ _

theorem calcindexRweaken : calcindexProp → calcindexRprop := by
  intro h offsets inner products nd _
  exact h offsets inner products nd (fun impossible => Bool.noConfusion impossible)

theorem calcindexRproven : calcindexRprop := calcindexRweaken calcindexProven

end Calcindex

section Ind2sub

private abbrev Axis := I64 × I64

private def truncDivRem (i n : I64) : Result (I64 × I64) :=
  if n.val = 0 ∨ (i.val = IntTy.min .i64 ∧ n.val = -1) then .error (.julia .divideError)
  else .ok (int (i.val.tdiv n.val), int (i.val.tmod n.val))

/-- Each pair contains the first index and native axis length. -/
private def recurse : List Axis → I64 → Result (List I64)
  | [], i => .ok [i + int 1]
  | [a], i => .ok [i + a.1]
  | a :: b :: rest, i =>
    ind2subRecurse ListHead (fun ax => .ok ax.2) truncDivRem
      (fun j ax => .ok (j + ax.1)) (fun xs => .ok xs.tail)
      (fun _ j => recurse (b :: rest) j) (a :: b :: rest) i
where ListHead (xs : List Axis) : Result Axis :=
  match xs with
  | [] => .error (.julia .boundsError)
  | a :: _ => .ok a

private def axisIntervals (axes : List Axis) : List (Int × Int) :=
  axes.map fun a => (a.1.val, a.1.val + a.2.val - 1)

private def Ind2sub (reasonable : Bool) : Prop :=
  ∀ (a b : Axis) (rest : List Axis) (i : I64),
    (reasonable = true → ReasonableAxes (axisIntervals (a :: b :: rest))) →
    (a.2.val = 0 → recurse (a :: b :: rest) i = .error (.julia .divideError)) ∧
    (∀ q r tail, truncDivRem i a.2 = .ok (q, r) → recurse (b :: rest) q = .ok tail →
      recurse (a :: b :: rest) i = .ok ((r + a.1) :: tail)) ∧
    (∀ out, recurse (a :: b :: rest) i = .ok out → out.length = rest.length + 2)

private theorem recurse_length (axes : List Axis) (i : I64) (out : List I64)
    (h : recurse axes i = .ok out) : out.length = max 1 axes.length := by
  induction axes generalizing i out with
  | nil =>
    change (Except.ok [i + int 1] : Result (List I64)) = .ok out at h
    cases h
    rfl
  | cons a axes ih =>
    cases axes with
    | nil =>
      change (Except.ok [i + a.1] : Result (List I64)) = .ok out at h
      cases h
      rfl
    | cons b rest =>
      simp only [recurse, recurse.ListHead, ind2subRecurse, Bind.bind, Except.bind,
        Pure.pure, Except.pure, List.tail_cons] at h
      cases hqr : truncDivRem i a.2 with
      | error e => simp [hqr] at h
      | ok qr =>
        obtain ⟨q, r⟩ := qr
        cases ht : recurse (b :: rest) q with
        | error e => simp [hqr, ht] at h
        | ok tail =>
          simp [hqr, ht] at h
          subst out
          have len := ih q tail ht
          simp at len ⊢
          omega

def ind2subProp : Prop := Ind2sub false
def ind2subRprop : Prop := Ind2sub true

theorem ind2subProven : ind2subProp := by
  intro a b rest i _
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    simp [recurse, recurse.ListHead, ind2subRecurse, truncDivRem, hz, Bind.bind, Except.bind]
  · intro q r tail hqr ht
    simp [recurse, recurse.ListHead, ind2subRecurse, hqr, ht, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  · intro out h
    simpa using recurse_length (a :: b :: rest) i out h

theorem ind2subRweaken : ind2subProp → ind2subRprop := by
  intro h a b rest i _
  exact h a b rest i (fun impossible => Bool.noConfusion impossible)

theorem ind2subRproven : ind2subRprop := ind2subRweaken ind2subProven

private def dynamicRecurse {A I C : Type} (axisLength : A → Result I)
    (divrem : I → I → Result (I × I)) (coord : I → A → Result C)
    (addOne : I → Result C) : List A → I → Result (List C)
  | [], i => ind2subRecurseEmpty addOne i
  | [a], i => return [← coord i a]
  | a :: b :: rest, i =>
    ind2subRecurse
      (fun xs => match xs with | [] => .error (.julia .boundsError) | x :: _ => .ok x)
      axisLength divrem coord (fun xs => .ok xs.tail)
      (fun _ j => dynamicRecurse axisLength divrem coord addOne (b :: rest) j)
      (a :: b :: rest) i

private def DynamicSubscripts (reasonable : Bool) : Prop :=
  ∀ (A I C : Type) (axisLength : A → Result I) (divrem : I → I → Result (I × I))
    (coord : I → A → Result C) (addOne : I → Result C)
    (axes : List A) (observe : A → Int × Int) (i : I) (out : List C),
    (reasonable = true → ReasonableAxes (axes.map observe)) →
    dynamicRecurse axisLength divrem coord addOne axes i = .ok out →
    out.length = max 1 axes.length

def dynamicSubscriptsProp : Prop := DynamicSubscripts false
def dynamicSubscriptsRprop : Prop := DynamicSubscripts true

theorem dynamicSubscriptsProven : dynamicSubscriptsProp := by
  intro A I C len divrem coord addOne axes observe i out _
  induction axes generalizing i out with
  | nil =>
    intro result
    cases h : addOne i <;> simp [dynamicRecurse, ind2subRecurseEmpty, h,
      Bind.bind, Except.bind, Pure.pure, Except.pure] at result
    subst out
    rfl
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro result
      cases h : coord i a <;> simp [dynamicRecurse, h, Bind.bind, Except.bind,
        Pure.pure, Except.pure] at result
      subst out
      rfl
    | cons b tail =>
      intro result
      simp only [dynamicRecurse, ind2subRecurse, Bind.bind, Except.bind, Pure.pure, Except.pure] at result
      cases hl : len a with
      | error e => simp [hl] at result
      | ok n =>
        cases hd : divrem i n with
        | error e => simp [hl, hd] at result
        | ok p =>
          obtain ⟨q, r⟩ := p
          cases hc : coord r a with
          | error e => simp [hl, hd, hc] at result
          | ok c =>
            cases ht : dynamicRecurse len divrem coord addOne (b :: tail) q with
            | error e => simp [hl, hd, hc, ht] at result
            | ok cs =>
              simp [hl, hd, hc, ht] at result
              subst out
              have n := ih q cs (fun impossible => Bool.noConfusion impossible) ht
              simp at n ⊢
              omega

theorem dynamicSubscriptsRweaken : dynamicSubscriptsProp → dynamicSubscriptsRprop := by
  intro h A I C len divrem coord addOne axes observe i out _
  exact h A I C len divrem coord addOne axes observe i out
    (fun impossible => Bool.noConfusion impossible)

theorem dynamicSubscriptsRproven : dynamicSubscriptsRprop :=
  dynamicSubscriptsRweaken dynamicSubscriptsProven

private abbrev IndexValue (O : Type) := Sum I64 O

private def indexDivrem {O : Type}
    (selected : IndexValue O → IndexValue O → Result (IndexValue O × IndexValue O)) :
    IndexValue O → IndexValue O → Result (IndexValue O × IndexValue O)
  | .inl i, .inl n => (truncDivRem i n).map fun (q, r) => (.inl q, .inl r)
  | i, n => selected i n

private def subscriptWithRanges {O R : Type}
    (len first : R → Result (IndexValue O))
    (divrem : IndexValue O → IndexValue O → Result (IndexValue O × IndexValue O))
    (add : IndexValue O → IndexValue O → Result (IndexValue O))
    (axes : List (Sum (IndexValue O) R)) (i : IndexValue O) : Result (List (IndexValue O)) :=
  let length := fun
    | .inl n => Except.ok n
    | .inr r => indexLengthRange len r
  let addOne := fun j => add j (.inl (int 1))
  let lookup := fun j axis => match axis with
    | .inl n => lookupInteger addOne j n
    | .inr r => lookupRange first add j r
  dynamicRecurse length (indexDivrem divrem) lookup addOne axes i

private def LinkedSubscripts (reasonable : Bool) : Prop :=
  ∀ (O R : Type) (len first : R → Result (IndexValue O))
    (divrem : IndexValue O → IndexValue O → Result (IndexValue O × IndexValue O))
    (add : IndexValue O → IndexValue O → Result (IndexValue O))
    (axes : List (Sum (IndexValue O) R)) (observe : Sum (IndexValue O) R → Int × Int)
    (i : IndexValue O), (reasonable = true → ReasonableAxes (axes.map observe)) →
    (∀ n q a rest, axes = .inl (.inl n) :: a :: rest → i = .inl q → n.val = 0 →
      subscriptWithRanges len first divrem add axes i = .error (.julia .divideError)) ∧
    ∀ out, subscriptWithRanges len first divrem add axes i = .ok out →
      out.length = max 1 axes.length

def linkedSubscriptsProp : Prop := LinkedSubscripts false
def linkedSubscriptsRprop : Prop := LinkedSubscripts true

theorem linkedSubscriptsProven : linkedSubscriptsProp := by
  intro O R len first divrem add axes observe i _
  refine ⟨?_, ?_⟩
  · intro n q a rest haxes hi hz
    subst axes
    subst i
    simp [subscriptWithRanges, dynamicRecurse, ind2subRecurse, indexDivrem, truncDivRem, hz,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    rfl
  · intro out h
    exact dynamicSubscriptsProven _ _ _ _ _ _ _ axes observe i out
      (fun impossible => Bool.noConfusion impossible) h

theorem linkedSubscriptsRweaken : linkedSubscriptsProp → linkedSubscriptsRprop :=
  fun h O R len first divrem add axes observe i _ =>
    h O R len first divrem add axes observe i (fun impossible => Bool.noConfusion impossible)

theorem linkedSubscriptsRproven : linkedSubscriptsRprop :=
  linkedSubscriptsRweaken linkedSubscriptsProven

end Ind2sub

section Sub2ind

open JuliaLean.base.abstractarray.Models1Group1
open JuliaLean.base.abstractarray.CompletionSectionC

private abbrev ClosedSubscriptOps (Other Axis : Type) :=
  SubscriptOps Result Other Axis Empty

private def oneToSubscript {O Axis : Type} (ops : ClosedSubscriptOps O Axis)
    (axis : Axis) (indices : List (SubscriptValue O)) : Result (SubscriptValue O) :=
  sub2indOneTo
    (fun a stride index coords =>
      subscriptLoop ops (.tuple ⟨[a], by simp only [List.length_cons, List.length_nil]; decide⟩)
        (.native stride) (.native index) coords)
    axis indices

private def Sub2indOneTo (reasonable : Bool) : Prop :=
  ∀ (O Axis : Type) (ops : ClosedSubscriptOps O Axis) (axis : Axis) (stop : Axis → Int),
    (reasonable = true → ReasonableAxes [(1, stop axis)]) →
    oneToSubscript ops axis [] = .ok (.native (int 1)) ∧
    ∀ first rest stride off product index,
      ops.nextL (.native (int 1)) axis = .ok stride →
      ops.offsetin first axis = .ok off →
      subscriptMultiply ops off (.native (int 1)) = .ok product →
      subscriptAdd ops (.native (int 1)) product = .ok index →
      oneToSubscript ops axis (first :: rest) =
        subscriptLoop ops (.tuple ⟨[], by simp only [List.length_nil]; decide⟩) stride index rest

def sub2indProp : Prop := Sub2indOneTo false
def sub2indRprop : Prop := Sub2indOneTo true

theorem sub2indProven : sub2indProp := by
  intro O Axis ops axis _ _
  refine ⟨rfl, ?_⟩
  intro first rest stride off product index hstride hoff hprod hindex
  have hget : tupleGet [axis] (int 1) = .ok axis := rfl
  simp [oneToSubscript, sub2indOneTo, subscriptLoop, subscriptHead, subscriptTail,
    hget, hstride, hoff, hprod, hindex, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem sub2indRweaken : sub2indProp → sub2indRprop := by
  intro h O Axis ops axis stop _
  exact h O Axis ops axis stop (fun impossible => Bool.noConfusion impossible)

theorem sub2indRproven : sub2indRprop := sub2indRweaken sub2indProven

private def oneToOps {O Axis : Type} (ops : ClosedSubscriptOps O Axis)
    (length first : Axis → Result (SubscriptValue O)) : ClosedSubscriptOps O Axis :=
  { ops with
    nextL := fun stride axis => do subscriptMultiply ops stride (← length axis)
    offsetin := fun index axis => do subscriptSubtract ops index (← first axis) }

private def oneToTail {O Axis : Type} (ops : ClosedSubscriptOps O Axis)
    (stride index : SubscriptValue O) (coords : List (SubscriptValue O)) : Result (SubscriptValue O) :=
  subscriptLoop ops (.tuple ⟨[], Nat.zero_le _⟩) stride index coords

private def LinkedOneTo (reasonable : Bool) : Prop :=
  ∀ (O Axis : Type) (arith : ClosedSubscriptOps O Axis)
    (length first : Axis → Result (SubscriptValue O)) (stop : Axis → Int)
    (axis : Axis) (coords : List (SubscriptValue O)),
    (reasonable = true → ReasonableAxes [(1, stop axis)]) →
    let ops := oneToOps arith length first
    let actual := oneToSubscript ops axis coords
    let one := SubscriptValue.native (int 1)
    match coords with
    | [] => actual = .ok one
    | i :: rest =>
      actual = (do
        let stride ← subscriptMultiply arith one (← length axis)
        let offset ← subscriptSubtract arith i (← first axis)
        let initial ← subscriptAdd arith one (← subscriptMultiply arith offset one)
        oneToTail ops stride initial rest)

def linkedOneToProp : Prop := LinkedOneTo false
def linkedOneToRprop : Prop := LinkedOneTo true

theorem linkedOneToProven : linkedOneToProp := by
  intro O Axis ops len first stop axis coords _
  cases coords with
  | nil => rfl
  | cons i rest =>
    have hget : tupleGet [axis] (int 1) = .ok axis := rfl
    simp only [oneToSubscript, sub2indOneTo, subscriptLoop, subscriptHead, subscriptTail,
      hget, oneToOps, pure_bind, bind_assoc]
    rfl

theorem linkedOneToRweaken : linkedOneToProp → linkedOneToRprop :=
  fun h O Axis ops len first stop axis coords _ =>
    h O Axis ops len first stop axis coords (fun impossible => Bool.noConfusion impossible)

theorem linkedOneToRproven : linkedOneToRprop := linkedOneToRweaken linkedOneToProven

private abbrev Machine := Sigma JInt
private abbrev Mixed (O : Type) := SubscriptValue (Sum Machine O)

private def fromMachine (x : Machine) : Mixed O :=
  match x with
  | ⟨.i64, v⟩ => .native v
  | x => .other (.inl x)

private def asMachine : Mixed O → Option Machine
  | .native v => some ⟨.i64, v⟩
  | .other (.inl v) => some v
  | .other (.inr _) => none

private def mixedOp (op : Int → Int → Int)
    (selected : Mixed O → Mixed O → Result (Mixed O))
    (a b : Mixed O) : Result (Mixed O) :=
  match asMachine a, asMachine b with
  | some ⟨t, a⟩, some ⟨u, b⟩ =>
    let k := t.promote u
    .ok (fromMachine ⟨k, JInt.wrap k (op (JInt.rem k a).val (JInt.rem k b).val)⟩)
  | _, _ => selected a b

private inductive OneToAxis (O : Type) where
  | machine (t : IntTy) (axis : JuliaLean.base.range.OneTo (JInt t))
  | custom (stop : O)

private structure Endpoints (O : Type) where
  value : O → Int
  zero : O → Result (Mixed O)
  integer : Mixed O → Result (Mixed O)
  unit : O → Result (Mixed O)

private def endpointFirst (e : Endpoints O) : OneToAxis O → Result (Mixed O)
  | .machine t r => .ok (fromMachine ⟨t, JuliaLean.base.range.first_OneTo r⟩)
  | .custom stop => e.unit stop

private def endpointLen (e : Endpoints O) (minus : Mixed O → Mixed O → Result (Mixed O)) :
    OneToAxis O → Result (Mixed O)
  | .machine t r =>
    let stop := JuliaLean.base.range.length_OneTo_bigints r
    if t.bits < 64 then .ok (.native (int stop.val))
    else .ok (fromMachine ⟨t, stop⟩)
  | .custom stop => do
    let zero ← e.zero stop
    e.integer (← minus (.other (.inr stop)) zero)

private def selectedArith (rt : ClosedSubscriptOps (Sum Machine O) (OneToAxis O)) :
    ClosedSubscriptOps (Sum Machine O) (OneToAxis O) :=
  { rt with subtract := mixedOp (· - ·) rt.subtract
            multiply := mixedOp (· * ·) rt.multiply
            add := mixedOp (· + ·) rt.add }

private def ClosedOneTo (reasonable : Bool) : Prop :=
  ∀ (O : Type) (rt : ClosedSubscriptOps (Sum Machine O) (OneToAxis O))
    (e : Endpoints O) (axis : OneToAxis O) (coords : List (Mixed O)),
    let stop := match axis with
      | .machine _ r => r.stop.val
      | .custom n => e.value n
    (reasonable = true → ReasonableAxes [(1, stop)]) →
    let arith := selectedArith rt
    let len := endpointLen e (subscriptSubtract arith)
    let first := endpointFirst e
    let ops := oneToOps arith len first
    let one := SubscriptValue.native (int 1)
    match coords with
    | [] => oneToSubscript ops axis coords = .ok one
    | i :: rest => oneToSubscript ops axis coords = (do
        let stride ← subscriptMultiply arith one (← len axis)
        let offset ← subscriptSubtract arith i (← first axis)
        let index ← subscriptAdd arith one (← subscriptMultiply arith offset one)
        oneToTail ops stride index rest)

def closedOneToProp : Prop := ClosedOneTo false
def closedOneToRprop : Prop := ClosedOneTo true

theorem closedOneToProven : closedOneToProp := by
  intro O rt e axis coords _ _
  have linked := linkedOneToProven _ _ (selectedArith rt)
    (endpointLen e (subscriptSubtract (selectedArith rt))) (endpointFirst e)
    (fun _ => 0) axis coords (fun impossible => Bool.noConfusion impossible)
  cases coords <;> exact linked

theorem closedOneToRweaken : closedOneToProp → closedOneToRprop :=
  by
    intro h O rt e axis coords _ _
    exact h O rt e axis coords (fun impossible => Bool.noConfusion impossible)

theorem closedOneToRproven : closedOneToRprop := closedOneToRweaken closedOneToProven

end Sub2ind

def entries : List Registry.Entry := [
  entry "2865-2874" "hvncat_calcindex(::Vector{Int}, ::Vector{Int}, ::NTuple{N,Int}, ::Int)"
    "The initial unit offset and each subsequent increment use native wrapping arithmetic. The first failing inner, outer or tuple index is propagated in source order."
    ``calcindexProp ``calcindexProven ``calcindexRprop ``calcindexRweaken ``calcindexRproven,
  entry "3190" "_sub2ind(inds::Tuple{OneTo}, I::Integer...)"
    "Starts at one, consumes the OneTo axis once, then applies the exhausted-axis recurrence to the remaining coordinates with the computed stride."
    ``sub2indProp ``sub2indProven ``sub2indRprop ``sub2indRweaken ``sub2indRproven,
  entry "3190-linked" "_sub2ind(inds::Tuple{OneTo}, I::Integer...)"
    "The singleton axis length is multiplied into the native initial stride before its first element is subtracted from the initial coordinate. Selected mixed arithmetic and its errors are retained before the remainder of the tuple uses the empty-axis recurrence."
    ``linkedOneToProp ``linkedOneToProven ``linkedOneToRprop ``linkedOneToRweaken ``linkedOneToRproven,
  entry "3190-endpoints" "_sub2ind(inds::Tuple{OneTo}, I::Integer...)"
    "Selects native length by endpoint width, obtains the first element in the endpoint type, and applies wrapping mixed-machine arithmetic. Other Integer and intermediate types retain their selected zero, subtraction, Integer conversion, oneunit, and arithmetic methods."
    ``closedOneToProp ``closedOneToProven ``closedOneToRprop ``closedOneToRweaken ``closedOneToRproven,
  entry "3222-3227" "_ind2sub_recurse(inds, ind)"
    "For native Int axes and offsets, the initial divide uses truncation, rejects an empty first axis, and a successful recursive result has one coordinate per input axis."
    ``ind2subProp ``ind2subProven ``ind2subRprop ``ind2subRweaken ``ind2subRproven,
  entry "3222-closed-tuple" "_ind2sub_recurse(inds, ind)"
    "The closed tuple recurrence selects Integer lengths and endpoints directly, and calls range length/first in source order. A zero native first axis rejects before lookup. Successful conversion returns one coordinate per axis."
    ``linkedSubscriptsProp ``linkedSubscriptsProven ``linkedSubscriptsRprop
    ``linkedSubscriptsRweaken ``linkedSubscriptsRproven]

end JuliaLean.Proofs.base.abstractarray.ExtendedIndex
