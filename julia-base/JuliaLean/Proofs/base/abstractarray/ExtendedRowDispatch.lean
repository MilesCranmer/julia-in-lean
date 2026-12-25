import JuliaLean.Proofs.base.abstractarray.ExtendedRank
import JuliaLean.base.promotion

namespace JuliaLean.Proofs.base.abstractarray.ExtendedRowDispatch

open JuliaLean JuliaLean.base.abstractarray JuliaLean.Reasonable
open JuliaLean.base.abstractarray.Models1Group3
  (MachineTuple NativeMatrix HvcatArrayRuntime TypedHvcatArrayRuntime homogeneousNumericHvcat
  typedNumericHvcat rowDimensions)
open JuliaLean.base.abstractarray.Models1Group4
  (typedHvncatNumbersValNative typedHvncatZeroNumbersDispatch typedHvncatOneDimNumbersLinked
  typedHvncatNumbersDimsUsingFill)
open ExtendedRank (Run CatRuntime linkedDims linkedShape)

private def lift (r : Result A) : Run H A :=
  match r with
  | .ok a => pure a
  | .error e => throw e

private inductive Layout where
  | axis (axis : I64)
  | dims (dimensions : List I64)
  | shape (levels : List (List I64))

private structure NumericOps (H Ty X Out Values Scalar V : Type) where
  mixed : CatRuntime H Ty Out X Scalar V
  allocate : Ty → Nat → List I64 → Run H Out
  length : Out → Run H I64
  size : Out → I64 → Run H I64
  sizes : Out → Run H (List I64)
  shapeText : Out → Run H String
  write : Out → I64 → X → Run H Unit
  write2 : Out → I64 → I64 → X → Run H Unit
  vector : Ty → List X → Run H Values
  reshape : Values → List I64 → Run H Out
  scalar : Ty → X → Run H Scalar
  fill0 : Scalar → Run H Out
  generated : Bool

private def count (xs : List X) : I64 := int (Int.ofNat xs.length)

private def numericVal (rt : NumericOps H Ty X Out B E V) (t : Ty) (n : I64)
    (xs : List X) : Run H Out :=
  if n == int 0 then typedHvncatZeroNumbersDispatch rt.scalar rt.fill0 t xs
  else if xs.isEmpty then
    typedHvncatEmptyVal (fun n : I64 => pure (decide (n.val < 0)))
      (fun n : I64 => pure (List.replicate n.val.toNat (int 0)))
      (fun t n shape => rt.allocate t n.val.toNat shape) t n
  else typedHvncatNumbersValNative rt.generated (fun xs => pure (count xs))
    rt.vector rt.reshape t n xs

private def oneDim (rt : NumericOps H Ty X Out B E V) (t : Ty) (d : I64) (rf : Bool)
    (xs : List X) : Run H Out :=
  typedHvncatOneDimNumbersLinked rt.generated (fun xs => pure (count xs))
    rt.vector rt.reshape t d rf xs

private def numericLayout (rt : NumericOps H Ty X Out B E V) (t : Ty) :
    Layout → Bool → List X → Run H Out
  | .axis d, _, xs => numericVal rt t d xs
  | .dims [], _, xs => numericVal rt t (int 0) xs
  | .dims [d], _, xs => oneDim rt t d false xs
  | .dims dims, rowFirst, xs =>
    typedHvncatNumbersDimsUsingFill rt.generated xs.length rt.allocate rt.length
      (fun xs => pure (count xs)) rt.size rt.sizes rt.shapeText
      (fun xs => pure (JuliaLean.base.array.intRange (int 1) (count xs)))
      (fun xs i => lift (tupleGet xs i)) rt.write rt.write2 t dims rowFirst xs
  | .shape [], _, xs => numericVal rt t (int 0) xs
  | .shape [[]], _, _ =>
    throw (.julia (.argumentError "each level of `shape` argument must have at least one value"))
  | .shape [(d :: _)], rf, xs => oneDim rt t d rf xs
  | .shape shape, rowFirst, xs => linkedShape rt.mixed t shape rowFirst xs

private structure RowOps (H Ty X Out Ref B E V : Type) where
  numeric : NumericOps H Ty X Out B E V
  homogeneous : HvcatArrayRuntime (Run H) Ty Ref X
  heterogeneous : TypedHvcatArrayRuntime (Run H) Ty Ref X
  matrixResult : NativeMatrix Ty Ref → Out
  reserve : I64 → Run H Unit
  empty : Ty → Run H Out
  anyType : Ty
  typeOf : X → Ty
  sameType : Ty → Ty → Bool
  isNumber : X → Bool
  isArray : X → Bool
  declaredElementType : X → Ty
  elementType : X → Run H Ty
  merge : Ty → Ty → Run H Ty

private def operandType (rt : RowOps H Ty X Out Ref B E V) (x : X) : Run H Ty :=
  if rt.isArray x then rt.elementType x else pure (rt.typeOf x)

private def promote (rt : RowOps H Ty X Out Ref B E V) (numeric : Bool)
    (x : X) (xs : List X) : Run H Ty := do
  let getType := fun x => if numeric then pure (rt.typeOf x) else operandType rt x
  xs.foldlM (fun t x => do rt.merge t (← getType x)) (← getType x)

private def hvncatNumeric (rt : RowOps H Ty X Out Ref B E V) (layout : Layout)
    (rf : Bool) (xs : List X) : Run H Out :=
  match xs with
  | [] => numericLayout rt.numeric rt.anyType layout rf []
  | x :: rest => hvncatNumbers (fun _ => promote rt true x rest)
      (numericLayout rt.numeric) layout rf xs

private def typedRows (rt : RowOps H Ty X Out Ref B E V) (t : Ty)
    (widths : MachineTuple I64) (xs : MachineTuple X) : Run H Out := do
  if xs.values.isEmpty then rt.empty t
  else if xs.values.all rt.isNumber then
    return rt.matrixResult (← typedNumericHvcat rt.heterogeneous rt.numeric.generated t widths xs)
  else
    match ← lift (rowDimensions widths) with
    | .inl (r, c) => linkedDims rt.numeric.mixed t [r, c] true xs.values
    | .inr (rows, total) => linkedShape rt.numeric.mixed t [rows, total] true xs.values

private def untypedRows (rt : RowOps H Ty X Out Ref B E V)
    (widths : MachineTuple I64) (xs : MachineTuple X) : Run H Out := do
  match xs.values with
  | [] => rt.empty rt.anyType
  | x :: rest =>
    let same := rest.all fun y => rt.sameType (rt.typeOf x) (rt.typeOf y)
    if xs.values.all rt.isNumber && same then
      return rt.matrixResult (← homogeneousNumericHvcat rt.homogeneous (rt.typeOf x) widths xs)
    if xs.values.all rt.isArray &&
        rest.all (fun y => rt.sameType (rt.declaredElementType x) (rt.declaredElementType y)) then
      return ← typedRows rt (rt.declaredElementType x) widths xs
    if same then return ← typedRows rt (← operandType rt x) widths xs
    let t ← promote rt (xs.values.all rt.isNumber) x rest
    typedRows rt t widths xs

private def machineTuple (values : List X) : Run H (MachineTuple X) :=
  let n := count values
  if h : n.val = Int.ofNat values.length then pure ⟨values, n, h⟩
  else throw (.julia (.overflowError "tuple field count does not fit Int"))

private def rowWidths (reserve : I64 → Run H Unit) (rows : List (List X)) : Run H (MachineTuple I64) := do
  if 32 ≤ rows.length then reserve (count rows)
  machineTuple (rows.map count)

private def selectRows (rt : RowOps H Ty X Out Ref B E V) :
    Option Ty → MachineTuple I64 → MachineTuple X → Run H Out
  | none => untypedRows rt
  | some t => typedRows rt t

private def runRows (rt : RowOps H Ty X Out Ref B E V) (t : Option Ty)
    (rows : List (List X)) : Run H Out :=
  hvcatRows (rowWidths rt.reserve) (fun rs => machineTuple rs.flatten) (selectRows rt t) rows

private theorem runBind {H A B : Type} (act : Run H A) (next : A → Run H B) (s : H) :
    ((act >>= next).run s) = match act.run s with
      | (.error e, after) => (.error e, after)
      | (.ok a, after) => (next a).run after := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases act s with
  | mk r after => cases r <;> rfl

private def RowStages {H W D A : Type} (widths : Run H W) (args : Run H D)
    (next : W → D → Run H A) (s : H) (actual : Except ArrayError A × H) : Prop :=
  (∀ e after, widths.run s = (.error e, after) → actual = (.error e, after)) ∧
  ∀ w after, widths.run s = (.ok w, after) →
    (∀ e final, args.run after = (.error e, final) → actual = (.error e, final)) ∧
    (∀ a final, args.run after = (.ok a, final) → actual = (next w a).run final)

private theorem runRowStages {H W D A : Type} (widths : Run H W) (args : Run H D)
    (next : W → D → Run H A) (s : H) :
    RowStages widths args next s ((widths >>= fun w => args >>= next w).run s) := by
  refine ⟨?_, ?_⟩
  · intro e after hw
    simp only [runBind, hw]
  · intro w after hw
    constructor
    · intro e final ha
      simp only [runBind, hw, ha]
    · intro a final ha
      simp only [runBind, hw, ha]

private def Rows (target : {Ty : Type} → Ty → Option Ty) (reasonable : Bool) : Prop :=
  ∀ (H Ty X Out Ref B E V : Type) (rt : RowOps H Ty X Out Ref B E V) (t : Ty)
    (rows : List (List X)) (s : H),
    (reasonable = true → ∀ row ∈ rows, ReasonableArray [(1, row.length)] row.length) →
    RowStages (rowWidths rt.reserve rows) (machineTuple rows.flatten) (selectRows rt (target t)) s
      ((runRows rt (target t) rows).run s)

def hvcatProp : Prop := Rows (fun _ => none) false
def hvcatRprop : Prop := Rows (fun _ => none) true
def typedHvcatProp : Prop := Rows some false
def typedHvcatRprop : Prop := Rows some true

private theorem rowsProven (target : {Ty : Type} → Ty → Option Ty) : Rows target false := by
  intro H Ty X Out Ref B E V rt t rows s _
  exact runRowStages (rowWidths rt.reserve rows) (machineTuple rows.flatten)
    (selectRows rt (target t)) s

theorem hvcatProven : hvcatProp := rowsProven (fun _ => none)
theorem typedHvcatProven : typedHvcatProp := rowsProven some

private theorem weakenRows (target : {Ty : Type} → Ty → Option Ty) :
    Rows target false → Rows target true :=
  fun h H Ty X Out Ref B E V rt t rows s _ =>
    h H Ty X Out Ref B E V rt t rows s (fun impossible => Bool.noConfusion impossible)

theorem hvcatRweaken : hvcatProp → hvcatRprop := weakenRows (fun _ => none)
theorem typedHvcatRweaken : typedHvcatProp → typedHvcatRprop := weakenRows some
theorem hvcatRproven : hvcatRprop := hvcatRweaken hvcatProven
theorem typedHvcatRproven : typedHvcatRprop := typedHvcatRweaken typedHvcatProven

private def Numeric (reasonable : Bool) : Prop :=
  ∀ (H Ty X Out Ref B E V : Type) (rt : RowOps H Ty X Out Ref B E V)
    (layout : Layout) (rf : Bool) (xs : List X) (s : H),
    (reasonable = true → ReasonableArray [(1, xs.length)] xs.length) →
    let actual := (hvncatNumeric rt layout rf xs).run s
    match xs with
    | [] => actual = (numericLayout rt.numeric rt.anyType layout rf []).run s
    | x :: rest => match (promote rt true x rest).run s with
      | (.error e, after) => actual = (.error e, after)
      | (.ok t, after) => actual = (numericLayout rt.numeric t layout rf xs).run after

def numericProp : Prop := Numeric false
def numericRprop : Prop := Numeric true

theorem numericProven : numericProp := by
  intro H Ty X Out Ref B E V rt layout rf xs s _
  cases xs with
  | nil => rfl
  | cons x rest =>
    simp only [hvncatNumeric, hvncatNumbers, runBind]
    cases (promote rt true x rest).run s with
    | mk result after => cases result <;> rfl

theorem numericRweaken : numericProp → numericRprop :=
  fun h H Ty X Out Ref B E V rt layout rf xs s _ =>
    h H Ty X Out Ref B E V rt layout rf xs s (fun impossible => Bool.noConfusion impossible)

theorem numericRproven : numericRprop := numericRweaken numericProven

def entries : List Registry.Entry := [
  { id := "abstractarray-extended-2194-linked", juliaFile := "base/abstractarray.jl"
    juliaFns := ["hvcat_rows(rows::Tuple...)"]
    source := "base/abstractarray.jl:2194,2244-2292; base/tuple.jl:358-402"
    statement := "Collects row lengths before flattening or concatenating, including the large-tuple staging allocation. The flattened operands select empty, homogeneous numeric, promoted numeric, or mixed concatenation."
    status := .proven, prop := ``hvcatProp, thm := some ``hvcatProven
    rstatus := .proven, rprop := some ``hvcatRprop, rweaken := some ``hvcatRweaken
    rthm := some ``hvcatRproven },
  { id := "abstractarray-extended-2195-linked", juliaFile := "base/abstractarray.jl"
    juliaFns := ["typed_hvcat_rows(T::Type, rows::Tuple...)"]
    source := "base/abstractarray.jl:2195,2247-2292; base/tuple.jl:358-402"
    statement := "Preserves the explicit type and stages row widths before flattening. The resulting operands enter the typed empty, typed numeric, or rank-padded shape implementation."
    status := .proven, prop := ``typedHvcatProp, thm := some ``typedHvcatProven
    rstatus := .proven, rprop := some ``typedHvcatRprop, rweaken := some ``typedHvcatRweaken
    rthm := some ``typedHvcatRproven },
  { id := "abstractarray-extended-2387-linked", juliaFile := "base/abstractarray.jl"
    juliaFns := ["_hvncat(dimsshape::Union{Tuple, Int}, row_first::Bool, xs::Number...)"]
    source := "base/abstractarray.jl:2384-2387,2397-2421,2490-2525,2732-2742; base/promotion.jl:402-405"
    statement := "Promotes numeric argument types in order and leaves an empty call to the separate overload. Successful promotion passes the original values to the native dimension, balanced, or unbalanced shape branch."
    status := .proven, prop := ``numericProp, thm := some ``numericProven
    rstatus := .proven, rprop := some ``numericRprop, rweaken := some ``numericRweaken
    rthm := some ``numericRproven }]

end JuliaLean.Proofs.base.abstractarray.ExtendedRowDispatch
