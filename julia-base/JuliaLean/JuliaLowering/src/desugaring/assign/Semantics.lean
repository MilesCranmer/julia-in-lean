import JuliaLean.JuliaLowering.src.desugaring.assign

/-!
What the trees of `desugaring/assign.lean` do: one evaluator for the source forms and for the forms
that the pass keeps. So a program can be run before and after the pass.

The source forms have the meaning that the manual gives them, not the one of the pass:

* `(l1, ..., ln) = rhs` takes all values from `rhs`, then assigns them from left to right.
* The value of an assignment is the value of its right side.
* The operands of a call, a tuple or `a[i...]` are evaluated once, from left to right.
* `f.(x, y)` makes a new array for each call: nothing is fused.
* `a < b < c` evaluates `b` once, and `c` only if `a < b`. The operand of a dotted comparison is
  always evaluated.
* `for x in X, y in Y` nests the loops. Each round of the innermost one has new variables.
* `end` in the `p`-th of `n` indices is `lastindex(a, p)`, and `lastindex(a)` if `n = 1`.
* A comprehension has a hard scope, and a repeated loop variable has its last value.

The forms that the pass keeps have the meaning that the later passes give them, in particular a call
reads its arguments from left to right (`compile_args` in `linear_ir.jl`).

`O.stuck` is something that this model does not know. It is never a claim about Julia. All Julia
exceptions are one `O.thr`, and it ends the program, because the programs have no `try`.
-/

namespace JuliaLean.JuliaLowering.desugar

/-- Run-time values. Mutable objects are numbers in the heap. -/
inductive V where
  | int (n : Int) | bool (b : Bool) | nothing | sym (x : Nm) | fn (f : F)
  | tup (vs : List V)
  | nt (names : List Nm) (vs : List V)
  /-- `NamedTuple{names}` -/
  | ntTy (names : List Nm)
  | obj (h : Nat)
  /-- A view of the elements `is` (from 0) of a vector. -/
  | view (h : Nat) (is : List Nat)
  | rng (a b : Int)
  /-- A function with one parameter, and the variables around it. -/
  | clo (param : Nm) (body : Ex) (vars : List (Nm × Nat))
  /-- `Broadcasted`, `Generator`, `Filter`, `Flatten` and `product` -/
  | bc (f : V) (args : List V)
  | gen (f : V) (it : V) | filt (p : V) (it : V) | flat (it : V) | prod (its : List V)
  /-- `IteratorSize(x)`: is it `SizeUnknown()`? -/
  | size (unknown : Bool)
  | linear (h : Nat)
  deriving Repr, Inhabited

/-- The element type of an array: `Any`, `Int`, or the type that its first elements gave it. -/
inductive El where
  | any | int | auto
  deriving DecidableEq, Repr, Inhabited

/-- Mutable objects. -/
inductive Obj where
  | arr (dims : List Nat) (data : List V) (el : El)
  | box (v : V)
  /-- An iterator without a length, which each step makes shorter. -/
  | itr (vs : List V)
  deriving Repr, Inhabited

/-- A variable: its value, and whether it is declared as `Int`. -/
structure Cell where
  val : Option V := none
  ofInt : Bool := false
  deriving Repr, Inhabited

/-- The state of a program. The log has the newest entry first. -/
structure W where
  log : List Int := []
  cells : List Cell := []
  ssa : List (Nat × V) := []
  heap : List Obj := []
  deriving Repr, Inhabited

/-- What a place in the program sees: the variables, and the array, the position and the number of
indices for `begin` and `end`. `used` is `needs_value` of `linear_ir.jl`: does something use the
value of this tree? If not, a `:removable` tree does not run. -/
structure Env where
  vars : List (Nm × Nat) := []
  index : Option (V × Nat × Nat) := none
  used : Bool := true
  deriving Repr, Inhabited

/-- How an evaluation ends. -/
inductive O (α : Type) where
  | val (v : α) | brk (l : Lab) | thr | stuck | fuel
  deriving Repr, Inhabited

/-- Programs that change the state. -/
def Run (α : Type) := W → O α × W

instance : Monad Run where
  pure a := fun w => (.val a, w)
  bind x f := fun w => match x w with
    | (.val a, w) => f a w
    | (.brk l, w) => (.brk l, w)
    | (.thr, w) => (.thr, w)
    | (.stuck, w) => (.stuck, w)
    | (.fuel, w) => (.fuel, w)

def thr : Run α := fun w => (.thr, w)
def stuck : Run α := fun w => (.stuck, w)
def getW : Run W := fun w => (.val w, w)
def modW (f : W → W) : Run Unit := fun w => (.val (), f w)

abbrev Eval := Env → Ex → Run V
abbrev Apply := V → List V → Run V

/-! ### Values -/

def alloc (o : Obj) : Run V := fun w => (.val (.obj w.heap.length), { w with heap := w.heap ++ [o] })
def objAt (h : Nat) : Run Obj := do
  match (← getW).heap[h]? with
  | some o => return o
  | none => stuck
def setObj (h : Nat) (o : Obj) : Run Unit := modW fun w => { w with heap := w.heap.set h o }
def newArr (el : El) (vs : List V) : Run V := alloc (.arr [vs.length] vs el)

/-- A `Bool` is a number too. -/
def V.num? : V → Option Int
  | .int n => some n
  | .bool b => some (if b then 1 else 0)
  | _ => none

/-- `convert(Int, v)` -/
def toInt (v : V) : Run V := match v.num? with
  | some n => return .int n
  | none => thr

/-- `convert(eltype(a), x)` for an array `a` with the elements `old` -/
def convertTo (el : El) (old : List V) (x : V) : Run V := match el with
  | .any => return x
  | .int => toInt x
  | .auto =>
    let isInt : V → Bool := fun | .int _ => true | _ => false
    let isBool : V → Bool := fun | .bool _ => true | _ => false
    if (x :: old).all isInt || (x :: old).all isBool then return x else stuck

/-- An element of a new array. The type `auto` takes everything. -/
def elem (el : El) (x : V) : Run V := if el = .int then toInt x else pure x

def newCell (ofInt : Bool := false) (v : Option V := none) : Run Nat := fun w =>
  (.val w.cells.length, { w with cells := w.cells ++ [{ val := v, ofInt }] })

/-- New variables for `names`. -/
def bindNew (env : Env) : List Nm → Run Env
  | [] => return env
  | x :: xs => do
    let c ← newCell
    bindNew { env with vars := (x, c) :: env.vars } xs

def setVar (env : Env) (x : Nm) (v : V) : Run Unit := do
  match env.vars.lookup x with
  | none => stuck
  | some c =>
    let some cell := (← getW).cells[c]? | stuck
    let v ← if cell.ofInt then toInt v else pure v
    modW fun w => { w with cells := w.cells.set c { cell with val := some v } }

def getVar (env : Env) (x : Nm) : Run V := do
  match env.vars.lookup x with
  | none => stuck
  | some c => match (← getW).cells[c]? with
    | some { val := some v, .. } => return v
    | some _ => thr
    | none => stuck

/-! ### Iteration -/

/-- `iterate(v)` and `iterate(v, state)`: the value and the next state. -/
def iterStep (v : V) (state : Option V) : Run (Option (V × V)) := do
  let i := match state with | some (.int i) => i.toNat | _ => 1
  match v with
  | .tup vs => return vs[i - 1]?.map (·, .int (i + 1 : Nat))
  | .nt _ vs => return vs[i - 1]?.map (·, .int (i + 1 : Nat))
  | .obj h => match ← objAt h with
    | .arr _ data _ => return data[i - 1]?.map (·, .int (i + 1 : Nat))
    | .itr [] => return none
    | .itr (x :: xs) => do setObj h (.itr xs); return some (x, .nothing)
    | .box _ => thr
  | .int _ | .bool _ => return if state.isNone then some (v, .nothing) else none
  | .rng a b =>
    let x := a + (i : Int) - 1
    return if x ≤ b then some (.int x, .int (i + 1 : Nat)) else none
  | .nothing | .sym _ | .fn _ => thr
  | _ => stuck

/-- All values of an iterator. -/
def toListN : Nat → V → Option V → Run (List V)
  | 0, _, _ => fun w => (.fuel, w)
  | n + 1, v, state => do
    match ← iterStep v state with
    | none => return []
    | some (x, s) => return x :: (← toListN n v (some s))
def toList (v : V) : Run (List V) := toListN 60 v none

/-- The dimensions of an iterator, or `none` if its size is unknown. -/
def shapeOf : V → Run (Option (List Nat))
  | .tup vs | .nt _ vs => return some [vs.length]
  | .obj h => do match ← objAt h with
    | .arr dims _ _ => return some dims
    | .itr _ => return none
    | .box _ => thr
  | .view _ is => return some [is.length]
  | .int _ | .bool _ => return some []
  | .rng a b => return some [(b + 1 - a).toNat]
  | .gen _ it => shapeOf it
  | .filt _ _ | .flat _ => return none
  | .prod its => go its
  | _ => stuck
where
  go : List V → Run (Option (List Nat))
    | [] => return some []
    | v :: vs => do
      let a ← shapeOf v
      let b ← go vs
      return match a, b with
        | some a, some b => some (a ++ b)
        | _, _ => none

/-- `for x in it; f(x); end`, with a list that each round can extend. The first argument is fuel. -/
def forEach (ap : Apply) : Nat → V → (V → List V → Run (List V)) → List V → Run (List V)
  | 0, _, _, _ => fun w => (.fuel, w)
  | n + 1, v, k, acc => match v with
    | .gen f it => forEach ap n it (fun x acc => do k (← ap f [x]) acc) acc
    | .filt p it => forEach ap n it (fun x acc => do
        match ← ap p [x] with
        | .bool true => k x acc
        | .bool false => return acc
        | _ => thr) acc
    | .flat it => forEach ap n it (fun x acc => forEach ap n x k acc) acc
    | .prod its => do
      -- The first iterator changes fastest.
      let tuples ← its.foldrM (fun it (acc : List (List V)) => do
        let xs ← toList it
        return acc.flatMap fun ys => xs.map (· :: ys)) [[]]
      tuples.foldlM (fun acc xs => k (.tup xs) acc) acc
    | v => do (← toList v).foldlM (fun acc x => k x acc) acc

/-! ### Broadcasting -/

/-- The common shape of two arguments. -/
def joinShape : List Nat → List Nat → Option (List Nat)
  | [], bs => some bs
  | as, [] => some as
  | a :: as, b :: bs =>
    (if a = b || b = 1 then some a else if a = 1 then some b else none).bind fun d =>
      (joinShape as bs).map (d :: ·)

/-- What `materialize` makes: a number, a tuple or an array. -/
inductive Style where
  | scalar | tuple | array
  deriving DecidableEq

def Style.join : Style → Style → Style
  | .array, _ | _, .array => .array
  | .tuple, _ | _, .tuple => .tuple
  | _, _ => .scalar

def bcShape : Nat → V → Run (List Nat × Style)
  | 0, _ => fun w => (.fuel, w)
  | n + 1, v => match v with
    | .int _ | .bool _ | .nothing | .fn _ | .sym _ => return ([], .scalar)
    | .tup vs => return ([vs.length], .tuple)
    | .rng a b => return ([(b + 1 - a).toNat], .array)
    | .view _ is => return ([is.length], .array)
    | .obj h => do match ← objAt h with
      | .arr dims _ _ => return (dims, .array)
      | _ => stuck
    | .bc _ args => do
      let ss ← args.mapM (bcShape n)
      let some dims := ss.foldl (fun a s => a.bind (joinShape · s.1)) (some []) | thr
      return (dims, ss.foldl (fun a s => a.join s.2) .scalar)
    | _ => stuck

/-- All positions of an array, the first index fastest. -/
def positions : List Nat → List (List Nat)
  | [] => [[]]
  | d :: ds => (positions ds).flatMap fun p => (List.range d).map (· :: p)

/-- The number of an element, where a dimension of length 1 is used again. -/
def linearOf : List Nat → List Nat → Nat
  | d :: ds, i :: is => (if d = 1 then 0 else i) + d * linearOf ds is
  | _, _ => 0

def bcElem (ap : Apply) : Nat → V → List Nat → Run V
  | 0, _, _ => fun w => (.fuel, w)
  | n + 1, v, p => match v with
    | .int _ | .bool _ | .nothing | .fn _ | .sym _ => return v
    | .tup vs => match vs[linearOf [vs.length] p]? with | some v => return v | none => thr
    | .rng a b => return .int (a + linearOf [(b + 1 - a).toNat] p)
    | .view h is => do match ← objAt h with
      | .arr _ data _ => match is[linearOf [is.length] p]?.bind (data[·]?) with
        | some v => return v
        | none => thr
      | _ => stuck
    | .obj h => do match ← objAt h with
      | .arr dims data _ => match data[linearOf dims p]? with | some v => return v | none => thr
      | _ => stuck
    | .bc f args => do ap f (← args.mapM (bcElem ap n · p))
    | _ => stuck

def materialize (ap : Apply) (v : V) : Run V := do
  let (dims, style) ← bcShape 20 v
  let vs ← (positions dims).mapM (bcElem ap 20 v)
  match style, vs with
  | .scalar, [v] => return v
  | .tuple, vs => return .tup vs
  | .array, vs => alloc (.arr dims vs .auto)
  | _, _ => stuck

/-- `materialize!(dest, bc)` -/
def materializeInto (ap : Apply) (dest v : V) : Run V := do
  let store (dims : List Nat) (put : List V → Run Unit) : Run V := do
    let (d, _) ← bcShape 20 v
    if joinShape dims d != some dims then thr else
    let vs ← (positions dims).mapM (bcElem ap 20 v)
    put vs
    return dest
  match dest with
  | .obj h => match ← objAt h with
    | .arr dims data el => store dims fun vs => do
      setObj h (.arr dims (← vs.mapM (convertTo el data)) el)
    | _ => stuck
  | .view h is => match ← objAt h with
    | .arr _ data el => store [is.length] fun vs => do
      let vs ← vs.mapM (convertTo el data)
      match ← objAt h with
      | .arr dims data o => setObj h (.arr dims ((is.zip vs).foldl (fun d (i, v) => d.set i v) data) o)
      | _ => stuck
    | _ => stuck
  | .int _ | .bool _ | .tup _ | .nothing => thr
  | _ => stuck

/-! ### Functions -/

/-- The element of an array for indices that are numbers. -/
def elemNumber (dims : List Nat) (is : List Int) : Option Nat :=
  match is with
  | [i] => let n : Nat := dims.foldl (· * ·) 1; if 1 ≤ i ∧ i ≤ n then some (i.toNat - 1) else none
  | _ => go dims is 1
where
  go : List Nat → List Int → Nat → Option Nat
    | [], [], _ => some 0
    | d :: ds, [], s => if d = 1 then go ds [] s else none
    | [], i :: is, s => if i = 1 then go [] is s else none
    | d :: ds, i :: is, s =>
      if 1 ≤ i ∧ i ≤ d then (go ds is (s * d)).map fun (r : Nat) => r + (i.toNat - 1) * s else none

def ints (vs : List V) : Option (List Int) := vs.mapM fun | .int n => some n | _ => none

/-- The numbers in a range or an array of indices. -/
def indexList (v : V) : Run (Option (List Int)) := do
  match v with
  | .rng _ _ => return ints (← toList v)
  | .obj h => match ← objAt h with
    | .arr [_] data _ => return ints data
    | _ => return none
  | _ => return none

def getindex (v : V) (is : List V) (view : Bool := false) : Run V := do
  match v with
  -- `T[x, y]`
  | .fn .tyInt => do alloc (.arr [is.length] (← is.mapM toInt) .int)
  | .fn .tyAny => newArr .any is
  | .obj h => match ← objAt h with
    | .arr dims data el => match ints is with
      | some is => match (elemNumber dims is).bind (data[·]?) with
        | some v => return v
        | none => thr
      | none => match is with
        | [i] => match ← indexList i, dims with
          | some js, [_] =>
            match js.mapM (elemNumber dims [·]) with
            | some js => if view then return .view h js else newArr el (js.filterMap (data[·]?))
            | none => thr
          | _, _ => stuck
        | _ => stuck
    | _ => stuck
  | .tup vs => match is with
    | [.int i] => match elemNumber [vs.length] [i] with
      | some i => match vs[i]? with | some v => return v | none => thr
      | none => thr
    | [i] => match ← indexList i with
      | some js => if view then stuck else match js.mapM (elemNumber [vs.length] [·]) with
        | some js => return .tup (js.filterMap (vs[·]?))
        | none => thr
      | none => stuck
    | _ => stuck
  | .nothing | .fn _ | .sym _ => thr
  | _ => stuck

def setindex (v x : V) (is : List V) : Run V := do
  match v with
  | .obj h => match ← objAt h with
    | .arr dims data el => match ints is with
      | some is => match elemNumber dims is with
        | some i => do
          setObj h (.arr dims (data.set i (← convertTo el data x)) el)
          return v
        | none => thr
      | none => stuck
    | _ => stuck
  | .tup _ | .int _ | .bool _ | .nothing => thr
  | _ => stuck

def lengthOf (v : V) : Run V := do
  match ← shapeOf v with
  | some dims => return .int (dims.foldl (· * ·) 1 : Nat)
  | none => thr

/-- `lastindex(v)` and `lastindex(v, d)` -/
def lastindex (v : V) (d : Option Nat) : Run V := do
  match d, v with
  | none, _ => lengthOf v
  | some d, .obj h => match ← objAt h with
    | .arr dims _ _ => return .int ((dims[d - 1]?).getD 1 : Nat)
    | _ => stuck
  | _, _ => stuck

/-- `firstindex(v, d)` -/
def firstindex2 (v : V) : Run V := match v with
  | .tup _ => stuck
  | _ => return .int 1

/-- `rest(v)`, `rest(v, state)`: what is left, from element `i` (from 1). -/
def restOf (v : V) (i : Nat) : Run V := do
  match v with
  | .tup vs => return .tup (vs.drop (i - 1))
  | .obj h => match ← objAt h with
    | .arr [_] data el => newArr el (data.drop (i - 1))
    | _ => stuck
  | .nothing | .fn _ | .sym _ => thr
  | _ => stuck

/-- `split_rest(v, n, state)` -/
def splitRest (v : V) (n i : Nat) : Run V := do
  let split (vs : List V) (mk : List V → Run V) : Run V := do
    let vs := vs.drop (i - 1)
    if vs.length < n then thr else
    return .tup [← mk (vs.take (vs.length - n)), ← mk (vs.drop (vs.length - n))]
  match v with
  | .tup vs => split vs fun vs => return .tup vs
  | .obj h => match ← objAt h with
    | .arr [_] data el => split data (newArr el)
    | _ => stuck
  | .nothing | .fn _ | .sym _ => thr
  | _ => stuck

def getproperty (v : V) (x : Nm) : Run V := do
  match v with
  | .obj h => match ← objAt h with
    | .box v => if x = .user 0 then return v else thr
    | _ => stuck
  | .nt names vs => match (names.zip vs).lookup x with
    | some v => return v
    | none => thr
  | .int _ | .bool _ | .nothing | .tup _ => thr
  | _ => stuck

def setproperty (v : V) (x : Nm) (y : V) : Run V := do
  match v with
  | .obj h => match ← objAt h with
    | .box _ => if x = .user 0 then do setObj h (.box y); return y else thr
    | _ => stuck
  | .int _ | .bool _ | .nothing | .tup _ | .nt _ _ => thr
  | _ => stuck

/-- The number that a value is logged as. -/
def V.code : V → Int
  | .int n => n
  | .bool b => if b then 1 else 0
  | .nothing => -1
  | _ => -4

/-- An `Int` has 64 bits. -/
def wrap (n : Int) : V := .int (n.bmod 18446744073709551616)

/-- An arithmetic function or a comparison. -/
def arith (f : Int → Int → V) (a b : V) : Run V :=
  match a.num?, b.num? with
  | some a, some b => return f a b
  | _, _ => match a, b with
    | .obj _, _ | _, .obj _ | .tup _, .tup _ | .rng _ _, _ | _, .rng _ _ | .view _ _, _ | _, .view _ _ => stuck
    | _, _ => thr

def stateOf : List V → Nat
  | .int i :: _ => i.toNat
  | _ => 1

/-- Call a function that calls no other function. -/
def callF (f : F) (args : List V) : Run V :=
  match f, args with
  | .lg, [x] => do modW fun w => { w with log := x.code :: w.log }; return x
  | .arr, vs => newArr .any vs
  | .vect, vs => newArr .auto vs
  | .mat, [a, b, c, d] => alloc (.arr [2, 2] [a, b, c, d] .any)
  | .box, [x] => alloc (.box x)
  | .itr, vs => alloc (.itr vs)
  | .kf, vs => return .tup [.tup vs, .nt [] []]
  | .kwcall, .nt names vs :: .fn .kf :: args => return .tup [.tup args, .nt names vs]
  | .kwcall, .nt _ _ :: _ => thr
  | .add, [x] => return x
  | .add, a :: b :: cs => do cs.foldlM (arith fun a b => wrap (a + b)) (← arith (fun a b => wrap (a + b)) a b)
  | .mul, [a, b] => arith (fun a b => wrap (a * b)) a b
  | .lt, [a, b] => arith (fun a b => .bool (a < b)) a b
  | .eq, [a, b] => match a.num?, b.num? with
    | some a, some b => return .bool (a = b)
    | _, _ => stuck
  | .band, [.bool a, .bool b] => return .bool (a && b)
  | .andand, [.bool a, b] => return if a then b else .bool false
  | .oror, [.bool a, b] => return if a then .bool true else b
  | .andand, [_, _] | .oror, [_, _] => thr
  | .colon, [.int a, .int b] => return .rng a b
  | .tuple, vs => return .tup vs
  | .identity, [x] => return x
  | .getfield, [.tup vs, .int i] => match vs[i.toNat - 1]? with | some v => return v | none => thr
  | .getindex, v :: is => getindex v is
  | .dotview, v :: is => getindex v is (view := true)
  | .setindex, v :: x :: is => setindex v x is
  | .firstindex, [_] => return .int 1
  | .firstindex, [v, _] => firstindex2 v
  | .lastindex, [v] => lastindex v none
  | .lastindex, [v, .int d] => lastindex v (some d.toNat)
  | .length, [v] => lengthOf v
  | .indexedIterate, v :: .int _ :: state => do
    match ← iterStep v state.head? with
    | some (x, s) => return .tup [x, s]
    | none => thr
  | .rest, v :: state => restOf v (stateOf state)
  | .splitRest, v :: .int n :: state => splitRest v n.toNat (stateOf state)
  | .iterate, v :: state => do
    match ← iterStep v state.head? with
    | some (x, s) => return .tup [x, s]
    | none => return .nothing
  | .getproperty, [v, .sym x] | .dotgetproperty, [v, .sym x] => getproperty v x
  | .setproperty, [v, .sym x, y] => setproperty v x y
  | .broadcasted, f :: args => return .bc f args
  | .notInt, [.bool b] => return .bool !b
  | .egal, [a, .nothing] => return .bool (match a with | .nothing => true | _ => false)
  | .typeassert, [v, .fn .tyAny] => return v
  | .typeassert, [v, .fn .tyInt] => match v with | .int _ => return v | _ => thr
  | .generator, [f, it] => return .gen f it
  | .filter, [f, it] => return .filt f it
  | .flatten, [it] => return .flat it
  | .product, its => return .prod its
  | .iteratorSize, [it] => return .size (← shapeOf it).isNone
  | .isa, [.size b, .fn .sizeUnknown] => return .bool b
  | .arrayFor, [t, it, _] => do
    let el : El := match t with | .fn .tyInt => .int | _ => .any
    match ← shapeOf it with
    | some dims => alloc (.arr dims (List.replicate (dims.foldl (· * ·) 1) .nothing) el)
    | none => alloc (.arr [0] [] el)
  | .linearIndices, [.obj h] => return .linear h
  | .first, [.linear _] => return .int 1
  | .addInt, [.int a, .int b] => return .int (a + b)
  | .push, [.obj h, x] => do match ← objAt h with
    | .arr [n] data el => do
      setObj h (.arr [n + 1] (data ++ [← convertTo el data x]) el)
      return .obj h
    | _ => stuck
  | .isempty, [.nt names _] => return .bool names.isEmpty
  | .namedTuple, [] => return .nt [] []
  | .applyType, [.fn .namedTuple, .tup names] =>
    match names.mapM fun | .sym x => some x | _ => none with
    | some xs => return .ntTy xs
    | none => thr
  | .merge, [.nt xs vs, .nt ys us] =>
    -- `merge` keeps the place of a repeated name and takes the new value.
    let old := (xs.zip vs).map fun (x, v) => (x, ((ys.zip us).lookup x).getD v)
    let new := (ys.zip us).filter fun (y, _) => !xs.contains y
    return .nt ((old ++ new).map (·.1)) ((old ++ new).map (·.2))
  | _, _ => stuck

/-- Call a value. `ev` evaluates the body of a closure. -/
def apply (ev : Eval) : Nat → Apply
  | 0, _, _ => fun w => (.fuel, w)
  | n + 1, f, args => match f, args with
    | .fn .applyIterate, .fn .iterate :: g :: its => do
      let vs ← its.mapM fun v => match v with
        | .gen _ _ | .filt _ _ | .flat _ | .prod _ => forEach (apply ev n) 20 v (fun x acc => return acc ++ [x]) []
        | v => toList v
      apply ev n g vs.flatten
    | .fn .materialize, [v] => materialize (apply ev n) v
    | .fn .materializeB, [d, v] => materializeInto (apply ev n) d v
    | .fn .collect, it :: rest => do
      let (el, it) : El × V := match it, rest with
        | .fn .tyInt, [it] => (.int, it)
        | .fn .tyAny, [it] => (.any, it)
        | it, _ => (.auto, it)
      let vs ← forEach (apply ev n) 20 it (fun x acc => return acc ++ [← elem el x]) []
      alloc (.arr ((← shapeOf it).getD [vs.length]) vs el)
    | .fn f, args => callF f args
    | .ntTy names, [.tup vs] => if names.length = vs.length then return .nt names vs else thr
    | .clo x body vars, [v] => fun w => match (do
        let env ← bindNew { vars } [x]
        setVar env x v
        ev env (nd .scopeBlock [lf .hardScope, body]) : Run V) w with
      | (.brk _, w) => (.stuck, w)
      | r => r
    | _, _ => stuck

/-! ### Trees -/

/-- The variables in the target of an assignment, also behind `...`. -/
def targetNames : Nat → Ex → List Nm
  | 0, _ => []
  | n + 1, .mk k cs => match k, cs with
    | .ident x, _ => [x]
    | .dcl, x :: _ | .outer, x :: _ => targetNames n x
    | .splat, [x] => targetNames n x
    | .tuple, cs | .parameters, cs => cs.flatMap (targetNames n)
    | _, _ => []

/-- The variables that `local` declares in the scope of this tree. -/
def localNames : Nat → Ex → List Nm
  | 0, _ => []
  | n + 1, .mk k cs => match k with
    | .local_ => cs.flatMap fun c => match c with
      | .mk .assign (l :: _) => targetNames 20 l
      | c => targetNames 20 c
    | .scopeBlock | .arrow | .let_ | .for_ | .generator | .comprehension | .typedComprehension
    | .whileSrc => []
    | _ => cs.flatMap (localNames n)

/-- Statements in order. The value is the last one. -/
def evalSeq (ev : Eval) (env : Env) : List Ex → Run V
  | [] => return .nothing
  | [e] => ev env e
  | e :: es => do
    let _ ← ev { env with used := false } e
    evalSeq ev env es

/-- Evaluate `body` in a new scope. -/
def inScope (ev : Eval) (env : Env) (body : List Ex) : Run V := do
  let env ← bindNew env (body.flatMap (localNames 100)).eraseDups
  evalSeq ev env body

/-- Give a round of a loop its result: `break` to `l` ends it. -/
def catchBrk (l : Lab) (r : Run V) : Run V := fun w => match r w with
  | (.brk l', w) => if l = l' then (.val .nothing, w) else (.brk l', w)
  | r => r

/-- An argument of a call: `f(x)`, `f(x...)`, `f((x...)...)`. The number counts the dots. -/
def evalSplat (ev : Eval) (env : Env) : Ex → Run (Nat × V)
  | .mk .splat [x] => do let (n, v) ← evalSplat ev env x; return (n + 1, v)
  | e => return (0, ← ev env e)

def spread : Nat → V → Run (List V)
  | 0, v => return [v]
  | n + 1, v => do return (← (← spread n v).mapM toList).flatten

/-- The values of the arguments: positional ones, and keywords. -/
def evalArgs (ev : Eval) (env : Env) (args : List Ex) : Run (List V × Option (List Nm × List V)) := do
  let vs : List ((Nat × V) ⊕ List (Nm × V)) ← args.mapM fun a => match a with
    | .mk .kw [.mk (.ident x) _, e] => do return (.inr [(x, ← ev env e)])
    | .mk .parameters ks => do
      return .inr (← ks.mapM fun k => match k with
        | .mk .kw [.mk (.ident x) _, e] | .mk .assign [.mk (.ident x) _, e] => return (x, ← ev env e)
        | .mk (.ident x) _ | .mk .dot [_, .mk (.symbol x) _] => return (x, ← ev env k)
        | _ => stuck)
    | .mk .kw _ => stuck
    | a => return .inl (← evalSplat ev env a)
  let pos ← vs.mapM fun v => match v with
    | .inl (n, v) => spread n v
    | .inr _ => return []
  let kws := vs.flatMap fun v => match v with
    | .inl _ => []
    | .inr l => l
  let hasKws := args.any fun a => a.k == .kw || (isParameters a && !a.cs.isEmpty)
  return (pos.flatten, if hasKws then some (kws.map (·.1), kws.map (·.2)) else none)

/-- The array and the indices of `a[i...]`, each evaluated once. -/
def evalRef (ev : Eval) (env : Env) (cs : List Ex) : Run (V × List V) := do
  match cs with
  | [] => stuck
  | a :: is =>
    let a ← ev env a
    return (a, ← go a is [])
where
  /-- The number of indices that `e` will give. Its effects are dropped. -/
  count (e : Ex) : Run Nat := fun w => match (do
      let (n, v) ← evalSplat ev env e
      return (← spread n v).length : Run Nat) w with
    | (.val n, _) => (.val n, w)
    | _ => (.val 1, w)
  go (a : V) : List Ex → List V → Run (List V)
    | [], done => return done
    | i :: is, done => do
      let later ← is.mapM fun i => if isSplat i then count i else return 1
      let position := done.length + 1
      let env := { env with index := some (a, position, position + later.sum) }
      let (n, v) ← evalSplat ev env i
      go a is (done ++ (← spread n v))

/-- Take the values for `n` targets, `slurp` of them being `x...` at that position (from 0). -/
def takeValues (v : V) (n : Nat) (slurp : Option Nat) : Run (List V) := do
  match slurp with
  | none =>
    let rec go : Nat → Option V → Run (List V)
      | 0, _ => return []
      | n + 1, s => do
        let some (x, s) ← iterStep v s | thr
        return x :: (← go n (some s))
    go n none
  | some i =>
    let (vs, mk) ← match v with
      | .tup vs => pure (vs, fun vs => (return .tup vs : Run V))
      | .obj h => match ← objAt h with
        | .arr [_] data el => pure (data, newArr el)
        | _ => stuck
      | .nothing | .fn _ | .sym _ => thr
      | _ => stuck
    let after := n - 1 - i
    if vs.length < n - 1 then thr else
    let stop := vs.length - after
    return vs.take i ++ [← mk ((vs.take stop).drop i)] ++ vs.drop stop

/-- `lhs = v` -/
def assignTo (ev : Eval) : Nat → Env → Ex → V → Run Unit
  | 0, _, _, _ => fun w => (.fuel, w)
  | n + 1, env, .mk k cs, v => match k, cs with
    | .ident x, _ => setVar env x v
    | .ssa i, _ => modW fun w => { w with ssa := (i, v) :: w.ssa }
    | .placeholder, _ => return ()
    | .ref, cs => do
      let (a, is) ← evalRef ev env cs
      let _ ← setindex a v is
    | .dot, [a, .mk (.symbol x) _] => do let _ ← setproperty (← ev env a) x v
    | .dcl, [.mk (.ident x) c, t] => do
      let _ ← ev env (nd .decl [.mk (.ident x) c, t])
      setVar env x v
    | .tuple, [.mk .parameters ps] => ps.forM fun p => match p with
      | .mk (.ident x) _ | .mk .dcl [.mk (.ident x) _, _] => do
        assignTo ev n env p (← getproperty v x)
      | _ => stuck
    | .tuple, ls => do
      let vs ← takeValues v ls.length (ls.findIdx? isSplat)
      (ls.zip vs).forM fun (l, v) => assignTo ev n env (if isSplat l then l.cs.headD default else l) v
    | _, _ => stuck

/-- `f.(args...)`, without fusion -/
def callDotted (ap : Apply) (f : V) (args : List V) : Run V := materialize ap (.bc f args)

/-- A comparison chain. `acc` is the result of the groups before `lhs`. In a group of comparisons
without dots, `scalar` is the result so far, and nothing more is evaluated once it is `false`. -/
def evalChain (ev : Eval) (ap : Apply) (env : Env) : Option V → Option V → Option V → List Ex → Run V
  | acc, scalar, lhs, op :: rhs :: ts => do
    let close (acc scalar : Option V) : Run (Option V) := match acc, scalar with
      | none, s => return s
      | a, none => return a
      | some a, some s => return some (← callDotted ap (.fn .band) [a, s])
    if isDotted op then
      let some l := lhs | stuck
      let acc ← close acc scalar
      let r ← ev env rhs
      let c ← callDotted ap (← ev env (op.cs.headD default)) [l, r]
      evalChain ev ap env (← close acc (some c)) none (some r) ts
    else
      let needed := match ts with | op' :: _ => isDotted op' | [] => false
      let skip := match scalar with | some (.bool false) => true | _ => false
      if skip then
        let r ← if needed then some <$> ev env rhs else pure none
        evalChain ev ap env acc scalar r ts
      else match scalar, lhs with
        | none, some l | some (.bool true), some l => do
          let r ← ev env rhs
          let c ← ap (← ev env op) [l, r]
          evalChain ev ap env acc (some c) (some r) ts
        | some _, _ => thr
        | _, none => stuck
  | acc, scalar, _, _ => match acc, scalar with
    | none, some s => return s
    | some a, none => return a
    | some a, some s => callDotted ap (.fn .band) [a, s]
    | none, none => stuck

/-- `for x in it; f(x); end` for a loop in the source. -/
def loopOver (it : V) (f : V → Run Unit) : Nat → Option V → Run Unit
  | 0, _ => fun w => (.fuel, w)
  | n + 1, state => do
    match ← iterStep it state with
    | none => return ()
    | some (x, s) => do f x; loopOver it f n (some s)

/-- The nested loops of `for`. `seen` holds the variables of the outer ones. -/
def evalFor (ev : Eval) (body : Ex) : Env → List Nm → List Ex → Run Unit
  | env, seen, .mk .in_ [lhs, it] :: specs => do
    let it ← ev { env with used := true } it
    let isOuter := lhs.k == .outer
    let target := if isOuter then lhs.cs.headD default else lhs
    loopOver it (fun x => do
      if specs.isEmpty then
        -- A new copy of each outer loop variable.
        let env' ← seen.foldlM (fun env' y => do
          let c ← newCell (v := some (← getVar env y))
          return { env' with vars := (y, c) :: env'.vars }) env
        let env' ← if isOuter then pure env' else bindNew env' (targetNames 20 target)
        let _ ← catchBrk .loopCont do
          assignTo ev 20 env' target x
          inScope ev env' [body]
      else
        let env' ← if isOuter then pure env else bindNew env (targetNames 20 target)
        assignTo ev 20 env' target x
        evalFor ev body env' (if isOuter then seen else seen ++ targetNames 20 target) specs) 60 none
  | _, _, _ => stuck

/-- The values of a comprehension, one list of `for`s after the other. -/
def evalComp (ev : Eval) (el : El) (body : Ex) : Env → List Ex → List V → Run (List V)
  | env, [], acc => do return acc ++ [← elem el (← inScope ev env [body])]
  | env, spec :: specs, acc => do
    let (spec, cond) := splitFilter spec
    let its ← spec.cs.mapM fun s => ev env (s.cs.getLastD default)
    let targets := spec.cs.map fun s => s.cs.headD default
    let round (test : Ex → Env → List V → Run (List V)) (e : Ex) (xs acc : List V) : Run (List V) := do
      let env ← bindNew env (targets.flatMap (targetNames 20)).eraseDups
      (targets.zip xs).forM fun (t, x) => assignTo ev 20 env t x
      test e env acc
    -- The filter sees its own variables.
    let next (xs acc : List V) := round (fun _ env acc => evalComp ev el body env specs acc) body xs acc
    let step (xs acc : List V) : Run (List V) := do
      match cond with
      | none => next xs acc
      | some c => match ← round (fun c env _ => return [← inScope ev env [c]]) c xs [] with
        | [.bool true] => next xs acc
        | [.bool false] => return acc
        | _ => thr
    match its with
    | [it] => (← toList it).foldlM (fun acc x => step [x] acc) acc
    | its => do
      let tuples ← its.foldrM (fun it (acc : List (List V)) => do
        let xs ← toList it
        return acc.flatMap fun ys => xs.map (· :: ys)) [[]]
      tuples.foldlM (fun acc xs => step xs acc) acc

/-- A comprehension in the source: its array. -/
def evalComprehension (ev : Eval) (env : Env) (el : El) (cs : List Ex) : Run V := do
  match cs with
  | body :: specs =>
    let vs ← evalComp ev el body env specs []
    let dims ← match specs with
      | [.mk .iteration ss] => fun w => match (do
          shapeOf (.prod (← ss.mapM fun s => ev env (s.cs.getLastD default))) : Run _) w with
        | (.val d, _) => (.val d, w)
        | _ => (.stuck, w)
      | _ => pure none
    alloc (.arr (dims.getD [vs.length]) vs el)
  | [] => stuck

/-- `x op= y` and `x .op= y` -/
def evalUpdate (ev : Eval) (ap : Apply) (env : Env) (dotted : Bool) (lhs op rhs : Ex) : Run V := do
  let combine (old : V) : Run V := do
    let r ← ev env rhs
    let f ← ev env op
    if dotted then callDotted ap f [old, r] else ap f [old, r]
  match lhs with
  | .mk (.ident x) _ => do
    let old ← getVar env x
    let v ← combine old
    if dotted then materializeInto ap old v else do setVar env x v; return v
  | .mk .ref cs => do
    let (a, is) ← evalRef ev env cs
    if dotted then
      let dest ← getindex a is (view := true)
      materializeInto ap dest (← combine (← getindex a is))
    else
      let v ← combine (← getindex a is)
      let _ ← setindex a v is
      return v
  | .mk .dot [a, .mk (.symbol x) _] => do
    let a ← ev env a
    let old ← getproperty a x
    let v ← combine old
    if dotted then materializeInto ap old v else do let _ ← setproperty a x v; return v
  | _ => stuck

/-- One tree node. `ev` evaluates subtrees, and `e` itself for the next round of a loop. -/
def evalNode (n : Nat) (ev : Eval) (tail : Env) (e : Ex) : Run V :=
  let ap := apply ev n
  -- `tail` is for the subtrees whose value is the value of `e`.
  let env := { tail with used := true }
  let unused := { tail with used := false }
  match e with
  -- leaves
  | .mk (.ident .begin_) _ => match env.index with
    | some (a, _, total) => if total = 1 then return .int 1 else firstindex2 a
    | none => stuck
  | .mk (.ident .end_) _ => match env.index with
    | some (a, p, total) => lastindex a (if total = 1 then none else some p)
    | none => stuck
  | .mk (.ident x) _ => getVar env x
  | .mk (.ssa i) _ => do match (← getW).ssa.lookup i with
    | some v => return v
    | none => stuck
  | .mk (.int n) _ => return .int n
  | .mk (.bool b) _ => return .bool b
  | .mk .nothing _ => return .nothing
  | .mk (.symbol x) _ => return .sym x
  | .mk (.fn _ f) _ => return .fn f
  -- forms that both sides have
  | .mk .call (f :: args) => do
    let f ← ev env f
    let (vs, kws) ← evalArgs ev env args
    match kws with
    | none => ap f vs
    | some (names, ks) => ap (.fn .kwcall) (.nt names ks :: f :: vs)
  | .mk .block es => evalSeq ev tail es
  | .mk .assign [l, r] => do
    let v ← ev env r
    assignTo ev 20 env l v
    return v
  | .mk .removable [x] => if tail.used then ev env x else return .nothing
  | .mk .local_ cs => do
    cs.foldlM (fun _ c => match c with
      | .mk .assign _ => ev env c
      | .mk .dcl [x, t] => ev env (nd .decl [x, t])
      | _ => return .nothing) .nothing
  | .mk .decl [.mk (.ident x) _, t] => do
    match env.vars.lookup x, ← ev env t with
    | some c, .fn .tyInt => do
      modW fun w => { w with cells := w.cells.modify c fun c => { c with ofInt := true } }
      return .nothing
    | some _, .fn .tyAny => return .nothing
    | _, _ => stuck
  | .mk .alwaysDefined _ | .mk .assert _ => return .nothing
  | .mk .if_ (c :: t :: e) => do
    match ← ev env c with
    | .bool true => ev tail t
    | .bool false => match e with
      | e :: _ => ev tail e
      | [] => return .nothing
    | _ => thr
  | .mk .and es => terms false es
  | .mk .or es => terms true es
  | .mk .scopeBlock (_ :: body) => inScope ev { tail with index := none } body
  | .mk (.symbolicblock l) [body] => catchBrk l (ev tail body)
  | .mk (.brk l) _ => fun w => (.brk l, w)
  | .mk .while_ [c, body] => do
    match ← ev env c with
    | .bool true => do let _ ← ev unused body; ev env e
    | .bool false => return .nothing
    | _ => thr
  | .mk .doWhile [body, c] => do
    let _ ← ev unused body
    match ← ev env c with
    | .bool true => ev env e
    | .bool false => return .nothing
    | _ => thr
  | .mk .arrow [.mk .tuple [.mk (.ident x) _], body] => return .clo x body env.vars
  -- source forms
  | .mk .tuple cs => do
    let fields := match cs with
      | [.mk .parameters ps] => some ps
      | _ => if anyAssignment cs then some cs else none
    match fields with
    | some ps => do
      let (_, kws) ← evalArgs ev env [nd .parameters ps]
      let (names, vs) := kws.getD ([], [])
      return .nt names vs
    | none => return .tup (← evalArgs ev env cs).1
  | .mk .vect cs => do newArr .auto (← evalArgs ev env cs).1
  | .mk .ref cs => do
    let (a, is) ← evalRef ev env cs
    getindex a is
  | .mk .dot [a, .mk (.symbol x) _] => do getproperty (← ev env a) x
  | .mk .dcl [x, t] => do callF .typeassert [← ev env x, ← ev env t]
  | .mk .update [l, op, r] => evalUpdate ev ap env false l op r
  | .mk .dotupdate [l, op, r] => evalUpdate ev ap env true l op r
  | .mk .dotassign [l, r] => do
    let dest ← match l with
      | .mk .ref cs => do let (a, is) ← evalRef ev env cs; getindex a is (view := true)
      | _ => ev env l
    materializeInto ap dest (← ev env r)
  | .mk .dotcall (f :: args) => do
    let f ← ev env f
    let (vs, kws) ← evalArgs ev env args
    if kws.isSome then stuck else callDotted ap f vs
  | .mk .dotand [a, b] => do callDotted ap (.fn .andand) [← ev env a, ← ev env b]
  | .mk .dotor [a, b] => do callDotted ap (.fn .oror) [← ev env a, ← ev env b]
  | .mk .comparison (a :: ts) => do evalChain ev ap env none none (some (← ev env a)) ts
  | .mk .break_ [] => fun w => (.brk .loopExit, w)
  | .mk .continue_ [] => fun w => (.brk .loopCont, w)
  | .mk .whileSrc [c, body] => catchBrk .loopExit do
    match ← ev env c with
    | .bool true => do
      let _ ← catchBrk .loopCont (inScope ev unused [body])
      ev env (nd .whileSrc [c, body])
    | .bool false => return .nothing
    | _ => thr
  | .mk .for_ [.mk .iteration specs, body] => catchBrk .loopExit do
    evalFor ev body unused [] specs
    return .nothing
  | .mk .let_ [.mk .block bindings, body] => do
    let env ← bindings.foldlM (fun env b => do
      match b with
      | .mk .assign [l, r] => do
        let v ← ev env r
        let env ← bindNew env (targetNames 20 l)
        assignTo ev 20 env l v
        return env
      | b => do
        let env ← bindNew env (targetNames 20 b)
        let _ ← ev env (nd .local_ [b])
        return env) env
    inScope ev { env with used := tail.used } [body]
  | .mk .comprehension [.mk .generator cs] => evalComprehension ev env .auto cs
  | .mk .typedComprehension [t, .mk .generator cs] => do
    match ← ev env t with
    | .fn .tyInt => evalComprehension ev env .int cs
    | .fn .tyAny => evalComprehension ev env .any cs
    | _ => stuck
  | _ => stuck
where
  /-- The terms of `&&` (`stop = false`) or `||` (`stop = true`). -/
  terms (stop : Bool) : List Ex → Run V
    | [] => return .bool !stop
    | [e] => ev tail e
    | e :: es => do
      match ← ev { tail with used := true } e with
      | .bool b => if b = stop then return .bool stop else terms stop es
      | _ => thr

def eval : Nat → Eval
  | 0 => fun _ _ w => (.fuel, w)
  | n + 1 => evalNode n (eval n)

/-! ### Results -/

/-- The text of a value at the end of the program. A `Bool` is 0 or 1, because `[true, 2]` converts
it. -/
def V.text (heap : List Obj) : Nat → V → String
  | 0, _ => "..."
  | n + 1, v =>
    let list (vs : List V) := ",".intercalate (vs.map (V.text heap n))
    match v with
    | .int i => toString i
    | .bool b => if b then "1" else "0"
    | .nothing => "nothing"
    | .tup vs => s!"({list vs})"
    | .nt _ vs => s!"nt({list vs})"
    | .rng a b => s!"{a}:{b}"
    | .obj h => match heap[h]? with
      | some (.arr dims data _) => s!"{dims}[{list data}]"
      | some (.box v) => s!"box({V.text heap n v})"
      | some (.itr vs) => s!"itr({list vs})"
      | none => "?"
    | .view h is => match heap[h]? with
      | some (.arr _ data _) => s!"[{is.length}][{list (is.filterMap (data[·]?))}]"
      | _ => "?"
    | _ => "?"

/-- The outcome with the final value, and the log in order. -/
structure Result where
  out : String
  log : List Int
  deriving DecidableEq, Repr, Inhabited

def run (fuel : Nat) (e : Ex) : Result :=
  let (o, w) := eval fuel {} e {}
  let out := match o with
    | .val v => "val " ++ v.text w.heap 12
    | .thr => "throw"
    | .brk _ | .stuck => "stuck"
    | .fuel => "fuel"
  ⟨out, w.log.reverse⟩

end JuliaLean.JuliaLowering.desugar
