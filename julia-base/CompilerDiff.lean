import Lean.Data.Json
import JuliaLean.Compiler.src.typelattice
import JuliaLean.Compiler.src.typelimits
import JuliaLean.Compiler.src.effects
import JuliaLean.Compiler.src.tfuncs
import JuliaLean.Compiler.src.reinfer
import JuliaLean.Compiler.src.stmtinfo
import JuliaLean.Compiler.src.typeinfer.edges
import Std.Data.HashMap
import JuliaLean.Compiler.src.ssair.domtree
import JuliaLean.Compiler.src.ssair.slot2ssa
import JuliaLean.Compiler.src.typeutils.lattice
import JuliaLean.Compiler.src.ssair.EscapeAnalysis
import JuliaLean.Compiler.src.inferenceresult
import JuliaLean.Compiler.src.typeinfer
import JuliaLean.Compiler.src.ssair.inlining
import JuliaLean.Compiler.src.inferencestate
import JuliaLean.Compiler.src.ssair.tarjan
import JuliaLean.src.module_c
import JuliaLean.src.gf_cache_c
import JuliaLean.src.gf_invalidation_c
import JuliaLean.Compiler.src.ssair.IncrementalCompact
import JuliaLean.Compiler.src.ssair.passes
import JuliaLean.Compiler.src.ssair.passes.Mutable
import JuliaLean.Compiler.src.ssair.passes.Adce
import JuliaLean.Compiler.src.abstractinterpretation
import JuliaLean.Compiler.src.ssair.irinterp
import JuliaLean.JuliaLowering.src.linear_ir.Semantics
import JuliaLean.JuliaLowering.src.linear_ir.Check
import JuliaLean.JuliaLowering.src.scope_analysis.Rules
import JuliaLean.JuliaLowering.src.scope_analysis.WellFormed
import JuliaLean.JuliaLowering.src.desugaring.functions.Rules
import JuliaLean.JuliaLowering.src.desugaring.calls
import JuliaLean.JuliaLowering.src.desugaring.structs
import JuliaLean.JuliaLowering.src.desugaring.assign.Semantics
import JuliaLean.JuliaLowering.src.closure_conversion.Semantics
import JuliaLean.Proofs.JuliaLowering.src.closure_conversion

/-!
`compilerdiff`: differential-testing driver for the `Compiler/src` models.

Reads JSON lines on stdin and prints one JSON line per case on stdout.

* `{"U": {...}}` extends the type universe (type names, layouts and the `CEnv` side tables).
* `{"TF": {"tns": [...]}}` extends the per-type-name facts `TEnv.tns` that `tfuncs.lean` reads.
* `{"id": k, "dt": "<op>", ...}` and `{"id": k, "s2s": "<op>", ...}` run a dominator-tree or
  `slot2ssa.jl` case and compare its JSON result with `exp` (see the sections at the end).
  So does `{"id": k, "ic": "<op>", ...}` for `IncrementalCompact`.
* `{"id": k, "lin": "lambda", ...}` lowers and runs a lambda (`LinIR`), and prints the result.
* `{"id": k, "da": tree}` desugars a program and runs it before and after (`DesugarAssign`).
* `{"id": k, "op": "...", "L": "...", "a": [...], "next": N, "exp": {...}}` runs one operation
  with fresh `TypeVar`/object ids starting at `N`, compares the result with the expected one
  (`exp`, computed by the pinned Julia), and prints `{"id": k, "agree": true}` or the two results.

The serialization format is the one `difftest/compiler/common.jl` writes. Results are compared
structurally: `TypeVar`s up to a consistent renaming, `IdSet`s as sets, and the identities of
mutable `Vector`s and `IdSet`s ignored.
-/

open Lean (Json)
open JuliaLean.C JuliaLean.Compiler

namespace CompilerDiff

/-- Recursion budget given to every model call. -/
def fuel : Nat := 4000

def getK (j : Json) (k : String) : Except String Json := j.getObjVal? k
def hasK (j : Json) (k : String) : Bool := (j.getObjVal? k).toOption.isSome

partial def decodeVal (j : Json) : Except String Val := do
  if let .ok s := j.getStr? then
    if s == "bot" then return .bottom
    throw s!"bad Val string {s}"
  if let .ok name := (getK j "dt" >>= Json.getStr?) then
    let ps ← (← getK j "p").getArr?
    return .datatype name (← ps.toList.mapM decodeVal)
  if hasK j "u" then
    let ab ← (← getK j "u").getArr?
    return .union (← decodeVal ab[0]!) (← decodeVal ab[1]!)
  if hasK j "ua" then
    return .unionall (← (← getK j "ua").getNat?) (← (← getK j "n").getStr?)
      (← decodeVal (← getK j "lb")) (← decodeVal (← getK j "ub")) (← decodeVal (← getK j "body"))
  if hasK j "tv" then
    return .typevar (← (← getK j "tv").getNat?) (← (← getK j "n").getStr?)
      (← decodeVal (← getK j "lb")) (← decodeVal (← getK j "ub"))
  if hasK j "va" then
    let T ← if hasK j "T" then pure (some (← decodeVal (← getK j "T"))) else pure none
    let N ← if hasK j "N" then pure (some (← decodeVal (← getK j "N"))) else pure none
    return .vararg T N
  if hasK j "teq" then return .typeeq (← decodeVal (← getK j "teq"))
  if hasK j "tegal" then return .typeegal (← decodeVal (← getK j "tegal"))
  if hasK j "long" then return .long (← (← getK j "long").getInt?)
  if hasK j "sym" then return .symbol (← (← getK j "sym").getStr?)
  if hasK j "bits" then return .bits (← decodeVal (← getK j "bits")) (← (← getK j "v").getInt?)
  if hasK j "imm" then
    let fs ← (← getK j "f").getArr?
    return .imm (← decodeVal (← getK j "imm")) (← fs.toList.mapM decodeVal)
  if hasK j "mut" then
    return .mutableRef (← decodeVal (← getK j "mut")) (UInt64.ofNat (← (← getK j "a").getNat?))
  if hasK j "mod" then return .module (← (← getK j "mod").getStr?)
  throw s!"bad Val {j.compress}"

def getBool (j : Json) (k : String) : Except String Bool := do (← getK j k).getBool?
def getInt (j : Json) (k : String) : Except String Int := do (← getK j k).getInt?
def getNat (j : Json) (k : String) : Except String Nat := do (← getK j k).getNat?

partial def decodeElt (j : Json) : Except String LElt := do
  if hasK j "T" then return .ty (← decodeVal (← getK j "T"))
  if hasK j "C" then return .const (← decodeVal (← getK j "C"))
  if hasK j "PS" then
    let us ← (← getK j "u").getArr?
    let us ← us.toList.mapM fun u => match u with
      | .null => pure none
      | .bool b => pure (some b)
      | _ => throw "bad undefs"
    let fs ← (← getK j "f").getArr?
    return .partialStruct (← decodeVal (← getK j "PS")) us (← fs.toList.mapM decodeElt)
      (← getNat j "uid") (← getNat j "fid")
  if hasK j "Cond" then
    let sd ← (← getK j "Cond").getArr?
    return .conditional (← sd[0]!.getInt?) (← sd[1]!.getInt?) (← decodeElt (← getK j "t"))
      (← decodeElt (← getK j "e")) (← getBool j "d")
  if hasK j "ICond" then
    return .interConditional (← getInt j "ICond") (← decodeElt (← getK j "t"))
      (← decodeElt (← getK j "e"))
  if hasK j "MA" then
    let sd ← (← getK j "MA").getArr?
    return .mustAlias (← sd[0]!.getInt?) (← sd[1]!.getInt?) (← decodeElt (← getK j "v"))
      (← getInt j "i") (← decodeElt (← getK j "f"))
  if hasK j "IMA" then
    return .interMustAlias (← getInt j "IMA") (← decodeElt (← getK j "v")) (← getInt j "i")
      (← decodeElt (← getK j "f"))
  if hasK j "PTV" then
    return .partialTypeVar (← decodeVal (← getK j "PTV")) (← getBool j "l") (← getBool j "u")
  if hasK j "LA" then
    let cs ← (← getK j "c").getArr?
    return .limitedAccuracy (← decodeElt (← getK j "LA")) (← cs.toList.mapM Json.getNat?)
      (← getNat j "cid")
  if hasK j "PO" then
    return .partialOpaque (← decodeVal (← getK j "PO")) (← decodeElt (← getK j "env"))
      (← getNat j "par") (← getNat j "src")
  if hasK j "PT" then return .partialTask (← decodeElt (← getK j "PT"))
  throw s!"bad lattice element {j.compress}"

partial def encodeVal : Val → Json
  | .datatype n ps => Json.mkObj [("dt", n), ("p", Json.arr (ps.map encodeVal).toArray)]
  | .union a b => Json.mkObj [("u", Json.arr #[encodeVal a, encodeVal b])]
  | .intersect a b => Json.mkObj [("intersect", Json.arr #[encodeVal a, encodeVal b])]
  | .typeeq T => Json.mkObj [("teq", encodeVal T)]
  | .typeegal T => Json.mkObj [("tegal", encodeVal T)]
  | .unionall id n lb ub body => Json.mkObj [("ua", id), ("n", n), ("lb", encodeVal lb),
      ("ub", encodeVal ub), ("body", encodeVal body)]
  | .typevar id n lb ub => Json.mkObj [("tv", id), ("n", n), ("lb", encodeVal lb), ("ub", encodeVal ub)]
  | .vararg T N => Json.mkObj ([("va", Json.bool true)] ++ (T.map fun t => ("T", encodeVal t)).toList ++
      (N.map fun t => ("N", encodeVal t)).toList)
  | .bottom => "bot"
  | .typeapp a b => Json.mkObj [("typeapp", Json.arr #[encodeVal a, encodeVal b])]
  | .long n => Json.mkObj [("long", n)]
  | .symbol s => Json.mkObj [("sym", s)]
  | .bits ty v => Json.mkObj [("bits", encodeVal ty), ("v", v)]
  | .imm ty fs => Json.mkObj [("imm", encodeVal ty), ("f", Json.arr (fs.map encodeVal).toArray)]
  | .mutableRef ty a => Json.mkObj [("mut", encodeVal ty), ("a", a.toNat)]
  | .module m => Json.mkObj [("mod", m)]

partial def encodeElt : LElt → Json
  | .ty t => Json.mkObj [("T", encodeVal t)]
  | .const v => Json.mkObj [("C", encodeVal v)]
  | .partialStruct typ us fs uid fid => Json.mkObj [("PS", encodeVal typ),
      ("u", Json.arr (us.map fun | none => Json.null | some b => Json.bool b).toArray),
      ("f", Json.arr (fs.map encodeElt).toArray), ("uid", uid), ("fid", fid)]
  | .conditional s d t e i => Json.mkObj [("Cond", Json.arr #[Lean.toJson s, Lean.toJson d]), ("t", encodeElt t),
      ("e", encodeElt e), ("d", i)]
  | .interConditional s t e => Json.mkObj [("ICond", s), ("t", encodeElt t), ("e", encodeElt e)]
  | .mustAlias s d v i f => Json.mkObj [("MA", Json.arr #[Lean.toJson s, Lean.toJson d]), ("v", encodeElt v), ("i", i),
      ("f", encodeElt f)]
  | .interMustAlias s v i f => Json.mkObj [("IMA", s), ("v", encodeElt v), ("i", i), ("f", encodeElt f)]
  | .partialTypeVar tv l u => Json.mkObj [("PTV", encodeVal tv), ("l", l), ("u", u)]
  | .limitedAccuracy t cs cid => Json.mkObj [("LA", encodeElt t),
      ("c", Json.arr (cs.map Lean.toJson).toArray), ("cid", cid)]
  | .partialOpaque typ env p s => Json.mkObj [("PO", encodeVal typ), ("env", encodeElt env),
      ("par", p), ("src", s)]
  | .partialTask f => Json.mkObj [("PT", encodeElt f)]

/-- Structural equality up to a consistent renaming of `TypeVar` ids (`ren` pairs left and right
ids). -/
partial def alphaEq (ren : List (Nat × Nat)) (a b : Val) : Option (List (Nat × Nat)) := do
  let list (ren : List (Nat × Nat)) (xs ys : List Val) : Option (List (Nat × Nat)) :=
    if xs.length != ys.length then none
    else (xs.zip ys).foldlM (fun r (x, y) => alphaEq r x y) ren
  let opt (ren : List (Nat × Nat)) : Option Val → Option Val → Option (List (Nat × Nat))
    | none, none => some ren
    | some x, some y => alphaEq ren x y
    | _, _ => none
  match a, b with
  | .datatype n ps, .datatype m qs => if n == m then list ren ps qs else none
  | .union a1 a2, .union b1 b2 | .intersect a1 a2, .intersect b1 b2
  | .typeapp a1 a2, .typeapp b1 b2 => list ren [a1, a2] [b1, b2]
  | .typeeq x, .typeeq y | .typeegal x, .typeegal y => alphaEq ren x y
  | .unionall i n lb ub body, .unionall j m lb' ub' body' =>
    -- A binder scopes its variable: two `UnionAll`s may bind one `TypeVar` object on one side and
    -- two different ones on the other (Julia's type caches share them), which `===` and `==` do
    -- not see.
    if n != m then none else
    let ren ← list ren [lb, ub] [lb', ub']
    let ren' ← alphaEq ((i, j) :: ren) body body'
    some (ren'.erase (i, j))
  | .typevar i n lb ub, .typevar j m lb' ub' =>
    if n != m then none else
    match ren.lookup i, (ren.map (fun (x, y) => (y, x))).lookup j with
    | some j', _ => if j' == j then some ren else none
    | none, some _ => none
    | none, none => list ((i, j) :: ren) [lb, ub] [lb', ub']
  | .vararg t n, .vararg u m => do opt (← opt ren t u) n m
  | .bottom, .bottom => some ren
  | .long x, .long y => if x == y then some ren else none
  | .symbol x, .symbol y => if x == y then some ren else none
  | .bits t x, .bits u y => if x == y then alphaEq ren t u else none
  | .imm t xs, .imm u ys => list ren (t :: xs) (u :: ys)
  | .mutableRef _ x, .mutableRef _ y => if x == y then some ren else none
  | .module x, .module y => if x == y then some ren else none
  | _, _ => none

partial def eltAlphaEq (ren : List (Nat × Nat)) (a b : LElt) : Option (List (Nat × Nat)) := do
  let list (ren : List (Nat × Nat)) (xs ys : List LElt) : Option (List (Nat × Nat)) :=
    if xs.length != ys.length then none
    else (xs.zip ys).foldlM (fun r (x, y) => eltAlphaEq r x y) ren
  let guardB (c : Bool) : Option Unit := if c then some () else none
  match a, b with
  | .ty x, .ty y | .const x, .const y => alphaEq ren x y
  | .partialStruct t1 u1 f1 _ _, .partialStruct t2 u2 f2 _ _ => do
    guardB (u1 == u2); list (← alphaEq ren t1 t2) f1 f2
  | .conditional s1 d1 t1 e1 i1, .conditional s2 d2 t2 e2 i2 => do
    guardB (s1 == s2 && d1 == d2 && i1 == i2); list ren [t1, e1] [t2, e2]
  | .interConditional s1 t1 e1, .interConditional s2 t2 e2 => do
    guardB (s1 == s2); list ren [t1, e1] [t2, e2]
  | .mustAlias s1 d1 v1 i1 f1, .mustAlias s2 d2 v2 i2 f2 => do
    guardB (s1 == s2 && d1 == d2 && i1 == i2); list ren [v1, f1] [v2, f2]
  | .interMustAlias s1 v1 i1 f1, .interMustAlias s2 v2 i2 f2 => do
    guardB (s1 == s2 && i1 == i2); list ren [v1, f1] [v2, f2]
  | .partialTypeVar t1 l1 u1, .partialTypeVar t2 l2 u2 => do
    guardB (l1 == l2 && u1 == u2); alphaEq ren t1 t2
  | .limitedAccuracy t1 c1 _, .limitedAccuracy t2 c2 _ => do
    guardB (c1.all c2.contains && c2.all c1.contains); eltAlphaEq ren t1 t2
  | .partialOpaque t1 e1 p1 s1, .partialOpaque t2 e2 p2 s2 => do
    guardB (p1 == p2 && s1 == s2); eltAlphaEq (← alphaEq ren t1 t2) e1 e2
  | .partialTask f1, .partialTask f2 => eltAlphaEq ren f1 f2
  | _, _ => none

/-- `alphaEq` with the variables bound by each `UnionAll` scoped to its body, so separate binders
may use different variables on the two sides (the runtime sometimes renames the variable of a
`UnionAll` it copies, for example `Type` in a `Union` built in compiled code). Free `TypeVar`s
still need one consistent renaming. -/
partial def alphaEqS (ren : List (Nat × Nat)) (a b : Val) : Option (List (Nat × Nat)) := do
  let list (ren : List (Nat × Nat)) (xs ys : List Val) : Option (List (Nat × Nat)) :=
    if xs.length != ys.length then none
    else (xs.zip ys).foldlM (fun r (x, y) => alphaEqS r x y) ren
  let opt (ren : List (Nat × Nat)) : Option Val → Option Val → Option (List (Nat × Nat))
    | none, none => some ren
    | some x, some y => alphaEqS ren x y
    | _, _ => none
  match a, b with
  | .datatype n ps, .datatype m qs => if n == m then list ren ps qs else none
  | .union a1 a2, .union b1 b2 | .intersect a1 a2, .intersect b1 b2
  | .typeapp a1 a2, .typeapp b1 b2 => list ren [a1, a2] [b1, b2]
  | .typeeq x, .typeeq y | .typeegal x, .typeegal y => alphaEqS ren x y
  | .unionall i n lb ub body, .unionall j m lb' ub' body' =>
    if n != m then none else
    let ren ← list ren [lb, ub] [lb', ub']
    let ren ← list ((i, j) :: ren) [body] [body']
    ren.erase (i, j)
  | .typevar i n lb ub, .typevar j m lb' ub' =>
    if n != m then none else
    match ren.lookup i, (ren.map (fun (x, y) => (y, x))).lookup j with
    | some j', _ => if j' == j then some ren else none
    | none, some _ => none
    | none, none => list ((i, j) :: ren) [lb, ub] [lb', ub']
  | .vararg t n, .vararg u m => do opt (← opt ren t u) n m
  | .bottom, .bottom => some ren
  | .long x, .long y => if x == y then some ren else none
  | .symbol x, .symbol y => if x == y then some ren else none
  | .bits t x, .bits u y => if x == y then alphaEqS ren t u else none
  | .imm t xs, .imm u ys => list ren (t :: xs) (u :: ys)
  | .mutableRef _ x, .mutableRef _ y => if x == y then some ren else none
  | .module x, .module y => if x == y then some ren else none
  | _, _ => none

partial def eltAlphaEqS (ren : List (Nat × Nat)) (a b : LElt) : Option (List (Nat × Nat)) := do
  let list (ren : List (Nat × Nat)) (xs ys : List LElt) : Option (List (Nat × Nat)) :=
    if xs.length != ys.length then none
    else (xs.zip ys).foldlM (fun r (x, y) => eltAlphaEqS r x y) ren
  let guardB (c : Bool) : Option Unit := if c then some () else none
  match a, b with
  | .ty x, .ty y | .const x, .const y => alphaEqS ren x y
  | .partialStruct t1 u1 f1 _ _, .partialStruct t2 u2 f2 _ _ => do
    guardB (u1 == u2); list (← alphaEqS ren t1 t2) f1 f2
  | .conditional s1 d1 t1 e1 i1, .conditional s2 d2 t2 e2 i2 => do
    guardB (s1 == s2 && d1 == d2 && i1 == i2); list ren [t1, e1] [t2, e2]
  | .interConditional s1 t1 e1, .interConditional s2 t2 e2 => do
    guardB (s1 == s2); list ren [t1, e1] [t2, e2]
  | .mustAlias s1 d1 v1 i1 f1, .mustAlias s2 d2 v2 i2 f2 => do
    guardB (s1 == s2 && d1 == d2 && i1 == i2); list ren [v1, f1] [v2, f2]
  | .interMustAlias s1 v1 i1 f1, .interMustAlias s2 v2 i2 f2 => do
    guardB (s1 == s2 && i1 == i2); list ren [v1, f1] [v2, f2]
  | .partialTypeVar t1 l1 u1, .partialTypeVar t2 l2 u2 => do
    guardB (l1 == l2 && u1 == u2); alphaEqS ren t1 t2
  | .limitedAccuracy t1 c1 _, .limitedAccuracy t2 c2 _ => do
    guardB (c1.all c2.contains && c2.all c1.contains); eltAlphaEqS ren t1 t2
  | .partialOpaque t1 e1 p1 s1, .partialOpaque t2 e2 p2 s2 => do
    guardB (p1 == p2 && s1 == s2); eltAlphaEqS (← alphaEqS ren t1 t2) e1 e2
  | .partialTask f1, .partialTask f2 => eltAlphaEqS ren f1 f2
  | _, _ => none

/-- A model result: a Julia value, a Julia exception, or a model failure. -/
inductive Outcome where
  | bool (b : Bool)
  | optBool (b : Option Bool)
  | val (v : Val)
  | elt (e : LElt)
  | none_
  | jlErr (exc : String)
  | fail (msg : String)
  /-- A record of integers (`Effects` fields, `EffectsOverride` fields) or one word. -/
  | nums (xs : List Nat)
  /-- A structured result compared as compressed JSON (the reinfer cases). -/
  | json (j : Json)
  /-- A Julia `Vector` of results, e.g. the tuples of `switchtupleunion`. -/
  | list (xs : List Outcome)

partial def Outcome.toJson : Outcome → Json
  | .nums xs => Json.mkObj [("nums", Json.arr (xs.map Lean.toJson).toArray)]
  | .bool b => Json.mkObj [("bool", b)]
  | .optBool b => Json.mkObj [("optbool", match b with | none => Json.null | some b => Json.bool b)]
  | .val v => Json.mkObj [("val", encodeVal v)]
  | .elt e => Json.mkObj [("elt", encodeElt e)]
  | .none_ => Json.mkObj [("nothing", true)]
  | .jlErr e => Json.mkObj [("err", e)]
  | .fail m => Json.mkObj [("fail", m)]
  | .json j => Json.mkObj [("json", j)]
  | .list xs => Json.mkObj [("list", Json.arr (xs.map Outcome.toJson).toArray)]

/-- The exception type of a thrown `julia:<Exc>: <msg>` string. -/
def classify (msg : String) : Outcome :=
  match msg.splitOn ":" with
  | "julia" :: exc :: _ => .jlErr exc
  | _ => .fail msg

partial def decodeExpected (j : Json) : Except String Outcome := do
  if hasK j "list" then
    return .list (← (← (← getK j "list").getArr?).toList.mapM decodeExpected)
  if hasK j "bool" then return .bool (← getBool j "bool")
  if hasK j "optbool" then
    return .optBool (match (← getK j "optbool") with | .bool b => some b | _ => none)
  if hasK j "val" then return .val (← decodeVal (← getK j "val"))
  if hasK j "elt" then return .elt (← decodeElt (← getK j "elt"))
  if hasK j "nothing" then return .none_
  if hasK j "err" then return .jlErr (← (← getK j "err").getStr?)
  if hasK j "nums" then return .nums (← (← (← getK j "nums").getArr?).toList.mapM Json.getNat?)
  if hasK j "json" then return .json (← getK j "json")
  throw s!"bad expected {j.compress}"

partial def agree : Outcome → Outcome → Bool
  | .list xs, .list ys => xs.length == ys.length && (xs.zip ys).all fun (x, y) => agree x y
  | .bool a, .bool b => a == b
  | .optBool a, .optBool b => a == b
  | .val a, .val b => (alphaEq [] a b).isSome
  | .elt a, .elt b => (eltAlphaEq [] a b).isSome
  | .none_, .none_ => true
  | .jlErr a, .jlErr b => a == b
  | .nums a, .nums b => a == b
  | .json a, .json b => a.compress == b.compress
  | _, _ => false

/-- `agree` with `alphaEqS`: the comparison of the `tf.*` cases. -/
partial def agreeScoped : Outcome → Outcome → Bool
  | .list xs, .list ys => xs.length == ys.length && (xs.zip ys).all fun (x, y) => agreeScoped x y
  | .val a, .val b => (alphaEqS [] a b).isSome
  | .elt a, .elt b => (eltAlphaEqS [] a b).isSome
  | a, b => agree a b

def decodeLattice : String → Except String Lattice
  | "typeinf" => pure typeinfLattice
  | "ipo" => pure ipoLattice
  | "opt" => pure optimizerLattice
  | "jltype" => pure .jlType
  | "consts" => pure .consts
  | "partials" => pure (.partials .consts)
  | "conditionals" => pure (.conditionals simpleInferenceLattice)
  | "mustaliases" => pure baseInferenceLattice
  | s => throw s!"unknown lattice {s}"

def run (E : CEnv) (next : Nat) (m : CM Outcome) : Outcome :=
  match m.run next with
  | .ok (o, _) => o
  | .error e => classify e

def optElt : Option LElt → Outcome
  | some e => .elt e
  | none => .none_

/-- `fargs`: `null` for `nothing`, else a list of `{"slot": k}`, `{"ssa": k}` or `{"other": true}`. -/
def decodeFargs (j : Json) : Except String (Option (List FArg)) := do
  if j.isNull then return none
  let xs ← j.getArr?
  return some (← xs.toList.mapM fun x => do
    if hasK x "slot" then return FArg.slot (← getInt x "slot")
    if hasK x "ssa" then return FArg.ssa (← getInt x "ssa")
    return FArg.other)

def longOut (k : Int) : Outcome := .val (.long k)

/-- The cases of `Compiler/src/typeutils.jl` (`difftest/compiler/typeutils.jl`). -/
def typeutilsCase (E : CEnv) (n : Nat) (L : Lattice) (op : String) (args : Array Json)
    (next : Nat) : Except String Outcome := do
  let elt (i : Nat) : Except String LElt := decodeElt args[i]!
  let val (i : Nat) : Except String Val := decodeVal args[i]!
  let int (i : Nat) : Except String Int := args[i]!.getInt?
  let elts (i : Nat) : Except String (List LElt) := do (← args[i]!.getArr?).toList.mapM decodeElt
  let vals (i : Nat) : Except String (List Val) := do (← args[i]!.getArr?).toList.mapM decodeVal
  match op with
  | "unionsplitcost" => do
    let a ← elts 0; let fa ← decodeFargs args[1]!
    pure (run E next (longOut <$> unionsplitcost n E L a true fa))
  | "unionsplitcostSvec" => do
    let a ← vals 0
    pure (run E next (longOut <$> unionsplitcost n E L (a.map LElt.ty) false))
  | "isUnionSplitEligible" => do
    let a ← elts 0; let m ← int 1; let fa ← decodeFargs args[2]!
    pure (run E next (.bool <$> isUnionSplitEligible n E L a m fa))
  | "switchtupleunion" => do
    let t ← val 0
    pure (run E next ((fun r => .list (r.map Outcome.val)) <$> switchtupleunion n E t))
  | "switchtupleunionL" => do
    let a ← elts 0; let fa ← decodeFargs args[1]!
    pure (run E next ((fun r => .list (r.map fun xs => .list (xs.map Outcome.elt))) <$>
      switchtupleunionL n E L a fa))
  | "computeAliasGroups" => do
    let na ← int 0; let fa ← decodeFargs args[1]!
    let at? ← if args[2]!.isNull then pure none else some <$> elts 2
    pure (run E next ((fun
      | none => .none_
      | some g => .list (g.toList.map fun k => longOut (Int.ofNat k))) <$> computeAliasGroups na.toNat fa at?))
  | "argtypesToType" => do
    let a ← elts 0; pure (run E next (.val <$> argtypesToType n E a))
  | "typesubtract" => do
    let a ← val 0; let b ← val 1; let m ← int 2
    pure (run E next (.val <$> typesubtract n E a b m))
  | "isnotbrokensubtype" => do
    let a ← val 0; let b ← val 1; pure (run E next (.bool <$> isnotbrokensubtype n E a b))
  | "compatibleVatuple" => do
    let a ← val 0; let b ← val 1; pure (run E next (.bool <$> compatibleVatuple n E a b))
  | "isknownlength" => do let t ← val 0; pure (run E next (.bool <$> isknownlength t))
  | "hasExtendedInfo" => do let x ← elt 0; pure (run E next (pure (.bool (hasExtendedInfo x))))
  | "validTypeofTparam" => do
    let t ← val 0; pure (run E next (.bool <$> validTypeofTparam n E t))
  | "validTparam" => do let x ← val 0; pure (run E next (.bool <$> validTparam n E x))
  | "unionallDepth" => do
    let t ← val 0; pure (run E next (pure (longOut (unionallDepth t))))
  | "unwraptvUb" => do let t ← val 0; pure (run E next (.val <$> unwraptv n t))
  | "typename" => do
    let t ← val 0
    pure (run E next (pure (.val (.symbol (match typenameT t with
      | .bottom => "bottom"
      | .typeName => "typename"
      | .const nm => nm)))))
  | "isImmutableArgtype" => do
    let x ← elt 0; pure (run E next (.bool <$> isImmutableArgtype n E x))
  | "hasConcreteSubtype" => do
    let t ← val 0; pure (run E next (.bool <$> hasConcreteSubtypeDT n E t))
  | op => throw s!"unknown op {op}"

/-- The cases of `Compiler/src/typelimits.jl` (`difftest/compiler/typelimits.jl`). -/
def typelimitsCase (E : CEnv) (n : Nat) (L : Lattice) (op : String) (args : Array Json)
    (next : Nat) : Except String Outcome := do
  let elt (i : Nat) : Except String LElt := decodeElt args[i]!
  let val (i : Nat) : Except String Val := decodeVal args[i]!
  let int (i : Nat) : Except String Int := args[i]!.getInt?
  let vals (i : Nat) : Except String (List Val) := do (← args[i]!.getArr?).toList.mapM decodeVal
  let tm := tmergeFallback n E
  match op with
  | "tmerge" => do let a ← elt 0; let b ← elt 1; pure (run E next (.elt <$> tmerge n E L a b))
  | "tmergeFastPath" => do
    let a ← elt 0; let b ← elt 1; pure (run E next (optElt <$> tmergeFastPath n E L a b))
  | "issimplertype" => do
    let a ← elt 0; let b ← elt 1; pure (run E next (.bool <$> issimplertype n E L a b))
  | "tmergePartialStruct" => do
    let a ← elt 0; let b ← elt 1; pure (run E next (optElt <$> tmergePartialStruct n E L a b))
  | "tmergeTypesSlow" => do
    let a ← val 0; let b ← val 1; pure (run E next (.val <$> tmergeTypesSlow n E a b))
  | "tuplemerge" => do
    let a ← val 0; let b ← val 1; pure (run E next (.val <$> tuplemerge n E a b))
  | "issimpleenoughtype" => do
    let t ← val 0; pure (run E next (.bool <$> issimpleenoughtype n E t))
  | "unioncomplexity" => do
    let t ← val 0; pure (run E next ((fun k => .val (.long k)) <$> unioncomplexity n t))
  | "unionCountAbstract" => do
    let t ← val 0; pure (run E next ((fun k => .val (.long k)) <$> unionCountAbstract E t))
  | "limitTypeSize" => do
    let t ← val 0; let c ← val 1; let s ← val 2; let d ← int 3; let l ← int 4
    pure (run E next (.val <$> limitTypeSize n E tm t c s d l))
  | "limitTypeSize_" => do
    let t ← val 0; let c ← val 1; let ss ← vals 2; let d ← int 3; let l ← int 4
    pure (run E next (.val <$> limitTypeSize_ n E tm t c ss d l))
  | "typeMoreComplex" => do
    let t ← val 0; let c ← val 1; let ss ← vals 2; let d ← int 3; let td ← int 4; let l ← int 5
    pure (run E next (.bool <$> typeMoreComplex n E t c ss d td l))
  | "isDerivedType" => do
    let t ← val 0; let c ← val 1; let d ← int 2
    pure (run E next (.bool <$> isDerivedType n E t c d))
  | "tnameIntersect" => do
    let a ← val 0; let b ← val 1
    pure (run E next (do
      let some an := a.unwrapUnionall.name? | throw "tnameIntersect: not a wrapper"
      let some bn := b.unwrapUnionall.name? | throw "tnameIntersect: not a wrapper"
      match ← tnameIntersect n E an bn with
      | some r => return .val (← E.types.typename r).wrapper
      | none => return .val (.symbol "none")))
  | "tupleTailElem" => do
    let i ← elt 0; let ct ← vals 1
    pure (run E next (.val <$> tupleTailElem n E tm i ct))
  | op => typeutilsCase E n L op args next

/-- An `Effects` as the list of its ten fields in declaration order (`Bool`s as `0`/`1`). -/
def effectsNums (e : Effects) : List Nat :=
  let b (x : Bool) : Nat := if x then 1 else 0
  [e.consistent.toNat, e.effect_free.toNat, e.reset_safe.toNat, b e.nothrow, b e.terminates,
    b e.notaskstate, e.inaccessiblememonly.toNat, e.noub.toNat, e.nonoverlayed.toNat, b e.nortcall]

def decodeEffectsJson (j : Json) : Except String Effects := do
  let xs ← (← j.getArr?).toList.mapM Json.getNat?
  let some [c, ef, rs, nt, t, s, m, u, o, r] := some xs | throw s!"bad Effects {j.compress}"
  return ⟨c.toUInt8, ef.toUInt8, rs.toUInt8, nt != 0, t != 0, s != 0, m.toUInt8, u.toUInt8,
    o.toUInt8, r != 0⟩

def overrideNums (o : EffectsOverride) : List Nat :=
  [o.consistent, o.effect_free, o.nothrow, o.terminates_globally, o.terminates_locally,
    o.notaskstate, o.inaccessiblememonly, o.noub, o.noub_if_noinbounds, o.consistent_overlay,
    o.nortcall].map fun x => if x then 1 else 0

def decodeOverrideJson (j : Json) : Except String EffectsOverride := do
  let xs ← (← j.getArr?).toList.mapM fun x => (· != 0) <$> x.getNat?
  let some [a, b, c, d, e, f, g, h, i, k, l] := some xs | throw s!"bad EffectsOverride {j.compress}"
  return ⟨a, b, c, d, e, f, g, h, i, k, l⟩

/-- The cases of `Compiler/src/effects.jl` (`difftest/compiler/effects.jl`). -/
def effectsCase (op : String) (args : Array Json) : Except String Outcome := do
  let eff (i : Nat) := decodeEffectsJson args[i]!
  let ovr (i : Nat) := decodeOverrideJson args[i]!
  let nat (i : Nat) : Except String Nat := args[i]!.getNat?
  let exprs (i : Nat) : Except String (List (List Bool)) := do
    (← args[i]!.getArr?).toList.mapM fun a => do
      (← a.getArr?).toList.mapM fun x => (· != 0) <$> x.getNat?
  match op with
  | "eff.kw" => do
    let e ← eff 0
    let given ← (← args[1]!.getArr?).toList.mapM fun x => (· != 0) <$> x.getNat?
    let v ← decodeEffectsJson args[2]!
    let g (k : Nat) : Bool := given.getD k false
    pure (.nums (effectsNums (Effects.kw e
      (consistent := if g 0 then v.consistent else e.consistent)
      (effect_free := if g 1 then v.effect_free else e.effect_free)
      (reset_safe := if g 2 then v.reset_safe else e.reset_safe)
      (nothrow := if g 3 then v.nothrow else e.nothrow)
      (terminates := if g 4 then v.terminates else e.terminates)
      (notaskstate := if g 5 then v.notaskstate else e.notaskstate)
      (inaccessiblememonly := if g 6 then v.inaccessiblememonly else e.inaccessiblememonly)
      (noub := if g 7 then v.noub else e.noub)
      (nonoverlayed := if g 8 then v.nonoverlayed else e.nonoverlayed)
      (nortcall := if g 9 then v.nortcall else e.nortcall))))
  | "eff.isBetter" => do pure (.bool (isBetterEffects (← eff 0) (← eff 1)))
  | "eff.merge" => do pure (.nums (effectsNums (mergeEffects (← eff 0) (← eff 1))))
  | "eff.mergebits" => do
    pure (.nums [(mergeEffectbits (← nat 0).toUInt8 (← nat 1).toUInt8).toNat])
  | "eff.mergebitsBool" => do pure (.bool (mergeEffectbitsBool ((← nat 0) != 0) ((← nat 1) != 0)))
  | "eff.query" => do
    let q ← args[0]!.getStr?
    let e ← eff 1
    let check := (args[2]?.bind fun j => j.getNat?.toOption).getD 0 != 0
    let r ← match q with
      | "is_consistent" => pure (isConsistent e)
      | "is_effect_free" => pure (isEffectFree e)
      | "is_reset_safe" => pure (isResetSafe e)
      | "is_nothrow" => pure (isNothrow e)
      | "is_terminates" => pure (isTerminates e)
      | "is_notaskstate" => pure (isNotaskstate e)
      | "is_inaccessiblememonly" => pure (isInaccessiblememonly e)
      | "is_noub" => pure (isNoub e)
      | "is_noub_if_noinbounds" => pure (isNoubIfNoinbounds e)
      | "is_nonoverlayed" => pure (isNonoverlayed e)
      | "is_nortcall" => pure (isNortcall e)
      | "is_foldable" => pure (isFoldable e check)
      | "is_foldable_nothrow" => pure (isFoldableNothrow e check)
      | "is_removable_if_unused" => pure (isRemovableIfUnused e)
      | "is_finalizer_inlineable" => pure (isFinalizerInlineable e)
      | "is_consistent_if_notreturned" => pure (isConsistentIfNotreturned e)
      | "is_consistent_if_inaccessiblememonly" => pure (isConsistentIfInaccessiblememonly e)
      | "is_effect_free_if_inaccessiblememonly" => pure (isEffectFreeIfInaccessiblememonly e)
      | "is_reset_safe_if_inaccessiblememonly" => pure (isResetSafeIfInaccessiblememonly e)
      | "is_inaccessiblemem_or_argmemonly" => pure (isInaccessiblememOrArgmemonly e)
      | "is_consistent_overlay" => pure (isConsistentOverlay e)
      | q => throw s!"unknown query {q}"
    pure (.bool r)
  | "eff.encode" => do pure (.nums [(encodeEffects (← eff 0)).toNat])
  | "eff.decode" => do pure (.nums (effectsNums (decodeEffects (← nat 0).toUInt32)))
  | "eff.encodeOverride" => do pure (.nums [(encodeEffectsOverride (← ovr 0)).toNat])
  | "eff.decodeOverride" => do pure (.nums (overrideNums (decodeEffectsOverride (← nat 0).toUInt16)))
  | "eff.decodeStmtOverride" => do
    pure (.nums (overrideNums (decodeStatementEffectsOverride (← nat 0).toUInt32)))
  | "eff.override" => do pure (.nums (effectsNums (overrideEffects (← eff 0) (← ovr 1))))
  | "eff.adjustMethod" => do
    pure (.nums (effectsNums (adjustEffectsMethod (← eff 0) (← nat 1).toUInt16)))
  | "eff.methodPurity" => do pure (.nums [(methodPurityBits (← exprs 0)).toNat])
  | "eff.stmtPurity" => do pure (.nums [(statementPurityFlag (← exprs 0)).toNat])
  | op => throw s!"unknown op {op}"
/-! ## Inlining cases (`difftest/compiler/inlining.jl`): ops `inl.*` -/

namespace InlDiff

open JuliaLean.Compiler.Optimize JuliaLean.Compiler.Inlining

def gB (j : Json) (k : String) : Except String Bool := do (← getK j k).getBool?
def gI (j : Json) (k : String) : Except String Int := do (← getK j k).getInt?
def gN (j : Json) (k : String) : Except String Nat := do (← getK j k).getNat?
def gS (j : Json) (k : String) : Except String String := do (← getK j k).getStr?
def toJI (x : Int) : JI := ji x

def decodeBuiltinKind : String → Except String BuiltinKind
  | "getfield" => pure .getfield | "tuple" => pure .tuple | "getglobal" => pure .getglobal
  | "memoryrefget" => pure .memoryrefget | "const_memoryrefget" => pure .constMemoryrefget
  | "memoryref_isassigned" => pure .memoryrefIsassigned | "memoryrefset!" => pure .memoryrefset
  | "memoryrefunset!" => pure .memoryrefunset | "typeassert" => pure .typeassert
  | "unsafe_memoryrefload" => pure .unsafeMemoryrefload
  | "unsafe_memoryrefstore!" => pure .unsafeMemoryrefstore | "_apply_iterate" => pure .applyIterate
  | "invoke" => pure .invoke | "other" => pure .other
  | s => throw s!"bad builtin kind {s}"

def decodeCallee (j : Json) : Except String Callee := do
  match ← gS j "t" with
  | "i" => return .intrinsic (← gB j "as") (toJI (← gI j "mn")) (toJI (← gI j "mx")) (toJI (← gI j "c")) (← gB j "ll")
  | "b" =>
    let tc ← match ← getK j "tc" with
      | .null => pure none
      | x => pure (some (toJI (← x.getInt?)))
    return .builtin (← decodeBuiltinKind (← gS j "k")) tc
  | "o" => return .other
  | s => throw s!"bad callee {s}"

def decodeArgFacts (j : Json) : Except String (Option ArgFacts) := do
  match j with
  | .null => return none
  | _ =>
    let xs ← (← j.getArr?).toList.mapM Json.getBool?
    let some [a, b, c, d, e] := some xs | throw s!"bad arg facts {j.compress}"
    return some ⟨a, b, c, d, e⟩

partial def decodeSExpr (j : Json) : Except String SExpr := do
  match ← gS j "h" with
  | "meta" => return .metaHead
  | "call" =>
    let c ← getK j "c"
    let args ← (← (← getK c "a").getArr?).toList.mapM decodeArgFacts
    return .call {
      c0 := (← decodeCallee (← getK c "c0")), ftypIntrinsic := (← gB c "fi"),
      fargSSA := (← gB c "fs"), defRecoverable := (← gB c "dr"), c1 := (← decodeCallee (← getK c "c1")),
      nargs := (← gN c "n"), args, retBottom := (← gB c "rb") }
  | "fc" => return .foreigncall (← gB j "sp")
  | "fg" => return .foreignglobal
  | "inv" => return .invoke (← gB j "rb")
  | "=" => return .assign (← gB j "g")
  | "=e" => return .assignExpr (← gB j "g") (← decodeSExpr (← getK j "r"))
  | "copyast" => return .copyast
  | "o" => return .other
  | s => throw s!"bad expr head {s}"

def decodeStmt (j : Json) : Except String Stmt := do
  match ← gS j "k" with
  | "e" => return .expr (← decodeSExpr (← getK j "e"))
  | "g" => return .goto (← gI j "l")
  | "gi" => return .gotoifnot (← gI j "l")
  | "enter" => return .enter
  | "o" => return .other
  | s => throw s!"bad stmt {s}"

def decodeSrc (j : Json) : Except String Src := do
  match ← gS j "s" with
  | "ci" => return .codeInfo (← gN j "c").toUInt16 (← gN j "i").toUInt8
  | "str" => return compressCodeInfo (← gN j "c").toUInt16 (← gN j "i").toUInt8
  | "u8" => return .uint8 (← gN j "b").toUInt8
  | "ir" => return .irCode
  | "opt" => return .optState (← gN j "c").toUInt16 (← gN j "i").toUInt8
  | "other" => return .other
  | s => throw s!"bad src {s}"

def decodeSpecial : String → Except String Special
  | "compilerbarrier" => pure .compilerbarrier | "ifelse" => pure .ifelse
  | "task_result_type" => pure .taskResultType | "none" => pure .none
  | s => throw s!"bad special {s}"

def decodeTerm : String → Except String Terminator
  | "rv" => pure .returnVal | "ru" => pure .returnUndef | "o" => pure .other
  | s => throw s!"bad terminator {s}"

def jiJson (x : JI) : Json := Lean.toJson x.val

/-- A model `Jl` result as an outcome: Julia exceptions by type name, a missing fact as a model
failure. -/
def ofJl {α : Type} (f : α → Outcome) : JuliaLean.Jl α → Outcome
  | .ok a => f a
  | .error .boundsError => .jlErr "BoundsError"
  | .error (.methodError _) => .jlErr "MethodError"
  | .error (.argumentError "fact") => .fail "missing fact"
  | .error e => .fail s!"model error {repr e}"

def u32 (j : Json) : Except String UInt32 := do return (← j.getNat?).toUInt32

def inliningCase (op : String) (args : Array Json) : Except String Outcome := do
  let a (i : Nat) : Except String Json := match args[i]? with
    | some x => pure x | none => throw s!"missing argument {i}"
  let nat (i : Nat) : Except String Nat := do (← a i).getNat?
  let int (i : Nat) : Except String Int := do (← a i).getInt?
  let bool (i : Nat) : Except String Bool := do (← a i).getBool?
  let stmts (i : Nat) : Except String (List Stmt) := do (← (← a i).getArr?).toList.mapM decodeStmt
  let ints (i : Nat) : Except String (List Int) := do (← (← a i).getArr?).toList.mapM Json.getInt?
  match op with
  | "inl.consts" =>
    pure (.nums ([IR_FLAG_NULL, IR_FLAG_INBOUNDS, IR_FLAG_INLINE, IR_FLAG_NOINLINE, IR_FLAG_CONSISTENT,
      IR_FLAG_EFFECT_FREE, IR_FLAG_NOTHROW, IR_FLAG_TERMINATES, IR_FLAG_NOUB, IR_FLAG_NORTCALL,
      IR_FLAG_RESET_SAFE, IR_FLAG_REFINED, IR_FLAG_UNUSED, IR_FLAG_EFIIMO,
      IR_FLAG_INACCESSIBLEMEM_OR_ARGMEM, IR_FLAG_RSIIMO, IR_FLAGS_EFFECTS, IR_FLAGS_REMOVABLE,
      IR_FLAGS_NEEDS_EA].map UInt32.toNat ++
      [JuliaLean.Compiler.NUM_IR_FLAGS, SLOT_ASSIGNEDONCE.toNat,
       MAX_INLINE_COST.toNat, MIN_INLINE_COST.toNat,
       SRC_FLAG_DECLARED_INLINE.toNat, SRC_FLAG_DECLARED_NOINLINE.toNat]))
  | "inl.hasFlag" => pure (.bool (hasFlag (← u32 (← a 0)) (← u32 (← a 1))))
  | "inl.isStmtInline" => pure (.bool (isStmtInline (← u32 (← a 0))))
  | "inl.isStmtNoinline" => pure (.bool (isStmtNoinline (← u32 (← a 0))))
  | "inl.iscallstmt" =>
    let h ← match ← a 0 with | .null => pure none | x => pure (some (← x.getStr?))
    pure (.bool (iscallstmt h))
  | "inl.flagsForEffects" => pure (.nums [(flagsForEffects (← decodeEffectsJson (← a 0))).toNat])
  | "inl.plusSaturate" => pure (.json (jiJson (plusSaturate (toJI (← int 0)) (toJI (← int 1)))))
  | "inl.timesSaturate" => pure (.json (jiJson (timesSaturate (toJI (← int 0)) (toJI (← int 1)))))
  | "inl.clamp" => pure (.nums [(inlineCostClamp (toJI (← int 0))).toNat])
  | "inl.encode" => pure (.nums [(jlEncodeInliningCost (← nat 0).toUInt16).toNat])
  | "inl.decode" => pure (.nums [(jlDecodeInliningCost (← nat 0).toUInt8).toNat])
  | "inl.inliningCost" => pure (.nums [(inliningCost (← decodeSrc (← a 0))).toNat])
  | "inl.isInlineable" => pure (.bool (isInlineable (← decodeSrc (← a 0))))
  | "inl.isDeclaredInline" => pure (ofJl .bool (isDeclaredInline (← decodeSrc (← a 0))))
  | "inl.isDeclaredNoinline" => pure (ofJl .bool (isDeclaredNoinline (← decodeSrc (← a 0))))
  | "inl.setInlineable" => pure (.nums [(setInlineable (← bool 0)).toNat])
  | "inl.srcPolicy" => pure (.bool (srcInliningPolicy (← decodeSrc (← a 0)) (← u32 (← a 1))))
  | "inl.srcPolicyMI" =>
    pure (.bool (srcInliningPolicyMI (← bool 0) (← bool 1) (← bool 2) (← decodeSrc (← a 3))
      (← u32 (← a 4))))
  | "inl.stmtCost" =>
    let s ← decodeStmt (← a 0)
    pure (ofJl (fun x => .json (jiJson x))
      (statementOrBranchCost (← bool 2) (← ints 3) (toJI (← int 4)) s (← int 1)))
  | "inl.stmtCosts" =>
    pure (ofJl (fun (cs, m) => .json (Json.mkObj [("c", Json.arr (cs.map jiJson).toArray), ("m", jiJson m)]))
      (statementCosts (← bool 1) (← ints 2) (toJI (← int 3)) (← stmts 0)))
  | "inl.bodyCost" =>
    pure (ofJl (fun c => .nums [c.toNat])
      (inlineCostModel (← ints 1) (toJI (← int 2)) (toJI (← int 3)) (← stmts 0)))
  | "inl.threshold" =>
    let p ← (← (← a 0).getArr?).toList.mapM Json.getInt?
    let some [th, pen, bonus] := some p | throw "bad params"
    let f ← a 1
    let r : ResultFacts := {
      defIsMethod := (← gB f "dm"), sigIsTuple := (← gB f "st"),
      rtIsBottom := (← gB f "rb"), isDispatchTuple := (← gB f "dt"), tupleRet := (← gB f "tr"),
      moduleIsTop := (← gB f "mt"), name := (← gS f "nm") }
    let params : CostParams := ⟨toJI th, toJI pen, toJI bonus⟩
    pure (ofJl (fun c => .nums [c.toNat])
      (inlineCostModelResult params r (← nat 2).toUInt8 (← ints 3) (← stmts 4)))
  | "inl.constabi" =>
    pure (.bool (isResultConstabiEligible (← bool 0) (← decodeEffectsJson (← a 1)) (← bool 2)))
  | "inl.early" =>
    let f ← a 0
    let x : EarlyFacts := {
      inlining := (← gB f "inl"), typeConst := (← gB f "tc"),
      valInlineable := (← gB f "vi"), fIntrinsic := (← gB f "fi"), pureIntrinsic := (← gB f "pi"),
      inPure := (← gB f "ip"), inEffectFree := (← gB f "ie"), special := (← decodeSpecial (← gS f "sp")),
      nargtypes := (← gN f "na"), arg2Const := (← gB f "a2c"), arg2Symbol := (← gB f "a2s"),
      arg2Conditional := (← gB f "a2cd"), arg2True := (← gB f "a2t"), arg2False := (← gB f "a2f"),
      arg2Bool := (← gB f "a2b"), arg2Task := (← gB f "a2k"), args34Egal := (← gB f "e34") }
    -- Harness normalization: Julia's result object is the same in each pair (see the driver).
    let ieq ← bool 2
    let r := match earlyInlineSpecialCase x (← u32 (← a 1)) with
      | .none_ => "none" | .quotedVal => "quoted" | .arg3 => "arg3"
      | .arg4 => if x.args34Egal then "arg3" else "arg4"
      | .instanceof => if ieq then "quoted" else "instanceof"
    pure (.json (Json.str r))
  | "inl.handleCases" =>
    let sigs ← (← (← a 4).getArr?).toList.mapM Json.getBool?
    let flag ← u32 (← a 6)
    let r := handleCases (← bool 0) (← bool 1) (← nat 2) (← bool 3) sigs
      (← decodeEffectsJson (← a 5)) flag
    -- Harness normalization: a flag update that adds no bit is not observable.
    let r := match r with | .flags f => if f == flag then HandleCasesResult.none_ else r | _ => r
    pure (.json (match r with
      | .single => Json.str "single"
      | .unionSplit h f => Json.arr #[Json.str "us", Json.bool h, Json.bool f]
      | .none_ => Json.str "none"
      | .flags f => Json.arr #[Json.str "flags", Lean.toJson f.toNat]))
  | "inl.inlineConst" =>
    let (b, f) := inlineConstIfInlineable (← bool 0) (← bool 1) (← u32 (← a 2))
    pure (.json (Json.arr #[Json.bool b, Lean.toJson f.toNat]))
  | "inl.linear" => pure (.bool (linearInlineEligible (← nat 0) (← decodeTerm (← gS (← a 1) "t"))))
  | op => throw s!"unknown op {op}"

end InlDiff

/-- The cases of `Compiler/src/tfuncs.jl` (`difftest/compiler/tfuncs.jl`): ops `tf.*`. -/
def tfuncsCase (T : TEnv) (j : Json) : Except String (Outcome × Outcome) := do
  let E := T.E
  let op ← (← getK j "op").getStr?
  let L ← decodeLattice ((getK j "L" >>= Json.getStr?).toOption.getD "typeinf")
  let args ← (← getK j "a").getArr?
  let next ← getNat j "next"
  let exp ← decodeExpected (← getK j "exp")
  let elts (i : Nat) : Except String (List LElt) := do (← args[i]!.getArr?).toList.mapM decodeElt
  let n := fuel
  let got ← match op with
    | "tf.builtin" => do
      let f ← args[0]!.getStr?; let as ← elts 1
      pure (run E next (.elt <$> builtinTfunction n T L f as))
    | "tf.nothrow" => do
      let f ← args[0]!.getStr?; let as ← elts 1; let rt ← decodeElt args[2]!
      pure (run E next (.bool <$> builtinNothrow n T L f as rt))
    | "tf.instanceof" => do
      let t ← decodeElt args[0]!; let astag ← args[1]!.getBool?
      pure (run E next (do
        let (r, a, b, c) ← instanceofTfunc n E t astag
        return .val (← tupleRT n E [r, boolVal a, boolVal b, boolVal c])))
    | op => throw s!"unknown op {op}"
  return (got, exp)

def decodeTns (u : Json) : Except String (List (String × TnInfo)) := do
  let rows ← (← getK u "tns").getArr?
  rows.toList.mapM fun r => do
    let r ← r.getArr?
    let names ← (← r[1]!.getArr?).toList.mapM Json.getStr?
    let const ← (← r[2]!.getArr?).toList.mapM Json.getBool?
    let atomic ← (← r[3]!.getArr?).toList.mapM Json.getBool?
    pure (← r[0]!.getStr?, { names, const, atomic, nUninit := ← r[4]!.getNat? })

/-- The `count_const_size` tables (`ConstLayout`): `dts` rows
`[type, sizeof, isbits, pointerfree, [isptr...], [isconst...]]` and `heap` rows
`[object id, [field or null...]]`. -/
def decodeConstLayout (j : Json) : Except String ConstLayout := do
  let dts ← (← getK j "dts").getArr?
  let dts ← dts.toList.mapM fun r => do
    let r ← r.getArr?
    let bools (k : Nat) : Except String (List Bool) := do (← r[k]!.getArr?).toList.mapM Json.getBool?
    let dt ← decodeVal r[0]!
    let size ← r[1]!.getNat?
    let isbits ← r[2]!.getBool?
    let pointerfree ← r[3]!.getBool?
    let isptr ← bools 4
    let isconst ← bools 5
    pure (dt, ({ size, isbits, pointerfree, isptr, isconst } : DTFacts))
  let heap ← (← getK j "heap").getArr?
  let heap ← heap.toList.mapM fun r => do
    let r ← r.getArr?
    let fs ← (← r[1]!.getArr?).toList.mapM fun f =>
      if f.isNull then pure none else some <$> decodeVal f
    pure (← r[0]!.getNat?, fs)
  return { dts, heap }

def decodeWorlds (j : Json) : Except String Worlds := do
  let a ← j.getArr?
  return (← a[0]!.getNat?, ← a[1]!.getNat?)

/-- One `InferenceCache` entry: `{"mi", "loc", "pw", "cw", "rw", "at", "ov", "tomb"}`. -/
def decodeConstpropEntry (j : Json) : Except String ConstpropEntry := do
  let ov ← match ← getK j "ov" with
    | .null => pure none
    | a => some <$> (← a.getArr?).toList.mapM Json.getBool?
  return { mi := (← getNat j "mi"), isLocal := (← getBool j "loc"),
           proofWorlds := (← decodeWorlds (← getK j "pw")), cacheWorld := (← getNat j "cw"),
           validWorlds := (← decodeWorlds (← getK j "rw")),
           argtypes := (← (← (← getK j "at").getArr?).toList.mapM decodeElt),
           overriddenByConst := ov, tombstone := (← getBool j "tomb") }

/-- `cr.rehit`: the key `const_prop_call` builds from `given` and `cache_argtypes`, its
`overridden_by_const` flags, and the lookup of that key in a cache holding only its own entry, as
`found + 2 * missing + 3 * (found at another position) + 4 * (flags as bits)`. -/
def rehitCode (ops : TmeetOps) (n : Nat) (E : CEnv) (L : Lattice) (given cacheArgtypes : List LElt)
    (w : Nat) : CM Int := do
  let key ← matchingCacheArgtypesSimple ops n E L given cacheArgtypes
  let ov ← overriddenByConstFlags n E key cacheArgtypes
  let entry : ConstpropEntry :=
    { mi := 1, isLocal := false, proofWorlds := (0, 0), cacheWorld := w, validWorlds := (w, w),
      argtypes := key, overriddenByConst := some ov, tombstone := false }
  let code : Int := match ← constpropCacheLookup n E L 1 true key [entry] w with
    | .found 1 => 1
    | .found _ => 3
    | .nothing_ => 0
    | .missing_ => 2
  let bits : Int := (ov.zipIdx.map fun (b, i) => if b then (2 : Int) ^ i else 0).sum
  return code + 4 * bits

/-- The cases of `Compiler/src/inferenceresult.jl`, the result-caching decisions of
`Compiler/src/typeinfer.jl` and `count_const_size` (`difftest/compiler/cacheresult.jl`). -/
def cacheresultCase (T : TEnv) (j : Json) : Except String (Outcome × Outcome) := do
  let E := T.E
  let op ← (← getK j "op").getStr?
  let L ← decodeLattice ((getK j "L" >>= Json.getStr?).toOption.getD "typeinf")
  let args ← (← getK j "a").getArr?
  let next ← getNat j "next"
  let exp ← decodeExpected (← getK j "exp")
  let elts (i : Nat) : Except String (List LElt) := do (← args[i]!.getArr?).toList.mapM decodeElt
  let bool (i : Nat) : Except String Bool := args[i]!.getBool?
  let nat (i : Nat) : Except String Nat := args[i]!.getNat?
  let n := fuel
  let ops := tfuncTmeetOps n T
  let eltList (xs : List LElt) : Outcome := .list (xs.map Outcome.elt)
  let got ← match op with
    | "cr.mostGeneral" => do
      let nargs ← if args[0]!.isNull then pure none else some <$> nat 0
      let spec ← decodeVal args[1]!
      pure (run E next (eltList <$> mostGeneralArgtypes n E nargs spec))
    | "cr.nospecInfer" => do
      let flag ← bool 0; let mask ← nat 1; let nargs ← nat 2
      let a ← elts 3; let c ← elts 4
      pure (run E next (eltList <$> getNospecializeinferArgtypes flag mask nargs a c))
    | "cr.matchSimple" => do
      let a ← elts 0; let c ← elts 1
      pure (run E next (eltList <$> matchingCacheArgtypesSimple ops n E L a c))
    | "cr.rehit" => do
      let a ← elts 0; let c ← elts 1; let w ← nat 2
      pure (run E next (longOut <$> rehitCode ops n E L a c w))
    | "cr.isArgtypeMatch" => do
      let a ← decodeElt args[0]!; let c ← decodeElt args[1]!; let o ← bool 2
      pure (run E next (.bool <$> isArgtypeMatch n E L a c o))
    | "cr.vaProcess" => do
      let a ← elts 0; let nargs ← nat 1; let isva ← bool 2
      pure (run E next (eltList <$> vaProcessArgtypes n E L a nargs isva))
    | "cr.lookup" => do
      let mi ← nat 0; let miVa ← bool 1; let given ← elts 2
      let cache ← (← args[3]!.getArr?).toList.mapM decodeConstpropEntry
      let world ← nat 4
      pure (run E next ((fun
        | .found k => longOut k
        | .nothing_ => longOut 0
        | .missing_ => longOut (-1)) <$> constpropCacheLookup n E L mi miVa given cache world))
    | "cr.countConstSize" => do
      let x ← decodeVal args[0]!; let cs ← bool 1; let C ← decodeConstLayout args[2]!
      pure (run E next ((fun k => longOut k) <$> countConstSize n E C x cs))
    | "cr.isInlineableConstant" => do
      let x ← decodeVal args[0]!; let C ← decodeConstLayout args[1]!
      pure (run E next (.bool <$> isInlineableConstant n E C x))
    | "cr.constabi" => do
      let r ← decodeElt args[0]!; let eff := decodeEffects (← nat 1).toUInt32
      let C ← decodeConstLayout args[2]!
      let md ← if args[3]!.isNull then pure none else some <$> bool 3
      pure (run E next (.bool <$> match md with
        | none => isResultConstabiEligible n E C r eff
        | some d => resultIsConstabi n E C d r eff))
    | "cr.discard" => do
      let d ← bool 0; let g ← bool 1; let cs ← bool 2; let cost ← nat 3
      pure (.bool (discardOptimizedResult d g (fun _ => cs) cost))
    | "cr.compress" => do
      let isM ← bool 0; let d ← bool 1; let inl ← bool 2; let own ← bool 3; let g ← bool 4
      let c ← bool 5; let cs ← bool 6; let drops ← bool 7
      pure (longOut (match maybeCompressCodeinfo isM d inl own g c (fun _ => cs) (fun _ => drops) with
        | .nothing_ => 0 | .codeinfo => 1 | .compressed => 2))
    | op => throw s!"unknown op {op}"
  return (got, exp)

/-! ## `Compiler/src/abstractinterpretation.jl` (`difftest/compiler/abstractinterpretation.jl`) -/

/-- A `VarState` is `[typ, ssadef, undef]`. -/
def decodeVarState (j : Json) : Except String VarState := do
  let a ← j.getArr?
  return ⟨← decodeElt a[0]!, ← a[1]!.getInt?, ← a[2]!.getBool?⟩

def varStateOut (v : VarState) : Outcome := .list [.elt v.typ, longOut v.ssadef, .bool v.undef]

/-- An operand is `["s", n]` (slot), `["v", n]` (SSA value), `["a", n]` (argument) or `null`. -/
def decodeSlotExpr (j : Json) : Except String SlotExpr := do
  if j.isNull then return .other
  let a ← j.getArr?
  let n ← a[1]!.getNat?
  match ← a[0]!.getStr? with
  | "s" => return .slot n
  | "v" => return .ssa n
  | "a" => return .arg n
  | k => throw s!"bad operand {k}"

/-- A statement is `["=", slot, operand]`, `["new", slot]`, `["e", operand]` or `null`. -/
def decodeSlotStmt (j : Json) : Except String SlotStmt := do
  if j.isNull then return .other
  let a ← j.getArr?
  match ← a[0]!.getStr? with
  | "=" => return .assign (← a[1]!.getNat?) (← decodeSlotExpr a[2]!)
  | "new" => return .newvar (← a[1]!.getNat?)
  | "e" => return .val (← decodeSlotExpr a[1]!)
  | k => throw s!"bad statement {k}"

def absintCase (T : TEnv) (j : Json) : Except String (Outcome × Outcome) := do
  let E := T.E
  let op ← (← getK j "op").getStr?
  let L ← decodeLattice ((getK j "L" >>= Json.getStr?).toOption.getD "typeinf")
  let args ← (← getK j "a").getArr?
  let next ← getNat j "next"
  let exp ← decodeExpected (← getK j "exp")
  let list {α} (i : Nat) (f : Json → Except String α) : Except String (List α) := do
    (← args[i]!.getArr?).toList.mapM f
  let opt {α} (i : Nat) (f : Json → Except String α) : Except String (Option α) :=
    if args[i]!.isNull then pure none else some <$> f args[i]!
  let elt (i : Nat) : Except String LElt := decodeElt args[i]!
  let elts (i : Nat) := list i decodeElt
  let vt (i : Nat) := list i decodeVarState
  let nats (i : Nat) := list i Json.getNat?
  let ints (i : Nat) := list i Json.getInt?
  let bool (i : Nat) : Except String Bool := args[i]!.getBool?
  let nat (i : Nat) : Except String Nat := args[i]!.getNat?
  let int (i : Nat) : Except String Int := args[i]!.getInt?
  let optInt (i : Nat) := list i fun x => if x.isNull then pure none else some <$> x.getInt?
  let n := fuel
  let ops := tfuncTmeetOps n T
  let vtOut (v : List VarState) : Outcome := .list (v.map varStateOut)
  let natsOut (v : List Nat) : Outcome := .list (v.map fun (k : Nat) => longOut k)
  let cond (c : Option ConditionalTypes) : Outcome := match c with
    | none => .none_
    | some c => .list [.elt c.thentype, .elt c.elsetype]
  let refOut (r : Option StateRefinement) : Outcome := match r with
    | none => .none_
    | some r => .list [longOut r.slot, .elt r.newtyp, .bool r.undef]
  let info (i : Nat) : Except String BestguessInfo := do
    let a ← args[i]!.getArr?
    return ⟨← decodeElt a[0]!, ← a[1]!.getNat?, ← (← a[2]!.getArr?).toList.mapM decodeElt,
      ← (← a[3]!.getArr?).toList.mapM decodeVarState⟩
  let natOut (r : Option Nat) : Outcome := match r with
    | none => .none_
    | some k => longOut k
  let got ← match op with
    | "ai.propagate" => do
      let r ← elt 0; let c ← elt 1
      pure (run E next (.elt <$> propagateConditional r c))
    | "ai.canPropagate" => do
      let r ← elt 0; let a ← elts 1
      pure (run E next (.bool <$> canPropagateConditional r a))
    | "ai.argtypeByIndex" => do
      let a ← elts 0; let i ← nat 1
      pure (run E next (.elt <$> argtypeByIndex a i))
    | "ai.argtypeTail" => do
      let a ← elts 0; let i ← nat 1
      pure (run E next ((fun l => .list (l.map Outcome.elt)) <$> argtypeTail a i))
    | "ai.condArgtype" => do
      let r ← elt 0; let sig ← decodeVal args[1]!; let a ← elts 2; let i ← nat 3
      pure (run E next (.elt <$> conditionalArgtype ops n E L r sig a i))
    | "ai.fromInter" => do
      let r ← elt 0; let slots ← opt 1 fun _ => optInt 1
      let a ← elts 2
      let info ← if args[3]!.isNull then do pure (CondInfo.refined (← elts 5) (← elts 6))
        else CondInfo.sig <$> decodeVal args[3]!
      let v ← vt 4
      pure (run E next (.elt <$> fromInterconditional ops n E L r slots a info v))
    | "ai.fromAlias" => do
      let r ← elt 0; let slots ← opt 1 fun _ => optInt 1
      let a ← elts 2; let v ← vt 3
      pure (run E next (.elt <$> fromIntermustalias n E L r slots a v))
    | "ai.isaCond" => do
      let x ← elt 0; let t ← elt 1; let m ← int 2; let r ← opt 3 decodeElt
      pure (run E next (cond <$> match r with
        | none => isaCondition n E x t m
        | some r => isaConditionRt n E x t m r))
    | "ai.egalCond" => do
      let c ← decodeVal args[0]!; let x ← elt 1; let m ← int 2; let r ← opt 3 decodeElt
      pure (run E next ((cond ∘ some) <$> match r with
        | none => egalCondition n E c x m
        | some r => egalConditionRt n E c x m r))
    | "ai.aliasCond" => do
      let a ← elt 0; let t ← elt 1; let e ← elt 2
      pure (run E next (.elt <$> formMustaliasConditional n E a t e))
    | "ai.builtin" => do
      let f ← args[0]!.getStr?; let r ← elt 1; let a ← elts 2; let slots ← optInt 3
      let v ← vt 4; let m ← int 5
      pure (run E next (.elt <$> builtinConditional n E L f r a slots v m))
    | "ai.widenStale" => do
      let t ← elt 0; let v ← opt 1 fun _ => vt 1
      pure (run E next (.elt <$> widenStaleSlotwrapper t v))
    | "ai.condChange" => do
      let v ← vt 0; let c ← elt 1; let b ← bool 2
      pure (run E next (refOut <$> conditionalChange n E L v c b))
    | "ai.condObject" => do
      let v ← vt 0; let c ← elt 1; let k ← int 2; let b ← bool 3
      pure (run E next ((refOut ∘ some) <$> conditionObjectChange v c k b))
    | "ai.applyRefinement" => do
      let k ← nat 0; let t ← elt 1; let v ← vt 2; let c ← opt 3 Json.getNat?; let al ← nats 4
      pure (run E next (vtOut <$> applyRefinement n E L k t v c al))
    | "ai.propagateAliased" => do
      let v ← vt 0; let c ← elt 1; let b ← bool 2; let al ← nats 3
      pure (run E next (vtOut <$> propagateAliasedCondition n E L v c b al))
    | "ai.updateBbstate" => do
      let e ← opt 0 fun _ => do return (← vt 0, ← nats 1)
      let s ← bool 2; let v ← vt 3; let al ← nats 4; let s' ← bool 5; let pc ← nat 6
      pure (run E next ((fun (st, c) => .list [.bool c, .bool st.sawLatestworld,
        match st.entry with
        | none => .none_
        | some (v, al) => .list [vtOut v, natsOut al]]) <$>
          updateBbstate n E (tmerge n E) L ⟨e, s⟩ v al s' pc))
    | "ai.boolRt" => do
      let r ← elt 0; let i ← info 1
      pure (run E next (.elt <$> boolRtToConditional n E L r i))
    | "ai.widenreturn" => do
      let r ← elt 0; let i ← info 1
      pure (run E next (.elt <$> widenreturnNative n E r i))
    | "ai.clearAliases" => do
      let al ← nats 0; let k ← nat 1
      pure (natsOut (clearSlotAliases al k))
    | "ai.intersectAliases" => do
      let a ← nats 0; let b ← nats 1
      let (r, c) := intersectAliasTables a b
      pure (.list [natsOut r, .bool c])
    | "ai.updateAliases" => do
      let al ← nats 0; let code ← list 1 decodeSlotStmt; let d ← ints 2; let bb ← nat 3; let pc ← nat 4
      pure (run E next (do natsOut <$> updateAliasTable al (← jlIndex code pc) code d bb pc))
    | "ai.slots" => do
      let code ← list 0 decodeSlotStmt
      let uses ← list 1 fun x => do (← x.getArr?).toList.mapM Json.getNat?
      let blocks ← list 2 fun x => do
        let a ← x.getArr?
        let e ← if a[2]!.isNull then pure none
          else some <$> (← a[2]!.getArr?).toList.mapM Json.getInt?
        return (← a[0]!.getNat?, ← a[1]!.getNat?, e)
      let sv : SlotView := ⟨code, uses, blocks, ← nat 3⟩
      let q ← args[4]!.getArr?
      match ← q[0]!.getStr? with
      | "before" => do
        let s ← q[1]!.getNat?; let pc ← q[2]!.getNat?
        pure (run E next (longOut <$> slotSsadefBefore sv s pc))
      | "sources" => do
        let a ← decodeSlotExpr q[1]!
        pure (run E next ((fun l => .list (l.map fun (s, d) =>
          .list [longOut s, match d with | none => .none_ | some d => longOut d])) <$>
            slotSources sv a))
      | "holds" => do
        let a ← decodeSlotExpr q[1]!; let s ← q[2]!.getNat?; let d ← q[3]!.getInt?
        pure (run E next (.bool <$> holdsSlotValue a s d sv))
      | "def" => do
        let a ← decodeSlotExpr q[1]!
        let d ← if q[2]!.isNull then pure none
          else some <$> (← q[2]!.getArr?).toList.mapM Json.getInt?
        pure (run E next (natOut <$> ssaDefSlot a d sv))
      | "constrained" => do
        let s ← q[1]!.getNat?; let d ← q[2]!.getInt?
        let fargs ← (← q[3]!.getArr?).toList.mapM decodeSlotExpr
        pure (run E next (natOut <$> findConstrainedArg s d sv fargs 1))
      | k => throw s!"unknown slot query {k}"
    | "ai.recursed" => do
      let frames ← list 0 fun x => do
        let a ← x.getArr?
        return (⟨← a[0]!.getNat?, ← a[1]!.getNat?, none, ← a[2]!.getBool?⟩ : FrameView)
      let mi ← nat 1; let m ← nat 2; let c ← bool 3; let l ← bool 4
      pure (.list [.bool (isConstpropEdgeRecursed mi frames),
        .bool (isConstpropMethodRecursed m frames), .bool (isConstpropRecursed c l mi m frames),
        .list ((frames.zip (frames.drop 1)).map fun (a, b) => .bool (matchesSv a b))])
    | "ai.rettypeHeuristic" => do
      let r ← elt 0; let c ← bool 1; let u ← bool 2; let t ← bool 3; let f ← bool 4
      pure (.bool (constPropRettypeHeuristic r c u t f))
    | "ai.collectLimitations" => do
      let t ← elt 0; let lim ← nats 1
      let (t, lim) := collectLimitations t lim
      pure (.list [.elt t, natsOut (lim.mergeSort (· ≤ ·))])
    | op => throw s!"unknown op {op}"
  return (got, exp)

/-- The exception type of an error thrown by the C models, whose messages are Julia's. Failures of
the model itself (an exhausted budget, an unknown name) stay failures. -/
def classifyC (msg : String) : Outcome :=
  let internal := ["recursion budget", "unknown type name", "unreachable", "invalid ", "no recorded",
    "unrepresentable", "uninitialized"]
  if internal.any (msg.startsWith ·) || (msg.splitOn "assertion").length > 1 then .fail msg
  else if msg.startsWith "TypeError" then .jlErr "TypeError" else .jlErr "ErrorException"

/-- The type-system cases of `difftest/compiler/subtype.jl` (`src/subtype.c`, `src/jltypes.c`). -/
def subtypeCase (E : CEnv) (n : Nat) (op : String) (args : Array Json) (next : Nat) :
    Except String Outcome := do
  let T := E.types
  let a ← decodeVal args[0]!
  let b ← if h : 1 < args.size then decodeVal args[1] else pure .bottom
  let go (m : CM Outcome) : Outcome := match m.run next with
    | .ok (o, _) => o
    | .error e => classifyC e
  match op with
  | "ty.sub" => pure (go (.bool <$> jlSubtype n T a b))
  | "ty.eq" => pure (go (.bool <$> jlTypesEqual n T a b))
  | "ty.isect" => pure (go (.val <$> jlTypeIntersection n T a b))
  | "ty.empty" => pure (go (.bool <$> jlHasEmptyIntersection n T a b))
  | "ty.msp" => pure (go (.bool <$> jlTypeMorespecific n T a b))
  | "ty.isa" => pure (go (.bool <$> jlIsa n T a b))
  | "ty.egal" => pure (go (.bool <$> egal n T a b))
  | "ty.uneq" => pure (go (.bool <$> jlObviouslyUnequal n T a b))
  | "ty.obv" => pure (go (.optBool <$> jlObviousSubtype n T a b))
  | "ty.free" => pure (go (pure (.bool a.hasFreeTypevars)))
  | "ty.has" => pure (go (pure (.bool (a.hasTypevar b))))
  | "ty.union" => pure (go (.val <$> typeUnion n T (subOps n T) [a, b]))
  | "ty.where" => pure (go (.val <$> typeUnionall n T (subOps n T) a b))
  | "ty.inst" => pure (go (.val <$> instantiateUnionall n T (subOps n T) a b))
  | op => throw s!"unknown op {op}"

/-- The method-table cases of `difftest/compiler/methodmatch.jl` (`src/gf.c`, `src/typemap.c`): insert
the signatures `ms` in order, then ask for the matches of `args[0]`. A method is written as its
position in `ms`. The static parameters of a match are not compared: the model does not solve them. -/
def methodCase (E : CEnv) (n : Nat) (j : Json) (next : Nat) : Except String Outcome := do
  let T := E.types
  let sigs ← (← (← getK j "ms").getArr?).toList.mapM decodeVal
  let q ← decodeVal (← (← getK j "a").getArr?)[0]!
  let lim ← (← getK j "lim").getInt?
  let amb ← getBool j "amb"
  let op ← (← getK j "op").getStr?
  let ops := gfOps n T
  let run : CM Outcome := do
    let mut mt : MethodTable := {}
    for sig in sigs do
      mt ← jlMethodTableInsert n T ops mt { sig := sig }
    let matchOut (m : MethodMatch) : List Outcome :=
      [.val m.specTypes, .val (.long m.method.uid), .bool m.fullyCovers]
    match op with
    | "gf.invoke" =>
      match (← jlGfInvokeLookupWorlds n T ops q mt mt.worldCounter 0 worldMax).1 with
      | some m => return .list (matchOut m)
      | none => return .none_
    | _ =>
      let (ms?, _, _, ambig) ← jlMatchingMethods n T ops q mt lim amb mt.worldCounter 0 worldMax
      match ms? with
      | some ms => return .list (.bool ambig :: (ms.map matchOut).flatten)
      | none => return .none_
  match run.run next with
  | .ok (o, _) => return o
  | .error e => return classifyC e

/-- The typemap cases of `difftest/compiler/typemap.jl` (`src/typemap.c`): insert the entries `es` in
order, then do one lookup. An entry is written as its position in `es`, from 1. -/
def typemapCase (E : CEnv) (n : Nat) (j : Json) (next : Nat) : Except String Outcome := do
  let T := withBuiltinTypes E.types
  let es ← (← (← getK j "es").getArr?).toList.mapM fun e => do
    return (← decodeVal (← getK e "sig"), ← (← (← getK e "g").getArr?).toList.mapM decodeVal,
      ← getNat e "lo", ← getNat e "hi")
  let q ← decodeVal (← (← getK j "a").getArr?)[0]!
  let args ← (← (← getK j "args").getArr?).toList.mapM decodeVal
  let offs ← getNat j "offs"
  let world ← getNat j "w"
  let bottom ← getBool j "bs"
  let emptinessOnly ← getBool j "eo"
  let op ← (← getK j "op").getStr?
  let ops := gfOps n T
  let run : CM Outcome := do
    let mut map : Typemap := .entries []
    let mut i := 0
    for (sig, guards, lo, hi) in es do
      i := i + 1
      map ← jlTypemapInsert n T ops map (← jlTypemapAlloc T sig guards i lo hi) offs
    let found : Option TypemapEntry → Outcome
      | some e => .val (.long e.func)
      | none => .none_
    match op with
    | "tm.exact" =>
      return found (← jlTypemapAssocExact n T ops map args[0]! (args.drop 1) args.length offs world)
    | "tm.isect" =>
      let closure : TypemapIntersectionEnv :=
        { type := q, va := sigVarargType q, minValid := world, maxValid := world, emptinessOnly }
      let (_, _, out) ← jlTypemapIntersectionVisitor n T ops map offs closure ([] : List Outcome)
        fun e c st => do
          let c' ← if bottom then typemapBottomSearch n T ops e c else pure c
          return (true, c', .bool c.issubty :: .val (.long e.func) :: st)
      return .list out.reverse
    | _ => return found (← jlTypemapAssocByType n T ops map { types := q, world } offs (op == "tm.sub")).1
  match run.run next with
  | .ok (o, _) => return o
  | .error e => return classifyC e

/-- The cases of `difftest/compiler/methodseq.jl`: a sequence of steps on one method table and the
compiled code that depends on it (`src/gf.c`). A lookup prints its result. Each insertion and
deletion prints the state of every method, `CodeInstance` and `MethodInstance`. Methods and
instances are written as their position in order of creation, and worlds as the number of changes
to the table so far. -/
def methodSeqCase (E : CEnv) (n : Nat) (j : Json) (next : Nat) : Except String Outcome := do
  let T := E.types
  let ops := gfOps n T
  let nat (j : Json) (k : String) : Except String Nat := do (← getK j k).getNat?
  let world (w : Nat) : Json := if w == worldMax then Json.str "max" else Lean.toJson (w - 1)
  let bad {α : Type} (e : Except String α) : CM α := match e with
    | .ok a => pure a
    | .error e => throw s!"unmodelled: {e}"
  let edge (e : Json) : Except String (List CallEdge) := do
    let ty (k : String) := do decodeVal (← getK e k)
    match ← (← getK e "k").getStr? with
    | "ambig" => return [.possiblyAmbiguous]
    | "count" => return [.count (← (← getK e "n").getInt?), .sig (← ty "s")]
    | "invoke" => return [.sig (← ty "s"), .mi (← nat e "i")]
    | "missing" => return [.sig (← ty "s"), .table]
    | "mi" => return [.mi (← nat e "i")]
    | "ci" => return [.ci (← nat e "i")]
    | k => throw s!"unknown edge {k}"
  let steps ← (← getK j "steps").getArr?
  let run : CM Outcome := do
    let mut mt : MethodTable := {}
    let mut st : InvState := {}
    let mut out : Array Json := #[]
    for s in steps do
      let kind ← bad do (← getK s "t").getStr?
      match kind with
      | "look" =>
        let q ← bad do decodeVal (← getK s "q")
        let lim ← bad do (← getK s "lim").getInt?
        let amb ← bad (getBool s "amb")
        let w ← bad (nat s "w")
        let ((ms?, lo, hi, ambig), st') ← matchingMethodsCaching n T ops mt st q lim amb (w + 1)
          (← bad (getBool s "dt"))
        st := st'
        out := out.push <| match ms? with
          | none => Json.arr #[Json.null, world lo, world hi]
          | some ms => Json.arr <| #[Json.bool ambig, world lo, world hi] ++
              (ms.map fun m => Lean.toJson [m.method.uid, if m.fullyCovers then 1 else 0]).toArray
        out := out.push (Lean.toJson (st.mis.map (·.dispatchStatus)))
      | "caller" =>
        let mis ← bad do (← (← getK s "mis").getArr?).toList.mapM fun m => do
          let uid ← (← getK m "m").getInt?
          return ({ method := if uid < 0 then none else some uid.toNat
                    defSig := ← decodeVal (← getK m "d"), specTypes := ← decodeVal (← getK m "s")
                    dispatchStatus := ← nat m "st" } : MethInst)
        let edges ← bad do return (← (← (← getK s "edges").getArr?).toList.mapM edge).flatten
        let mi ← bad (nat s "mi")
        let ci := st.cis.size
        st := { st with mis := st.mis ++ mis.toArray, cis := st.cis.push { mi := mi, edges := edges } }
        st := storeBackedges st ci edges
      | "latest" =>
        let mi ← bad (nat s "mi")
        st := { st with mis := st.mis.modify mi fun m => { m with dispatchStatus := methodSigLatestOnly } }
      | _ =>
        if kind == "def" then
          let sig ← bad do decodeVal (← getK s "sig")
          (mt, st) ← insertInvalidating n T ops mt st { sig := sig }
        else
          let m ← bad (nat s "m")
          (mt, st) ← disableInvalidating n T ops mt st mt.methods[m]!
        out := out.push <| Json.arr #[
          Json.arr (mt.methods.map fun m => Lean.toJson (m.dispatchStatus :: m.interferences)),
          Json.arr (st.cis.map fun c => world c.maxWorld),
          Lean.toJson (st.mis.map (·.dispatchStatus))]
    return .json (Json.arr out)
  match run.run next with
  | .ok (o, _) => return o
  | .error e => return classifyC e

/-- The cases of `difftest/compiler/dispatchcache.jl` (the dispatch caches of `src/gf.c`).
`gc.sig` compares the signature of `jl_normalize_to_compilable_sig` and what `jl_isa_compileable_sig`
says of it; `gc.ok` only the latter, for any signature. `gc.seq` inserts methods, then deletes methods
and makes calls in order. Each call gives the method that the cached lookup finds, the one that the
uncached lookup finds, and the entry that serves the call afterwards. -/
def cacheCase (E : CEnv) (n : Nat) (j : Json) (next : Nat) : Except String Outcome := do
  let T := withBuiltinTypes E.types
  let ops := gfOps n T
  let op ← (← getK j "op").getStr?
  let go (run : CM Outcome) : Except String Outcome :=
    match run.run next with
    | .ok (o, _) => return o
    | .error e => return classifyC e
  if op == "gc.seq" then
    let sigs ← (← (← getK j "ms").getArr?).toList.mapM decodeVal
    let steps ← (← (← getK j "st").getArr?).toList.mapM fun st => do
      if hasK st "del" then return (Sum.inl (← getNat st "del") : Nat ⊕ (Val × Val × Bool))
      return .inr (← decodeVal (← getK st "tt"), ← decodeVal (← getK st "cs"), ← getBool st "sh")
    let uid (m? : Option Nat) : Outcome := match m? with
      | some m => .val (.long m)
      | none => .none_
    go do
      let mut mt : MethodTable := {}
      for sig in sigs do
        mt ← jlMethodTableInsert n T ops mt { sig := sig }
      let mut c : GfCache.Cache := { mt, offs := 1 }
      let mut out : List Outcome := []
      for st in steps do
        match st with
        | .inl i => c ← GfCache.deleteMethod n c i
        | .inr (tt, cs, shares) =>
          let world := c.mt.worldCounter
          let (found, c') ← GfCache.jlMtAssocByType n T ops c tt world
          let (direct, lo, hi) ← jlGfInvokeLookupWorlds n T ops tt c.mt world 0 worldMax
          c := c'
          out := out ++ [uid found, uid (direct.map (·.method.uid))]
          if let some m := found then
            if shares && !c.origOnly.contains (m, cs) then
              c ← GfCache.recacheMethod n T ops c tt m world lo hi cs cs
            match ← GfCache.mtFindCacheEntry n T ops c tt world with
            | some e => out := out ++ [uid e.func, .val e.sig, .val (.long e.guardsigs.length),
                .bool (e.maxWorld == worldMax)]
            | none => out := out ++ [.none_]
      return .list out
  else
    let sig ← decodeVal (← getK j "sig")
    let nargs ← getNat j "nargs"
    let isva ← getBool j "isva"
    let noSpec ← getNat j "nosp"
    let calledMask ← getNat j "called"
    let maxVarargs ← getNat j "maxva"
    let info := GfCache.MethodInfo.mk sig nargs isva noSpec calledMask maxVarargs
    let env ← (← (← getK j "env").getArr?).toList.mapM fun e => do
      if hasK e "tv" then return GfCache.SParam.undetermined (← decodeVal (← getK e "tv"))
      return .value (← decodeVal (← getK e "v"))
    let heuristic ← getBool j "heur"
    let tt ← decodeVal (← (← getK j "a").getArr?)[0]!
    go do
      if op == "gc.ok" then
        return .bool (← GfCache.jlIsaCompileableSig n T ops tt env info heuristic)
      let params? ← GfCache.jlCompilationSig n T ops tt.params env info
      let res := match params? with
        | some ps => Val.datatype tupleName ps
        | none => tt
      return .list [.val res, .bool (← GfCache.jlIsaCompileableSig n T ops res env info heuristic)]

/-- Replace the parameters of the DataTypes in `got` by those of `exp` where the type cache may have
returned an older type: `typekey_eq` (src/jltypes.c) accepts parameters that are `==` but not egal,
except for `Type{T}` in a `Tuple`. Which type is older depends on the history of the process, which
the model does not have. -/
partial def adoptCached (T : Types) (next : Nat) (got exp : Val) : Val :=
  let go := adoptCached T next
  let eqv (tuple : Bool) (a b : Val) : Bool :=
    !(tuple && (a.isSomeType || b.isSomeType)) && a.isType && b.isType &&
    match (do if ← typeEqualityIsIdentity fuel T a b then pure false else jlTypesEqual fuel T a b : CM Bool).run next with
    | .ok (r, _) => r
    | .error _ => false
  match got, exp with
  | .datatype n ps, .datatype m qs =>
    if n != m || ps.length != qs.length then got
    else .datatype n ((ps.zip qs).map fun (a, b) =>
      let a := go a b
      if (alphaEqS [] a b).isSome || !eqv (n == "Core.Tuple") a b then a else b)
  | .union a b, .union c d => .union (go a c) (go b d)
  | .unionall i n lb ub body, .unionall _ _ lb' ub' body' =>
    .unionall i n (go lb lb') (go ub ub') (go body body')
  | .typevar i n lb ub, .typevar _ _ lb' ub' => .typevar i n (go lb lb') (go ub ub')
  | .typeeq a, .typeeq b => .typeeq (go a b)
  | .vararg (some a) n, .vararg (some b) _ => .vararg (some (go a b)) n
  | _, _ => got

/-- Run one case. -/
def runCase (E : CEnv) (j : Json) : Except String (Outcome × Outcome) := do
  let op ← (← getK j "op").getStr?
  let L ← decodeLattice ((getK j "L" >>= Json.getStr?).toOption.getD "typeinf")
  let args ← (← getK j "a").getArr?
  let next ← getNat j "next"
  let exp ← decodeExpected (← getK j "exp")
  let elt (i : Nat) : Except String LElt := decodeElt args[i]!
  let val (i : Nat) : Except String Val := decodeVal args[i]!
  let n := fuel
  let got ← match op with
    | "sqsub" => do let a ← elt 0; let b ← elt 1; pure (run E next (.bool <$> sqsub n E L a b))
    | "sqsubStrict" => do
      let a ← elt 0; let b ← elt 1; pure (run E next (.bool <$> sqsubStrict n E L a b))
    | "sqsubStrictNe" => do
      let a ← elt 0; let b ← elt 1; pure (run E next (.bool <$> sqsubStrictNe n E L a b))
    | "isLatticeEqual" => do
      let a ← elt 0; let b ← elt 1; pure (run E next (.bool <$> isLatticeEqual n E L a b))
    | "tmeet" => do
      let a ← elt 0; let t ← val 1
      pure (run E next (.elt <$> tmeet tmeetOpsUnmodelled n E L a t))
    | "widenconst" => do let a ← elt 0; pure (run E next (.val <$> widenconst n E a))
    | "widenconstSplit" => do let a ← elt 0; pure (run E next (.val <$> widenconstSplit n E a))
    | "widenconditional" => do let a ← elt 0; pure (run E next (.elt <$> widenconditional a))
    | "widenwrappedconditional" => do
      let a ← elt 0; pure (run E next (.elt <$> widenwrappedconditional a))
    | "widenslotwrapper" => do let a ← elt 0; pure (run E next (.elt <$> widenslotwrapper a))
    | "widenmustalias" => do let a ← elt 0; pure (run E next (.elt <$> widenmustalias a))
    | "widenwrappedmustalias" => do
      let a ← elt 0; pure (run E next (.elt <$> widenwrappedmustalias a))
    | "hasNontrivialExtendedInfo" => do
      let a ← elt 0; pure (run E next (.bool <$> hasNontrivialExtendedInfo n E L a))
    | "isConstPropProfitableArg" => do
      let a ← elt 0; pure (run E next (.bool <$> isConstPropProfitableArg E L a))
    | "isForwardableArgtype" => do
      let a ← elt 0; pure (run E next (pure (.bool (isForwardableArgtype L a))))
    | "isValidLattice" => do let a ← elt 0; pure (run E next (pure (.bool (isValidLattice L a))))
    | "isLatticeBool" => do let a ← elt 0; pure (run E next (.bool <$> isLatticeBool n E L a))
    | "maybeExtractConstBool" => do
      let a ← elt 0; pure (run E next (pure (.optBool (maybeExtractConstBool a))))
    | "isalreadyconst" => do let a ← elt 0; pure (run E next (.bool <$> isalreadyconst n E a))
    | "widenlattice" => do let a ← elt 0; pure (run E next (.elt <$> widenlatticeElt n E L a))
    | "narrowMustalias" => do
      let a ← elt 0; let b ← elt 1; pure (run E next (.elt <$> narrowMustalias n E L a b))
    | "narrowLimitedTyp" => do
      let a ← elt 0; let b ← elt 1; pure (run E next (.elt <$> narrowLimitedTyp a b))
    | "validAsLattice" => do
      let t ← val 0; let astag ← args[1]!.getBool?
      pure (run E next (.bool <$> validAsLattice n E t astag))
    | "isconstType" => do let t ← val 0; pure (run E next (pure (.bool (isconstType t))))
    | op =>
      if op.startsWith "eff." then effectsCase op args
      else if op.startsWith "ty." then subtypeCase E fuel op args next
      else if op.startsWith "gf." then methodCase E fuel j next
      else if op.startsWith "tm." then typemapCase E fuel j next
      else if op.startsWith "gc." then cacheCase E fuel j next
      else if op == "gfs.seq" then methodSeqCase E fuel j next
      else if op.startsWith "inl." then InlDiff.inliningCase op args
      else typelimitsCase E n L op args next
  return (got, exp)

def decodeUniverse (E : CEnv) (u : Json) : Except String CEnv := do
  let names ← (← getK u "names").getArr?
  let names ← names.toList.mapM fun t => do
    let super ← if hasK t "super" then pure (some (← decodeVal (← getK t "super"))) else pure none
    let name ← (← getK t "name").getStr?
    let abstract ← getBool t "abstract"
    let mutable ← getBool t "mutable"
    let wrapper ← decodeVal (← getK t "wrapper")
    pure ({ name, abstract, mutable, wrapper, super } : TypeName)
  let layouts ← (← getK u "layouts").getArr?
  let layouts ← layouts.toList.mapM fun l => do
    let dt ← decodeVal (← getK l "dt")
    let isbits ← getBool l "isbits"
    let singleton ← getBool l "singleton"
    let concreteSubtype ← getBool l "cs"
    pure ({ dt, isbits, singleton, concreteSubtype } : Layout)
  let nfields ← (← getK u "nfields").getArr?
  let nfields ← nfields.toList.mapM fun p => do
    let p ← p.getArr?
    pure (← decodeVal p[0]!, ← p[1]!.getNat?)
  let instances ← (← getK u "instances").getArr?
  let instances ← instances.toList.mapM fun p => do
    let p ← p.getArr?
    pure (← decodeVal p[0]!, ← decodeVal p[1]!)
  let strs (k : String) : Except String (List String) := do
    let a ← (← getK u k).getArr?
    a.toList.mapM Json.getStr?
  -- `structs` (field types and `datatype_min_ninitialized`) is optional.
  let structs ← match u.getObjVal? "structs" with
    | .ok a => do
      let a ← a.getArr?
      a.toList.mapM fun p => do
        let p ← p.getArr?
        let fts ← p[1]!.getArr?
        pure (← decodeVal p[0]!, ← fts.toList.mapM decodeVal, ← p[2]!.getNat?)
    | .error _ => pure []
  -- `constflags` and `mutables` (the field values of mutable `Const`s) are optional too.
  let rows (k : String) : Except String (List (Array Json)) :=
    match u.getObjVal? k with
    | .ok a => do (← a.getArr?).toList.mapM Json.getArr?
    | .error _ => pure []
  let constFlags ← (← rows "constflags").mapM fun p => do
    pure (← p[0]!.getStr?, ← (← p[1]!.getArr?).toList.mapM Json.getBool?)
  let mutables ← (← rows "mutables").mapM fun p => do
    let fs ← (← p[1]!.getArr?).toList.mapM fun f =>
      if f.isNull then pure none else some <$> decodeVal f
    pure (UInt64.ofNat (← p[0]!.getNat?), fs)
  return { E with
    structs := E.structs ++ structs
    constFlags := E.constFlags ++ constFlags
    mutables := E.mutables ++ mutables
    types := { names := E.types.names ++ names, layouts := E.types.layouts ++ layouts }
    nfields := E.nfields ++ nfields
    instances := E.instances ++ instances
    constfields := E.constfields ++ (← strs "constfields")
    primitives := E.primitives ++ (← strs "primitives") }


/-! ## Cases of `Compiler/src/reinfer.jl`, `bindinginvalidations.jl` and `cicache.jl`

Their operations start with `r.` (`difftest/compiler/reinfer.jl`). `{"R": {...}}` lines add
answers to the oracle tables, which persist for the run: the pinned Julia's method table and
bindings do not change while the cases run, so an answer for a signature and world is fixed. Each
case carries the objects it reads (`heap`) and its expected result as JSON, compared after
`compress`. -/

namespace ReinferDiff

open JuliaLean.Compiler.Reinfer JuliaLean.Compiler.CICache

/-- Oracle tables, keyed by the compressed JSON of the re-encoded arguments. -/
structure Tables where
  sub : Std.HashMap String Bool := {}
  isect : Std.HashMap String Val := {}
  egal : Std.HashMap String Bool := {}
  mm : Std.HashMap String (Option (List Nat) × Nat × Nat × Int) := {}
  fs : Std.HashMap String (Option Nat × Nat × Nat) := {}
  bar : Std.HashMap String WorldRange := {}
  scw : Std.HashMap String Nat := {}
  bdw : Std.HashMap String Nat := {}
  bdr : Std.HashMap String Bool := {}
  idt : Std.HashMap String Bool := {}
  deriving Inhabited

def vkey (v : Val) : String := (encodeVal v).compress

def arrAt (a : Array Json) (i : Nat) : Except String Json :=
  if h : i < a.size then pure a[i] else throw s!"short array {i}"

def natOrNull (j : Json) : Except String (Option Nat) :=
  match j with | .null => pure none | j => some <$> j.getNat?

def addTables (T : Tables) (r : Json) : Except String Tables := do
  let rows (k : String) : Except String (Array Json) :=
    match r.getObjVal? k with | .ok a => a.getArr? | .error _ => pure #[]
  let v (a : Array Json) (i : Nat) : Except String String := do
    let x ← arrAt a i
    return vkey (← decodeVal x)
  let n (a : Array Json) (i : Nat) : Except String Nat := do (← arrAt a i).getNat?
  let mut T := T
  for row in ← rows "sub" do
    let a ← row.getArr?
    let k := (← v a 0) ++ "|" ++ (← v a 1)
    let x ← (← arrAt a 2).getBool?
    T := { T with sub := T.sub.insert k x }
  for row in ← rows "isect" do
    let a ← row.getArr?
    let k := (← v a 0) ++ "|" ++ (← v a 1)
    let x ← decodeVal (← arrAt a 2)
    T := { T with isect := T.isect.insert k x }
  for row in ← rows "egal" do
    let a ← row.getArr?
    let k := (← v a 0) ++ "|" ++ (← v a 1)
    let x ← (← arrAt a 2).getBool?
    T := { T with egal := T.egal.insert k x }
  for row in ← rows "mm" do
    let a ← row.getArr?
    let res ← match ← arrAt a 3 with
      | .null => pure none
      | j => do
        let xs ← j.getArr?
        let ns ← xs.toList.mapM Json.getNat?
        pure (some ns)
    let lim ← (← arrAt a 1).getInt?
    let k := (← v a 0) ++ "|" ++ toString lim ++ "|" ++ toString (← n a 2)
    let amb ← (← arrAt a 6).getInt?
    let x := (res, (← n a 4), (← n a 5), amb)
    T := { T with mm := T.mm.insert k x }
  for row in ← rows "fs" do
    let a ← row.getArr?
    let k := (← v a 0) ++ "|" ++ toString (← n a 1)
    let m ← natOrNull (← arrAt a 2)
    let x := (m, (← n a 3), (← n a 4))
    T := { T with fs := T.fs.insert k x }
  for row in ← rows "bar" do
    let a ← row.getArr?
    let k := toString (← n a 0) ++ "|" ++ toString (← n a 1)
    let x : WorldRange := ⟨(← n a 2), (← n a 3)⟩
    T := { T with bar := T.bar.insert k x }
  for row in ← rows "scw" do
    let a ← row.getArr?
    let k := (← v a 0) ++ "|" ++ toString (← n a 1)
    let x ← n a 2
    T := { T with scw := T.scw.insert k x }
  for row in ← rows "bdw" do
    let a ← row.getArr?
    let k := toString (← n a 0) ++ "|" ++ toString (← n a 1)
    let x ← n a 2
    T := { T with bdw := T.bdw.insert k x }
  for row in ← rows "bdr" do
    let a ← row.getArr?
    let k := toString (← n a 0)
    let x ← (← arrAt a 1).getBool?
    T := { T with bdr := T.bdr.insert k x }
  for row in ← rows "idt" do
    let a ← row.getArr?
    let k ← v a 0
    let x ← (← arrAt a 1).getBool?
    T := { T with idt := T.idt.insert k x }
  return T

def need {α : Type} (what key : String) : Option α → Except String α
  | some x => pure x
  | none => throw s!"model: oracle has no {what} for {key}"

def oracle (T : Tables) : Oracle where
  sub a b := let k := vkey a ++ "|" ++ vkey b; need "sub" k (T.sub.get? k)
  isect a b := let k := vkey a ++ "|" ++ vkey b; need "isect" k (T.isect.get? k)
  egal a b := let k := vkey a ++ "|" ++ vkey b; need "egal" k (T.egal.get? k)
  matchingMethods s lim w :=
    let k := vkey s ++ "|" ++ toString lim ++ "|" ++ toString w; need "mm" k (T.mm.get? k)
  findsup s w := let k := vkey s ++ "|" ++ toString w; need "fs" k (T.fs.get? k)
  sigContributorsWorld sig image :=
    let k := vkey sig ++ "|" ++ toString image; need "scw" k (T.scw.get? k)
  linkageBlobDepWorld image blob :=
    let k := toString image ++ "|" ++ toString blob; need "bdw" k (T.bdw.get? k)
  linkageBlobDepsReplaced image := let k := toString image; need "bdr" k (T.bdr.get? k)
  isdispatchtuple sig := let k := vkey sig; need "idt" k (T.idt.get? k)
  bindingAccessRange b w := let k := toString b ++ "|" ++ toString w; need "bar" k (T.bar.get? k)

def decSig (j : Json) : Except String Sig := do
  let oid ← getNat j "oid"
  let t ← decodeVal (← getK j "t")
  return ⟨oid, t⟩

def decEdge (j : Json) : Except String Edge := do
  if hasK j "ci" then return .ci (← getNat j "ci")
  if hasK j "mi" then return .mi (← getNat j "mi")
  if hasK j "m" then return .method (← getNat j "m")
  if hasK j "int" then return .int (← getInt j "int")
  if hasK j "ty" then return .ty (← decSig (← getK j "ty"))
  if hasK j "b" then return .binding (← getNat j "b")
  if hasK j "pa" then return .possiblyAmbiguous
  if hasK j "mt" then return .methodTable
  throw s!"bad edge {j.compress}"

def nats (j : Json) : Except String (List Nat) := do (← j.getArr?).toList.mapM Json.getNat?

def decMethod (j : Json) : Except String MethodR := do
  let src ← match ← getK j "src" with
    | .null => pure none
    | a => do
      let sts ← (← a.getArr?).toList.mapM fun st => do
        let p ← st.getArr?
        let g ← natOrNull (← arrAt p 0)
        let uses ← (← (← arrAt p 1).getArr?).toList.mapM natOrNull
        pure ({ gr := g, uses } : Stmt)
      pure (some sts)
  let uid ← getNat j "uid"
  let sig ← decodeVal (← getK j "sig")
  let primaryWorld ← getNat j "pw"
  let dispatchStatus ← getNat j "ds"
  let interferences ← nats (← getK j "intf")
  let m : JuliaLean.C.Method := { uid, sig, primaryWorld, dispatchStatus, interferences }
  let interferencesLen ← getNat j "ilen"
  let didScanSource ← getNat j "dss"
  let blob ← getNat j "blob"
  let hasMethodTable ← getBool j "mt"
  let hasImageGlobalref ← getBool j "igr"
  let specializations ← nats (← getK j "specs")
  let module_ ← getNat j "mod"
  let moduleIsMain ← getBool j "mmain"
  let sourceIsString ← getBool j "sstr"
  let hasMainRoot ← getBool j "mroot"
  return { m, interferencesLen, didScanSource, blob, hasMethodTable, source := src,
           hasImageGlobalref, specializations, module_, moduleIsMain, sourceIsString, hasMainRoot }

def decMI (j : Json) : Except String MIR := do
  let id ← getNat j "id"
  let def_ ← getNat j "def"
  let specTypes ← decSig (← getK j "st")
  let dispatchStatus ← getNat j "ds"
  let cache ← nats (← getK j "cache")
  return { id, def_, specTypes, dispatchStatus, cache }

def decCI (j : Json) : Except String CIR := do
  let edges ← match ← getK j "edges" with
    | .null => pure none
    | a => do
      let es ← (← a.getArr?).toList.mapM decEdge
      pure (some es.toArray)
  let id ← getNat j "id"
  let mi ← getNat j "mi"
  let ownerNothing ← getBool j "on"
  let minWorld ← getNat j "min"
  let maxWorld ← getNat j "max"
  let flags ← getNat j "flags"
  let blob ← getNat j "blob"
  return { id, mi, ownerNothing, minWorld, maxWorld, flags, edges, blob }

def decPartition (j : Json) : Except String Partition := do
  let pid ← getNat j "pid"
  let minWorld ← getNat j "min"
  let maxWorld ← getNat j "max"
  let kind ← getNat j "kind"
  let restriction ← natOrNull (← getK j "r")
  return { pid, minWorld, maxWorld, kind, restriction }

def decBinding (j : Json) : Except String BindingR := do
  let id ← getNat j "id"
  let partitions ← (← (← getK j "parts").getArr?).toList.mapM decPartition
  let flags ← getNat j "flags"
  let module_ ← getNat j "mod"
  let moduleIsMain ← getBool j "mmain"
  let moduleBlob ← getNat j "mblob"
  return { id, partitions, flags, module_, moduleIsMain, moduleBlob }

def decPending (j : Json) : Except String PendingImageScan := do
  let a ← j.getArr?
  let image ← (← arrAt a 0).getNat?
  let world ← (← arrAt a 1).getNat?
  let methods ← nats (← arrAt a 2)
  return { image, world, methods }

def decHeap (j : Json) : Except String Heap := do
  let arr (k : String) : Except String (List Json) := do
    let a ← (← getK j k).getArr?
    return a.toList
  let worldCounter ← getNat j "wc"
  let requireWorld ← getNat j "rw"
  let pendingScans ← (← arr "pend").mapM decPending
  let methods := (← (← arr "methods").mapM decMethod).toArray
  let mis := (← (← arr "mis").mapM decMI).toArray
  let cis := (← (← arr "cis").mapM decCI).toArray
  let bindings := (← (← arr "bindings").mapM decBinding).toArray
  return { worldCounter, requireWorld, methods, mis, cis, bindings, pendingScans }

def encodeState (H : Heap) : List (String × Json) :=
  [("cis", Json.arr (H.cis.map fun c => Json.arr #[c.id, c.minWorld, c.maxWorld])),
   ("mis", Json.arr (H.mis.map fun m => Json.arr #[m.id, m.dispatchStatus])),
   ("dss", Json.arr (H.methods.map fun m => Json.arr #[m.uid, m.didScanSource])),
   ("bf", Json.arr (H.bindings.map fun b => Json.arr #[b.id, b.flags])),
   ("pend", Json.arr (H.pendingScans.map fun p => Json.arr #[(p.image : Json), (p.world : Json),
     Json.arr (p.methods.map fun (m : Nat) => (m : Json)).toArray]).toArray)]

def decItem (j : Json) : Except String InternalItem := do
  if hasK j "ci" then return .ci (← getNat j "ci")
  if hasK j "m" then return .method (← getNat j "m")
  return .other

def decWR (j : Json) : Except String WorldRange := do
  let a ← j.getArr?
  return ⟨← (← arrAt a 0).getNat?, (← (← arrAt a 1).getNat?)⟩

def encWR (w : WorldRange) : Json := Json.arr #[w.minWorld, w.maxWorld]

def decEntry (j : Json) : Except String CacheEntry := do
  let a ← j.getArr?
  let ci ← (← arrAt a 0).getNat?
  let mn ← (← arrAt a 1).getNat?
  let mx ← (← arrAt a 2).getNat?
  let ow ← (← arrAt a 3).getNat?
  let inf ← (← arrAt a 4).getBool?
  let inv ← if a.size > 5 then (← arrAt a 5).getBool? else pure false
  return ⟨ci, mn, mx, ow, inf, inv⟩

/-- Budget for the `while true` loops of the verifier. -/
def vfuel : Nat := 100000

def outE (r : Except String Json) : Outcome :=
  match r with
  | .ok j => .json j
  | .error e => classify e

/-- The branch markers the run passed, for the driver's path coverage. -/
def pathTags (s : RS Workspace) : List String :=
  s.events.toList.filterMap fun | .path t => some t | _ => none

def runVM {α : Type} (H : Heap) (m : VM α) (k : α → RS Workspace → Json) : Outcome × List String :=
  match m.run { heap := H, ws := {} } with
  | .ok (a, s) => (.json (k a s), pathTags s)
  | .error e => (classify e, [])

def reinferCase (T : Tables) (j : Json) : Except String (Outcome × Outcome × List String) := do
  let op ← (← getK j "op").getStr?
  let args ← (← getK j "a").getArr?
  let exp ← decodeExpected (← getK j "exp")
  let O := oracle T
  let arg (i : Nat) : Except String Json := arrAt args i
  let (got, paths) ← match op with
    | "r.wrIntersect" => do
      let a ← decWR (← arg 0); let b ← decWR (← arg 1)
      pure (outE (encWR <$> CICache.intersect a b), [])
    | "r.wrUnion" => do
      let a ← decWR (← arg 0); let b ← decWR (← arg 1)
      pure (outE (encWR <$> CICache.union a b), [])
    | "r.wrIn" => do
      let w ← (← arg 0).getNat?; let a ← decWR (← arg 1)
      pure (.bool (a.contains w), [])
    | "r.wrNew" => do
      let k ← (← arg 0).getStr?
      let x ← (← arg 1).getNat?; let y ← (← arg 2).getNat?
      let r := match k with
        | "all" => WorldRange.all
        | "single" => WorldRange.single x
        | _ => WorldRange.ofUnitRange x y
      pure (.json (Json.arr #[r.first, r.last, r.minWorld, r.maxWorld]), [])
    | "r.icc" => do
      let owner ← (← arg 0).getNat?; let wr ← decWR (← arg 1)
      let chain ← (← (← arg 2).getArr?).toList.mapM decEntry
      let c : InternalCodeCache ← if args.size > 3 then do
          match ← (← arg 3).getStr? with
          | "none" => pure (InternalCodeCache.ofArgs owner .none)
          | "single" => pure (InternalCodeCache.ofArgs owner (.single wr.minWorld))
          | "unit" => pure (InternalCodeCache.ofArgs owner (.unitRange wr.minWorld wr.maxWorld))
          | "fields" => pure (InternalCodeCache.ofArgs owner (.fields wr.minWorld wr.maxWorld))
          | _ => pure ⟨owner, wr⟩
        else pure ⟨owner, wr⟩
      let gi : Json := match c.getindex chain with | .ok x => x | .error _ => "KeyError"
      pure (.json (Json.arr #[c.haskey chain, match c.get chain with | some x => x | none => Json.null, gi]), [])
    | "r.iccSet" => do
      let owner ← (← arg 0).getNat?
      let chain ← (← (← arg 1).getArr?).toList.mapM decEntry
      let e ← decEntry (← arg 2)
      let isM ← (← arg 3).getBool?
      let c : InternalCodeCache := ⟨owner, WorldRange.all⟩
      pure (outE ((fun (p, ch) => Json.arr #[Json.bool p, Json.arr (ch.map fun x => (x.ci : Json)).toArray]) <$>
        c.setindex e isM chain), [])
    | "r.exportFlags" => do
      let p ← decPartition (← arg 0); let k ← (← arg 1).getNat?
      let (a, b, c, d) := exportAffectingPartitionFlags p k
      pure (.json (Json.arr #[a, b, c, d]), [])
    | "r.scanPending" => do
      let H ← decHeap (← arg 0); let b ← (← arg 1).getNat?
      pure (runVM H (scanPendingImages (W := Workspace) O b) fun _ s => Json.mkObj (encodeState s.heap))
    | "r.bindingChanged" => do
      let H ← decHeap (← arg 0); let b ← (← arg 1).getNat?; let w ← (← arg 2).getNat?
      pure (runVM H (bindingChangedSinceRequireWorld (W := Workspace) O b w) fun r _ => Json.bool r)
    | "r.invalidateMethod" => do
      let H ← decHeap (← arg 0); let gr ← (← arg 1).getNat?; let m ← (← arg 2).getNat?
      let w ← (← arg 3).getNat?
      pure (runVM H (invalidateMethodForGlobalref (W := Workspace) gr m w) fun r s =>
        Json.mkObj ([("ret", Json.bool r)] ++ encodeState s.heap))
    | "r.verifyMethod" => do
      let H ← decHeap (← arg 0); let ci ← (← arg 1).getNat?; let vw ← (← arg 2).getNat?
      pure (runVM H (verifyMethod O vfuel ci vw) fun (c, mn, mx) s =>
        Json.mkObj ([("ret", Json.arr #[c, mn, mx])] ++ encodeState s.heap))
    | "r.insertBackedges" => do
      let H ← decHeap (← arg 0)
      let items ← (← (← arg 1).getArr?).toList.mapM decItem
      pure (runVM H (insertBackedges O vfuel items) fun _ s => Json.mkObj (encodeState s.heap))
    | op => throw s!"unknown op {op}"
  return (got, exp, paths)

end ReinferDiff

/-! ## Cases of `Compiler/src/stmtinfo.jl`

Their operations start with `e.` (`difftest/compiler/edges.jl`). An edge is a pair of a kind and an
id. A type is only its object id: the case has a row `[id, hash, class]` for each of its types, and
two types are `==` when they have the same class. -/

namespace EdgesDiff

open JuliaLean.Compiler.Reinfer JuliaLean.Compiler.StmtInfo
open ReinferDiff (arrAt natOrNull outE)

def sigOf (oid : Nat) : Sig := ⟨oid, .bottom⟩

def decE (j : Json) : Except String Edge := do
  let a ← j.getArr?
  let i ← (← arrAt a 1).getInt?
  let n := i.toNat
  match ← (← arrAt a 0).getStr? with
  | "c" => pure (.ci n)
  | "i" => pure (.mi n)
  | "m" => pure (.method n)
  | "n" => pure (.int i)
  | "t" => pure (.ty (sigOf n))
  | "b" => pure (.binding n)
  | "a" => pure .possiblyAmbiguous
  | "M" => pure .methodTable
  | "p" => pure (.proof n)
  | k => throw s!"bad edge kind {k}"

def encE (e : Edge) : Json :=
  let (k, i) : String × Int := match e with
    | .ci n => ("c", n) | .mi n => ("i", n) | .method n => ("m", n) | .int i => ("n", i)
    | .ty t => ("t", t.oid) | .binding n => ("b", n) | .possiblyAmbiguous => ("a", 0)
    | .methodTable => ("M", 0) | .proof n => ("p", n)
  Json.arr #[k, i]

def encEs (es : List Edge) : Json := Json.arr (es.map encE).toArray

def list {α : Type} (f : Json → Except String α) (j : Json) : Except String (List α) := do
  (← j.getArr?).toList.mapM f

def opt {α : Type} (f : Json → Except String α) (j : Json) : Except String (Option α) :=
  match j with | .null => pure none | j => some <$> f j

def natsAt (j : Json) (k : String) : Except String (Std.HashMap Nat (Array Nat)) := do
  let mut t := {}
  for row in ← (← getK j k).getArr? do
    let r ← (← row.getArr?).mapM Json.getNat?
    t := t.insert (r[0]!) r
  return t

/-- An id the case does not describe gives this value, which no object of a case has. -/
def noId : Nat := 999999999

def decEnv (j : Json) : Except String EdgeEnv := do
  let cis ← natsAt j "ci"
  let mis ← natsAt j "mi"
  let ms ← natsAt j "m"
  let tys ← natsAt j "ty"
  let mut proofs : Std.HashMap Nat (List Edge) := {}
  for row in ← (← getK j "p").getArr? do
    let a ← row.getArr?
    let id ← (← arrAt a 0).getNat?
    let es ← list decE (← arrAt a 1)
    proofs := proofs.insert id es
  let col (t : Std.HashMap Nat (Array Nat)) (i k : Nat) : Nat :=
    ((t.get? i).bind (·[k]?)).getD noId
  return { ciMi := (col cis · 1), miDef := (col mis · 1), miSpec := fun m => sigOf (col mis m 2)
           methodSig := fun m => sigOf (col ms m 1)
           tyEq := fun a b => col tys a.oid 2 == col tys b.oid 2
           tyEgal := fun a b => a.oid == b.oid
           sigHash := fun a => col tys a.oid 1
           proofEdges := fun p => (proofs.get? p).getD [] }

def decProof (j : Json) : Except String Proof := do
  match ← decE j with
  | .ci c => pure (.ci c)
  | .proof p => pure (.local_ p)
  | _ => throw "bad proof"

def decResult (j : Json) : Except String ResultR := do
  let a ← j.getArr?
  let edge ← natOrNull (← arrAt a 0)
  let proof ← opt decProof (← arrAt a 1)
  return { edge, proof }

def decMatch (j : Json) : Except String MatchR := do
  let a ← (← j.getArr?).mapM Json.getNat?
  return { method := a[0]!, specTypes := sigOf a[1]!, mi := a[2]! }

def decMInfo (j : Json) : Except String MatchInfo := do
  let results ← list decMatch (← getK j "r")
  let ambig ← (← getK j "amb").getBool?
  let atype ← (← getK j "at").getNat?
  let fullmatch ← (← getK j "full").getBool?
  let edges ← list natOrNull (← getK j "e")
  let needsMiEdges ← list Json.getBool? (← getK j "nmi")
  let callResults ← list (opt decResult) (← getK j "cr")
  return { results, ambig, atype := sigOf atype, fullmatch, edges, needsMiEdges, callResults }

partial def decInfo (j : Json) : Except String CallInfo := do
  let a ← j.getArr?
  let x (i : Nat) := arrAt a i
  let k ← (← x 0).getStr?
  match k with
  | "none" => pure .noCall
  | "match" => return .methodMatch (← decMInfo (← x 1))
  | "split" => return .unionSplit (← list decMInfo (← x 1))
  | "pure" => return .methodResultPure (← decInfo (← x 1))
  | "apply" => return .apply (← decInfo (← x 1)) (← list (opt (list decInfo)) (← x 2))
  | "usapply" => return .unionSplitApply (← list decInfo (← x 1))
  | "invokeci" => return .invokeCI (← (← x 1).getNat?)
  | "invoke" => do
    let t ← (← x 4).getNat?
    let needsMi ← (← x 5).getBool?
    let r ← opt decResult (← x 3)
    return .invoke (← natOrNull (← x 1)) (← decMatch (← x 2)) r (sigOf t) needsMi
  | "oc" => do
    let r ← opt decResult (← x 3)
    return .opaqueClosure (← natOrNull (← x 1)) (← decMatch (← x 2)) r (← (← x 4).getBool?)
  | "occreate" => return .opaqueClosureCreate (← decInfo (← x 1))
  | "rt" => return .returnType (← decInfo (← x 1))
  | "fin" => return .finalizer (← decInfo (← x 1))
  | "modify" => return .modifyOp (← decInfo (← x 1))
  | "task" => return .task (← decInfo (← x 1))
  | "vmatch" => return .virtualMatch (← decMInfo (← x 1))
  | "vsplit" => return .virtualSplit (← list decMInfo (← x 1))
  | "vinvoke" => do
    let t ← (← x 4).getNat?
    let needsMi ← (← x 5).getBool?
    let r ← opt decResult (← x 3)
    return .virtualInvoke (← natOrNull (← x 1)) (← decMatch (← x 2)) r (sigOf t) needsMi
  | "global" => return .globalAccess (← (← x 1).getNat?)
  | k => throw s!"bad CallInfo {k}"

def edgesCase (j : Json) : Except String (Outcome × Outcome) := do
  let op ← (← getK j "op").getStr?
  let args ← (← getK j "a").getArr?
  let exp ← decodeExpected (← getK j "exp")
  let env ← decEnv (← getK j "env")
  let arg (i : Nat) : Except String Json := arrAt args i
  let es ← list decE (← arg 0)
  let ok (r : List Edge) : Outcome := .json (encEs r)
  let got ← match op with
    | "e.one" => do
      let pa ← (← arg 2).getBool?
      match ← decE (← arg 1) with
      | .ci c => pure (ok (addOneEdgeCI env es c pa))
      | .mi m => pure (ok (addOneEdgeMI env es m pa))
      | _ => throw "bad edge"
    | "e.invoke" => do
      let t := sigOf (← (← arg 1).getNat?)
      match ← decE (← arg 2) with
      | .ci c => pure (ok (addInvokeEdgeCI env es t c))
      | e => pure (ok (addInvokeEdgeMI env es t e))
    | "e.inline" => do
      match ← decE (← arg 1) with
      | .ci c => pure (ok (addInliningEdgeCI env es c))
      | .mi m => pure (ok (addInliningEdgeMI env es m))
      | _ => throw "bad edge"
    | "e.proof" => do
      let p ← decProof (← arg 1)
      let paired ← opt decE (← arg 2)
      pure (ok (addInferenceProof env es p paired))
    | "e.find" => do
      let info ← decMInfo (← arg 1)
      let k ← (← arg 2).getInt?
      let mi ← (← arg 3).getBool?
      let r : Nat := match findEncodedLookup env info.atype k (matchEdges info mi) [] es with
        | some (pre, _) => pre.length + 1
        | none => 0
      pure (.json r)
    | "e.missing" => do
      let t := sigOf (← (← arg 1).getNat?)
      pure (.json (Json.bool (hasMissingEdge env t es)))
    | "e.match" => do
      let info ← decMInfo (← arg 1)
      let mi ← (← arg 2).getBool?
      let seen ← opt (list Json.getNat?) (← arg 3)
      pure (outE ((fun (es, seen) => Json.arr #[encEs es, match seen with
        | none => Json.null
        | some s => Json.arr ((s.eraseDups.mergeSort (· ≤ ·)).map fun (n : Nat) => (n : Json)).toArray]) <$>
          addMethodMatch env es info mi seen))
    | "e.info" => do
      let info ← decInfo (← arg 1)
      pure (outE (encEs <$> addEdges env es info))
    | "e.compute" => do
      let infos ← list decInfo (← arg 1)
      pure (outE (encEs <$> computeEdges env 64 es infos))
    | "e.record" => do
      let rec go (c : EdgeCache) : List Edge → List Json
        | .ty t :: x :: rest =>
          let (c, isNew) := recordInvokeEdge env c t x
          Json.bool isNew :: go c rest
        | _ => []
      pure (.json (Json.arr (go [] es).toArray))
    | "e.mat" => pure (outE (encEs <$> materialize env 100000 es))
    | "e.back" => pure (outE ((fun r => Json.arr (r.map fun (t, x) =>
        Json.arr #[match t with | none => Json.null | some t => (t.oid : Json), encE x]).toArray) <$>
          forwardBackedges env es))
    | op => throw s!"unknown op {op}"
  return (got, exp)

end EdgesDiff

/-! ## Dominator-tree cases (`difftest/compiler/domtree.jl`)

A case is `{"id": k, "dt": "<op>", ..., "exp": <json>}`; the model's result is built as JSON in
the same shape `difftest/compiler/common.jl` (`CFGSer`) writes and compared with `exp` by
`Json` equality. -/

namespace Domtree

open JuliaLean.Compiler.ssair

def jint (i : Int) : Json := Json.num (Lean.JsonNumber.fromInt i)
def jints (a : Array Int) : Json := Json.arr (a.map jint)

def errJson (e : String) : Json :=
  match e.splitOn ":" with
  | "julia" :: exc :: _ => Json.mkObj [("err", Json.str exc)]
  | _ => Json.mkObj [("fail", Json.str e)]

def ofJM {α : Type} (f : α → Json) : JM α → Json
  | .ok a => f a
  | .error e => errJson e

def decodeInts (j : Json) : Except String (Array Int) := do
  (← j.getArr?).mapM Json.getInt?

def decodeBlocks (j : Json) : Except String Blocks := do
  (← j.getArr?).mapM fun b => do
    let b ← b.getArr?
    pure { preds := ← decodeInts b[0]!, succs := ← decodeInts b[1]! }

def encodeBlocks (bs : Blocks) : Json :=
  Json.arr (bs.map fun b => Json.arr #[jints b.preds, jints b.succs])

/-- The observable state of a dominator tree. `to_post` is `null` where `to_pre` is 0 (Julia
leaves it stale or undefined there), and `from_post` is cut to `length(from_pre)` (the
post-dominator tree's extra slot is undefined). -/
def encodeState (dt : GenericDomTree) : Json :=
  let D := dt.dfsTree
  let post := (Array.range D.toPost.size).map fun i =>
    match D.toPre[i]? with
    | some p => if p != 0 then jint D.toPost[i]! else Json.null
    | none => Json.null
  Json.mkObj [
    ("pre", jints D.toPre), ("fpre", jints D.fromPre), ("par", jints D.toParentPre),
    ("post", Json.arr post), ("fpost", jints (D.fromPost.extract 0 D.fromPre.size)),
    ("semi", Json.arr (dt.sncaState.map fun s => Json.arr #[jint s.semi, jint s.label])),
    ("idom", jints dt.idomsBB),
    ("nodes", Json.arr (dt.nodes.map fun n => Json.arr #[jint n.level, jints n.children]))]

def pairs (j : Json) : Except String (Array (Int × Int)) := do
  (← j.getArr?).mapM fun p => do
    let p ← p.getArr?
    pure (← p[0]!.getInt?, ← p[1]!.getInt?)

def queries (dt : GenericDomTree) (j : Json) (withDominated : Bool) :
    Except String (List (String × Json)) := do
  let q ← pairs (← getK j "q")
  let nq ← pairs (← getK j "nq")
  let dom := q.map fun (a, b) => ofJM Json.bool (dominates dt a b)
  let nca := nq.map fun (a, b) => ofJM jint (nearestCommonDominator dt a b)
  let mut out := [("st", encodeState dt), ("dom", Json.arr dom), ("nca", Json.arr nca)]
  if withDominated then
    let roots ← decodeInts (← getK j "roots")
    let dd := roots.map fun r => ofJM jints (dominated dt r)
    let unr := (irange 1 dt.dfsTree.toPre.size).toArray.map fun b =>
      ofJM Json.bool (bbUnreachable dt b)
    out := out ++ [("dd", Json.arr dd), ("unr", Json.arr unr)]
  return out

/-- One `seq` step: the CFG edit of `ir.jl`, then the matching dynamic domtree update. -/
def step (bs : Blocks) (dt : GenericDomTree) (k : String) (f t : Int) :
    JM (Blocks × GenericDomTree) := do
  if k == "ins" then
    let bs ← cfgInsertEdge bs f t
    pure (bs, ← domtreeInsertEdge! dt bs f t)
  else
    let bs ← cfgDeleteEdge bs f t
    pure (bs, ← domtreeDeleteEdge! dt bs f t)

def runSeq (j : Json) : Except String Json := do
  let bs ← decodeBlocks (← getK j "b")
  let steps ← (← (← getK j "steps").getArr?).mapM fun s => do
    let s ← s.getArr?
    pure (← s[0]!.getStr?, ← s[1]!.getInt?, ← s[2]!.getInt?)
  match constructDomtree bs with
  | .error e => return Json.mkObj [("states", Json.arr #[errJson e])]
  | .ok dt =>
    let mut states := #[encodeState dt]
    let mut cur := (bs, dt)
    let mut failed := false
    for (k, f, t) in steps do
      match step cur.1 cur.2 k f t with
      | .ok c => cur := c; states := states.push (encodeState c.2)
      | .error e => states := states.push (errJson e); failed := true; break
    if failed then return Json.mkObj [("states", Json.arr states)]
    return Json.mkObj ([("states", Json.arr states)] ++ (← queries cur.2 j false))

def run (j : Json) : Except String Json := do
  let op ← (← getK j "dt").getStr?
  match op with
  | "dom" | "pdom" =>
    let bs ← decodeBlocks (← getK j "b")
    let r := if op == "dom" then constructDomtree bs else constructPostdomtree bs
    match r with
    | .error e => return errJson e
    | .ok dt => return Json.mkObj (← queries dt j (op == "dom"))
  | "seq" => runSeq j
  | "naive" =>
    let bs ← decodeBlocks (← getK j "b")
    let post ← getBool j "post"
    return ofJM jints (naiveIdoms bs post)
  | "kill" =>
    let bs ← decodeBlocks (← getK j "b")
    let f ← getInt j "f"
    let t ← getInt j "t"
    let cb : Blocks → Int → Int → Array Json → JM (Array Json) :=
      fun _ a b acc => pure (acc.push (Json.arr #[jint a, jint b]))
    return ofJM (fun (r : Blocks × Array Json) =>
        Json.mkObj [("b", encodeBlocks r.1), ("cb", Json.arr r.2)])
      (killEdge cb (edgeCount bs + 1) bs f t #[])
  | "rename" =>
    let bs ← decodeBlocks (← getK j "b")
    let r ← decodeInts (← getK j "r")
    return ofJM encodeState (do renameNodes! (← constructDomtree bs) r)
  | op => throw s!"unknown domtree op {op}"

end Domtree

/-! ## Escape-analysis cases (`difftest/compiler/escape.jl`)

A case is `{"id": k, "ea": "<op>", ..., "exp": <json>}`, built and compared like the dominator
cases. The encoding is the one `EscSer` in `difftest/compiler/common.jl` writes. -/

namespace Escape

open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.EA
open Domtree (jint jints errJson)

def decInts (j : Json) : Except String (List Int) := do
  return (← (← j.getArr?).toList.mapM Json.getInt?)

def encSet (s : List Int) : Json := Json.arr ((IntSet.norm s).map jint).toArray

def decTSet (j : Json) : Except String TSet := do
  if let .ok s := j.getStr? then
    if s == "B" then return .bot
    if s == "T" then return .top
    throw s!"bad thrown {s}"
  return .fresh (IntSet.norm (← decInts j))

def encTSet : TSet → Json
  | .bot => Json.str "B"
  | .top => Json.str "T"
  | .fresh s => encSet s

def decAlias (j : Json) : Except String AliasInfo := do
  if let .ok b := j.getBool? then return .bool b
  if hasK j "i" then
    return .indexable (← (← (← getK j "i").getArr?).toList.mapM decInts)
  return .unindexable (← decInts (← getK j "u"))

/-- An `AInfo` in iteration order (Julia writes `collect(info)`). -/
def encAInfo (s : AInfo) : Json := Json.arr (s.map jint).toArray

def encAlias : AliasInfo → Json
  | .bool b => Json.bool b
  | .indexable infos => Json.mkObj [("i", Json.arr (infos.map encAInfo).toArray)]
  | .unindexable info => Json.mkObj [("u", encAInfo info)]

/-- A lattice-case `EscapeInfo`; `{"h": k}` is the case's `k`-th fresh `Liveness` set. -/
def decInfo (j : Json) : Except String EscapeInfo := do
  let l ← getK j "l"
  let live ← match l.getStr? with
    | .ok "B" => pure LRef.bot
    | .ok "T" => pure LRef.top
    | .ok "A" => pure LRef.arg
    | .ok s => throw s!"bad live {s}"
    | .error _ => pure (LRef.ref (← getNat l "h"))
  return ⟨← getBool j "a", ← getBool j "r", ← decTSet (← getK j "t"), ← decAlias (← getK j "al"),
    live⟩

/-- The output `Liveness`: a constant, `{"x":1}`/`{"y":1}` when it is the same object as the
`Liveness` of input `x`/`y`, else the contents. -/
def encLive (h : Heap) (x y : Option LRef) (r : LRef) : Json :=
  match r with
  | .bot => Json.str "B"
  | .top => Json.str "T"
  | .arg => Json.str "A"
  | .ref _ =>
    if some r == x then Json.mkObj [("x", jint 1)]
    else if some r == y then Json.mkObj [("y", jint 1)]
    else encSet (h.get r)

def encInfo (h : Heap) (x y : Option LRef) (i : EscapeInfo) : Json :=
  Json.mkObj [("a", Json.bool i.analyzed), ("r", Json.bool i.returnEscape),
    ("t", encTSet i.thrown), ("al", encAlias i.alias), ("l", encLive h x y i.live)]

def jbool (b : Bool) : Json := Json.bool b

def ofJMv {α : Type} (f : α → Json) (r : JM α) : Json :=
  match r with
  | .ok a => Json.mkObj [("v", f a)]
  | .error e => errJson e

def lattice (j : Json) : Except String Json := do
  let op ← (← getK j "o").getStr?
  let sets ← (← (← getK j "h").getArr?).mapM fun a => do return IntSet.norm (← decInts a)
  let h : Heap := ⟨sets⟩
  let x ← decInfo (← getK j "x")
  let y ← decInfo (← getK j "y")
  let pc ← getInt j "pc"
  match op with
  | "eq" => return Json.mkObj [("v", jbool (eqE h x y))]
  | "sq" => return ofJMv jbool (sqsub h x y)
  | "sqs" => return ofJMv jbool (sqsubStrict h x y)
  | "ntsq" => return ofJMv jbool (sqsubNe h x y)
  | "join" =>
    let (r, h') := join h x y
    return Json.mkObj [("v", encInfo h' (some x.live) (some y.live) r)]
  | "q" =>
    let (ia, h') := ignoreArgescape h x
    let qs := [jbool (hasNoEscape h x), jbool (hasArgEscape h x), jbool (hasReturnEscape x),
      jbool (hasReturnEscapeAt h x pc), jbool (hasThrownEscape x), jbool (hasThrownEscapeAt x pc),
      ofJMv jbool (hasAllEscape h x), jint (argEscapeInfo x).toNat, jbool (hasNoEscape h' ia)]
    let lx := some x.live
    let igs := [encInfo h' lx none ia, encInfo h lx none (ignoreAliasinfo x),
      encInfo h lx none (ignoreLiveness x)]
    return Json.mkObj [("v", Json.arr qs.toArray), ("ig", Json.arr igs.toArray)]
  | "mai" => return Json.mkObj [("v", encAlias (mergeAliasInfo x.alias y.alias))]
  | "fi" =>
    let bits := UInt8.ofNat (← getNat j "bits")
    let (r, h') := fromInterprocedural h bits pc
    return Json.mkObj [("v", encInfo h' none none r),
      ("b", Json.arr #[jbool (aHasNoEscape bits), jbool (aHasAllEscape bits),
        jbool (aHasReturnEscape bits), jbool (aHasThrownEscape bits)])]
  | op => throw s!"unknown escape lattice op {op}"

def decOpnd (j : Json) : Except String Opnd := do
  if let .ok s := j.getStr? then
    match s with
    | "g" => return .gref
    | "t" => return .tupleExpr
    | "o" => return .other
    | _ => throw s!"bad operand {s}"
  if hasK j "a" then return .arg (← getNat j "a")
  return .ssa (← getNat j "s")

def decOpnds (j : Json) : Except String (Array Opnd) := do (← j.getArr?).mapM decOpnd

def decOptNat (j : Json) : Except String (Option Nat) :=
  if j.isNull then pure none else some <$> j.getNat?

def decOptOpnd (j : Json) : Except String (Option Opnd) :=
  if j.isNull then pure none else some <$> decOpnd j

def decStmt (j : Json) : Except String Stmt := do
  let k ← (← getK j "k").getStr?
  match k with
  | "call" =>
    let fkj ← (← getK j "fk").getStr?
    let fk := match fkj with | "i" => FKind.intrinsic | "o" => .other | n => .builtin n
    let cc ← getK j "cc"
    let condConst ← if cc.isNull then pure none else some <$> cc.getBool?
    return .call (← decOpnds (← getK j "a"))
      { fk, modint := (← getBool j "mi"), onflds := ← decOptNat (← getK j "of"),
        ofidx := ← decOptNat (← getK j "ox"), sfNothrow := (← getBool j "sn"), condConst }
  | "inv" =>
    let c ← getK j "c"
    let cache ← match c.getBool? with
      | .ok b => pure (Cache.bool b)
      | .error _ => do
        let bits ← (← (← getK c "e").getArr?).mapM fun b => do return UInt8.ofNat (← b.getNat?)
        let al ← (← (← getK c "al").getArr?).toList.mapM fun p => do
          let p ← p.getArr?
          return (← p[0]!.getNat?, ← p[1]!.getNat?)
        pure (Cache.cache bits al)
    return .invoke (← decOpnds (← getK j "a")) cache (← getNat j "mn")
  | "new" => return .new (← decOpnds (← getK j "a"))
  | "fc" =>
    let aa ← getK j "aa"
    let argAny ← if aa.isNull then pure none else
      some <$> (← aa.getArr?).toList.mapM Json.getBool?
    return .foreigncall (← decOpnds (← getK j "a")) argAny
  | "fg" => return .foreignglobal (← decOpnds (← getK j "a"))
  | "tu" => return .throwUndefIfNot (← decOpnds (← getK j "a"))
  | "gpe" =>
    let b ← getK j "b"
    return .gcPreserveEnd (← if b.isNull then pure none else some <$> decOpnds b)
  | "cons" => return .conservative (← decOpnds (← getK j "a"))
  | "skip" => return .skip
  | "noop" => return .noop
  | "enter" =>
    let l ← getK j "l"
    return .enter (← if l.isNull then pure none else some <$> l.getInt?)
  | "ret" => return .ret (← decOptOpnd (← getK j "v"))
  | "phi" => return .phi (← (← (← getK j "v").getArr?).toList.mapM decOptOpnd)
  | "val" => return .val (← decOptOpnd (← getK j "v"))
  | "gl" => return .globalLoad
  | k => throw s!"bad stmt kind {k}"

def decIR (j : Json) : Except String IR := do
  let insts ← (← (← getK j "st").getArr?).mapM fun i => do
    return ({ stmt := ← decStmt (← getK i "s"), idfree := ← getBool i "f",
              nothrow := ← getBool i "n", nflds := ← decOptNat (← getK i "nf") } : Inst)
  let argIdfree ← (← (← getK j "ai").getArr?).mapM Json.getBool?
  return ⟨insts, ← getNat j "nargs", argIdfree⟩

def encNats (l : List Nat) : Json := Json.arr (l.map fun (n : Nat) => jint (n : Int)).toArray

/-- The alias partition: each set of size > 1 as its sorted members, sets ordered by their
least member. -/
def partition (s : IntDisjointSet) : JM Json := do
  let mut s := s
  let mut roots : Array Int := #[]
  for i in List.range s.parents.size do
    let (s', r) ← s.findRoot (i + 1)
    s := s'
    roots := roots.push r
  let groups := (List.range roots.size).filterMap fun i =>
    let r := roots[i]!
    let mem := (List.range roots.size).filter fun k => roots[k]! == r
    if mem.length > 1 && mem.head? == some i then some (mem.map (· + 1)) else none
  return Json.arr (groups.map encNats).toArray

def irCase (j : Json) : Except String Json := do
  let ir ← decIR j
  match analyzeEscapes ir with
  | .error e => return errJson e
  | .ok (estate, h) =>
    let es := estate.escapes.map (encInfo h none none)
    let part := match partition estate.aliasset with
      | .ok p => p
      | .error e => errJson e
    let ac := match argEscapeCache estate with
      | .ok (bits, al) => Json.mkObj [("e", Json.arr (bits.map fun b => jint b.toNat).toArray),
          ("al", Json.arr (al.map fun (a, b) => Json.arr #[jint a, jint b]).toArray)]
      | .error e => errJson e
    let ga := (Array.range estate.escapes.size).map fun i =>
      match getaliases estate (i + 1) with
      | .ok r => match r with | none => Json.null | some l => encNats l
      | .error e => errJson e
    return Json.mkObj [("es", Json.arr es), ("part", part), ("par", jints estate.aliasset.parents),
      ("rk", jints estate.aliasset.ranks), ("na", jints estate.nextalias), ("ac", ac), ("ga", Json.arr ga)]

def run (j : Json) : Except String Json := do
  match ← (← getK j "ea").getStr? with
  | "lat" => lattice j
  | "ir" => irCase j
  | op => throw s!"unknown escape op {op}"

end Escape

/-! ## `slot2ssa.jl` cases (`difftest/compiler/slot2ssa.jl`)

A case is `{"id": k, "s2s": "<op>", ..., "exp": <json>}`. IR values use the encoding of
`enc` in `difftest/compiler/slot2ssa.jl`; results are compared by `Json` equality, as for the
dominator-tree cases. -/

namespace S2S

open JuliaLean.Compiler.ssair
open Domtree (jint jints errJson ofJM decodeInts)

partial def decIRV (j : Json) : Except String IRV := do
  if let .ok s := j.getStr? then
    if s == "nothing" then return .nothing
    if s == "undef" then return .undefTok
    throw s!"bad IRV string {s}"
  let opt (k : String) : Except String (Option IRV) :=
    match j.getObjVal? k with
    | .ok v => some <$> decIRV v
    | .error _ => pure none
  let optVals (a : Json) : Except String (Array (Option IRV)) := do
    (← a.getArr?).mapM fun v => if v.isNull then pure none else some <$> decIRV v
  if hasK j "sl" then return .slot (← getInt j "sl")
  if hasK j "s" then return .ssa (← getInt j "s")
  if hasK j "ns" then return .newssa (← getInt j "ns")
  if hasK j "a" then return .arg (← getInt j "a")
  if hasK j "g" then return .glob (← (← getK j "g").getStr?)
  if hasK j "sym" then return .sym (← (← getK j "sym").getStr?)
  if hasK j "l" then return .lit (← (← getK j "l").getStr?)
  if hasK j "q" then return .quot (← (← getK j "q").getStr?)
  if hasK j "e" then
    return .expr (← (← getK j "e").getStr?) (← (← (← getK j "x").getArr?).mapM decIRV)
  if hasK j "goto" then return .goto (← getInt j "goto")
  if hasK j "gin" then return .gotoifnot (← decIRV (← getK j "gin")) (← getInt j "d")
  if hasK j "ret" then return .ret (some (← decIRV (← getK j "ret")))
  if hasK j "ret0" then return .ret none
  if hasK j "enter" then return .enter (← getInt j "enter") (← opt "sc")
  if hasK j "nv" then return .newvar (← getInt j "nv")
  if hasK j "phi" then return .phi (← decodeInts (← getK j "phi")) (← optVals (← getK j "v"))
  if hasK j "phic" then return .phic (← optVals (← getK j "phic"))
  if hasK j "ups" then return .upsilon (some (← decIRV (← getK j "ups")))
  if hasK j "ups0" then return .upsilon none
  if hasK j "pi" then return .pinode (← decIRV (← getK j "pi")) (← (← getK j "t").getStr?)
  throw s!"bad IRV {j.compress}"

partial def encIRV : IRV → Json
  | .nothing => Json.str "nothing"
  | .undefTok => Json.str "undef"
  | .slot n => Json.mkObj [("sl", jint n)]
  | .ssa n => Json.mkObj [("s", jint n)]
  | .newssa n => Json.mkObj [("ns", jint n)]
  | .arg n => Json.mkObj [("a", jint n)]
  | .glob g => Json.mkObj [("g", Json.str g)]
  | .sym x => Json.mkObj [("sym", Json.str x)]
  | .lit x => Json.mkObj [("l", Json.str x)]
  | .quot x => Json.mkObj [("q", Json.str x)]
  | .expr h args => Json.mkObj [("e", Json.str h), ("x", Json.arr (args.map encIRV))]
  | .goto l => Json.mkObj [("goto", jint l)]
  | .gotoifnot c d => Json.mkObj [("gin", encIRV c), ("d", jint d)]
  | .ret (some v) => Json.mkObj [("ret", encIRV v)]
  | .ret none => Json.mkObj [("ret0", Json.bool true)]
  | .enter cd (some sc) => Json.mkObj [("enter", jint cd), ("sc", encIRV sc)]
  | .enter cd none => Json.mkObj [("enter", jint cd)]
  | .newvar n => Json.mkObj [("nv", jint n)]
  | .phi e v => Json.mkObj [("phi", jints e),
      ("v", Json.arr (v.map fun o => match o with | some x => encIRV x | none => Json.null))]
  | .phic v => Json.mkObj
      [("phic", Json.arr (v.map fun o => match o with | some x => encIRV x | none => Json.null))]
  | .upsilon (some v) => Json.mkObj [("ups", encIRV v)]
  | .upsilon none => Json.mkObj [("ups0", Json.bool true)]
  | .pinode v t => Json.mkObj [("pi", encIRV v), ("t", Json.str t)]

def decCFG (j : Json) : Except String SCFG := do
  let bs ← (← (← getK j "b").getArr?).mapM fun b => do
    let b ← b.getArr?
    pure ({ first := ← b[0]!.getInt?, last := ← b[1]!.getInt?, preds := ← decodeInts b[2]!,
            succs := ← decodeInts b[3]! } : SBlock)
  pure ⟨bs, ← decodeInts (← getK j "idx")⟩

def encCFG (cfg : SCFG) : List (String × Json) :=
  [("b", Json.arr (cfg.blocks.map fun b =>
      Json.arr #[jint b.first, jint b.last, jints b.preds, jints b.succs])),
   ("idx", jints cfg.index)]

def encIR (ir : SIR) : Json :=
  Json.mkObj ([("stmts", Json.arr (ir.stmts.map encIRV)),
    ("nn", Json.arr (ir.newNodes.map fun n =>
      Json.arr #[jint n.pos, Json.bool n.attachAfter, encIRV n.stmt]))] ++ encCFG ir.cfg)

def decBools (j : Json) : Except String (Array Bool) := do (← j.getArr?).mapM Json.getBool?

def decInputs (j : Json) : Except String SSAInputs := do
  let bbs ← (← (← getK j "bbs").getArr?).mapM fun b => do
    if b.isNull then return none
    some <$> (← b.getArr?).mapM fun v => do
      let v ← v.getArr?
      pure ({ bottom := ← v[0]!.getBool?, undef := ← v[1]!.getBool?, typ := ← v[2]!.getStr?,
              needPi := ← v[3]!.getBool? } : VarIn)
  let sp ← (← (← getK j "sp").getArr?).mapM fun v =>
    if v.isNull then pure none else some <$> decIRV v
  pure { nargs := (← getInt j "nargs"),
         slotnames := ← (← (← getK j "names").getArr?).mapM Json.getStr?,
         bbStates := bbs, handler := ← decodeInts (← getK j "h"), sp }

def encSlotInfos (r : Array SlotInfo) : Json :=
  Json.arr (r.map fun si => Json.arr #[jints si.defs, jints si.uses])

def run (j : Json) : Except String Json := do
  let op ← (← getK j "s2s").getStr?
  match op with
  | "ssa" =>
    let code ← (← (← getK j "code").getArr?).mapM decIRV
    let ir : SIR := { stmts := code, nothrow := ← decBools (← getK j "nt"), cfg := ← decCFG j,
                      newNodes := #[] }
    let I ← decInputs j
    return ofJM encIR (slot2regSsa I ir)
  | "dsort" =>
    let code ← (← (← getK j "code").getArr?).mapM decIRV
    let nn ← (← (← getK j "nn").getArr?).mapM fun x => do
      let x ← x.getArr?
      pure ({ pos := ← x[0]!.getInt?, attachAfter := ← x[1]!.getBool?, stmt := ← decIRV x[2]! } :
        NewNode)
    let ir : SIR := { stmts := code, nothrow := ← decBools (← getK j "nt"), cfg := ← decCFG j,
                      newNodes := nn }
    return ofJM encIR (do domsortSsa! ir (← constructDomtree ir.cfg.domBlocks))
  | "fixup" =>
    let code ← (← (← getK j "code").getArr?).mapM decIRV
    let ir : SIR := { stmts := code, nothrow := ← decBools (← getK j "nt"), cfg := ← decCFG j,
                      newNodes := #[] }
    let sp ← (← (← getK j "sp").getArr?).mapM fun v =>
      if v.isNull then pure none else some <$> decIRV v
    let C : FixCtx := ⟨← (← (← getK j "names").getArr?).mapM Json.getStr?, sp⟩
    return ofJM (fun (r : SIR × Array IRV) => encIR { r.1 with stmts := r.2 })
      (fixupUses! C ir code (← decodeInts (← getK j "uses")) (← getInt j "slot")
        (← decIRV (← getK j "ssa")))
  | "scan" =>
    let code ← (← (← getK j "code").getArr?).mapM decIRV
    return ofJM encSlotInfos (scanSlotDefUse (← getInt j "nargs") (← getNat j "nslots") code)
  | "live" =>
    let cfg ← decCFG j
    return ofJM (fun (l : BlockLiveness) => Json.mkObj [("d", jints l.defBBs),
        ("l", match l.liveInBBs with | some x => jints x | none => Json.null)])
      (computeLiveIns cfg (← decodeInts (← getK j "defs")) (← decodeInts (← getK j "uses")))
  | "idf" =>
    let cfg ← decCFG j
    let live ← getK j "live"
    let li ← if live.isNull then pure none else some <$> decodeInts live
    let lv : BlockLiveness := ⟨← decodeInts (← getK j "defs"), li⟩
    return ofJM jints (do iteratedDominanceFrontier cfg lv (← constructDomtree cfg.domBlocks))
  | "redge" =>
    let ro ← decodeInts (← getK j "ro")
    let br ← decodeInts (← getK j "br")
    let a ← getInt j "x"
    let b ← getInt j "y"
    match ← (← getK j "k").getStr? with
    | "in" => return ofJM jint (renameIncomingEdge a b ro br)
    | "out" => return ofJM jint (renameOutgoingEdge a b ro br)
    | _ =>
      let p ← decIRV (← getK j "p")
      match p with
      | .phi e v => return ofJM encIRV (renamePhinodeEdges e v a ro br)
      | _ => throw "redge: not a phi"
  | "bfi" =>
    let cfg ← decCFG j
    let qs ← decodeInts (← getK j "q")
    return Json.arr (qs.map fun q => ofJM jint (blockForInst cfg q))
  | op => throw s!"unknown slot2ssa op {op}"

end S2S

/-! ## `inferencestate.jl` and `ssair/tarjan.jl` cases (`difftest/compiler/trycatch.jl`,
`tarjan.jl` and `datastructures.jl`)

A case is `{"id": k, "is": "<op>", ..., "exp": <json>}`; results are compared by `Json`
equality, as for the dominator-tree cases. -/

namespace InfState

open JuliaLean.Compiler.ssair JuliaLean.Compiler.inferencestate
open Domtree (jint jints errJson ofJM decodeInts decodeBlocks encodeBlocks)

def decStmt (j : Json) : Except String TCStmt := do
  let a ← j.getArr?
  let arg := a.getD 1 Json.null
  match ← (a.getD 0 Json.null).getStr? with
  | "g" => return .goto (← arg.getInt?)
  | "i" => return .gotoIfNot (← arg.getInt?)
  | "r" => return .ret (← arg.getBool?)
  | "e" => return .enter (← arg.getInt?)
  | "l" => return .leave (← (← arg.getArr?).toList.mapM fun t =>
      if t.isNull then pure none else some <$> t.getInt?)
  | "p" => return .popException (← arg.getInt?)
  | "n" => return .nothing
  | "o" => return .other
  | t => throw s!"unknown statement {t}"

def decTCBlock (j : Json) : Except String TCBlock := do
  let a ← j.getArr?
  return ⟨← a[0]!.getInt?, ← a[1]!.getInt?, ← a[2]!.getBool?⟩

def encInfo : Option HandlerInfo → Json
  | none => Json.null
  | some i => Json.mkObj [("h", jints i.handlers),
      ("at", Json.arr (i.handlerAt.map fun (a, b) => Json.arr #[jint a, jint b]))]

def encKill (s : KillState) : Json :=
  Json.mkObj [("scc", jints s.reach.scc),
    ("irr", Json.arr ((s.reach.scc.zip s.reach.irreducible).map fun (c, i) =>
      if c == 0 then Json.null else match i with | some b => Json.bool b | none => Json.str "undef")),
    ("b", encodeBlocks s.blocks),
    ("log", Json.arr (s.log.map fun
      | .edge a b => Json.arr #[jint a, jint b]
      | .block b => Json.arr #[jint b]))]

def runTarjan (j : Json) : Except String Json := do
  let bs ← decodeBlocks (← getK j "b")
  let kills ← Domtree.pairs (← getK j "k")
  match (do CFGReachability.new bs (← constructDomtree bs)) with
  | .error e => return Json.arr #[errJson e]
  | .ok r =>
    let mut s : KillState := ⟨r, bs, #[]⟩
    let mut out := #[encKill s]
    for (f, t) in kills do
      match reachKillEdge! s.reach s.blocks f t with
      | .ok s' => s := s'; out := out.push (encKill s')
      | .error e => out := out.push (errJson e); break
    return Json.arr out

def runBS (j : Json) : Except String Json := do
  let mut s := BSBMP.new (← getInt j "max")
  let mut out := #[]
  for op in ← (← getK j "ops").getArr? do
    let a ← op.getArr?
    let arg := a.getD 1 Json.null
    match ← a[0]!.getStr? with
    | "push" => s := s.push (← arg.getInt?)
    | "app" => s := s.append (← decodeInts arg).toList
    | "in" => out := out.push (Json.bool (s.mem (← arg.getInt?)))
    | "iter" => out := out.push (jints s.iterated.toArray)
    | "empty" => match s.isempty with
      | .ok (b, s') => s := s'; out := out.push (Json.bool b)
      | .error e => out := out.push (errJson e)
    | "pop" => match s.popfirst with
      | .ok (x, s') => s := s'; out := out.push (jint x)
      | .error e =>
        out := out.push (errJson e)
        -- Julia advances `min` before it finds the set empty
        if let .ok s' := s.advance then s := s'
    | t => throw s!"unknown op {t}"
  return Json.arr (out.push (Json.arr #[jints s.elems.toArray, jint s.min, Json.bool s.minExact]))

def runDU (j : Json) : Except String Json := do
  let mut t := TPDUM.new (← getInt j "n").toNat
  let mut out := #[]
  for op in ← (← getK j "ops").getArr? do
    let a ← op.getArr?
    let x := fun (i : Nat) => (a.getD i Json.null).getInt?
    let r : JM TPDUM ← match ← a[0]!.getStr? with
      | "count" => do pure (t.count! (← x 1))
      | "complete" => pure t.complete!
      | "push" => do pure (t.push (← x 1) (← x 2))
      | "kill" => do pure (t.kill! (← x 1) (← x 2))
      | "get" => do
        out := out.push (ofJM (fun l => jints l.toArray) (t.uses (← x 1)))
        pure (pure t)
      | o => throw s!"unknown op {o}"
    match r with
    | .ok t' => t := t'
    | .error e => out := out.push (errJson e)
  return Json.arr (out.push (Json.arr #[jints t.ssaUses, jints t.data]))

def run (j : Json) : Except String Json := do
  match ← (← getK j "is").getStr? with
  | "tc" =>
    let code ← (← (← getK j "c").getArr?).mapM decStmt
    let bbs ← if hasK j "b" then some <$> (← (← getK j "b").getArr?).mapM decTCBlock else pure none
    return ofJM encInfo (computeTryCatch code bbs)
  | "tj" => runTarjan j
  | "bs" => runBS j
  | "du" => runDU j
  | op => throw s!"unknown inferencestate op {op}"

end InfState

/-! ## `src/module.c`: scripts over binding partitions (`difftest/compiler/module.jl`) -/

namespace ModuleDiff
open JuliaLean.C.Module

def world (n : Nat) : Json := if n = typemaxWorld then (-1 : Int) else n

def kindBits (p : Part) : Nat :=
  let k := match p.kind with
    | .const => 0 | .constImport => 1 | .global => 2 | .implicitGlobal => 3 | .implicitConst => 4
    | .explicit => 5 | .imported => 6 | .failed => 7 | .declared => 8 | .guard => 9
    | .undefConst => 10 | .backdatedConst => 11 | .cyclicExplicit => 12 | .cyclicImported => 13
  let f := p.flags
  k + (if f.exported then 0x10 else 0) + (if f.deprecated then 0x20 else 0)
    + (if f.depwarn then 0x40 else 0) + (if f.implExported then 0x80 else 0)
    + (if f.implDeprecated then 0x100 else 0)

def encBId (b : BId) : Json := .arr #[b.mod, b.name]

def encRestr : Restr → Json
  | .null => .null
  | .val v => v
  | .type t => s!"t{t}"
  | .binding b => encBId b

def encPart (p : Part) : Json := .arr #[kindBits p, encRestr p.restr, world p.minW, world p.maxW]

def encBinding (b : BId) (v : Binding) : Json :=
  .arr #[encBId b, v.publicp, (v.value.map Lean.toJson).getD .null, .arr (v.parts.map encPart).toArray,
    .arr (v.backedges.map fun
      | .binding e => encBId e | .method _ => "m" | .code _ _ => "c").toArray]

def encSt (n k : Nat) (s : St) : Json :=
  .mkObj [("b", .arr ((List.range n).flatMap fun m => (List.range k).filterMap fun x =>
      (s.find? ⟨m, x⟩).map (encBinding ⟨m, x⟩)).toArray),
    ("m", .arr (s.methods.map fun m => Json.bool m.valid).toArray)]

def decOp (j : Json) : Except String Op := do
  let a ← j.getArr?
  let nat (i : Nat) : Except String Nat := a[i]!.getNat?
  let bool (i : Nat) : Except String Bool := a[i]!.getBool?
  let bid (i : Nat) : Except String BId := do return ⟨← nat i, ← nat (i + 1)⟩
  let opt (i : Nat) : Except String (Option Nat) :=
    if a[i]!.isNull then pure none else some <$> nat i
  match ← a[0]!.getStr? with
  | "using" => return .addUsing (← nat 1) (← nat 2) (← bool 3)
  | "import" => return .importName (← nat 1) (← nat 2) (← nat 3) (← nat 4) (← bool 5) (← bool 6)
  | "module" => return .importMod (← bid 1) (← nat 3)
  | "const" => return .constant (← bid 1) (← opt 3)
  | "global" => return .declGlobal (← bid 1) (← opt 3) (← bool 4)
  | "assign" => return .assign (← bid 1) (← nat 3)
  | "public" => return .declPublic (← nat 1) (← (← a[2]!.getArr?).toList.mapM Json.getNat?) (← bool 3)
  | "visibility" => return .visibility (← bid 1) (← nat 3)
  | "deprecate" => return .deprecate (← bid 1) (← nat 3)
  | "delete" => return .delete (← bid 1)
  | "lookup" => return .lookupName (← bid 1) (← nat 3)
  | "isdefined" => return .isdefined (← bid 1) (← bool 3) (← nat 4)
  | "moduleof" => return .moduleOf (← bid 1)
  | "method" => return .method (← nat 1) (← bid 2)
  | "call" => return .call (← nat 1)
  | s => throw s!"bad op {s}"

def fuel : Nat := 200

def run (j : Json) : Except String Json := do
  let n ← (← getK j "n").getNat?
  let ops ← (← (← getK j "ops").getArr?).toList.mapM decOp
  let mut s := St.init n (← (← getK j "w").getNat?)
  let mut out := #[]
  for op in ops do
    match op.run fuel s with
    | .ok v s' => s := s'; out := out.push (.arr #[v, s'.world])
    | .error (.jl _) s' => s := s'; out := out.push (.arr #["error", s'.world])
    | .error (.assertion _) s' => s := s'; out := out.push (.arr #["AssertionError", s'.world])
    | .error e s' => s := s'; out := out.push (.arr #[reprStr e, s'.world])
  return (encSt n (← (← getK j "k").getNat?) s).mergeObj (.mkObj [("r", .arr out)])

end ModuleDiff
/-! ## `IncrementalCompact` cases (`difftest/compiler/compact.jl`)

A case is `{"id": k, "ic": "<op>", ..., "exp": <json>}`. The encoding of statements is the one of
that file. Its result is the list of what every step gave. -/

namespace CompactDiff

open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR
open Domtree (jint jints errJson decodeInts)

partial def decLit : Json → Except String Lit
  | .null => pure .nothing
  | .bool b => pure (.bool b)
  | .num n => return .int (← (Json.num n).getInt?)
  | .arr #["p", a, b] => return .pr (← decLit a) (← decLit b)
  | .arr #["p", a] => return .pr1 (← decLit a)
  | .arr #["t", .bool b] => return .token b
  | .arr a => return .big (← (a.getD 1 .null).getInt?)
  | _ => throw "literal"

def encLit : Lit → Json
  | .nothing => .null
  | .bool b => .bool b
  | .int n => jint n
  | .big n => .arr #["b", jint n]
  | .pr a b => .arr #["p", encLit a, encLit b]
  | .pr1 a => .arr #["p", encLit a]
  | .token b => .arr #["t", .bool b]

def decOpnd (j : Json) : Except String Opnd := do
  if let .arr a := j then
    let id := (a.getD 1 .null).getInt?
    match a[0]! with
    | .str "s" => return .ssa (← id)
    | .str "o" => return .old (← id)
    | .str "n" => return .new (← id)
    | .str "a" => return .arg (← id)
    | _ => pure ()
  return .lit (← decLit j)

def encOpnd : Opnd → Json
  | .ssa n => .arr #["s", jint n]
  | .old n => .arr #["o", jint n]
  | .new n => .arr #["n", jint n]
  | .arg n => .arr #["a", jint n]
  | .lit v => encLit v

def decOpt (j : Json) : Except String (Option Opnd) :=
  if j == .str "u" then pure none else some <$> decOpnd j

def encOpt : Option Opnd → Json
  | none => .str "u"
  | some v => encOpnd v

def decTy : Json → Except String Ty
  | .str "any" => pure .any
  | .str "bot" => pure .bottom
  | .str "not" => pure .nothing
  | .str "bool" => pure .bool
  | .str "int" => pure .int
  | .str "big" => pure .big
  | .str "tup" => pure .tup
  | .str "str" => pure .str
  | .num n => return .union (← (Json.num n).getNat?)
  | .arr a => return .const (← decLit (a.getD 1 .null))
  | _ => throw "type"

def encTy : Ty → Json
  | .any => "any" | .bottom => "bot" | .nothing => "not" | .bool => "bool" | .int => "int"
  | .big => "big" | .tup => "tup" | .str => "str" | .union m => jint m | .intBool => "ib"
  | .const v => .arr #["c", encLit v]

def decList (f : Json → Except String α) (j : Json) : Except String (List α) := do
  return (← (← j.getArr?).mapM f).toList

def encList (f : α → Json) (l : List α) : Json := .arr (l.map f).toArray

def decStmt (j : Json) : Except String Stmt := do
  let a ← j.getArr?
  let g := fun i => a.getD i Json.null
  match ← a[0]!.getStr? with
  | "v" => return .val (← decOpnd (g 1))
  | "g" => return .goto (← (g 1).getInt?)
  | "gn" => return .gotoifnot (← decOpnd (g 1)) (← (g 2).getInt?)
  | "r" => return .ret (← decOpt (g 1))
  | "e" => return .enter (← (g 1).getInt?) (← decOpt (g 2))
  | "x" => return .expr (← (g 1).getInt?) (← decList decOpnd (g 2))
  | "l" => return .leave (← decList decOpnd (g 1))
  | "t" => return .throwUndefIfNot (← decOpnd (g 1))
  | "pi" => return .pi (← decOpnd (g 1)) (← decTy (g 2))
  | "phi" => return .phi (← decList (·.getInt?) (g 1)) (← decList decOpt (g 2))
  | "pc" => return .phic (← decList decOpt (g 1))
  | "up" => return .upsilon (← decOpt (g 1))
  | s => throw s!"statement {s}"

def encStmt : Stmt → Json
  | .val v => .arr #["v", encOpnd v]
  | .goto l => .arr #["g", jint l]
  | .gotoifnot c d => .arr #["gn", encOpnd c, jint d]
  | .ret v => .arr #["r", encOpt v]
  | .enter d s => .arr #["e", jint d, encOpt s]
  | .expr f args => .arr #["x", jint f, encList encOpnd args]
  | .leave args => .arr #["l", encList encOpnd args]
  | .throwUndefIfNot c => .arr #["t", encOpnd c]
  | .pi v t => .arr #["pi", encOpnd v, encTy t]
  | .phi e vs => .arr #["phi", encList jint e, encList encOpt vs]
  | .phic vs => .arr #["pc", encList encOpt vs]
  | .upsilon v => .arr #["up", encOpt v]

def decInst (j : Json) : Except String Inst := do
  let a ← j.getArr?
  return ⟨← decStmt a[0]!, ← decTy a[1]!, UInt32.ofNat (← a[2]!.getNat?), ← a[3]!.getInt?⟩

def encInst (i : Inst) : Json :=
  .arr #[encStmt i.stmt, encTy i.ty, jint i.flag.toNat, jint i.line]

def decNew (j : Json) : Except String NewInstruction := do
  let a ← j.getArr?
  return { stmt := ← decStmt a[0]!, ty := ← decTy a[1]!, flag := UInt32.ofNat (← a[2]!.getNat?)
           line := ← if a[3]! == .null then pure none else some <$> a[3]!.getInt? }

def encNew (n : NewInst) : Json := .arr #[encInst n.inst, jint n.info.pos, .bool n.info.attachAfter]

def decBlock (j : Json) : Except String SBlock := do
  let a ← j.getArr?
  return ⟨← a[0]!.getInt?, ← a[1]!.getInt?, ← decodeInts a[2]!, ← decodeInts a[3]!⟩

def encBlock (b : SBlock) : Json := .arr #[jint b.first, jint b.last, jints b.preds, jints b.succs]

def encIR (ir : IRCode) : Json :=
  .mkObj [("s", .arr (ir.stmts.map encInst)), ("b", .arr (ir.cfg.blocks.map encBlock)),
          ("i", jints ir.cfg.index), ("n", .arr (ir.newNodes.map encNew))]

/-- The whole state, with the original IR and its new nodes as far as they are not compacted. -/
def encState (c : Compact) : Json :=
  .mkObj [("r", .arr ((c.result.extract 0 (c.resultIdx - 1).toNat).map fun i =>
            match i with | some i => encInst i | none => "undef")),
          ("rn", .arr (c.ssaRename.map fun r => .arr #[encOpnd r.val, .bool r.refined])),
          ("u", jints c.usedSsas), ("nu", jints c.newNewUsedSsas), ("lf", jints c.lateFixup),
          ("p", jints c.perm), ("nn", .arr (c.newNewNodes.map encNew)),
          ("pn", .arr (c.pendingNodes.map encNew)),
          ("pp", jints (c.pendingPerm.map (·.1))),
          ("b", .arr (c.cfg.resultBBs.map encBlock)), ("br", jints c.cfg.renameSucc),
          ("st", jints #[c.idx, c.resultIdx, c.activeBB, c.activeResultBB, c.newNodesIdx])]

/-- The part of `⊑` that the test types need. -/
def tyLe (a b : Ty) : Bool :=
  a == b || a == .bottom || b == .any || match a, b with
    | .const v, b => v.typeof == b
    | .nothing, .const .nothing => true
    | _, _ => false

/-- One operation between two steps. The result is what Julia returns. -/
def runOp (old : Int) (a : Array Json) : Except String (IR.CM Json) := do
  let g := fun i => a.getD i Json.null
  match ← a[0]!.getStr? with
  | "here" =>
    let n ← decNew (g 1); let rev ← (g 2).getBool?
    return do return jint (← insertNodeHere n rev)
  | "ins" =>
    let before ← decOpnd (g 1); let n ← decNew (g 2); let after ← (g 3).getBool?
    return do return encOpnd (← insertNode before n after)
  | "del" => return do deleteInstHere; return .null
  | "set" =>
    let v ← decStmt (g 2)
    match ← decOpnd (g 1) with
    | .lit (.int i) => return do setIdx i v; return .null
    | .old i => return do setOld i v; return .null
    | x => return do setSSA x v; return .null
  | "re" => return do
      let c ← get
      match (← c.res (c.resultIdx - 1)).stmt with
      | .phi _ values => return .bool (← reprocessPhiNode tyLe values old)
      | _ => throw "not a phi"
  | "ty" => let x ← decOpnd (g 1); return do return encTy (← (← get).argextype x)
  | "get" => let x ← decOpnd (g 1); return do return encInst (← (← get).get x)
  | "dom" =>
    let x ← decOpnd (g 1); let y ← decOpnd (g 2)
    return do
      let c ← get
      let dt ← constructDomtree (SCFG.domBlocks ⟨c.cfg.resultBBs, #[]⟩)
      return .bool (← c.dominatesSSA dt x y)
  | s => throw s!"operation {s}"

/-- Runs `m` and logs what `enc` gives, or the exception. `none` after an exception. -/
def step (enc : α → Compact → Json) (m : IR.CM α) (c : Compact) (log : Array Json) :
    Option (α × Compact) × Array Json :=
  match m.run c with
  | .ok (x, c) => (some (x, c), log.push (enc x c))
  | .error e => (none, log.push (errJson e))

def used (c : Compact) : Json :=
  match c.oracleCheck with
  | .ok b => .arr #[.bool b, jint c.idx, jint c.resultIdx, jint c.activeBB, jint c.activeResultBB]
  | .error e => errJson e

def runCompact (j : Json) : Except String Json := do
  let bad := fun (e : String) => pure (Json.arr #[errJson e])
  let args := (← (← (← getK j "args").getArr?).mapM decTy)
  let code := (← (← (← getK j "code").getArr?).mapM decInst)
  let blocks := (← (← (← getK j "b").getArr?).mapM decBlock)
  let allow ← (← getK j "cfg").getBool?
  let full ← (← getK j "full").getBool?
  let ops ← (← getK j "ops").getArr?
  let mut ir : IRCode := ⟨code, args, ⟨blocks, (blocks.extract 1 blocks.size).map (·.first)⟩, #[]⟩
  let mut log : Array Json := #[]
  for p in ← (← getK j "pre").getArr? do
    let a ← p.getArr?
    if (← a[0]!.getStr?) == "set" then
      let s ← decStmt a[2]!
      match ir.modify (← a[1]!.getInt?) ({ · with stmt := s }) with
      | .ok ir' => ir := ir'
      | .error e => return ← bad e
    else
      match ir.insertNode (← a[1]!.getInt?) (← decNew a[2]!) (← a[3]!.getBool?) with
      | .ok (ir', id) => ir := ir'; log := log.push (jint id)
      | .error e => return ← bad e
  let mut c : Compact ← match Compact.new ir allow with
    | .ok c => pure c
    | .error e => return ← bad e
  for k in [0:1000] do
    let (r, log') := step (fun x c => .arr #[match x with
      | some (a, b) => .arr #[jint a, jint b] | none => .null, used c,
      if full then encState c else .null]) next c log
    log := log'
    let some (x, c') := r | return .arr log
    c := c'
    let some (old, _) := x | break
    for op in ← (ops.getD k (.arr #[])).getArr? do
      let m ← runOp old (← op.getArr?)
      let (r, log') := step (fun x c => .arr #[x, used c, if full then encState c else .null]) m c log
      log := log'
      let some (_, c') := r | return .arr log
      c := c'
  log := log.push (encState c)
  let (r, log') := step (fun ir c => .arr #[encIR ir, used c]) finish c log
  log := log'
  let some (ir2, _) := r | return .arr log
  -- once more
  match compact! ir2 allow with
  | .ok ir3 => return .arr (log.push (encIR ir3))
  | .error e => return .arr (log.push (errJson e))

def run (j : Json) : Except String Json := do
  match ← (← getK j "ic").getStr? with
  | "cbb" =>
    match computeBasicBlocks (← (← (← getK j "code").getArr?).mapM decStmt) with
    | .ok cfg => return .arr #[.arr (cfg.blocks.map encBlock), jints cfg.index]
    | .error e => return errJson e
  | "run" => runCompact j
  | "sroa" | "adce" =>
    let args := (← (← (← getK j "args").getArr?).mapM decTy)
    let code := (← (← (← getK j "code").getArr?).mapM decInst)
    let blocks := (← (← (← getK j "b").getArr?).mapM decBlock)
    let new ← (← (← getK j "new").getArr?).mapM fun n => do
      let a ← n.getArr?
      return (⟨← decInst a[0]!, ⟨← a[1]!.getInt?, ← a[2]!.getBool?⟩⟩ : NewInst)
    let ir : IRCode := ⟨code, args, ⟨blocks, (blocks.extract 1 blocks.size).map (·.first)⟩, new⟩
    if (← (← getK j "ic").getStr?) == "sroa" then
      match passes.Immutable.sroaPass ir (← (← getK j "swap").getBool?) with
      | .ok ir => return encIR ir
      | .error e => return errJson e
    match passes.Adce.adcePass ir with
    | .ok (ir, made) => return .arr #[encIR ir, .bool made]
    | .error e => return errJson e
  | op => throw s!"unknown op {op}"

end CompactDiff
/-! ## `ssair/passes.jl` cases (`difftest/compiler/cfg_simplify.jl`)

A case is `{"id": k, "ps": "cfg", "v": "pinned" or "fixed", "s": <statements>, "t": <the statements
with type Union{}>, "b": <blocks>, "exp": <json>}`. -/

namespace PassesDiff

open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR
open Domtree (jint jints decodeInts ofJM)

def decOp (j : Json) : Except String Opnd := do
  if let .ok n := j.getInt? then return .ssa n
  let a ← j.getArr?
  let arg := a.getD 1 Json.null
  match ← a[0]!.getStr? with
  | "l" => return .lit (.int (← arg.getInt?))
  | "b" => return .lit (.bool (← arg.getBool?))
  | "n" => return .lit .nothing
  | "a" => return .arg (← arg.getInt?)
  | t => throw s!"unknown operand {t}"

def encOp : Opnd → Json
  | .ssa n => jint n
  | .old n => Json.arr #["o", jint n]
  | .new n => Json.arr #["N", jint n]
  | .arg n => Json.arr #["a", jint n]
  | .lit .nothing => Json.arr #["n"]
  | .lit (.bool b) => Json.arr #["b", Json.bool b]
  | .lit (.int n) => Json.arr #["l", jint n]
  | .lit (.big n) => Json.arr #["B", jint n]
  | .lit (.pr ..) | .lit (.pr1 _) | .lit (.token _) => "unmodelled"

def decOpt (j : Json) : Except String (Option Opnd) :=
  if j.isNull then pure none else some <$> decOp j

def encOpt : Option Opnd → Json
  | none => Json.null
  | some v => encOp v

def decStmt (j : Json) : Except String Stmt := do
  let a ← j.getArr?
  let x := a.getD 1 Json.null
  let y := a.getD 2 Json.null
  let list (j : Json) := do (← j.getArr?).toList.mapM decOp
  let opts (j : Json) := do (← j.getArr?).toList.mapM decOpt
  match ← a[0]!.getStr? with
  | "v" => return .val (← decOp x)
  | "g" => return .goto (← x.getInt?)
  | "i" => return .gotoifnot (← decOp x) (← y.getInt?)
  | "r" => return .ret (← decOpt x)
  | "e" => return .enter (← x.getInt?) none
  | "x" => return .expr (← x.getInt?) (← list y)
  | "l" => return .leave (← list x)
  | "p" => return .phi (← decodeInts x).toList (← opts y)
  | "c" => return .phic (← opts x)
  | "u" => return .upsilon (← decOpt x)
  | t => throw s!"unknown statement {t}"

def encStmt : Stmt → Json
  | .val v => Json.arr #["v", encOp v]
  | .goto l => Json.arr #["g", jint l]
  | .gotoifnot c l => Json.arr #["i", encOp c, jint l]
  | .ret v => Json.arr #["r", encOpt v]
  | .enter l _ => Json.arr #["e", jint l]
  | .expr f args => Json.arr #["x", jint f, Json.arr (args.map encOp).toArray]
  | .leave args => Json.arr #["l", Json.arr (args.map encOp).toArray]
  | .throwUndefIfNot c => Json.arr #["t", encOp c]
  | .pi v _ => Json.arr #["P", encOp v]
  | .phi es vs => Json.arr #["p", jints es.toArray, Json.arr (vs.map encOpt).toArray]
  | .phic vs => Json.arr #["c", Json.arr (vs.map encOpt).toArray]
  | .upsilon v => Json.arr #["u", encOpt v]

def decSBlock (j : Json) : Except String SBlock := do
  let a ← j.getArr?
  return ⟨← a[0]!.getInt?, ← a[1]!.getInt?, ← decodeInts a[2]!, ← decodeInts a[3]!⟩

def encSBlock (b : SBlock) : Json := Json.arr #[jint b.first, jint b.last, jints b.preds, jints b.succs]

/-- The parts of SROA for mutable objects: `"ps"` is `mut` or `fin`. -/
def runMutable (j : Json) (what : String) : Except String Json := do
  let blocks ← (← (← getK j "b").getArr?).mapM decSBlock
  let nothrow ← decodeInts (← getK j "nt")
  let mut stmts : Array Inst := #[]
  for s in ← (← getK j "s").getArr? do
    let flag := if nothrow.contains (stmts.size + 1) then Optimize.IR_FLAG_NOTHROW else 0
    stmts := stmts.push { stmt := ← decStmt s, flag }
  let cfg : SCFG := ⟨blocks, (blocks.extract 1 blocks.size).map (·.first)⟩
  let ir : IRCode := { stmts, argtypes := #[.any, .any, .any], cfg }
  let uses ← (← (← getK j "u").getArr?).toList.mapM fun u => do
    let a ← u.getArr?
    let kind ← match ← a[0]!.getStr? with
      | "getfield" => pure passes.Mutable.UseKind.getfield
      | "isdefined" => pure .isdefined
      | "finalizer" => pure .finalizer
      | k => throw s!"unknown use {k}"
    return (kind, ← a[1]!.getInt?)
  let du : passes.Mutable.DefUse := ⟨uses, (← decodeInts (← getK j "d")).toList⟩
  let alloc ← (← getK j "a").getInt?
  let enc := fun (ir : IRCode) => Json.mkObj [("s", Json.arr (ir.stmts.map (encStmt ·.stmt))),
    ("n", Json.arr (ir.newNodes.map fun n =>
      Json.arr #[jint n.info.pos, Json.bool n.info.attachAfter, encStmt n.inst.stmt]))]
  if what == "mut" then
    return ofJM enc (passes.Mutable.sroaMutables ir (← (← getK j "nf").getNat?) alloc du)
  return ofJM enc (passes.Mutable.tryResolveFinalizer ir alloc (← (← getK j "f").getInt?) du)

def run (j : Json) : Except String Json := do
  let what ← (← getK j "ps").getStr?
  if what != "cfg" then return (← runMutable j what)
  let blocks ← (← (← getK j "b").getArr?).mapM decSBlock
  let bottoms ← decodeInts (← getK j "t")
  let mut stmts : Array Inst := #[]
  for s in ← (← getK j "s").getArr? do
    let ty := if bottoms.contains (stmts.size + 1) then Ty.bottom else .any
    stmts := stmts.push { stmt := ← decStmt s, ty }
  let ir : IRCode := { stmts, argtypes := #[], cfg := ⟨blocks, (blocks.extract 1 blocks.size).map (·.first)⟩ }
  let v ← match ← (← getK j "v").getStr? with
    | "pinned" => pure passes.Version.pinned
    | "fixed" => pure passes.Version.fixed
    | v => throw s!"unknown version {v}"
  return ofJM (fun (s, b) => Json.mkObj [("s", Json.arr (s.map encStmt)), ("b", Json.arr (b.map encSBlock))])
    (passes.cfgSimplify v ir)

end PassesDiff
/-! ## `ssair/irinterp.jl` cases (`difftest/compiler/irinterp.jl`)

A case is `{"id": k, "ii": "run", ...}` for one IR, or `{"id": k, "ii": "<call>", "args": [...]}` for
one call of a transfer function or lattice operation. -/

namespace IrInterp

open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR JuliaLean.Compiler.ssair.irinterp
open Domtree (jint jints errJson decodeInts encodeBlocks)

def decTy (j : Json) : Except String Ty := do
  if let .ok b := j.getBool? then return .const (.bool b)
  if let .ok n := j.getInt? then return .const (.int n)
  match ← j.getStr? with
  | "0" => return .bottom
  | "I" => return .int
  | "B" => return .bool
  | "BI" => return .intBool
  | "A" => return .any
  | "N" => return .nothing
  | t => throw s!"unknown type {t}"

def encTy : Ty → Json
  | .const (.bool b) => Json.bool b
  | .const (.int n) => jint n
  | .bottom => "0"
  | .int => "I"
  | .bool => "B"
  | .intBool => "BI"
  | .any => "A"
  | .nothing | .const .nothing => "N"
  | t => Json.str (toString (repr t))

def decOpnd (j : Json) : Except String Opnd := do
  if let .ok b := j.getBool? then return .lit (.bool b)
  if let .ok n := j.getInt? then return .lit (.int n)
  let a ← j.getArr?
  match ← a[0]!.getStr? with
  | "s" => return .ssa (← a[1]!.getInt?)
  | "a" => return .arg (← a[1]!.getInt?)
  | t => throw s!"unknown operand {t}"

def encOpnd : Opnd → Json
  | .ssa n => Json.arr #["s", jint n]
  | .arg n => Json.arr #["a", jint n]
  | .lit (.bool b) => Json.bool b
  | .lit (.int n) => jint n
  | v => Json.str (toString (repr v))

def callNames : List String := ["egal", "not", "ifelse", "add", "slt", "sdiv", "assertInt"]

def decStmt (j : Json) : Except String IR.Stmt := do
  let a ← j.getArr?
  let x := a.getD 1 Json.null
  match ← a[0]!.getStr? with
  | "n" => return .nothing
  | "v" => return .val (← decOpnd x)
  | "g" => return .goto (← x.getInt?)
  | "i" => return .gotoifnot (← decOpnd x) (← a[2]!.getInt?)
  | "r" => return .ret (← if a.size == 1 then pure none else some <$> decOpnd x)
  | "e" => return .enter (← x.getInt?) none
  | "p" => return .phi (← decodeInts x).toList (← (← a[2]!.getArr?).toList.mapM fun v =>
      if v.isNull then pure none else some <$> decOpnd v)
  | "pi" => return .pi (← decOpnd x) (← decTy a[2]!)
  | "u" => return .throwUndefIfNot (← decOpnd x)
  | "l" => return .leave [← decOpnd x]
  | "c" =>
    match callNames.idxOf? (← x.getStr?) with
    | some i => return .expr i (← (a.toList.drop 2).mapM decOpnd)
    | none => throw "unknown call"
  | t => throw s!"unknown statement {t}"

def encStmt : IR.Stmt → Json
  | .val (.lit .nothing) => Json.arr #["n"]
  | .val v => Json.arr #["v", encOpnd v]
  | .goto l => Json.arr #["g", jint l]
  | .gotoifnot c d => Json.arr #["i", encOpnd c, jint d]
  | .ret none => Json.arr #["r"]
  | .ret (some v) => Json.arr #["r", encOpnd v]
  | .enter d _ => Json.arr #["e", jint d]
  | .phi e vs => Json.arr #["p", jints e.toArray,
      Json.arr (vs.map fun v => match v with | some v => encOpnd v | none => Json.null).toArray]
  | .pi v t => Json.arr #["pi", encOpnd v, encTy t]
  | .throwUndefIfNot c => Json.arr #["u", encOpnd c]
  | .leave args => Json.arr (#[(Json.str "l")] ++ (args.map encOpnd).toArray)
  | .expr f args => Json.arr (#[Json.str "c", Json.str (callNames.getD f.toNat "?")] ++ (args.map encOpnd).toArray)
  | s => Json.str (toString (repr s))

def jflag (f : UInt32) : Json := jint f.toNat

def encErr (e : String) : Json :=
  if e == "outOfBudget" then Json.mkObj [("err", "Hang")] else errJson e

def encResult (r : Result) : Json :=
  let ir := r.sv.ir
  Json.mkObj [("rt", encTy r.rt), ("nt", Json.bool r.nothrow), ("nu", Json.bool r.noub),
    ("c", Json.arr (ir.stmts.map (encStmt ·.stmt))), ("t", Json.arr (ir.stmts.map (encTy ·.ty))),
    ("f", Json.arr (ir.stmts.map (jflag ·.flag))), ("b", encodeBlocks ir.cfg.domBlocks),
    ("r", jints r.sv.ssaRefined.toArray),
    ("du", Json.arr #[jints r.sv.tpdum.ssaUses, jints r.sv.tpdum.data, Json.bool r.sv.tpdum.complete])]

def runCase (j : Json) : Except String Json := do
  let code ← (← (← getK j "c").getArr?).mapM decStmt
  let types ← (← (← getK j "t").getArr?).mapM decTy
  let flags ← decodeInts (← getK j "f")
  let stmts : Array Inst := (code.zip (types.zip flags)).map fun (s, t, f) =>
    { stmt := s, ty := t, flag := f.toNat.toUInt32 }
  let blocks ← (← (← getK j "b").getArr?).mapM fun b => do
    let b ← b.getArr?
    return ({ first := ← b[2]!.getInt?, last := ← b[3]!.getInt?, preds := ← decodeInts b[0]!,
              succs := ← decodeInts b[1]! } : SBlock)
  let cfg : SCFG := ⟨blocks, (blocks.extract 1 blocks.size).map (·.first)⟩
  let types (k : String) : Except String (Array Ty) := do
    -- the first argument is the function itself
    return #[.const .nothing] ++ (← (← (← getK j k).getArr?).mapM decTy)
  let ext ← getK j "x"
  let ext ← if ext.isNull then pure none else (some ·.toList) <$> decodeInts ext
  let ir : IR.IRCode := { stmts, argtypes := ← types "w", cfg }
  match (do irAbstractConstantPropagation smallInterp 5000 (← IRSV.new smallInterp ir (← types "g")) ext) with
  | .ok r => return encResult r
  | .error e => return encErr e

def run (j : Json) : Except String Json := do
  let op ← (← getK j "ii").getStr?
  if op == "run" then return ← runCase j
  let args ← (← (← getK j "args").getArr?).toList.mapM decTy
  match op, args with
  | "merge", [a, b] => return encTy (tmergeTy a b)
  | "le", [a, b] => return Json.bool (leTy a b)
  | "meet", [a, b] => return encTy (tmeetTy a b)
  | op, args =>
    let some f := callNames.idxOf? op | throw s!"unknown irinterp op {op}"
    match callTy f args with
    | .ok (t, fl) => return Json.arr #[encTy t, jflag fl]
    | .error e => return encErr e

end IrInterp
/-! ## `JuliaLowering/src/linear_ir.jl` cases (`difftest/compiler/linear_ir.jl`)

A case is `{"id": k, "lin": "lambda", ...}`, a lambda before the pass. The answer has the
statements of the model, or its error, and for each oracle what the tree and the statements do.
The driver compares them with Julia, because it runs Julia only on programs that end. -/

namespace LinIR

open JuliaLean.JuliaLowering.linear_ir

def jnat (n : Nat) : Json := Json.num (Lean.JsonNumber.fromNat n)
def jint (n : Int) : Json := Json.num (Lean.JsonNumber.fromInt n)

def decFn : String → Except String Fn
  | "egal" => pure .egal | "getfield" => pure .getfield | "not_int" => pure .notInt
  | "iterate" => pure .iterate | "rethrow" => pure .rethrow | "colon" => pure .colon
  | "lg" => pure .lg | "mt" => pure .mt | "cd" => pure .cd | "cx" => pure .cx | "thr" => pure .thr
  | "other" => pure .other | f => throw s!"unknown function {f}"

def encFn : Fn → String
  | .egal => "egal" | .getfield => "getfield" | .notInt => "not_int" | .iterate => "iterate"
  | .rethrow => "rethrow" | .colon => "colon" | .lg => "lg" | .mt => "mt" | .cd => "cd"
  | .cx => "cx" | .thr => "thr" | .other => "other"

/-- Labels are numbers: `loop-exit` is -1, `loop-cont` is -2, `n#cont` is `-10 - n`. -/
def decLab (n : Int) : Lab :=
  if n = -1 then .loopExit else if n = -2 then .loopCont
  else if n < 0 then .cont (-n - 10).toNat else .name n.toNat

/-- Trees are `["head", payload?, children...]`. -/
partial def decEx (j : Json) : Except String Ex := do
  let a ← j.getArr?
  let arg := a.getD 1 Json.null
  let kids (n : Nat) (k : K) : Except String Ex :=
    return .mk k (← (a.toList.drop n).mapM decEx)
  match ← (a.getD 0 Json.null).getStr? with
  | "bindingid" => return leaf (.bindingid (← arg.getNat?))
  | "int" => return leaf (.int (← arg.getInt?))
  | "bool" => return leaf (.bool (← arg.getBool?))
  | "nothing" => return leaf .nothing
  | "top" => return leaf (.top (← decFn (← arg.getStr?)))
  | "core" => return leaf (.core (← decFn (← arg.getStr?)))
  | "the_exception" => return leaf .theException
  | "placeholder" => return leaf .placeholder
  | "tombstone" => return leaf .tombstone
  | "symboliclabel" => return leaf (.symboliclabel (decLab (← arg.getInt?)))
  | "symbolicgoto" => return leaf (.symbolicgoto (decLab (← arg.getInt?)))
  | "symbolicblock" => kids 2 (.symbolicblock (decLab (← arg.getInt?)))
  | "break" => kids 2 (.brk (decLab (← arg.getInt?)))
  | "call" => kids 1 .call | "=" => kids 1 .assign | "block" => kids 1 .block
  | "return" => kids 1 .ret | "removable" => kids 1 .removable | "&&" => kids 1 .and
  | "||" => kids 1 .or | "if" => kids 1 .ite | "trycatchelse" => kids 1 .trycatchelse
  | "tryfinally" => kids 1 .tryfinally | "_while" => kids 1 .while_ | "_do_while" => kids 1 .doWhile
  | "isdefined" => kids 1 .isdefined | "newvar" => kids 1 .newvar
  | h => throw s!"unknown head {h}"

partial def encEx (e : Ex) : Json :=
  let node (h : String) := Json.arr (#[Json.str h] ++ (e.children.map encEx).toArray)
  let one (h : String) (x : Json) := Json.arr #[Json.str h, x]
  match e.head with
  | .ssavalue i => one "ssavalue" (jnat i) | .slot i => one "slot" (jnat i)
  | .label i => one "label" (jnat i) | .globalref f => one "globalref" (.str (encFn f))
  | .int n => one "int" (jint n) | .bool b => one "bool" (.bool b)
  | .top f => one "top" (.str (encFn f)) | .core f => one "core" (.str (encFn f))
  | .nothing => node "nothing" | .theException => node "the_exception"
  | .call => node "call" | .assign => node "=" | .ret => node "return" | .goto => node "goto"
  | .gotoifnot => node "gotoifnot" | .enter => node "enter" | .leave => node "leave"
  | .popException => node "pop_exception" | .isdefined => node "isdefined"
  | .newvar => node "newvar"
  | _ => node "?"

def decBinding (j : Json) : Except String BInfo := do
  let a ← j.getArr?
  let kind ← match a.getD 0 Json.null with
    | .str "local" => pure BKind.localVar
    | .str "argument" => pure .argument
    | j => .global <$> (do decFn (← (← j.getArrVal? 0).getStr?))
  let flags ← (← (a.getD 1 Json.null).getStr?).toList.mapM fun c => pure (c == '1')
  match flags with
  | [ssa, defined, assigned, once, captured] => return ⟨kind, ssa, defined, assigned, once, captured⟩
  | _ => throw "bad binding"

def encOutcome : JuliaLean.JuliaLowering.linear_ir.Outcome → Json
  | .ret v => .str s!"ret {v.code}" | .throw v => .str s!"throw {v.code}"
  | .stuck => "stuck" | .fuel => "fuel"

def encResult (r : Result) : Json :=
  Json.arr #[encOutcome r.out, Json.arr (r.log.map jint).toArray, jnat r.oracle.length]

def natList (j : Json) : Except String (List Nat) := do (← j.getArr?).toList.mapM Json.getNat?

def run (j : Json) : Except String Json := do
  let lam : Lambda := {
    bindings := ← (← (← getK j "b").getArr?).toList.mapM decBinding
    params := ← natList (← getK j "p")
    locals := ← natList (← getK j "l")
    body := ← decEx (← getK j "t") }
  match compileLambda fuel lam with
  | .error e => return Json.mkObj [("err", (reprStr e).splitOn "." |>.getLast!)]
  | .ok code =>
    let oracles ← (← (← getK j "o").getArr?).toList.mapM fun s =>
      return (← s.getStr?).toList.map (· == '1')
    let args := [V.fn .lg, .int 7]
    return Json.mkObj [
      ("chk", Json.arr #[labelsInRange code, ssaDominated code, balanced code]), ("code", Json.arr (code.map encEx).toArray),
      ("tree", Json.arr (oracles.map fun o => encResult (runTree 400 lam args o)).toArray),
      ("flat", Json.arr (oracles.map fun o => encResult (runFlat 3000 code args o)).toArray)]

end LinIR
/-! ### Scope analysis of JuliaLowering (`difftest/compiler/scope_analysis.jl`) -/

namespace ScopeDiff
open JuliaLean.JuliaLowering.scope
open JuliaLean.Proofs.JuliaLowering.src.closure_conversion (covered resolved)

def heads : List (String × H) := [
  ("identifier", .identifier), ("placeholder", .placeholder), ("bindingid", .bindingid),
  ("lambdabindings", .lambdabindings), ("tombstone", .tombstone), ("nothing", .nothing),
  ("value", .value), ("symboliclabel", .symboliclabel), ("symbolicgoto", .symbolicgoto),
  ("label", .label), ("symbol", .symbol), ("quote", .quote), ("top", .top), ("core", .core),
  ("globalref", .globalref), ("inert", .inert), ("syntaxinert", .syntaxinert), ("meta", .meta_),
  ("inbounds", .inbounds), ("inline", .inline), ("noinline", .noinline), ("loopinfo", .loopinfo),
  ("toplevel", .toplevel), ("module", .module_), ("softscope", .softscope),
  ("scope_block", .scopeBlock), ("neutral_scope", .neutralScope), ("hard_scope", .hardScope),
  ("lambda", .lambda), ("toplevel_lambda", .toplevelLambda), ("generated_lambda", .generatedLambda),
  ("method_defs", .methodDefs), ("no_method_defs", .noMethodDefs), ("function_decl", .functionDecl),
  ("function_type", .functionType), ("method", .method), ("_opaque_closure", .opaqueClosure),
  ("local", .local_), ("global", .global), ("decl", .decl), ("always_defined", .alwaysDefined),
  ("constdecl", .constdecl), ("=", .assign),
  ("assign_or_constdecl_if_global", .assignOrConstdeclIfGlobal),
  ("global_if_global", .globalIfGlobal), ("relayered_global", .relayeredGlobal),
  ("islocal", .islocal), ("isglobal", .isglobal), ("locals", .locals),
  ("thisfunction", .thisfunction), ("assert", .assert), ("static_eval", .staticEval),
  ("foreignsymbol", .foreignsymbol), ("call", .call), ("block", .block), ("if", .if_),
  ("elseif", .elseif), ("&&", .and), ("||", .or), ("trycatchelse", .trycatchelse),
  ("tryfinally", .tryfinally), ("_while", .while_), ("_do_while", .doWhile),
  ("symbolicblock", .symbolicblock), ("break", .break_), ("return", .return_),
  ("isdefined", .isdefined)]
def headName (h : H) : String := match h with
  | .other s => s
  | h => ((heads.find? (·.2 == h)).map (·.1)).getD "?"
def headOf (s : String) : H := (heads.lookup s).getD (.other s)

def optNat : Json → Except String (Option Nat)
  | .null => pure none
  | j => some <$> j.getNat?

partial def tree (j : Json) : Except String Syn := do
  let a ← j.getArr?
  let fl := (← a[6]!.getStr?).toList
  let layer := (a[4]!.getNat?).toOption.getD 0
  let leaf := a[7]!.isNull
  let cs ← if leaf then pure #[] else a[7]!.getArr?
  return .mk (headOf (← a[0]!.getStr?)) {
      str := (← a[1]!.getStr?), id := (← a[2]!.getNat?), self := (← a[3]!.getNat?), layer,
      mod := (← optNat a[5]!), leaf, internal := fl.contains 'i', isDestructuredArg := fl.contains 'd',
      isCalled := fl.contains 'c', nospecialize := fl.contains 'n', specialize := fl.contains 's',
      isKwcallSelf := fl.contains 'k', thisfunctionOriginal := fl.contains 't' }
    (← cs.toList.mapM tree)

partial def outTree (e : Syn) : Json :=
  let h := headName e.head
  if e.head == .lambdabindings then Json.arr #[h, e.attr.id, e.attr.self]
  else if e.head == .bindingid then Json.arr #[h, e.attr.id]
  else if e.attr.leaf then Json.arr #[h, e.attr.str]
  else Json.arr #[h, Json.arr (e.children.map outTree).toArray]

def kindName : Kind → String
  | .local_ => "local" | .global => "global" | .argument => "argument"
  | .staticParameter => "static_parameter" | .typevar => "typevar" | .destructuredArg => "?"

def oNat : Option Nat → Json | some n => n | none => .null

def binding (b : BindingInfo) : Json :=
  let bits := [b.isConst, b.isSsa, b.isInternal, b.isAmbiguousLocal, b.unboxed, b.isNospecialize,
    b.isSpecialize, b.isRead, b.isCalled, b.isAssigned, b.isAssignedOnce, b.isCaptured, b.isAlwaysDefined]
  Json.arr #[b.name, kindName b.kind, oNat b.mod, b.lambdaId,
    String.ofList (bits.map fun x => if x then '1' else '0'),
    match b.type with | none => .null | some t => outTree t]

def initBinding (id : Nat) (j : Json) : Except String BindingInfo := do
  let a ← j.getArr?
  let bits := (← a[4]!.getStr?).toList.map (· == '1')
  let g (i : Nat) := bits.getD i false
  let k ← match ← a[1]!.getStr? with
    | "local" => pure Kind.local_ | "global" => pure .global | "argument" => pure .argument
    | s => throw s!"kind {s}"
  unless a[5]!.isNull do throw "initial binding with a type"
  return {
    id, name := (← a[0]!.getStr?), kind := k, mod := (← optNat a[2]!), lambdaId := (← a[3]!.getNat?),
    isConst := g 0, isSsa := g 1, isInternal := g 2, isAmbiguousLocal := g 3, unboxed := g 4,
    isNospecialize := g 5, isSpecialize := g 6, isRead := g 7, isCalled := g 8, isAssigned := g 9,
    isAssignedOnce := g 10, isCaptured := g 11, isAlwaysDefined := g 12 }

def pairs (l : List Json) : Json := Json.arr l.toArray

def state (nl : Nat) (s : St) (out : Syn) : Json :=
  let ly (l : Nat) : Int := if l < nl then l else -1
  let varLt (a b : NameKey × Nat) : Bool :=
    a.1.name < b.1.name || (a.1.name == b.1.name &&
      (ly a.1.layer < ly b.1.layer || (ly a.1.layer == ly b.1.layer && a.2 < b.2)))
  let scopes := s.scopes.map fun c => Json.arr #[c.parentId, c.lambdaId, c.isPermeable, c.isLifted,
    pairs ((sortBy varLt c.vars).map fun (k, v) => Json.arr #[k.name, Lean.toJson (ly k.layer), v]),
    match c.localsCapt with
    | none => .null
    | some l => pairs ((sortBy (fun a b => decide (a.1 < b.1)) l).map fun (k, v) => Json.arr #[k, v])]
  let ckLt (a b : ClosureKey) : Bool := a.binding < b.binding || (a.binding == b.binding && a.lam < b.lam)
  let clos := (sortBy (fun a b => ckLt a.1 b.1) s.closureBindings).map fun (k, v) => Json.arr #[k.binding,
    k.lam, Lean.toJson v.nameStack, Lean.toJson v.lambdas,
    Lean.toJson (sortBy (fun a b => decide (a < b)) v.captSp)]
  Json.arr #[pairs (s.bindings.map binding), pairs scopes, pairs clos, outTree out]

partial def lambdas (e : Syn) : List Syn :=
  (if e.head == .lambda || e.head == .toplevelLambda || e.head == .generatedLambda then [e] else [])
    ++ e.children.flatMap lambdas

/-- Pseudo-random choices, with `true` in about one of `2 ^ bias` places. -/
def choices (seed bias : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 =>
    let s := (seed * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
    ((s >>> 40) % 2 ^ bias == 0) :: choices s bias n

/-- The variables about which the pass makes a claim that one of `tries` random paths breaks: read or
captured before it has a value, or assigned after a closure without a box captured it. -/
def violations (st : St) (out : Syn) (tries : Nat) : List String :=
  (lambdas out).flatMap fun lam => match lam.children with
    | lbs :: _ :: _ :: body =>
      let own := (((st.scopes[lbs.attr.id - 1]?.bind (·.localsCapt)).getD []).filter (!·.2)).map (·.1)
      let bs := own.filterMap fun i => st.bindings[i - 1]?
      let bs := bs.filter fun b => (b.unboxed && b.isCaptured) || (b.kind == .local_ && b.isAlwaysDefined)
      let wrong (evs : List Ev) (b : BindingInfo) : Bool :=
        !definedOk b.id (b.kind == .argument) evs || (b.unboxed && !frozenOk b.id false evs)
      let bad (t : Nat) : List String :=
        match seqE (exec (st.duEnv lbs.attr.id []) 200) body (choices (t * 7919 + 13) (t % 4 + 1) 200) with
        | none => []
        | some (evs, _, _) => (bs.filter (wrong evs)).map (·.name)
      if bs.isEmpty then [] else ((List.range tries).findSome? fun t =>
        let l := bad t; if l.isEmpty then none else some l).getD []
    | _ => []

/-- Whether `Input.wf` holds for every candidate of every lambda, with all heads allowed. -/
def wellFormed (st : St) (out : Syn) : Bool :=
  (lambdas out).all fun lam => match lam.children with
    | lbs :: _ :: _ :: body =>
      let own := (((st.scopes[lbs.attr.id - 1]?.bind (·.localsCapt)).getD []).filter (!·.2)).map (·.1)
      let bs := (own.filterMap fun i => st.bindings[i - 1]?).filter fun b =>
        b.isAssignedOnce && (b.kind == .local_ || b.kind == .argument)
      let cands := bs.map (·.id)
      let names := fnamesL body
      cands.all fun v => names.contains v ||
        Input.wf (fun _ => true) { env := st.duEnv lbs.attr.id [], cands, body, v }
    | _ => false

/-- A tree after closure conversion (`difftest/compiler/closure_conversion.jl`). -/
partial def ccTree (e : Syn) : Json :=
  let h := headName e.head
  if e.head == .lambdabindings then Json.arr #[h, e.attr.id, e.attr.self]
  else if e.head == .bindingid then Json.arr #[h, e.attr.id]
  else if e.attr.leaf then Json.arr #[h, e.attr.str, oNat e.attr.mod]
  else Json.arr #[h, Json.arr (e.children.map ccTree).toArray]

/-- What `convert_closures` leaves behind: the bindings, the variables of each lambda, the tree. -/
def ccState (s : St) (out : Syn) : Json :=
  let bs := s.bindings.map fun b => match binding { b with type := none }, b.type with
    | .arr a, some t => Json.arr (a.set! 5 (ccTree t))
    | j, _ => j
  let scopes := s.scopes.map fun c => match c.localsCapt with
    | none => .null
    | some l => pairs ((sortBy (fun a b => decide (a.1 < b.1)) l).map fun (k, v) => Json.arr #[k, v])
  Json.arr #[pairs bs, pairs scopes, ccTree out]

def run (j : Json) : Except String Json := do
  let layers ← (← (← getK j "layers").getArr?).toList.mapM fun p => do
    let a ← p.getArr?; return (← a[0]!.getNat?, ← a[1]!.getBool?)
  let defined ← (← (← getK j "defined").getArr?).toList.mapM fun p => do
    let a ← p.getArr?; return (← a[0]!.getNat?, ← a[1]!.getStr?)
  let init ← (← (← getK j "init").getArr?).toList.zipIdx.mapM fun (b, i) => initBinding (i + 1) b
  let env : Env := { ctxLayer := (← getNat j "ctx"), enableSoftScopes := (← getBool j "soft"), defined }
  let t ← tree (← getK j "tree")
  match (resolveScopes env t).run { bindings := init, layers } with
  | .ok (out, s) =>
    if (← (← getK j "sc").getStr?) == "rules" then
      let l := Rules.wrong env { bindings := init, layers } s defaultFuel t
      return if l.isEmpty then .bool true else .str (reprStr l)
    if (← (← getK j "sc").getStr?) == "closures" then
      let some (mod, _) := layers[env.ctxLayer]? | throw "layer"
      return match (convertClosures mod out).run { st := s } with
        | .ok (out, s) => if resolved s.st 0 out then ccState s.st out else "unresolved binding"
        | .error (.lowering c) => Json.arr #["err", c]
        | .error .internal => Json.arr #["err", "internal"]
        | .error .fuel => Json.arr #["err", "fuel"]
    if (← (← getK j "sc").getStr?) == "validate" then
      let some (mod, _) := layers[env.ctxLayer]? | throw "layer"
      let some (raw, cs) := convertRaw mod s out | throw "closure conversion failed"
      return .bool (covered s out cs raw)
    if (← (← getK j "sc").getStr?) == "behaviour" then
      -- `exp` has what Julia did for each oracle. `evalT` has to do the same, and `evalS` too unless
      -- it finds a wrong claim of the box analysis (`bad`, which counts as an answer if not `strict`).
      let some (mod, _) := layers[env.ctxLayer]? | throw "layer"
      let strict ← getBool j "strict"
      let show_ (r : Option Seen) : Json := match r with
        | some r => Json.arr #[r.out, Lean.toJson r.log]
        | none => "out of fuel"
      match (convertClosures mod out).run { st := s } with
      | .error _ => throw "closure conversion failed"
      | .ok (conv, cs) =>
        let exps ← (← getK j "exp").getArr?
        let runs ← ((← (← getK j "oracles").getArr?).zip exps).mapM fun (o, exp) => do
          let o ← (← o.getArr?).mapM (·.getBool?)
          let a := runS 400 s out o.toList
          let b := runT 400 cs conv o.toList
          let bad := a.any (·.out == "bad")
          -- After `bad` two captured variables can be undefined. Which one is read first is up to
          -- linear_ir.jl, so only the kind of the error counts.
          let undef (r : Json) := match r with
            | .arr #[.str r, _] => r.startsWith "UndefVarError"
            | _ => false
          let logOf (r : Json) := match r with | .arr #[_, l] => l | _ => .null
          return if bad && !strict then
              if undef exp && undef (show_ b) && logOf exp == logOf (show_ b) then exp else show_ b
            else if a == b then show_ b else Json.mkObj [("S", show_ a), ("T", show_ b)]
        return Json.arr runs
    if (← (← getK j "sc").getStr?) == "wf" then return .bool (wellFormed s out)
    if (← (← getK j "sc").getStr?) == "paths" then
      return Lean.toJson (!(violations s out (← getNat j "tries")).isEmpty)
    if (← (← getK j "sc").getStr?) == "names" then
      return Lean.toJson (violations s out (← getNat j "tries"))
    return state layers.length s out
  | .error (.lowering c) => return Json.arr #["err", c]
  | .error .internal => return Json.arr #["err", "internal"]
  | .error .fuel => throw "out of fuel"

end ScopeDiff

/-! ### Function definitions of JuliaLowering (`difftest/compiler/desugar_functions.jl`) -/
namespace FunctionDiff
open Lean (Json)
open JuliaLean.JuliaLowering.functions

def nat (j : Json) : Except String Nat := j.getNat?
def arr (j : Json) : Except String (List Json) := return (← j.getArr?).toList

partial def ty (j : Json) : Except String Ty :=
  match j with
  | .null => return .any
  | .arr #["v", t] => return .vec (← ty t)
  | .arr #["o", t] => return .orNothing (← ty t)
  | _ => return .nm (← nat j)
def cty : Json → Except String CTy
  | .arr #["a", n] => return .atom (← nat n)
  | .arr #["v", n] => return .vec (← nat n)
  | j => throw s!"type {j.compress}"
def val : Json → Except String V
  | .arr #["i", n] => return .int (← n.getInt?)
  | .arr #["f", n] => return .flt (← n.getInt?)
  | .arr #["s", n] => return .str (← nat n)
  | .arr #["n"] => return .nothing
  | .arr #["v", n] => return .vec (← nat n)
  | .arr #["t", c] => return .type (← cty c)
  | j => throw s!"value {j.compress}"
partial def ex : Json → Except String E
  | .arr #["var", x] => return .var (← nat x)
  | .arr #["call", n, es] => return .call (← n.getInt?) (← (← arr es).mapM ex)
  | j => return .lit (← val j)
def param (j : Json) : Except String Param := do
  match ← arr j with
  | n :: t :: _ => return { name := ← nat n, ty := ← ty t }
  | _ => throw "param"
def third (j : Json) : Json := (j.getArrVal? 2).toOption.getD .null
def opt (f : Json → Except String α) : Json → Except String (Option α)
  | .null => return none
  | j => some <$> f j
def nt (j : Json) : Except String NT := do
  (← arr j).mapM fun p => match p with
    | .arr #[n, v] => return (← nat n, ← val v)
    | _ => throw "nt"
def getDef (j : Json) : Except String Def := do
  return {
    sp := ← (← arr (← getK j "sp")).mapM fun p => do let p ← param p; return { name := p.name, ub := p.ty }
    req := ← (← arr (← getK j "req")).mapM param
    opt := ← (← arr (← getK j "opt")).mapM fun p => return (← param p, ← ex (third p))
    va := ← opt param (← getK j "va")
    kws := ← (← arr (← getK j "kws")).mapM fun p => return (← param p, ← opt ex (third p))
    rest := ← getBool j "rest" }

def encC : CTy → Json
  | .atom n => .arr #["a", n]
  | .vec n => .arr #["v", n]
def encV : V → Json
  | .int n => .arr #["i", Lean.toJson n]
  | .flt n => .arr #["f", Lean.toJson n]
  | .str n => .arr #["s", n]
  | .nothing => .arr #["n"]
  | .vec n => .arr #["v", n]
  | .type c => .arr #["t", encC c]
def lst (l : List Json) : Json := .arr l.toArray
def encErr : Err → Json
  | .undefVar x => .arr #["undefvar", x]
  | .undefKw x => .arr #["undefkw", x]
  | .method => .arr #["method"]
  | .type => .arr #["type"]
def encR (r : Except Err Out × List Int) : Json :=
  let o := match r.1 with
    | .ok o => lst [lst (o.args.map encV), lst (o.va.map encV),
        lst (o.rest.map fun (n, v) => .arr #[n, encV v]),
        lst (o.sp.map fun | none => .null | some c => encC c)]
    | .error e => encErr e
  .arr #[o, Lean.toJson r.2]

/-- The methods: function, static parameters, number of arguments, vararg. -/
def encMethods (d : Def) : Json :=
  let one (m : JuliaLean.JuliaLowering.functions.Method) : Json :=
    let extra := match m.fn with
      | .main => 1 | .kwcall => 3 | .body => 2 + (if d.rest then 1 else 0)
    .arr #[match m.fn with | .main => "main" | .kwcall => "kwcall" | .body => "body",
      lst (m.sp.map fun t => (t.name : Json)),
      Lean.toJson (m.ps.length + extra + (if m.va.isSome then 1 else 0)), m.va.isSome]
  lst ((desugar d).map one)

def run (j : Json) : Except String Json := do
  let d ← getDef j
  let g ← nt (← getK j "g")
  -- With `"rules"`, the results of Julia: list the calls that differ from the manual. Calls that fail
  -- by the manual are left out.
  let rules ← arr (← getK j "rules")
  let calls ← (← arr (← getK j "calls")).mapM fun c => do
    match c with
    | .arr #[kws, args] =>
      let kws ← nt kws
      let args ← (← arr args).mapM val
      return encR (if rules.isEmpty then call d g kws args else Rules.call d g kws args)
    | _ => throw "call"
  if !rules.isEmpty then
    let bad := (calls.zip rules).zipIdx.filter fun ((c, r), _) =>
      c != r && (c.getArrVal? 0 >>= (·.getArrVal? 0) >>= (·.getArr?)).isOk
    return lst (bad.map fun (_, i) => Lean.toJson (i + 1))
  return .arr #[encMethods d, lst calls]

end FunctionDiff

/-! ### Calls with keywords and ccall (JuliaLowering/src/desugaring.jl, difftest/compiler/desugar_calls.jl)

`{"cl":"kw","args":[[name or null, e], ...],"params":[["kw"|"pair", x, e] | ["splat", n, [[x, e], ...]], ...]}`
and `{"cl":"c","args":[[isAny, e], ...]}`. An expression is an integer, `["var", x]`, `["set", x, e]` or
`["log", n, e]`. The variables 0 to 2 start with 1 to 3. -/
namespace CallDiff
open Lean (Json)
open JuliaLean.JuliaLowering.calls
open FunctionDiff (nat arr)

partial def ex : Json → Except String E
  | .arr #["var", x] => return .var (← nat x)
  | .arr #["set", x, e] => return .set (← nat x) (← ex e)
  | .arr #["log", n, e] => return .log (← n.getInt?) (← ex e)
  | j => return .lit (← j.getInt?)
def kv : Json → Except String (Name × E)
  | .arr #[x, e] => return (← nat x, ← ex e)
  | j => throw s!"kv {j.compress}"
def kw : Json → Except String Kw
  | .arr #["kw", x, e] => return .kw (← nat x) (← ex e)
  | .arr #["pair", x, e] => return .pair (← nat x) (← ex e)
  | .arr #["splat", n, l] => return .splat (← n.getInt?) (← (← arr l).mapM kv)
  | j => throw s!"kw {j.compress}"
def arg : Json → Except String Arg
  | .arr #[.null, e] => return .pos (← ex e)
  | .arr #[x, e] => return .kw (← nat x) (← ex e)
  | j => throw s!"arg {j.compress}"

def run (j : Json) : Except String Json := do
  let s : S := { env := fun x => x + 1 }
  let args ← arr (← getK j "args")
  let ((nt, vs), s) ← if (← (← getK j "cl").getStr?) == "kw" then
      pure (expandCall { args := ← args.mapM arg, params := ← (← arr (← getK j "params")).mapM kw } s)
    else do
      let l ← args.mapM fun
        | .arr #[b, e] => return (← b.getBool?, ← ex e)
        | _ => throw "carg"
      let (vs, s) := expandCcall l s
      pure (([], vs), s)
  let j := fun {α} [Lean.ToJson α] (a : α) => Lean.toJson a
  return .arr #[j (nt.map fun (x, v) => (.arr #[j x, j v] : Json)), j vs, j [s.env 0, s.env 1, s.env 2], j s.log]
end CallDiff

/-! ### `new` in constructors (JuliaLowering/src/desugaring.jl, difftest/compiler/desugar_structs.jl)

`{"sn":["any"|"int"|"float", ...],"news":[[semi, [[n, v] | [n, [v, ...]], ...]], ...]}`. A value is
`{"i":n}`, `{"h":n}` or `{"s":n}`. -/
namespace StructDiff
open Lean (Json)
open JuliaLean.JuliaLowering.structs
open FunctionDiff (nat arr lst)

def val (j : Json) : Except String V := do
  if hasK j "i" then return .int (← (← getK j "i").getInt?)
  if hasK j "h" then return .half (← (← getK j "h").getInt?)
  return .str (← nat (← getK j "s"))
def encV : V → Json
  | .int n => Json.mkObj [("i", Lean.toJson n)]
  | .half n => Json.mkObj [("h", Lean.toJson n)]
  | .str n => Json.mkObj [("s", n)]
def arg : Json → Except String Arg
  | .arr #[n, .arr vs] => return .splat (← n.getInt?) (← vs.toList.mapM val)
  | .arr #[n, v] => return .one (← n.getInt?) (← val v)
  | j => throw s!"arg {j.compress}"
def new : Json → Except String New
  | .arr #[s, as] => return { semi := ← s.getBool?, args := ← (← arr as).mapM arg }
  | j => throw s!"new {j.compress}"
def fty : Json → Except String FTy
  | .str "any" => return .any
  | .str "int" => return .int
  | .str "float" => return .float
  | j => throw s!"type {j.compress}"

def run (j : Json) : Except String Json := do
  let fields ← (← arr (← getK j "sn")).mapM fty
  let news ← (← arr (← getK j "news")).mapM new
  let rs := (List.finRange news.length).map fun i =>
    let (r, log) := (construct fields news i).run []
    (.arr #[match r with
      | .ok vs => lst (vs.map encV)
      | .error e => match e with
        | .many => "many" | .few => "few" | .inexact => "inexact" | .method => "method" | .alloc => "alloc",
      Lean.toJson log] : Json)
  return .arr #[minInitialized fields news, lst rs]
end StructDiff
/-! ### Desugaring of assignments (`difftest/compiler/desugar_assign.jl`)

A case is `{"id": k, "da": tree}`. The answer has the tree after the pass or its error, and what the
program does before and after the pass. -/

namespace DesugarAssign

open JuliaLean.JuliaLowering.desugar

def allF : List F := [
    .lg, .arr, .add, .mul, .lt, .eq, .pairArrow, .colon, .tyInt, .tyAny, .kf, .mat, .box, .itr,
    .setindex, .getindex, .firstindex, .lastindex, .length, .indexedIterate, .rest, .splitRest,
    .iterate, .getproperty, .setproperty, .broadcasted, .broadcastedKwsyntax, .andand, .oror,
    .dotview, .dotgetproperty, .identity, .materialize, .materializeB, .band, .first,
    .linearIndices, .addInt, .iteratorSize, .sizeUnknown, .arrayFor, .push, .product, .filter,
    .generator, .flatten, .collect, .notInt, .vect, .hcat, .typedHcat, .vcat, .typedVcat, .hvcat,
    .typedHvcat, .hvcatRows, .typedHvcatRows, .hvncat, .typedHvncat, .merge, .isempty, .string,
    .convert, .broadcastFunction, .getfield, .tuple, .applyIterate, .kwcall, .namedTuple,
    .typeassert, .isa, .egal, .applyType]

/-- The last part of the name of a constructor. -/
def shortName [Repr α] (x : α) : String := ((reprStr x).splitOn ".").getLast!

def fTable : Std.HashMap String F := .ofList (allF.map fun f => (shortName f, f))

/-- The heads without a value. -/
def heads : List (String × K) := [
  ("placeholder", .placeholder), ("nothing", .nothing), ("hard_scope", .hardScope),
  ("neutral_scope", .neutralScope), ("require_existing_locals", .requireExistingLocals),
  ("call", .call), ("block", .block), ("=", .assign), ("local", .local_), ("decl", .decl),
  ("always_defined", .alwaysDefined), ("removable", .removable), ("if", .if_), ("&&", .and),
  ("||", .or), ("scope_block", .scopeBlock), ("_while", .while_), ("_do_while", .doWhile),
  ("assert", .assert), ("->", .arrow), ("dotcall", .dotcall), ("tuple", .tuple), ("...", .splat),
  ("ref", .ref), (".", .dot), ("dotop", .dotop), ("parameters", .parameters), ("kw", .kw),
  ("::", .dcl), ("comparison", .comparison), (".&&", .dotand), (".||", .dotor), ("op=", .update),
  (".op=", .dotupdate), (".=", .dotassign), ("let", .let_), ("for", .for_), ("while", .whileSrc),
  ("iteration", .iteration), ("in", .in_), ("filter", .filter), ("outer", .outer),
  ("generator", .generator), ("comprehension", .comprehension),
  ("typed_comprehension", .typedComprehension), ("break", .break_), ("continue", .continue_),
  ("vect", .vect), ("hcat", .hcat), ("typed_hcat", .typedHcat), ("vcat", .vcat),
  ("typed_vcat", .typedVcat), ("row", .row), ("nrow", .nrow), ("ncat", .ncat),
  ("typed_ncat", .typedNcat), ("curly", .curly), ("string", .string)]

def headTable : Std.HashMap String K := .ofList heads

def decNm (n : Int) : Nm := if n = -1 then .begin_ else if n = -2 then .end_ else .user n.toNat

/-- Trees are `["head", value?, children...]`. -/
partial def decEx (j : Json) : Except String Ex := do
  let a ← j.getArr?
  let arg := a.getD 1 Json.null
  let decF (o : Orig) : Except String Ex := do
    let s ← arg.getStr?
    let some f := fTable[s]? | throw s!"unknown function {s}"
    return lf (.fn o f)
  match ← (a.getD 0 Json.null).getStr? with
  | "x" => return lf (.ident (decNm (← arg.getInt?)))
  | "symbol" => return lf (.symbol (decNm (← arg.getInt?)))
  | "int" => return lf (.int (← arg.getInt?))
  | "bool" => return lf (.bool (← arg.getBool?))
  | "ident" => decF .ident | "top" => decF .top | "core" => decF .core
  | h =>
    let some k := headTable[h]? | throw s!"unknown head {h}"
    return .mk k (← (a.toList.drop 1).mapM decEx)

/-- New names get the numbers of the order in which they are in the tree. -/
abbrev Num := StateM (List Nat × List Nat)

def numNew (n : Nat) : Num Nat := do
  let (a, b) ← get
  match a.idxOf? n with
  | some i => return i
  | none => set (a ++ [n], b); return a.length
def numSsa (n : Nat) : Num Nat := do
  let (a, b) ← get
  match b.idxOf? n with
  | some i => return i
  | none => set (a, b ++ [n]); return b.length

partial def encEx (e : Ex) : Num String := do
  let nm : Nm → Num String
    | .user n => return s!"\"x\",{n}"
    | .begin_ => return "\"x\",-1"
    | .end_ => return "\"x\",-2"
    | .new n => return s!"\"new\",{← numNew n}"
  let node (h : String) : Num String := do
    return "[" ++ ",".intercalate (s!"\"{h}\"" :: (← e.cs.mapM encEx)) ++ "]"
  let lab : Lab → String
    | .loopExit => "loop-exit" | .loopCont => "loop-cont" | .name n => s!"b{n}"
  match e.k with
  | .ident x => return s!"[{← nm x}]"
  | .symbol x => return s!"[\"symbol\",{((← nm x).splitOn ",").getLast!}]"
  | .ssa n => return s!"[\"ssa\",{← numSsa n}]"
  | .int n => return s!"[\"int\",{n}]"
  | .bool b => return s!"[\"bool\",{b}]"
  | .fn o f => return s!"[\"{shortName o}\",\"{shortName f}\"]"
  | .symbolicblock l => node s!"symbolicblock {lab l}"
  | .brk l => node s!"break {lab l}"
  | k => match heads.find? (·.2 == k) with
    | some (h, _) => node h
    | none => return "?"

def encResult (r : Result) : Json :=
  Json.arr #[.str r.out, Json.arr (r.log.map fun n => Json.num (Lean.JsonNumber.fromInt n)).toArray]

def run (j : Json) : Except String Json := do
  let e ← decEx (← getK j "da")
  let src := ("src", encResult (JuliaLean.JuliaLowering.desugar.run 2000 e))
  match desugar 400 e with
  | .error err => return Json.mkObj [("err", shortName err), src]
  | .ok out =>
    let fixed := match desugar 400 e (fixed := true) with
      | .ok out => JuliaLean.JuliaLowering.desugar.run 2000 out
      | .error _ => ⟨"error", []⟩
    return Json.mkObj [("fixed", encResult fixed), ("tree", (encEx out).run' ([], []) |>.run), src,
      ("out", encResult (JuliaLean.JuliaLowering.desugar.run 2000 out))]

end DesugarAssign

end CompilerDiff

open CompilerDiff in
def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut E : CEnv := default
  let mut tns : List (String × TnInfo) := []
  let mut R : ReinferDiff.Tables := {}
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    if line.all Char.isWhitespace then continue
    match Json.parse line with
    | .error e => stdout.putStrLn (Json.mkObj [("error", s!"parse: {e}")]).compress
    | .ok j =>
      if hasK j "lin" then
        let id := (j.getObjVal? "id").toOption.getD Json.null
        stdout.putStrLn (Json.mkObj [("id", id), match LinIR.run j with
          | .ok r => ("r", r)
          | .error e => ("error", e)]).compress
      else if hasK j "da" then
        let id := (j.getObjVal? "id").toOption.getD Json.null
        stdout.putStrLn (Json.mkObj [("id", id), match DesugarAssign.run j with
          | .ok r => ("r", r)
          | .error e => ("error", e)]).compress
      else if hasK j "dt" || hasK j "ea" || hasK j "s2s" || hasK j "is" || hasK j "mod" || hasK j "ic" || hasK j "ps" || hasK j "ii" || hasK j "sc" || hasK j "fd" || hasK j "cl" || hasK j "sn" then
        let id := (j.getObjVal? "id").toOption.getD Json.null
        match (if hasK j "ea" then Escape.run j else if hasK j "s2s" then S2S.run j
            else if hasK j "is" then InfState.run j
            else if hasK j "mod" then ModuleDiff.run j
            else if hasK j "ic" then CompactDiff.run j
            else if hasK j "ps" then PassesDiff.run j
            else if hasK j "ii" then IrInterp.run j
            else if hasK j "sc" then ScopeDiff.run j
            else if hasK j "sn" then StructDiff.run j
            else if hasK j "cl" then CallDiff.run j
            else if hasK j "fd" then FunctionDiff.run j
            else Domtree.run j), getK j "exp" with
        | .ok got, .ok exp =>
          if got == exp then
            stdout.putStrLn (Json.mkObj [("id", id), ("agree", true)]).compress
          else
            stdout.putStrLn (Json.mkObj [("id", id), ("agree", false), ("unmodelled", false),
              ("got", got), ("exp", exp)]).compress
        | .error e, _ | _, .error e =>
          stdout.putStrLn (Json.mkObj [("id", id), ("error", e)]).compress
      else if let .ok u := j.getObjVal? "U" then
        match decodeUniverse E u with
        | .ok E' => E := E'
        | .error e => stdout.putStrLn (Json.mkObj [("error", s!"universe: {e}")]).compress
      else if let .ok u := j.getObjVal? "TF" then
        match decodeTns u with
        | .ok t => tns := tns ++ t
        | .error e => stdout.putStrLn (Json.mkObj [("error", s!"tns: {e}")]).compress
      else if let .ok r := j.getObjVal? "R" then
        match ReinferDiff.addTables R r with
        | .ok R' => R := R'
        | .error e => stdout.putStrLn (Json.mkObj [("error", s!"tables: {e}")]).compress
      else
        let id := (j.getObjVal? "id").toOption.getD Json.null
        let op := (j.getObjVal? "op" >>= Json.getStr?).toOption.getD ""
        let isTf := op.startsWith "tf."
        let isR := op.startsWith "r."
        let isCr := op.startsWith "cr."
        let res := if isR then ReinferDiff.reinferCase R j
          else (fun (g, e) => (g, e, ([] : List String))) <$>
            (if isTf then tfuncsCase { E, tns } j
             else if op.startsWith "e." then EdgesDiff.edgesCase j
             else if op.startsWith "ai." then absintCase { E, tns } j
             else if isCr then cacheresultCase { E, tns } j else runCase E j)
        match res with
        | .error e => stdout.putStrLn (Json.mkObj [("id", id), ("error", e)]).compress
        | .ok (got, exp, paths) =>
          let isTy := op.startsWith "ty." || op.startsWith "gf." || op.startsWith "tm." || op.startsWith "gc."
          let adopt : Outcome × Outcome → Outcome
            | (.val a, .val b) => .val (adoptCached E.types 1000000000 a b)
            | (o, _) => o
          let (got, paths) :=
            if !isTy || agreeScoped got exp then (got, paths)
            else match got, exp with
            | .list xs, .list ys =>
              if xs.length == ys.length then (.list ((xs.zip ys).map adopt), ["typecache"]) else (got, paths)
            | _, _ => (adopt (got, exp), ["typecache"])
          if (if isTf || isTy then agreeScoped got exp else agree got exp) then
            let extra := if paths.isEmpty then [] else [("paths", Json.arr (paths.map Json.str).toArray)]
            stdout.putStrLn (Json.mkObj ([("id", id), ("agree", true)] ++ extra)).compress
          else
            let unm := match got with | .fail m => m.startsWith "unmodelled" | _ => false
            stdout.putStrLn (Json.mkObj [("id", id), ("agree", false), ("unmodelled", unm),
              ("got", got.toJson), ("exp", exp.toJson)]).compress
    stdout.flush
  return 0
