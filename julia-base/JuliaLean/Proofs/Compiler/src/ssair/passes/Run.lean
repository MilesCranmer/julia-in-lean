import JuliaLean.Compiler.src.ssair.passes.Adce
import JuliaLean.Proofs.Compiler.src.ssair.IncrementalCompact.Checks

/-!
What a run of IR does, for the properties of `sroa_pass!` and `adce_pass!`. In contrast to `trace` in
`IncrementalCompact/Checks.lean`, the calls `getfield`, `tuple`, `new`, `===`, `isa`, `isdefined`,
`Core.ifelse` and `typeassert` have their real meaning here, so IR can be compared with IR that
does not have them any more.

`Core.ifelse` evaluates both values in Julia. By default a run here allows that the one it does not take
is undefined; with `strict` this ends the run with `undef`, as codegen can read that value.

`difftest/compiler/sroa_adce.jl` has the same interpreter in Julia.
-/

namespace JuliaLean.Proofs.Compiler.src.ssair.passes.Run

open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR
open JuliaLean.Compiler.Optimize hiding Stmt
open JuliaLean.Compiler.ssair.passes.Immutable
open JuliaLean.Compiler.ssair.passes.Mutable (fNew fGetfield fIsdefined)
open JuliaLean.Proofs.Compiler.src.ssair.IncrementalCompact (nth ids)

/-- A value. `str a none` is a `Pr` whose second field is not defined. -/
inductive Val where
  | lit (l : Lit)
  | tup (a b : Val)
  | str (a : Val)
  | str2 (a b : Val)
  deriving DecidableEq, Repr, Inhabited

def ofLit : Lit → Val
  | .pr a b => .str2 (ofLit a) (ofLit b)
  | .pr1 a => .str (ofLit a)
  | l => .lit l

/-- The bit of the type of a value. -/
def Val.bit : Val → Nat
  | .lit l => l.typeof.bits
  | .tup .. => 16
  | _ => 32

inductive Event where
  | call (f : Int) (args : List Val)
  | ret (v : Val)
  | unreachable
  | throws
  /-- A statement used a value that is not defined. Valid IR does not do this. -/
  | undef
  /-- The steps of the check are used up. -/
  | cut
  deriving DecidableEq, Repr

inductive Res where
  | val (v : Val)
  /-- An opaque call. Its value is the next answer. -/
  | opaque (args : List Val)
  | throws
  | undef

abbrev Env := List (Int × Val)

def evalOp (args : List Val) (env : Env) : Opnd → Option Val
  | .ssa id => env.lookup id
  | .arg n => if n ≤ 0 then none else args[n.toNat - 1]?
  | .lit (.token _) => none
  | .lit l => some (ofLit l)
  | .old _ | .new _ => none

def bool (b : Bool) : Res := .val (.lit (.bool b))

def getfield (v : Val) (i : Int) : Res := match v with
  | .tup a b | .str2 a b => if i == 1 then .val a else if i == 2 then .val b else .throws
  | .str a => if i == 1 then .val a else .throws
  | _ => .throws

def isdefined (v : Val) (i : Int) : Bool := match getfield v i with | .val _ => true | _ => false

def evalCall (strict : Bool) (ev : Opnd → Option Val) (f : Int) (ops : List Opnd) : Res :=
  if f == fIfelse then
    match ops.map ev with
    | [some (.lit (.bool c)), a, b] => match if strict && (a.isNone || b.isNone) then none else if c then a else b with
      | some v => .val v
      | none => .undef
    | none :: _ => .undef
    | _ => .throws
  else match ops.mapM ev with
    | none => .undef
    | some vs =>
      if f == fNew then match vs with
        | [a] => .val (.str a) | [a, b] => .val (.str2 a b) | _ => .throws
      else if f == fTuple then match vs with
        | [a, b] => .val (.tup a b) | _ => .throws
      else if f == fGetfield then match vs with
        | [v, .lit (.int i)] => getfield v i | _ => .throws
      else if f == fIsdefined then match vs with
        | [v, .lit (.int i)] => bool (isdefined v i) | _ => .throws
      else if f == fEgal then match vs with
        | [a, b] => bool (a == b) | _ => .throws
      else if fIsa ≤ f && f ≤ fIsa + 63 then match vs with
        | [v] => bool (v.bit &&& (f - fIsa).toNat != 0) | _ => .throws
      else if fTypeassert ≤ f && f ≤ fTypeassert + 63 then match vs with
        | [v] => if v.bit &&& (f - fTypeassert).toNat != 0 then .val v else .throws
        | _ => .throws
      else .opaque vs

/-- Where control goes after the statements of a block. `none` is the end of the run. The events are
in reverse. -/
def runStmts (strict : Bool) (args : List Val) (b : Int) :
    List (Int × Inst) → Env → List Val → List Event → Option Int × Env × List Val × List Event
  | [], env, ans, tr => (some (b + 1), env, ans, tr)
  | (k, i) :: rest, env, ans, tr =>
    let ev := evalOp args env
    let stop := fun e => (none, env, ans, e :: tr)
    match i.stmt with
    | .phi .. | .phic _ => runStmts strict args b rest env ans tr
    | .val v | .pi v _ =>
      runStmts strict args b rest (match ev v with | some v => (k, v) :: env | none => env) ans tr
    | .expr f ops => match evalCall strict ev f ops with
      | .val v => runStmts strict args b rest ((k, v) :: env) ans tr
      | .opaque vs => match ans with
        | [] => stop .cut
        | a :: ans => runStmts strict args b rest ((k, a) :: env) ans (.call f vs :: tr)
      | .throws => stop .throws
      | .undef => stop .undef
    | .goto l => (some l, env, ans, tr)
    | .gotoifnot c l => match ev c with
      | some (.lit (.bool c)) => (some (if c then b + 1 else l), env, ans, tr)
      | none => stop .undef
      | _ => stop .throws
    | .throwUndefIfNot c => match ev c with
      | some (.lit (.bool true)) => runStmts strict args b rest env ans tr
      | some _ => stop .throws
      | none => stop .undef
    | .ret (some v) => match ev v with
      | some v => stop (.ret v)
      | none => stop .undef
    | .ret none => stop .unreachable
    | .enter .. | .leave _ | .upsilon _ => runStmts strict args b rest env ans tr

/-- The φ-nodes of a block all read the values from before the block. -/
def runPhis (args : List Val) (prev : Int) (env : Env) (items : List (Int × Inst)) : Env :=
  items.foldl (init := env) fun new (k, i) => match i.stmt with
    | .phi edges values =>
      let new := new.filter (·.1 != k)
      match ((edges.zip values).lookup prev).join.bind (evalOp args env) with
      | some v => (k, v) :: new
      | none => new
    | _ => new

def runBlocks (strict : Bool) (ir : IRCode) (args : List Val) :
    Nat → Int → Int → Env → List Val → List Event → List Event
  | 0, _, _, _, _, tr => .cut :: tr
  | fuel + 1, prev, b, env, ans, tr =>
    let bl := nth ir.cfg.blocks.toList b default
    let items := ((ids ir.stmts.size).zip ir.stmts.toList).filter fun (i, _) => bl.first ≤ i && i ≤ bl.last
    match runStmts strict args b items (runPhis args prev env items) ans tr with
    | (none, _, _, tr) => tr
    | (some next, env, ans, tr) => runBlocks strict ir args fuel b next env ans tr

/-- What a run of `ir`, which has no new nodes, does in `fuel` blocks. -/
def run (ir : IRCode) (args ans : List Val) (fuel : Nat) (strict : Bool := false) : List Event :=
  (runBlocks strict ir args fuel 0 1 [] ans []).reverse

/-- `ir` never uses an undefined value on this run. Undefined values that nothing uses are fine. -/
def definedRun (es : List Event) : Bool := !es.contains .undef

/-! ## Building IR -/

/-- IR from the statements and successors of each block, for the arguments `argtypes`. -/
def build (argtypes : List Ty) (blocks : List (List Inst × List Int)) : IRCode :=
  let bs := (ids blocks.length).zip blocks
  let preds := fun (b : Int) => (if b == 1 then [0] else []) ++
    bs.filterMap fun (p, _, s) => if s.contains b then some p else none
  let first := fun (b : Int) => (bs.filter (·.1 < b)).foldl (fun a e => a + (e.2.1.length : Int)) 1
  { stmts := (blocks.flatMap (·.1)).toArray, argtypes := argtypes.toArray
    cfg := ⟨(bs.map fun (b, is, s) => ⟨first b, first b + is.length - 1, (preds b).toArray, s.toArray⟩).toArray,
            ((ids blocks.length).drop 1).toArray.map first⟩ }

end JuliaLean.Proofs.Compiler.src.ssair.passes.Run
