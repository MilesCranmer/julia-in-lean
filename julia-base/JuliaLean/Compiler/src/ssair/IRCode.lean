import JuliaLean.Compiler.src.optimize
import JuliaLean.Compiler.src.ssair.slot2ssa

/-!
`IRCode` (`Compiler/src/ssair/ir.jl`) over a small statement language, for the passes that rewrite
IR: `IncrementalCompact`, the passes of `passes.jl` and `irinterp.jl`.

`slot2ssa.lean` has a wider statement type (`IRV`) with string heads and nested expressions, which
the slot code needs. The passes only see flat statements, and proofs by evaluation need small
types, so this file has its own statements. The CFG types (`SBlock`, `SCFG`), `block_for_inst` and
the `IR_FLAG_*` constants are the existing ones.

What the model leaves out:

* An `Expr` is `expr f args`: `f` is an opaque number for the head and the callee, and `args` are
  the operands `userefs` gives, all `SSAValue`s, `Argument`s or literals. `:leave` and
  `:throw_undef_if_not` have their own constructors, because compaction looks inside them.
* `GlobalRef`, `BindingPartition` and `QuoteNode` operands and statements do not exist.
* Types are the few of `Ty`. `===` on types is equality.
* `stmt_info` is left out, and a line is the first number of Julia's triple.
* `argtypes` are types of `Ty`. There are no `sptypes`, `meta` or `valid_worlds`.
-/

namespace JuliaLean.Compiler.ssair.IR

open JuliaLean.Compiler.Optimize

/-! ## Values, types and statements -/

/-- Literal values. -/
inductive Lit where
  | nothing
  | bool (b : Bool)
  | int (n : Int)
  /-- A constant that `is_inlineable_constant` refuses, for example a tuple of 64 numbers. -/
  | big (n : Int)
  /-- A value of the immutable struct `Pr`, which has two fields of type `Any`. -/
  | pr (a b : Lit)
  /-- A `Pr` whose second field is not defined. -/
  | pr1 (a : Lit)
  /-- The markers `UNDEF_TOKEN` (`true`) and `SKIP_TOKEN` (`false`) of `passes.jl`. They should
  never be in the IR, but `finish_phi_nest!` can leave them there. -/
  | token (undef : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- Lattice elements: `Any`, `Union{}`, some concrete types, unions of them, and `Const(v)`. -/
inductive Ty where
  | any
  | bottom
  | nothing
  | bool
  | int
  /-- `Union{Bool, Int}`, what merging a `Bool` and an `Int` gives. -/
  | intBool
  /-- `typeof` of a `Lit.big`. -/
  | big
  /-- `Tuple{Any,Any}` -/
  | tup
  /-- The immutable struct `Pr`. -/
  | str
  /-- A `Union` of two or more of the types from `nothing` to `str`: a set of bits. The operations
  are in `passes/Immutable.lean`, where `intBool` and `union 6` are the same set. -/
  | union (bits : Nat)
  | const (v : Lit)
  deriving Repr, DecidableEq, Inhabited

/-- `typeof(v)`. The types of the two tokens are not modelled: they are `Any` here. -/
def Lit.typeof : Lit → Ty
  | .nothing => .nothing
  | .bool _ => .bool
  | .int _ => .int
  | .big _ => .big
  | .pr .. | .pr1 _ => .str
  | .token _ => .any

/-- `is_inlineable_constant(v)` (Compiler/src/utilities.jl:74-76). -/
def Lit.inlineable : Lit → Bool
  | .big _ => false
  | .pr a b => a.inlineable && b.inlineable
  | .pr1 a => a.inlineable
  | _ => true

/-- Values in operand position. `old` and `new` are the `OldSSAValue` and `NewSSAValue` of
`IncrementalCompact`. -/
inductive Opnd where
  | ssa (id : Int)
  | old (id : Int)
  | new (id : Int)
  | arg (n : Int)
  | lit (v : Lit)
  deriving Repr, DecidableEq, Inhabited

/-- Statements. `none` stands for an unassigned slot (`#undef`) in the values of a `PhiNode` or
`PhiCNode`, and for the missing field of `ReturnNode()`, `UpsilonNode()` and an `EnterNode`
without scope. -/
inductive Stmt where
  /-- A bare value as a statement. `nothing` is `val (lit nothing)`. -/
  | val (v : Opnd)
  | goto (label : Int)
  | gotoifnot (cond : Opnd) (dest : Int)
  | ret (val : Option Opnd)
  | enter (catchDest : Int) (scope : Option Opnd)
  | expr (f : Int) (args : List Opnd)
  | leave (args : List Opnd)
  | throwUndefIfNot (cond : Opnd)
  | pi (val : Opnd) (typ : Ty)
  | phi (edges : List Int) (values : List (Option Opnd))
  | phic (values : List (Option Opnd))
  | upsilon (val : Option Opnd)
  deriving Repr, DecidableEq

/-- The statement `nothing`. -/
abbrev Stmt.nothing : Stmt := .val (.lit .nothing)

instance : Inhabited Stmt := ⟨.nothing⟩

def Stmt.isNothing (s : Stmt) : Bool := s == .nothing

def Stmt.isPhi : Stmt → Bool
  | .phi .. => true
  | _ => false

/-- `isterminator(stmt)`

Julia source: Compiler/src/ssair/ir.jl:3-4 @ 66a914b83c971861d1ff169732955a965a517586
```julia
isterminator(@nospecialize(stmt)) = isa(stmt, GotoNode) || isa(stmt, GotoIfNot) ||
    isa(stmt, ReturnNode) || isa(stmt, EnterNode) || isexpr(stmt, :leave)
```
-/
def Stmt.isTerminator : Stmt → Bool
  | .goto _ | .gotoifnot .. | .ret _ | .enter .. | .leave _ => true
  | _ => false

/-- `is_valid_phiblock_stmt(stmt)`

Julia source: Compiler/src/ssair/ir.jl:156-161 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function is_valid_phiblock_stmt(@nospecialize(stmt))
    isa(stmt, PhiNode) && return true
    isa(stmt, Union{UpsilonNode, PhiCNode, SSAValue}) && return false
    isa(stmt, Expr) && return false
    return true
end
```
-/
def Stmt.isValidPhiblock : Stmt → Bool
  | .phi .. => true
  | .upsilon _ | .phic _ | .val (.ssa _) => false
  | .expr .. | .leave _ | .throwUndefIfNot _ => false
  | _ => true

/-- `for op in userefs(stmt); op[] = f(op[]); end; return urs[]`: replaces the operands from left
to right (`Compiler/src/ssair/ir.jl:575-774`). Unassigned slots and labels are skipped. An
`Argument` or a literal as a statement has no operand. The `IRV` version with every step of the
iterator is `userefsFold` in `slot2ssa.lean`. -/
def Stmt.mapOps {m : Type → Type} [Monad m] (f : Opnd → m Opnd) : Stmt → m Stmt
  | .val (.arg n) => pure (.val (.arg n))
  | .val (.lit v) => pure (.val (.lit v))
  | .val v => return .val (← f v)
  | .goto l => pure (.goto l)
  | .gotoifnot c d => return .gotoifnot (← f c) d
  | .ret v => return .ret (← optM v)
  | .enter d v => return .enter d (← optM v)
  | .expr h args => return .expr h (← listM args)
  | .leave args => return .leave (← listM args)
  | .throwUndefIfNot c => return .throwUndefIfNot (← f c)
  | .pi v t => return .pi (← f v) t
  | .phi e vs => return .phi e (← optsM vs)
  | .phic vs => return .phic (← optsM vs)
  | .upsilon v => return .upsilon (← optM v)
where
  optM : Option Opnd → m (Option Opnd)
    | none => pure none
    | some v => return some (← f v)
  listM : List Opnd → m (List Opnd)
    | [] => pure []
    | v :: vs => do
      let v ← f v
      return v :: (← listM vs)
  optsM : List (Option Opnd) → m (List (Option Opnd))
    | [] => pure []
    | v :: vs => do
      let v ← optM v
      return v :: (← optsM vs)

/-- The operands `userefs(stmt)` gives, in order. -/
def Stmt.ops : Stmt → List Opnd
  | .val (.arg _) | .val (.lit _) | .goto _ => []
  | .val v | .gotoifnot v _ | .throwUndefIfNot v | .pi v _ => [v]
  | .ret v | .enter _ v | .upsilon v => v.toList
  | .expr _ args | .leave args => args
  | .phi _ vs | .phic vs => vs.filterMap id

/-! ## Instruction streams -/

/-- One entry of an `InstructionStream`, with the columns `stmt`, `type`, `flag` and `line`. -/
structure Inst where
  stmt : Stmt
  ty : Ty := .any
  flag : UInt32 := IR_FLAG_NULL
  line : Int := 0
  deriving Repr, DecidableEq, Inhabited

/-- `struct NewNodeInfo`

Julia source: Compiler/src/ssair/ir.jl:405-410 @ 66a914b83c971861d1ff169732955a965a517586
```julia
struct NewNodeInfo
    # Insertion position (interpretation depends on which array this is in)
    pos::Int
    # Place the new instruction after this instruction (but in the same BB if this is an implicit terminator)
    attach_after::Bool
end
```
-/
structure NewNodeInfo where
  pos : Int
  attachAfter : Bool
  deriving Repr, DecidableEq, Inhabited

/-- An entry of a `NewNodeStream`. Julia keeps the instructions and the infos in two vectors of
the same length. -/
structure NewInst where
  inst : Inst
  info : NewNodeInfo
  deriving Repr, DecidableEq, Inhabited

/-- `struct IRCode` (Compiler/src/ssair/ir.jl:485-524). `SSAValue(i)` is statement `i` for
`i ≤ length(stmts)`, and otherwise new node `i - length(stmts)`. -/
structure IRCode where
  stmts : Array Inst
  argtypes : Array Ty
  cfg : SCFG
  newNodes : Array NewInst := #[]
  deriving Inhabited

/-- `getindex(ir::IRCode, s::SSAValue)`

Julia source: Compiler/src/ssair/ir.jl:552-564 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function getindex(ir::IRCode, s::SSAValue)
    id = s.id
    (id ≥ 1) || throw(InvalidIRError())
    nstmts = length(ir.stmts)
    if id <= nstmts
        return ir.stmts[id]
    else
        id -= nstmts
        stmts = ir.new_nodes.stmts
        (id ≤ length(stmts)) || throw(InvalidIRError())
        return stmts[id]
    end
end
```
-/
def IRCode.get (ir : IRCode) (id : Int) : JM Inst := do
  unless id ≥ 1 do throw "julia:InvalidIRError"
  if id ≤ ir.stmts.size then aget ir.stmts id
  else
    let id := id - ir.stmts.size
    unless id ≤ ir.newNodes.size do throw "julia:InvalidIRError"
    return (← aget ir.newNodes id).inst

/-- `ir[SSAValue(id)] = inst` and the field assignments `ir[SSAValue(id)][:stmt] = ...`, as an
update of the entry.

Julia source: Compiler/src/ssair/ir.jl:566-573 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function setindex!(x::IRCode, repl::Union{Instruction, Nothing, AnySSAValue}, s::SSAValue)
    if s.id <= length(x.stmts)
        x.stmts[s.id] = repl
    else
        x.new_nodes.stmts[s.id - length(x.stmts)] = repl
    end
    return x
end
```
-/
def IRCode.modify (ir : IRCode) (id : Int) (f : Inst → Inst) : JM IRCode := do
  if id ≤ ir.stmts.size then
    return { ir with stmts := ← aset ir.stmts id (f (← aget ir.stmts id)) }
  else
    let k := id - ir.stmts.size
    let n ← aget ir.newNodes k
    return { ir with newNodes := ← aset ir.newNodes k { n with inst := f n.inst } }

/-- `argextype(x, ir::IRCode)` (Compiler/src/optimize.jl:569-621). -/
def IRCode.argextype (ir : IRCode) : Opnd → JM Ty
  | .ssa id => return (← ir.get id).ty
  | .arg n =>
    if 1 ≤ n ∧ n ≤ ir.argtypes.size then aget ir.argtypes n else throw "julia:InvalidIRError"
  | .lit v => pure (.const v)
  -- `types(ir)` has no method for these two.
  | .old _ | .new _ => throw "julia:MethodError"

/-- `block_for_inst(ir::IRCode, inst::Int)`

Julia source: Compiler/src/ssair/ir.jl:544-549 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function block_for_inst(ir::IRCode, inst::Int)
    if inst > length(ir.stmts)
        inst = ir.new_nodes.info[inst - length(ir.stmts)].pos
    end
    block_for_inst(ir.cfg, inst)
end
```
-/
def IRCode.blockForInst (ir : IRCode) (inst : Int) : JM Int := do
  if inst > ir.stmts.size then
    ssair.blockForInst ir.cfg (← aget ir.newNodes (inst - ir.stmts.size)).info.pos
  else ssair.blockForInst ir.cfg inst

/-- `struct NewInstruction` (Compiler/src/ssair/ir.jl:432-443), without the `flag` `nothing`,
which makes `recompute_newinst_flag` call the effect analysis: a caller gives the flag. -/
structure NewInstruction where
  stmt : Stmt
  ty : Ty
  line : Option Int := none
  flag : UInt32
  deriving Repr, DecidableEq, Inhabited

/-- `insert_node!(ir::IRCode, pos::SSAValue, newinst, attach_after)`. Returns the new IR and the id
of the `SSAValue` of the new node.

Julia source: Compiler/src/ssair/ir.jl:783-799 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function insert_node!(ir::IRCode, pos::SSAValue, newinst::NewInstruction, attach_after::Bool=false)
    posid = pos.id
    if pos.id > length(ir.stmts)
        if attach_after
            info = ir.new_nodes.info[pos.id-length(ir.stmts)];
            posid = info.pos
            attach_after = info.attach_after
        else
            error("Cannot attach before a pending node.")
        end
    end
    node = add_inst!(ir.new_nodes, posid, attach_after)
    newline = something(newinst.line, ir[pos][:line])
    newflag = recompute_newinst_flag(newinst, ir)
    node = inst_from_newinst!(node, newinst, newline, newflag)
    return SSAValue(length(ir.stmts) + node.idx)
end
```
-/
def IRCode.insertNode (ir : IRCode) (pos : Int) (newinst : NewInstruction)
    (attachAfter : Bool := false) : JM (IRCode × Int) := do
  let info : NewNodeInfo ← if pos > ir.stmts.size then
      if attachAfter then pure (← aget ir.newNodes (pos - ir.stmts.size)).info
      else throw "julia:ErrorException"
    else pure ⟨pos, attachAfter⟩
  let line := newinst.line.getD (← ir.get pos).line
  let ir := { ir with newNodes := ir.newNodes.push ⟨⟨newinst.stmt, newinst.ty, newinst.flag, line⟩, info⟩ }
  return (ir, ir.stmts.size + ir.newNodes.size)

end JuliaLean.Compiler.ssair.IR
