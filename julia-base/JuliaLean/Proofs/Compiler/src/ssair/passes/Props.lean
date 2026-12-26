import JuliaLean.Compiler.src.ssair.passes

/-!
The properties of `cfg_simplify!`. Each takes the version of the pass, so the same statement can be
refuted for the pinned code and proven for the fixed one.
-/

namespace JuliaLean.Proofs.Compiler.src.ssair.passes

open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR JuliaLean.Compiler.ssair.passes

/-- The successors of block `i` match its terminator, as `verify_ir` checks
(Compiler/src/ssair/verify.jl). `last` is the last statement of the block. -/
def termOK (i : Int) (last : Inst) (succs : Array Int) : Bool :=
  match last.stmt with
  | .ret _ => succs.isEmpty
  | .goto l => succs == #[l]
  | .gotoifnot _ d => d != i + 1 && (succs == #[d, i + 1] || succs == #[i + 1, d])
  | .enter d _ => if d == 0 then succs == #[i + 1] else succs == #[d, i + 1] || succs == #[i + 1, d]
  | _ => succs == #[i + 1] || (succs.isEmpty && last.ty == .bottom)

def blockAt (blocks : Array SBlock) (i : Int) : Option SBlock :=
  if 1 ≤ i then blocks[(i - 1).toNat]? else none

def stmtAt (stmts : Array Inst) (i : Int) : Option Inst :=
  if 1 ≤ i then stmts[(i - 1).toNat]? else none

/-- What `verify_ir` checks of the φ node `stmt` in block `i`: its edges are different, and each is
a predecessor that does not reach the block as the catch block of an `:enter`. -/
def phiOK (stmts : Array Inst) (blocks : Array SBlock) (i : Int) (b : SBlock) : Stmt → Bool
  | .phi edges values => decide edges.Nodup && edges.length == values.length && edges.all fun e =>
      e != 0 && b.preds.contains e &&
      match (blockAt blocks e).bind fun p => stmtAt stmts p.last with
      | some { stmt := .enter d _, .. } => d != i
      | _ => true
  | _ => true

/-- The checks of `verify_ir` for block `i`. `next` is the first statement it must have. -/
def blockOK (stmts : Array Inst) (blocks : Array SBlock) (i : Int) (b : SBlock) : Bool :=
  let next := match blockAt blocks (i - 1) with | some p => p.last + 1 | none => 1
  b.first == next && b.first ≤ b.last && b.last ≤ stmts.size &&
  (i != blocks.size || b.last == stmts.size) &&
  b.preds.all (fun p => p == 0 || match blockAt blocks p with
    | some pb => pb.succs.count i != 0 && (pb.succs.count i != 2 || b.preds.count p == 2)
    | none => false) &&
  b.succs.all (fun s => match blockAt blocks s with
    | some sb => sb.preds.contains i
    | none => false) &&
  (match stmtAt stmts b.last with | some t => termOK i t b.succs | none => false) &&
  (irange b.first b.last).all fun k => match stmtAt stmts k with
    | some s => phiOK stmts blocks i b s.stmt
    | none => false

/-- The checks of `verify_ir` on the CFG and the φ nodes, for all blocks. `verify_ir` does not look
at the statements of unreachable blocks, so this asks for more. Uses of values are not checked. -/
def cfgOK (stmts : Array Inst) (blocks : Array SBlock) : Bool :=
  blocks.size != 0 && (irange 1 blocks.size).all fun i => match blockAt blocks i with
    | some b => blockOK stmts blocks i b
    | none => false

/-- Valid IR without pending nodes. -/
def IROK (ir : IRCode) : Prop := cfgOK ir.stmts ir.cfg.blocks = true ∧ ir.newNodes = #[]

/-- `cfg_simplify!` ends. -/
def SimplifyEnds (v : Version) : Prop :=
  ∀ ir, IROK ir → cfgSimplify v ir ≠ .error "outOfBudget"

/-- The two loops that give the blocks new numbers, `while !isempty(worklist)` and
`while !resolved_all`, end. -/
def NumberingEnds (v : Version) : Prop :=
  ∀ ir m, IROK ir → mergeBlocks v ir = .ok m →
    ∃ fuel, renameLoop m fuel (renameStart m.ir.cfg.blocks.size) ≠ .error "outOfBudget" ∧
      ∀ s, renameLoop m fuel (renameStart m.ir.cfg.blocks.size) = .ok s →
        ∃ fuel', fixupLoop m.mergeInto m.dropped.toList fuel' s.rename ≠ .error "outOfBudget"

/-- The φ nodes of the result have at most one edge from each block. -/
def PhiEdgesUnique (v : Version) : Prop :=
  ∀ ir stmts blocks, IROK ir → cfgSimplify v ir = .ok (stmts, blocks) →
    ∀ edges values, Stmt.phi edges values ∈ stmts → edges.Nodup

/-- No assertion of `cfg_simplify!` fails. -/
def NoAssertion (v : Version) : Prop :=
  ∀ ir, IROK ir → cfgSimplify v ir ≠ .error "julia:AssertionError"

end JuliaLean.Proofs.Compiler.src.ssair.passes
