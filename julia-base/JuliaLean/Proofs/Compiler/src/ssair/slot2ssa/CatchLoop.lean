import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.Sem

/-!
A `catch` block that is also a loop header (JuliaLang/julia#65323). `construct_ssa!` gives the
block a `PhiC` node for a local that is live into it. A back edge of the loop must then store the
local's value with an upsilon node, or the loop reads a stale value.
-/

namespace JuliaLean.Proofs.Compiler.src.ssair.slot2ssa

open JuliaLean.Compiler.ssair
open JuliaLean.Proofs.Compiler.src.ssair.domtree

/-- The `construct_ssa!` input for
```julia
x = 0
try
    p1; g()
catch
    while (p2; c)
        p3
    end
end
p4
return 0
```
with `p1` to `p4` patterns of `patStmts`. Block 4 (statements 8-10) is the catch block and the loop
header, with the predecessors 1 (the `enter`), the virtual `0` and the loop body 5 (statements
11-13). `x` is assigned at the start, so it is defined at the entry of every other block. -/
def catchLoopCase (p1 p2 p3 p4 : Nat) : SSAInputs × SIR :=
  let self : VarIn := ⟨false, false, "Core.Const(Main.h)", false⟩
  let x : Option (Array VarIn) := some #[self, ⟨false, false, "Int64", false⟩]
  let tryStart : List IRV := [.expr "=" #[.slot 2, .lit "Int64:0"], .enter 8 none]
  let tryEnd : List IRV := [.expr "call" #[.glob "Main.g"], .expr "leave" #[.ssa 2], .goto 15]
  let loopEnd : List IRV := [.goto 8, .expr "pop_exception" #[.ssa 2]]
  (⟨1, #["#self#", "x"], #[some #[self, ⟨true, true, "Union{}", false⟩], x, x, x, x, x, x],
     #[0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[]⟩,
   ⟨(tryStart ++ patStmts p1 ++ tryEnd ++ patStmts p2 ++ [IRV.gotoifnot (.glob "Main.c") 14] ++
      patStmts p3 ++ loopEnd ++ patStmts p4 ++ [IRV.ret (some (.lit "Int64:0"))]).toArray,
    Array.replicate 17 false,
    ⟨#[⟨1, 2, #[0], #[4, 2]⟩, ⟨3, 6, #[1], #[3]⟩, ⟨7, 7, #[2], #[7]⟩, ⟨8, 10, #[1, 0, 5], #[6, 5]⟩,
       ⟨11, 13, #[4], #[4]⟩, ⟨14, 14, #[4], #[7]⟩, ⟨15, 17, #[3, 6], #[]⟩], #[3, 7, 8, 11, 14, 15]⟩,
    #[]⟩)

/-- `x` is live into the catch block: the block reads it first, or it does not assign it and the
loop body or the code after the loop reads it first. -/
def catchLoopLive (p2 p3 p4 : Nat) : Bool :=
  let reads (p : Nat) : Bool := p == 1 || p == 3
  reads p2 || (p2 == 0 && (reads p3 || reads p4))

/-- What the IR handed to `domsort_ssa!` must satisfy: every phi node is used, and when `x` is live
into the catch block, some `PhiC` node placed there

* is the operand of the block's own first read of `x`, when it has one, and
* has the operand of an upsilon node placed in the loop body, whose value is the value of `x` at
  the end of the body: its assignment there (statement 11), else the one in the header (statement
  8), else the `PhiC` node itself. -/
def catchLoopIROK (p2 p3 p4 : Nat) (out : SIR) : Bool :=
  phisUsed out &&
  (!catchLoopLive p2 p3 p4 ||
    (List.range out.newNodes.size).any fun k =>
      let nn := out.newNodes.getD k default
      let phic : Int := 17 + k + 1
      let last : Int := if p3 == 2 || p3 == 3 then 11 else if p2 == 2 || p2 == 3 then 8 else phic
      nn.pos == 8 &&
      match nn.stmt with
      | .phic vals =>
        (p2 == 0 || p2 == 2 || irvMentions phic (out.stmts.getD 7 .nothing)) &&
        vals.toList.any fun v => match v with
          | some (.ssa u) =>
            let up := out.newNodes.getD (u - 18).toNat default
            11 ≤ up.pos && up.pos ≤ 13 &&
            match up.stmt with
            | .upsilon (some (.ssa d)) => d == last
            | _ => false
          | _ => false
      | _ => false)

/-- `catchLoopIROK` for one pattern of the `try` body and every pattern of the other three places. -/
def catchLoopOK (p1 : Nat) : Bool :=
  (allPats 3).all fun p => match p with
    | [p2, p3, p4] =>
      let (I, ir) := catchLoopCase p1 p2 p3 p4
      jmIs (slot2regParts I ir) fun r => catchLoopIROK p2 p3 p4 r.1
    | _ => false

/-- `construct_ssa!` returns on every input of `catchLoopCase`, and the back edge of the loop stores
the value of `x` for the catch block's `PhiC` node. -/
def CatchLoopSmall : Prop := ∀ p1 ∈ [0, 1, 2, 3], catchLoopOK p1 = true

end JuliaLean.Proofs.Compiler.src.ssair.slot2ssa
