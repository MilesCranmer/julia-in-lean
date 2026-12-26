import JuliaLean.Compiler.src.inferencestate

/-!
Model of one loop of `cfg_simplify!` (`Compiler/src/ssair/passes.jl`) at
fde6b21ac586989298989da029d63d1825c4ae6a: the loop that gives the blocks their new numbers.

This is a simplification, not a mirror of the whole function. No block is merged into another one
(`merge_into` and `merged_succ` are 0), and a visited block schedules a given list of blocks, where
Julia also walks on through the blocks it falls through to. The branch for a dropped block is as
in Julia. No difftest covers it, because the loop is not a function of its own.
-/

namespace JuliaLean.Compiler.ssair.passes

open JuliaLean.Compiler.ssair JuliaLean.Compiler.inferencestate

/-- What the loop reads: the sorted `dropped_bbs`, and the successors of each block. -/
structure RenameInput where
  dropped : List Int
  succs : Array (List Int)
  deriving Repr, DecidableEq

/-- The mutable state: the worklist, `bb_rename_succ` and `max_bb_num`. -/
structure RenameState where
  worklist : BSBMP
  rename : Array Int
  maxBB : Int
  deriving Repr, BEq

/-- `while !isempty(worklist)`

Julia source: Compiler/src/ssair/passes.jl:2515-2526 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
    while !isempty(worklist)
        i = popfirst!(worklist)
        # Drop blocks that will be merged away
        if merge_into[i] != 0
            bb_rename_succ[i] = typemin(Int)
        end
        # Mark dropped blocks for fixup
        if !isempty(searchsorted(dropped_bbs, i))
            succ = bbs[i].succs[1]
            push!(worklist, succ)
            bb_rename_succ[i] = -succ
        end
```
-/
def renameLoop (inp : RenameInput) : Nat → RenameState → JM RenameState
  | 0, _ => outOfBudget
  | fuel + 1, s => do
    let (empty, worklist) ← s.worklist.isempty
    if empty then return { s with worklist }
    let (i, worklist) ← worklist.popfirst
    let s := { s with worklist }
    let s ← if inp.dropped.contains i then do
        match ← aget inp.succs i with
        | [] => throw "julia:BoundsError"
        | succ :: _ =>
          pure { s with worklist := s.worklist.push succ, rename := ← aset s.rename i (-succ) }
      else pure s
    let s ← if (← aget s.rename i) == 0 then do
        let s := { s with rename := ← aset s.rename i s.maxBB, maxBB := s.maxBB + 1 }
        (← aget inp.succs i).foldlM (init := s) fun s succ => do
          if (← aget s.rename succ) == 0 then return { s with worklist := s.worklist.push succ }
          return s
      else pure s
    renameLoop inp fuel s

/-- The state before the loop: block 1 on the worklist. -/
def renameStart (n : Nat) : RenameState := ⟨(BSBMP.new n).push 1, Array.replicate n 0, 1⟩

end JuliaLean.Compiler.ssair.passes
