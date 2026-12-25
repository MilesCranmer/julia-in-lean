import JuliaLean.base.process
import JuliaLean.Registry.Types
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.process.ExtendedContracts

open JuliaLean
open JuliaLean.Streams.Methods.Process JuliaLean.Registry
open JuliaLean.Reasonable (ReasonableInt)

private def ArgAt (cmd : JuliaLean.ShellCmd.CmdM) (i : Nat) (state : JInt .i64) : Prop :=
  (m779 cmd i = none ↔ (m774 cmd).length ≤ i) ∧
    (∀ arg, m779 cmd i = some arg → arg ∈ m774 cmd) ∧
    (∀ k, k ∈ cmdKeys cmd ↔ cmdFirstIndex cmd ≤ k ∧ k ≤ cmdLastIndex cmd) ∧
    cmdFirst cmd = cmdGetindex cmd 1 ∧
    cmdLast cmd = cmdGetindex cmd (JuliaLean.Streams.cmdExecLength cmd) ∧
    match cmdIterate cmd state with
    | none => cmdGetindex cmd state.val = .error .boundsError
    | some (arg, next) => cmdGetindex cmd state.val = .ok arg ∧ next = state + JInt.lit .i64 1

def CommandArgs : Prop := ∀ cmd i state, ArgAt cmd i state
def CommandArgsReasonable : Prop := ∀ (cmd : JuliaLean.ShellCmd.CmdM) (i : Nat) (state : JInt .i64),
  ReasonableInt cmd.exec.length → ReasonableInt i → ReasonableInt state.val → ArgAt cmd i state

theorem commandArgs_proven : CommandArgs := by
  intro cmd i state
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_⟩
  · simp [m774, m779, List.getElem?_eq_none_iff]
  · intro arg h
    exact List.mem_of_getElem? h
  · intro k
    simp only [cmdKeys, cmdFirstIndex, cmdLastIndex, List.mem_map, List.mem_range,
      Int.ofNat_eq_natCast]
    constructor
    · rintro ⟨j, h, rfl⟩
      omega
    · intro h
      exact ⟨(k - 1).toNat, by omega, by omega⟩
  · unfold cmdIterate cmdGetindex
    cases cmdArgument cmd state.val <;> simp

theorem commandArgs_weaken : CommandArgs → CommandArgsReasonable := fun h cmd i state _ _ _ => h cmd i state

theorem commandArgs_reasonable : CommandArgsReasonable := commandArgs_weaken commandArgs_proven

def entries : List Entry := [
  { id := "process-command-argument-iteration-bounds", juliaFile := "base/process.jl",
    juliaFns := ["$f(cmd::Cmd)", "$f(cmd::Cmd, i)"], source := "base/process.jl:771-780",
    statement := "Command keys span the one-based argument indices. Iteration agrees with indexed lookup, returning the argument and next state or stopping when indexed lookup raises BoundsError.",
    status := .proven, prop := ``CommandArgs, thm := some ``commandArgs_proven,
    rprop := some ``CommandArgsReasonable, rstatus := .proven,
    rweaken := some ``commandArgs_weaken, rthm := some ``commandArgs_reasonable }
]

end JuliaLean.Proofs.base.process.ExtendedContracts
