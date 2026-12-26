import JuliaLean.JuliaLowering.src.linear_ir

/-!
Static checks of the statement lists that `linear_ir.lean` returns. They state what the comment at
`JuliaLowering/src/linear_ir.jl:475-503` promises, and what inference and code generation take for
granted. They look at all paths, also at those that no run takes.
-/

namespace JuliaLean.JuliaLowering.linear_ir

/-- The statements that can run after statement `pc`. For an `enter`, the catch block is one. -/
def succs (pc : Nat) : Ex → List Nat
  | .mk .goto [.mk (.label l) _] => [l]
  | .mk .gotoifnot [_, .mk (.label l) _] => [pc + 1, l]
  | .mk .enter [.mk (.label l) _] => [pc + 1, l]
  | .mk .ret _ => []
  | _ => [pc + 1]

/-- The label of a statement that has one. -/
def targetOf : Ex → Option Nat
  | .mk .goto [.mk (.label l) _] | .mk .gotoifnot [_, .mk (.label l) _]
  | .mk .enter [.mk (.label l) _] => some l
  | _ => none

/-- Every label is the number of a statement. -/
def labelsInRange (code : List Ex) : Bool :=
  code.all fun st => match targetOf st with
    | some l => 1 ≤ l && l ≤ code.length
    | none => true

/-- Statements that a path from statement 1 reaches without going through `avoid`. `work` holds
the statements to visit. -/
def reach (code : Array Ex) (avoid : Nat) : Nat → List Nat → Array Bool → Array Bool
  | 0, _, seen => seen
  | _, [], seen => seen
  | n + 1, pc :: work, seen =>
    if pc == avoid || seen.getD pc true then reach code avoid n work seen
    else match code[pc - 1]? with
      | none => reach code avoid n work seen
      | some st => reach code avoid n (succs pc st ++ work) (seen.setIfInBounds pc true)

/-- `reach` from the first statement. Two visits for each statement and one more are enough. -/
def reachable (code : Array Ex) (avoid : Nat) : Array Bool :=
  reach code avoid (3 * code.size + 1) [1] (Array.replicate (code.size + 1) false)

mutual
/-- The SSA values that a statement uses. -/
def ssaUses : Ex → List Nat
  | .mk (.ssavalue i) _ => [i]
  | .mk _ cs => ssaUsesL cs
def ssaUsesL : List Ex → List Nat
  | [] => []
  | e :: es => ssaUses e ++ ssaUsesL es
end

/-- On each path from the start to a use of an SSA value, its statement runs first. -/
def ssaDominated (code : List Ex) : Bool :=
  let arr := code.toArray
  let uses := (code.zipIdx 1).flatMap fun (st, pc) => (ssaUses st).map fun i => (i, pc)
  let defs := uses.foldl (fun ds u => if ds.contains u.1 then ds else u.1 :: ds) []
  defs.all fun d =>
    let seen := reachable arr d
    uses.all fun (i, pc) => i != d || !(seen.getD pc false)

/-- The open handlers and the open catch blocks at a statement, innermost first. Both are named by
the number of their `enter`. -/
abbrev Nest := List Nat × List Nat

/-- The nesting after a statement for each successor, or `none` for a `leave` or `pop_exception`
that does not match, or a `return` from inside. `at_` is the nesting at each `enter`. -/
def stepNest (enters : List (Nat × Nest)) (pc : Nat) (st : Ex) (s : Nest) : Option (List (Nat × Nest)) :=
  match st with
  | .mk .goto [.mk (.label l) _] => some [(l, s)]
  | .mk .gotoifnot [_, .mk (.label l) _] => some [(pc + 1, s), (l, s)]
  | .mk .enter [.mk (.label l) _] => some [(pc + 1, (pc :: s.1, s.2)), (l, (s.1, pc :: s.2))]
  | .mk .ret _ => if s.1.isEmpty && s.2.isEmpty then some [] else none
  | .mk .leave ts =>
    let toks := ts.flatMap ssaUses
    if toks.isPrefixOf s.1 then some [(pc + 1, (s.1.drop toks.length, s.2))] else none
  | .mk .popException [.mk (.ssavalue t) _] =>
    match enters.lookup t with
    | some at_ => if (t :: at_.2).isSuffixOf s.2 then some [(pc + 1, (s.1, at_.2))] else none
    | none => none
  | _ => some [(pc + 1, s)]

/-- Follow all paths. Every statement must have one nesting, whichever way it is reached. -/
def nestWalk (code : Array Ex) :
    Nat → List (Nat × Nest) → List (Nat × Nest) → Array (Option Nest) → Bool
  | 0, _, _, _ => false
  | _, [], _, _ => true
  | n + 1, (pc, s) :: work, enters, seen =>
    match seen.getD pc none, code[pc - 1]? with
    | some s', _ => s == s' && nestWalk code n work enters seen
    | none, none => false
    | none, some st =>
      let enters := match st with
        | .mk .enter _ => (pc, s) :: enters
        | _ => enters
      match stepNest enters pc st s with
      | none => false
      | some next => nestWalk code n (next ++ work) enters (seen.setIfInBounds pc (some s))

/-- Handlers and catch blocks are balanced: at each statement they are the same on all paths,
`leave` and `pop_exception` match, `return` leaves none open, and no path leaves the list. -/
def balanced (code : List Ex) : Bool :=
  nestWalk code.toArray (3 * code.length + 2) [(1, ([], []))] [] (Array.replicate (code.length + 1) none)

end JuliaLean.JuliaLowering.linear_ir
