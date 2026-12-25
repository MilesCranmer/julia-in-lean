import JuliaLean.Registry.Types
import JuliaLean.Registry.Generality

open Lean Meta

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Problems with a closed, universe-monomorphic `Prop` constant. -/
def propProblems (id : String) (p : Name) : MetaM (Array String) := do
  let some info := (<- getEnv).find? p | return #[s!"{id}: prop {p} not found"]
  unless info.levelParams.isEmpty do return #[s!"{id}: prop {p} has universe parameters"]
  unless <- isProp (mkConst p) do return #[s!"{id}: {p} is not a Prop"]
  return #[]

/-- Problems with a theorem that must have type `expected` and standard axioms only. -/
def thmProblems (id : String) (thm : Name) (expected : Expr) : MetaM (Array String) := do
  let some (.thmInfo info) := (<- getEnv).find? thm | return #[s!"{id}: theorem {thm} not found"]
  unless info.levelParams.isEmpty do return #[s!"{id}: theorem {thm} has universe parameters"]
  let mut out : Array String := #[]
  unless <- isDefEq info.type expected do out := out.push s!"{id}: type of {thm} is not {expected}"
  for ax in <- collectAxioms thm do
    unless standardAxioms.contains ax do out := out.push s!"{id}: {thm} uses disallowed axiom {ax}"
  return out

/-- Reasonable-input tier status: a proof of the full property settles the tier. -/
def tierStatus (e : JuliaLean.Registry.Entry) : String :=
  if e.status == .proven then "proven"
  else if e.rprop.isNone then "none"
  else match e.rstatus with | .todo => "todo" | .proven => "proven" | .refuted => "refuted"

def tierProblems (e : JuliaLean.Registry.Entry) : MetaM (Array String) := do
  let some rp := e.rprop
    | return if e.rstatus != .todo || e.rthm.isSome || e.rweaken.isSome
        then #[s!"{e.id}: reasonable-tier fields set without rprop"] else #[]
  let mut out <- propProblems e.id rp
  unless out.isEmpty do return out
  let some w := e.rweaken | return #[s!"{e.id}: rprop {rp} has no rweaken theorem"]
  out := out ++ (<- thmProblems e.id w (mkForall `h .default (mkConst e.prop) (mkConst rp)))
  match e.rstatus, e.rthm with
  | .todo, none => pure ()
  | .todo, some t => out := out.push s!"{e.id}: open tier has theorem {t}"
  | _, none => out := out.push s!"{e.id}: settled tier has no rthm"
  | s, some t =>
    out := out ++ (<- thmProblems e.id t (if s == .proven then mkConst rp else mkNot (mkConst rp)))
  if e.rstatus == .refuted && e.status != .refuted then
    out := out.push s!"{e.id}: tier refuted, so the full property must be refuted too"
  return out

def auditEntries (entries : List JuliaLean.Registry.Entry) : MetaM Unit := do
  let mut failures : Array String := #[]
  let mut seen : Std.HashSet String := {}
  let mut counts : Std.HashMap String Nat := {}
  let mut tiers : Std.HashMap String Nat := {}
  for e in entries do
    let statusName := toString (repr e.status)
    counts := counts.insert statusName (counts.getD statusName 0 + 1)
    tiers := tiers.insert (tierStatus e) (tiers.getD (tierStatus e) 0 + 1)
    if seen.contains e.id then
      failures := failures.push s!"{e.id}: duplicate id"
    seen := seen.insert e.id
    let pp <- propProblems e.id e.prop
    failures := failures ++ pp
    unless pp.isEmpty do continue
    failures := failures ++ (<- tierProblems e)
    if e.status == .todo then
      IO.println s!"TODO {e.id}"
      continue
    let some thm := e.thm
      | failures := failures.push s!"{e.id}: settled entry has no theorem"; continue
    let propExpr := mkConst e.prop
    failures := failures ++
      (<- thmProblems e.id thm (if e.status == .proven then propExpr else mkNot propExpr))
    if e.status == .refuted then
      if e.refutationEvidence == .modelCounterexample then
        failures := failures.push s!"{e.id}: Base refutation requires runtime evidence"
      if e.issue.isEmpty then
        failures := failures.push s!"{e.id}: refuted entry has no duplicate-issue search result"
      IO.println s!"REFUTED {e.id}"
  for (k, v) in counts.toList do
    IO.println s!"STATUS {k} {v}"
  for (k, v) in tiers.toList do
    IO.println s!"RTIER {k} {v}"
  IO.println s!"ENTRIES {entries.length}"
  unless failures.isEmpty do
    for f in failures do
      IO.println s!"FAIL {f}"
    throwError m!"audit failed with {failures.size} problem(s)"
  IO.println "AUDIT OK"
