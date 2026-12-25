import JuliaLean.base.views
import JuliaLean.Registry.Types

namespace JuliaLean.base.views.ExtendedContracts


private def escapeSpine : ViewSyntax → Nat × ViewSyntax
  | .expr "escape" [value] => let inner := escapeSpine value; (inner.1 + 1, inner.2)
  | value => (0, value)

private theorem spineFold (work : List Nat) (value : ViewSyntax) :
    escapeSpine (work.foldl (fun result _ => escapeSyntax result) value) =
      ((escapeSpine value).1 + work.length, (escapeSpine value).2) := by
  induction work generalizing value with
  | nil => simp
  | cons item rest ih =>
    rw [List.foldl_cons, ih]
    simp only [escapeSyntax, escapeSpine, List.length_cons]
    congr 1
    omega

def escapesProp : Prop :=
  ∀ (value : ViewSyntax) (depth : Int),
    escapeSpine (escapes value depth) =
      ((escapeSpine value).1 + depth.toNat, (escapeSpine value).2) ∧
    (depth ≤ 0 → escapes value depth = value)

theorem escapesProven : escapesProp := by
  intro value depth
  constructor
  · simpa [escapes] using spineFold (List.range depth.toNat) value
  · intro h
    have zero : depth.toNat = 0 := by omega
    simp [escapes, zero]

private def IsLeaf : ViewSyntax → Prop
  | .expr _ _ => False
  | _ => True

private theorem leafRun (hooks : ViewsHooks) (leaf : ViewSyntax) (fresh : Nat) (h : IsLeaf leaf) :
    ((viewsAny hooks leaf).run fresh).run = some (.ok (leaf, fresh)) := by
  cases leaf with
  | expr => exact False.elim h
  | symbol | generated | integer | global | «opaque» =>
    rw [viewsAny] <;> simp [viewsIdentity] <;> rfl

def leafProp : Prop :=
  ∀ (hooks : ViewsHooks) (array index : ViewSyntax) (fresh : Nat),
    IsLeaf array → IsLeaf index →
    ((viewsAny hooks (.expr "ref" [array, index])).run fresh).run =
      some (.ok (syntaxCall (.global "Base.maybeview") [array, index], fresh))



theorem leafProven : leafProp := by
  intro hooks array index fresh ha hi
  have la := leafRun hooks array fresh ha
  have li := leafRun hooks index fresh hi
  rw [viewsAny, viewsExpr]
  simp [List.mapM_cons, StateT.run_bind, StateT.run_map, ExceptT.run_bind, ExceptT.run_map,
    la, li, Option.bind, Option.map, Except.map]


def entries : List JuliaLean.Registry.Entry := [
  { id := "views-syntax-escape-depth", juliaFile := "base/views.jl"
    juliaFns := ["escapes(@nospecialize(ex), escs::Int)"]
    statement := "Escaping syntax adds exactly the requested number of outer escape layers without changing the underlying syntax; nonpositive depth leaves syntax unchanged."
    source := "base/views.jl:22-27,129-138", status := .proven
    prop := ``escapesProp, thm := some ``escapesProven },
  { id := "views-reference-leaf-preservation", juliaFile := "base/views.jl"
    juliaFns := ["_views(x)"]
    statement := "References with non-expression leaves preserve the array and index syntax and consume no fresh names when rewritten as a maybeview call."
    source := "base/views.jl:247-248,254-256", status := .proven
    prop := ``leafProp, thm := some ``leafProven }]

end JuliaLean.base.views.ExtendedContracts
