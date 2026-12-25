import JuliaLean.Reasonable
import JuliaLean.Proofs.base.iterators.product_stateful
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.iterators.StatefulEmptiness

open JuliaLean JuliaLean.base.iterators
open StatefulProduct (Heap ops runList)

def doneTake {E H I S : Type} (done : I → Option S → Exec E H (Option Bool))
    (t : Take I) (state : Option (JInt64 × S)) : Exec E H (Option Bool) :=
  match state with
  | none => takeIsdone done t
  | some (n, st) => takeIsdoneState done t n (some st)

def TakeSound : Prop :=
  ∀ (E H I A S : Type) (done : I → Option S → Exec E H (Option Bool))
      (run : I → Option S → Exec E H (Option (A × S)))
      (t : Take I) (before after : H) (empty : Bool),
    0 ≤ t.n.val →
    isempty (doneTake done) (iterateTake run) t none before = some (.ok empty,after) →
    (empty = true ↔ ∃ final, iterateTake run t none before = some (.ok none,final))

def RestSound : Prop :=
  ∀ (E H I A S : Type) (done : I → Option S → Exec E H (Option Bool))
      (run : I → Option S → Exec E H (Option (A × S)))
      (itr : I) (before peeled after : H) (value : A) (rest : Rest I S) (empty : Bool),
    peel run itr before = some (.ok (some (value,rest)),peeled) →
    isempty (isdoneRest done) (iterateRest run) rest none peeled = some (.ok empty,after) →
    (empty = true ↔ ∃ final, iterateRest run rest none peeled = some (.ok none,final))

def statefulRun (handle : Unit) (_ : Option Unit) : Exec JlError Heap (Option (Int × Unit)) :=
  iterateStateful ops (fun xs st => runList xs (some st)) .eofError handle

def statefulDoneCall (handle : Unit) (state : Option Unit) : Exec JlError Heap (Option Bool) :=
  statefulDone ops handle state

theorem takeWitnessConstructible :
    statefulAny ops (fun xs => runList xs none) () [1] ⟨[],none⟩ =
      some (.ok (),⟨[1],some (1,1)⟩) := rfl

theorem restWitnessConstructible :
    statefulAny ops (fun xs => runList xs none) () [1,2,3] ⟨[],none⟩ =
      some (.ok (),⟨[1,2,3],some (1,1)⟩) := rfl

theorem takeSound_refuted : ¬ TakeSound := by
  intro h
  have contradiction := h JlError Heap Unit Int Unit statefulDoneCall statefulRun
    ⟨(),JInt.lit .i64 0⟩ ⟨[1],some (1,1)⟩ ⟨[1],some (1,1)⟩ false (by decide) rfl
  exact Bool.noConfusion (contradiction.mpr ⟨⟨[1],some (1,1)⟩,rfl⟩)

theorem restSound_refuted : ¬ RestSound := by
  intro h
  have contradiction := h JlError Heap (Take Unit) Int (JInt64 × Unit)
    (doneTake statefulDoneCall) (iterateTake statefulRun)
    ⟨(),JInt.lit .i64 1⟩ ⟨[1,2,3],some (1,1)⟩
    ⟨[1,2,3],some (2,2)⟩ ⟨[1,2,3],some (2,2)⟩ 1
    ⟨⟨(),JInt.lit .i64 1⟩,(JInt.lit .i64 0,())⟩ false rfl rfl
  exact Bool.noConfusion (contradiction.mpr ⟨⟨[1,2,3],some (2,2)⟩,rfl⟩)

open JuliaLean.Reasonable

def TakeSoundReasonable : Prop :=
  ∀ (E H I A S : Type) (done : I → Option S → Exec E H (Option Bool))
      (run : I → Option S → Exec E H (Option (A × S)))
      (t : Take I) (before after : H) (empty : Bool),
    ReasonableJInt t.n → 0 ≤ t.n.val →
    isempty (doneTake done) (iterateTake run) t none before = some (.ok empty, after) →
    (empty = true ↔ ∃ final, iterateTake run t none before = some (.ok none, final))

theorem TakeSoundReasonable_weaken : TakeSound → TakeSoundReasonable := by
  intro h E H I A S done run t before after empty _
  apply h E H I A S done run t before after empty

theorem TakeSoundReasonable_refuted : ¬ TakeSoundReasonable := by
  intro h
  have bad := h JlError StatefulProduct.Heap Unit Int Unit statefulDoneCall statefulRun
    ⟨(), JInt.lit .i64 0⟩ ⟨[1], some (1, 1)⟩ ⟨[1], some (1, 1)⟩ false
    (by decide) (by decide) rfl
  exact Bool.noConfusion (bad.mpr ⟨⟨[1], some (1, 1)⟩, rfl⟩)

/- There is no concretely typed numeric input in this statement: I, A,
S and H are opaque type parameters. Returned values and states stay unrestricted. -/
def RestSoundReasonable : Prop :=
  ∀ (E H I A S : Type) (done : I → Option S → Exec E H (Option Bool))
      (run : I → Option S → Exec E H (Option (A × S)))
      (itr : I) (before peeled after : H) (value : A) (rest : Rest I S) (empty : Bool),
    peel run itr before = some (.ok (some (value, rest)), peeled) →
    isempty (isdoneRest done) (iterateRest run) rest none peeled = some (.ok empty, after) →
    (empty = true ↔ ∃ final, iterateRest run rest none peeled = some (.ok none, final))

theorem RestSoundReasonable_weaken : RestSound → RestSoundReasonable := by
  intro h E H I A S done run itr before peeled after value rest empty
  apply h E H I A S done run itr before peeled after value rest empty

theorem RestSoundReasonable_refuted : ¬ RestSoundReasonable := by
  intro h
  have bad := h JlError StatefulProduct.Heap (Take Unit) Int (JInt64 × Unit)
    (doneTake statefulDoneCall) (iterateTake statefulRun)
    ⟨(), JInt.lit .i64 1⟩ ⟨[1, 2, 3], some (1, 1)⟩
    ⟨[1, 2, 3], some (2, 2)⟩ ⟨[1, 2, 3], some (2, 2)⟩ 1
    ⟨⟨(), JInt.lit .i64 1⟩, (JInt.lit .i64 0, ())⟩ false rfl rfl
  exact Bool.noConfusion (bad.mpr ⟨⟨[1, 2, 3], some (2, 2)⟩, rfl⟩)


def entries : List JuliaLean.Registry.Entry := [
  { id := "iterators-take-stateful-emptiness"
    juliaFile := "base/iterators.jl"
    juliaFns := ["isdone(::Take)", "iterate(::Take)", "isempty", "Stateful"]
    statement := "For every nonnegative Take and every mutable iteration protocol, a successful isempty answer is true exactly when iteration from the same initial heap yields no element."
    source := "base/essentials.jl:1216,1235-1238; base/iterators.jl:824-825,827-833,1566-1568,1607-1624"
    status := .refuted
    prop := ``TakeSound
    thm := some ``takeSound_refuted
    rprop := some ``JuliaLean.Proofs.base.iterators.StatefulEmptiness.TakeSoundReasonable
    rweaken := some ``JuliaLean.Proofs.base.iterators.StatefulEmptiness.TakeSoundReasonable_weaken
    rstatus := .refuted
    rthm := some ``JuliaLean.Proofs.base.iterators.StatefulEmptiness.TakeSoundReasonable_refuted
    issue := "Duplicate JuliaLang/julia#64151 (closed); search: repo:JuliaLang/julia is:issue \"take\" \"stateful\"."
    notes := "The public Stateful{<:Any,Any}([1]) constructor establishes the concrete witness heap: isempty(take(s,0)) is false although iteration yields nothing. Covered by bugs/iterators-take-isdone-zero.yaml." },
  { id := "iterators-peel-stateful-emptiness"
    juliaFile := "base/iterators.jl"
    juliaFns := ["peel", "isdone(::Rest)", "iterate(::Rest)", "isempty", "Stateful"]
    statement := "For every mutable iteration protocol and successful peel result, a successful isempty answer for the remainder is true exactly when iteration from the same post-peel heap yields no element."
    source := "base/iterators.jl:703,725-733,1566-1568,1607-1624; base/essentials.jl:1216,1235-1238"
    status := .refuted
    prop := ``RestSound
    thm := some ``restSound_refuted
    rprop := some ``JuliaLean.Proofs.base.iterators.StatefulEmptiness.RestSoundReasonable
    rweaken := some ``JuliaLean.Proofs.base.iterators.StatefulEmptiness.RestSoundReasonable_weaken
    rstatus := .refuted
    rthm := some ``JuliaLean.Proofs.base.iterators.StatefulEmptiness.RestSoundReasonable_refuted
    issue := "Duplicate JuliaLang/julia#64152 (closed); search: repo:JuliaLang/julia is:issue \"isempty\" \"Rest\"."
    notes := "Peeling take(Stateful{<:Any,Any}([1,2,3]),1) advances the mutable cache to 2. Rest ignores its stored zero-count state in isdone, so isempty is false while iteration yields nothing. Covered by bugs/iterators-rest-isdone-state.yaml." }
]

end JuliaLean.Proofs.base.iterators.StatefulEmptiness
