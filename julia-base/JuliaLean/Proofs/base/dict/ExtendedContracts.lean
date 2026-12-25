import JuliaLean.base.dict
import JuliaLean.Reasonable.Array

namespace JuliaLean.Proofs.base.dict.ExtendedContracts

open JuliaLean JuliaLean.Registry JuliaLean.Reasonable JuliaLean.base.dict

private def RawAt {K V : Type} (size : Nat) (slots : Nat → Nat) (keys : Nat → Option K)
    (vals : Nat → Option V) (ndel count : Nat) (age : JInt .u64)
    (floor probe cursor : Nat) : Prop :=
  let d := dictRaw size slots keys vals ndel count age floor probe cursor
  length d = count ∧
    (floor > size → iterateFirst d = .ok none) ∧
    (∀ k v, 0 < floor → floor ≤ size → Nat.land (slots floor) 0x80 ≠ 0 →
      keys floor = some k → vals floor = some v →
      iterateFirst d = .ok (some ((k, v), if floor = 2 ^ 63 - 1 then 0 else floor + 1)))

def Raw : Prop := ∀ {K V : Type} size slots (keys : Nat → Option K) (vals : Nat → Option V)
  ndel count age floor probe cursor, RawAt size slots keys vals ndel count age floor probe cursor

def RawReasonable : Prop := ∀ {K V : Type} (size : Nat) slots (keys : Nat → Option K)
    (vals : Nat → Option V) ndel count age floor probe cursor,
  ReasonableAxis 1 size → ReasonableInt (Int.ofNat floor) → ReasonableInt (Int.ofNat count) →
  RawAt size slots keys vals ndel count age floor probe cursor

theorem raw_proven : Raw := by
  intro K V size slots keys vals ndel count age floor probe cursor
  refine ⟨rfl, ?_, ?_⟩
  · intro past
    simp [iterateFirst, skipDeleted, dictRaw, past, iterateDict]
  · intro k v positive bound full key val
    have n : size - floor + 1 = Nat.succ (size - floor) := rfl
    have skip : skipDeleted (dictRaw size slots keys vals ndel count age floor probe cursor) floor = floor := by
      unfold skipDeleted
      change (if size < floor then 0 else
        skipDeleted.loop (dictRaw size slots keys vals ndel count age floor probe cursor)
          (size - floor + 1) floor) = floor
      rw [if_neg (Nat.not_lt_of_ge bound), n]
      have filled : isslotfilled (dictRaw size slots keys vals ndel count age floor probe cursor) floor = true := by
        change (Nat.land (slots floor) 0x80 != 0) = true
        exact bne_iff_ne.mpr full
      rw [skipDeleted.loop, filled]
      rfl
    change iterateDict (dictRaw size slots keys vals ndel count age floor probe cursor)
      (skipDeleted (dictRaw size slots keys vals ndel count age floor probe cursor) floor) = _
    rw [skip]
    simp [iterateDict, dictRaw, Nat.ne_of_gt positive, keyAt, valAt, key, val, bind, Except.bind]

theorem raw_weaken : Raw → RawReasonable :=
  fun p {_ _} size slots keys vals ndel count age floor probe cursor _ _ _ =>
    p size slots keys vals ndel count age floor probe cursor

theorem raw_reasonable : RawReasonable := raw_weaken raw_proven

private def OnlyAt {K V H HS S : Type} (ops : PersistentOps K V K V H HS S)
    (d : PersistentDict K V H) (n : JInt .i64) : Prop :=
  persistentLength ops d = some (.ok n) →
    (n.val ≠ 1 → persistentOnly ops d true =
      some (.error (.inr (.argumentError "Collection must contain exactly 1 element")))) ∧
    (∀ pair state, persistentIterate ops d none = some (pair, state) →
      (n.val = 1 → persistentOnly ops d true = some (.ok pair)) ∧
      persistentOnly ops d false = some (.ok pair))

def Only : Prop := ∀ {K V H HS S : Type} (ops : PersistentOps K V K V H HS S) d n,
  OnlyAt ops d n

def OnlyReasonable : Prop := ∀ {K V H HS S : Type} (ops : PersistentOps K V K V H HS S) d n,
  ReasonableJInt n → OnlyAt ops d n

theorem only_proven : Only := by
  intro K V H HS S ops d n count
  constructor
  · intro bad
    have badNat : n.val.toNat ≠ 1 := by omega
    simp [persistentOnly, count, JuliaLean.base.iterators.sourceMethod1673, badNat,
      bind, Except.bind, Except.mapError, pure, Except.pure, Option.bind]
  · intro pair state first
    constructor
    · intro good
      simp [persistentOnly, count, JuliaLean.base.iterators.sourceMethod1673, good,
        firstPersistent, first, bind, Except.bind, Except.mapError, pure, Except.pure, Option.bind]
    · simp [persistentOnly, firstPersistent, first, Except.mapError]

theorem only_weaken : Only → OnlyReasonable := fun p {_ _ _ _ _} ops d n _ => p ops d n

theorem only_reasonable : OnlyReasonable := only_weaken only_proven

def entries : List Entry := [
  { id := "dict-raw-cardinality-and-first-slot", juliaFile := "base/dict.jl"
    juliaFns := ["Dict{K,V}(slots, keys, vals, ndel, count, age, idxfloor, maxprobe, popcursor)"]
    statement := "The raw constructor supplies the observed length and first occupied slot to dictionary iteration."
    source := "base/dict.jl:87-89,689-710", status := .proven, prop := ``Raw, thm := some ``raw_proven
    rprop := some ``RawReasonable, rweaken := some ``raw_weaken
    rstatus := .proven, rthm := some ``raw_reasonable },
  { id := "dict-persistent-only-cardinality", juliaFile := "base/dict.jl"
    juliaFns := ["Iterators.only(dict::PersistentDict)"]
    statement := "Checked only rejects every non-singleton length and otherwise yields the first pair, which unchecked only can also return."
    source := "base/dict.jl:1063-1069; base/iterators.jl:1673-1678", status := .proven
    prop := ``Only, thm := some ``only_proven, rprop := some ``OnlyReasonable
    rweaken := some ``only_weaken, rstatus := .proven, rthm := some ``only_reasonable }
]

end JuliaLean.Proofs.base.dict.ExtendedContracts
