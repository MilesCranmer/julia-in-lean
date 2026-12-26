import JuliaLean.Compiler.src.stmtinfo

/-!
The items of an edge list, and the functions of `Compiler/src/stmtinfo.jl` on lists of items.

An edge list encodes a sequence of items: a target on its own, a lookup group
(`n, atype, targets...`), or a signature with its target. `encodeL` writes a list of items as an
edge list and `decode` reads it back the way `verify_method` does. The lemmas `*_enc` say that each
`add_*` function on `encodeL items` gives `encodeL` of what its item version gives on `items`. No
registry entries.
-/

namespace JuliaLean.Proofs.Compiler.src.stmtinfo

open JuliaLean.Compiler.Reinfer JuliaLean.Compiler.StmtInfo

/-- One item of an edge list. `pa` says that a `PossiblyAmbiguous` marker precedes it. -/
inductive Item where
  /-- A target on its own: a dispatch edge, a binding, or a proof. -/
  | call (pa : Bool) (target : Edge)
  /-- A lookup of `atype` with its expected targets. `k` is their count, negative (or 0) when they
  do not cover `atype`. -/
  | group (pa : Bool) (k : Int) (atype : Sig) (targets : List Edge)
  /-- A signature and its target: an `invoke` edge, or a missing-method edge if the target is the
  method table. -/
  | sig (t : Sig) (target : Edge)
  deriving Inhabited

/-- The marker, if there is one. -/
def mark (pa : Bool) : List Edge := if pa then [.possiblyAmbiguous] else []

/-- The edges of an item. -/
def Item.encode : Item → List Edge
  | .call pa t => mark pa ++ [t]
  | .group pa k a ts => mark pa ++ .int k :: .ty a :: ts
  | .sig t x => [.ty t, x]

/-- The edge list of a list of items. -/
def encodeL (its : List Item) : List Edge := its.flatMap Item.encode

/-- An edge that can stand on its own. -/
def isAlone : Edge → Bool
  | .ci _ | .mi _ | .method _ | .binding _ | .proof _ => true
  | _ => false

/-- A target of a lookup or an `invoke`. -/
def isTarget : Edge → Bool
  | .ci _ | .mi _ | .method _ => true
  | _ => false

/-- The items that the encoding allows. -/
def Item.Ok : Item → Prop
  | .call _ t => isAlone t = true
  | .group _ k _ ts => ts.length = k.natAbs ∧ ∀ t ∈ ts, isTarget t = true
  | .sig _ x => isTarget x = true ∨ x = .methodTable

/-- Reads an edge list back into items, with the steps `verify_method` takes: a marker and the item
after it, `2 + abs(n)` places at an `Int`, two places at a type. -/
def decode : List Edge → Option (List Item)
  | [] => some []
  | .possiblyAmbiguous :: .int k :: .ty a :: rest => do
    if rest.length < k.natAbs then none
    else return .group true k a (rest.take k.natAbs) :: (← decode (rest.drop k.natAbs))
  | .possiblyAmbiguous :: e :: rest =>
    if isAlone e then do return .call true e :: (← decode rest) else none
  | .int k :: .ty a :: rest => do
    if rest.length < k.natAbs then none
    else return .group false k a (rest.take k.natAbs) :: (← decode (rest.drop k.natAbs))
  | .ty t :: x :: rest => do return .sig t x :: (← decode rest)
  | e :: rest => if isAlone e then do return .call false e :: (← decode rest) else none
termination_by es => es.length
decreasing_by all_goals simp_wf; try omega

theorem decode_encode : ∀ its : List Item, (∀ i ∈ its, i.Ok) → decode (encodeL its) = some its
  | [], _ => by simp [encodeL, decode]
  | i :: its, h => by
    have ih := decode_encode its fun j hj => h j (by simp [hj])
    have hi := h i (by simp)
    have hc : encodeL (i :: its) = i.encode ++ encodeL its := by simp [encodeL]
    rw [hc]
    cases i with
    | call pa t =>
      cases pa <;> cases t <;> simp_all [Item.encode, mark, decode, Item.Ok, isAlone]
    | group pa k a ts =>
      obtain ⟨hl, -⟩ := hi
      cases pa <;> simp [Item.encode, mark, decode, ← hl, ih]
    | sig t x => cases x <;> simp_all [Item.encode, decode, Item.Ok, isTarget]

@[simp] theorem encodeL_nil : encodeL [] = [] := rfl
@[simp] theorem encodeL_cons (i : Item) (l : List Item) : encodeL (i :: l) = i.encode ++ encodeL l := by
  simp [encodeL]
@[simp] theorem encodeL_append (a b : List Item) : encodeL (a ++ b) = encodeL a ++ encodeL b := by
  simp [encodeL]

/-! ## The shared scan -/

/-- The type an item ends with. Only a lookup without targets ends with one. The functions look at
`edges[i-1]`, so they take a target after such a lookup for the target of a signature. -/
def Item.endTy : Item → Option Sig
  | .group _ _ a [] => some a
  | _ => none

/-- What `hit` says about an item after an item with `endTy = prev`: the item to replace it with. -/
def hitItem (hit : Option Edge → Edge → Option (Edge × Bool)) (prev : Option Sig) : Item → Option Item
  | .call pa t =>
    (hit (if pa then some .possiblyAmbiguous else prev.map .ty) t).map fun (t', strip) =>
      .call (pa && !strip) t'
  | .group .. => none
  | .sig t x => (hit (some (.ty t)) x).map fun (x', _) => .sig t x'

/-- `scanEdges` on items: replace the first item that is hit. -/
def scanItems (hit : Option Edge → Edge → Option (Edge × Bool)) (prev : Option Sig) :
    List Item → Option (List Item)
  | [] => none
  | i :: its =>
    match hitItem hit prev i with
    | some i' => some (i' :: its)
    | none => (scanItems hit i.endTy its).map (i :: ·)

/-- What the tests of the `add_*` functions have in common. -/
structure HitOk (hit : Option Edge → Edge → Option (Edge × Bool)) : Prop where
  pa : ∀ p, hit p .possiblyAmbiguous = none
  ty : ∀ p t, hit p (.ty t) = none
  prev : ∀ p e, prevIsType p = false → hit p e = hit none e

/-- `pre` is the list before the current item, last edge first. -/
def PreOk (pre : List Edge) (prev : Option Sig) : Prop :=
  match prev with
  | some t => pre.head? = some (.ty t)
  | none => prevIsType pre.head? = false ∧ pre.head? ≠ some .possiblyAmbiguous

theorem PreOk.strip {pre prev} (h : PreOk pre prev) : removePossiblyAmbiguous pre = pre := by
  unfold PreOk at h
  cases pre with
  | nil => rfl
  | cons e pre => cases e <;> cases prev <;> simp_all [removePossiblyAmbiguous]

theorem PreOk.hit {hit} (hh : HitOk hit) {pre prev} (h : PreOk pre prev) (e : Edge) :
    hit pre.head? e = hit (prev.map .ty) e := by
  cases prev with
  | some t => rw [show pre.head? = some (.ty t) from h]; rfl
  | none => exact hh.prev _ _ h.1

theorem PreOk.next {pre : List Edge} (i : Item) (hi : i.Ok) :
    PreOk (i.encode.reverse ++ pre) i.endTy := by
  cases i with
  | call pa t => cases pa <;> cases t <;> simp_all [Item.encode, mark, Item.endTy, PreOk, prevIsType, Item.Ok, isAlone]
  | sig t x => cases x <;> simp_all [Item.encode, Item.endTy, PreOk, prevIsType, Item.Ok, isTarget]
  | group pa k a ts =>
    rcases List.eq_nil_or_concat ts with rfl | ⟨ts, t, rfl⟩
    · simp [Item.encode, Item.endTy, PreOk]
    · have : isTarget t = true := hi.2 t (by simp)
      have he : (Item.group pa k a (ts.concat t)).endTy = none := by
        cases ts <;> simp [Item.endTy]
      rw [he]
      cases t <;> simp_all [Item.encode, PreOk, prevIsType, isTarget]

theorem isAlone_ne_int {t : Edge} (h : isAlone t = true) (k : Int) : t ≠ .int k := by
  intro e; subst e; simp [isAlone] at h

theorem scan_step {hit} (pre rest : List Edge) (e : Edge) (hk : ∀ k, e ≠ .int k) :
    scanEdges hit pre (e :: rest) = match hit pre.head? e with
      | some (e', strip) =>
        some ((if strip then removePossiblyAmbiguous pre else pre).reverse ++ e' :: rest)
      | none => scanEdges hit (e :: pre) rest := by
  cases e <;> first | exact absurd rfl (hk _) | (rw [scanEdges]; generalize hit _ _ = r; cases r <;> rfl)
  all_goals exact hk

theorem scan_int {hit} (pre : List Edge) (k : Int) (a : Edge) (ts rest : List Edge)
    (h : ts.length = k.natAbs) :
    scanEdges hit pre (.int k :: a :: (ts ++ rest)) =
      scanEdges hit (ts.reverse ++ a :: .int k :: pre) rest := by
  rw [scanEdges]
  simp [← h]

theorem scan_enc {hit} (hh : HitOk hit) : ∀ (its : List Item) (pre : List Edge) (prev : Option Sig),
    (∀ i ∈ its, i.Ok) → PreOk pre prev →
    scanEdges hit pre (encodeL its) =
      (scanItems hit prev its).map fun its' => pre.reverse ++ encodeL its'
  | [], pre, prev, _, _ => by simp [scanEdges, scanItems]
  | i :: its, pre, prev, h, hp => by
    have hi := h i (by simp)
    have ih := scan_enc hh its (i.encode.reverse ++ pre) i.endTy (fun j hj => h j (by simp [hj]))
      (PreOk.next i hi)
    rw [encodeL_cons, scanItems]
    have goal_none : hitItem hit prev i = none →
        scanEdges hit pre (i.encode ++ encodeL its) = scanEdges hit (i.encode.reverse ++ pre) (encodeL its) →
        scanEdges hit pre (i.encode ++ encodeL its) = Option.map (fun its' => pre.reverse ++ encodeL its')
          (match hitItem hit prev i with
            | some i' => some (i' :: its)
            | none => (scanItems hit i.endTy its).map (i :: ·)) := by
      intro h1 h2
      rw [h2, ih, h1]
      simp [Option.map_map, Function.comp_def]
    cases i with
    | group pa k a ts =>
      apply goal_none rfl
      cases pa
      · simp only [Item.encode, mark, List.append_assoc, List.nil_append, List.cons_append]
        simp [scan_int _ _ _ _ _ hi.1]
      · simp only [Item.encode, mark, List.append_assoc, List.cons_append, List.nil_append, ite_true]
        rw [scan_step _ _ _ (by simp), hh.pa]
        simp [scan_int _ _ _ _ _ hi.1]
    | sig t x =>
      have hx : ∀ k, x ≠ .int k := by intro k e; subst e; simp [Item.Ok, isTarget] at hi
      have e1 : scanEdges hit pre ((Item.sig t x).encode ++ encodeL its) =
          match hit (some (.ty t)) x with
          | some (x', _) => some (pre.reverse ++ .ty t :: x' :: encodeL its)
          | none => scanEdges hit (x :: .ty t :: pre) (encodeL its) := by
        simp only [Item.encode, List.cons_append, List.nil_append]
        rw [scan_step _ _ _ (by simp), hh.ty]
        simp only
        rw [scan_step _ _ _ hx]
        simp only [List.head?_cons]
        cases hit (some (.ty t)) x with
        | none => rfl
        | some r => obtain ⟨x', s⟩ := r; cases s <;> simp [removePossiblyAmbiguous]
      cases hr : hit (some (.ty t)) x with
      | none =>
        apply goal_none (by simp [hitItem, hr])
        rw [e1, hr]; simp [Item.encode]
      | some r => rw [e1, hr]; simp [hitItem, hr, Item.encode]
    | call pa t =>
      have ht := isAlone_ne_int hi
      cases pa with
      | false =>
        have e1 : scanEdges hit pre ((Item.call false t).encode ++ encodeL its) =
            match hit (prev.map .ty) t with
            | some (t', _) => some (pre.reverse ++ t' :: encodeL its)
            | none => scanEdges hit (t :: pre) (encodeL its) := by
          simp only [Item.encode, mark, List.nil_append, List.cons_append, Bool.false_eq_true, ite_false]
          rw [scan_step _ _ _ ht, hp.hit hh, hp.strip]
          cases hit (prev.map .ty) t with
          | none => rfl
          | some r => simp
        cases hr : hit (prev.map .ty) t with
        | none =>
          apply goal_none (by simp [hitItem, hr])
          rw [e1, hr]; simp [Item.encode, mark]
        | some r => rw [e1, hr]; simp [hitItem, hr, Item.encode, mark]
      | true =>
        have e1 : scanEdges hit pre ((Item.call true t).encode ++ encodeL its) =
            match hit (some .possiblyAmbiguous) t with
            | some (t', s) => some (pre.reverse ++ (mark (!s) ++ t' :: encodeL its))
            | none => scanEdges hit (t :: .possiblyAmbiguous :: pre) (encodeL its) := by
          simp only [Item.encode, mark, List.nil_append, List.cons_append, ite_true]
          rw [scan_step _ _ _ (by simp), hh.pa]
          simp only
          rw [scan_step _ _ _ ht]
          simp only [List.head?_cons]
          cases hit (some .possiblyAmbiguous) t with
          | none => rfl
          | some r => obtain ⟨t', s⟩ := r; cases s <;> simp [removePossiblyAmbiguous, mark]
        cases hr : hit (some .possiblyAmbiguous) t with
        | none =>
          apply goal_none (by simp [hitItem, hr])
          rw [e1, hr]; simp [Item.encode, mark]
        | some r => rw [e1, hr]; simp [hitItem, hr, Item.encode, mark]

/-- Add an item with `hit` as the test: `(scanEdges hit [] edges).getD (edges ++ new)`. -/
def addItem (hit : Option Edge → Edge → Option (Edge × Bool)) (new : Item) (its : List Item) :
    List Item :=
  (scanItems hit none its).getD (its ++ [new])

theorem addItem_enc {hit} (hh : HitOk hit) (new : Item) (its : List Item) (h : ∀ i ∈ its, i.Ok) :
    (scanEdges hit [] (encodeL its)).getD (encodeL its ++ new.encode) =
      encodeL (addItem hit new its) := by
  rw [scan_enc hh its [] none h (by simp [PreOk, prevIsType]), addItem]
  cases scanItems hit none its <;> simp

/-! ## The tests -/

theorem one_mi_ok (env : EdgeEnv) (m : Nat) (pa : Bool) : HitOk (oneHitMI env m pa) where
  pa p := by simp [oneHitMI, miOf]
  ty p t := by simp [oneHitMI, miOf]
  prev p e h := by unfold oneHitMI; rw [h]; rfl

theorem one_ci_ok (env : EdgeEnv) (c : Nat) (pa : Bool) : HitOk (oneHitCI env c pa) where
  pa p := by simp [oneHitCI, miOf]
  ty p t := by simp [oneHitCI, miOf]
  prev p e h := by unfold oneHitCI; rw [h]; rfl

theorem prevIsSig_none (env : EdgeEnv) (a : Sig) (p : Option Edge) (h : prevIsType p = false) :
    prevIsSig env a p = false := by
  unfold prevIsType at h; unfold prevIsSig
  split at h <;> simp_all

theorem invoke_mi_ok (env : EdgeEnv) (a : Sig) (e : Edge) : HitOk (invokeHitMI env a e) where
  pa p := by simp [invokeHitMI]
  ty p t := by simp [invokeHitMI]
  prev p e h := by unfold invokeHitMI; rw [prevIsSig_none env a p h]; rfl

theorem invoke_ci_ok (env : EdgeEnv) (a : Sig) (c : Nat) : HitOk (invokeHitCI env a c) where
  pa p := by simp [invokeHitCI]
  ty p t := by simp [invokeHitCI]
  prev p e h := by unfold invokeHitCI; rw [prevIsSig_none env a p h]; rfl

theorem inline_mi_ok (env : EdgeEnv) (m : Nat) : HitOk (inlineHitMI env m) where
  pa _ := rfl
  ty _ _ := rfl
  prev _ _ _ := rfl

theorem inline_ci_ok (env : EdgeEnv) (c : Nat) : HitOk (inlineHitCI env c) where
  pa _ := rfl
  ty _ _ := rfl
  prev _ _ _ := rfl

/-! ## What an item says about the code -/

/-- `e'` checks at least what `e` checks: the same object, a code instance of the method instance
`e`, or code of the method `e`. -/
def Stronger (env : EdgeEnv) (e' e : Edge) : Prop :=
  e' = e ∨ (∃ m c, e = .mi m ∧ e' = .ci c ∧ env.ciMi c = m) ∨
    ∃ u m, e = .method u ∧ miOf env e' = some m ∧ env.miDef m = u

/-- `i'` checks at least what `i` checks: the same call signature and expected targets, or
stronger ones, and no marker where `i` has none. -/
def Covers (env : EdgeEnv) : (i' i : Item) → Prop
  | .call pa' t', .call pa t => (pa' = true → pa = true) ∧ Stronger env t' t
  | .group pa' k' a' ts', .group pa k a ts => (pa' = true → pa = true) ∧ k' = k ∧ a' = a ∧ ts' = ts
  | .sig t' x', .sig t x => t' = t ∧ Stronger env x' x
  | _, _ => False

theorem Stronger.rfl' (env : EdgeEnv) (e : Edge) : Stronger env e e := .inl rfl

theorem Stronger.trans {env : EdgeEnv} {a b c : Edge} (h1 : Stronger env a b) (h2 : Stronger env b c) :
    Stronger env a c := by
  rcases h1 with rfl | ⟨m, x, rfl, rfl, h⟩ | ⟨u, m, rfl, h, h'⟩
  · exact h2
  · rcases h2 with h2 | ⟨_, _, _, h2, _⟩ | ⟨u, m', rfl, h2, h3⟩
    · subst h2; exact .inr (.inl ⟨m, x, rfl, rfl, h⟩)
    · cases h2
    · simp only [miOf, Option.some.injEq] at h2; subst h2
      exact .inr (.inr ⟨u, _, rfl, by simp [miOf, h], h3⟩)
  · rcases h2 with h2 | ⟨_, _, _, h2, _⟩ | ⟨u, m', rfl, h2, h3⟩
    · subst h2; exact .inr (.inr ⟨u, m, rfl, h, h'⟩)
    · cases h2
    · simp [miOf] at h2

theorem Stronger.of_ci {env : EdgeEnv} {e : Edge} {c : Nat} (h : Stronger env e (.ci c)) : e = .ci c := by
  rcases h with h | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
  · exact h
  · cases h
  · cases h

theorem Stronger.isAlone {env : EdgeEnv} {e' e : Edge} (h : Stronger env e' e) (he : isAlone e = true) :
    isAlone e' = true := by
  rcases h with rfl | ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, h, _⟩
  · exact he
  · rfl
  · cases e' <;> simp_all [miOf, stmtinfo.isAlone]

theorem Stronger.isTarget {env : EdgeEnv} {e' e : Edge} (h : Stronger env e' e)
    (he : isTarget e = true ∨ e = .methodTable) : isTarget e' = true ∨ e' = .methodTable := by
  rcases h with rfl | ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, h, _⟩
  · exact he
  · exact .inl rfl
  · cases e' <;> simp_all [miOf, stmtinfo.isTarget]

theorem Covers.rfl' (env : EdgeEnv) (i : Item) : Covers env i i := by
  cases i <;> simp [Covers, Stronger.rfl']

theorem Covers.trans {env : EdgeEnv} {a b c : Item} (h1 : Covers env a b) (h2 : Covers env b c) :
    Covers env a c := by
  cases a <;> cases b <;> cases c <;> simp only [Covers] at h1 h2 ⊢ <;> try exact h1.elim
  all_goals try exact h2.elim
  · exact ⟨fun h => h2.1 (h1.1 h), h1.2.trans h2.2⟩
  · obtain ⟨p1, rfl, rfl, rfl⟩ := h1; obtain ⟨p2, rfl, rfl, rfl⟩ := h2
    exact ⟨fun h => p2 (p1 h), rfl, rfl, rfl⟩
  · exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- The signature of an item that a call that does not cover its signature looks for: the one of a
missing-method edge or of a group with `n ≤ 0`. -/
def Item.lookTy : Item → Option Sig
  | .sig t .methodTable => some t
  | .group _ k a _ => if k ≤ 0 then some a else none
  | _ => none

/-- `e` is a target of the item. -/
def Item.Lists (i : Item) (e : Edge) : Prop :=
  match i with
  | .call _ t => t = e
  | .group _ _ _ ts => e ∈ ts
  | .sig _ x => x = e

theorem Covers.lists_ci {env : EdgeEnv} {i' i : Item} {c : Nat} (h : Covers env i' i)
    (hl : i.Lists (.ci c)) : i'.Lists (.ci c) := by
  cases i' <;> cases i <;> simp only [Covers, Item.Lists] at h hl ⊢ <;> try exact h.elim
  · subst hl; exact h.2.of_ci
  · obtain ⟨-, -, -, rfl⟩ := h; exact hl
  · subst hl; exact h.2.of_ci

theorem Covers.lists_proof {env : EdgeEnv} {i' i : Item} {p : Nat} (h : Covers env i' i)
    (hl : i.Lists (.proof p)) : i'.Lists (.proof p) := by
  have key : ∀ {e}, Stronger env e (.proof p) → e = .proof p := by
    rintro e (h | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩)
    · exact h
    · cases h
    · cases h
  cases i' <;> cases i <;> simp only [Covers, Item.Lists] at h hl ⊢ <;> try exact h.elim
  · subst hl; exact key h.2
  · obtain ⟨-, -, -, rfl⟩ := h; exact hl
  · subst hl; exact key h.2

/-- What a step of the `add_*` functions keeps: `its'` can be encoded, it covers every item of
`its`, and it has no new lookup signature except those in `A`. -/
structure Good (env : EdgeEnv) (A : Sig → Prop) (its its' : List Item) : Prop where
  ok : ∀ i ∈ its', i.Ok
  keeps : ∀ i ∈ its, ∃ i' ∈ its', Covers env i' i
  look : ∀ i ∈ its', ∀ a, i.lookTy = some a → (∃ j ∈ its, j.lookTy = some a) ∨ A a

theorem Good.rfl' {env A its} (h : ∀ i ∈ its, i.Ok) : Good env A its its :=
  ⟨h, fun i hi => ⟨i, hi, Covers.rfl' env i⟩, fun i hi _ ha => .inl ⟨i, hi, ha⟩⟩

theorem Good.trans {env A a b c} (h1 : Good env A a b) (h2 : Good env A b c) : Good env A a c := by
  refine ⟨h2.ok, fun i hi => ?_, fun i hi t ht => ?_⟩
  · obtain ⟨j, hj, hc⟩ := h1.keeps i hi
    obtain ⟨k, hk, hc'⟩ := h2.keeps j hj
    exact ⟨k, hk, hc'.trans hc⟩
  · rcases h2.look i hi t ht with ⟨j, hj, h⟩ | h
    · exact h1.look j hj t h
    · exact .inr h

theorem Good.append {env A its} (h : ∀ i ∈ its, i.Ok) (new : Item) (hn : new.Ok)
    (ha : ∀ a, new.lookTy = some a → A a) : Good env A its (its ++ [new]) := by
  refine ⟨?_, fun i hi => ⟨i, by simp [hi], Covers.rfl' env i⟩, ?_⟩
  · intro i hi
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact h i hi
    · exact hn
  · intro i hi a hl
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact .inl ⟨i, hi, hl⟩
    · exact .inr (ha a hl)

/-- Replacing one item by one that covers it. -/
theorem Good.replace {env A} (x y : List Item) (i i' : Item) (h : ∀ j ∈ x ++ i :: y, j.Ok)
    (hi : i'.Ok) (hc : Covers env i' i) (hl : ∀ a, i'.lookTy = some a → i.lookTy = some a) :
    Good env A (x ++ i :: y) (x ++ i' :: y) := by
  have mem : ∀ {j l r} {k : Item}, j ∈ l ++ k :: r ↔ j ∈ l ∨ j = k ∨ j ∈ r := by simp
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj a ha => ?_⟩
  · rcases mem.1 hj with hj | rfl | hj
    · exact h j (mem.2 (.inl hj))
    · exact hi
    · exact h j (mem.2 (.inr (.inr hj)))
  · rcases mem.1 hj with hj | rfl | hj
    · exact ⟨j, mem.2 (.inl hj), Covers.rfl' _ _⟩
    · exact ⟨i', mem.2 (.inr (.inl rfl)), hc⟩
    · exact ⟨j, mem.2 (.inr (.inr hj)), Covers.rfl' _ _⟩
  · rcases mem.1 hj with hj | rfl | hj
    · exact .inl ⟨j, mem.2 (.inl hj), ha⟩
    · exact .inl ⟨i, mem.2 (.inr (.inl rfl)), hl a ha⟩
    · exact .inl ⟨j, mem.2 (.inr (.inr hj)), ha⟩

theorem scanItems_some {hit} : ∀ (its : List Item) (prev : Option Sig) (r : List Item),
    scanItems hit prev its = some r →
    ∃ x i i' y p, its = x ++ i :: y ∧ r = x ++ i' :: y ∧ hitItem hit p i = some i' ∧
      ∀ a, p = some a → prev = some a ∧ x = [] ∨ ∃ pa k, .group pa k a [] ∈ x
  | [], _, _, h => by simp [scanItems] at h
  | i :: its, prev, r, h => by
    rw [scanItems] at h
    split at h
    · rename_i i' hi
      cases h
      exact ⟨[], i, i', its, prev, rfl, rfl, hi, fun a ha => .inl ⟨ha, rfl⟩⟩
    · cases hr : scanItems hit i.endTy its with
      | none => simp [hr] at h
      | some r' =>
        simp only [hr, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨x, j, j', y, p, rfl, rfl, hj, hp⟩ := scanItems_some its i.endTy r' hr
        refine ⟨i :: x, j, j', y, p, rfl, rfl, hj, fun a ha => .inr ?_⟩
        rcases hp a ha with ⟨he, rfl⟩ | ⟨pa, k, hm⟩
        · unfold Item.endTy at he
          split at he
          · rename_i pa k b _
            cases he; exact ⟨pa, k, by simp⟩
          · cases he
        · exact ⟨pa, k, by simp [hm]⟩

/-- The tests only replace a target by a stronger one that is a code object. -/
def HitUp (env : EdgeEnv) (hit : Option Edge → Edge → Option (Edge × Bool)) : Prop :=
  ∀ p e e' s, hit p e = some (e', s) → Stronger env e' e ∧ e' ≠ .methodTable

theorem hitItem_good {env hit} (hu : HitUp env hit) {p i i'} (hi : i.Ok)
    (h : hitItem hit p i = some i') :
    i'.Ok ∧ Covers env i' i ∧ ∀ a, i'.lookTy = some a → i.lookTy = some a := by
  cases i with
  | group => simp [hitItem] at h
  | call pa t =>
    simp only [hitItem, Option.map_eq_some_iff] at h
    obtain ⟨⟨t', s⟩, hh, rfl⟩ := h
    have := hu _ _ _ _ hh
    refine ⟨this.1.isAlone hi, ⟨by simp only [Bool.and_eq_true]; exact fun h => h.1, this.1⟩, ?_⟩
    simp [Item.lookTy]
  | sig t x =>
    simp only [hitItem, Option.map_eq_some_iff] at h
    obtain ⟨⟨x', s⟩, hh, rfl⟩ := h
    have := hu _ _ _ _ hh
    refine ⟨this.1.isTarget hi, ⟨rfl, this.1⟩, ?_⟩
    intro a ha
    cases x' <;> simp_all [Item.lookTy]

/-- `addItem` is a good step; the result has the new item, or an item the test found, replaced as
the test says. In the second case `p` is the signature of an empty lookup, if there is one just
before the item. -/
theorem addItem_good {env A hit} (hu : HitUp env hit) (new : Item) (its : List Item)
    (h : ∀ i ∈ its, i.Ok) (hn : new.Ok) (hl : new.lookTy = none) :
    Good env A its (addItem hit new its) ∧
      (new ∈ addItem hit new its ∨
        ∃ i i' p, i' ∈ addItem hit new its ∧ hitItem hit p i = some i' ∧
          ∀ a, p = some a → ∃ pa k, .group pa k a [] ∈ addItem hit new its) := by
  unfold addItem
  cases hs : scanItems hit none its with
  | none => exact ⟨Good.append h new hn (by simp [hl]), .inl (by simp)⟩
  | some r =>
    obtain ⟨x, i, i', y, p, rfl, rfl, hi, hp⟩ := scanItems_some its none r hs
    have hg := hitItem_good hu (h i (by simp)) hi
    refine ⟨Good.replace x y i i' h hg.1 hg.2.1 hg.2.2, .inr ⟨i, i', p, by simp, hi, ?_⟩⟩
    intro a ha
    rcases hp a ha with ⟨h, _⟩ | ⟨pa, k, hm⟩
    · cases h
    · exact ⟨pa, k, by simp [hm]⟩

theorem one_mi_up (env : EdgeEnv) (m : Nat) (pa : Bool) : HitUp env (oneHitMI env m pa) := by
  intro p e e' s h
  unfold oneHitMI at h
  split at h
  · rename_i hc
    cases h
    refine ⟨.rfl' _ _, ?_⟩
    rintro rfl; simp [miOf] at hc
  · cases h

theorem one_ci_up (env : EdgeEnv) (c : Nat) (pa : Bool) : HitUp env (oneHitCI env c pa) := by
  intro p e e' s h
  unfold oneHitCI at h
  split at h
  · rename_i hc
    cases e <;> simp only [reduceCtorEq] at h
    · split at h
      · cases h; exact ⟨.rfl' _ _, nofun⟩
      · cases h
    · cases h
      simp only [miOf, Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at hc
      exact ⟨.inr (.inl ⟨_, _, rfl, rfl, hc.1.symm⟩), nofun⟩
  · cases h

theorem invoke_mi_up (env : EdgeEnv) (a : Sig) (t : Edge) : HitUp env (invokeHitMI env a t) := by
  intro p e e' s h
  have : e' = e ∧ e ≠ .methodTable := by
    cases e <;> simp only [invokeHitMI, Bool.false_and, Bool.false_eq_true, ite_false, reduceCtorEq] at h
    all_goals
      split at h
      · cases h; exact ⟨rfl, nofun⟩
      · cases h
  exact ⟨this.1 ▸ .rfl' _ _, this.1 ▸ this.2⟩

theorem invoke_ci_up (env : EdgeEnv) (a : Sig) (c : Nat) : HitUp env (invokeHitCI env a c) := by
  intro p e e' s h
  unfold invokeHitCI at h
  split at h
  · cases e <;> simp only [reduceCtorEq] at h <;> split at h <;> cases h
    · exact ⟨.rfl' _ _, nofun⟩
    · rename_i hc
      exact ⟨.inr (.inl ⟨_, _, rfl, rfl, (beq_iff_eq.1 hc).symm⟩), nofun⟩
    · rename_i hc
      exact ⟨.inr (.inr ⟨_, _, rfl, rfl, (beq_iff_eq.1 hc).symm⟩), nofun⟩
  · cases h

theorem inline_mi_up (env : EdgeEnv) (m : Nat) : HitUp env (inlineHitMI env m) := by
  intro p e e' s h
  cases e <;> simp only [inlineHitMI, reduceCtorEq] at h <;> split at h <;> cases h
  · exact ⟨.rfl' _ _, nofun⟩
  · exact ⟨.rfl' _ _, nofun⟩
  · rename_i hc
    exact ⟨.inr (.inr ⟨_, _, rfl, rfl, (beq_iff_eq.1 hc).symm⟩), nofun⟩

theorem inline_ci_up (env : EdgeEnv) (c : Nat) : HitUp env (inlineHitCI env c) := by
  intro p e e' s h
  cases e <;> simp only [inlineHitCI, reduceCtorEq] at h <;> split at h <;> cases h
  · exact ⟨.rfl' _ _, nofun⟩
  · rename_i hc
    exact ⟨.inr (.inl ⟨_, _, rfl, rfl, (beq_iff_eq.1 hc).symm⟩), nofun⟩
  · rename_i hc
    exact ⟨.inr (.inr ⟨_, _, rfl, rfl, (beq_iff_eq.1 hc).symm⟩), nofun⟩

/-! ## The searches -/

theorem missing_skip (env : EdgeEnv) (a : Sig) (e : Edge) (rest : List Edge)
    (h : (∀ t, e ≠ .ty t) ∨ rest.head? ≠ some .methodTable) :
    hasMissingEdge env a (e :: rest) = hasMissingEdge env a rest := by
  cases e <;> cases rest <;> try simp_all [hasMissingEdge]
  all_goals
    rename_i e' _
    cases e' <;> simp_all [hasMissingEdge]

theorem encode_head (i : Item) (hi : i.Ok) (l : List Edge) :
    (i.encode ++ l).head? ≠ some .methodTable ∧ (i.encode ++ l).head? ≠ none := by
  cases i with
  | call pa t => cases pa <;> cases t <;> simp_all [Item.encode, mark, Item.Ok, isAlone]
  | group pa k a ts => cases pa <;> simp [Item.encode, mark]
  | sig t x => simp [Item.encode]

theorem encodeL_head (its : List Item) (h : ∀ i ∈ its, i.Ok) :
    (encodeL its).head? ≠ some .methodTable := by
  cases its with
  | nil => simp
  | cons i its => rw [encodeL_cons]; exact (encode_head i (h i (by simp)) _).1

/-- The missing-method edge for a signature `==` to `a`. -/
def isMissing (env : EdgeEnv) (a : Sig) : Item → Bool
  | .sig t .methodTable => env.tyEq t a
  | _ => false

theorem missing_targets (env : EdgeEnv) (a : Sig) : ∀ (ts rest : List Edge),
    (∀ t ∈ ts, isTarget t = true) → hasMissingEdge env a (ts ++ rest) = hasMissingEdge env a rest
  | [], _, _ => rfl
  | t :: ts, rest, h => by
    rw [List.cons_append, missing_skip _ _ _ _ (.inl ?_), missing_targets env a ts rest fun x hx => h x (by simp [hx])]
    intro x e
    have := h t (by simp)
    subst e; simp [isTarget] at this

theorem missing_enc (env : EdgeEnv) (a : Sig) : ∀ its : List Item, (∀ i ∈ its, i.Ok) →
    hasMissingEdge env a (encodeL its) = its.any (isMissing env a)
  | [], _ => rfl
  | i :: its, h => by
    have hi := h i (by simp)
    have ht : ∀ j ∈ its, j.Ok := fun j hj => h j (by simp [hj])
    have ih := missing_enc env a its ht
    have hd := encodeL_head its ht
    rw [encodeL_cons, List.any_cons, ← ih]
    cases i with
    | call pa t =>
      have : ∀ x, t ≠ .ty x := by intro x e; subst e; simp [Item.Ok, isAlone] at hi
      cases pa <;> simp only [Item.encode, mark, isMissing, List.cons_append, List.nil_append,
        Bool.false_eq_true, ite_false, ite_true, Bool.false_or]
      · exact missing_skip _ _ _ _ (.inl this)
      · rw [missing_skip _ _ _ _ (.inl (by simp)), missing_skip _ _ _ _ (.inl this)]
    | group pa k b ts =>
      have key : hasMissingEdge env a (.int k :: .ty b :: (ts ++ encodeL its)) =
          hasMissingEdge env a (encodeL its) := by
        rw [missing_skip _ _ _ _ (.inl (by simp)), missing_skip _ _ _ _ (.inr ?_),
          missing_targets env a ts _ hi.2]
        cases ts with
        | nil => exact hd
        | cons t ts =>
          have := hi.2 t (by simp)
          rintro e
          simp only [List.cons_append, List.head?_cons, Option.some.injEq] at e
          subst e; simp [isTarget] at this
      cases pa <;> simp only [Item.encode, mark, isMissing, List.cons_append, List.nil_append,
        Bool.false_eq_true, ite_false, ite_true, Bool.false_or]
      · exact key
      · rw [missing_skip _ _ _ _ (.inl (by simp))]; exact key
    | sig t x =>
      simp only [Item.encode, List.cons_append, List.nil_append]
      cases x <;> simp only [Item.Ok, isTarget, reduceCtorEq, Bool.false_eq_true, or_self] at hi <;>
        simp only [isMissing, Bool.false_or]
      case methodTable =>
        rw [hasMissingEdge, missing_skip _ _ _ _ (.inl (by simp))]
      all_goals rw [missing_skip _ _ _ _ (.inr (by simp)), missing_skip _ _ _ _ (.inl (by simp))]

/-- The lookup group that `find_encoded_lookup` looks for. -/
def isGroup (env : EdgeEnv) (a : Sig) (k : Int) (targets : List Edge) : Item → Bool
  | .group _ k' a' ts => k' == k && (env.tyEq a' a && ts.length == targets.length &&
      (ts.zip targets).all fun p => sameObj p.1 p.2)
  | _ => false

theorem find_step (env : EdgeEnv) (a : Sig) (k : Int) (ts pre rest : List Edge) (e : Edge)
    (hk : ∀ k, e ≠ .int k) :
    findEncodedLookup env a k ts pre (e :: rest) = findEncodedLookup env a k ts (e :: pre) rest := by
  cases e <;> first | exact absurd rfl (hk _) | (rw [findEncodedLookup]; done) | rw [findEncodedLookup]
  all_goals exact hk

theorem find_enc (env : EdgeEnv) (a : Sig) (k : Int) (targets : List Edge) :
    ∀ (its : List Item) (pre : List Edge), (∀ i ∈ its, i.Ok) →
      (its.any (isGroup env a k targets) = false ∧
        findEncodedLookup env a k targets pre (encodeL its) = none) ∨
      ∃ x pa a' ts y, its = x ++ .group pa k a' ts :: y ∧
        isGroup env a k targets (.group pa k a' ts) = true ∧
        findEncodedLookup env a k targets pre (encodeL its) =
          some ((encodeL x ++ mark pa).reverse ++ pre, .int k :: .ty a' :: ts ++ encodeL y)
  | [], pre, _ => by left; simp [findEncodedLookup]
  | i :: its, pre, h => by
    have hi := h i (by simp)
    have ih := find_enc env a k targets its (i.encode.reverse ++ pre) fun j hj => h j (by simp [hj])
    have next : isGroup env a k targets i = false →
        findEncodedLookup env a k targets pre (encodeL (i :: its)) =
          findEncodedLookup env a k targets (i.encode.reverse ++ pre) (encodeL its) →
        (((i :: its).any (isGroup env a k targets) = false ∧
          findEncodedLookup env a k targets pre (encodeL (i :: its)) = none) ∨
        ∃ x pa a' ts y, i :: its = x ++ .group pa k a' ts :: y ∧
          isGroup env a k targets (.group pa k a' ts) = true ∧
          findEncodedLookup env a k targets pre (encodeL (i :: its)) =
            some ((encodeL x ++ mark pa).reverse ++ pre, .int k :: .ty a' :: ts ++ encodeL y)) := by
      intro h1 h2
      rw [h2]
      rcases ih with ⟨h3, h4⟩ | ⟨x, pa, a', ts, y, rfl, h3, h4⟩
      · left; simp [h1, h3, h4]
      · right; exact ⟨i :: x, pa, a', ts, y, rfl, h3, by rw [h4]; simp⟩
    cases i with
    | call pa t =>
      have ht := isAlone_ne_int hi
      apply next rfl
      cases pa <;> simp only [encodeL_cons, Item.encode, mark, List.cons_append, List.nil_append,
        Bool.false_eq_true, ite_false, ite_true]
      · rw [find_step _ _ _ _ _ _ _ ht]; rfl
      · rw [find_step _ _ _ _ _ _ _ (by simp), find_step _ _ _ _ _ _ _ ht]; rfl
    | sig t x =>
      have hx : ∀ k, x ≠ .int k := by intro k e; subst e; simp [Item.Ok, isTarget] at hi
      apply next rfl
      simp only [encodeL_cons, Item.encode, List.cons_append, List.nil_append]
      rw [find_step _ _ _ _ _ _ _ (by simp), find_step _ _ _ _ _ _ _ hx]; rfl
    | group pa k' a' ts =>
      have hlen : ts.length = k'.natAbs := hi.1
      have e1 : ∀ pre, findEncodedLookup env a k targets pre (.int k' :: .ty a' :: (ts ++ encodeL its)) =
          if isGroup env a k targets (.group pa k' a' ts) = true then
            some (pre, .int k' :: .ty a' :: (ts ++ encodeL its))
          else findEncodedLookup env a k targets (ts.reverse ++ .ty a' :: .int k' :: pre) (encodeL its) := by
        intro pre
        have ht : List.take k'.natAbs (ts ++ encodeL its) = ts := by rw [← hlen]; simp
        have hd : List.drop k'.natAbs (ts ++ encodeL its) = encodeL its := by rw [← hlen]; simp
        rw [findEncodedLookup]
        simp only [List.take_succ_cons, List.drop_succ_cons, ht, hd, isGroup, List.length_cons,
          List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append, hlen,
          BEq.rfl, Bool.true_and]
      by_cases hg : isGroup env a k targets (.group pa k' a' ts) = true
      · have hk : k' = k := by
          simp only [isGroup, Bool.and_eq_true, beq_iff_eq] at hg; exact hg.1
        subst hk
        right
        refine ⟨[], pa, a', ts, its, rfl, hg, ?_⟩
        cases pa <;> simp only [encodeL_cons, encodeL_nil, Item.encode, mark, List.cons_append,
          List.nil_append, Bool.false_eq_true, ite_false, ite_true]
        · rw [e1, ite_eq_left hg]; rfl
        · rw [find_step _ _ _ _ _ _ _ (by simp), e1, ite_eq_left hg]; rfl
      · apply next (by simpa using hg)
        cases pa <;> simp only [encodeL_cons, Item.encode, mark, List.cons_append, List.nil_append,
          Bool.false_eq_true, ite_false, ite_true]
        · rw [e1, ite_eq_right hg]; simp
        · rw [find_step _ _ _ _ _ _ _ (by simp), e1, ite_eq_right hg]; simp

end JuliaLean.Proofs.Compiler.src.stmtinfo
