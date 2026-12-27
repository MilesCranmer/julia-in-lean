import JuliaLean.Registry.Types
import JuliaLean.src.gf_invalidation_c

/-!
Properties of `src/gf.c`: whether defining or deleting a method ends the validity of compiled calls
that it changes (`is_replacing`, `invalidate_deleted_dispatch`), and whether
`METHOD_SIG_LATEST_ONLY` is right (`cache_insert`).

These are statements about the algorithms, for every subtype and specificity relation that obeys
`Laws`. `Selected` says which method a call has to use. That real lookups follow it is checked by
`difftest/compiler/methodseq_props.jl`, not here.
-/

namespace JuliaLean.Proofs.src.gf

open JuliaLean.C JuliaLean.Registry

/-- What `src/gf.c` can rely on for `<:` (`sub`) and `jl_type_morespecific` (`msp`). `msp` is not
transitive. -/
structure Laws (sub msp : Val → Val → Bool) : Prop where
  refl : ∀ a, sub a a = true
  trans : ∀ a b c, sub a b = true → sub b c = true → sub a c = true
  /-- A strict subtype is more specific. -/
  strict : ∀ a b, sub a b = true → sub b a = false → msp a b = true
  asymm : ∀ a b, msp a b = true → msp b a = false
  /-- Equal types are not ordered. -/
  equal : ∀ a b, sub a b = true → sub b a = true → msp a b = false

/-- `m` wins over `m2`: it is more specific, or it is the newer one of two methods with equal
signatures. -/
def Beats (sub msp : Val → Val → Bool) (m m2 : Method) : Prop :=
  msp m.sig m2.sig = true ∨
    sub m.sig m2.sig = true ∧ sub m2.sig m.sig = true ∧ m2.primaryWorld < m.primaryWorld

/-- `m` is the method for a call of type `t` when `ms` are defined: it applies, and it beats every
other method that applies. -/
def Selected (sub msp : Val → Val → Bool) (ms : List Method) (t : Val) (m : Method) : Prop :=
  m ∈ ms ∧ sub t m.sig = true ∧
    ∀ m2 ∈ ms, m2.uid ≠ m.uid → sub t m2.sig = true → Beats sub msp m m2

/-- The methods of `ms` that are valid in `world`. -/
def activeIn (ms : List Method) (world : Nat) : List Method :=
  ms.filter fun m => decide (m.primaryWorld ≤ world ∧ world ≤ m.deletedWorld)

def UniqueUids (ms : List Method) : Prop := ∀ a ∈ ms, ∀ b ∈ ms, a.uid = b.uid → a = b

/-- A call has at most one method. So the method does not depend on the order in which the
signatures were defined, except between equal ones. -/
def SelectedUnique : Prop :=
  ∀ (sub msp : Val → Val → Bool) (ms : List Method) (t : Val) (a b : Method),
    Laws sub msp → UniqueUids ms → Selected sub msp ms t a → Selected sub msp ms t b → a = b

theorem beats_asymm {sub msp} (L : Laws sub msp) {a b : Method} (h : Beats sub msp a b) :
    ¬ Beats sub msp b a := by
  rintro h'
  rcases h with h | ⟨h1, h2, h3⟩ <;> rcases h' with h' | ⟨h1', h2', h3'⟩
  · rw [L.asymm _ _ h] at h'; cases h'
  · rw [L.equal _ _ h2' h1'] at h; cases h
  · rw [L.equal _ _ h2 h1] at h'; cases h'
  · omega

theorem selectedUnique_proven : SelectedUnique := by
  intro sub msp ms t a b L U ⟨ha, hta, wa⟩ ⟨hb, htb, wb⟩
  by_cases h : a.uid = b.uid
  · exact U a ha b hb h
  · exact absurd (wb a ha h hta) (beats_asymm L (wa b hb (Ne.symm h) htb))

/-! ### `is_replacing` -/

/-- `ops` answers `<:` and `jl_type_morespecific` with `sub` and `msp`. -/
structure Answers (ops : GfOps) (sub msp : Val → Val → Bool) : Prop where
  subtype : ∀ a b, ops.subtype a b = pure (sub a b)
  typeMorespecific : ∀ a b, ops.typeMorespecific a b = pure (msp a b)

/-- The call of `is_replacing` by `_invalidate_dispatch_backedges` for the call type `t`, when `new`
is defined and the methods `ms` are in the table. -/
def replaces (ops : GfOps) (msp : Val → Val → Bool) (ms : List Method) (t : Val) (m new : Method) :
    CM Bool :=
  isReplacing ops (!msp new.sig m.sig) m ms.toArray t none (ms.map (msp ·.sig new.sig)).toArray

/-- If a new method takes away a call from the method `m` that it had, then `is_replacing` says so,
and `m`'s callers are invalidated. `new` is not a redefinition: that is a different path. -/
def InsertionInvalidatesChangedCalls : Prop :=
  ∀ (sub msp : Val → Val → Bool) (ops : GfOps) (ms : List Method) (t : Val) (m new : Method) (s : Nat),
    Laws sub msp → Answers ops sub msp → UniqueUids (ms ++ [new]) →
    (∀ a ∈ ms, a.primaryWorld < new.primaryWorld) →
    (∀ a ∈ ms, ¬ (sub a.sig new.sig = true ∧ sub new.sig a.sig = true)) →
    Selected sub msp ms t m → ¬ Selected sub msp (ms ++ [new]) t m →
    (replaces ops msp ms t m new).run s = .ok (true, s)

/-- `InsertionInvalidatesChangedCalls`, if no two methods have equal signatures. -/
def InsertionInvalidatesDistinct : Prop :=
  ∀ (sub msp : Val → Val → Bool) (ops : GfOps) (ms : List Method) (t : Val) (m new : Method) (s : Nat),
    Laws sub msp → Answers ops sub msp → UniqueUids (ms ++ [new]) →
    (∀ a ∈ ms, a.primaryWorld < new.primaryWorld) →
    (∀ a ∈ ms ++ [new], ∀ b ∈ ms ++ [new], a.uid ≠ b.uid →
      ¬ (sub a.sig b.sig = true ∧ sub b.sig a.sig = true)) →
    Selected sub msp ms t m → ¬ Selected sub msp (ms ++ [new]) t m →
    (replaces ops msp ms t m new).run s = .ok (true, s)

/-- `is_replacing` misses a changed call only because of another method `m2` that applies to the
call and that `m` beats: either `m2` beats the new method, or `m2` is an older definition with the
signature of `m`. -/
def InsertionMissesOnlyBeaten : Prop :=
  ∀ (sub msp : Val → Val → Bool) (ops : GfOps) (ms : List Method) (t : Val) (m new : Method) (s : Nat),
    Laws sub msp → Answers ops sub msp → Selected sub msp ms t m →
    (∀ m2 ∈ ms, m2.uid ≠ m.uid → sub t m2.sig = true →
      msp m2.sig new.sig = false ∧ msp m.sig m2.sig = true) →
    (replaces ops msp ms t m new).run s = .ok (true, s)

theorem forIn_yield {α β : Type} (l : List α) (b : β) (f : α → β → CM (ForInStep β))
    (h : ∀ k ∈ l, f k b = pure (.yield b)) : forIn l b f = pure b := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [List.forIn_cons, h k (List.mem_cons_self ..), pure_bind]
    exact ih fun j hj => h j (List.mem_cons_of_mem _ hj)

theorem isReplacing_true {ops : GfOps} {sub msp} (A : Answers ops sub msp) (ambig : Bool)
    (m : Method) (d : Array Method) (t : Val) (morespec : Array Bool)
    (h : ∀ k, k < d.size → d[k]!.uid ≠ m.uid → sub t d[k]!.sig = true →
      morespec[k]! = false ∧ (ambig = true → msp m.sig d[k]!.sig = true)) :
    isReplacing ops ambig m d t none morespec = pure true := by
  unfold isReplacing
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  rw [forIn_yield]
  · rfl
  · intro k hk
    have hk : k < d.size := by simp at hk; omega
    have h := h k hk
    simp only [A.subtype, A.typeMorespecific, pure_bind]
    by_cases hu : m.uid = d[k]!.uid
    · simp [hu]
    · cases hs : sub t d[k]!.sig with
      | false => simp
      | true =>
        obtain ⟨h1, h2⟩ := h (Ne.symm hu) hs
        cases ambig with
        | false => simp [h1]
        | true => simp [h1, h2 rfl]

theorem getElem!_mem' {ms : List Method} {k : Nat} (hk : k < ms.length) : ms[k]! ∈ ms := by
  rw [getElem!_pos ms k hk]; exact List.getElem_mem hk

theorem replaces_true {ops : GfOps} {sub msp} (A : Answers ops sub msp) (ms : List Method) (t : Val)
    (m new : Method)
    (h : ∀ m2 ∈ ms, m2.uid ≠ m.uid → sub t m2.sig = true →
      msp m2.sig new.sig = false ∧ msp m.sig m2.sig = true) :
    replaces ops msp ms t m new = pure true := by
  apply isReplacing_true A
  intro k hk hu hs
  simp only [List.size_toArray] at hk
  have e : ms.toArray[k]! = ms[k]! := by simp
  rw [e] at hu hs ⊢
  obtain ⟨h1, h2⟩ := h _ (getElem!_mem' hk) hu hs
  refine ⟨?_, fun _ => h2⟩
  rw [getElem!_pos _ k (by simpa using hk)]
  rw [getElem!_pos ms k hk] at h1
  simpa using h1

theorem insertionMissesOnlyBeaten_proven : InsertionMissesOnlyBeaten := by
  intro sub msp ops ms t m new s _ A _ h
  rw [replaces_true A ms t m new h]; rfl

/-- The fix: `is_replacing` without the other methods that `m` beats. -/
def ReplacingWithoutBeaten : Prop :=
  ∀ (sub msp : Val → Val → Bool) (ops : GfOps) (ms ms' : List Method) (t : Val) (m new : Method) (s : Nat),
    Answers ops sub msp → Selected sub msp ms t m →
    (∀ m2 ∈ ms', m2 ∈ ms ∧ (m2.uid ≠ m.uid → ¬ Beats sub msp m m2)) →
    (replaces ops msp ms' t m new).run s = .ok (true, s)

theorem replacingWithoutBeaten_proven : ReplacingWithoutBeaten := by
  intro sub msp ops ms ms' t m new s A ⟨_, _, w⟩ h
  rw [replaces_true A]; · rfl
  intro m2 h2 hu hs
  exact absurd (w m2 (h m2 h2).1 hu hs) ((h m2 h2).2 hu)

/-! ### The two counterexamples -/

def intT : Val := .datatype "Core.Int64" []
def strT : Val := .datatype "Core.String" []
def sig (ps : List Val) : Val := .datatype tupleName (.datatype "Main.f" [] :: ps)
def meth (uid : Nat) (s : Val) : Method := { uid := uid, sig := s, primaryWorld := uid + 1 }

/-- The number of `t` in `ts`; every other type gets `ts.length`. -/
def code (ts : List Val) (t : Val) : Nat := (ts.findIdx? (t == ·)).getD ts.length

/-- `<:` on `ts`, from the pairs of different types where it holds. -/
def subOf (ts : List Val) (l : List (Nat × Nat)) (a b : Val) : Bool :=
  code ts a == code ts b || l.contains (code ts a, code ts b)
/-- `morespecific` on `ts`, from the pairs where it holds. -/
def mspOf (ts : List Val) (l : List (Nat × Nat)) (a b : Val) : Bool :=
  l.contains (code ts a, code ts b)

theorem code_lt (ts : List Val) (t : Val) : code ts t < ts.length + 1 := by
  unfold code
  cases h : ts.findIdx? (t == ·) with
  | none => simp
  | some i =>
    have := (List.findIdx?_eq_some_iff_getElem.1 h).1
    simp; omega

/-- `Laws` for the numbers below `n`. -/
def lawsBelow (n : Nat) (s m : List (Nat × Nat)) : Bool :=
  let sub (a b : Nat) := a == b || s.contains (a, b)
  let msp (a b : Nat) := m.contains (a, b)
  (List.range n).all fun a => (List.range n).all fun b =>
    (!(sub a b && !sub b a) || msp a b) && !(msp a b && msp b a) && !(sub a b && sub b a && msp a b) &&
    (List.range n).all fun c => !(sub a b && sub b c) || sub a c

theorem laws_of (ts : List Val) (s m : List (Nat × Nat)) (h : lawsBelow (ts.length + 1) s m = true) :
    Laws (subOf ts s) (mspOf ts m) := by
  simp only [lawsBelow, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  have key := fun a b => h (code ts a) (code_lt ts a) (code ts b) (code_lt ts b)
  constructor
  · intro a; simp [subOf]
  · intro a b c h1 h2
    have := (key a b).2 (code ts c) (code_lt ts c)
    unfold subOf at *
    rw [h1, h2] at this; simpa using this
  · intro a b h1 h2
    have := (key a b).1.1.1
    unfold subOf mspOf at *
    rw [h1, h2] at this; simpa using this
  · intro a b h1
    have := (key a b).1.1.2
    unfold mspOf at *
    rw [h1] at this; simpa using this
  · intro a b h1 h2
    have := (key a b).1.2
    unfold subOf mspOf at *
    rw [h1, h2] at this; simpa using this

/-- Operations that answer from `sub` and `msp`. The others are not used. -/
def tableOps (sub msp : Val → Val → Bool) : GfOps :=
  { (gfOps 0 default) with
    subtype := fun a b => pure (sub a b)
    typeMorespecific := fun a b => pure (msp a b) }

theorem tableOps_answers (sub msp) : Answers (tableOps sub msp) sub msp :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

instance (sub msp m m2) : Decidable (Beats sub msp m m2) := by unfold Beats; infer_instance

/-- `Tuple{f,Int,Int}`, `Tuple{f,Any,Int}`, `Tuple{f,Int,Any}`. The last two are ambiguous. -/
def twoArgs : List Val := [sig [intT, intT], sig [anyType, intT], sig [intT, anyType]]
def twoArgsSub := subOf twoArgs [(0, 1), (0, 2)]
def twoArgsMsp := mspOf twoArgs [(0, 1), (0, 2)]

/-- `g(::Any, ::Int)` defined twice, a call `g(1, 1)`, then `g(::Int, ::Any)`. -/
theorem insertionInvalidatesChangedCalls_refuted : ¬ InsertionInvalidatesChangedCalls := by
  intro h
  have := h twoArgsSub twoArgsMsp (tableOps twoArgsSub twoArgsMsp)
    [meth 0 (sig [anyType, intT]), meth 1 (sig [anyType, intT])] (sig [intT, intT])
    (meth 1 (sig [anyType, intT])) (meth 2 (sig [intT, anyType])) 0
    (laws_of _ _ _ (by decide +kernel)) (tableOps_answers _ _)
    (by intro a ha b hb; simp at ha hb; rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp [meth])
    (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> decide)
    (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> decide +kernel)
    ⟨by simp, by decide +kernel, by
      intro a ha; simp at ha; rcases ha with rfl | rfl <;> decide +kernel⟩
    (by
      rintro ⟨-, -, w⟩
      exact absurd (w (meth 2 (sig [intT, anyType])) (by simp) (by decide) (by decide +kernel)) (by decide +kernel))
  exact absurd (congrArg (fun r => match r with | .ok (b, _) => b | .error _ => true) this) (by decide +kernel)

/-- `Tuple{f,Int}`, `Tuple{f,Any}`, `Tuple{f,Union{Int,String},Vararg{Any}}`, and
`Tuple{f,Any,Vararg{Int}}`. The third beats the second, the second the fourth, and the third and
the fourth are ambiguous. -/
def withVararg : List Val :=
  [sig [intT], sig [anyType], sig [.union intT strT, .vararg (some anyType) none],
   sig [anyType, .vararg (some intT) none]]
def withVarargSub := subOf withVararg [(0, 1), (0, 2), (0, 3), (1, 3)]
def withVarargMsp := mspOf withVararg [(0, 1), (2, 1), (0, 2), (0, 3), (1, 3)]

/-- `f(x)`, `f(x::Union{Int,String}, y...)`, a call `f(1)`, then `f(x, y::Int...)`. -/
theorem insertionInvalidatesDistinct_refuted : ¬ InsertionInvalidatesDistinct := by
  intro h
  have := h withVarargSub withVarargMsp (tableOps withVarargSub withVarargMsp)
    [meth 0 withVararg[1]!, meth 1 withVararg[2]!] (sig [intT])
    (meth 1 withVararg[2]!) (meth 2 withVararg[3]!) 0
    (laws_of _ _ _ (by decide +kernel)) (tableOps_answers _ _)
    (by intro a ha b hb; simp at ha hb; rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp [meth])
    (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> decide)
    (by
      intro a ha b hb; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide +kernel)
    ⟨by simp, by decide +kernel, by
      intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> decide +kernel⟩
    (by
      rintro ⟨-, -, w⟩
      exact absurd (w (meth 2 withVararg[3]!) (by simp) (by decide) (by decide +kernel)) (by decide +kernel))
  exact absurd (congrArg (fun r => match r with | .ok (b, _) => b | .error _ => true) this) (by decide +kernel)

/-! ### `invalidate_deleted_dispatch` -/

/-- The table after deleting `d`. -/
def without (ms : List Method) (d : Method) : List Method := ms.filter (·.uid != d.uid)

/-- Whether `invalidate_deleted_dispatch` visits the callers of `m` when `d` is deleted. That `m`
and `d` overlap is a separate condition. -/
def walks (msp : Val → Val → Bool) (d m : Method) : Bool := !msp m.sig d.sig

/-- `m` is one of the methods that a caller with an argument type `q` has an edge to: some call `c`
of that type uses it. -/
def HasEdge (sub msp : Val → Val → Bool) (ms : List Method) (q : Val) (m : Method) : Prop :=
  ∃ c, sub c q = true ∧ Selected sub msp ms c m

/-- If deleting `d` gives a call `c` another method, then every caller that can make that call has
an edge to `d`, or to a method whose callers are visited. The caller knows the type `q` of the
arguments, and one of its methods applies to all of `q`, so it has no edge for a missing method. -/
def DeletionInvalidatesChangedCalls : Prop :=
  ∀ (sub msp : Val → Val → Bool) (ms : List Method) (d m0 m' : Method) (q c : Val),
    Laws sub msp → UniqueUids ms → d ∈ ms → sub c q = true →
    HasEdge sub msp ms q m0 → sub q m0.sig = true →
    Selected sub msp (without ms d) c m' → ¬ Selected sub msp ms c m' →
    ∃ m, HasEdge sub msp ms q m ∧ (m = d ∨ walks msp d m = true)

/-- `Tuple{f,C1}`, `Tuple{f,TB}`, `Tuple{f,TA,Vararg{Int}}`, `Tuple{f,C1,Vararg{Any}}` with
`C1 <: TB <: TA`. The fourth beats the second, the second the third, and the third and the fourth
are ambiguous. -/
def deletion : List Val :=
  let t (s : String) : Val := .datatype s []
  [sig [t "Main.C1"], sig [t "Main.TB"], sig [t "Main.TA", .vararg (some intT) none],
   sig [t "Main.C1", .vararg (some anyType) none]]
def deletionSub := subOf deletion [(0, 1), (0, 2), (1, 2), (0, 3)]
def deletionMsp := mspOf deletion [(0, 1), (3, 1), (0, 2), (1, 2), (0, 3)]

/-- `f(::TB)`, `f(::TA, ::Int...)`, `f(::C1, ::Any...)`, a call `f(x::TB)`, and the second method
is deleted. -/
theorem deletionInvalidatesChangedCalls_refuted : ¬ DeletionInvalidatesChangedCalls := by
  intro h
  let m1 := meth 0 deletion[1]!
  let d := meth 1 deletion[2]!
  let m3 := meth 2 deletion[3]!
  have L : Laws deletionSub deletionMsp := laws_of _ _ _ (by decide +kernel)
  have m1sel : Selected deletionSub deletionMsp [m1, d, m3] deletion[1]! m1 := ⟨by simp, by decide +kernel, by
    intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> decide +kernel⟩
  obtain ⟨m, ⟨c, hc, hm, hs, w⟩, hw⟩ := h deletionSub deletionMsp [m1, d, m3] d m1 m3 deletion[1]! deletion[0]! L
    (by intro a ha b hb; simp at ha hb; rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp [meth, m1, d, m3])
    (by simp) (by decide +kernel) ⟨_, by decide +kernel, m1sel⟩ (by decide +kernel)
    ⟨by simp [without, m1, d, m3, meth], by decide +kernel, by
      intro a ha; simp [without, m1, d, m3, meth] at ha
      rcases ha with rfl | rfl <;> decide +kernel⟩
    (by rintro ⟨-, -, w⟩; exact absurd (w d (by simp) (by decide) (by decide +kernel)) (by decide +kernel))
  have c1 : deletionSub c m1.sig = true := hc
  have cd : deletionSub c d.sig = true := L.trans _ _ _ hc (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · rcases hw with hw | hw
    · exact absurd (congrArg Method.uid hw) (by decide)
    · exact absurd hw (by decide +kernel)
  · exact absurd (w m1 (by simp) (by decide) c1) (by decide +kernel)
  · exact absurd (w d (by simp) (by decide) cd) (by decide +kernel)

/-- The fix: visit the callers of every method that overlaps the deleted one. If deleting `d` gives
a call `c` another method, then `d` applies to `c`, and so does the edge that covers all of `q`. -/
def DeletionWalkOverlapping : Prop :=
  ∀ (sub msp : Val → Val → Bool) (ms : List Method) (d m0 m' : Method) (q c : Val),
    Laws sub msp → UniqueUids ms → d ∈ ms → sub c q = true → sub q m0.sig = true →
    Selected sub msp (without ms d) c m' → ¬ Selected sub msp ms c m' →
    sub c d.sig = true ∧ sub c m0.sig = true

theorem deletionWalkOverlapping_proven : DeletionWalkOverlapping := by
  intro sub msp ms d m0 m' q c L U hd' hc hq ⟨hm, hs, w⟩ hn
  refine ⟨?_, L.trans _ _ _ hc hq⟩
  cases hd : sub c d.sig with
  | true => rfl
  | false =>
    refine absurd ⟨(List.mem_filter.1 hm).1, hs, fun a ha hu has => ?_⟩ hn
    by_cases e : a.uid = d.uid
    · rw [U a ha d hd' e, hd] at has; cases has
    · exact w a (List.mem_filter.2 ⟨ha, by simpa using e⟩) hu has

/-! ### `METHOD_SIG_LATEST_ONLY` -/

/-- When a lookup of `t` in `world` finds `m`, and `cache_insert` then sets `METHOD_SIG_LATEST_ONLY`
on the `MethodInstance`, `m` is also the method for `t` in the newest world `now`. -/
def LatestOnlyIsLatest : Prop :=
  ∀ (sub msp : Val → Val → Bool) (ms : List Method) (t : Val) (m : Method) (mi : MethInst) (world now : Nat),
    Laws sub msp → UniqueUids ms → world ≤ now → (∀ a ∈ ms, a.primaryWorld ≤ now) →
    Selected sub msp (activeIn ms world) t m → mi.dispatchStatus = 0 →
    (cacheInsertStatus m mi t m.primaryWorld).dispatchStatus = methodSigLatestOnly →
    Selected sub msp (activeIn ms now) t m

/-- `f(x)`, `f(::Int)`, `f(::String)`, and a call `f("a")` in the world before the last one. -/
theorem latestOnlyIsLatest_refuted : ¬ LatestOnlyIsLatest := by
  intro h
  let ts := [sig [strT], sig [anyType], sig [intT]]
  let m : Method := { meth 0 (sig [anyType]) with interferences := [1, 2] }
  have := h (subOf ts [(0, 1), (2, 1)]) (mspOf ts [(0, 1), (2, 1)])
    [m, meth 1 (sig [intT]), meth 2 (sig [strT])] (sig [strT]) m
    { method := some 0, defSig := sig [anyType], specTypes := sig [strT] } 2 3
    (laws_of _ _ _ (by decide +kernel))
    (by intro a ha b hb; simp at ha hb; rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp [meth, m])
    (by decide)
    (by intro a ha; simp at ha; rcases ha with rfl | rfl | rfl <;> decide)
    ⟨by simp [activeIn, meth, m, worldMax], by decide +kernel, by
      intro a ha; simp [activeIn, meth, m, worldMax] at ha
      rcases ha with rfl | rfl <;> decide +kernel⟩
    rfl (by decide +kernel)
  exact absurd (this.2.2 (meth 2 (sig [strT])) (by simp [activeIn, meth, worldMax]) (by decide) (by decide +kernel))
    (by decide +kernel)

/-- The fix: the mark is right if the lookup result holds up to the newest world, which is what
`unconstrained_max` in `cache_insert` says. That is, `m` was not deleted, and every method that
applies to `t` and is newer than `world` is gone. -/
def LatestOnlyIfUnconstrained : Prop :=
  ∀ (sub msp : Val → Val → Bool) (ms : List Method) (t : Val) (m : Method) (world now : Nat),
    world ≤ now → Selected sub msp (activeIn ms world) t m → now ≤ m.deletedWorld →
    (∀ a ∈ activeIn ms now, sub t a.sig = true → a.primaryWorld ≤ world) →
    Selected sub msp (activeIn ms now) t m

theorem latestOnlyIfUnconstrained_proven : LatestOnlyIfUnconstrained := by
  intro sub msp ms t m world now hw ⟨hm, hc, w⟩ hd hn
  simp only [activeIn, List.mem_filter, decide_eq_true_eq] at hm hn w ⊢
  refine ⟨by simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨hm.1, by omega, hd⟩, hc, ?_⟩
  intro a ha hu hs
  simp only [List.mem_filter, decide_eq_true_eq] at ha
  have := hn a ha hs
  exact w a ⟨ha.1, this, by omega⟩ hu hs

private def src : String := "src/gf.c"

/-- Registry entries of `src/gf.c`. -/
def entries : List Entry := [
  { id := "gf-selected-unique", juliaFile := src, juliaFns := ["sort_mlmatches"],
    statement := "For any subtype and specificity relation where a strict subtype is more specific, equal types are not ordered, and specificity is asymmetric but maybe not transitive: at most one applicable method beats every other applicable method. A method beats another if it is more specific, or if it is the newer of two methods with equal signatures. So the method of a call depends on the order of definition only between equal signatures.",
    source := "doc/src/manual/methods.md (the most specific method is called); invariant",
    status := .proven, prop := ``SelectedUnique, thm := some ``selectedUnique_proven,
    notes := "This is about the specification, not about sort_mlmatches: that lookups return this method is only tested, by difftest/compiler/methodseq_props.jl. The unexplained failures there that were examined come from typeintersect, which can lose tuples." },
  { id := "gf-insertion-invalidates-changed-calls", juliaFile := src, juliaFns := ["is_replacing"],
    statement := "If defining a method takes a call away from the method m that it had, by a better method or by an ambiguity, then is_replacing returns true for m, so that the callers of m are invalidated.",
    source := "comment src/gf.c:2434",
    status := .refuted, prop := ``InsertionInvalidatesChangedCalls, thm := some ``insertionInvalidatesChangedCalls_refuted,
    issue := "none found (queries in bugs/gf-insertion-invalidates-changed-calls.yaml); fix in JuliaLang/julia#66171 (open PR)",
    notes := "Counterexample: g(::Any,::Int) defined twice, a call g(1,1), then g(::Int,::Any). The replaced method stays in the typemap, is not less specific than m, and stops the search. The relations on the signatures are those of Julia." },
  { id := "gf-insertion-invalidates-distinct", juliaFile := src, juliaFns := ["is_replacing"],
    statement := "gf-insertion-invalidates-changed-calls, if no two methods have equal signatures.",
    source := "comment src/gf.c:2434",
    status := .refuted, prop := ``InsertionInvalidatesDistinct, thm := some ``insertionInvalidatesDistinct_refuted,
    issue := "none found (see gf-insertion-invalidates-changed-calls)",
    notes := "Counterexample: f(x), f(x::Union{Int,String}, y...), a call f(1), then f(x, y::Int...). The first method applies and beats the new one, but the second, which the call used, beats the first." },
  { id := "gf-insertion-misses-only-beaten", juliaFile := src, juliaFns := ["is_replacing"],
    statement := "is_replacing returns true for the method m of a call if every other applicable method is less specific than m and does not beat the new method.",
    source := "comment src/gf.c:2434",
    status := .proven, prop := ``InsertionMissesOnlyBeaten, thm := some ``insertionMissesOnlyBeaten_proven,
    notes := "General, for any relations. So the two refuted properties show every way to miss a changed call." },
  { id := "gf-insertion-without-beaten", juliaFile := src, juliaFns := ["is_replacing"],
    statement := "If the other methods that m beats are left out of the list, is_replacing returns true for the method m of a call.",
    source := "possible fix for gf-insertion-invalidates-changed-calls",
    status := .proven, prop := ``ReplacingWithoutBeaten, thm := some ``replacingWithoutBeaten_proven,
    notes := "General. It covers calls with one exact signature, where the intersection is the signature of the MethodInstance." },
  { id := "gf-deletion-invalidates-changed-calls", juliaFile := src, juliaFns := ["invalidate_deleted_dispatch"],
    statement := "If deleting a method gives a call another method, then a caller that can make that call, and whose lookup found a method for all its argument types, has an edge to the deleted method or to a method whose callers invalidate_deleted_dispatch visits.",
    source := "comment src/gf.c:3684-3685 (walk their backedges)",
    status := .refuted, prop := ``DeletionInvalidatesChangedCalls, thm := some ``deletionInvalidatesChangedCalls_refuted,
    issue := "none found (queries in bugs/gf-deletion-invalidates-changed-calls.yaml); fix in JuliaLang/julia#66171 (open PR)",
    notes := "Counterexample: f(::TB), f(::TA, ::Int...), f(::C1, ::Any...) with C1 <: TB <: TA, a call f(x::TB), and the second method is deleted. The caller has an edge to the first method only, which is skipped because it beats the deleted one." },
  { id := "gf-deletion-walk-overlapping", juliaFile := src, juliaFns := ["invalidate_deleted_dispatch"],
    statement := "If deleting a method gives a call another method, then the deleted method applies to that call, and so does the method that covers all argument types of a caller that can make it. So the two overlap, and visiting the callers of every overlapping method finds the caller.",
    source := "possible fix for gf-deletion-invalidates-changed-calls",
    status := .proven, prop := ``DeletionWalkOverlapping, thm := some ``deletionWalkOverlapping_proven,
    notes := "General. In the model of invalidate_deleted_dispatch, leaving out the test for more specific methods invalidates the caller of the counterexample." },
  { id := "gf-latest-only-is-latest", juliaFile := src, juliaFns := ["cache_insert"],
    statement := "If a lookup in some world finds m and cache_insert then sets METHOD_SIG_LATEST_ONLY on the MethodInstance, m is also the method for that call in the newest world.",
    source := "comment src/julia_internal.h:813",
    status := .refuted, prop := ``LatestOnlyIsLatest, thm := some ``latestOnlyIsLatest_refuted,
    issue := "none found (queries in bugs/gf-latest-only-is-latest.yaml); fix in JuliaLang/julia#66171 (open PR)",
    notes := "Counterexample: f(x), f(::Int), f(::String), and a call f(\"a\") in the world before the last definition." },
  { id := "gf-latest-only-if-unconstrained", juliaFile := src, juliaFns := ["cache_insert"],
    statement := "If a lookup in some world finds m, m was not deleted since, and no method that applies to the call was added since, then m is also the method for that call in the newest world.",
    source := "possible fix for gf-latest-only-is-latest: test unconstrained_max",
    status := .proven, prop := ``LatestOnlyIfUnconstrained, thm := some ``latestOnlyIfUnconstrained_proven,
    notes := "General." }]

end JuliaLean.Proofs.src.gf
