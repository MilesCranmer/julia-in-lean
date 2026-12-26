import JuliaLean.Registry.Types
import JuliaLean.Compiler.src.bindinginvalidations
import JuliaLean.Proofs.Compiler.src.reinfer

/-!
Properties of `Compiler/src/bindinginvalidations.jl`. The model is
`JuliaLean/Compiler/src/bindinginvalidations.lean`; the runtime queries of
`invalidate_code_for_globalref!` are its `BindingInvalidationOracle`.
-/

namespace JuliaLean.Proofs.Compiler.src.bindinginvalidations

open JuliaLean.Registry JuliaLean.Compiler.CICache JuliaLean.Compiler.Reinfer
open JuliaLean.Proofs.Compiler.src.reinfer.Monad

/-- The bindings of the `GlobalRef`s `foreachgr` visits, in order: a statement's own binding when
it is a `GlobalRef`, then each `GlobalRef` its `userefs` yield. -/
def grVisits (src : List Stmt) : List Nat :=
  src.flatMap fun st => st.gr.toList ++ st.uses.filterMap id

/-- What `anygr` asks about: only the statement when it is a `GlobalRef` (it skips that
statement's `userefs`), otherwise the `GlobalRef`s its `userefs` yield. -/
def anyVisits (src : List Stmt) : List Nat :=
  src.flatMap fun st => match st.gr with | some g => [g] | none => st.uses.filterMap id

/-- `userefs(stmt)` yields nothing for a statement that is a `GlobalRef`: `userefs` marks only
`Expr`s, control-flow nodes, SSA values, `PiNode`s, `PhiNode`s, `UpsilonNode`s, `EnterNode`s and
`Argument`s as relevant (`Compiler/src/ssair/ir.jl:738-742`), and iteration of an irrelevant
statement stops at once (`:738-739`). -/
def GRStmtsHaveNoUses (src : List Stmt) : Prop := ∀ st ∈ src, st.gr.isSome = true → st.uses = []

/-- `foreachgr(visit, src)` calls `visit` on each visited `GlobalRef` in order; `anygr(visit, src)`
answers whether `visit` holds for one of the `GlobalRef`s it asks about, and those are exactly the
ones `foreachgr` visits when `GlobalRef` statements have no `userefs` (so the early `continue` loses
nothing); `should_invalidate_code_for_globalref(gr, src)` then holds exactly when `src` reads `gr`;
`scan_edge_list(ci, b)` holds exactly when `ci` has an edge list that contains the binding `b`;
`export_affecting_partition_flags(p, leaf)` reads whether the leaf's kind is FAILED, whether it is
some guard kind, and `p`'s exported and deprecated flags. -/
def GlobalrefScan : Prop :=
  (∀ {m : Type → Type} [Monad m] [LawfulMonad m] (visit : Nat → m Unit) (src : List Stmt),
    foreachgr visit src = (grVisits src).forM visit) ∧
  (∀ (visit : Nat → Bool) (src : List Stmt), anygr visit src = (anyVisits src).any visit) ∧
  (∀ src, GRStmtsHaveNoUses src → anyVisits src = grVisits src) ∧
  (∀ gr src, GRStmtsHaveNoUses src → (shouldInvalidateCodeForGlobalref gr src = true ↔ gr ∈ grVisits src)) ∧
  (∀ (c : CIR) (b : Nat), scanEdgeList c b = true ↔
    ∃ es, c.edges = some es ∧ ∃ e ∈ es.toList, (match e with | .binding b' => b' = b | _ => False)) ∧
  (∀ (p : Partition) (leafKind : Nat), exportAffectingPartitionFlags p leafKind =
    (leafKind % 16 == 7, leafKind % 16 == 9 || leafKind % 16 == 7 || leafKind % 16 == 10 ||
       (leafKind % 16 == 12 || leafKind % 16 == 13),
     p.kind &&& 0x10 != 0, p.kind &&& 0x20 != 0))

theorem foreachUse_eq {m : Type → Type} [Monad m] [LawfulMonad m] (visit : Nat → m Unit) :
    ∀ uses : List (Option Nat), foreachgr.foreachUse visit uses = (uses.filterMap id).forM visit
  | [] => rfl
  | none :: us => by simp [foreachgr.foreachUse, foreachUse_eq visit us]
  | some g :: us => by simp [foreachgr.foreachUse, foreachUse_eq visit us]

theorem foreachgr_eq {m : Type → Type} [Monad m] [LawfulMonad m] (visit : Nat → m Unit) :
    ∀ src : List Stmt, foreachgr visit src = (grVisits src).forM visit
  | [] => rfl
  | st :: rest => by
    have ih := foreachgr_eq visit rest
    simp only [grVisits] at ih
    simp only [foreachgr, grVisits, List.flatMap_cons, foreachUse_eq]
    cases st.gr <;> simp [List.forM_append, ih]

theorem anyUse_eq (visit : Nat → Bool) :
    ∀ uses : List (Option Nat), anygr.anyUse visit uses = (uses.filterMap id).any visit
  | [] => rfl
  | none :: us => by simp [anygr.anyUse, anyUse_eq visit us]
  | some g :: us => by
    simp only [anygr.anyUse, List.filterMap_cons, id, List.any_cons, anyUse_eq visit us]
    cases visit g <;> simp

theorem anygr_eq (visit : Nat → Bool) :
    ∀ src : List Stmt, anygr visit src = (anyVisits src).any visit
  | [] => rfl
  | st :: rest => by
    have ih := anygr_eq visit rest
    have hcons : anyVisits (st :: rest) =
        (match st.gr with | some g => [g] | none => st.uses.filterMap id) ++ anyVisits rest := by
      simp [anyVisits]
    rw [hcons, List.any_append, ← ih]
    simp only [anygr]
    cases st.gr with
    | some g => cases visit g <;> simp
    | none =>
      simp only [anyUse_eq]
      cases (st.uses.filterMap id).any visit <;> simp

theorem anyVisits_eq : ∀ src : List Stmt, GRStmtsHaveNoUses src → anyVisits src = grVisits src
  | [] => fun _ => rfl
  | st :: rest => fun h => by
    have ih := anyVisits_eq rest (fun x hx => h x (by simp [hx]))
    simp only [anyVisits, grVisits, List.flatMap_cons] at ih ⊢
    rw [ih]
    cases hg : st.gr with
    | none => simp
    | some g =>
      have := h st (by simp) (by simp [hg])
      simp [this]

theorem gr_spec : GlobalrefScan := by
  refine ⟨fun visit src => foreachgr_eq visit src, anygr_eq, anyVisits_eq, ?_, ?_, ?_⟩
  · intro gr src h
    simp only [shouldInvalidateCodeForGlobalref, anygr_eq, anyVisits_eq src h, List.any_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro h; exact ⟨gr, h, rfl⟩
  · intro c b
    unfold scanEdgeList
    cases hce : c.edges with
    | none => simp
    | some es =>
      simp only [Option.some.injEq, exists_eq_left']
      rw [← Array.any_toList, List.any_eq_true]
      constructor
      · rintro ⟨e, he, hb⟩
        refine ⟨e, by simpa using he, ?_⟩
        cases e <;> simp_all
      · rintro ⟨e, he, hb⟩
        refine ⟨e, by simpa using he, ?_⟩
        cases e <;> simp_all
  · intro p leafKind
    simp only [exportAffectingPartitionFlags, isSomeGuard, bindingKind, partitionMaskKind,
      partitionKindGuard, partitionKindFailed, partitionKindUndefConst, partitionFlagExported,
      partitionFlagDeprecated, isSomeCyclicImported, partitionKindCyclicExplicit,
      partitionKindCyclicImported]
    rw [show (0x0f : Nat) = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- `invalidate_code_for_globalref!(gr::GlobalRef, ...)` is the `Binding` method on
`convert(Core.Binding, gr)`, the binding `gr.binding`, with an empty set of visited partitions. -/
def GlobalRefForwards : Prop :=
  ∀ (O : Oracle) (BO : BindingInvalidationOracle) (fuel : Nat) (gr : GlobalRefR) (ib nb : Partition)
    (nmw : Nat) (s : RS Workspace) (b : Nat), gr.binding = some b →
    (invalidateCodeForGlobalrefGR O BO fuel gr ib nb nmw).run s =
      (invalidateCodeForGlobalref O BO fuel b ib nb nmw none).run s

theorem gr_forwards : GlobalRefForwards := by
  intro O BO fuel gr ib nb nmw s b h
  have hc : convertBinding gr = .ok b := by simp [convertBinding, h]
  unfold invalidateCodeForGlobalrefGR
  simp only [liftE, StateT.run, bind, StateT.bind, StateT.lift, Except.bind, pure, Except.pure, hc]

/-- The start of `invalidate_code_for_globalref!` has nothing to resolve again: the new partition is
the old one, or is not an explicit import, or its source is not an implicit partition of the old
world. -/
def NoSourceToReresolve (b nmw fuel : Nat) (ib nb : Partition) (s : RS Workspace) : Prop :=
  nb.pid = ib.pid ∨ isSomeExplicitImported (bindingKind nb.kind) = false ∨
  ∃ sb src, (importSource (W := Workspace) nmw fuel b nb).run s = .ok ((sb, src), s) ∧
    (isSomeImplicit (bindingKind src.kind) && decide (src.minWorld ≤ nmw)) = false

/-- When a binding change leaves `binding_access_key` of the leaf partition and the export-affecting
flags unchanged, `invalidate_code_for_globalref!` invalidates nothing, changes nothing and visits no
other binding (precision: no needless invalidation). Two cases are excluded because Julia does more
there on purpose (JuliaLang/julia#65955): a new import whose source must be resolved again, and an
old leaf that was a cyclic import and is now another binding. -/
def InvalidateCodeForGlobalrefNoChange : Prop :=
  ∀ (O : Oracle) (BO : BindingInvalidationOracle) (fuel b nmw : Nat) (ib nb : Partition)
    (visited : Option (List Nat)) (s : RS Workspace) (ik nk : Nat),
    BO.leafKind b ib nmw = .ok ik → BO.leafKind b nb (nmw + 1) = .ok nk →
    BO.accessKeyChanged b ib nb nmw = .ok false →
    exportAffectingPartitionFlags ib ik = exportAffectingPartitionFlags nb nk →
    NoSourceToReresolve b nmw (fuel + 1) ib nb s →
    (isSomeCyclicImported (bindingKind ik) = true →
      ∃ l, BO.leafBinding b ib nmw = .ok l ∧ BO.leafBinding b nb (nmw + 1) = .ok l) →
    (invalidateCodeForGlobalref O BO (fuel + 1) b ib nb nmw visited).run s = .ok (visited, s)

theorem icg_noop : InvalidateCodeForGlobalrefNoChange := by
  intro O BO fuel b nmw ib nb visited s ik nk h1 h2 hk he hsrc hcyc
  have step : ∀ {α β : Type} (a : α) (f : α → RM Workspace β),
      (StateT.lift (Except.ok a) >>= f).run s = (f a).run s := fun _ _ => rfl
  have tail : ∀ {α β : Type} (x : RM Workspace α) (a : α) (f : α → RM Workspace β),
      x.run s = .ok (a, s) → (x >>= f).run s = (f a).run s := by
    intro α β x a f hx
    simp only [StateT.run] at hx
    simp only [StateT.run, bind, StateT.bind, Except.bind, hx]
  unfold invalidateCodeForGlobalref
  by_cases hg : (nb.pid != ib.pid && isSomeExplicitImported (bindingKind nb.kind)) = true
  · obtain ⟨sb, src, hrun, hno⟩ : ∃ sb src,
        (importSource (W := Workspace) nmw (fuel + 1) b nb).run s = .ok ((sb, src), s) ∧
        (isSomeImplicit (bindingKind src.kind) && decide (src.minWorld ≤ nmw)) = false := by
      rcases hsrc with h | h | h
      · simp [h] at hg
      · simp [h] at hg
      · exact h
    simp only [hg, if_true, bind_assoc]
    rw [tail _ _ _ hrun]
    simp only [hno, Bool.false_eq_true, if_false, liftE, h1, h2, hk, step, he, bne_self_eq_false]
    cases hc : isSomeCyclicImported (bindingKind ik) with
    | false => rfl
    | true =>
      obtain ⟨l, hl1, hl2⟩ := hcyc hc
      simp only [if_true, hl1, hl2, bind_assoc, step, bne_self_eq_false]
      rfl
  · rw [Bool.not_eq_true] at hg
    simp only [hg, Bool.false_eq_true, if_false, liftE, h1, h2, hk, step, he, bne_self_eq_false]
    cases hc : isSomeCyclicImported (bindingKind ik) with
    | false => rfl
    | true =>
      obtain ⟨l, hl1, hl2⟩ := hcyc hc
      simp only [if_true, hl1, hl2, bind_assoc, step, bne_self_eq_false]
      rfl

def NoChangeAndForwards : Prop := InvalidateCodeForGlobalrefNoChange ∧ GlobalRefForwards
theorem noChangeAndForwards : NoChangeAndForwards := ⟨icg_noop, gr_forwards⟩

/-- `scan_new_methods!` does nothing during incremental precompilation when only image backedges are needed; `scan_new_method!` does nothing for a method without a (compressed) source, nor for one without image `GlobalRef`s when only image backedges are needed. -/
def ScanSkips : Prop :=
  ∀ (O : Oracle) (internal : List InternalItem) (world method : Nat) (bo : Bool) (s : RS Workspace) (m : MethodR) (hm : s.heap.method method = .ok m),
    (s.heap.generatingOutputIncremental = true →
      (scanNewMethods (W := Workspace) O internal world true).run s = .ok ((), s)) ∧
    (m.source = none → (scanNewMethod (W := Workspace) O method world bo).run s = .ok ((), s)) ∧
    (m.hasImageGlobalref = false → (scanNewMethod (W := Workspace) O method world true).run s = .ok ((), s))

theorem scan_skip : ScanSkips := by
  intro O internal world method bo s m hm
  refine ⟨?_, ?_, ?_⟩
  · intro hg
    unfold scanNewMethods
    simp only [getHeap, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, Except.bind, Except.pure, hg, Bool.and_self, if_true]
  · intro hs
    unfold scanNewMethod
    simp only [getHeap, liftE, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, StateT.lift, Except.bind, Except.pure, hm, hs, Option.isNone_none, ite_true]
  · intro hi
    unfold scanNewMethod
    simp only [getHeap, liftE, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, StateT.lift, Except.bind, Except.pure, hm, hi, Bool.not_false,
      Bool.and_self, ite_true, ite_self]

/-! ## What the source scan does -/

theorem st_bind_ok {σ α β : Type} (x : StateT σ (Except String) α) (f : α → StateT σ (Except String) β)
    (s : σ) (b : β) (s' : σ) (h : (x >>= f).run s = .ok (b, s')) :
    ∃ a s2, x.run s = .ok (a, s2) ∧ (f a).run s2 = .ok (b, s') := by
  simp only [StateT.run, bind, StateT.bind, Except.bind] at h
  cases hx : x s with
  | error e => rw [hx] at h; cases h
  | ok p => rw [hx] at h; exact ⟨p.1, p.2, hx, h⟩

theorem find_map_set (x y : MethodR) (hy : y.uid = x.uid) :
    ∀ l : List MethodR, l.find? (·.uid == x.uid) = some x →
      (l.map fun d => if d.uid == y.uid then y else d).find? (·.uid == x.uid) = some y
  | [], h => by simp at h
  | a :: l, h => by
    by_cases ha : a.uid = x.uid
    · simp [ha, hy]
    · have hb : ¬ a.uid = y.uid := by rw [hy]; exact ha
      have ha' : (a.uid == x.uid) = false := by simpa using ha
      have hb' : (a.uid == y.uid) = false := by simpa using hb
      rw [List.find?_cons, ha'] at h
      rw [List.map_cons, hb', List.find?_cons]
      simp only [Bool.false_eq_true, if_false, ha']
      exact find_map_set x y hy l h

theorem st_bind_ok' {σ α β : Type} (x : StateT σ (Except String) α) (f : α → StateT σ (Except String) β)
    (s : σ) (b : β) (s' : σ) (h : StateT.bind x f s = .ok (b, s')) :
    ∃ a s2, x s = .ok (a, s2) ∧ f a s2 = .ok (b, s') := by
  simp only [StateT.bind, Except.bind] at h
  cases hx : x s with
  | error e => rw [hx] at h; cases h
  | ok p => rw [hx] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem setMethod_method (H : Heap) (u : Nat) (x : MethodR) (d : Nat) (h : H.method u = .ok x) :
    (H.setMethod { x with didScanSource := d }).method u = .ok { x with didScanSource := d } := by
  have hu : x.uid = u := method_uid H u x h
  subst hu
  unfold Heap.method at h ⊢
  unfold Heap.setMethod
  split at h
  · rename_i y hy
    cases h
    rw [← Array.find?_toList] at hy
    have := find_map_set x { x with didScanSource := d } rfl H.methods.toList hy
    rw [← Array.find?_toList, Array.toList_map, this]
    rfl
  · cases h

/-- After `scan_new_method!(method, world, image_backedges_only)` runs on a method that has a
(compressed) source and is not skipped (`image_backedges_only` false, or the method has image
`GlobalRef`s), its `did_scan_source` has bit `0x1`: the source was scanned
(`Compiler/src/bindinginvalidations.jl:323`), so `verify_method` does not scan it again. -/
def ScanMarksScanned : Prop :=
  ∀ (O : Oracle) (method world : Nat) (bo : Bool) (s s' : RS Workspace) (m : MethodR),
    (scanNewMethod (W := Workspace) O method world bo).run s = .ok ((), s') →
    s.heap.method method = .ok m → m.source.isSome = true → (bo = false ∨ m.hasImageGlobalref = true) →
    ∃ m', s'.heap.method method = .ok m' ∧ hasBit m'.didScanSource 1 = true

theorem scanSource_marks (O : Oracle) (method world : Nat) (bo : Bool) (s : RS Workspace) :
    Post (scanMethodSource (W := Workspace) O method world bo) s fun _ s' =>
      ∃ m', s'.heap.method method = .ok m' ∧ hasBit m'.didScanSource 1 = true := by
  unfold scanMethodSource
  refine post_bind (post_getHeap (post_bind (post_liftE fun m hm => ?_)))
  split
  · refine post_bind (post_any fun _ s2 => ?_)
    refine post_bind (post_getHeap (post_bind (post_liftE fun x hx => ?_)))
    intro a s' h
    cases h
    exact ⟨_, setMethod_method _ _ _ _ hx, by simp [hasBit]⟩
  · intro a s' h; cases h

theorem scan_marks : ScanMarksScanned := by
  intro O method world bo s s' m h hm hsrc hb
  have hskip : (bo && !m.hasImageGlobalref) = false := by
    rcases hb with hb | hb <;> simp [hb]
  have hn : m.source.isNone = false := by cases hs : m.source <;> simp [hs] at hsrc ⊢
  unfold scanNewMethod at h
  simp only [getHeap, liftE, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, StateT.lift, Except.bind, Except.pure, hm, hskip, hn, Bool.false_eq_true,
    ite_false] at h
  exact scanSource_marks O method world bo s () s' h

/-- `scan_new_methods!(internal_methods, world, image_backedges_only)`, unless it skips (only image
backedges are needed during incremental precompilation), runs `scan_new_method!` on exactly the
`Method` items of `internal_methods`, in order, and nothing else. -/
def ScanMethodsEach : Prop :=
  ∀ (O : Oracle) (internal : List InternalItem) (world : Nat) (bo : Bool) (s : RS Workspace),
    (bo && s.heap.generatingOutputIncremental) = false →
    (scanNewMethods (W := Workspace) O internal world bo).run s =
      ((internal.filterMap fun | .method m => some m | _ => none).forM
        (fun m => scanNewMethod (W := Workspace) O m world bo)).run s

theorem scanMethods_loop (O : Oracle) (world : Nat) (bo : Bool) :
    ∀ (internal : List InternalItem),
    scanNewMethods.scanEach (W := Workspace) O world bo internal =
      ((internal.filterMap fun | .method m => some m | _ => none).forM
        (fun m => scanNewMethod (W := Workspace) O m world bo))
  | [] => rfl
  | .method m :: rest => by
    simp only [scanNewMethods.scanEach, List.filterMap_cons, List.forM_cons]
    rw [scanMethods_loop O world bo rest]
    rfl
  | .ci c :: rest => by
    simp only [scanNewMethods.scanEach, List.filterMap_cons]
    exact scanMethods_loop O world bo rest
  | .other :: rest => by
    simp only [scanNewMethods.scanEach, List.filterMap_cons]
    exact scanMethods_loop O world bo rest

theorem scanMethods_each : ScanMethodsEach := by
  intro O internal world bo s hg
  unfold scanNewMethods
  simp only [getHeap, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure, hg, Bool.false_eq_true, if_false]
  rw [scanMethods_loop O world bo internal]

/-- Both halves for each function: what it skips, and what it does when it does not. -/
def ScanSkipsAndEffects : Prop := ScanSkips ∧ ScanMarksScanned ∧ ScanMethodsEach
theorem scanSkipsAndEffects : ScanSkipsAndEffects := ⟨scan_skip, scan_marks, scanMethods_each⟩

/-! ## The queue of put-off image scans -/

/-- What a step leaves alone: the queue of put-off scans. -/
def QueueKept (s : RS Workspace) : Unit → RS Workspace → Prop :=
  fun _ s' => s'.heap.pendingScans = s.heap.pendingScans

theorem visit_queue (visit : Nat → RM Workspace Unit) (hv : ∀ b s, Post (visit b) s (QueueKept s)) :
    ∀ (l : List Nat) (s : RS Workspace), Post (l.forM visit) s (QueueKept s)
  | [], s => post_pure rfl
  | b :: l, s => by
    show Post (visit b >>= fun _ => l.forM visit) s _
    exact post_bind (post_mono (hv b s) fun _ s1 h1 =>
      post_mono (visit_queue visit hv l s1) fun _ s2 h2 => h2.trans h1)

theorem scanSource_queue (O : Oracle) (method world : Nat) (bo : Bool) (s : RS Workspace) :
    Post (scanMethodSource (W := Workspace) O method world bo) s (QueueKept s) := by
  unfold scanMethodSource
  refine post_bind (post_getHeap (post_bind (post_liftE fun m hm => ?_)))
  split
  · rw [foreachgr_eq]
    refine post_bind (post_mono (visit_queue _ ?_ _ s) fun _ s1 h1 => ?_)
    · intro b s
      have hback : ∀ s1 : RS Workspace, s1.heap.pendingScans = s.heap.pendingScans →
          Post (maybeAddBindingBackedge b method) s1 (QueueKept s) := by
        intro s1 h1
        unfold maybeAddBindingBackedge
        refine post_bind (post_getHeap (post_bind (post_liftE fun br _ => post_bind (post_liftE fun m _ => ?_))))
        refine post_ite (fun _ => ?_) (fun _ => post_emit h1)
        intro a s' h; cases h; exact h1
      refine post_bind (post_mono (Q' := fun _ s1 => s1 = s) ?_ ?_)
      · intro a s' h
        exact ((JuliaLean.Proofs.Compiler.src.reinfer.binding_spec O b world s s' a).2.2 h).1
      · rintro a _ rfl
        refine post_ite (fun _ => post_ite (fun _ => ?_) (fun _ => ?_)) (fun _ => hback _ rfl)
        · intro a s' h; cases h
        · refine post_bind (post_getHeap (post_bind (post_liftE fun x _ => post_bind ?_)))
          intro a s' h; cases h; exact hback _ rfl
    · refine post_bind (post_getHeap (post_bind (post_liftE fun x hx => ?_)))
      intro a s' h; cases h; exact h1
  · intro a s' h; cases h

/-- `scan_pending_images!(b)` on a binding of an image module other than `Main` scans the queued
methods of the images that depend on `b`'s image, and leaves in the queue exactly the entries of the
other images, in their order: no put-off scan is lost. Without a queue, for a binding of `Main`, and
for a module of no image it changes nothing. -/
def PendingScansKept : Prop :=
  ∀ (O : Oracle) (b : Nat) (s : RS Workspace) (br : BindingR) (dep : Nat → Bool),
    s.heap.bindingR b = .ok br → (∀ image, imageDependsOn O image br.moduleBlob = .ok (dep image)) →
    ((br.moduleIsMain = true ∨ br.moduleBlob = typemaxUInt ∨ s.heap.pendingScans = []) →
      (scanPendingImages (W := Workspace) O b).run s = .ok ((), s)) ∧
    (∀ s', (scanPendingImages (W := Workspace) O b).run s = .ok ((), s') →
      br.moduleIsMain = false → br.moduleBlob ≠ typemaxUInt →
      s'.heap.pendingScans = s.heap.pendingScans.filter fun p => !dep p.image)

theorem push_queue (p : PendingImageScan) (s : RS Workspace) :
    Post (pushPendingImageScan (W := Workspace) p) s fun _ s' =>
      s'.heap.pendingScans = p :: s.heap.pendingScans := by
  intro a s' h; cases h; rfl

theorem pendingScansKept_proven : PendingScansKept := by
  intro O b s br dep hbr hdep
  constructor
  · intro h
    unfold scanPendingImages
    simp only [getHeap, liftE, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, StateT.lift, Except.bind, Except.pure, hbr]
    cases hq : s.heap.pendingScans with
    | nil => rfl
    | cons p ps =>
      rcases h with h | h | h
      · simp [h]
      · cases br.moduleIsMain <;> simp [h]
      · rw [hq] at h; cases h
  · intro s' h hmain hblob
    refine (?_ : Post (scanPendingImages (W := Workspace) O b) s fun _ s' =>
      s'.heap.pendingScans = s.heap.pendingScans.filter fun p => !dep p.image) () s' h
    clear h s'
    unfold scanPendingImages
    refine post_bind (post_getHeap ?_)
    refine post_ite (fun he => post_pure ?_) (fun _ => post_bind (post_liftE fun br' hbr' => ?_))
    · rw [List.isEmpty_iff.1 he]; rfl
    rw [hbr] at hbr'; cases hbr'
    refine post_ite (fun h => absurd h (by simp [hmain])) (fun _ => ?_)
    refine post_ite (fun h => absurd h (by simpa using hblob)) (fun _ => ?_)
    refine post_bind (fun _ s1 h1 => ?_)
    have hq1 : s1.heap.pendingScans = [] := by cases h1; rfl
    refine post_bind (post_mono (post_forIn _ s.heap.pendingScans
      (fun pre b s2 => s2.heap.pendingScans = [] ∧ b = (pre.filter fun p => !dep p.image).reverse)
      (fun b s2 => s2.heap.pendingScans = [] ∧
        b = (s.heap.pendingScans.filter fun p => !dep p.image).reverse)
      ?_ (fun _ _ h => h) s.heap.pendingScans [] [] s1 rfl ⟨hq1, rfl⟩) ?_)
    · intro pre p b s2 _ hI
      refine post_bind (post_liftE fun d hd => ?_)
      rw [hdep] at hd
      refine post_ite (fun ht => ?_) (fun hf => post_pure ⟨hI.1, ?_⟩)
      · refine post_bind (post_mono (post_forIn _ p.methods (fun _ _ s3 => s3.heap.pendingScans = [])
          (fun _ s3 => s3.heap.pendingScans = []) ?_ (fun _ _ h => h) p.methods [] _ s2 rfl hI.1) ?_)
        · intro _ m _ s3 _ h3
          exact post_bind (post_mono (scanSource_queue O m p.world true s3) fun _ s4 h4 =>
            post_pure (h4.trans h3))
        · intro _ s3 h3
          refine post_pure ⟨h3, ?_⟩
          cases hd
          simp [hI.2, List.filter_append, ht]
      · cases hd
        simp [hI.2, List.filter_append, hf]
    · rintro b s2 ⟨h2, rfl⟩
      refine post_bind (post_mono (post_forIn _ _ (fun pre _ s3 => s3.heap.pendingScans = pre.reverse)
        (fun _ s3 => s3.heap.pendingScans = s.heap.pendingScans.filter fun p => !dep p.image)
        ?_ ?_ _ [] _ s2 rfl h2) ?_)
      · intro pre p _ s3 _ h3
        refine post_bind (post_mono (push_queue p s3) fun _ s4 h4 => post_pure ?_)
        simp only [h4, h3, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append]
      · intro _ s3 h3; simpa using h3
      · intro _ s3 h3; exact post_pure h3

/-! ## The load-time scan can throw -/

/-- `defers_image_scan(method, world)`, which `insert_backedges` runs while no image binding was
replaced, does not throw: every binding the method's source reads can be looked up, and each one
outside `Main` is unchanged since the require world (`image_deps_unreplaced`). -/
def DeferredScanDoesNotThrow : Prop :=
  ∀ (O : Oracle) (method world : Nat) (s : RS Workspace) (m : MethodR) (src : List Stmt),
    s.heap.method method = .ok m → m.source = some src → s.heap.requireWorld ≤ world →
    (∀ b ∈ grVisits src, ∃ br wr, s.heap.bindingR b = .ok br ∧
      O.bindingAccessRange b world = .ok wr ∧
      (br.moduleIsMain = false → wr.minWorld ≤ s.heap.requireWorld)) →
    ∃ r, (defersImageScan (W := Workspace) O method world).run s = .ok r

namespace MainGlobalRef

/-- A package method whose source reads `Main.X` (binding 7). -/
def method : MethodR :=
  { m := { uid := 1, sig := .long 1, primaryWorld := 6, dispatchStatus := 1, interferences := [] },
    interferencesLen := 0, didScanSource := 0, blob := 2, hasMethodTable := true,
    source := some [⟨some 7, []⟩], hasImageGlobalref := true, hasMainRoot := true }

/-- `const X = 5` was run in `Main` in world 5, after the require world 1. The package is loaded
in world 6. -/
def heap : Heap where
  worldCounter := 6
  requireWorld := 1
  methods := #[method]
  mis := #[]
  cis := #[]
  bindings := #[{ id := 7, partitions := [⟨2, 5, typemaxUInt, partitionKindConst, none⟩,
    ⟨1, 0, 4, partitionKindGuard, none⟩], moduleIsMain := true, moduleBlob := typemaxUInt }]

def oracle : Oracle where
  sub _ _ := .ok false
  isect _ t := .ok t
  egal _ _ := .ok false
  matchingMethods _ _ _ := .ok (some [], 1, typemaxUInt, 0)
  findsup _ _ := .ok (none, 1, 0)
  sigContributorsWorld _ _ := .ok 0
  linkageBlobDepWorld _ _ := .ok 0
  bindingAccessRange _ _ := .ok ⟨5, typemaxUInt⟩

theorem throws : (match (defersImageScan (W := Workspace) oracle 1 6).run ⟨heap, #[], {}⟩ with
    | .ok _ => false
    | .error e => e == "julia:AssertionError: !image_backedges_only") = true := by decide +kernel

end MainGlobalRef

/-- Counterexample: a method that names `Main` is scanned at once, with `image_backedges_only`. When
the binding of `Main` it reads was defined in this session, the assertion of `_scan_method_source!`
fails (`Compiler/src/bindinginvalidations.jl:318`), and the package does not load
(`repro/compiler-bi-main-globalref-load-assert.jl`). -/
theorem deferredScanDoesNotThrow_refuted : ¬ DeferredScanDoesNotThrow := by
  intro h
  obtain ⟨r, hr⟩ := h MainGlobalRef.oracle 1 6 ⟨MainGlobalRef.heap, #[], {}⟩ MainGlobalRef.method
    [⟨some 7, []⟩] rfl rfl (by decide) (by
      intro b hb
      simp [grVisits] at hb
      subst hb
      exact ⟨_, _, rfl, rfl, by decide⟩)
  have ht := MainGlobalRef.throws
  rw [hr] at ht
  cases ht

def entries : List Entry := [
  { id := "compiler-bi-globalref-scan", juliaFile := "Compiler/src/bindinginvalidations.jl",
    juliaFns := ["foreachgr(visit, src::CodeInfo)", "anygr(visit, src::CodeInfo)", "should_invalidate_code_for_globalref(gr::GlobalRef, src::CodeInfo)", "isgr(g::GlobalRef)", "scan_edge_list(ci::Core.CodeInstance, binding::Core.Binding)", "export_affecting_partition_flags(bpart::Core.BindingPartition, leaf::LeafAccess)"],
    statement := "foreachgr(visit, src) calls visit on each statement that is a GlobalRef and on each GlobalRef its userefs yield, in order; anygr(visit, src) answers whether visit holds for one of the GlobalRefs it asks about (skipping the userefs of GlobalRef statements), which are exactly the ones foreachgr visits since userefs yields nothing for a GlobalRef; should_invalidate_code_for_globalref(gr, src) then holds exactly when src reads gr; scan_edge_list(ci, b) holds exactly when ci has an edge list containing the binding b; export_affecting_partition_flags(bpart, leaf) reads (the kind of leaf is FAILED, it is some guard kind, bpart has EXPORTED, bpart has DEPRECATED).",
    source := "Compiler/src/bindinginvalidations.jl:10-55, 86-92 (what the helpers compute) and Compiler/src/ssair/ir.jl:738-755 (userefs of a GlobalRef)",
    status := .proven, prop := ``GlobalrefScan, thm := some ``gr_spec,
    notes := "The model takes each statement of the CodeInfo with what the scans read: its own binding when it is a GlobalRef, and the values its userefs yield. The difftest builds them with the pinned userefs and tallies any GlobalRef statement with uses (stmt:globalref-with-uses, expected 0)." },
  { id := "compiler-bi-no-change-no-invalidation", juliaFile := "Compiler/src/bindinginvalidations.jl",
    juliaFns := ["invalidate_code_for_globalref!(gr::GlobalRef, invalidated_bpart::Core.BindingPartition, new_bpart::Core.BindingPartition, new_max_world::UInt)"],
    statement := "When a binding change leaves binding_access_key of the leaf partition and the export-affecting flags unchanged, invalidate_code_for_globalref! invalidates nothing, changes nothing and visits no other binding, unless the new partition is an import whose source must be resolved again or the old leaf was a cyclic import and is now another binding (Julia does more in these two cases on purpose, JuliaLang/julia#65955); the GlobalRef method is the Binding method on convert(Core.Binding, gr), which is gr.binding.",
    source := "comment Compiler/src/bindinginvalidations.jl:101-103 (if this information does not change, we do not need to invalidate any code), :182-183 and base/runtime_internals.jl:293",
    status := .proven, prop := ``NoChangeAndForwards, thm := some ``noChangeAndForwards,
    notes := "The runtime queries (walk_binding_partition with binding_access_key, the backedge lists, jl_maybe_reresolve_implicit) are an oracle and are not difftested. What the Binding method does when the key changes has no proven statement (its row is todo)." },
  { id := "compiler-bi-scan-skips", juliaFile := "Compiler/src/bindinginvalidations.jl",
    juliaFns := ["scan_new_method!(method::Method, world::UInt, image_backedges_only::Bool)", "scan_new_methods!(internal_methods::Vector{Any}, world::UInt, image_backedges_only::Bool)"],
    statement := "scan_new_methods! does nothing during incremental precompilation when only image backedges are needed, and otherwise runs scan_new_method! on exactly the Method items of internal_methods, in order; scan_new_method! does nothing for a method without a compressed source, nor for one without image GlobalRefs when only image backedges are needed, and otherwise ends with bit 0x1 of did_scan_source set.",
    source := "Compiler/src/bindinginvalidations.jl:185-197, 311-336 (the early returns, their comment, and the final did_scan_source |= 0x1)",
    status := .proven, prop := ``ScanSkipsAndEffects, thm := some ``scanSkipsAndEffects,
    notes := "Open, no entry: that bit 0x4 is set exactly when a visited binding changed since the require world (needs a loop invariant over the visits; the heap changes the body makes leave partitions and the require world alone)." },
  { id := "compiler-bi-pending-scans-kept", juliaFile := "Compiler/src/bindinginvalidations.jl",
    juliaFns := ["scan_pending_images!(b::Core.Binding)", "push_pending_image_scan!(pending::PendingImageScan)", "image_depends_on(image::UInt, blob::UInt)"],
    statement := "scan_pending_images!(b), for a binding of an image module other than Main, leaves in the queue exactly the entries whose image does not depend on b's image, in their order, so no put-off scan is lost; with an empty queue, for a binding of Main and for a module of no image it changes nothing.",
    source := "comment Compiler/src/bindinginvalidations.jl:279-282",
    status := .proven, prop := ``PendingScansKept, thm := some ``pendingScansKept_proven,
    notes := "One thread: the atomic swap and the retry loop of the push are single steps. That the drained entries are scanned is checked by the difftest (r.scanPending), not stated." },
  { id := "compiler-bi-main-globalref-load-assert", juliaFile := "Compiler/src/bindinginvalidations.jl",
    juliaFns := ["defers_image_scan(method::Method, world::UInt)", "names_main(method::Method)", "_scan_method_source!(method::Method, world::UInt, image_backedges_only::Bool)"],
    statement := "defers_image_scan(method, world), run while no image binding was replaced, does not throw: when every binding the source reads can be looked up and each one outside Main is unchanged since the require world, it returns.",
    source := "comments Compiler/src/bindinginvalidations.jl:216-217, 221 (scan methods that reference Main at load time)",
    status := .refuted, prop := ``DeferredScanDoesNotThrow, thm := some ``deferredScanDoesNotThrow_refuted,
    issue := "none found (queries listed in bugs/compiler-bi-main-globalref-load-assert.yaml)",
    notes := "A package method with a GlobalRef to Main.X (from a macro or @eval) makes `using` throw AssertionError: !image_backedges_only when the session defined Main.X before the load. Reproduced on the pinned Julia, 1.12, 1.13, 1.14 and nightly." }
]

end JuliaLean.Proofs.Compiler.src.bindinginvalidations
