import JuliaLean.Proofs.Compiler.src.stmtinfo.Items
import JuliaLean.Proofs.Compiler.src.reinfer.Monad

/-!
The edge walk of `verify_method` (`Compiler/src/reinfer.jl`) on the edge list of a list of items:
when the walk accepts the list, it has checked every item with the arguments the item stands for.
No registry entries.
-/

namespace JuliaLean.Proofs.Compiler.src.stmtinfo

open JuliaLean.Compiler.CICache JuliaLean.Compiler.Reinfer JuliaLean.Compiler.StmtInfo
open JuliaLean.Proofs.Compiler.src.reinfer.Monad

/-- The states that the steps of the walk lead to from `s0`. -/
inductive Reach (O : Oracle) (s0 : RS Workspace) : RS Workspace → Prop
  | refl : Reach O s0 s0
  | call {s s' sig es i n w fc pa im r} : Reach O s0 s →
      (verifyCall O sig es i n w fc pa im).run s = .ok (r, s') → Reach O s0 s'
  | invoke {s s' t m w im r} : Reach O s0 s →
      (verifyInvokesig O t m w im).run s = .ok (r, s') → Reach O s0 s'
  | binding {s s' b w r} : Reach O s0 s →
      (bindingAccessRangeAt O b w).run s = .ok (r, s') → Reach O s0 s'
  | scan {s s' m w b r} : Reach O s0 s →
      (scanNewMethod O m w b).run s = .ok (r, s') → Reach O s0 s'
  | emit {s} (e : Event) : Reach O s0 s → Reach O s0 { s with events := s.events.push e }
  | ws {s} (f : Workspace → Workspace) : Reach O s0 s → Reach O s0 { s with ws := f s.ws }

/-- The arguments of `initAndProcessCallees` that the checks use: the edge list, the world of the
code instance, the validation world and the image. -/
structure WalkArgs where
  callees : Array Edge
  world : Nat
  validationWorld : Nat
  image : Nat

/-- The method instance of a code instance or of a method instance. -/
def heapMi (H : Heap) : Edge → Option Nat
  | .ci c => match H.ciR c with | .ok c => some c.mi | .error _ => none
  | .mi m => some m
  | _ => none

/-- The method of an edge. -/
def heapMethod (H : Heap) : Edge → Option Nat
  | .method m => some m
  | e => (heapMi H e).bind fun m => match H.miR m with | .ok m => some m.def_ | .error _ => none

/-- `ts` is in the edge list from place `j` on. -/
def TargetsAt (es : Array Edge) (j : Nat) (ts : List Edge) : Prop :=
  1 ≤ j ∧ (es.toList.drop (j - 1)).take ts.length = ts

/-- The walk has checked the item, and the check allows the worlds from `lo` to `hi`. -/
def Checked (O : Oracle) (s0 : RS Workspace) (A : WalkArgs) (lo hi : Nat) : Item → Prop
  | .call pa t => match t with
    | .binding b =>
      (∃ s br p ps, Reach O s0 s ∧ s.heap.bindingR b = .ok br ∧ br.partitions = p :: ps ∧
        p.minWorld ≤ s.heap.requireWorld ∧ p.maxWorld = typemaxUInt ∧ isLeafPartition p = true) ∨
      ∃ s s' wr, Reach O s0 s ∧ (bindingAccessRangeAt O b A.validationWorld).run s = .ok (wr, s') ∧
        wr.minWorld ≤ s'.heap.requireWorld ∧ wr.minWorld ≤ lo ∧ hi ≤ wr.maxWorld
    | t => ∃ s s' j m mi r, Reach O s0 s ∧ TargetsAt A.callees j [t] ∧ heapMi s.heap t = some m ∧
        s.heap.miR m = .ok mi ∧
        (verifyCall O mi.specTypes A.callees j 1 A.world true pa A.image).run s = .ok (r, s') ∧
        r.1 ≤ lo ∧ hi ≤ r.2
  | .group pa k a ts => ∃ s s' j r, Reach O s0 s ∧ TargetsAt A.callees j ts ∧
      (verifyCall O a A.callees j ts.length A.world (decide (k > 0)) pa A.image).run s = .ok (r, s') ∧
      r.1 ≤ lo ∧ hi ≤ r.2
  | .sig t x => x = .methodTable ∨ ∃ s s' m mr r, Reach O s0 s ∧ heapMethod s.heap x = some m ∧
      s.heap.method m = .ok mr ∧ (verifyInvokesig O (.ty t) mr A.world A.image).run s = .ok (r, s') ∧
      r.1 ≤ lo ∧ hi ≤ r.2

theorem Checked.mono {O s0 A lo hi lo' hi' i} (h : Checked O s0 A lo hi i) (h1 : lo ≤ lo')
    (h2 : hi' ≤ hi) : Checked O s0 A lo' hi' i := by
  cases i with
  | group pa k a ts =>
    obtain ⟨s, s', j, r, a1, a2, a3, a4, a5⟩ := h
    exact ⟨s, s', j, r, a1, a2, a3, by omega, by omega⟩
  | sig t x =>
    rcases h with h | ⟨s, s', m, mr, r, a1, a2, a3, a4, a5, a6⟩
    · exact .inl h
    · exact .inr ⟨s, s', m, mr, r, a1, a2, a3, a4, by omega, by omega⟩
  | call pa t =>
    cases t with
    | binding b =>
      rcases h with h | ⟨s, s', wr, a1, a2, a3, a4, a5⟩
      · exact .inl h
      · exact .inr ⟨s, s', wr, a1, a2, a3, by omega, by omega⟩
    | _ =>
      obtain ⟨s, s', j, m, mi, r, a1, a2, a3, a4, a5, a6, a7⟩ := h
      exact ⟨s, s', j, m, mi, r, a1, a2, a3, a4, a5, by omega, by omega⟩

/-- The items the walk can read. A method or a proof on its own is none of them. -/
def WalkOk (i : Item) : Prop :=
  i.Ok ∧ ∀ pa t, i = .call pa t → (∃ c, t = .ci c) ∨ (∃ m, t = .mi m) ∨ ∃ b, t = .binding b

theorem post_getWS {s : RS Workspace} {Q : Workspace → RS Workspace → Prop} (h : Q s.ws s) :
    Post getWS s Q := by
  intro a s' h'; cases h'; exact h
theorem post_modifyWS {f : Workspace → Workspace} {s : RS Workspace} {Q : Unit → RS Workspace → Prop}
    (h : Q () { s with ws := f s.ws }) : Post (modifyWS f) s Q := by
  intro a s' h'; cases h'; exact h
theorem post_jlThrow {α : Type} {s : RS Workspace} {Q : α → RS Workspace → Prop} (e m : String) :
    Post (jlThrow e m : VM α) s Q := by
  intro a s' h'; cases h'
theorem post_throw {α : Type} {s : RS Workspace} {Q : α → RS Workspace → Prop} (e : String) :
    Post (throw e : VM α) s Q := by
  intro a s' h'; cases h'
theorem post_wsGet {α : Type} [Inhabited α] {a : Array α} {k : Nat} {what : String} {s : RS Workspace}
    {Q : α → RS Workspace → Prop} (h : ∀ x, 1 ≤ k → a[k - 1]? = some x → Q x s) : Post (wsGet a k what) s Q := by
  unfold wsGet
  split
  · rename_i hk
    exact post_pure (h _ hk.1 (by rw [Array.getElem?_eq_getElem]))
  · exact post_throw _
theorem post_svecRef {es : Array Edge} {k : Nat} {s : RS Workspace} {Q : Edge → RS Workspace → Prop}
    (h : ∀ x, 1 ≤ k → es.toList[k - 1]? = some x → Q x s) : Post (svecRef es k) s Q := by
  unfold svecRef
  split
  · rename_i hk
    exact post_pure (h _ hk.1 (by simp))
  · exact post_jlThrow _ _
theorem post_needs {ci : Nat} {s : RS Workspace} {Q : Bool → RS Workspace → Prop} (h : ∀ b, Q b s) :
    Post (needsInstrumentation ci) s Q := by
  unfold needsInstrumentation
  refine post_bind (post_getHeap (post_bind (post_liftE fun c _ => ?_)))
  refine post_ite (fun _ => post_pure (h _)) (fun _ => post_ite (fun _ => post_bind (post_throw _)) fun _ => post_pure (h _))

theorem setAt_get {α : Type} {a : Array α} {k : Nat} {x y : α} (h : (setAt a k x)[k - 1]? = some y) :
    y = x := by
  unfold setAt at h
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at h
  simp only [ite_true] at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-- What the walk knows between two items: it has read the items `done`, and unless it has already
found a mismatch it has checked them. -/
def WalkInv (O : Oracle) (s0 : RS Workspace) (A : WalkArgs) (its : List Item)
    (b : Nat × Nat × Nat) (s : RS Workspace) : Prop :=
  Reach O s0 s ∧ ∃ done rest, its = done ++ rest ∧ b.2.2 = 1 + (encodeL done).length ∧
    (b.2.1 ≠ 0 → ∀ i ∈ done, Checked O s0 A b.1 b.2.1 i)

/-- The end of one pass: the range of the item is folded into the result. -/
theorem tail_inv {O s0 A its done i rest} (hits : its = done ++ i :: rest) (mn mx j' v1 v2 : Nat)
    (s : RS Workspace) (hR : Reach O s0 s) (hj : j' = 1 + (encodeL done).length + i.encode.length)
    (hdone : mx ≠ 0 → ∀ i ∈ done, Checked O s0 A mn mx i) (hi : v2 ≠ 0 → Checked O s0 A v1 v2 i) :
    ∀ a b, mn ≤ a → v1 ≤ a → b ≤ mx → b ≤ v2 → WalkInv O s0 A its (a, b, j') s := by
  intro a b h1 h2 h3 h4
  refine ⟨hR, done ++ [i], rest, by simp [hits], by simp [hj]; omega, fun hb x hx => ?_⟩
  simp only at hb
  rcases List.mem_append.1 hx with hx | hx
  · exact (hdone (by omega) x hx).mono h1 h3
  · cases List.mem_singleton.1 hx
    exact (hi (by omega)).mono h2 h4

/-- The six ways to fold a range into the result. -/
macro "walk_tail " t:term : tactic => `(tactic| (
  repeat' split
  all_goals
    refine post_pure ($t _ _ (by omega) (by omega) (by omega) (by omega))))

theorem encode_pos (i : Item) : 1 ≤ i.encode.length := by
  cases i <;> simp [Item.encode] <;> omega

set_option hygiene false in
/-- The step for a binding whose first partition does not settle it. -/
macro "walk_access" : tactic => `(tactic| (
  refine range fun wr s' hwr => post_bind (post_getHeap ?_)
  refine post_ite (fun _ => post_bind (post_emit ?_)) fun hle => ?_
  · dsimp only
    walk_tail (tail_inv hits _ _ _ 1 0 _ (.emit _ (.binding hR2 hwr)) (by simp [Item.encode, mark]; omega) hdone fun h => absurd rfl h)
  · dsimp only
    walk_tail (tail_inv hits _ _ _ _ _ _ (.binding hR2 hwr) (by simp [Item.encode, mark]; omega) hdone fun _ => access wr s' hwr (by omega))))

set_option hygiene false in
/-- The binding step of the walk, from the partitions on. -/
macro "walk_binding" : tactic => `(tactic| (
  have range : ∀ {f : WorldRange → VM (ForInStep (Nat × Nat × Nat))} {Q},
      (∀ wr s', (bindingAccessRangeAt O b vw).run s2 = .ok (wr, s') → Post (f wr) s' Q) →
      Post (bindingAccessRangeAt O b vw >>= f) s2 Q := fun h => post_bind fun wr s' hr => h wr s' hr
  cases hps : br.partitions with
  | nil => walk_access
  | cons p ps =>
    refine post_bind (post_getHeap (post_ite (fun hl => post_bind (post_emit (post_pure ?_))) fun _ => ?_))
    · refine leafInv br p ps hbr hps hl _ _ ?_
      simp [Item.encode, mark]
    · walk_access))

/-- When the walk accepts the edge list of `its` for some world range, it has checked every item of
`its`, each with a range that contains the result. -/
theorem walk_spec (O : Oracle) (vw d : Nat) (its : List Item) (s : RS Workspace) (initial : InitialState)
    (hi : s.ws.initialStates[d - 1]? = some initial) (he : initial.callees.toList = encodeL its)
    (hok : ∀ i ∈ its, WalkOk i) (hvw : vw ≠ s.heap.requireWorld) :
    Post (initAndProcessCallees O vw d) s fun _ s' => ∀ w r,
      s'.ws.workStates[d - 1]? = some w → w.stage = .recursivePhase →
      s'.ws.resultStates[d - 1]? = some r → r.resultMaxworld ≠ 0 →
      ∃ c, s.heap.ciR initial.codeinst = .ok c ∧
        ∀ i ∈ its, Checked O s ⟨initial.callees, c.minWorld, vw, initial.image⟩ r.resultMinworld r.resultMaxworld i := by
  unfold initAndProcessCallees
  refine post_bind (post_getWS (post_bind (post_wsGet fun x hd hx => ?_)))
  rw [hi] at hx; cases hx
  refine post_bind (post_wsGet fun work _ _ => post_bind (post_getHeap (post_bind (post_liftE fun c hc => ?_))))
  extract_lets world setResult toParent
  have early : ∀ (res : ResultState) (s1 : RS Workspace),
      Post (setResult res toParent >>= fun _ => pure ()) s1 fun _ s' => ∀ w r,
      s'.ws.workStates[d - 1]? = some w → w.stage = .recursivePhase →
      s'.ws.resultStates[d - 1]? = some r → r.resultMaxworld ≠ 0 →
      ∃ c, s.heap.ciR initial.codeinst = .ok c ∧ ∀ i ∈ its, Checked O s
        ⟨initial.callees, c.minWorld, vw, initial.image⟩ r.resultMinworld r.resultMaxworld i := by
    intro res s1
    refine post_bind (post_modifyWS (post_pure fun w r hw hst => ?_))
    rw [setAt_get hw] at hst
    cases hst
  refine post_ite (fun _ => post_bind (post_emit (early _ _))) (fun _ => ?_)
  refine post_bind (post_needs fun b => post_ite (fun _ => early _ _) fun _ => ?_)
  split
  · exact post_bind (post_emit (early _ _))
  refine post_bind (post_modifyWS (post_bind (post_getWS ?_)))
  extract_lets depth jp0 jp3 jp1
  refine post_bind (post_modifyWS (post_bind (post_liftE fun defR _ => ?_)))
  generalize hA : (⟨initial.callees, c.minWorld, vw, initial.image⟩ : WalkArgs) = A
  have fin : ∀ (mn mx : Nat) (s1 : RS Workspace),
      (mx ≠ 0 → ∀ i ∈ its, Checked O s A mn mx i) →
      Post (setResult ⟨depth, mn, mx⟩ ⟨depth, work.cause, 1, .recursivePhase⟩) s1 fun _ s' => ∀ w r,
        s'.ws.workStates[d - 1]? = some w → w.stage = .recursivePhase →
        s'.ws.resultStates[d - 1]? = some r → r.resultMaxworld ≠ 0 →
        ∃ c, s.heap.ciR initial.codeinst = .ok c ∧ ∀ i ∈ its, Checked O s
          ⟨initial.callees, c.minWorld, vw, initial.image⟩ r.resultMinworld r.resultMaxworld i := by
    intro mn mx s1 h
    refine post_modifyWS fun w r _ _ hr hmx => ⟨c, hc, ?_⟩
    have := setAt_get hr; subst this
    rw [hA]; exact h hmx
  have hsize : initial.callees.size = (encodeL its).length := by rw [← he]; simp
  have hjp3 : ∀ mx s1, Reach O s s1 → (mx = vw ∨ mx = 0) → Post (jp3 () mx) s1 fun _ s' => ∀ w r,
      s'.ws.workStates[d - 1]? = some w → w.stage = .recursivePhase →
      s'.ws.resultStates[d - 1]? = some r → r.resultMaxworld ≠ 0 →
      ∃ c, s.heap.ciR initial.codeinst = .ok c ∧ ∀ i ∈ its, Checked O s
        ⟨initial.callees, c.minWorld, vw, initial.image⟩ r.resultMinworld r.resultMaxworld i := by
    intro mx s1 hR hmx
    refine post_ite (fun _ => ?_) (fun hn => fin _ _ _ fun h0 => ?_)
    · refine post_bind (post_mono (Q' := WalkInv O s A its) ?_ ?_)
      · simp only [Std.Legacy.Range.forIn_eq_forIn_range']
        refine post_forIn _ _ (fun _ b s' => WalkInv O s A its b s') _ ?_ (fun _ _ h => h) _ [] _ _ rfl
          ⟨hR, [], its, rfl, rfl, by simp⟩
        rintro pre x ⟨mn, mx, j⟩ s2 - hI
        refine post_ite (fun _ => post_pure hI) (fun hlt => ?_)
        obtain ⟨hR2, done, rest, hits, hj, hdone⟩ := hI
        simp only at hj hdone
        have hlt : j ≤ initial.callees.size := by simpa using hlt
        cases rest with
        | nil => rw [hsize, hits] at hlt; simp at hlt; omega
        | cons i rest =>
        have L : initial.callees.toList = encodeL done ++ (i.encode ++ encodeL rest) := by simp [he, hits]
        have hio := hok i (by simp [hits])
        have at_ : ∀ k n e, k = j + n → i.encode[n]? = some e → initial.callees.toList[k - 1]? = some e := by
          intro k n e hk hn
          have hn' : n < i.encode.length := (List.getElem?_eq_some_iff.1 hn).1
          rw [L, List.getElem?_append_right (by omega),
            show k - 1 - (encodeL done).length = n by omega, List.getElem?_append_left hn', hn]
        have rd : ∀ {β : Type} k e {s3 : RS Workspace} {f : Edge → VM β} {Q},
            initial.callees.toList[k - 1]? = some e →
            Post (f e) s3 Q → Post (svecRef initial.callees k >>= f) s3 Q := by
          intro β k e s3 f Q hk h
          refine post_bind (post_svecRef fun x _ hx => ?_)
          rw [hk] at hx; cases hx; exact h
        have tg : ∀ k pre ts, k = j + pre.length → i.encode = pre ++ ts → TargetsAt initial.callees k ts := by
          intro k pre ts hk hp
          refine ⟨by omega, ?_⟩
          rw [L, hp, show k - 1 = (encodeL done).length + pre.length by omega, ← List.drop_drop]
          simp
        subst hA
        cases i with
        | call pa t =>
          have call : ∀ (e : Edge) m, (∃ c, t = .ci c ∧ ∃ r, s2.heap.ciR c = .ok r ∧ r.mi = m) ∨ t = .mi m →
              ∀ mi, s2.heap.miR m = .ok mi → ∀ j', j' = j + (mark pa).length →
              Post (verifyCall O mi.specTypes initial.callees j' 1 c.minWorld true pa initial.image) s2
                fun r s' => Reach O s s' ∧ Checked O s ⟨initial.callees, c.minWorld, vw, initial.image⟩
                  r.1 r.2 (.call pa t) := by
            intro _ m hm mi hmi j' hj' r s' hr
            refine ⟨.call hR2 hr, ?_⟩
            have ht := tg j' (mark pa) [t] hj' rfl
            rcases hm with ⟨c', rfl, r', h1, rfl⟩ | rfl
            · exact ⟨s2, s', j', _, mi, r, hR2, ht, by simp [heapMi, h1], hmi, hr, Nat.le_refl _, Nat.le_refl _⟩
            · exact ⟨s2, s', j', _, mi, r, hR2, ht, rfl, hmi, hr, Nat.le_refl _, Nat.le_refl _⟩
          rcases hio.2 pa t rfl with ⟨c', rfl⟩ | ⟨m, rfl⟩ | ⟨b, rfl⟩
          · cases pa
            · refine rd _ _ (at_ _ 0 _ rfl rfl) (post_ite (fun h => by cases h) fun _ => ?_)
              refine post_bind (post_getHeap (post_bind (post_liftE fun r' hr' => ?_)))
              refine post_bind (post_getHeap (post_bind (post_liftE fun mi hmi => ?_)))
              refine post_bind (post_mono (call default _ (.inl ⟨_, rfl, _, hr', rfl⟩) mi hmi _ rfl) ?_)
              rintro r s' ⟨h1, h2⟩
              dsimp only
              walk_tail (tail_inv hits _ _ _ _ _ _ h1 (by simp [Item.encode, mark]; omega) hdone fun _ => h2)
            · refine rd _ _ (at_ _ 0 _ rfl rfl) (post_ite (fun _ => ?_) fun h => absurd rfl h)
              refine rd _ _ (at_ _ 1 _ rfl rfl) ?_
              refine post_bind (post_getHeap (post_bind (post_liftE fun r' hr' => ?_)))
              refine post_bind (post_getHeap (post_bind (post_liftE fun mi hmi => ?_)))
              refine post_bind (post_mono (call default _ (.inl ⟨_, rfl, _, hr', rfl⟩) mi hmi _ rfl) ?_)
              rintro r s' ⟨h1, h2⟩
              dsimp only
              walk_tail (tail_inv hits _ _ _ _ _ _ h1 (by simp [Item.encode, mark]; omega) hdone fun _ => h2)
          · cases pa
            · refine rd _ _ (at_ _ 0 _ rfl rfl) (post_ite (fun h => by cases h) fun _ => ?_)
              refine post_bind (post_getHeap (post_bind (post_liftE fun mi hmi => ?_)))
              refine post_bind (post_mono (call default _ (.inr rfl) mi hmi _ rfl) ?_)
              rintro r s' ⟨h1, h2⟩
              dsimp only
              walk_tail (tail_inv hits _ _ _ _ _ _ h1 (by simp [Item.encode, mark]; omega) hdone fun _ => h2)
            · refine rd _ _ (at_ _ 0 _ rfl rfl) (post_ite (fun _ => ?_) fun h => absurd rfl h)
              refine rd _ _ (at_ _ 1 _ rfl rfl) ?_
              refine post_bind (post_getHeap (post_bind (post_liftE fun mi hmi => ?_)))
              refine post_bind (post_mono (call default _ (.inr rfl) mi hmi _ rfl) ?_)
              rintro r s' ⟨h1, h2⟩
              dsimp only
              walk_tail (tail_inv hits _ _ _ _ _ _ h1 (by simp [Item.encode, mark]; omega) hdone fun _ => h2)
          · have leafInv : ∀ br p ps, s2.heap.bindingR b = .ok br → br.partitions = p :: ps →
                (decide (p.minWorld ≤ s2.heap.requireWorld) && p.maxWorld == typemaxUInt && isLeafPartition p) = true →
                ∀ e j', j' = j + (Item.call pa (.binding b)).encode.length →
                WalkInv O s ⟨initial.callees, c.minWorld, vw, initial.image⟩ its (mn, mx, j')
                  { s2 with events := s2.events.push e } := by
              intro br p ps h1 h2 h3 e j' hj'
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h3
              refine ⟨.emit _ hR2, done ++ [.call pa (.binding b)], rest, by simp [hits],
                by simp [hj', hj]; omega, fun h0 i hi => ?_⟩
              rcases List.mem_append.1 hi with hi | hi
              · exact hdone h0 i hi
              · cases List.mem_singleton.1 hi
                exact .inl ⟨s2, br, p, ps, hR2, h1, h2, h3.1.1, h3.1.2, h3.2⟩
            have access : ∀ wr s', (bindingAccessRangeAt O b vw).run s2 = .ok (wr, s') →
                wr.minWorld ≤ s'.heap.requireWorld →
                Checked O s ⟨initial.callees, c.minWorld, vw, initial.image⟩ wr.minWorld wr.maxWorld
                  (.call pa (.binding b)) :=
              fun wr s' h1 h2 => .inr ⟨s2, s', wr, hR2, h1, h2, Nat.le_refl _, Nat.le_refl _⟩
            cases pa
            · refine rd _ _ (at_ _ 0 _ rfl rfl) (post_ite (fun h => by cases h) fun _ => ?_)
              refine post_bind (post_getHeap (post_bind (post_liftE fun br hbr => ?_)))
              walk_binding
            · refine rd _ _ (at_ _ 0 _ rfl rfl) (post_ite (fun _ => ?_) fun h => absurd rfl h)
              refine rd _ _ (at_ _ 1 _ rfl rfl) ?_
              refine post_bind (post_getHeap (post_bind (post_liftE fun br hbr => ?_)))
              walk_binding
        | group pa k a ts =>
          have hl := hio.1.1
          have call : ∀ j', j' = j + (mark pa).length + 2 →
              Post (verifyCall O a initial.callees j' k.natAbs c.minWorld (decide (k > 0)) pa initial.image) s2
                fun r s' => Reach O s s' ∧ Checked O s ⟨initial.callees, c.minWorld, vw, initial.image⟩
                  r.1 r.2 (.group pa k a ts) := by
            intro j' hj' r s' hr
            rw [← hl] at hr
            exact ⟨.call hR2 hr, s2, s', j', r, hR2,
              tg j' (mark pa ++ [.int k, .ty a]) ts (by simp; omega) (by simp [Item.encode]), hr,
              Nat.le_refl _, Nat.le_refl _⟩
          cases pa
          · refine rd _ _ (at_ _ 0 _ rfl rfl) (post_ite (fun h => by cases h) fun _ => ?_)
            refine rd _ _ (at_ _ 1 _ rfl rfl) ?_
            refine post_bind (post_mono (call _ rfl) ?_)
            rintro r s' ⟨h1, h2⟩
            dsimp only
            walk_tail (tail_inv hits _ _ _ _ _ _ h1 (by simp [Item.encode, mark, hl]; omega) hdone fun _ => h2)
          · refine rd _ _ (at_ _ 0 _ rfl rfl) (post_ite (fun _ => ?_) fun h => absurd rfl h)
            refine rd _ _ (at_ _ 1 _ rfl rfl) ?_
            refine rd _ _ (at_ _ 2 _ rfl rfl) ?_
            refine post_bind (post_mono (call _ rfl) ?_)
            rintro r s' ⟨h1, h2⟩
            dsimp only
            walk_tail (tail_inv hits _ _ _ _ _ _ h1 (by simp [Item.encode, mark, hl]; omega) hdone fun _ => h2)
        | sig t x =>
          have inv : ∀ m mr, heapMethod s2.heap x = some m → s2.heap.method m = .ok mr →
              Post (verifyInvokesig O (.ty t) mr c.minWorld initial.image) s2
                fun r s' => Reach O s s' ∧ Checked O s ⟨initial.callees, c.minWorld, vw, initial.image⟩
                  r.1 r.2 (.sig t x) :=
            fun m mr h1 h2 r s' hr =>
              ⟨.invoke hR2 hr, .inr ⟨s2, s', m, mr, r, hR2, h1, h2, hr, Nat.le_refl _, Nat.le_refl _⟩⟩
          refine rd _ _ (at_ _ 0 _ rfl rfl) (post_ite (fun h => by cases h) fun _ => ?_)
          refine rd _ _ (at_ _ 1 _ rfl rfl) ?_
          rcases hio.1 with hx | rfl
          · cases x <;> simp only [isTarget, Bool.false_eq_true] at hx
            all_goals refine post_ite (fun h => by cases h) fun _ => post_bind (post_getHeap ?_)
            · refine post_bind (post_liftE fun c1 h1 => post_bind (post_liftE fun m1 h2 => post_bind (post_pure ?_)))
              refine post_bind (post_liftE fun mr hmr => ?_)
              refine post_bind (post_mono (inv _ mr (by simp [heapMethod, heapMi, h1, h2]) hmr) ?_)
              rintro r s' ⟨h1, h2⟩
              dsimp only
              walk_tail (tail_inv hits _ _ _ _ _ _ h1 (by simp [Item.encode]; omega) hdone fun _ => h2)
            · refine post_bind (post_liftE fun m1 h2 => post_bind (post_pure ?_))
              refine post_bind (post_liftE fun mr hmr => ?_)
              refine post_bind (post_mono (inv _ mr (by simp [heapMethod, heapMi, h2]) hmr) ?_)
              rintro r s' ⟨h1, h2⟩
              dsimp only
              walk_tail (tail_inv hits _ _ _ _ _ _ h1 (by simp [Item.encode]; omega) hdone fun _ => h2)
            · refine post_bind (post_pure ?_)
              refine post_bind (post_liftE fun mr hmr => ?_)
              refine post_bind (post_mono (inv _ mr rfl hmr) ?_)
              rintro r s' ⟨h1, h2⟩
              dsimp only
              walk_tail (tail_inv hits _ _ _ _ _ _ h1 (by simp [Item.encode]; omega) hdone fun _ => h2)
          · refine post_ite (fun _ => post_pure ⟨hR2, done ++ [.sig t .methodTable], rest, by simp [hits],
              by simp [hj, Item.encode]; omega, fun h0 i hi => ?_⟩) fun h => absurd rfl h
            rcases List.mem_append.1 hi with hi | hi
            · exact hdone h0 i hi
            · cases List.mem_singleton.1 hi
              exact .inl rfl
      · rintro ⟨mn, mx, j⟩ s2 ⟨-, done, rest, hits, hj, hdone⟩
        refine post_ite (fun _ => post_bind (post_throw _)) (fun hn => fin _ _ _ fun h0 => ?_)
        cases rest with
        | nil => simpa [hits] using hdone h0
        | cons i rest =>
          exfalso
          have := encode_pos i
          simp only at hj h0
          rw [hits] at hsize
          simp only [encodeL_append, encodeL_cons, List.length_append] at hsize
          apply hn
          rw [Bool.and_eq_true]
          exact ⟨decide_eq_true (show j ≤ initial.callees.size by omega), by simpa using h0⟩
    · have hmx := hmx.resolve_right h0
      subst hmx
      have : initial.callees = #[] := by
        have : initial.callees.isEmpty = true := by
          cases h : initial.callees.isEmpty with
          | true => rfl
          | false => exact absurd (by
            show (!initial.callees.isEmpty && mx != s.heap.requireWorld) = true
            rw [h]; simpa using hvw) hn
        simpa using this
      cases its with
      | nil => simp
      | cons i its =>
        have := encode_pos i
        simp_all
  have hjp1 : ∀ s1, Reach O s s1 → Post (jp1 ()) s1 fun _ s' => ∀ w r,
      s'.ws.workStates[d - 1]? = some w → w.stage = .recursivePhase →
      s'.ws.resultStates[d - 1]? = some r → r.resultMaxworld ≠ 0 →
      ∃ c, s.heap.ciR initial.codeinst = .ok c ∧ ∀ i ∈ its, Checked O s
        ⟨initial.callees, c.minWorld, vw, initial.image⟩ r.resultMinworld r.resultMaxworld i := by
    intro s1 hR
    refine post_bind (post_getHeap (post_bind (post_liftE fun defR2 _ => ?_)))
    exact post_ite (fun _ => post_bind (post_emit (hjp3 _ _ (.emit _ hR) (.inr rfl)))) (fun _ => hjp3 _ _ hR (.inl rfl))
  have hR := Reach.ws (fun ws => { ws with visiting := (initial.codeinst, depth) :: ws.visiting })
    (Reach.ws (fun ws => { ws with stack := ws.stack.push initial.codeinst }) (Reach.refl (O := O) (s0 := s)))
  refine post_ite (fun _ => post_bind (post_liftE fun b _ => post_bind ?_)) (fun _ => hjp1 _ hR)
  intro a s1 h1
  exact hjp1 _ (.scan hR h1)

end JuliaLean.Proofs.Compiler.src.stmtinfo
