import JuliaLean.Proofs.src.module_c.Lookup

/-!
Each operation on a binding keeps the chains sorted, and so does a whole script.
-/

namespace JuliaLean.Proofs.src.module_c

open JuliaLean.C.Module

theorem collect_safe {α β : Type} {N : Nat} {f : α → M (List β)} (h : ∀ a, Safe N (f a)) :
    ∀ l, Safe N (collect f l)
  | [] => Safe.pure _
  | a :: l => Safe.bind (h a) fun _ => Safe.bind (collect_safe h l) fun _ => Safe.pure _

theorem invalidateMethod_safe {N : Nat} (b : BId) (m : Nat) : Safe N (invalidateMethod b m) :=
  Safe.modify fun _ => ⟨rfl, rfl⟩

theorem latest_safe {N : Nat} (b : BId) : Safe N (latest? b) := by
  unfold latest?
  repeat' safe_step

theorem dropWhile_suffix {l : List Part} {hi : Nat} (h : Below hi l) (c : Part → Bool) :
    Below (typemaxWorld + 1) l → Below (typemaxWorld + 1) (l.dropWhile c) := by
  induction l generalizing hi with
  | nil => simp
  | cons p l ih =>
    intro h'
    rw [List.dropWhile_cons]
    split
    · exact ih h'.2.2 (below_mono (by have := h'.2.1; have := h'.1; omega) h'.2.2)
    · exact h'

theorem pushPartition_safe {M : Nat} (hN : M + 1 ≤ typemaxWorld) (b : BId) (old new : Part)
    (h1 : new.minW = M + 1) (h2 : new.maxW = typemaxWorld) :
    Safe (M + 1) (pushPartition b old new (M + 1)) := by
  refine safe_modifyBinding fun v ⟨a, c⟩ => ?_
  have hb := dropWhile_suffix a (·.id ≠ old.id) a
  have hm : ∀ p ∈ v.parts.dropWhile (·.id ≠ old.id), p.minW ≤ M + 1 :=
    fun p hp => c p ((List.dropWhile_sublist _).subset hp)
  dsimp only
  generalize v.parts.dropWhile (·.id ≠ old.id) = l at *
  cases l with
  | nil => exact ⟨⟨by omega, by omega, trivial⟩, by simp; omega⟩
  | cons q l =>
    obtain ⟨q1, q2, q3⟩ := hb
    have := hm q (by simp)
    refine ⟨⟨by omega, by omega, by show M < _; omega, by show _ ≤ M + 1; omega, q3⟩, ?_⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · omega
    · exact this
    · exact hm p (by simp [hp])

theorem resolveImportCycle_safe {M : Nat} (hN : M + 1 ≤ typemaxWorld) (fuel : Nat) (b : BId) :
    Safe (M + 1) (resolveImportCycle fuel b M) := by
  unfold resolveImportCycle
  repeat' first
    | with_reducible exact isImportedFrom_safe hN (Nat.le_refl _) _ _ _ _
    | with_reducible exact pushPartition_safe hN _ _ _ rfl rfl
    | safe_step

theorem visitBackedge_safe {M : Nat} (hN : M + 1 ≤ typemaxWorld) (fuel : Nat) (b : BId) (n : Bool)
    (e : Edge) : Safe (M + 1) (visitBackedge fuel b M n e) := by
  unfold visitBackedge
  repeat' first
    | with_reducible exact latest_safe _
    | with_reducible exact invalidateMethod_safe _ _
    | with_reducible exact resolveImportCycle_safe hN _ _
    | safe_step

theorem visitUser_safe {M : Nat} (hN : M + 1 ≤ typemaxWorld) (fuel : Nat) (b : BId) (n : Bool)
    (u : Nat) : Safe (M + 1) (visitUser fuel b M n u) := by
  unfold visitUser
  repeat' first
    | with_reducible exact latest_safe _
    | with_reducible exact maybeReresolve_safe rfl hN _ _
    | with_reducible refine Safe.map ?_
    | safe_step

theorem forIn_safe {α : Type} {N : Nat} {f : α → PUnit → M (ForInStep PUnit)}
    (h : ∀ a, Safe N (f a ⟨⟩)) : ∀ l : List α, Safe N (forIn l ⟨⟩ f)
  | [] => by simpa using Safe.pure _
  | a :: l => by
    rw [List.forIn_cons]
    refine Safe.bind (h a) fun r => ?_
    split
    · exact Safe.pure _
    · exact forIn_safe h l

theorem invalidateStep_safe {M : Nat} (hN : M + 1 ≤ typemaxWorld) (fuel : Nat) (b : BId)
    (old new : Part) : Safe (M + 1) (invalidateStep fuel b old new M) := by
  unfold invalidateStep
  repeat' first
    | with_reducible exact importSource_safe hN (Nat.le_refl _) _ _ _
    | with_reducible exact maybeReresolve_safe rfl hN _ _
    | with_reducible exact walkBindingPartition_safe hN (Nat.le_refl _) _ _ _ _
    | with_reducible exact walkBindingPartition_safe hN (Nat.le_succ _) _ _ _ _
    | with_reducible exact invalidateMethod_safe _ _
    | with_reducible exact collect_safe (visitBackedge_safe hN _ _ _) _
    | with_reducible exact collect_safe (visitUser_safe hN _ _ _) _
    | with_reducible refine forIn_safe (fun _ => ?_) _
    | safe_step

theorem invalidateQueued_safe {N : Nat} {rec : BId → Part → Part → List Nat → M (List Nat)}
    (h : ∀ b o n v, Safe N (rec b o n v)) : ∀ l v, Safe N (invalidateQueued rec l v)
  | [], _ => Safe.pure _
  | (b, o, n) :: l, v => by
    unfold invalidateQueued
    exact Safe.ite (fun _ => invalidateQueued_safe h l v) fun _ =>
      Safe.bind (h _ _ _ _) fun _ => invalidateQueued_safe h l _

theorem invalidateCode_safe {M : Nat} (hN : M + 1 ≤ typemaxWorld) : ∀ (fuel : Nat) (b : BId)
    (old new : Part) (visited : List Nat), Safe (M + 1) (invalidateCode fuel b old new M visited)
  | 0, _, _, _, _ => Safe.throw _
  | fuel + 1, b, old, new, visited => by
    unfold invalidateCode
    exact Safe.bind (invalidateStep_safe hN _ _ _ _) fun _ =>
      invalidateQueued_safe (fun _ _ _ _ => invalidateCode_safe hN fuel _ _ _ _) _ _

theorem replaceBinding2_safe {M : Nat} (hN : M + 1 ≤ typemaxWorld) (fuel : Nat) (b : BId) (old : Part)
    (r : Restr) (k : Kind) (f : Flags) : Safe (M + 1) (replaceBinding2 fuel b old r k f (M + 1)) := by
  unfold replaceBinding2
  rw [Nat.add_sub_cancel]
  repeat' first
    | with_reducible exact pushPartition_safe hN _ _ _ rfl rfl
    | with_reducible exact invalidateCode_safe hN _ _ _ _ _
    | safe_step

theorem recomputeBinding_safe {M : Nat} (hN : M + 1 ≤ typemaxWorld) (fuel : Nat) (b : BId) (old : Part) :
    Safe (M + 1) (recomputeBinding fuel b old (M + 1)) := by
  unfold recomputeBinding
  rw [Nat.add_sub_cancel]
  repeat' first
    | with_reducible exact pushPartition_safe hN _ _ _ rfl rfl
    | with_reducible exact invalidateCode_safe hN _ _ _ _ _
    | safe_step

theorem good_map {N : Nat} {l : List Part} {f : Part → Part}
    (h : ∀ p, (f p).minW = p.minW ∧ (f p).maxW = p.maxW) (hl : Good N l) : Good N (l.map f) := by
  refine ⟨below_congr (by simp [h]) hl.1, fun p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  rw [(h q).1]; exact hl.2 q hq

theorem updatePart_safe {N : Nat} (b : BId) (i : Nat) {f : Part → Part}
    (h : ∀ p, (f p).minW = p.minW ∧ (f p).maxW = p.maxW) : Safe N (updatePart b i f) :=
  safe_modifyBinding fun _ hv => good_map (fun p => by split <;> simp [h]) hv

theorem needBackdate_safe {N : Nat} (hN : N ≤ typemaxWorld) (b : BId) :
    ∀ (fuel : Nat) (p : Part), p.minW ≤ N → Safe N (needBackdate b p fuel) := by
  intro fuel
  induction fuel with
  | zero => intros; exact Safe.throw _
  | succ fuel ih =>
    intro p hp
    unfold needBackdate
    refine Safe.ite (fun _ => Safe.pure _) fun _ => Safe.ite (fun _ => Safe.pure _) fun _ => ?_
    intro s hs
    refine Spec.bind _ (getPartition_spec (by omega) (by omega) b _ s hs) ?_
    rintro q s ⟨a, c, _⟩
    exact ih q (by omega) s a

theorem backdate_safe {N : Nat} (b : BId) (val : Restr) : Safe N (backdate b val) := by
  intro s hs
  unfold backdate
  refine Spec.bind (fun x s' => x = s ∧ s' = s) ⟨rfl, rfl⟩ ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine Spec.bind (fun u s' => s' = _ ∧ St.find? _ b = some u)
    (getBinding_spec (fun v e => ⟨rfl, e⟩) hs) ?_
  rintro v s' ⟨rfl, hv⟩
  refine Spec.bind (fun _ s₁ => Inv N s₁ ∧ s₁.find? b = s'.find? b) ⟨hs.other rfl rfl, rfl⟩ ?_
  rintro _ s₁ ⟨a, c⟩
  refine modifyBinding_spec a fun u hu => ⟨?_, fun _ a _ _ _ => a⟩
  rw [c, hv] at hu; cases hu
  have hg := hs.2 _ _ hv
  dsimp only
  cases hp : v.parts with
  | nil => exact good_nil N
  | cons p l =>
    rw [hp] at hg
    refine ⟨below_congr (l := p :: l) ?_ hg.1, ?_⟩
    · simp only [List.drop_one, List.tail_cons, List.take_succ_cons, List.take_zero, List.cons_append,
        List.nil_append, List.map_cons]
      congr 1
      exact List.ext_getElem (by simp) (by simp)
    · intro q hq
      simp only [List.drop_one, List.tail_cons, List.take_succ_cons, List.take_zero, List.cons_append,
        List.nil_append, List.mem_cons, List.mem_mapIdx] at hq
      rcases hq with rfl | ⟨i, h, rfl⟩
      · exact hg.2 q (by simp)
      · exact hg.2 l[i] (by simp)

/-! ### Operations -/

/-- The chains are sorted. An operation starts before the world `N` and can make it the newest one. -/
def After (N : Nat) (s : St) : Prop :=
  (s.world + 1 = N ∨ s.world = N) ∧ ∀ b v, s.find? b = some v → Good N v.parts

theorem Inv.after {N : Nat} {s : St} (h : Inv N s) : After N s := ⟨.inl h.1, h.2⟩

/-- `m` starts before the world `N` and ends there or before it. -/
def Op' {α : Type} (N : Nat) (m : M α) : Prop :=
  ∀ s, Inv N s → Spec s m (fun _ => After N) (After N)

theorem Safe.op {α : Type} {N : Nat} {m : M α} (h : Safe N m) : Op' N m :=
  fun s hs => (h s hs).mono (fun _ _ => Inv.after) fun _ => Inv.after

theorem Op'.bind {α β : Type} {N : Nat} {m : M α} {f : α → M β} (h : Safe N m)
    (h' : ∀ a, Op' N (f a)) : Op' N (m >>= f) :=
  fun s hs => Spec.bind (fun _ => Inv N) ((h s hs).mono (fun _ _ h => h) fun _ => Inv.after)
    fun a s' hs' => h' a s' hs'

theorem Op'.pure {α : Type} {N : Nat} (a : α) : Op' N (Pure.pure a : M α) := (Safe.pure a).op
theorem Op'.throw {α : Type} {N : Nat} (e : Err) : Op' N (MonadExcept.throw e : M α) :=
  (Safe.throw e).op

/-- An operation whose result is dropped at the end. -/
theorem Op'.last {α β : Type} {N : Nat} {m : M α} {f : α → β} (h : Op' N m) :
    Op' N (m >>= fun a => Pure.pure (f a)) :=
  fun s hs => Spec.bind (fun _ => After N) (h s hs) fun _ _ h => h

theorem Op'.ite {α : Type} {N : Nat} {c : Prop} [Decidable c] {m m' : M α} (h : c → Op' N m)
    (h' : ¬c → Op' N m') : Op' N (if c then m else m') := by
  split <;> simp_all

theorem Op'.get {α : Type} {N : Nat} {f : St → M α} (h : ∀ s, s.world + 1 = N → Op' N (f s)) :
    Op' N (get >>= f) := fun s hs => h s hs.1 s hs

/-- The world advances at the end of an operation. -/
theorem setWorld_op {N : Nat} : Op' N (modify fun s => { s with world := N }) :=
  fun s hs => ⟨.inr rfl, fun b v h => hs.2 b v h⟩

theorem setWorld_op' {α : Type} {N : Nat} (a : α) :
    Op' N (do modify fun s => { s with world := N }; Pure.pure a) := setWorld_op.last

/-- One step of a proof of `Op'`. The world that `get` gives is rewritten. -/
macro "op_step" : tactic => `(tactic| with_reducible first
  | exact Op'.pure _
  | exact Op'.throw _
  | exact setWorld_op
  | exact setWorld_op' _
  | (refine Op'.get fun _ hworld => ?_; try simp only [hworld])
  | refine Op'.bind ?_ fun _ => ?_
  | refine Op'.ite (fun _ => ?_) fun _ => ?_
  | safe_step
  | split)

theorem declareConstant3_safe {M : Nat} (hN : M + 1 ≤ typemaxWorld) (fuel : Nat) (b : BId) (val : Restr)
    (k : Kind) : Safe (M + 1) (declareConstant3 fuel b val k (M + 1)) := by
  unfold declareConstant3 replaceBinding
  refine Safe.bind (safe_allocBinding _) fun _ s hs => ?_
  refine Spec.bind _ (getPartition_spec (by omega) (by omega) b _ s hs) ?_
  rintro p s ⟨hs, hp, _⟩
  refine (?_ : Safe (M + 1) _) s hs
  simp only [pure_bind]
  repeat' first
    | with_reducible exact replaceBinding2_safe hN _ _ _ _ _ _
    | (with_reducible refine updatePart_safe _ _ ?_; exact fun _ => ⟨rfl, rfl⟩)
    | with_reducible exact backdate_safe _ _
    | (with_reducible refine needBackdate_safe hN _ _ _ ?_; split <;> first | exact hp | contradiction)
    | safe_step

theorem declareConstant2_op {M : Nat} (hN : M + 1 ≤ typemaxWorld) (fuel : Nat) (b : BId) (val : Restr)
    (k : Kind) : Op' (M + 1) (declareConstant2 fuel b val k) := by
  unfold declareConstant2
  repeat' first
    | with_reducible exact declareConstant3_safe hN _ _ _ _
    | op_step

theorem declareGlobal_op {M : Nat} (hN : M + 1 ≤ typemaxWorld) (fuel : Nat) (b : BId) (t : Option Nat)
    (st : Bool) : Op' (M + 1) (declareGlobal fuel b t st) := by
  unfold declareGlobal replaceBinding
  repeat' first
    | with_reducible exact replaceBinding2_safe hN _ _ _ _ _ _
    | (with_reducible refine updatePart_safe _ _ ?_; exact fun _ => ⟨rfl, rfl⟩)
    | (with_reducible refine (updatePart_safe _ _ ?_).op; exact fun _ => ⟨rfl, rfl⟩)
    | op_step

theorem bindingValue_safe {N w : Nat} (hN : N ≤ typemaxWorld) (hwN : w ≤ N) (fuel : Nat) (b : BId) :
    Safe N (bindingValue fuel b w) := by
  unfold bindingValue leafValue
  repeat' first
    | with_reducible exact walk_safe hN hwN _ _ _
    | safe_step

theorem eqBindings_safe {N w : Nat} (hN : N ≤ typemaxWorld) (hwN : w ≤ N) (fuel : Nat) (b : BId)
    (p : Part) (a : BId) : Safe N (eqBindings fuel b p a w) := by
  unfold eqBindings
  repeat' first
    | with_reducible exact walk_safe hN hwN _ _ _
    | safe_step

theorem isInImportCycle_safe {N w : Nat} (hN : N ≤ typemaxWorld) (hwN : w ≤ N) (fuel : Nat) (b : BId)
    (p : Part) : Safe N (isInImportCycle fuel b p w) := by
  unfold isInImportCycle
  repeat' first
    | with_reducible exact walk_safe hN hwN _ _ _
    | with_reducible exact isImportedFrom_safe hN hwN _ _ _ _
    | safe_step

theorem importSkipped_safe {N w : Nat} (hN : N ≤ typemaxWorld) (hwN : w ≤ N) (fuel : Nat) (b : BId)
    (p : Part) : Safe N (importSkipped fuel b p w) := by
  unfold importSkipped
  repeat' first
    | with_reducible exact bindingValue_safe hN hwN _ _
    | safe_step

theorem addBackedge_safe {N : Nat} (b : BId) (e : Edge) : Safe N (addBackedge b e) :=
  safe_modifyBinding fun v h => by split <;> exact h

theorem moduleImport_op {M : Nat} (hN : M + 1 ≤ typemaxWorld) (fuel to f a s : Nat) (e c : Bool) :
    Op' (M + 1) (moduleImport fuel to f a s e c) := by
  unfold moduleImport replaceBinding
  repeat' first
    | with_reducible exact replaceBinding2_safe hN _ _ _ _ _ _
    | with_reducible exact importSkipped_safe hN (by omega) _ _ _
    | with_reducible exact eqBindings_safe hN (by omega) _ _ _ _
    | with_reducible exact isInImportCycle_safe hN (by omega) _ _ _
    | with_reducible exact isImportedFrom_safe hN (by omega) _ _ _ _
    | with_reducible exact walk_safe hN (by omega) _ _ _
    | with_reducible exact addBackedge_safe _ _
    | with_reducible refine Safe.map ?_
    | op_step

theorem importModule_op {M : Nat} (hN : M + 1 ≤ typemaxWorld) (fuel : Nat) (b : BId) (v : Restr) :
    Op' (M + 1) (importModule fuel b v) := by
  unfold importModule
  repeat' first
    | with_reducible exact (declareConstant2_op hN _ _ _ _).last
    | with_reducible exact walk_safe hN (by omega) _ _ _
    | op_step

theorem usingLoop_safe {M : Nat} (hN : M + 1 ≤ typemaxWorld) (to f : Nat) :
    ∀ fuel i, Safe (M + 1) (usingLoop to f (M + 1) i fuel) := by
  intro fuel
  induction fuel with
  | zero => intros; exact Safe.throw _
  | succ fuel ih =>
    intro i
    unfold usingLoop
    repeat' first
      | with_reducible exact ih _
      | with_reducible exact recomputeBinding_safe hN _ _ _
      | safe_step

theorem moduleUsing_op {M : Nat} (hN : M + 1 ≤ typemaxWorld) (fuel to f : Nat) (r : Bool) :
    Op' (M + 1) (moduleUsing fuel to f r) := by
  unfold moduleUsing
  repeat' first
    | with_reducible exact usingLoop_safe hN _ _ _ _
    | op_step

theorem modulePublic1_safe {M : Nat} (hN : M + 1 ≤ typemaxWorld) (fuel : Nat) (b : BId) (e : Bool) :
    Safe (M + 1) (modulePublic1 fuel b e (M + 1)) := by
  unfold modulePublic1
  repeat' first
    | with_reducible exact replaceBinding2_safe hN _ _ _ _ _ _
    | with_reducible exact safe_modifyBinding fun _ h => h
    | safe_step

theorem modulePublicGo_op {M : Nat} (hN : M + 1 ≤ typemaxWorld) (fuel m : Nat) (e : Bool) :
    ∀ l a, Op' (M + 1) (modulePublic.go fuel m e (M + 1) l a)
  | [], a => by
    unfold modulePublic.go modulePublic.bump
    repeat' op_step
  | x :: l, a => by
    unfold modulePublic.go
    intro s hs
    refine Spec.bind (fun _ => Inv (M + 1)) ?_ fun _ s' hs' => modulePublicGo_op hN fuel m e l _ s' hs'
    have h := modulePublic1_safe hN fuel ⟨m, x⟩ e s hs
    show Spec s (EStateM.tryCatch _ _) _ _
    unfold Spec EStateM.tryCatch at *
    cases hr : modulePublic1 fuel ⟨m, x⟩ e (M + 1) s with
    | ok v s' => rw [hr] at h; exact h
    | error v s' =>
      rw [hr] at h
      change Inv (M + 1) s' at h
      cases a
      · exact h.after
      · exact ⟨.inr rfl, fun b v hv => h.2 b v hv⟩

theorem modulePublic_op {M : Nat} (hN : M + 1 ≤ typemaxWorld) (fuel m : Nat) (l : List Nat) (e : Bool) :
    Op' (M + 1) (modulePublic fuel m l e) := by
  unfold modulePublic
  repeat' first
    | with_reducible exact modulePublicGo_op hN _ _ _ _ _
    | op_step

theorem after_modifyBinding {N : Nat} {b : BId} {f : Binding → Binding}
    (h : ∀ v, (f v).parts = v.parts) (s : St) (hs : After N s) :
    Spec s (modifyBinding b f) (fun _ => After N) (After N) := by
  have hg : ∀ v, Good N v.parts → Good N (f v).parts := fun v => by rw [h v]; exact id
  unfold modifyBinding
  refine Spec.bind (fun v s' => s' = s ∧ s.find? b = some v) (getBinding_spec (fun v e => ⟨rfl, e⟩) hs) ?_
  rintro v s' ⟨rfl, e⟩
  refine modify_spec ⟨hs.1, fun b' u hu => ?_⟩
  rw [find?_set e] at hu
  split at hu
  · cases hu; exact hg _ (hs.2 _ _ e)
  · exact hs.2 _ _ hu

theorem setVisibility_op {M : Nat} (hN : M + 1 ≤ typemaxWorld) (fuel : Nat) (b : BId) (st : Nat) :
    Op' (M + 1) (setVisibility fuel b st) := by
  unfold setVisibility
  refine Op'.bind (safe_allocBinding _) fun _ => Op'.get fun _ hworld => ?_
  simp only [hworld]
  refine Op'.bind (safe_getPartition (by omega) (by omega) _ _) fun p => Op'.ite (fun _ => ?_) fun _ => ?_
  · refine Op'.bind (replaceBinding2_safe hN _ _ _ _ _ _) fun _ s hs => ?_
    refine Spec.bind (fun _ => After (M + 1)) (setWorld_op s hs) fun _ s' hs' => ?_
    refine after_modifyBinding ?_ s' hs'
    exact fun _ => rfl
  · intro s hs
    refine after_modifyBinding ?_ s hs.after
    exact fun _ => rfl

theorem deprecateBinding_op {M : Nat} (hN : M + 1 ≤ typemaxWorld) (fuel : Nat) (b : BId) (f : Nat) :
    Op' (M + 1) (deprecateBinding fuel b f) := by
  unfold deprecateBinding
  repeat' first
    | with_reducible exact replaceBinding2_safe hN _ _ _ _ _ _
    | op_step

theorem disableBinding_op {M : Nat} (hN : M + 1 ≤ typemaxWorld) (fuel : Nat) (b : BId) :
    Op' (M + 1) (disableBinding fuel b) := by
  unfold disableBinding
  repeat' first
    | with_reducible exact recomputeBinding_safe hN _ _ _
    | op_step

theorem boundp_safe {N w : Nat} (hN : N ≤ typemaxWorld) (hwN : w ≤ N) (fuel : Nat) (b : BId) (i : Bool) :
    Safe N (boundp fuel b i w) := by
  unfold boundp
  repeat' first
    | with_reducible exact walk_safe hN hwN _ _ _
    | safe_step

theorem moduleOfBinding_safe {N w : Nat} (hN : N ≤ typemaxWorld) (hwN : w ≤ N) (fuel : Nat) (b : BId) :
    Safe N (moduleOfBinding fuel b w) := by
  unfold moduleOfBinding
  repeat' first
    | with_reducible exact walk_safe hN hwN _ _ _
    | safe_step

theorem assignGlobal_safe {N : Nat} (hN : N ≤ typemaxWorld) (fuel : Nat) (b : BId) (v : Nat) :
    Safe N (assignGlobal fuel b v) := by
  unfold assignGlobal
  repeat' first
    | (with_reducible refine safe_modifyBinding ?_; exact fun _ h => h)
    | safe_step

theorem maybeAddBackedge_safe {N : Nat} (b : BId) (e : Edge) (m k : Nat) :
    Safe N (maybeAddBackedge b e m k) := by
  unfold maybeAddBackedge
  repeat' first
    | with_reducible exact addBackedge_safe _ _
    | (with_reducible refine safe_modifyBinding ?_; exact fun _ h => h)
    | safe_step

theorem defineMethod_op {N : Nat} (m : Nat) (b : BId) : Op' N (defineMethod m b) := by
  unfold defineMethod
  refine Op'.bind (safe_allocBinding _) fun _ => Op'.get fun _ _ =>
    Op'.bind (maybeAddBackedge_safe _ _ _ _) fun _ s hs => ?_
  exact ⟨.inr hs.1, fun b v h => hs.2 b v h⟩

theorem callMethod_safe {N : Nat} (hN : N ≤ typemaxWorld) (fuel i : Nat) : Safe N (callMethod fuel i) := by
  unfold callMethod
  repeat' first
    | with_reducible exact maybeAddBackedge_safe _ _ _ _
    | with_reducible exact bindingAccessRange_safe hN (by omega) _ _ _ _ _
    | (with_reducible refine Safe.modify ?_; exact fun _ => ⟨rfl, rfl⟩)
    | safe_step

theorem run_op {M : Nat} (hN : M + 1 ≤ typemaxWorld) (fuel : Nat) (op : Op) : Op' (M + 1) (op.run fuel) := by
  cases op <;> unfold Op.run
  case addUsing => exact (moduleUsing_op hN _ _ _ _).last
  case importName => exact (moduleImport_op hN _ _ _ _ _ _ _).last
  case importMod => exact (importModule_op hN _ _ _).last
  case constant => exact (declareConstant2_op hN _ _ _ _).last
  case declGlobal => exact (declareGlobal_op hN _ _ _ _).last
  case assign => exact (assignGlobal_safe hN _ _ _).op.last
  case declPublic => exact (modulePublic_op hN _ _ _ _).last
  case visibility => exact (setVisibility_op hN _ _ _).last
  case deprecate => exact (deprecateBinding_op hN _ _ _).last
  case delete => exact (disableBinding_op hN _ _).last
  case lookupName => repeat' op_step
  case isdefined =>
    refine Op'.get fun _ _ => (boundp_safe hN (by omega) _ _ _).op.last
  case moduleOf =>
    refine Op'.get fun _ _ => (moduleOfBinding_safe hN (by omega) _ _).op
  case method => exact (defineMethod_op _ _).last
  case call => exact (callMethod_safe hN _ _).op.last

theorem good_mono {N N' : Nat} (h : N ≤ N') {l : List Part} (hl : Good N l) : Good N' l :=
  ⟨hl.1, fun p hp => Nat.le_trans (hl.2 p hp) h⟩

/-- All chains are sorted, also for the next world. -/
def Sorted (s : St) : Prop := Inv (s.world + 1) s

theorem After.sorted {N : Nat} {s : St} (h : After N s) : Sorted s := by
  refine ⟨rfl, fun b v hv => good_mono ?_ (h.2 b v hv)⟩
  rcases h.1 with h | h <;> omega

theorem runScript_sorted (fuel : Nat) : ∀ (ops : List Op) (s : St), Sorted s →
    s.world + ops.length < typemaxWorld → Sorted (runScript fuel ops s) ∧
      (runScript fuel ops s).world ≤ s.world + ops.length
  | [], s, h, _ => ⟨h, Nat.le_refl _⟩
  | op :: ops, s, h, hw => by
    simp only [List.length_cons] at hw
    have := run_op (M := s.world) (by omega) fuel op s h
    unfold runScript
    unfold Spec at this
    split at this
    all_goals
      next e =>
        have hs := this.sorted
        have hw' := this.1
        rw [e]
        dsimp only
        have := runScript_sorted fuel ops _ hs (by omega)
        exact ⟨this.1, by have := this.2; simp only [List.length_cons]; omega⟩

theorem init_sorted (n w : Nat) : Sorted (St.init n w) :=
  ⟨rfl, fun b v h => by simp [St.find?, St.init] at h⟩

/-! ### The properties -/

/-- After any script, also one whose steps fail, no world is in two partitions of the same binding, and the
chain is sorted by world, newest first. -/
def PartitionsDisjoint : Prop :=
  ∀ (fuel n w : Nat) (ops : List Op) (b : BId) (v : Binding) (i j : Nat) (p q : Part),
    w + ops.length < typemaxWorld → (runScript fuel ops (St.init n w)).find? b = some v →
    v.parts[i]? = some p → v.parts[j]? = some q → i < j → q.maxW < p.minW ∧ q.minW ≤ p.minW

theorem below_disjoint {hi : Nat} : ∀ {l : List Part}, Below hi l → ∀ {i j : Nat} {p q : Part},
    l[i]? = some p → l[j]? = some q → i < j → q.maxW < p.minW ∧ q.minW ≤ p.minW
  | [], _, _, _, _, _, h, _, _ => by simp at h
  | x :: l, ⟨_, _, h⟩, i, j, p, q, hp, hq, hij => by
    cases j with
    | zero => omega
    | succ j =>
      simp only [List.getElem?_cons_succ] at hq
      cases i with
      | succ i => exact below_disjoint h (by simpa using hp) hq (by omega)
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
        subst hp
        refine ⟨?_, below_le h q (List.mem_of_getElem? hq)⟩
        clear hij
        generalize x.minW = m at h
        induction l generalizing m j with
        | nil => simp at hq
        | cons y l ih =>
          obtain ⟨h1, h2, h3⟩ := h
          cases j with
          | zero => simp at hq; subst hq; exact h1
          | succ j =>
            have := ih j (by simpa using hq) y.minW h3
            omega

theorem partitionsDisjoint_proven : PartitionsDisjoint := by
  intro fuel n w ops b v i j p q hw hv hp hq hij
  have := (runScript_sorted fuel ops (St.init n w) (init_sorted n w) hw).1
  exact below_disjoint (this.2 b v hv).1 hp hq hij

/-- After any script, a lookup in any world up to the next one gives a partition that contains that world.
So the chain has no gap that a user could see. -/
def LookupCoversWorld : Prop :=
  ∀ (fuel n w : Nat) (ops : List Op) (b : BId) (world : Nat) (p : Part) (s : St),
    w + ops.length < typemaxWorld → world ≤ (runScript fuel ops (St.init n w)).world + 1 →
    getPartition fuel b world (runScript fuel ops (St.init n w)) = .ok p s →
    p.minW ≤ world ∧ world ≤ p.maxW ∧ ∃ v, s.find? b = some v ∧ p ∈ v.parts

theorem lookupCoversWorld_proven : LookupCoversWorld := by
  intro fuel n w ops b world p s hw hle h
  have hs := runScript_sorted fuel ops (St.init n w) (init_sorted n w) hw
  have hb : (St.init n w).world = w := rfl
  have := getPartition_spec (w := world) (by omega) hle b fuel _ hs.1
  unfold Spec at this
  rw [h] at this
  exact this.2

end JuliaLean.Proofs.src.module_c
