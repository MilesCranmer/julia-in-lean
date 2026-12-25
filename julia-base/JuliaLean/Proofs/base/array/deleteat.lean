import JuliaLean.base.array
import JuliaLean.src.genericmemory_c
import JuliaLean.Proofs.base.dict
import JuliaLean.base.operators
import JuliaLean.base.int
import JuliaLean.base.number
import JuliaLean.base.abstractarray
import JuliaLean.Registry.Types
import JuliaLean.Proofs.base.range
import JuliaLean.Proofs.base.int
import JuliaLean.base.float
import JuliaLean.base.cmem
import JuliaLean.Proofs.base.cmem
import JuliaLean.base.pointer
import JuliaLean.base.set
import JuliaLean.Proofs.base.set
import JuliaLean.base.multidimensional
import JuliaLean.base.indices
import JuliaLean.base.essentials
import JuliaLean.Proofs.base.array.common.convert
import JuliaLean.Proofs.base.array.deleteat_filter
import JuliaLean.Proofs.base.array.deleteat_splice
import JuliaLean.Proofs.base.array.push
import JuliaLean.Proofs.base.array.resize
import JuliaLean.Reasonable

attribute [local instance] JuliaLean.Proofs.base.array.layoutAllocationProjection
attribute [local instance] JuliaLean.Proofs.base.array.nativeAllocationProjection
attribute [local instance] JuliaLean.Proofs.base.array.layoutFunctionAllocationProjection
attribute [local instance] JuliaLean.Proofs.base.array.nativeFunctionAllocationProjection

open JuliaLean.src.genericmemory_c (DictLayout unsetCell boxedDictLayout)
open JuliaLean.Proofs.base.array (unsetClears expectedUnset unsetCell_result int64RuntimeLayout)
namespace JuliaLean.Proofs.base.array.Part2

open JuliaLean JuliaLean.base.array JuliaLean.Reasonable
open JuliaLean.Proofs.base.array
open JuliaLean.src.genericmemory_c (DictLayout unsetCell boxedDictLayout)

private abbrev reasonableNat (n : Nat) : Prop := ReasonableInt (n : Int)

private def reasonableMemory {α : Type} (s : MutableMemory α) : Prop :=
  reasonableNat s.memories.length ∧ reasonableNat s.arrays.length ∧
  (∀ slots ∈ s.memories, reasonableNat slots.length) ∧
  ∀ a ∈ s.arrays,
    reasonableNat a.reference.1 ∧ ReasonableJInt a.reference.2 ∧ ReasonableJInt a.size

private def reasonableMetadata (layout : MemoryLayoutMetadata) : Prop :=
  (∀ summary, layout.allocation = some summary → reasonableNat summary.size) ∧
  ReasonableInt layout.runtime.metadata.memoryLayout.size.val ∧
  ReasonableInt layout.runtime.metadata.memoryLayout.firstptr.val

def SpliceErrorAssignedReasonable : Prop :=
  ∀ (α β : Type) (layout : MemoryLayoutMetadata) (convert : β → Except Error α)
    (xs : List α) (lo hi : I) (ins : List β) (initial : MutableMemory α),
    reasonableMetadata layout → reasonableNat xs.length → ReasonableJInt lo →
    ReasonableJInt hi → reasonableNat ins.length → reasonableMemory initial →
    initial.validVector 0 → initial.contents 0 = xs.map some →
    xs.length < 2 ^ 62 → lo.val ≤ hi.val + 1 →
    let run := (mutableSpliceRange layout convert 0 lo hi ins).run initial
    (∃ e, run.1 = .error e) → ∀ x ∈ run.2.contents, x.isSome = true

theorem SpliceErrorAssignedReasonable_weaken :
    SpliceErrorAssigned → SpliceErrorAssignedReasonable := by
  intro h α β layout convert xs lo hi ins initial _ _ _ _ _ _ hv hc hn hr
  apply h α β layout convert xs lo hi ins initial hv hc hn hr

theorem SpliceErrorAssignedReasonable_refuted : ¬ SpliceErrorAssignedReasonable := by
  intro h
  let xs := ["a", "b", "c"]
  let initial : MutableMemory String :=
    ⟨[xs.map some ++ [none, none]], [⟨(0, one), JInt.wrap .i64 3⟩]⟩
  let layout := MemoryLayoutMetadata.ofRuntime boxedDictLayout
  let lo : I := JInt.wrap .i64 2
  let convert : Bool → Except Error String :=
    fun ok => if ok then .ok "x" else .error (.method "convert")
  let ins := [true, false]
  let run := (mutableSpliceRange layout convert 0 lo one ins).run initial
  have valid : initial.validVector 0 := by decide
  have hcontents : initial.contents 0 = xs.map some := by decide
  have hsmall : xs.length < 2 ^ 62 := by decide
  have hr : lo.val ≤ one.val + 1 := by decide
  have hmetadata : reasonableMetadata layout := by
    constructor
    · intro summary hs
      change some (allocationSummary boxedDictLayout) = some summary at hs
      cases hs
      decide
    · constructor <;> decide
  have hmemory : reasonableMemory initial := by
    refine ⟨by decide, by decide, ?_, ?_⟩
    · intro slots hs
      change slots ∈ [xs.map some ++ [none, none]] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      subst slots
      decide
    · intro a ha
      change a ∈ [⟨(0, one), JInt.wrap .i64 3⟩] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst a
      exact ⟨by decide, by decide, by decide⟩
  have assigned := h String Bool layout convert xs lo one ins initial hmetadata
    (by decide) (by decide) (by decide) (by decide) hmemory valid hcontents hsmall hr
  change (∃ e, run.1 = .error e) → ∀ x ∈ run.2.contents, x.isSome = true at assigned
  have failure : run.1 = .error (.method "convert") := by decide +kernel
  have hole : none ∈ run.2.contents := by decide +kernel
  cases assigned ⟨_, failure⟩ none hole

open layer4 in
def DeleteatRangeSpecReasonable : Prop :=
  ∀ (α : Type) (layout : MemoryLayoutMetadata) (ops : BigIntegerOps), ops.Lawful →
  ∀ (xs : List (Option α)) (r : IntegerUnitRange) (initial : MutableMemory α),
    reasonableMetadata layout → reasonableMemory initial → reasonableNat xs.length →
    ReasonableInt r.first.val → ReasonableInt r.lastValue →
    initial.validVector 0 → initial.contents = xs → xs.length < 2 ^ 62 →
    r.first.val ≤ r.lastValue + 1 →
    let operation := deleteatRange (m := MutationM α)
      (fun _ => false) (fun a _ => pure a) IntegerUnitRange.first IntegerValue.isBool
      (fun _ _ => pure ()) IntegerUnitRange.isempty (IntegerUnitRange.length ops)
      (fun a f count => do windowDelete α (layout := layout) ops a f (← stateExceptLift count)) 0 r
    let lo := r.first.val
    let hi := r.lastValue
    let result := operation.run initial
    (hi < lo → result = (.ok 0, initial)) ∧
    (lo ≤ hi → (∃ e, r.length ops = .error e) → result = (.error .overflow, initial)) ∧
    (lo ≤ hi → (∃ n, r.length ops = .ok n) → ¬ r.first.fits → result = (.error .inexact, initial)) ∧
    (lo ≤ hi → 1 ≤ lo → hi ≤ (xs.length : Int) →
      result.1 = .ok 0 ∧ result.2.validVector 0 ∧
      result.2.contents = xs.take (lo - 1).toNat ++ xs.drop hi.toNat) ∧
    (lo ≤ hi → (∃ n, r.length ops = .ok n) → r.first.fits → ¬ (1 ≤ lo ∧ hi ≤ (xs.length : Int)) →
      result = (.error .bounds, initial))

theorem DeleteatRangeSpecReasonable_weaken :
    layer4.DeleteatRangeSpec → DeleteatRangeSpecReasonable := by
  intro h α layout ops hops xs r initial _ _ _ _ _ hv hc hn hr
  apply h α layout ops hops xs r initial hv hc hn hr

open layer4 JuliaLean.Proofs.base.range in
private theorem reasonableRangeLength (ops : BigIntegerOps) (hops : ops.Lawful)
    (r : IntegerUnitRange) (hlo : ReasonableInt r.first.val)
    (hhi : ReasonableInt r.lastValue) (hle : r.first.val ≤ r.lastValue) :
    ∃ count, r.length ops = .ok count ∧ count.val = r.lastValue - r.first.val + 1 := by
  cases r with
  | big lo hi =>
    exact ⟨.big (hi - lo + 1), by simp only [IntegerUnitRange.length, hops.2.1, hops.2.2.1], rfl⟩
  | bit t r =>
    obtain ⟨a, b⟩ := r
    change a.val.natAbs ≤ 2147483648 at hlo
    change b.val.natAbs ≤ 2147483648 at hhi
    change a.val ≤ b.val at hle
    have hm : (4294967297 : Int) ≤ (lenTy t).max := by cases t <;> decide
    have hc : cnt a.val b.val ≤ (lenTy t).max := by
      rw [cnt, if_pos hle]
      omega
    obtain ⟨count, hcount, hval⟩ := lengthUnit_fits a b hc
    rw [unitStop, dif_pos hle] at hcount
    exact ⟨.bit _ count, by simp only [IntegerUnitRange.length, hcount],
      by
        change count.val = b.val - a.val + 1
        simpa only [cnt, if_pos hle] using hval⟩

open layer4 in
theorem DeleteatRangeSpecReasonable_proven : DeleteatRangeSpecReasonable := by
  intro α layout ops hops xs r initial _ _ _ hlo hhi hv hc hn _
  dsimp only
  have hb : r.first.isBool = false := by cases r <;> rfl
  have hempty : r.isempty = decide (r.lastValue < r.first.val) := by cases r <;> rfl
  have hfit : r.first.fits := by
    change r.first.val.natAbs ≤ 2147483648 at hlo
    change -9223372036854775808 ≤ r.first.val ∧ r.first.val ≤ 9223372036854775807
    omega
  have hsmall : ((initial.contents 0).length : Int) < 2 ^ 62 := by rw [hc]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    simp only [deleteatRange, hb, hempty, h, decide_true, Bool.not_true,
      Bool.false_eq_true, ite_false, stateExcept_bind, stateExcept_pure]
  · intro h ⟨e, he⟩
    obtain ⟨count, hcount, _⟩ := reasonableRangeLength ops hops r hlo hhi h
    rw [hcount] at he
    cases he
  · intro _ _ h
    exact (h hfit).elim
  · intro h hi hj
    obtain ⟨count, hcount, hval⟩ := reasonableRangeLength ops hops r hlo hhi h
    obtain ⟨next, hrun, hvalid, hslots, _⟩ :=
      (solArrayGrow.deleteatWindowSpec α layout ops hops initial 0 r.first count hv hsmall).2.2.2
        (by omega) hi (by rw [hc]; omega) (by rw [hc]; omega)
    have hnot : ¬ r.lastValue < r.first.val := by omega
    have hdrop : r.first.val - 1 + count.val = r.lastValue := by omega
    rw [hc, hdrop] at hslots
    simp only [deleteatRange, hb, hempty, hnot, decide_false, Bool.not_false,
      Bool.false_eq_true, ite_false, if_true, hcount, stateExcept_bind, stateExceptLift_run,
      stateExcept_pure, hrun]
    exact ⟨True.intro, hvalid, hslots⟩
  · intro h _ _ hbad
    obtain ⟨count, hcount, hval⟩ := reasonableRangeLength ops hops r hlo hhi h
    have hnot : ¬ r.lastValue < r.first.val := by omega
    have hout : r.first.val < 1 ∨ (initial.contents 0).length < r.first.val ∨
        (initial.contents 0).length + 1 - r.first.val < count.val := by
      rw [hc]
      omega
    have hrun := (solArrayGrow.deleteatWindowSpec α layout ops hops initial 0 r.first count hv hsmall).2.2.1
      hfit (by omega) hout
    simp only [deleteatRange, hb, hempty, hnot, decide_false, Bool.not_false,
      Bool.false_eq_true, ite_false, if_true, hcount, stateExcept_bind, stateExceptLift_run,
      stateExcept_pure, hrun]

private def deleteatIndexReasonable : Prop :=
  ∀ (α : Type) (layout : MemoryLayoutMetadata) (t : IntTy) (s : MutableMemory α)
      (handle : Nat) (i : JInt t),
    reasonableMetadata layout → reasonableMemory s → reasonableNat handle → ReasonableJInt i →
    s.validVector handle →
    let xs := s.contents handle
    (xs.length : Int) < 2 ^ 62 →
    let run := (deleteatIndex (fun _ => false) (fun _ _ => pure ())
      (deleteatWindow (m := MutationM α) lengthToInt mutableLength Subtype.val (· + ·) (· - ·)
        (fun a b => decide (a ≤ b)) (· - ·) mutableCopy mutableCopy
        (deletebeg (mutableStorage layout) pure) (deleteend (mutableStorage layout) pure)) handle i).run s
    (¬ (IntTy.i64.min ≤ i.val ∧ i.val ≤ IntTy.i64.max) → run = (.error .inexact, s)) ∧
    (IntTy.i64.min ≤ i.val → i.val ≤ IntTy.i64.max → (i.val < 1 ∨ xs.length < i.val) →
      run = (.error .bounds, s)) ∧
    (1 ≤ i.val → i.val ≤ xs.length →
      ∃ next, run = (.ok handle, next) ∧ next.validVector handle ∧
        next.contents handle = xs.eraseIdx (i.val - 1).toNat)

private def emptyReasonable : Prop :=
  ∀ (α : Type) (layout : MemoryLayoutMetadata) (s : MutableMemory α) (handle : Nat),
    reasonableMetadata layout → reasonableMemory s → reasonableNat handle → s.validVector handle →
    ∃ next, (empty mutableLength (deleteend (mutableStorage layout) pure) handle).run s = (.ok handle, next) ∧
      next.contents handle = [] ∧ next.validVector handle

def DeleteIndexRangeContentsReasonable : Prop :=
  deleteatIndexReasonable ∧ DeleteatRangeSpecReasonable ∧ emptyReasonable

theorem DeleteIndexRangeContentsReasonable_weaken :
    LegacyRetired.DeleteIndexRangeContents → DeleteIndexRangeContentsReasonable := by
  intro h
  constructor
  · intro α layout t s handle i _ _ _ _ hv xs hn
    apply h.1 α layout t s handle i hv hn
  · constructor
    · intro α layout ops hops xs r initial _ _ _ _ _ hv hc hn hr
      apply h.2.1 α layout ops hops xs r initial hv hc hn hr
    · intro α layout s handle _ _ _ hv
      apply h.2.2 α layout s handle hv

theorem DeleteIndexRangeContentsReasonable_proven : DeleteIndexRangeContentsReasonable := by
  refine ⟨?_, DeleteatRangeSpecReasonable_proven, ?_⟩
  · intro α layout t s handle i _ _ _ _ hv xs hn
    exact deleteatIndexSpec α layout t s handle i hv hn
  · intro α layout s handle _ _ _ hv
    exact emptySpec α layout s handle hv

open layer4 layer7 in
def NativeAxisFilterBangSpecReasonable : Prop :=
  ∀ (K : Type) (layout : DictLayout) (f : K → Except Error (Option Bool)),
    reasonableMetadata (MemoryLayoutMetadata.ofRuntime layout) →
    let claim := fun (σ : Type) (V : VectorOps σ K) (contents : σ → List (Option K))
        (valid : σ → Prop) (s : σ) =>
      let run := setVecRunG (filterVector (fun x => liftV (baseLift (layer4.boolResult f x)))
        (⟨V⟩ : VectorOf σ K)) s
      (∀ xs : List K, contents s = xs.map some →
        (∀ bs, xs.mapM (layer4.boolResult f) = .ok bs → (∃ v, run.1 = .ok v) ∧ valid run.2 ∧
          contents run.2 = ((xs.zip bs).filter (·.2)).map (fun p => some p.1)) ∧
        (∀ error, xs.mapM (layer4.boolResult f) = .error error → run.1 = .error error)) ∧
      (∀ (pre : List K) rest, contents s = pre.map some ++ none :: rest →
        (∀ bs, pre.mapM (layer4.boolResult f) = .ok bs → run.1 = .error .undefinedReference) ∧
        (∀ error, pre.mapM (layer4.boolResult f) = .error error → run.1 = .error error))
    (∀ (s : MutableMemory K) (h : Nat), reasonableMemory s → reasonableNat h →
      s.validVector h → vectorMemory s h (LiveVectorLayout layout) →
      claim (MutableMemory K) (storeVectorOps (MemoryLayoutMetadata.ofRuntime layout) h)
        (fun s => s.contents h) (fun s => s.validVector h) s) ∧
    (∀ (σ : Type) (U : UserVector σ K), SupportsFilter U → ∀ s, UserAxes U s →
      ReasonableJInt (U.first s) → reasonableNat (U.slots s).length →
      ReasonableInt ((U.first s).val + (U.slots s).length - 1) →
      claim σ (userVectorOps U) U.slots (fun _ => True) s)

theorem NativeAxisFilterBangSpecReasonable_weaken :
    layer7.NativeAxisFilterBangSpec → NativeAxisFilterBangSpecReasonable := by
  intro h K layout f _ claim
  constructor
  · intro s handle _ _ hv hm
    apply (h K layout f).1 s handle hv hm
  · intro σ U hs s ha _ _ _
    apply (h K layout f).2 σ U hs s ha

section NativeAxisFilterBangReasonableProof

set_option maxRecDepth 8192

open JuliaLean.Derived.Topic5.Group3
open JuliaLean.Proofs.base.array.solArrayGrow (vecAt_length_int)
open layer4 layer7

private theorem nextIntIndex_eq (i : I) : layer7.nextIntIndex i = .ok (i + one) := by
  have hi : IntTy.i64.min ≤ i.val ∧ i.val ≤ IntTy.i64.max := i.property
  have h1 : JuliaLean.base.abstractarray.int 1 = one := by decide
  unfold layer7.nextIntIndex JuliaLean.base.abstractarray.nextind
  simp only [JuliaLean.base.int.convert, JInt.convert, dif_pos hi,
    JuliaLean.base.abstractarray.liftJulia, Except.mapError, bind, Except.bind,
    pure, Except.pure, h1]

attribute [local irreducible] JInt.wrap wrapInt

private theorem filterVector_eq_vecFilterBangG {σ K : Type}
    (pred : K → SetVecG σ K Bool) (v : VectorOf σ K) :
    layer7.filterVector pred v = vecFilterBangG pred v := by
  unfold layer7.filterVector vecFilterBangG
  congr 1
  funext _ index
  rw [nextIntIndex_eq index]
  rfl

private def filterIndices (first : I) (start count : Nat) : List I :=
  (List.range count).map (fun m => JInt.wrap .i64 (first.val + ((start + m : Nat) : Int)))

private theorem filterIndices_zero (first : I) (start : Nat) :
    filterIndices first start 0 = [] := rfl

private theorem filterIndices_succ (first : I) (start count : Nat) :
    filterIndices first start (count + 1) =
      JInt.wrap .i64 (first.val + (start : Int)) :: filterIndices first (start + 1) count := by
  unfold filterIndices
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro m _
  apply congrArg (JInt.wrap .i64)
  omega

private theorem filterIndices_add (first : I) (start a b : Nat) :
    filterIndices first start (a + b) =
      filterIndices first start a ++ filterIndices first (start + a) b := by
  induction a generalizing start with
  | zero => simp [filterIndices]
  | succ a ih =>
    rw [Nat.succ_add, filterIndices_succ, filterIndices_succ, List.cons_append, ih (start + 1)]
    rw [show start + 1 + a = start + (a + 1) by omega]

private theorem intRange_eq_filterIndices (first : I) (len : Nat)
    (hfirst : first.val.natAbs ≤ 2 ^ 31) (hlen : len ≤ 2 ^ 31) :
    intRange first (JInt.wrap .i64 (first.val + (len : Int) - 1)) =
      filterIndices first 0 len := by
  have hlast : (JInt.wrap .i64 (first.val + (len : Int) - 1)).val =
      first.val + (len : Int) - 1 := ival_wrap _ (by omega)
  unfold intRange filterIndices
  rw [hlast, show (first.val + (len : Int) - 1 - first.val + 1).toNat = len by omega]
  apply List.map_congr_left
  intro m _
  simp

private theorem list_getElem?_of_drop_cons {α : Type} {xs rest : List α} {p : Nat} {x : α}
    (h : xs.drop p = x :: rest) : xs[p]? = some x := by
  have h0 := congrArg (fun l : List α => l[0]?) h
  simpa only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] using h0

private theorem list_drop_succ_of_drop_cons {α : Type} {xs rest : List α} {p : Nat} {x : α}
    (h : xs.drop p = x :: rest) : xs.drop (p + 1) = rest := by
  rw [← List.drop_drop, h]
  rfl

private theorem list_drop_set_lt {α : Type} (xs : List α) (k p : Nat) (v : α) (h : k < p) :
    (xs.set k v).drop p = xs.drop p := by
  induction xs generalizing k p with
  | nil => simp
  | cons a as ih =>
    cases p with
    | zero => omega
    | succ p =>
      cases k with
      | zero => simp
      | succ k => simp [ih k p (by omega)]

private theorem list_take_set_ge {α : Type} (xs : List α) (k n : Nat) (v : α) (h : n ≤ k) :
    (xs.set k v).take n = xs.take n := by
  induction xs generalizing k n with
  | nil => simp
  | cons a as ih =>
    cases n with
    | zero => simp
    | succ n =>
      cases k with
      | zero => omega
      | succ k => simp [ih k n (by omega)]

private theorem list_take_succ_set {α : Type} (xs : List α) (k : Nat) (v : α)
    (h : k < xs.length) :
    (xs.set k v).take (k + 1) = xs.take k ++ [v] := by
  induction xs generalizing k with
  | nil => simp at h
  | cons a as ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append]
      exact congrArg (a :: ·) (ih k (by simp at h; omega))

private theorem mapM_ok_nil {α β : Type} (g : α → Except Error β) (bs : List β)
    (h : ([] : List α).mapM g = .ok bs) : bs = [] := by
  simpa [List.mapM_nil, pure, Except.pure] using h.symm

private theorem mapM_ok_cons {α β : Type} (g : α → Except Error β) (x : α) (xs : List α)
    (bs : List β) (h : (x :: xs).mapM g = .ok bs) :
    ∃ b bs', g x = .ok b ∧ xs.mapM g = .ok bs' ∧ bs = b :: bs' := by
  cases hx : g x with
  | error e => simp [List.mapM_cons, hx, bind, Except.bind] at h
  | ok b =>
    cases hxs : xs.mapM g with
    | error e => simp [List.mapM_cons, hx, hxs, bind, Except.bind] at h
    | ok bs' =>
      have hbs : b :: bs' = bs := by
        simpa [List.mapM_cons, hx, hxs, bind, Except.bind, pure, Except.pure] using h
      exact ⟨b, bs', rfl, rfl, hbs.symm⟩

private theorem mapM_err_cons {α β : Type} (g : α → Except Error β) (x : α) (xs : List α)
    (e : Error) (h : (x :: xs).mapM g = .error e) :
    g x = .error e ∨ ∃ b, g x = .ok b ∧ xs.mapM g = .error e := by
  cases hx : g x with
  | error e' =>
    have he : e' = e := by simpa [List.mapM_cons, hx, bind, Except.bind] using h
    exact Or.inl (by rw [he])
  | ok b =>
    cases hxs : xs.mapM g with
    | error e' =>
      have he : e' = e := by simpa [List.mapM_cons, hx, hxs, bind, Except.bind] using h
      exact Or.inr ⟨b, rfl, by rw [he]⟩
    | ok bs' =>
      simp [List.mapM_cons, hx, hxs, bind, Except.bind, pure, Except.pure] at h

private structure FilterModel (σ K : Type) where
  V : VectorOps σ K
  contents : σ → List (Option K)
  valid : σ → Prop
  finalValid : σ → Prop
  hfinal : ∀ s, valid s → finalValid s
  first : I
  len : Nat
  hfirstBound : first.val.natAbs ≤ 2 ^ 31
  hlenBound : len ≤ 2 ^ 31
  hfirst : ∀ s, valid s → V.firstindex.run s = (.ok first, s)
  hlast : ∀ s, valid s → V.lastindex.run s = (.ok (JInt.wrap .i64 (first.val + (len : Int) - 1)), s)
  hget : ∀ s, valid s → ∀ k : Nat, k < len →
    (V.getAt (JInt.wrap .i64 (first.val + (k : Int)))).run s =
      (match (contents s)[k]? with | some (some x) => .ok x | _ => .error .undefinedReference, s)
  hset : ∀ s, valid s → ∀ (x : K) (k : Nat), k < len →
    ∃ s', (V.setAt x (JInt.wrap .i64 (first.val + (k : Int)))).run s = (.ok (), s') ∧
      valid s' ∧ contents s' = (contents s).set k (some x)
  hshrink : ∀ s q, valid s → (contents s).length = len → ∀ k : Nat, k < len →
    ∃ q' s', ((filterFinish ⟨V⟩ (JInt.wrap .i64 (first.val + (k : Int)))).run q).run s =
      (.ok (⟨V⟩, q'), s') ∧ finalValid s' ∧ contents s' = (contents s).take k

private theorem filterModel_loop_ok {σ K : Type} (M : FilterModel σ K)
    (f : K → Except Error (Option Bool)) :
    ∀ (xs : List K) (bs : List Bool) (tail : List (Option K)) (s : σ)
      (q : JuliaLean.base.set.SetModel K) (p : Nat) (kept : List K),
      M.valid s → (M.contents s).length = M.len →
      p + xs.length ≤ M.len → kept.length ≤ p →
      (M.contents s).take kept.length = kept.map some →
      (M.contents s).drop p = xs.map some ++ tail →
      xs.mapM (layer4.boolResult f) = .ok bs →
      let out := kept ++ ((xs.zip bs).filter (·.2)).map Prod.fst
      ∃ s',
        ((forIn (filterIndices M.first p xs.length)
          (JInt.wrap .i64 (M.first.val + (kept.length : Int)))
          (filterIndexStep ⟨M.V⟩ f)).run q).run s =
          (.ok (JInt.wrap .i64 (M.first.val + (out.length : Int)), q), s') ∧
        M.valid s' ∧ (M.contents s').length = M.len ∧
        (M.contents s').take out.length = out.map some ∧
        (M.contents s').drop (p + xs.length) = tail := by
  intro xs
  induction xs with
  | nil =>
    intro bs tail s q p kept hv hlen _ _ htake hdrop hmap
    have hbs := mapM_ok_nil _ bs hmap
    subst hbs
    refine ⟨s, ?_, hv, hlen, ?_, ?_⟩
    · simp only [List.length_nil, filterIndices_zero, filterIndexLoopFold, List.foldlM_nil,
        filterPureRun, List.zip_nil_left, List.filter_nil, List.map_nil, List.append_nil]
    · simpa using htake
    · simpa using hdrop
  | cons x xs ih =>
    intro bs tail s q p kept hv hlen hbound hkp htake hdrop hmap
    obtain ⟨b, bs', hfx, hxs, rfl⟩ := mapM_ok_cons _ x xs bs hmap
    have hp : p < M.len := by simp only [List.length_cons] at hbound; omega
    have hk : kept.length < M.len := by omega
    have hdrop' : (M.contents s).drop p = some x :: (xs.map some ++ tail) := by
      simpa [List.map_cons, List.cons_append] using hdrop
    have hgetSlot : (M.contents s)[p]? = some (some x) := list_getElem?_of_drop_cons hdrop'
    have hread : (M.V.getAt (JInt.wrap .i64 (M.first.val + (p : Int)))).run s = (.ok x, s) := by
      rw [M.hget s hv p hp, hgetSlot]
    obtain ⟨s1, hwrite, hv1, hc1⟩ := M.hset s hv x kept.length hk
    have hlen1 : (M.contents s1).length = M.len := by rw [hc1, List.length_set, hlen]
    have hdrop1 : (M.contents s1).drop (p + 1) = xs.map some ++ tail := by
      rw [hc1, list_drop_set_lt _ _ _ _ (by omega)]
      exact list_drop_succ_of_drop_cons hdrop'
    have hcursor : ((filterIndexCursor ⟨M.V⟩ f (JInt.wrap .i64 (M.first.val + (p : Int)))
        (JInt.wrap .i64 (M.first.val + (kept.length : Int)))).run q).run s =
        (.ok (if b then JInt.wrap .i64 (M.first.val + (kept.length : Int)) + one
          else JInt.wrap .i64 (M.first.val + (kept.length : Int)), q), s1) := by
      simp only [filterIndexCursor, filterBindRun, filterLiftRun, hread, hwrite, Except.map,
        filterBaseLiftRun, hfx, filterPureRun]
    have hplus : JInt.wrap .i64 (M.first.val + (kept.length : Int)) + one =
        JInt.wrap .i64 (M.first.val + ((kept.length + 1 : Nat) : Int)) := by
      have hf := M.hfirstBound
      have hl := M.hlenBound
      have hcur : (JInt.wrap .i64 (M.first.val + (kept.length : Int))).val =
          M.first.val + (kept.length : Int) := ival_wrap _ (by omega)
      have hadd : (JInt.wrap .i64 (M.first.val + (kept.length : Int)) + one).val =
          M.first.val + (kept.length : Int) + 1 := by
        rw [ival_add_one _ (by rw [hcur]; omega), hcur]
      have hnext : (JInt.wrap .i64 (M.first.val + ((kept.length + 1 : Nat) : Int))).val =
          M.first.val + (kept.length : Int) + 1 := by
        rw [ival_wrap _ (by omega)]
        omega
      exact Subtype.ext (hadd.trans hnext.symm)
    cases b with
    | false =>
      have htake1 : (M.contents s1).take kept.length = kept.map some := by
        rw [hc1, list_take_set_ge _ _ _ _ (Nat.le_refl _), htake]
      obtain ⟨s', hrun, hv', hlen', htake', hdrop'⟩ :=
        ih bs' tail s1 q (p + 1) kept hv1 hlen1
          (by simp only [List.length_cons] at hbound; omega) (by omega) htake1 hdrop1 hxs
      refine ⟨s', ?_, hv', hlen', ?_, ?_⟩
      · simp only [List.length_cons, filterIndices_succ, filterIndexLoopFold, List.foldlM_cons,
          filterBindRun, hcursor, Bool.false_eq_true, ite_false]
        simpa [filterIndexLoopFold, List.zip_cons_cons, List.filter_cons] using hrun
      · simpa [List.zip_cons_cons, List.filter_cons] using htake'
      · simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hdrop'
    | true =>
      have htake1 : (M.contents s1).take (kept ++ [x]).length = (kept ++ [x]).map some := by
        have hklt : kept.length < (M.contents s).length := by omega
        simp only [List.length_append, List.length_singleton, List.map_append, List.map_singleton]
        rw [hc1, list_take_succ_set _ _ _ hklt, htake]
      obtain ⟨s', hrun, hv', hlen', htake', hdrop'⟩ :=
        ih bs' tail s1 q (p + 1) (kept ++ [x]) hv1 hlen1
          (by simp only [List.length_cons] at hbound; omega)
          (by simp only [List.length_append, List.length_singleton]; omega)
          htake1 hdrop1 hxs
      have hkeptLen : (kept ++ [x]).length = kept.length + 1 := by simp
      have houtEq : (kept ++ [x]) ++ ((xs.zip bs').filter (·.2)).map Prod.fst =
          kept ++ (((x :: xs).zip (true :: bs')).filter (·.2)).map Prod.fst := by
        simp [List.zip_cons_cons, List.filter_cons, List.append_assoc]
      refine ⟨s', ?_, hv', hlen', ?_, ?_⟩
      · simp only [List.length_cons, filterIndices_succ, filterIndexLoopFold, List.foldlM_cons,
          filterBindRun, hcursor, ite_true, hplus]
        rw [← hkeptLen]
        simpa only [filterIndexLoopFold, houtEq] using hrun
      · simpa only [houtEq] using htake'
      · simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hdrop'

private theorem filterModel_loop_err {σ K : Type} (M : FilterModel σ K)
    (f : K → Except Error (Option Bool)) :
    ∀ (xs : List K) (tail : List (Option K)) (restKeys : List I) (s : σ)
      (q : JuliaLean.base.set.SetModel K) (p : Nat) (kept : List K) (e : Error),
      M.valid s → (M.contents s).length = M.len →
      p + xs.length ≤ M.len → kept.length ≤ p →
      (M.contents s).take kept.length = kept.map some →
      (M.contents s).drop p = xs.map some ++ tail →
      xs.mapM (layer4.boolResult f) = .error e →
      (((forIn (filterIndices M.first p xs.length ++ restKeys)
        (JInt.wrap .i64 (M.first.val + (kept.length : Int)))
        (filterIndexStep ⟨M.V⟩ f)).run q).run s).1 = .error e := by
  intro xs
  induction xs with
  | nil =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ hmap
    simp [List.mapM_nil, pure, Except.pure] at hmap
  | cons x xs ih =>
    intro tail restKeys s q p kept e hv hlen hbound hkp htake hdrop hmap
    have hp : p < M.len := by simp only [List.length_cons] at hbound; omega
    have hk : kept.length < M.len := by omega
    have hdrop' : (M.contents s).drop p = some x :: (xs.map some ++ tail) := by
      simpa [List.map_cons, List.cons_append] using hdrop
    have hgetSlot : (M.contents s)[p]? = some (some x) := list_getElem?_of_drop_cons hdrop'
    have hread : (M.V.getAt (JInt.wrap .i64 (M.first.val + (p : Int)))).run s = (.ok x, s) := by
      rw [M.hget s hv p hp, hgetSlot]
    obtain ⟨s1, hwrite, hv1, hc1⟩ := M.hset s hv x kept.length hk
    rcases mapM_err_cons _ x xs e hmap with hfx | ⟨b, hfx, hxs⟩
    · simp only [List.length_cons, filterIndices_succ, List.cons_append]
      rw [filterIndexLoopPredicateError ⟨M.V⟩ f _ _ _ q s s s1 x e hread hwrite hfx]
    · have hlen1 : (M.contents s1).length = M.len := by rw [hc1, List.length_set, hlen]
      have hdrop1 : (M.contents s1).drop (p + 1) = xs.map some ++ tail := by
        rw [hc1, list_drop_set_lt _ _ _ _ (by omega)]
        exact list_drop_succ_of_drop_cons hdrop'
      have hcursor : ((filterIndexCursor ⟨M.V⟩ f (JInt.wrap .i64 (M.first.val + (p : Int)))
          (JInt.wrap .i64 (M.first.val + (kept.length : Int)))).run q).run s =
          (.ok (if b then JInt.wrap .i64 (M.first.val + (kept.length : Int)) + one
            else JInt.wrap .i64 (M.first.val + (kept.length : Int)), q), s1) := by
        simp only [filterIndexCursor, filterBindRun, filterLiftRun, hread, hwrite, Except.map,
          filterBaseLiftRun, hfx, filterPureRun]
      have hplus : JInt.wrap .i64 (M.first.val + (kept.length : Int)) + one =
          JInt.wrap .i64 (M.first.val + ((kept.length + 1 : Nat) : Int)) := by
        have hf := M.hfirstBound
        have hl := M.hlenBound
        have hcur : (JInt.wrap .i64 (M.first.val + (kept.length : Int))).val =
            M.first.val + (kept.length : Int) := ival_wrap _ (by omega)
        have hadd : (JInt.wrap .i64 (M.first.val + (kept.length : Int)) + one).val =
            M.first.val + (kept.length : Int) + 1 := by
          rw [ival_add_one _ (by rw [hcur]; omega), hcur]
        have hnext : (JInt.wrap .i64 (M.first.val + ((kept.length + 1 : Nat) : Int))).val =
            M.first.val + (kept.length : Int) + 1 := by
          rw [ival_wrap _ (by omega)]
          omega
        exact Subtype.ext (hadd.trans hnext.symm)
      cases b with
      | false =>
        have htake1 : (M.contents s1).take kept.length = kept.map some := by
          rw [hc1, list_take_set_ge _ _ _ _ (Nat.le_refl _), htake]
        have hih := ih tail restKeys s1 q (p + 1) kept e hv1 hlen1
          (by simp only [List.length_cons] at hbound; omega) (by omega) htake1 hdrop1 hxs
        simp only [List.length_cons, filterIndices_succ, List.cons_append, filterIndexLoopFold,
          List.foldlM_cons, filterBindRun, hcursor, Bool.false_eq_true, ite_false]
        simpa only [filterIndexLoopFold] using hih
      | true =>
        have htake1 : (M.contents s1).take (kept ++ [x]).length = (kept ++ [x]).map some := by
          have hklt : kept.length < (M.contents s).length := by omega
          simp only [List.length_append, List.length_singleton, List.map_append, List.map_singleton]
          rw [hc1, list_take_succ_set _ _ _ hklt, htake]
        have hih := ih tail restKeys s1 q (p + 1) (kept ++ [x]) e hv1 hlen1
          (by simp only [List.length_cons] at hbound; omega)
          (by simp only [List.length_append, List.length_singleton]; omega)
          htake1 hdrop1 hxs
        have hkeptLen : (kept ++ [x]).length = kept.length + 1 := by simp
        simp only [List.length_cons, filterIndices_succ, List.cons_append, filterIndexLoopFold,
          List.foldlM_cons, filterBindRun, hcursor, ite_true, hplus]
        rw [← hkeptLen]
        simpa only [filterIndexLoopFold] using hih

private theorem filterModel_claim {σ K : Type} (M : FilterModel σ K)
    (f : K → Except Error (Option Bool)) (s : σ)
    (hv : M.valid s) (hlen : (M.contents s).length = M.len) :
    let run := setVecRunG (layer7.filterVector (fun x => liftV (baseLift (layer4.boolResult f x)))
      (⟨M.V⟩ : VectorOf σ K)) s
    (∀ xs : List K, M.contents s = xs.map some →
      (∀ bs, xs.mapM (layer4.boolResult f) = .ok bs → (∃ v, run.1 = .ok v) ∧ M.finalValid run.2 ∧
        M.contents run.2 = ((xs.zip bs).filter (·.2)).map (fun p => some p.1)) ∧
      (∀ error, xs.mapM (layer4.boolResult f) = .error error → run.1 = .error error)) ∧
    (∀ (pre : List K) rest, M.contents s = pre.map some ++ none :: rest →
      (∀ bs, pre.mapM (layer4.boolResult f) = .ok bs → run.1 = .error .undefinedReference) ∧
      (∀ error, pre.mapM (layer4.boolResult f) = .error error → run.1 = .error error)) := by
  dsimp only
  rw [filterVector_eq_vecFilterBangG]
  have hf := M.hfirst s hv
  have hl := M.hlast s hv
  have hrange : intRange M.first (JInt.wrap .i64 (M.first.val + (M.len : Int) - 1)) =
      filterIndices M.first 0 M.len :=
    intRange_eq_filterIndices M.first M.len M.hfirstBound M.hlenBound
  have hf0 : JInt.wrap .i64 (M.first.val + (([] : List K).length : Int)) = M.first := by
    apply Subtype.ext
    rw [ival_wrap _ (by have := M.hfirstBound; simp only [List.length_nil]; omega)]
    simp
  constructor
  · intro xs hxs
    have hxlen : xs.length = M.len := by
      have := congrArg List.length hxs
      simpa only [hlen, List.length_map] using this.symm
    constructor
    · intro bs hbs
      obtain ⟨s1, hloop, hv1, hlen1, htake1, _⟩ :=
        filterModel_loop_ok M f xs bs [] s (JuliaLean.base.set.setConstructorEmpty (K := K) 0) 0 []
          hv hlen (by omega) (by simp only [List.length_nil]; omega) (by simp) (by simpa using hxs) hbs
      let out := ((xs.zip bs).filter (·.2)).map Prod.fst
      have houtMap : out.map some = ((xs.zip bs).filter (·.2)).map (fun p => some p.1) := by
        simp [out, List.map_map, Function.comp]
      have houtLe : out.length ≤ M.len := by
        have hfilt : ((xs.zip bs).filter (·.2)).length ≤ (xs.zip bs).length :=
          List.length_filter_le _ _
        have hzip : (xs.zip bs).length ≤ xs.length := by
          rw [List.length_zip]
          exact Nat.min_le_left _ _
        have : out.length = ((xs.zip bs).filter (·.2)).length := by simp [out]
        omega
      rw [hf0, hxlen, List.nil_append] at hloop
      rw [List.nil_append] at htake1
      have hloop' : ((forIn (filterIndices M.first 0 M.len) M.first (filterIndexStep ⟨M.V⟩ f)).run
          (JuliaLean.base.set.setConstructorEmpty (K := K) 0)).run s =
          (.ok (JInt.wrap .i64 (M.first.val + (out.length : Int)),
            JuliaLean.base.set.setConstructorEmpty (K := K) 0), s1) := hloop
      by_cases hlt : out.length < M.len
      · obtain ⟨q', s2, hfin, hv2, hc2⟩ :=
          M.hshrink s1 (JuliaLean.base.set.setConstructorEmpty (K := K) 0) hv1 hlen1 out.length hlt
        have hrun : setVecRunG (vecFilterBangG (fun x => liftV (baseLift (layer4.boolResult f x)))
            (⟨M.V⟩ : VectorOf σ K)) s = (.ok ⟨M.V⟩, s2) := by
          unfold setVecRunG
          rw [filterVectorExpand]
          simp only [filterBindRun, filterLiftRun, hf, hl, Except.map, hrange, hloop', hfin]
        rw [hrun]
        refine ⟨⟨⟨M.V⟩, rfl⟩, hv2, ?_⟩
        rw [hc2, ← houtMap]
        exact htake1
      · have heq : out.length = M.len := by omega
        have hl1 := M.hlast s1 hv1
        have hgt : JInt.wrap .i64 (M.first.val + (out.length : Int)) >
            JInt.wrap .i64 (M.first.val + (M.len : Int) - 1) := by
          have hb1 := M.hfirstBound
          have hb2 := M.hlenBound
          change (JInt.wrap .i64 (M.first.val + (M.len : Int) - 1)).val <
            (JInt.wrap .i64 (M.first.val + (out.length : Int))).val
          rw [ival_wrap _ (by omega), ival_wrap _ (by omega)]
          omega
        have hfin : ((filterFinish (⟨M.V⟩ : VectorOf σ K)
            (JInt.wrap .i64 (M.first.val + (out.length : Int)))).run
            (JuliaLean.base.set.setConstructorEmpty (K := K) 0)).run s1 =
            (.ok (⟨M.V⟩, JuliaLean.base.set.setConstructorEmpty (K := K) 0), s1) := by
          simp only [filterFinish, filterBindRun, filterLiftRun, hl1, Except.map, hgt, ite_true,
            filterPureRun]
        have hrun : setVecRunG (vecFilterBangG (fun x => liftV (baseLift (layer4.boolResult f x)))
            (⟨M.V⟩ : VectorOf σ K)) s = (.ok ⟨M.V⟩, s1) := by
          unfold setVecRunG
          rw [filterVectorExpand]
          simp only [filterBindRun, filterLiftRun, hf, hl, Except.map, hrange, hloop', hfin]
        rw [hrun]
        refine ⟨⟨⟨M.V⟩, rfl⟩, M.hfinal s1 hv1, ?_⟩
        have htakeAll : (M.contents s1).take out.length = M.contents s1 := by
          rw [heq, ← hlen1, List.take_length]
        rw [← htakeAll, ← houtMap]
        exact htake1
    · intro err herr
      have hloop := filterModel_loop_err M f xs [] [] s
        (JuliaLean.base.set.setConstructorEmpty (K := K) 0) 0 [] err
        hv hlen (by omega) (by simp only [List.length_nil]; omega) (by simp) (by simpa using hxs) herr
      rw [hf0, hxlen, List.append_nil] at hloop
      have herrRun : ((forIn (intRange M.first (JInt.wrap .i64 (M.first.val + (M.len : Int) - 1)))
          M.first (filterIndexStep ⟨M.V⟩ f)).run
          (JuliaLean.base.set.setConstructorEmpty (K := K) 0)).run s =
          (.error err, (((forIn (filterIndices M.first 0 M.len) M.first
            (filterIndexStep ⟨M.V⟩ f)).run
            (JuliaLean.base.set.setConstructorEmpty (K := K) 0)).run s).2) := by
        rw [hrange]
        exact Prod.ext hloop rfl
      rw [filterVectorLoopError ⟨M.V⟩ f M.first _ s _ err hf hl herrRun]
  · intro pre rest hpre
    have hmlen : M.len = pre.length + (rest.length + 1) := by
      have := congrArg List.length hpre
      simpa only [hlen, List.length_append, List.length_map, List.length_cons] using this
    constructor
    · intro bs hbs
      obtain ⟨s1, hloop, hv1, _, _, hdrop1⟩ :=
        filterModel_loop_ok M f pre bs (none :: rest) s
          (JuliaLean.base.set.setConstructorEmpty (K := K) 0) 0 []
          hv hlen (by omega) (by simp only [List.length_nil]; omega) (by simp) (by simpa using hpre) hbs
      rw [hf0] at hloop
      have hsplit : intRange M.first (JInt.wrap .i64 (M.first.val + (M.len : Int) - 1)) =
          filterIndices M.first 0 pre.length ++
            JInt.wrap .i64 (M.first.val + (pre.length : Int)) ::
              filterIndices M.first (pre.length + 1) rest.length := by
        rw [hrange, hmlen, filterIndices_add, Nat.zero_add, filterIndices_succ]
      have hnone : (M.contents s1)[pre.length]? = some none :=
        list_getElem?_of_drop_cons (by simpa using hdrop1)
      have hread : (M.V.getAt (JInt.wrap .i64 (M.first.val + (pre.length : Int)))).run s1 =
          (.error .undefinedReference, s1) := by
        rw [M.hget s1 hv1 pre.length (by omega), hnone]
      rw [filterVectorPrefixReadError ⟨M.V⟩ f _ _ M.first _ _ _ _ s s1 s1 .undefinedReference
        hf hl hsplit hloop hread]
    · intro err herr
      have hloop := filterModel_loop_err M f pre (none :: rest)
        (filterIndices M.first pre.length (rest.length + 1)) s
        (JuliaLean.base.set.setConstructorEmpty (K := K) 0) 0 [] err
        hv hlen (by omega) (by simp only [List.length_nil]; omega) (by simp) (by simpa using hpre) herr
      rw [hf0] at hloop
      have hsplit : intRange M.first (JInt.wrap .i64 (M.first.val + (M.len : Int) - 1)) =
          filterIndices M.first 0 pre.length ++
            filterIndices M.first pre.length (rest.length + 1) := by
        rw [hrange, hmlen, filterIndices_add, Nat.zero_add]
      have herrRun : ((forIn (intRange M.first (JInt.wrap .i64 (M.first.val + (M.len : Int) - 1)))
          M.first (filterIndexStep ⟨M.V⟩ f)).run
          (JuliaLean.base.set.setConstructorEmpty (K := K) 0)).run s =
          (.error err, (((forIn (filterIndices M.first 0 pre.length ++
            filterIndices M.first pre.length (rest.length + 1)) M.first
            (filterIndexStep ⟨M.V⟩ f)).run
            (JuliaLean.base.set.setConstructorEmpty (K := K) 0)).run s).2) := by
        rw [hsplit]
        exact Prod.ext hloop rfl
      rw [filterVectorLoopError ⟨M.V⟩ f M.first _ s _ err hf hl herrRun]

private theorem memoryFits_of_live_lt (l : MemoryLayout) (cap k : Nat)
    (hlive : layer7.LiveVectorLayout l cap) (hk : k < cap) :
    memoryFits l k := by
  obtain ⟨hcap, hbytes, _⟩ := hlive
  refine ⟨by omega, ?_⟩
  let w := if l.isboxed then 8 else l.size
  let u := if l.isunion then 1 else 0
  have h1 : k * (if l.isboxed then 8 else l.size) + (if l.isunion then k else 0) = k * (w + u) := by
    by_cases hu : l.isunion = true <;> simp [w, u, hu, Nat.mul_add]
  have h2 : cap * (if l.isboxed then 8 else l.size) + (if l.isunion then cap else 0) = cap * (w + u) := by
    by_cases hu : l.isunion = true <;> simp [w, u, hu, Nat.mul_add]
  rw [h1]
  rw [h2] at hbytes
  by_cases hwu : w + u = 0
  · rw [hwu, Nat.mul_zero]
    have hgt : 1 < maxIntVal := by decide
    omega
  · have hle : (k + 1) * (w + u) ≤ cap * (w + u) := Nat.mul_le_mul_right (w + u) hk
    rw [Nat.add_mul, Nat.one_mul] at hle
    omega

private theorem filterFinish_vector {σ K : Type} (v : VectorOf σ K) (output last : I)
    (q : JuliaLean.base.set.SetModel K) (s s1 s2 : σ)
    (hvec : v.ops.isVector = true)
    (hlast : v.ops.lastindex.run s = (.ok last, s))
    (hnotgt : ¬ (output > last))
    (hres : (v.ops.resizeTo (output - one)).run s = (.ok (), s1))
    (hsh : (v.ops.sizehintTo (output - one)).run s1 = (.ok (), s2)) :
    ((filterFinish v output).run q).run s = (.ok (v, q), s2) := by
  simp only [filterFinish, filterBindRun, filterLiftRun, hlast, Except.map, hnotgt, ite_false,
    hvec, ite_true, hres, hsh, filterPureRun]

private theorem filterFinish_nonvector {σ K : Type} (v : VectorOf σ K) (output last : I)
    (q : JuliaLean.base.set.SetModel K) (s s' : σ)
    (hvec : v.ops.isVector = false)
    (hlast : v.ops.lastindex.run s = (.ok last, s))
    (hnotgt : ¬ (output > last))
    (hdel : (v.ops.deleteRange output last).run s = (.ok (), s')) :
    ((filterFinish v output).run q).run s = (.ok (v, q), s') := by
  simp only [filterFinish, filterBindRun, filterLiftRun, hlast, Except.map, hnotgt, ite_false,
    hvec, Bool.false_eq_true, hdel, filterPureRun]

private theorem storeFilter_shrink {K : Type} (layout : DictLayout) (h : Nat) (first : I)
    (hfirstVal : first.val = 1) (len : Nat)
    (hlenBound : len ≤ 2 ^ 31)
    (hfitAll : ∀ k : Nat, k < len → memoryFits (allocationSummary layout) k)
    (s : MutableMemory K) (q : JuliaLean.base.set.SetModel K)
    (hv : s.validVector h) (hlen : (s.contents h).length = len) (k : Nat) (hk : k < len) :
    ∃ q' s',
      ((filterFinish (⟨storeVectorOps (MemoryLayoutMetadata.ofRuntime layout) h⟩ :
          VectorOf (MutableMemory K) K)
        (JInt.wrap .i64 (first.val + (k : Int)))).run q).run s =
        (.ok (⟨storeVectorOps (MemoryLayoutMetadata.ofRuntime layout) h⟩, q'), s') ∧
      s'.validVector h ∧ s'.contents h = (s.contents h).take k := by
  obtain ⟨mem, off, n, slots, hvec⟩ := validVector_vecAt hv
  have hnval : n.val = len := by
    have := vecAt_length_int hvec
    omega
  let idx := JInt.wrap .i64 (first.val + (k : Int))
  let pred := idx - one
  have houtVal : idx.val = 1 + (k : Int) := by
    rw [ival_wrap _ (by rw [hfirstVal]; omega), hfirstVal]
  have hnotgt : ¬ (idx > n) := by
    change ¬ (n.val < idx.val)
    rw [houtVal]
    omega
  have hsubVal : pred.val = (k : Int) := by
    rw [ival_sub_one idx (by rw [houtVal]; omega), houtVal]
    omega
  have hsubEq : JInt.wrap .i64 pred.val = pred :=
    Subtype.ext (ival_wrap _ (by rw [hsubVal]; omega))
  have hnl : IntTy.i64.min ≤ pred.val ∧ pred.val ≤ IntTy.i64.max := pred.property
  have hresPlan : ∃ g, resizePlan layout (geometryOf s h) pred.val false = .ok g := by
    have hglen : ((geometryOf s h).length : Int) = n.val := by
      rw [opusGrowth.VecAt.geometry hvec]
      dsimp only
      have := hvec.2.2.2.1
      omega
    simp only [resizePlan, hglen, show ¬ n.val < pred.val by rw [hsubVal]; omega,
      ite_false, show ¬ pred.val < 0 by rw [hsubVal]; omega, Bool.false_eq_true]
    exact ⟨_, rfl⟩
  obtain ⟨gRes, hgRes⟩ := hresPlan
  have hresFollow := solArray.resize_native_follows layout hvec pred false
  obtain ⟨_, s1, hresRun0, _, hv1, hlen1, hpre1, _⟩ := hresFollow.2 gRes hgRes
  have hresRun : ((storeVectorOps (MemoryLayoutMetadata.ofRuntime layout) h).resizeTo pred).run s =
      (.ok (), s1) := by
    have hlti : @layer4.lengthToInt K .i64 = @JuliaLean.Proofs.base.array.lengthToInt K .i64 := rfl
    unfold storeVectorOps
    dsimp only
    rw [hlti, stateExcept_bind, resize_lengthToInt_run, if_pos hnl, hsubEq, hresRun0]
    rfl
  have htake1 : s1.contents h = (s.contents h).take k := by
    have hmin : (min n.val pred.val).toNat = k := by rw [hsubVal]; omega
    have hlen1' : (s1.contents h).length = k := by rw [hsubVal] at hlen1; omega
    have hp := hpre1 rfl
    rw [hmin, ← hlen1', List.take_length] at hp
    rw [← hlen1']
    simpa only [List.take_length] using hp
  obtain ⟨mem1, off1, n1, slots1, hvec1⟩ := validVector_vecAt hv1
  have hn1val : n1.val = (k : Int) := by
    have := vecAt_length_int hvec1
    omega
  have hshPlan : ∃ g, sizehintPlan layout (geometryOf s1 h) pred.val false true = .ok g := by
    have hslotGe : k ≤ slots1.length := by
      have := hvec1.2.2.1
      have := hvec1.2.2.2.2.1
      omega
    have hmaxEq : max pred.val.toNat n1.val.toNat = k := by rw [hsubVal]; omega
    rw [opusGrowth.VecAt.geometry hvec1]
    unfold sizehintPlan
    dsimp only
    rw [hmaxEq, if_pos hslotGe]
    by_cases hkeep : slots1.length - k ≤ slots1.length / 8
    · exact ⟨⟨slots1.length, off1.val.toNat, n1.val.toNat⟩, by
        simp only [Bool.not_true, Bool.false_or, hkeep, decide_true, ite_true]⟩
    · have hfits : memoryFits (allocationSummary layout) k := hfitAll k hk
      exact ⟨⟨k, 1, n1.val.toNat⟩, by
        simp only [Bool.not_true, Bool.false_or, hkeep, decide_false, Bool.false_eq_true, ite_false,
          allocationPlan, hfits, ite_true, Bool.false_and]⟩
  obtain ⟨gSh, hgSh⟩ := hshPlan
  have hshFollow := solArray.sizehint_native_follows layout s1 h mem1 off1 n1 slots1 hvec1
    pred false true
  obtain ⟨_, s2, hshRun0, _, hv2, hc2, _⟩ := hshFollow.2 gSh hgSh
  have hshRun : ((storeVectorOps (MemoryLayoutMetadata.ofRuntime layout) h).sizehintTo pred).run s1 =
      (.ok (), s2) := by
    unfold storeVectorOps vectorSizehint
    dsimp only
    rw [stateExcept_bind, hshRun0]
    rfl
  have hlastRun : (storeVectorOps (MemoryLayoutMetadata.ofRuntime layout) h).lastindex.run s =
      (.ok n, s) := mutableLength_run s h _ hvec.1
  refine ⟨q, s2, ?_, hv2, hc2.trans htake1⟩
  exact filterFinish_vector ⟨storeVectorOps (MemoryLayoutMetadata.ofRuntime layout) h⟩
    idx n q s s1 s2 rfl hlastRun hnotgt hresRun hshRun

private theorem storeFilter_claim {K : Type} (layout : DictLayout)
    (f : K → Except Error (Option Bool)) (s : MutableMemory K) (h : Nat)
    (hmem : reasonableMemory s) (hv : s.validVector h)
    (hlive : vectorMemory s h (layer7.LiveVectorLayout (allocationSummary layout)))
    (first : I) (hfirstEq : first = one) (hfirstVal : first.val = 1) :
    let run := setVecRunG (layer7.filterVector (fun x => liftV (baseLift (layer4.boolResult f x)))
      (⟨storeVectorOps (MemoryLayoutMetadata.ofRuntime layout) h⟩ : VectorOf (MutableMemory K) K)) s
    (∀ xs : List K, s.contents h = xs.map some →
      (∀ bs, xs.mapM (layer4.boolResult f) = .ok bs → (∃ v, run.1 = .ok v) ∧ run.2.validVector h ∧
        run.2.contents h = ((xs.zip bs).filter (·.2)).map (fun p => some p.1)) ∧
      (∀ error, xs.mapM (layer4.boolResult f) = .error error → run.1 = .error error)) ∧
    (∀ (pre : List K) rest, s.contents h = pre.map some ++ none :: rest →
      (∀ bs, pre.mapM (layer4.boolResult f) = .ok bs → run.1 = .error .undefinedReference) ∧
      (∀ error, pre.mapM (layer4.boolResult f) = .error error → run.1 = .error error)) := by
  obtain ⟨mem0, off0, n0, slots0, hvec0⟩ := validVector_vecAt hv
  have hlen0 : (s.contents h).length = n0.val.toNat := by
    rw [hvec0.contents, vwWindow_length hvec0]
  have hslotsMem : slots0 ∈ s.memories := List.mem_of_getElem? hvec0.2.1
  have hslotsBound : slots0.length ≤ 2 ^ 31 := by
    have := hmem.2.2.1 slots0 hslotsMem
    change (slots0.length : Int).natAbs ≤ 2 ^ 31 at this
    omega
  have hn0Bound : n0.val.toNat ≤ 2 ^ 31 := by
    have := hvec0.2.2.1
    have := hvec0.2.2.2.1
    have := hvec0.2.2.2.2.1
    omega
  have hlive0 : layer7.LiveVectorLayout (allocationSummary layout) slots0.length :=
    hlive _ slots0 hvec0.1 hvec0.2.1
  have hfitAll : ∀ k : Nat, k < n0.val.toNat → memoryFits (allocationSummary layout) k := by
    intro k hk
    have hcap : n0.val.toNat ≤ slots0.length := by
      have := hvec0.2.2.1
      have := hvec0.2.2.2.1
      have := hvec0.2.2.2.2.1
      omega
    exact memoryFits_of_live_lt (allocationSummary layout) slots0.length k hlive0 (by omega)
  let M : FilterModel (MutableMemory K) K := {
    V := storeVectorOps (MemoryLayoutMetadata.ofRuntime layout) h
    contents := fun st => st.contents h
    valid := fun st => st.validVector h ∧ (st.contents h).length = n0.val.toNat
    finalValid := fun st => st.validVector h
    hfinal := fun _ hst => hst.1
    first := first
    len := n0.val.toNat
    hfirstBound := by rw [hfirstVal]; decide
    hlenBound := hn0Bound
    hfirst := fun st _ => by
      change (Except.ok one, st) = (Except.ok first, st)
      rw [hfirstEq]
    hlast := fun st hst => by
      obtain ⟨_, _, n, _, hvec⟩ := validVector_vecAt hst.1
      have hn : n = JInt.wrap .i64 (first.val + (n0.val.toNat : Int) - 1) := by
        apply Subtype.ext
        have := vecAt_length_int hvec
        rw [ival_wrap _ (by rw [hfirstVal]; omega), hfirstVal]
        omega
      rw [← hn]
      exact mutableLength_run st h _ hvec.1
    hget := fun st hst k hk => by
      obtain ⟨mem, off, n, slots, hvec⟩ := validVector_vecAt hst.1
      have hn : n.val = n0.val.toNat := by
        have := vecAt_length_int hvec
        omega
      let idx := JInt.wrap .i64 (first.val + (k : Int))
      have hkVal : idx.val = 1 + (k : Int) := by
        rw [ival_wrap _ (by rw [hfirstVal]; omega), hfirstVal]
      have hge1 : 1 ≤ idx.val := by
        rw [hkVal]; exact Int.le_add_of_nonneg_right (Int.natCast_nonneg k)
      have hleN : idx.val ≤ n.val := by
        rw [hkVal, hn]; omega
      have hrun := vwGet_run st h mem off n slots hvec idx ⟨hge1, hleN⟩
      have hidx : (idx.val - 1).toNat = k := by
        rw [hkVal, Int.add_comm 1, Int.add_sub_cancel]; exact Int.toNat_natCast k
      rw [hidx, ← hvec.contents] at hrun
      exact hrun
    hset := fun st hst x k hk => by
      obtain ⟨mem, off, n, slots, hvec⟩ := validVector_vecAt hst.1
      have hn : n.val = n0.val.toNat := by
        have := vecAt_length_int hvec
        omega
      let idx := JInt.wrap .i64 (first.val + (k : Int))
      have hkVal : idx.val = 1 + (k : Int) := by
        rw [ival_wrap _ (by rw [hfirstVal]; omega), hfirstVal]
      have hge1 : 1 ≤ idx.val := by
        rw [hkVal]; exact Int.le_add_of_nonneg_right (Int.natCast_nonneg k)
      have hleN : idx.val ≤ n.val := by
        rw [hkVal, hn]; omega
      have hrun := vwSet_run st h mem off n slots hvec idx ⟨hge1, hleN⟩ x
      let slots' := slots.set (off.val - 1 + idx.val - 1).toNat (some x)
      let st' : MutableMemory K := { st with memories := st.memories.set mem slots' }
      have hvec' : VecAt st' h mem off n slots' := hvec.set _ _
      have hc' : st'.contents h = (st.contents h).set k (some x) := by
        rw [hvec'.contents, hvec.contents,
          vwWindow_set slots off n idx (some x) hvec.2.2.1 hge1]
        have hidx : (idx.val - 1).toNat = k := by
          rw [hkVal, Int.add_comm 1, Int.add_sub_cancel]; exact Int.toNat_natCast k
        rw [hidx]
      exact ⟨st', hrun, ⟨hvec'.valid, by rw [hc', List.length_set, hst.2]⟩, hc'⟩
    hshrink := fun st q hst _ k hk =>
      storeFilter_shrink layout h first hfirstVal n0.val.toNat hn0Bound hfitAll st q hst.1 hst.2 k hk
  }
  exact filterModel_claim M f s ⟨hv, hlen0⟩ hlen0

private theorem stateExcept_get {σ : Type} (s : σ) :
    (get : ExceptT Error (StateM σ) σ).run s = (.ok s, s) := rfl

private theorem stateExcept_set {σ : Type} (s s' : σ) :
    (set s' : ExceptT Error (StateM σ) Unit).run s = (.ok (), s') := rfl

private theorem stateExcept_baseLift {σ β : Type} (r : Except Error β) (s : σ) :
    (baseLift r : ExceptT Error (StateM σ) β).run s = (r, s) := by
  cases r <;> rfl

theorem NativeAxisFilterBangSpecReasonable_proven : NativeAxisFilterBangSpecReasonable := by
  intro K layout f _
  dsimp only
  constructor
  · intro s h hmem _ hv hlive
    exact storeFilter_claim layout f s h hmem hv hlive one rfl ival_one
  · intro σ U hsup s _ hfirstR hlenR _
    let f0 := U.first s
    let len0 := (U.slots s).length
    have hfirstB : f0.val.natAbs ≤ 2 ^ 31 := hfirstR
    have hlenB : len0 ≤ 2 ^ 31 := by
      change (len0 : Int).natAbs ≤ 2 ^ 31 at hlenR
      omega
    let M : FilterModel σ K := {
      V := userVectorOps U
      contents := U.slots
      valid := fun st => U.first st = f0 ∧ (U.slots st).length = len0
      finalValid := fun _ => True
      hfinal := fun _ _ => True.intro
      first := f0
      len := len0
      hfirstBound := hfirstB
      hlenBound := hlenB
      hfirst := fun st hst => by
        simp only [userVectorOps, stateExcept_bind, stateExcept_get, stateExcept_pure, hst.1]
      hlast := fun st hst => by
        simp only [userVectorOps, stateExcept_bind, stateExcept_get, stateExcept_pure, hst.1, hst.2]
      hget := fun st hst k hk => by
        have hkVal : (JInt.wrap .i64 (f0.val + (k : Int))).val = f0.val + (k : Int) :=
          ival_wrap _ (by omega)
        have hoff : U.offset st (JInt.wrap .i64 (f0.val + (k : Int))) = (k : Int) := by
          unfold UserVector.offset
          rw [hst.1, hkVal]
          omega
        have hnotneg : ¬ (U.offset st (JInt.wrap .i64 (f0.val + (k : Int))) < 0) := by omega
        have htoNat : (U.offset st (JInt.wrap .i64 (f0.val + (k : Int)))).toNat = k := by omega
        simp only [userVectorOps, stateExcept_bind, stateExcept_get, stateExcept_pure,
          stateExcept_throw, hnotneg, ite_false, htoNat]
        cases hslot : (U.slots st)[k]? with
        | none =>
          have : k < (U.slots st).length := by rw [hst.2]; exact hk
          exact absurd hslot (Option.ne_none_iff_exists'.mpr ⟨(U.slots st)[k], List.getElem?_eq_getElem this⟩)
        | some opt =>
          cases opt <;> simp only [stateExcept_pure, stateExcept_throw]
      hset := fun st hst x k hk => by
        have hkVal : (JInt.wrap .i64 (f0.val + (k : Int))).val = f0.val + (k : Int) :=
          ival_wrap _ (by omega)
        have hoff : U.offset st (JInt.wrap .i64 (f0.val + (k : Int))) = (k : Int) := by
          unfold UserVector.offset
          rw [hst.1, hkVal]
          omega
        obtain ⟨st', hrun, hf', hs'⟩ := hsup.1 st x (JInt.wrap .i64 (f0.val + (k : Int)))
          (by omega) (by rw [hst.2]; omega)
        have htoNat : (U.offset st (JInt.wrap .i64 (f0.val + (k : Int)))).toNat = k := by omega
        rw [htoNat] at hs'
        refine ⟨st', ?_, ⟨hf'.trans hst.1, by rw [hs', List.length_set, hst.2]⟩, hs'⟩
        simp only [userVectorOps, stateExcept_bind, stateExcept_get, stateExcept_baseLift,
          stateExcept_set, hrun]
      hshrink := fun st q hst _ k hk => by
        have hkVal : (JInt.wrap .i64 (f0.val + (k : Int))).val = f0.val + (k : Int) :=
          ival_wrap _ (by omega)
        have hlVal : (JInt.wrap .i64 (f0.val + (len0 : Int) - 1)).val = f0.val + (len0 : Int) - 1 :=
          ival_wrap _ (by omega)
        have hnotgt : ¬ (JInt.wrap .i64 (f0.val + (k : Int)) >
            JInt.wrap .i64 (f0.val + (len0 : Int) - 1)) := by
          change ¬ ((JInt.wrap .i64 (f0.val + (len0 : Int) - 1)).val <
            (JInt.wrap .i64 (f0.val + (k : Int))).val)
          rw [hkVal, hlVal]
          omega
        have hoffJ : U.offset st (JInt.wrap .i64 (f0.val + (k : Int))) = (k : Int) := by
          unfold UserVector.offset; rw [hst.1, hkVal]; omega
        have hoffK : U.offset st (JInt.wrap .i64 (f0.val + (len0 : Int) - 1)) = (len0 : Int) - 1 := by
          unfold UserVector.offset; rw [hst.1, hlVal]; omega
        obtain ⟨st', hdel, hf', hs'⟩ := hsup.2 st
          (JInt.wrap .i64 (f0.val + (k : Int))) (JInt.wrap .i64 (f0.val + (len0 : Int) - 1))
          (by omega) (by rw [hst.2]; omega) (by rw [hst.2]; exact hoffK)
        have htoNat : (U.offset st (JInt.wrap .i64 (f0.val + (k : Int)))).toNat = k := by omega
        rw [htoNat] at hs'
        have hlastRun : (userVectorOps U).lastindex.run st =
            (.ok (JInt.wrap .i64 (f0.val + (len0 : Int) - 1)), st) := by
          simp only [userVectorOps, stateExcept_bind, stateExcept_get, stateExcept_pure, hst.1, hst.2]
        have hdelRun : ((userVectorOps U).deleteRange
            (JInt.wrap .i64 (f0.val + (k : Int)))
            (JInt.wrap .i64 (f0.val + (len0 : Int) - 1))).run st = (.ok (), st') := by
          simp only [userVectorOps, stateExcept_bind, stateExcept_get, stateExcept_baseLift,
            stateExcept_set, hdel]
        refine ⟨q, st', ?_, True.intro, hs'⟩
        exact filterFinish_nonvector ⟨userVectorOps U⟩
          (JInt.wrap .i64 (f0.val + (k : Int))) (JInt.wrap .i64 (f0.val + (len0 : Int) - 1))
          q st st' rfl hlastRun hnotgt hdelRun
    }
    exact filterModel_claim M f s ⟨rfl, rfl⟩ rfl

end NativeAxisFilterBangReasonableProof

end JuliaLean.Proofs.base.array.Part2

namespace JuliaLean.Proofs.base.array
def entriesDeleteat1 : List JuliaLean.Registry.Entry := [
  { id := "arrayops-deleteat-index", juliaFile := "base/array.jl",
    juliaFns := ["deleteat!(::Vector, i::Integer)", "_deleteat!(a, i, delta)"],
    statement := "deleteat!(a, i) for an index of any BitInteger type throws InexactError when Int(i) fails and BoundsError outside 1:length(a), leaving a unchanged, and otherwise removes exactly a[i], the other elements keeping their order, in a valid vector.",
    source := "base/array.jl:1875-1893 (deleteat! docstring),1894-1898,1307-1322",
    status := .proven, prop := ``DeleteatIndexSpec, thm := some ``deleteatIndexSpec}
]
def entriesDeleteat2 : List JuliaLean.Registry.Entry := [
  { id := "array-filter-bang-native-axes", juliaFile := "base/array.jl",
    juliaFns := ["filter!(f, a::AbstractVector)"],
    statement := "For native-Int-axis mutable vectors supporting indexed assignment and tail deletion, filter! keeps exactly the elements satisfying its Bool predicate, in order, and propagates predicate errors or an undefined slot. The domain includes an axis ending at typemax(Int).",
    source := "base/array.jl:3046-3075", status := .refuted,
    prop := ``JuliaLean.Proofs.base.array.layer7.NativeAxisFilterBangSpec,
    thm := some ``JuliaLean.Proofs.base.array.layer7.nativeAxisFilterBangSpec_refuted,
    rprop := some ``JuliaLean.Proofs.base.array.Part2.NativeAxisFilterBangSpecReasonable,
    rweaken := some ``JuliaLean.Proofs.base.array.Part2.NativeAxisFilterBangSpecReasonable_weaken,
    rstatus := .proven,
    rthm := some ``JuliaLean.Proofs.base.array.Part2.NativeAxisFilterBangSpecReasonable_proven,
    issue := "none found (queries: issues filter! typemax(Int) BoundsError; issues filter! nextind overflow AbstractVector; PRs filter! nextind overflow AbstractVector)",
    notes := "Refuted by a native-Int max-axis counterexample: nextind at typemax(Int) wraps to typemin(Int), so the final tail deletion window is reversed and raises BoundsError. Reproducer: repro/array-filter-bang-native-axes.jl." },
  { id := "multidimcov-array-v2-deleteat-mask", juliaFile := "base/array.jl",
    juliaFns := ["deleteat!(a::Vector, inds::AbstractVector{Bool})", "_copy_item!(a::Vector, p, q)"],
    statement := "For representation-valid storage (pointer-free slots are assigned), deleteat!(a, mask) with length(mask) == length(a) leaves exactly the slots where mask is false, in order, unassigned slots included, in a valid vector; another length throws BoundsError with a unchanged.",
    source := "base/array.jl:1911-1939 (deleteat! docstring),1956-1963,2000-2010",
    status := .proven, prop := ``DeleteatMaskSpec, thm := some ``JuliaLean.Derived.Topic4.Group2.MultidimcovArrayV2DeleteatMask_proven},
  { id := "arrayops-deleteat-mask", juliaFile := "base/array.jl",
    juliaFns := ["deleteat!(::Vector, inds::AbstractVector{Bool})"],
    statement := "For representation-valid storage (pointer-free slots are assigned), deleteat!(a, mask) with a Bool vector of length(a) removes the entries marked true, keeping the others in order; another length throws BoundsError leaving a unchanged.",
    source := "base/array.jl:1911-1939 (deleteat! docstring),2000-2010",
    status := .proven, prop := ``DeleteatMaskSpec, thm := some ``JuliaLean.Derived.Topic4.Group2.ArrayopsDeleteatMask_proven}
]

open JuliaLean JuliaLean.base.array in
theorem spliceErrorAssigned_refuted : ¬ SpliceErrorAssigned := by
  intro h
  let xs := ["a", "b", "c"]
  let initial : MutableMemory String :=
    ⟨[xs.map some ++ [none, none]], [⟨(0, one), JInt.wrap .i64 3⟩]⟩
  let layout := MemoryLayoutMetadata.ofRuntime boxedDictLayout
  let lo : I := JInt.wrap .i64 2
  let convert : Bool → Except Error String :=
    fun ok => if ok then .ok "x" else .error (.method "convert")
  let ins := [true, false]
  let run := (mutableSpliceRange layout convert 0 lo one ins).run initial
  have valid : initial.validVector 0 := by decide
  have hcontents : initial.contents 0 = xs.map some := by decide
  have hsmall : xs.length < 2 ^ 62 := by decide
  have hr : lo.val ≤ one.val + 1 := by decide
  have assigned := h String Bool layout convert xs lo one ins initial valid hcontents hsmall hr
  change (∃ e, run.1 = .error e) → ∀ x ∈ run.2.contents, x.isSome = true at assigned
  have failure : run.1 = .error (.method "convert") := by decide +kernel
  have hole : none ∈ run.2.contents := by decide +kernel
  cases assigned ⟨_, failure⟩ none hole

open JuliaLean JuliaLean.base.array in
private theorem firstConversionError_mapM {α β : Type} (convert : β → Except Error α)
    (ins : List β) (e : Error) :
    layer4.firstConversionError convert ins = some e → ins.mapM convert = .error e := by
  induction ins with
  | nil => simp [layer4.firstConversionError]
  | cons x xs ih =>
    cases hx : convert x with
    | error err =>
      intro h
      have he : err = e := by simpa [layer4.firstConversionError, hx] using h
      simp [List.mapM_cons, hx, Bind.bind, Except.bind, he]
    | ok v =>
      intro h
      have ht : layer4.firstConversionError convert xs = some e := by
        simpa [layer4.firstConversionError, hx] using h
      simp [List.mapM_cons, hx, Bind.bind, Except.bind, ih ht]

open JuliaLean JuliaLean.base.array in
/-- Slice allocation and growth precede conversion of the replacements. -/
theorem spliceRange_firstConversionError {α β : Type} (l : DictLayout)
    (convert : β → Except Error α) (s : MutableMemory α) (a : Nat)
    (lo hi : I) (ins : List β) (e : Error)
    (hvalid : s.validVector a) (hr : lo.val ≤ hi.val + 1) (hmax : ins.length ≤ typemaxNat)
    (hb : hi.val < lo.val ∨ 1 ≤ lo.val ∧ hi.val ≤ ((s.contents a).length : Int))
    (hfit : memoryFits l (hi.val - lo.val + 1).toNat)
    (hready : ∃ g, (if (hi.val - lo.val + 1).toNat < ins.length then
      growatPlan l (geometryOf s a)
        (if lo.val - 1 < ((s.contents a).length : Int) - hi.val then lo.val else hi.val + 1)
        (ins.length - (hi.val - lo.val + 1).toNat)
      else .ok (geometryOf s a)) = .ok g)
    (he : layer4.firstConversionError convert ins = some e) :
    ((mutableSpliceRange (MemoryLayoutMetadata.ofRuntime l) convert a lo hi ins).run s).1 =
      .error e := by
  obtain ⟨g, hg⟩ := hready
  exact
    (((DerivedTopic1.Splice.MultidimcovArrayV2SpliceRange_proven
      α β l convert s a lo hi ins hvalid hr hmax).2 hb).2 hfit).2 g hg |>.2
      e (firstConversionError_mapM convert ins e he)

def entriesDeleteat4 : List JuliaLean.Registry.Entry := [
  { id := "arrayops-deleteat-range-overflow", juliaFile := "base/array.jl",
    juliaFns := ["deleteat!(::Vector, ::AbstractUnitRange{<:Integer})"],
    statement := "`deleteat!(a::Vector, r::AbstractUnitRange{<:Integer})` (array.jl:1900; docstring at array.jl:1910-1939: \"Remove the items at the indices given by `inds`, and return the modified `a`. Subsequent items are shifted to fill the resulting gap.\") for a unit range of any `Integer` element type (`hi ≥ lo - 1`, the normalized stop) on a vector whose slots may be unassigned, with range.jl's `isempty`, `first` and checked `length` (`length(r)` is evaluated before `_deleteat!` starts) and the model's `_deleteat!`: an empty range returns `a` unchanged; otherwise a length that overflows raises `OverflowError`, a first index with no equal `Int` raises `InexactError`, a range inside `1:length(a)` removes exactly `a[lo:hi]` (the others, unassigned ones included, keeping their order) and returns `a`, and any other range raises `BoundsError`; no error changes `a`.",
    source := "base/array.jl:1900, array.jl:1910-1939", status := .refuted,
    prop := ``JuliaLean.Proofs.base.array.layer4.DeleteatRangeSpec, thm := some ``JuliaLean.Proofs.base.array.layer4.deleteatRangeSpec_refuted,
    rprop := some ``JuliaLean.Proofs.base.array.Part2.DeleteatRangeSpecReasonable,
    rweaken := some ``JuliaLean.Proofs.base.array.Part2.DeleteatRangeSpecReasonable_weaken,
    rstatus := .proven,
    rthm := some ``JuliaLean.Proofs.base.array.Part2.DeleteatRangeSpecReasonable_proven,
    issue := "#22055 closed (related)",
    notes := "expected refuted: the file states ¬ DeleteatRangeSpec (theorem deleteatRangeSpec_refuted); repro/arrayops-deleteat-range-overflow.jl" },
  { id := "arrayops-splice-convert-undef", juliaFile := "base/array.jl",
    juliaFns := ["splice!(::Vector, ::AbstractUnitRange{<:Integer}, ins)"],
    statement := "If splice! on a fully assigned vector raises an error converting a replacement, the vector remains fully assigned.",
    source := "base/array.jl:2083-2146; assigned-slot invariant", status := .refuted,
    rprop := some ``JuliaLean.Proofs.base.array.Part2.SpliceErrorAssignedReasonable,
    rweaken := some ``JuliaLean.Proofs.base.array.Part2.SpliceErrorAssignedReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.array.Part2.SpliceErrorAssignedReasonable_refuted,
    prop := ``SpliceErrorAssigned, thm := some ``spliceErrorAssigned_refuted,
    issue := "#7642 closed; #47112 closed (related)",
    notes := "Growth can leave unassigned slots after a conversion error; repro/arrayops-splice-convert-undef.jl. The first conversion error still propagates in order once extraction and growth succeed (spliceRange_firstConversionError)." }
]
def entriesDeleteat5 : List JuliaLean.Registry.Entry := [
  { id := "multidimcov-array-v2-deleteat-internal", juliaFile := "base/array.jl",
    juliaFns := ["deleteat!(a::Vector, inds)", "deleteat!(a::Vector, inds::AbstractVector)", "_push_deleted!(dltd, a::Vector, ind)", "_deleteat!(a::Vector, inds, dltd=Nowhere())", "splice!(a::Vector, inds)"],
    statement := "For representation-valid storage (pointer-free slots are assigned) and strictly increasing Int indices inside 1:length(a), deleteat!(a, inds) keeps exactly the other slots in order (unassigned included) and splice!(a, inds) also returns a fresh vector of the removed slots in order; a first index outside 1:length(a) or a later one above length(a) raises BoundsError and a later index not above its predecessor raises ArgumentError.",
    source := "base/array.jl:1903-1997,2083-2148 (deleteat!/splice! docstrings)", status := .proven, prop := ``DeleteatIndicesSpec, thm := some ``JuliaLean.Derived.Topic5.Group3.MultidimcovArrayV2DeleteatInternal_proven },
  { id := "multidimcov-array-v2-splice-index", juliaFile := "base/array.jl",
    juliaFns := ["splice!(a::Vector, i::Integer, ins=_default_splice)"],
    statement := "splice!(a, i, ins) for an Int index raises BoundsError outside 1:length(a) and UndefRefError for an unassigned a[i], with nothing changed; otherwise with all replacements converting it returns a[i] and leaves a[1:i-1], the converted replacements, then a[i+1:end]; a failing conversion raises its error.",
    source := "base/array.jl:2015-2081 (splice! docstring)", status := .proven, prop := ``SpliceIndexSpec, thm := some ``JuliaLean.Proofs.base.array.solArrayGrow.spliceIndexSpec },
  { id := "multidimcov-array-v2-splice-range", juliaFile := "base/array.jl",
    juliaFns := ["splice!(a::Vector, r::AbstractUnitRange{<:Integer}, ins=_default_splice)"],
    statement := "splice!(a, lo:hi, ins) for an Int range raises BoundsError for a nonempty range outside 1:length(a) (nothing changed) and for an insertion point n:n-1 outside 1:length(a)+1 with replacements; otherwise with all replacements converting it returns a fresh vector of a[lo:hi] and leaves a[1:lo-1], the converted replacements, then a[hi+1:end].",
    source := "base/array.jl:2083-2146 (splice! docstring)", status := .proven, prop := ``SpliceRangeSpec, thm := some ``DerivedTopic1.Splice.MultidimcovArrayV2SpliceRange_proven },
  { id := "arrayops-deleteat-range-inbounds", juliaFile := "base/array.jl",
    juliaFns := ["deleteat!(a::Vector, r::AbstractUnitRange{<:Integer})"],
    statement := "deleteat!(a, lo:hi) with Int-valued endpoints of any BitInteger type does nothing for an empty range, removes exactly a[lo:hi] for 1 <= lo <= hi <= length(a), and raises BoundsError with a unchanged for a nonempty range outside 1:length(a) whose length is representable.",
    source := "base/array.jl:1871-1909 (deleteat! docstring)", status := .proven, prop := ``DeleteatRangeInboundsSpec, thm := some ``JuliaLean.Proofs.base.array.solArrayGrow.deleteatRangeInboundsSpec }
]
def entriesDeleteat6 : List JuliaLean.Registry.Entry := [
  { id := "multidimcov-array-v2-filter-array", juliaFile := "base/array.jl",
    juliaFns := ["filter(f, a::Array{T, N}) where {T, N}"],
    statement := "filter(f, a::Array) of any shape returns a fresh vector of the elements for which f is true, in order, existing arrays unchanged; otherwise the first element in iteration order that is unassigned (UndefRefError), makes f throw, or gives a non-Bool (TypeError) decides the error.",
    source := "base/array.jl:2990-3025 (filter docstring)", status := .proven, prop := ``FilterArraySpec, thm := some ``DerivedTopic1.ArrayFilter.MultidimcovArrayV2FilterArray_proven },
  { id := "multidimcov-array-v2-filter-bang", juliaFile := "base/array.jl",
    juliaFns := ["filter!(f, a::AbstractVector)"],
    statement := "For mutable AbstractVector inputs with native Int axes and the required indexed assignment and tail deletion, filter! keeps exactly the elements satisfying the Bool predicate, in order, or propagates the first predicate error, non-Bool result, or undefined slot.",
    source := "base/array.jl:3046-3075", status := .refuted,
    prop := ``JuliaLean.Proofs.base.array.layer7.NativeAxisFilterBangSpec,
    thm := some ``JuliaLean.Proofs.base.array.layer7.nativeAxisFilterBangSpec_refuted,
    rprop := some ``JuliaLean.Proofs.base.array.Part2.NativeAxisFilterBangSpecReasonable,
    rweaken := some ``JuliaLean.Proofs.base.array.Part2.NativeAxisFilterBangSpecReasonable_weaken,
    rstatus := .proven,
    rthm := some ``JuliaLean.Proofs.base.array.Part2.NativeAxisFilterBangSpecReasonable_proven,
    issue := "none found (queries: filter! typemax(Int) BoundsError; filter! nextind overflow AbstractVector)",
    notes := "Same counterexample as array-filter-bang-native-axes: nextind wraps after retaining the element at typemax(Int). Reproducer: repro/array-filter-bang-native-axes.jl." },
  { id := "array-filter-abstractarray", juliaFile := "base/array.jl",
    juliaFns := ["filter(f, a::AbstractArray)"],
    statement := "`filter(f, a)` for an abstract array that is not an `Array` (array.jl:3027; docstring at array.jl:2990-3013: \"Return a copy of collection `a`, removing elements for which `f` is `false`\", with the example `filter(isodd, 1:10)`), for a unit range `lo:hi` of `Int`: when `f` returns a `Bool` for every element, the result is a fresh `Vector{Int}` holding, in order, the elements of the range for which `f` is `true`, the index buffer the call allocates ends empty, and every existing array is unchanged; otherwise the first element on which `f` throws (its error) or returns a non-`Bool` (`TypeError`) decides the error.",
    source := "base/array.jl:2990-3013, array.jl:3027", status := .proven,
    prop := ``JuliaLean.Proofs.base.array.layer4.FilterAbstractArraySpec, thm := some ``JuliaLean.Derived.Topic4.Group2.ArrayFilterAbstractarray_proven,
    notes := "" },
  { id := "array-filter-curried", juliaFile := "base/array.jl",
    juliaFns := ["filter(f)"],
    statement := "`filter(f)` (array.jl:3100; docstring at array.jl:3077-3099: \"Create a function that filters its arguments with function `f` using [`filter`](@ref), i.e. a function equivalent to `x -> filter(f, x)`.\") for every predicate and every collection type, with the installed model (`filterFix1`): calling the returned function on a collection is `filter(f, collection)`.",
    source := "base/array.jl:3077-3099, array.jl:3100", status := .proven,
    prop := ``JuliaLean.Proofs.base.array.layer4.FilterCurriedSpec, thm := some ``JuliaLean.Derived.Topic4.Group2.ArrayFilterCurried_proven,
    notes := "" }
]
theorem Completion5.deleteatIndexConversionFailures_proven :
    Completion5.DeleteatIndexConversionFailures := by
  unfold Completion5.DeleteatIndexConversionFailures
  intros
  simp only [JuliaLean.base.array.Completion5.deleteat]
  exact Completion3.firstNativeFailure_bind _ _ _

def entriesDeleteat7 : List JuliaLean.Registry.Entry := [
{ id := "array-deleteat-index-conversion-failures", juliaFile := "base/array.jl",
  juliaFns := ["_deleteat!(a::Vector, i::Integer, delta::Integer)"],
  statement := "Delete-at converts the original index before observing length or comparing, converting or performing arithmetic on the original delta.",
  source := "base/array.jl:1307-1322", status := .proven,
  prop := ``JuliaLean.Proofs.base.array.Completion5.DeleteatIndexConversionFailures, thm := some ``JuliaLean.Proofs.base.array.Completion5.deleteatIndexConversionFailures_proven,
  notes := "Source order and error/state observations are retained. User-selected operations remain explicit; fixed Base helpers use their installed models." }
]
end JuliaLean.Proofs.base.array


open JuliaLean.src.genericmemory_c (DictLayout unsetCell boxedDictLayout)
open JuliaLean.Proofs.base.array (unsetClears expectedUnset unsetCell_result int64RuntimeLayout)
namespace JuliaLean.Proofs.base.array.LegacyRetired

open JuliaLean.Registry
def entriesDeleteat8 : List JuliaLean.Registry.Entry := [
  { id := "multidimcov-array-v2-filter-fix1", juliaFile := "base/array.jl", juliaFns := ["filter(f)"],
    statement := "filter(f) is Fix1(filter, f), a function equivalent to x -> filter(f, x): on an Array it meets the filter(f, a) contract.", source := "docstring base/array.jl:3077-3103", status := .proven,
    prop := ``CurriedFilterContents, thm := some ``curriedFilterContents }
]
end JuliaLean.Proofs.base.array.LegacyRetired


open JuliaLean.src.genericmemory_c (DictLayout unsetCell boxedDictLayout)
open JuliaLean.Proofs.base.array (unsetClears expectedUnset unsetCell_result int64RuntimeLayout)
namespace JuliaLean.Proofs.base.array.LegacyRetired

open JuliaLean.Registry
open JuliaLean.Proofs.base.array.layer4 in
theorem deleteIndexRangeContents_refuted : ¬ DeleteIndexRangeContents :=
  fun h => deleteatRangeSpec_refuted h.2.1
end JuliaLean.Proofs.base.array.LegacyRetired


open JuliaLean.src.genericmemory_c (DictLayout unsetCell boxedDictLayout)
open JuliaLean.Proofs.base.array (unsetClears expectedUnset unsetCell_result int64RuntimeLayout)
namespace JuliaLean.Proofs.base.array

namespace Models1Group14
open JuliaLean JuliaLean.base.array

private theorem bind_returns_original_handle {World X A : Type}
    (action : ExceptT Error (StateM World) X)
    (next : X → ExceptT Error (StateM World) A) (a : A) (before : World)
    (hnext : ∀ value after,
      match ((next value).run after).1 with
      | .ok returned => returned = a
      | .error _ => True) :
    match ((action >>= next).run before).1 with
    | .ok returned => returned = a
    | .error _ => True := by
  rw [stateExcept_bind]
  cases observed : action.run before with
  | mk result after =>
    cases result with
    | error error => trivial
    | ok value => exact hnext value after

theorem deleteatMaskBoundarySpec_proven : DeleteatMaskBoundarySpec := by
  intro World A Mem Ref Mask Count E iteration o a inds before
  letI := iteration
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro error after hlength
    simp [JuliaLean.base.array.Models1Group14.deleteatMask, hlength]
  · intro n afterLength error afterMask hlength hmask
    simp [JuliaLean.base.array.Models1Group14.deleteatMask, hlength, hmask]
  · intro n afterLength count afterMask error afterComparison hlength hmask hcomparison
    simp [JuliaLean.base.array.Models1Group14.deleteatMask, hlength, hmask, hcomparison]
  · intro n afterLength count afterMask afterComparison hlength hmask hcomparison
    simp [JuliaLean.base.array.Models1Group14.deleteatMask, hlength, hmask, hcomparison]
  · unfold JuliaLean.base.array.Models1Group14.deleteatMask
    apply bind_returns_original_handle (o.storage.length a) _ a before
    intro n afterLength
    apply bind_returns_original_handle (o.maskLength inds) _ a afterLength
    intro count afterMask
    apply bind_returns_original_handle (o.sameLength count n) _ a afterMask
    intro same afterComparison
    cases same with
    | false => simp only [Bool.not_false, ite_true, stateExcept_bind, stateExcept_throw]
    | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        apply bind_returns_original_handle
        intro positions afterIteration
        apply bind_returns_original_handle
        intro ignored afterDeletion
        rfl

end Models1Group14

def entriesDeleteat10 : List JuliaLean.Registry.Entry := [
{ id := "array-deleteat-mask-boundary", juliaFile := "base/array.jl",
    juliaFns := ["deleteat!(a::Vector, inds::AbstractVector{Bool})"],
    statement := "Live-mask deletion preserves effects of the two length observations and their comparison. Their errors propagate; a false comparison raises BoundsError before iteration or writes. Success returns the original array handle.",
    source := "base/array.jl:2000–2010; base/array.jl:1911–1939; error-order and identity invariants" , status := .proven,
    prop := ``JuliaLean.Proofs.base.array.Models1Group14.DeleteatMaskBoundarySpec, thm := some ``JuliaLean.Proofs.base.array.Models1Group14.deleteatMaskBoundarySpec_proven,
    notes := "Uses actual copyItem and deleteend. Custom iteration and mask-length/comparison semantics remain explicit existing runtime interfaces." }
]
end JuliaLean.Proofs.base.array


namespace JuliaLean.Proofs.base.array.LegacyRetired

open JuliaLean JuliaLean.base.array JuliaLean.Proofs.base.array.layer4

open JuliaLean.Proofs.base.array.solArrayGrow (arrayToIndex_sound vecAt_length_int)

private abbrev KeepOrderError := JuliaLean.base.abstractarray.ArrayError
private abbrev KeepCursor := Option IntegerValue × I

private def keepUnsorted : KeepOrderError :=
  .julia (.argumentError "indices must be unique and sorted")

private def keepOrdered (prev : Option IntegerValue) (k : IntegerValue) : Prop :=
  match prev with
  | none => True
  | some p => p.val < k.val

private instance (prev : Option IntegerValue) (k : IntegerValue) :
    Decidable (keepOrdered prev k) := by
  cases prev <;> unfold keepOrdered <;> infer_instance

private def keepRead {α : Type} (ops : BigIntegerOps) (before : List (Option α))
    (k : IntegerValue) : Except Error α :=
  match arrayToIndex ops k with
  | .error e => .error e
  | .ok i =>
    if i.val < 1 ∨ (before.length : Int) < i.val then .error .bounds
    else
      match before[(i.val - 1).toNat]?.join with
      | some x => .ok x
      | none => .error .undefinedReference

private def keepExpected {α : Type} (ops : BigIntegerOps) (before : List (Option α)) :
    Option IntegerValue → List IntegerValue → Except Error (Except KeepOrderError (List (Option α)))
  | _, [] => .ok (.ok [])
  | prev, k :: ks =>
    if keepOrdered prev k then
      match keepRead ops before k with
      | .error e => .error e
      | .ok x => (keepExpected ops before (some k) ks).map (Except.map (some x :: ·))
    else .ok (.error keepUnsorted)

private def keepStep {α : Type} (ops : BigIntegerOps) (k : IntegerValue) (cur : KeepCursor) :
    KeepatM α (ForInStep KeepCursor) := do
  if ¬ keepOrdered cur.1 k then throw keepUnsorted
  let value ← liftM (vectorGetInteger ops 0 k)
  if cur.2.val ≠ k.val then keepatStore 0 cur.2 value
  pure (.yield (some k, cur.2 + one))

private def keepTail {α : Type} (layout : MemoryLayoutMetadata) (cur : KeepCursor) :
    KeepatM α Nat := do
  let n ← liftM (mutableLength (α := α) 0)
  let _ ← liftM (keepatDeleteRange (α := α) (layout := layout) 0 (cur.2, n))
  pure 0

private def keepProgram {α : Type} (layout : MemoryLayoutMetadata) (ops : BigIntegerOps)
    (indices : List IntegerValue) : KeepatM α Nat :=
  keepat3129
    (JuliaLean.base.abstractarray.keepAtIndices
      (fun _ => pure one) (fun a => liftM (mutableLength (α := α) a))
      (fun p k => pure (decide (p.val < k.val)))
      (fun i k => pure (decide (i.val = k.val)))
      (fun a k => liftM (vectorGetInteger ops a k)) keepatStore
      (fun _ i => pure (i + one)) (fun i j => pure (i, j))
      (fun a r => liftM (keepatDeleteRange (α := α) (layout := layout) a r))) 0 indices

private theorem keepProgram_eq {α : Type} (layout : MemoryLayoutMetadata) (ops : BigIntegerOps)
    (indices : List IntegerValue) :
    keepProgram (α := α) layout ops indices =
      (forIn indices (none, one) (keepStep ops) >>= keepTail layout) := by
  simp only [keepProgram, keepat3129, JuliaLean.base.abstractarray.keepAtIndices,
    keepTail, pure_bind]
  apply congrArg (fun step => forIn indices ((none, one) : KeepCursor) step >>= keepTail layout)
  funext k cur
  cases cur with
  | mk prev i =>
    cases prev <;>
      simp [keepStep, keepOrdered, keepUnsorted, pure_bind, bind_assoc, decide_eq_true_eq]

private theorem keepPure_run {α β : Type} (v : β) (s : MutableMemory α) :
    ((pure v : KeepatM α β).run).run s = (.ok (.ok v), s) := rfl

private theorem keepLiftBind_run {α β γ : Type} (act : MutationM α β)
    (next : β → KeepatM α γ) (s : MutableMemory α) :
    (((liftM act >>= next : KeepatM α γ)).run).run s =
      match act.run s with
      | (.error e, after) => (.error e, after)
      | (.ok x, after) => ((next x).run).run after := by
  rw [keepatBind_run, keepatLift_run]
  rcases act.run s with ⟨result, after⟩
  cases result <;> rfl

private theorem keepDelete_run {α : Type} (layout : MemoryLayoutMetadata)
    (s : MutableMemory α) (i n : I) :
    (keepatDeleteRange (layout := layout) 0 (i, n)).run s =
      if i > n then (.ok 0, s) else
        let r := (vecDeleteat α (layout := layout) 0 i (n - i + one)).run s
        (r.1.map (fun _ => 0), r.2) := by
  by_cases hb : i > n
  · simp only [keepatDeleteRange, deleteatRange, hb, decide_true, Bool.not_true,
      Bool.false_eq_true, ite_false, ite_true, pure_bind, stateExcept_pure]
  · simp only [keepatDeleteRange, deleteatRange, hb, decide_false, Bool.not_false,
      Bool.false_eq_true, ite_false, ite_true, pure_bind]
    change ((vecDeleteat α (layout := layout) 0 i (n - i + one) >>= fun _ => pure 0).run s) = _
    rw [stateExcept_bind]
    rcases (vecDeleteat α (layout := layout) 0 i (n - i + one)).run s with ⟨result, after⟩
    cases result <;> rfl

private theorem keepTail_run {α : Type} (layout : MemoryLayoutMetadata)
    (s : MutableMemory α) (mem : Nat) (off n i : I) (slots : List (Option α))
    (h : VecAt s 0 mem off n slots) (hn : n.val < 2 ^ 62)
    (hp : 1 ≤ i.val ∧ i.val ≤ n.val + 1) (prev : Option IntegerValue) :
    ∃ next, ((keepTail layout (prev, i)).run).run s = (.ok (.ok 0), next) ∧
      next.validVector 0 ∧ next.contents 0 = (s.contents 0).take (i.val - 1).toNat := by
  have len : (mutableLength 0).run s = (.ok n, s) := mutableLength_run s 0 _ h.1
  by_cases hi : n.val < i.val
  · have hsize : (s.contents 0).length = (i.val - 1).toNat := by
      have hl := vecAt_length_int h
      omega
    have hgt : i > n := hi
    refine ⟨s, ?_, h.valid, ?_⟩
    · simp only [keepTail, keepLiftBind_run, len, keepDelete_run, hgt, ite_true, keepPure_run]
    · rw [← hsize, List.take_length]
  · let delta := n - i + one
    have hd : delta.val = n.val - i.val + 1 := by
      have hsub : (n - i).val = n.val - i.val := ival_sub _ _ (by
        have := ival_bounds n
        have := ival_bounds i
        omega)
      rw [show delta = n - i + one from rfl, ival_add_one _ (by omega), hsub]
    obtain ⟨next, hrun, hvalid, hcontents, _⟩ := vwDeleteat_run (layout := layout)
      s 0 mem off n slots h i delta hn hp.1 (by omega) (by omega) (by omega)
    have hgt : ¬ i > n := hi
    have hdrop : (vwWindow slots off n).drop (i.val - 1 + delta.val).toNat = [] := by
      apply List.drop_eq_nil_of_le
      rw [vwWindow_length h, hd]
      omega
    refine ⟨next, ?_, hvalid, ?_⟩
    · simp only [keepTail, keepLiftBind_run, len, keepDelete_run, hgt, ite_false,
        ← show delta = n - i + one from rfl, hrun, Except.map, keepPure_run]
    · simpa only [hdrop, List.append_nil, h.contents] using hcontents

private abbrev keepRun {α : Type} (layout : MemoryLayoutMetadata) (ops : BigIntegerOps)
    (prev : Option IntegerValue) (i : I) (indices : List IntegerValue) (s : MutableMemory α) :=
  (((forIn indices (prev, i) (keepStep ops)) >>= keepTail layout).run).run s

private theorem keepRun_cons {α : Type} (layout : MemoryLayoutMetadata) (ops : BigIntegerOps)
    (prev : Option IntegerValue) (i : I) (k : IntegerValue) (ks : List IntegerValue)
    (s : MutableMemory α) :
    keepRun layout ops prev i (k :: ks) s =
      match ((keepStep (α := α) ops k (prev, i)).run).run s with
      | (.error e, after) => (.error e, after)
      | (.ok (.error e), after) => (.ok (.error e), after)
      | (.ok (.ok (.yield (p, j))), after) => keepRun layout ops p j ks after
      | (.ok (.ok (.done cur)), after) => ((keepTail layout cur).run).run after := by
  simp only [List.forIn_cons, bind_assoc, keepatBind_run]
  rcases (((keepStep (α := α) ops k (prev, i)).run).run s) with ⟨result, after⟩
  rcases result with (e | result) <;> try rfl
  rcases result with (e | result) <;> try rfl
  cases result <;> simp [keepPure_run]

private theorem keepRun_correct {α : Type} (layout : MemoryLayoutMetadata) (ops : BigIntegerOps)
    (hops : ops.Lawful) (before : List (Option α)) (mem : Nat) (off n : I)
    (hn : n.val < 2 ^ 62) (hl : (before.length : Int) = n.val) :
    ∀ indices s slots prev i pre, VecAt s 0 mem off n slots →
    (1 ≤ i.val ∧ i.val ≤ n.val + 1) →
    (match prev with | none => i.val = 1 | some p => i.val ≤ p.val + 1) →
    (pre.length : Int) = i.val - 1 →
    s.contents 0 = pre ++ before.drop pre.length →
    match keepExpected ops before prev indices with
    | .error e => (keepRun layout ops prev i indices s).1 = .error e
    | .ok (.error e) => (keepRun layout ops prev i indices s).1 = .ok (.error e)
    | .ok (.ok kept) =>
      ∃ next, keepRun layout ops prev i indices s = (.ok (.ok 0), next) ∧
        next.validVector 0 ∧ next.contents 0 = pre ++ kept := by
  intro indices
  induction indices with
  | nil =>
    intro s slots prev i pre h hp _ hpre hs
    obtain ⟨next, hrun, hvalid, hcontents⟩ := keepTail_run layout s mem off n i slots h hn hp prev
    refine ⟨next, ?_, hvalid, ?_⟩
    · simpa only [keepRun, List.forIn_nil, pure_bind] using hrun
    · rw [hcontents, hs, show (i.val - 1).toNat = pre.length by omega]
      simp
  | cons k ks ih =>
    intro s slots prev i pre h hp hprev hpre hs
    rw [keepExpected, keepRun_cons]
    by_cases hord : keepOrdered prev k
    · have hkey : 1 ≤ k.val → i.val ≤ k.val := by
        intro hk
        cases prev <;> simp only [keepOrdered] at hord hprev <;> omega
      have hframe (j : Int) (hj : i.val ≤ j) :
          (s.contents 0)[(j - 1).toNat]? = before[(j - 1).toNat]? := by
        rw [hs, List.getElem?_append_right (by omega), List.getElem?_drop]
        congr 1
        omega
      have hread : (vectorGetInteger ops 0 k).run s = (keepRead ops before k, s) := by
        rw [vectorGetInteger, stateExcept_bind]
        have hlift : (layer4.stateExceptLift (arrayToIndex ops k)).run s =
            (arrayToIndex ops k, s) := rfl
        rw [hlift]
        cases hc : arrayToIndex ops k with
        | error e => simp [keepRead, hc]
        | ok j =>
          by_cases hj : 1 ≤ j.val ∧ j.val ≤ n.val
          · have hjk := (arrayToIndex_sound ops hops k j hc hj.1).2
            have hidx := hframe j.val (by rw [hjk]; exact hkey (by omega))
            rw [h.contents] at hidx
            simp only [hc, vwGet_run s 0 mem off n slots h j hj, hidx, keepRead, hl,
              show ¬ (j.val < 1 ∨ n.val < j.val) by omega, ite_false]
            cases before[(j.val - 1).toNat]? with
            | none => rfl
            | some x => cases x <;> rfl
          · have hbad : j.val < 1 ∨ n.val < j.val := by omega
            have hget := vwGet_outside s 0 (⟨(mem, off), n⟩ : MutableVector) h.1 j hbad
            simp only [hc, hget, keepRead, hl, hbad, ite_true]
      cases hv : keepRead ops before k with
      | error err =>
        simp only [keepStep, Prod.fst, Prod.snd, hord, not_true_eq_false, ite_false,
          pure_bind, keepLiftBind_run, hread, hv, ite_true]
      | ok x =>
        have hslot : i.val ≤ k.val ∧ k.val ≤ n.val ∧
            before[(k.val - 1).toNat]? = some (some x) := by
          unfold keepRead at hv
          cases hc : arrayToIndex ops k with
          | error err => simp [hc] at hv
          | ok j =>
            simp only [hc, hl] at hv
            split at hv
            next => cases hv
            next hj =>
              have hjk := (arrayToIndex_sound ops hops k j hc (by omega)).2
              rw [hjk] at hv hj
              refine ⟨hkey (by omega), by omega, ?_⟩
              cases he : before[(k.val - 1).toNat]? with
              | none => simp only [he, Option.join, Option.bind, reduceCtorEq] at hv
              | some value =>
                cases value with
                | none => simp only [he, Option.join, Option.bind, id, reduceCtorEq] at hv
                | some v =>
                  simp only [he, Option.join, Option.bind, id, Except.ok.injEq] at hv
                  subst x
                  rfl
        let slots' := slots.set (off.val - 1 + i.val - 1).toNat (some x)
        let mid : MutableMemory α := {s with memories := s.memories.set mem slots'}
        have hm : VecAt mid 0 mem off n slots' := h.set _ _
        have hk : mid.contents 0 = (s.contents 0).set (i.val - 1).toNat (some x) := by
          rw [hm.contents, h.contents, vwWindow_set slots off n i (some x) h.2.2.1 hp.1]
        have hframe' : mid.contents 0 = (pre ++ [some x]) ++ before.drop (pre ++ [some x]).length := by
          rw [hk, hs, show (i.val - 1).toNat = pre.length by omega,
            List.set_append_right _ _ (by omega)]
          have hdrop : (before.drop pre.length).length > 0 := by simp; omega
          cases hh : before.drop pre.length with
          | nil => simp [hh] at hdrop
          | cons old rest =>
            have hrest : before.drop (pre.length + 1) = rest := by
              rw [← List.drop_drop, hh]
              rfl
            simp [hh, hrest, List.append_assoc]
        have hsame : i.val = k.val → mid = s := by
          intro he
          have hsx := (hframe i.val (Int.le_refl _)).trans (show before[(i.val - 1).toNat]? =
            some (some x) by rw [he]; exact hslot.2.2)
          rw [h.contents] at hsx
          have hphys : slots[(off.val - 1 + i.val - 1).toNat]? = some (some x) := by
            simp only [vwWindow, List.getElem?_take, List.getElem?_drop] at hsx
            rw [if_pos (by omega), show (off.val - 1).toNat + (i.val - 1).toNat =
              (off.val - 1 + i.val - 1).toNat by have := h.2.2.1; omega] at hsx
            exact hsx
          obtain ⟨hklt, hx⟩ := List.getElem?_eq_some_iff.mp hphys
          obtain ⟨hmlt, hmval⟩ := List.getElem?_eq_some_iff.mp h.2.1
          have hset : slots' = slots := by dsimp [slots']; rw [← hx, List.set_getElem_self]
          cases s
          simp only [mid, hset, ← hmval, List.set_getElem_self]
        have hstep : ((keepStep (α := α) ops k (prev, i)).run).run s =
            (.ok (.ok (.yield (some k, i + one))), mid) := by
          by_cases heq : i.val = k.val
          · have hskip : ¬ (i.val ≠ k.val) := fun hne => hne heq
            simp only [keepStep, Prod.fst, Prod.snd, hord, not_true_eq_false, ite_false,
              pure_bind, keepLiftBind_run, hread, hv, if_neg hskip, keepPure_run, hsame heq]
          · have hsset : (mutableSet 0 x i).run s = (.ok (), mid) :=
              vwSet_run s 0 mem off n slots h i ⟨hp.1, by omega⟩ x
            have hstore : (keepatStore 0 i x : KeepatM α Unit) = liftM (mutableSet 0 x i) := by
              simp only [keepatStore, setindexScalar, mutableSet, mutableTypedSet,
                eq_self, ite_true, pure_bind, id]
            simp only [keepStep, Prod.fst, Prod.snd, hord, not_true_eq_false, ite_false,
              pure_bind, keepLiftBind_run, hread, hv, if_pos heq, hstore, hsset, keepPure_run]
        rw [hstep]
        have hnext : (i + one).val = i.val + 1 := ival_add_one _ (by omega)
        have ht := ih mid slots' (some k) (i + one) (pre ++ [some x]) hm
          (by rw [hnext]; omega) (by change (i + one).val ≤ k.val + 1; omega)
          (by simp [hnext]; omega) hframe'
        cases expected : keepExpected ops before (some k) ks with
        | error e => simpa [hord, hv, expected, Except.map] using ht
        | ok outcome =>
          cases outcome <;> simpa [hord, hv, expected, Except.map, List.append_assoc] using ht
    · simp [hord, keepStep, keepUnsorted, keepatBind_run]

/-- The first ordering, conversion, bounds or slot-read failure decides the result.
A successful call retains the selected slots in order. -/
def KeptIndicesSourceSpec : Prop :=
  ∀ (α : Type) (layout : MemoryLayoutMetadata) (ops : BigIntegerOps), ops.Lawful →
  ∀ (initial : MutableMemory α) (indices : List IntegerValue),
    initial.validVector 0 → (initial.contents 0).length < 2 ^ 62 →
    let result := ((keepProgram layout ops indices).run).run initial
    match keepExpected ops (initial.contents 0) none indices with
    | .error e => result.1 = .error e
    | .ok (.error e) => result.1 = .ok (.error e)
    | .ok (.ok kept) => result.1 = .ok (.ok 0) ∧ result.2.validVector 0 ∧
      result.2.contents 0 = kept

theorem keptIndicesSourceSpec_proven : KeptIndicesSourceSpec := by
  intro α layout ops lawful initial indices hv hn
  obtain ⟨mem, off, n, slots, h⟩ := validVector_vecAt hv
  have hlen := vecAt_length_int h
  dsimp only
  rw [keepProgram_eq]
  have hrun := keepRun_correct layout ops lawful (initial.contents 0) mem off n
    (by omega) hlen indices initial slots none one [] h
    (by rw [ival_one]; omega) ival_one (by rw [ival_one]; rfl) (by simp)
  cases expected : keepExpected ops (initial.contents 0) none indices with
  | error e => simpa only [expected] using hrun
  | ok r =>
    cases r with
    | error e => simpa only [expected] using hrun
    | ok kept =>
      rw [expected] at hrun
      obtain ⟨next, hrun, hvalid, hcontents⟩ := hrun
      change (keepRun layout ops none one indices initial).1 = _ ∧ _ ∧ _
      simp [hrun, hvalid, hcontents]


def entriesDeleteat9 : List JuliaLean.Registry.Entry := [
  { id := "multidimcov-array-v2-deleteat-index-range", juliaFile := "base/array.jl",
    juliaFns := ["deleteat!(::Vector, ::Integer)", "deleteat!(::Vector, ::AbstractUnitRange{<:Integer})", "empty!(::Vector)"],
    statement := "deleteat!(a, i) and deleteat!(a, lo:hi) inside 1:length(a) remove exactly those elements; an empty range changes nothing; an out-of-range index is a BoundsError; empty! removes everything.",
    source := "docstrings base/array.jl:1884, 2141", status := .refuted, prop := ``DeleteIndexRangeContents,
    thm := some ``deleteIndexRangeContents_refuted, issue := "#22055 closed (related)",
    rprop := some ``JuliaLean.Proofs.base.array.Part2.DeleteIndexRangeContentsReasonable,
    rweaken := some ``JuliaLean.Proofs.base.array.Part2.DeleteIndexRangeContentsReasonable_weaken,
    rstatus := .proven,
    rthm := some ``JuliaLean.Proofs.base.array.Part2.DeleteIndexRangeContentsReasonable_proven,
    notes := "The range conjunct is refuted by the wrapped length of -1:typemax(Int); repro/arrayops-deleteat-range-overflow.jl." },
  { id := "multidimcov-array-v2-keepat-indices", juliaFile := "base/array.jl",
    juliaFns := ["keepat!(a::Vector, inds)"],
    statement := "keepat!(a, inds) retains selected assigned slots in order and returns a. Each step checks order, then converts the index, then checks bounds and reads the slot. Failed checked conversion raises InexactError; a converted index outside 1:n raises BoundsError.",
    source := "base/array.jl:3102-3129; base/abstractarray.jl:1369,3699-3714; base/indices.jl:244-258; base/essentials.jl:1072-1077",
    status := .proven, prop := ``KeptIndicesSourceSpec, thm := some ``keptIndicesSourceSpec_proven }
]

end JuliaLean.Proofs.base.array.LegacyRetired
