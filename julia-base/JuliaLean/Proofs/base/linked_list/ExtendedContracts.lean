import JuliaLean.Proofs.base.linked_list
import JuliaLean.Reasonable.Array

namespace JuliaLean.Proofs.base.linked_list.ExtendedContracts

open JuliaLean JuliaLean.Registry JuliaLean.Reasonable
open JuliaLean.base.linked_list JuliaLean.Derived.Topic4.Group24

private def SmallHeap (h : Heap α) : Prop := ReasonableAxis 1 h.nodes.length

abbrev Construct : Prop := IntrusiveConstructorSpec

def ConstructReasonable : Prop :=
  ∀ {α : Type} (h : Heap α), SmallHeap h → ReasonableInt h.nextList →
    (h.nodes.map Prod.fst).Nodup →
    (∀ id node, (id, node) ∈ h.nodes → node.queue ≠ some h.nextList) →
    let (h', q) := newIntrusiveLinkedList h
    h'.nextList = h.nextList + 1 ∧ h'.nodes = h.nodes ∧ q.id = h.nextList ∧
      q.head = none ∧ q.tail = none ∧ isemptyIntrusive q = true ∧
      intrusiveWellFormed h' q ∧ iterateIntrusiveStart q = none ∧
      intrusiveIteration h' q = .ok []

theorem construct_proven : Construct := llIntrusiveConstructor
theorem construct_weaken : Construct → ConstructReasonable :=
  fun p {_} h _ _ => p h
theorem construct_reasonable : ConstructReasonable := construct_weaken construct_proven

def TailPopAt {α : Type} (h : Heap α) (qr : ILLRef α) : Prop :=
  (∀ ids id, intrusiveWellFormedFor h qr.list qr.waitee →
    intrusiveNodes h qr.list = ids ++ [id] →
    match popILLRef h qr with
    | some (.ok (h', q', popped)) => popped = id ∧ intrusiveWellFormedFor h' q' qr.waitee ∧
        intrusiveNodes h' q' = ids ∧ ∃ node, h'.node? id = some node ∧
          node.next = none ∧ node.queue = none
    | _ => False) ∧
  (qr.list.tail = none → popILLRef h qr = some (.error .typeError))

def TailPop : Prop := ∀ {α : Type} (h : Heap α) qr, TailPopAt h qr
def TailPopReasonable : Prop := ∀ {α : Type} (h : Heap α) qr,
  SmallHeap h → TailPopAt h qr

theorem tailPop_proven : TailPop := by
  intro α h qr
  constructor
  · intro ids id well split
    obtain ⟨h', q', node, _, _, run, after, remaining, _, cleared, _⟩ := llPop_complete qr well split
    rw [run]
    exact ⟨rfl, after, remaining, _, cleared, rfl, rfl⟩
  · exact llPopEmpty h qr

theorem tailPop_weaken : TailPop → TailPopReasonable := fun p {_} h qr _ => p h qr
theorem tailPop_reasonable : TailPopReasonable := tailPop_weaken tailPop_proven

def BoxedStartAt {α : Type} (h : Heap α) (q : LinkedList α) : Prop :=
  (q.head = none → iterateLinkedStart h q = .ok none) ∧
  ∀ id node, q.head = some id → h.node? id = some node →
    iterateLinkedStart h q = .ok (some (node.value, id))

def BoxedStart : Prop := ∀ {α : Type} (h : Heap α) q, BoxedStartAt h q
def BoxedStartReasonable : Prop := ∀ {α : Type} (h : Heap α) q,
  SmallHeap h → BoxedStartAt h q

theorem boxedStart_proven : BoxedStart := by
  intro α h q
  constructor
  · intro head
    simp [iterateLinkedStart, head]
    rfl
  · intro id node head present
    change llHeadObservation h q.head = _
    rw [head]
    exact llBoxedHead_some present

theorem boxedStart_weaken : BoxedStart → BoxedStartReasonable := fun p {_} h q _ => p h q
theorem boxedStart_reasonable : BoxedStartReasonable := boxedStart_weaken boxedStart_proven

private abbrev findValue {α : Type} : Heap α → (α → α → Bool) → α → Option NodeId →
    ExceptT ListFailure Option (Option NodeId) :=
  llPrivateConst% JuliaLean.base.linked_list.findValueNode

private def matchesValue (h : Heap α) (same : α → α → Bool) (value : α) (id : NodeId) : Bool :=
  ((h.node? id).map fun node => same node.value value).getD false

private theorem findValue_chain {h : Heap α} {head : Option NodeId} {ids : List NodeId}
    (chain : LLChain h head ids) (same : α → α → Bool) (value : α) :
    findValue h same value head = some (.ok (ids.find? (matchesValue h same value))) := by
  induction chain with
  | nil => exact (llPrivateConst% JuliaLean.base.linked_list.findValueNode.eq_def) h same value none
  | @cons id node ids present rest ih =>
    have eqn := (llPrivateConst% JuliaLean.base.linked_list.findValueNode.eq_def) h same value (some id)
    change findValue h same value (some id) =
      (ExceptT.mk (some (llLookup h id)) >>= fun current =>
        if same current.value value then pure (some id) else findValue h same value current.next) at eqn
    rw [eqn, llLookup_eq present]
    cases hit : same node.value value <;>
      simp [List.find?, matchesValue, present, hit, bind, ExceptT.bind, ExceptT.bindCont,
        ExceptT.mk, pure, ExceptT.pure, Option.bind, ih]

def BoxedDeleteAt {α : Type} (h : Heap α) (q : LinkedList α) (same : α → α → Bool)
    (value : α) : Prop :=
  intrusiveWellFormed h q →
  match (intrusiveNodes h q).find? (matchesValue h same value) with
  | none => listDeleteFirstLinked h q same value = some (.ok (h, q))
  | some id => ∃ h' q', listDeleteFirstLinked h q same value = some (.ok (h', q')) ∧
      intrusiveWellFormed h' q' ∧ intrusiveNodes h' q' = (intrusiveNodes h q).erase id ∧
      detachedNode h' id ∧ ∀ other,
        (h'.node? other).map HeapNode.value = (h.node? other).map HeapNode.value

def BoxedDelete : Prop := ∀ {α : Type} (h : Heap α) q same value, BoxedDeleteAt h q same value
def BoxedDeleteReasonable : Prop := ∀ {α : Type} (h : Heap α) q same value,
  SmallHeap h → BoxedDeleteAt h q same value

theorem boxedDelete_proven : BoxedDelete := by
  intro α h q same value well
  have search := findValue_chain (llWellFormed_chain well) same value
  have eqn : listDeleteFirstLinked h q same value =
      (findValue h same value q.head >>= fun id => match id with
        | none => pure (h, q)
        | some id => listDeleteFirstIntrusive h q id) := rfl
  rw [eqn, search]
  cases hit : (intrusiveNodes h q).find? (matchesValue h same value) with
  | none => rfl
  | some id =>
    have member := List.mem_of_find?_eq_some hit
    obtain ⟨h', q', node, lookup, deleted, after, ids, sameId, detached, values⟩ :=
      llDelete_complete well member
    obtain ⟨old, present, owner⟩ := well.2.2.2.2.1 id member
    have run := llDeleteOwned_run (qr := ⟨q, q.id⟩) present owner
    refine ⟨h', q', ?_, ?_, ids, ⟨_, detached, rfl, rfl⟩, values⟩
    · change listDeleteFirstILLRef h ⟨q, q.id⟩ id = _
      exact run.trans deleted
    · change intrusiveWellFormedFor h' q' q'.id
      rw [sameId]
      exact after

theorem boxedDelete_weaken : BoxedDelete → BoxedDeleteReasonable := fun p {_} h q same value _ => p h q same value
theorem boxedDelete_reasonable : BoxedDeleteReasonable := boxedDelete_weaken boxedDelete_proven

private def WaitReasonable (h : Heap α) (qr : ILLRef α) : Prop :=
  SmallHeap h ∧ ReasonableInt qr.waitee

private def PushAt {α : Type} (front : Bool) (ops : WaitEntryOps α) (h : Heap α)
    (qr : ILLRef α) (id : NodeId) : Prop :=
  let push := if front then pushfirstWaitEntry else pushWaitEntry
  (ops.findSlot h id qr.waitee ≠ 0 → push ops h qr id = .error .alreadyInWaitList) ∧
  (ops.findSlot h id qr.waitee = 0 →
    ∀ node, h.node? id = some node → WaitEntryOpsLaws ops →
    (∀ slot ∈ node.slots, slot.owner ≠ none) → push ops h qr id = .error .slotOverflow) ∧
  (ops.findSlot h id qr.waitee = 0 → qr.list.head = none → qr.list.tail = none →
    ∀ h' slot, ops.acquireSlot h id qr.waitee = .ok (h', slot) →
      push ops h qr id = .ok (h', ⟨qr.list.id, some id, some id⟩))

def Push (front : Bool) : Prop := ∀ {α : Type} (ops : WaitEntryOps α) h qr id,
  PushAt front ops h qr id

def PushReasonable (front : Bool) : Prop := ∀ {α : Type} (ops : WaitEntryOps α) h qr (id : NodeId),
  WaitReasonable h qr → ReasonableInt (Int.ofNat id) → PushAt front ops h qr id

theorem push_proven (front : Bool) : Push front := by
  intro α ops h qr id
  cases front <;> refine ⟨?_, ?_, ?_⟩
  · intro hit
    simp [pushWaitEntry, hit, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · intro miss node present laws full
    have overflow := laws.acquireSlot_full h id qr.waitee node present miss full
    simp [pushWaitEntry, miss, overflow, bind, Except.bind, pure, Except.pure]
  · intro miss _ tail h' slot acquired
    simp [pushWaitEntry, miss, tail, acquired, bind, Except.bind, pure, Except.pure]
  · intro hit
    simp [pushfirstWaitEntry, hit, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · intro miss node present laws full
    have overflow := laws.acquireSlot_full h id qr.waitee node present miss full
    simp [pushfirstWaitEntry, miss, overflow, bind, Except.bind, pure, Except.pure]
  · intro miss head _ h' slot acquired
    simp [pushfirstWaitEntry, miss, head, acquired, bind, Except.bind, pure, Except.pure]

theorem push_weaken (front : Bool) : Push front → PushReasonable front := fun p {_} ops h qr id _ _ => p ops h qr id
theorem push_reasonable (front : Bool) : PushReasonable front := push_weaken front (push_proven front)

def WaitRemovalAt {α : Type} (method : Fin 3) (ops : WaitEntryOps α) (h : Heap α)
    (qr : ILLRef α) : Prop :=
  let headPop := fun h qr => some (popfirstWaitEntry ops h qr)
  let tailPop := popWaitEntry ops
  let delete := deleteWaitEntry ops
  (∀ id, qr.list.head = some id → qr.list.tail = some id →
    (∃ node, h.node? id = some node) → ops.findSlot h id qr.waitee ≠ 0 →
    ops.slotNext h id (ops.findSlot h id qr.waitee) = none →
    let after := ops.releaseSlot h id (ops.findSlot h id qr.waitee)
    let empty : InvasiveLinkedList α := ⟨qr.list.id, none, none⟩
    if method = 0 then headPop h qr = some (.ok (after, empty, id))
    else if method = 1 then tailPop h qr = some (.ok (after, empty, id))
    else delete h qr id = some (.ok (after, empty))) ∧
  (if method = 0 then qr.list.head = none → headPop h qr = some (.error .typeError)
   else if method = 1 then qr.list.tail = none → tailPop h qr = some (.error .typeError)
   else ∀ id, ops.findSlot h id qr.waitee = 0 → delete h qr id = some (.ok (h, qr.list)))

def WaitRemoval (method : Fin 3) : Prop := ∀ {α : Type} (ops : WaitEntryOps α) h qr,
  WaitRemovalAt method ops h qr

def WaitRemovalReasonable (method : Fin 3) : Prop := ∀ {α : Type} (ops : WaitEntryOps α) h qr,
  WaitReasonable h qr → WaitRemovalAt method ops h qr

private theorem waitDelete_singleton {α : Type} (ops : WaitEntryOps α) (h : Heap α)
    (qr : ILLRef α) (id : NodeId) (head : qr.list.head = some id)
    (hit : ops.findSlot h id qr.waitee ≠ 0)
    (next : ops.slotNext h id (ops.findSlot h id qr.waitee) = none) :
    deleteWaitEntry ops h qr id = some (.ok
      (ops.releaseSlot h id (ops.findSlot h id qr.waitee), ⟨qr.list.id, none, none⟩)) := by
  simp [deleteWaitEntry, head, hit, next, pure, ExceptT.pure]
  rfl

theorem waitHeadPop_proven : WaitRemoval 0 := by
  intro α ops h qr
  constructor
  · intro id head _ ⟨node, present⟩ _ next
    have lookup := llLookup_eq present
    simp only [llLookup] at lookup
    simp [popfirstWaitEntry, head, lookup, next, bind, Except.bind, pure, Except.pure]
  · intro head
    simp [head, popfirstWaitEntry, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem waitTailPop_proven : WaitRemoval 1 := by
  intro α ops h qr
  constructor
  · intro id head tail ⟨node, present⟩ hit next
    have lookup := llLookup_eq present
    simp only [llLookup] at lookup
    simp [popWaitEntry, tail, lookup, waitDelete_singleton ops h qr id head hit next,
      bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, pure, ExceptT.pure, Option.bind]
  · intro tail
    simp [popWaitEntry, tail, bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
      throw, throwThe, MonadExceptOf.throw, Option.bind]

theorem waitDelete_proven : WaitRemoval 2 := by
  intro α ops h qr
  constructor
  · intro id head _ _ hit next
    exact waitDelete_singleton ops h qr id head hit next
  · intro id miss
    simp [deleteWaitEntry, miss, pure, ExceptT.pure]
    rfl

theorem waitRemoval_weaken (method : Fin 3) : WaitRemoval method → WaitRemovalReasonable method :=
  fun p {_} ops h qr _ => p ops h qr

theorem waitHeadPop_reasonable : WaitRemovalReasonable 0 := waitRemoval_weaken 0 waitHeadPop_proven
theorem waitTailPop_reasonable : WaitRemovalReasonable 1 := waitRemoval_weaken 1 waitTailPop_proven
theorem waitDelete_reasonable : WaitRemovalReasonable 2 := waitRemoval_weaken 2 waitDelete_proven

private inductive WaitChain (ops : WaitEntryOps α) (h : Heap α) (owner : OwnerId) :
    Option NodeId → List NodeId → Prop
  | nil : WaitChain ops h owner none []
  | cons {id node ids} : h.node? id = some node →
      WaitChain ops h owner (ops.nextOn h id owner) ids → WaitChain ops h owner (some id) (id :: ids)

private abbrev ownerLinks {α : Type} : WaitEntryOps α → Heap α → Option NodeId → OwnerId → Nat → List NodeId :=
  llPrivateConst% JuliaLean.base.linked_list.ownerLinks

private theorem links_chain (ops : WaitEntryOps α) (h : Heap α) (owner : OwnerId)
    (head : Option NodeId) (fuel : Nat) (short : (ownerLinks ops h head owner fuel).length < fuel)
    (found : ∀ id ∈ ownerLinks ops h head owner fuel, ∃ node, h.node? id = some node) :
    WaitChain ops h owner head (ownerLinks ops h head owner fuel) := by
  induction fuel generalizing head with
  | zero => omega
  | succ fuel ih =>
    cases head with
    | none => exact WaitChain.nil
    | some id =>
      change (id :: ownerLinks ops h (ops.nextOn h id owner) owner fuel).length < fuel + 1 at short
      change (∀ k ∈ id :: ownerLinks ops h (ops.nextOn h id owner) owner fuel, _) at found
      obtain ⟨node, present⟩ := found id (by simp)
      apply WaitChain.cons present
      apply ih
      · simpa using short
      · intro k mem
        exact found k (List.mem_cons_of_mem _ mem)

private theorem waitChain_of_well {ops : WaitEntryOps α} {h : Heap α} {qr : ILLRef α}
    (well : waitEntryWellFormed ops h qr.list qr.waitee) :
    WaitChain ops h qr.waitee qr.list.head (waitEntryNodes ops h qr.list qr.waitee) := by
  have found : ∀ id ∈ waitEntryNodes ops h qr.list qr.waitee, ∃ node, h.node? id = some node := by
    intro id mem
    obtain ⟨node, present, _⟩ := well.2.2.2.2.1 id mem
    exact ⟨node, present⟩
  apply links_chain
  · exact Nat.lt_succ_of_le (llIdentityLengthBound well.2.2.1 found)
  · exact found

private abbrev lengthLoop {α : Type} : WaitEntryOps α → Heap α → OwnerId → JInt .i64 →
    Option NodeId → ExceptT ListFailure Option (JInt .i64) :=
  llPrivateConst% JuliaLean.base.linked_list.lengthWaitEntryLoop

private theorem waitLength_chain {ops : WaitEntryOps α} {h : Heap α} {owner head ids}
    (chain : WaitChain ops h owner head ids) (count : Int) :
    lengthLoop ops h owner (JInt.wrap .i64 count) head =
      some (.ok (JInt.wrap .i64 (count + Int.ofNat ids.length))) := by
  induction chain generalizing count with
  | nil =>
    simp only [List.length_nil, Int.ofNat_eq_natCast, Int.natCast_zero, Int.add_zero]
    exact (llPrivateConst% JuliaLean.base.linked_list.lengthWaitEntryLoop.eq_def)
      ops h owner (JInt.wrap .i64 count) none
  | @cons id node ids present rest ih =>
    have eqn := (llPrivateConst% JuliaLean.base.linked_list.lengthWaitEntryLoop.eq_def)
      ops h owner (JInt.wrap .i64 count) (some id)
    change lengthLoop ops h owner (JInt.wrap .i64 count) (some id) =
      (ExceptT.mk (some (llLookup h id)) >>= fun _ =>
        lengthLoop ops h owner (JuliaLean.base.int.add (JInt.wrap .i64 count) (JInt.wrap .i64 1))
          (ops.nextOn h id owner)) at eqn
    rw [llLookup_eq present] at eqn
    change lengthLoop ops h owner (JInt.wrap .i64 count) (some id) =
      lengthLoop ops h owner (JuliaLean.base.int.add (JInt.wrap .i64 count) (JInt.wrap .i64 1))
        (ops.nextOn h id owner) at eqn
    rw [eqn, llAddWrapped64, ih]
    congr 3
    simp only [List.length_cons, Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_one]
    omega

def WaitLengthAt {α : Type} (ops : WaitEntryOps α) (h : Heap α) (qr : ILLRef α) : Prop :=
  waitEntryWellFormed ops h qr.list qr.waitee →
    lengthWaitEntry ops h qr = some (.ok
      (JInt.wrap .i64 (Int.ofNat (waitEntryNodes ops h qr.list qr.waitee).length)))

def WaitLength : Prop := ∀ {α : Type} (ops : WaitEntryOps α) h qr, WaitLengthAt ops h qr
def WaitLengthReasonable : Prop := ∀ {α : Type} (ops : WaitEntryOps α) h qr,
  WaitReasonable h qr → WaitLengthAt ops h qr

theorem waitLength_proven : WaitLength := by
  intro α ops h qr well
  simpa [lengthWaitEntry] using waitLength_chain (waitChain_of_well well) 0

theorem waitLength_weaken : WaitLength → WaitLengthReasonable := fun p {_} ops h qr _ => p ops h qr
theorem waitLength_reasonable : WaitLengthReasonable := waitLength_weaken waitLength_proven

private def armed (h : Heap α) (id : NodeId) : Bool :=
  match (h.node? id).bind HeapNode.task with
  | none => false
  | some task => Heap.lookupTask h.tasksWaitingOn task == some (some id)

private abbrev emptyLoop {α : Type} : WaitEntryOps α → Heap α → OwnerId → Option NodeId →
    ExceptT ListFailure Option Bool := llPrivateConst% JuliaLean.base.linked_list.waitQueueIsEmptyLoop

private theorem waitEmpty_chain {ops : WaitEntryOps α} {h : Heap α} {owner head ids}
    (chain : WaitChain ops h owner head ids) :
    emptyLoop ops h owner head = some (.ok (!(ids.any (armed h)))) := by
  induction chain with
  | nil => exact (llPrivateConst% JuliaLean.base.linked_list.waitQueueIsEmptyLoop.eq_def) ops h owner none
  | @cons id node ids present rest ih =>
    let test : Heap α → NodeId → Bool := llPrivateConst% JuliaLean.base.linked_list.waitEntryArmedNow
    have eqn := (llPrivateConst% JuliaLean.base.linked_list.waitQueueIsEmptyLoop.eq_def) ops h owner (some id)
    change emptyLoop ops h owner (some id) =
      (ExceptT.mk (some (llLookup h id)) >>= fun _ =>
        if test h id then pure false else emptyLoop ops h owner (ops.nextOn h id owner)) at eqn
    rw [llLookup_eq present] at eqn
    have agree : test h id = armed h id := by
      change (match ((h.node? id).map HeapNode.task).join with
        | none => false
        | some task => (Heap.lookupTask h.tasksWaitingOn task).join == some id) = armed h id
      rw [armed, present]
      simp only [Option.map_some, Option.join, Option.bind_some]
      cases ht : node.task with
      | none => rfl
      | some task =>
        change ((Heap.lookupTask h.tasksWaitingOn task).join == some id) =
          (Heap.lookupTask h.tasksWaitingOn task == some (some id))
        cases Heap.lookupTask h.tasksWaitingOn task <;> rfl
    rw [eqn, agree]
    cases hit : armed h id <;> simp [List.any, hit, pure, ExceptT.pure, bind,
      ExceptT.bind, ExceptT.bindCont, ExceptT.mk, Option.bind, ih]

def WaitEmptyAt {α : Type} (ops : WaitEntryOps α) (h : Heap α) (qr : ILLRef α) : Prop :=
  waitEntryWellFormed ops h qr.list qr.waitee →
    waitQueueIsEmpty ops h qr = some (.ok (!((waitEntryNodes ops h qr.list qr.waitee).any (armed h))))

def WaitEmpty : Prop := ∀ {α : Type} (ops : WaitEntryOps α) h qr, WaitEmptyAt ops h qr
def WaitEmptyReasonable : Prop := ∀ {α : Type} (ops : WaitEntryOps α) h qr,
  WaitReasonable h qr → WaitEmptyAt ops h qr

theorem waitEmpty_proven : WaitEmpty := fun _ _ _ well => waitEmpty_chain (waitChain_of_well well)
theorem waitEmpty_weaken : WaitEmpty → WaitEmptyReasonable := fun p {_} ops h qr _ => p ops h qr
theorem waitEmpty_reasonable : WaitEmptyReasonable := waitEmpty_weaken waitEmpty_proven

private def entry (id method summary lines : String) (p th rp weak rt : Lean.Name) : Entry :=
  { id := id, juliaFile := "base/linked_list.jl", juliaFns := [method], statement := summary,
    source := "base/linked_list.jl:" ++ lines, status := .proven, prop := p, thm := some th,
    rprop := some rp, rweaken := some weak, rstatus := .proven, rthm := some rt }

def WaitPush : Prop := Push false
def WaitPushReasonable : Prop := PushReasonable false
theorem waitPush_proven : WaitPush := push_proven false
theorem waitPush_weaken : WaitPush → WaitPushReasonable := push_weaken false
theorem waitPush_reasonable : WaitPushReasonable := push_reasonable false

def WaitPushFirst : Prop := Push true
def WaitPushFirstReasonable : Prop := PushReasonable true
theorem waitPushFirst_proven : WaitPushFirst := push_proven true
theorem waitPushFirst_weaken : WaitPushFirst → WaitPushFirstReasonable := push_weaken true
theorem waitPushFirst_reasonable : WaitPushFirstReasonable := push_reasonable true

def WaitHeadPop : Prop := WaitRemoval 0
def WaitHeadPopReasonable : Prop := WaitRemovalReasonable 0
theorem waitHeadPop_weaken : WaitHeadPop → WaitHeadPopReasonable := waitRemoval_weaken 0

def WaitTailPop : Prop := WaitRemoval 1
def WaitTailPopReasonable : Prop := WaitRemovalReasonable 1
theorem waitTailPop_weaken : WaitTailPop → WaitTailPopReasonable := waitRemoval_weaken 1

def WaitDelete : Prop := WaitRemoval 2
def WaitDeleteReasonable : Prop := WaitRemovalReasonable 2
theorem waitDelete_weaken : WaitDelete → WaitDeleteReasonable := waitRemoval_weaken 2

def entries : List Entry := [
  entry "linked-list-intrusive-fresh" "IntrusiveLinkedList{T}()" "Fresh list allocation starts an empty well-formed chain without changing the nodes of the heap." "7"
    ``Construct ``construct_proven ``ConstructReasonable ``construct_weaken ``construct_reasonable,
  entry "linked-list-illref-tail-removal" "pop!(qr::ILLRef{T}) where {T}" "Popping the tail of a well-formed intrusive list detaches that node and leaves the preceding chain intact." "92-96"
    ``TailPop ``tailPop_proven ``TailPopReasonable ``tailPop_weaken ``tailPop_reasonable,
  entry "linked-list-boxed-initial-iteration" "iterate(q::LinkedList)" "A boxed list starts iteration with the head payload and carries the head identity as its continuation state." "163"
    ``BoxedStart ``boxedStart_proven ``BoxedStartReasonable ``boxedStart_weaken ``boxedStart_reasonable,
  entry "linked-list-boxed-first-match-removal" "list_deletefirst!(q::LinkedList{T}, val::T) where T" "A boxed list removes the first equal payload's node, preserves other payloads, and leaves the list unchanged when there is no match." "169-179"
    ``BoxedDelete ``boxedDelete_proven ``BoxedDeleteReasonable ``boxedDelete_weaken ``boxedDelete_reasonable,
  entry "linked-list-wait-tail-first-registration" "push!(qr::ILLRef{WaitEntry}, val::WaitEntry)" "An initial tail insertion uses the acquired registration as both endpoints. Duplicate or full registrations fail." "190-203"
    ``WaitPush ``waitPush_proven ``WaitPushReasonable ``waitPush_weaken ``waitPush_reasonable,
  entry "linked-list-wait-head-first-registration" "pushfirst!(qr::ILLRef{WaitEntry}, val::WaitEntry)" "An initial head insertion uses the acquired registration as both endpoints. Duplicate or full registrations fail." "205-217"
    ``WaitPushFirst ``waitPushFirst_proven ``WaitPushFirstReasonable ``waitPushFirst_weaken ``waitPushFirst_reasonable,
  entry "linked-list-wait-head-singleton-removal" "popfirst!(qr::ILLRef{WaitEntry})" "Head removal releases a sole registration and clears both endpoints; an empty head raises an error." "219-228"
    ``WaitHeadPop ``waitHeadPop_proven ``WaitHeadPopReasonable ``waitHeadPop_weaken ``waitHeadPop_reasonable,
  entry "linked-list-wait-tail-singleton-removal" "pop!(qr::ILLRef{WaitEntry})" "Tail removal releases a sole registration and clears both endpoints; an empty tail raises an error." "230-234"
    ``WaitTailPop ``waitTailPop_proven ``WaitTailPopReasonable ``waitTailPop_weaken ``waitTailPop_reasonable,
  entry "linked-list-wait-delete-registration" "list_deletefirst!(qr::ILLRef{WaitEntry}, val::WaitEntry)" "Deleting a sole registration clears both endpoints and releases its slot. Deleting an entry absent from that owner leaves the list unchanged." "239-270"
    ``WaitDelete ``waitDelete_proven ``WaitDeleteReasonable ``waitDelete_weaken ``waitDelete_reasonable,
  entry "linked-list-wait-owner-length" "length(qr::ILLRef{WaitEntry})" "Length counts precisely the nodes reachable through the requested owner's slots, using Int64 wrapping." "272-280"
    ``WaitLength ``waitLength_proven ``WaitLengthReasonable ``waitLength_weaken ``waitLength_reasonable,
  entry "linked-list-wait-active-emptiness" "_waitq_isempty(qr::ILLRef{WaitEntry})" "A well-formed wait queue is empty exactly when no reachable task is currently waiting on its entry." "284-293"
    ``WaitEmpty ``waitEmpty_proven ``WaitEmptyReasonable ``waitEmpty_weaken ``waitEmpty_reasonable
]

end JuliaLean.Proofs.base.linked_list.ExtendedContracts
