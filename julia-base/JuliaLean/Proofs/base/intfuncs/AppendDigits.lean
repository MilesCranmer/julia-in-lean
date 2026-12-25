import JuliaLean.Proofs.base.intfuncs.FormattingCommon

/-! ## Append-nine and shared store-schedule helpers -/

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

open JuliaLean
open JuliaLean.base.intfuncs.Models2Group16

private inductive BatchAppendStores {V Buf : Type} (buffer : Buf)
    (permitted : Sum (JInt .u8) V → Prop) :
    List JInt64 → List (FormattingStoreEvent V Buf) →
      Except JuliaLean.base.io.Error Unit → Prop where
  | done : BatchAppendStores buffer permitted [] [] (.ok ())
  | early (positions : List JInt64) (error : JuliaLean.base.io.Error) :
      BatchAppendStores buffer permitted positions [] (.error error)
  | failed (position : JInt64) (positions : List JInt64)
      (value : Sum (JInt .u8) V) (table : FormattingPairs)
      (error : JuliaLean.base.io.Error) (allowed : permitted value) :
      BatchAppendStores buffer permitted (position :: positions)
        [⟨buffer, value, position, table, .error error⟩] (.error error)
  | stored (position : JInt64) (positions : List JInt64)
      (value : Sum (JInt .u8) V) (table : FormattingPairs)
      (stores : List (FormattingStoreEvent V Buf))
      (outcome : Except JuliaLean.base.io.Error Unit)
      (allowed : permitted value)
      (rest : BatchAppendStores buffer permitted positions stores outcome) :
      BatchAppendStores buffer permitted (position :: positions)
        (⟨buffer, value, position, table, .ok ()⟩ :: stores) outcome

private theorem batchAppendStores_length {V Buf : Type} {buffer : Buf}
    {permitted : Sum (JInt .u8) V → Prop} {positions : List JInt64}
    {stores : List (FormattingStoreEvent V Buf)}
    {outcome : Except JuliaLean.base.io.Error Unit}
    (h : BatchAppendStores buffer permitted positions stores outcome) :
    stores.length ≤ positions.length := by
  induction h <;> simp_all

private theorem batchAppendStores_positions {V Buf : Type} {buffer : Buf}
    {permitted : Sum (JInt .u8) V → Prop} {positions : List JInt64}
    {stores : List (FormattingStoreEvent V Buf)}
    {outcome : Except JuliaLean.base.io.Error Unit}
    (h : BatchAppendStores buffer permitted positions stores outcome) :
    stores.map FormattingStoreEvent.position = positions.take stores.length := by
  induction h <;> simp_all

private theorem batchAppendStores_members {V Buf : Type} {buffer : Buf}
    {permitted : Sum (JInt .u8) V → Prop} {positions : List JInt64}
    {stores : List (FormattingStoreEvent V Buf)}
    {outcome : Except JuliaLean.base.io.Error Unit}
    (h : BatchAppendStores buffer permitted positions stores outcome) :
    ∀ event ∈ stores,
      event.buffer = buffer ∧ permitted event.value ∧ event.position ∈ positions := by
  induction h with
  | done => simp
  | early => simp
  | failed position positions value table error allowed =>
      intro event member
      simp only [List.mem_singleton] at member
      subst event
      exact ⟨rfl, allowed, by simp⟩
  | stored position positions value table stores outcome allowed rest ih =>
      intro event member
      simp only [List.mem_cons] at member
      rcases member with rfl | member
      · exact ⟨rfl, allowed, by simp⟩
      · obtain ⟨same, allowed, inside⟩ := ih event member
        exact ⟨same, allowed, by simp [inside]⟩

private theorem batchAppendStores_lastError {V Buf : Type} {buffer : Buf}
    {permitted : Sum (JInt .u8) V → Prop} {positions : List JInt64}
    {stores : List (FormattingStoreEvent V Buf)}
    {outcome : Except JuliaLean.base.io.Error Unit}
    (h : BatchAppendStores buffer permitted positions stores outcome) :
    ∀ event ∈ stores, ∀ error, event.result = .error error →
      stores.getLast? = some event := by
  induction h with
  | done => simp
  | early => simp
  | failed position positions value table failure allowed =>
      intro event member error equal
      simp only [List.mem_singleton] at member
      subst event
      rfl
  | stored position positions value table stores outcome allowed rest ih =>
      intro event member error equal
      simp only [List.mem_cons] at member
      rcases member with rfl | member
      · cases equal
      · have last := ih event member error equal
        cases stores with
        | nil => simp at member
        | cons first tail => simpa using last

private theorem batchAppendStores_success {V Buf : Type} {buffer : Buf}
    {permitted : Sum (JInt .u8) V → Prop} {positions : List JInt64}
    {stores : List (FormattingStoreEvent V Buf)}
    {outcome : Except JuliaLean.base.io.Error Unit}
    (h : BatchAppendStores buffer permitted positions stores outcome) :
    outcome = .ok () → stores.length = positions.length ∧
      ∀ event ∈ stores, event.result = .ok () := by
  induction h with
  | done => intro equal; exact ⟨rfl, by simp⟩
  | early => intro equal; cases equal
  | failed => intro equal; cases equal
  | stored position positions value table stores outcome allowed rest ih =>
      intro equal
      obtain ⟨length, successful⟩ := ih equal
      refine ⟨by simp [length], ?_⟩
      intro event member
      simp only [List.mem_cons] at member
      rcases member with rfl | member
      · rfl
      · exact successful event member

private theorem batchAppendStores_failure {V Buf : Type} {buffer : Buf}
    {permitted : Sum (JInt .u8) V → Prop} {positions : List JInt64}
    {stores : List (FormattingStoreEvent V Buf)} {error : JuliaLean.base.io.Error}
    {outcome : Except JuliaLean.base.io.Error Unit}
    (h : BatchAppendStores buffer permitted positions stores outcome) :
    outcome = .error error →
      ∀ event ∈ stores, event.result = .error error ∨ event.result = .ok () := by
  induction h with
  | done => intro equal; cases equal
  | early => intro equal; simp
  | failed position positions value table failure allowed =>
      intro equal
      cases equal
      intro event member
      simp only [List.mem_singleton] at member
      subst event
      exact Or.inl rfl
  | stored position positions value table stores outcome allowed rest ih =>
      intro equal
      intro event member
      simp only [List.mem_cons] at member
      rcases member with rfl | member
      · exact Or.inr rfl
      · exact ih equal event member

private theorem batchAppendStores_nodup {V Buf : Type} {buffer : Buf}
    {permitted : Sum (JInt .u8) V → Prop} {positions : List JInt64}
    {stores : List (FormattingStoreEvent V Buf)}
    {outcome : Except JuliaLean.base.io.Error Unit}
    (h : BatchAppendStores buffer permitted positions stores outcome)
    (distinct : positions.Nodup) :
    (stores.map FormattingStoreEvent.position).Nodup := by
  revert distinct
  induction h with
  | done => intro distinct; simp
  | early => intro distinct; simp
  | failed => intro distinct; simp
  | stored position positions value table stores outcome allowed rest ih =>
      intro distinct
      rcases List.nodup_cons.mp distinct with ⟨outside, distinct⟩
      apply List.nodup_cons.mpr
      constructor
      · intro member
        obtain ⟨event, hevent, equal⟩ := List.mem_map.mp member
        have inside := (batchAppendStores_members rest event hevent).2.2
        change event.position = position at equal
        exact outside (equal ▸ inside)
      · exact ih distinct

private def BatchAppendPost {W V Buf Other R : Type}
    (buffer : Buf) (permitted : Sum (JInt .u8) V → Prop)
    (positions : List JInt64)
    (initial : List (FormattingAppendEvent V Buf Other)) (accepted : R → Prop) :
    Option (Except
      (JuliaLean.base.io.Error × FormattingAppendWorld (W × List (FormattingAppendEvent V Buf Other)))
      (R × FormattingAppendWorld (W × List (FormattingAppendEvent V Buf Other)))) → Prop
  | none => True
  | some (.ok (value, ((_, trace), _))) =>
      ∃ stores, trace = initial ++ stores.map FormattingAppendEvent.store ∧
        BatchAppendStores buffer permitted positions stores (.ok ()) ∧ accepted value
  | some (.error (error, ((_, trace), _))) =>
      ∃ stores, trace = initial ++ stores.map FormattingAppendEvent.store ∧
        BatchAppendStores buffer permitted positions stores (.error error)

private theorem batchAppendBind_sum {W A B C R : Type}
    (choice : Sum A B) (left : A → JuliaLean.base.io.M W C)
    (right : B → JuliaLean.base.io.M W C) (next : C → JuliaLean.base.io.M W R) :
    ((match choice with
      | .inl value => left value
      | .inr value => right value) >>= next) =
    (match choice with
      | .inl value => left value >>= next
      | .inr value => right value >>= next) := by
  cases choice <;> rfl

private theorem batchAppendLift_bind {W E A B : Type}
    (action : JuliaLean.base.io.M (FormattingAppendWorld W) A)
    (next : A → JuliaLean.base.io.M (FormattingAppendWorld W) B) :
    liftAppendObservation (E := E) (action >>= next) =
      (liftAppendObservation action >>= fun value => liftAppendObservation (next value)) := by
  funext world
  rcases world with ⟨⟨world, trace⟩, table⟩
  simp only [liftAppendObservation, io_bind]
  cases action (world, table) with
  | none => rfl
  | some result =>
      cases result with
      | error failure => rcases failure with ⟨error, world, table⟩; rfl
      | ok success => rcases success with ⟨value, world, table⟩; rfl

private theorem batchAppendLift_pure {W E A : Type} (value : A) :
    liftAppendObservation (W := W) (E := E) (pure value) = pure value := rfl

private theorem batchAppendLift_throw {W E A : Type} (error : JuliaLean.base.io.Error) :
    liftAppendObservation (W := W) (E := E) (A := A) (throw error) = throw error := rfl

private theorem batchAppendLift_if {W E A : Type} (condition : Prop) [Decidable condition]
    (yes no : JuliaLean.base.io.M (FormattingAppendWorld W) A) :
    liftAppendObservation (E := E) (if condition then yes else no) =
      if condition then liftAppendObservation yes else liftAppendObservation no := by
  split <;> rfl

private theorem batchAppendRead_lift {W E : Type} (index : JInt64) :
    formattingReadPair (W := W × List E) index =
      liftAppendObservation (E := E) (formattingReadPair (W := W) index) := by
  funext world
  rcases world with ⟨⟨world, trace⟩, table⟩
  unfold formattingReadPair liftAppendObservation
  dsimp only
  cases (JuliaLean.base.essentials.getindexArray false (formattingPairsArray table) index).run
      (formattingPairsHeap table) with
  | none => rfl
  | some result =>
      cases result with
      | error failure => rfl
      | ok success =>
          rcases success with ⟨value, heap⟩
          cases value <;> rfl

private theorem batchAppendSilent_bind {W V Buf Other A R : Type}
    (buffer : Buf) (permitted : Sum (JInt .u8) V → Prop) (positions : List JInt64)
    (trace : List (FormattingAppendEvent V Buf Other)) (accepted : R → Prop)
    (action : JuliaLean.base.io.M (FormattingAppendWorld W) A)
    (next : A → JuliaLean.base.io.M
      (FormattingAppendWorld (W × List (FormattingAppendEvent V Buf Other))) R)
    (world : W) (table : FormattingPairs)
    (after : ∀ value world table,
      BatchAppendPost buffer permitted positions trace accepted
        (next value ((world, trace), table))) :
    BatchAppendPost buffer permitted positions trace accepted
      ((liftAppendObservation action >>= next) ((world, trace), table)) := by
  simp only [io_bind, liftAppendObservation]
  cases action (world, table) with
  | none => trivial
  | some result =>
      cases result with
      | error failure =>
          rcases failure with ⟨error, world, table⟩
          exact ⟨[], by simp, .early positions error⟩
      | ok success =>
          rcases success with ⟨value, world, table⟩
          exact after value world table

private theorem batchAppendPure {W V Buf Other R : Type}
    (buffer : Buf) (permitted : Sum (JInt .u8) V → Prop)
    (trace : List (FormattingAppendEvent V Buf Other)) (accepted : R → Prop)
    (value : R) (world : W) (table : FormattingPairs) (valid : accepted value) :
    BatchAppendPost buffer permitted [] trace accepted
      ((pure value : JuliaLean.base.io.M
        (FormattingAppendWorld (W × List (FormattingAppendEvent V Buf Other))) R)
        ((world, trace), table)) :=
  ⟨[], by simp, .done, valid⟩

private theorem batchAppendPost_cons {W V Buf Other R : Type}
    (buffer : Buf) (permitted : Sum (JInt .u8) V → Prop)
    (position : JInt64) (positions : List JInt64)
    (value : Sum (JInt .u8) V) (table : FormattingPairs)
    (trace : List (FormattingAppendEvent V Buf Other)) (accepted : R → Prop)
    (result : Option (Except
      (JuliaLean.base.io.Error × FormattingAppendWorld (W × List (FormattingAppendEvent V Buf Other)))
      (R × FormattingAppendWorld (W × List (FormattingAppendEvent V Buf Other)))))
    (allowed : permitted value)
    (h : BatchAppendPost buffer permitted positions
      (trace ++ [.store ⟨buffer, value, position, table, .ok ()⟩]) accepted result) :
    BatchAppendPost buffer permitted (position :: positions) trace accepted result := by
  cases result with
  | none => trivial
  | some result =>
      cases result with
      | error failure =>
          rcases failure with ⟨error, ⟨world, final⟩, afterTable⟩
          obtain ⟨stores, equal, run⟩ := h
          refine ⟨⟨buffer, value, position, table, .ok ()⟩ :: stores, ?_,
            .stored position positions value table stores (.error error) allowed run⟩
          simpa only [List.map_cons, List.append_assoc, List.singleton_append] using equal
      | ok success =>
          rcases success with ⟨returned, ⟨world, final⟩, afterTable⟩
          obtain ⟨stores, equal, run, valid⟩ := h
          refine ⟨⟨buffer, value, position, table, .ok ()⟩ :: stores, ?_,
            .stored position positions value table stores (.ok ()) allowed run, valid⟩
          simpa only [List.map_cons, List.append_assoc, List.singleton_append] using equal

private theorem batchAppendStore_run {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (buffer : Buf) (value : Sum (JInt .u8) V) (position : JInt64)
    (world : W) (trace : List (FormattingAppendEvent V Buf Other)) (table : FormattingPairs) :
    (observeFormattingAppend ops).store buffer value position ((world, trace), table) =
      match ops.store buffer value position (world, table) with
      | none => none
      | some (.error (error, afterWorld, afterTable)) =>
          some (.error (error, ((afterWorld,
            trace ++ [.store ⟨buffer, value, position, table, .error error⟩]), afterTable)))
      | some (.ok (result, afterWorld, afterTable)) =>
          some (.ok (result, ((afterWorld,
            trace ++ [.store ⟨buffer, value, position, table, .ok result⟩]), afterTable))) := by
  simp only [observeFormattingAppend, io_bind, JuliaLean.base.io.getWorld,
    recordAppendObservation, recordCall_apply]
  cases ops.store buffer value position (world, table) with
  | none => rfl
  | some result =>
      cases result with
      | error failure => rcases failure with ⟨error, world, table⟩; rfl
      | ok success => rcases success with ⟨value, world, table⟩; rfl

private theorem batchAppendStore_bind {W V Iter State Buf Other R : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (buffer : Buf) (permitted : Sum (JInt .u8) V → Prop)
    (position : JInt64) (positions : List JInt64)
    (value : Sum (JInt .u8) V) (allowed : permitted value)
    (trace : List (FormattingAppendEvent V Buf Other)) (accepted : R → Prop)
    (next : Unit → JuliaLean.base.io.M
      (FormattingAppendWorld (W × List (FormattingAppendEvent V Buf Other))) R)
    (world : W) (table : FormattingPairs)
    (after : ∀ afterWorld afterTable,
      BatchAppendPost buffer permitted positions
        (trace ++ [.store ⟨buffer, value, position, table, .ok ()⟩]) accepted
        (next () ((afterWorld,
          trace ++ [.store ⟨buffer, value, position, table, .ok ()⟩]), afterTable))) :
    BatchAppendPost buffer permitted (position :: positions) trace accepted
      (((observeFormattingAppend ops).store buffer value position >>= next)
        ((world, trace), table)) := by
  simp only [io_bind, batchAppendStore_run]
  cases ops.store buffer value position (world, table) with
  | none => trivial
  | some result =>
      cases result with
      | error failure =>
          rcases failure with ⟨error, afterWorld, afterTable⟩
          exact ⟨[⟨buffer, value, position, table, .error error⟩], rfl,
            .failed position positions value table error allowed⟩
      | ok success =>
          rcases success with ⟨result, afterWorld, afterTable⟩
          cases result
          apply batchAppendPost_cons buffer permitted position positions value table
            trace accepted _ allowed
          exact after afterWorld afterTable

private theorem batchAppendLift_sum {W E A B R : Type} (choice : Sum A B)
    (left : A → JuliaLean.base.io.M (FormattingAppendWorld W) R)
    (right : B → JuliaLean.base.io.M (FormattingAppendWorld W) R) :
    liftAppendObservation (E := E) (match choice with
      | .inl value => left value
      | .inr value => right value) =
      match choice with
      | .inl value => liftAppendObservation (left value)
      | .inr value => liftAppendObservation (right value) := by
  cases choice <;> rfl

private def batchAppendPairRead {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other) (digits : V) :
    JuliaLean.base.io.M (FormattingAppendWorld W) (V × JInt .u16) := do
  let pair ← ops.divrem100 digits (JuliaLean.base.int.lit .u8 0x64)
  let (d, c) ← formattingDivremPair ops pair
  let digits ← ops.oftype digits d
  let candidate ← ops.remInt c
  let c ← match candidate with
    | .inl c => pure c
    | .inr _ => throw (.foreignError "TypeError" "typeassert Int")
  let cell ← formattingReadPair
    (JuliaLean.base.int.add c (JuliaLean.base.int.lit .i64 1))
  pure (digits, cell)

private theorem batchAppendPairRead_lift {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other) (digits : V) :
    batchAppendPairRead (observeFormattingAppend ops) digits =
      liftAppendObservation (batchAppendPairRead ops digits) := by
  simp only [batchAppendPairRead, formattingDivremPair, observeFormattingAppend,
    batchAppendLift_bind, batchAppendLift_sum, batchAppendLift_pure,
    batchAppendLift_throw, batchAppendRead_lift]
  congr 1
  funext pair
  congr 1
  funext values
  congr 1
  funext digits
  congr 1
  funext candidate
  cases candidate <;>
    simp only [batchAppendLift_bind, batchAppendLift_pure, batchAppendLift_throw,
      batchAppendRead_lift]

private def batchAppendOddRead {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other) (digits : V) :
    JuliaLean.base.io.M (FormattingAppendWorld W) V := do
  let rem ← ops.remTen digits (JuliaLean.base.int.lit .u8 0xa)
  let rem ← ops.remByte rem
  ops.addByte (JuliaLean.base.int.lit .u8 0x30) rem

private theorem batchAppendOddRead_lift {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other) (digits : V) :
    batchAppendOddRead (observeFormattingAppend ops) digits =
      liftAppendObservation (batchAppendOddRead ops digits) := by
  simp only [batchAppendOddRead, observeFormattingAppend, batchAppendLift_bind]

private def batchAppendCLoop {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other) (buffer : Buf) (pos : JInt64) :
    JInt64 × V → JuliaLean.base.io.M (FormattingAppendWorld W)
      (Sum (JInt64 × V) (JInt64 × V)) := fun (i, digits) => do
  if JuliaLean.base.int.le (JuliaLean.base.int.lit .i64 2) i then
    let (digits, cell) ← batchAppendPairRead ops digits
    let left := JuliaLean.base.int.sub (JuliaLean.base.int.add pos i)
      (JuliaLean.base.int.lit .i64 2)
    ops.store buffer (.inl (JuliaLean.base.int.remT .u8 cell)) left
    let high := JuliaLean.base.int.remT .u8
      (JuliaLean.base.int.shr_BitUnsigned_BitUnsigned cell (JuliaLean.base.int.lit .u8 8))
    let right := JuliaLean.base.int.sub (JuliaLean.base.int.add pos i)
      (JuliaLean.base.int.lit .i64 1)
    ops.store buffer (.inl high) right
    pure (.inr (JuliaLean.base.int.sub i (JuliaLean.base.int.lit .i64 2), digits))
  else pure (.inl (i, digits))

private def batchAppendCTail {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other) (buffer : Buf)
    (pos : JInt64) : JInt64 × V → JuliaLean.base.io.M (FormattingAppendWorld W) JInt64 :=
  fun (i, digits) => do
    if JuliaLean.base.int.eq i (JuliaLean.base.int.lit .i64 1) then
      let digit ← batchAppendOddRead ops digits
      ops.store buffer (.inr digit) pos
    pure (JuliaLean.base.int.add pos (JuliaLean.base.int.lit .i64 9))

private def batchAppendCPositions (pos : JInt64) : Nat → List JInt64
  | 0 => [pos]
  | n + 1 =>
      JuliaLean.base.int.sub
        (JuliaLean.base.int.add pos (JuliaLean.base.int.lit .i64 (2 * (n : Int) + 3)))
        (JuliaLean.base.int.lit .i64 2) ::
      JuliaLean.base.int.sub
        (JuliaLean.base.int.add pos (JuliaLean.base.int.lit .i64 (2 * (n : Int) + 3)))
        (JuliaLean.base.int.lit .i64 1) :: batchAppendCPositions pos n

private def batchAppendNineReturn (pos returned : JInt64) : Prop :=
  (returned.val - pos.val - 9) % (2 ^ 64 : Int) = 0

private theorem batchAppendNineReturn_add (pos : JInt64) :
    batchAppendNineReturn pos (JuliaLean.base.int.add pos (JuliaLean.base.int.lit .i64 9)) := by
  unfold batchAppendNineReturn
  rw [JuliaLean.base.int.add, JuliaLean.Proofs.base.int.add_int_val,
    batchAppendSmallLit 9 (by decide) (by decide)]
  have h := Int.emod_eq_zero_of_dvd (opusRing.wrap_dvd .i64 (pos.val + 9))
  change (wrapInt .i64 (pos.val + 9) - (pos.val + 9)) % (2 ^ 64 : Int) = 0 at h
  have same : wrapInt .i64 (pos.val + 9) - pos.val - 9 =
      wrapInt .i64 (pos.val + 9) - (pos.val + 9) := by omega
  rw [same]
  exact h

private theorem batchAppendCounter_step (n : Nat) (small : n ≤ 4) :
    JuliaLean.base.int.sub (JuliaLean.base.int.lit .i64 (2 * (n : Int) + 3))
        (JuliaLean.base.int.lit .i64 2) =
      JuliaLean.base.int.lit .i64 (2 * (n : Int) + 1) := by
  apply Subtype.ext
  rw [JuliaLean.base.int.sub, JuliaLean.Proofs.base.int.sub_int_val,
    batchAppendSmallLit (2 * (n : Int) + 3) (by omega) (by omega),
    batchAppendSmallLit 2 (by decide) (by decide),
    batchAppendSmallLit (2 * (n : Int) + 1) (by omega) (by omega)]
  rw [show 2 * (n : Int) + 3 - 2 = 2 * (n : Int) + 1 by omega]
  exact wrapInt_of_inRange .i64 _ ⟨by change -9223372036854775808 ≤ _; omega,
    by change _ ≤ 9223372036854775807; omega⟩

private theorem batchAppendCTail_one {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (buffer : Buf) (pos : JInt64) (digits : V)
    (world : W) (trace : List (FormattingAppendEvent V Buf Other)) (table : FormattingPairs) :
    BatchAppendPost buffer (fun _ => True) [pos] trace (batchAppendNineReturn pos)
      (batchAppendCTail (observeFormattingAppend ops) buffer pos
        (JuliaLean.base.int.lit .i64 1, digits) ((world, trace), table)) := by
  simp only [batchAppendCTail, JuliaLean.Proofs.base.int.eq_eq,
    decide_true, ite_true, batchAppendOddRead_lift, batchAppendBind_assoc]
  apply batchAppendSilent_bind
  intro digit afterWorld afterTable
  apply batchAppendStore_bind ops buffer (fun _ => True) pos [] (.inr digit) trivial
  intro finalWorld finalTable
  apply batchAppendPure
  exact batchAppendNineReturn_add pos

private theorem batchAppendC_nine_eq {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (buffer : Buf) (pos : JInt64) (digits : V) :
    appendCDigits ops (JuliaLean.base.int.lit .i64 9) digits buffer pos =
      (JuliaLean.base.io.whileLoop (batchAppendCLoop ops buffer pos)
        (JuliaLean.base.int.lit .i64 9, digits) >>= batchAppendCTail ops buffer pos) := by
  unfold appendCDigits batchAppendCLoop batchAppendCTail batchAppendPairRead batchAppendOddRead
  simp only [batchAppendBind_assoc, batchAppendBind_sum, batchAppendPure_bind]
  congr 1
  apply congrArg (fun step => JuliaLean.base.io.whileLoop step
    (JuliaLean.base.int.lit .i64 9, digits))
  funext state
  by_cases guard : JuliaLean.base.int.le (JuliaLean.base.int.lit .i64 2) state.1 = true
  · simp only [guard, ite_true]
    congr 1
    funext pair
    congr 1
    funext values
    congr 1
    funext converted
    congr 1
    funext index
    cases index <;> simp only [batchAppendBind_assoc, batchAppendPure_bind]
  · simp only [guard, Bool.false_eq_true, ite_false]

private theorem batchAppendWhile_bind {W S A B : Type}
    (step : S → JuliaLean.base.io.M W (Sum A S))
    (state : S) (next : A → JuliaLean.base.io.M W B) :
    (JuliaLean.base.io.whileLoop step state >>= next) =
      (step state >>= fun result => match result with
        | .inl value => next value
        | .inr state => JuliaLean.base.io.whileLoop step state >>= next) := by
  funext world
  simp only [io_bind]
  conv => lhs; rw [JuliaLean.base.io.whileLoop.eq_def]
  cases run : step state world with
  | none => rfl
  | some result =>
      cases result with
      | error failure => rfl
      | ok success =>
          rcases success with ⟨result, world⟩
          cases result <;> simp only [io_bind] <;> rfl

private theorem batchAppendCLoop_one {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (buffer : Buf) (pos : JInt64) (digits : V) :
    batchAppendCLoop ops buffer pos (JuliaLean.base.int.lit .i64 1, digits) =
      pure (.inl (JuliaLean.base.int.lit .i64 1, digits)) := by
  have guard : JuliaLean.base.int.le (JuliaLean.base.int.lit .i64 2)
      (JuliaLean.base.int.lit .i64 1) = false := by
    rw [JuliaLean.Proofs.base.int.le_eq,
      batchAppendSmallLit 2 (by omega) (by omega),
      batchAppendSmallLit 1 (by omega) (by omega)]
    rfl
  simp only [batchAppendCLoop, guard, Bool.false_eq_true, ite_false]

private theorem batchAppendCLoop_next {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (buffer : Buf) (pos : JInt64) (digits : V) (n : Nat) (small : n ≤ 4) :
    batchAppendCLoop ops buffer pos
      (JuliaLean.base.int.lit .i64 (2 * (n : Int) + 3), digits) = (do
        let (digits, cell) ← batchAppendPairRead ops digits
        let left := JuliaLean.base.int.sub
          (JuliaLean.base.int.add pos (JuliaLean.base.int.lit .i64 (2 * (n : Int) + 3)))
          (JuliaLean.base.int.lit .i64 2)
        ops.store buffer (.inl (JuliaLean.base.int.remT .u8 cell)) left
        let high := JuliaLean.base.int.remT .u8
          (JuliaLean.base.int.shr_BitUnsigned_BitUnsigned cell (JuliaLean.base.int.lit .u8 8))
        let right := JuliaLean.base.int.sub
          (JuliaLean.base.int.add pos (JuliaLean.base.int.lit .i64 (2 * (n : Int) + 3)))
          (JuliaLean.base.int.lit .i64 1)
        ops.store buffer (.inl high) right
        pure (.inr (JuliaLean.base.int.lit .i64 (2 * (n : Int) + 1), digits))) := by
  have guard : JuliaLean.base.int.le (JuliaLean.base.int.lit .i64 2)
      (JuliaLean.base.int.lit .i64 (2 * (n : Int) + 3)) = true := by
    rw [JuliaLean.Proofs.base.int.le_eq,
      batchAppendSmallLit 2 (by omega) (by omega),
      batchAppendSmallLit (2 * (n : Int) + 3) (by omega) (by omega)]
    simp only [decide_eq_true_eq]
    omega
  simp only [batchAppendCLoop, guard, ite_true, batchAppendCounter_step n small]

private theorem batchAppendC_small {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other) (buffer : Buf) (pos : JInt64) :
    ∀ (n : Nat), n ≤ 4 → ∀ (digits : V) (world : W)
      (trace : List (FormattingAppendEvent V Buf Other)) (table : FormattingPairs),
      BatchAppendPost buffer (fun _ => True) (batchAppendCPositions pos n) trace
        (batchAppendNineReturn pos)
        ((JuliaLean.base.io.whileLoop (batchAppendCLoop (observeFormattingAppend ops) buffer pos)
          (JuliaLean.base.int.lit .i64 (2 * (n : Int) + 1), digits) >>=
            batchAppendCTail (observeFormattingAppend ops) buffer pos)
          ((world, trace), table))
  | 0, small, digits, world, trace, table => by
      change BatchAppendPost buffer (fun _ => True) [pos] trace
        (batchAppendNineReturn pos)
        ((JuliaLean.base.io.whileLoop (batchAppendCLoop (observeFormattingAppend ops) buffer pos)
          (JuliaLean.base.int.lit .i64 1, digits) >>=
            batchAppendCTail (observeFormattingAppend ops) buffer pos)
          ((world, trace), table))
      rw [batchAppendWhile_bind, batchAppendCLoop_one]
      simp only [batchAppendPure_bind]
      exact batchAppendCTail_one ops buffer pos digits world trace table
  | n + 1, small, digits, world, trace, table => by
      have hcounter : 2 * ((n + 1 : Nat) : Int) + 1 = 2 * (n : Int) + 3 := by omega
      have hsmall : n ≤ 4 := by omega
      simp only [hcounter, batchAppendCPositions]
      rw [batchAppendWhile_bind, batchAppendCLoop_next _ _ _ _ n hsmall]
      simp only [batchAppendPairRead_lift, batchAppendBind_assoc, batchAppendPure_bind]
      apply batchAppendSilent_bind
      rintro ⟨nextDigits, cell⟩ afterWorld afterTable
      apply batchAppendStore_bind ops buffer (fun _ => True) _ _
        (.inl (JuliaLean.base.int.remT .u8 cell)) trivial
      intro middleWorld middleTable
      apply batchAppendStore_bind ops buffer (fun _ => True) _ _
        (.inl (JuliaLean.base.int.remT .u8
          (JuliaLean.base.int.shr_BitUnsigned_BitUnsigned cell (JuliaLean.base.int.lit .u8 8)))) trivial
      intro finalWorld finalTable
      exact batchAppendC_small ops buffer pos n hsmall nextDigits finalWorld _ finalTable

private theorem batchAppendC_nine_schedule {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (buffer : Buf) (pos : JInt64) (digits : V)
    (world : W) (trace : List (FormattingAppendEvent V Buf Other)) (table : FormattingPairs) :
    BatchAppendPost buffer (fun _ => True) (batchAppendCPositions pos 4) trace
      (batchAppendNineReturn pos)
      (appendCDigits (observeFormattingAppend ops) (JuliaLean.base.int.lit .i64 9)
        digits buffer pos ((world, trace), table)) := by
  rw [batchAppendC_nine_eq]
  exact batchAppendC_small ops buffer pos 4 (by decide) digits world trace table

private def batchAppendPosition (pos : JInt64) (offset : Nat) : JInt64 :=
  JInt.wrap .i64 (pos.val + (offset : Int))

private theorem batchAppendPosition_zero (pos : JInt64) : batchAppendPosition pos 0 = pos := by
  apply Subtype.ext
  change wrapInt .i64 (pos.val + 0) = pos.val
  rw [Int.add_zero]
  exact JuliaLean.Proofs.base.int.wrapInt_val pos

private theorem batchAppendPosition_step (pos : JInt64) (offset : Nat) :
    JuliaLean.base.int.add (batchAppendPosition pos offset) (JuliaLean.base.int.lit .i64 1) =
      batchAppendPosition pos (offset + 1) := by
  apply Subtype.ext
  rw [JuliaLean.base.int.add, JuliaLean.Proofs.base.int.add_int_val,
    batchAppendSmallLit 1 (by decide) (by decide)]
  change wrapInt .i64 (wrapInt .i64 (pos.val + (offset : Int)) + 1) =
    wrapInt .i64 (pos.val + ((offset + 1 : Nat) : Int))
  rw [JuliaLean.Proofs.base.int.wrapInt_add_left]
  congr 1
  omega

private theorem batchAppendPosition_mod (pos : JInt64) (offset : Nat) :
    ((batchAppendPosition pos offset).val - pos.val - (offset : Int)) % (2 ^ 64 : Int) = 0 := by
  have h := Int.emod_eq_zero_of_dvd (opusRing.wrap_dvd .i64 (pos.val + (offset : Int)))
  change (wrapInt .i64 (pos.val + (offset : Int)) - (pos.val + (offset : Int))) %
    (2 ^ 64 : Int) = 0 at h
  change (wrapInt .i64 (pos.val + (offset : Int)) - pos.val - (offset : Int)) %
    (2 ^ 64 : Int) = 0
  have same : wrapInt .i64 (pos.val + (offset : Int)) - pos.val - (offset : Int) =
      wrapInt .i64 (pos.val + (offset : Int)) - (pos.val + (offset : Int)) := by omega
  rw [same]
  exact h

private theorem batchAppendPosition_injective (pos : JInt64) {a b : Nat}
    (ha : a < 9) (hb : b < 9)
    (equal : batchAppendPosition pos a = batchAppendPosition pos b) : a = b := by
  have first := batchAppendPosition_mod pos a
  have second := batchAppendPosition_mod pos b
  have same := congrArg (fun value : JInt64 => value.val) equal
  omega

private theorem batchAppendMap_nodup {A B : Type} (f : A → B) (values : List A)
    (distinct : values.Nodup)
    (injective : ∀ a ∈ values, ∀ b ∈ values, f a = f b → a = b) :
    (values.map f).Nodup := by
  revert distinct injective
  induction values with
  | nil => intros; simp
  | cons head tail ih =>
      intro distinct injective
      rcases List.nodup_cons.mp distinct with ⟨outside, rest⟩
      apply List.nodup_cons.mpr
      constructor
      · intro member
        obtain ⟨other, inside, equal⟩ := List.mem_map.mp member
        have same : other = head := injective other (by simp [inside]) head (by simp) equal
        exact outside (same ▸ inside)
      · apply ih rest
        intro a ha b hb equal
        exact injective a (by simp [ha]) b (by simp [hb]) equal

private theorem batchAppendSubAdd (pos : JInt64) (a b : Int)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 128) (hb0 : 0 ≤ b) (hb1 : b ≤ 128) :
    JuliaLean.base.int.sub
        (JuliaLean.base.int.add pos (JuliaLean.base.int.lit .i64 a))
        (JuliaLean.base.int.lit .i64 b) = JInt.wrap .i64 (pos.val + a - b) := by
  apply Subtype.ext
  rw [JuliaLean.base.int.sub, JuliaLean.base.int.add,
    JuliaLean.Proofs.base.int.sub_int_val, JuliaLean.Proofs.base.int.add_int_val,
    batchAppendSmallLit a ha0 ha1, batchAppendSmallLit b hb0 hb1]
  exact JuliaLean.Proofs.base.int.wrapInt_sub_left .i64 _ _

private def batchAppendCOffsets : List Nat := [7, 8, 5, 6, 3, 4, 1, 2, 0]

private theorem batchAppendCOffsets_bound : ∀ k ∈ batchAppendCOffsets, k < 9 := by
  simp [batchAppendCOffsets]

private theorem batchAppendCPositions_four (pos : JInt64) :
    batchAppendCPositions pos 4 = batchAppendCOffsets.map (batchAppendPosition pos) := by
  have hself : JInt.wrap .i64 pos.val = pos := by
    apply Subtype.ext
    exact JuliaLean.Proofs.base.int.wrapInt_val pos
  simp (disch := decide) only [batchAppendCPositions, batchAppendCOffsets, List.map_cons,
    List.map_nil, batchAppendSubAdd, batchAppendPosition, Int.add_sub_assoc,
    Int.reduceMul, Int.reduceSub, Int.reduceAdd]
  congr <;> first | rfl | simpa only [Int.natCast_zero, Int.add_zero] using hself.symm

private theorem batchAppendCPositions_four_length (pos : JInt64) :
    (batchAppendCPositions pos 4).length = 9 := by
  rw [batchAppendCPositions_four, List.length_map]
  rfl

private theorem batchAppendCPositions_four_nodup (pos : JInt64) :
    (batchAppendCPositions pos 4).Nodup := by
  rw [batchAppendCPositions_four]
  apply batchAppendMap_nodup
  · decide
  · intro a ha b hb equal
    exact batchAppendPosition_injective pos
      (batchAppendCOffsets_bound a ha) (batchAppendCOffsets_bound b hb) equal

private theorem batchAppendSchedule_bounds {V Buf : Type} {buffer : Buf}
    {permitted : Sum (JInt .u8) V → Prop} {positions : List JInt64}
    {stores : List (FormattingStoreEvent V Buf)}
    {outcome : Except JuliaLean.base.io.Error Unit}
    (pos : JInt64) (run : BatchAppendStores buffer permitted positions stores outcome)
    (length : positions.length = 9) (distinct : positions.Nodup)
    (inside : ∀ position ∈ positions, ∃ k : Nat, k < 9 ∧
      (position.val - pos.val - (k : Int)) % (2 ^ 64 : Int) = 0) :
    FormattingAppendStoreBounds (JuliaLean.base.int.lit .i64 9) buffer pos stores := by
  have small : (JuliaLean.base.int.lit .i64 9).val.toNat = 9 := by
    rw [batchAppendSmallLit 9 (by decide) (by decide)]
    rfl
  refine ⟨?_, batchAppendStores_nodup run distinct, ?_, batchAppendStores_lastError run⟩
  · rw [small]
    simpa only [length] using batchAppendStores_length run
  · intro event member
    obtain ⟨same, allowed, within⟩ := batchAppendStores_members run event member
    obtain ⟨k, hk, congruent⟩ := inside event.position within
    exact ⟨same, k, by simpa only [small] using hk, congruent⟩

private theorem batchAppendC_four_bounds {V Buf : Type} {buffer : Buf}
    {stores : List (FormattingStoreEvent V Buf)}
    {outcome : Except JuliaLean.base.io.Error Unit}
    (pos : JInt64)
    (run : BatchAppendStores buffer (fun _ => True) (batchAppendCPositions pos 4) stores outcome) :
    FormattingAppendStoreBounds (JuliaLean.base.int.lit .i64 9) buffer pos stores := by
  apply batchAppendSchedule_bounds pos run (batchAppendCPositions_four_length pos)
    (batchAppendCPositions_four_nodup pos)
  intro position member
  rw [batchAppendCPositions_four] at member
  obtain ⟨k, inside, equal⟩ := List.mem_map.mp member
  subst position
  exact ⟨k, batchAppendCOffsets_bound k inside, batchAppendPosition_mod pos k⟩

private theorem batchAppendStores_map {V Buf Other : Type}
    (stores : List (FormattingStoreEvent V Buf)) :
    formattingAppendStores (Other := Other) (stores.map FormattingAppendEvent.store) = stores := by
  induction stores with
  | nil => rfl
  | cons first tail ih => simpa [formattingAppendStores] using congrArg (List.cons first) ih

private theorem batchAppendStores_append {V Buf Other : Type}
    (left right : List (FormattingAppendEvent V Buf Other)) :
    formattingAppendStores (left ++ right) = formattingAppendStores left ++ formattingAppendStores right := by
  simp [formattingAppendStores, List.filterMap_append]

private def batchAppendZeroPositions (pos : JInt64) : Nat → Nat → List JInt64
  | 0, _ => []
  | count + 1, offset =>
      batchAppendPosition pos offset :: batchAppendZeroPositions pos count (offset + 1)

private def batchAppendZeroValue {V : Type} (value : Sum (JInt .u8) V) : Prop :=
  value = .inl (JuliaLean.base.int.lit .u8 0x30)

private theorem batchAppendZero_fold {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other) (buffer : Buf) (pos : JInt64) :
    ∀ (count offset first : Nat), offset + count = 9 → ∀ (world : W)
      (trace : List (FormattingAppendEvent V Buf Other)) (table : FormattingPairs),
      BatchAppendPost buffer batchAppendZeroValue (batchAppendZeroPositions pos count offset)
        trace (batchAppendNineReturn pos)
        (batchSmallRange_fold (fun current _ => do
          (observeFormattingAppend ops).store buffer
            (.inl (JuliaLean.base.int.lit .u8 0x30)) current
          pure (JuliaLean.base.int.add current (JuliaLean.base.int.lit .i64 1)))
          count first (batchAppendPosition pos offset) ((world, trace), table))
  | 0, offset, first, total, world, trace, table => by
      have finalOffset : offset = 9 := by omega
      subst offset
      apply batchAppendPure
      exact batchAppendPosition_mod pos 9
  | count + 1, offset, first, total, world, trace, table => by
      simp only [batchSmallRange_fold, batchAppendZeroPositions,
        batchAppendBind_assoc, batchAppendPure_bind, batchAppendPosition_step]
      apply batchAppendStore_bind ops buffer batchAppendZeroValue
        (batchAppendPosition pos offset) _ (.inl (JuliaLean.base.int.lit .u8 0x30)) rfl
      intro afterWorld afterTable
      exact batchAppendZero_fold ops buffer pos count (offset + 1) (first + 1)
        (by omega) afterWorld _ afterTable

private theorem batchAppendZero_schedule {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (buffer : Buf) (pos : JInt64)
    (world : W) (trace : List (FormattingAppendEvent V Buf Other)) (table : FormattingPairs) :
    BatchAppendPost buffer batchAppendZeroValue (batchAppendZeroPositions pos 9 0)
      trace (batchAppendNineReturn pos)
      (formattingForNativeRange (JuliaLean.base.int.lit .i64 1)
        (JuliaLean.base.int.lit .i64 9) (fun current _ => do
          (observeFormattingAppend ops).store buffer
            (.inl (JuliaLean.base.int.lit .u8 0x30)) current
          pure (JuliaLean.base.int.add current (JuliaLean.base.int.lit .i64 1)))
        pos ((world, trace), table)) := by
  rw [batchSmallRange_nine_fold]
  simpa only [batchAppendPosition_zero] using
    batchAppendZero_fold ops buffer pos 9 0 1 rfl world trace table

private theorem batchAppendZero_positions (pos : JInt64) :
    batchAppendZeroPositions pos 9 0 = (List.range 9).map (batchAppendPosition pos) := rfl

private theorem batchAppendZero_positions_length (pos : JInt64) :
    (batchAppendZeroPositions pos 9 0).length = 9 := by
  rw [batchAppendZero_positions, List.length_map, List.length_range]

private theorem batchAppendZero_positions_nodup (pos : JInt64) :
    (batchAppendZeroPositions pos 9 0).Nodup := by
  rw [batchAppendZero_positions]
  apply batchAppendMap_nodup
  · decide
  · intro a ha b hb equal
    exact batchAppendPosition_injective pos (List.mem_range.mp ha) (List.mem_range.mp hb) equal

private theorem batchAppendZero_bounds {V Buf : Type} {buffer : Buf}
    {stores : List (FormattingStoreEvent V Buf)}
    {outcome : Except JuliaLean.base.io.Error Unit}
    (pos : JInt64)
    (run : BatchAppendStores buffer batchAppendZeroValue (batchAppendZeroPositions pos 9 0)
      stores outcome) :
    FormattingAppendStoreBounds (JuliaLean.base.int.lit .i64 9) buffer pos stores := by
  apply batchAppendSchedule_bounds pos run (batchAppendZero_positions_length pos)
    (batchAppendZero_positions_nodup pos)
  intro position member
  rw [batchAppendZero_positions] at member
  obtain ⟨k, inside, equal⟩ := List.mem_map.mp member
  subst position
  exact ⟨k, List.mem_range.mp inside, batchAppendPosition_mod pos k⟩

private theorem batchAppendZero_value {V Buf : Type} {buffer : Buf}
    {stores : List (FormattingStoreEvent V Buf)}
    {outcome : Except JuliaLean.base.io.Error Unit}
    (pos : JInt64)
    (run : BatchAppendStores buffer batchAppendZeroValue (batchAppendZeroPositions pos 9 0)
      stores outcome) :
    ∀ event ∈ stores, event.value = .inl (JuliaLean.base.int.lit .u8 0x30) := by
  intro event member
  exact (batchAppendStores_members run event member).2.1

private def BatchNinePost {W V Buf Other : Type} (digits : V) (buffer : Buf) (pos : JInt64)
    (observed : Option (Except
      (JuliaLean.base.io.Error × FormattingAppendWorld (W × List (FormattingAppendEvent V Buf Other)))
      (Sum JInt64 Other × FormattingAppendWorld (W × List (FormattingAppendEvent V Buf Other))))) : Prop :=
  match observed with
  | none => True
  | some result =>
    let trace := match result with | .ok (_, ((_, t), _)) => t | .error (_, ((_, t), _)) => t
    let stores := formattingAppendStores trace
    FormattingAppendStoreBounds (JuliaLean.base.int.lit .i64 9) buffer pos stores ∧
    (FormattingAppendEvent.zero digits (.ok true) ∈ trace →
      stores.map FormattingStoreEvent.position =
        ((List.range 9).map (fun k : Nat => JInt.wrap .i64 (pos.val + (k : Int)))).take stores.length ∧
      (∀ event ∈ stores, event.value = .inl (JuliaLean.base.int.lit .u8 0x30)) ∧
      (match result with
       | .ok (returned, _) => ∃ native, returned = .inl native ∧ stores.length = 9 ∧
           (native.val - pos.val - 9) % (2 ^ 64 : Int) = 0
       | .error _ => True)) ∧
    (match result with
     | .ok (returned, _) =>
         (stores.length = 9 ∧ ∃ native, returned = .inl native ∧
           (native.val - pos.val - 9) % (2 ^ 64 : Int) = 0) ∨
         (stores = [] ∧ trace.getLast? = some (.customC (JuliaLean.base.int.lit .i64 9)
           digits buffer pos (.ok returned)))
     | .error (error, _) => ∀ event ∈ stores,
         event.result = .error error ∨ event.result = .ok ())

private theorem batchAppendStores_zeroPrefix {V Buf Other : Type}
    (digits : V) (answer : Except JuliaLean.base.io.Error Bool)
    (stores : List (FormattingStoreEvent V Buf)) :
    formattingAppendStores (Other := Other)
      ([.zero digits answer] ++ stores.map FormattingAppendEvent.store) = stores := by
  rw [batchAppendStores_append, batchAppendStores_map]
  rfl

private theorem batchAppend_falseZero {V Buf Other : Type}
    (digits : V) (stores : List (FormattingStoreEvent V Buf)) :
    FormattingAppendEvent.zero (Other := Other) digits (.ok true) ∉
      [.zero digits (.ok false)] ++ stores.map FormattingAppendEvent.store := by
  simp [List.mem_map]

private theorem batchAppendNine_from_C {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (digits : V) (buffer : Buf) (pos : JInt64) (world : W) (table : FormattingPairs) :
    BatchNinePost digits buffer pos
      ((appendCDigits (observeFormattingAppend ops) (JuliaLean.base.int.lit .i64 9)
          digits buffer pos >>= fun native => pure (.inl native))
        ((world, [.zero digits (.ok false)]), table)) := by
  have scheduled := batchAppendC_nine_schedule ops buffer pos digits world
    [.zero digits (.ok false)] table
  rw [io_bind]
  cases hrun : appendCDigits (observeFormattingAppend ops) (JuliaLean.base.int.lit .i64 9)
      digits buffer pos ((world, [.zero digits (.ok false)]), table) with
  | none => trivial
  | some result =>
      rw [hrun] at scheduled
      cases result with
      | error failure =>
          rcases failure with ⟨error, ⟨afterWorld, finalTrace⟩, afterTable⟩
          obtain ⟨stores, equal, schedule⟩ := scheduled
          subst finalTrace
          simp only [BatchNinePost, batchAppendStores_zeroPrefix]
          refine ⟨batchAppendC_four_bounds pos schedule, ?_,
            batchAppendStores_failure schedule rfl⟩
          intro impossible
          exact False.elim (batchAppend_falseZero digits stores impossible)
      | ok success =>
          rcases success with ⟨native, ⟨afterWorld, finalTrace⟩, afterTable⟩
          obtain ⟨stores, equal, schedule, returned⟩ := scheduled
          subst finalTrace
          have length := (batchAppendStores_success schedule rfl).1.trans
            (batchAppendCPositions_four_length pos)
          simp only [io_pure, BatchNinePost, batchAppendStores_zeroPrefix]
          refine ⟨batchAppendC_four_bounds pos schedule, ?_,
            Or.inl ⟨length, native, rfl, returned⟩⟩
          intro impossible
          exact False.elim (batchAppend_falseZero digits stores impossible)

private theorem batchAppendNine_from_zero {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (digits : V) (buffer : Buf) (pos : JInt64) (world : W) (table : FormattingPairs) :
    BatchNinePost digits buffer pos
      ((formattingForNativeRange (JuliaLean.base.int.lit .i64 1)
          (JuliaLean.base.int.lit .i64 9) (fun current _ => do
            (observeFormattingAppend ops).store buffer
              (.inl (JuliaLean.base.int.lit .u8 0x30)) current
            pure (JuliaLean.base.int.add current (JuliaLean.base.int.lit .i64 1))) pos >>=
          fun native => pure (.inl native))
        ((world, [.zero digits (.ok true)]), table)) := by
  have scheduled := batchAppendZero_schedule ops buffer pos world [.zero digits (.ok true)] table
  rw [io_bind]
  cases hrun : formattingForNativeRange (JuliaLean.base.int.lit .i64 1)
      (JuliaLean.base.int.lit .i64 9) (fun current _ => do
        (observeFormattingAppend ops).store buffer (.inl (JuliaLean.base.int.lit .u8 0x30)) current
        pure (JuliaLean.base.int.add current (JuliaLean.base.int.lit .i64 1))) pos
      ((world, [.zero digits (.ok true)]), table) with
  | none => trivial
  | some result =>
      rw [hrun] at scheduled
      cases result with
      | error failure =>
          rcases failure with ⟨error, ⟨afterWorld, finalTrace⟩, afterTable⟩
          obtain ⟨stores, equal, schedule⟩ := scheduled
          subst finalTrace
          simp only [BatchNinePost, batchAppendStores_zeroPrefix]
          refine ⟨batchAppendZero_bounds pos schedule, ?_,
            batchAppendStores_failure schedule rfl⟩
          intro ignored
          refine ⟨?_, batchAppendZero_value pos schedule, trivial⟩
          change _ = ((List.range 9).map (batchAppendPosition pos)).take stores.length
          rw [← batchAppendZero_positions pos]
          exact batchAppendStores_positions schedule
      | ok success =>
          rcases success with ⟨native, ⟨afterWorld, finalTrace⟩, afterTable⟩
          obtain ⟨stores, equal, schedule, returned⟩ := scheduled
          subst finalTrace
          have length := (batchAppendStores_success schedule rfl).1.trans
            (batchAppendZero_positions_length pos)
          simp only [io_pure, BatchNinePost, batchAppendStores_zeroPrefix]
          refine ⟨batchAppendZero_bounds pos schedule, ?_,
            Or.inl ⟨length, native, rfl, returned⟩⟩
          intro ignored
          refine ⟨?_, batchAppendZero_value pos schedule, native, rfl, length, returned⟩
          change _ = ((List.range 9).map (batchAppendPosition pos)).take stores.length
          rw [← batchAppendZero_positions pos]
          exact batchAppendStores_positions schedule

private theorem batchAppendRecord_run {W E A : Type}
    (event : Except JuliaLean.base.io.Error A → E)
    (action : JuliaLean.base.io.M (FormattingAppendWorld W) A)
    (world : W) (trace : List E) (table : FormattingPairs) :
    recordAppendObservation event action ((world, trace), table) =
      match action (world, table) with
      | none => none
      | some (.error (error, afterWorld, afterTable)) =>
          some (.error (error, ((afterWorld, trace ++ [event (.error error)]), afterTable)))
      | some (.ok (value, afterWorld, afterTable)) =>
          some (.ok (value, ((afterWorld, trace ++ [event (.ok value)]), afterTable))) := by
  simp only [recordAppendObservation, recordCall_apply]
  cases action (world, table) with
  | none => rfl
  | some result =>
      cases result with
      | error failure => rcases failure with ⟨error, afterWorld, afterTable⟩; rfl
      | ok success => rcases success with ⟨value, afterWorld, afterTable⟩; rfl

private theorem batchAppendNine_accounting : AppendNineDigitsBranchAccounting := by
  intro W V Iter State Buf Other ops digits buffer pos initial
  rcases initial with ⟨world, table⟩
  change BatchNinePost digits buffer pos
    (appendNineDigits (observeFormattingAppend ops) digits buffer pos ((world, []), table))
  unfold appendNineDigits
  simp only [observeFormattingAppend, io_bind, batchAppendRecord_run, List.nil_append]
  cases hzero : ops.equalZero digits (JuliaLean.base.int.lit .i64 0) (world, table) with
  | none => trivial
  | some result =>
      cases result with
      | error failure =>
          rcases failure with ⟨error, afterWorld, afterTable⟩
          simp [BatchNinePost, FormattingAppendStoreBounds, formattingAppendStores]
      | ok success =>
          rcases success with ⟨zero, afterWorld, afterTable⟩
          cases zero with
          | true =>
              simp only [ite_true]
              exact batchAppendNine_from_zero ops digits buffer pos afterWorld afterTable
          | false =>
              simp only [Bool.false_eq_true, ite_false, formattingAppendCSelected]
              cases route : ops.cRoute digits buffer with
              | base => exact batchAppendNine_from_C ops digits buffer pos afterWorld afterTable
              | noMethod =>
                  simp [io_throw, BatchNinePost, FormattingAppendStoreBounds, formattingAppendStores]
              | custom =>
                  simp only [batchAppendRecord_run]
                  cases custom : ops.customC (JuliaLean.base.int.lit .i64 9)
                      digits buffer pos (afterWorld, afterTable) with
                  | none => trivial
                  | some result =>
                      cases result with
                      | error failure =>
                          rcases failure with ⟨error, finalWorld, finalTable⟩
                          simp [BatchNinePost, FormattingAppendStoreBounds, formattingAppendStores]
                      | ok success =>
                          rcases success with ⟨returned, finalWorld, finalTable⟩
                          simp [BatchNinePost, FormattingAppendStoreBounds, formattingAppendStores]

end JuliaLean.Proofs.base.intfuncs.Models2Group16

/-! ## Append-C live-table and position helpers -/

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

open JuliaLean
open JuliaLean.base.intfuncs.Models2Group16

private theorem batchCRead_member {W : Type} (index : JInt64)
    (world after : W) (table afterTable : FormattingPairs) (cell : JInt .u16)
    (run : formattingReadPair index (world, table) =
      some (.ok (cell, (after, afterTable)))) :
    after = world ∧ afterTable = table ∧ cell ∈ table.cells := by
  have nonnegative : 0 ≤ ((table.offset : Int) + index.val - 1) % (2 ^ 64 : Int) :=
    Int.emod_nonneg _ (by decide)
  by_cases inside : ((table.offset : Int) + index.val - 1) % (2 ^ 64 : Int) <
      (table.cells.length : Int)
  · have slot : (((table.offset : Int) + index.val - 1) % (2 ^ 64 : Int)).toNat <
        table.cells.length := by omega
    have nonempty : table.cells.length ≠ 0 := by omega
    have indexRead : table.cells[(((table.offset : Int) + index.val - 1) %
        (2 ^ 64 : Int)).toNat]? = some table.cells[(((table.offset : Int) + index.val - 1) %
        (2 ^ 64 : Int)).toNat] := by simp [slot]
    have check : JuliaLean.base.essentials.checkAccessOrder false "not_atomic" true false
        "memoryrefget: non-atomic memory cannot be accessed atomically"
        "memoryrefget: atomic memory cannot be accessed non-atomically" = .ok () := rfl
    unfold formattingReadPair JuliaLean.base.essentials.getindexArray
      JuliaLean.base.essentials.memoryrefnewRef JuliaLean.base.essentials.memoryrefget
      JuliaLean.base.essentials.memLength JuliaLean.base.essentials.memObj
      formattingPairsArray formattingPairsHeap at run
    simp only [Bool.false_eq_true, ↓reduceIte, hm_bind_run, hm_pure_run, hm_get_run,
      List.getElem?_cons_zero, List.length_map, inside, check,
      JuliaLean.base.essentials.liftHM, nonempty, List.getElem?_map,
      indexRead, Option.map_some] at run
    rw [lit_u16_val_self] at run
    cases run
    exact ⟨rfl, rfl, List.mem_of_getElem? indexRead⟩
  · unfold formattingReadPair JuliaLean.base.essentials.getindexArray
      JuliaLean.base.essentials.memoryrefnewRef
      JuliaLean.base.essentials.memLength JuliaLean.base.essentials.memObj
      formattingPairsArray formattingPairsHeap at run
    simp only [Bool.false_eq_true, ↓reduceIte, hm_bind_run, hm_pure_run,
      hm_throw_run, hm_get_run, List.getElem?_cons_zero, List.length_map, inside] at run
    cases run

private theorem batchCPairRead_member {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other) (digits nextDigits : V)
    (world after : W) (table afterTable : FormattingPairs) (cell : JInt .u16)
    (run : batchAppendPairRead ops digits (world, table) =
      some (.ok ((nextDigits, cell), (after, afterTable)))) :
    cell ∈ afterTable.cells := by
  unfold batchAppendPairRead formattingDivremPair at run
  simp only [io_bind, io_pure] at run
  cases h1 : ops.divrem100 digits (JuliaLean.base.int.lit .u8 0x64) (world, table) with
  | none => simp [h1] at run
  | some r1 =>
      cases r1 with
      | error error => simp [h1] at run
      | ok value =>
          rcases value with ⟨pair, w1, t1⟩
          simp only [h1] at run
          cases h2 : ops.indexedFirst pair (JuliaLean.base.int.lit .i64 1) (w1, t1) with
          | none => simp [h2] at run
          | some r2 =>
              cases r2 with
              | error error => simp [h2] at run
              | ok value =>
                  rcases value with ⟨⟨first, state⟩, w2, t2⟩
                  simp only [h2] at run
                  cases h3 : ops.indexedNext pair (JuliaLean.base.int.lit .i64 2) state (w2, t2) with
                  | none => simp [h3] at run
                  | some r3 =>
                      cases r3 with
                      | error error => simp [h3] at run
                      | ok value =>
                          rcases value with ⟨second, w3, t3⟩
                          simp only [h3, io_bind, io_pure] at run
                          cases h4 : ops.oftype digits first (w3, t3) with
                          | none => simp [h4] at run
                          | some r4 =>
                              cases r4 with
                              | error error => simp [h4] at run
                              | ok value =>
                                  rcases value with ⟨newDigits, w4, t4⟩
                                  simp only [h4] at run
                                  cases h5 : ops.remInt second (w4, t4) with
                                  | none => simp [h5] at run
                                  | some r5 =>
                                      cases r5 with
                                      | error error => simp [h5] at run
                                      | ok value =>
                                          rcases value with ⟨index, w5, t5⟩
                                          cases index with
                                          | inr other => simp [h5, io_bind, io_throw] at run
                                          | inl index =>
                                              simp only [h5, io_bind, io_pure] at run
                                              cases h6 : formattingReadPair
                                                  (JuliaLean.base.int.add index (JuliaLean.base.int.lit .i64 1))
                                                  (w5, t5) with
                                              | none => simp [h6] at run
                                              | some r6 =>
                                                  cases r6 with
                                                  | error error => simp [h6] at run
                                                  | ok value =>
                                                      rcases value with ⟨readCell, w6, t6⟩
                                                      simp only [h6, io_pure] at run
                                                      obtain ⟨_, same, member⟩ := batchCRead_member
                                                        _ w5 w6 t5 t6 readCell h6
                                                      cases run
                                                      simpa only [same] using member

private def BatchCPairOrigins {V Buf : Type} (count : Nat)
    (stores : List (FormattingStoreEvent V Buf)) : Prop :=
  ∀ k first, k < count → stores[2 * k]? = some first →
    ∃ cell ∈ first.tableBefore.cells,
      first.value = .inl (JuliaLean.base.int.remT .u8 cell) ∧
      ∀ second, stores[2 * k + 1]? = some second →
        second.value = .inl (JuliaLean.base.int.lit .u8 (cell.val / 256))

private theorem batchCOrigins_empty {V Buf : Type} (count : Nat) :
    BatchCPairOrigins count ([] : List (FormattingStoreEvent V Buf)) := by
  intro k first bound witness
  simp at witness

private theorem batchCOrigins_zero {V Buf : Type}
    (stores : List (FormattingStoreEvent V Buf)) : BatchCPairOrigins 0 stores := by
  intro k first bound
  omega

private theorem batchCOrigins_one {V Buf : Type} (count : Nat)
    (first : FormattingStoreEvent V Buf) (cell : JInt .u16)
    (member : cell ∈ first.tableBefore.cells)
    (value : first.value = .inl (JuliaLean.base.int.remT .u8 cell)) :
    BatchCPairOrigins (count + 1) [first] := by
  intro k event bound atIndex
  cases k with
  | zero =>
      simp only [Nat.mul_zero, List.getElem?_cons_zero, Option.some.injEq] at atIndex
      subst event
      refine ⟨cell, member, value, ?_⟩
      intro second atSecond
      simp at atSecond
  | succ k =>
      have shift : 2 * (k + 1) = 2 * k + 2 := by omega
      simp [shift, List.getElem?_cons_succ] at atIndex

private theorem batchCOrigins_two {V Buf : Type} (count : Nat)
    (first second : FormattingStoreEvent V Buf)
    (rest : List (FormattingStoreEvent V Buf)) (cell : JInt .u16)
    (member : cell ∈ first.tableBefore.cells)
    (low : first.value = .inl (JuliaLean.base.int.remT .u8 cell))
    (high : second.value = .inl (JuliaLean.base.int.lit .u8 (cell.val / 256)))
    (tail : BatchCPairOrigins count rest) :
    BatchCPairOrigins (count + 1) (first :: second :: rest) := by
  intro k event bound atIndex
  cases k with
  | zero =>
      simp only [Nat.mul_zero, List.getElem?_cons_zero, Option.some.injEq] at atIndex
      subst event
      refine ⟨cell, member, low, ?_⟩
      intro next atNext
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.some.injEq] at atNext
      subst next
      exact high
  | succ k =>
      have shift : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      have shiftNext : 2 * (k + 1) + 1 = ((2 * k + 1) + 1) + 1 := by omega
      simp only [shift, List.getElem?_cons_succ] at atIndex
      obtain ⟨value, member, low, high⟩ := tail k event (by omega) atIndex
      refine ⟨value, member, low, ?_⟩
      intro next atNext
      apply high next
      simpa only [shiftNext, List.getElem?_cons_succ] using atNext

private def batchCOffsets (parity : Nat) : Nat → List Nat
  | 0 => if parity = 1 then [0] else []
  | count + 1 => (2 * count + parity) :: (2 * count + parity + 1) :: batchCOffsets parity count

private theorem batchCOffsets_length (parity count : Nat) (hp : parity ≤ 1) :
    (batchCOffsets parity count).length = 2 * count + parity := by
  induction count with
  | zero =>
      by_cases one : parity = 1
      · simp [batchCOffsets, one]
      · have zero : parity = 0 := by omega
        simp [batchCOffsets, zero]
  | succ count ih => simp [batchCOffsets, ih]; omega

private theorem batchCOffsets_bound (parity count : Nat) (hp : parity ≤ 1) :
    ∀ offset ∈ batchCOffsets parity count, offset < 2 * count + parity := by
  induction count with
  | zero =>
      intro offset member
      by_cases one : parity = 1
      · have zero : offset = 0 := by simpa [batchCOffsets, one] using member
        omega
      · simp [batchCOffsets, one] at member
  | succ count ih =>
      intro offset member
      simp only [batchCOffsets, List.mem_cons] at member
      rcases member with rfl | rfl | member
      · omega
      · omega
      · have := ih offset member; omega

private theorem batchCOffsets_nodup (parity count : Nat) (hp : parity ≤ 1) :
    (batchCOffsets parity count).Nodup := by
  induction count with
  | zero => by_cases one : parity = 1 <;> simp [batchCOffsets, one]
  | succ count ih =>
      simp only [batchCOffsets, List.nodup_cons, List.mem_cons]
      refine ⟨?_, ?_, ih⟩
      · intro member
        rcases member with equal | member
        · omega
        · have := batchCOffsets_bound parity count hp _ member; omega
      · intro member
        have := batchCOffsets_bound parity count hp _ member
        omega

private theorem batchCPosition_injective (pos : JInt64) {a b : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (equal : batchAppendPosition pos a = batchAppendPosition pos b) : a = b := by
  have first := batchAppendPosition_mod pos a
  have second := batchAppendPosition_mod pos b
  have same := congrArg (fun value : JInt64 => value.val) equal
  omega

private theorem batchCNativeLiteral (value : Int)
    (lower : 0 ≤ value) (upper : value ≤ 9223372036854775807) :
    (JuliaLean.base.int.lit .i64 value).val = value := by
  apply JuliaLean.Proofs.base.int.lit_of_fits
  change -9223372036854775808 ≤ value ∧ value ≤ 9223372036854775807
  omega

private def BatchCPost {W V Buf Other R : Type} (count : Nat)
    (buffer : Buf) (positions : List JInt64)
    (initial : List (FormattingAppendEvent V Buf Other)) (accepted : R → Prop) :
    Option (Except
      (JuliaLean.base.io.Error × FormattingAppendWorld (W × List (FormattingAppendEvent V Buf Other)))
      (R × FormattingAppendWorld (W × List (FormattingAppendEvent V Buf Other)))) → Prop
  | none => True
  | some (.ok (value, ((_, trace), _))) =>
      ∃ stores, trace = initial ++ stores.map FormattingAppendEvent.store ∧
        BatchAppendStores buffer (fun _ => True) positions stores (.ok ()) ∧
        BatchCPairOrigins count stores ∧ accepted value
  | some (.error (error, ((_, trace), _))) =>
      ∃ stores, trace = initial ++ stores.map FormattingAppendEvent.store ∧
        BatchAppendStores buffer (fun _ => True) positions stores (.error error) ∧
        BatchCPairOrigins count stores

private theorem batchCPost_zero {W V Buf Other R : Type}
    (buffer : Buf) (positions : List JInt64)
    (initial : List (FormattingAppendEvent V Buf Other)) (accepted : R → Prop)
    (result : Option (Except
      (JuliaLean.base.io.Error × FormattingAppendWorld (W × List (FormattingAppendEvent V Buf Other)))
      (R × FormattingAppendWorld (W × List (FormattingAppendEvent V Buf Other)))))
    (run : BatchAppendPost buffer (fun _ => True) positions initial accepted result) :
    BatchCPost 0 buffer positions initial accepted result := by
  cases result with
  | none => trivial
  | some result =>
      cases result with
      | error error =>
          rcases error with ⟨error, world, table⟩
          obtain ⟨stores, same, schedule⟩ := run
          exact ⟨stores, same, schedule, batchCOrigins_zero stores⟩
      | ok value =>
          rcases value with ⟨value, world, table⟩
          obtain ⟨stores, same, schedule, accepted⟩ := run
          exact ⟨stores, same, schedule, batchCOrigins_zero stores, accepted⟩

private theorem batchCSilent_bind {W V Buf Other A R : Type}
    (count : Nat) (buffer : Buf) (positions : List JInt64)
    (initial : List (FormattingAppendEvent V Buf Other)) (accepted : R → Prop)
    (action : JuliaLean.base.io.M (FormattingAppendWorld W) A)
    (next : A → JuliaLean.base.io.M
      (FormattingAppendWorld (W × List (FormattingAppendEvent V Buf Other))) R)
    (world : W) (table : FormattingPairs)
    (after : ∀ value afterWorld afterTable,
      action (world, table) = some (.ok (value, (afterWorld, afterTable))) →
      BatchCPost count buffer positions initial accepted
        (next value ((afterWorld, initial), afterTable))) :
    BatchCPost count buffer positions initial accepted
      ((liftAppendObservation action >>= next) ((world, initial), table)) := by
  simp only [io_bind, liftAppendObservation]
  cases run : action (world, table) with
  | none => trivial
  | some result =>
      cases result with
      | error error =>
          rcases error with ⟨error, afterWorld, afterTable⟩
          exact ⟨[], by simp, .early positions error, batchCOrigins_empty count⟩
      | ok value =>
          rcases value with ⟨value, afterWorld, afterTable⟩
          exact after value afterWorld afterTable run

private theorem batchCPair_bind {W V Iter State Buf Other R : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (count : Nat) (buffer : Buf) (left right : JInt64) (positions : List JInt64)
    (cell : JInt .u16) (high : JInt .u8)
    (highValue : high = JuliaLean.base.int.lit .u8 (cell.val / 256))
    (initial : List (FormattingAppendEvent V Buf Other)) (accepted : R → Prop)
    (next : JuliaLean.base.io.M
      (FormattingAppendWorld (W × List (FormattingAppendEvent V Buf Other))) R)
    (world : W) (table : FormattingPairs) (member : cell ∈ table.cells)
    (after : ∀ (middleWorld : W) (middleTable : FormattingPairs)
        (afterWorld : W) (afterTable : FormattingPairs),
      BatchCPost count buffer positions
        ((initial ++ [.store ⟨buffer, .inl (JuliaLean.base.int.remT .u8 cell), left, table, .ok ()⟩]) ++
          [.store ⟨buffer, .inl high, right, middleTable, .ok ()⟩]) accepted
        (next ((afterWorld,
          (initial ++ [.store ⟨buffer, .inl (JuliaLean.base.int.remT .u8 cell), left, table, .ok ()⟩]) ++
            [.store ⟨buffer, .inl high, right, middleTable, .ok ()⟩]), afterTable))) :
    BatchCPost (count + 1) buffer (left :: right :: positions) initial accepted
      ((do
        (observeFormattingAppend ops).store buffer (.inl (JuliaLean.base.int.remT .u8 cell)) left
        (observeFormattingAppend ops).store buffer (.inl high) right
        next) ((world, initial), table)) := by
  simp only [io_bind, batchAppendStore_run]
  cases firstRun : ops.store buffer (.inl (JuliaLean.base.int.remT .u8 cell)) left (world, table) with
  | none => trivial
  | some firstResult =>
      cases firstResult with
      | error error =>
          rcases error with ⟨error, afterWorld, afterTable⟩
          refine ⟨[⟨buffer, .inl (JuliaLean.base.int.remT .u8 cell), left, table, .error error⟩],
            rfl, .failed left (right :: positions) _ table error trivial, ?_⟩
          exact batchCOrigins_one count _ cell member rfl
      | ok value =>
          rcases value with ⟨unit, middleWorld, middleTable⟩
          cases unit
          dsimp only
          cases secondRun : ops.store buffer (.inl high) right (middleWorld, middleTable) with
          | none => rw [batchAppendStore_run, secondRun]; trivial
          | some secondResult =>
              cases secondResult with
              | error error =>
                  rcases error with ⟨error, afterWorld, afterTable⟩
                  rw [batchAppendStore_run, secondRun]
                  refine ⟨[⟨buffer, .inl (JuliaLean.base.int.remT .u8 cell), left, table, .ok ()⟩,
                    ⟨buffer, .inl high, right, middleTable, .error error⟩], ?_,
                    .stored left (right :: positions) _ table _ _ trivial
                      (.failed right positions _ middleTable error trivial), ?_⟩
                  · simp [List.append_assoc]
                  · apply batchCOrigins_two count _ _ [] cell member rfl
                    · exact congrArg Sum.inl highValue
                    · exact batchCOrigins_empty count
              | ok value =>
                  rcases value with ⟨unit, afterWorld, afterTable⟩
                  cases unit
                  rw [batchAppendStore_run, secondRun]
                  dsimp only
                  have tail := after middleWorld middleTable afterWorld afterTable
                  cases finalRun : next ((afterWorld,
                      (initial ++ [.store ⟨buffer, .inl (JuliaLean.base.int.remT .u8 cell), left, table, .ok ()⟩]) ++
                        [.store ⟨buffer, .inl high, right, middleTable, .ok ()⟩]), afterTable) with
                  | none => trivial
                  | some finalResult =>
                      rw [finalRun] at tail
                      cases finalResult with
                      | error error =>
                          rcases error with ⟨error, finalWorld, finalTable⟩
                          obtain ⟨stores, same, schedule, provenance⟩ := tail
                          refine ⟨⟨buffer, .inl (JuliaLean.base.int.remT .u8 cell), left, table, .ok ()⟩ ::
                            ⟨buffer, .inl high, right, middleTable, .ok ()⟩ :: stores, ?_,
                            .stored left (right :: positions) _ table _ _ trivial
                              (.stored right positions _ middleTable _ _ trivial schedule), ?_⟩
                          · simpa [List.append_assoc] using same
                          · exact batchCOrigins_two count _ _ stores cell member rfl
                              (congrArg Sum.inl highValue) provenance

                      | ok value =>
                          rcases value with ⟨value, finalWorld, finalTable⟩
                          obtain ⟨stores, same, schedule, provenance, result⟩ := tail
                          refine ⟨⟨buffer, .inl (JuliaLean.base.int.remT .u8 cell), left, table, .ok ()⟩ ::
                            ⟨buffer, .inl high, right, middleTable, .ok ()⟩ :: stores, ?_,
                            .stored left (right :: positions) _ table _ _ trivial
                              (.stored right positions _ middleTable _ _ trivial schedule), ?_, result⟩
                          · simpa [List.append_assoc] using same
                          · exact batchCOrigins_two count _ _ stores cell member rfl
                              (congrArg Sum.inl highValue) provenance

private theorem batchCHighByte (cell : JInt .u16) :
    JuliaLean.base.int.remT .u8
        (JuliaLean.base.int.shr_BitUnsigned_BitUnsigned cell (JuliaLean.base.int.lit .u8 8)) =
      JuliaLean.base.int.lit .u8 (cell.val / 256) := by
  have hp : JuliaLean.Proofs.base.int.pattern
        (JuliaLean.base.int.shr_BitUnsigned_BitUnsigned cell (JuliaLean.base.int.lit .u8 8)) =
      JuliaLean.Proofs.base.int.pattern cell / 256 := by
    change JuliaLean.Proofs.base.int.pattern
      (JuliaLean.base.int.lshr_int cell (JuliaLean.base.int.lit .u8 8)) = _
    rw [JuliaLean.Proofs.base.int.pattern_lshr_int]
    rfl
  have hl := JuliaLean.Proofs.base.int.val_of_unsigned_pattern
    (by decide : IntTy.u16.signed = false)
    (JuliaLean.base.int.shr_BitUnsigned_BitUnsigned cell (JuliaLean.base.int.lit .u8 8))
  have hr := JuliaLean.Proofs.base.int.val_of_unsigned_pattern
    (by decide : IntTy.u16.signed = false) cell
  have hv : (JuliaLean.base.int.shr_BitUnsigned_BitUnsigned cell
        (JuliaLean.base.int.lit .u8 8)).val = cell.val / 256 := by
    have hbase : ((256 : Nat) : Int) = 256 := rfl
    simpa only [Int.natCast_ediv, hl, hr, hbase] using
      congrArg (fun n : Nat => (n : Int)) hp
  apply Subtype.ext
  rw [JuliaLean.Proofs.base.int.remT_val, hv]
  rfl

private def batchCReturn (length pos returned : JInt64) : Prop :=
  (returned.val - pos.val - length.val) % (2 ^ 64 : Int) = 0

private theorem batchCReturn_add (length pos : JInt64) :
    batchCReturn length pos (JuliaLean.base.int.add pos length) := by
  unfold batchCReturn
  rw [JuliaLean.base.int.add, JuliaLean.Proofs.base.int.add_int_val]
  have h := Int.emod_eq_zero_of_dvd (opusRing.wrap_dvd .i64 (pos.val + length.val))
  change (wrapInt .i64 (pos.val + length.val) - (pos.val + length.val)) %
    (2 ^ 64 : Int) = 0 at h
  have same : wrapInt .i64 (pos.val + length.val) - pos.val - length.val =
      wrapInt .i64 (pos.val + length.val) - (pos.val + length.val) := by omega
  rw [same]
  exact h

private def batchCTail {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (length : JInt64) (buffer : Buf) (pos : JInt64) :
    JInt64 × V → JuliaLean.base.io.M (FormattingAppendWorld W) JInt64 :=
  fun (i, digits) => do
    if JuliaLean.base.int.eq i (JuliaLean.base.int.lit .i64 1) then
      let digit ← batchAppendOddRead ops digits
      ops.store buffer (.inr digit) pos
    pure (JuliaLean.base.int.add pos length)

private theorem batchC_eq {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (length : JInt64) (digits : V) (buffer : Buf) (pos : JInt64) :
    appendCDigits ops length digits buffer pos =
      (JuliaLean.base.io.whileLoop (batchAppendCLoop ops buffer pos)
        (length, digits) >>= batchCTail ops length buffer pos) := by
  unfold appendCDigits batchAppendCLoop batchCTail batchAppendPairRead batchAppendOddRead
  simp only [batchAppendBind_assoc, batchAppendBind_sum, batchAppendPure_bind]
  congr 1
  apply congrArg (fun step => JuliaLean.base.io.whileLoop step (length, digits))
  funext state
  by_cases guard : JuliaLean.base.int.le (JuliaLean.base.int.lit .i64 2) state.1 = true
  · simp only [guard, ite_true]
    congr 1
    funext pair
    congr 1
    funext values
    congr 1
    funext converted
    congr 1
    funext index
    cases index <;> simp only [batchAppendBind_assoc, batchAppendPure_bind]
  · simp only [guard, Bool.false_eq_true, ite_false]

section

attribute [local irreducible] batchCTail

set_option maxRecDepth 16384 in
private theorem batchCTail_base {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (length : JInt64) (buffer : Buf) (pos : JInt64)
    (parity : Nat) (hp : parity ≤ 1) (digits : V)
    (world : W) (trace : List (FormattingAppendEvent V Buf Other)) (table : FormattingPairs) :
    BatchCPost 0 buffer ((batchCOffsets parity 0).map (batchAppendPosition pos)) trace
      (batchCReturn length pos)
      (batchCTail (observeFormattingAppend ops) length buffer pos
        (JuliaLean.base.int.lit .i64 (parity : Int), digits) ((world, trace), table)) := by
  apply batchCPost_zero
  have shape : parity = 1 ∨ parity = 0 := by omega
  rcases shape with rfl | rfl
  · simp only [batchCOffsets, ite_true, List.map_cons, List.map_nil, batchAppendPosition_zero]
    unfold batchCTail
    simp only [JuliaLean.Proofs.base.int.eq_eq,
      decide_true, ite_true, batchAppendOddRead_lift, batchAppendBind_assoc]
    apply batchAppendSilent_bind
    intro digit afterWorld afterTable
    apply batchAppendStore_bind ops buffer (fun _ => True) pos [] (.inr digit) trivial
    intro finalWorld finalTable
    apply batchAppendPure
    exact batchCReturn_add length pos
  · have guard : JuliaLean.base.int.eq (JuliaLean.base.int.lit .i64 0)
        (JuliaLean.base.int.lit .i64 1) = false := by
      rw [JuliaLean.Proofs.base.int.eq_eq,
        batchAppendSmallLit 0 (by omega) (by omega),
        batchAppendSmallLit 1 (by omega) (by omega)]
      rfl
    unfold batchCTail
    simp only [batchCOffsets, Nat.zero_ne_one, ite_false, List.map_nil,
      guard, Bool.false_eq_true, ite_false, batchAppendPure_bind]
    apply batchAppendPure
    exact batchCReturn_add length pos

private theorem batchCNativeSub (value : Int) (lower : 2 ≤ value)
    (upper : value ≤ 9223372036854775807) :
    JuliaLean.base.int.sub (JuliaLean.base.int.lit .i64 value)
        (JuliaLean.base.int.lit .i64 2) = JuliaLean.base.int.lit .i64 (value - 2) := by
  apply Subtype.ext
  rw [JuliaLean.base.int.sub, JuliaLean.Proofs.base.int.sub_int_val,
    batchCNativeLiteral value (by omega) upper,
    batchCNativeLiteral 2 (by omega) (by omega)]
  rfl

private theorem batchCNativePosition (pos : JInt64) (value subtrahend : Int)
    (hv0 : 0 ≤ value) (hv1 : value ≤ 9223372036854775807)
    (hs0 : 0 ≤ subtrahend) (hs1 : subtrahend ≤ 2) :
    JuliaLean.base.int.sub
        (JuliaLean.base.int.add pos (JuliaLean.base.int.lit .i64 value))
        (JuliaLean.base.int.lit .i64 subtrahend) =
      JInt.wrap .i64 (pos.val + value - subtrahend) := by
  apply Subtype.ext
  rw [JuliaLean.base.int.sub, JuliaLean.base.int.add,
    JuliaLean.Proofs.base.int.sub_int_val, JuliaLean.Proofs.base.int.add_int_val,
    batchCNativeLiteral value hv0 hv1,
    batchCNativeLiteral subtrahend hs0 (by omega)]
  exact JuliaLean.Proofs.base.int.wrapInt_sub_left .i64 _ _

private theorem batchCLoop_base {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (buffer : Buf) (pos : JInt64) (parity : Nat) (hp : parity ≤ 1) (digits : V) :
    batchAppendCLoop ops buffer pos
        (JuliaLean.base.int.lit .i64 (parity : Int), digits) =
      pure (.inl (JuliaLean.base.int.lit .i64 (parity : Int), digits)) := by
  have guard : JuliaLean.base.int.le (JuliaLean.base.int.lit .i64 2)
      (JuliaLean.base.int.lit .i64 (parity : Int)) = false := by
    rw [JuliaLean.Proofs.base.int.le_eq,
      batchCNativeLiteral 2 (by omega) (by omega),
      batchCNativeLiteral (parity : Int) (by omega) (by omega)]
    simp only [decide_eq_false_iff_not]
    omega
  simp only [batchAppendCLoop, guard, Bool.false_eq_true, ite_false]

private theorem batchCLoop_next {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (buffer : Buf) (pos : JInt64) (count parity : Nat)
    (bounded : 2 * (count : Int) + (parity : Int) + 2 ≤ 9223372036854775807)
    (digits : V) :
    batchAppendCLoop ops buffer pos
        (JuliaLean.base.int.lit .i64 (2 * (count : Int) + (parity : Int) + 2), digits) = (do
      let (digits, cell) ← batchAppendPairRead ops digits
      ops.store buffer (.inl (JuliaLean.base.int.remT .u8 cell))
        (batchAppendPosition pos (2 * count + parity))
      ops.store buffer (.inl (JuliaLean.base.int.remT .u8
          (JuliaLean.base.int.shr_BitUnsigned_BitUnsigned cell (JuliaLean.base.int.lit .u8 8))))
        (batchAppendPosition pos (2 * count + parity + 1))
      pure (.inr (JuliaLean.base.int.lit .i64 (2 * (count : Int) + (parity : Int)), digits))) := by
  have guard : JuliaLean.base.int.le (JuliaLean.base.int.lit .i64 2)
      (JuliaLean.base.int.lit .i64 (2 * (count : Int) + (parity : Int) + 2)) = true := by
    rw [JuliaLean.Proofs.base.int.le_eq,
      batchCNativeLiteral 2 (by omega) (by omega),
      batchCNativeLiteral (2 * (count : Int) + (parity : Int) + 2) (by omega) bounded]
    simp only [decide_eq_true_eq]
    omega
  have left : JuliaLean.base.int.sub
        (JuliaLean.base.int.add pos
          (JuliaLean.base.int.lit .i64 (2 * (count : Int) + (parity : Int) + 2)))
        (JuliaLean.base.int.lit .i64 2) = batchAppendPosition pos (2 * count + parity) := by
    rw [batchCNativePosition pos _ 2 (by omega) bounded (by omega) (by omega)]
    unfold batchAppendPosition
    apply congrArg (JInt.wrap .i64)
    omega
  have right : JuliaLean.base.int.sub
        (JuliaLean.base.int.add pos
          (JuliaLean.base.int.lit .i64 (2 * (count : Int) + (parity : Int) + 2)))
        (JuliaLean.base.int.lit .i64 1) = batchAppendPosition pos (2 * count + parity + 1) := by
    rw [batchCNativePosition pos _ 1 (by omega) bounded (by omega) (by omega)]
    unfold batchAppendPosition
    apply congrArg (JInt.wrap .i64)
    omega
  have next : JuliaLean.base.int.sub
      (JuliaLean.base.int.lit .i64 (2 * (count : Int) + (parity : Int) + 2))
      (JuliaLean.base.int.lit .i64 2) =
      JuliaLean.base.int.lit .i64 (2 * (count : Int) + (parity : Int)) := by
    rw [batchCNativeSub _ (by omega) bounded]
    apply congrArg (JuliaLean.base.int.lit .i64)
    omega
  simp only [batchAppendCLoop, guard, ite_true, left, right, next]

set_option maxRecDepth 16384 in
private theorem batchC_loop {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (length : JInt64) (buffer : Buf) (pos : JInt64)
    (count parity : Nat) (hp : parity ≤ 1)
    (bounded : 2 * (count : Int) + (parity : Int) ≤ 9223372036854775807)
    (digits : V) (world : W)
    (trace : List (FormattingAppendEvent V Buf Other)) (table : FormattingPairs) :
    BatchCPost count buffer ((batchCOffsets parity count).map (batchAppendPosition pos)) trace
      (batchCReturn length pos)
      ((JuliaLean.base.io.whileLoop (batchAppendCLoop (observeFormattingAppend ops) buffer pos)
        (JuliaLean.base.int.lit .i64 (2 * (count : Int) + (parity : Int)), digits) >>=
          batchCTail (observeFormattingAppend ops) length buffer pos) ((world, trace), table)) := by
  revert bounded digits world trace table
  induction count with
  | zero =>
      intro bounded digits world trace table
      simp only [Int.ofNat_zero, Int.mul_zero, Int.zero_add]
      rw [batchAppendWhile_bind, batchCLoop_base _ _ _ parity hp]
      simp only [batchAppendPure_bind]
      exact @batchCTail_base W V Iter State Buf Other ops length buffer pos parity hp digits world trace table
  | succ count ih =>
      intro bounded digits world trace table
      have shape : 2 * ((count + 1 : Nat) : Int) + (parity : Int) =
          2 * (count : Int) + (parity : Int) + 2 := by omega
      rw [shape, batchAppendWhile_bind, batchCLoop_next _ _ _ count parity (by omega)]
      simp only [batchCOffsets, List.map_cons,
        batchAppendBind_assoc, batchAppendPure_bind, batchAppendPairRead_lift]
      apply batchCSilent_bind
      rintro ⟨nextDigits, cell⟩ afterWorld afterTable read
      have member := batchCPairRead_member ops digits nextDigits world afterWorld table afterTable cell read
      apply batchCPair_bind ops count buffer _ _ _ cell _ (batchCHighByte cell)
        trace (batchCReturn length pos) _ afterWorld afterTable member
      intro middleWorld middleTable finalWorld finalTable
      exact ih (by omega) nextDigits finalWorld _ finalTable

end

private theorem batchCPositions_expanded (pos : JInt64) (parity count : Nat) :
    (batchCOffsets parity count).map (batchAppendPosition pos) =
      ((List.range count).flatMap fun k : Nat =>
        [JInt.wrap .i64 (pos.val + (2 * (count : Int) + (parity : Int)) - 2 * ((k : Int) + 1)),
         JInt.wrap .i64 (pos.val + (2 * (count : Int) + (parity : Int)) - 2 * (k : Int) - 1)]) ++
        (if parity = 1 then [pos] else []) := by
  induction count with
  | zero =>
      by_cases one : parity = 1 <;>
        simp [batchCOffsets, one, batchAppendPosition_zero]
  | succ count ih =>
      rw [batchCOffsets, List.map_cons, List.map_cons, ih, List.range_succ_eq_map]
      simp only [List.flatMap_cons, List.flatMap_map, List.append_assoc,
        List.cons_append, List.nil_append, Function.comp_def]
      have first : batchAppendPosition pos (2 * count + parity) =
          JInt.wrap .i64 (pos.val + (2 * ((count + 1 : Nat) : Int) + (parity : Int)) -
            2 * ((0 : Nat) + 1 : Int)) := by
        unfold batchAppendPosition
        congr 1
        omega
      have second : batchAppendPosition pos (2 * count + parity + 1) =
          JInt.wrap .i64 (pos.val + (2 * ((count + 1 : Nat) : Int) + (parity : Int)) -
            2 * (0 : Int) - 1) := by
        unfold batchAppendPosition
        congr 1
        omega
      rw [first, second]
      apply congrArg (List.cons _)
      apply congrArg (List.cons _)
      apply congrArg (fun rest : List JInt64 => rest ++ (if parity = 1 then [pos] else []))
      apply congrArg (fun f : Nat → List JInt64 => (List.range count).flatMap f)
      funext k
      have firstIndex :
          pos.val + (2 * (count : Int) + (parity : Int)) - 2 * ((k : Int) + 1) =
            pos.val + (2 * ((count + 1 : Nat) : Int) + (parity : Int)) -
              2 * (((k + 1 : Nat) : Int) + 1) := by omega
      have secondIndex :
          pos.val + (2 * (count : Int) + (parity : Int)) - 2 * (k : Int) - 1 =
            pos.val + (2 * ((count + 1 : Nat) : Int) + (parity : Int)) -
              2 * ((k + 1 : Nat) : Int) - 1 := by omega
      simp only [firstIndex, secondIndex]

private theorem batchCPositions_spec (length pos : JInt64) (nonnegative : 0 ≤ length.val) :
    (batchCOffsets (length.val.toNat % 2) (length.val.toNat / 2)).map
      (batchAppendPosition pos) = formattingPairPositions length pos := by
  rw [batchCPositions_expanded]
  have shape : 2 * ((length.val.toNat / 2 : Nat) : Int) +
      ((length.val.toNat % 2 : Nat) : Int) = length.val := by omega
  simp only [shape, formattingPairPositions]

private theorem batchCPositions_length (length pos : JInt64) (nonnegative : 0 ≤ length.val) :
    (formattingPairPositions length pos).length = length.val.toNat := by
  rw [← batchCPositions_spec length pos nonnegative, List.length_map,
    batchCOffsets_length _ _ (by omega)]
  omega

private theorem batchCPositions_nodup (length pos : JInt64) (nonnegative : 0 ≤ length.val) :
    (formattingPairPositions length pos).Nodup := by
  rw [← batchCPositions_spec length pos nonnegative]
  apply batchAppendMap_nodup
  · exact batchCOffsets_nodup _ _ (by omega)
  · intro a ha b hb equal
    have left := batchCOffsets_bound _ _ (by omega) a ha
    have right := batchCOffsets_bound _ _ (by omega) b hb
    have native := length.property.2
    change length.val ≤ 9223372036854775807 at native
    apply batchCPosition_injective pos (by omega) (by omega) equal

private theorem batchCPositions_inside (length pos : JInt64) (nonnegative : 0 ≤ length.val) :
    ∀ position ∈ formattingPairPositions length pos,
      ∃ k : Nat, k < length.val.toNat ∧
        (position.val - pos.val - (k : Int)) % (2 ^ 64 : Int) = 0 := by
  intro position member
  rw [← batchCPositions_spec length pos nonnegative] at member
  obtain ⟨k, inside, same⟩ := List.mem_map.mp member
  subst position
  have bound := batchCOffsets_bound _ _ (by omega) k inside
  exact ⟨k, by omega, batchAppendPosition_mod pos k⟩

private theorem batchC_nonpositive {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (length : JInt64) (nonpositive : length.val ≤ 0)
    (digits : V) (buffer : Buf) (pos : JInt64) :
    appendCDigits ops length digits buffer pos = pure (JuliaLean.base.int.add pos length) := by
  have pairGuard : JuliaLean.base.int.le (JuliaLean.base.int.lit .i64 2) length = false := by
    rw [JuliaLean.Proofs.base.int.le_eq, batchAppendSmallLit 2 (by omega) (by omega)]
    simp only [decide_eq_false_iff_not]
    omega
  have oddGuard : JuliaLean.base.int.eq length (JuliaLean.base.int.lit .i64 1) = false := by
    rw [JuliaLean.Proofs.base.int.eq_eq, batchAppendSmallLit 1 (by omega) (by omega)]
    simp only [decide_eq_false_iff_not]
    omega
  rw [batchC_eq, batchAppendWhile_bind]
  simp only [batchAppendCLoop, pairGuard, Bool.false_eq_true, ite_false,
    batchAppendPure_bind, batchCTail, oddGuard]

private theorem batchC_schedule {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (length : JInt64) (digits : V) (buffer : Buf) (pos : JInt64)
    (world : W) (trace : List (FormattingAppendEvent V Buf Other)) (table : FormattingPairs) :
    BatchCPost (length.val.toNat / 2) buffer (formattingPairPositions length pos) trace
      (batchCReturn length pos)
      (appendCDigits (observeFormattingAppend ops) length digits buffer pos ((world, trace), table)) := by
  by_cases nonpositive : length.val ≤ 0
  · have zero : length.val.toNat = 0 := by omega
    rw [batchC_nonpositive _ _ nonpositive]
    simp only [formattingPairPositions, zero, Nat.zero_div, List.range_zero,
      List.flatMap_nil, Nat.zero_mod, Nat.zero_ne_one, ite_false, List.append_nil]
    apply batchCPost_zero
    apply batchAppendPure
    exact batchCReturn_add length pos
  · have nonnegative : 0 ≤ length.val := by omega
    have hp : length.val.toNat % 2 ≤ 1 := by omega
    have bound := length.property.2
    change length.val ≤ 9223372036854775807 at bound
    have shape : 2 * ((length.val.toNat / 2 : Nat) : Int) +
        ((length.val.toNat % 2 : Nat) : Int) = length.val := by omega
    have native : JuliaLean.base.int.lit .i64
        (2 * ((length.val.toNat / 2 : Nat) : Int) + ((length.val.toNat % 2 : Nat) : Int)) = length := by
      rw [shape]
      apply Subtype.ext
      exact JuliaLean.Proofs.base.int.wrapInt_val length
    have run := batchC_loop ops length buffer pos (length.val.toNat / 2)
      (length.val.toNat % 2) hp (by omega) digits world trace table
    rw [native, batchCPositions_spec length pos nonnegative] at run
    rw [batchC_eq]
    exact run

private theorem batchC_bounds {V Buf : Type} (length pos : JInt64) (buffer : Buf)
    (stores : List (FormattingStoreEvent V Buf))
    (outcome : Except JuliaLean.base.io.Error Unit)
    (schedule : BatchAppendStores buffer (fun _ => True) (formattingPairPositions length pos) stores outcome) :
    FormattingAppendStoreBounds length buffer pos stores := by
  have count : (formattingPairPositions length pos).length = length.val.toNat := by
    by_cases nonnegative : 0 ≤ length.val
    · exact batchCPositions_length length pos nonnegative
    · have zero : length.val.toNat = 0 := by omega
      simp [formattingPairPositions, zero]
  have distinct : (formattingPairPositions length pos).Nodup := by
    by_cases nonnegative : 0 ≤ length.val
    · exact batchCPositions_nodup length pos nonnegative
    · have zero : length.val.toNat = 0 := by omega
      simp [formattingPairPositions, zero]
  refine ⟨?_, batchAppendStores_nodup schedule distinct, ?_, batchAppendStores_lastError schedule⟩
  · simpa only [count] using batchAppendStores_length schedule
  · intro event member
    obtain ⟨same, _, inside⟩ := batchAppendStores_members schedule event member
    refine ⟨same, ?_⟩
    by_cases nonnegative : 0 ≤ length.val
    · exact batchCPositions_inside length pos nonnegative event.position inside
    · have zero : length.val.toNat = 0 := by omega
      simp [formattingPairPositions, zero] at inside

private theorem batchC_accounting : AppendCDigitsPositionAndTableProvenance := by
  intro W V Iter State Buf Other ops length digits buffer pos world
  rcases world with ⟨world, table⟩
  have contract := batchC_schedule ops length digits buffer pos world [] table
  cases run : appendCDigits (observeFormattingAppend ops) length digits buffer pos ((world, []), table) with
  | none => trivial
  | some result =>
      rw [run] at contract
      cases result with
      | error error =>
          rcases error with ⟨error, ⟨afterWorld, trace⟩, afterTable⟩
          obtain ⟨stores, same, schedule, provenance⟩ := contract
          simp only [List.nil_append] at same
          subst trace
          simp only [batchAppendStores_map]
          exact ⟨batchC_bounds length pos buffer stores _ schedule,
            batchAppendStores_positions schedule, provenance,
            batchAppendStores_failure schedule rfl⟩
      | ok value =>
          rcases value with ⟨returned, ⟨afterWorld, trace⟩, afterTable⟩
          obtain ⟨stores, same, schedule, provenance, returnedLaw⟩ := contract
          simp only [List.nil_append] at same
          subst trace
          simp only [batchAppendStores_map]
          obtain ⟨count, successful⟩ := batchAppendStores_success schedule rfl
          have lengthLaw : (formattingPairPositions length pos).length = length.val.toNat := by
            by_cases nonnegative : 0 ≤ length.val
            · exact batchCPositions_length length pos nonnegative
            · have zero : length.val.toNat = 0 := by omega
              simp [formattingPairPositions, zero]
          exact ⟨batchC_bounds length pos buffer stores _ schedule,
            batchAppendStores_positions schedule, provenance,
            count.trans lengthLaw, returnedLaw, successful⟩


end JuliaLean.Proofs.base.intfuncs.Models2Group16

/-! ## Fast append span helpers -/

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

open JuliaLean
open JuliaLean.base.intfuncs.Models2Group16

private def BatchSpanBounds {V Buf : Type} (buffer : Buf) (pos : JInt64)
    (lower upper : Nat) (stores : List (FormattingStoreEvent V Buf)) : Prop :=
  stores.length ≤ upper - lower ∧
  (stores.map FormattingStoreEvent.position).Nodup ∧
  (∀ event ∈ stores, event.buffer = buffer ∧
    ∃ k : Nat, lower ≤ k ∧ k < upper ∧
      (event.position.val - pos.val - (k : Int)) % (2 ^ 64 : Int) = 0) ∧
  (∀ event ∈ stores, ∀ error, event.result = .error error → stores.getLast? = some event)

private theorem batchSpan_empty {V Buf : Type} (buffer : Buf) (pos : JInt64)
    (lower upper : Nat) : BatchSpanBounds buffer pos lower upper
      ([] : List (FormattingStoreEvent V Buf)) := by
  simp [BatchSpanBounds]

private theorem batchSpan_native {V Buf : Type} (buffer : Buf) (pos : JInt64)
    (length : JInt64) (stores : List (FormattingStoreEvent V Buf))
    (bounds : FormattingAppendStoreBounds length buffer pos stores) :
    BatchSpanBounds buffer pos 0 length.val.toNat stores := by
  rcases bounds with ⟨count, distinct, members, errors⟩
  refine ⟨by simpa using count, distinct, ?_, errors⟩
  intro event member
  obtain ⟨same, k, inside, position⟩ := members event member
  exact ⟨same, k, by omega, inside, position⟩

private theorem batchSpan_translate {V Buf : Type} (buffer : Buf) (pos localPos : JInt64)
    (lower size : Nat) (stores : List (FormattingStoreEvent V Buf))
    (position : (localPos.val - pos.val - (lower : Int)) % (2 ^ 64 : Int) = 0)
    (bounds : BatchSpanBounds buffer localPos 0 size stores) :
    BatchSpanBounds buffer pos lower (lower + size) stores := by
  rcases bounds with ⟨count, distinct, members, errors⟩
  refine ⟨by simpa using count, distinct, ?_, errors⟩
  intro event member
  obtain ⟨same, k, _, inside, location⟩ := members event member
  refine ⟨same, lower + k, by omega, by omega, ?_⟩
  omega

private theorem batchSpan_widen {V Buf : Type} (buffer : Buf) (pos : JInt64)
    (lower middle upper : Nat) (stores : List (FormattingStoreEvent V Buf))
    (lo : lower ≤ middle) (hi : middle ≤ upper)
    (bounds : BatchSpanBounds buffer pos middle upper stores) :
    BatchSpanBounds buffer pos lower upper stores := by
  rcases bounds with ⟨count, distinct, members, errors⟩
  refine ⟨by omega, distinct, ?_, errors⟩
  intro event member
  obtain ⟨same, k, inside, outside, position⟩ := members event member
  exact ⟨same, k, by omega, outside, position⟩

private theorem batchSpan_nodup_append {A : Type} (left right : List A)
    (hl : left.Nodup) (hr : right.Nodup)
    (apart : ∀ a ∈ left, ∀ b ∈ right, a ≠ b) : (left ++ right).Nodup := by
  induction left with
  | nil => simpa using hr
  | cons head tail ih =>
      rcases List.nodup_cons.mp hl with ⟨outside, rest⟩
      simp only [List.cons_append, List.nodup_cons]
      constructor
      · intro member
        rcases List.mem_append.mp member with member | member
        · exact outside member
        · exact apart head (by simp) head member rfl
      · apply ih rest
        intro a ha b hb equal
        exact apart a (by simp [ha]) b hb equal

private theorem batchSpan_append {V Buf : Type} (buffer : Buf) (pos : JInt64)
    (lower middle upper : Nat)
    (lo : lower ≤ middle) (hi : middle ≤ upper) (width : upper ≤ 2 ^ 64)
    (first rest : List (FormattingStoreEvent V Buf))
    (left : BatchSpanBounds buffer pos middle upper first)
    (right : BatchSpanBounds buffer pos lower middle rest)
    (success : ∀ event ∈ first, event.result = .ok ()) :
    BatchSpanBounds buffer pos lower upper (first ++ rest) := by
  rcases left with ⟨firstCount, firstDistinct, firstMembers, firstErrors⟩
  rcases right with ⟨restCount, restDistinct, restMembers, restErrors⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · rw [List.map_append]
    apply batchSpan_nodup_append _ _ firstDistinct restDistinct
    intro a ha b hb equal
    obtain ⟨firstEvent, hfirst, sameFirst⟩ := List.mem_map.mp ha
    obtain ⟨restEvent, hrest, sameRest⟩ := List.mem_map.mp hb
    obtain ⟨_, k, kmid, kupper, pk⟩ := firstMembers firstEvent hfirst
    obtain ⟨_, j, jlower, jmid, pj⟩ := restMembers restEvent hrest
    have sameValues := congrArg (fun p : JInt64 => p.val)
      (sameFirst.trans (equal.trans sameRest.symm))
    omega
  · intro event member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨same, k, kmid, kupper, position⟩ := firstMembers event member
      exact ⟨same, k, by omega, kupper, position⟩
    · obtain ⟨same, k, klower, kmid, position⟩ := restMembers event member
      exact ⟨same, k, klower, by omega, position⟩
  · intro event member error failed
    rcases List.mem_append.mp member with member | member
    · have successful := success event member
      rw [successful] at failed
      cases failed
    · have last := restErrors event member error failed
      cases rest with
      | nil => simp at member
      | cons head tail => simpa using last

private def BatchSpanPost {W V Buf Other R : Type} (buffer : Buf) (pos : JInt64)
    (lower upper : Nat) (initial : List (FormattingAppendEvent V Buf Other))
    (accepted : R → Prop) :
    Option (Except
      (JuliaLean.base.io.Error × FormattingAppendWorld (W × List (FormattingAppendEvent V Buf Other)))
      (R × FormattingAppendWorld (W × List (FormattingAppendEvent V Buf Other)))) → Prop
  | none => True
  | some (.ok (value, ((_, trace), _))) =>
      ∃ stores, formattingAppendStores trace = formattingAppendStores initial ++ stores ∧
        BatchSpanBounds buffer pos lower upper stores ∧
        (∀ event ∈ stores, event.result = .ok ()) ∧ accepted value
  | some (.error (error, ((_, trace), _))) =>
      ∃ stores, formattingAppendStores trace = formattingAppendStores initial ++ stores ∧
        BatchSpanBounds buffer pos lower upper stores ∧
        (∀ event ∈ stores, event.result = .error error ∨ event.result = .ok ())

private theorem batchSpan_pure {W V Buf Other R : Type}
    (buffer : Buf) (pos : JInt64) (lower upper : Nat)
    (trace : List (FormattingAppendEvent V Buf Other)) (accepted : R → Prop)
    (value : R) (ok : accepted value) (world : W) (table : FormattingPairs) :
    BatchSpanPost buffer pos lower upper trace accepted
      ((pure value : JuliaLean.base.io.M _ R) ((world, trace), table)) := by
  exact ⟨[], by simp, batchSpan_empty buffer pos lower upper, by simp, ok⟩

private theorem batchSpan_throw {W V Buf Other R : Type}
    (buffer : Buf) (pos : JInt64) (lower upper : Nat)
    (trace : List (FormattingAppendEvent V Buf Other)) (accepted : R → Prop)
    (error : JuliaLean.base.io.Error) (world : W) (table : FormattingPairs) :
    BatchSpanPost buffer pos lower upper trace accepted
      ((throw error : JuliaLean.base.io.M _ R) ((world, trace), table)) := by
  exact ⟨[], by simp, batchSpan_empty buffer pos lower upper, by simp⟩

private theorem batchSpan_silent {W V Buf Other A R : Type}
    (buffer : Buf) (pos : JInt64) (lower upper : Nat)
    (trace : List (FormattingAppendEvent V Buf Other)) (accepted : R → Prop)
    (action : JuliaLean.base.io.M (FormattingAppendWorld W) A)
    (next : A → JuliaLean.base.io.M
      (FormattingAppendWorld (W × List (FormattingAppendEvent V Buf Other))) R)
    (world : W) (table : FormattingPairs)
    (after : ∀ value afterWorld afterTable,
      BatchSpanPost buffer pos lower upper trace accepted
        (next value ((afterWorld, trace), afterTable))) :
    BatchSpanPost buffer pos lower upper trace accepted
      ((liftAppendObservation action >>= next) ((world, trace), table)) := by
  simp only [io_bind, liftAppendObservation]
  cases run : action (world, table) with
  | none => trivial
  | some result =>
      cases result with
      | error error =>
          rcases error with ⟨error, afterWorld, afterTable⟩
          exact ⟨[], by simp, batchSpan_empty buffer pos lower upper, by simp⟩
      | ok value =>
          rcases value with ⟨value, afterWorld, afterTable⟩
          exact after value afterWorld afterTable

private theorem batchSpan_record {W V Buf Other A : Type}
    (buffer : Buf) (pos : JInt64) (lower upper : Nat)
    (trace : List (FormattingAppendEvent V Buf Other))
    (event : Except JuliaLean.base.io.Error A → FormattingAppendEvent V Buf Other)
    (clear : ∀ result, formattingAppendStores [event result] = [])
    (action : JuliaLean.base.io.M (FormattingAppendWorld W) A)
    (world : W) (table : FormattingPairs) :
    BatchSpanPost buffer pos lower upper trace (fun _ => True)
      (recordAppendObservation event action ((world, trace), table)) := by
  rw [batchAppendRecord_run]
  cases run : action (world, table) with
  | none => trivial
  | some result =>
      cases result with
      | error error =>
          rcases error with ⟨error, afterWorld, afterTable⟩
          refine ⟨[], ?_, batchSpan_empty buffer pos lower upper, by simp⟩
          rw [batchAppendStores_append, clear]
      | ok value =>
          rcases value with ⟨value, afterWorld, afterTable⟩
          refine ⟨[], ?_, batchSpan_empty buffer pos lower upper, by simp, trivial⟩
          rw [batchAppendStores_append, clear]

private theorem batchSpan_bind {W V Buf Other A R : Type}
    (buffer : Buf) (pos : JInt64) (lower middle upper : Nat)
    (lo : lower ≤ middle) (hi : middle ≤ upper) (width : upper ≤ 2 ^ 64)
    (trace : List (FormattingAppendEvent V Buf Other)) (accepted : R → Prop)
    (action : JuliaLean.base.io.M
      (FormattingAppendWorld (W × List (FormattingAppendEvent V Buf Other))) A)
    (next : A → JuliaLean.base.io.M
      (FormattingAppendWorld (W × List (FormattingAppendEvent V Buf Other))) R)
    (world : W) (table : FormattingPairs)
    (first : BatchSpanPost buffer pos middle upper trace (fun _ => True)
      (action ((world, trace), table)))
    (after : ∀ value afterWorld afterTrace afterTable,
      BatchSpanPost buffer pos lower middle afterTrace accepted
        (next value ((afterWorld, afterTrace), afterTable))) :
    BatchSpanPost buffer pos lower upper trace accepted
      ((action >>= next) ((world, trace), table)) := by
  rw [io_bind]
  cases run : action ((world, trace), table) with
  | none => trivial
  | some result =>
      rw [run] at first
      cases result with
      | error error =>
          rcases error with ⟨error, ⟨afterWorld, afterTrace⟩, afterTable⟩
          obtain ⟨stores, same, bounds, outcomes⟩ := first
          exact ⟨stores, same, batchSpan_widen buffer pos lower middle upper stores lo hi bounds, outcomes⟩
      | ok value =>
          rcases value with ⟨value, ⟨afterWorld, afterTrace⟩, afterTable⟩
          obtain ⟨stores, same, bounds, successful, _⟩ := first
          dsimp only
          have tail := after value afterWorld afterTrace afterTable
          cases finalRun : next value ((afterWorld, afterTrace), afterTable) with
          | none => trivial
          | some finalResult =>
              rw [finalRun] at tail
              cases finalResult with
              | error error =>
                  rcases error with ⟨error, ⟨finalWorld, finalTrace⟩, finalTable⟩
                  obtain ⟨rest, sameRest, restBounds, outcomes⟩ := tail
                  refine ⟨stores ++ rest, ?_,
                    batchSpan_append buffer pos lower middle upper lo hi width
                      stores rest bounds restBounds successful, ?_⟩
                  · rw [sameRest, same, List.append_assoc]
                  · intro event member
                    rcases List.mem_append.mp member with member | member
                    · exact Or.inr (successful event member)
                    · exact outcomes event member
              | ok value =>
                  rcases value with ⟨value, ⟨finalWorld, finalTrace⟩, finalTable⟩
                  obtain ⟨rest, sameRest, restBounds, restSuccessful, accepted⟩ := tail
                  refine ⟨stores ++ rest, ?_,
                    batchSpan_append buffer pos lower middle upper lo hi width
                      stores rest bounds restBounds successful, ?_, accepted⟩
                  · rw [sameRest, same, List.append_assoc]
                  · intro event member
                    rcases List.mem_append.mp member with member | member
                    · exact successful event member
                    · exact restSuccessful event member

private theorem batchSpan_translatePost {W V Buf Other R : Type}
    (buffer : Buf) (pos localPos : JInt64) (lower size : Nat)
    (trace : List (FormattingAppendEvent V Buf Other)) (accepted : R → Prop)
    (result : Option (Except
      (JuliaLean.base.io.Error × FormattingAppendWorld (W × List (FormattingAppendEvent V Buf Other)))
      (R × FormattingAppendWorld (W × List (FormattingAppendEvent V Buf Other)))))
    (position : (localPos.val - pos.val - (lower : Int)) % (2 ^ 64 : Int) = 0)
    (run : BatchSpanPost buffer localPos 0 size trace accepted result) :
    BatchSpanPost buffer pos lower (lower + size) trace accepted result := by
  cases result with
  | none => trivial
  | some result =>
      cases result with
      | error error =>
          rcases error with ⟨error, world, table⟩
          obtain ⟨stores, same, bounds, outcomes⟩ := run
          exact ⟨stores, same, batchSpan_translate buffer pos localPos lower size stores position bounds, outcomes⟩
      | ok value =>
          rcases value with ⟨value, world, table⟩
          obtain ⟨stores, same, bounds, outcomes, accepted⟩ := run
          exact ⟨stores, same, batchSpan_translate buffer pos localPos lower size stores position bounds, outcomes, accepted⟩

private theorem batchSpan_fromAppend {W V Buf Other R : Type}
    (buffer : Buf) (pos : JInt64) (lower upper : Nat)
    (trace : List (FormattingAppendEvent V Buf Other))
    (permitted : Sum (JInt .u8) V → Prop) (positions : List JInt64)
    (accepted : R → Prop)
    (result : Option (Except
      (JuliaLean.base.io.Error × FormattingAppendWorld (W × List (FormattingAppendEvent V Buf Other)))
      (R × FormattingAppendWorld (W × List (FormattingAppendEvent V Buf Other)))))
    (bound : ∀ stores outcome, BatchAppendStores buffer permitted positions stores outcome →
      BatchSpanBounds buffer pos lower upper stores)
    (run : BatchAppendPost buffer permitted positions trace accepted result) :
    BatchSpanPost buffer pos lower upper trace (fun _ => True) result := by
  cases result with
  | none => trivial
  | some result =>
      cases result with
      | error error =>
          rcases error with ⟨error, ⟨afterWorld, afterTrace⟩, afterTable⟩
          obtain ⟨stores, same, schedule⟩ := run
          refine ⟨stores, ?_, bound stores _ schedule, batchAppendStores_failure schedule rfl⟩
          rw [same, batchAppendStores_append, batchAppendStores_map]
      | ok value =>
          rcases value with ⟨value, ⟨afterWorld, afterTrace⟩, afterTable⟩
          obtain ⟨stores, same, schedule, _⟩ := run
          refine ⟨stores, ?_, bound stores _ schedule,
            (batchAppendStores_success schedule rfl).2, trivial⟩
          rw [same, batchAppendStores_append, batchAppendStores_map]

private theorem batchSpan_C {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (length : JInt64) (digits : V) (buffer : Buf) (pos : JInt64)
    (world : W) (trace : List (FormattingAppendEvent V Buf Other)) (table : FormattingPairs) :
    BatchSpanPost buffer pos 0 length.val.toNat trace (fun _ => True)
      (appendCDigits (observeFormattingAppend ops) length digits buffer pos ((world, trace), table)) := by
  have contract := batchC_schedule ops length digits buffer pos world trace table
  cases run : appendCDigits (observeFormattingAppend ops) length digits buffer pos ((world, trace), table) with
  | none => trivial
  | some result =>
      rw [run] at contract
      cases result with
      | error error =>
          rcases error with ⟨error, ⟨afterWorld, afterTrace⟩, afterTable⟩
          obtain ⟨stores, same, schedule, _⟩ := contract
          refine ⟨stores, ?_, batchSpan_native buffer pos length stores
            (batchC_bounds length pos buffer stores _ schedule),
            batchAppendStores_failure schedule rfl⟩
          rw [same, batchAppendStores_append, batchAppendStores_map]
      | ok value =>
          rcases value with ⟨value, ⟨afterWorld, afterTrace⟩, afterTable⟩
          obtain ⟨stores, same, schedule, _, _⟩ := contract
          refine ⟨stores, ?_, batchSpan_native buffer pos length stores
            (batchC_bounds length pos buffer stores _ schedule),
            (batchAppendStores_success schedule rfl).2, trivial⟩
          rw [same, batchAppendStores_append, batchAppendStores_map]

private theorem batchSpan_CSelected {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (length : JInt64) (digits : V) (buffer : Buf) (pos : JInt64)
    (world : W) (trace : List (FormattingAppendEvent V Buf Other)) (table : FormattingPairs) :
    BatchSpanPost buffer pos 0 length.val.toNat trace (fun _ => True)
      (formattingAppendCSelected (observeFormattingAppend ops) length digits buffer pos
        ((world, trace), table)) := by
  unfold formattingAppendCSelected
  cases route : ops.cRoute digits buffer with
  | noMethod =>
      simp only [observeFormattingAppend, route]
      exact batchSpan_throw buffer pos 0 _ trace (fun _ => True) _ world table
  | custom =>
      simp only [observeFormattingAppend, route]
      apply batchSpan_record
      intro result
      rfl
  | base =>
      simp only [observeFormattingAppend, route]
      have bound := length.property.2
      change length.val ≤ 9223372036854775807 at bound
      apply batchSpan_bind buffer pos 0 0 length.val.toNat (by omega) (by omega) (by omega)
        trace (fun _ => True) _ _ world table
      · exact batchSpan_C ops length digits buffer pos world trace table
      · intro value afterWorld afterTrace afterTable
        exact batchSpan_pure buffer pos 0 0 afterTrace (fun _ => True) (Sum.inl (β := Other) value)
          trivial afterWorld afterTable

private theorem batchSpan_Nine {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (digits : V) (buffer : Buf) (pos : JInt64)
    (world : W) (trace : List (FormattingAppendEvent V Buf Other)) (table : FormattingPairs) :
    BatchSpanPost buffer pos 0 9 trace (fun _ => True)
      (appendNineDigits (observeFormattingAppend ops) digits buffer pos ((world, trace), table)) := by
  unfold appendNineDigits
  apply batchSpan_bind buffer pos 0 9 9 (by omega) (by omega) (by omega)
    trace (fun _ => True) _ _ world table
  · change BatchSpanPost buffer pos 9 9 trace (fun _ => True)
      (recordAppendObservation (.zero digits)
        (ops.equalZero digits (JuliaLean.base.int.lit .i64 0)) ((world, trace), table))
    apply batchSpan_record
    intro result
    rfl
  · intro zero afterWorld afterTrace afterTable
    cases zero with
    | false =>
        simp only [Bool.false_eq_true, ite_false]
        have run := batchSpan_CSelected ops (JuliaLean.base.int.lit .i64 9)
          digits buffer pos afterWorld afterTrace afterTable
        simpa only [batchAppendSmallLit 9 (by omega) (by omega),
          show (9 : Int).toNat = (9 : Nat) from rfl] using run
    | true =>
        simp only [ite_true]
        apply batchSpan_bind buffer pos 0 0 9 (by omega) (by omega) (by omega)
          afterTrace (fun _ => True) _ _ afterWorld afterTable
        · apply batchSpan_fromAppend buffer pos 0 9 afterTrace batchAppendZeroValue
            (batchAppendZeroPositions pos 9 0) (batchAppendNineReturn pos)
          · intro stores outcome schedule
            have run := batchSpan_native buffer pos (JuliaLean.base.int.lit .i64 9)
              stores (batchAppendZero_bounds pos schedule)
            simpa only [batchAppendSmallLit 9 (by omega) (by omega),
              show (9 : Int).toNat = (9 : Nat) from rfl] using run
          · exact batchAppendZero_schedule ops buffer pos afterWorld afterTrace afterTable
        · intro result finalWorld finalTrace finalTable
          exact batchSpan_pure buffer pos 0 0 finalTrace (fun _ => True) (Sum.inl (β := Other) result)
            trivial finalWorld finalTable

private theorem batchSpan_NineSelected {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (digits : V) (buffer : Buf) (pos : JInt64)
    (world : W) (trace : List (FormattingAppendEvent V Buf Other)) (table : FormattingPairs) :
    BatchSpanPost buffer pos 0 9 trace (fun _ => True)
      (formattingAppendNineSelected (observeFormattingAppend ops) digits buffer pos
        ((world, trace), table)) := by
  unfold formattingAppendNineSelected
  cases route : ops.nineRoute digits buffer with
  | noMethod =>
      simp only [observeFormattingAppend, route]
      exact batchSpan_throw buffer pos 0 9 trace (fun _ => True) _ world table
  | custom =>
      simp only [observeFormattingAppend, route]
      apply batchSpan_record
      intro result
      rfl
  | base =>
      simp only [observeFormattingAppend, route]
      exact batchSpan_Nine ops digits buffer pos world trace table

private def batchFastChunkRead {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other) (digits : V) :
    JuliaLean.base.io.M (FormattingAppendWorld W) (V × V) := do
  let pair ← ops.divremChunk digits (JuliaLean.base.int.lit .u32 0x3b9aca00)
  let (d, c) ← formattingDivremPair ops pair
  let digits ← ops.oftype digits d
  let c ← ops.remUInt32 c
  pure (digits, c)

private theorem batchFastChunkRead_lift {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other) (digits : V) :
    batchFastChunkRead (observeFormattingAppend ops) digits =
      liftAppendObservation (batchFastChunkRead ops digits) := by
  simp only [batchFastChunkRead, formattingDivremPair, observeFormattingAppend,
    batchAppendLift_bind, batchAppendLift_pure]

private def batchFastStep {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other) (buffer : Buf) (pos : JInt64) :
    JInt64 × V → JuliaLean.base.io.M (FormattingAppendWorld W)
      (Sum (JInt64 × V) (JInt64 × V)) := fun (i, digits) => do
  if JuliaLean.base.int.lt (JuliaLean.base.int.lit .i64 9) i then
    if ← ops.greaterUInt digits (JuliaLean.base.int.lit .u64 (IntTy.max .u64)) then
      let (digits, c) ← batchFastChunkRead ops digits
      let position := JuliaLean.base.int.sub (JuliaLean.base.int.add pos i) (JuliaLean.base.int.lit .i64 9)
      let _ ← formattingAppendNineSelected ops c buffer position
      pure (.inr (JuliaLean.base.int.sub i (JuliaLean.base.int.lit .i64 9), digits))
    else pure (.inl (i, digits))
  else pure (.inl (i, digits))

private def batchFastTail {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (length : JInt64) (buffer : Buf) (pos : JInt64) :
    JInt64 × V → JuliaLean.base.io.M (FormattingAppendWorld W) JInt64 :=
  fun (i, digits) => do
    let digits ← ops.remUInt64 digits
    let _ ← formattingAppendCSelected ops i digits buffer pos
    pure (JuliaLean.base.int.add pos length)

private theorem batchFast_eq {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (length : JInt64) (digits : V) (buffer : Buf) (pos : JInt64) :
    appendCDigitsFast ops length digits buffer pos =
      (JuliaLean.base.io.whileLoop (batchFastStep ops buffer pos) (length, digits) >>=
        batchFastTail ops length buffer pos) := by
  unfold appendCDigitsFast batchFastStep batchFastTail batchFastChunkRead
  simp only [batchAppendBind_assoc, batchAppendPure_bind]

private theorem batchFastTail_run {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (length : JInt64) (buffer : Buf) (pos i : JInt64) (digits : V)
    (world : W) (trace : List (FormattingAppendEvent V Buf Other)) (table : FormattingPairs) :
    BatchSpanPost buffer pos 0 i.val.toNat trace (batchCReturn length pos)
      (batchFastTail (observeFormattingAppend ops) length buffer pos (i, digits)
        ((world, trace), table)) := by
  simp only [batchFastTail, observeFormattingAppend]
  apply batchSpan_silent
  intro nextDigits afterWorld afterTable
  have bound := i.property.2
  change i.val ≤ 9223372036854775807 at bound
  apply batchSpan_bind buffer pos 0 0 i.val.toNat (by omega) (by omega) (by omega)
    trace (batchCReturn length pos) _ _ afterWorld afterTable
  · exact batchSpan_CSelected ops i nextDigits buffer pos afterWorld trace afterTable
  · intro ignored finalWorld finalTrace finalTable
    exact batchSpan_pure buffer pos 0 0 finalTrace (batchCReturn length pos)
      (JuliaLean.base.int.add pos length) (batchCReturn_add length pos) finalWorld finalTable

private theorem batchFastNativeSub (i : JInt64) (above : 9 < i.val) :
    (JuliaLean.base.int.sub i (JuliaLean.base.int.lit .i64 9)).val = i.val - 9 := by
  rw [JuliaLean.base.int.sub, JuliaLean.Proofs.base.int.sub_int_val,
    batchAppendSmallLit 9 (by omega) (by omega)]
  apply wrapInt_of_inRange
  have bound := i.property.2
  change i.val ≤ 9223372036854775807 at bound
  change -9223372036854775808 ≤ i.val - 9 ∧ i.val - 9 ≤ 9223372036854775807
  omega

private theorem batchFastPosition (pos i : JInt64) (above : 9 < i.val) :
    ((JuliaLean.base.int.sub (JuliaLean.base.int.add pos i) (JuliaLean.base.int.lit .i64 9)).val -
      pos.val - ((i.val.toNat - 9 : Nat) : Int)) % (2 ^ 64 : Int) = 0 := by
  rw [JuliaLean.base.int.sub, JuliaLean.base.int.add,
    JuliaLean.Proofs.base.int.sub_int_val, JuliaLean.Proofs.base.int.add_int_val,
    batchAppendSmallLit 9 (by omega) (by omega)]
  rw [JuliaLean.Proofs.base.int.wrapInt_sub_left]
  have first := Int.emod_eq_zero_of_dvd (opusRing.wrap_dvd .i64 (pos.val + i.val - 9))
  change (wrapInt .i64 (pos.val + i.val - 9) - (pos.val + i.val - 9)) %
    (2 ^ 64 : Int) = 0 at first
  have same : wrapInt .i64 (pos.val + i.val - 9) - pos.val -
      ((i.val.toNat - 9 : Nat) : Int) =
      wrapInt .i64 (pos.val + i.val - 9) - (pos.val + i.val - 9) := by omega
  rw [same]
  exact first

private theorem batchFastStep_above {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (buffer : Buf) (pos i : JInt64) (digits : V) (above : 9 < i.val) :
    batchFastStep ops buffer pos (i, digits) = (do
      if ← ops.greaterUInt digits (JuliaLean.base.int.lit .u64 (IntTy.max .u64)) then
        let (digits, c) ← batchFastChunkRead ops digits
        let position := JuliaLean.base.int.sub (JuliaLean.base.int.add pos i) (JuliaLean.base.int.lit .i64 9)
        let _ ← formattingAppendNineSelected ops c buffer position
        pure (.inr (JuliaLean.base.int.sub i (JuliaLean.base.int.lit .i64 9), digits))
      else pure (.inl (i, digits))) := by
  have guard : JuliaLean.base.int.lt (JuliaLean.base.int.lit .i64 9) i = true := by
    rw [JuliaLean.Proofs.base.int.lt_eq, batchAppendSmallLit 9 (by omega) (by omega)]
    exact decide_eq_true above
  simp only [batchFastStep, guard, ite_true]

private theorem batchFastStep_below {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (buffer : Buf) (pos i : JInt64) (digits : V) (below : i.val ≤ 9) :
    batchFastStep ops buffer pos (i, digits) = pure (.inl (i, digits)) := by
  have guard : JuliaLean.base.int.lt (JuliaLean.base.int.lit .i64 9) i = false := by
    rw [JuliaLean.Proofs.base.int.lt_eq, batchAppendSmallLit 9 (by omega) (by omega)]
    simp only [decide_eq_false_iff_not]
    omega
  simp only [batchFastStep, guard, Bool.false_eq_true, ite_false]

private theorem batchFast_loop {W V Iter State Buf Other : Type}
    (ops : FormattingAppendOps W V Iter State Buf Other)
    (length : JInt64) (buffer : Buf) (pos : JInt64) (n : Nat) :
    ∀ (i : JInt64), i.val.toNat = n → ∀ (digits : V) (world : W)
      (trace : List (FormattingAppendEvent V Buf Other)) (table : FormattingPairs),
    BatchSpanPost buffer pos 0 n trace (batchCReturn length pos)
      ((JuliaLean.base.io.whileLoop (batchFastStep (observeFormattingAppend ops) buffer pos)
        (i, digits) >>= batchFastTail (observeFormattingAppend ops) length buffer pos)
          ((world, trace), table)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro i counter digits world trace table
      by_cases above : 9 < i.val
      · rw [batchAppendWhile_bind, batchFastStep_above _ _ _ _ digits above]
        simp only [batchAppendBind_assoc]
        have guard : (observeFormattingAppend ops).greaterUInt digits
            (JuliaLean.base.int.lit .u64 (IntTy.max .u64)) =
          liftAppendObservation (ops.greaterUInt digits
            (JuliaLean.base.int.lit .u64 (IntTy.max .u64))) := rfl
        rw [guard]
        apply batchSpan_silent
        intro proceed afterWorld afterTable
        cases proceed with
        | false =>
            simp only [Bool.false_eq_true, ite_false, batchAppendPure_bind]
            simpa only [counter] using
              batchFastTail_run ops length buffer pos i digits afterWorld trace afterTable
        | true =>
            simp only [ite_true, batchAppendBind_assoc, batchFastChunkRead_lift]
            apply batchSpan_silent
            rintro ⟨nextDigits, chunk⟩ chunkWorld chunkTable
            have upper := i.property.2
            change i.val ≤ 9223372036854775807 at upper
            have hlarge : 9 < n := by omega
            apply batchSpan_bind buffer pos 0 (n - 9) n (by omega) (by omega) (by omega)
              trace (batchCReturn length pos) _ _ chunkWorld chunkTable
            · have translated := batchSpan_translatePost buffer pos
                (JuliaLean.base.int.sub (JuliaLean.base.int.add pos i) (JuliaLean.base.int.lit .i64 9))
                (n - 9) 9 trace (fun _ => True) _
                (by simpa only [counter] using batchFastPosition pos i above)
                (batchSpan_NineSelected ops chunk buffer _ chunkWorld trace chunkTable)
              have total : n - 9 + 9 = n := by omega
              simpa only [total] using translated
            · intro ignored finalWorld finalTrace finalTable
              simp only [batchAppendPure_bind]
              apply ih (n - 9) (by omega)
                (JuliaLean.base.int.sub i (JuliaLean.base.int.lit .i64 9))
              · rw [batchFastNativeSub i above]
                omega
      · rw [batchAppendWhile_bind, batchFastStep_below _ _ _ _ digits (by omega)]
        simp only [batchAppendPure_bind]
        simpa only [counter] using batchFastTail_run ops length buffer pos i digits world trace table

private theorem batchFast_accounting : AppendCDigitsFastSpanAccounting := by
  intro W V Iter State Buf Other ops length digits buffer pos initial
  rcases initial with ⟨world, table⟩
  have contract := batchFast_loop ops length buffer pos length.val.toNat length rfl
    digits world [] table
  rw [← batchFast_eq] at contract
  cases run : appendCDigitsFast (observeFormattingAppend ops) length digits buffer pos
      ((world, []), table) with
  | none => trivial
  | some result =>
      rw [run] at contract
      cases result with
      | error error =>
          rcases error with ⟨error, ⟨afterWorld, trace⟩, afterTable⟩
          obtain ⟨stores, same, bounds, outcomes⟩ := contract
          change formattingAppendStores trace = [] ++ stores at same
          simp only [List.nil_append] at same
          dsimp only
          rw [same]
          rcases bounds with ⟨count, distinct, members, errors⟩
          refine ⟨⟨by simpa using count, distinct, ?_, errors⟩, outcomes⟩
          intro event member
          obtain ⟨bufferSame, k, _, within, position⟩ := members event member
          exact ⟨bufferSame, k, within, position⟩
      | ok value =>
          rcases value with ⟨returned, ⟨afterWorld, trace⟩, afterTable⟩
          obtain ⟨stores, same, bounds, outcomes, returnedLaw⟩ := contract
          change formattingAppendStores trace = [] ++ stores at same
          simp only [List.nil_append] at same
          dsimp only
          rw [same]
          rcases bounds with ⟨count, distinct, members, errors⟩
          refine ⟨⟨by simpa using count, distinct, ?_, errors⟩, returnedLaw, outcomes⟩
          intro event member
          obtain ⟨bufferSame, k, _, within, position⟩ := members event member
          exact ⟨bufferSame, k, within, position⟩

theorem appendCDigitsPositionAndTableProvenance_proven :
    AppendCDigitsPositionAndTableProvenance := by
  apply batchC_accounting

theorem appendNineDigitsBranchAccounting_proven : AppendNineDigitsBranchAccounting := by
  intro W V Iter State Buf Other ops digits buffer pos world
  apply batchAppendNine_accounting W V Iter State Buf Other ops digits buffer pos world

theorem appendCDigitsFastSpanAccounting_proven : AppendCDigitsFastSpanAccounting := by
  apply batchFast_accounting

end JuliaLean.Proofs.base.intfuncs.Models2Group16
