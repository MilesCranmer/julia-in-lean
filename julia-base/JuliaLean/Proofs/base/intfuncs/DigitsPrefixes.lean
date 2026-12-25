import JuliaLean.Proofs.base.intfuncs
import JuliaLean.Proofs.Search.roundints.Digits
import JuliaLean.Proofs.Search.roundints.PowersResults
import JuliaLean.Proofs.Search.roundints.SquareRoot


namespace JuliaLean.Proofs.Search.roundints.Digits

open JuliaLean JuliaLean.Reasonable JuliaLean.base.intfuncs

private theorem batch_take_set_next {A : Type} (xs : List A) (k : Nat) (d : A)
    (hk : k < xs.length) :
    (xs.set k d).take (k + 1) = xs.take k ++ [d] := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simpa [List.set, List.take] using congrArg (List.cons x) (ih k (by simpa using hk))

private theorem batch_take_set_after {A : Type} (xs : List A) (k n : Nat) (d : A)
    (hn : n ≤ k) : (xs.set k d).take n = xs.take n := by
  induction xs generalizing k n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases k with
      | zero => omega
      | succ k => simpa [List.set, List.take] using congrArg (List.cons x) (ih k n (by omega))

private theorem batch_fold_succ_success {A : Type}
    (step : A → Nat → Jl A) (n : Nat) (start out : A)
    (h : (List.range (n + 1)).foldlM step start = .ok out) :
    ∃ mid, (List.range n).foldlM step start = .ok mid ∧ step mid n = .ok out := by
  rw [List.range_succ, List.foldlM_append] at h
  cases hm : (List.range n).foldlM step start with
  | error e => simp [hm, Bind.bind, Except.bind] at h
  | ok mid =>
    refine ⟨mid, rfl, ?_⟩
    cases hs : step mid n <;>
      simpa only [hm, hs, List.foldlM_cons, List.foldlM_nil,
        Bind.bind, Except.bind, Pure.pure, Except.pure] using h

private def batchSlotStep {A S : Type} (step : Nat → S → Jl (S × A))
    (offset : Nat) (p : Vector A × S) (j : Nat) : Jl (Vector A × S) := do
  let (next, digit) ← step j p.2
  pure (vectorStore p.1 (p.1.first + ((offset + j : Nat) : Int)) digit, next)

private theorem batch_slot_success {A S : Type}
    (step : Nat → S → Jl (S × A)) (offset : Nat) (p out : Vector A × S) (j : Nat)
    (h : batchSlotStep step offset p j = .ok out) :
    ∃ next digit, step j p.2 = .ok (next, digit) ∧
      out = (vectorStore p.1 (p.1.first + ((offset + j : Nat) : Int)) digit, next) := by
  cases hc : step j p.2 with
  | error e => simp [batchSlotStep, hc, Bind.bind, Except.bind] at h
  | ok v =>
    rcases v with ⟨next, digit⟩
    refine ⟨next, digit, rfl, ?_⟩
    have he : (vectorStore p.1 (p.1.first + ((offset + j : Nat) : Int)) digit, next) = out := by
      simpa [batchSlotStep, hc, Bind.bind, Except.bind, Pure.pure, Except.pure] using h
    exact he.symm

private theorem batch_slots_agree {A S : Type}
    (step : Nat → S → Jl (S × A)) (offset : Nat)
    (left right : Vector A) (seed : S)
    (hinit : left.values.take offset = right.values.take offset) (n : Nat) :
    offset + n ≤ left.values.length → offset + n ≤ right.values.length →
    ∀ (outL outR : Vector A × S),
      (List.range n).foldlM (batchSlotStep step offset) (left, seed) = .ok outL →
      (List.range n).foldlM (batchSlotStep step offset) (right, seed) = .ok outR →
      outL.2 = outR.2 ∧ outL.1.values.length = left.values.length ∧
      outR.1.values.length = right.values.length ∧
      outL.1.values.take (offset + n) = outR.1.values.take (offset + n) := by
  induction n with
  | zero =>
    intro _ _ outL outR hL hR
    change Except.ok (left, seed) = .ok outL at hL
    change Except.ok (right, seed) = .ok outR at hR
    cases hL
    cases hR
    exact ⟨rfl, rfl, rfl, by simpa using hinit⟩
  | succ n ih =>
    intro hlenL hlenR outL outR hL hR
    obtain ⟨midL, hmL, hsL⟩ := batch_fold_succ_success _ n _ _ hL
    obtain ⟨midR, hmR, hsR⟩ := batch_fold_succ_success _ n _ _ hR
    obtain ⟨hc, hl, hr, hv⟩ := ih (by omega) (by omega) midL midR hmL hmR
    obtain ⟨nextL, digitL, hdL, heL⟩ := batch_slot_success step offset midL outL n hsL
    obtain ⟨nextR, digitR, hdR, heR⟩ := batch_slot_success step offset midR outR n hsR
    have he : (nextL, digitL) = (nextR, digitR) := by
      rw [hc] at hdL
      exact Except.ok.inj (hdL.symm.trans hdR)
    have hnext : nextL = nextR := congrArg Prod.fst he
    have hdigit : digitL = digitR := congrArg Prod.snd he
    subst nextR
    subst digitR
    subst outL
    subst outR
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simpa only [vectorStore, List.length_set] using hl
    · simpa only [vectorStore, List.length_set] using hr
    · have hiL : (midL.1.first + ((offset + n : Nat) : Int) - midL.1.first).toNat = offset + n := by omega
      have hiR : (midR.1.first + ((offset + n : Nat) : Int) - midR.1.first).toNat = offset + n := by omega
      have hoff : offset + (n + 1) = (offset + n) + 1 := by omega
      simp only [vectorStore, hiL, hiR, hoff]
      rw [batch_take_set_next _ _ _ (by omega), batch_take_set_next _ _ _ (by omega), hv]

private theorem batch_slots_prefix {A S : Type}
    (step : Nat → S → Jl (S × A)) (offset : Nat)
    (left right : Vector A) (seed : S)
    (hinit : left.values.take offset = right.values.take offset) (m : Nat) :
    ∀ n, n ≤ m → offset + n ≤ left.values.length → offset + m ≤ right.values.length →
    ∀ (outL outR : Vector A × S),
      (List.range n).foldlM (batchSlotStep step offset) (left, seed) = .ok outL →
      (List.range m).foldlM (batchSlotStep step offset) (right, seed) = .ok outR →
      outR.1.values.take (offset + n) = outL.1.values.take (offset + n) := by
  induction m with
  | zero =>
    intro n hn hl hr outL outR hL hR
    have hn0 : n = 0 := by omega
    subst n
    exact (batch_slots_agree step offset left right seed hinit 0 hl hr outL outR hL hR).2.2.2.symm
  | succ m ih =>
    intro n hn hl hr outL outR hL hR
    by_cases he : n = m + 1
    · subst n
      exact (batch_slots_agree step offset left right seed hinit (m + 1) hl hr outL outR hL hR).2.2.2.symm
    · obtain ⟨midR, hmR, hsR⟩ := batch_fold_succ_success _ m _ _ hR
      obtain ⟨next, digit, _, hout⟩ := batch_slot_success step offset midR outR m hsR
      subst outR
      have hp := ih n (by omega) hl (by omega) outL midR hL hmR
      have hi : (midR.1.first + ((offset + m : Nat) : Int) - midR.1.first).toNat = offset + m := by omega
      simp only [vectorStore, hi]
      rw [batch_take_set_after _ _ _ _ (by omega)]
      exact hp

private theorem batch_slots_complete_prefix {A S : Type}
    (step : Nat → S → Jl (S × A)) (offset : Nat)
    (left right : Vector A) (seed : S)
    (hinit : left.values.take offset = right.values.take offset)
    (hleft : offset ≤ left.values.length) (hsize : left.values.length ≤ right.values.length)
    (outL outR : Vector A × S)
    (hL : (List.range (left.values.length - offset)).foldlM
      (batchSlotStep step offset) (left, seed) = .ok outL)
    (hR : (List.range (right.values.length - offset)).foldlM
      (batchSlotStep step offset) (right, seed) = .ok outR) :
    outR.1.values.take left.values.length = outL.1.values := by
  have hn : offset + (left.values.length - offset) = left.values.length := by omega
  have hm : offset + (right.values.length - offset) = right.values.length := by omega
  have hp := batch_slots_prefix step offset left right seed hinit
    (right.values.length - offset) (left.values.length - offset)
    (by omega) (by omega) (by omega) outL outR hL hR
  have hl := (batch_slots_agree step offset left left seed rfl
    (left.values.length - offset) (by omega) (by omega) outL outL hL hL).2.1
  rw [hn] at hp
  have ht : outL.1.values.take left.values.length = outL.1.values := by
    rw [← hl, List.take_length]
  rw [ht] at hp
  exact hp

private theorem batch_direct_pair {A : Type} (digit : Nat → Jl A)
    (indices : List Nat) (before : Vector A) :
    indices.foldlM
      (batchSlotStep (fun j (_ : Unit) => do let d ← digit j; pure ((), d)) 0)
      (before, ()) =
    (indices.foldlM (fun a j => do
      let d ← digit j
      pure (vectorStore a (a.first + (j : Int)) d)) before).map (fun a => (a, ())) := by
  induction indices generalizing before with
  | nil => rfl
  | cons j indices ih =>
    cases hd : digit j with
    | error e => simp [List.foldlM_cons, batchSlotStep, hd, Bind.bind, Except.bind, Except.map]
    | ok d =>
      simpa only [List.foldlM_cons, batchSlotStep, Nat.zero_add, hd,
        Bind.bind, Except.bind, Pure.pure, Except.pure] using
        ih (vectorStore before (before.first + (j : Int)) d)

private theorem batch_direct_complete_prefix {A : Type} (digit : Nat → Jl A)
    (left right outL outR : Vector A) (hsize : left.values.length ≤ right.values.length)
    (hL : (List.range left.values.length).foldlM (fun a j => do
      let d ← digit j; pure (vectorStore a (a.first + (j : Int)) d)) left = .ok outL)
    (hR : (List.range right.values.length).foldlM (fun a j => do
      let d ← digit j; pure (vectorStore a (a.first + (j : Int)) d)) right = .ok outR) :
    outR.values.take left.values.length = outL.values := by
  apply batch_slots_complete_prefix
    (fun j (_ : Unit) => do let d ← digit j; pure ((), d)) 0 left right ()
    rfl (Nat.zero_le _) hsize (outL, ()) (outR, ())
  · simpa only [Nat.sub_zero, batch_direct_pair, hL, Except.map]
  · simpa only [Nat.sub_zero, batch_direct_pair, hR, Except.map]

private theorem batch_project_success {A S : Type}
    (action : Jl (Vector A × S)) (out : Vector A)
    (h : (do let p ← action; pure p.1) = .ok out) :
    ∃ state, action = .ok (out, state) := by
  cases action with
  | error e => cases h
  | ok p =>
    rcases p with ⟨a, state⟩
    have he : a = out := Except.ok.inj h
    subst out
    exact ⟨state, rfl⟩

private theorem batch_bind_slot {A S Q D : Type}
    (generate : S → Jl (Q × D)) (convert : D → Jl A) (advance : Q → S)
    (offset : Nat) (p : Vector A × S) (j : Nat) :
    batchSlotStep (fun _ s => do
      let (q, d) ← generate s
      let d ← convert d
      pure (advance q, d)) offset p j =
    (do let (q, d) ← generate p.2
        let d ← convert d
        pure (vectorStore p.1 (p.1.first + ((offset + j : Nat) : Int)) d, advance q)) := by
  cases hc : generate p.2 with
  | error e => simp [batchSlotStep, hc, Bind.bind, Except.bind]
  | ok v =>
    cases hd : convert v.2 <;>
      simp [batchSlotStep, hc, hd, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem batch_take_length_take {A : Type} (xs : List A) (n : Nat) :
    xs.take (xs.take n).length = xs.take n := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => simpa using congrArg (List.cons x) (ih n)

private theorem batch_digits_prefix {N B S D T : Type}
    (nvalue : N → Int) (bo : IntegerOps B)
    (hasMax : Bool) (elementMax : Int) (isBitInteger : Bool)
    (toIntBase : B → Jl JInt64) (trailingZeros : JInt64 → Nat)
    (shiftMask : N → Nat → Int → D) (divrem : N → B → Jl (N × D))
    (fldmodFirst : N → B → Jl (N × D)) (signed : N → S)
    (neg : S → S) (fldmodRest : S → B → Jl (S × D)) (convert : D → Jl T)
    (left right outL outR : Vector T) (n : N) (base : B)
    (hsize : left.values.length ≤ right.values.length)
    (hL : digitsBang nvalue bo hasMax elementMax isBitInteger toIntBase trailingZeros
      shiftMask divrem fldmodFirst signed neg fldmodRest convert left n base = .ok outL)
    (hR : digitsBang nvalue bo hasMax elementMax isBitInteger toIntBase trailingZeros
      shiftMask divrem fldmodFirst signed neg fldmodRest convert right n base = .ok outR) :
    outR.values.take left.values.length = outL.values := by
  by_cases hdom : bo.value (bo.abs base) < 2
  · simp [digitsBang, hdom] at hL
  by_cases hmax : (hasMax && decide (bo.value (bo.sub (bo.abs base) (bo.ofInt 1)) > elementMax)) = true
  · simp [digitsBang, hdom, hmax] at hL
  by_cases hnil : left.values = []
  · have he : left = outL := by
      simpa [digitsBang, hdom, hmax, hnil, Pure.pure, Except.pure] using hL
    rw [← he, hnil]
    rfl
  have hleft : 0 < left.values.length := by
    cases hv : left.values with
    | nil => exact False.elim (hnil hv)
    | cons a tail => simp [hv]
  have heL : left.values.isEmpty = false := by
    cases hv : left.values with
    | nil => exact False.elim (hnil hv)
    | cons a tail => rfl
  have heR : right.values.isEmpty = false := by
    cases hv : right.values with
    | nil =>
      rw [hv] at hsize
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hleft hsize))
    | cons a tail => rfl
  by_cases hpos : bo.value base > 0
  · by_cases hfast :
        (ispow2_Integer bo.value bo.countOnes base && decide (nvalue n ≥ 0) &&
          isBitInteger && decide (bo.value base ≤ IntTy.max .i64)) = true
    · cases hb : toIntBase base with
      | error e =>
        simp [digitsBang, hdom, hmax, heL, hpos, hfast, hb, Bind.bind, Except.bind] at hL
      | ok nativeBase =>
        apply batch_direct_complete_prefix
          (fun j => convert (shiftMask n (trailingZeros nativeBase * j) (nativeBase.val - 1)))
          left right outL outR hsize
        · simpa only [digitsBang, hdom, hmax, heL, hpos, hfast, hb,
            Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
            Pure.pure, Except.pure] using hL
        · simpa only [digitsBang, hdom, hmax, heR, hpos, hfast, hb,
            Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
            Pure.pure, Except.pure] using hR
    · let step : Nat → N → Jl (N × T) := fun _ current => do
        let (q, d) ← divrem current base
        let d ← convert d
        pure (q, d)
      have hstep : batchSlotStep step 0 = (fun (s : Vector T × N) (j : Nat) => do
          let (q, d) ← divrem s.2 base
          let digit ← convert d
          pure (vectorStore s.1 (s.1.first + j) digit, q)) := by
        funext s j
        simpa only [step, Nat.zero_add, id_eq] using
          batch_bind_slot (fun x => divrem x base) convert id 0 s j
      have hcallL :
          (do let p ← (List.range left.values.length).foldlM
                (batchSlotStep step 0) (left, n)
              pure p.1) = .ok outL := by
        simpa only [digitsBang, hdom, hmax, heL, hpos, hfast,
          Bool.false_eq_true, ↓reduceIte, hstep] using hL
      have hcallR :
          (do let p ← (List.range right.values.length).foldlM
                (batchSlotStep step 0) (right, n)
              pure p.1) = .ok outR := by
        simpa only [digitsBang, hdom, hmax, heR, hpos, hfast,
          Bool.false_eq_true, ↓reduceIte, hstep] using hR
      obtain ⟨lastL, hfoldL⟩ := batch_project_success _ outL hcallL
      obtain ⟨lastR, hfoldR⟩ := batch_project_success _ outR hcallR
      apply batch_slots_complete_prefix step 0 left right n rfl (Nat.zero_le _)
        hsize (outL, lastL) (outR, lastR)
      · simpa using hfoldL
      · simpa using hfoldR
  · cases hf : fldmodFirst n (bo.neg base) with
    | error e =>
      simp [digitsBang, hdom, hmax, heL, hpos, hf, Bind.bind, Except.bind] at hL
    | ok first =>
      rcases first with ⟨q, d⟩
      cases hd : convert d with
      | error e =>
        simp [digitsBang, hdom, hmax, heL, hpos, hf, hd, Bind.bind, Except.bind] at hL
      | ok digit =>
        let startL := vectorStore left left.first digit
        let startR := vectorStore right right.first digit
        let seed := neg (signed q)
        let step : Nat → S → Jl (S × T) := fun _ current => do
          let (q, d) ← fldmodRest current (bo.neg base)
          let d ← convert d
          pure (neg q, d)
        have hlenL : startL.values.length = left.values.length := by
          simp only [startL, vectorStore, List.length_set]
        have hlenR : startR.values.length = right.values.length := by
          simp only [startR, vectorStore, List.length_set]
        have hprefix : startL.values.take 1 = startR.values.take 1 := by
          have hiL : (left.first - left.first).toNat = 0 := by omega
          have hiR : (right.first - right.first).toNat = 0 := by omega
          simp only [startL, startR, vectorStore, hiL, hiR]
          rw [show (1 : Nat) = 0 + 1 from rfl,
            batch_take_set_next _ _ _ (by omega), batch_take_set_next _ _ _ (by omega)]
          rfl
        have hstep : batchSlotStep step 1 = (fun (s : Vector T × S) (j : Nat) => do
            let (q, d) ← fldmodRest s.2 (bo.neg base)
            let digit ← convert d
            pure (vectorStore s.1 (s.1.first + (j + 1)) digit, neg q)) := by
          funext s j
          simpa only [step, Int.natCast_add, Int.natCast_one, Int.add_comm 1 (j : Int)] using
            batch_bind_slot (fun x => fldmodRest x (bo.neg base)) convert neg 1 s j
        have hcallL :
            (do let p ← (List.range (startL.values.length - 1)).foldlM
                  (batchSlotStep step 1) (startL, seed)
                pure p.1) = .ok outL := by
          simpa only [digitsBang, hdom, hmax, heL, hpos, hf, hd,
            Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
            Pure.pure, Except.pure, startL, seed, hstep] using hL
        have hcallR :
            (do let p ← (List.range (startR.values.length - 1)).foldlM
                  (batchSlotStep step 1) (startR, seed)
                pure p.1) = .ok outR := by
          simpa only [digitsBang, hdom, hmax, heR, hpos, hf, hd,
            Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
            Pure.pure, Except.pure, startR, seed, hstep] using hR
        obtain ⟨lastL, hfoldL⟩ := batch_project_success _ outL hcallL
        obtain ⟨lastR, hfoldR⟩ := batch_project_success _ outR hcallR
        have hp := batch_slots_complete_prefix step 1 startL startR seed hprefix
          (by omega) (by omega) (outL, lastL) (outR, lastR) hfoldL hfoldR
        simpa only [hlenL] using hp

private theorem batch_zeros_length {A : Type} (zero : A) (length : Int)
    (out : Vector A) (h : zerosVector zero length = .ok out) :
    out.values.length = length.toNat := by
  unfold zerosVector JInt.convert at h
  split at h
  · dsimp only [Bind.bind, Except.bind] at h
    split at h
    · cases h
    · have he := Except.ok.inj h
      cases he
      exact List.length_replicate
  · cases h

private theorem batch_padding_prefix
    (c : DigitCallees) (t b p q e : IntTy) (n : JInt t) (base : JInt b)
    (lo : JInt p) (hi : JInt q) (small large : Vector (JInt e))
    (hpad : lo.val ≤ hi.val)
    (hs : digitsBits c e n base lo = .ok small)
    (hl : digitsBits c e n base hi = .ok large) :
    large.values.take small.values.length = small.values := by
  cases hcl : ndigitsBits c n base lo with
  | error err => simp [digitsBits, digits_Type, hcl, Bind.bind, Except.bind] at hs
  | ok countL =>
    cases hcr : ndigitsBits c n base hi with
    | error err => simp [digitsBits, digits_Type, hcr, Bind.bind, Except.bind] at hl
    | ok countR =>
      cases hzl : zerosVector (JuliaLean.base.int.lit e 0) countL with
      | error err => simp [digitsBits, digits_Type, hcl, hzl, Bind.bind, Except.bind] at hs
      | ok beforeL =>
        cases hzr : zerosVector (JuliaLean.base.int.lit e 0) countR with
        | error err => simp [digitsBits, digits_Type, hcr, hzr, Bind.bind, Except.bind] at hl
        | ok beforeR =>
          have hfillL : digitsBangBits beforeL n base = .ok small := by
            simpa only [digitsBits, digits_Type, hcl, hzl, Bind.bind, Except.bind] using hs
          have hfillR : digitsBangBits beforeR n base = .ok large := by
            simpa only [digitsBits, digits_Type, hcr, hzr, Bind.bind, Except.bind] using hl
          have hcounts := padding_monotone c t b p q n base lo hi countL countR hpad hcl hcr
          have hlenL := batch_zeros_length _ countL beforeL hzl
          have hlenR := batch_zeros_length _ countR beforeR hzr
          have hsize : beforeL.values.length ≤ beforeR.values.length := by omega
          unfold digitsBangBits at hfillL hfillR
          have hp := batch_digits_prefix (hsize := hsize) (hL := hfillL) (hR := hfillR)
          rw [← hp]
          exact batch_take_length_take large.values beforeL.values.length

end JuliaLean.Proofs.Search.roundints.Digits

namespace JuliaLean.Proofs.Search.roundints.Digits

open JuliaLean JuliaLean.Reasonable JuliaLean.base.intfuncs

/-- Integer fields of destination vectors are inputs. Successful result
vectors and every intermediate value remain unrestricted. -/
def FillPrefixReasonable : Prop :=
  ∀ (t b e : IntTy) (n : JInt t) (base : JInt b)
    (small large outSmall outLarge : Vector (JInt e)),
    ReasonableJInt n → ReasonableJInt base →
    ReasonableInt small.first → ReasonableInt (small.values.length : Int) →
    (∀ x ∈ small.values, ReasonableJInt x) →
    (∀ i ∈ small.writes, ReasonableInt i) →
    ReasonableInt large.first → ReasonableInt (large.values.length : Int) →
    (∀ x ∈ large.values, ReasonableJInt x) →
    (∀ i ∈ large.writes, ReasonableInt i) →
    small.first = large.first → small.values.length ≤ large.values.length →
    digitsBangBits small n base = .ok outSmall →
    digitsBangBits large n base = .ok outLarge →
    outLarge.values.take small.values.length = outSmall.values

theorem FillPrefixReasonable_weaken : FillPrefix → FillPrefixReasonable := by
  intro h t b e n base small large outSmall outLarge _ _ _ _ _ _ _ _ _ _
  apply h

theorem FillPrefixReasonable_proven : FillPrefixReasonable := by
  intro t b e n base small large outSmall outLarge _ _ _ _ _ _ _ _ _ _ _ hsize hs hl
  unfold digitsBangBits at hs hl
  exact batch_digits_prefix (hsize := hsize) (hL := hs) (hR := hl)

theorem FillPrefix_proven : FillPrefix := by
  intro t b e n base small large outSmall outLarge _ hsize hs hl
  unfold digitsBangBits at hs hl
  exact batch_digits_prefix (hsize := hsize) (hL := hs) (hR := hl)

def InitialContentsIndependentReasonable : Prop :=
  ∀ (t b e : IntTy) (n : JInt t) (base : JInt b)
    (left right outLeft outRight : Vector (JInt e)),
    ReasonableJInt n → ReasonableJInt base →
    ReasonableInt left.first → ReasonableInt (left.values.length : Int) →
    (∀ x ∈ left.values, ReasonableJInt x) →
    (∀ i ∈ left.writes, ReasonableInt i) →
    ReasonableInt right.first → ReasonableInt (right.values.length : Int) →
    (∀ x ∈ right.values, ReasonableJInt x) →
    (∀ i ∈ right.writes, ReasonableInt i) →
    left.first = right.first → left.values.length = right.values.length →
    digitsBangBits left n base = .ok outLeft →
    digitsBangBits right n base = .ok outRight →
    outLeft.values = outRight.values

theorem InitialContentsIndependentReasonable_weaken :
    InitialContentsIndependent → InitialContentsIndependentReasonable := by
  intro h t b e n base left right outLeft outRight _ _ _ _ _ _ _ _ _ _
  apply h

theorem InitialContentsIndependentReasonable_proven : InitialContentsIndependentReasonable := by
  intro t b e n base left right outLeft outRight _ _ _ _ _ _ _ _ _ _ hf hlen hL hR
  have hRL := FillPrefix_proven t b e n base left right outLeft outRight hf (by omega) hL hR
  have hLR := FillPrefix_proven t b e n base right left outRight outLeft hf.symm (by omega) hR hL
  rw [← hlen] at hLR
  have ht := congrArg (fun xs : List (JInt e) => xs.take left.values.length) hRL
  simp only [List.take_take, Nat.min_self] at ht
  rw [hRL, hLR] at ht
  exact ht

theorem InitialContentsIndependent_proven : InitialContentsIndependent := by
  intro t b e n base left right outLeft outRight hf hlen hL hR
  have hRL := FillPrefix_proven t b e n base left right outLeft outRight hf (by omega) hL hR
  have hLR := FillPrefix_proven t b e n base right left outRight outLeft hf.symm (by omega) hR hL
  rw [← hlen] at hLR
  have ht := congrArg (fun xs : List (JInt e) => xs.take left.values.length) hRL
  simp only [List.take_take, Nat.min_self] at ht
  rw [hRL, hLR] at ht
  exact ht

def PaddingPrefixReasonable : Prop :=
  ∀ (c : DigitCallees) (t b p q e : IntTy) (n : JInt t) (base : JInt b)
    (lo : JInt p) (hi : JInt q) (small large : Vector (JInt e)),
    ReasonableJInt n → ReasonableJInt base → ReasonableJInt lo → ReasonableJInt hi →
    lo.val ≤ hi.val →
    digitsBits c e n base lo = .ok small →
    digitsBits c e n base hi = .ok large →
    large.values.take small.values.length = small.values

theorem PaddingPrefixReasonable_weaken : PaddingPrefix → PaddingPrefixReasonable := by
  intro h c t b p q e n base lo hi small large _ _ _ _
  apply h

theorem PaddingPrefixReasonable_proven : PaddingPrefixReasonable := by
  intro c t b p q e n base lo hi small large _ _ _ _ hpad hs hl
  exact batch_padding_prefix c t b p q e n base lo hi small large hpad hs hl

theorem PaddingPrefix_proven : PaddingPrefix := by
  intro c t b p q e n base lo hi small large hpad hs hl
  exact batch_padding_prefix c t b p q e n base lo hi small large hpad hs hl

end JuliaLean.Proofs.Search.roundints.Digits

namespace JuliaLean.Proofs.base.intfuncs.DigitsPrefixes

open JuliaLean.Registry

def entries : List Entry := [
  { id := "roundints-digits-padding-prefix", juliaFile := "base/intfuncs.jl",
    juliaFns := ["digits"], statement := "Increasing padding preserves the old low-order digit prefix.",
    source := "docstring base/intfuncs.jl:1170-1174", status := .proven,
    prop := ``JuliaLean.Proofs.Search.roundints.Digits.PaddingPrefix,
    thm := some ``JuliaLean.Proofs.Search.roundints.Digits.PaddingPrefix_proven,
    rprop := some ``JuliaLean.Proofs.Search.roundints.Digits.PaddingPrefixReasonable,
    rweaken := some ``JuliaLean.Proofs.Search.roundints.Digits.PaddingPrefixReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.Search.roundints.Digits.PaddingPrefixReasonable_proven },
  { id := "roundints-digits-initial-contents", juliaFile := "base/intfuncs.jl",
    juliaFns := ["digits!"], statement := "Successful filling is independent of the prior destination contents.",
    source := "docstring base/intfuncs.jl:1224-1228", status := .proven,
    prop := ``JuliaLean.Proofs.Search.roundints.Digits.InitialContentsIndependent,
    thm := some ``JuliaLean.Proofs.Search.roundints.Digits.InitialContentsIndependent_proven,
    rprop := some ``JuliaLean.Proofs.Search.roundints.Digits.InitialContentsIndependentReasonable,
    rweaken := some ``JuliaLean.Proofs.Search.roundints.Digits.InitialContentsIndependentReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.Search.roundints.Digits.InitialContentsIndependentReasonable_proven },
  { id := "roundints-digits-fill-prefix", juliaFile := "base/intfuncs.jl",
    juliaFns := ["digits!"], statement := "Short and long destination vectors receive identical common low-order digits.",
    source := "docstring base/intfuncs.jl:1224-1228", status := .proven,
    prop := ``JuliaLean.Proofs.Search.roundints.Digits.FillPrefix,
    thm := some ``JuliaLean.Proofs.Search.roundints.Digits.FillPrefix_proven,
    rprop := some ``JuliaLean.Proofs.Search.roundints.Digits.FillPrefixReasonable,
    rweaken := some ``JuliaLean.Proofs.Search.roundints.Digits.FillPrefixReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.Search.roundints.Digits.FillPrefixReasonable_proven }
]

end JuliaLean.Proofs.base.intfuncs.DigitsPrefixes

