import JuliaLean.Proofs.base.strings.util.ReplaceHelpers

/-!
# Standalone replacement-engine proof core for `stringutil-replace-occurrences`

Proves the complete left-to-right scan and termination contract for `replaceIO` and
`replaceString` (parameterized by an abstract event record `CoreEv`) in a small standalone
module so `JuliaLean/Proofs/base/strings/util.lean` only needs thin glue.
-/

namespace JuliaLean.Proofs.base.strings.util.ReplaceCore

set_option maxHeartbeats 400000
set_option maxRecDepth 2048

open JuliaLean
open JuliaLean.base.strings.basic (Index int firstindexString)
open JuliaLean.base.strings.util
open JuliaLean.Proofs.base.strings.util.ReplaceHelpers

abbrev Error := JuliaLean.base.strings.string.StringError

structure CoreEv (Ev Q R : Type) where
  whole : Ev
  keep : Index → Index → Ev
  apply : R → ReplaceRange → Q → Ev
  rest : Index → Ev

structure CoreCallees (IO Q R O E : Type) where
  writeString : IO → Raw → Except E IO
  unsafeWrite : IO → Raw → Index → Index → Except E IO
  replace : IO → R → Raw → ReplaceRange → Q → Except E (IO × Index)
  writeRest : IO → Raw → Index → Except E IO
  newBuffer : Index → Except E IO
  takeString : IO → Except E O
  toString : Raw → Except E O

def CoreTotal {IO Q R O E : Type} (cal : CoreCallees IO Q R O E) : Prop :=
  (∀ io s, ∃ v, cal.writeString io s = .ok v) ∧
  (∀ io s i n, ∃ v, cal.unsafeWrite io s i n = .ok v) ∧
  (∀ io r s range p, ∃ v, cal.replace io r s range p = .ok v) ∧
  (∀ io s i, ∃ v, cal.writeRest io s i = .ok v) ∧
  (∀ h, ∃ v, cal.newBuffer h = .ok v) ∧
  (∀ io, ∃ v, cal.takeString io = .ok v) ∧
  (∀ s, ∃ v, cal.toString s = .ok v)

def coreInitOps {P Q R E : Type} (liftS : Error → E) (liftJ : JlError → E)
    (patternReplacer : P → Q) (findnext : Q → Raw → Index → Except E (Option ReplaceSearchResult)) :
    ReplaceInitOps Raw P Q R E where
  patternReplacer := patternReplacer
  firstindex := fun s => .ok (firstindexString s)
  lastindex := fun s => (JuliaLean.base.strings.string.stringThisind s
    (JuliaLean.base.strings.string.stringNcodeunits s)).mapError liftS
  nextind := fun s i => (JuliaLean.base.strings.string.stringNextind s i).mapError liftS
  findnext := findnext
  domainError := fun _ => liftJ (.domainError "`count` must be non-negative.")

def coreEngine {Ev Q R IO O E : Type} (ev : CoreEv Ev Q R)
    (liftS : Error → E) (liftT : JuliaLean.base.tuple.TupleError → E) (liftJ : JlError → E)
    (findnext : Q → Raw → Index → Except E (Option ReplaceSearchResult))
    (argmin : List Index → Index) (cal : CoreCallees IO Q R O E) :
    ReplaceEngineOps Raw Q Q R (IO × List Ev) (O × List Ev) E where
  initOps := coreInitOps liftS liftJ patReplacer findnext
  finishOps :=
    { firstindex := fun s => .ok (firstindexString s)
      first := ReplaceRange.first
      writeRest := fun io s i => do return (← cal.writeRest io.1 s i, io.2 ++ [ev.rest i]) }
  onceOps :=
    { argmin := argmin
      selectRange := fun xs x => (JuliaLean.base.tuple.getindexInt xs x).mapError liftT
      selectPattern := fun xs x => (JuliaLean.base.tuple.getindexInt xs x).mapError liftT
      selectReplacement := fun xs x => (JuliaLean.base.tuple.getindexInt xs x).mapError liftT
      first := ReplaceRange.first
      last := ReplaceRange.last
      unsafeWrite := fun io s i n => do return (← cal.unsafeWrite io.1 s i n, io.2 ++ [ev.keep i n])
      replace := fun io r s range p => do
        let (h, nb) ← cal.replace io.1 r s range p
        return ((h, io.2 ++ [ev.apply r range p]), nb)
      nextind := fun s i => (JuliaLean.base.strings.string.stringNextind s i).mapError liftS
      findnext := findnext }
  writeString io s := do return (← cal.writeString io.1 s, io.2 ++ [ev.whole])
  sizeof s := .ok (JuliaLean.base.strings.string.stringNcodeunits s)
  newBuffer h := do return (← cal.newBuffer h, [])
  liftJ := liftJ
  takeString io := do return (← cal.takeString io.1, io.2)
  toString s := do return (← cal.toString s, [])

def coreInstalledArgmin (elementType : {I : Type} → JuliaLean.base.reduce.JIterator I →
      JuliaLean.base.reduce.EltypeStatus)
    (pairs : JuliaLean.base.reduce.JIterator Index →
      JuliaLean.base.reduce.JIterator (Index × Index)) (xs : List Index) : Jl Index :=
  JuliaLean.base.reduce.argmin elementType pairs id
    (JuliaLean.base.operators.isgreater JuliaLean.base.operators.isunordered
      JuliaLean.base.operators.isunordered
      (JuliaLean.base.operators.islessReal JuliaLean.base.int.slt_int)
      (JuliaLean.base.operators.islessReal JuliaLean.base.int.slt_int))
    (.values xs)

def CoreArgminInstalled (argmin : List Index → Index) : Prop :=
  ∀ (elementType : {I : Type} → JuliaLean.base.reduce.JIterator I →
      JuliaLean.base.reduce.EltypeStatus)
    (pairs : JuliaLean.base.reduce.JIterator Index →
      JuliaLean.base.reduce.JIterator (Index × Index)) (xs : List Index) (k : Index),
    pairs (.values xs) = .values ((List.range xs.length).zip xs |>.map
      (fun iv => (int (iv.1 + 1), iv.2))) →
    coreInstalledArgmin elementType pairs xs = .ok k → argmin xs = k

def coreOccurrenceOf : Option ReplaceSearchResult → Option ReplaceRange
  | none => none
  | some found =>
    if (replaceSearchFirst found).val = 0 then none
    else some (match found with
      | .index i => ⟨i, i⟩
      | .range r => r)

def coreOccOf {Q E : Type} (findnext : Q → Raw → Index → Except E (Option ReplaceSearchResult))
    (s : Raw) (p : Q) (k : Index) : Option ReplaceRange :=
  match findnext p s k with
  | .ok v => coreOccurrenceOf v
  | .error _ => none

structure CoreFindsForward {Q E : Type}
    (findnext : Q → Raw → Index → Except E (Option ReplaceSearchResult)) (s : Raw) (p : Q) :
    Prop where
  total : ∀ k : Index, 1 ≤ k.val → ∃ v, findnext p s k = .ok v
  inString : ∀ (k : Index) (v : Option ReplaceSearchResult) (r : ReplaceRange), 1 ≤ k.val →
    findnext p s k = .ok v → coreOccurrenceOf v = some r →
    k.val ≤ r.first.val ∧ r.first.val ≤ (s.bytes.length : Int) + 1 ∧
    (r.first.val ≤ r.last.val → r.last.val ≤ (s.bytes.length : Int))
  stable : ∀ (k k' : Index) (v v' : Option ReplaceSearchResult), 1 ≤ k.val → k.val ≤ k'.val →
    findnext p s k = .ok v → findnext p s k' = .ok v' →
    (∀ r, coreOccurrenceOf v = some r → k'.val ≤ r.first.val → coreOccurrenceOf v' = some r) ∧
    (coreOccurrenceOf v = none → coreOccurrenceOf v' = none)

def CoreEarliest {Q R : Type} (occ : Q → Index → Option ReplaceRange) (pats : List (ReplacePair Q R))
    (k : Index) (x : Nat) (q : ReplacePair Q R) (r : ReplaceRange) : Prop :=
  pats[x]? = some q ∧ occ q.pattern k = some r ∧
  ∀ (y : Nat) (q' : ReplacePair Q R) (r' : ReplaceRange), pats[y]? = some q' →
    occ q'.pattern k = some r' →
    r.first.val < r'.first.val ∨ (r.first.val = r'.first.val ∧ x ≤ y)

def coreAppliedEvents {Ev Q R : Type} (ev : CoreEv Ev Q R)
    (q : ReplacePair Q R) (r : ReplaceRange) (i : Index) : List Ev :=
  if i.val = 1 ∨ i.val ≤ r.last.val then
    [ev.keep i (r.first - i), ev.apply q.replacement r q.pattern]
  else []

inductive CoreScan {Ev Q R : Type} (ev : CoreEv Ev Q R)
    (occ : Q → Index → Option ReplaceRange)
    (next : Index → Except Error Index) (pats : List (ReplacePair Q R)) (e1 count : Index) :
    Index → Index → Index → List Ev → Prop where
  | spent {n i k : Index} : count.val < n.val → CoreScan ev occ next pats e1 count n i k [ev.rest i]
  | exhausted {n i k : Index} : n.val ≤ count.val →
      (∀ q ∈ pats, ∀ r, occ q.pattern k = some r → e1.val < r.first.val) →
      CoreScan ev occ next pats e1 count n i k [ev.rest i]
  | emptyAtEnd {n i k : Index} {x : Nat} {q : ReplacePair Q R} {r : ReplaceRange} :
      n.val ≤ count.val → CoreEarliest occ pats k x q r → r.last.val < r.first.val → r.first = e1 →
      CoreScan ev occ next pats e1 count n i k (coreAppliedEvents ev q r i ++ [ev.rest r.first])
  | emptyLast {n i k k' : Index} {x : Nat} {q : ReplacePair Q R} {r : ReplaceRange} :
      n = count → CoreEarliest occ pats k x q r → r.last.val < r.first.val →
      r.first.val < e1.val → next r.first = .ok k' →
      CoreScan ev occ next pats e1 count n i k (coreAppliedEvents ev q r i ++ [ev.rest r.first])
  | emptyMore {n i k k' : Index} {x : Nat} {q : ReplacePair Q R} {r : ReplaceRange}
      {more : List Ev} :
      n.val < count.val → CoreEarliest occ pats k x q r → r.last.val < r.first.val →
      r.first.val < e1.val → next r.first = .ok k' →
      CoreScan ev occ next pats e1 count (n + int 1) r.first k' more →
      CoreScan ev occ next pats e1 count n i k (coreAppliedEvents ev q r i ++ more)
  | matchLast {n i k i' : Index} {x : Nat} {q : ReplacePair Q R} {r : ReplaceRange} :
      n = count → CoreEarliest occ pats k x q r → r.first.val ≤ r.last.val →
      r.first.val < e1.val → next r.last = .ok i' →
      CoreScan ev occ next pats e1 count n i k (coreAppliedEvents ev q r i ++ [ev.rest i'])
  | matchMore {n i k i' : Index} {x : Nat} {q : ReplacePair Q R} {r : ReplaceRange}
      {more : List Ev} :
      n.val < count.val → CoreEarliest occ pats k x q r → r.first.val ≤ r.last.val →
      r.first.val < e1.val → next r.last = .ok i' →
      CoreScan ev occ next pats e1 count (n + int 1) i' i' more →
      CoreScan ev occ next pats e1 count n i k (coreAppliedEvents ev q r i ++ more)

def CoreReplaceScanEvents {Ev Q R : Type} (ev : CoreEv Ev Q R)
    (occ : Q → Index → Option ReplaceRange) (s : Raw)
    (pats : List (ReplacePair Q R)) (count : Index) (whole events : List Ev) : Prop :=
  let e1 : Index := int ((s.bytes.length : Int) + 1)
  ((∀ q ∈ pats, ∀ r, occ q.pattern (int 1) = some r → e1.val < r.first.val) ∧
    events = whole) ∨
  ((∃ q ∈ pats, ∃ r, occ q.pattern (int 1) = some r ∧ r.first.val ≤ e1.val) ∧
    CoreScan ev occ (JuliaLean.base.strings.string.stringNextind s) pats e1 count (int 1) (int 1) (int 1) events)

def coreToIndex {E : Type} {t : IntTy} (liftJ : JlError → E) (n : JInt t) : Except E Index :=
  match JuliaLean.base.int.convert .i64 n with
  | .ok i => .ok i
  | .error e => .error (liftJ e)

def coreFitsInt {t : IntTy} (n : JInt t) : Prop := -(2 ^ 63) ≤ n.val ∧ n.val < 2 ^ 63

/-! ### Helper lemmas -/

private theorem int_lt_of_le_of_ne {a b : Int} (h1 : a ≤ b) (h2 : a ≠ b) : a < b := by omega

private theorem neg_2pow63_le_one : -(2 ^ 63 : Int) ≤ 1 := by omega
private theorem zero_le_one_int : (0 : Int) ≤ 1 := by omega
private theorem not_one_le_zero_int : ¬ ((1 : Int) ≤ 0) := by omega

private theorem toIndex_not_fits {E : Type} {t : IntTy} (liftJ : JlError → E) (count : JInt t)
    (hnf : ¬ coreFitsInt count) :
    coreToIndex liftJ count = .error (liftJ (.inexactError (if IntTy.i64.bits = t.bits then "convert" else "trunc"))) := by
  unfold coreToIndex JuliaLean.base.int.convert JInt.convert
  have hnot : ¬ (IntTy.i64.min ≤ count.val ∧ count.val ≤ IntTy.i64.max) := by
    have hmn : IntTy.i64.min = -(2 ^ 63) := by decide
    have hmx : IntTy.i64.max = 2 ^ 63 - 1 := by decide
    unfold coreFitsInt at hnf
    omega
  simp [hnot]

private theorem toIndex_fits {E : Type} {t : IntTy} (liftJ : JlError → E) (count : JInt t)
    (hlo : -(2 ^ 63) ≤ count.val) (hhi : count.val < 2 ^ 63) :
    coreToIndex liftJ count = .ok (int count.val) := by
  unfold coreToIndex JuliaLean.base.int.convert JInt.convert
  have hok : IntTy.i64.min ≤ count.val ∧ count.val ≤ IntTy.i64.max := by
    have hmn : IntTy.i64.min = -(2 ^ 63) := by decide
    have hmx : IntTy.i64.max = 2 ^ 63 - 1 := by decide
    omega
  simp only [hok.1, hok.2, and_self, dite_true]
  congr 1
  apply Subtype.ext
  exact (int_val_range count.val hlo hhi).symm

private theorem argmin_of_installed {argmin : List Index → Index} (hinst : CoreArgminInstalled argmin)
    (xs : List Index) (hne : xs ≠ []) (hlt : xs.length < 2 ^ 63) :
    ∃ (x : Nat) (m : Index),
      x < xs.length ∧ xs[x]? = some m ∧
      argmin xs = int ((x + 1 : Nat) : Int) ∧
      (∀ (y : Nat) (v : Index), xs[y]? = some v →
        m.val < v.val ∨ (m.val = v.val ∧ x ≤ y)) := by
  obtain ⟨x, m, hxlt, hget, hmin, harg⟩ := argmin_reduce_spec xs hne hlt
  refine ⟨x, m, hxlt, hget, ?_, hmin⟩
  exact hinst (fun _ => .hasEltype)
    (fun _ => .values (((List.range xs.length).zip xs).map (fun iv => (int (iv.1 + 1), iv.2))))
    xs (int ((x + 1 : Nat) : Int)) rfl harg

private def rangeOfOcc {Q E : Type}
    (findnext : Q → Raw → Index → Except E (Option ReplaceSearchResult))
    (s : Raw) (e1 k : Index) (p : Q) : ReplaceRange :=
  (coreOccOf findnext s p k).getD (replaceSentinel e1)

private theorem findRange_aligned {Q E : Type}
    (findnext : Q → Raw → Index → Except E (Option ReplaceSearchResult))
    (s : Raw) (e1 k : Index) (p : Q) (hf : CoreFindsForward findnext s p) (hk : 1 ≤ k.val) :
    (do
      match ← findnext p s k with
      | none => return replaceSentinel e1
      | some found =>
        if (replaceSearchFirst found).val == 0 then
          return replaceSentinel e1
        else
          match found with
          | .index index => return ⟨index, index⟩
          | .range range => return range) =
    .ok (rangeOfOcc findnext s e1 k p) := by
  obtain ⟨v, hv⟩ := hf.total k hk
  unfold rangeOfOcc coreOccOf
  rw [hv]
  cases v with
  | none => rfl
  | some found =>
    simp only [bind, Except.bind, pure, Except.pure, coreOccurrenceOf]
    by_cases h0 : (replaceSearchFirst found).val = 0
    · simp [h0]
    · cases found <;> simp [h0]

private theorem list_mapM_map_ok {α β γ E : Type} (p : α → β) (f : β → Except E γ) (g : α → γ) :
    ∀ (xs : List α), (∀ x ∈ xs, f (p x) = .ok (g x)) →
      (xs.map p).mapM f = .ok (xs.map g)
  | [], _ => rfl
  | x :: xs, hx => by
    rw [List.map_cons, List.mapM_cons, hx x List.mem_cons_self,
      list_mapM_map_ok p f g xs (fun x' h => hx x' (List.mem_cons_of_mem x h))]
    rfl

private theorem int_one_val : (int 1).val = 1 :=
  int_val_range 1 (by omega) (by omega)

private theorem except_bind_ok {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

private theorem except_bind_err {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl

private theorem except_bind_assoc {ε α β γ : Type} (m : Except ε α)
    (f : α → Except ε β) (g : β → Except ε γ) :
    ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
  cases m <;> rfl

private theorem replaceInit_string {Q R E : Type} (liftS : Error → E) (liftJ : JlError → E)
    (findnext : Q → Raw → Index → Except E (Option ReplaceSearchResult))
    (s : Raw) (pairs : List (ReplacePair Q R)) (cnt : Index)
    (hcnt : 0 ≤ cnt.val) (hf : ∀ q ∈ pairs, CoreFindsForward findnext s q.pattern) :
    let e1 := int ((s.bytes.length : Int) + 1)
    let ranges := pairs.map (fun q => rangeOfOcc findnext s e1 (int 1) q.pattern)
    replaceInit (coreInitOps liftS liftJ patReplacer findnext) s pairs cnt =
      .ok (e1, pairs.map (·.pattern), pairs.map (·.replacement), ranges,
        ranges.all (fun r => decide (r.first.val > e1.val))) := by
  obtain ⟨last, hlast, hnext⟩ := stringNextind_lastindex s
  have hnotNeg : ¬ (cnt.val < 0) := Int.not_lt.mpr hcnt
  have hlastOps : (coreInitOps (R := R) liftS liftJ patReplacer findnext).lastindex s = .ok last := by
    dsimp only [coreInitOps]; rw [hlast]; rfl
  have hnextOps : (coreInitOps (R := R) liftS liftJ patReplacer findnext).nextind s last =
      .ok (int ((s.bytes.length : Int) + 1)) := by
    dsimp only [coreInitOps]; rw [hnext]; rfl
  have hfirstOps : (coreInitOps (R := R) liftS liftJ patReplacer findnext).firstindex s = .ok (int 1) := rfl
  have hpatOps : ∀ p : Q, (coreInitOps (R := R) liftS liftJ patReplacer findnext).patternReplacer p = p := fun _ => rfl
  have hfindOps : (coreInitOps (R := R) liftS liftJ patReplacer findnext).findnext = findnext := rfl
  unfold replaceInit
  simp only [hnotNeg, ite_false, hlastOps, hnextOps, hfirstOps, hpatOps, hfindOps, except_bind_ok]
  rw [list_mapM_map_ok (·.pattern) _
    (fun q => rangeOfOcc findnext s (int ((s.bytes.length : Int) + 1)) (int 1) q.pattern) pairs
    (fun q hq => findRange_aligned findnext s (int ((s.bytes.length : Int) + 1)) (int 1) q.pattern
      (hf q hq) (by rw [int_one_val]; exact Int.le_refl 1))]
  try rfl

private theorem replaceRefresh_aligned {Q R E : Type}
    (findnext : Q → Raw → Index → Except E (Option ReplaceSearchResult))
    (s : Raw) (e1 k k' : Index) (hk1 : 1 ≤ k.val) (hkk' : k.val ≤ k'.val) :
    ∀ (pairs : List (ReplacePair Q R)),
      (∀ q ∈ pairs, CoreFindsForward findnext s q.pattern) →
      replaceRefresh findnext s e1 k' (pairs.map (·.pattern))
        (pairs.map (fun q => rangeOfOcc findnext s e1 k q.pattern)) =
      .ok (pairs.map (fun q => rangeOfOcc findnext s e1 k' q.pattern))
  | [], _ => rfl
  | q :: qs, hq => by
    have hfq := hq q List.mem_cons_self
    have hrec := replaceRefresh_aligned findnext s e1 k k' hk1 hkk' qs
      (fun q' h => hq q' (List.mem_cons_of_mem q h))
    simp only [List.map_cons, replaceRefresh, bind, Except.bind, pure, Except.pure]
    by_cases hlt : (rangeOfOcc findnext s e1 k q.pattern).first.val < k'.val
    · simp only [hlt, ite_true]
      obtain ⟨v, hv⟩ := hfq.total k' (Int.le_trans hk1 hkk')
      rw [hv]
      cases v with
      | none =>
        have hhd : rangeOfOcc findnext s e1 k' q.pattern = replaceSentinel e1 := by
          simp only [rangeOfOcc, coreOccOf, hv, coreOccurrenceOf, Option.getD_none]
        simp only [hrec, hhd]
      | some found =>
        by_cases h0 : (replaceSearchFirst found).val = 0
        · have hhd : rangeOfOcc findnext s e1 k' q.pattern = replaceSentinel e1 := by
            simp only [rangeOfOcc, coreOccOf, hv, coreOccurrenceOf, h0, ite_true, Option.getD_none]
          simp only [h0, beq_self_eq_true, ite_true, hrec, hhd]
        · have h0b : ((replaceSearchFirst found).val == 0) = false := beq_false_of_ne h0
          cases found with
          | index idx =>
            have hhd : rangeOfOcc findnext s e1 k' q.pattern = ⟨idx, idx⟩ := by
              simp only [rangeOfOcc, coreOccOf, hv, coreOccurrenceOf, h0, ite_false, Option.getD_some]
            simp only [h0b, Bool.false_eq_true, ite_false, hrec, hhd]
          | range rng =>
            have hhd : rangeOfOcc findnext s e1 k' q.pattern = rng := by
              simp only [rangeOfOcc, coreOccOf, hv, coreOccurrenceOf, h0, ite_false, Option.getD_some]
            simp only [h0b, Bool.false_eq_true, ite_false, hrec, hhd]
    · simp only [hlt, ite_false]
      have hkeep : rangeOfOcc findnext s e1 k q.pattern = rangeOfOcc findnext s e1 k' q.pattern := by
        obtain ⟨v, hv⟩ := hfq.total k hk1
        obtain ⟨v', hv'⟩ := hfq.total k' (Int.le_trans hk1 hkk')
        obtain ⟨hstabSome, hstabNone⟩ := hfq.stable k k' v v' hk1 hkk' hv hv'
        unfold rangeOfOcc coreOccOf at hlt ⊢
        rw [hv] at hlt ⊢
        rw [hv']
        dsimp only at hlt ⊢
        cases ho : coreOccurrenceOf v with
        | none =>
          rw [hstabNone ho]
        | some r =>
          rw [ho] at hlt
          simp only [Option.getD_some] at hlt
          rw [hstabSome r ho (Int.not_lt.mp hlt)]
      rw [hkeep, hrec]

private theorem replaceLoop_zero_absurd (e1v kv : Int) (hke : kv ≤ e1v)
    (hfuel : (e1v + 1 - kv).toNat ≤ 0) : False := by omega

private theorem replaceLoop_step_arith (e1v kv nv cntv k'v n1v : Int) (fuel : Nat)
    (_hk1 : 1 ≤ kv) (hke : kv ≤ e1v) (hfuel : (e1v + 1 - kv).toNat ≤ fuel + 1)
    (hn1 : 1 ≤ nv) (hnk : nv ≤ kv) (hnLt : nv < cntv)
    (hk'Ge : kv + 1 ≤ k'v) (hk'Le : k'v ≤ e1v) (hn1Eq : n1v = nv + 1) :
    1 ≤ k'v ∧ k'v ≤ e1v ∧ (e1v + 1 - k'v).toNat ≤ fuel ∧
    1 ≤ n1v ∧ n1v ≤ k'v ∧ n1v ≤ cntv := by omega

private theorem replaceLoop_le_and_succ (a b c : Int) (h1 : a ≤ b) (h2 : b + 1 ≤ c) :
    a ≤ c ∧ a + 1 ≤ c := by omega

private theorem replaceLoop_nPlus_val (n : Index) (h1 : 1 ≤ n.val)
    (kv e1v : Int) (len : Nat) (hnk : n.val ≤ kv) (hke : kv ≤ e1v)
    (he1 : e1v = (len : Int) + 1) (hsmall : len < 2 ^ 62) :
    (n + int 1).val = n.val + 1 := by
  change wrapInt .i64 (n.val + (int 1).val) = n.val + 1
  rw [int_one_val]
  exact wrapInt_of_inRange .i64 _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)

private theorem replaceLoop_init_arith (len : Nat) (e1v n1v cntv : Int)
    (he1 : e1v = (len : Int) + 1) (h1 : n1v = 1) (hcnt : 1 ≤ cntv) :
    1 ≤ n1v ∧ n1v ≤ e1v ∧ 1 ≤ n1v ∧ n1v ≤ n1v ∧ n1v ≤ cntv := by omega

private theorem replaceLoop_gt_of_min {x y : Nat} (e1v rfv rv : Int)
    (hgt : rfv > e1v) (h : rfv < rv ∨ (rfv = rv ∧ x ≤ y)) : e1v < rv := by omega

private theorem replaceLoop_e1_val (len : Nat) (hsmall : len < 2 ^ 62) :
    (int ((len : Int) + 1)).val = (len : Int) + 1 :=
  int_val_range _ (by omega) (by omega)

private theorem replaceLoop_sentinel_val (len : Nat) (hsmall : len < 2 ^ 62) :
    (replaceSentinel (int ((len : Int) + 1))).first.val = ((len : Int) + 1) + 1 := by
  have he1 : (int ((len : Int) + 1)).val = (len : Int) + 1 :=
    replaceLoop_e1_val len hsmall
  unfold replaceSentinel
  change wrapInt .i64 ((int ((len : Int) + 1)).val + (int 1).val) = ((len : Int) + 1) + 1
  rw [he1, int_one_val]
  exact wrapInt_of_inRange .i64 _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)

/-! ### Strong-induction simulation of `replaceFinish.loop` -/

private theorem replaceFinishLoop_spec {Ev Q R IO O E : Type} (ev : CoreEv Ev Q R)
    (liftS : Error → E) (liftT : JuliaLean.base.tuple.TupleError → E) (liftJ : JlError → E)
    (findnext : Q → Raw → Index → Except E (Option ReplaceSearchResult))
    (argmin : List Index → Index) (cal : CoreCallees IO Q R O E)
    (ops : ReplaceEngineOps Raw Q Q R (IO × List Ev) (O × List Ev) E)
    (hops : ops = coreEngine ev liftS liftT liftJ findnext argmin cal)
    (s : Raw) (e1 : Index) (he1Def : e1 = int ((s.bytes.length : Int) + 1))
    (pairs : List (ReplacePair Q R)) (cnt : Index)
    (hpairsLen : pairs.length < 2 ^ 63) (hpairsNe : pairs ≠ [])
    (hargmin : CoreArgminInstalled argmin) (hfind : ∀ q ∈ pairs, CoreFindsForward findnext s q.pattern)
    (hcnt1 : 1 ≤ cnt.val) :
    ∀ (fuel : Nat) (k n i : Index) (io : IO) (evs : List Ev) (ranges : List ReplaceRange),
      1 ≤ k.val → k.val ≤ e1.val →
      (e1.val + 1 - k.val).toNat ≤ fuel →
      1 ≤ n.val → n.val ≤ k.val → n.val ≤ cnt.val →
      ranges = pairs.map (fun q => rangeOfOcc findnext s e1 k q.pattern) →
      (∀ io' evs' ranges' i',
        replaceFinish.loop ops.finishOps (replaceOnce ops.onceOps) s cnt e1
          (pairs.map (·.pattern)) (pairs.map (·.replacement)) (int 1) (io, evs) ranges n i =
          some (.ok ((io', evs'), ranges', i')) →
        ∃ tail, evs' ++ [ev.rest i'] = evs ++ tail ∧
          CoreScan ev (coreOccOf findnext s) (JuliaLean.base.strings.string.stringNextind s)
            pairs e1 cnt n i k tail) ∧
      (CoreTotal cal →
        ∃ io' evs' ranges' i',
          replaceFinish.loop ops.finishOps (replaceOnce ops.onceOps) s cnt e1
            (pairs.map (·.pattern)) (pairs.map (·.replacement)) (int 1) (io, evs) ranges n i =
            some (.ok ((io', evs'), ranges', i'))) := by
  have hsmall := s.small
  have he1Val : e1.val = (s.bytes.length : Int) + 1 := by
    rw [he1Def]; exact replaceLoop_e1_val s.bytes.length hsmall
  have hsentVal : (replaceSentinel e1).first.val = e1.val + 1 := by
    rw [he1Val, he1Def]; exact replaceLoop_sentinel_val s.bytes.length hsmall
  have hargOps : ops.onceOps.argmin = argmin := by rw [hops]; rfl
  have hfirstOps : ops.onceOps.first = ReplaceRange.first := by rw [hops]; rfl
  have hlastOps : ops.onceOps.last = ReplaceRange.last := by rw [hops]; rfl
  have hselROps : ∀ xs idx, ops.onceOps.selectRange xs idx =
      (JuliaLean.base.tuple.getindexInt xs idx).mapError liftT := by
    intro _ _; rw [hops]; rfl
  have hselPOps : ∀ xs idx, ops.onceOps.selectPattern xs idx =
      (JuliaLean.base.tuple.getindexInt xs idx).mapError liftT := by
    intro _ _; rw [hops]; rfl
  have hselRpOps : ∀ xs idx, ops.onceOps.selectReplacement xs idx =
      (JuliaLean.base.tuple.getindexInt xs idx).mapError liftT := by
    intro _ _; rw [hops]; rfl
  have hnextOps : ∀ s' j', ops.onceOps.nextind s' j' =
      Except.mapError liftS (JuliaLean.base.strings.string.stringNextind s' j') := by
    intro _ _; rw [hops]; rfl
  have hfindOps : ops.onceOps.findnext = findnext := by rw [hops]; rfl
  have hfinFirst : ops.finishOps.first = ReplaceRange.first := by rw [hops]; rfl
  have hunsafeOps : ∀ (io0 : IO) (evs0 : List Ev) (i0 n0 : Index),
      ops.onceOps.unsafeWrite (io0, evs0) s i0 n0 =
        match cal.unsafeWrite io0 s i0 n0 with
        | Except.error err => Except.error err
        | Except.ok v => Except.ok (v, evs0 ++ [ev.keep i0 n0]) := by
    intro io0 evs0 i0 n0
    rw [hops]; dsimp only [coreEngine]
    cases cal.unsafeWrite io0 s i0 n0 <;> rfl
  have hreplOps : ∀ (io0 : IO) (evs0 : List Ev) (rp0 : R) (rr0 : ReplaceRange) (p0 : Q),
      ops.onceOps.replace (io0, evs0) rp0 s rr0 p0 =
        match cal.replace io0 rp0 s rr0 p0 with
        | Except.error err => Except.error err
        | Except.ok v => Except.ok ((v.1, evs0 ++ [ev.apply rp0 rr0 p0]), v.2) := by
    intro io0 evs0 rp0 rr0 p0
    rw [hops]; dsimp only [coreEngine]
    cases cal.replace io0 rp0 s rr0 p0 with
    | error _ => rfl
    | ok v => cases v; rfl
  intro fuel
  induction fuel with
  | zero =>
    intro k _ _ _ _ _ hk1 hke hfuel
    exact False.elim (replaceLoop_zero_absurd e1.val k.val hke hfuel)
  | succ fuel ih =>
    intro k n i io evs ranges hk1 hke hfuel hn1 hnk hnc halign
    have hnotGt : ¬ (n.val > cnt.val) := Int.not_lt.mpr hnc
    have hrNe : ranges.map ReplaceRange.first ≠ [] := by
      rw [halign]; intro h; apply hpairsNe
      cases pairs with | nil => rfl | cons _ _ => simp at h
    have hrLen : (ranges.map ReplaceRange.first).length < 2 ^ 63 := by
      rw [halign]; simpa using hpairsLen
    obtain ⟨x, m, hxlt, hxget, hargEq, hxmin⟩ :=
      argmin_of_installed hargmin (ranges.map ReplaceRange.first) hrNe hrLen
    have hxPairsLt : x < pairs.length := by rw [halign] at hxlt; simpa using hxlt
    let q := pairs[x]'hxPairsLt
    have hqGet : pairs[x]? = some q := List.getElem?_eq_getElem hxPairsLt
    let r := rangeOfOcc findnext s e1 k q.pattern
    have hrGet : ranges[x]? = some r := by
      rw [halign, List.getElem?_map, hqGet]; rfl
    have hmEq : m = r.first := by
      rw [List.getElem?_map, hrGet] at hxget
      exact (Option.some.inj hxget).symm
    subst hmEq
    have hselR : ops.onceOps.selectRange ranges (int ((x + 1 : Nat) : Int)) = .ok r := by
      rw [hselROps, tuple_getindexInt_ok ranges x r hrGet (by rw [halign]; simpa using hpairsLen)]; rfl
    have hselP : ops.onceOps.selectPattern (pairs.map (·.pattern)) (int ((x + 1 : Nat) : Int)) = .ok q.pattern := by
      rw [hselPOps, tuple_getindexInt_ok (pairs.map (·.pattern)) x q.pattern (by rw [List.getElem?_map, hqGet]; rfl)
        (by simpa using hpairsLen)]; rfl
    have hselRp : ops.onceOps.selectReplacement (pairs.map (·.replacement)) (int ((x + 1 : Nat) : Int)) = .ok q.replacement := by
      rw [hselRpOps, tuple_getindexInt_ok (pairs.map (·.replacement)) x q.replacement (by rw [List.getElem?_map, hqGet]; rfl)
        (by simpa using hpairsLen)]; rfl
    by_cases hgtE1 : r.first.val > e1.val
    · have hexh : ∀ q' ∈ pairs, ∀ r', coreOccOf findnext s q'.pattern k = some r' → e1.val < r'.first.val := by
        intro q' hq' r' hr'
        obtain ⟨y, hy, hyEq⟩ := List.mem_iff_getElem.mp hq'
        have hyGet : (ranges.map ReplaceRange.first)[y]? = some r'.first := by
          rw [halign, List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hy]
          simp [rangeOfOcc, hyEq, hr']
        exact replaceLoop_gt_of_min e1.val r.first.val r'.first.val hgtE1 (hxmin y r'.first hyGet)
      have honce : replaceOnce ops.onceOps (io, evs) s (int 1) e1
          (pairs.map (·.pattern)) (pairs.map (·.replacement)) ranges cnt n i =
          .ok ⟨(io, evs), ranges, int ((x + 1 : Nat) : Int), r, int 0, i⟩ := by
        unfold replaceOnce
        simp only [hargOps, hfirstOps, hlastOps, hargEq, hselR, hgtE1, ite_true,
          bind, Except.bind, pure, Except.pure]
      have hgeE1 : r.first.val ≥ e1.val := Int.le_of_lt hgtE1
      have hloopEq : replaceFinish.loop ops.finishOps (replaceOnce ops.onceOps) s cnt e1
          (pairs.map (·.pattern)) (pairs.map (·.replacement)) (int 1) (io, evs) ranges n i =
          some (.ok ((io, evs), ranges, i)) := by
        unfold replaceFinish.loop
        apply whileLoop_eq_inl
        simp only [hnotGt, ite_false, honce, hfinFirst, hgeE1, ite_true,
          bind, Except.bind, pure, Except.pure]
      refine ⟨fun io' evs' ranges' i' h => ?_, fun _ => ⟨io, evs, ranges, i, hloopEq⟩⟩
      rw [hloopEq] at h
      injection h with h; injection h with h
      cases h
      exact ⟨[ev.rest i], rfl, .exhausted hnc hexh⟩
    · have hrLeE1 : r.first.val ≤ e1.val := Int.le_of_not_gt hgtE1
      have hoccQ : coreOccOf findnext s q.pattern k = some r := by
        unfold r rangeOfOcc at hrLeE1 ⊢
        cases ho : coreOccOf findnext s q.pattern k with
        | none =>
          rw [ho, Option.getD_none, hsentVal] at hrLeE1
          exact False.elim (Int.not_le.mpr (Int.lt_add_one_iff.mpr (Int.le_refl e1.val)) hrLeE1)
        | some r0 => rfl
      have hearly : CoreEarliest (coreOccOf findnext s) pairs k x q r := by
        refine ⟨hqGet, hoccQ, fun y q' r' hq' hr' => ?_⟩
        have hyGet : (ranges.map ReplaceRange.first)[y]? = some r'.first := by
          rw [halign, List.getElem?_map, List.getElem?_map, hq']
          simp [rangeOfOcc, hr']
        exact hxmin y r'.first hyGet
      have hrBounds : k.val ≤ r.first.val ∧ r.first.val ≤ (s.bytes.length : Int) + 1 ∧
          (r.first.val ≤ r.last.val → r.last.val ≤ (s.bytes.length : Int)) := by
        obtain ⟨v, hv⟩ := (hfind q (List.getElem_mem hxPairsLt)).total k hk1
        have hoccV : coreOccurrenceOf v = some r := by
          unfold coreOccOf at hoccQ; rw [hv] at hoccQ; exact hoccQ
        exact (hfind q (List.getElem_mem hxPairsLt)).inString k v r hk1 hv hoccV
      let writePhase : Except E ((IO × List Ev) × Index) :=
        if decide (i.val = (int 1).val) || decide (i.val ≤ r.last.val) then do
          let io1 ← ops.onceOps.unsafeWrite (io, evs) s i (r.first - i)
          let replacement ← ops.onceOps.selectReplacement (pairs.map (·.replacement)) (int ((x + 1 : Nat) : Int))
          let pattern ← ops.onceOps.selectPattern (pairs.map (·.pattern)) (int ((x + 1 : Nat) : Int))
          ops.onceOps.replace io1 replacement s r pattern
        else pure ((io, evs), int 0)
      have hwriteSound : ∀ io1 evs1 nb, writePhase = .ok ((io1, evs1), nb) →
          evs1 = evs ++ coreAppliedEvents ev q r i := by
        intro io1 evs1 nb hw
        unfold writePhase at hw
        by_cases hcond : i.val = 1 ∨ i.val ≤ r.last.val
        · have hb : (decide (i.val = (int 1).val) || decide (i.val ≤ r.last.val)) = true := by
            rw [int_one_val]; rcases hcond with h | h <;> simp [h]
          simp only [hb, ite_true, hunsafeOps, bind, Except.bind, pure, Except.pure] at hw
          cases hu : cal.unsafeWrite io s i (r.first - i) with
          | error e => simp only [hu] at hw; cases hw
          | ok ioA =>
            simp only [hu, hselRp, hselP, hreplOps] at hw
            cases hrp : cal.replace ioA q.replacement s r q.pattern with
            | error e => simp only [hrp] at hw; cases hw
            | ok res =>
              simp only [hrp, Except.ok.injEq] at hw
              have hev : evs1 = evs ++ [ev.keep i (r.first - i)] ++ [ev.apply q.replacement r q.pattern] := by
                have := congrArg (fun t => t.1.2) hw; simpa using this.symm
              rw [hev]
              simp only [coreAppliedEvents, hcond, ite_true, List.append_assoc]
              try rfl
        · have hb : (decide (i.val = (int 1).val) || decide (i.val ≤ r.last.val)) = false := by
            rw [int_one_val]
            have h1 : ¬ (i.val = 1) := fun h => hcond (Or.inl h)
            have h2 : ¬ (i.val ≤ r.last.val) := fun h => hcond (Or.inr h)
            simp [h1, h2]
          simp only [hb, Bool.false_eq_true, ite_false, pure, Except.pure, Except.ok.injEq] at hw
          have hev : evs1 = evs := by
            have := congrArg (fun t => t.1.2) hw; simpa using this.symm
          rw [hev]
          simp only [coreAppliedEvents, hcond, ite_false, List.append_nil]
      have hwriteTotal : CoreTotal cal → ∃ io1 nb, writePhase = .ok ((io1, evs ++ coreAppliedEvents ev q r i), nb) := by
        intro htot
        unfold writePhase
        by_cases hcond : i.val = 1 ∨ i.val ≤ r.last.val
        · have hb : (decide (i.val = (int 1).val) || decide (i.val ≤ r.last.val)) = true := by
            rw [int_one_val]; rcases hcond with h | h <;> simp [h]
          obtain ⟨ioA, hu⟩ := htot.2.1 io s i (r.first - i)
          obtain ⟨⟨ioB, nb⟩, hrp⟩ := htot.2.2.1 ioA q.replacement s r q.pattern
          refine ⟨ioB, nb, ?_⟩
          simp only [hb, ite_true, hunsafeOps, hu, hselRp, hselP, hreplOps, hrp,
            bind, Except.bind, pure, Except.pure, coreAppliedEvents, hcond, List.append_assoc]
          try rfl
        · have hb : (decide (i.val = (int 1).val) || decide (i.val ≤ r.last.val)) = false := by
            rw [int_one_val]
            have h1 : ¬ (i.val = 1) := fun h => hcond (Or.inl h)
            have h2 : ¬ (i.val ≤ r.last.val) := fun h => hcond (Or.inr h)
            simp [h1, h2]
          refine ⟨io, int 0, ?_⟩
          simp only [hb, Bool.false_eq_true, ite_false, pure, Except.pure, coreAppliedEvents,
            hcond, List.append_nil]
      have honce_eq : replaceOnce ops.onceOps (io, evs) s (int 1) e1
          (pairs.map (·.pattern)) (pairs.map (·.replacement)) ranges cnt n i =
          (do
            let (io1, nb) ← writePhase
            let (i1, k1) ← if r.last.val < r.first.val then do
              if r.first.val = e1.val then return ⟨io1, ranges, int ((x + 1 : Nat) : Int), r, nb, r.first⟩
              let nextK ← ops.onceOps.nextind s r.first
              pure (r.first, nextK)
            else do
              let next ← ops.onceOps.nextind s r.last
              pure (next, next)
            if n.val = cnt.val then return ⟨io1, ranges, int ((x + 1 : Nat) : Int), r, nb, i1⟩
            let ranges' ← replaceRefresh ops.onceOps.findnext s e1 k1 (pairs.map (·.pattern)) ranges
            return ⟨io1, ranges', int ((x + 1 : Nat) : Int), r, nb, i1⟩) := by
        unfold replaceOnce
        simp only [hargOps, hfirstOps, hargEq, hselR, except_bind_ok, hlastOps, hgtE1, ite_false]
        dsimp only [writePhase]
        split <;> simp only [except_bind_assoc, except_bind_ok]
      have honceWriteErr : ∀ e, writePhase = .error e →
          replaceOnce ops.onceOps (io, evs) s (int 1) e1
            (pairs.map (·.pattern)) (pairs.map (·.replacement)) ranges cnt n i = .error e := by
        intro e hw
        rw [honce_eq, hw, except_bind_err]
      by_cases hempty : r.last.val < r.first.val
      · by_cases hatEnd : r.first.val = e1.val
        · have hrEqE1 : r.first = e1 := Subtype.ext hatEnd
          have hgeE1 : r.first.val ≥ e1.val := Int.le_of_eq hatEnd.symm
          have honceOf : ∀ io1 evs1 nb, writePhase = .ok ((io1, evs1), nb) →
              replaceOnce ops.onceOps (io, evs) s (int 1) e1
                (pairs.map (·.pattern)) (pairs.map (·.replacement)) ranges cnt n i =
              .ok ⟨(io1, evs1), ranges, int ((x + 1 : Nat) : Int), r, nb, r.first⟩ := by
            intro io1 evs1 nb hw
            rw [honce_eq, hw]
            simp only [hempty, ite_true, bind, Except.bind, pure, Except.pure]
            simp only [hatEnd, ite_true]
          constructor
          · intro io' evs' ranges' i' hloop
            cases hw : writePhase with
            | error e =>
              have hstep : replaceFinish.loop ops.finishOps (replaceOnce ops.onceOps) s cnt e1
                  (pairs.map (·.pattern)) (pairs.map (·.replacement)) (int 1) (io, evs) ranges n i =
                  some (.error e) := by
                unfold replaceFinish.loop
                apply whileLoop_eq_err
                simp only [hnotGt, ite_false, honceWriteErr e hw, bind, Except.bind]
              rw [hstep] at hloop; cases hloop
            | ok res =>
              rcases res with ⟨⟨io1, evs1⟩, nb⟩
              have hevsEq := hwriteSound io1 evs1 nb hw
              have hstep : replaceFinish.loop ops.finishOps (replaceOnce ops.onceOps) s cnt e1
                  (pairs.map (·.pattern)) (pairs.map (·.replacement)) (int 1) (io, evs) ranges n i =
                  some (.ok ((io1, evs1), ranges, r.first)) := by
                unfold replaceFinish.loop
                apply whileLoop_eq_inl
                simp only [hnotGt, ite_false, honceOf io1 evs1 nb hw, hfinFirst, hgeE1, ite_true,
                  bind, Except.bind, pure, Except.pure]
              rw [hstep] at hloop
              injection hloop with hloop; injection hloop with hloop
              cases hloop
              refine ⟨coreAppliedEvents ev q r i ++ [ev.rest r.first], ?_,
                .emptyAtEnd hnc hearly hempty hrEqE1⟩
              rw [hevsEq, List.append_assoc]
          · intro htot
            obtain ⟨io1, nb, hw⟩ := hwriteTotal htot
            refine ⟨io1, evs ++ coreAppliedEvents ev q r i, ranges, r.first, ?_⟩
            unfold replaceFinish.loop
            apply whileLoop_eq_inl
            simp only [hnotGt, ite_false, honceOf io1 _ nb hw, hfinFirst, hgeE1, ite_true,
              bind, Except.bind, pure, Except.pure]
        · have hrLtE1 : r.first.val < e1.val := int_lt_of_le_of_ne hrLeE1 hatEnd
          have hr1 : 1 ≤ r.first.val := Int.le_trans hk1 hrBounds.1
          have hrLeLen : r.first.val ≤ (s.bytes.length : Int) := by
            have htmp := hrLtE1; rw [he1Val] at htmp; exact Int.lt_add_one_iff.mp htmp
          obtain ⟨k', hk'Eq, hk'Ge, hk'Le⟩ := stringNextind_any s r.first hr1 hrLeLen
          have hk'LeE1 : k'.val ≤ e1.val := by rw [he1Val]; exact hk'Le
          have hnotGe : ¬ (r.first.val ≥ e1.val) := Int.not_le.mpr hrLtE1
          have hnPlus : (n + int 1).val = n.val + 1 :=
            replaceLoop_nPlus_val n hn1 k.val e1.val s.bytes.length hnk hke he1Val hsmall
          by_cases hlastStep : n.val = cnt.val
          · have hnEqCnt : n = cnt := Subtype.ext hlastStep
            have hnGtCnt : (n + int 1).val > cnt.val := by
              rw [hnPlus, hlastStep]; exact Int.lt_add_one_iff.mpr (Int.le_refl _)
            have honceOf : ∀ io1 evs1 nb, writePhase = .ok ((io1, evs1), nb) →
                replaceOnce ops.onceOps (io, evs) s (int 1) e1
                  (pairs.map (·.pattern)) (pairs.map (·.replacement)) ranges cnt n i =
                .ok ⟨(io1, evs1), ranges, int ((x + 1 : Nat) : Int), r, nb, r.first⟩ := by
              intro io1 evs1 nb hw
              rw [honce_eq, hw]
              simp only [hempty, hatEnd, hnextOps, hk'Eq, Except.mapError, hlastStep,
                ite_true, ite_false, bind, Except.bind, pure, Except.pure]
            have hrunOf : ∀ io1 evs1 nb, writePhase = .ok ((io1, evs1), nb) →
                replaceFinish.loop ops.finishOps (replaceOnce ops.onceOps) s cnt e1
                  (pairs.map (·.pattern)) (pairs.map (·.replacement)) (int 1) (io, evs) ranges n i =
                some (.ok ((io1, evs1), ranges, r.first)) := by
              intro io1 evs1 nb hw
              unfold replaceFinish.loop
              rw [whileLoop_eq_inr (st' := ((io1, evs1), ranges, n + int 1, r.first))]
              · apply whileLoop_eq_inl
                simp only [hnGtCnt, ite_true, pure, Except.pure]
              · simp only [hnotGt, ite_false, honceOf io1 evs1 nb hw, hfinFirst, hnotGe,
                  bind, Except.bind, pure, Except.pure]
            constructor
            · intro io' evs' ranges' i' hloop
              cases hw : writePhase with
              | error e =>
                have herr : replaceFinish.loop ops.finishOps (replaceOnce ops.onceOps) s cnt e1
                    (pairs.map (·.pattern)) (pairs.map (·.replacement)) (int 1) (io, evs) ranges n i =
                    some (.error e) := by
                  unfold replaceFinish.loop
                  apply whileLoop_eq_err
                  simp only [hnotGt, ite_false, honceWriteErr e hw, bind, Except.bind]
                rw [herr] at hloop; cases hloop
              | ok res =>
                rcases res with ⟨⟨io1, evs1⟩, nb⟩
                have hevsEq := hwriteSound io1 evs1 nb hw
                rw [hrunOf io1 evs1 nb hw] at hloop
                injection hloop with hloop; injection hloop with hloop
                cases hloop
                refine ⟨coreAppliedEvents ev q r i ++ [ev.rest r.first], ?_,
                  .emptyLast hnEqCnt hearly hempty hrLtE1 hk'Eq⟩
                rw [hevsEq, List.append_assoc]
            · intro htot
              obtain ⟨io1, nb, hw⟩ := hwriteTotal htot
              exact ⟨io1, evs ++ coreAppliedEvents ev q r i, ranges, r.first, hrunOf io1 _ nb hw⟩
          · have hnLtCnt : n.val < cnt.val := int_lt_of_le_of_ne hnc hlastStep
            obtain ⟨hkk', hkSucc⟩ := replaceLoop_le_and_succ k.val r.first.val k'.val hrBounds.1 hk'Ge
            obtain ⟨hk'1, hk'e, hfuel', hn1', hnk', hnc'⟩ :=
              replaceLoop_step_arith e1.val k.val n.val cnt.val k'.val (n + int 1).val fuel
                hk1 hke hfuel hn1 hnk hnLtCnt hkSucc hk'LeE1 hnPlus
            let ranges' := pairs.map (fun q => rangeOfOcc findnext s e1 k' q.pattern)
            have hrefresh : replaceRefresh findnext s e1 k' (pairs.map (·.pattern)) ranges = .ok ranges' := by
              rw [halign]
              exact replaceRefresh_aligned findnext s e1 k k' hk1 hkk' pairs hfind
            have honceOf : ∀ io1 evs1 nb, writePhase = .ok ((io1, evs1), nb) →
                replaceOnce ops.onceOps (io, evs) s (int 1) e1
                  (pairs.map (·.pattern)) (pairs.map (·.replacement)) ranges cnt n i =
                .ok ⟨(io1, evs1), ranges', int ((x + 1 : Nat) : Int), r, nb, r.first⟩ := by
              intro io1 evs1 nb hw
              rw [honce_eq, hw]
              simp only [hempty, hatEnd, hnextOps, hk'Eq, Except.mapError, hlastStep, hfindOps, hrefresh,
                ite_true, ite_false, bind, Except.bind, pure, Except.pure]
            have hstepOf : ∀ io1 evs1 nb, writePhase = .ok ((io1, evs1), nb) →
                replaceFinish.loop ops.finishOps (replaceOnce ops.onceOps) s cnt e1
                  (pairs.map (·.pattern)) (pairs.map (·.replacement)) (int 1) (io, evs) ranges n i =
                replaceFinish.loop ops.finishOps (replaceOnce ops.onceOps) s cnt e1
                  (pairs.map (·.pattern)) (pairs.map (·.replacement)) (int 1) (io1, evs1) ranges' (n + int 1) r.first := by
              intro io1 evs1 nb hw
              unfold replaceFinish.loop
              apply whileLoop_eq_inr
              simp only [hnotGt, ite_false, honceOf io1 evs1 nb hw, hfinFirst, hnotGe,
                bind, Except.bind, pure, Except.pure]
            constructor
            · intro io' evs' ranges'' i' hloop
              cases hw : writePhase with
              | error e =>
                have herr : replaceFinish.loop ops.finishOps (replaceOnce ops.onceOps) s cnt e1
                    (pairs.map (·.pattern)) (pairs.map (·.replacement)) (int 1) (io, evs) ranges n i =
                    some (.error e) := by
                  unfold replaceFinish.loop
                  apply whileLoop_eq_err
                  simp only [hnotGt, ite_false, honceWriteErr e hw, bind, Except.bind]
                rw [herr] at hloop; cases hloop
              | ok res =>
                rcases res with ⟨⟨io1, evs1⟩, nb⟩
                have hevsEq := hwriteSound io1 evs1 nb hw
                rw [hstepOf io1 evs1 nb hw] at hloop
                obtain ⟨more, hmoreEv, hmoreScan⟩ :=
                  (ih k' (n + int 1) r.first io1 evs1 ranges' hk'1 hk'e hfuel' hn1' hnk' hnc' rfl).1
                    io' evs' ranges'' i' hloop
                refine ⟨coreAppliedEvents ev q r i ++ more, ?_,
                  .emptyMore hnLtCnt hearly hempty hrLtE1 hk'Eq hmoreScan⟩
                rw [hmoreEv, hevsEq, List.append_assoc]
            · intro htot
              obtain ⟨io1, nb, hw⟩ := hwriteTotal htot
              rw [hstepOf io1 _ nb hw]
              exact (ih k' (n + int 1) r.first io1 (evs ++ coreAppliedEvents ev q r i) ranges'
                hk'1 hk'e hfuel' hn1' hnk' hnc' rfl).2 htot
      · have hrNonempty : r.first.val ≤ r.last.val := Int.le_of_not_gt hempty
        have hrLastLe : r.last.val ≤ (s.bytes.length : Int) := hrBounds.2.2 hrNonempty
        have hrLtE1 : r.first.val < e1.val := by
          rw [he1Val]; exact Int.lt_add_one_iff.mpr (Int.le_trans hrNonempty hrLastLe)
        have hnotGe : ¬ (r.first.val ≥ e1.val) := Int.not_le.mpr hrLtE1
        have hrLast1 : 1 ≤ r.last.val := Int.le_trans (Int.le_trans hk1 hrBounds.1) hrNonempty
        obtain ⟨i', hi'Eq, hi'Ge, hi'Le⟩ := stringNextind_any s r.last hrLast1 hrLastLe
        have hi'LeE1 : i'.val ≤ e1.val := by rw [he1Val]; exact hi'Le
        have hnPlus : (n + int 1).val = n.val + 1 :=
          replaceLoop_nPlus_val n hn1 k.val e1.val s.bytes.length hnk hke he1Val hsmall
        by_cases hlastStep : n.val = cnt.val
        · have hnEqCnt : n = cnt := Subtype.ext hlastStep
          have hnGtCnt : (n + int 1).val > cnt.val := by
            rw [hnPlus, hlastStep]; exact Int.lt_add_one_iff.mpr (Int.le_refl _)
          have honceOf : ∀ io1 evs1 nb, writePhase = .ok ((io1, evs1), nb) →
              replaceOnce ops.onceOps (io, evs) s (int 1) e1
                (pairs.map (·.pattern)) (pairs.map (·.replacement)) ranges cnt n i =
              .ok ⟨(io1, evs1), ranges, int ((x + 1 : Nat) : Int), r, nb, i'⟩ := by
            intro io1 evs1 nb hw
            rw [honce_eq, hw]
            simp only [hempty, hnextOps, hi'Eq, Except.mapError, hlastStep,
              ite_true, ite_false, bind, Except.bind, pure, Except.pure]
          have hrunOf : ∀ io1 evs1 nb, writePhase = .ok ((io1, evs1), nb) →
              replaceFinish.loop ops.finishOps (replaceOnce ops.onceOps) s cnt e1
                (pairs.map (·.pattern)) (pairs.map (·.replacement)) (int 1) (io, evs) ranges n i =
              some (.ok ((io1, evs1), ranges, i')) := by
            intro io1 evs1 nb hw
            unfold replaceFinish.loop
            rw [whileLoop_eq_inr (st' := ((io1, evs1), ranges, n + int 1, i'))]
            · apply whileLoop_eq_inl
              simp only [hnGtCnt, ite_true, pure, Except.pure]
            · simp only [hnotGt, ite_false, honceOf io1 evs1 nb hw, hfinFirst, hnotGe,
                bind, Except.bind, pure, Except.pure]
          constructor
          · intro io' evs' ranges' i'' hloop
            cases hw : writePhase with
            | error e =>
              have herr : replaceFinish.loop ops.finishOps (replaceOnce ops.onceOps) s cnt e1
                  (pairs.map (·.pattern)) (pairs.map (·.replacement)) (int 1) (io, evs) ranges n i =
                  some (.error e) := by
                unfold replaceFinish.loop
                apply whileLoop_eq_err
                simp only [hnotGt, ite_false, honceWriteErr e hw, bind, Except.bind]
              rw [herr] at hloop; cases hloop
            | ok res =>
              rcases res with ⟨⟨io1, evs1⟩, nb⟩
              have hevsEq := hwriteSound io1 evs1 nb hw
              rw [hrunOf io1 evs1 nb hw] at hloop
              injection hloop with hloop; injection hloop with hloop
              cases hloop
              refine ⟨coreAppliedEvents ev q r i ++ [ev.rest i'], ?_,
                .matchLast hnEqCnt hearly hrNonempty hrLtE1 hi'Eq⟩
              rw [hevsEq, List.append_assoc]
          · intro htot
            obtain ⟨io1, nb, hw⟩ := hwriteTotal htot
            exact ⟨io1, evs ++ coreAppliedEvents ev q r i, ranges, i', hrunOf io1 _ nb hw⟩
        · have hnLtCnt : n.val < cnt.val := int_lt_of_le_of_ne hnc hlastStep
          obtain ⟨hki', hkSucc⟩ := replaceLoop_le_and_succ k.val r.last.val i'.val
            (Int.le_trans hrBounds.1 hrNonempty) hi'Ge
          obtain ⟨hi'1, hi'e, hfuel', hn1', hni', hnc'⟩ :=
            replaceLoop_step_arith e1.val k.val n.val cnt.val i'.val (n + int 1).val fuel
              hk1 hke hfuel hn1 hnk hnLtCnt hkSucc hi'LeE1 hnPlus
          let ranges' := pairs.map (fun q => rangeOfOcc findnext s e1 i' q.pattern)
          have hrefresh : replaceRefresh findnext s e1 i' (pairs.map (·.pattern)) ranges = .ok ranges' := by
            rw [halign]
            exact replaceRefresh_aligned findnext s e1 k i' hk1 hki' pairs hfind
          have honceOf : ∀ io1 evs1 nb, writePhase = .ok ((io1, evs1), nb) →
              replaceOnce ops.onceOps (io, evs) s (int 1) e1
                (pairs.map (·.pattern)) (pairs.map (·.replacement)) ranges cnt n i =
              .ok ⟨(io1, evs1), ranges', int ((x + 1 : Nat) : Int), r, nb, i'⟩ := by
            intro io1 evs1 nb hw
            rw [honce_eq, hw]
            simp only [hempty, hnextOps, hi'Eq, Except.mapError, hlastStep, hfindOps, hrefresh,
              ite_true, ite_false, bind, Except.bind, pure, Except.pure]
          have hstepOf : ∀ io1 evs1 nb, writePhase = .ok ((io1, evs1), nb) →
              replaceFinish.loop ops.finishOps (replaceOnce ops.onceOps) s cnt e1
                (pairs.map (·.pattern)) (pairs.map (·.replacement)) (int 1) (io, evs) ranges n i =
              replaceFinish.loop ops.finishOps (replaceOnce ops.onceOps) s cnt e1
                (pairs.map (·.pattern)) (pairs.map (·.replacement)) (int 1) (io1, evs1) ranges' (n + int 1) i' := by
            intro io1 evs1 nb hw
            unfold replaceFinish.loop
            apply whileLoop_eq_inr
            simp only [hnotGt, ite_false, honceOf io1 evs1 nb hw, hfinFirst, hnotGe,
              bind, Except.bind, pure, Except.pure]
          constructor
          · intro io' evs' ranges'' i'' hloop
            cases hw : writePhase with
            | error e =>
              have herr : replaceFinish.loop ops.finishOps (replaceOnce ops.onceOps) s cnt e1
                  (pairs.map (·.pattern)) (pairs.map (·.replacement)) (int 1) (io, evs) ranges n i =
                  some (.error e) := by
                unfold replaceFinish.loop
                apply whileLoop_eq_err
                simp only [hnotGt, ite_false, honceWriteErr e hw, bind, Except.bind]
              rw [herr] at hloop; cases hloop
            | ok res =>
              rcases res with ⟨⟨io1, evs1⟩, nb⟩
              have hevsEq := hwriteSound io1 evs1 nb hw
              rw [hstepOf io1 evs1 nb hw] at hloop
              obtain ⟨more, hmoreEv, hmoreScan⟩ :=
                (ih i' (n + int 1) i' io1 evs1 ranges' hi'1 hi'e hfuel' hn1' hni' hnc' rfl).1
                  io' evs' ranges'' i'' hloop
              refine ⟨coreAppliedEvents ev q r i ++ more, ?_,
                .matchMore hnLtCnt hearly hrNonempty hrLtE1 hi'Eq hmoreScan⟩
              rw [hmoreEv, hevsEq, List.append_assoc]
          · intro htot
            obtain ⟨io1, nb, hw⟩ := hwriteTotal htot
            rw [hstepOf io1 _ nb hw]
            exact (ih i' (n + int 1) i' io1 (evs ++ coreAppliedEvents ev q r i) ranges'
              hi'1 hi'e hfuel' hn1' hni' hnc' rfl).2 htot

/-! ### Top-level `replaceIO` and `replaceString` contract -/

private theorem except_mapError_ok {ε ε' α : Type} (f : ε → ε') (a : α) :
    Except.mapError f (Except.ok a) = Except.ok a := rfl

private theorem replaceString_newOut_ok {Ev Q R IO O E : Type}
    (liftJ : JlError → E) (ops : ReplaceEngineOps Raw Q Q R (IO × List Ev) (O × List Ev) E)
    (cal : CoreCallees IO Q R O E) (s : Raw)
    (hsizeofS : ops.sizeof s = .ok (JuliaLean.base.strings.string.stringNcodeunits s))
    (hliftJS : ops.liftJ = liftJ)
    (hnewBufS : ∀ h, ops.newBuffer h =
      match cal.newBuffer h with
      | Except.error err => Except.error err
      | Except.ok v => Except.ok (v, [])) :
    ∃ hint : Index,
      (do
        let size ← ops.sizeof s
        let x : JuliaLean.base.float.FV .f64 :=
          JuliaLean.base.float.mul_float (JuliaLean.Promotion.Fl.ofBits 0x3FF3333333333333)
            (JuliaLean.base.float.floatOfInt .f64 size)
        let hint ← (JuliaLean.base.float.intOfFloat .i64
          (JuliaLean.base.float.round_Down_llvm x)).mapError ops.liftJ
        ops.newBuffer hint) =
      match cal.newBuffer hint with
      | Except.error err => Except.error err
      | Except.ok v => Except.ok (v, []) := by
  obtain ⟨hint, hhint⟩ := sizehint_ok s
  refine ⟨hint, ?_⟩
  rw [hsizeofS, except_bind_ok]
  dsimp only
  rw [hliftJS, hhint, except_mapError_ok, except_bind_ok, hnewBufS]

private theorem notfound_equiv {Q R E : Type}
    (findnext : Q → Raw → Index → Except E (Option ReplaceSearchResult))
    (s : Raw) (pairs : List (ReplacePair Q R))
    (e1 : Index) (he1Def : e1 = int ((s.bytes.length : Int) + 1))
    (initRanges : List ReplaceRange)
    (hinitRangesDef : initRanges = pairs.map (fun q => rangeOfOcc findnext s e1 (int 1) q.pattern))
    (notfound : Bool)
    (hnotfoundDef : notfound = initRanges.all (fun r => decide (r.first.val > e1.val))) :
    (notfound = true ↔
      ∀ q ∈ pairs, ∀ r, coreOccOf findnext s q.pattern (int 1) = some r → e1.val < r.first.val) ∧
    (notfound = false →
      pairs ≠ [] ∧ ∃ q ∈ pairs, ∃ r, coreOccOf findnext s q.pattern (int 1) = some r ∧ r.first.val ≤ e1.val) := by
  have he1Val : e1.val = (s.bytes.length : Int) + 1 := by
    rw [he1Def]; exact replaceLoop_e1_val s.bytes.length s.small
  have hsentVal : (replaceSentinel e1).first.val = e1.val + 1 := by
    rw [he1Val, he1Def]; exact replaceLoop_sentinel_val s.bytes.length s.small
  have hnfEquiv : notfound = true ↔
      ∀ q ∈ pairs, ∀ r, coreOccOf findnext s q.pattern (int 1) = some r → e1.val < r.first.val := by
    rw [hnotfoundDef, hinitRangesDef]
    simp only [List.all_eq_true, List.mem_map, decide_eq_true_eq]
    constructor
    · intro h q hq r hr
      have h' := h _ ⟨q, hq, rfl⟩
      unfold rangeOfOcc at h'
      rw [hr, Option.getD_some] at h'
      exact h'
    · intro h r' hr'
      obtain ⟨q, hq, rfl⟩ := hr'
      unfold rangeOfOcc
      cases ho : coreOccOf findnext s q.pattern (int 1) with
      | none => rw [Option.getD_none, hsentVal]; exact Int.lt_add_one_iff.mpr (Int.le_refl e1.val)
      | some r0 => rw [Option.getD_some]; exact h q hq r0 ho
  refine ⟨hnfEquiv, fun hnfF => ?_⟩
  have hnotAll : ¬ (∀ q ∈ pairs, ∀ r, coreOccOf findnext s q.pattern (int 1) = some r → e1.val < r.first.val) := by
    intro hall; rw [hnfEquiv.mpr hall] at hnfF; cases hnfF
  have hne : pairs ≠ [] := by
    intro hnil; subst hnil; apply hnotAll; intro q hq; cases hq
  refine ⟨hne, Classical.byContradiction fun hno => hnotAll fun q hq r hr =>
    Classical.byContradiction fun hle => hno ⟨q, hq, r, hr, Int.le_of_not_gt hle⟩⟩

private theorem coreReplaceIO_pos {A Ev Q R IO E : Type} {t : IntTy}
    (ev : CoreEv Ev Q R)
    (liftS : Error → E) (liftT : JuliaLean.base.tuple.TupleError → E) (liftJ : JlError → E)
    (findnext : Q → Raw → Index → Except E (Option ReplaceSearchResult))
    (argmin : List Index → Index) (calIO : CoreCallees IO Q R IO E)
    (toStr : A → Except E Raw) (a : A) (s : Raw) (pairs : List (ReplacePair Q R)) (count : JInt t)
    (hpairsLen : pairs.length < 2 ^ 63) (hargmin : CoreArgminInstalled argmin)
    (hfind : ∀ q ∈ pairs, CoreFindsForward findnext s q.pattern) (htoStr : toStr a = .ok s)
    (hc1 : 1 ≤ count.val) (hcMax : count.val < 2 ^ 63)
    (opsIO : ReplaceEngineOps Raw Q Q R (IO × List Ev) (IO × List Ev) E)
    (hopsIO : opsIO = coreEngine ev liftS liftT liftJ findnext argmin calIO)
    (e1 : Index) (he1Def : e1 = int ((s.bytes.length : Int) + 1))
    (initRanges : List ReplaceRange)
    (hinitRangesDef : initRanges = pairs.map (fun q => rangeOfOcc findnext s e1 (int 1) q.pattern))
    (notfound : Bool)
    (hnotfoundDef : notfound = initRanges.all (fun r => decide (r.first.val > e1.val))) :
    (∀ (io : IO) out, replaceIO toStr (coreToIndex liftJ) opsIO (io, []) a pairs count =
        some (.ok out) →
      CoreReplaceScanEvents ev (coreOccOf findnext s) s pairs (int count.val) [ev.whole] out.2) ∧
    (CoreTotal calIO → ∀ io : IO, ∃ out,
      replaceIO toStr (coreToIndex liftJ) opsIO (io, []) a pairs count = some (.ok out)) := by
  have hcLo : -(2 ^ 63) ≤ count.val := Int.le_trans neg_2pow63_le_one hc1
  have htoIdx := toIndex_fits liftJ count hcLo hcMax
  have hcntVal : (int count.val).val = count.val := int_val_range count.val hcLo hcMax
  have hcntPos : 1 ≤ (int count.val).val := by rw [hcntVal]; exact hc1
  have hcntNonneg : 0 ≤ (int count.val).val := Int.le_trans zero_le_one_int hcntPos
  have hcntNe0 : ¬ ((int count.val).val = 0) := by
    intro h0; rw [h0] at hcntPos; exact not_one_le_zero_int hcntPos
  have he1Val : e1.val = (s.bytes.length : Int) + 1 := by
    rw [he1Def]; exact replaceLoop_e1_val s.bytes.length s.small
  have hinit : replaceInit (coreInitOps liftS liftJ patReplacer findnext) s pairs (int count.val) =
      .ok (e1, pairs.map (·.pattern), pairs.map (·.replacement), initRanges, notfound) := by
    rw [hnotfoundDef, hinitRangesDef, he1Def]
    exact replaceInit_string liftS liftJ findnext s pairs (int count.val) hcntNonneg hfind
  have hfree := freePatReplacer_mapM (E := E) (pairs.map (·.pattern))
  obtain ⟨h1k, h1e, h1n, h1nk, h1nc⟩ :=
    replaceLoop_init_arith s.bytes.length e1.val (int 1).val (int count.val).val
      he1Val int_one_val hcntPos
  obtain ⟨hnfEquiv, hfoundEx⟩ :=
    notfound_equiv findnext s pairs e1 he1Def initRanges hinitRangesDef notfound hnotfoundDef
  have hinitOpsIO : opsIO.initOps = coreInitOps liftS liftJ patReplacer findnext := by rw [hopsIO]; rfl
  have hfirstIdxIO : opsIO.finishOps.firstindex s = .ok (int 1) := by rw [hopsIO]; rfl
  have hwriteStrIO : ∀ io, opsIO.writeString (io, []) s =
      match calIO.writeString io s with
      | Except.error err => Except.error err
      | Except.ok v => Except.ok (v, [ev.whole]) := by
    intro io; rw [hopsIO]; dsimp only [coreEngine]; cases calIO.writeString io s <;> rfl
  have hwriteRestIO : ∀ io' evs' i', opsIO.finishOps.writeRest (io', evs') s i' =
      match calIO.writeRest io' s i' with
      | Except.error err => Except.error err
      | Except.ok v => Except.ok (v, evs' ++ [ev.rest i']) := by
    intro io' evs' i'; rw [hopsIO]; dsimp only [coreEngine]; cases calIO.writeRest io' s i' <;> rfl
  constructor
  · intro io out hout
    simp only [replaceIO, replaceIOEngine, partialBind, htoStr, htoIdx, hcntNe0, ite_false,
      hinitOpsIO, hinit] at hout
    by_cases hnf : notfound = true
    · simp only [hnf, ite_true, hfree, hwriteStrIO] at hout
      cases hw : calIO.writeString io s with
      | error e => simp only [hw] at hout; cases hout
      | ok io' =>
        simp only [hw, Option.some.injEq, Except.ok.injEq] at hout
        subst hout
        refine Or.inl ⟨?_, rfl⟩
        rw [← he1Def]; exact hnfEquiv.mp hnf
    · have hnfF : notfound = false := Bool.eq_false_iff.mpr hnf
      obtain ⟨hpairsNe, hex⟩ := hfoundEx hnfF
      simp only [hnfF, Bool.false_eq_true, ite_false, replaceFinish, hfirstIdxIO, partialBind] at hout
      cases hlp : replaceFinish.loop opsIO.finishOps (replaceOnce opsIO.onceOps)
          s (int count.val) e1 (pairs.map (·.pattern)) (pairs.map (·.replacement)) (int 1)
          (io, []) initRanges (int 1) (int 1) with
      | none => simp only [hlp] at hout; cases hout
      | some rlp =>
        cases rlp with
        | error e => simp only [hlp] at hout; cases hout
        | ok st =>
          rcases st with ⟨⟨io', evs'⟩, ranges', i'⟩
          simp only [hlp, hfree, hwriteRestIO] at hout
          cases hwr : calIO.writeRest io' s i' with
          | error e => simp only [hwr] at hout; cases hout
          | ok ioFin =>
            simp only [hwr, Option.some.injEq, Except.ok.injEq] at hout
            subst hout
            obtain ⟨tail, htailEq, hscan⟩ :=
              (replaceFinishLoop_spec ev liftS liftT liftJ findnext argmin calIO opsIO hopsIO
                s e1 he1Def pairs (int count.val) hpairsLen hpairsNe hargmin hfind hcntPos
                ((e1.val + 1 - (int 1).val).toNat) (int 1) (int 1) (int 1) io [] initRanges
                h1k h1e (Nat.le_refl _) h1n h1nk h1nc hinitRangesDef).1
                io' evs' ranges' i' hlp
            refine Or.inr ⟨?_, ?_⟩
            · rw [← he1Def]; exact hex
            · rw [← he1Def]; simpa [htailEq] using hscan
  · intro htot io
    simp only [replaceIO, replaceIOEngine, partialBind, htoStr, htoIdx, hcntNe0, ite_false,
      hinitOpsIO, hinit]
    by_cases hnf : notfound = true
    · obtain ⟨io', hw⟩ := htot.1 io s
      refine ⟨(io', [ev.whole]), ?_⟩
      simp only [hnf, ite_true, hfree, hwriteStrIO, hw]
    · have hnfF : notfound = false := Bool.eq_false_iff.mpr hnf
      obtain ⟨hpairsNe, _⟩ := hfoundEx hnfF
      obtain ⟨io', evs', ranges', i', hlp⟩ :=
        (replaceFinishLoop_spec ev liftS liftT liftJ findnext argmin calIO opsIO hopsIO
          s e1 he1Def pairs (int count.val) hpairsLen hpairsNe hargmin hfind hcntPos
          ((e1.val + 1 - (int 1).val).toNat) (int 1) (int 1) (int 1) io [] initRanges
          h1k h1e (Nat.le_refl _) h1n h1nk h1nc hinitRangesDef).2 htot
      obtain ⟨ioFin, hwr⟩ := htot.2.2.2.1 io' s i'
      refine ⟨(ioFin, evs' ++ [ev.rest i']), ?_⟩
      simp only [hnfF, Bool.false_eq_true, ite_false, replaceFinish, hfirstIdxIO, partialBind,
        hlp, hfree, hwriteRestIO, hwr]

private theorem coreReplaceString_pos {A Ev Q R IO O E : Type} {t : IntTy}
    (ev : CoreEv Ev Q R)
    (liftS : Error → E) (liftT : JuliaLean.base.tuple.TupleError → E) (liftJ : JlError → E)
    (findnext : Q → Raw → Index → Except E (Option ReplaceSearchResult))
    (argmin : List Index → Index) (cal : CoreCallees IO Q R O E)
    (toStr : A → Except E Raw) (a : A) (s : Raw) (pairs : List (ReplacePair Q R)) (count : JInt t)
    (hpairsLen : pairs.length < 2 ^ 63) (hargmin : CoreArgminInstalled argmin)
    (hfind : ∀ q ∈ pairs, CoreFindsForward findnext s q.pattern) (htoStr : toStr a = .ok s)
    (hc1 : 1 ≤ count.val) (hcMax : count.val < 2 ^ 63)
    (ops : ReplaceEngineOps Raw Q Q R (IO × List Ev) (O × List Ev) E)
    (hops : ops = coreEngine ev liftS liftT liftJ findnext argmin cal)
    (e1 : Index) (he1Def : e1 = int ((s.bytes.length : Int) + 1))
    (initRanges : List ReplaceRange)
    (hinitRangesDef : initRanges = pairs.map (fun q => rangeOfOcc findnext s e1 (int 1) q.pattern))
    (notfound : Bool)
    (hnotfoundDef : notfound = initRanges.all (fun r => decide (r.first.val > e1.val))) :
    (∀ out, replaceString toStr (coreToIndex liftJ) ops a pairs count = some (.ok out) →
      CoreReplaceScanEvents ev (coreOccOf findnext s) s pairs (int count.val) [] out.2) ∧
    (CoreTotal cal → ∃ out, replaceString toStr (coreToIndex liftJ) ops a pairs count =
      some (.ok out)) := by
  have hcLo : -(2 ^ 63) ≤ count.val := Int.le_trans neg_2pow63_le_one hc1
  have htoIdx := toIndex_fits liftJ count hcLo hcMax
  have hcntVal : (int count.val).val = count.val := int_val_range count.val hcLo hcMax
  have hcntPos : 1 ≤ (int count.val).val := by rw [hcntVal]; exact hc1
  have hcntNonneg : 0 ≤ (int count.val).val := Int.le_trans zero_le_one_int hcntPos
  have hcntNe0 : ¬ ((int count.val).val = 0) := by
    intro h0; rw [h0] at hcntPos; exact not_one_le_zero_int hcntPos
  have he1Val : e1.val = (s.bytes.length : Int) + 1 := by
    rw [he1Def]; exact replaceLoop_e1_val s.bytes.length s.small
  have hinit : replaceInit (coreInitOps liftS liftJ patReplacer findnext) s pairs (int count.val) =
      .ok (e1, pairs.map (·.pattern), pairs.map (·.replacement), initRanges, notfound) := by
    rw [hnotfoundDef, hinitRangesDef, he1Def]
    exact replaceInit_string liftS liftJ findnext s pairs (int count.val) hcntNonneg hfind
  have hfree := freePatReplacer_mapM (E := E) (pairs.map (·.pattern))
  obtain ⟨h1k, h1e, h1n, h1nk, h1nc⟩ :=
    replaceLoop_init_arith s.bytes.length e1.val (int 1).val (int count.val).val
      he1Val int_one_val hcntPos
  obtain ⟨hnfEquiv, hfoundEx⟩ :=
    notfound_equiv findnext s pairs e1 he1Def initRanges hinitRangesDef notfound hnotfoundDef
  have hinitOpsS : ops.initOps = coreInitOps liftS liftJ patReplacer findnext := by rw [hops]; rfl
  have hfirstIdxS : ops.finishOps.firstindex s = .ok (int 1) := by rw [hops]; rfl
  have htoStrS : ops.toString s =
      match cal.toString s with
      | Except.error err => Except.error err
      | Except.ok v => Except.ok (v, []) := by
    rw [hops]; dsimp only [coreEngine]; cases cal.toString s <;> rfl
  have hsizeofS : ops.sizeof s = .ok (JuliaLean.base.strings.string.stringNcodeunits s) := by rw [hops]; rfl
  have hliftJS : ops.liftJ = liftJ := by rw [hops]; rfl
  have hnewBufS : ∀ h, ops.newBuffer h =
      match cal.newBuffer h with
      | Except.error err => Except.error err
      | Except.ok v => Except.ok (v, []) := by
    intro h; rw [hops]; dsimp only [coreEngine]; cases cal.newBuffer h <;> rfl
  have hwriteRestS : ∀ io' evs' i', ops.finishOps.writeRest (io', evs') s i' =
      match cal.writeRest io' s i' with
      | Except.error err => Except.error err
      | Except.ok v => Except.ok (v, evs' ++ [ev.rest i']) := by
    intro io' evs' i'; rw [hops]; dsimp only [coreEngine]; cases cal.writeRest io' s i' <;> rfl
  have htakeStrS : ∀ ioFin evsFin, ops.takeString (ioFin, evsFin) =
      match cal.takeString ioFin with
      | Except.error err => Except.error err
      | Except.ok v => Except.ok (v, evsFin) := by
    intro ioFin evsFin; rw [hops]; dsimp only [coreEngine]; cases cal.takeString ioFin <;> rfl
  obtain ⟨hint, hnewOut⟩ := replaceString_newOut_ok liftJ ops cal s hsizeofS hliftJS hnewBufS
  constructor
  · intro out hout
    simp only [replaceString, replaceStringEngine, partialBind, htoStr, htoIdx, hcntNe0, ite_false,
      hinitOpsS, hinit] at hout
    by_cases hnf : notfound = true
    · simp only [hnf, ite_true, hfree, htoStrS] at hout
      cases hts : cal.toString s with
      | error e => simp only [hts] at hout; cases hout
      | ok o =>
        simp only [hts, Option.some.injEq, Except.ok.injEq] at hout
        subst hout
        refine Or.inl ⟨?_, rfl⟩
        rw [← he1Def]; exact hnfEquiv.mp hnf
    · have hnfF : notfound = false := Bool.eq_false_iff.mpr hnf
      obtain ⟨hpairsNe, hex⟩ := hfoundEx hnfF
      simp only [hnfF, Bool.false_eq_true, ite_false, hnewOut] at hout
      cases hbuf : cal.newBuffer hint with
      | error e => simp only [hbuf] at hout; cases hout
      | ok io0 =>
        simp only [hbuf, replaceFinish, hfirstIdxS, partialBind] at hout
        cases hlp : replaceFinish.loop ops.finishOps (replaceOnce ops.onceOps)
            s (int count.val) e1 (pairs.map (·.pattern)) (pairs.map (·.replacement)) (int 1)
            (io0, []) initRanges (int 1) (int 1) with
        | none => simp only [hlp] at hout; cases hout
        | some rlp =>
          cases rlp with
          | error e => simp only [hlp] at hout; cases hout
          | ok st =>
            rcases st with ⟨⟨io', evs'⟩, ranges', i'⟩
            simp only [hlp, hfree, hwriteRestS] at hout
            cases hwr : cal.writeRest io' s i' with
            | error e => simp only [hwr] at hout; cases hout
            | ok ioFin =>
              simp only [hwr, htakeStrS] at hout
              cases htk : cal.takeString ioFin with
              | error e => simp only [htk] at hout; cases hout
              | ok o =>
                simp only [htk, Option.some.injEq, Except.ok.injEq] at hout
                subst hout
                obtain ⟨tail, htailEq, hscan⟩ :=
                  (replaceFinishLoop_spec ev liftS liftT liftJ findnext argmin cal ops hops
                    s e1 he1Def pairs (int count.val) hpairsLen hpairsNe hargmin hfind hcntPos
                    ((e1.val + 1 - (int 1).val).toNat) (int 1) (int 1) (int 1) io0 [] initRanges
                    h1k h1e (Nat.le_refl _) h1n h1nk h1nc hinitRangesDef).1
                    io' evs' ranges' i' hlp
                refine Or.inr ⟨?_, ?_⟩
                · rw [← he1Def]; exact hex
                · rw [← he1Def]; simpa [htailEq] using hscan
  · intro htot
    simp only [replaceString, replaceStringEngine, partialBind, htoStr, htoIdx, hcntNe0, ite_false,
      hinitOpsS, hinit]
    by_cases hnf : notfound = true
    · obtain ⟨o, hts⟩ := htot.2.2.2.2.2.2 s
      refine ⟨(o, []), ?_⟩
      simp only [hnf, ite_true, hfree, htoStrS, hts]
    · have hnfF : notfound = false := Bool.eq_false_iff.mpr hnf
      obtain ⟨hpairsNe, _⟩ := hfoundEx hnfF
      obtain ⟨io0, hbuf⟩ := htot.2.2.2.2.1 hint
      obtain ⟨io', evs', ranges', i', hlp⟩ :=
        (replaceFinishLoop_spec ev liftS liftT liftJ findnext argmin cal ops hops
          s e1 he1Def pairs (int count.val) hpairsLen hpairsNe hargmin hfind hcntPos
          ((e1.val + 1 - (int 1).val).toNat) (int 1) (int 1) (int 1) io0 [] initRanges
          h1k h1e (Nat.le_refl _) h1n h1nk h1nc hinitRangesDef).2 htot
      obtain ⟨ioFin, hwr⟩ := htot.2.2.2.1 io' s i'
      obtain ⟨o, htk⟩ := htot.2.2.2.2.2.1 ioFin
      refine ⟨(o, evs' ++ [ev.rest i']), ?_⟩
      simp only [hnfF, Bool.false_eq_true, ite_false, hnewOut, hbuf, replaceFinish, hfirstIdxS,
        partialBind, hlp, hfree, hwriteRestS, hwr, htakeStrS, htk]

theorem coreReplaceOccurrences {A Ev Q R IO O E : Type} {t : IntTy}
    (ev : CoreEv Ev Q R)
    (liftS : Error → E) (liftT : JuliaLean.base.tuple.TupleError → E) (liftJ : JlError → E)
    (findnext : Q → Raw → Index → Except E (Option ReplaceSearchResult))
    (argmin : List Index → Index) (calIO : CoreCallees IO Q R IO E)
    (cal : CoreCallees IO Q R O E) (toStr : A → Except E Raw)
    (a : A) (s : Raw) (pairs : List (ReplacePair Q R)) (count : JInt t)
    (hpairsLen : pairs.length < 2 ^ 63) (hargmin : CoreArgminInstalled argmin)
    (hfind : ∀ q ∈ pairs, CoreFindsForward findnext s q.pattern) (htoStr : toStr a = .ok s) :
    let opsIO := coreEngine ev liftS liftT liftJ findnext argmin calIO
    let ops := coreEngine ev liftS liftT liftJ findnext argmin cal
    (¬ coreFitsInt count → ∃ fn,
      (∀ io : IO, replaceIO toStr (coreToIndex liftJ) opsIO (io, []) a pairs count =
        some (.error (liftJ (.inexactError fn)))) ∧
      replaceString toStr (coreToIndex liftJ) ops a pairs count =
        some (.error (liftJ (.inexactError fn)))) ∧
    (1 ≤ count.val → count.val < 2 ^ 63 →
      (∀ (io : IO) out, replaceIO toStr (coreToIndex liftJ) opsIO (io, []) a pairs count =
          some (.ok out) →
        CoreReplaceScanEvents ev (coreOccOf findnext s) s pairs (int count.val) [ev.whole] out.2) ∧
      (∀ out, replaceString toStr (coreToIndex liftJ) ops a pairs count = some (.ok out) →
        CoreReplaceScanEvents ev (coreOccOf findnext s) s pairs (int count.val) [] out.2) ∧
      (CoreTotal calIO → ∀ io : IO, ∃ out,
        replaceIO toStr (coreToIndex liftJ) opsIO (io, []) a pairs count = some (.ok out)) ∧
      (CoreTotal cal → ∃ out, replaceString toStr (coreToIndex liftJ) ops a pairs count =
        some (.ok out))) := by
  constructor
  · intro hnf
    refine ⟨if IntTy.i64.bits = t.bits then "convert" else "trunc", ?_, ?_⟩
    · intro io
      simp [replaceIO, partialBind, htoStr, toIndex_not_fits liftJ count hnf]
    · simp [replaceString, partialBind, htoStr, toIndex_not_fits liftJ count hnf]
  · intro hc1 hcMax
    have hIO := coreReplaceIO_pos ev liftS liftT liftJ findnext argmin calIO toStr a s pairs
      count hpairsLen hargmin hfind htoStr hc1 hcMax
      (coreEngine ev liftS liftT liftJ findnext argmin calIO) rfl
      (int ((s.bytes.length : Int) + 1)) rfl
      (pairs.map (fun q => rangeOfOcc findnext s (int ((s.bytes.length : Int) + 1)) (int 1) q.pattern)) rfl
      ((pairs.map (fun q => rangeOfOcc findnext s (int ((s.bytes.length : Int) + 1)) (int 1) q.pattern)).all
        (fun r => decide (r.first.val > (int ((s.bytes.length : Int) + 1)).val))) rfl
    have hStr := coreReplaceString_pos ev liftS liftT liftJ findnext argmin cal toStr a s pairs
      count hpairsLen hargmin hfind htoStr hc1 hcMax
      (coreEngine ev liftS liftT liftJ findnext argmin cal) rfl
      (int ((s.bytes.length : Int) + 1)) rfl
      (pairs.map (fun q => rangeOfOcc findnext s (int ((s.bytes.length : Int) + 1)) (int 1) q.pattern)) rfl
      ((pairs.map (fun q => rangeOfOcc findnext s (int ((s.bytes.length : Int) + 1)) (int 1) q.pattern)).all
        (fun r => decide (r.first.val > (int ((s.bytes.length : Int) + 1)).val))) rfl
    exact ⟨hIO.1, hStr.1, hIO.2, hStr.2⟩

end JuliaLean.Proofs.base.strings.util.ReplaceCore
