import JuliaLean.Proofs.base.sort.vector_search
import JuliaLean.Proofs.base.sort.keyword_wrappers
import JuliaLean.Reasonable.Array

namespace JuliaLean.Proofs.base.sort.ExtendedContracts

open JuliaLean JuliaLean.Registry JuliaLean.Reasonable JuliaLean.Sort

def OrderSearch : Prop := JuliaLean.Sort.VectorSearchCorrect

def OrderSearchReasonable : Prop :=
  ∀ (α : Type) (lt : α → α → Bool) (v : Array α) (x : α),
    ReasonableArray [(1, v.size)] v.size → NegTransOrder lt → VecSorted lt v →
    v.size < 2 ^ 62 →
    (∃ r, searchsortedfirst lt v x (JInt.lit .i64 1) (JInt.lit .i64 v.size) = .returned r ∧
        SearchPartition (before lt v x) 1 (v.size + 1) r) ∧
    (∃ r, searchsortedlast lt v x (JInt.lit .i64 1) (JInt.lit .i64 v.size) = .returned r ∧
        SearchPartition (notAfter lt v x) 1 (v.size + 1) (r + 1))

theorem orderSearch_proven : OrderSearch := vectorSearchCorrect

theorem orderSearch_weaken : OrderSearch → OrderSearchReasonable :=
  fun p α lt v x _ => p α lt v x

theorem orderSearch_reasonable : OrderSearchReasonable := orderSearch_weaken orderSearch_proven

private def SpanAt {V A O L B : Type} (ops : JuliaLean.base.sort.VectorOps V A)
    (first last : V → JInt .i64)
    (resolve : L → B → Option Bool → O → O) (lt : O → A → A → JuliaLean.base.sort.SortResult Bool)
    (v : V) (x : A) (less : L) (byKey : B) (rev : Option Bool) (initial selected : O) : Prop :=
  (∀ a b, lt (resolve less byKey rev initial) a b = lt selected a b) →
    JuliaLean.base.sort.searchsortedKeywords ops first last resolve lt v x less byKey rev initial =
      JuliaLean.base.sort.searchsortedOrdering ops first last lt v x selected

def SpanSelection : Prop := ∀ {V A O L B : Type} ops first last resolve lt (v : V) (x : A)
    (less : L) (byKey : B) rev (initial selected : O),
  SpanAt ops first last resolve lt v x less byKey rev initial selected

def SpanSelectionReasonable : Prop := ∀ {V A O L B : Type} ops first last resolve lt (v : V) (x : A)
    (less : L) (byKey : B) rev (initial selected : O),
  ReasonableAxis (first v).val (last v).val →
  SpanAt ops first last resolve lt v x less byKey rev initial selected

theorem spanSelection_proven : SpanSelection := by
  intro V A O L B ops first last resolve lt v x less byKey rev initial selected compare
  have lowerLoop : ∀ (fuel : Nat) (lo hi len : JuliaLean.base.sort.SearchIndex),
      JuliaLean.base.sort.firstSearchLoop ops lt (resolve less byKey rev initial) v x fuel lo hi len =
        JuliaLean.base.sort.firstSearchLoop ops lt selected v x fuel lo hi len := by
    intro fuel
    induction fuel with
    | zero => intros; rfl
    | succ fuel ih => intros; simp [JuliaLean.base.sort.firstSearchLoop, compare, ih]
  have upperLoop : ∀ (fuel : Nat) (u lo hi : JuliaLean.base.sort.SearchIndex),
      JuliaLean.base.sort.lastSearchLoop ops lt (resolve less byKey rev initial) v x u fuel lo hi =
        JuliaLean.base.sort.lastSearchLoop ops lt selected v x u fuel lo hi := by
    intro fuel
    induction fuel with
    | zero => intros; rfl
    | succ fuel ih => intros; simp [JuliaLean.base.sort.lastSearchLoop, compare, ih]
  have equalLoop : ∀ (fuel : Nat) (u lo hi : JuliaLean.base.sort.SearchIndex),
      JuliaLean.base.sort.equalSearchLoop ops lt (resolve less byKey rev initial) v x u fuel lo hi =
        JuliaLean.base.sort.equalSearchLoop ops lt selected v x u fuel lo hi := by
    intro fuel
    induction fuel with
    | zero => intros; rfl
    | succ fuel ih => intros; simp [JuliaLean.base.sort.equalSearchLoop, compare, ih, lowerLoop, upperLoop]
  exact equalLoop _ _ _ _

theorem spanSelection_weaken : SpanSelection → SpanSelectionReasonable :=
  fun p {_ _ _ _ _} ops first last resolve lt v x less byKey rev initial selected _ =>
    p ops first last resolve lt v x less byKey rev initial selected

theorem spanSelection_reasonable : SpanSelectionReasonable := spanSelection_weaken spanSelection_proven

open JuliaLean.base.sort (KwExpr getkw SortKeywords Result Error KeywordValue generatedKeywordGetter
  getLo getHi getMn getMx getScratch getLegacyDispatchEntry assertKeyword lookupKeyword)

private def setterTarget : KwExpr → Option (String × String)
  | .escape (.assign (.tuple [.name "kw", .name field]) (.call getter [.name "v", .name "o", .name "kw"])) =>
    some (field, getter)
  | _ => none

private def MacroAt (names : List String) : Prop :=
  match getkw names with
  | .block sequence => sequence.map setterTarget = names.map (fun name => some (name, "_" ++ name))
  | _ => False

def Macro : Prop := ∀ names, MacroAt names

def MacroReasonable : Prop := ∀ (names : List String), ReasonableAxis 1 names.length → MacroAt names

theorem macro_proven : Macro := by
  intro names
  simp [MacroAt, getkw, List.map_map, Function.comp_def, setterTarget]

theorem macro_weaken : Macro → MacroReasonable := fun p names _ => p names
theorem macro_reasonable : MacroReasonable := macro_weaken macro_proven

private def GetterAt {E K A B Alg Tail : Type} (kw : SortKeywords K A B Alg Tail) : Prop :=
  (∀ k, kw.lo = some (.valid k) →
    getLo (E := E) (fun _ : Unit => .error (.typeError "firstindex")) () () kw = .ok (kw, k)) ∧
  (∀ k, lookupKeyword kw.hi = none →
    getHi (E := E) (fun _ : Unit => .ok k) () () kw = .ok ({kw with hi := some (.valid k)}, k)) ∧
  (lookupKeyword kw.mn = none → getMn (E := E) () () kw =
    .error (.julia (.argumentError "mn is needed but has not been computed"))) ∧
  (lookupKeyword kw.mx = none → getMx (E := E) () () kw =
    .error (.julia (.argumentError "mx is needed but has not been computed"))) ∧
  (kw.scratch = some (.valid none) → getScratch (E := E) () () kw = .ok (kw, none)) ∧
  (lookupKeyword kw.legacyDispatchEntry = none → getLegacyDispatchEntry (E := E) () () kw =
    .ok ({kw with legacyDispatchEntry := some (.valid none)}, none))

def Getters : Prop := ∀ {E K A B Alg Tail : Type} (kw : SortKeywords K A B Alg Tail), GetterAt (E := E) kw

def GettersReasonable : Prop := ∀ {E A B Alg Tail : Type} (kw : SortKeywords Int A B Alg Tail),
  (∀ k, kw.lo = some (.valid k) → ReasonableInt k) →
  (∀ k, kw.hi = some (.valid k) → ReasonableInt k) → GetterAt (E := E) kw

theorem getters_proven : Getters := by
  intro E K A B Alg Tail kw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k present
    simp [getLo, generatedKeywordGetter, present, lookupKeyword, assertKeyword, bind, Except.bind, pure, Except.pure]
  · intro k missing
    simp [getHi, generatedKeywordGetter, missing, assertKeyword, bind, Except.bind, pure, Except.pure]
  · intro missing
    simp [getMn, generatedKeywordGetter, missing, bind, Except.bind]
  · intro missing
    simp [getMx, generatedKeywordGetter, missing, bind, Except.bind]
  · intro present
    simp [getScratch, generatedKeywordGetter, present, lookupKeyword, assertKeyword, bind, Except.bind, pure, Except.pure]
  · intro missing
    simp [getLegacyDispatchEntry, generatedKeywordGetter, missing, assertKeyword, bind, Except.bind, pure, Except.pure]

theorem getters_weaken : Getters → GettersReasonable := fun p {E _ _ _ _} kw _ _ => p (E := E) kw
theorem getters_reasonable : GettersReasonable := getters_weaken getters_proven

private def entry (id : String) (fns : List String) (source summary : String) (p t rp w rt : Lean.Name) : Entry :=
  { id := id, juliaFile := "base/sort.jl", juliaFns := fns, source := source, statement := summary,
    status := .proven, prop := p, thm := some t, rprop := some rp, rweaken := some w,
    rstatus := .proven, rthm := some rt }

def entries : List Entry := [
  entry "sort-order-search-partitions" ["searchsortedfirst", "searchsortedlast"] "base/sort.jl:306"
    "The positional ordering wrappers find the insertion partitions across the whole sorted vector."
    ``OrderSearch ``orderSearch_proven ``OrderSearchReasonable ``orderSearch_weaken ``orderSearch_reasonable,
  entry "sort-range-search-effective-order" ["searchsorted"] "base/sort.jl:306-309"
    "The positional and keyword range search return the same result whenever their comparators agree, including comparison failures."
    ``SpanSelection ``spanSelection_proven ``SpanSelectionReasonable ``spanSelection_weaken ``spanSelection_reasonable,
  entry "sort-getkw-threaded-bindings" ["@getkw"] "base/sort.jl:470-473"
    "Each requested keyword expands, in order, to an escaped assignment that threads the keyword tuple through its getter."
    ``Macro ``macro_proven ``MacroReasonable ``macro_weaken ``macro_reasonable,
  entry "sort-generated-getter-defaults" ["_lo", "_hi", "_mn", "_mx", "_scratch", "_legacy_dispatch_entry"] "base/sort.jl:483-489"
    "Generated getters retain cached values, use vector bounds for absent bounds, reject absent extrema, and distinguish cached nothing from missing."
    ``Getters ``getters_proven ``GettersReasonable ``getters_weaken ``getters_reasonable
]

end JuliaLean.Proofs.base.sort.ExtendedContracts
