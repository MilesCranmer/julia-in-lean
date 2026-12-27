import JuliaLean.JuliaLowering.src.desugaring.assign.Semantics

/-!
What desugaring of assignments, indexing, loops and calls promises, and the counterexamples.

Most promises are about running: a program does the same before and after the pass. Each known bug
has the smallest class of programs in which it appears, given by the node heads that a program may
use.
-/

namespace JuliaLean.Proofs.JuliaLowering.src.desugaring.assign

open JuliaLean.JuliaLowering.desugar

mutual
/-- Every node of a tree. -/
def nodes : Ex → List Ex
  | e@(.mk _ cs) => e :: nodesL cs
def nodesL : List Ex → List Ex
  | [] => []
  | e :: es => nodes e ++ nodesL es
end

/-- The evaluator reached the end of the program or an exception. -/
def Ended (r : Result) : Prop := r.out ≠ "fuel" ∧ r.out ≠ "stuck"

/-- For the programs in `P`: if the source and its desugared form both end in the evaluator, they
have the same result, the same exception and the same log. -/
def KeepsMeaning (P : Ex → Bool) : Prop :=
  ∀ (e e' : Ex) (fuel n m : Nat), P e = true → desugar fuel e = .ok e' →
    Ended (run n e) → Ended (run m e') → run m e' = run n e

/-- Heads of the simplest programs: variables, literals, blocks, `let`, `x = v` and calls. -/
def basic : K → Bool
  | .ident x => x != .begin_ && x != .end_
  | .fn .ident _ | .int _ | .bool _ | .nothing | .placeholder | .block | .let_ | .local_ | .assign
  | .call => true
  | _ => false

/-- Every node is `basic` or has a head in `ks`. -/
def uses (ks : List K) (e : Ex) : Bool := (nodes e).all fun e => basic e.k || ks.contains e.k

/-- The right side of an assignment is an assignment. -/
def chained (e : Ex) : Bool := (nodes e).any fun
  | .mk .assign [_, r] => r.k == .assign
  | _ => false

/-- A target `(l...)` has a target `(...)` or `x::T` in it. -/
def nested (e : Ex) : Bool := (nodes e).any fun
  | .mk .assign [.mk .tuple ls, _] => ls.any fun l => l.k == .tuple || l.k == .dcl
  | _ => false

/-- Destructuring without splats, chains, nested targets and indexing. -/
def flatDestructure (e : Ex) : Bool := uses [.tuple] e && !chained e && !nested e

/-- The dotted calls call `+`, `*` or `arr`, and their arguments change nothing. -/
def pureBroadcast (e : Ex) : Bool := uses [.dotcall, .tuple] e && (nodes e).all fun
  | e@(.mk .dotcall _) => (nodes e).all fun
    | .mk (.fn _ f) _ => f == .add || f == .mul || f == .arr
    | e => e.k != .assign
  | _ => true

/-! ### General promises, open -/

/-- Destructuring without splats, chains, nested targets and indexing -/
def DestructureRuns : Prop := KeepsMeaning flatDestructure
/-- Fused dotted calls give the arrays of one loop for each call. -/
def BroadcastRuns : Prop := KeepsMeaning pureBroadcast

/-! ### The promises that fail -/

/-- `(a, b) = (x, y...)`, and `f(x...)` -/
def SplatOnTheRight : Prop :=
  KeepsMeaning fun e => uses [.tuple, .splat] e && !chained e && !nested e &&
    (nodes e).all fun
      | .mk .assign [.mk .tuple ls, _] => !ls.any isSplat
      | _ => true
/-- `x = (a, b) = v` -/
def Chain : Prop := KeepsMeaning fun e => uses [.tuple] e && !nested e
/-- The value of `((a, b), c) = v` -/
def NestedTargets : Prop := KeepsMeaning fun e => uses [.tuple] e && !chained e
/-- `f(x; k = v)` -/
def KeywordOrder : Prop := KeepsMeaning (uses [.parameters, .kw])
/-- `T[f(x) for x in X, y in Y]` -/
def TypedComprehension : Prop :=
  KeepsMeaning (uses [.typedComprehension, .generator, .iteration, .in_])
/-- `a[x..., y]` -/
def IndexSplat : Prop := KeepsMeaning (uses [.ref, .splat, .tuple])
/-- `a[x..., end]` -/
def EndAfterSplat : Prop :=
  KeepsMeaning fun e => uses [.ref, .splat, .tuple, .ident .end_] e &&
    (nodes e).all fun
      | .mk .ref (a :: is) => isIdentifierLike a && is.all fun i => isSplat i || isIdentifierLike i
      | _ => true
/-- `for (a, b...) in v` -/
def SlurpInLoop : Prop := KeepsMeaning (uses [.tuple, .splat, .for_, .iteration, .in_])
/-- `(a[i], i) = v` -/
def IndexInTarget : Prop := KeepsMeaning fun e => uses [.tuple, .ref] e && !chained e && !nested e

/-- Heads that desugaring must remove. The later passes do not know them. -/
def sourceOnly : K → Bool
  | .dotcall | .tuple | .splat | .ref | .dot | .dotop | .parameters | .kw | .dcl | .comparison
  | .dotand | .dotor | .update | .dotupdate | .dotassign | .let_ | .for_ | .whileSrc | .iteration
  | .in_ | .filter | .outer | .generator | .comprehension | .typedComprehension | .break_
  | .continue_ | .vect | .hcat | .typedHcat | .vcat | .typedVcat | .row | .nrow | .ncat | .typedNcat
  | .curly | .string => true
  | _ => false

/-- The output has only forms that the later passes know. -/
def OutputIsDesugared : Prop :=
  ∀ (e e' : Ex) (fuel : Nat), uses [.tuple, .splat] e = true → desugar fuel e = .ok e' →
    (nodes e').all (fun e => !sourceOnly e.k) = true

/-- A program without `for` and `while` gets no soft scope. At the top level of a module or in the
REPL, an assignment in a soft scope can change a global variable. -/
def ComprehensionScopeIsHard : Prop :=
  ∀ (e e' : Ex) (fuel : Nat),
    uses [.comprehension, .typedComprehension, .generator, .iteration, .in_] e = true →
    desugar fuel e = .ok e' → (nodes e').all (fun e => e.k != .neutralScope) = true

mutual
/-- `x -> body` in `e`, where the body reads a temporary. Temporaries belong to one function. -/
def readsOuterTemp : Ex → Bool
  | .mk .arrow [_, body] => containsSsa body || readsOuterTemp body
  | .mk _ cs => readsOuterTempL cs
def readsOuterTempL : List Ex → Bool
  | [] => false
  | e :: es => readsOuterTemp e || readsOuterTempL es
end

/-- No function reads a temporary of the code around it. -/
def TempsStayInFunction : Prop :=
  ∀ (e e' : Ex) (fuel : Nat), uses [.ref, .arrow, .tuple, .ident .end_] e = true →
    desugar fuel e = .ok e' → readsOuterTemp e' = false

/-! ### Counterexamples -/

def v (n : Nat) : Ex := lf (.ident (.user n))
def fn (f : F) (args : List Ex) : Ex := call (lf (.fn .ident f)) args
def tup (es : List Ex) : Ex := nd .tuple es
def splat (e : Ex) : Ex := nd .splat [e]
def ref (a : Ex) (is : List Ex) : Ex := nd .ref (a :: is)
def letIn (bindings body : List Ex) : Ex := nd .let_ [block bindings, block body]
def inIter (specs : List (Ex × Ex)) : Ex := nd .iteration (specs.map fun (x, it) => nd .in_ [x, it])

/-- `let x = itr(1, 2); z = begin (a, b) = (0, x...); end; z; end`: the value reads `x` twice. -/
def splatRhs : Ex := letIn [assign (v 0) (fn .itr [int 1, int 2]), v 2, v 3, v 4]
  [assign (v 4) (block [assign (tup [v 2, v 3]) (tup [int 0, splat (v 0)])]), v 4]
/-- `let x = (1, 2), y, z; z = (x, y) = x; z; end` -/
def chainRhs : Ex := letIn [assign (v 0) (tup [int 1, int 2]), v 1, v 2]
  [assign (v 2) (assign (tup [v 0, v 1]) (v 0)), v 2]
/-- `let x = ((1, 2), 3), y, w, z; z = begin ((x, y), w) = x; end; z; end` -/
def nestedValue : Ex := letIn [assign (v 0) (tup [tup [int 1, int 2], int 3]), v 1, v 2, v 3]
  [assign (v 3) (block [assign (tup [tup [v 0, v 1], v 2]) (v 0)]), v 3]
/-- `let x = 1; kf(x; k = begin x = 2 end); end` -/
def kwOrder : Ex := letIn [assign (v 0) (int 1)]
  [fn .kf [v 0, nd .parameters [nd .kw [v 1, block [assign (v 0) (int 2)]]]]]
/-- `let; Int[i for i in 1:2, i in 3:4]; end` -/
def repeatedVar : Ex := letIn [] [nd .typedComprehension [lf (.fn .ident .tyInt), nd .generator
  [v 0, inIter [(v 0, fn .colon [int 1, int 2]), (v 0, fn .colon [int 3, int 4])]]]]
/-- `let a = arr(4, 5); lg(a)[(lg(1),)...]; end` -/
def indexSplat : Ex := letIn [assign (v 0) (fn .arr [int 4, int 5])]
  [ref (fn .lg [v 0]) [splat (tup [fn .lg [int 1]])]]
/-- `let a = mat(1, 2, 3, 4), x = (); a[x..., end]; end` -/
def endAfterSplat : Ex :=
  letIn [assign (v 0) (fn .mat [int 1, int 2, int 3, int 4]), assign (v 1) (tup [])]
    [ref (v 0) [splat (v 1), lf (.ident .end_)]]
/-- `let b = 0; for (a, b...) in ((1, 2, 3),); end; b; end` -/
def slurpInLoop : Ex := letIn [assign (v 1) (int 0)]
  [nd .for_ [inIter [(tup [v 0, splat (v 1)], tup [tup [int 1, int 2, int 3]])], block []], v 1]
/-- `let a = arr(1, 2), i = 1, x = (9, 2); (a[i], i) = x; a; end` -/
def indexInTarget : Ex := letIn [assign (v 0) (fn .arr [int 1, int 2]), assign (v 1) (int 1),
    assign (v 2) (tup [int 9, int 2])]
  [assign (tup [ref (v 0) [v 1], v 1]) (v 2), v 0]
/-- `let xs = ((1, 2),); (a, b) = ((xs...)...,); end` -/
def nestedSplat : Ex := letIn [assign (v 0) (tup [tup [int 1, int 2]])]
  [assign (tup [v 1, v 2]) (tup [splat (splat (v 0))])]
/-- `lg(a)[box(x -> end)]` -/
def endInFunction : Ex :=
  ref (fn .lg [v 0]) [fn .box [nd .arrow [tup [v 1], lf (.ident .end_)]]]

/-- `e` is in `P`, and both evaluators end with different results. -/
def Differs (P : Ex → Bool) (e : Ex) : Bool :=
  P e && match desugar 40 e with
    | .error _ => false
    | .ok e' =>
      let a := run 60 e
      let b := run 60 e'
      a.out != "fuel" && a.out != "stuck" && b.out != "fuel" && b.out != "stuck" && decide (b ≠ a)

theorem not_keepsMeaning {P : Ex → Bool} (e : Ex) (h : Differs P e = true) : ¬ KeepsMeaning P := by
  intro hk
  unfold Differs at h
  split at h
  · simp at h
  · rename_i e' he
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    obtain ⟨hp, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact h5 (hk e e' 40 60 60 hp he ⟨h1, h2⟩ ⟨h3, h4⟩)

theorem splatOnTheRight_refuted : ¬ SplatOnTheRight :=
  not_keepsMeaning splatRhs (by decide +kernel)
theorem chain_refuted : ¬ Chain := not_keepsMeaning chainRhs (by decide +kernel)
theorem nestedTargets_refuted : ¬ NestedTargets := not_keepsMeaning nestedValue (by decide +kernel)
theorem keywordOrder_refuted : ¬ KeywordOrder := not_keepsMeaning kwOrder (by decide +kernel)
theorem typedComprehension_refuted : ¬ TypedComprehension :=
  not_keepsMeaning repeatedVar (by decide +kernel)
theorem indexSplat_refuted : ¬ IndexSplat := not_keepsMeaning indexSplat (by decide +kernel)
theorem endAfterSplat_refuted : ¬ EndAfterSplat :=
  not_keepsMeaning endAfterSplat (by decide +kernel)
theorem slurpInLoop_refuted : ¬ SlurpInLoop := not_keepsMeaning slurpInLoop (by decide +kernel)
theorem indexInTarget_refuted : ¬ IndexInTarget :=
  not_keepsMeaning indexInTarget (by decide +kernel)

/-- A program for which `desugar` gives a tree that fails the check `ok`. -/
theorem output_fails {ok : Ex → Bool} {e : Ex}
    (h : (match desugar 40 e with | .ok e' => !ok e' | .error _ => false) = true) :
    ∃ e', desugar 40 e = .ok e' ∧ ok e' = false := by
  split at h
  · exact ⟨_, by assumption, by simpa using h⟩
  · cases h

theorem outputIsDesugared_refuted : ¬ OutputIsDesugared := by
  intro h
  obtain ⟨e', h1, h2⟩ := output_fails (e := nestedSplat)
    (ok := fun e' => (nodes e').all fun e => !sourceOnly e.k) (by decide +kernel)
  rw [h _ e' 40 (by decide +kernel) h1] at h2
  cases h2

theorem comprehensionScopeIsHard_refuted : ¬ ComprehensionScopeIsHard := by
  intro h
  obtain ⟨e', h1, h2⟩ := output_fails (e := repeatedVar)
    (ok := fun e' => (nodes e').all fun e => e.k != .neutralScope) (by decide +kernel)
  rw [h _ e' 40 (by decide +kernel) h1] at h2
  cases h2

theorem tempsStayInFunction_refuted : ¬ TempsStayInFunction := by
  intro h
  obtain ⟨e', h1, h2⟩ := output_fails (e := endInFunction)
    (ok := fun e' => !readsOuterTemp e') (by decide +kernel)
  rw [h _ e' 40 (by decide +kernel) h1] at h2
  cases h2

end JuliaLean.Proofs.JuliaLowering.src.desugaring.assign
