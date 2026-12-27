import JuliaLean.Registry.Types
import JuliaLean.JuliaLowering.src.scope_analysis.WellFormed
import JuliaLean.Proofs.JuliaLowering.src.closure_conversion.Check
import JuliaLean.Proofs.JuliaLowering.src.closure_conversion.Fields

/-!
Claims of `closure_conversion.jl`: a converted program does what the program does when every closure
shares its variables with the scope around it.

`closure_conversion/Relation.lean` relates the states of the two programs, and
`closure_conversion/Simulation.lean` has the proof. `closure_conversion/Check.lean` decides if the
proof covers a given program. `closure_conversion/Fields.lean` is about the fields of closure types.
-/

namespace JuliaLean.Proofs.JuliaLowering.src.closure_conversion

open JuliaLean.JuliaLowering.scope

/-! ### Programs -/

/-- A body of a function: `[bindings, params, static params, body]`. -/
abbrev Four (e : Syn) : Prop := ∃ a b c d, e.children = [a, b, c, d]

/-- The converted program gives the same result, error and log as the reference, for each series of
random choices. The reference must not end with a wrong claim of the box analysis (`bad`), nor in
something that the evaluators leave out (`stuck`). -/
def runsLikeReference : Prop := ∀ (st : St) (ex : Syn) (cs : CSt) (out : Syn) (oracle : List Bool) (fuel : Nat)
    (o : Out) (r : Seen), Four (prepS ex) → Four (prepT out) → accepted st (prepS ex) cs (prepT out) = true →
    refRun fuel st (prepS ex) oracle = some (o, r) → Good o = true →
    runS fuel st ex oracle = some r ∧ ∃ fuel', runT fuel' cs out oracle = some r

theorem runsLikeReference_proven : runsLikeReference := by
  rintro st ex cs out oracle fuel o r ⟨_, _, _, _, h1⟩ ⟨_, _, _, _, h2⟩ ha hr hg
  exact runS_runT ha h1 h2 hr hg

/-- A read of the captured variable `a` that has no value yet throws `UndefVarError` with its name,
both in the function that has the variable and in a closure. `Rel` says that the states `s` of the
reference and `t` of the converted program belong together. -/
def undefinedThrows : Prop := ∀ (G : Glob) (Γ : Ctx) (β : Boxes) (s : StS) (t : StT) (a : Attr) (b u c : Nat) (e' : Syn),
    Fn G Γ → Rel G Γ β s t → Var G a.id → G.boxed a.id = true → look s.fr.cells a.id = some c → s.w.load c = none →
    Tmp G b → Tmp G u → b ≠ u → (G.T.info u).name = (G.S.info a.id).name →
    ∃ t', EvT G.T (boxRead b u (acc Γ a.id) e') t (.thr (.undef (G.S.info a.id).name)) t'

theorem undefinedThrows_proven : undefinedThrows := by
  intro G Γ β s t a b u c e' hf hr hx hb hc hl tb tu ne hn
  rcases boxRead_run (access := e') hf hr hx hb hc tb tu ne hn with ⟨v, _, _, h, _⟩ | ⟨_, t', _, h⟩
  · rw [hl] at h; cases h
  · exact ⟨t', h⟩

/-- What an assignment `x = v` stores is `v` after one conversion to the declared type of `x`, or
the conversion throws. The code that converts reads `v` from a temporary, so the right side is
evaluated once. -/
def convertedOnce : Prop := ∀ (G : Glob) (β : Boxes) (w : W) (t : StT) (x tmp : Nat) (v v' : Val) (stored : Syn),
    Stored G x tmp stored → Tmp G tmp → VRw G β w v v' → look t.fr tmp = some v' → conv G.S x v ≠ .stuck →
    ∃ t', t'.w = t.w ∧ look t'.fr tmp = some v' ∧
      ((∃ e, conv G.S x v = .thr e ∧ EvT G.T stored t (.thr e) t') ∨
       ∃ u u', conv G.S x v = .val u ∧ typed G x u ∧ VRw G β w u u' ∧ EvT G.T stored t (.val u') t')

theorem convertedOnce_proven : convertedOnce := by
  intro G β w t x tmp v v' stored hs ht hv hl hc
  obtain ⟨t', _, h1, h2, h3⟩ := stored_run hs ht hv hl hc
  exact ⟨t', h1, h2, h3⟩

/-! ### Fields -/

/-- `closure_type_fields` puts each captured variable in exactly one field, or in one type parameter
if it is a static parameter. The names of the fields differ, and each one has the place that its
variable has in the arguments of `new`. -/
def oneFieldEach : Prop := ∀ (cbs : ClosureBindings) (isOpaque : Bool) (s s₀ s' : CSt) (caps : List Nat) (f : Fields),
    Numbered s → (capturesOf cbs).run s = .ok (caps, s₀) → (closureTypeFields cbs isOpaque).run s = .ok (f, s') →
    s' = s ∧ FieldsOk s caps isOpaque f

theorem oneFieldEach_proven : oneFieldEach := fun _ _ _ _ _ _ _ hn hc h => closureTypeFields_ok hn hc h

/-! ### Open -/

mutual
/-- In the output each local variable and argument belongs to the lambda `lam` around it, and no
declaration of a local function or variable is left. Temporaries (`isSsa`) from desugaring have no
lambda and are left out. -/
def resolved (st : St) (lam : Nat) : Syn → Bool
  | .mk h a cs =>
    let b := (st.bindings[a.id - 1]?).getD default
    let lam := match cs with
      | .mk .lambdabindings a _ :: _ => a.id
      | _ => lam
    isQuoted (.mk h a []) ||
      (h != .functionDecl && h != .methodDefs && h != .local_ && h != .opaqueClosure &&
        (h != .bindingid || (b.kind != .local_ && b.kind != .argument) || b.isSsa || b.lambdaId == lam) && resolvedL st lam cs)
def resolvedL (st : St) (lam : Nat) : List Syn → Bool
  | [] => true
  | e :: es => resolved st lam e && resolvedL st lam es
end

/-- The passes `resolve_scopes` and `convert_closures`. -/
def Converts (env : Env) (init : St) (t : Syn) (mod : Nat) (ex : Syn) (st : St) (raw : Syn) (cs : CSt) : Prop :=
  (resolveScopes env t).run init = .ok (ex, st) ∧ convertRaw mod st ex = some (raw, cs)

def allResolved : Prop := ∀ env init t mod ex st raw cs, Converts env init t mod ex st raw cs →
    resolved cs.st 0 (flattenBlocks raw) = true

/-- `runsLikeReference` for each program that the two passes accept, with the blocks flattened. An
argument with a declared type is left out: see JuliaLang/julia commit 19e6743a78 of `next`. -/
def allRunLikeReference : Prop := ∀ env init t mod ex st raw cs, Converts env init t mod ex st raw cs →
    (∀ b ∈ st.bindings, b.kind = .argument → b.type = none) →
    ∀ oracle fuel o r, refRun fuel st (prepS ex) oracle = some (o, r) → Good o = true →
      ∃ fuel', runT fuel' cs (flattenBlocks raw) oracle = some r

mutual
/-- All forms in a tree have `p`. -/
def allHeads (p : H → Bool) : Syn → Bool
  | .mk h _ cs => p h && allHeadsL p cs
def allHeadsL (p : H → Bool) : List Syn → Bool
  | [] => true
  | e :: es => allHeads p e && allHeadsL p es
end

/-- In code without jumps the reference finds no wrong claim of the box analysis: each value that a
closure copies was assigned before, and the variable is not assigned later. -/
def noWrongClaim : Prop := ∀ env init t mod ex st raw cs, Converts env init t mod ex st raw cs →
    allHeads straightH t = true → ∀ oracle fuel r, refRun fuel st (prepS ex) oracle ≠ some (.bad, r)

/-! `() -> (local f; f(x) = 1; let c = 2; f() = c; end; 3)`: the closure `f` is made before `c` has a
value. Its type has a field for the `c` of the second method. -/
private abbrev nm (s : String) : Syn := leaf .identifier s
private abbrev hid (s : String) (layer : Nat) : Syn := .mk .identifier { str := s, layer, leaf := true, internal := true } []
private abbrev bl (cs : List Syn) : Syn := node .block cs
private def meth (f : Syn) (ft : Attr) (self : Nat) (args : List Syn) (tys : List Syn) (body : List Syn) : List Syn := [
  node .functionDecl [f],
  node .methodDefs [f, bl [], bl [node .method [f,
    node .call (leaf .core "svec" :: .mk .functionType ft [f] :: tys),
    node .lambda [bl (hid "#self#" self :: args), bl [], bl body]]]]]
private def early : Syn :=
  let f := nm "f"
  let anon := hid "#->#" 1
  bl [node .local_ [anon], bl (meth anon { layer := 1, internal := true } 2 [] [] [
    bl [node .local_ [f]],
    bl (meth f {} 3 [nm "x"] [leaf .core "Any"] [leaf .value "1"] ++ [node (.other "removable") [f]]),
    bl [node .assign [bindingEx 1, leaf .value "2"],
      node .scopeBlock [node .hardScope [], bl [node .local_ [nm "c"]], node .alwaysDefined [nm "c"],
        node .assign [nm "c", bindingEx 1],
        bl [bl (meth f {} 4 [] [] [nm "c"] ++ [node (.other "removable") [f]])]]],
    leaf .value "3"] ++ [node (.other "removable") [anon]])]
private def earlySt : St :=
  { bindings := [{ id := 1, name := "tmp", kind := .local_, isSsa := true, isInternal := true, isAlwaysDefined := true }],
    layers := List.replicate 5 (0, false) }

private def earlyBad : Bool :=
  match (resolveScopes { ctxLayer := 0, enableSoftScopes := false, defined := [] } early).run earlySt with
  | .ok (ex, st) => (convertRaw 0 st ex).isSome && (match refRun 60 st (prepS ex) [] with
    | some (.bad, _) => true
    | _ => false)
  | .error _ => false

theorem noWrongClaim_refuted : ¬ noWrongClaim := by
  intro h
  have e : earlyBad = true := by decide +kernel
  unfold earlyBad at e
  split at e
  · next ex st r =>
    rw [Bool.and_eq_true] at e
    obtain ⟨e1, e2⟩ := e
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 e1
    split at e2
    · next r' q => exact h _ _ early 0 ex st p.1 p.2 ⟨r, hp⟩ (by decide +kernel) [] 60 r' q
    · cases e2
  · cases e

open JuliaLean.Registry (Entry)

private def src : String := "JuliaLowering/src/closure_conversion.jl"
private def rules : String := "manual/variables-and-scoping.md and the docstring of convert_closures: a closure shares its captured variables with the enclosing scope"

private def assumed : String := "The evaluators run the trees before and after the pass, with calls of closures, a log, random choices, if, while, break, @label blocks, try/catch/else/finally, return, @isdefined and declared types. They leave out static parameters, opaque closures, @goto, splatting and methods that are added while the program runs. closure_behaviour.jl compares both with Julia."

/-- Registry entries of `JuliaLowering/src/closure_conversion.jl`. -/
def entries : List Entry := [
  { id := "closures-run-like-reference", juliaFile := src, juliaFns := ["convert_closures(ctx, ex)", "get_box_contents(ctx, var, box_ex)", "convert_assignment(ctx, ex)", "convert_local_function_decl(ctx, ex)", "closure_convert_lambda(ctx, ex)"],
    statement := "A program and what the pass returns for it give the same result, error and log, where the program runs with one cell per variable that all closures share. It holds for every pair that the checker `accepted` takes, and for every series of random choices, if the reference does not find a wrong claim of the box analysis.",
    source := rules, status := .proven, prop := ``runsLikeReference, thm := some ``runsLikeReference_proven,
    notes := "`accepted` compares the program with the output of the model before the final flattening of blocks, and returns the premises of the simulation theorem. closure_behaviour.jl --validate runs it on random programs. " ++ assumed },
  { id := "closures-undefined-throws", juliaFile := src, juliaFns := ["get_box_contents(ctx, var, box_ex)"],
    statement := "A read of a captured variable without a value throws UndefVarError with the name of the variable, in the function that has it and in a closure.",
    source := "docstring of UndefVarError", status := .proven, prop := ``undefinedThrows, thm := some ``undefinedThrows_proven,
    notes := assumed },
  { id := "closures-convert-once", juliaFile := src, juliaFns := ["convert_for_type_decl(ctx, srcref, ex, type, do_typeassert)", "convert_assignment(ctx, ex)"],
    statement := "An assignment to a captured or local variable with a declared type stores the value after one conversion to that type, or throws the error of the conversion. The right side is evaluated once.",
    source := "manual/types.md, Type Declarations", status := .proven, prop := ``convertedOnce, thm := some ``convertedOnce_proven,
    notes := "The declared type is one of a few types of Base, and the value is a number, a Bool, nothing or a function. " ++ assumed },
  { id := "closures-one-field-per-capture", juliaFile := src, juliaFns := ["closure_type_fields(ctx, srcref, closure_binds, is_opaque)"],
    statement := "Each captured variable has exactly one field in the closure type, or one type parameter if it is a static parameter of a closure that is not opaque. The fields have different names. The names, the variables and the flags for boxes have the same order, which is that of the arguments of new.",
    source := "invariant", status := .proven, prop := ``oneFieldEach, thm := some ``oneFieldEach_proven,
    notes := "Assumed: each binding has the number of its place, as new_binding gives it." },
  { id := "closures-all-resolved", juliaFile := src, juliaFns := ["convert_closures(ctx, ex)", "closure_convert_lambda(ctx, ex)"],
    statement := "In the output each local variable and argument belongs to the lambda around it, and no declaration of a local variable, local function or opaque closure is left.",
    source := "invariant", status := .todo, prop := ``allResolved,
    notes := "closure_conversion.jl checks this for every case that it runs, and found no exception. Open: a proof for all input trees, which may need a premise that the tree comes from desugaring." },
  { id := "closures-all-run-like-reference", juliaFile := src, juliaFns := ["convert_closures(ctx, ex)"],
    statement := "closures-run-like-reference for every program that the passes accept, and with the blocks flattened. Arguments with a declared type are left out.",
    source := rules, status := .todo, prop := ``allRunLikeReference,
    notes := "Missing: that the pass only returns trees that `accepted` takes, static parameters, opaque closures, and that flatten_blocks keeps what a tree does. All random programs of closure_behaviour.jl were accepted. " ++ assumed },
  { id := "closures-method-in-inner-scope", juliaFile := src, juliaFns := ["convert_local_function_decl(ctx, ex)", "is_boxed(binfo::BindingInfo)"],
    statement := "In code without loops, @goto and labeled blocks each variable that a closure copies has a value when the closure is made, and is not assigned later, in every run of the reference.",
    source := rules, status := .refuted, prop := ``noWrongClaim, thm := some ``noWrongClaim_refuted,
    issue := "#30417",
    notes := "local f; f(x) = 1; let c = 2; f() = c; end. The closure is made at the first method and copies c, which has no value yet. The part about later assignments is lowering-box-frozen-straight for the paths of one lambda. It is false with loops, @goto and break: lowering-box-loop-capture, lowering-box-goto-capture and lowering-box-break-value." }
]

end JuliaLean.Proofs.JuliaLowering.src.closure_conversion
