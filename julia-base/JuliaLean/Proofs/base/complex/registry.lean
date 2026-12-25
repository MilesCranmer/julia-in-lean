import JuliaLean.Proofs.base.complex.gaussian_power
import JuliaLean.Proofs.base.complex.arithmetic_laws
import JuliaLean.Proofs.base.complex.types_predicates_io
import JuliaLean.Proofs.base.complex.trig_hyperbolic
import JuliaLean.Proofs.base.complex.powers
import JuliaLean.Proofs.base.complex.exponential_logarithm
import JuliaLean.Proofs.base.complex.round_array_epsilon
import JuliaLean.Proofs.base.complex.muladd_exact
import JuliaLean.Proofs.base.complex.ieee.integer_arithmetic
import JuliaLean.Proofs.base.complex.ieee.binary64_predicates
import JuliaLean.Proofs.base.complex.ieee.small_float_division
import JuliaLean.Proofs.base.complex.ieee.integer_inverse
import JuliaLean.Proofs.base.complex.epsilon.normal_correction
import JuliaLean.Proofs.base.complex.ieee.modular_arithmetic
import JuliaLean.Proofs.base.complex.evaluation.recursive_mixed_arithmetic
import JuliaLean.Proofs.base.complex.evaluation.mixed_division
import JuliaLean.Proofs.base.complex.evaluation.formatting
import JuliaLean.Proofs.base.complex.evaluation.promoted_power
import JuliaLean.Proofs.base.complex.evaluation.scaled_squares
import JuliaLean.Proofs.base.complex.evaluation.inverse
import JuliaLean.Proofs.base.complex.evaluation.log1p
import JuliaLean.Proofs.base.complex.evaluation.complex_power
import JuliaLean.Proofs.base.complex.evaluation.sine_cosine
import JuliaLean.Proofs.base.complex.evaluation.hyperbolic_tangent
import JuliaLean.Proofs.base.complex.evaluation.primitive_effects_proofs
import JuliaLean.Proofs.base.complex.evaluation.arctanh_complete
import JuliaLean.Proofs.base.complex.evaluation.arccosine_complete
import JuliaLean.Proofs.base.complex.evaluation.scalar_division_complete
import JuliaLean.Proofs.base.complex.exponential_overflow
import JuliaLean.Proofs.base.complex.evaluation.analytic_effects_proofs
import JuliaLean.Reasonable

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000


namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.Float JuliaLean.Promotion
open JuliaLean.base.complex
open JuliaLean.base.complex.Models1Group19
open JuliaLean.base.complex.Models2Group9
open JuliaLean.Proofs.base.complex.Models1Group19
open JuliaLean.Reasonable
open JuliaLean.Derived.Topic10.Group1
open Scalar.ProofsBits Scalar.ProofMisc Scalar.IntSource

local instance {E State : Type} : Lean.Order.MonoBind (MixedM E State) :=
  Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := E)

/- Private helpers: Recursive mixed arithmetic. -/

private theorem ra_take_prefix {A : Type} (beforeLabels rest : List A) :
    (beforeLabels ++ rest).take beforeLabels.length = beforeLabels := by
  induction beforeLabels with
  | nil => rfl
  | cons a beforeLabels ih =>
    change a :: (beforeLabels ++ rest).take beforeLabels.length = a :: beforeLabels
    exact congrArg (List.cons a) ih

private theorem ra_chain_append {E S R : Type} {initial middle final : S}
    {first second : List (MixedReceipt E S R)}
    (hfirst : MixedStateChain initial middle first)
    (hsecond : MixedStateChain middle final second) :
    MixedStateChain initial final (first ++ second) := by
  induction first generalizing initial with
  | nil =>
    dsimp [MixedStateChain] at hfirst
    subst middle
    exact hsecond
  | cons call first ih =>
    exact ⟨hfirst.1, ih hfirst.2⟩

private structure RAReady {E S R : Type} (initial : S)
    (opening : List String) (bound : Nat) (world : MixedWorld E S Nat R) : Prop where
  beforeLabels : ∃ rest, world.history.map (fun call => call.label) = opening ++ rest
  calls : ∀ call ∈ world.history, call.arguments ∧ call.failure = none
  chain : MixedStateChain initial world.user world.history
  count : bound ≤ world.cache

private def RAError {E S R : Type} (initial : S) (opening : List String)
    (error : E) (world : MixedWorld E S Nat R) : Prop :=
  (∃ rest, (world.history.map (fun call => call.label)).take opening.length ++ rest = opening) ∧
  (∀ call ∈ world.history, call.arguments) ∧
  MixedStateChain initial world.user world.history ∧
  ∃ earlier last, world.history = earlier ++ [last] ∧
    (∀ call ∈ earlier, call.failure = none) ∧ last.failure = some error

private def RAReturned {E S R : Type} (value : R)
    (world : MixedWorld E S Nat R) : Prop :=
  ∃ earlier last, world.history = earlier ++ [last] ∧ last.returned = some value

private def RAPush {E S R : Type} (world : MixedWorld E S Nat R)
    (label : String) (arguments : Prop) (after : S)
    (failure : Option E) (returned : Option R) (count : Nat) : MixedWorld E S Nat R :=
  { user := after, cache := count
    history := world.history ++
      [{ label, arguments, before := world.user, after, failure, returned }] }

private theorem ra_ready_push {E S R : Type} {initial : S} {opening : List String}
    {bound : Nat} {world : MixedWorld E S Nat R}
    (ready : RAReady initial opening bound world) (label : String)
    (arguments : Prop) (hargs : arguments) (after : S) (returned : Option R) :
    RAReady initial opening bound
      (RAPush world label arguments after none returned (world.cache + 1)) := by
  constructor
  · obtain ⟨rest, hrest⟩ := ready.beforeLabels
    refine ⟨rest ++ [label], ?_⟩
    simpa [RAPush, List.map_append, hrest, List.append_assoc]
  · intro call hcall
    simp only [RAPush, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcall
    rcases hcall with hcall | rfl
    · exact ready.calls call hcall
    · exact ⟨hargs, rfl⟩
  · apply ra_chain_append ready.chain
    exact ⟨rfl, rfl⟩
  · exact Nat.le_trans ready.count (Nat.le_succ _)

private theorem ra_error_push {E S R : Type} {initial : S} {opening : List String}
    {bound : Nat} {world : MixedWorld E S Nat R}
    (ready : RAReady initial opening bound world) (label : String)
    (arguments : Prop) (hargs : arguments) (after : S) (error : E) :
    RAError initial opening error
      (RAPush world label arguments after (some error) none world.cache) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨rest, hrest⟩ := ready.beforeLabels
    refine ⟨[], ?_⟩
    simpa [RAPush, List.map_append, hrest, List.append_assoc] using
      ra_take_prefix opening (rest ++ [label])
  · intro call hcall
    simp only [RAPush, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcall
    rcases hcall with hcall | rfl
    · exact (ready.calls call hcall).1
    · exact hargs
  · apply ra_chain_append ready.chain
    exact ⟨rfl, rfl⟩
  · refine ⟨world.history, _, rfl, ?_, rfl⟩
    intro call hcall
    exact (ready.calls call hcall).2

private def RAWP {E S R A : Type} (initial : S) (opening : List String)
    (action : MixedObservedM E S Nat R A)
    (post : A → MixedWorld E S Nat R → Prop) (world : MixedWorld E S Nat R) : Prop :=
  ∀ output, action world = some output →
    match output.1 with
    | .ok value => post value output.2
    | .error error => RAError initial opening error output.2

private def RAKeeps {E S R A : Type} (initial : S) (opening : List String)
    (bound : Nat) (action : MixedObservedM E S Nat R A) : Prop :=
  ∀ world, RAReady initial opening bound world →
    RAWP initial opening action (fun _ final => RAReady initial opening bound final) world

private def RAFinishes {E S R : Type} (initial : S) (opening : List String)
    (bound : Nat) (action : MixedObservedM E S Nat R R) : Prop :=
  ∀ world, RAReady initial opening bound world →
    RAWP initial opening action
      (fun value final => RAReady initial opening bound final ∧ RAReturned value final) world

private theorem ra_bind_run {E S A B : Type} (action : MixedM E S A)
    (next : A → MixedM E S B) (state : S) :
    (action >>= next) state =
      match action state with
      | none => none
      | some (.error error, final) => some (.error error, final)
      | some (.ok value, final) => next value final := by
  cases h : action state with
  | none =>
    simp [bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run,
      ExceptT.pure, StateT.bind, StateT.pure, Option.bind, h]
  | some output =>
    obtain ⟨outcome, final⟩ := output
    cases outcome <;>
      simp [bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run,
        ExceptT.pure, StateT.bind, StateT.pure, Option.bind, h]

private theorem ra_wp_mono {E S R A : Type} {initial : S} {opening : List String}
    {action : MixedObservedM E S Nat R A} {world : MixedWorld E S Nat R}
    {first second : A → MixedWorld E S Nat R → Prop}
    (h : RAWP initial opening action first world)
    (next : ∀ value final, first value final → second value final) :
    RAWP initial opening action second world := by
  intro output hr
  obtain ⟨outcome, final⟩ := output
  cases outcome with
  | error error => exact h _ hr
  | ok value => exact next value final (h _ hr)

private theorem ra_wp_bind {E S R A B : Type} {initial : S} {opening : List String}
    {action : MixedObservedM E S Nat R A}
    {next : A → MixedObservedM E S Nat R B}
    {post : B → MixedWorld E S Nat R → Prop} {world : MixedWorld E S Nat R}
    (h : RAWP initial opening action
      (fun value final => RAWP initial opening (next value) post final) world) :
    RAWP initial opening (action >>= next) post world := by
  intro output hr
  rw [ra_bind_run] at hr
  cases ha : action world with
  | none => simp [ha] at hr
  | some result =>
    obtain ⟨outcome, final⟩ := result
    cases outcome with
    | error error =>
      simp only [ha, Option.some.injEq] at hr
      cases hr
      exact h _ ha
    | ok value =>
      exact (h _ ha) output (by simpa only [ha] using hr)

private theorem ra_keeps_bind {E S R A B : Type} {initial : S} {opening : List String}
    {bound : Nat} {action : MixedObservedM E S Nat R A}
    {next : A → MixedObservedM E S Nat R B}
    (first : RAKeeps initial opening bound action)
    (second : ∀ value, RAKeeps initial opening bound (next value)) :
    RAKeeps initial opening bound (action >>= next) := by
  intro world ready
  apply ra_wp_bind
  apply ra_wp_mono (first world ready)
  intro value final hfinal
  exact second value final hfinal

private theorem ra_finishes_bind {E S R A : Type} {initial : S} {opening : List String}
    {bound : Nat} {action : MixedObservedM E S Nat R A}
    {next : A → MixedObservedM E S Nat R R}
    (first : RAKeeps initial opening bound action)
    (second : ∀ value, RAFinishes initial opening bound (next value)) :
    RAFinishes initial opening bound (action >>= next) := by
  intro world ready
  apply ra_wp_bind
  apply ra_wp_mono (first world ready)
  intro value final hfinal
  exact second value final hfinal

private theorem ra_finishes_keeps {E S R : Type} {initial : S} {opening : List String}
    {bound : Nat} {action : MixedObservedM E S Nat R R}
    (h : RAFinishes initial opening bound action) :
    RAKeeps initial opening bound action := by
  intro world ready
  apply ra_wp_mono (h world ready)
  intro value final hfinal
  exact hfinal.1

private theorem ra_pure_keeps {E S R A : Type} (initial : S) (opening : List String)
    (bound : Nat) (value : A) :
    RAKeeps (E := E) (R := R) initial opening bound (pure value) := by
  intro world ready output hr
  have hout : (.ok value, world) = output := by
    simpa [pure, ExceptT.pure, ExceptT.mk, StateT.pure] using hr
  cases hout
  exact ready

private theorem ra_observe_keeps {E S R A : Type} (initial : S) (opening : List String)
    (bound : Nat) (label : String) (arguments : Nat → Prop)
    (returned : A → Option R) (action : MixedM E S A)
    (hargs : ∀ count, bound ≤ count → arguments count) :
    RAKeeps initial opening bound
      (MixedObserve (fun _ => label) arguments (fun count _ => count + 1) returned action) := by
  intro world ready output hr
  cases ha : action world.user with
  | none => simp [MixedObserve, ha] at hr
  | some result =>
    obtain ⟨outcome, after⟩ := result
    cases outcome with
    | error error =>
      have hout :
          (.error error, RAPush world label (arguments world.cache) after
            (some error) none world.cache) = output := by
        simpa [MixedObserve, ha, RAPush] using hr
      cases hout
      exact ra_error_push ready label _ (hargs _ ready.count) after error
    | ok value =>
      have hout :
          (.ok value, RAPush world label (arguments world.cache) after
            none (returned value) (world.cache + 1)) = output := by
        simpa [MixedObserve, ha, RAPush] using hr
      cases hout
      exact ra_ready_push ready label _ (hargs _ ready.count) after (returned value)

private theorem ra_call_keeps {E S R A : Type} (initial : S) (opening : List String)
    (bound : Nat) (label : String) (returned : A → Option R)
    (action : MixedM E S A) :
    RAKeeps initial opening bound (MixedRecursiveCall label returned action) := by
  exact ra_observe_keeps initial opening bound label (fun _ => True) returned action
    (fun _ _ => True.intro)

private theorem ra_call_finishes {E S R : Type} (initial : S) (opening : List String)
    (bound : Nat) (label : String) (action : MixedM E S R) :
    RAFinishes initial opening bound (MixedRecursiveCall label some action) := by
  intro world ready output hr
  cases ha : action world.user with
  | none => simp [MixedRecursiveCall, MixedObserve, ha] at hr
  | some result =>
    obtain ⟨outcome, after⟩ := result
    cases outcome with
    | error error =>
      have hout :
          (.error error, RAPush world label True after (some error) none world.cache) = output := by
        simpa [MixedRecursiveCall, MixedObserve, ha, RAPush] using hr
      cases hout
      exact ra_error_push ready label True True.intro after error
    | ok value =>
      have hout :
          (.ok value, RAPush world label True after none (some value) (world.cache + 1)) = output := by
        simpa [MixedRecursiveCall, MixedObserve, ha, RAPush] using hr
      cases hout
      exact ⟨ra_ready_push ready label True True.intro after (some value),
        world.history, _, rfl, rfl⟩

private theorem ra_finishes_admissible {E S R : Type} (initial : S)
    (opening : List String) (bound : Nat) :
    Lean.Order.admissible (RAFinishes (E := E) (R := R) initial opening bound) := by
  unfold RAFinishes RAWP
  exact Lean.Order.admissible_pi_apply _ (fun world =>
    Lean.Order.admissible_pi _ (fun ready =>
      Lean.Order.admissible_pi _ (fun output =>
        Lean.Order.Option.admissible_eq_some _ output)))

private theorem ra_observe_total {E S C R A : Type} (label : C → String)
    (arguments : C → Prop) (update : C → A → C) (returned : A → Option R)
    (action : MixedM E S A) (total : MixedTotal action) :
    MixedTotal (MixedObserve label arguments update returned action) := by
  intro world
  obtain ⟨⟨outcome, after⟩, hr⟩ := total world.user
  rw [MixedObserve, hr]
  exact ⟨_, rfl⟩

private theorem ra_call_total {E S R A : Type} (label : String)
    (returned : A → Option R) (action : MixedM E S A) (total : MixedTotal action) :
    MixedTotal (MixedRecursiveCall label returned action) := by
  exact ra_observe_total _ _ _ _ action total

private theorem ra_total_bind {E S A B : Type} {action : MixedM E S A}
    {next : A → MixedM E S B} (first : MixedTotal action)
    (second : ∀ value, MixedTotal (next value)) :
    MixedTotal (action >>= next) := by
  intro state
  obtain ⟨⟨outcome, after⟩, hr⟩ := first state
  cases outcome with
  | error error => exact ⟨(.error error, after), by simp only [ra_bind_run, hr]⟩
  | ok value =>
    obtain ⟨output, ho⟩ := second value after
    exact ⟨output, by simpa only [ra_bind_run, hr] using ho⟩

private theorem ra_audit {E S R : Type} (initial : S) (opening : List String)
    (bound : Nat) (finite : Prop) (action : MixedObservedM E S Nat R R)
    (terminates : finite → MixedTotal action)
    (safe : RAWP initial opening action
      (fun value final => RAReady initial opening bound final ∧ RAReturned value final)
      (MixedStart initial 0)) :
    MixedRecursiveAudit finite opening initial (action (MixedStart initial 0)) := by
  cases hr : action (MixedStart initial 0) with
  | none =>
    intro hfinite
    obtain ⟨output, hout⟩ := terminates hfinite (MixedStart initial 0)
    simp [hr] at hout
  | some output =>
    obtain ⟨outcome, final⟩ := output
    cases outcome with
    | error error => exact safe _ hr
    | ok value =>
      obtain ⟨ready, returned⟩ := safe _ hr
      exact ⟨ready.beforeLabels, ready.calls, ready.chain, returned⟩

private theorem ra_initial_real {E S R A : Type} (initial : S)
    (parts : ComponentOps (MixedM E S) A) (z : Complex A)
    (next : A → MixedObservedM E S Nat R R)
    (finish : ∀ value, RAFinishes initial ["real"] 1 (next value)) :
    RAWP initial ["real"]
      ((MixedRecursiveParts (Result := R) parts z "real" "imag" (some 0) none).real z >>= next)
      (fun value final => RAReady initial ["real"] 1 final ∧ RAReturned value final)
      (MixedStart initial 0) := by
  apply ra_wp_bind
  intro output hr
  cases ha : parts.real z initial with
  | none => simp [MixedRecursiveParts, MixedObserve, MixedStart, ha] at hr
  | some result =>
    obtain ⟨outcome, after⟩ := result
    cases outcome with
    | error error =>
      have hout :
          (.error error,
            RAPush (MixedStart initial 0) "real" (some (0 : Nat) = some 0 → z = z)
              after (some error) none 0) = output := by
        simpa [MixedRecursiveParts, MixedObserve, MixedStart, RAPush, ha] using hr
      cases hout
      refine ⟨⟨[], by simp [RAPush, MixedStart]⟩, ?_, ?_, ?_⟩
      · simp [RAPush, MixedStart]
      · exact ⟨rfl, rfl⟩
      · exact ⟨[], _, rfl, by simp, rfl⟩
    | ok value =>
      have hout :
          (.ok value,
            RAPush (MixedStart initial 0) "real" (some (0 : Nat) = some 0 → z = z)
              after none none 1) = output := by
        simpa [MixedRecursiveParts, MixedObserve, MixedStart, RAPush, ha] using hr
      cases hout
      apply finish value
      constructor
      · exact ⟨[], rfl⟩
      · simp [RAPush, MixedStart]
      · exact ⟨rfl, rfl⟩
      · exact Nat.le_refl 1

private theorem ra_real_keeps {E S R A : Type} (initial : S)
    (parts : ComponentOps (MixedM E S) A) (original z : Complex A) :
    RAKeeps initial ["real"] 1
      ((MixedRecursiveParts (Result := R) parts original "real" "imag" (some 0) none).real z) := by
  simp only [MixedRecursiveParts]
  apply ra_observe_keeps
  intro count hcount heq
  have hzero : count = 0 := (Option.some.inj heq).symm
  omega

private theorem ra_imag_keeps {E S R A : Type} (initial : S)
    (parts : ComponentOps (MixedM E S) A) (original z : Complex A) :
    RAKeeps initial ["real"] 1
      ((MixedRecursiveParts (Result := R) parts original "real" "imag" (some 0) none).imag z) := by
  simp only [MixedRecursiveParts]
  apply ra_observe_keeps
  intro count hcount heq
  cases heq

private theorem ra_real_total {E S R A : Type}
    (parts : ComponentOps (MixedM E S) A) (original z : Complex A)
    (total : MixedTotal (parts.real z)) :
    MixedTotal
      ((MixedRecursiveParts (Result := R) parts original "real" "imag" (some 0) none).real z) := by
  simp only [MixedRecursiveParts]
  exact ra_observe_total _ _ _ _ _ total

private theorem ra_imag_total {E S R A : Type}
    (parts : ComponentOps (MixedM E S) A) (original z : Complex A)
    (total : MixedTotal (parts.imag z)) :
    MixedTotal
      ((MixedRecursiveParts (Result := R) parts original "real" "imag" (some 0) none).imag z) := by
  simp only [MixedRecursiveParts]
  exact ra_observe_total _ _ _ _ _ total


private structure RAOpening {E S R : Type} (initial : S)
    (beforeLabels : List String) (world : MixedWorld E S Nat R) : Prop where
  labels : world.history.map (fun call => call.label) = beforeLabels
  calls : ∀ call ∈ world.history, call.arguments ∧ call.failure = none
  chain : MixedStateChain initial world.user world.history
  count : world.cache = beforeLabels.length

private theorem ra_take_at_least {A : Type} (xs : List A) (n : Nat)
    (h : xs.length ≤ n) : xs.take n = xs := by
  induction xs generalizing n with
  | nil => simp
  | cons a xs ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have htail : xs.length ≤ n := Nat.le_of_succ_le_succ h
      change a :: xs.take n = a :: xs
      exact congrArg (List.cons a) (ih n htail)

private theorem ra_opening_push {E S R : Type} {initial : S} {beforeLabels : List String}
    {world : MixedWorld E S Nat R} (phase : RAOpening initial beforeLabels world)
    (label : String) (arguments : Prop) (hargs : arguments) (after : S)
    (returned : Option R) :
    RAOpening initial (beforeLabels ++ [label])
      (RAPush world label arguments after none returned (world.cache + 1)) := by
  constructor
  · simp [RAPush, List.map_append, phase.labels]
  · intro call hcall
    simp only [RAPush, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcall
    rcases hcall with hcall | rfl
    · exact phase.calls call hcall
    · exact ⟨hargs, rfl⟩
  · apply ra_chain_append phase.chain
    exact ⟨rfl, rfl⟩
  · simp [RAPush, phase.count]

private theorem ra_opening_error_push {E S R : Type} {initial : S} {beforeLabels : List String}
    {world : MixedWorld E S Nat R} (phase : RAOpening initial beforeLabels world)
    (label : String) (suffix : List String) (arguments : Prop) (hargs : arguments)
    (after : S) (error : E) :
    RAError initial (beforeLabels ++ [label] ++ suffix) error
      (RAPush world label arguments after (some error) none world.cache) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨suffix, ?_⟩
    have htake : (beforeLabels ++ [label]).take (beforeLabels ++ [label] ++ suffix).length =
        beforeLabels ++ [label] := by
      apply ra_take_at_least
      simp
    simpa only [RAPush, List.map_append, List.map_cons, List.map_nil, phase.labels] using
      congrArg (fun labels => labels ++ suffix) htake
  · intro call hcall
    simp only [RAPush, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcall
    rcases hcall with hcall | rfl
    · exact (phase.calls call hcall).1
    · exact hargs
  · apply ra_chain_append phase.chain
    exact ⟨rfl, rfl⟩
  · refine ⟨world.history, _, rfl, ?_, rfl⟩
    intro call hcall
    exact (phase.calls call hcall).2

private theorem ra_opening_ready {E S R : Type} {initial : S} {opening : List String}
    {world : MixedWorld E S Nat R} (phase : RAOpening initial opening world) :
    RAReady initial opening opening.length world := by
  refine ⟨⟨[], ?_⟩, phase.calls, phase.chain, ?_⟩
  · simpa using phase.labels
  · simp [phase.count]

private theorem ra_opening_start {E S R : Type} (initial : S) :
    RAOpening (E := E) (R := R) initial [] (MixedStart initial 0) := by
  exact ⟨rfl, by simp [MixedStart], rfl, rfl⟩

private theorem ra_opening_bind {E S R A B : Type} {initial : S}
    {beforeLabels : List String} {world : MixedWorld E S Nat R}
    {label : String} (suffix : List String) {arguments : Nat → Prop}
    {returned : A → Option R} {action : MixedM E S A}
    {next : A → MixedObservedM E S Nat R B}
    {post : B → MixedWorld E S Nat R → Prop}
    (phase : RAOpening initial beforeLabels world) (hargs : arguments world.cache)
    (nextStep : ∀ value final, RAOpening initial (beforeLabels ++ [label]) final →
      RAWP initial (beforeLabels ++ [label] ++ suffix) (next value) post final) :
    RAWP initial (beforeLabels ++ [label] ++ suffix)
      (MixedObserve (fun _ => label) arguments (fun count _ => count + 1)
        returned action >>= next) post world := by
  apply ra_wp_bind
  intro output hr
  cases ha : action world.user with
  | none => simp [MixedObserve, ha] at hr
  | some result =>
    obtain ⟨outcome, after⟩ := result
    cases outcome with
    | error error =>
      have hout :
          (.error error, RAPush world label (arguments world.cache) after
            (some error) none world.cache) = output := by
        simpa [MixedObserve, RAPush, ha] using hr
      cases hout
      exact ra_opening_error_push phase label suffix _ hargs after error
    | ok value =>
      have hout :
          (.ok value, RAPush world label (arguments world.cache) after
            none (returned value) (world.cache + 1)) = output := by
        simpa [MixedObserve, RAPush, ha] using hr
      cases hout
      exact nextStep value _ (ra_opening_push phase label _ hargs after (returned value))

private theorem ra_index_keeps {E S R A B : Type} (initial : S)
    (opening : List String) (bound index : Nat) (beforeBound : index < bound)
    (label : String) (original value : B) (action : MixedM E S A) :
    RAKeeps initial opening bound
      (MixedObserve (fun _ => label) (fun count => some index = some count → value = original)
        (fun count _ => count + 1) (fun _ => (none : Option R)) action) := by
  apply ra_observe_keeps
  intro count hcount heq
  have heq' := Option.some.inj heq
  omega

private theorem ra_unindexed_keeps {E S R A B : Type} (initial : S)
    (opening : List String) (bound : Nat) (label : String)
    (original value : B) (action : MixedM E S A) :
    RAKeeps initial opening bound
      (MixedObserve (fun _ => label) (fun count => (none : Option Nat) = some count → value = original)
        (fun count _ => count + 1) (fun _ => (none : Option R)) action) := by
  apply ra_observe_keeps
  intro count hcount heq
  cases heq

private theorem ra_initial_two {E S R A B : Type} (initial : S)
    (partsA : ComponentOps (MixedM E S) A) (partsB : ComponentOps (MixedM E S) B)
    (z : Complex A) (w : Complex B) (next : A → B → MixedObservedM E S Nat R R)
    (finish : ∀ a b, RAFinishes initial ["z.real", "w.real"] 2 (next a b)) :
    RAWP initial ["z.real", "w.real"]
      (do
        let a ← (MixedRecursiveParts (Result := R) partsA z "z.real" "z.imag" (some 0) none).real z
        let b ← (MixedRecursiveParts (Result := R) partsB w "w.real" "w.imag" (some 1) none).real w
        next a b)
      (fun value final => RAReady initial ["z.real", "w.real"] 2 final ∧ RAReturned value final)
      (MixedStart initial 0) := by
  simp only [MixedRecursiveParts]
  apply ra_opening_bind (beforeLabels := []) (label := "z.real") ["w.real"] (ra_opening_start initial)
  · intro h
    exact True.intro
  · intro a first phase
    apply ra_opening_bind (beforeLabels := ["z.real"]) (label := "w.real") [] phase
    · intro h
      exact True.intro
    · intro b final phase
      exact finish a b final (ra_opening_ready phase)

private theorem ra_initial_four {E S R A B : Type} (initial : S)
    (partsA : ComponentOps (MixedM E S) A) (partsB : ComponentOps (MixedM E S) B)
    (z : Complex A) (w : Complex B) (next : A → B → A → B → MixedObservedM E S Nat R R)
    (finish : ∀ zr wr zi wi,
      RAFinishes initial ["z.real", "w.real", "z.imag", "w.imag"] 4 (next zr wr zi wi)) :
    RAWP initial ["z.real", "w.real", "z.imag", "w.imag"]
      (do
        let zr ← (MixedRecursiveParts (Result := R) partsA z "z.real" "z.imag" (some 0) (some 2)).real z
        let wr ← (MixedRecursiveParts (Result := R) partsB w "w.real" "w.imag" (some 1) (some 3)).real w
        let zi ← (MixedRecursiveParts (Result := R) partsA z "z.real" "z.imag" (some 0) (some 2)).imag z
        let wi ← (MixedRecursiveParts (Result := R) partsB w "w.real" "w.imag" (some 1) (some 3)).imag w
        next zr wr zi wi)
      (fun value final => RAReady initial ["z.real", "w.real", "z.imag", "w.imag"] 4 final ∧
        RAReturned value final) (MixedStart initial 0) := by
  simp only [MixedRecursiveParts]
  apply ra_opening_bind (beforeLabels := []) (label := "z.real") ["w.real", "z.imag", "w.imag"] (ra_opening_start initial)
  · intro h
    exact True.intro
  · intro zr first phase
    apply ra_opening_bind (beforeLabels := ["z.real"]) (label := "w.real") ["z.imag", "w.imag"] phase
    · intro h
      exact True.intro
    · intro wr second phase
      apply ra_opening_bind (beforeLabels := ["z.real", "w.real"]) (label := "z.imag") ["w.imag"] phase
      · intro h
        exact True.intro
      · intro zi third phase
        apply ra_opening_bind (beforeLabels := ["z.real", "w.real", "z.imag"]) (label := "w.imag") [] phase
        · intro h
          exact True.intro
        · intro wi final phase
          exact finish zr wr zi wi final (ra_opening_ready phase)

private theorem ra_addBoolComplex_safe {E S A R Result : Type} (initial : S)
    (opening : List String) (bound : Nat)
    (ops : ScalarLeftOps (MixedObservedM E S Nat Result) Bool A R Result)
    (self : SelfDispatch (Bool × A) (Bool × Complex A) Result R)
    (parts : ComponentOps (MixedObservedM E S Nat Result) A)
    (hoperation : ∀ a b, RAKeeps initial opening bound (ops.operation a b))
    (hconstruct : ∀ a b, RAFinishes initial opening bound (ops.construct a b))
    (hreal : ∀ z, RAKeeps initial opening bound (parts.real z))
    (himag : ∀ z, RAKeeps initial opening bound (parts.imag z)) :
    ∀ (x : Bool) (z : Complex A), RAFinishes initial opening bound
      (addBoolComplexRecursive ops self x z parts) := by
  apply addBoolComplexRecursive.fixpoint_induct
    (ops := ops) (self := self) (parts := parts)
    (motive := fun recurse => ∀ (x : Bool) (z : Complex A), RAFinishes initial opening bound (recurse x z))
  · exact Lean.Order.admissible_pi_apply _ (fun x =>
      Lean.Order.admissible_pi_apply _ (fun z =>
        ra_finishes_admissible initial opening bound))
  · intro recurse ih x z
    unfold addBoolComplex
    dsimp only
    apply ra_finishes_bind (hreal z)
    intro real
    apply ra_finishes_bind
    · split
      · exact (hoperation x real)
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (ih _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro r
    apply ra_finishes_bind (himag z)
    intro imag
    exact hconstruct r imag

private theorem ra_addBoolComplex_total {E S A R Result : Type}
    (ops : ScalarLeftOps (MixedObservedM E S Nat Result) Bool A R Result)
    (self : SelfDispatch (Bool × A) (Bool × Complex A) Result R)
    (parts : ComponentOps (MixedObservedM E S Nat Result) A)
    (noInherited : MixedNoInherited self)
    (hoperation : ∀ a b, MixedTotal (ops.operation a b))
    (hconstruct : ∀ a b, MixedTotal (ops.construct a b))
    (hreal : ∀ z, MixedTotal (parts.real z))
    (himag : ∀ z, MixedTotal (parts.imag z))
    (x : Bool) (z : Complex A) :
    MixedTotal (addBoolComplexRecursive ops self x z parts) := by
  rw [addBoolComplexRecursive.eq_def]
  unfold addBoolComplex
  dsimp only
  change ∀ arguments, self.classify arguments = .selectedOther at noInherited
  simp only [noInherited]
  apply ra_total_bind (hreal z)
  intro real
  apply ra_total_bind (hoperation x real)
  intro r
  apply ra_total_bind (himag z)
  intro imag
  exact hconstruct r imag

private theorem ra_addComplexBool_safe {E S A R Result : Type} (initial : S)
    (opening : List String) (bound : Nat)
    (ops : ScalarRightOps (MixedObservedM E S Nat Result) A Bool R Result)
    (self : SelfDispatch (A × Bool) (Complex A × Bool) Result R)
    (parts : ComponentOps (MixedObservedM E S Nat Result) A)
    (hoperation : ∀ a b, RAKeeps initial opening bound (ops.operation a b))
    (hconstruct : ∀ a b, RAFinishes initial opening bound (ops.construct a b))
    (hreal : ∀ z, RAKeeps initial opening bound (parts.real z))
    (himag : ∀ z, RAKeeps initial opening bound (parts.imag z)) :
    ∀ (z : Complex A) (x : Bool), RAFinishes initial opening bound
      (addComplexBoolRecursive ops self z x parts) := by
  apply addComplexBoolRecursive.fixpoint_induct
    (ops := ops) (self := self) (parts := parts)
    (motive := fun recurse => ∀ (z : Complex A) (x : Bool), RAFinishes initial opening bound (recurse z x))
  · exact Lean.Order.admissible_pi_apply _ (fun z =>
      Lean.Order.admissible_pi_apply _ (fun x =>
        ra_finishes_admissible initial opening bound))
  · intro recurse ih z x
    unfold addComplexBool
    dsimp only
    apply ra_finishes_bind (hreal z)
    intro real
    apply ra_finishes_bind
    · split
      · exact (hoperation real x)
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (ih _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro r
    apply ra_finishes_bind (himag z)
    intro imag
    exact hconstruct r imag

private theorem ra_addComplexBool_total {E S A R Result : Type}
    (ops : ScalarRightOps (MixedObservedM E S Nat Result) A Bool R Result)
    (self : SelfDispatch (A × Bool) (Complex A × Bool) Result R)
    (parts : ComponentOps (MixedObservedM E S Nat Result) A)
    (noInherited : MixedNoInherited self)
    (hoperation : ∀ a b, MixedTotal (ops.operation a b))
    (hconstruct : ∀ a b, MixedTotal (ops.construct a b))
    (hreal : ∀ z, MixedTotal (parts.real z))
    (himag : ∀ z, MixedTotal (parts.imag z))
    (z : Complex A) (x : Bool) :
    MixedTotal (addComplexBoolRecursive ops self z x parts) := by
  rw [addComplexBoolRecursive.eq_def]
  unfold addComplexBool
  dsimp only
  change ∀ arguments, self.classify arguments = .selectedOther at noInherited
  simp only [noInherited]
  apply ra_total_bind (hreal z)
  intro real
  apply ra_total_bind (hoperation real x)
  intro r
  apply ra_total_bind (himag z)
  intro imag
  exact hconstruct r imag

private theorem ra_subtractBoolComplex_safe {E S A R I Result : Type} (initial : S)
    (opening : List String) (bound : Nat)
    (ops : BoolSubtractOps (MixedObservedM E S Nat Result) A R I Result)
    (self : SelfDispatch (Bool × A) (Bool × Complex A) Result R)
    (parts : ComponentOps (MixedObservedM E S Nat Result) A)
    (hsubtract : ∀ a b, RAKeeps initial opening bound (ops.subtract a b))
    (hnegate : ∀ a, RAKeeps initial opening bound (ops.negate a))
    (hconstruct : ∀ a b, RAFinishes initial opening bound (ops.construct a b))
    (hreal : ∀ z, RAKeeps initial opening bound (parts.real z))
    (himag : ∀ z, RAKeeps initial opening bound (parts.imag z)) :
    ∀ (x : Bool) (z : Complex A), RAFinishes initial opening bound
      (subtractBoolComplexRecursive ops self x z parts) := by
  apply subtractBoolComplexRecursive.fixpoint_induct
    (ops := ops) (self := self) (parts := parts)
    (motive := fun recurse => ∀ (x : Bool) (z : Complex A), RAFinishes initial opening bound (recurse x z))
  · exact Lean.Order.admissible_pi_apply _ (fun x =>
      Lean.Order.admissible_pi_apply _ (fun z =>
        ra_finishes_admissible initial opening bound))
  · intro recurse ih x z
    unfold subtractBoolComplex
    dsimp only
    apply ra_finishes_bind (hreal z)
    intro real
    apply ra_finishes_bind
    · split
      · exact (hsubtract x real)
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (ih _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro r
    apply ra_finishes_bind (himag z)
    intro imag
    apply ra_finishes_bind (hnegate imag)
    intro i
    exact hconstruct r i

private theorem ra_subtractBoolComplex_total {E S A R I Result : Type}
    (ops : BoolSubtractOps (MixedObservedM E S Nat Result) A R I Result)
    (self : SelfDispatch (Bool × A) (Bool × Complex A) Result R)
    (parts : ComponentOps (MixedObservedM E S Nat Result) A)
    (noInherited : MixedNoInherited self)
    (hsubtract : ∀ a b, MixedTotal (ops.subtract a b))
    (hnegate : ∀ a, MixedTotal (ops.negate a))
    (hconstruct : ∀ a b, MixedTotal (ops.construct a b))
    (hreal : ∀ z, MixedTotal (parts.real z))
    (himag : ∀ z, MixedTotal (parts.imag z))
    (x : Bool) (z : Complex A) :
    MixedTotal (subtractBoolComplexRecursive ops self x z parts) := by
  rw [subtractBoolComplexRecursive.eq_def]
  unfold subtractBoolComplex
  dsimp only
  change ∀ arguments, self.classify arguments = .selectedOther at noInherited
  simp only [noInherited]
  apply ra_total_bind (hreal z)
  intro real
  apply ra_total_bind (hsubtract x real)
  intro r
  apply ra_total_bind (himag z)
  intro imag
  apply ra_total_bind (hnegate imag)
  intro i
  exact hconstruct r i

private theorem ra_subtractComplexBool_safe {E S A R Result : Type} (initial : S)
    (opening : List String) (bound : Nat)
    (ops : ScalarRightOps (MixedObservedM E S Nat Result) A Bool R Result)
    (self : SelfDispatch (A × Bool) (Complex A × Bool) Result R)
    (parts : ComponentOps (MixedObservedM E S Nat Result) A)
    (hoperation : ∀ a b, RAKeeps initial opening bound (ops.operation a b))
    (hconstruct : ∀ a b, RAFinishes initial opening bound (ops.construct a b))
    (hreal : ∀ z, RAKeeps initial opening bound (parts.real z))
    (himag : ∀ z, RAKeeps initial opening bound (parts.imag z)) :
    ∀ (z : Complex A) (x : Bool), RAFinishes initial opening bound
      (subtractComplexBoolRecursive ops self z x parts) := by
  apply subtractComplexBoolRecursive.fixpoint_induct
    (ops := ops) (self := self) (parts := parts)
    (motive := fun recurse => ∀ (z : Complex A) (x : Bool), RAFinishes initial opening bound (recurse z x))
  · exact Lean.Order.admissible_pi_apply _ (fun z =>
      Lean.Order.admissible_pi_apply _ (fun x =>
        ra_finishes_admissible initial opening bound))
  · intro recurse ih z x
    unfold subtractComplexBool
    dsimp only
    apply ra_finishes_bind (hreal z)
    intro real
    apply ra_finishes_bind
    · split
      · exact (hoperation real x)
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (ih _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro r
    apply ra_finishes_bind (himag z)
    intro imag
    exact hconstruct r imag

private theorem ra_subtractComplexBool_total {E S A R Result : Type}
    (ops : ScalarRightOps (MixedObservedM E S Nat Result) A Bool R Result)
    (self : SelfDispatch (A × Bool) (Complex A × Bool) Result R)
    (parts : ComponentOps (MixedObservedM E S Nat Result) A)
    (noInherited : MixedNoInherited self)
    (hoperation : ∀ a b, MixedTotal (ops.operation a b))
    (hconstruct : ∀ a b, MixedTotal (ops.construct a b))
    (hreal : ∀ z, MixedTotal (parts.real z))
    (himag : ∀ z, MixedTotal (parts.imag z))
    (z : Complex A) (x : Bool) :
    MixedTotal (subtractComplexBoolRecursive ops self z x parts) := by
  rw [subtractComplexBoolRecursive.eq_def]
  unfold subtractComplexBool
  dsimp only
  change ∀ arguments, self.classify arguments = .selectedOther at noInherited
  simp only [noInherited]
  apply ra_total_bind (hreal z)
  intro real
  apply ra_total_bind (hoperation real x)
  intro r
  apply ra_total_bind (himag z)
  intro imag
  exact hconstruct r imag

private theorem ra_multiplyComplexBool_safe {E S A Product Result : Type} (initial : S)
    (opening : List String) (bound : Nat)
    (ops : ScaleRightOps (MixedObservedM E S Nat Result) A Bool Product Result)
    (self : SelfDispatch (A × Bool) (Complex A × Bool) Result Product)
    (parts : ComponentOps (MixedObservedM E S Nat Result) A)
    (hoperation : ∀ a b, RAKeeps initial opening bound (ops.operation a b))
    (hconstruct : ∀ a b, RAFinishes initial opening bound (ops.construct a b))
    (hreal : ∀ z, RAKeeps initial opening bound (parts.real z))
    (himag : ∀ z, RAKeeps initial opening bound (parts.imag z)) :
    ∀ (z : Complex A) (x : Bool), RAFinishes initial opening bound
      (multiplyComplexBoolRecursive ops self z x parts) := by
  apply multiplyComplexBoolRecursive.fixpoint_induct
    (ops := ops) (self := self) (parts := parts)
    (motive := fun recurse => ∀ (z : Complex A) (x : Bool), RAFinishes initial opening bound (recurse z x))
  · exact Lean.Order.admissible_pi_apply _ (fun z =>
      Lean.Order.admissible_pi_apply _ (fun x =>
        ra_finishes_admissible initial opening bound))
  · intro recurse ih z x
    unfold multiplyComplexBool
    dsimp only
    apply ra_finishes_bind (hreal z)
    intro real
    apply ra_finishes_bind
    · split
      · exact (hoperation real x)
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (ih _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro r
    apply ra_finishes_bind (himag z)
    intro imag
    apply ra_finishes_bind
    · split
      · exact (hoperation imag x)
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (ih _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro i
    exact hconstruct r i

private theorem ra_multiplyComplexBool_total {E S A Product Result : Type}
    (ops : ScaleRightOps (MixedObservedM E S Nat Result) A Bool Product Result)
    (self : SelfDispatch (A × Bool) (Complex A × Bool) Result Product)
    (parts : ComponentOps (MixedObservedM E S Nat Result) A)
    (noInherited : MixedNoInherited self)
    (hoperation : ∀ a b, MixedTotal (ops.operation a b))
    (hconstruct : ∀ a b, MixedTotal (ops.construct a b))
    (hreal : ∀ z, MixedTotal (parts.real z))
    (himag : ∀ z, MixedTotal (parts.imag z))
    (z : Complex A) (x : Bool) :
    MixedTotal (multiplyComplexBoolRecursive ops self z x parts) := by
  rw [multiplyComplexBoolRecursive.eq_def]
  unfold multiplyComplexBool
  dsimp only
  change ∀ arguments, self.classify arguments = .selectedOther at noInherited
  simp only [noInherited]
  apply ra_total_bind (hreal z)
  intro real
  apply ra_total_bind (hoperation real x)
  intro r
  apply ra_total_bind (himag z)
  intro imag
  apply ra_total_bind (hoperation imag x)
  intro i
  exact hconstruct r i

private theorem ra_addRealComplex_safe {E S Scalar A R Result : Type} (initial : S)
    (opening : List String) (bound : Nat)
    (ops : ScalarLeftOps (MixedObservedM E S Nat Result) Scalar A R Result)
    (self : SelfDispatch (Scalar × A) (Scalar × Complex A) Result R)
    (parts : ComponentOps (MixedObservedM E S Nat Result) A)
    (hoperation : ∀ a b, RAKeeps initial opening bound (ops.operation a b))
    (hconstruct : ∀ a b, RAFinishes initial opening bound (ops.construct a b))
    (hreal : ∀ z, RAKeeps initial opening bound (parts.real z))
    (himag : ∀ z, RAKeeps initial opening bound (parts.imag z)) :
    ∀ (x : Scalar) (z : Complex A), RAFinishes initial opening bound
      (addRealComplexRecursive ops self x z parts) := by
  apply addRealComplexRecursive.fixpoint_induct
    (ops := ops) (self := self) (parts := parts)
    (motive := fun recurse => ∀ (x : Scalar) (z : Complex A), RAFinishes initial opening bound (recurse x z))
  · exact Lean.Order.admissible_pi_apply _ (fun x =>
      Lean.Order.admissible_pi_apply _ (fun z =>
        ra_finishes_admissible initial opening bound))
  · intro recurse ih x z
    unfold addRealComplex
    dsimp only
    apply ra_finishes_bind (hreal z)
    intro real
    apply ra_finishes_bind
    · split
      · exact (hoperation x real)
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (ih _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro r
    apply ra_finishes_bind (himag z)
    intro imag
    exact hconstruct r imag

private theorem ra_addRealComplex_total {E S Scalar A R Result : Type}
    (ops : ScalarLeftOps (MixedObservedM E S Nat Result) Scalar A R Result)
    (self : SelfDispatch (Scalar × A) (Scalar × Complex A) Result R)
    (parts : ComponentOps (MixedObservedM E S Nat Result) A)
    (noInherited : MixedNoInherited self)
    (hoperation : ∀ a b, MixedTotal (ops.operation a b))
    (hconstruct : ∀ a b, MixedTotal (ops.construct a b))
    (hreal : ∀ z, MixedTotal (parts.real z))
    (himag : ∀ z, MixedTotal (parts.imag z))
    (x : Scalar) (z : Complex A) :
    MixedTotal (addRealComplexRecursive ops self x z parts) := by
  rw [addRealComplexRecursive.eq_def]
  unfold addRealComplex
  dsimp only
  change ∀ arguments, self.classify arguments = .selectedOther at noInherited
  simp only [noInherited]
  apply ra_total_bind (hreal z)
  intro real
  apply ra_total_bind (hoperation x real)
  intro r
  apply ra_total_bind (himag z)
  intro imag
  exact hconstruct r imag

private theorem ra_subtractRealComplex_safe {E S Scalar A Difference Converted Negative Result : Type} (initial : S)
    (opening : List String) (bound : Nat)
    (ops : RealSubtractOps (MixedObservedM E S Nat Result) Scalar A Difference Converted Negative Result)
    (self : SelfDispatch (Scalar × A) (Scalar × Complex A) Result Difference)
    (parts : ComponentOps (MixedObservedM E S Nat Result) A)
    (hsubtract : ∀ a b, RAKeeps initial opening bound (ops.subtract a b))
    (hoftype : ∀ a b, RAKeeps initial opening bound (ops.oftype a b))
    (hnegate : ∀ a, RAKeeps initial opening bound (ops.negate a))
    (hconstruct : ∀ a b, RAFinishes initial opening bound (ops.construct a b))
    (hreal : ∀ z, RAKeeps initial opening bound (parts.real z))
    (himag : ∀ z, RAKeeps initial opening bound (parts.imag z)) :
    ∀ (x : Scalar) (z : Complex A), RAFinishes initial opening bound
      (subtractRealComplexRecursive ops self x z parts) := by
  apply subtractRealComplexRecursive.fixpoint_induct
    (ops := ops) (self := self) (parts := parts)
    (motive := fun recurse => ∀ (x : Scalar) (z : Complex A), RAFinishes initial opening bound (recurse x z))
  · exact Lean.Order.admissible_pi_apply _ (fun x =>
      Lean.Order.admissible_pi_apply _ (fun z =>
        ra_finishes_admissible initial opening bound))
  · intro recurse ih x z
    unfold subtractRealComplex
    dsimp only
    apply ra_finishes_bind (hreal z)
    intro real
    apply ra_finishes_bind
    · split
      · exact (hsubtract x real)
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (ih _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro r
    apply ra_finishes_bind (himag z)
    intro imag
    apply ra_finishes_bind (hoftype r imag)
    intro converted
    apply ra_finishes_bind (hnegate converted)
    intro i
    exact hconstruct r i

private theorem ra_subtractRealComplex_total {E S Scalar A Difference Converted Negative Result : Type}
    (ops : RealSubtractOps (MixedObservedM E S Nat Result) Scalar A Difference Converted Negative Result)
    (self : SelfDispatch (Scalar × A) (Scalar × Complex A) Result Difference)
    (parts : ComponentOps (MixedObservedM E S Nat Result) A)
    (noInherited : MixedNoInherited self)
    (hsubtract : ∀ a b, MixedTotal (ops.subtract a b))
    (hoftype : ∀ a b, MixedTotal (ops.oftype a b))
    (hnegate : ∀ a, MixedTotal (ops.negate a))
    (hconstruct : ∀ a b, MixedTotal (ops.construct a b))
    (hreal : ∀ z, MixedTotal (parts.real z))
    (himag : ∀ z, MixedTotal (parts.imag z))
    (x : Scalar) (z : Complex A) :
    MixedTotal (subtractRealComplexRecursive ops self x z parts) := by
  rw [subtractRealComplexRecursive.eq_def]
  unfold subtractRealComplex
  dsimp only
  change ∀ arguments, self.classify arguments = .selectedOther at noInherited
  simp only [noInherited]
  apply ra_total_bind (hreal z)
  intro real
  apply ra_total_bind (hsubtract x real)
  intro r
  apply ra_total_bind (himag z)
  intro imag
  apply ra_total_bind (hoftype r imag)
  intro converted
  apply ra_total_bind (hnegate converted)
  intro i
  exact hconstruct r i

private theorem ra_subtractComplexReal_safe {E S A Scalar R Result : Type} (initial : S)
    (opening : List String) (bound : Nat)
    (ops : ScalarRightOps (MixedObservedM E S Nat Result) A Scalar R Result)
    (self : SelfDispatch (A × Scalar) (Complex A × Scalar) Result R)
    (parts : ComponentOps (MixedObservedM E S Nat Result) A)
    (hoperation : ∀ a b, RAKeeps initial opening bound (ops.operation a b))
    (hconstruct : ∀ a b, RAFinishes initial opening bound (ops.construct a b))
    (hreal : ∀ z, RAKeeps initial opening bound (parts.real z))
    (himag : ∀ z, RAKeeps initial opening bound (parts.imag z)) :
    ∀ (z : Complex A) (x : Scalar), RAFinishes initial opening bound
      (subtractComplexRealRecursive ops self z x parts) := by
  apply subtractComplexRealRecursive.fixpoint_induct
    (ops := ops) (self := self) (parts := parts)
    (motive := fun recurse => ∀ (z : Complex A) (x : Scalar), RAFinishes initial opening bound (recurse z x))
  · exact Lean.Order.admissible_pi_apply _ (fun z =>
      Lean.Order.admissible_pi_apply _ (fun x =>
        ra_finishes_admissible initial opening bound))
  · intro recurse ih z x
    unfold subtractComplexReal
    dsimp only
    apply ra_finishes_bind (hreal z)
    intro real
    apply ra_finishes_bind
    · split
      · exact (hoperation real x)
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (ih _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro r
    apply ra_finishes_bind (himag z)
    intro imag
    exact hconstruct r imag

private theorem ra_subtractComplexReal_total {E S A Scalar R Result : Type}
    (ops : ScalarRightOps (MixedObservedM E S Nat Result) A Scalar R Result)
    (self : SelfDispatch (A × Scalar) (Complex A × Scalar) Result R)
    (parts : ComponentOps (MixedObservedM E S Nat Result) A)
    (noInherited : MixedNoInherited self)
    (hoperation : ∀ a b, MixedTotal (ops.operation a b))
    (hconstruct : ∀ a b, MixedTotal (ops.construct a b))
    (hreal : ∀ z, MixedTotal (parts.real z))
    (himag : ∀ z, MixedTotal (parts.imag z))
    (z : Complex A) (x : Scalar) :
    MixedTotal (subtractComplexRealRecursive ops self z x parts) := by
  rw [subtractComplexRealRecursive.eq_def]
  unfold subtractComplexReal
  dsimp only
  change ∀ arguments, self.classify arguments = .selectedOther at noInherited
  simp only [noInherited]
  apply ra_total_bind (hreal z)
  intro real
  apply ra_total_bind (hoperation real x)
  intro r
  apply ra_total_bind (himag z)
  intro imag
  exact hconstruct r imag

private theorem ra_multiplyRealComplex_safe {E S Scalar A Product Result : Type} (initial : S)
    (opening : List String) (bound : Nat)
    (ops : ScaleLeftOps (MixedObservedM E S Nat Result) Scalar A Product Result)
    (self : SelfDispatch (Scalar × A) (Scalar × Complex A) Result Product)
    (parts : ComponentOps (MixedObservedM E S Nat Result) A)
    (hoperation : ∀ a b, RAKeeps initial opening bound (ops.operation a b))
    (hconstruct : ∀ a b, RAFinishes initial opening bound (ops.construct a b))
    (hreal : ∀ z, RAKeeps initial opening bound (parts.real z))
    (himag : ∀ z, RAKeeps initial opening bound (parts.imag z)) :
    ∀ (x : Scalar) (z : Complex A), RAFinishes initial opening bound
      (multiplyRealComplexRecursive ops self x z parts) := by
  apply multiplyRealComplexRecursive.fixpoint_induct
    (ops := ops) (self := self) (parts := parts)
    (motive := fun recurse => ∀ (x : Scalar) (z : Complex A), RAFinishes initial opening bound (recurse x z))
  · exact Lean.Order.admissible_pi_apply _ (fun x =>
      Lean.Order.admissible_pi_apply _ (fun z =>
        ra_finishes_admissible initial opening bound))
  · intro recurse ih x z
    unfold multiplyRealComplex
    dsimp only
    apply ra_finishes_bind (hreal z)
    intro real
    apply ra_finishes_bind
    · split
      · exact (hoperation x real)
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (ih _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro r
    apply ra_finishes_bind (himag z)
    intro imag
    apply ra_finishes_bind
    · split
      · exact (hoperation x imag)
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (ih _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro i
    exact hconstruct r i

private theorem ra_multiplyRealComplex_total {E S Scalar A Product Result : Type}
    (ops : ScaleLeftOps (MixedObservedM E S Nat Result) Scalar A Product Result)
    (self : SelfDispatch (Scalar × A) (Scalar × Complex A) Result Product)
    (parts : ComponentOps (MixedObservedM E S Nat Result) A)
    (noInherited : MixedNoInherited self)
    (hoperation : ∀ a b, MixedTotal (ops.operation a b))
    (hconstruct : ∀ a b, MixedTotal (ops.construct a b))
    (hreal : ∀ z, MixedTotal (parts.real z))
    (himag : ∀ z, MixedTotal (parts.imag z))
    (x : Scalar) (z : Complex A) :
    MixedTotal (multiplyRealComplexRecursive ops self x z parts) := by
  rw [multiplyRealComplexRecursive.eq_def]
  unfold multiplyRealComplex
  dsimp only
  change ∀ arguments, self.classify arguments = .selectedOther at noInherited
  simp only [noInherited]
  apply ra_total_bind (hreal z)
  intro real
  apply ra_total_bind (hoperation x real)
  intro r
  apply ra_total_bind (himag z)
  intro imag
  apply ra_total_bind (hoperation x imag)
  intro i
  exact hconstruct r i

private theorem ra_muladdComplexRealReal_safe {E S A X Y R I Result : Type} (initial : S)
    (opening : List String) (bound : Nat)
    (ops : MuladdComplexRealRealOps (MixedObservedM E S Nat Result) A X Y R I Result)
    (self : SelfDispatch (A × X × Y) (Complex A × X × Y) Result R)
    (parts : ComponentOps (MixedObservedM E S Nat Result) A)
    (hmuladd : ∀ a b c, RAKeeps initial opening bound (ops.muladd a b c))
    (hmultiply : ∀ a b, RAKeeps initial opening bound (ops.multiply a b))
    (hconstruct : ∀ a b, RAFinishes initial opening bound (ops.construct a b))
    (hreal : ∀ z, RAKeeps initial opening bound (parts.real z))
    (himag : ∀ z, RAKeeps initial opening bound (parts.imag z)) :
    ∀ (z : Complex A) (x : X) (y : Y), RAFinishes initial opening bound
      (muladdComplexRealRealRecursive ops self z x y parts) := by
  apply muladdComplexRealRealRecursive.fixpoint_induct
    (ops := ops) (self := self) (parts := parts)
    (motive := fun recurse => ∀ (z : Complex A) (x : X) (y : Y), RAFinishes initial opening bound (recurse z x y))
  · exact Lean.Order.admissible_pi_apply _ (fun z =>
      Lean.Order.admissible_pi_apply _ (fun x =>
        Lean.Order.admissible_pi_apply _ (fun y =>
          ra_finishes_admissible initial opening bound)))
  · intro recurse ih z x y
    unfold muladdComplexRealReal
    dsimp only
    apply ra_finishes_bind (hreal z)
    intro real
    apply ra_finishes_bind
    · split
      · exact (hmuladd real x y)
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (ih _ _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro r
    apply ra_finishes_bind (himag z)
    intro imag
    apply ra_finishes_bind (hmultiply imag x)
    intro i
    exact hconstruct r i

private theorem ra_muladdComplexRealReal_total {E S A X Y R I Result : Type}
    (ops : MuladdComplexRealRealOps (MixedObservedM E S Nat Result) A X Y R I Result)
    (self : SelfDispatch (A × X × Y) (Complex A × X × Y) Result R)
    (parts : ComponentOps (MixedObservedM E S Nat Result) A)
    (noInherited : MixedNoInherited self)
    (hmuladd : ∀ a b c, MixedTotal (ops.muladd a b c))
    (hmultiply : ∀ a b, MixedTotal (ops.multiply a b))
    (hconstruct : ∀ a b, MixedTotal (ops.construct a b))
    (hreal : ∀ z, MixedTotal (parts.real z))
    (himag : ∀ z, MixedTotal (parts.imag z))
    (z : Complex A) (x : X) (y : Y) :
    MixedTotal (muladdComplexRealRealRecursive ops self z x y parts) := by
  rw [muladdComplexRealRealRecursive.eq_def]
  unfold muladdComplexRealReal
  dsimp only
  change ∀ arguments, self.classify arguments = .selectedOther at noInherited
  simp only [noInherited]
  apply ra_total_bind (hreal z)
  intro real
  apply ra_total_bind (hmuladd real x y)
  intro r
  apply ra_total_bind (himag z)
  intro imag
  apply ra_total_bind (hmultiply imag x)
  intro i
  exact hconstruct r i

private theorem ra_muladdRealRealComplex_safe {E S X Y A R Result : Type} (initial : S)
    (opening : List String) (bound : Nat)
    (ops : MuladdRealRealComplexOps (MixedObservedM E S Nat Result) X Y A R Result)
    (self : SelfDispatch (X × Y × A) (X × Y × Complex A) Result R)
    (parts : ComponentOps (MixedObservedM E S Nat Result) A)
    (hmuladd : ∀ a b c, RAKeeps initial opening bound (ops.muladd a b c))
    (hconstruct : ∀ a b, RAFinishes initial opening bound (ops.construct a b))
    (hreal : ∀ z, RAKeeps initial opening bound (parts.real z))
    (himag : ∀ z, RAKeeps initial opening bound (parts.imag z)) :
    ∀ (x : X) (y : Y) (z : Complex A), RAFinishes initial opening bound
      (muladdRealRealComplexRecursive ops self x y z parts) := by
  apply muladdRealRealComplexRecursive.fixpoint_induct
    (ops := ops) (self := self) (parts := parts)
    (motive := fun recurse => ∀ (x : X) (y : Y) (z : Complex A), RAFinishes initial opening bound (recurse x y z))
  · exact Lean.Order.admissible_pi_apply _ (fun x =>
      Lean.Order.admissible_pi_apply _ (fun y =>
        Lean.Order.admissible_pi_apply _ (fun z =>
          ra_finishes_admissible initial opening bound)))
  · intro recurse ih x y z
    unfold muladdRealRealComplex
    dsimp only
    apply ra_finishes_bind (hreal z)
    intro real
    apply ra_finishes_bind
    · split
      · exact (hmuladd x y real)
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (ih _ _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro r
    apply ra_finishes_bind (himag z)
    intro imag
    exact hconstruct r imag

private theorem ra_muladdRealRealComplex_total {E S X Y A R Result : Type}
    (ops : MuladdRealRealComplexOps (MixedObservedM E S Nat Result) X Y A R Result)
    (self : SelfDispatch (X × Y × A) (X × Y × Complex A) Result R)
    (parts : ComponentOps (MixedObservedM E S Nat Result) A)
    (noInherited : MixedNoInherited self)
    (hmuladd : ∀ a b c, MixedTotal (ops.muladd a b c))
    (hconstruct : ∀ a b, MixedTotal (ops.construct a b))
    (hreal : ∀ z, MixedTotal (parts.real z))
    (himag : ∀ z, MixedTotal (parts.imag z))
    (x : X) (y : Y) (z : Complex A) :
    MixedTotal (muladdRealRealComplexRecursive ops self x y z parts) := by
  rw [muladdRealRealComplexRecursive.eq_def]
  unfold muladdRealRealComplex
  dsimp only
  change ∀ arguments, self.classify arguments = .selectedOther at noInherited
  simp only [noInherited]
  apply ra_total_bind (hreal z)
  intro real
  apply ra_total_bind (hmuladd x y real)
  intro r
  apply ra_total_bind (himag z)
  intro imag
  exact hconstruct r imag

private theorem ra_divideComplexReal_safe {E S A Scalar Product Result : Type} (initial : S)
    (opening : List String) (bound : Nat)
    (ops : ScaleRightOps (MixedObservedM E S Nat Result) A Scalar Product Result)
    (self : SelfDispatch (A × Scalar) (Complex A × Scalar) Result Product)
    (parts : ComponentOps (MixedObservedM E S Nat Result) A)
    (hoperation : ∀ a b, RAKeeps initial opening bound (ops.operation a b))
    (hconstruct : ∀ a b, RAFinishes initial opening bound (ops.construct a b))
    (hreal : ∀ z, RAKeeps initial opening bound (parts.real z))
    (himag : ∀ z, RAKeeps initial opening bound (parts.imag z)) :
    ∀ (z : Complex A) (x : Scalar), RAFinishes initial opening bound
      (divideComplexRealRecursive ops self z x parts) := by
  apply divideComplexRealRecursive.fixpoint_induct
    (ops := ops) (self := self) (parts := parts)
    (motive := fun recurse => ∀ (z : Complex A) (x : Scalar), RAFinishes initial opening bound (recurse z x))
  · exact Lean.Order.admissible_pi_apply _ (fun z =>
      Lean.Order.admissible_pi_apply _ (fun x =>
        ra_finishes_admissible initial opening bound))
  · intro recurse ih z x
    unfold divideComplexReal
    dsimp only
    apply ra_finishes_bind (hreal z)
    intro real
    apply ra_finishes_bind
    · split
      · exact (hoperation real x)
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (ih _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro r
    apply ra_finishes_bind (himag z)
    intro imag
    apply ra_finishes_bind
    · split
      · exact (hoperation imag x)
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (ih _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro i
    exact hconstruct r i

private theorem ra_divideComplexReal_total {E S A Scalar Product Result : Type}
    (ops : ScaleRightOps (MixedObservedM E S Nat Result) A Scalar Product Result)
    (self : SelfDispatch (A × Scalar) (Complex A × Scalar) Result Product)
    (parts : ComponentOps (MixedObservedM E S Nat Result) A)
    (noInherited : MixedNoInherited self)
    (hoperation : ∀ a b, MixedTotal (ops.operation a b))
    (hconstruct : ∀ a b, MixedTotal (ops.construct a b))
    (hreal : ∀ z, MixedTotal (parts.real z))
    (himag : ∀ z, MixedTotal (parts.imag z))
    (z : Complex A) (x : Scalar) :
    MixedTotal (divideComplexRealRecursive ops self z x parts) := by
  rw [divideComplexRealRecursive.eq_def]
  unfold divideComplexReal
  dsimp only
  change ∀ arguments, self.classify arguments = .selectedOther at noInherited
  simp only [noInherited]
  apply ra_total_bind (hreal z)
  intro real
  apply ra_total_bind (hoperation real x)
  intro r
  apply ra_total_bind (himag z)
  intro imag
  apply ra_total_bind (hoperation imag x)
  intro i
  exact hconstruct r i

private theorem ra_muladdComplexRealComplex_safe {E S A X B Part Result : Type}
    (initial : S) (opening : List String) (bound : Nat)
    (ops : MuladdComplexRealComplexOps (MixedObservedM E S Nat Result) A X B Part Result)
    (self : SelfDispatch (A × X × B) (Complex A × X × Complex B) Result Part)
    (partsA : ComponentOps (MixedObservedM E S Nat Result) A)
    (partsB : ComponentOps (MixedObservedM E S Nat Result) B)
    (hmuladd : ∀ a b c, RAKeeps initial opening bound (ops.muladd a b c))
    (hconstruct : ∀ a b, RAFinishes initial opening bound (ops.construct a b))
    (hAr : ∀ z, RAKeeps initial opening bound (partsA.real z))
    (hAi : ∀ z, RAKeeps initial opening bound (partsA.imag z))
    (hBr : ∀ w, RAKeeps initial opening bound (partsB.real w))
    (hBi : ∀ w, RAKeeps initial opening bound (partsB.imag w)) :
    ∀ (z : Complex A) (x : X) (w : Complex B), RAFinishes initial opening bound
      (muladdComplexRealComplexRecursive ops self z x w partsA partsB) := by
  apply muladdComplexRealComplexRecursive.fixpoint_induct
    (ops := ops) (self := self) (partsA := partsA) (partsB := partsB)
    (motive := fun recurse => ∀ (z : Complex A) (x : X) (w : Complex B),
      RAFinishes initial opening bound (recurse z x w))
  · exact Lean.Order.admissible_pi_apply _ (fun z =>
      Lean.Order.admissible_pi_apply _ (fun x =>
        Lean.Order.admissible_pi_apply _ (fun w =>
          ra_finishes_admissible initial opening bound)))
  · intro recurse ih z x w
    unfold muladdComplexRealComplex
    dsimp only
    apply ra_finishes_bind (hAr z)
    intro zr
    apply ra_finishes_bind (hBr w)
    intro wr
    apply ra_finishes_bind
    · split
      · exact (hmuladd zr x wr)
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (ih _ _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro r
    apply ra_finishes_bind (hAi z)
    intro zi
    apply ra_finishes_bind (hBi w)
    intro wi
    apply ra_finishes_bind
    · split
      · exact (hmuladd zi x wi)
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (ih _ _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro i
    exact hconstruct r i

private theorem ra_muladdComplexRealComplex_total {E S A X B Part Result : Type}
    (ops : MuladdComplexRealComplexOps (MixedObservedM E S Nat Result) A X B Part Result)
    (self : SelfDispatch (A × X × B) (Complex A × X × Complex B) Result Part)
    (partsA : ComponentOps (MixedObservedM E S Nat Result) A)
    (partsB : ComponentOps (MixedObservedM E S Nat Result) B)
    (noInherited : MixedNoInherited self)
    (hmuladd : ∀ a b c, MixedTotal (ops.muladd a b c))
    (hconstruct : ∀ a b, MixedTotal (ops.construct a b))
    (hAr : ∀ z, MixedTotal (partsA.real z)) (hAi : ∀ z, MixedTotal (partsA.imag z))
    (hBr : ∀ w, MixedTotal (partsB.real w)) (hBi : ∀ w, MixedTotal (partsB.imag w))
    (z : Complex A) (x : X) (w : Complex B) :
    MixedTotal (muladdComplexRealComplexRecursive ops self z x w partsA partsB) := by
  rw [muladdComplexRealComplexRecursive.eq_def]
  unfold muladdComplexRealComplex
  dsimp only
  change ∀ arguments, self.classify arguments = .selectedOther at noInherited
  simp only [noInherited]
  apply ra_total_bind (hAr z)
  intro zr
  apply ra_total_bind (hBr w)
  intro wr
  apply ra_total_bind (hmuladd zr x wr)
  intro r
  apply ra_total_bind (hAi z)
  intro zi
  apply ra_total_bind (hBi w)
  intro wi
  apply ra_total_bind (hmuladd zi x wi)
  intro i
  exact hconstruct r i

private theorem ra_muladdComplexComplexReal_safe
    {E S A B X Difference Negative Product R I Result : Type}
    (initial : S) (opening : List String) (bound : Nat)
    (ops : MuladdComplexComplexRealOps (MixedObservedM E S Nat Result)
      A B X Difference Negative Product R I Result)
    (selfReal : SelfDispatch (A × B × Negative) (Complex A × Complex B × X) Result R)
    (selfImag : SelfDispatch (A × B × Product) (Complex A × Complex B × X) Result I)
    (partsA : ComponentOps (MixedObservedM E S Nat Result) A)
    (partsB : ComponentOps (MixedObservedM E S Nat Result) B)
    (hmulsub : ∀ a b c, RAKeeps initial opening bound (ops.mulsub a b c))
    (hnegate : ∀ a, RAKeeps initial opening bound (ops.negate a))
    (hmuladdReal : ∀ a b c, RAKeeps initial opening bound (ops.muladdReal a b c))
    (hmultiply : ∀ a b, RAKeeps initial opening bound (ops.multiply a b))
    (hmuladdImag : ∀ a b c, RAKeeps initial opening bound (ops.muladdImag a b c))
    (hconstruct : ∀ a b, RAFinishes initial opening bound (ops.construct a b))
    (hAr : ∀ z, RAKeeps initial opening bound (partsA.real z))
    (hAi : ∀ z, RAKeeps initial opening bound (partsA.imag z))
    (hBr : ∀ w, RAKeeps initial opening bound (partsB.real w))
    (hBi : ∀ w, RAKeeps initial opening bound (partsB.imag w)) :
    ∀ (z : Complex A) (w : Complex B) (x : X), RAFinishes initial opening bound
      (muladdComplexComplexRealRecursive ops selfReal selfImag z w x partsA partsB) := by
  apply muladdComplexComplexRealRecursive.fixpoint_induct
    (ops := ops) (selfReal := selfReal) (selfImag := selfImag)
    (partsA := partsA) (partsB := partsB)
    (motive := fun recurse => ∀ (z : Complex A) (w : Complex B) (x : X),
      RAFinishes initial opening bound (recurse z w x))
  · exact Lean.Order.admissible_pi_apply _ (fun z =>
      Lean.Order.admissible_pi_apply _ (fun w =>
        Lean.Order.admissible_pi_apply _ (fun x =>
          ra_finishes_admissible initial opening bound)))
  · intro recurse ih z w x
    unfold muladdComplexComplexReal
    dsimp only
    apply ra_finishes_bind (hAr z)
    intro zr₁
    apply ra_finishes_bind (hBr w)
    intro wr₁
    apply ra_finishes_bind (hAi z)
    intro zi₁
    apply ra_finishes_bind (hBi w)
    intro wi₁
    apply ra_finishes_bind (hmulsub zi₁ wi₁ x)
    intro difference
    apply ra_finishes_bind (hnegate difference)
    intro negative
    apply ra_finishes_bind
    · split
      · exact (hmuladdReal zr₁ wr₁ negative)
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (ih _ _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (selfReal.embedReturn value)
    intro r
    apply ra_finishes_bind (hAr z)
    intro zr₂
    apply ra_finishes_bind (hBi w)
    intro wi₂
    apply ra_finishes_bind (hAi z)
    intro zi₂
    apply ra_finishes_bind (hBr w)
    intro wr₂
    apply ra_finishes_bind (hmultiply zi₂ wr₂)
    intro product
    apply ra_finishes_bind
    · split
      · exact (hmuladdImag zr₂ wi₂ product)
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (ih _ _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (selfImag.embedReturn value)
    intro i
    exact hconstruct r i

private theorem ra_muladdComplexComplexReal_total
    {E S A B X Difference Negative Product R I Result : Type}
    (ops : MuladdComplexComplexRealOps (MixedObservedM E S Nat Result)
      A B X Difference Negative Product R I Result)
    (selfReal : SelfDispatch (A × B × Negative) (Complex A × Complex B × X) Result R)
    (selfImag : SelfDispatch (A × B × Product) (Complex A × Complex B × X) Result I)
    (partsA : ComponentOps (MixedObservedM E S Nat Result) A)
    (partsB : ComponentOps (MixedObservedM E S Nat Result) B)
    (noInheritedReal : MixedNoInherited selfReal) (noInheritedImag : MixedNoInherited selfImag)
    (hmulsub : ∀ a b c, MixedTotal (ops.mulsub a b c))
    (hnegate : ∀ a, MixedTotal (ops.negate a))
    (hmuladdReal : ∀ a b c, MixedTotal (ops.muladdReal a b c))
    (hmultiply : ∀ a b, MixedTotal (ops.multiply a b))
    (hmuladdImag : ∀ a b c, MixedTotal (ops.muladdImag a b c))
    (hconstruct : ∀ a b, MixedTotal (ops.construct a b))
    (hAr : ∀ z, MixedTotal (partsA.real z)) (hAi : ∀ z, MixedTotal (partsA.imag z))
    (hBr : ∀ w, MixedTotal (partsB.real w)) (hBi : ∀ w, MixedTotal (partsB.imag w))
    (z : Complex A) (w : Complex B) (x : X) :
    MixedTotal (muladdComplexComplexRealRecursive ops selfReal selfImag z w x partsA partsB) := by
  rw [muladdComplexComplexRealRecursive.eq_def]
  unfold muladdComplexComplexReal
  dsimp only
  change ∀ arguments, selfReal.classify arguments = .selectedOther at noInheritedReal
  change ∀ arguments, selfImag.classify arguments = .selectedOther at noInheritedImag
  simp only [noInheritedReal, noInheritedImag]
  apply ra_total_bind (hAr z)
  intro zr₁
  apply ra_total_bind (hBr w)
  intro wr₁
  apply ra_total_bind (hAi z)
  intro zi₁
  apply ra_total_bind (hBi w)
  intro wi₁
  apply ra_total_bind (hmulsub zi₁ wi₁ x)
  intro difference
  apply ra_total_bind (hnegate difference)
  intro negative
  apply ra_total_bind (hmuladdReal zr₁ wr₁ negative)
  intro r
  apply ra_total_bind (hAr z)
  intro zr₂
  apply ra_total_bind (hBi w)
  intro wi₂
  apply ra_total_bind (hAi z)
  intro zi₂
  apply ra_total_bind (hBr w)
  intro wr₂
  apply ra_total_bind (hmultiply zi₂ wr₂)
  intro product
  apply ra_total_bind (hmuladdImag zr₂ wi₂ product)
  intro i
  exact hconstruct r i

/- Private helpers: Integer inverse. -/

private def integerInverseTrace {E State Result : Type}
    (before : List (MiddleCall E State))
    (outcome : Except (E × MiddleWorld E State) (Result × MiddleWorld E State)) : Prop :=
  match outcome with
  | .ok (_, (final, history)) =>
      ∃ (floats : List (MiddleCall E State)) (last : MiddleCall E State),
        floats ≠ [] ∧
        (∀ call ∈ floats, call.label = "float" ∧ call.failure = none) ∧
        last.label = "inverse" ∧ last.failure = none ∧
        history = before ++ floats ++ [last] ∧ final = last.after
  | .error (error, (final, history)) =>
      ∃ (floats : List (MiddleCall E State)) (last : MiddleCall E State),
        (∀ call ∈ floats, call.label = "float" ∧ call.failure = none) ∧
        (last.label = "float" ∨ (last.label = "inverse" ∧ floats ≠ [])) ∧
        last.failure = some error ∧
        history = before ++ floats ++ [last] ∧ final = last.after

private theorem integerInverseTrace_prepend {E State Result : Type}
    (before : List (MiddleCall E State)) (call : MiddleCall E State)
    (hl : call.label = "float") (hf : call.failure = none)
    (outcome : Except (E × MiddleWorld E State) (Result × MiddleWorld E State))
    (h : integerInverseTrace (before ++ [call]) outcome) :
    integerInverseTrace before outcome := by
  cases outcome with
  | ok result =>
      rcases result with ⟨value, final, history⟩
      rcases h with ⟨floats, last, _, hfl, hll, hlf, hh, hs⟩
      refine ⟨call :: floats, last, List.cons_ne_nil _ _, ?_, hll, hlf, ?_, hs⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨hl, hf⟩
        · exact hfl c hc
      · simpa only [List.append_assoc, List.singleton_append] using hh
  | error result =>
      rcases result with ⟨error, final, history⟩
      rcases h with ⟨floats, last, hfl, hll, hlf, hh, hs⟩
      refine ⟨call :: floats, last, ?_, ?_, hlf, ?_, hs⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨hl, hf⟩
        · exact hfl c hc
      · rcases hll with hll | ⟨hll, _⟩
        · exact Or.inl hll
        · exact Or.inr ⟨hll, List.cons_ne_nil _ _⟩
      · simpa only [List.append_assoc, List.singleton_append] using hh

private theorem integerInverseTrace_of_some {E State A Other Result : Type}
    (ops : IntegerInverseOps E State A Other Result)
    (z : Complex A) (world : MiddleWorld E State)
    (result : Except (E × MiddleWorld E State) (Result × MiddleWorld E State)) :
    inverseIntegerComplex (MiddleObserveIntegerInverse ops) z world = some result →
      integerInverseTrace world.2 result := by
  apply inverseIntegerComplex.partial_correctness
    (motive := fun _ world result => integerInverseTrace world.2 result)
  intro recurse ih input world result hresult
  rcases world with ⟨state, history⟩
  dsimp only [MiddleObserveIntegerInverse, MiddleObserve, MiddleObserveInfo] at hresult
  cases hfloat : ops.toFloat input state with
  | none => simp [hfloat] at hresult
  | some floated =>
      cases floated with
      | error failure =>
          rcases failure with ⟨error, after⟩
          simp only [hfloat] at hresult
          cases hresult
          refine ⟨[], ⟨"float", some error, after, ""⟩, ?_, Or.inl rfl, rfl, ?_, rfl⟩
          · intro c hc
            cases hc
          · simp only [List.append_nil]
      | ok success =>
          rcases success with ⟨floating, after⟩
          cases floating with
          | integerComplex next =>
              simp only [hfloat] at hresult
              exact integerInverseTrace_prepend history
                ⟨"float", none, after, ""⟩ rfl rfl result
                (ih next (after, history ++ [⟨"float", none, after, ""⟩]) result hresult)
          | other value =>
              simp only [hfloat] at hresult
              cases hinverse : ops.inverseOther value after with
              | none => simp [hinverse] at hresult
              | some inverted =>
                  cases inverted with
                  | error failure =>
                      rcases failure with ⟨error, final⟩
                      simp only [hinverse] at hresult
                      cases hresult
                      refine ⟨[⟨"float", none, after, ""⟩],
                        ⟨"inverse", some error, final, ""⟩, ?_,
                        Or.inr ⟨rfl, List.cons_ne_nil _ _⟩, rfl, rfl, rfl⟩
                      intro c hc
                      have hc' : c = ⟨"float", none, after, ""⟩ := by simpa using hc
                      cases hc'
                      exact ⟨rfl, rfl⟩
                  | ok success =>
                      rcases success with ⟨answer, final⟩
                      simp only [hinverse] at hresult
                      cases hresult
                      refine ⟨[⟨"float", none, after, ""⟩],
                        ⟨"inverse", none, final, ""⟩,
                        List.cons_ne_nil _ _, ?_, rfl, rfl, rfl, rfl⟩
                      intro c hc
                      have hc' : c = ⟨"float", none, after, ""⟩ := by simpa using hc
                      cases hc'
                      exact ⟨rfl, rfl⟩

private theorem integerInverse_float_labels {E State : Type}
    (calls : List (MiddleCall E State))
    (h : ∀ call ∈ calls, call.label = "float") :
    MiddleLabels calls = List.replicate calls.length "float" := by
  revert h
  induction calls with
  | nil => intro h; rfl
  | cons call calls ih =>
      intro h
      have hhead : call.label = "float" := h call (List.mem_cons_self)
      have htail : ∀ c ∈ calls, c.label = "float" :=
        fun c hc => h c (List.mem_cons_of_mem call hc)
      change call.label :: MiddleLabels calls =
        "float" :: List.replicate calls.length "float"
      rw [hhead, ih htail]

private theorem integerInverse_audit : MiddleIntegerInverseAudit := by
  intro E State A Other Result ops z state
  cases hrun : inverseIntegerComplex (MiddleObserveIntegerInverse ops) z (state, []) with
  | none => trivial
  | some outcome =>
      have htrace := integerInverseTrace_of_some ops z (state, []) outcome hrun
      cases outcome with
      | ok result =>
          rcases result with ⟨value, final, history⟩
          rcases htrace with ⟨floats, last, hne, hfloats, hl, hfailure, hh, hs⟩
          have hlabels := integerInverse_float_labels floats (fun c hc => (hfloats c hc).1)
          have hlen : 0 < floats.length := List.length_pos_iff.mpr hne
          simp only [List.nil_append] at hh
          change (∃ count : Nat, 0 < count ∧
            MiddleLabels history = List.replicate count "float" ++ ["inverse"]) ∧
            (∀ call ∈ history, call.failure = none) ∧ MiddleLastState state final history
          rw [hh]
          refine ⟨⟨floats.length, hlen, ?_⟩, ?_, ?_⟩
          · simpa only [MiddleLabels, List.map_append, List.map_cons, List.map_nil, hl]
              using congrArg (fun labels => labels ++ ["inverse"]) hlabels
          · intro c hc
            rcases List.mem_append.mp hc with hc | hc
            · exact (hfloats c hc).2
            · have hc' : c = last := by simpa using hc
              cases hc'
              exact hfailure
          · simpa only [MiddleLastState, List.getLast?_concat] using hs
      | error result =>
          rcases result with ⟨error, final, history⟩
          rcases htrace with ⟨floats, last, hfloats, hl, hfailure, hh, hs⟩
          have hlabels := integerInverse_float_labels floats (fun c hc => (hfloats c hc).1)
          simp only [List.nil_append] at hh
          change MiddlePrefix
              (fun labels => ∃ count : Nat, 0 < count ∧
                labels = List.replicate count "float" ++ ["inverse"])
              (MiddleLabels history) ∧ _
          constructor
          · rcases hl with hl | ⟨hl, hne⟩
            · refine ⟨["inverse"], floats.length + 1, Nat.succ_pos _, ?_⟩
              rw [hh]
              simp only [MiddleLabels, List.map_append, List.map_cons, List.map_nil, hl]
              change (MiddleLabels floats ++ ["float"]) ++ ["inverse"] = _
              rw [hlabels, List.replicate_succ']
            · refine ⟨[], floats.length, List.length_pos_iff.mpr hne, ?_⟩
              rw [hh]
              simp only [List.append_nil, MiddleLabels, List.map_append,
                List.map_cons, List.map_nil, hl]
              change MiddleLabels floats ++ ["inverse"] = _
              rw [hlabels]
          · exact Or.inl ⟨floats, last, hh,
              fun c hc => (hfloats c hc).2, hfailure, hs⟩

private theorem integerInverse_eps_bounds : intInvBounds 52 0 Fl64.eps := by
  refine ⟨by decide, ?_⟩
  change 0 < (2 ^ 104 : Nat) ∧
    (2 ^ 52 : Nat) ≤ 2 ^ 104 * 2 ^ 0 ∧
    ((2 ^ 52 : Int) ≠ 0 → (2 ^ 104 : Nat) ≤ 2 ^ 52 * 2 ^ 52)
  refine ⟨Nat.two_pow_pos _, ?_, ?_⟩
  · simp only [Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 52 ≤ 104)
  · intro _
    exact Nat.le_of_eq (Nat.pow_add 2 52 52)

private theorem integerInverse_scale_bounds :
    intInvBounds 4 237 (F64.div Fl64.two (F64.mul Fl64.eps Fl64.eps)) ∧
    F64.signbit (F64.div Fl64.two (F64.mul Fl64.eps Fl64.eps)) = false := by
  have heps := integerInverse_eps_bounds
  have hprod := intInvMulBounded heps heps (by decide) (by decide)
  have hprodZero : F64.iszero (F64.mul Fl64.eps Fl64.eps) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hepsZero : F64.iszero Fl64.eps = false := by decide
    rcases hprod.2.mp h with h | h <;> rw [hepsZero] at h <;> contradiction
  have hprodSign : F64.signbit (F64.mul Fl64.eps Fl64.eps) = false :=
    (floatCheckSquareClass Fl64.eps).2 (finite_not_nan Fl64.eps heps.1)
  have htwo : intInvBounds 1 130 Fl64.two := by
    have h := intInvIntegerBounds (JInt.lit .i8 2)
    have heq : F64.ofJInt (JInt.lit .i8 2) = Fl64.two := by
      rw [intNearestOfJInt_eq]
      rfl
    rw [heq] at h
    exact h
  have hquot := intInvDivPositive htwo hprod.1 hprodSign hprodZero
    (by decide) (by decide)
  exact ⟨hquot.1, hquot.2.2.trans (by decide)⟩

private theorem integerInverse_zero_mul {lo hi : Nat} {x : F64}
    (hx : intInvBounds lo hi x) (hs : F64.signbit x = false) :
    F64.mul (F64.zero false) x = F64.zero false := by
  have hzfin : F64.isfinite (F64.zero false) = true := by decide
  rw [mul_fin (F64.zero false) x
    (finite_not_nan _ hzfin) (finite_not_nan _ hx.1)
    (finite_not_inf _ hzfin) (finite_not_inf _ hx.1)]
  rw [Scalar.ProofsBits.toRat_zero]
  have hd : (2 ^ 1074 : Nat) * (F64.toRat x).2 ≠ 0 :=
    Nat.mul_ne_zero (Nat.ne_of_gt (Nat.two_pow_pos _)) (Nat.ne_of_gt hx.2.1)
  simp only [Int.zero_mul, hs, show F64.signbit (F64.zero false) = false by decide,
    bne_self_eq_false]
  rw [roundRat_eq]
  simp only [beq_eq_false_iff_ne.mpr hd, Bool.false_eq_true, ↓reduceIte,
    beq_self_eq_true]

private theorem integerInverse_zero_robust_nan (scale : F64) :
    F64.isnan (F64.mul (robust_cinv (F64.zero false) (F64.zero false)).1 scale) = true ∧
    F64.isnan (F64.mul (robust_cinv (F64.zero false) (F64.zero false)).2 scale) = true := by
  have hreal : F64.isnan (robust_cinv (F64.zero false) (F64.zero false)).1 = true := by decide
  have himag : F64.isnan (robust_cinv (F64.zero false) (F64.zero false)).2 = true := by decide
  constructor
  · unfold F64.mul
    simp only [hreal, Bool.true_or, ↓reduceIte]
    decide
  · unfold F64.mul
    simp only [himag, Bool.true_or, ↓reduceIte]
    decide

private theorem integerInverse_zero_result :
    ∃ value : ComplexF64,
      inverseF64 ⟨F64.zero false, F64.zero false⟩ = .ok value ∧
      F64.isnan value.re = true ∧ F64.isnan value.im = true := by
  have hscale := integerInverse_scale_bounds
  have hzeroScale := integerInverse_zero_mul hscale.1 hscale.2
  have habs : F64.abs (F64.zero false) = F64.zero false := by decide
  have hlt : F64.lt (F64.zero false) (F64.zero false) = false := by decide
  have hle : F64.le (F64.zero false) (F64.zero false) = true := by decide
  have hinf : F64.isinf (F64.zero false) = false := by decide
  have hlo : F64.le floatCheckLo (F64.zero false) = false := by decide
  have hhalfBounds : intInvBounds 1 0 Fl64.half := by
    refine ⟨by decide, ?_⟩
    change 0 < (2 ^ 53 : Nat) ∧
      (2 ^ 52 : Nat) ≤ 2 ^ 53 * 2 ^ 0 ∧
      ((2 ^ 52 : Int) ≠ 0 → (2 ^ 53 : Nat) ≤ 2 ^ 52 * 2 ^ 1)
    refine ⟨Nat.two_pow_pos _, ?_, ?_⟩
    · simp only [Nat.pow_zero, Nat.mul_one]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 52 ≤ 53)
    · intro _
      exact Nat.le_of_eq (Nat.pow_add 2 52 1)
  have hhalf := integerInverse_zero_mul hhalfBounds
    (show F64.signbit Fl64.half = false by decide)
  rw [floatCheckInverseBridge]
  unfold inv_ComplexF64
  simp only [reim, real_Complex, imag_Complex, habs, hlt, Bool.false_eq_true,
    ↓reduceIte, floatCheckSqrtLo, floatCheckSqrtHi, bind, Except.bind,
    pure, Except.pure, hlo, Bool.false_and, hinf, Bool.false_or]
  by_cases hhigh : F64.le (F64.div F64.floatmax Fl64.two) (F64.zero false) = true
  · simp only [hhigh, ↓reduceIte, hhalf, hle]
    exact ⟨_, rfl, integerInverse_zero_robust_nan Fl64.half⟩
  · by_cases hlow : F64.le (F64.zero false)
        (F64.div (F64.mul Fl64.two F64.floatmin) Fl64.eps) = true
    · simp only [hhigh, hlow, ↓reduceIte, hzeroScale, hle]
      exact ⟨_, rfl, integerInverse_zero_robust_nan (F64.div Fl64.two (F64.mul Fl64.eps Fl64.eps))⟩
    · simp only [hhigh, hlow, ↓reduceIte, hle]
      exact ⟨_, rfl, integerInverse_zero_robust_nan F64.one⟩

private theorem integerInverse_native_run (State : Type) (t : IntTy)
    (z : Complex (JInt t)) (state : State) :
    inverseIntegerComplex (MiddleNativeIntegerInverseOps State t) z state =
      match inverseInt z with
      | .ok value => some (.ok (value, state))
      | .error error => some (.error (error, state)) := by
  rw [inverseIntegerComplex.eq_def]
  rfl

private theorem integerInverse_native : MiddleNativeIntegerInverse := by
  intro State t z state
  rw [integerInverse_native_run]
  by_cases hz : z.re.val = 0 ∧ z.im.val = 0
  · have hr : F64.ofJInt z.re = F64.zero false := by
      rw [intNearestOfJInt_eq, hz.1]
      rfl
    have hi : F64.ofJInt z.im = F64.zero false := by
      rw [intNearestOfJInt_eq, hz.2]
      rfl
    have hfloat : float_Complex F64.ofJInt z =
        (⟨F64.zero false, F64.zero false⟩ : ComplexF64) := by
      simp only [float_Complex, real_Complex, imag_Complex, hr, hi]
    obtain ⟨value, hvalue, hnreal, hnimag⟩ := integerInverse_zero_result
    have hresult : inverseInt z = .ok value := by
      change inverseF64 (float_Complex F64.ofJInt z) = .ok value
      rw [hfloat]
      exact hvalue
    rw [hresult]
    exact ⟨rfl, by simpa only [hz, true_and, ↓reduceIte] using And.intro hnreal hnimag⟩
  · have hn : z.re.val ≠ 0 ∨ z.im.val ≠ 0 := by
      by_cases hr : z.re.val = 0
      · exact Or.inr (fun hi => hz ⟨hr, hi⟩)
      · exact Or.inl hr
    obtain ⟨value, hvalue, hr, hi, hzreal, hzimag, hsreal, hsimag⟩ :=
      intInvIntegerResult z hn
    rw [hvalue]
    refine ⟨rfl, ?_⟩
    simp only [hz, ↓reduceIte]
    refine ⟨hr.1, hi.1, fun h => hzreal.mpr h,
      fun h => hzimag.mpr h, fun _ => hsreal, ?_⟩
    intro hi
    rw [hsimag]
    apply decide_eq_decide.mpr
    omega

/- Registry-entry proofs: Recursive mixed arithmetic. -/

theorem MixedAddBoolComplexRecursiveEffectsReasonable_proven :
    MixedAddBoolComplexRecursiveEffectsReasonable := by
  intro E S A R Result ops self parts x z state
  let queries := MixedRecursiveParts (Result := Result) parts z "real" "imag" (some 0) none
  let observed : ScalarLeftOps (MixedObservedM E S Nat Result) Bool A R Result :=
    { operation := fun a b => MixedRecursiveCall "operation" (fun _ => none) (ops.operation a b)
      construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
  change MixedRecursiveAudit _ ["real"] state
    (addBoolComplexRecursive observed self x z queries (MixedStart state 0))
  have hsafe : ∀ (x : Bool) (z : Complex A), RAFinishes state ["real"] 1
      (addBoolComplexRecursive observed self x z queries) := by
    apply ra_addBoolComplex_safe state ["real"] 1 observed self queries
    · intro a b
      exact ra_call_keeps state ["real"] 1 "operation" (fun _ => none) (ops.operation a b)
    · intro a b
      exact ra_call_finishes state ["real"] 1 "construct" (ops.construct a b)
    · intro value
      exact ra_real_keeps state parts z value
    · intro value
      exact ra_imag_keeps state parts z value
  apply ra_audit state ["real"] 1
    (action := addBoolComplexRecursive observed self x z queries)
  · intro finite
    obtain ⟨hself, hparts, hoperation, hconstruct⟩ := finite
    apply ra_addBoolComplex_total observed self queries hself
    · intro a b
      exact ra_call_total "operation" (fun _ => none) (ops.operation a b) (hoperation a b)
    · intro a b
      exact ra_call_total "construct" some (ops.construct a b) (hconstruct a b)
    · intro value
      exact ra_real_total parts z value (hparts.1 value)
    · intro value
      exact ra_imag_total parts z value (hparts.2 value)
  · rw [addBoolComplexRecursive.eq_def]
    unfold addBoolComplex
    dsimp only
    apply ra_initial_real state parts z
    intro real
    apply ra_finishes_bind
    · split
      · exact (ra_call_keeps state ["real"] 1 "operation" (fun _ => none) (ops.operation x real))
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (hsafe _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro r
    apply ra_finishes_bind (ra_imag_keeps state parts z z)
    intro imag
    exact ra_call_finishes state ["real"] 1 "construct" (ops.construct r imag)

theorem MixedAddBoolComplexRecursiveEffects_proven : MixedAddBoolComplexRecursiveEffects :=
  MixedAddBoolComplexRecursiveEffectsReasonable_proven

theorem MixedAddComplexBoolRecursiveEffectsReasonable_proven :
    MixedAddComplexBoolRecursiveEffectsReasonable := by
  intro E S A R Result ops self parts z x state
  let queries := MixedRecursiveParts (Result := Result) parts z "real" "imag" (some 0) none
  let observed : ScalarRightOps (MixedObservedM E S Nat Result) A Bool R Result :=
    { operation := fun a b => MixedRecursiveCall "operation" (fun _ => none) (ops.operation a b)
      construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
  change MixedRecursiveAudit _ ["real"] state
    (addComplexBoolRecursive observed self z x queries (MixedStart state 0))
  have hsafe : ∀ (z : Complex A) (x : Bool), RAFinishes state ["real"] 1
      (addComplexBoolRecursive observed self z x queries) := by
    apply ra_addComplexBool_safe state ["real"] 1 observed self queries
    · intro a b
      exact ra_call_keeps state ["real"] 1 "operation" (fun _ => none) (ops.operation a b)
    · intro a b
      exact ra_call_finishes state ["real"] 1 "construct" (ops.construct a b)
    · intro value
      exact ra_real_keeps state parts z value
    · intro value
      exact ra_imag_keeps state parts z value
  apply ra_audit state ["real"] 1
    (action := addComplexBoolRecursive observed self z x queries)
  · intro finite
    obtain ⟨hself, hparts, hoperation, hconstruct⟩ := finite
    apply ra_addComplexBool_total observed self queries hself
    · intro a b
      exact ra_call_total "operation" (fun _ => none) (ops.operation a b) (hoperation a b)
    · intro a b
      exact ra_call_total "construct" some (ops.construct a b) (hconstruct a b)
    · intro value
      exact ra_real_total parts z value (hparts.1 value)
    · intro value
      exact ra_imag_total parts z value (hparts.2 value)
  · rw [addComplexBoolRecursive.eq_def]
    unfold addComplexBool
    dsimp only
    apply ra_initial_real state parts z
    intro real
    apply ra_finishes_bind
    · split
      · exact (ra_call_keeps state ["real"] 1 "operation" (fun _ => none) (ops.operation real x))
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (hsafe _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro r
    apply ra_finishes_bind (ra_imag_keeps state parts z z)
    intro imag
    exact ra_call_finishes state ["real"] 1 "construct" (ops.construct r imag)

theorem MixedAddComplexBoolRecursiveEffects_proven : MixedAddComplexBoolRecursiveEffects :=
  MixedAddComplexBoolRecursiveEffectsReasonable_proven

theorem MixedSubtractBoolComplexRecursiveEffectsReasonable_proven :
    MixedSubtractBoolComplexRecursiveEffectsReasonable := by
  intro E S A R I Result ops self parts x z state
  let queries := MixedRecursiveParts (Result := Result) parts z "real" "imag" (some 0) none
  let observed : BoolSubtractOps (MixedObservedM E S Nat Result) A R I Result :=
    { subtract := fun a b => MixedRecursiveCall "subtract" (fun _ => none) (ops.subtract a b)
      negate := fun a => MixedRecursiveCall "negate" (fun _ => none) (ops.negate a)
      construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
  change MixedRecursiveAudit _ ["real"] state
    (subtractBoolComplexRecursive observed self x z queries (MixedStart state 0))
  have hsafe : ∀ (x : Bool) (z : Complex A), RAFinishes state ["real"] 1
      (subtractBoolComplexRecursive observed self x z queries) := by
    apply ra_subtractBoolComplex_safe state ["real"] 1 observed self queries
    · intro a b
      exact ra_call_keeps state ["real"] 1 "subtract" (fun _ => none) (ops.subtract a b)
    · intro a
      exact ra_call_keeps state ["real"] 1 "negate" (fun _ => none) (ops.negate a)
    · intro a b
      exact ra_call_finishes state ["real"] 1 "construct" (ops.construct a b)
    · intro value
      exact ra_real_keeps state parts z value
    · intro value
      exact ra_imag_keeps state parts z value
  apply ra_audit state ["real"] 1
    (action := subtractBoolComplexRecursive observed self x z queries)
  · intro finite
    obtain ⟨hself, hparts, hsubtract, hnegate, hconstruct⟩ := finite
    apply ra_subtractBoolComplex_total observed self queries hself
    · intro a b
      exact ra_call_total "subtract" (fun _ => none) (ops.subtract a b) (hsubtract a b)
    · intro a
      exact ra_call_total "negate" (fun _ => none) (ops.negate a) (hnegate a)
    · intro a b
      exact ra_call_total "construct" some (ops.construct a b) (hconstruct a b)
    · intro value
      exact ra_real_total parts z value (hparts.1 value)
    · intro value
      exact ra_imag_total parts z value (hparts.2 value)
  · rw [subtractBoolComplexRecursive.eq_def]
    unfold subtractBoolComplex
    dsimp only
    apply ra_initial_real state parts z
    intro real
    apply ra_finishes_bind
    · split
      · exact (ra_call_keeps state ["real"] 1 "subtract" (fun _ => none) (ops.subtract x real))
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (hsafe _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro r
    apply ra_finishes_bind (ra_imag_keeps state parts z z)
    intro imag
    apply ra_finishes_bind (ra_call_keeps state ["real"] 1 "negate" (fun _ => none) (ops.negate imag))
    intro i
    exact ra_call_finishes state ["real"] 1 "construct" (ops.construct r i)

theorem MixedSubtractBoolComplexRecursiveEffects_proven : MixedSubtractBoolComplexRecursiveEffects :=
  MixedSubtractBoolComplexRecursiveEffectsReasonable_proven

theorem MixedSubtractComplexBoolRecursiveEffectsReasonable_proven :
    MixedSubtractComplexBoolRecursiveEffectsReasonable := by
  intro E S A R Result ops self parts z x state
  let queries := MixedRecursiveParts (Result := Result) parts z "real" "imag" (some 0) none
  let observed : ScalarRightOps (MixedObservedM E S Nat Result) A Bool R Result :=
    { operation := fun a b => MixedRecursiveCall "operation" (fun _ => none) (ops.operation a b)
      construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
  change MixedRecursiveAudit _ ["real"] state
    (subtractComplexBoolRecursive observed self z x queries (MixedStart state 0))
  have hsafe : ∀ (z : Complex A) (x : Bool), RAFinishes state ["real"] 1
      (subtractComplexBoolRecursive observed self z x queries) := by
    apply ra_subtractComplexBool_safe state ["real"] 1 observed self queries
    · intro a b
      exact ra_call_keeps state ["real"] 1 "operation" (fun _ => none) (ops.operation a b)
    · intro a b
      exact ra_call_finishes state ["real"] 1 "construct" (ops.construct a b)
    · intro value
      exact ra_real_keeps state parts z value
    · intro value
      exact ra_imag_keeps state parts z value
  apply ra_audit state ["real"] 1
    (action := subtractComplexBoolRecursive observed self z x queries)
  · intro finite
    obtain ⟨hself, hparts, hoperation, hconstruct⟩ := finite
    apply ra_subtractComplexBool_total observed self queries hself
    · intro a b
      exact ra_call_total "operation" (fun _ => none) (ops.operation a b) (hoperation a b)
    · intro a b
      exact ra_call_total "construct" some (ops.construct a b) (hconstruct a b)
    · intro value
      exact ra_real_total parts z value (hparts.1 value)
    · intro value
      exact ra_imag_total parts z value (hparts.2 value)
  · rw [subtractComplexBoolRecursive.eq_def]
    unfold subtractComplexBool
    dsimp only
    apply ra_initial_real state parts z
    intro real
    apply ra_finishes_bind
    · split
      · exact (ra_call_keeps state ["real"] 1 "operation" (fun _ => none) (ops.operation real x))
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (hsafe _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro r
    apply ra_finishes_bind (ra_imag_keeps state parts z z)
    intro imag
    exact ra_call_finishes state ["real"] 1 "construct" (ops.construct r imag)

theorem MixedSubtractComplexBoolRecursiveEffects_proven : MixedSubtractComplexBoolRecursiveEffects :=
  MixedSubtractComplexBoolRecursiveEffectsReasonable_proven

theorem MixedMultiplyComplexBoolRecursiveEffectsReasonable_proven :
    MixedMultiplyComplexBoolRecursiveEffectsReasonable := by
  intro E S A Product Result ops self parts z x state
  let queries := MixedRecursiveParts (Result := Result) parts z "real" "imag" (some 0) none
  let observed : ScaleRightOps (MixedObservedM E S Nat Result) A Bool Product Result :=
    { operation := fun a b => MixedRecursiveCall "operation" (fun _ => none) (ops.operation a b)
      construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
  change MixedRecursiveAudit _ ["real"] state
    (multiplyComplexBoolRecursive observed self z x queries (MixedStart state 0))
  have hsafe : ∀ (z : Complex A) (x : Bool), RAFinishes state ["real"] 1
      (multiplyComplexBoolRecursive observed self z x queries) := by
    apply ra_multiplyComplexBool_safe state ["real"] 1 observed self queries
    · intro a b
      exact ra_call_keeps state ["real"] 1 "operation" (fun _ => none) (ops.operation a b)
    · intro a b
      exact ra_call_finishes state ["real"] 1 "construct" (ops.construct a b)
    · intro value
      exact ra_real_keeps state parts z value
    · intro value
      exact ra_imag_keeps state parts z value
  apply ra_audit state ["real"] 1
    (action := multiplyComplexBoolRecursive observed self z x queries)
  · intro finite
    obtain ⟨hself, hparts, hoperation, hconstruct⟩ := finite
    apply ra_multiplyComplexBool_total observed self queries hself
    · intro a b
      exact ra_call_total "operation" (fun _ => none) (ops.operation a b) (hoperation a b)
    · intro a b
      exact ra_call_total "construct" some (ops.construct a b) (hconstruct a b)
    · intro value
      exact ra_real_total parts z value (hparts.1 value)
    · intro value
      exact ra_imag_total parts z value (hparts.2 value)
  · rw [multiplyComplexBoolRecursive.eq_def]
    unfold multiplyComplexBool
    dsimp only
    apply ra_initial_real state parts z
    intro real
    apply ra_finishes_bind
    · split
      · exact (ra_call_keeps state ["real"] 1 "operation" (fun _ => none) (ops.operation real x))
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (hsafe _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro r
    apply ra_finishes_bind (ra_imag_keeps state parts z z)
    intro imag
    apply ra_finishes_bind
    · split
      · exact (ra_call_keeps state ["real"] 1 "operation" (fun _ => none) (ops.operation imag x))
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (hsafe _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro i
    exact ra_call_finishes state ["real"] 1 "construct" (ops.construct r i)

theorem MixedMultiplyComplexBoolRecursiveEffects_proven : MixedMultiplyComplexBoolRecursiveEffects :=
  MixedMultiplyComplexBoolRecursiveEffectsReasonable_proven

theorem MixedAddRealComplexRecursiveEffectsReasonable_proven :
    MixedAddRealComplexRecursiveEffectsReasonable := by
  intro E S Scalar A R Result ops self parts x z state
  let queries := MixedRecursiveParts (Result := Result) parts z "real" "imag" (some 0) none
  let observed : ScalarLeftOps (MixedObservedM E S Nat Result) Scalar A R Result :=
    { operation := fun a b => MixedRecursiveCall "operation" (fun _ => none) (ops.operation a b)
      construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
  change MixedRecursiveAudit _ ["real"] state
    (addRealComplexRecursive observed self x z queries (MixedStart state 0))
  have hsafe : ∀ (x : Scalar) (z : Complex A), RAFinishes state ["real"] 1
      (addRealComplexRecursive observed self x z queries) := by
    apply ra_addRealComplex_safe state ["real"] 1 observed self queries
    · intro a b
      exact ra_call_keeps state ["real"] 1 "operation" (fun _ => none) (ops.operation a b)
    · intro a b
      exact ra_call_finishes state ["real"] 1 "construct" (ops.construct a b)
    · intro value
      exact ra_real_keeps state parts z value
    · intro value
      exact ra_imag_keeps state parts z value
  apply ra_audit state ["real"] 1
    (action := addRealComplexRecursive observed self x z queries)
  · intro finite
    obtain ⟨hself, hparts, hoperation, hconstruct⟩ := finite
    apply ra_addRealComplex_total observed self queries hself
    · intro a b
      exact ra_call_total "operation" (fun _ => none) (ops.operation a b) (hoperation a b)
    · intro a b
      exact ra_call_total "construct" some (ops.construct a b) (hconstruct a b)
    · intro value
      exact ra_real_total parts z value (hparts.1 value)
    · intro value
      exact ra_imag_total parts z value (hparts.2 value)
  · rw [addRealComplexRecursive.eq_def]
    unfold addRealComplex
    dsimp only
    apply ra_initial_real state parts z
    intro real
    apply ra_finishes_bind
    · split
      · exact (ra_call_keeps state ["real"] 1 "operation" (fun _ => none) (ops.operation x real))
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (hsafe _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro r
    apply ra_finishes_bind (ra_imag_keeps state parts z z)
    intro imag
    exact ra_call_finishes state ["real"] 1 "construct" (ops.construct r imag)

theorem MixedAddRealComplexRecursiveEffects_proven : MixedAddRealComplexRecursiveEffects :=
  MixedAddRealComplexRecursiveEffectsReasonable_proven

theorem MixedSubtractRealComplexRecursiveEffectsReasonable_proven :
    MixedSubtractRealComplexRecursiveEffectsReasonable := by
  intro E S Scalar A Difference Converted Negative Result ops self parts x z state
  let queries := MixedRecursiveParts (Result := Result) parts z "real" "imag" (some 0) none
  let observed : RealSubtractOps (MixedObservedM E S Nat Result) Scalar A Difference Converted Negative Result :=
    { subtract := fun a b => MixedRecursiveCall "subtract" (fun _ => none) (ops.subtract a b)
      oftype := fun a b => MixedRecursiveCall "oftype" (fun _ => none) (ops.oftype a b)
      negate := fun a => MixedRecursiveCall "negate" (fun _ => none) (ops.negate a)
      construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
  change MixedRecursiveAudit _ ["real"] state
    (subtractRealComplexRecursive observed self x z queries (MixedStart state 0))
  have hsafe : ∀ (x : Scalar) (z : Complex A), RAFinishes state ["real"] 1
      (subtractRealComplexRecursive observed self x z queries) := by
    apply ra_subtractRealComplex_safe state ["real"] 1 observed self queries
    · intro a b
      exact ra_call_keeps state ["real"] 1 "subtract" (fun _ => none) (ops.subtract a b)
    · intro a b
      exact ra_call_keeps state ["real"] 1 "oftype" (fun _ => none) (ops.oftype a b)
    · intro a
      exact ra_call_keeps state ["real"] 1 "negate" (fun _ => none) (ops.negate a)
    · intro a b
      exact ra_call_finishes state ["real"] 1 "construct" (ops.construct a b)
    · intro value
      exact ra_real_keeps state parts z value
    · intro value
      exact ra_imag_keeps state parts z value
  apply ra_audit state ["real"] 1
    (action := subtractRealComplexRecursive observed self x z queries)
  · intro finite
    obtain ⟨hself, hparts, hsubtract, hoftype, hnegate, hconstruct⟩ := finite
    apply ra_subtractRealComplex_total observed self queries hself
    · intro a b
      exact ra_call_total "subtract" (fun _ => none) (ops.subtract a b) (hsubtract a b)
    · intro a b
      exact ra_call_total "oftype" (fun _ => none) (ops.oftype a b) (hoftype a b)
    · intro a
      exact ra_call_total "negate" (fun _ => none) (ops.negate a) (hnegate a)
    · intro a b
      exact ra_call_total "construct" some (ops.construct a b) (hconstruct a b)
    · intro value
      exact ra_real_total parts z value (hparts.1 value)
    · intro value
      exact ra_imag_total parts z value (hparts.2 value)
  · rw [subtractRealComplexRecursive.eq_def]
    unfold subtractRealComplex
    dsimp only
    apply ra_initial_real state parts z
    intro real
    apply ra_finishes_bind
    · split
      · exact (ra_call_keeps state ["real"] 1 "subtract" (fun _ => none) (ops.subtract x real))
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (hsafe _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro r
    apply ra_finishes_bind (ra_imag_keeps state parts z z)
    intro imag
    apply ra_finishes_bind (ra_call_keeps state ["real"] 1 "oftype" (fun _ => none) (ops.oftype r imag))
    intro converted
    apply ra_finishes_bind (ra_call_keeps state ["real"] 1 "negate" (fun _ => none) (ops.negate converted))
    intro i
    exact ra_call_finishes state ["real"] 1 "construct" (ops.construct r i)

theorem MixedSubtractRealComplexRecursiveEffects_proven : MixedSubtractRealComplexRecursiveEffects :=
  MixedSubtractRealComplexRecursiveEffectsReasonable_proven

theorem MixedSubtractComplexRealRecursiveEffectsReasonable_proven :
    MixedSubtractComplexRealRecursiveEffectsReasonable := by
  intro E S A Scalar R Result ops self parts z x state
  let queries := MixedRecursiveParts (Result := Result) parts z "real" "imag" (some 0) none
  let observed : ScalarRightOps (MixedObservedM E S Nat Result) A Scalar R Result :=
    { operation := fun a b => MixedRecursiveCall "operation" (fun _ => none) (ops.operation a b)
      construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
  change MixedRecursiveAudit _ ["real"] state
    (subtractComplexRealRecursive observed self z x queries (MixedStart state 0))
  have hsafe : ∀ (z : Complex A) (x : Scalar), RAFinishes state ["real"] 1
      (subtractComplexRealRecursive observed self z x queries) := by
    apply ra_subtractComplexReal_safe state ["real"] 1 observed self queries
    · intro a b
      exact ra_call_keeps state ["real"] 1 "operation" (fun _ => none) (ops.operation a b)
    · intro a b
      exact ra_call_finishes state ["real"] 1 "construct" (ops.construct a b)
    · intro value
      exact ra_real_keeps state parts z value
    · intro value
      exact ra_imag_keeps state parts z value
  apply ra_audit state ["real"] 1
    (action := subtractComplexRealRecursive observed self z x queries)
  · intro finite
    obtain ⟨hself, hparts, hoperation, hconstruct⟩ := finite
    apply ra_subtractComplexReal_total observed self queries hself
    · intro a b
      exact ra_call_total "operation" (fun _ => none) (ops.operation a b) (hoperation a b)
    · intro a b
      exact ra_call_total "construct" some (ops.construct a b) (hconstruct a b)
    · intro value
      exact ra_real_total parts z value (hparts.1 value)
    · intro value
      exact ra_imag_total parts z value (hparts.2 value)
  · rw [subtractComplexRealRecursive.eq_def]
    unfold subtractComplexReal
    dsimp only
    apply ra_initial_real state parts z
    intro real
    apply ra_finishes_bind
    · split
      · exact (ra_call_keeps state ["real"] 1 "operation" (fun _ => none) (ops.operation real x))
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (hsafe _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro r
    apply ra_finishes_bind (ra_imag_keeps state parts z z)
    intro imag
    exact ra_call_finishes state ["real"] 1 "construct" (ops.construct r imag)

theorem MixedSubtractComplexRealRecursiveEffects_proven : MixedSubtractComplexRealRecursiveEffects :=
  MixedSubtractComplexRealRecursiveEffectsReasonable_proven

theorem MixedMultiplyRealComplexRecursiveEffectsReasonable_proven :
    MixedMultiplyRealComplexRecursiveEffectsReasonable := by
  intro E S Scalar A Product Result ops self parts x z state
  let queries := MixedRecursiveParts (Result := Result) parts z "real" "imag" (some 0) none
  let observed : ScaleLeftOps (MixedObservedM E S Nat Result) Scalar A Product Result :=
    { operation := fun a b => MixedRecursiveCall "operation" (fun _ => none) (ops.operation a b)
      construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
  change MixedRecursiveAudit _ ["real"] state
    (multiplyRealComplexRecursive observed self x z queries (MixedStart state 0))
  have hsafe : ∀ (x : Scalar) (z : Complex A), RAFinishes state ["real"] 1
      (multiplyRealComplexRecursive observed self x z queries) := by
    apply ra_multiplyRealComplex_safe state ["real"] 1 observed self queries
    · intro a b
      exact ra_call_keeps state ["real"] 1 "operation" (fun _ => none) (ops.operation a b)
    · intro a b
      exact ra_call_finishes state ["real"] 1 "construct" (ops.construct a b)
    · intro value
      exact ra_real_keeps state parts z value
    · intro value
      exact ra_imag_keeps state parts z value
  apply ra_audit state ["real"] 1
    (action := multiplyRealComplexRecursive observed self x z queries)
  · intro finite
    obtain ⟨hself, hparts, hoperation, hconstruct⟩ := finite
    apply ra_multiplyRealComplex_total observed self queries hself
    · intro a b
      exact ra_call_total "operation" (fun _ => none) (ops.operation a b) (hoperation a b)
    · intro a b
      exact ra_call_total "construct" some (ops.construct a b) (hconstruct a b)
    · intro value
      exact ra_real_total parts z value (hparts.1 value)
    · intro value
      exact ra_imag_total parts z value (hparts.2 value)
  · rw [multiplyRealComplexRecursive.eq_def]
    unfold multiplyRealComplex
    dsimp only
    apply ra_initial_real state parts z
    intro real
    apply ra_finishes_bind
    · split
      · exact (ra_call_keeps state ["real"] 1 "operation" (fun _ => none) (ops.operation x real))
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (hsafe _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro r
    apply ra_finishes_bind (ra_imag_keeps state parts z z)
    intro imag
    apply ra_finishes_bind
    · split
      · exact (ra_call_keeps state ["real"] 1 "operation" (fun _ => none) (ops.operation x imag))
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (hsafe _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro i
    exact ra_call_finishes state ["real"] 1 "construct" (ops.construct r i)

theorem MixedMultiplyRealComplexRecursiveEffects_proven : MixedMultiplyRealComplexRecursiveEffects :=
  MixedMultiplyRealComplexRecursiveEffectsReasonable_proven

theorem MixedMuladdComplexRealRealRecursiveEffectsReasonable_proven :
    MixedMuladdComplexRealRealRecursiveEffectsReasonable := by
  intro E S A X Y R I Result ops self parts z x y state
  let queries := MixedRecursiveParts (Result := Result) parts z "real" "imag" (some 0) none
  let observed : MuladdComplexRealRealOps (MixedObservedM E S Nat Result) A X Y R I Result :=
    { muladd := fun a b c => MixedRecursiveCall "muladd" (fun _ => none) (ops.muladd a b c)
      multiply := fun a b => MixedRecursiveCall "multiply" (fun _ => none) (ops.multiply a b)
      construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
  change MixedRecursiveAudit _ ["real"] state
    (muladdComplexRealRealRecursive observed self z x y queries (MixedStart state 0))
  have hsafe : ∀ (z : Complex A) (x : X) (y : Y), RAFinishes state ["real"] 1
      (muladdComplexRealRealRecursive observed self z x y queries) := by
    apply ra_muladdComplexRealReal_safe state ["real"] 1 observed self queries
    · intro a b c
      exact ra_call_keeps state ["real"] 1 "muladd" (fun _ => none) (ops.muladd a b c)
    · intro a b
      exact ra_call_keeps state ["real"] 1 "multiply" (fun _ => none) (ops.multiply a b)
    · intro a b
      exact ra_call_finishes state ["real"] 1 "construct" (ops.construct a b)
    · intro value
      exact ra_real_keeps state parts z value
    · intro value
      exact ra_imag_keeps state parts z value
  apply ra_audit state ["real"] 1
    (action := muladdComplexRealRealRecursive observed self z x y queries)
  · intro finite
    obtain ⟨hself, hparts, hmuladd, hmultiply, hconstruct⟩ := finite
    apply ra_muladdComplexRealReal_total observed self queries hself
    · intro a b c
      exact ra_call_total "muladd" (fun _ => none) (ops.muladd a b c) (hmuladd a b c)
    · intro a b
      exact ra_call_total "multiply" (fun _ => none) (ops.multiply a b) (hmultiply a b)
    · intro a b
      exact ra_call_total "construct" some (ops.construct a b) (hconstruct a b)
    · intro value
      exact ra_real_total parts z value (hparts.1 value)
    · intro value
      exact ra_imag_total parts z value (hparts.2 value)
  · rw [muladdComplexRealRealRecursive.eq_def]
    unfold muladdComplexRealReal
    dsimp only
    apply ra_initial_real state parts z
    intro real
    apply ra_finishes_bind
    · split
      · exact (ra_call_keeps state ["real"] 1 "muladd" (fun _ => none) (ops.muladd real x y))
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (hsafe _ _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro r
    apply ra_finishes_bind (ra_imag_keeps state parts z z)
    intro imag
    apply ra_finishes_bind (ra_call_keeps state ["real"] 1 "multiply" (fun _ => none) (ops.multiply imag x))
    intro i
    exact ra_call_finishes state ["real"] 1 "construct" (ops.construct r i)

theorem MixedMuladdComplexRealRealRecursiveEffects_proven : MixedMuladdComplexRealRealRecursiveEffects :=
  MixedMuladdComplexRealRealRecursiveEffectsReasonable_proven

theorem MixedMuladdRealRealComplexRecursiveEffectsReasonable_proven :
    MixedMuladdRealRealComplexRecursiveEffectsReasonable := by
  intro E S X Y A R Result ops self parts x y z state
  let queries := MixedRecursiveParts (Result := Result) parts z "real" "imag" (some 0) none
  let observed : MuladdRealRealComplexOps (MixedObservedM E S Nat Result) X Y A R Result :=
    { muladd := fun a b c => MixedRecursiveCall "muladd" (fun _ => none) (ops.muladd a b c)
      construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
  change MixedRecursiveAudit _ ["real"] state
    (muladdRealRealComplexRecursive observed self x y z queries (MixedStart state 0))
  have hsafe : ∀ (x : X) (y : Y) (z : Complex A), RAFinishes state ["real"] 1
      (muladdRealRealComplexRecursive observed self x y z queries) := by
    apply ra_muladdRealRealComplex_safe state ["real"] 1 observed self queries
    · intro a b c
      exact ra_call_keeps state ["real"] 1 "muladd" (fun _ => none) (ops.muladd a b c)
    · intro a b
      exact ra_call_finishes state ["real"] 1 "construct" (ops.construct a b)
    · intro value
      exact ra_real_keeps state parts z value
    · intro value
      exact ra_imag_keeps state parts z value
  apply ra_audit state ["real"] 1
    (action := muladdRealRealComplexRecursive observed self x y z queries)
  · intro finite
    obtain ⟨hself, hparts, hmuladd, hconstruct⟩ := finite
    apply ra_muladdRealRealComplex_total observed self queries hself
    · intro a b c
      exact ra_call_total "muladd" (fun _ => none) (ops.muladd a b c) (hmuladd a b c)
    · intro a b
      exact ra_call_total "construct" some (ops.construct a b) (hconstruct a b)
    · intro value
      exact ra_real_total parts z value (hparts.1 value)
    · intro value
      exact ra_imag_total parts z value (hparts.2 value)
  · rw [muladdRealRealComplexRecursive.eq_def]
    unfold muladdRealRealComplex
    dsimp only
    apply ra_initial_real state parts z
    intro real
    apply ra_finishes_bind
    · split
      · exact (ra_call_keeps state ["real"] 1 "muladd" (fun _ => none) (ops.muladd x y real))
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (hsafe _ _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro r
    apply ra_finishes_bind (ra_imag_keeps state parts z z)
    intro imag
    exact ra_call_finishes state ["real"] 1 "construct" (ops.construct r imag)

theorem MixedMuladdRealRealComplexRecursiveEffects_proven : MixedMuladdRealRealComplexRecursiveEffects :=
  MixedMuladdRealRealComplexRecursiveEffectsReasonable_proven

theorem MixedDivideComplexRealRecursiveEffectsReasonable_proven :
    MixedDivideComplexRealRecursiveEffectsReasonable := by
  intro E S A Scalar Product Result ops self parts z x state
  let queries := MixedRecursiveParts (Result := Result) parts z "real" "imag" (some 0) none
  let observed : ScaleRightOps (MixedObservedM E S Nat Result) A Scalar Product Result :=
    { operation := fun a b => MixedRecursiveCall "operation" (fun _ => none) (ops.operation a b)
      construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
  change MixedRecursiveAudit _ ["real"] state
    (divideComplexRealRecursive observed self z x queries (MixedStart state 0))
  have hsafe : ∀ (z : Complex A) (x : Scalar), RAFinishes state ["real"] 1
      (divideComplexRealRecursive observed self z x queries) := by
    apply ra_divideComplexReal_safe state ["real"] 1 observed self queries
    · intro a b
      exact ra_call_keeps state ["real"] 1 "operation" (fun _ => none) (ops.operation a b)
    · intro a b
      exact ra_call_finishes state ["real"] 1 "construct" (ops.construct a b)
    · intro value
      exact ra_real_keeps state parts z value
    · intro value
      exact ra_imag_keeps state parts z value
  apply ra_audit state ["real"] 1
    (action := divideComplexRealRecursive observed self z x queries)
  · intro finite
    obtain ⟨hself, hparts, hoperation, hconstruct⟩ := finite
    apply ra_divideComplexReal_total observed self queries hself
    · intro a b
      exact ra_call_total "operation" (fun _ => none) (ops.operation a b) (hoperation a b)
    · intro a b
      exact ra_call_total "construct" some (ops.construct a b) (hconstruct a b)
    · intro value
      exact ra_real_total parts z value (hparts.1 value)
    · intro value
      exact ra_imag_total parts z value (hparts.2 value)
  · rw [divideComplexRealRecursive.eq_def]
    unfold divideComplexReal
    dsimp only
    apply ra_initial_real state parts z
    intro real
    apply ra_finishes_bind
    · split
      · exact (ra_call_keeps state ["real"] 1 "operation" (fun _ => none) (ops.operation real x))
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (hsafe _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro r
    apply ra_finishes_bind (ra_imag_keeps state parts z z)
    intro imag
    apply ra_finishes_bind
    · split
      · exact (ra_call_keeps state ["real"] 1 "operation" (fun _ => none) (ops.operation imag x))
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (hsafe _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro i
    exact ra_call_finishes state ["real"] 1 "construct" (ops.construct r i)

theorem MixedDivideComplexRealRecursiveEffects_proven : MixedDivideComplexRealRecursiveEffects :=
  MixedDivideComplexRealRecursiveEffectsReasonable_proven

theorem MixedMuladdComplexRealComplexRecursiveEffectsReasonable_proven :
    MixedMuladdComplexRealComplexRecursiveEffectsReasonable := by
  intro E S A X B Part Result ops self partsA partsB z x w state
  let opening := ["z.real", "w.real"]
  let queriesA := MixedRecursiveParts (Result := Result) partsA z "z.real" "z.imag" (some 0) none
  let queriesB := MixedRecursiveParts (Result := Result) partsB w "w.real" "w.imag" (some 1) none
  let observed : MuladdComplexRealComplexOps (MixedObservedM E S Nat Result) A X B Part Result :=
    { muladd := fun a b c => MixedRecursiveCall "muladd" (fun _ => none) (ops.muladd a b c)
      construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
  change MixedRecursiveAudit _ opening state
    (muladdComplexRealComplexRecursive observed self z x w queriesA queriesB (MixedStart state 0))
  have hAr : ∀ value, RAKeeps state opening 2 (queriesA.real value) := by
    intro value
    exact ra_index_keeps state opening 2 0 (by omega) "z.real" z value (partsA.real value)
  have hAi : ∀ value, RAKeeps state opening 2 (queriesA.imag value) := by
    intro value
    exact ra_unindexed_keeps state opening 2 "z.imag" z value (partsA.imag value)
  have hBr : ∀ value, RAKeeps state opening 2 (queriesB.real value) := by
    intro value
    exact ra_index_keeps state opening 2 1 (by omega) "w.real" w value (partsB.real value)
  have hBi : ∀ value, RAKeeps state opening 2 (queriesB.imag value) := by
    intro value
    exact ra_unindexed_keeps state opening 2 "w.imag" w value (partsB.imag value)
  have hmuladd : ∀ a b c, RAKeeps state opening 2 (observed.muladd a b c) := by
    intro a b c
    exact ra_call_keeps state opening 2 "muladd" (fun _ => none) (ops.muladd a b c)
  have hconstruct : ∀ a b, RAFinishes state opening 2 (observed.construct a b) := by
    intro a b
    exact ra_call_finishes state opening 2 "construct" (ops.construct a b)
  have hsafe := ra_muladdComplexRealComplex_safe state opening 2 observed self queriesA queriesB
    hmuladd hconstruct hAr hAi hBr hBi
  apply ra_audit state opening 2
    (action := muladdComplexRealComplexRecursive observed self z x w queriesA queriesB)
  · intro finite
    obtain ⟨hself, hpartsA, hpartsB, hmuladdTotal, hconstructTotal⟩ := finite
    apply ra_muladdComplexRealComplex_total observed self queriesA queriesB hself
    · intro a b c
      exact ra_call_total "muladd" (fun _ => none) (ops.muladd a b c) (hmuladdTotal a b c)
    · intro a b
      exact ra_call_total "construct" some (ops.construct a b) (hconstructTotal a b)
    · intro value
      dsimp only [queriesA, queriesB, MixedRecursiveParts]
      exact ra_observe_total _ _ _ _ _ (hpartsA.1 value)
    · intro value
      dsimp only [queriesA, queriesB, MixedRecursiveParts]
      exact ra_observe_total _ _ _ _ _ (hpartsA.2 value)
    · intro value
      dsimp only [queriesA, queriesB, MixedRecursiveParts]
      exact ra_observe_total _ _ _ _ _ (hpartsB.1 value)
    · intro value
      dsimp only [queriesA, queriesB, MixedRecursiveParts]
      exact ra_observe_total _ _ _ _ _ (hpartsB.2 value)
  · rw [muladdComplexRealComplexRecursive.eq_def]
    unfold muladdComplexRealComplex
    dsimp only
    apply ra_initial_two state partsA partsB z w
    intro zr wr
    apply ra_finishes_bind
    · split
      · exact (hmuladd zr x wr)
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (hsafe _ _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro r
    apply ra_finishes_bind (hAi z)
    intro zi
    apply ra_finishes_bind (hBi w)
    intro wi
    apply ra_finishes_bind
    · split
      · exact (hmuladd zi x wi)
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (hsafe _ _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (self.embedReturn value)
    intro i
    exact hconstruct r i

theorem MixedMuladdComplexRealComplexRecursiveEffects_proven :
    MixedMuladdComplexRealComplexRecursiveEffects :=
  MixedMuladdComplexRealComplexRecursiveEffectsReasonable_proven

theorem MixedMuladdComplexComplexRealRecursiveEffectsReasonable_proven :
    MixedMuladdComplexComplexRealRecursiveEffectsReasonable := by
  intro E S A B X Difference Negative Product R I Result ops selfReal selfImag partsA partsB z w x state
  let opening := ["z.real", "w.real", "z.imag", "w.imag"]
  let queriesA := MixedRecursiveParts (Result := Result) partsA z "z.real" "z.imag" (some 0) (some 2)
  let queriesB := MixedRecursiveParts (Result := Result) partsB w "w.real" "w.imag" (some 1) (some 3)
  let observed : MuladdComplexComplexRealOps (MixedObservedM E S Nat Result)
      A B X Difference Negative Product R I Result :=
    { mulsub := fun a b c => MixedRecursiveCall "mulsub" (fun _ => none) (ops.mulsub a b c)
      negate := fun a => MixedRecursiveCall "negate" (fun _ => none) (ops.negate a)
      muladdReal := fun a b c => MixedRecursiveCall "muladdReal" (fun _ => none) (ops.muladdReal a b c)
      multiply := fun a b => MixedRecursiveCall "multiply" (fun _ => none) (ops.multiply a b)
      muladdImag := fun a b c => MixedRecursiveCall "muladdImag" (fun _ => none) (ops.muladdImag a b c)
      construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
  change MixedRecursiveAudit _ opening state
    (muladdComplexComplexRealRecursive observed selfReal selfImag z w x queriesA queriesB
      (MixedStart state 0))
  have hAr : ∀ value, RAKeeps state opening 4 (queriesA.real value) := by
    intro value
    exact ra_index_keeps state opening 4 0 (by omega) "z.real" z value (partsA.real value)
  have hAi : ∀ value, RAKeeps state opening 4 (queriesA.imag value) := by
    intro value
    exact ra_index_keeps state opening 4 2 (by omega) "z.imag" z value (partsA.imag value)
  have hBr : ∀ value, RAKeeps state opening 4 (queriesB.real value) := by
    intro value
    exact ra_index_keeps state opening 4 1 (by omega) "w.real" w value (partsB.real value)
  have hBi : ∀ value, RAKeeps state opening 4 (queriesB.imag value) := by
    intro value
    exact ra_index_keeps state opening 4 3 (by omega) "w.imag" w value (partsB.imag value)
  have hmulsub : ∀ a b c, RAKeeps state opening 4 (observed.mulsub a b c) := by
    intro a b c
    exact ra_call_keeps state opening 4 "mulsub" (fun _ => none) (ops.mulsub a b c)
  have hnegate : ∀ a, RAKeeps state opening 4 (observed.negate a) := by
    intro a
    exact ra_call_keeps state opening 4 "negate" (fun _ => none) (ops.negate a)
  have hmuladdReal : ∀ a b c, RAKeeps state opening 4 (observed.muladdReal a b c) := by
    intro a b c
    exact ra_call_keeps state opening 4 "muladdReal" (fun _ => none) (ops.muladdReal a b c)
  have hmultiply : ∀ a b, RAKeeps state opening 4 (observed.multiply a b) := by
    intro a b
    exact ra_call_keeps state opening 4 "multiply" (fun _ => none) (ops.multiply a b)
  have hmuladdImag : ∀ a b c, RAKeeps state opening 4 (observed.muladdImag a b c) := by
    intro a b c
    exact ra_call_keeps state opening 4 "muladdImag" (fun _ => none) (ops.muladdImag a b c)
  have hconstruct : ∀ a b, RAFinishes state opening 4 (observed.construct a b) := by
    intro a b
    exact ra_call_finishes state opening 4 "construct" (ops.construct a b)
  have hsafe := ra_muladdComplexComplexReal_safe state opening 4 observed selfReal selfImag
    queriesA queriesB hmulsub hnegate hmuladdReal hmultiply hmuladdImag hconstruct hAr hAi hBr hBi
  apply ra_audit state opening 4
    (action := muladdComplexComplexRealRecursive observed selfReal selfImag z w x queriesA queriesB)
  · intro finite
    obtain ⟨hselfReal, hselfImag, hpartsA, hpartsB, hmulsubTotal, hnegateTotal,
      hmuladdRealTotal, hmultiplyTotal, hmuladdImagTotal, hconstructTotal⟩ := finite
    apply ra_muladdComplexComplexReal_total observed selfReal selfImag queriesA queriesB
      hselfReal hselfImag
    · intro a b c
      exact ra_call_total "mulsub" (fun _ => none) (ops.mulsub a b c) (hmulsubTotal a b c)
    · intro a
      exact ra_call_total "negate" (fun _ => none) (ops.negate a) (hnegateTotal a)
    · intro a b c
      exact ra_call_total "muladdReal" (fun _ => none) (ops.muladdReal a b c) (hmuladdRealTotal a b c)
    · intro a b
      exact ra_call_total "multiply" (fun _ => none) (ops.multiply a b) (hmultiplyTotal a b)
    · intro a b c
      exact ra_call_total "muladdImag" (fun _ => none) (ops.muladdImag a b c) (hmuladdImagTotal a b c)
    · intro a b
      exact ra_call_total "construct" some (ops.construct a b) (hconstructTotal a b)
    · intro value
      dsimp only [queriesA, queriesB, MixedRecursiveParts]
      exact ra_observe_total _ _ _ _ _ (hpartsA.1 value)
    · intro value
      dsimp only [queriesA, queriesB, MixedRecursiveParts]
      exact ra_observe_total _ _ _ _ _ (hpartsA.2 value)
    · intro value
      dsimp only [queriesA, queriesB, MixedRecursiveParts]
      exact ra_observe_total _ _ _ _ _ (hpartsB.1 value)
    · intro value
      dsimp only [queriesA, queriesB, MixedRecursiveParts]
      exact ra_observe_total _ _ _ _ _ (hpartsB.2 value)
  · rw [muladdComplexComplexRealRecursive.eq_def]
    unfold muladdComplexComplexReal
    dsimp only
    apply ra_initial_four state partsA partsB z w
    intro zr₁ wr₁ zi₁ wi₁
    apply ra_finishes_bind (hmulsub zi₁ wi₁ x)
    intro difference
    apply ra_finishes_bind (hnegate difference)
    intro negative
    apply ra_finishes_bind
    · split
      · exact (hmuladdReal zr₁ wr₁ negative)
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (hsafe _ _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (selfReal.embedReturn value)
    intro r
    apply ra_finishes_bind (hAr z)
    intro zr₂
    apply ra_finishes_bind (hBi w)
    intro wi₂
    apply ra_finishes_bind (hAi z)
    intro zi₂
    apply ra_finishes_bind (hBr w)
    intro wr₂
    apply ra_finishes_bind (hmultiply zi₂ wr₂)
    intro product
    apply ra_finishes_bind
    · split
      · exact (hmuladdImag zr₂ wi₂ product)
      · apply ra_keeps_bind
        · exact ra_finishes_keeps (hsafe _ _ _)
        · intro value
          exact ra_pure_keeps _ _ _ (selfImag.embedReturn value)
    intro i
    exact hconstruct r i

theorem MixedMuladdComplexComplexRealRecursiveEffects_proven :
    MixedMuladdComplexComplexRealRecursiveEffects :=
  MixedMuladdComplexComplexRealRecursiveEffectsReasonable_proven

/- Registry-entry proofs: Integer inverse. -/

theorem MiddleIntegerInverseReasonable_proven : MiddleIntegerInverseReasonable := by
  refine ⟨integerInverse_audit, ?_⟩
  intro State t z state _ _
  exact integerInverse_native State t z state

theorem MiddleIntegerInverse_proven : MiddleIntegerInverse :=
  ⟨integerInverse_audit, integerInverse_native⟩

end JuliaLean.Proofs.base.complex.Models2Group9
namespace JuliaLean.Proofs.base.complex

open JuliaLean.Registry

/-! ## Registry entries for `base/complex.jl` -/

end JuliaLean.Proofs.base.complex

namespace JuliaLean.Proofs.base.complex
def entries : List JuliaLean.Registry.Entry := [
  -- Refuted (6)
  { id := "complex-div-real-divisor", juliaFile := "base/complex.jl"
    juliaFns := ["/(::ComplexF64, ::ComplexF64)", "/(::Complex, ::Real)"]
    statement := "For finite z and finite nonzero real x, z / complex(x, 0.0) equals the componentwise quotient z / x."
    source := "invariant (real-valued complex divisor behaves like real division); issue #48457"
    status := .refuted, prop := ``DivRealDivisor, thm := some ``divRealDivisor_refuted
    rprop := some ``DivRealDivisorReasonable, rweaken := some ``DivRealDivisorReasonable_weaken,
    rstatus := .refuted, rthm := some ``DivRealDivisorReasonable_refuted,
    refutationEvidence := .runtime,
    issue := "#48457 (closed, same 49.0 example)"
    notes := "complex(49.0,0.0)/complex(49.0,0.0) == 0.9999999999999999+0.0im because robust_cdiv2 multiplies by t = 1/c. The / docstring defines x/y as x*inv(y), so P3." },
  { id := "complex-div-spurious-nan", juliaFile := "base/complex.jl"
    juliaFns := ["/(::ComplexF64, ::ComplexF64)", "robust_cdiv2", "scaling_cdiv", "scaleargs_cdiv"]
    statement := "For finite z and finite nonzero w, real(z/w) is not NaN when the exact real part of z/w is at most floatmax in magnitude."
    source := "invariant; base/complex.jl:394-396 (scaled robust division); issue #5979"
    status := .refuted, prop := ``DivNoSpuriousNaN, thm := some ``divNoSpuriousNaN_refuted
    rprop := some ``DivNoSpuriousNaNReasonable, rweaken := some ``DivNoSpuriousNaNReasonable_weaken,
    rstatus := .proven, rthm := some ``divNoSpuriousNaNReasonable_proven,
    issue := "related #5979 (closed), #22983 (closed); none found for this case"
    notes := "complex(1.0, 2.0^1000)/complex(2.0^-40, 0.0) == NaN + Inf*im: robust_cdiv2's r == 0 branch evaluates 0*(b/c) = 0*Inf. Also (Inf+0im)/(1+0im) == Inf + NaN*im." },
  { id := "complex-div-subnormal-ratio", juliaFile := "base/complex.jl"
    juliaFns := ["/(::ComplexF64, ::ComplexF64)", "robust_cdiv1", "cdiv", "scaling_cdiv", "scaleargs_cdiv"]
    statement := "For finite z = a+bi and nonzero finite w = c+di whose exact real quotient is a normal binary64 magnitude, real(z/w) is finite with absolute error at most 2^-20 * (|ac|+|bd|)/(c^2+d^2)."
    source := "base/complex.jl:394-396,461-475; Baudin and Smith, arXiv:1210.4539v2, sections 3.2, 3.5 and 3.6"
    status := .refuted, prop := ``DivComponentAccurate, thm := some ``divComponentAccurate_refuted
    rprop := some ``DivComponentAccurateReasonable, rweaken := some ``DivComponentAccurateReasonable_weaken,
    rstatus := .todo, rthm := none,
    issue := "none found (queries: complex division accuracy, complex division underflow, complex division subnormal, robust complex division); related #5072"
    notes := "complex(2.0^1000, 0.0)/complex(3*nextfloat(0.0), 2.0) has real part 2^-74 instead of about 3*2^-76: r = c/d underflows gradually. Normwise accurate, so P3." },
  { id := "complex-int-div-typemin", juliaFile := "base/complex.jl"
    juliaFns := ["/(::Complex{T}, ::Complex{T}) where T<:Real"]
    statement := "Complex{Int} division by a nonzero divisor never returns a NaN component."
    source := "invariant; base/docs/basedocs.jl:3552 (floating-point results for integer arguments)"
    status := .refuted, prop := ``IntDivNoNaN, thm := some ``intDivNoNaN_refuted
    rprop := some ``IntDivNoNaNReasonable, rweaken := some ``IntDivNoNaNReasonable_weaken,
    rstatus := .proven, rthm := some ``intDivNoNaNReasonable_proven,
    issue := "none found (queries: complex typemin, Complex Int division, complex integer division NaN, complex division NaN)"
    notes := "Complex(1,0)/Complex(typemin(Int),0) == NaN + NaN*im: abs(typemin) wraps negative, so base/complex.jl:368 takes the branch dividing by the zero component." },
  { id := "complex-pow-typemin", juliaFile := "base/complex.jl"
    juliaFns := ["^(::Complex{<:AbstractFloat}, ::Integer)", "power_by_squaring"]
    statement := "z^n for z::ComplexF64 and n::Int returns normally for every z and n."
    source := "invariant; real analogue fixed in #57464"
    status := .refuted, prop := ``PowIntTotal, thm := some ``powIntTotal_refuted
    rprop := some ``PowIntTotalReasonable, rweaken := some ``PowIntTotalReasonable_weaken,
    rstatus := .proven, rthm := some ``powIntTotalReasonable_proven,
    issue := "none found (queries: complex power typemin, power_by_squaring typemin, complex typemin); related #57464 (closed, Float32/Float16)"
    notes := "complex(2.0,0.0)^typemin(Int) throws DomainError because -typemin(Int) wraps; 2.0^typemin(Int) == 0.0." },
  { id := "complex-muladd-exact", juliaFile := "base/complex.jl"
    juliaFns := ["muladd(::Complex, ::Complex, ::Complex)", "_mulsub(a::T, b::T, c::T) where {T<:Real}"]
    statement := "When every product, difference and sum in z*w + x is exact, muladd(z, w, x) == z*w + x."
    source := "base/math.jl:1248-1252 (muladd docstring)"
    status := .refuted, prop := ``MuladdExact, thm := some ``muladdExact_refuted
    rprop := some ``MuladdExactReasonable, rweaken := some ``MuladdExactReasonable_weaken,
    rstatus := .refuted, rthm := some ``MuladdExactReasonable_refuted,
    refutationEvidence := .runtime,
    issue := "none found (queries: complex muladd, muladd complex, PR complex muladd); related #59684 (closed), PR #62005 (open)"
    notes := "z = w = 2^30 + 2^30im, x = 1: muladd gives 0 + 2^61im, z*w + x gives 1 + 2^61im. The complex muladd reassociates real(z)*real(w) - (imag(z)*imag(w) - real(x))." },
  -- Proven (18)
  { id := "complex-conj-involution", juliaFile := "base/complex.jl"
    juliaFns := ["conj(::Complex)"]
    statement := "conj(conj(z)) is bit-identical to z for every ComplexF64 and Complex{T}, and conj is a ring automorphism on Gaussian integers Complex{T}."
    source := "base/complex.jl:268-280 (conj docstring)"
    status := .proven, prop := ``ConjInvolution, thm := some ``conjInvolution_proven },
  { id := "complex-isequal-hash", juliaFile := "base/complex.jl"
    juliaFns := ["hash(::Complex, ::UInt)", "isequal(::Complex, ::Complex)", "isequal(::Complex, ::Real)", "isequal(::Real, ::Complex)"]
    statement := "isequal(z, w) implies hash(z, h) == hash(w, h), and isequal(z, x) or isequal(x, z) for real x implies hash(z, h) == hash(x, h), given a real hash that respects isequal."
    source := "hash docstring (isequal(x,y) implies hash(x)==hash(y)); base/complex.jl:250-263"
    status := .proven, prop := ``HashIsequal, thm := some ``hashIsequal_proven
    notes := "Holds for -0.0 and NaN components: complex isequal is componentwise isequal." },
  { id := "complex-isreal-doc", juliaFile := "base/complex.jl"
    juliaFns := ["isreal(::Complex)", "==(::Complex, ::Complex)", "==(::Complex, ::Real)", "==(::Real, ::Complex)", "in(::Complex, ::AbstractRange{<:Real})", "(::Type{T})(::Complex) where T<:Real"]
    statement := "isequal(z, real(z)) implies isreal(z); for non-NaN real part, isreal(z) == (z == real(z)); range membership requires isreal(z); and converting Complex to Real succeeds iff isreal(z)."
    source := "base/complex.jl:44-45,126-131,246-248,254 (isreal docstring)"
    status := .proven, prop := ``IsrealDoc, thm := some ``isrealDoc_proven },
  { id := "complex-false-strong-zero", juliaFile := "base/complex.jl"
    juliaFns := ["*(::Bool, ::Complex)", "*(::Complex, ::Bool)"]
    statement := "false * z and z * false are signed zeros in both components (retaining component signbits and clearing Inf/NaN), while true * z == z * true == z."
    source := "Bool docstring (false is a strong zero); base/complex.jl:322-323, base/bool.jl:161-165"
    status := .proven, prop := ``FalseStrongZero, thm := some ``falseStrongZero_proven },
  { id := "complex-bool-mul-promotes", juliaFile := "base/complex.jl"
    juliaFns := ["*(::Complex{Bool}, ::Complex{Bool})", "im", "+(::Bool, ::Complex{Bool})", "+(::Complex{Bool}, ::Bool)", "-(::Bool, ::Complex{Bool})", "-(::Complex{Bool}, ::Bool)", "*(::Bool, ::Complex{Bool})", "*(::Complex{Bool}, ::Bool)", "+(::Bool, ::Complex)", "+(::Complex, ::Bool)", "-(::Bool, ::Complex)", "-(::Complex, ::Bool)", "+(::Real, ::Complex{Bool})", "+(::Complex{Bool}, ::Real)", "-(::Real, ::Complex{Bool})", "-(::Complex{Bool}, ::Real)", "*(::Real, ::Complex{Bool})", "*(::Complex{Bool}, ::Real)"]
    statement := "Complex{Bool} multiplication and mixed Bool/Real/Complex{Bool} and Bool/Complex arithmetic equal the operations on operands promoted to integer complex numbers; im*im == -1 + 0im."
    source := "base/complex.jl:20-36,311-334 (im docstring: im * im == -1 + 0im)"
    status := .proven, prop := ``BoolMulPromotes, thm := some ``boolMulPromotes_proven },
  { id := "complex-sqrt-branch-cut", juliaFile := "base/complex.jl"
    juliaFns := ["sqrt(::Complex)", "ssqs"]
    statement := "For real(z) < 0 (including -Inf), imag(sqrt(z)) has the signbit of imag(z) and imag(sqrt(conj(z))) == -imag(sqrt(z)), while for real(z) >= 0, real(sqrt(conj(z))) == real(sqrt(z)), and ssqs(x, -y) == ssqs(-x, -y) == ssqs(x, y)."
    source := "base/math.jl:644-646 (sqrt branch-cut note); base/complex.jl:519-558"
    status := .proven, prop := ``SqrtBranchCut, thm := some ``sqrtBranchCut_proven },
  { id := "complex-int-pow-wraps", juliaFile := "base/complex.jl"
    juliaFns := ["^(::Complex{<:Integer}, ::Integer)", "power_by_squaring"]
    statement := "For z::Complex{T} (T any BitInteger) and n >= 0, z^n is the exact Gaussian-integer power modulo 2^T.bits; for n < 0, z^n succeeds iff z is +-1 + 0im and throws DomainError otherwise."
    source := "manual (integer arithmetic wraps on overflow); base/complex.jl:894"
    status := .proven, prop := ``IntPowWraps, thm := some ``intPowWraps_proven
    notes := "No checked_pow exists for Complex; overflow wraps like repeated integer multiplication." },
  { id := "complex-abs-conj-neg", juliaFile := "base/complex.jl"
    juliaFns := ["abs(::Complex)", "abs2(::Complex)", "conj(::Complex)", "-(::Complex)"]
    statement := "abs(conj(z)) and abs(-z) are bit-identical to abs(z) on ComplexF64, and abs2(conj(z)) == abs2(-z) == abs2(z) on Complex{T} and non-NaN ComplexF64."
    source := "invariant |conj z| = |-z| = |z|; base/complex.jl:280-282,291"
    status := .proven, prop := ``AbsConjNeg, thm := some ``absConjNeg_proven },
  { id := "complex-gaussian-ring", juliaFile := "base/complex.jl"
    juliaFns := ["+(::Complex)", "-(::Complex)", "+(::Complex, ::Complex)", "-(::Complex, ::Complex)", "*(::Complex, ::Complex)", "-%(::Complex)", "+%(::Complex, ::Complex)", "-%(::Complex, ::Complex)", "*%(::Complex, ::Complex)", "+(::Real, ::Complex)", "+(::Complex, ::Real)", "-(::Real, ::Complex)", "-(::Complex, ::Real)", "*(::Real, ::Complex)", "*(::Complex, ::Real)", "_mulsub", "muladd(::Complex, ::Complex, ::Complex)", "muladd(::Real, ::Complex, ::Union{Real,Complex})", "muladd(::Complex, ::Real, ::Real)", "muladd(::Complex, ::Real, ::Complex)", "muladd(::Real, ::Real, ::Complex)", "muladd(::Complex, ::Complex, ::Real)"]
    statement := "For every BitInteger width T, Complex{T} satisfies commutative ring identities, z * conj(z) == Complex(abs2(z), 0), Brahmagupta-Fibonacci multiplicativity abs2(z * w) == abs2(z) * abs2(w), wrapping operator agreement, mixed scalar embedding, and exact muladd association."
    source := "base/complex.jl:280-355; Gaussian integer ring and norm multiplicativity invariants"
    status := .proven, prop := ``GaussianRingLaws, thm := some ``gaussianRingLaws_proven },
  { id := "complex-widen-no-overflow", juliaFile := "base/complex.jl"
    juliaFns := ["widen(::Type{Complex{T}})", "promote_rule(::Type{Complex{T}}, ::Type{S})", "promote_rule(::Type{Complex{T}}, ::Type{Complex{S}})", "Complex{T}(::Complex)"]
    statement := "Widening Complex{T} for signed BitInteger T below 128 bits prevents overflow in complex addition and subtraction, and complex promote_rule is commutative, associative, and idempotent."
    source := "base/complex.jl:43,49-54; widen docstring (base/operators.jl:955-962)"
    status := .proven, prop := ``WidenPromoteLaws, thm := some ``widenPromoteLaws_proven },
  { id := "complex-type-algebra", juliaFile := "base/complex.jl"
    juliaFns := ["Complex(::Real, ::Real)", "Complex(::Real)", "Complex{T}(::Real)", "Complex(::Complex)", "float(::Type{Complex{T}})", "real(::Complex)", "imag(::Complex)", "real(::Real)", "imag(::Real)", "reim", "real(::Type)", "isreal(::Real)", "isreal(::Complex)", "isinteger(::Complex)", "isfinite(::Complex)", "isnan(::Complex)", "isinf(::Complex)", "iszero(::Complex)", "isone(::Complex)", "complex(::Complex)", "complex(::Real)", "complex(::Real, ::Real)", "complex(::Type)"]
    statement := "isfinite(z) == (!isnan(z) && !isinf(z)) on ComplexF64, isinteger(z) holds iff z.im == 0 and isinteger(z.re), embedding a real x via complex(x) round-trips through T(z) while nonzero imaginary parts throw InexactError, and type-level real/complex satisfy real(complex(T)) == real(T) and complex(complex(T)) == complex(T)."
    source := "base/complex.jl:17-18,42-57,72-195; Complex, real, imag, reim, isreal, and complex docstrings"
    status := .proven, prop := ``TypeAndPredicateAlgebra, thm := some ``typeAndPredicateAlgebra_proven },
  { id := "complex-flipsign-bswap-io", juliaFile := "base/complex.jl"
    juliaFns := ["flipsign(::Complex, ::Real)", "show(::IO, ::Complex)", "show(::IO, ::Complex{Bool})", "show_unquoted(::IO, ::Complex, ::Int, ::Int)", "read(::IO, ::Type{Complex{T}})", "write(::IO, ::Complex)", "bswap(::Complex)"]
    statement := "flipsign(flipsign(z, y), y) == z on ComplexF64 and Complex{T}, bswap is an involution, read after write on a stream recovers z, show strips leading '-' of negative imaginary parts (including -0.0 and -Inf) and inserts '*' iff !(isaSigned || (isaAbstractFloat && isfinite(im))), show_unquoted wraps show(z) in parentheses iff prec >= plusPrec, and show on Complex{Bool} prints \"im\" iff z == im."
    source := "base/complex.jl:197-242; flipsign, bswap, read, write, and show invariants"
    status := .proven, prop := ``FlipsignBswapIO, thm := some ``flipsignBswapIO_proven },
  { id := "complex-trig-hyperbolic-identities", juliaFile := "base/complex.jl"
    juliaFns := ["cis(::Real)", "cis(::Complex)", "cispi(::Real)", "cispi(::Complex)", "sin(::Complex)", "cos(::Complex)", "tan(::Complex)", "asin(::Complex)", "acos(::Complex)", "atan(::Complex)", "sinh(::Complex)", "cosh(::Complex)", "tanh(::Complex)", "asinh(::Complex)", "acosh(::Complex)", "atanh(::Complex)"]
    statement := "cis(-theta) == conj(cis(theta)) and cispi(-theta) == conj(cispi(theta)), sin/cos/sinh/cosh/tanh/tan satisfy conjugation symmetry and exact rotation and signed-zero identities across all non-NaN inputs, and asin/asinh/acos/acosh/atanh/atan (instantiated with real sqrt_ComplexF64_tr and inv_Complex_F64) satisfy their general finite branch formulas and conjugation/reflection symmetries (asin(conj z) == conj(asin z), asinh(-zr + zi*im) == (-real(asinh z), imag(asinh z)), real(acos(conj z)) == real(acos z), acosh(conj z) == conj(acosh z)) across all finite inputs as well as all C99 Annex G branch-cut, pole, and infinity limits."
    source := "base/complex.jl:573-624,905-1089; Euler formula, conjugation/parity symmetries, and C99 Annex G special-value rules"
    status := .refuted, prop := ``TrigHyperbolicIdentities, thm := some ``trigHyperbolicIdentities_refuted,
    rprop := some ``TrigHyperbolicIdentitiesReasonable, rweaken := some ``TrigHyperbolicIdentitiesReasonable_weaken,
    rstatus := .proven, rthm := some ``trigHyperbolicIdentitiesReasonable_proven,
    issue := "No direct issue or PR found. Queries: tanh Complex DomainError Inf; tanh complex floatmax; tanh sin only defined finite; complex tanh overflow imaginary; tan Complex floatmax; complex tan overflow.",
    notes := "tanh(complex(200.0, floatmax(Float64))) reaches sin(Inf) and throws DomainError. The BigFloat result rounded to ComplexF64 is 1.0 - 3.8011471861282446e-176im." },
  { id := "complex-pow-bool-and-zero", juliaFile := "base/complex.jl"
    juliaFns := ["_cpow", "^(::Complex{T}, ::Complex{T})", "^(::Complex{T}, ::T)", "^(::T, ::Complex{T})", "^(::Complex, ::Bool)", "^(::Complex, ::Integer)", "^(::Complex{<:AbstractFloat}, ::Bool)", "^(::Complex{<:Integer}, ::Bool)", "^(::Complex{T}, ::S)", "^(::T, ::Complex{S})"]
    statement := "z^true == z and .ok (z^b) == z^Int(b) across all Bool power methods (with Complex{<:AbstractFloat}^false preserving signbit(z.im) in +-0.0), _cpow(z, +-0.0 +- 0.0im) has imaginary zero signbit equal to signbit(p.re) != signbit(z.im), _cpow delegates every small integer real exponent on non-real z to power_by_squaring, _cpow distinguishes Real vs Complex positive bases (< 1) in its imaginary zero sign for every non-integer real exponent, and _cpow maps every zero base with non-integer/complex exponent p to z (if p.re > 0) or NaN + NaN*im."
    source := "base/complex.jl:792-903; Bool power, integer power delegation, and signed-zero rules of _cpow"
    status := .proven, prop := ``PowBoolAndZero, thm := some ``powBoolAndZero_proven },
  { id := "complex-inv-properties", juliaFile := "base/complex.jl"
    juliaFns := ["inv(::Complex)", "inv(::Complex{<:Integer})", "inv(::Complex{T}) where T<:Union{Float16,Float32}", "inv(::ComplexF64)", "robust_cinv"]
    statement := "Across all complex inv methods (generic, Float16/Float32, and ComplexF64), any input with an infinite component maps to signed zero with conjugate signbits (signbit(re), !signbit(im)), all finite non-NaN inputs satisfy inv(conj(z)) == conj(inv(z)) in both real and imaginary components, inv_ComplexF64 scales by 0.5 in the overflow regime and dispatches to robust_cinv, and naive robust_cinv(0.0, d) produces (0.0, NaN) on every finite nonzero d."
    source := "base/complex.jl:283-288,476-517; complex reciprocal conjugation, scaling, and special-value invariants"
    status := .proven, prop := ``InvProperties, thm := some ``invProperties_proven },
  { id := "complex-div-scaling-and-inf", juliaFile := "base/complex.jl"
    juliaFns := ["/(::Real, ::Complex)", "/(::Complex, ::Real)", "/(::Complex{T}, ::Complex{T}) where T<:Real", "/(::Complex{T}, ::Complex{T}) where T<:Union{Float16,Float32}", "/(::ComplexF64, ::ComplexF64)", "cdiv", "scaling_cdiv", "scaleargs_cdiv"]
    statement := "Complex division by an infinite divisor agrees across generic, Float16/Float32, and ComplexF64 methods on all finite dividends and returns NaN + NaN*im on all nonfinite dividends; div_Complex_SmallFloat and cdiv satisfy im(z / w) == re((-i * z) / w) and re(conj(z) / conj(w)) == re(z / w) for all inputs; and scaleargs_cdiv scales across all normal and overflow regimes."
    source := "base/complex.jl:357-459; complex division algebraic, scaling, and special-value invariants"
    status := .proven, prop := ``DivScalingAndInf, thm := some ``divScalingAndInf_proven },
  { id := "complex-exp-log-special-values", juliaFile := "base/complex.jl"
    juliaFns := ["angle(::Complex)", "log(::Complex)", "log10(::Complex)", "log2(::Complex)", "exp(::Complex)", "expm1(::Complex)", "log1p(::Complex)", "exp2(::Complex)", "exp10(::Complex)"]
    statement := "Using real ssqs_F64_tr, angle(conj(z)) == -angle(z), log(conj(z)) == conj(log(z)) in both components, real(log(-z)) == real(log(z)) (and likewise for log10 and log2), exp2(z) == exp2(z.re) * cis(z.im * log(2)) and exp10(z) == exp10(z.re) * cis(z.im * log(10)) satisfy full conjugation symmetry exp2(conj z) == conj(exp2 z) and exp10(conj z) == conj(exp10 z) across all finite inputs, real(exp(conj(z))) == real(exp(z)) and real(expm1(conj(z))) == real(expm1(z)) across all non-NaN inputs, exp and expm1 preserve signed zeros on the real axis and map +-Inf + nonfinite*im to their C99 Annex G limits, and log1p fixes all four signed zeros via Kahan's 1 + z == 1 branch and satisfies log1p(conj(z)) == conj(log1p(z)) on infinite-imaginary inputs."
    source := "base/complex.jl:651-789; complex logarithm and exponential conjugation, accuracy, and C99 Annex G special-value invariants"
    status := .refuted, prop := ``ExpLogSpecialValues, thm := some ``expLogSpecialValues_refuted,
    rprop := some ``ExpLogSpecialValuesReasonable, rweaken := some ``ExpLogSpecialValuesReasonable_weaken,
    rstatus := .proven, rthm := some ``expLogSpecialValuesReasonable_proven,
    issue := "No direct report found; related #21200 (closed), introduced by PR #24497 (merged). Queries: exp10 Complex overflow; exp10 complex floatmax; exp10(complex; sincos(x) is only defined for finite x; complex exponential infinite imaginary.",
    notes := "exp10(complex(0.0, floatmax(Float64))) overflows the phase and throws DomainError from sincos(Inf) even though the mathematical result has magnitude one." },
  { id := "complex-round-array-eps", juliaFile := "base/complex.jl"
    juliaFns := ["round(::Complex, ::RoundingMode, ::RoundingMode)", "float(::Complex{<:AbstractFloat})", "float(::Complex)", "big(::Type{Complex{T}})", "big(::Complex{T})", "complex(::AbstractArray{<:Complex})", "complex(::AbstractArray{T})", "eps(::Complex{<:AbstractFloat})", "eps(::Type{Complex{T}})"]
    statement := "round on Complex is idempotent and satisfies round(-z, RoundUp, RoundDown) == -round(z, RoundDown, RoundUp), round(conj(z), RoundNearest, RoundUp) == conj(round(z, RoundNearest, RoundDown)), and round(-z, RoundToZero, RoundNearest) == -round(z, RoundToZero, RoundNearest) for all z; complex(A::AbstractArray{T}) rejects non-concrete element types with ArgumentError and round-trips concrete arrays under map(real); and eps_Complex is invariant under conj, neg, and component abs for all z, returns NaN on all non-finite z, and equals eps_Type_Complex at (+-1.0, +-1.0)."
    source := "base/complex.jl:1091-1166; round, complex(::AbstractArray), and eps docstrings"
    status := .proven, prop := ``RoundArrayEps, thm := some ``roundArrayEps_proven },
  { id := "complex-muladd-exact-v2", juliaFile := "base/complex.jl",
    juliaFns := ["muladd(::Complex, ::Complex, ::Complex)", "*(::Complex, ::Complex)", "+(::Complex, ::Complex)"],
    statement := "For all finite binary64 Complex inputs, if each of the four mathematical component products, the real difference/imaginary sum of the product, and both final sums in z*w+x are exactly representable, actual complex muladd numerically equals the actual separate complex multiply-plus-add. All exactness premises use rational decoding and finite binary64 representability, never a callee correctness assumption or fused-result equation.",
    source := "base/complex.jl:292,294-295,304-307; base/float.jl:485,487-489,492", status := .refuted,
    issue := "Searched JuliaLang/julia issues and PRs; matches #59684, #59688, #36140, #45676",
    rprop := some ``JuliaLean.Proofs.base.complex.ArchiveSectionA.MuladdExactF64Reasonable, rweaken := some ``JuliaLean.Proofs.base.complex.ArchiveSectionA.MuladdExactF64Reasonable_weaken,
    rstatus := .refuted, rthm := some ``JuliaLean.Proofs.base.complex.ArchiveSectionA.MuladdExactF64Reasonable_refuted,
    refutationEvidence := .runtime,
    prop := ``JuliaLean.Proofs.base.complex.ArchiveSectionA.MuladdExactF64, thm := some ``JuliaLean.Derived.Topic4.Group10.ComplexMuladdExactV2_refuted },
  { id := "complex-exp-intermediate-overflow", juliaFile := "base/complex.jl",
      juliaFns := ["exp(::Complex)", "expm1(::Complex)"],
      statement := "For finite binary64 inputs whose decoded real coordinate is at most 710 and imaginary magnitude is below 2^-397 as certified by its exponent field, the imaginary output of exp and expm1 is finite.",
      source := "base/complex.jl:703-755; imaginary component exp(re(z))*sin(im(z))",
      status := .refuted, prop := ``ExponentialOverflow.NoIntermediateOverflow,
      thm := some ``ExponentialOverflow.complexExpIntermediateOverflow_refuted,
      rprop := some ``ExponentialOverflow.NoIntermediateOverflowReasonable,
      rweaken := some ``ExponentialOverflow.NoIntermediateOverflowReasonable_weaken,
      rstatus := .refuted, rthm := some ``ExponentialOverflow.noIntermediateOverflowReasonable_refuted,
      issue := "No direct duplicate found; related #5521 (closed), PR #6539 (merged). Queries: complex exp overflow; exp Complex Inf imaginary; cexp scaling; complex exponential overflow scaling; expm1 complex overflow; exp(Complex overflow; complex exp intermediate overflow; complex exponential; exp(1000; Inf+NaN*im; exp overflow imaginary; expm1 complex; complex exp 709.9; complex exp finite components overflow; exp complex magnitude overflow components; cexp finite components overflow.",
      notes := "For complex(710.0, 1e-308), both imaginary outputs are +Inf; evaluating in Complex{BigFloat} gives about 2.234." }
]

end JuliaLean.Proofs.base.complex

namespace JuliaLean.Proofs.base.complex

open JuliaLean.Registry

def entriesModels1Group19 : List JuliaLean.Registry.Entry := [
  { id := "complex-mixed-integer-float-constructors", juliaFile := "base/complex.jl",
    juliaFns := ["Complex(::Real, ::Real)"],
    statement := "Mixed machine-integer/Float64 construction in either argument order preserves the floating coordinate bits and rounds the integer coordinate to nearest-even, with no failure on any primitive input.",
    source := "base/complex.jl:17; base/float.jl:243-350; manual/conversion-and-promotion.md:238-243", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.MixedIntegerFloatConstructors, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19MixedIntegerFloatConstructors_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-integer-constructors", juliaFile := "base/complex.jl",
    juliaFns := ["Complex(::Real, ::Real)", "Complex(::Real)", "Complex{T}(::Real)", "Complex{T}(::Complex)"],
    statement := "For all ten machine-integer source/target widths, complex construction returns the exact requested integer fields whenever both fit the target, and otherwise raises InexactError.",
    source := "base/complex.jl:3-18,42-43; manual/conversion-and-promotion.md:201-243", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.IntegerConstructors, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19IntegerConstructors_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-identity-constructors", juliaFile := "base/complex.jl",
    juliaFns := ["Complex(::Real, ::Real)", "Complex(::Real)", "Complex{T}(::Real)", "Complex{T}(::Complex)"],
    statement := "Bool and Float64 identity construction retains every component, including signed zeros and NaN payloads, and one-argument construction supplies a positive imaginary zero.",
    source := "base/complex.jl:3-18,42-43,157-168", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.IdentityConstructors, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19IdentityConstructors_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-float-to-int-constructors", juliaFile := "base/complex.jl",
    juliaFns := ["Complex{T}(::Real)", "Complex{T}(::Complex)"],
    statement := "For all Float64 values and machine-integer target types, complex conversion accepts exactly finite integral fields in range; all rejected inputs produce InexactError.",
    source := "base/complex.jl:42-43; base/float.jl:895-927", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.FloatToIntConstructors, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19FloatToIntConstructors_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-int-to-float-constructors", juliaFile := "base/complex.jl",
    juliaFns := ["Complex{Float64}(::Real)", "Complex{Float64}(::Complex)"],
    statement := "All machine-integer inputs construct finite Float64 complex fields rounded to nearest with ties to even, specified independently by rational distance minimization.",
    source := "base/complex.jl:42-43; base/float.jl:243-305", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.IntToFloatConstructors, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19IntToFloatConstructors_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-to-integer", juliaFile := "base/complex.jl",
    juliaFns := ["(::Type{T})(::Complex) where T<:Real"],
    statement := "Machine-integer scalar conversion accepts exactly zero imaginary parts and exactly representable integral real parts, for every machine-integer or Float64 input.",
    source := "base/complex.jl:44-45,126-131; base/float.jl:895-927", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.ComplexToInteger, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19ComplexToInteger_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-to-float", juliaFile := "base/complex.jl",
    juliaFns := ["Float64(::Complex)"],
    statement := "Float64 scalar conversion accepts exactly zero imaginary parts, preserves Float64 real bits, and rounds every machine-integer real value to nearest-even.",
    source := "base/complex.jl:44-45,126-131", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.ComplexToFloat, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19ComplexToFloat_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-integer-type-transforms", juliaFile := "base/complex.jl",
    juliaFns := ["promote_rule(::Type{Complex{T}}, ::Type{S})", "promote_rule(::Type{Complex{T}}, ::Type{Complex{S}})", "widen(::Type{Complex{T}})", "float(::Type{Complex{T}})"],
    statement := "For machine-integer component types, complex promotion follows width/signedness, widening doubles width until BigInt at 128 bits, and floating conversion yields ComplexF64.",
    source := "base/complex.jl:49-57; base/int.jl:809-822,911-918; base/gmp.jl:298-299", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.IntegerTypeTransforms, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19IntegerTypeTransforms_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-parts-round-trip", juliaFile := "base/complex.jl",
    juliaFns := ["imag(::Real)", "reim", "real(::Type{<:Complex})"],
    statement := "Stored complex parts reconstruct the original value, primitive real inputs have positive imaginary zero, and a concrete complex type exposes its actual component type.",
    source := "base/complex.jl:59-123", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.PartsRoundTrip, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19PartsRoundTrip_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-integer-predicates", juliaFile := "base/complex.jl",
    juliaFns := ["isinteger(::Complex)", "isfinite(::Complex)", "isnan(::Complex)", "isinf(::Complex)", "iszero(::Complex)", "isone(::Complex)"],
    statement := "All complex machine-integer values are finite; integrality, zero and one are determined by their mathematical integer coordinates, with no NaN or infinity.",
    source := "base/complex.jl:126-155", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.IntegerPredicates, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19IntegerPredicates_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-float-predicates", juliaFile := "base/complex.jl",
    juliaFns := ["isinteger(::Complex)", "isfinite(::Complex)", "isnan(::Complex)", "isinf(::Complex)", "iszero(::Complex)", "isone(::Complex)"],
    statement := "ComplexF64 classification agrees with independent IEEE bit and rational-value classification on every bit pattern, including signed zeros, NaNs and infinities.",
    source := "base/complex.jl:126-155", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.FloatPredicates, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19FloatPredicates_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-public-complex-aliases", juliaFile := "base/complex.jl",
    juliaFns := ["complex(::Real)", "complex(::Real, ::Real)"],
    statement := "The public complex constructor preserves supplied Float64 bits and performs checked exact machine-integer promotion, with a zero default imaginary part.",
    source := "base/complex.jl:157-170", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.PublicComplexAliases, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19PublicComplexAliases_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-primitive-flipsign", juliaFile := "base/complex.jl",
    juliaFns := ["flipsign(::Complex, ::Real)"],
    statement := "Primitive complex flipsign negates modular integer coordinates or floating sign bits according to the real sign; Bool negation retains its Int64 result type.",
    source := "base/complex.jl:197", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.PrimitiveFlipsign, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19PrimitiveFlipsign_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-primitive-equalities", juliaFile := "base/complex.jl",
    juliaFns := ["==(::Complex, ::Complex)", "==(::Real, ::Complex)", "isequal(::Real, ::Complex)"],
    statement := "Primitive complex equality follows coordinate numerical equality; isequal preserves signed-zero distinctions and equates NaNs.",
    source := "base/complex.jl:246-252", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.PrimitiveEqualities, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19PrimitiveEqualities_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-squared-norms", juliaFile := "base/complex.jl",
    juliaFns := ["abs2(::Complex)"],
    statement := "Machine-integer squared norms equal the mathematical norm modulo the machine width; Float64 squared norms are nonnegative and NaN precisely when a component is NaN.",
    source := "base/complex.jl:282; manual/complex-and-rational-numbers.md:113-116; manual/integers-and-floating-point-numbers.md:231-249", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.SquaredNorms, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19SquaredNorms_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-integer-inverse-finite", juliaFile := "base/complex.jl",
    juliaFns := ["inv(::Complex{<:Integer})"],
    statement := "All machine-integer complex inverses return normally; nonzero inputs yield finite Float64 components with conjugate signs.",
    source := "base/complex.jl:288,482-510", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.IntegerInverseFinite, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19IntegerInverseFinite_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-integer-arithmetic", juliaFile := "base/complex.jl",
    juliaFns := ["+(::Complex)", "-(::Complex)", "+(::Complex, ::Complex)", "-(::Complex, ::Complex)", "*(::Complex, ::Complex)", "-%(::Complex)", "+%(::Complex, ::Complex)", "-%(::Complex, ::Complex)", "*%(::Complex, ::Complex)"],
    statement := "For every machine width, ordinary and explicit wrapping complex arithmetic equals exact Gaussian-integer arithmetic modulo 2^bits, including every overflow input.",
    source := "base/complex.jl:290-301; manual/integers-and-floating-point-numbers.md:231-249", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.IntegerArithmetic, thm := some ``JuliaLean.Proofs.base.complex.Models1Group19.integerArithmetic_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-float-unary-arithmetic", juliaFile := "base/complex.jl",
    juliaFns := ["+(::Complex)", "-(::Complex)"],
    statement := "Float64 unary plus preserves all bits and unary minus toggles exactly the two sign bits, including zero and NaN representations.",
    source := "base/complex.jl:290-291", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.FloatUnaryArithmetic, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19FloatUnaryArithmetic_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-integer-bool-arithmetic", juliaFile := "base/complex.jl",
    juliaFns := ["+(::Bool, ::Complex)", "+(::Complex, ::Bool)", "-(::Bool, ::Complex)", "-(::Complex, ::Bool)", "*(::Complex, ::Bool)", "+(::Real, ::Complex{Bool})", "+(::Complex{Bool}, ::Real)", "-(::Real, ::Complex{Bool})", "-(::Complex{Bool}, ::Real)", "*(::Real, ::Complex{Bool})", "*(::Complex{Bool}, ::Real)"],
    statement := "Closed Bool/machine-integer complex operations agree with mathematical Gaussian arithmetic modulo the machine width.",
    source := "base/complex.jl:318-334", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.IntegerBoolArithmetic, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19IntegerBoolArithmetic_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-float-bool-strong-zero", juliaFile := "base/complex.jl",
    juliaFns := ["*(::Complex, ::Bool)"],
    statement := "Right multiplication by false maps all Float64 components, including NaN and infinity, to sign-preserving zero; true preserves the value.",
    source := "base/complex.jl:323; base/bool.jl:161-165", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.FloatBoolStrongZero, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19FloatBoolStrongZero_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-integer-real-arithmetic", juliaFile := "base/complex.jl",
    juliaFns := ["+(::Real, ::Complex)", "+(::Complex, ::Real)", "-(::Real, ::Complex)", "-(::Complex, ::Real)", "*(::Real, ::Complex)", "*(::Complex, ::Real)"],
    statement := "Same-type machine-integer scalar/complex arithmetic matches real embedding into Gaussian integers modulo 2^bits.",
    source := "base/complex.jl:337-346", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.IntegerRealArithmetic, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19IntegerRealArithmetic_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-integer-muladd", juliaFile := "base/complex.jl",
    juliaFns := ["muladd(::Real, ::Complex, ::Union{Real,Complex})", "muladd(::Complex, ::Real, ::Real)", "muladd(::Complex, ::Real, ::Complex)", "muladd(::Real, ::Real, ::Complex)", "muladd(::Complex, ::Complex, ::Real)"],
    statement := "Every closed machine-integer muladd overload equals exact multiplication-plus-addition modulo 2^bits across the complete primitive input domain.",
    source := "base/complex.jl:348-355", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.IntegerMuladd, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19IntegerMuladd_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-scalar-division", juliaFile := "base/complex.jl",
    juliaFns := ["/(::Complex, ::Real)"],
    statement := "Float64 and machine-integer complex/scalar division satisfy an independent nearest-even IEEE quotient specification for each component, including every exceptional input and overflow/underflow case.",
    source := "base/complex.jl:358; manual/integers-and-floating-point-numbers.md:523-531", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.ComplexScalarDivision, thm := some ``JuliaLean.Proofs.base.complex.Models1Group19.ComplexScalarDivision_proven,
    rprop := some ``JuliaLean.Proofs.base.complex.Models1Group19.ComplexScalarDivisionReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models1Group19.ComplexScalarDivisionReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models1Group19.ComplexScalarDivisionReasonable_proven,
    notes := "Proved at both full and reasonable tiers in scalar_division_complete.lean (094ff682). Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-real-complex-integer-division", juliaFile := "base/complex.jl",
    juliaFns := ["/(::Real, ::Complex)"],
    statement := "Mixed-width machine-integer real/complex division checks only the divisor promotion first; nonzero representable divisors give finite Float64 coordinates with the mathematically correct zero pattern.",
    source := "base/complex.jl:357", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.RealComplexIntegerDivision, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19RealComplexIntegerDivision_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-real-complex-float-infinity", juliaFile := "base/complex.jl",
    juliaFns := ["/(::Real, ::Complex)"],
    statement := "Float64 real/complex division returns normally, and every finite real numerator divided by a complex value with an infinite component gives numerical zero.",
    source := "base/complex.jl:357,482-510", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.RealComplexFloatInfinity, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19RealComplexFloatInfinity_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-small-division-sanity", juliaFile := "base/complex.jl",
    juliaFns := ["/(::Complex{T}, ::Complex{T}) where T<:Union{Float16,Float32}"],
    statement := "Across both small IEEE formats, finite-over-finite nonzero division creates no NaN, division by one preserves finite values, and finite-over-infinite division gives zero when the divisor has no NaN.",
    source := "base/complex.jl:379-392; manual/complex-and-rational-numbers.md:20-86", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.SmallDivisionSanity, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19SmallDivisionSanity_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-small-reciprocal-sanity", juliaFile := "base/complex.jl",
    juliaFns := ["inv(::Complex{T}) where T<:Union{Float16,Float32}"],
    statement := "Across both small IEEE formats, finite nonzero reciprocals contain no NaN; an infinite input component yields signed complex zero with conjugate signs.",
    source := "base/complex.jl:476-481", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.SmallReciprocalSanity, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19SmallReciprocalSanity_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-integer-cispi", juliaFile := "base/complex.jl",
    juliaFns := ["cispi(::Real)"],
    statement := "For all ten machine-integer widths, cispi returns exact alternating +1/-1 according to integer parity and a signed imaginary zero matching the integer sign.",
    source := "base/complex.jl:598-618; base/special/trig.jl:1074-1078", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.IntegerCispi, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19IntegerCispi_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-boolean-powers", juliaFile := "base/complex.jl",
    juliaFns := ["^(::Complex{<:AbstractFloat}, ::Bool)", "^(::Complex{<:Integer}, ::Bool)"],
    statement := "Boolean powers return the original value for true and the multiplicative identity for false across Bool, machine-integer and all three IEEE component formats; floating imaginary zero is canonical positive.",
    source := "base/complex.jl:889-890; base/number.jl:368-406", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.BooleanPowers, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19BooleanPowers_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-rounding-modes", juliaFile := "base/complex.jl",
    juliaFns := ["round(::Complex, ::RoundingMode, ::RoundingMode)"],
    statement := "With no keywords, all seven standard rounding modes independently round each ComplexF64 component according to rational nearest/directional rules, including ties, signed zero, infinity and NaN.",
    source := "base/complex.jl:1093-1126; base/rounding.jl:26-110", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.ComplexRoundingModes, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19ComplexRoundingModes_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-integral-complex-rounding", juliaFile := "base/complex.jl",
    juliaFns := ["round(::Complex, ::RoundingMode, ::RoundingMode)"],
    statement := "No-keyword rounding preserves all machine-integer and Bool complex values and their types for every standard rounding-mode pair and both omitted-mode defaults.",
    source := "base/complex.jl:1123-1126; base/rounding.jl:497", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.IntegralComplexRounding, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19IntegralComplexRounding_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-primitive-big-component-types", juliaFile := "base/complex.jl",
    juliaFns := ["big(::Type{Complex{T}})"],
    statement := "For machine-integer and Bool component types, big selects Complex{BigInt}; for all three IEEE floating component types, big selects Complex{BigFloat}. These are type descriptors only.",
    source := "base/complex.jl:1132; base/gmp.jl:489; base/mpfr.jl:561", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.PrimitiveBigComponentTypes, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19PrimitiveBigComponentTypes_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-floating-complex-conversion", juliaFile := "base/complex.jl",
    juliaFns := ["float(::Complex)"],
    statement := "float converts all machine-integer complex coordinates to independently specified nearest-even Float64 values and preserves Bool values exactly.",
    source := "base/complex.jl:1130; base/float.jl:243-350,367", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.FloatingComplexConversion, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19FloatingComplexConversion_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." },
  { id := "complex-epsilon", juliaFile := "base/complex.jl",
    juliaFns := ["eps(::Complex{<:AbstractFloat})", "eps(::Type{Complex{T}})"],
    statement := "For ComplexF64, epsilon is finite and bounded by the component spacings for finite inputs, NaN for nonfinite inputs, and the type epsilon has binary64 bits 0x3cb6a09e667f3bcd.",
    source := "base/complex.jl:1164-1166; base/float.jl:987-994,1053-1126", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models1Group19.ComplexEpsilon, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19ComplexEpsilon_proven,
    notes := "Full represented specialization domain; no claim of coverage for other Julia scalar types." }
]

def entriesPreparedGroup19 : List Entry := entriesModels1Group19 ++ [
  { id := "complex-identity-conversions", juliaFile := "base/complex.jl",
    juliaFns := ["float(::Type{Complex{T}}) where T<:AbstractFloat", "float(::Complex{<:AbstractFloat})", "complex(::AbstractArray{<:Complex})"],
    statement := "Identity floating conversions preserve the original complex type/value, and complex conversion of an already-complex array returns the original handle.",
    source := "base/complex.jl:56,1129,1153", status := .proven,
    prop := ``Models1Group19.IdentityConversions, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19IdentityConversions_proven,
    notes := "Polymorphic identity bodies reused unchanged; no array layout or scalar arithmetic is assumed." },
  { id := "complex-mixed-integer-residual", juliaFile := "base/complex.jl",
    juliaFns := ["_mulsub(a,b,c)"],
    statement := "Mixed-width integer _mulsub rejects unrepresentable promoted operands and otherwise returns the mathematical product-minus-third-operand modulo the promoted width.",
    source := "base/complex.jl:303-304; base/promotion.jl:402-408", status := .proven,
    prop := ``Models1Group19.MixedIntegerResidual, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19MixedIntegerResidual_proven,
    notes := "All ten machine widths, no generic Real coverage." },
  { id := "complex-scaled-squares-classification", juliaFile := "base/complex.jl",
    juliaFns := ["ssqs(::Float64,::Float64)"],
    statement := "Float64 scaled squares return a scale in [-1074,1023], preserve finite nonzero magnitude, and return a finite nonnegative square sum on every finite input pair.",
    source := "base/complex.jl:519-531", status := .proven,
    prop := ``Models1Group19.ScaledSquaresClassification, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19ScaledSquaresClassification_proven,
    notes := "Float64 specialization only; error channel retained." },
  { id := "complex-float64-reciprocal-classification", juliaFile := "base/complex.jl",
    juliaFns := ["inv(::ComplexF64)"],
    statement := "Binary64 reciprocal returns normally on all inputs, creates no NaN on finite nonzero inputs, and returns conjugate-signed zero for an infinite input component.",
    source := "base/complex.jl:482-510", status := .proven,
    prop := ``Models1Group19.Float64ReciprocalClassification, thm := some ``JuliaLean.Derived.Topic10.Group1.Models1G19Float64ReciprocalClassification_proven,
    notes := "Full binary64 input domain; source chained-comparison order retained." }
]

end JuliaLean.Proofs.base.complex




namespace JuliaLean.Proofs.base.complex

open JuliaLean.Registry

-- Root combines this fragment with later entries in entriesModels2Group9.
def entriesModels2Group9Early : List Entry := [
  { id := "complex-constructor-real-effects", juliaFile := "base/complex.jl",
    juliaFns := ["Complex(x::Real)"],
    statement := "A real constructor calls zero once before the selected two-argument constructor, forwards its actual result and original real input, and preserves state and exceptions.",
    source := "base/complex.jl:18; independent ordered effect/error invariant", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ConstructorRealEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.constructorRealEffects_proven,
    notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "complex-constructor-typed-real-effects", juliaFile := "base/complex.jl",
    juliaFns := ["Complex{T}(x::Real) where {T<:Real}"],
    statement := "Typed real construction makes exactly one selected two-argument call, passing the original value and native Int zero, with its outcome and state unchanged.",
    source := "base/complex.jl:42; independent ordered effect/error invariant", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ConstructorTypedRealEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.constructorTypedRealEffects_proven,
    notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "complex-constructor-typed-complex-effects", juliaFile := "base/complex.jl",
    juliaFns := ["Complex{T}(z::Complex) where {T<:Real}"],
    statement := "Typed complex construction forwards the stored real and imaginary fields in order and preserves the selected constructor outcome and state.",
    source := "base/complex.jl:43; independent ordered effect/error invariant", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ConstructorTypedComplexEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.constructorTypedComplexEffects_proven,
    notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "complex-real-conversion-effects", juliaFile := "base/complex.jl",
    juliaFns := ["(::Type{T})(z::Complex) where {T<:Real}"],
    statement := "Complex-to-real conversion rejects malformed Boolean conditions, rejects non-real inputs before construction, and checks the actual constructor result type after its effects; errors and state are preserved.",
    source := "base/complex.jl:44-45; independent ordered effect/error invariant", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ComplexRealConversionEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.complexRealConversionEffects_proven,
    notes := "Internal one-step helper invariant; the separate recursive entry covers the complete public method. Quantifies all operation records in the stated state/error interpretation, with no callee correctness laws." },




  { id := "complex-imaginary-real-effects", juliaFile := "base/complex.jl",
    juliaFns := ["imag(x::Real)"],
    statement := "A real imaginary-part query calls zero exactly once on the original value and preserves its potentially changed result type, error and state.",
    source := "base/complex.jl:89; independent ordered effect/error invariant", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ImaginaryRealEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.imaginaryRealEffects_proven,
    notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "complex-real-imaginary-effects", juliaFile := "base/complex.jl",
    juliaFns := ["reim(z)"],
    statement := "Real and imaginary queries run in that order on the original input; successful tuple coordinates retain the actual separate results, and exceptions suppress later calls.",
    source := "base/complex.jl:102; independent ordered effect/error invariant", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.RealImaginaryEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.realImaginaryEffects_proven,
    notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "complex-real-type-query-effects", juliaFile := "base/complex.jl",
    juliaFns := ["real(T::Type)"],
    statement := "The generic real-type query passes the actual zero result to real and returns the runtime type tag of the actual real result, preserving call order, errors and state.",
    source := "base/complex.jl:120; independent ordered effect/error invariant", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.RealTypeQueryEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.realTypeQueryEffects_proven,
    notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "complex-integer-complex-effects", juliaFile := "base/complex.jl",
    juliaFns := ["isinteger(z::Complex)"],
    statement := "Complex integrality evaluates realness before integrality of the real component, even after false, and performs native Boolean or selected nonnative eager conjunction.",
    source := "base/complex.jl:150; independent ordered effect/error invariant", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.IntegerComplexEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.integerComplexEffects_proven,
    notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "complex-finite-complex-effects", juliaFile := "base/complex.jl",
    juliaFns := ["isfinite(z::Complex)"],
    statement := "Complex finiteness tests real then imaginary eagerly, retaining all effects and exceptions and selecting the proper Boolean or nonnative conjunction.",
    source := "base/complex.jl:151; independent ordered effect/error invariant", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.FiniteComplexEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.finiteComplexEffects_proven,
    notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "complex-nan-complex-effects", juliaFile := "base/complex.jl",
    juliaFns := ["isnan(z::Complex)"],
    statement := "Complex NaN detection tests both components in order even after a true first result, preserving later exceptions and eager disjunction behavior.",
    source := "base/complex.jl:152; independent ordered effect/error invariant", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.NaNComplexEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.nanComplexEffects_proven,
    notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "complex-infinite-complex-effects", juliaFile := "base/complex.jl",
    juliaFns := ["isinf(z::Complex)"],
    statement := "Complex infinity detection evaluates both component tests before disjunction, retaining argument order, effects and all exceptions.",
    source := "base/complex.jl:153; independent ordered effect/error invariant", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.InfiniteComplexEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.infiniteComplexEffects_proven,
    notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "complex-zero-complex-effects", juliaFile := "base/complex.jl",
    juliaFns := ["iszero(z::Complex)"],
    statement := "Complex zero detection tests real then imaginary without short circuiting, preserving each actual result before native or custom conjunction.",
    source := "base/complex.jl:154; independent ordered effect/error invariant", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ZeroComplexEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.zeroComplexEffects_proven,
    notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "complex-one-complex-effects", juliaFile := "base/complex.jl",
    juliaFns := ["isone(z::Complex)"],
    statement := "Complex one detection calls isone on the real field then iszero on the imaginary field, without short circuiting either computation.",
    source := "base/complex.jl:155; independent ordered effect/error invariant", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.OneComplexEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.oneComplexEffects_proven,
    notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "complex-native-integer-constructor-fields", juliaFile := "base/complex.jl",
    juliaFns := ["Complex(x::Real)", "Complex{T}(x::Real)", "Complex{T}(z::Complex)", "(::Type{T})(z::Complex) where {T<:Real}"],
    statement := "Native machine-integer construction retains the exact requested coordinates whenever representable, throws InexactError on unrepresentable requests, and rejects nonzero imaginary coordinates for scalar conversion.",
    source := "base/complex.jl:3-18,42-45; manual/conversion-and-promotion.md:201-243", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.NativeIntegerConstructorFields, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.nativeIntegerConstructorFields_proven,
    notes := "Uses installed concrete Base scalar operations; all represented native widths, values, errors, and IEEE bit patterns in the stated domain are included." },
  { id := "complex-native-integer-classification", juliaFile := "base/complex.jl",
    juliaFns := ["isinteger(z::Complex)", "isfinite(z::Complex)", "isnan(z::Complex)", "isinf(z::Complex)", "iszero(z::Complex)", "isone(z::Complex)"],
    statement := "Every machine-integer complex value is finite and neither NaN nor infinite; integrality, zero and one agree with their Gaussian-integer mathematical characterizations.",
    source := "base/complex.jl:126-155", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.NativeIntegerClassification, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.nativeIntegerClassification_proven,
    notes := "Proved for the complete represented domain." },
  { id := "complex-native-real-parts", juliaFile := "base/complex.jl",
    juliaFns := ["imag(x::Real)", "reim(z)"],
    statement := "Native integer and Float64 real inputs have zero imaginary component and retain their original real value; the Float64 imaginary zero has positive-zero bits.",
    source := "base/complex.jl:59-102; manual/complex-and-rational-numbers.md", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.NativeRealParts, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.nativeRealParts_proven,
    notes := "Proved for the complete represented domain." }
]

end JuliaLean.Proofs.base.complex


namespace JuliaLean.Proofs.base.complex
open JuliaLean.Registry
def entriesModels2Group9EarlyGetters : List Entry := [
  { id := "complex-constructor-typed-complex-selected-getters", juliaFile := "base/complex.jl",
    juliaFns := ["Complex{T}(z::Complex) where {T<:Real}"],
    statement := "Selected component queries retain their source order, eager or conditional calls, arbitrary mutation and errors, including type-changing query results. No correctness law is assumed for any selected callee.",
    source := "base/complex.jl:43; full selected-getter observation invariant",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ConstructorTypedComplexSelectedGetters, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.constructorTypedComplexSelectedGetters_proven,
    notes := "Complements inherited/native coordinate statements with arbitrary selected-getter effects and state/error/divergence observations." },
  { id := "complex-real-conversion-selected-getters", juliaFile := "base/complex.jl",
    juliaFns := ["(::Type{T})(z::Complex) where {T<:Real}"],
    statement := "Selected component queries retain their source order, eager or conditional calls, arbitrary mutation and errors, including type-changing query results. No correctness law is assumed for any selected callee.",
    source := "base/complex.jl:44; internal selected-getter composition invariant",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ComplexRealConversionSelectedGetters, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.complexRealConversionSelectedGetters_proven,
    notes := "Internal one-step helper invariant; the complete recursive wrapper is registered separately." },
  { id := "complex-integer-selected-getters", juliaFile := "base/complex.jl",
    juliaFns := ["isinteger(z::Complex)"],
    statement := "Selected component queries retain their source order, eager or conditional calls, arbitrary mutation and errors, including type-changing query results. No correctness law is assumed for any selected callee.",
    source := "base/complex.jl:150; internal selected-getter composition invariant",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.IntegerComplexSelectedGetters, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.integerComplexSelectedGetters_proven,
    notes := "Internal one-step helper invariant; the complete recursive wrapper is registered separately." },
  { id := "complex-finite-selected-getters", juliaFile := "base/complex.jl",
    juliaFns := ["isfinite(z::Complex)"],
    statement := "Selected component queries retain their source order, eager or conditional calls, arbitrary mutation and errors, including type-changing query results. No correctness law is assumed for any selected callee.",
    source := "base/complex.jl:151; internal selected-getter composition invariant",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.FiniteComplexSelectedGetters, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.finiteComplexSelectedGetters_proven,
    notes := "Internal one-step helper invariant; the complete recursive wrapper is registered separately." },
  { id := "complex-nan-selected-getters", juliaFile := "base/complex.jl",
    juliaFns := ["isnan(z::Complex)"],
    statement := "Selected component queries retain their source order, eager or conditional calls, arbitrary mutation and errors, including type-changing query results. No correctness law is assumed for any selected callee.",
    source := "base/complex.jl:152; internal selected-getter composition invariant",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.NaNComplexSelectedGetters, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.nanComplexSelectedGetters_proven,
    notes := "Internal one-step helper invariant; the complete recursive wrapper is registered separately." },
  { id := "complex-infinite-selected-getters", juliaFile := "base/complex.jl",
    juliaFns := ["isinf(z::Complex)"],
    statement := "Selected component queries retain their source order, eager or conditional calls, arbitrary mutation and errors, including type-changing query results. No correctness law is assumed for any selected callee.",
    source := "base/complex.jl:153; internal selected-getter composition invariant",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.InfiniteComplexSelectedGetters, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.infiniteComplexSelectedGetters_proven,
    notes := "Internal one-step helper invariant; the complete recursive wrapper is registered separately." },
  { id := "complex-zero-selected-getters", juliaFile := "base/complex.jl",
    juliaFns := ["iszero(z::Complex)"],
    statement := "Selected component queries retain their source order, eager or conditional calls, arbitrary mutation and errors, including type-changing query results. No correctness law is assumed for any selected callee.",
    source := "base/complex.jl:154; internal selected-getter composition invariant",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ZeroComplexSelectedGetters, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.zeroComplexSelectedGetters_proven,
    notes := "Internal one-step helper invariant; the complete recursive wrapper is registered separately." },
  { id := "complex-one-selected-getters", juliaFile := "base/complex.jl",
    juliaFns := ["isone(z::Complex)"],
    statement := "Selected component queries retain their source order, eager or conditional calls, arbitrary mutation and errors, including type-changing query results. No correctness law is assumed for any selected callee.",
    source := "base/complex.jl:155; internal selected-getter composition invariant",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.OneComplexSelectedGetters, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.oneComplexSelectedGetters_proven,
    notes := "Internal one-step helper invariant; the complete recursive wrapper is registered separately." }
]
end JuliaLean.Proofs.base.complex


namespace JuliaLean.Proofs.base.complex
open JuliaLean.Registry
def entriesModels2Group9RecursiveEarly : List Entry := [
  { id := "complex-real-conversion-recursive-effects", juliaFile := "base/complex.jl",
    juliaFns := ["(::Type{T})(z::Complex) where {T<:Real}"],
    statement := "Arbitrary selected getters and scalar callees retain state and exact exceptions through actual same-method recursion; inherited recursive dispatch never uses a caller-supplied implementation.",
    source := "base/complex.jl:44; independent recursion/state/error invariant",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.ComplexRealConversionRecursiveEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.ComplexRealConversionRecursiveEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ComplexRealConversionRecursiveEffectsReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ComplexRealConversionRecursiveEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ComplexRealConversionRecursiveEffects_proven,
    notes := "Quantifies all selected callees without correctness laws; dispatch metadata and value transports encode actual runtime representations." },
  { id := "complex-real-type-query-recursive-effects", juliaFile := "base/complex.jl",
    juliaFns := ["real(T::Type)"],
    statement := "Arbitrary selected getters and scalar callees retain state and exact exceptions through actual same-method recursion; inherited recursive dispatch never uses a caller-supplied implementation.",
    source := "base/complex.jl:120; independent recursion/state/error invariant",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.RealTypeQueryRecursiveEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.RealTypeQueryRecursiveEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.RealTypeQueryRecursiveEffectsReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.RealTypeQueryRecursiveEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.RealTypeQueryRecursiveEffects_proven,
    notes := "Quantifies all selected callees without correctness laws; dispatch metadata and value transports encode actual runtime representations." },
  { id := "complex-integer-recursive-effects", juliaFile := "base/complex.jl",
    juliaFns := ["isinteger(z::Complex)"],
    statement := "Arbitrary selected getters and scalar callees retain state and exact exceptions through actual same-method recursion; inherited recursive dispatch never uses a caller-supplied implementation.",
    source := "base/complex.jl:150; independent recursion/state/error invariant",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.IntegerComplexRecursiveEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.IntegerComplexRecursiveEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.IntegerComplexRecursiveEffectsReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.IntegerComplexRecursiveEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.IntegerComplexRecursiveEffects_proven,
    notes := "Quantifies all selected callees without correctness laws; dispatch metadata and value transports encode actual runtime representations." },
  { id := "complex-finite-recursive-effects", juliaFile := "base/complex.jl",
    juliaFns := ["isfinite(z::Complex)"],
    statement := "Arbitrary selected getters and scalar callees retain state and exact exceptions through actual same-method recursion; inherited recursive dispatch never uses a caller-supplied implementation.",
    source := "base/complex.jl:151; independent recursion/state/error invariant",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.FiniteComplexRecursiveEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.FiniteComplexRecursiveEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.FiniteComplexRecursiveEffectsReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.FiniteComplexRecursiveEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.FiniteComplexRecursiveEffects_proven,
    notes := "Quantifies all selected callees without correctness laws; dispatch metadata and value transports encode actual runtime representations." },
  { id := "complex-nan-recursive-effects", juliaFile := "base/complex.jl",
    juliaFns := ["isnan(z::Complex)"],
    statement := "Arbitrary selected getters and scalar callees retain state and exact exceptions through actual same-method recursion; inherited recursive dispatch never uses a caller-supplied implementation.",
    source := "base/complex.jl:152; independent recursion/state/error invariant",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.NaNComplexRecursiveEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.NaNComplexRecursiveEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.NaNComplexRecursiveEffectsReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.NaNComplexRecursiveEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.NaNComplexRecursiveEffects_proven,
    notes := "Quantifies all selected callees without correctness laws; dispatch metadata and value transports encode actual runtime representations." },
  { id := "complex-infinite-recursive-effects", juliaFile := "base/complex.jl",
    juliaFns := ["isinf(z::Complex)"],
    statement := "Arbitrary selected getters and scalar callees retain state and exact exceptions through actual same-method recursion; inherited recursive dispatch never uses a caller-supplied implementation.",
    source := "base/complex.jl:153; independent recursion/state/error invariant",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.InfiniteComplexRecursiveEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.InfiniteComplexRecursiveEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.InfiniteComplexRecursiveEffectsReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.InfiniteComplexRecursiveEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.InfiniteComplexRecursiveEffects_proven,
    notes := "Quantifies all selected callees without correctness laws; dispatch metadata and value transports encode actual runtime representations." },
  { id := "complex-zero-recursive-effects", juliaFile := "base/complex.jl",
    juliaFns := ["iszero(z::Complex)"],
    statement := "Arbitrary selected getters and scalar callees retain state and exact exceptions through actual same-method recursion; inherited recursive dispatch never uses a caller-supplied implementation.",
    source := "base/complex.jl:154; independent recursion/state/error invariant",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.ZeroComplexRecursiveEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.ZeroComplexRecursiveEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ZeroComplexRecursiveEffectsReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ZeroComplexRecursiveEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ZeroComplexRecursiveEffects_proven,
    notes := "Quantifies all selected callees without correctness laws; dispatch metadata and value transports encode actual runtime representations." },
  { id := "complex-one-recursive-effects", juliaFile := "base/complex.jl",
    juliaFns := ["isone(z::Complex)"],
    statement := "Arbitrary selected getters and scalar callees retain state and exact exceptions through actual same-method recursion; inherited recursive dispatch never uses a caller-supplied implementation.",
    source := "base/complex.jl:155; independent recursion/state/error invariant",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.OneComplexRecursiveEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.OneComplexRecursiveEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.OneComplexRecursiveEffectsReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.OneComplexRecursiveEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.OneComplexRecursiveEffects_proven,
    notes := "Quantifies all selected callees without correctness laws; dispatch metadata and value transports encode actual runtime representations." },
  { id := "complex-native-integer-recursive-classification", juliaFile := "base/complex.jl",
    juliaFns := ["isinteger/isfinite/isnan/isinf/iszero/isone(::Complex)"],
    statement := "Complete recursive classifiers terminate on every machine-integer complex value and satisfy independent mathematical zero/one/integer/finiteness classifications.",
    source := "base/complex.jl:150; independent recursion/state/error invariant",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.NativeIntegerRecursiveClassification, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.nativeIntegerRecursiveClassification_proven,
    notes := "Quantifies all selected callees without correctness laws; dispatch metadata and value transports encode actual runtime representations." },
  { id := "complex-finite-recursive-cycle", juliaFile := "base/complex.jl",
    juliaFns := ["isfinite(::Complex)"],
    statement := "A getter repeatedly returning an argument selecting this same fallback diverges without a fuel cutoff or a fabricated Boolean.",
    source := "base/complex.jl:151; independent recursion/state/error invariant",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.RecursiveFiniteCycleDiverges, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.recursiveFiniteCycleDiverges_proven,
    notes := "Quantifies all selected callees without correctness laws; dispatch metadata and value transports encode actual runtime representations." },
  { id := "complex-array-recursive-effects", juliaFile := "base/complex.jl",
    juliaFns := ["complex(A::AbstractArray{T}) where T"],
    statement := "Every entry queries selected isconcretetype and, when needed, selected Boolean negation; source rejection raises ErrorException before zero/convert, while successful checks retain actual recursive dispatch and failure state.",
    source := "base/complex.jl:1155; independent recursion/state/error invariant",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.ComplexArrayRecursiveEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.ComplexArrayRecursiveEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ComplexArrayRecursiveEffectsReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ComplexArrayRecursiveEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ComplexArrayRecursiveEffects_proven,
    notes := "Quantifies all selected callees without correctness laws; dispatch metadata and value transports encode actual runtime representations." },
  { id := "complex-array-cycle", juliaFile := "base/complex.jl",
    juliaFns := ["complex(A::AbstractArray{T}) where T"],
    statement := "A zero cycle with selected true concreteness queries and repeated inherited array dispatch diverges before conversion.",
    source := "base/complex.jl:1155; independent recursion/state/error invariant",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ComplexArrayCycleDiverges, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.complexArrayCycleDiverges_proven,
    notes := "Quantifies all selected callees without correctness laws; dispatch metadata and value transports encode actual runtime representations." } ,
  { id := "complex-real-error-construction", juliaFile := "base/complex.jl",
    juliaFns := ["(::Type{T})(z::Complex) where {T<:Real}"],
    statement := "The nonreal branch forwards the actual nameof result and original complex argument to selected InexactError construction and throws its actual returned object unchanged, preserving state and suppressing unrelated operations.",
    source := "base/complex.jl:44; independent error ordering and identity invariant",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ComplexRealConversionThrowIdentity, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.complexRealConversionThrowIdentity_proven,
    notes := "Actual selected-callee instances have no assumed correctness laws." },
  { id := "complex-array-false-predicate", juliaFile := "base/complex.jl",
    juliaFns := ["complex(A::AbstractArray{T}) where T"],
    statement := "A selected false isconcretetype result raises the fixed source ErrorException before zero, complex, or array conversion, independently of the intrinsic metadata flag.",
    source := "base/complex.jl:1155; independent error ordering and identity invariant",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ComplexArrayFalsePredicate, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.complexArrayFalsePredicate_proven,
    notes := "Actual selected-callee instances have no assumed correctness laws." }
]
end JuliaLean.Proofs.base.complex


namespace JuliaLean.Proofs.base.complex

open JuliaLean.Registry

def entriesModels2Group9Middle : List Entry := [
  { id := "complex-public-complex", juliaFile := "base/complex.jl",
    juliaFns := ["complex(x::Real)", "complex(x::Real, y::Real)"],
    statement := "Public complex construction preserves arbitrary callee effects and errors; concrete machine-integer construction preserves coordinates or reports an unrepresentable promoted coordinate.",
    source := "base/complex.jl:169-170; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MiddlePublicConstructors, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.middlePublicConstructors_proven },
  { id := "complex-flipsign-effects-and-signs", juliaFile := "base/complex.jl",
    juliaFns := ["flipsign(x::Complex, y::Real)"],
    statement := "flipsign evaluates signbit, complex negation, and ifelse in order even for a false sign, preserves arbitrary callee failures and state, and obeys the modular sign rule on native integers.",
    source := "base/complex.jl:197; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleFlipSign, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.middleFlipSign_proven },
  { id := "complex-show-bool", juliaFile := "base/complex.jl",
    juliaFns := ["show(io::IO, z::Complex{Bool})"],
    statement := "Bool complex display performs one print preserving IO effects and exceptions, and emits the four readable Bool complex representations.",
    source := "base/complex.jl:219-220; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleBoolShow, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.middleBoolShow_proven },
  { id := "complex-read-effects", juliaFile := "base/complex.jl",
    juliaFns := ["read(s::IO, ::Type{Complex{T}}) where T<:Real"],
    statement := "Complex reads perform two ordered reads followed by construction, retaining any failing call's exception and stream state and making no later call.",
    source := "base/complex.jl:232-236; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleReadAudit, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.middleReadAudit_proven },
  { id := "complex-write-effects", juliaFile := "base/complex.jl",
    juliaFns := ["write(s::IO, z::Complex)"],
    statement := "Complex write queries real then imag before one selected write call, preserving arbitrary getter and writer failures with exact post-call state.",
    source := "base/complex.jl:237-239; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleWriteAudit, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.middleWriteAudit_proven },
  { id := "complex-unary-effects", juliaFile := "base/complex.jl",
    juliaFns := ["bswap(z::Complex)", "+(z::Complex)", "-(z::Complex)", "-%(z::Complex)"],
    statement := "Full byte swap and unary arithmetic preserve nested getter/scalar/constructor histories through explicit same-method recursion, retain every failure state, do not manufacture divergence from total nonrecursive calls, and preserve reachable custom-getter divergence. Their internal finite-body helpers have separate ordered-call invariants.",
    source := "base/complex.jl:242,290-291,297; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleUnaryCompleteReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleUnaryCompleteReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleUnaryCompleteReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleUnaryComplete, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleUnaryComplete_proven },
  { id := "complex-equality-effects", juliaFile := "base/complex.jl",
    juliaFns := ["==(z::Complex, w::Complex)"],
    statement := "Full complex equality retains eager nested comparison order through explicit recursion, uses Bool conjunction when all selected leaves return Bool, preserves arbitrary failure states, and retains custom-getter divergence. Its finite-body helper additionally checks each Bool versus open-& gate.",
    source := "base/complex.jl:246; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleEqualityCompleteReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleEqualityCompleteReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleEqualityCompleteReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleEqualityComplete, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleEqualityComplete_proven },
  { id := "complex-real-complex-equality-effects", juliaFile := "base/complex.jl",
    juliaFns := ["==(x::Real, z::Complex)"],
    statement := "Real-complex equality preserves custom or inherited condition dispatch, queries real and performs scalar equality only for true, returns false without equality for false, and preserves exact callee errors and state.",
    source := "base/complex.jl:248; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleRealEqualityAudit, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.middleRealEqualityAudit_proven },
  { id := "complex-real-complex-isequal-effects", juliaFile := "base/complex.jl",
    juliaFns := ["isequal(z::Real, w::Complex)"],
    statement := "Full real-complex isequal retains both recursive comparison sites, getter/zero order and assertion throw points, returns the conjunction of successful Bool leaves, and preserves arbitrary failure states and reachable divergence. Its finite-body helper checks eager evaluation after false.",
    source := "base/complex.jl:252; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleIsequalCompleteReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleIsequalCompleteReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleIsequalCompleteReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleIsequalComplete, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleIsequalComplete_proven },
  { id := "complex-membership-effects", juliaFile := "base/complex.jl",
    juliaFns := ["in(x::Complex, r::AbstractRange{<:Real})"],
    statement := "Full complex range membership retains its condition gate and original range through explicit recursive real-query results, preserves false returns and invalid-condition errors at any depth, and retains arbitrary selected failures, mutations, return types and reachable divergence.",
    source := "base/complex.jl:254; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleMembershipCompleteReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleMembershipCompleteReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleMembershipCompleteReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleMembershipComplete, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleMembershipComplete_proven },
  { id := "complex-abs2-effects", juliaFile := "base/complex.jl",
    juliaFns := ["abs2(z::Complex)"],
    statement := "Squared norm queries each component twice without caching, performs the real product before imaginary queries, and preserves arbitrary getter/scalar failures and post-call state.",
    source := "base/complex.jl:282; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleAbs2Audit, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.middleAbs2Audit_proven },
  { id := "complex-integer-inverse", juliaFile := "base/complex.jl",
    juliaFns := ["inv(z::Complex{<:Integer})"],
    statement := "Recursive integer inverse performs one or more float calls followed by the distinct inverse target, preserving errors at every depth; native integer instances terminate and satisfy finite/NaN, axis, and sign invariants.",
    source := "base/complex.jl:288; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleIntegerInverseReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleIntegerInverseReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleIntegerInverseReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleIntegerInverse, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleIntegerInverse_proven },
  { id := "complex-binary-effects", juliaFile := "base/complex.jl",
    juliaFns := ["+(z::Complex, w::Complex)", "-(z::Complex, w::Complex)", "+%(z::Complex, w::Complex)", "-%(z::Complex, w::Complex)"],
    statement := "Full ordinary and wrapping addition/subtraction retain the recursive two-slot query/operation/constructor language, exact selected errors and state, and reachable custom-getter divergence. Their finite-body helpers retain all four queries and ordered calls.",
    source := "base/complex.jl:292-293,298-299; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleBinaryCompleteReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleBinaryCompleteReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleBinaryCompleteReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleBinaryComplete, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleBinaryComplete_proven },
  { id := "complex-multiply-effects", juliaFile := "base/complex.jl",
    juliaFns := ["*(z::Complex, w::Complex)", "*%(z::Complex, w::Complex)"],
    statement := "Full ordinary and wrapping multiplication retain the four recursively nested product slots and all repeated query order, keep real subtraction before cross products, preserve exact selected failures/state and reachable divergence, and separately check the finite-body helper call sequence.",
    source := "base/complex.jl:294-295,300-301; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleMultiplyCompleteReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleMultiplyCompleteReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleMultiplyCompleteReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleMultiplyComplete, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleMultiplyComplete_proven },
  { id := "complex-mulsub-effects", juliaFile := "base/complex.jl",
    juliaFns := ["_mulsub(a::T, b::T, c::T) where {T<:Real}"],
    statement := "Internal _mulsub evaluates negation once before muladd and propagates any failure with its exact state; no algebraic law is assumed for arbitrary scalar methods.",
    source := "base/complex.jl:304; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleMulsubAudit, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.middleMulsubAudit_proven },
  { id := "complex-integer-arithmetic-abs2", juliaFile := "base/complex.jl",
    juliaFns := ["abs2(z::Complex)", "+(z::Complex)", "-(z::Complex)", "+(z::Complex, w::Complex)", "-(z::Complex, w::Complex)", "*(z::Complex, w::Complex)", "-%(z::Complex)", "+%(z::Complex, w::Complex)", "-%(z::Complex, w::Complex)", "*%(z::Complex, w::Complex)", "_mulsub(a::T, b::T, c::T) where {T<:Real}"],
    statement := "Across every machine-integer width and input value, native complex arithmetic, squared norm, wrapping arithmetic, and the internal mulsub helper agree with independent mathematical expressions modulo the width.",
    source := "base/complex.jl:282,290-301,304; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleNativeIntegerArithmetic, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.middleNativeIntegerArithmetic_proven },
  { id := "complex-integer-equality", juliaFile := "base/complex.jl",
    juliaFns := ["==(z::Complex, w::Complex)", "==(x::Real, z::Complex)", "isequal(z::Real, w::Complex)"],
    statement := "Native integer complex equality and real-complex equality/isequal are characterized by exact mathematical coordinates over all ten machine-integer types.",
    source := "base/complex.jl:246,248,252; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MiddleNativeIntegerEquality, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.middleNativeIntegerEquality_proven }
]

end JuliaLean.Proofs.base.complex


namespace JuliaLean.Proofs.base.complex

open JuliaLean.Registry

/-- Full mixed methods, their actual finite-body dependencies, and native checks. -/
def entriesModels2Group9Mixed : List Entry := [





  { id := "complex-mixed-add-real-complex-bool-effects", juliaFile := "base/complex.jl",
    juliaFns := ["+(x::Real, z::Complex{Bool})"],
    statement := "Real-plus-ComplexBool passes the scalar before the stored real Boolean, then forwards the actual result and unchanged imaginary Boolean through constructor dispatch, preserving state and errors.",
    source := "base/complex.jl:325-325 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; independent call, dataflow, state and error invariant", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedAddRealComplexBoolEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.mixedAddRealComplexBool_proven,
    notes := "Arbitrary selected callees are quantified with no correctness laws; totality is observed as a no-new-divergence conclusion, never assumed as an input condition." },
  { id := "complex-mixed-add-complex-bool-real-effects", juliaFile := "base/complex.jl",
    juliaFns := ["+(z::Complex{Bool}, x::Real)"],
    statement := "ComplexBool-plus-real passes the stored real Boolean before the scalar, preserving scalar operand order, constructor arguments, result identity, state and errors.",
    source := "base/complex.jl:326-326 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; independent call, dataflow, state and error invariant", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedAddComplexBoolRealEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.mixedAddComplexBoolReal_proven,
    notes := "Arbitrary selected callees are quantified with no correctness laws; totality is observed as a no-new-divergence conclusion, never assumed as an input condition." },
  { id := "complex-mixed-subtract-real-complex-bool-effects", juliaFile := "base/complex.jl",
    juliaFns := ["-(x::Real, z::Complex{Bool})"],
    statement := "Real-minus-ComplexBool computes the difference before passing it and the imaginary Boolean to selected oftype, negates the actual converted result, then constructs with the original difference; errors and all effects remain ordered.",
    source := "base/complex.jl:327-331 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; independent call, dataflow, state and error invariant", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedSubtractRealComplexBoolEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.mixedSubtractRealComplexBool_proven,
    notes := "Arbitrary selected callees are quantified with no correctness laws; totality is observed as a no-new-divergence conclusion, never assumed as an input condition." },
  { id := "complex-mixed-subtract-complex-bool-real-effects", juliaFile := "base/complex.jl",
    juliaFns := ["-(z::Complex{Bool}, x::Real)"],
    statement := "ComplexBool-minus-real subtracts the scalar from the real Boolean and passes the actual result with the unchanged imaginary Boolean to construction; all state changes and first errors are preserved.",
    source := "base/complex.jl:332-332 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; independent call, dataflow, state and error invariant", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedSubtractComplexBoolRealEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.mixedSubtractComplexBoolReal_proven,
    notes := "Arbitrary selected callees are quantified with no correctness laws; totality is observed as a no-new-divergence conclusion, never assumed as an input condition." },
  { id := "complex-mixed-multiply-real-complex-bool-effects", juliaFile := "base/complex.jl",
    juliaFns := ["*(x::Real, z::Complex{Bool})"],
    statement := "Real-times-ComplexBool evaluates two products in coordinate order with the scalar on the left, retains both actual results, and performs construction only after both calls succeed.",
    source := "base/complex.jl:333-333 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; independent call, dataflow, state and error invariant", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMultiplyRealComplexBoolEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.mixedMultiplyRealComplexBool_proven,
    notes := "Arbitrary selected callees are quantified with no correctness laws; totality is observed as a no-new-divergence conclusion, never assumed as an input condition." },
  { id := "complex-mixed-multiply-complex-bool-real-effects", juliaFile := "base/complex.jl",
    juliaFns := ["*(z::Complex{Bool}, x::Real)"],
    statement := "ComplexBool-times-real evaluates two products in coordinate order with the scalar on the right, then forwards both actual results while preserving state and first-error behavior.",
    source := "base/complex.jl:334-334 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; independent call, dataflow, state and error invariant", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMultiplyComplexBoolRealEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.mixedMultiplyComplexBoolReal_proven,
    notes := "Arbitrary selected callees are quantified with no correctness laws; totality is observed as a no-new-divergence conclusion, never assumed as an input condition." },

  { id := "complex-mixed-add-complex-real-effects", juliaFile := "base/complex.jl",
    juliaFns := ["+(z::Complex, x::Real)"],
    statement := "The method retains scalar-left operation order despite its complex-first argument list, evaluates every selected component query at its literal source position, forwards the actual returned runtime values, and conserves selected-callee state, first errors and constructor result identity.",
    source := "base/complex.jl:338-338 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; independent call, dataflow, state and error invariant", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedAddComplexRealEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.mixedAddComplexReal_proven,
    notes := "Arbitrary selected callees are quantified with no correctness laws; totality is observed as a no-new-divergence conclusion, never assumed as an input condition." },



  { id := "complex-mixed-multiply-complex-real-effects", juliaFile := "base/complex.jl",
    juliaFns := ["*(z::Complex, x::Real)"],
    statement := "The method retains scalar-left operation order despite its complex-first argument list, evaluates every selected component query at its literal source position, forwards the actual returned runtime values, and conserves selected-callee state, first errors and constructor result identity.",
    source := "base/complex.jl:346-346 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; independent call, dataflow, state and error invariant", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMultiplyComplexRealEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.mixedMultiplyComplexReal_proven,
    notes := "Arbitrary selected callees are quantified with no correctness laws; totality is observed as a no-new-divergence conclusion, never assumed as an input condition." },
  { id := "complex-mixed-muladd-forwarding-effects", juliaFile := "base/complex.jl",
    juliaFns := ["muladd(x::Real, z::Complex, y::Union{Real,Complex})"],
    statement := "The installed real-complex muladd forwarding method makes exactly one call with complex first, scalar second and original addend third, returning its actual result and preserving state, errors and divergence.",
    source := "base/complex.jl:348-348 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; independent call, dataflow, state and error invariant", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMuladdForwardingEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.mixedMuladdForwarding_proven,
    notes := "Arbitrary selected callees are quantified with no correctness laws; totality is observed as a no-new-divergence conclusion, never assumed as an input condition." },




  { id := "complex-mixed-divide-real-complex-effects", juliaFile := "base/complex.jl",
    juliaFns := ["/(a::R, z::S) where {R<:Real,S<:Complex}"],
    statement := "Real-over-complex division calls type promotion first, invokes its actual returned callable on only the complex input, inverts that returned value, then multiplies original scalar by the actual inverse; state and first errors are preserved.",
    source := "base/complex.jl:357-357 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; independent call, dataflow, state and error invariant", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedDivideRealComplexEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.mixedDivideRealComplex_proven,
    notes := "Arbitrary selected callees are quantified with no correctness laws; totality is observed as a no-new-divergence conclusion, never assumed as an input condition." },

  { id := "complex-mixed-native-integer-arithmetic", juliaFile := "base/complex.jl",
    juliaFns := ["+(x::Bool, z::Complex)", "+(z::Complex, x::Bool)", "-(x::Bool, z::Complex)", "-(z::Complex, x::Bool)", "*(z::Complex, x::Bool)", "+(x::Real, z::Complex)", "+(z::Complex, x::Real)", "-(x::Real, z::Complex)", "-(z::Complex, x::Real)", "*(x::Real, z::Complex)", "*(z::Complex, x::Real)"],
    statement := "Every machine-integer width/value satisfies the Gaussian-integer coordinate formulas modulo its native word width for mixed Boolean/integer and same-type real/complex addition, subtraction and multiplication; no overflow cases are excluded.",
    source := "base/complex.jl:318-346; manual/integers-and-floating-point-numbers.md:231-249; manual/complex-and-rational-numbers.md", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedNativeIntegerArithmetic, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.mixedNativeIntegerArithmetic_proven },
  { id := "complex-mixed-native-integer-muladd", juliaFile := "base/complex.jl",
    juliaFns := ["muladd(x::Real, z::Complex, y::Union{Real,Complex})", "muladd(z::Complex, x::Real, y::Real)", "muladd(z::Complex, x::Real, w::Complex)", "muladd(x::Real, y::Real, z::Complex)", "muladd(z::Complex, w::Complex, x::Real)"],
    statement := "Every machine-integer width/value satisfies Gaussian-integer product-plus-addend coordinate formulas modulo native word width for the four mixed muladd bodies and both real/complex forwarding addends, including intermediate overflow.",
    source := "base/complex.jl:348-355; manual/integers-and-floating-point-numbers.md:231-249; manual/complex-and-rational-numbers.md", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedNativeIntegerMuladd, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.mixedNativeIntegerMuladd_proven },
  { id := "complex-mixed-native-bool-float-multiplication", juliaFile := "base/complex.jl",
    juliaFns := ["*(z::Complex, x::Bool)", "*(x::Real, z::Complex{Bool})", "*(z::Complex{Bool}, x::Real)"],
    statement := "For every Float64 bit pattern, multiplying a coordinate by true preserves all bits; multiplying by false yields zero with the original coordinate's sign, including infinities and NaNs. The complex wrappers preserve both coordinate results.",
    source := "base/complex.jl:323,333-334; base/bool.jl:161-165", status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedNativeBoolFloatMultiplication, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.mixedNativeBoolFloatMultiplication_proven },
  { id := "complex-division-same-opening-failures",
    juliaFile := "base/complex.jl",
    juliaFns := ["/(a::Complex{T}, b::Complex{T}) where T<:Real"],
    statement := "Same-component complex division evaluates real(a), imag(a), real(b), imag(b) in order, eagerly tests both actual denominator accessor results, and preserves the first thrown accessor or arithmetic error and its post-call state, and raises local TypeError only after an actual non-Bool branch condition. Its infinite-denominator finite-numerator branch completes both sign calls before each single ternary multiplication, including all failure prefixes. This includes state effects, type-changing arithmetic and recursive reselection of the inherited division method.",
    source := "base/complex.jl:360-377 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; independent trace and exception/state invariant",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedDivisionOpeningAndFailureAudit,
    thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedDivisionOpeningAndFailureAudit_proven,
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedDivisionOpeningAndFailureAuditReasonable,
    rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedDivisionOpeningAndFailureAuditReasonable_weaken,
    rstatus := .proven,
    rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedDivisionOpeningAndFailureAuditReasonable_proven,
    notes := "Quantifies arbitrary selected callees and pure runtime dispatch classifications and component accessors without behavioral correctness laws. Standard ExceptT/StateT/Option semantics retain state on exceptions and represent divergence by none; recursive inherited calls execute a partial_fixpoint, never a callee callback." },
  { id := "complex-mixed-add-bool-complex-recursive-effects", juliaFile := "base/complex.jl",
    juliaFns := ["+(x::Bool, z::Complex)"],
    statement := "The full recursive method retains its mandated first opening component queries and source receivers, returns the final constructor's actual value, and preserves the identity and post-call state of its first selected-callee failure. Inherited method reselection is executed recursively; when all classifications select other methods and all callees terminate, the full execution terminates.",
    source := "base/complex.jl:318-318 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; independent complete-recursion observation invariant", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedAddBoolComplexRecursiveEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedAddBoolComplexRecursiveEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedAddBoolComplexRecursiveEffectsReasonable_proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedAddBoolComplexRecursiveEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedAddBoolComplexRecursiveEffects_proven,
    notes := "Quantifies arbitrary selected callees, component queries, pure dispatch classifications and result-carrier embeddings. The finite helper addBoolComplex is an actual dependency with a separate detailed dataflow audit and applicable native arithmetic checks. The embedding only re-encodes the same runtime value; it is not a Julia conversion or recursive callback." },
  { id := "complex-mixed-add-complex-bool-recursive-effects", juliaFile := "base/complex.jl",
    juliaFns := ["+(z::Complex, x::Bool)"],
    statement := "The full recursive method retains its mandated first opening component queries and source receivers, returns the final constructor's actual value, and preserves the identity and post-call state of its first selected-callee failure. Inherited method reselection is executed recursively; when all classifications select other methods and all callees terminate, the full execution terminates.",
    source := "base/complex.jl:319-319 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; independent complete-recursion observation invariant", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedAddComplexBoolRecursiveEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedAddComplexBoolRecursiveEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedAddComplexBoolRecursiveEffectsReasonable_proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedAddComplexBoolRecursiveEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedAddComplexBoolRecursiveEffects_proven,
    notes := "Quantifies arbitrary selected callees, component queries, pure dispatch classifications and result-carrier embeddings. The finite helper addComplexBool is an actual dependency with a separate detailed dataflow audit and applicable native arithmetic checks. The embedding only re-encodes the same runtime value; it is not a Julia conversion or recursive callback." },
  { id := "complex-mixed-subtract-bool-complex-recursive-effects", juliaFile := "base/complex.jl",
    juliaFns := ["-(x::Bool, z::Complex)"],
    statement := "The full recursive method retains its mandated first opening component queries and source receivers, returns the final constructor's actual value, and preserves the identity and post-call state of its first selected-callee failure. Inherited method reselection is executed recursively; when all classifications select other methods and all callees terminate, the full execution terminates.",
    source := "base/complex.jl:320-320 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; independent complete-recursion observation invariant", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedSubtractBoolComplexRecursiveEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedSubtractBoolComplexRecursiveEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedSubtractBoolComplexRecursiveEffectsReasonable_proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedSubtractBoolComplexRecursiveEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedSubtractBoolComplexRecursiveEffects_proven,
    notes := "Quantifies arbitrary selected callees, component queries, pure dispatch classifications and result-carrier embeddings. The finite helper subtractBoolComplex is an actual dependency with a separate detailed dataflow audit and applicable native arithmetic checks. The embedding only re-encodes the same runtime value; it is not a Julia conversion or recursive callback." },
  { id := "complex-mixed-subtract-complex-bool-recursive-effects", juliaFile := "base/complex.jl",
    juliaFns := ["-(z::Complex, x::Bool)"],
    statement := "The full recursive method retains its mandated first opening component queries and source receivers, returns the final constructor's actual value, and preserves the identity and post-call state of its first selected-callee failure. Inherited method reselection is executed recursively; when all classifications select other methods and all callees terminate, the full execution terminates.",
    source := "base/complex.jl:321-321 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; independent complete-recursion observation invariant", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedSubtractComplexBoolRecursiveEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedSubtractComplexBoolRecursiveEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedSubtractComplexBoolRecursiveEffectsReasonable_proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedSubtractComplexBoolRecursiveEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedSubtractComplexBoolRecursiveEffects_proven,
    notes := "Quantifies arbitrary selected callees, component queries, pure dispatch classifications and result-carrier embeddings. The finite helper subtractComplexBool is an actual dependency with a separate detailed dataflow audit and applicable native arithmetic checks. The embedding only re-encodes the same runtime value; it is not a Julia conversion or recursive callback." },
  { id := "complex-mixed-multiply-complex-bool-recursive-effects", juliaFile := "base/complex.jl",
    juliaFns := ["*(z::Complex, x::Bool)"],
    statement := "The full recursive method retains its mandated first opening component queries and source receivers, returns the final constructor's actual value, and preserves the identity and post-call state of its first selected-callee failure. Inherited method reselection is executed recursively; when all classifications select other methods and all callees terminate, the full execution terminates.",
    source := "base/complex.jl:323-323 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; independent complete-recursion observation invariant", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMultiplyComplexBoolRecursiveEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMultiplyComplexBoolRecursiveEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMultiplyComplexBoolRecursiveEffectsReasonable_proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMultiplyComplexBoolRecursiveEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMultiplyComplexBoolRecursiveEffects_proven,
    notes := "Quantifies arbitrary selected callees, component queries, pure dispatch classifications and result-carrier embeddings. The finite helper multiplyComplexBool is an actual dependency with a separate detailed dataflow audit and applicable native arithmetic checks. The embedding only re-encodes the same runtime value; it is not a Julia conversion or recursive callback." },
  { id := "complex-mixed-add-real-complex-recursive-effects", juliaFile := "base/complex.jl",
    juliaFns := ["+(x::Real, z::Complex)"],
    statement := "The full recursive method retains its mandated first opening component queries and source receivers, returns the final constructor's actual value, and preserves the identity and post-call state of its first selected-callee failure. Inherited method reselection is executed recursively; when all classifications select other methods and all callees terminate, the full execution terminates.",
    source := "base/complex.jl:337-337 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; independent complete-recursion observation invariant", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedAddRealComplexRecursiveEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedAddRealComplexRecursiveEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedAddRealComplexRecursiveEffectsReasonable_proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedAddRealComplexRecursiveEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedAddRealComplexRecursiveEffects_proven,
    notes := "Quantifies arbitrary selected callees, component queries, pure dispatch classifications and result-carrier embeddings. The finite helper addRealComplex is an actual dependency with a separate detailed dataflow audit and applicable native arithmetic checks. The embedding only re-encodes the same runtime value; it is not a Julia conversion or recursive callback." },
  { id := "complex-mixed-subtract-real-complex-recursive-effects", juliaFile := "base/complex.jl",
    juliaFns := ["-(x::Real, z::Complex)"],
    statement := "The full recursive method retains its mandated first opening component queries and source receivers, returns the final constructor's actual value, and preserves the identity and post-call state of its first selected-callee failure. Inherited method reselection is executed recursively; when all classifications select other methods and all callees terminate, the full execution terminates.",
    source := "base/complex.jl:339-343 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; independent complete-recursion observation invariant", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedSubtractRealComplexRecursiveEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedSubtractRealComplexRecursiveEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedSubtractRealComplexRecursiveEffectsReasonable_proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedSubtractRealComplexRecursiveEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedSubtractRealComplexRecursiveEffects_proven,
    notes := "Quantifies arbitrary selected callees, component queries, pure dispatch classifications and result-carrier embeddings. The finite helper subtractRealComplex is an actual dependency with a separate detailed dataflow audit and applicable native arithmetic checks. The embedding only re-encodes the same runtime value; it is not a Julia conversion or recursive callback." },
  { id := "complex-mixed-subtract-complex-real-recursive-effects", juliaFile := "base/complex.jl",
    juliaFns := ["-(z::Complex, x::Real)"],
    statement := "The full recursive method retains its mandated first opening component queries and source receivers, returns the final constructor's actual value, and preserves the identity and post-call state of its first selected-callee failure. Inherited method reselection is executed recursively; when all classifications select other methods and all callees terminate, the full execution terminates.",
    source := "base/complex.jl:344-344 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; independent complete-recursion observation invariant", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedSubtractComplexRealRecursiveEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedSubtractComplexRealRecursiveEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedSubtractComplexRealRecursiveEffectsReasonable_proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedSubtractComplexRealRecursiveEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedSubtractComplexRealRecursiveEffects_proven,
    notes := "Quantifies arbitrary selected callees, component queries, pure dispatch classifications and result-carrier embeddings. The finite helper subtractComplexReal is an actual dependency with a separate detailed dataflow audit and applicable native arithmetic checks. The embedding only re-encodes the same runtime value; it is not a Julia conversion or recursive callback." },
  { id := "complex-mixed-multiply-real-complex-recursive-effects", juliaFile := "base/complex.jl",
    juliaFns := ["*(x::Real, z::Complex)"],
    statement := "The full recursive method retains its mandated first opening component queries and source receivers, returns the final constructor's actual value, and preserves the identity and post-call state of its first selected-callee failure. Inherited method reselection is executed recursively; when all classifications select other methods and all callees terminate, the full execution terminates.",
    source := "base/complex.jl:345-345 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; independent complete-recursion observation invariant", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMultiplyRealComplexRecursiveEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMultiplyRealComplexRecursiveEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMultiplyRealComplexRecursiveEffectsReasonable_proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMultiplyRealComplexRecursiveEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMultiplyRealComplexRecursiveEffects_proven,
    notes := "Quantifies arbitrary selected callees, component queries, pure dispatch classifications and result-carrier embeddings. The finite helper multiplyRealComplex is an actual dependency with a separate detailed dataflow audit and applicable native arithmetic checks. The embedding only re-encodes the same runtime value; it is not a Julia conversion or recursive callback." },
  { id := "complex-mixed-muladd-complex-real-real-recursive-effects", juliaFile := "base/complex.jl",
    juliaFns := ["muladd(z::Complex, x::Real, y::Real)"],
    statement := "The full recursive method retains its mandated first opening component queries and source receivers, returns the final constructor's actual value, and preserves the identity and post-call state of its first selected-callee failure. Inherited method reselection is executed recursively; when all classifications select other methods and all callees terminate, the full execution terminates.",
    source := "base/complex.jl:349-349 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; independent complete-recursion observation invariant", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMuladdComplexRealRealRecursiveEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMuladdComplexRealRealRecursiveEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMuladdComplexRealRealRecursiveEffectsReasonable_proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMuladdComplexRealRealRecursiveEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMuladdComplexRealRealRecursiveEffects_proven,
    notes := "Quantifies arbitrary selected callees, component queries, pure dispatch classifications and result-carrier embeddings. The finite helper muladdComplexRealReal is an actual dependency with a separate detailed dataflow audit and applicable native arithmetic checks. The embedding only re-encodes the same runtime value; it is not a Julia conversion or recursive callback." },
  { id := "complex-mixed-muladd-complex-real-complex-recursive-effects", juliaFile := "base/complex.jl",
    juliaFns := ["muladd(z::Complex, x::Real, w::Complex)"],
    statement := "The full recursive method retains its mandated two opening component queries and source receivers, returns the final constructor's actual value, and preserves the identity and post-call state of its first selected-callee failure. Inherited method reselection is executed recursively; when all classifications select other methods and all callees terminate, the full execution terminates.",
    source := "base/complex.jl:350-351 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; independent complete-recursion observation invariant", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMuladdComplexRealComplexRecursiveEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMuladdComplexRealComplexRecursiveEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMuladdComplexRealComplexRecursiveEffectsReasonable_proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMuladdComplexRealComplexRecursiveEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMuladdComplexRealComplexRecursiveEffects_proven,
    notes := "Quantifies arbitrary selected callees, component queries, pure dispatch classifications and result-carrier embeddings. The finite helper muladdComplexRealComplex is an actual dependency with a separate detailed dataflow audit and applicable native arithmetic checks. The embedding only re-encodes the same runtime value; it is not a Julia conversion or recursive callback." },
  { id := "complex-mixed-muladd-real-real-complex-recursive-effects", juliaFile := "base/complex.jl",
    juliaFns := ["muladd(x::Real, y::Real, z::Complex)"],
    statement := "The full recursive method retains its mandated first opening component queries and source receivers, returns the final constructor's actual value, and preserves the identity and post-call state of its first selected-callee failure. Inherited method reselection is executed recursively; when all classifications select other methods and all callees terminate, the full execution terminates.",
    source := "base/complex.jl:352-352 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; independent complete-recursion observation invariant", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMuladdRealRealComplexRecursiveEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMuladdRealRealComplexRecursiveEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMuladdRealRealComplexRecursiveEffectsReasonable_proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMuladdRealRealComplexRecursiveEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMuladdRealRealComplexRecursiveEffects_proven,
    notes := "Quantifies arbitrary selected callees, component queries, pure dispatch classifications and result-carrier embeddings. The finite helper muladdRealRealComplex is an actual dependency with a separate detailed dataflow audit and applicable native arithmetic checks. The embedding only re-encodes the same runtime value; it is not a Julia conversion or recursive callback." },
  { id := "complex-mixed-muladd-complex-complex-real-recursive-effects", juliaFile := "base/complex.jl",
    juliaFns := ["muladd(z::Complex, w::Complex, x::Real)"],
    statement := "The full recursive method retains its mandated four opening component queries and source receivers, returns the final constructor's actual value, and preserves the identity and post-call state of its first selected-callee failure. Inherited method reselection is executed recursively; when all classifications select other methods and all callees terminate, the full execution terminates.",
    source := "base/complex.jl:353-355 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; independent complete-recursion observation invariant", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMuladdComplexComplexRealRecursiveEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMuladdComplexComplexRealRecursiveEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMuladdComplexComplexRealRecursiveEffectsReasonable_proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMuladdComplexComplexRealRecursiveEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedMuladdComplexComplexRealRecursiveEffects_proven,
    notes := "Quantifies arbitrary selected callees, component queries, pure dispatch classifications and result-carrier embeddings. The finite helper muladdComplexComplexReal is an actual dependency with a separate detailed dataflow audit and applicable native arithmetic checks. The embedding only re-encodes the same runtime value; it is not a Julia conversion or recursive callback." },
  { id := "complex-mixed-divide-complex-real-recursive-effects", juliaFile := "base/complex.jl",
    juliaFns := ["/(z::Complex, x::Real)"],
    statement := "The full recursive method retains its mandated first opening component queries and source receivers, returns the final constructor's actual value, and preserves the identity and post-call state of its first selected-callee failure. Inherited method reselection is executed recursively; when all classifications select other methods and all callees terminate, the full execution terminates.",
    source := "base/complex.jl:358-358 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; independent complete-recursion observation invariant", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedDivideComplexRealRecursiveEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedDivideComplexRealRecursiveEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedDivideComplexRealRecursiveEffectsReasonable_proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedDivideComplexRealRecursiveEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.MixedDivideComplexRealRecursiveEffects_proven,
    notes := "Quantifies arbitrary selected callees, component queries, pure dispatch classifications and result-carrier embeddings. The finite helper divideComplexReal is an actual dependency with a separate detailed dataflow audit and applicable native arithmetic checks. The embedding only re-encodes the same runtime value; it is not a Julia conversion or recursive callback." }
]

end JuliaLean.Proofs.base.complex


namespace JuliaLean.Proofs.base.complex

open JuliaLean.Registry

def entriesModels2Group9Late : List Entry := [
  { id := "complex-angle-effects", juliaFile := "base/complex.jl",
    juliaFns := ["angle(z::Complex)"],
    statement := "Imaginary and real getters precede exactly one atan call; arbitrary getter/callee errors preserve their exact state, and the selected atan result is returned.",
    source := "base/complex.jl:651; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.LateAngleAudit, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.lateAngleAudit_proven },
  { id := "complex-logarithm-bases-effects", juliaFile := "base/complex.jl",
    juliaFns := ["log10(z::Complex)", "log2(z::Complex)"],
    statement := "Log10 and log2 compute one complex logarithm, preserve their native literal 10 or 2 at conversion, retain ordered effects and exact failures, and return the selected quotient result.",
    source := "base/complex.jl:695-702; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.LateLogarithmBasesAudit, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.lateLogarithmBasesAudit_proven },
  { id := "complex-same-type-power-effects", juliaFile := "base/complex.jl",
    juliaFns := ["^(z::Complex{T}, p::Complex{T}) where T<:Real", "^(z::Complex{T}, p::T) where T<:Real", "^(z::T, p::Complex{T}) where T<:Real"],
    statement := "Same-type power wrappers preserve Real/Complex argument tags, perform exactly one selected helper call, and retain its actual result, errors, and final state.",
    source := "base/complex.jl:882-884; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.LateSameTypePowerAudit, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.lateSameTypePowerAudit_proven },
  { id := "complex-boolean-power-effects", juliaFile := "base/complex.jl",
    juliaFns := ["^(z::Complex, n::Bool)", "^(z::Complex{<:AbstractFloat}, n::Bool)", "^(z::Complex{<:Integer}, n::Bool)"],
    statement := "All Boolean-power methods return the original object for true with no one call; false performs one selected one call and preserves its arbitrary return, failure, and state. Installed Float64 instances cover every bit pattern and positive-zero identity.",
    source := "base/complex.jl:886,889-890; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.LateBooleanPowers, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.lateBooleanPowers_proven },
  { id := "complex-integer-power-redispatch", juliaFile := "base/complex.jl",
    juliaFns := ["^(z::Complex, n::Integer)"],
    statement := "Integer power retains arbitrary finite constructor redispatch histories, exact errors/state and selected results; unending same-method cycles diverge, and finite observer-controlled chains reach the selected target without changing the original base or exponent.",
    source := "base/complex.jl:887; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.LateIntegerPower,
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.LateIntegerPowerReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.LateIntegerPowerReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.LateIntegerPowerReasonable_proven,
    thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.LateIntegerPower_proven },
  { id := "complex-inverse-trig-rotation-effects", juliaFile := "base/complex.jl",
    juliaFns := ["atan(z::Complex)", "asinh(z::Complex)"],
    statement := "Atan and asinh retain the selected input and output getter order, both negations, constructors and transcendental call; every failure state and the actual final constructor result are preserved.",
    source := "base/complex.jl:986-989,1024-1027; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.LateRotationAudit, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.lateRotationAudit_proven },
  { id := "complex-round-effects-defaults", juliaFile := "base/complex.jl",
    juliaFns := ["round(z::Complex, rr::RoundingMode=RoundNearest, ri::RoundingMode=rr; kwargs...)"],
    statement := "Full complex rounding preserves nested recursive getter/callee effects, both modes and original arbitrary keywords, recursive single-mode defaults and top-level defaults, the actual final constructor result, exact failure state, and reachable divergence. The finite-body helper has its own forwarding invariant.",
    source := "base/complex.jl:1093-1126; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.LateRoundCompleteReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.LateRoundCompleteReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.LateRoundCompleteReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.LateRoundComplete, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.LateRoundComplete_proven },
  { id := "complex-float-effects-classification", juliaFile := "base/complex.jl",
    juliaFns := ["float(z::Complex)"],
    statement := "Full complex float preserves recursive getter/conversion/constructor histories, actual results and exact failures, and reachable divergence; total nonrecursive selected calls cannot introduce divergence. Native finite-body instances over every machine integer have finite Float64 coordinates with correct zero classification and sign.",
    source := "base/complex.jl:1130; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.LateFloatComplete,
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.LateFloatCompleteReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.LateFloatCompleteReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.LateFloatCompleteReasonable_proven,
    thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.LateFloatComplete_proven },


  { id := "complex-epsilon-value-effects", juliaFile := "base/complex.jl",
    juliaFns := ["eps(z::Complex{<:AbstractFloat})"],
    statement := "Full value epsilon preserves every recursive eps/eps/hypot frame, exact selected results, exceptions and state, and reachable custom-getter divergence; total nonrecursive calls cannot introduce divergence. Its finite-body helper retains real-before-imaginary query order.",
    source := "base/complex.jl:1164; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.LateEpsilonComplete,
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.LateEpsilonCompleteReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.LateEpsilonCompleteReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.LateEpsilonCompleteReasonable_proven,
    thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.LateEpsilonComplete_proven },
  { id := "complex-epsilon-type-effects", juliaFile := "base/complex.jl",
    juliaFns := ["eps(::Type{Complex{T}}) where {T<:AbstractFloat}"],
    statement := "Type epsilon retains the native Int factor two, completes sqrt before eps(T), and preserves every selected result, exception and state through the final product.",
    source := "base/complex.jl:1166; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.LateEpsilonTypeAudit, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.lateEpsilonTypeAudit_proven }
]

end JuliaLean.Proofs.base.complex


namespace JuliaLean.Proofs.base.complex

open JuliaLean.Registry

/-- Observation property for the additive show_unquoted model. -/
def entriesModels2Group9ShowUnquoted : List Entry := [
  { id := "complex-show-unquoted-effects",
    juliaFile := "base/complex.jl",
    juliaFns := ["show_unquoted(io::IO, z::Complex, ::Int, prec::Int)"],
    statement := "Complex show_unquoted adds parentheses exactly when the supplied native Int precedence is at least 11, passes the original IO handle and value to print/show in source order, returns the last actual call result, and preserves first exceptions with all completed state changes.",
    source := "base/complex.jl:222-230; fixed + precedence: base/show.jl:1706-1713 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.MixedShowUnquotedEffects,
    thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.mixedShowUnquotedEffects_proven,
    notes := "All native Int64 precedence and ignored-indent values are covered, with arbitrary IO handles, components, selected return values, state changes, and errors. The parser precedence for the fixed Symbol :+ is 11." }
]

end JuliaLean.Proofs.base.complex


namespace JuliaLean.Proofs.base.complex
open JuliaLean.Registry
def entriesModels2Group9PromotedPower : List Entry := [


]
end JuliaLean.Proofs.base.complex


namespace JuliaLean.Proofs.base.complex

open JuliaLean.Registry

/-- Unproved internal invariant for the complete additive ssqs model. -/
def entriesModels2Group9Ssqs : List Entry := [
  { id := "complex-ssqs-evaluation-typed-assignments",
    juliaFile := "base/complex.jl",
    juliaFns := ["ssqs(x::T, y::T) where T<:Real"],
    statement := "The internal ssqs helper evaluates its two initial products before their sum, forwards actual selected-call results, respects the fixed runtime type guard before conversion and assertion of its typed maximum, distinguishes native exponent identity from selected Int conversion, passes wrapping-negated native exponents to the two original-input ldexp calls, and preserves first exceptions, completed state changes, and returned-value origins.",
    source := "Internal invariant: base/complex.jl:519-531; literal-power lowering base/intfuncs.jl:453-460; typed assignments src/julia-syntax.scm:3870-3893 and doc/src/manual/types.md:85-89 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven,
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.SsqsEvaluationAndTypedAssignmentAuditReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.SsqsEvaluationAndTypedAssignmentAuditReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.SsqsEvaluationAndTypedAssignmentAuditReasonable_proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.SsqsEvaluationAndTypedAssignmentAudit,
    thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.SsqsEvaluationAndTypedAssignmentAudit_proven,
    notes := "This is a narrow internal observation invariant, not a public numerical-accuracy contract. All source inputs, runtime value types, selected stateful/errorful scalar operations, wrong predicate/conversion results, and initial states are quantified without correctness laws. The property observes the complete source body and its condition, exponent-assignment, scaling-condition and fixed-assertion helpers. The syntactic two-tuple assignment evaluates directly into temporaries; no arbitrary destructuring callback is introduced. Files compile with supplied prebuilt imports; no baseline edits or repository rebuild." }
]

end JuliaLean.Proofs.base.complex


namespace JuliaLean.Proofs.base.complex

open JuliaLean.Registry

def entriesModels2Group9Destructure : List Entry := [





]

end JuliaLean.Proofs.base.complex



namespace JuliaLean.Proofs.base.complex

open JuliaLean.Registry

def entriesModels2Group9Reopened : List Entry := [
  { id := "complex-cis-real-destructure-effects", juliaFile := "base/complex.jl",
    juliaFns := ["cis(theta::Real)"],
    statement := "Real cis preserves arbitrary sincos, indexed iteration and constructor effects on one shared heap; iteration uses native indices 1 and 2, Core failures retain their exact states, normal return is the selected constructor value, and total selected calls cannot add divergence.",
    source := "base/complex.jl:587-590; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedCisRealAuditReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedCisRealAuditReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedCisRealAuditReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedCisRealAudit, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedCisRealAudit_proven },
  { id := "complex-cis-complex-destructure-effects", juliaFile := "base/complex.jl",
    juliaFns := ["cis(z::Complex)"],
    statement := "Complex cis preserves the damping-before-real-query order, selected sincos and actual destructuring, two products and terminal constructor, arbitrary exception and mutable-heap states, native iterator indices, and finite-call termination.",
    source := "base/complex.jl:592-596; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedCisComplexAuditReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedCisComplexAuditReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedCisComplexAuditReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedCisComplexAudit, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedCisComplexAudit_proven },
  { id := "complex-cispi-complex-destructure-effects", juliaFile := "base/complex.jl",
    juliaFns := ["cispi(z::Complex)"],
    statement := "Complex cispi preserves actual Irrational-pi multiplication before negation and exponential, all selected getters/iteration/products, exact errors and heap state, terminal constructor provenance, and absence of new divergence for total selected calls.",
    source := "base/complex.jl:620-624; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedCisPiComplexAuditReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedCisPiComplexAuditReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedCisPiComplexAuditReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedCisPiComplexAudit, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedCisPiComplexAudit_proven },
  { id := "complex-tan-destructure-rotation-effects", juliaFile := "base/complex.jl",
    juliaFns := ["tan(z::Complex)"],
    statement := "Tangent preserves open reim and actual Core destructuring, both rotations and tanh call, output imaginary-before-real queries, every selected exception/mutation and native read failure, actual final constructor value, and finite-call termination.",
    source := "base/complex.jl:943-947; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedTangentAuditReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedTangentAuditReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedTangentAuditReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedTangentAudit, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedTangentAudit_proven },
  { id := "complex-sinh-destructure-rotation-effects", juliaFile := "base/complex.jl",
    juliaFns := ["sinh(z::Complex)"],
    statement := "Hyperbolic sine retains selected reim iteration, one sin call between its two constructors, output imaginary-before-real queries, arbitrary changed runtime values and exact heap/error states, and absence of new divergence for total selected calls.",
    source := "base/complex.jl:991-995; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedHyperbolicSineAuditReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedHyperbolicSineAuditReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedHyperbolicSineAuditReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedHyperbolicSineAudit, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedHyperbolicSineAudit_proven },
  { id := "complex-cosh-destructure-effects", juliaFile := "base/complex.jl",
    juliaFns := ["cosh(z::Complex)"],
    statement := "Hyperbolic cosine retains selected reim iteration, one negation and one constructor, directly returns the actual cosine result, and preserves arbitrary failures and shared-heap mutations together with fixed Core read errors and finite-call termination.",
    source := "base/complex.jl:997-1000; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedHyperbolicCosineAuditReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedHyperbolicCosineAuditReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedHyperbolicCosineAuditReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedHyperbolicCosineAudit, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ReopenedHyperbolicCosineAudit_proven }
]

end JuliaLean.Proofs.base.complex


namespace JuliaLean.Proofs.base.complex

open JuliaLean.Registry

/-- Full-domain observation property for generic Complex inverse. -/
def entriesModels2Group9InverseReopened : List Entry := [
  { id := "complex-inverse-generic-effects",
    juliaFile := "base/complex.jl",
    juliaFns := ["inv(z::Complex)"],
    statement := "Generic Complex inv preserves selected reim and indexed-iteration calls on its actual result, evaluates both isinf calls before eager | and its condition check, preserves branch-specific argument/effect order, constructs the finite numerator before denominator arithmetic, returns the final actual constructor/division value, propagates first exceptions with all completed heap and user-state mutations, and introduces no divergence when selected calls are total.",
    source := "base/complex.jl:283-287; base/tuple.jl:161-172; src/julia-syntax.scm:2601-2609 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven,
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.InverseReopenedEvaluationAuditReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.InverseReopenedEvaluationAuditReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.InverseReopenedEvaluationAuditReasonable_proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.InverseReopenedEvaluationAudit,
    thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.InverseReopenedEvaluationAudit_proven,
    notes := "Full arbitrary component/value carriers, reim and indexed_iterate results, mutable field heaps, user states, selected scalar operations, predicate results and user errors; no callee correctness law. Bool | Bool is concrete. Lowercase complex remains its actual selected target. Core numeric getfield and two-value unpacking are concrete dependencies covered by models2-g9-field-read-state-provenance, models2-g9-field-read-storage-law and models2-g9-destructure-two-effects; the helper's property covers exact field-result provenance and local errors. This property covers the caller's eager checks, branch gates, actual argument flow, first-error state and return origins. No generic numerical inverse promise is inferred from unconstrained callees." }
]

end JuliaLean.Proofs.base.complex


namespace JuliaLean.Proofs.base.complex
open JuliaLean.Registry

def entriesModels2Group9ExpBase : List Entry := [
  { id := "complex-exp2-recursive-effects", juliaFile := "base/complex.jl",
    juliaFns := ["exp2(z::Complex{T}) where T"],
    statement := "Base-two complex exponential preserves the recursive call tree, all selected effects and errors, native unpacking errors, the actual Int2 conversion argument, and the final constructor result.",
    source := "base/complex.jl:775-781; independent recursive call-tree, state, exception and literal invariant",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.Exponential2ComplexEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.Exponential2ComplexEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.Exponential2ComplexEffectsReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.Exponential2ComplexEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.Exponential2ComplexEffects_proven,
    notes := "Quantifies over arbitrary selected callees, mutable field heaps and auxiliary state, with no numerical or callee-correctness laws." },
  { id := "complex-exp10-recursive-effects", juliaFile := "base/complex.jl",
    juliaFns := ["exp10(z::Complex{T}) where T"],
    statement := "Base-ten complex exponential preserves the recursive call tree, all selected effects and errors, native unpacking errors, the actual Int10 conversion argument, and the final constructor result.",
    source := "base/complex.jl:783-789; independent recursive call-tree, state, exception and literal invariant",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.Exponential10ComplexEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.Exponential10ComplexEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.Exponential10ComplexEffectsReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.Exponential10ComplexEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.Exponential10ComplexEffects_proven,
    notes := "Quantifies over arbitrary selected callees, mutable field heaps and auxiliary state, with no numerical or callee-correctness laws." },
  { id := "complex-exp-base-recursive-cycle", juliaFile := "base/complex.jl",
    juliaFns := ["exp2(z::Complex{T}) where T", "exp10(z::Complex{T}) where T"],
    statement := "An actual cycle through floating conversion and a complex-valued real query diverges under either exponential fallback, without a finite fuel cutoff or fabricated result.",
    source := "base/complex.jl:775-789; explicit same-method cycle invariant",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ExponentialBaseCycleDiverges, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.exponentialBaseCycleDiverges_proven,
    notes := "The witness distinguishes scalar field representations from the runtime Complex result selecting the next frame." }
]

end JuliaLean.Proofs.base.complex


namespace JuliaLean.Proofs.base.complex

open JuliaLean.Registry

def entriesModels2Group9LogReopened : List Entry := [
  { id := "complex-log-complex-recursive-effects", juliaFile := "base/complex.jl", juliaFns := ["log(z::Complex)"],
    statement := "Complete generic complex log preserves initial float/real/type-conversion dataflow, native literals, arbitrary heap/state effects, exact first exceptions and final constructor origin through real recursive log selection; finite total nonrecursive dispatch cannot invent divergence.",
    source := "base/complex.jl:653-674 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; arbitrary-result lowering via getfieldFixed/destructureTwo",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.LogComplexRecursiveEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.LogComplexRecursiveEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.LogComplexRecursiveEffectsReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.LogComplexRecursiveEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.LogComplexRecursiveEffects_proven,
    notes := "Independent invariant. Universal runtime values retain untyped rho/k and type-changing results; exact dispatch metadata controls the model own recursion. Concrete field reads share actual mutable heap; no callee correctness laws." },
  { id := "complex-log-complex-recursive-cycle", juliaFile := "base/complex.jl", juliaFns := ["log(z::Complex)"],
    statement := "A custom type conversion at the literal-two ln2 call can return the original Complex and reselect this same logarithm indefinitely; the full method preserves that divergence before reim or angle.",
    source := "base/complex.jl:653-674 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; arbitrary-result lowering via getfieldFixed/destructureTwo",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.LogComplexRecursiveCycle, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.logComplexRecursiveCycle_proven,
    notes := "Independent invariant. Universal runtime values retain untyped rho/k and type-changing results; exact dispatch metadata controls the model own recursion. Concrete field reads share actual mutable heap; no callee correctness laws." },
  { id := "complex-log-near-unit-short-circuits", juliaFile := "base/complex.jl", juliaFns := ["log(z::Complex)"],
    statement := "Native false early guards and a native true first disjunct suppress all later selected near-unit guard calls even when those callees would fail or diverge.",
    source := "base/complex.jl:653-674 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; arbitrary-result lowering via getfieldFixed/destructureTwo",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.LogNearUnitShortCircuits, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.logNearUnitShortCircuits_proven,
    notes := "Independent invariant. Universal runtime values retain untyped rho/k and type-changing results; exact dispatch metadata controls the model own recursion. Concrete field reads share actual mutable heap; no callee correctness laws." }
]

end JuliaLean.Proofs.base.complex


namespace JuliaLean.Proofs.base.complex

open JuliaLean.Registry

def entriesModels2Group9ExpReopened : List Entry := [
  { id := "complex-exp-complete-effects-branches", juliaFile := "base/complex.jl",
    juliaFns := ["exp(z::Complex)"],
    statement := "Complex exp preserves the full nested call language gated by actual predicate values, custom non-Bool negation and condition errors, exact native literals, selected failures and shared-heap states, terminal constructor results, finite-call termination, and reachable own-recursion divergence.",
    source := "base/complex.jl:704-725; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.ExponentialCompleteReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.ExponentialCompleteReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ExponentialCompleteReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ExponentialComplete, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ExponentialComplete_proven },
  { id := "complex-expm1-complete-effects-branches", juliaFile := "base/complex.jl",
    juliaFns := ["expm1(z::Complex{T}) where T<:Real"],
    statement := "Complex expm1 preserves float(T) before reim in every recursive frame, actual branch gates and non-Bool negation, the native constants and literal_pow call, the single ternary product after its arguments evaluate, exact error/heap states and constructor results, finite-call termination and reachable own-recursion divergence.",
    source := "base/complex.jl:727-755; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.ExponentialMinusOneCompleteReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.ExponentialMinusOneCompleteReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ExponentialMinusOneCompleteReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ExponentialMinusOneComplete, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ExponentialMinusOneComplete_proven }
]

end JuliaLean.Proofs.base.complex


namespace JuliaLean.Proofs.base.complex

open JuliaLean.Registry

/-- Unproved full-domain effect/branch invariant for Complex log1p. -/
def entriesModels2Group9Log1pReopened : List Entry := [
  { id := "complex-log1p-generic-effects",
    juliaFile := "base/complex.jl",
    juliaFns := ["log1p(z::Complex{T}) where T"],
    statement := "Complex log1p checks the actual extracted components before float(T), uses the actual runtime type of u for conversion, preserves each short-circuit branch and argument order, evaluates log(u) before subtraction and selected z/(u-1), retains original T calls in nonfinite branches, propagates first errors with heap/state mutations, and returns the last actual selected result without introducing divergence when callees are total.",
    source := "base/complex.jl:757-773; base/tuple.jl:161-172; fixed Irrational pi: base/mathconstants.jl:13,59 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven,
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.Log1pReopenedEvaluationAuditReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.Log1pReopenedEvaluationAuditReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.Log1pReopenedEvaluationAuditReasonable_proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.Log1pReopenedEvaluationAudit,
    thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.Log1pReopenedEvaluationAudit_proven,
    notes := "Every selected result can change runtime type, encoded by a dependent tag/payload value. Core.typeof is tag projection; no callback substitutes for reflection. All selected reim/iterator/scalar/logarithm/conversion/constructor targets and shared heaps/user states are quantified without numerical correctness laws. Literal Int64 zero/one, Float64 Inf/NaN and Irrational pi retain their source identities. Concrete getfield/destructure dependencies have separate registered invariants. Success requires the complete permitted branch receipt word; exceptions retain the exact first failure and post-call heap/state. The property makes no accuracy claim for arbitrary logarithm dispatch." }
]

end JuliaLean.Proofs.base.complex


namespace JuliaLean.Proofs.base.complex

open JuliaLean.Registry

def entriesModels2Group9CPowReopened : List Entry := [




]

end JuliaLean.Proofs.base.complex


namespace JuliaLean.Proofs.base.complex

open JuliaLean.Registry

/-- Full-domain generic Complex sine and cosine observation properties. -/
def entriesModels2Group9TrigReopened : List Entry := [
  { id := "complex-sine-generic-effects",
    juliaFile := "base/complex.jl",
    juliaFns := ["sin(z::Complex{T}) where T"],
    statement := "Complex sin calls float(T) before reim but tests the actual unconverted components, preserves selected ! and all short-circuit branches, forwards the actual returned F to its source calls, reads arbitrary reim/sincos results from the shared current heap, evaluates hyperbolic calls and products in constructor-argument order, and preserves exact first errors, mutated state and terminal constructor results without new divergence for total callees.",
    source := "base/complex.jl:905-920; base/tuple.jl:161-172 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven,
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.SineReopenedEvaluationAuditReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.SineReopenedEvaluationAuditReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.SineReopenedEvaluationAuditReasonable_proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.SineReopenedEvaluationAudit,
    thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.SineReopenedEvaluationAudit_proven,
    notes := "Quantifies arbitrary component/type/runtime carriers, selected stateful/errorful float/reim/iteration/predicate/transcendental/arithmetic/constructor operations, malformed iterator results and mutable field heaps. Native Bool ! is closed; other ! dispatch precedes condition checking. Receipt fields independently link extracted components and iterator state to actual stored fields. Successful traces must complete their permitted source branch word. No trigonometric identity or accuracy law is assumed for arbitrary dispatch." },
  { id := "complex-cosine-generic-effects",
    juliaFile := "base/complex.jl",
    juliaFns := ["cos(z::Complex{T}) where T"],
    statement := "Complex cos retains original-component branch tests and the actual float(T) result, preserves first constructor-argument effects before nested ternaries, keeps repeated F(NaN) calls distinct, and evaluates negate(s), then sinh(zi), then their product in its finite branch. It preserves actual field origins, selected-call arguments, first errors, mutable heap/state and the terminal constructor result, with no new divergence when selected callees are total.",
    source := "base/complex.jl:923-940; base/tuple.jl:161-172 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven,
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.CosineReopenedEvaluationAuditReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.CosineReopenedEvaluationAuditReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.CosineReopenedEvaluationAuditReasonable_proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.CosineReopenedEvaluationAudit,
    thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.CosineReopenedEvaluationAudit_proven,
    notes := "Full arbitrary selected-call domain; no result-type stability, predicate correctness, numerical correctness or purity law. In particular the model does not replace (-s)*sinh(zi) by -(s*sinh(zi)). Fixed Float64 Inf/NaN and Int64 zero are source constants; actual F calls may change type, mutate or throw. Concrete getfield/destructure dependencies have separately registered invariants, and this audit independently checks successful field-result/state provenance." }
]

end JuliaLean.Proofs.base.complex


namespace JuliaLean.Proofs.base.complex
open JuliaLean.Registry

def entriesModels2Group9ArcSine : List Entry := [
  { id := "complex-asin-complete-effects-branches", juliaFile := "base/complex.jl",
    juliaFns := ["asin(z::Complex)"],
    statement := "Generic complex asin preserves its predicate-controlled early returns and real-coordinate branches, repeated original-input calls, native literal types and values, arbitrary heap/state effects, exact first errors and actual final constructor result; total selected targets cannot cause caller-introduced divergence.",
    source := "base/complex.jl:949-961; independent branch-history, argument, state and error invariant",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.ArcSineCompleteEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.ArcSineCompleteEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ArcSineCompleteEffectsReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ArcSineCompleteEffects,
    thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ArcSineCompleteEffects_proven,
    notes := "All selected callees and runtime value carriers are quantified without numerical or correctness laws. Both native field reads and all short-circuit tests remain explicit. The fixed pi argument is Irrational{:π}; native Int64 one/zero/two/four and Float64 infinity retain source identities." }
]

end JuliaLean.Proofs.base.complex


namespace JuliaLean.Proofs.base.complex

open JuliaLean.Registry

def entriesModels2Group9AcosReopened : List Entry := [
  { id := "complex-acos-full-effects-identity", juliaFile := "base/complex.jl",
    juliaFns := ["acos(z::Complex)"],
    statement := "Acos preserves all selected effects and branch decisions, exact native Float64 signed-zero identity gates, chained equality short circuits, all repeated 1±z and four square-root calls, native literal types, exact errors/heap states, final constructor results and finite-call termination across the full generic domain.",
    source := "base/complex.jl:963-984; src/julia-syntax.scm:28-77; independent effect/representation invariant; pinned Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.AcosCompleteAuditReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.AcosCompleteAuditReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.AcosCompleteAuditReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.AcosCompleteAudit, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.AcosCompleteAudit_proven },

]

end JuliaLean.Proofs.base.complex


namespace JuliaLean.Proofs.base.complex

open JuliaLean.Registry

/-- Unproved full-domain generic Complex tanh observation property. -/
def entriesModels2Group9TanhReopened : List Entry := [
  { id := "complex-tanh-generic-effects",
    juliaFile := "base/complex.jl",
    juliaFns := ["tanh(z::Complex{T}) where T"],
    statement := "Complex tanh preserves float(z), float(T), typemax, prevfloat and reim order; actual shared-heap destructuring; NaN and overflow short circuits; and all source argument effects. Its beta*rho*s and beta*s*s expressions are each one selected three-operand multiplication, with the numerator constructor before denominator arithmetic. The complete branch trace, actual field/result origins, first error and mutated state are preserved; total selected calls imply no new caller divergence.",
    source := "base/complex.jl:1002-1022; base/tuple.jl:161-172 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven,
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.TanhReopenedEvaluationAuditReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.TanhReopenedEvaluationAuditReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.TanhReopenedEvaluationAuditReasonable_proven,
    prop := ``JuliaLean.Proofs.base.complex.Models2Group9.TanhReopenedEvaluationAudit,
    thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.TanhReopenedEvaluationAudit_proven,
    notes := "Quantifies arbitrary runtime carriers, type-changing float/type queries, stateful/errorful selected operations, mutable heaps and malformed iterator values. Conditions use actual runtime Bool metadata and reject non-Bool results at their source boundary. Native Int64 literals are explicit; no arbitrary-call numerical or type-stability law is assumed. Independent receipt words require full branch completion on success and concrete storage membership for extracted values. No reassociation of variadic multiplication or hardwired Complex/scalar division is used." }
]

end JuliaLean.Proofs.base.complex


namespace JuliaLean.Proofs.base.complex
open JuliaLean.Registry

def entriesModels2Group9ArcCosh : List Entry := [
  { id := "complex-acosh-complete-effects-branches", juliaFile := "base/complex.jl",
    juliaFns := ["acosh(z::Complex)"],
    statement := "Generic complex acosh retains selected predicate gates, actual unpacked coordinates and heap provenance, exact Float64 negative-zero identity, source literal types and call order, the final ternary correction product, first errors/state and actual constructor result; total callees do not cause caller-introduced divergence.",
    source := "base/complex.jl:1029-1046; independent branch-history, primitive provenance, argument, state and error invariant",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.ArcCoshCompleteEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.ArcCoshCompleteEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ArcCoshCompleteEffectsReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ArcCoshCompleteEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ArcCoshCompleteEffects_proven,
    notes := "Proved at both full and reasonable tiers in arccosh_arctanh.lean (b456d9b6). All selected callees are unrestricted. Fixed Core identity is implemented from native type and bits. The source's questioned edge is preserved, including Float64 -pi rather than an exact negative irrational." },
  { id := "complex-acosh-negative-pi-bits", juliaFile := "base/complex.jl",
    juliaFns := ["acosh(z::Complex)"],
    statement := "The concrete -pi dependency used in the negative-zero acosh edge has the binary64 bit pattern c00921fb54442d18.",
    source := "base/complex.jl:1037; base/irrationals.jl:215,269-303; base/mathconstants.jl:13",
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ArcCoshNegativePiBits, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.arcCoshNegativePiBits_proven,
    notes := "Proved for the complete represented domain." }
]

end JuliaLean.Proofs.base.complex


namespace JuliaLean.Proofs.base.complex

open JuliaLean.Registry

def entriesModels2Group9AtanhReopened : List Entry := [
  { id := "complex-atanh-complete-effects", juliaFile := "base/complex.jl", juliaFns := ["atanh(z::Complex{T}) where T"],
    statement := "Complete generic atanh preserves all branch call words, actual type-changing results, original ay, both shared-heap destructures, native literals, exact selected first errors and terminal result origin; total selected callees cannot cause new divergence.",
    source := "base/complex.jl:1048-1089 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.ArcTanhCompleteEffectsReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.ArcTanhCompleteEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ArcTanhCompleteEffectsReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ArcTanhCompleteEffects, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ArcTanhCompleteEffects_proven,
    notes := "Proved at both full and reasonable tiers in arctanh_complete.lean (ccab9b02). Calls are arbitrary effectful selected methods on unfixed types; concrete Bool metadata and actual current-heap field reads close primitive boundaries. literal_pow uses exact ^ and Val{2}; native Int coefficients, Float64 Inf and actual Irrational pi are explicit. No inherited FloatOps laws or fixed complex division." },
  { id := "complex-atanh-overflow-short-circuit", juliaFile := "base/complex.jl", juliaFns := ["atanh(z::Complex{T}) where T"],
    statement := "A native true first overflow comparison suppresses the second comparison and normal branch, preserves the original reim only, and returns the actual exceptional constructor result.",
    source := "base/complex.jl:1048-1089 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    rprop := some ``JuliaLean.Proofs.base.complex.Models2Group9.ArcTanhOverflowShortCircuitReasonable, rweaken := some ``JuliaLean.Proofs.base.complex.Models2Group9.ArcTanhOverflowShortCircuitReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ArcTanhOverflowShortCircuitReasonable_proven,
    status := .proven, prop := ``JuliaLean.Proofs.base.complex.Models2Group9.ArcTanhOverflowShortCircuit, thm := some ``JuliaLean.Proofs.base.complex.Models2Group9.ArcTanhOverflowShortCircuit_proven,
    notes := "Full-domain invariant. Calls are arbitrary effectful selected methods on unfixed types; concrete Bool metadata and actual current-heap field reads close primitive boundaries. literal_pow uses exact ^ and Val{2}; native Int coefficients, Float64 Inf and actual Irrational pi are explicit. No inherited FloatOps laws or fixed complex division." }
]

end JuliaLean.Proofs.base.complex


namespace JuliaLean.Proofs.base.complex
open JuliaLean.Registry

def entriesModels2Group9 : List Entry :=
  entriesModels2Group9Early
  ++ entriesModels2Group9EarlyGetters
  ++ entriesModels2Group9RecursiveEarly
  ++ entriesModels2Group9Middle
  ++ entriesModels2Group9Mixed
  ++ entriesModels2Group9Late
  ++ entriesModels2Group9ShowUnquoted
  ++ entriesModels2Group9PromotedPower
  ++ entriesModels2Group9Ssqs
  ++ entriesModels2Group9Destructure
  ++ entriesModels2Group9Reopened
  ++ entriesModels2Group9InverseReopened
  ++ entriesModels2Group9ExpBase
  ++ entriesModels2Group9LogReopened
  ++ entriesModels2Group9ExpReopened
  ++ entriesModels2Group9Log1pReopened
  ++ entriesModels2Group9CPowReopened
  ++ entriesModels2Group9TrigReopened
  ++ entriesModels2Group9ArcSine
  ++ entriesModels2Group9AcosReopened
  ++ entriesModels2Group9TanhReopened
  ++ entriesModels2Group9ArcCosh
  ++ entriesModels2Group9AtanhReopened

end JuliaLean.Proofs.base.complex
