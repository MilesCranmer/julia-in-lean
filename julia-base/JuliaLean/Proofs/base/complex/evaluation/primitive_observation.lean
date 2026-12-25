import JuliaLean.Proofs.base.complex.foundations
import JuliaLean.Reasonable

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.Float JuliaLean.base.complex
open JuliaLean.base.complex.Models2Group9

/-!
Independent observations for finite source-method bodies.  These definitions
do not assert equations between a method and a second transcription of its
body.  They observe call histories, termination, mutation and exceptions of
arbitrary selected callees, and give separate arithmetic specifications for
closed Base instances.  `none` is divergence, never a successful default.
-/

/-- Observation computations retain state after failure and allow divergence.
The structure wrapper keeps this observer's instances distinct from other
world-passing computation aliases in the repository. -/
structure MiddleM (E State A : Type) where
  run : State → Option (Except (E × State) (A × State))

scoped instance {E State : Type} : Monad (MiddleM E State) where
  pure value := ⟨fun state => some (.ok (value, state))⟩
  bind action next := ⟨fun state =>
    match action.run state with
    | none => none
    | some (.error error) => some (.error error)
    | some (.ok (value, state)) => (next value).run state⟩

scoped instance {E State : Type} : MonadExceptOf E (MiddleM E State) where
  throw error := ⟨fun state => some (.error (error, state))⟩
  tryCatch action handler := ⟨fun state =>
    match action.run state with
    | none => none
    | some (.error (error, state)) => (handler error).run state
    | some (.ok result) => some (.ok result)⟩

/-- An external call receipt records the label, the precise failure if any,
and the actual post-call state.  It does not assume anything about the callee. -/
structure MiddleCall (E State : Type) where
  label : String
  failure : Option E
  after : State
  detail : String

abbrev MiddleWorld (E State : Type) := State × List (MiddleCall E State)

/-- Instrument one selected call without changing its result, mutation or
exception.  A divergent call still diverges. -/
def MiddleObserveInfo {E State A : Type} (label : String) (classify : A → String)
    (action : MiddleM E State A) :
    MiddleM E (MiddleWorld E State) A := ⟨fun (state, history) =>
  match action.run state with
  | none => none
  | some (.error (error, next)) =>
      some (.error (error, (next, history ++ [⟨label, some error, next, ""⟩])))
  | some (.ok (value, next)) =>
      some (.ok (value, (next, history ++ [⟨label, none, next, classify value⟩])))⟩

def MiddleObserve {E State A : Type} (label : String) (action : MiddleM E State A) :
    MiddleM E (MiddleWorld E State) A := MiddleObserveInfo label (fun _ => "") action

def MiddleLabels {E State : Type} (history : List (MiddleCall E State)) : List String :=
  history.map (fun call => call.label)

def MiddleLastState {E State : Type} (initial final : State)
    (history : List (MiddleCall E State)) : Prop :=
  match history.getLast? with
  | none => final = initial
  | some call => final = call.after

def MiddlePrefix (allowed : List String → Prop) (labels : List String) : Prop :=
  ∃ suffix : List String, allowed (labels ++ suffix)

/-- Every normal return has a complete permitted call history and only
successful receipts.  A callee error is terminal and is returned unchanged,
including its post-call state.  Explicit native errors have separately listed
throw sites; they also preserve the state after the preceding call. -/
def MiddleAudit {E State A : Type}
    (allowed : List String → Prop)
    (localError : E → List String → Prop)
    (initial : State)
    (observation : Option (Except (E × MiddleWorld E State) (A × MiddleWorld E State))) : Prop :=
  match observation with
  | none => True
  | some (.ok (_, (final, history))) =>
      allowed (MiddleLabels history) ∧
      (∀ call ∈ history, call.failure = none) ∧
      MiddleLastState initial final history
  | some (.error (error, (final, history))) =>
      MiddlePrefix allowed (MiddleLabels history) ∧
      ((∃ (earlier : List (MiddleCall E State)) (last : MiddleCall E State),
          history = earlier ++ [last] ∧
          (∀ call ∈ earlier, call.failure = none) ∧
          last.failure = some error ∧ final = last.after) ∨
       ((∀ call ∈ history, call.failure = none) ∧
          localError error (MiddleLabels history) ∧
          MiddleLastState initial final history))

def MiddleNoLocalError {E : Type} (_ : E) (_ : List String) : Prop := False

def MiddleOnePath (path : List String) (labels : List String) : Prop := labels = path

def MiddlePredicateInfo {Other : Type} : PredicateValue Other → String
  | .boolean true => "true"
  | .boolean false => "false"
  | .other _ => "other"

def MiddleCheckedInfo {Other : Type} : Checked Bool Other → String
  | .accepted true => "true"
  | .accepted false => "false"
  | .rejected _ => "rejected"

def MiddleDetails {E State : Type} (label : String) (history : List (MiddleCall E State)) : List String :=
  (history.filter (fun call => call.label == label)).map (fun call => call.detail)

/-- A predicate of the returned outcome and externally observed history.
This erases neither successful results nor the identity of errors. -/
def MiddleOutcomeCheck {E State A : Type}
    (check : Except E A → List (MiddleCall E State) → Prop)
    (observation : Option (Except (E × MiddleWorld E State) (A × MiddleWorld E State))) : Prop :=
  match observation with
  | none => True
  | some (.ok (value, (_, history))) => check (.ok value) history
  | some (.error (error, (_, history))) => check (.error error) history

/-- Selected coordinate queries are arbitrary effects, including more-specific
methods returning runtime tags different from the stored component type. -/
def MiddleObserveParts {E State A : Type}
    (parts : ComponentOps (MiddleM E State) A)
    (realLabel : String := "real") (imagLabel : String := "imag") :
    ComponentOps (MiddleM E (MiddleWorld E State)) A where
  real := fun z => MiddleObserve realLabel (parts.real z)
  imag := fun z => MiddleObserve imagLabel (parts.imag z)

def MiddleIsRealPath {m : Type → Type} {A Result : Type}
    (target : IsRealDispatch m A Result) : List String :=
  match target with
  | .inherited _ => ["imag", "isreal"]
  | .selectedCustom _ => ["isreal"]

def MiddleObserveCheckedIsReal {E State A NotBool : Type}
    (target : IsRealDispatch (MiddleM E State) A (Checked Bool NotBool)) :
    IsRealDispatch (MiddleM E (MiddleWorld E State)) A (Checked Bool NotBool) :=
  match target with
  | .inherited scalar => .inherited (fun value => MiddleObserveInfo "isreal" MiddleCheckedInfo (scalar value))
  | .selectedCustom call => .selectedCustom (fun value => MiddleObserveInfo "isreal" MiddleCheckedInfo (call value))

/-- Recorded condition results determine whether the second selected call
is present.  This checks the observable short-circuit gate independently of
the call-history budget and catches a caller that always skips the second call. -/
def MiddleConditionGate {E State Other : Type}
    (conditionPath : List String) (secondLabel : String)
    (observation : Option (Except ((Error E) × MiddleWorld (Error E) State)
      (PredicateValue Other × MiddleWorld (Error E) State))) : Prop :=
  MiddleOutcomeCheck (fun outcome history =>
    if MiddleDetails "isreal" history = ["false"] then
      outcome = .ok (.boolean false) ∧ MiddleLabels history = conditionPath
    else if MiddleDetails "isreal" history = ["true"] then
      (∃ rest : List String, MiddleLabels history = conditionPath ++ ["real"] ++ rest) ∧
      MiddlePrefix (MiddleOnePath (conditionPath ++ ["real", secondLabel])) (MiddleLabels history)
    else if MiddleDetails "isreal" history = ["rejected"] then
      outcome = .error (.typeError "&& condition") ∧ MiddleLabels history = conditionPath
    else True) observation

def MiddleEqualityGate {E State Other : Type}
    (observation : Option (Except (E × MiddleWorld E State)
      (PredicateValue Other × MiddleWorld E State))) : Prop :=
  MiddleOutcomeCheck (fun outcome history =>
    match MiddleDetails "equal" history with
    | [r, i] =>
        if (r = "true" ∨ r = "false") ∧ (i = "true" ∨ i = "false") then
          MiddleLabels history = ["realA", "realB", "equal", "imagA", "imagB", "equal"] ∧
          ∃ answer : Bool, outcome = .ok (.boolean answer) ∧
            (answer = true ↔ r = "true" ∧ i = "true")
        else if r ≠ "" ∧ i ≠ "" ∧ (r = "other" ∨ i = "other") then
          MiddleLabels history = ["realA", "realB", "equal", "imagA", "imagB", "equal", "and"]
        else True
    | _ => True) observation

def MiddleIsequalGate {E State : Type}
    (observation : Option (Except ((Error E) × MiddleWorld (Error E) State)
      (Bool × MiddleWorld (Error E) State))) : Prop :=
  MiddleOutcomeCheck (fun outcome history =>
    (MiddleDetails "first" history = ["rejected"] →
      outcome = .error (.typeError "isequal(real)::Bool") ∧ MiddleLabels history = ["real", "first"]) ∧
    ((MiddleDetails "first" history = ["true"] ∨ MiddleDetails "first" history = ["false"]) →
      ∃ rest : List String, MiddleLabels history = ["real", "first", "zero"] ++ rest) ∧
    (MiddleDetails "second" history = ["rejected"] →
      outcome = .error (.typeError "isequal(imag)::Bool")) ∧
    (∀ (r i : String),
      MiddleDetails "first" history = [r] → MiddleDetails "second" history = [i] →
      (r = "true" ∨ r = "false") → (i = "true" ∨ i = "false") →
      ∃ answer : Bool, outcome = .ok answer ∧ (answer = true ↔ r = "true" ∧ i = "true"))) observation

/-- Both public constructor wrappers make one selected call, preserve all
callee effects and return any callee exception with its exact final state.
Invariant: base/complex.jl:169-170. -/
def MiddlePublicConstructorsAudit : Prop :=
  (∀ (E State A Result : Type)
      (ops : PublicOneOps (MiddleM E State) A Result) (x : A) (state : State),
    MiddleAudit (MiddleOnePath ["construct"]) MiddleNoLocalError state
      ((publicComplexOne
        ({ construct := fun value => MiddleObserve "construct" (ops.construct value) } :
          PublicOneOps (MiddleM E (MiddleWorld E State)) A Result) x).run (state, []))) ∧
  (∀ (E State A B Result : Type)
      (ops : PublicTwoOps (MiddleM E State) A B Result) (x : A) (y : B) (state : State),
    MiddleAudit (MiddleOnePath ["construct"]) MiddleNoLocalError state
      ((publicComplexTwo
        ({ construct := fun a b => MiddleObserve "construct" (ops.construct a b) } :
          PublicTwoOps (MiddleM E (MiddleWorld E State)) A B Result) x y).run (state, [])))

/-- Mathematical representability and stored coordinates, with every input
included.  An InexactError is allowed only when a requested value is outside
the target machine integer's range. -/
def MiddleConstructorObservation (t : IntTy) (real imag : Int)
    (result : Jl (Complex (JInt t))) : Prop :=
  match result with
  | .ok value => value.re.val = real ∧ value.im.val = imag
  | .error (.inexactError _) =>
      ¬ (t.min ≤ real ∧ real ≤ t.max ∧ t.min ≤ imag ∧ imag ≤ t.max)
  | .error _ => False

/-- Concrete Base constructor calls preserve integer coordinates, or reject
an unrepresentable promoted coordinate.  No promotion correctness premise is
supplied.  Documentation: base/complex.jl:157-170;
doc/src/manual/conversion-and-promotion.md:201-243. -/
def MiddlePublicConstructorsNative : Prop :=
  (∀ (t : IntTy) (x : JInt t),
    MiddleConstructorObservation t x.val 0
      (publicComplexOne
        ({ construct := JuliaLean.base.complex.Models1Group19.complexIntReal } :
          PublicOneOps Jl (JInt t) (Complex (JInt t))) x)) ∧
  (∀ (t s : IntTy) (x : JInt t) (y : JInt s),
    MiddleConstructorObservation (IntTy.promote t s) x.val y.val
      (publicComplexTwo
        ({ construct := JuliaLean.base.complex.Models1Group19.complexIntPair } :
          PublicTwoOps Jl (JInt t) (JInt s) (Complex (JInt (IntTy.promote t s)))) x y))

/-- Full-domain effect and native numerical observations of public complex
construction. -/
def MiddlePublicConstructors : Prop :=
  MiddlePublicConstructorsAudit ∧ MiddlePublicConstructorsNative

/-- Generic Complex{Bool} display retains exactly one IO print, including
arbitrary IO-subtype errors and mutations.  Invariant: base/complex.jl:219-220. -/
def MiddleBoolShowAudit : Prop :=
  ∀ (E State IO Result : Type) (ops : BoolShowOps (MiddleM E State) IO Result)
      (io : IO) (z : Complex Bool) (state : State),
    MiddleAudit (MiddleOnePath ["print"]) MiddleNoLocalError state
      ((showBoolComplex
        ({ print := fun handle text => MiddleObserve "print" (ops.print handle text) } :
          BoolShowOps (MiddleM E (MiddleWorld E State)) IO Result) io z).run (state, []))

/-- All four Bool values have their public readable forms.  This observes
the emitted string, not a call to the renderer as an expected result.
Source and documented display invariant: base/complex.jl:219-220. -/
def MiddleBoolShowText : Prop :=
  ∀ (r i : Bool),
    showBoolComplex ({ print := fun (_ : Unit) (text : String) => text } :
      BoolShowOps Id Unit String) () ⟨r, i⟩ =
      (match r, i with
       | false, false => "Complex(false,false)"
       | false, true => "im"
       | true, false => "Complex(true,false)"
       | true, true => "Complex(true,true)")

def MiddleBoolShow : Prop := MiddleBoolShowAudit ∧ MiddleBoolShowText

/-- Two successful reads precede construction.  A failing read preserves its
stream mutation and prevents later calls; the constructor is not repeated.
Invariant: base/complex.jl:232-236. -/
def MiddleReadAudit : Prop :=
  ∀ (E State IO Value Result : Type)
      (ops : ReadComplexOps (MiddleM E State) IO Value Result) (io : IO) (state : State),
    MiddleAudit (MiddleOnePath ["read", "read", "construct"]) MiddleNoLocalError state
      ((readComplex
        ({ read := fun handle => MiddleObserve "read" (ops.read handle)
           construct := fun r i => MiddleObserve "construct" (ops.construct r i) } :
          ReadComplexOps (MiddleM E (MiddleWorld E State)) IO Value Result) io).run (state, []))

/-- Both selected component queries precede the one selected writer call.
Every arbitrary getter or writer exception retains its precise final state.
Invariant: base/complex.jl:237-239. -/
def MiddleWriteAudit : Prop :=
  ∀ (E State IO Value Result : Type)
      (ops : WriteComplexOps (MiddleM E State) IO Value Result)
      (parts : ComponentOps (MiddleM E State) Value)
      (io : IO) (z : Complex Value) (state : State),
    MiddleAudit (MiddleOnePath ["real", "imag", "write"]) MiddleNoLocalError state
      ((writeComplex
        ({ write := fun handle r i => MiddleObserve "write" (ops.write handle r i) } :
          WriteComplexOps (MiddleM E (MiddleWorld E State)) IO Value Result)
        io z (MiddleObserveParts parts)).run (state, []))

def MiddleObserveUnary {E State A B Result : Type}
    (ops : UnaryConstructOps (MiddleM E State) A B Result) :
    UnaryConstructOps (MiddleM E (MiddleWorld E State)) A B Result where
  scalar := fun value => MiddleObserve "scalar" (ops.scalar value)
  construct := fun r i => MiddleObserve "construct" (ops.construct r i)

/-- Byte swapping, unary plus, unary minus and wrapping negation always
evaluate both scalar calls before constructing the result.  Every selected
callee is arbitrary; failures retain their state and suppress later calls.
Invariant: base/complex.jl:242,290-291,297. -/
def MiddleUnaryAudit : Prop :=
  ∀ (E State A B Result : Type) (ops : UnaryConstructOps (MiddleM E State) A B Result)
      (parts : ComponentOps (MiddleM E State) A) (z : Complex A) (state : State),
    let observed := MiddleObserveUnary ops
    let components := MiddleObserveParts parts
    let check := MiddleAudit (MiddleOnePath ["real", "scalar", "imag", "scalar", "construct"])
      MiddleNoLocalError state
    check ((byteSwapComplex observed z components).run (state, [])) ∧
    check ((positiveComplex observed z components).run (state, [])) ∧
    check ((negativeComplex observed z components).run (state, [])) ∧
    check ((negativeWrapComplex observed z components).run (state, []))

/-- Both component comparisons are eager; a dispatched non-Bool & may add
one final call.  This includes false first comparisons and later exceptions.
Invariant: base/complex.jl:246. -/
def MiddleEqualityAudit : Prop :=
  ∀ (E State A B Other : Type) (ops : EqualityOps (MiddleM E State) A B Other)
      (partsA : ComponentOps (MiddleM E State) A)
      (partsB : ComponentOps (MiddleM E State) B)
      (z : Complex A) (w : Complex B) (state : State),
    let observation := (equalComplex
      ({ equal := fun a b => MiddleObserveInfo "equal" MiddlePredicateInfo (ops.equal a b)
         andOther := fun a b => MiddleObserve "and" (ops.andOther a b) } :
        EqualityOps (MiddleM E (MiddleWorld E State)) A B Other) z w
      (MiddleObserveParts partsA "realA" "imagA")
      (MiddleObserveParts partsB "realB" "imagB")).run (state, [])
    MiddleAudit (fun labels =>
      labels = ["realA", "realB", "equal", "imagA", "imagB", "equal"] ∨
      labels = ["realA", "realB", "equal", "imagA", "imagB", "equal", "and"])
      MiddleNoLocalError state observation ∧ MiddleEqualityGate observation

/-- Short-circuit real/complex equality has one condition query and at most
one equality call.  A native condition TypeError occurs only after the query;
callee errors retain the exact exception and final state.
Invariant: base/complex.jl:248. -/
def MiddleRealEqualityAudit : Prop :=
  ∀ (E State R A NotBool Other : Type)
      (ops : RealEqualityOps (MiddleM (Error E) State) R A NotBool Other)
      (parts : ComponentOps (MiddleM (Error E) State) A)
      (x : R) (z : Complex A) (state : State),
    let observation := (equalRealComplex (E := E)
      ({ isreal := MiddleObserveCheckedIsReal ops.isreal
         equal := fun a b => MiddleObserve "equal" (ops.equal a b) } :
        RealEqualityOps (MiddleM (Error E) (MiddleWorld (Error E) State)) R A NotBool Other)
      x z (MiddleObserveParts parts)).run (state, [])
    let conditionPath := MiddleIsRealPath ops.isreal
    MiddleAudit (fun labels => labels = conditionPath ∨ labels = conditionPath ++ ["real", "equal"])
      (fun error labels => error = .typeError "&& condition" ∧ labels = conditionPath) state observation ∧
    MiddleConditionGate conditionPath "equal" observation

/-- The explicitly asserted comparisons keep the two TypeError throw sites
distinct.  A false first comparison still requires zero and the second call.
Invariant: base/complex.jl:252. -/
def MiddleRealIsequalAudit : Prop :=
  ∀ (E State R A Zero NotBool1 NotBool2 : Type)
      (ops : RealIsequalOps (MiddleM (Error E) State) R A Zero NotBool1 NotBool2)
      (parts : ComponentOps (MiddleM (Error E) State) A)
      (z : R) (w : Complex A) (state : State),
    let observation := (isequalRealComplex (E := E)
      ({ first := fun a b => MiddleObserveInfo "first" MiddleCheckedInfo (ops.first a b)
         zero := fun a => MiddleObserve "zero" (ops.zero a)
         second := fun a b => MiddleObserveInfo "second" MiddleCheckedInfo (ops.second a b) } :
        RealIsequalOps (MiddleM (Error E) (MiddleWorld (Error E) State))
          R A Zero NotBool1 NotBool2) z w (MiddleObserveParts parts)).run (state, [])
    MiddleAudit (MiddleOnePath ["real", "first", "zero", "imag", "second"])
      (fun error labels =>
        (error = .typeError "isequal(real)::Bool" ∧ labels = ["real", "first"]) ∨
        (error = .typeError "isequal(imag)::Bool" ∧ labels = ["real", "first", "zero", "imag", "second"])) state observation ∧
    MiddleIsequalGate observation

/-- AbstractRange membership keeps the native short circuit while retaining
arbitrary range membership errors, state, and non-Bool successful results.
Invariant: base/complex.jl:254. -/
def MiddleMembershipAudit : Prop :=
  ∀ (E State A Range NotBool Other : Type)
      (ops : MembershipOps (MiddleM (Error E) State) A Range NotBool Other)
      (parts : ComponentOps (MiddleM (Error E) State) A)
      (z : Complex A) (range : Range) (state : State),
    let observation := (memberComplex (E := E)
      ({ isreal := MiddleObserveCheckedIsReal ops.isreal
         contains := fun a r => MiddleObserve "contains" (ops.contains a r) } :
        MembershipOps (MiddleM (Error E) (MiddleWorld (Error E) State)) A Range NotBool Other)
      z range (MiddleObserveParts parts)).run (state, [])
    let conditionPath := MiddleIsRealPath ops.isreal
    MiddleAudit (fun labels => labels = conditionPath ∨ labels = conditionPath ++ ["real", "contains"])
      (fun error labels => error = .typeError "&& condition" ∧ labels = conditionPath) state observation ∧
    MiddleConditionGate conditionPath "contains" observation

/-- Squared norm queries each component twice, without caching a selected
getter, and interleaves multiplication before the imaginary queries.  Every
selected getter and scalar method may mutate, fail, or diverge.
Invariant: base/complex.jl:282. -/
def MiddleAbs2Audit : Prop :=
  ∀ (E State A Product Result : Type)
      (ops : SquaredNormOps (MiddleM E State) A Product Result)
      (parts : ComponentOps (MiddleM E State) A)
      (z : Complex A) (state : State),
    MiddleAudit (MiddleOnePath ["real", "real", "multiply", "imag", "imag", "multiply", "add"])
      MiddleNoLocalError state
      ((squaredNormComplex
        ({ multiply := fun a b => MiddleObserve "multiply" (ops.multiply a b)
           add := fun a b => MiddleObserve "add" (ops.add a b) } :
          SquaredNormOps (MiddleM E (MiddleWorld E State)) A Product Result)
        z (MiddleObserveParts parts)).run (state, []))

def MiddleObserveIntegerInverse {E State A Other Result : Type}
    (ops : IntegerInverseOps E State A Other Result) :
    IntegerInverseOps E (MiddleWorld E State) A Other Result where
  toFloat := fun z => (MiddleObserve "float" (⟨ops.toFloat z⟩ : MiddleM E State
    (IntegerFloatResult A Other))).run
  inverseOther := fun value => (MiddleObserve "inverse" (⟨ops.inverseOther value⟩ :
    MiddleM E State Result)).run

/-- Every finite successful recursive inverse contains at least one float
call and one final distinct inverse call.  Errors at any depth retain their
exact payload and state, with no subsequent call.  Divergence remains explicit.
Invariant: base/complex.jl:288. -/
def MiddleIntegerInverseAudit : Prop :=
  ∀ (E State A Other Result : Type) (ops : IntegerInverseOps E State A Other Result)
      (z : Complex A) (state : State),
    MiddleAudit
      (fun labels => ∃ count : Nat, 0 < count ∧ labels = List.replicate count "float" ++ ["inverse"])
      MiddleNoLocalError state
      (inverseIntegerComplex (MiddleObserveIntegerInverse ops) z (state, []))

def MiddleObserveBinary {E State A B Scalar Result : Type}
    (ops : BinaryConstructOps (MiddleM E State) A B Scalar Result) :
    BinaryConstructOps (MiddleM E (MiddleWorld E State)) A B Scalar Result where
  scalar := fun a b => MiddleObserve "scalar" (ops.scalar a b)
  construct := fun r i => MiddleObserve "construct" (ops.construct r i)

/-- Each binary addition/subtraction variant executes two ordered scalar
calls before exactly one construction; no selected operation is assumed pure.
Invariant: base/complex.jl:292-293,298-299. -/
def MiddleBinaryAudit : Prop :=
  ∀ (E State A B Scalar Result : Type)
      (ops : BinaryConstructOps (MiddleM E State) A B Scalar Result)
      (partsA : ComponentOps (MiddleM E State) A)
      (partsB : ComponentOps (MiddleM E State) B)
      (z : Complex A) (w : Complex B) (state : State),
    let observed := MiddleObserveBinary ops
    let componentsA := MiddleObserveParts partsA "realA" "imagA"
    let componentsB := MiddleObserveParts partsB "realB" "imagB"
    let check := MiddleAudit
      (MiddleOnePath ["realA", "realB", "scalar", "imagA", "imagB", "scalar", "construct"])
      MiddleNoLocalError state
    check ((addComplex observed z w componentsA componentsB).run (state, [])) ∧
    check ((subtractComplex observed z w componentsA componentsB).run (state, [])) ∧
    check ((addWrapComplex observed z w componentsA componentsB).run (state, [])) ∧
    check ((subtractWrapComplex observed z w componentsA componentsB).run (state, []))

def MiddleObserveMultiply {E State A B Product R I Result : Type}
    (ops : MultiplyConstructOps (MiddleM E State) A B Product R I Result) :
    MultiplyConstructOps (MiddleM E (MiddleWorld E State)) A B Product R I Result where
  multiply := fun a b => MiddleObserve "multiply" (ops.multiply a b)
  subtract := fun a b => MiddleObserve "subtract" (ops.subtract a b)
  add := fun a b => MiddleObserve "add" (ops.add a b)
  construct := fun r i => MiddleObserve "construct" (ops.construct r i)

/-- Multiplication performs subtraction after the first two products and
before either cross product.  Both ordinary and wrapping methods retain every
selected error and mutation and perform one final construction.
Invariant: base/complex.jl:294-295,300-301. -/
def MiddleMultiplyAudit : Prop :=
  ∀ (E State A B Product R I Result : Type)
      (ops : MultiplyConstructOps (MiddleM E State) A B Product R I Result)
      (partsA : ComponentOps (MiddleM E State) A)
      (partsB : ComponentOps (MiddleM E State) B)
      (z : Complex A) (w : Complex B) (state : State),
    let observed := MiddleObserveMultiply ops
    let componentsA := MiddleObserveParts partsA "realA" "imagA"
    let componentsB := MiddleObserveParts partsB "realB" "imagB"
    let check := MiddleAudit
      (MiddleOnePath ["realA", "realB", "multiply", "imagA", "imagB", "multiply", "subtract",
        "realA", "imagB", "multiply", "imagA", "realB", "multiply", "add", "construct"])
      MiddleNoLocalError state
    check ((multiplyComplex observed z w componentsA componentsB).run (state, [])) ∧
    check ((multiplyWrapComplex observed z w componentsA componentsB).run (state, []))

/-- Narrow internal invariant: negation is evaluated once, before muladd;
its failure prevents muladd, and every selected failure retains its state.
No public mathematical contract is invented for arbitrary scalar methods.
Invariant: base/complex.jl:304. -/
def MiddleMulsubAudit : Prop :=
  ∀ (E State A Negative Result : Type)
      (ops : MulsubOps (MiddleM E State) A Negative Result) (a b c : A) (state : State),
    MiddleAudit (MiddleOnePath ["negate", "muladd"]) MiddleNoLocalError state
      ((mulsubSameType
        ({ negate := fun value => MiddleObserve "negate" (ops.negate value)
           muladd := fun x y z => MiddleObserve "muladd" (ops.muladd x y z) } :
          MulsubOps (MiddleM E (MiddleWorld E State)) A Negative Result) a b c).run (state, []))

/-- ifelse is an ordinary dispatched call: signbit, negation and ifelse all
occur in this order on every normal return.  In particular a false sign cannot
skip negation, and any of the three callees may change state or throw.
Invariant: base/complex.jl:197; base/essentials.jl:881-894. -/
def MiddleFlipSignAudit : Prop :=
  ∀ (E State A Sign OtherSign Negative Result : Type)
      (ops : FlipSignOps (MiddleM E State) A Sign OtherSign Negative Result)
      (x : Complex A) (y : Sign) (state : State),
    MiddleAudit (MiddleOnePath ["signbit", "negate", "ifelse"]) MiddleNoLocalError state
      ((flipSignComplex
        ({ signbit := fun value => MiddleObserve "signbit" (ops.signbit value)
           negate := fun value => MiddleObserve "negate" (ops.negate value)
           ifelse := fun condition yes no => MiddleObserve "ifelse" (ops.ifelse condition yes no) } :
          FlipSignOps (MiddleM E (MiddleWorld E State)) A Sign OtherSign Negative Result)
        x y).run (state, []))

/-- Native machine-integer constructor specialization of the installed model.
Same-type promotion is the actual Base identity dispatch; its returned values
are not constrained by a premise supplied to a theorem.
Source: base/complex.jl:13-18; base/promotion.jl:441. -/
def MiddleIntegerConstruct {t : IntTy} (r i : JInt t) : Jl (Complex (JInt t)) :=
  Complex_Real_Real (fun a b => .ok (a, b)) r i

def MiddleIntegerUnary (t : IntTy) (scalar : JInt t → JInt t) :
    UnaryConstructOps Jl (JInt t) (JInt t) (Complex (JInt t)) where
  scalar := fun value => .ok (scalar value)
  construct := MiddleIntegerConstruct

def MiddleIntegerBinary (t : IntTy) (scalar : JInt t → JInt t → JInt t) :
    BinaryConstructOps Jl (JInt t) (JInt t) (JInt t) (Complex (JInt t)) where
  scalar := fun a b => .ok (scalar a b)
  construct := MiddleIntegerConstruct

def MiddleIntegerMultiply (t : IntTy) :
    MultiplyConstructOps Jl (JInt t) (JInt t) (JInt t) (JInt t) (JInt t) (Complex (JInt t)) where
  multiply := fun a b => .ok (mul_JInt a b)
  subtract := fun a b => .ok (sub_JInt a b)
  add := fun a b => .ok (add_JInt a b)
  construct := MiddleIntegerConstruct

/-- Congruence with mathematical Gaussian-integer coordinates, independently
of the model's intermediate wrapping operations.  Native calls must terminate
normally; divergence or any exception fails this observation. -/
def MiddleModularPair (t : IntTy) (real imag : Int) (result : Jl (Complex (JInt t))) : Prop :=
  match result with
  | .ok value =>
      value.re.val % (2 ^ t.bits : Int) = real % (2 ^ t.bits : Int) ∧
      value.im.val % (2 ^ t.bits : Int) = imag % (2 ^ t.bits : Int)
  | .error _ => False

def MiddleModularScalar (t : IntTy) (value : Int) (result : Jl (JInt t)) : Prop :=
  match result with
  | .ok actual => actual.val % (2 ^ t.bits : Int) = value % (2 ^ t.bits : Int)
  | .error _ => False

/-- Native unary, binary, wrapping, multiplication and squared-norm results
agree with mathematical Gaussian integers modulo the machine width, over all
ten integer types and all their values.  The internal _mulsub instance has the
narrow corresponding congruence.  No no-overflow assumptions are imposed.
Documentation: doc/src/manual/complex-and-rational-numbers.md:20-86,88-115;
doc/src/manual/integers-and-floating-point-numbers.md:231-249;
source: base/complex.jl:282,290-301,304. -/
def MiddleNativeIntegerArithmetic : Prop :=
  (∀ (t : IntTy) (z : Complex (JInt t)),
    MiddleModularPair t z.re.val z.im.val
      (positiveComplex (MiddleIntegerUnary t pos_JInt) z) ∧
    MiddleModularPair t (-z.re.val) (-z.im.val)
      (negativeComplex (MiddleIntegerUnary t neg_JInt) z) ∧
    MiddleModularPair t (-z.re.val) (-z.im.val)
      (negativeWrapComplex (MiddleIntegerUnary t neg_JInt) z)) ∧
  (∀ (t : IntTy) (z w : Complex (JInt t)),
    MiddleModularPair t (z.re.val + w.re.val) (z.im.val + w.im.val)
      (addComplex (MiddleIntegerBinary t add_JInt) z w) ∧
    MiddleModularPair t (z.re.val - w.re.val) (z.im.val - w.im.val)
      (subtractComplex (MiddleIntegerBinary t sub_JInt) z w) ∧
    MiddleModularPair t (z.re.val + w.re.val) (z.im.val + w.im.val)
      (addWrapComplex (MiddleIntegerBinary t add_JInt) z w) ∧
    MiddleModularPair t (z.re.val - w.re.val) (z.im.val - w.im.val)
      (subtractWrapComplex (MiddleIntegerBinary t sub_JInt) z w) ∧
    MiddleModularPair t
      (z.re.val * w.re.val - z.im.val * w.im.val)
      (z.re.val * w.im.val + z.im.val * w.re.val)
      (multiplyComplex (MiddleIntegerMultiply t) z w) ∧
    MiddleModularPair t
      (z.re.val * w.re.val - z.im.val * w.im.val)
      (z.re.val * w.im.val + z.im.val * w.re.val)
      (multiplyWrapComplex (MiddleIntegerMultiply t) z w)) ∧
  (∀ (t : IntTy) (z : Complex (JInt t)),
    MiddleModularScalar t (z.re.val ^ 2 + z.im.val ^ 2)
      (squaredNormComplex
        ({ multiply := fun a b => pure (mul_JInt a b)
           add := fun a b => pure (add_JInt a b) } :
          SquaredNormOps Jl (JInt t) (JInt t) (JInt t)) z)) ∧
  (∀ (t : IntTy) (a b c : JInt t),
    MiddleModularScalar t (a.val * b.val - c.val)
      (mulsubSameType
        ({ negate := fun value => .ok (neg_JInt value)
           muladd := fun x y z => .ok (muladd_JInt x y z) } :
          MulsubOps Jl (JInt t) (JInt t) (JInt t)) a b c))

def MiddleNativeFlipOps (t s : IntTy) :
    FlipSignOps Id (JInt t) (JInt s) Empty (Complex (JInt t))
      (IfElseResult (Complex (JInt t)) (Complex (JInt t)) Empty) where
  signbit := fun y => .boolean (signbit_JInt y)
  negate := neg_Complex neg_JInt
  ifelse := fun condition yes no =>
    match condition with
    | .boolean b => nativeIfElse b yes no
    | .other impossible => nomatch impossible

/-- Integer flipsign preserves both original coordinates for nonnegative
sign sources; negative sign sources negate both coordinates modulo the width.
This exercises the actual inherited native ifelse helper as well as the caller.
Documentation/source: base/complex.jl:197; base/int.jl:234-240. -/
def MiddleNativeFlipSign : Prop :=
  ∀ (t s : IntTy) (x : Complex (JInt t)) (y : JInt s),
    match flipSignComplex (MiddleNativeFlipOps t s) x y with
    | .thenValue value => y.val < 0 ∧
        value.re.val % (2 ^ t.bits : Int) = (-x.re.val) % (2 ^ t.bits : Int) ∧
        value.im.val % (2 ^ t.bits : Int) = (-x.im.val) % (2 ^ t.bits : Int)
    | .elseValue value => 0 ≤ y.val ∧ value = x
    | .customValue impossible => nomatch impossible

def MiddleFlipSign : Prop := MiddleFlipSignAudit ∧ MiddleNativeFlipSign

/-- The actual Bool conjunction on the only inhabitant cases of this native
predicate-result carrier.  Impossible non-Bool branches are eliminated, not
given dummy callback results. -/
def MiddleNativePredicateAnd {E : Type} (a b : PredicateValue Empty) :
    Except E (PredicateValue Empty) :=
  match a, b with
  | .boolean x, .boolean y => .ok (.boolean (x && y))
  | .other impossible, _ => nomatch impossible
  | _, .other impossible => nomatch impossible

def MiddlePredicateTruth {E : Type} (expected : Prop)
    (result : Except E (PredicateValue Empty)) : Prop :=
  match result with
  | .ok (.boolean answer) => answer = true ↔ expected
  | .ok (.other impossible) => nomatch impossible
  | .error _ => False

def MiddleBoolTruth {E : Type} (expected : Prop) (result : Except E Bool) : Prop :=
  match result with
  | .ok answer => answer = true ↔ expected
  | .error _ => False

/-- Native integer equality and isequal are characterized by mathematical
coordinates, not by repeating the component tests of their implementations.
All native integer values are included, with no callee correctness premise.
Source: base/complex.jl:246,248,252; invariant: exact integer equality. -/
def MiddleNativeIntegerEquality : Prop :=
  (∀ (t : IntTy) (z w : Complex (JInt t)),
    MiddlePredicateTruth (z = w)
      (equalComplex
        ({ equal := fun a b => .ok (.boolean (a.val == b.val))
           andOther := MiddleNativePredicateAnd } :
          EqualityOps Jl (JInt t) (JInt t) Empty) z w)) ∧
  (∀ (t : IntTy) (x : JInt t) (z : Complex (JInt t)),
    MiddlePredicateTruth (z.re.val = x.val ∧ z.im.val = 0)
      (equalRealComplex (E := Empty)
        ({ isreal := .inherited (fun value => .ok (.accepted (iszero_JInt value)))
           equal := fun a b => .ok (.boolean (a.val == b.val)) } :
          RealEqualityOps (Except (Error Empty)) (JInt t) (JInt t) Empty Empty) x z)) ∧
  (∀ (t : IntTy) (x : JInt t) (z : Complex (JInt t)),
    MiddleBoolTruth (z.re.val = x.val ∧ z.im.val = 0)
      (isequalRealComplex (E := Empty)
        ({ first := fun a b => .ok (.accepted (a.val == b.val))
           zero := fun value => .ok (zero_JInt value)
           second := fun a b => .ok (.accepted (a.val == b.val)) } :
          RealIsequalOps (Except (Error Empty)) (JInt t) (JInt t) (JInt t) Empty Empty) x z))

/-- Closed native specialization: actual integer-to-Float64 conversion and
the installed Float64 inverse, with the same state retained on errors.
Source: base/complex.jl:288,482-510,1130. -/
def MiddleNativeIntegerInverseOps (State : Type) (t : IntTy) :
    IntegerInverseOps JlError State (JInt t) ComplexF64 ComplexF64 where
  toFloat := fun z state => some (.ok (.other (float_Complex F64.ofJInt z), state))
  inverseOther := fun value state =>
    match JuliaLean.base.complex.Models1Group19.inverseF64 value with
    | .ok result => some (.ok (result, state))
    | .error error => some (.error (error, state))

/-- Native integer inverses terminate without changing state.  Zero has two
NaN coordinates; nonzero inputs have finite inverse coordinates, with the real
sign preserved and the imaginary sign reversed.  Axis-aligned inputs remain
axis-aligned.  These are independent classification/sign invariants, not a
repeated reciprocal algorithm.
Source: base/complex.jl:288,482-510; doc/src/manual/complex-and-rational-numbers.md:20-86. -/
def MiddleNativeIntegerInverse : Prop :=
  ∀ (State : Type) (t : IntTy) (z : Complex (JInt t)) (state : State),
    match inverseIntegerComplex (MiddleNativeIntegerInverseOps State t) z state with
    | some (.ok (value, final)) => final = state ∧
        (if z.re.val = 0 ∧ z.im.val = 0 then
           F64.isnan value.re = true ∧ F64.isnan value.im = true
         else
           F64.isfinite value.re = true ∧ F64.isfinite value.im = true ∧
           (z.re.val = 0 → F64.iszero value.re = true) ∧
           (z.im.val = 0 → F64.iszero value.im = true) ∧
           (z.re.val ≠ 0 → F64.signbit value.re = decide (z.re.val < 0)) ∧
           (z.im.val ≠ 0 → F64.signbit value.im = decide (0 < z.im.val)))
    | _ => False

def MiddleIntegerInverse : Prop := MiddleIntegerInverseAudit ∧ MiddleNativeIntegerInverse

theorem middleObserveInfoBindRun {E S A B : Type} (label : String) (info : A → String)
    (action : MiddleM E S A) (next : A → MiddleM E (MiddleWorld E S) B)
    (world : MiddleWorld E S) :
    (MiddleObserveInfo label info action >>= next).run world =
      match action.run world.1 with
      | none => none
      | some (.error (error, after)) =>
        some (.error (error, (after, world.2 ++ [⟨label, some error, after, ""⟩])))
      | some (.ok (value, after)) =>
        (next value).run (after, world.2 ++ [⟨label, none, after, info value⟩]) := by
  obtain ⟨state, history⟩ := world
  cases h : action.run state with
  | none => change _ = _; simp [bind, MiddleObserveInfo, h]
  | some outcome =>
    cases outcome <;> rename_i result <;> cases result <;> simp [bind, MiddleObserveInfo, h]

theorem middleObserveInfoRun {E S A : Type} (label : String) (info : A → String)
    (action : MiddleM E S A) (world : MiddleWorld E S) :
    (MiddleObserveInfo label info action).run world =
      match action.run world.1 with
      | none => none
      | some (.error (error, after)) =>
        some (.error (error, (after, world.2 ++ [⟨label, some error, after, ""⟩])))
      | some (.ok (value, after)) =>
        some (.ok (value, (after, world.2 ++ [⟨label, none, after, info value⟩]))) := by
  cases world
  rfl

macro "middle_observe_steps" : tactic => `(tactic|
  (repeat' (dsimp only [MiddleObserve] <;>
    (first | rw [middleObserveInfoBindRun] | rw [middleObserveInfoRun]) <;>
    split)))

macro "finish_middle_audit" : tactic => `(tactic|
  (simp [MiddleAudit, MiddleNoLocalError, MiddlePrefix, MiddleOnePath,
      MiddleLabels, MiddleLastState, List.mem_cons]
   all_goals solve
   | refine ⟨[], _, rfl, ?_⟩ <;> simp
   | refine ⟨[_], _, rfl, ?_⟩ <;> simp
   | refine ⟨[_, _], _, rfl, ?_⟩ <;> simp
   | refine ⟨[_, _, _], _, rfl, ?_⟩ <;> simp
   | refine ⟨[_, _, _, _], _, rfl, ?_⟩ <;> simp
   | refine ⟨[_, _, _, _, _], _, rfl, ?_⟩ <;> simp
   | refine ⟨[_, _, _, _, _, _], _, rfl, ?_⟩ <;> simp
   | refine ⟨[_, _, _, _, _, _, _], _, rfl, ?_⟩ <;> simp
   | refine ⟨[_, _, _, _, _, _, _, _], _, rfl, ?_⟩ <;> simp))

theorem middlePublicConstructorsAudit_proven : MiddlePublicConstructorsAudit := by
  constructor
  · intro E State A Result ops x state
    unfold publicComplexOne
    middle_observe_steps
    all_goals finish_middle_audit
  · intro E State A B Result ops x y state
    unfold publicComplexTwo
    middle_observe_steps
    all_goals finish_middle_audit

theorem middleReadAudit_proven : MiddleReadAudit := by
  intro E State IO A Result ops io state
  unfold readComplex
  middle_observe_steps
  all_goals finish_middle_audit

theorem middleWriteAudit_proven : MiddleWriteAudit := by
  intro E State IO A Result ops parts io z state
  unfold writeComplex
  dsimp only [MiddleObserveParts]
  middle_observe_steps
  all_goals finish_middle_audit

theorem middleAbs2Audit_proven : MiddleAbs2Audit := by
  intro E State A Product Result ops parts z state
  unfold squaredNormComplex
  dsimp only [MiddleObserveParts]
  middle_observe_steps
  all_goals finish_middle_audit

theorem middleMulsubAudit_proven : MiddleMulsubAudit := by
  intro E State A Negative Result ops a b c state
  unfold mulsubSameType
  middle_observe_steps
  all_goals finish_middle_audit

theorem middleFlipSignAudit_proven : MiddleFlipSignAudit := by
  intro E State A Sign OtherSign Negative Result ops x y state
  unfold flipSignComplex
  middle_observe_steps
  all_goals finish_middle_audit

open JuliaLean.Float JuliaLean.Reasonable

def MiddleIntegerInverseReasonable : Prop :=
  MiddleIntegerInverseAudit ∧
  ∀ (State : Type) (t : IntTy) (z : Complex (JInt t)) (state : State),
    ReasonableJInt z.re → ReasonableJInt z.im →
    match inverseIntegerComplex (MiddleNativeIntegerInverseOps State t) z state with
    | some (.ok (value, final)) => final = state ∧
        (if z.re.val = 0 ∧ z.im.val = 0 then
           F64.isnan value.re = true ∧ F64.isnan value.im = true
         else
           F64.isfinite value.re = true ∧ F64.isfinite value.im = true ∧
           (z.re.val = 0 → F64.iszero value.re = true) ∧
           (z.im.val = 0 → F64.iszero value.im = true) ∧
           (z.re.val ≠ 0 → F64.signbit value.re = decide (z.re.val < 0)) ∧
           (z.im.val ≠ 0 → F64.signbit value.im = decide (0 < z.im.val)))
    | _ => False

theorem MiddleIntegerInverseReasonable_weaken :
    MiddleIntegerInverse → MiddleIntegerInverseReasonable := by
  intro h
  apply And.intro
  · apply h.1
  · intro State t z state _ _
    apply h.2 State t z state

end JuliaLean.Proofs.base.complex.Models2Group9
