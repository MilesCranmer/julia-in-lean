import JuliaLean.Proofs.base.complex.evaluation.recursive_operators
import JuliaLean.Proofs.base.complex.ieee.integer_inverse
import JuliaLean.Reasonable

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.Float JuliaLean.base.complex
open JuliaLean.base.complex.Models2Group9

/-!
Independent late-method observations reuse the Middle observer's exception and
mutation semantics.  All selected callees and coordinate queries are arbitrary.
The additional terminal-result receipt checks that a caller returns the actual
selected final call's result, while literal/tag/default audits observe arguments.
No callee correctness laws or pure-operation assumptions are premises.
-/

/-- Extend an arbitrary callee's state with an observer-only return receipt.
The selected code sees exactly its original state. -/
def LateCarry {E State A Result : Type} (action : MiddleM E State A) :
    MiddleM E (State × Option Result) A := ⟨fun (state, receipt) =>
  match action.run state with
  | none => none
  | some (.error (error, final)) => some (.error (error, (final, receipt)))
  | some (.ok (value, final)) => some (.ok (value, (final, receipt)))⟩

/-- Save the selected terminal call's actual result without constraining it. -/
def LateCapture {E State Result : Type} (action : MiddleM E State Result) :
    MiddleM E (State × Option Result) Result := ⟨fun (state, receipt) =>
  match action.run state with
  | none => none
  | some (.error (error, final)) => some (.error (error, (final, receipt)))
  | some (.ok (value, final)) => some (.ok (value, (final, some value)))⟩

def LateObserved {E State A Result : Type} (label : String) (action : MiddleM E State A) :
    MiddleM E (MiddleWorld E (State × Option Result)) A :=
  MiddleObserve label (LateCarry action)

def LateObservedInfo {E State A Result : Type} (label : String) (info : A → String)
    (action : MiddleM E State A) :
    MiddleM E (MiddleWorld E (State × Option Result)) A :=
  MiddleObserveInfo label info (LateCarry action)

def LateReturned {E State Result : Type} (label : String) (action : MiddleM E State Result) :
    MiddleM E (MiddleWorld E (State × Option Result)) Result :=
  MiddleObserve label (LateCapture action)

def LateFinalResult {E State Result : Type}
    (observation : Option (Except (E × MiddleWorld E (State × Option Result))
      (Result × MiddleWorld E (State × Option Result)))) : Prop :=
  match observation with
  | some (.ok (result, ((_, receipt), _))) => receipt = some result
  | _ => True

def LateAudit {E State Result : Type}
    (path : List String) (localError : E → List String → Prop) (state : State)
    (observation : Option (Except (E × MiddleWorld E (State × Option Result))
      (Result × MiddleWorld E (State × Option Result)))) : Prop :=
  MiddleAudit (MiddleOnePath path) localError (state, none) observation ∧
    LateFinalResult observation

/-- An independently recorded argument classification on every successful
call with the label; a failing call is already checked by MiddleAudit. -/
def LateSuccessfulDetail {E State A : Type} (label expected : String)
    (observation : Option (Except (E × MiddleWorld E State) (A × MiddleWorld E State))) : Prop :=
  MiddleOutcomeCheck (fun _ history =>
    ∀ call ∈ history, call.label = label → call.failure = none → call.detail = expected) observation

def LateObserveParts {E State A Result : Type}
    (parts : ComponentOps (MiddleM E State) A) :
    ComponentOps (MiddleM E (MiddleWorld E (State × Option Result))) A where
  real := fun z => LateObserved "real" (parts.real z)
  imag := fun z => LateObserved "imag" (parts.imag z)

/-- The phase wrapper queries imaginary before real and makes exactly one
atan call, returning that call's actual result and preserving arbitrary getter
or atan failures and their final state.  No real-number approximation is assumed.
Invariant: base/complex.jl:651. -/
def LateAngleAudit : Prop :=
  ∀ (E State A Result : Type) (ops : AngleOps (MiddleM E State) A Result)
      (parts : ComponentOps (MiddleM E State) A) (z : Complex A) (state : State),
    LateAudit ["imag", "real", "atan"] MiddleNoLocalError state
      ((angleComplex
        ({ atan2 := fun y x => LateReturned "atan" (ops.atan2 y x) } :
          AngleOps (MiddleM E (MiddleWorld E (State × Option Result))) A Result)
        z (LateObserveParts parts)).run ((state, none), []))

def LateObserveLogBase {E State A Logged Real Converted Denominator Result : Type}
    (ops : LogBaseOps (MiddleM E State) A Logged Real Converted Denominator Result) :
    LogBaseOps (MiddleM E (MiddleWorld E (State × Option Result)))
      A Logged Real Converted Denominator Result where
  logarithm := fun z => LateObserved "complexLog" (ops.logarithm z)
  real := fun value => LateObserved "real" (ops.real value)
  oftype := fun value literal => LateObservedInfo "oftype" (fun _ => toString literal.val)
    (ops.oftype value literal)
  scalarLog := fun value => LateObserved "scalarLog" (ops.scalarLog value)
  divide := fun value denominator => LateReturned "divide" (ops.divide value denominator)

/-- Each logarithm base wrapper computes one logarithm, preserves the native
base literal at its conversion point, and returns the selected quotient's
actual result.  Every operation may mutate, throw, or diverge independently.
Invariant: base/complex.jl:695-702. -/
def LateLogarithmBasesAudit : Prop :=
  ∀ (E State A Logged Real Converted Denominator Result : Type)
      (ops : LogBaseOps (MiddleM E State) A Logged Real Converted Denominator Result)
      (z : Complex A) (state : State),
    let observed := LateObserveLogBase ops
    let decimal := (logarithm10Complex observed z).run ((state, none), [])
    let binary := (logarithm2Complex observed z).run ((state, none), [])
    let check := LateAudit ["complexLog", "real", "oftype", "scalarLog", "divide"]
      MiddleNoLocalError state
    check decimal ∧ LateSuccessfulDetail "oftype" "10" decimal ∧
    check binary ∧ LateSuccessfulDetail "oftype" "2" binary

/-- Classify the runtime Real/Complex embedding, without coercing values. -/
def LatePowerTag {A : Type} : RealOrComplex A (Complex A) → String
  | .real _ => "real"
  | .complex _ => "complex"

def LateObserveCPow {E State A Result : Type} (ops : CPowOps (MiddleM E State) A Result) :
    CPowOps (MiddleM E (MiddleWorld E (State × Option Result))) A Result where
  call := fun base exponent =>
    MiddleObserveInfo "cpow" (fun _ => LatePowerTag base ++ ":" ++ LatePowerTag exponent)
      (LateCapture (ops.call base exponent))

/-- All three same-type wrappers make exactly one selected _cpow call and
preserve the Real/Complex argument tags.  Result values, exceptions and mutation
are preserved without requiring any numerical promise from the helper.
Invariant: base/complex.jl:882-884. -/
def LateSameTypePowerAudit : Prop :=
  ∀ (E State A Result : Type) (ops : CPowOps (MiddleM E State) A Result)
      (z p : Complex A) (x n : A) (state : State),
    let observed := LateObserveCPow ops
    let both := (powerComplexComplex observed z p).run ((state, none), [])
    let exponent := (powerComplexRealSame observed z n).run ((state, none), [])
    let base := (powerRealComplexSame observed x p).run ((state, none), [])
    let check := LateAudit ["cpow"] MiddleNoLocalError state
    check both ∧ LateSuccessfulDetail "cpow" "complex:complex" both ∧
    check exponent ∧ LateSuccessfulDetail "cpow" "complex:real" exponent ∧
    check base ∧ LateSuccessfulDetail "cpow" "real:complex" base

def LateBooleanPowerResultCheck {E State A One : Type} (z : Complex A) (n : Bool)
    (observation : Option (Except (E × MiddleWorld E (State × Option One))
      (BooleanPowerResult A One × MiddleWorld E (State × Option One)))) : Prop :=
  match observation with
  | some (.ok (value, ((_, receipt), _))) =>
      if n then value = .original z ∧ receipt = none
      else ∃ one : One, receipt = some one ∧ value = .identity one
  | _ => True

/-- True exponent returns the original object without invoking one, including
when that selected method would throw or diverge.  False exponent calls one once
and retains its arbitrary result type, effects, exact exception and final state.
Invariant/documented Boolean exponent law: base/complex.jl:886,889-890. -/
def LateBooleanPowersAudit : Prop :=
  ∀ (E State A One : Type) (ops : BooleanPowerOps (MiddleM E State) A One)
      (z : Complex A) (n : Bool) (state : State),
    let observed : BooleanPowerOps (MiddleM E (MiddleWorld E (State × Option One))) A One :=
      { one := fun value => LateReturned "one" (ops.one value) }
    let check := fun observation =>
      MiddleAudit (MiddleOnePath (if n then [] else ["one"])) MiddleNoLocalError
        (state, none) observation ∧ LateBooleanPowerResultCheck z n observation
    check ((powerComplexBool observed z n).run ((state, none), [])) ∧
    check ((powerComplexFloatBool observed z n).run ((state, none), [])) ∧
    check ((powerComplexIntegerBool observed z n).run ((state, none), [])) ∧
    (powerComplexBool ops z true).run state = some (.ok (.original z, state)) ∧
    (powerComplexFloatBool ops z true).run state = some (.ok (.original z, state)) ∧
    (powerComplexIntegerBool ops z true).run state = some (.ok (.original z, state))

/-- The inherited Float64 one implementation is installed, so these closed
instances include every finite, infinite, signed-zero and NaN bit pattern.
The true branch preserves all bits; false produces +1 and positive zero.
Source: base/complex.jl:886,889; base/number.jl:405-406. -/
def LateBooleanPowersNative : Prop :=
  ∀ (z : ComplexF64) (n : Bool),
    let ops : BooleanPowerOps Id F64 ComplexF64 := { one := one_ComplexF64 }
    let check := fun (value : BooleanPowerResult F64 ComplexF64) =>
      match value with
      | .original original => n = true ∧ original = z
      | .identity one => n = false ∧
          one.re = F64.one ∧ F64.iszero one.im = true ∧ F64.signbit one.im = false
    check (powerComplexBool ops z n) ∧ check (powerComplexFloatBool ops z n)

def LateBooleanPowers : Prop := LateBooleanPowersAudit ∧ LateBooleanPowersNative

def LateExponentInfo {Integer Other : Type} : IntegerPowerExponent Integer Other → String
  | .recur _ => "recur"
  | .selectedOther _ => "selected"

def LateObserveIntegerPower {E State A Integer Other Result : Type}
    (ops : IntegerPowerOps E State A Integer Other Result) :
    IntegerPowerOps E (MiddleWorld E (State × Option Result)) A Integer Other Result where
  construct := fun n =>
    (LateObservedInfo "construct" LateExponentInfo
      (⟨ops.construct n⟩ : MiddleM E State (IntegerPowerExponent Integer Other))).run
  powerOther := fun z n =>
    (LateReturned "power" (⟨ops.powerOther z n⟩ : MiddleM E State Result)).run

/-- The selected distinct power call can occur only after zero or more actual
redispatches followed by a selected-target classification.  A final failing
constructor has no post-return classification. -/
def LateIntegerPowerRouting {E State Result : Type}
    (observation : Option (Except (E × MiddleWorld E State) (Result × MiddleWorld E State))) : Prop :=
  MiddleOutcomeCheck (fun _ history =>
    if (MiddleLabels history).contains "power" then
      ∃ count : Nat, MiddleDetails "construct" history = List.replicate count "recur" ++ ["selected"]
    else
      ∃ count : Nat, MiddleDetails "construct" history = List.replicate count "recur" ++ [""]) observation

/-- Every finite normal return has one or more constructors and one final
selected power call.  Constructor/power errors at arbitrary recursion depth
preserve the exact failure and state, and the selected return value is retained.
Invariant: base/complex.jl:887. -/
def LateIntegerPowerAudit : Prop :=
  ∀ (E State A Integer Other Result : Type)
      (ops : IntegerPowerOps E State A Integer Other Result)
      (z : Complex A) (n : Integer) (state : State),
    let observation := powerComplexInteger (LateObserveIntegerPower ops) z n ((state, none), [])
    MiddleAudit (fun labels => ∃ count : Nat,
      0 < count ∧ labels = List.replicate count "construct" ++ ["power"])
      MiddleNoLocalError (state, none) observation ∧
    LateIntegerPowerRouting observation ∧ LateFinalResult observation

/-- A custom constructor that always reselects this same fallback has no
finite normal or exceptional outcome.  No fuel bound, successful default, or
fabricated stack error is substituted for the source recursion.
Invariant: base/complex.jl:887; divergence in the partial-result runtime. -/
def LateIntegerPowerDivergence : Prop :=
  ∀ (E State A Integer Other Result : Type)
      (power : Complex A → Other → PartialResult E State Result)
      (z : Complex A) (n : Integer) (state : State),
    powerComplexInteger
      ({ construct := fun value current => some (.ok (.recur value, current))
         powerOther := power } : IntegerPowerOps E State A Integer Other Result)
      z n state = none

/-- An arbitrary finite number of redispatches terminates at the distinct
selected target, forwarding the original base and exponent and counting every
constructor exactly once.  The natural numbers here are observer state, not
Julia integer arithmetic or a fuel parameter in the model.
Invariant: base/complex.jl:887. -/
def LateIntegerPowerFiniteChains : Prop :=
  ∀ (E A Integer : Type) (z : Complex A) (n : Integer) (depth ticks : Nat),
    let ops : IntegerPowerOps E (Nat × Nat) A Integer Integer (Complex A × Integer) :=
      { construct := fun value (remaining, count) =>
          match remaining with
          | 0 => some (.ok (.selectedOther value, (0, count + 1)))
          | k + 1 => some (.ok (.recur value, (k, count + 1)))
        powerOther := fun base exponent state => some (.ok ((base, exponent), state)) }
    powerComplexInteger ops z n (depth, ticks) = some (.ok ((z, n), (0, ticks + depth + 1)))

/-- The same finite redispatch chain retains a terminal selected error and all
preceding state changes; no constructor or selected-power call occurs afterward.
Invariant: base/complex.jl:887. -/
def LateIntegerPowerFiniteErrors : Prop :=
  ∀ (E A Integer Result : Type) (error : E) (z : Complex A) (n : Integer) (depth ticks : Nat),
    let ops : IntegerPowerOps E (Nat × Nat) A Integer Integer Result :=
      { construct := fun value (remaining, count) =>
          match remaining with
          | 0 => some (.ok (.selectedOther value, (0, count + 1)))
          | k + 1 => some (.ok (.recur value, (k, count + 1)))
        powerOther := fun _ _ (remaining, count) => some (.error (error, (remaining, count + 1))) }
    powerComplexInteger ops z n (depth, ticks) = some (.error (error, (0, ticks + depth + 2)))

def LateIntegerPower : Prop := LateIntegerPowerAudit ∧ LateIntegerPowerDivergence ∧
  LateIntegerPowerFiniteChains ∧ LateIntegerPowerFiniteErrors

def LateObserveRotation {E State A Negative Built W I R NegR Result : Type}
    (ops : RotationOps (MiddleM E State) A Negative Built W I R NegR Result) :
    RotationOps (MiddleM E (MiddleWorld E (State × Option Result)))
      A Negative Built W I R NegR Result where
  negateInput := fun a => LateObserved "negateInput" (ops.negateInput a)
  constructInput := fun a b => LateObserved "constructInput" (ops.constructInput a b)
  transcendental := fun a => LateObserved "transcendental" (ops.transcendental a)
  imag := fun a => LateObserved "imagOutput" (ops.imag a)
  real := fun a => LateObserved "realOutput" (ops.real a)
  negateOutput := fun a => LateObserved "negateOutput" (ops.negateOutput a)
  constructOutput := fun a b => LateReturned "constructOutput" (ops.constructOutput a b)

/-- atan/asinh retain every selected input query, negation, construction and
transcendental call.  Imaginary output is queried before real output; the final
constructed value and every arbitrary failure/state are propagated unchanged.
Invariant: base/complex.jl:986-989,1024-1027. -/
def LateRotationAudit : Prop :=
  ∀ (E State A Negative Built W I R NegR Result : Type)
      (ops : RotationOps (MiddleM E State) A Negative Built W I R NegR Result)
      (parts : ComponentOps (MiddleM E State) A) (z : Complex A) (state : State),
    let observed := LateObserveRotation ops
    let components := LateObserveParts parts
    let check := LateAudit ["imag", "negateInput", "real", "constructInput", "transcendental",
      "imagOutput", "realOutput", "negateOutput", "constructOutput"] MiddleNoLocalError state
    check ((arctangentComplex observed z components).run ((state, none), [])) ∧
    check ((inverseHyperbolicSineComplex observed z components).run ((state, none), []))

def LateRoundInfo {Mode Keywords : Type} (modeInfo : Mode → String)
    (keywordInfo : Keywords → String) (mode : Mode) (keywords : Keywords) : String :=
  modeInfo mode ++ ":" ++ keywordInfo keywords

def LateObserveRound {E State A Mode Keywords Rounded Result : Type}
    (ops : RoundOps (MiddleM E State) A Mode Keywords Rounded Result)
    (modeInfo : Mode → String) (keywordInfo : Keywords → String) :
    RoundOps (MiddleM E (MiddleWorld E (State × Option Result))) A Mode Keywords Rounded Result where
  nearest := ops.nearest
  round := fun value mode keywords => LateObservedInfo "round"
    (fun _ => LateRoundInfo modeInfo keywordInfo mode keywords) (ops.round value mode keywords)
  construct := fun r i => LateReturned "construct" (ops.construct r i)

/-- Every successfully completed scalar round call received its corresponding
mode and the same original keyword bundle.  Arbitrary classifiers separate
values without any correctness law for scalar rounding. -/
def LateRoundArguments {E State Result Mode Keywords : Type}
    (modeInfo : Mode → String) (keywordInfo : Keywords → String)
    (rr ri : Mode) (keywords : Keywords)
    (observation : Option (Except (E × MiddleWorld E State) (Result × MiddleWorld E State))) : Prop :=
  MiddleOutcomeCheck (fun _ history =>
    let calls := history.filter (fun call => call.label == "round")
    (∀ first, calls.head? = some first → first.failure = none →
      first.detail = LateRoundInfo modeInfo keywordInfo rr keywords) ∧
    (∀ second, calls[1]? = some second → second.failure = none →
      second.detail = LateRoundInfo modeInfo keywordInfo ri keywords)) observation

/-- Rounding includes every mode and keyword bundle, with both argument defaults
observed.  Each component query precedes its own rounding call; construction
returns its actual value and no getter/callee failure is swallowed or reordered.
Invariant/docstring: base/complex.jl:1093-1126. -/
def LateRoundAudit : Prop :=
  ∀ (E State A Mode Keywords Rounded Result : Type)
      (ops : RoundOps (MiddleM E State) A Mode Keywords Rounded Result)
      (parts : ComponentOps (MiddleM E State) A)
      (modeInfo : Mode → String) (keywordInfo : Keywords → String)
      (z : Complex A) (rr ri : Mode) (keywords : Keywords) (state : State),
    let observed := LateObserveRound ops modeInfo keywordInfo
    let components := LateObserveParts parts
    let both := (roundComplex observed z rr ri keywords components).run ((state, none), [])
    let first := (roundComplex observed z rr (keywords := keywords) (parts := components)).run ((state, none), [])
    let defaults := (roundComplex observed z (keywords := keywords) (parts := components)).run ((state, none), [])
    let check := LateAudit ["real", "round", "imag", "round", "construct"] MiddleNoLocalError state
    check both ∧ LateRoundArguments modeInfo keywordInfo rr ri keywords both ∧
    check first ∧ LateRoundArguments modeInfo keywordInfo rr rr keywords first ∧
    check defaults ∧ LateRoundArguments modeInfo keywordInfo ops.nearest ops.nearest keywords defaults

/-- Componentwise float keeps selected getters, potentially type-changing
scalar conversion and final construction in source order; every arbitrary error
and the actual constructor result are retained.
Invariant: base/complex.jl:1130. -/
def LateFloatAudit : Prop :=
  ∀ (E State A B Result : Type) (ops : UnaryConstructOps (MiddleM E State) A B Result)
      (parts : ComponentOps (MiddleM E State) A) (z : Complex A) (state : State),
    LateAudit ["real", "float", "imag", "float", "construct"] MiddleNoLocalError state
      ((floatComplex
        ({ scalar := fun a => LateObserved "float" (ops.scalar a)
           construct := fun r i => LateReturned "construct" (ops.construct r i) } :
          UnaryConstructOps (MiddleM E (MiddleWorld E (State × Option Result))) A B Result)
        z (LateObserveParts parts)).run ((state, none), []))

/-- Native integer conversion yields finite Float64 coordinates, preserves
zero/nonzero classification and sign over all ten widths, and never raises an
exception.  The implementation uses the installed scalar conversion and
constructor rather than a numerical correctness premise.
Source: base/complex.jl:1130; doc/src/manual/conversion-and-promotion.md:26-35. -/
def LateFloatNative : Prop :=
  ∀ (t : IntTy) (z : Complex (JInt t)),
    let ops : UnaryConstructOps Jl (JInt t) F64 ComplexF64 :=
      { scalar := fun value => .ok (F64.ofJInt value)
        construct := fun r i => Complex_Real_Real (fun a b => .ok (a, b)) r i }
    match floatComplex ops z with
    | .ok value =>
        F64.isfinite value.re = true ∧ F64.isfinite value.im = true ∧
        (F64.iszero value.re = true ↔ z.re.val = 0) ∧
        (F64.iszero value.im = true ↔ z.im.val = 0) ∧
        F64.signbit value.re = decide (z.re.val < 0) ∧
        F64.signbit value.im = decide (z.im.val < 0)
    | .error _ => False

def LateFloat : Prop := LateFloatAudit ∧ LateFloatNative

def LateTypeParameterInfo {Parameter Rejected : Type} : TypeParameter Parameter Rejected → String
  | .admissible _ => "admissible"
  | .rejected _ => "rejected"

def LateBigTypeResult {E State Parameter Rejected : Type}
    (observation : Option (Except
      ((Error E) × MiddleWorld (Error E) (State × Option (TypeParameter Parameter Rejected)))
      (ComplexTy Parameter × MiddleWorld (Error E) (State × Option (TypeParameter Parameter Rejected))))) : Prop :=
  match observation with
  | none => True
  | some (.ok (target, ((_, receipt), _))) =>
      ∃ parameter, receipt = some (.admissible parameter) ∧ target = .complex parameter
  | some (.error (error, ((_, receipt), _))) =>
      match receipt with
      | none => True
      | some (.rejected _) => error = .typeError "Complex type parameter"
      | some (.admissible _) => False

def LateBigValueGate {E State Result : Type}
    (observation : Option (Except ((Error E) × MiddleWorld (Error E) State)
      (Result × MiddleWorld (Error E) State))) : Prop :=
  MiddleOutcomeCheck (fun outcome history =>
    if MiddleDetails "big" history = ["rejected"] then
      outcome = .error (.typeError "Complex type parameter") ∧ MiddleLabels history = ["big"]
    else if MiddleDetails "big" history = ["admissible"] then
      MiddleLabels history = ["big", "construct"]
    else True) observation

/-- Value epsilon queries and converts the real component before querying the
imaginary component, then calls hypot exactly once.  All selected results,
exceptions, mutations and runtime return types remain observable.
Invariant: base/complex.jl:1164. -/
def LateEpsilonValueAudit : Prop :=
  ∀ (E State A Epsilon Result : Type)
      (ops : EpsilonValueOps (MiddleM E State) A Epsilon Result)
      (parts : ComponentOps (MiddleM E State) A) (z : Complex A) (state : State),
    LateAudit ["real", "epsilon", "imag", "epsilon", "hypot"] MiddleNoLocalError state
      ((epsilonComplex
        ({ epsilon := fun value => LateObserved "epsilon" (ops.epsilon value)
           hypot := fun r i => LateReturned "hypot" (ops.hypot r i) } :
          EpsilonValueOps (MiddleM E (MiddleWorld E (State × Option Result))) A Epsilon Result)
        z (LateObserveParts parts)).run ((state, none), []))

/-- Type epsilon retains the native Int factor two, finishes the selected
square root before asking for epsilon, then returns the actual final product.
No positivity, purity or same-type assumption is imposed on custom methods.
Invariant: base/complex.jl:1166. -/
def LateEpsilonTypeAudit : Prop :=
  ∀ (E State T One Product Root Epsilon Result : Type)
      (ops : EpsilonTypeOps (MiddleM E State) T One Product Root Epsilon Result)
      (t : T) (state : State),
    let observation := (epsilonComplexType
      ({ one := fun target => LateObserved "one" (ops.one target)
         multiplyTwo := fun literal value => LateObservedInfo "multiplyTwo" (fun _ => toString literal.val)
           (ops.multiplyTwo literal value)
         sqrt := fun value => LateObserved "sqrt" (ops.sqrt value)
         epsilon := fun target => LateObserved "epsilon" (ops.epsilon target)
         multiply := fun root epsilon => LateReturned "multiply" (ops.multiply root epsilon) } :
        EpsilonTypeOps (MiddleM E (MiddleWorld E (State × Option Result)))
          T One Product Root Epsilon Result) t).run ((state, none), [])
    LateAudit ["one", "multiplyTwo", "sqrt", "epsilon", "multiply"] MiddleNoLocalError state observation ∧
    LateSuccessfulDetail "multiplyTwo" "2" observation

private theorem lateCarryBindRun {E S A B R : Type} (label : String) (info : A → String)
    (action : MiddleM E S A) (next : A → MiddleM E (MiddleWorld E (S × Option R)) B)
    (world : MiddleWorld E (S × Option R)) :
    (MiddleObserveInfo label info (LateCarry action) >>= next).run world =
      match action.run world.1.1 with
      | none => none
      | some (.error (error, after)) =>
        let final := (after, world.1.2)
        some (.error (error, (final, world.2 ++ [⟨label, some error, final, ""⟩])))
      | some (.ok (value, after)) =>
        let final := (after, world.1.2)
        (next value).run (final, world.2 ++ [⟨label, none, final, info value⟩]) := by
  obtain ⟨⟨state, receipt⟩, history⟩ := world
  rw [middleObserveInfoBindRun]
  cases h : action.run state with
  | none => simp [LateCarry, h]
  | some outcome =>
    cases outcome <;> rename_i result <;> cases result <;> simp [LateCarry, h]

private theorem lateCaptureRun {E S R : Type} (label : String) (info : R → String)
    (action : MiddleM E S R) (world : MiddleWorld E (S × Option R)) :
    (MiddleObserveInfo label info (LateCapture action)).run world =
      match action.run world.1.1 with
      | none => none
      | some (.error (error, after)) =>
        let final := (after, world.1.2)
        some (.error (error, (final, world.2 ++ [⟨label, some error, final, ""⟩])))
      | some (.ok (value, after)) =>
        let final := (after, some value)
        some (.ok (value, (final, world.2 ++ [⟨label, none, final, info value⟩]))) := by
  obtain ⟨⟨state, receipt⟩, history⟩ := world
  rw [middleObserveInfoRun]
  cases h : action.run state with
  | none => simp [LateCapture, h]
  | some outcome =>
    cases outcome <;> rename_i result <;> cases result <;> simp [LateCapture, h]

local macro "late_steps" : tactic => `(tactic|
  (dsimp only [LateObserveParts, LateObserveRotation, LateObserveLogBase, LateObserveCPow,
      LateObserved, LateObservedInfo, LateReturned, MiddleObserve]
   repeat' ((first | rw [lateCarryBindRun] | rw [lateCaptureRun]) <;> split)))

private theorem lateBooleanOneRun {E S A One : Type} (action : MiddleM E S One)
    (state : S) :
    ((LateReturned "one" action >>= fun value => pure (BooleanPowerResult.identity (A := A) value))).run
      ((state, none), []) =
      match action.run state with
      | none => none
      | some (.error (error, after)) =>
        some (.error (error, ((after, none), [⟨"one", some error, (after, none), ""⟩])))
      | some (.ok (value, after)) =>
        some (.ok (.identity value, ((after, some value), [⟨"one", none, (after, some value), ""⟩]))) := by
  simp only [LateReturned, MiddleObserve]
  rw [middleObserveInfoBindRun]
  cases h : action.run state with
  | none => simp [LateCapture, h]
  | some outcome =>
    cases outcome <;> rename_i result <;> cases result <;> simp [LateCapture, h, pure]

theorem lateBooleanPowers_proven : LateBooleanPowers := by
  constructor
  · intro E State A One ops z n state
    cases n
    · simp only [powerComplexBool, powerComplexFloatBool, powerComplexIntegerBool,
        Bool.false_eq_true, ite_false, lateBooleanOneRun]
      cases h : (ops.one z).run state with
      | none => simp [LateBooleanPowerResultCheck, MiddleAudit, pure]
      | some outcome =>
        cases outcome <;> rename_i result <;> cases result <;>
          simp [LateBooleanPowerResultCheck, MiddleAudit, MiddleOnePath, MiddleLabels,
            MiddlePrefix, MiddleLastState, MiddleNoLocalError, List.mem_cons, pure]
        exact ⟨[], _, rfl, by simp⟩
    · simp [powerComplexBool, powerComplexFloatBool, powerComplexIntegerBool, pure,
        LateBooleanPowerResultCheck, MiddleAudit, MiddleOnePath, MiddleLabels, MiddleLastState]
  · intro z n
    cases n <;>
      simp [powerComplexBool, powerComplexFloatBool, one_ComplexF64, pure, bind] <;> decide

theorem lateAngleAudit_proven : LateAngleAudit := by
  intro E State A Result ops parts z state
  unfold LateAudit angleComplex
  late_steps
  all_goals simp only [LateFinalResult, and_true]
  all_goals finish_middle_audit

theorem lateLogarithmBasesAudit_proven : LateLogarithmBasesAudit := by
  intro E State A Logged Real Converted Denominator Result ops z state
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    try unfold LateAudit
    first
    | unfold logarithm10Complex
    | unfold logarithm2Complex
  all_goals late_steps
  all_goals solve
  | simp only [LateFinalResult, and_true]; finish_middle_audit
  | simp [LateSuccessfulDetail, MiddleOutcomeCheck, List.mem_cons] <;> decide

theorem lateSameTypePowerAudit_proven : LateSameTypePowerAudit := by
  intro E State A Result ops z p x n state
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try unfold LateAudit
    first
    | unfold powerComplexComplex
    | unfold powerComplexRealSame
    | unfold powerRealComplexSame
  all_goals late_steps
  all_goals solve
  | simp only [LateFinalResult, and_true]; finish_middle_audit
  | simp [LateSuccessfulDetail, MiddleOutcomeCheck, LatePowerTag, List.mem_cons]

theorem lateEpsilonTypeAudit_proven : LateEpsilonTypeAudit := by
  intro E State T One Product Root Epsilon Result ops t state
  refine ⟨?_, ?_⟩
  all_goals
    try unfold LateAudit
    unfold epsilonComplexType
    late_steps
  all_goals solve
  | simp only [LateFinalResult, and_true]; finish_middle_audit
  | simp [LateSuccessfulDetail, MiddleOutcomeCheck, List.mem_cons] <;> decide

theorem lateRotationAudit_proven : LateRotationAudit := by
  intro E State A Negative Built W I R NegR Result ops parts z state
  constructor
  all_goals
    unfold LateAudit
    first
    | unfold arctangentComplex
    | unfold inverseHyperbolicSineComplex
  all_goals late_steps
  all_goals simp only [LateFinalResult, and_true]
  all_goals finish_middle_audit

end JuliaLean.Proofs.base.complex.Models2Group9


namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.base.complex
open JuliaLean.base.complex.Models2Group9

def LateRuntimeParts {E State A Result : Type} (parts : ComponentOps (MiddleM E State) A) :
    ComponentOps (MiddleRuntime E (MiddleWorld E (State × Option Result))) A where
  real := fun z => MiddleToRuntime (LateObserved "real" (parts.real z))
  imag := fun z => MiddleToRuntime (LateObserved "imag" (parts.imag z))

/-- Full float retains the nested scalar/constructor call language through
arbitrary custom Complex getter results.  It propagates exact selected errors,
mutation and terminal results at every depth.  A finite no-reentry body cannot
introduce divergence when every selected operation terminates.
Invariant: base/complex.jl:1130. -/
def LateFloatRecursiveAudit : Prop :=
  ∀ (E State A B Result : Type) (ops : UnaryConstructOps (MiddleM E State) A B Result)
      (dispatch : UnaryRecursiveDispatch A B Result)
      (parts : ComponentOps (MiddleM E State) A) (z : Complex A) (state : State),
    let observed : UnaryConstructOps (MiddleRuntime E (MiddleWorld E (State × Option Result))) A B Result :=
      { scalar := fun value => MiddleToRuntime (LateObserved "float" (ops.scalar value))
        construct := fun r i => MiddleToRuntime (LateReturned "construct" (ops.construct r i)) }
    let observation := MiddleRunRuntime
      (floatComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld E (State × Option Result)) Option) (ε := E))
        observed dispatch z (LateRuntimeParts parts)) ((state, none), [])
    MiddleAudit (MiddleUnaryCompletePath "float" "construct") MiddleNoLocalError (state, none) observation ∧
    LateFinalResult observation ∧
    MiddleNoNewDivergence ((∀ a, dispatch.same a = none) ∧ MiddlePartsTotal parts ∧
      (∀ a, MiddleTotal (ops.scalar a)) ∧ (∀ r i, MiddleTotal (ops.construct r i))) observation

/-- A permitted custom real getter returning its same Complex input can
reselect the generic float fallback forever.  The actual source recursion
retains divergence instead of returning an arbitrary scalar or constructor value.
Invariant: base/complex.jl:1130. -/
def LateFloatRecursiveDivergence : Prop :=
  ∀ (E State B Result : Type)
      (ops : UnaryConstructOps (MiddleRuntime E State) MiddleRecursiveValue B Result)
      (embed : Result → B) (state : State),
    MiddleRunRuntime
      (floatComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := E))
        ops { same := MiddleDecodeComplex, embed := embed }
        MiddleLoopValue MiddleLoopParts) state = none

/-- Full epsilon preserves every nested eps/eps/hypot frame, exact selected
failures and state, and the final hypot result.  The same-method classification
is unrestricted metadata and includes arbitrarily deep recursive selections.
Invariant: base/complex.jl:1164. -/
def LateEpsilonRecursiveAudit : Prop :=
  ∀ (E State A Epsilon Result : Type)
      (ops : EpsilonValueOps (MiddleM E State) A Epsilon Result)
      (dispatch : UnaryRecursiveDispatch A Epsilon Result)
      (parts : ComponentOps (MiddleM E State) A) (z : Complex A) (state : State),
    let observed : EpsilonValueOps (MiddleRuntime E (MiddleWorld E (State × Option Result))) A Epsilon Result :=
      { epsilon := fun value => MiddleToRuntime (LateObserved "epsilon" (ops.epsilon value))
        hypot := fun r i => MiddleToRuntime (LateReturned "hypot" (ops.hypot r i)) }
    let observation := MiddleRunRuntime
      (epsilonComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld E (State × Option Result)) Option) (ε := E))
        observed dispatch z (LateRuntimeParts parts)) ((state, none), [])
    MiddleAudit (MiddleUnaryCompletePath "epsilon" "hypot") MiddleNoLocalError (state, none) observation ∧
    LateFinalResult observation ∧
    MiddleNoNewDivergence ((∀ a, dispatch.same a = none) ∧ MiddlePartsTotal parts ∧
      (∀ a, MiddleTotal (ops.epsilon a)) ∧ (∀ r i, MiddleTotal (ops.hypot r i))) observation

/-- The custom atom can represent an AbstractFloat subtype, whose selected
real getter returns the same Complex.  Repeated same-method epsilon dispatch
then diverges before reaching any scalar epsilon or hypot target.
Invariant: base/complex.jl:1164. -/
def LateEpsilonRecursiveDivergence : Prop :=
  ∀ (E State Epsilon Result : Type)
      (ops : EpsilonValueOps (MiddleRuntime E State) MiddleRecursiveValue Epsilon Result)
      (embed : Result → Epsilon) (state : State),
    MiddleRunRuntime
      (epsilonComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := E))
        ops { same := MiddleDecodeComplex, embed := embed }
        MiddleLoopValue MiddleLoopParts) state = none

/-- Number of selected nonrecursive scalar leaves in a finite observation tree. -/
def LateLeafCount : MiddlePairCallTree → Nat
  | .leaf => 1
  | .node left right => LateLeafCount left + LateLeafCount right

/-- Recursive round calls receive the single current mode as both component
modes.  Thus all scalar leaves in the original real subtree use rr, all in the
original imaginary subtree use ri, and every leaf retains the original keywords.
This audits argument observations, not a second numerical rounding algorithm. -/
def LateRecursiveRoundArguments {E State Result Mode Keywords : Type}
    (modeInfo : Mode → String) (keywordInfo : Keywords → String)
    (rr ri : Mode) (keywords : Keywords)
    (observation : Option (Except (E × MiddleWorld E State) (Result × MiddleWorld E State))) : Prop :=
  match observation with
  | none => True
  | some (.ok (_, (_, history))) =>
      ∃ left right,
        MiddleLabels history = MiddleUnaryHistory "round" "construct" (.node left right) ∧
        MiddleDetails "round" history =
          List.replicate (LateLeafCount left) (LateRoundInfo modeInfo keywordInfo rr keywords) ++
          List.replicate (LateLeafCount right) (LateRoundInfo modeInfo keywordInfo ri keywords)
  | some (.error (_, (_, history))) =>
      ∀ call ∈ history, call.label = "round" → call.failure = none →
        call.detail = LateRoundInfo modeInfo keywordInfo rr keywords ∨
        call.detail = LateRoundInfo modeInfo keywordInfo ri keywords

/-- Full rounding preserves every recursive frame, constructor result,
selected failure and state.  All modes/keywords are retained through recursive
single-mode defaults as well as the original zero/one/two-mode entry forms.
Invariant/docstring: base/complex.jl:1093-1126. -/
def LateRoundRecursiveAudit : Prop :=
  ∀ (E State A Mode Keywords Rounded Result : Type)
      (ops : RoundOps (MiddleM E State) A Mode Keywords Rounded Result)
      (dispatch : RoundRecursiveDispatch A Mode Keywords Rounded Result)
      (parts : ComponentOps (MiddleM E State) A)
      (modeInfo : Mode → String) (keywordInfo : Keywords → String)
      (z : Complex A) (rr ri : Mode) (keywords : Keywords) (state : State),
    let base := LateObserveRound ops modeInfo keywordInfo
    let observed : RoundOps (MiddleRuntime E (MiddleWorld E (State × Option Result))) A Mode Keywords Rounded Result :=
      { nearest := base.nearest
        round := fun a mode kw => MiddleToRuntime (base.round a mode kw)
        construct := fun r i => MiddleToRuntime (base.construct r i) }
    let components := LateRuntimeParts parts
    let both := MiddleRunRuntime
      (roundComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld E (State × Option Result)) Option) (ε := E))
        observed dispatch z rr ri keywords components) ((state, none), [])
    let first := MiddleRunRuntime
      (roundComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld E (State × Option Result)) Option) (ε := E))
        observed dispatch z rr (keywords := keywords) (parts := components)) ((state, none), [])
    let defaults := MiddleRunRuntime
      (roundComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld E (State × Option Result)) Option) (ε := E))
        observed dispatch z (keywords := keywords) (parts := components)) ((state, none), [])
    let finite := (∀ a mode kw, dispatch.same a mode kw = none) ∧ MiddlePartsTotal parts ∧
      (∀ a mode kw, MiddleTotal (ops.round a mode kw)) ∧ (∀ r i, MiddleTotal (ops.construct r i))
    let check := fun observation =>
      MiddleAudit (MiddleUnaryCompletePath "round" "construct") MiddleNoLocalError (state, none) observation ∧
      LateFinalResult observation ∧ MiddleNoNewDivergence finite observation
    check both ∧ LateRecursiveRoundArguments modeInfo keywordInfo rr ri keywords both ∧
    check first ∧ LateRecursiveRoundArguments modeInfo keywordInfo rr rr keywords first ∧
    check defaults ∧ LateRecursiveRoundArguments modeInfo keywordInfo ops.nearest ops.nearest keywords defaults

/-- Repeated recursive round selection caused by a custom getter retains
nontermination, including the recursive imaginary-mode default and every
arbitrary initial mode/keyword bundle.  No selected scalar target is fabricated.
Invariant: base/complex.jl:1123-1126. -/
def LateRoundRecursiveDivergence : Prop :=
  ∀ (E State Mode Keywords Rounded Result : Type)
      (ops : RoundOps (MiddleRuntime E State) MiddleRecursiveValue Mode Keywords Rounded Result)
      (embed : Result → Rounded) (rr ri : Mode) (keywords : Keywords) (state : State),
    MiddleRunRuntime
      (roundComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := E))
        ops { same := fun value _ _ => MiddleDecodeComplex value, embed := embed }
        MiddleLoopValue rr ri keywords MiddleLoopParts) state = none

def LateFloatComplete : Prop := LateFloat ∧ LateFloatRecursiveAudit ∧ LateFloatRecursiveDivergence

def LateEpsilonComplete : Prop := LateEpsilonValueAudit ∧ LateEpsilonRecursiveAudit ∧ LateEpsilonRecursiveDivergence

def LateRoundComplete : Prop := LateRoundAudit ∧ LateRoundRecursiveAudit ∧ LateRoundRecursiveDivergence

private def powerPrefix {E State Result : Type}
    (history : List (MiddleCall E (State × Option Result))) : Prop :=
  ∀ call ∈ history,
    call.label = "construct" ∧ call.failure = none ∧ call.detail = "recur"

private theorem powerReplicateSnoc {A : Type} (n : Nat) (value : A) :
    List.replicate n value ++ [value] = List.replicate (n + 1) value := List.replicate_succ'.symm

private theorem powerPrefixFacts {E State Result : Type}
    {history : List (MiddleCall E (State × Option Result))}
    (h : powerPrefix history) :
    MiddleLabels history = List.replicate history.length "construct" ∧
    MiddleDetails "construct" history = List.replicate history.length "recur" ∧
    (∀ call ∈ history, call.failure = none) ∧
    (MiddleLabels history).contains "power" = false := by
  induction history with
  | nil => simp [MiddleLabels, MiddleDetails]
  | cons call rest ih =>
      have hc := h call List.mem_cons_self
      have hr : powerPrefix rest := fun c hm => h c (List.mem_cons_of_mem _ hm)
      obtain ⟨hl, hd, hf, hp⟩ := ih hr
      constructor
      · change call.label :: MiddleLabels rest =
          "construct" :: List.replicate rest.length "construct"
        rw [hc.1, hl]
      constructor
      · have hlabel : (call.label == "construct") = true := by simp [hc.1]
        have hfilter := List.filter_cons_of_pos
          (p := fun item : MiddleCall E (State × Option Result) => item.label == "construct")
          (l := rest) hlabel
        simp only [MiddleDetails, hfilter, List.map_cons, hc.2.2,
          List.length_cons, List.replicate_succ]
        exact congrArg (List.cons "recur") hd
      constructor
      · intro c hm
        rcases List.mem_cons.mp hm with he | hm
        · subst c
          exact hc.2.1
        · exact hf c hm
      · change (call.label :: MiddleLabels rest).contains "power" = false
        rw [List.contains_cons, hc.1, hp] <;> decide

private theorem powerPrefixSnoc {E State Result : Type}
    {history : List (MiddleCall E (State × Option Result))}
    (h : powerPrefix history) (state : State) (receipt : Option Result) :
    powerPrefix (history ++ [⟨"construct", none, (state, receipt), "recur"⟩]) := by
  intro call hm
  rcases List.mem_append.mp hm with hm | hm
  · exact h call hm
  · obtain rfl := List.mem_singleton.mp hm
    exact ⟨rfl, rfl, rfl⟩

private theorem powerConstructRun {E State A Integer Other Result : Type}
    (ops : IntegerPowerOps E State A Integer Other Result)
    (n : Integer) (state : State) (receipt : Option Result)
    (history : List (MiddleCall E (State × Option Result))) :
    (LateObserveIntegerPower ops).construct n ((state, receipt), history) =
      match ops.construct n state with
      | none => none
      | some (.error (error, final)) =>
          some (.error (error, ((final, receipt),
            history ++ [⟨"construct", some error, (final, receipt), ""⟩])))
      | some (.ok (value, final)) =>
          some (.ok (value, ((final, receipt),
            history ++ [⟨"construct", none, (final, receipt), LateExponentInfo value⟩]))) := by
  cases h : ops.construct n state with
  | none => simp [LateObserveIntegerPower, LateObservedInfo, MiddleObserveInfo, LateCarry, h]
  | some outcome =>
      cases outcome <;> rename_i pair <;> cases pair <;>
        simp [LateObserveIntegerPower, LateObservedInfo, MiddleObserveInfo, LateCarry, h]

private theorem powerOtherRun {E State A Integer Other Result : Type}
    (ops : IntegerPowerOps E State A Integer Other Result)
    (z : Complex A) (n : Other) (state : State) (receipt : Option Result)
    (history : List (MiddleCall E (State × Option Result))) :
    (LateObserveIntegerPower ops).powerOther z n ((state, receipt), history) =
      match ops.powerOther z n state with
      | none => none
      | some (.error (error, final)) =>
          some (.error (error, ((final, receipt),
            history ++ [⟨"power", some error, (final, receipt), ""⟩])))
      | some (.ok (value, final)) =>
          some (.ok (value, ((final, some value),
            history ++ [⟨"power", none, (final, some value), ""⟩]))) := by
  cases h : ops.powerOther z n state with
  | none => simp [LateObserveIntegerPower, LateReturned, MiddleObserve,
      MiddleObserveInfo, LateCapture, h]
  | some outcome =>
      cases outcome <;> rename_i pair <;> cases pair <;>
        simp [LateObserveIntegerPower, LateReturned, MiddleObserve,
          MiddleObserveInfo, LateCapture, h]

private def powerAuditResult {E State Result : Type} (initial : State)
    (result : Except
      (E × MiddleWorld E (State × Option Result))
      (Result × MiddleWorld E (State × Option Result))) : Prop :=
  MiddleAudit (fun labels => ∃ count : Nat,
    0 < count ∧ labels = List.replicate count "construct" ++ ["power"])
    MiddleNoLocalError (initial, none) (some result) ∧
  LateIntegerPowerRouting (some result) ∧ LateFinalResult (some result)

private theorem powerConstructFailure {E State Result : Type}
    (initial final : State) (receipt : Option Result) (error : E)
    (history : List (MiddleCall E (State × Option Result)))
    (hp : powerPrefix history) :
    powerAuditResult initial (.error (error, ((final, receipt),
      history ++ [⟨"construct", some error, (final, receipt), ""⟩]))) := by
  obtain ⟨hl, hd, hf, hn⟩ := powerPrefixFacts hp
  constructor
  · change MiddlePrefix _ _ ∧ _
    constructor
    · refine ⟨["power"], history.length + 1, Nat.zero_lt_succ _, ?_⟩
      simpa [MiddleLabels, List.map_append, List.append_assoc,
        ← powerReplicateSnoc] using
        congrArg (fun labels => labels ++ ["construct", "power"]) hl
    · exact Or.inl ⟨history, _, rfl, hf, rfl, rfl⟩
  constructor
  · dsimp only [LateIntegerPowerRouting, MiddleOutcomeCheck]
    have hnone :
        (MiddleLabels (history ++ [⟨"construct", some error, (final, receipt), ""⟩])).contains
          "power" = false := by
      simpa [MiddleLabels, List.map_append] using hn
    simp only [hnone, Bool.false_eq_true, ite_false]
    refine ⟨history.length, ?_⟩
    simpa [MiddleDetails, List.filter_append, List.map_append] using
      congrArg (fun details => details ++ [""]) hd
  · trivial

private theorem powerSelectedFailure {E State Result : Type}
    (initial constructed final : State) (receipt : Option Result) (error : E)
    (history : List (MiddleCall E (State × Option Result)))
    (hp : powerPrefix history) :
    powerAuditResult initial (.error (error, ((final, receipt),
      history ++ [⟨"construct", none, (constructed, receipt), "selected"⟩,
        ⟨"power", some error, (final, receipt), ""⟩]))) := by
  obtain ⟨hl, hd, hf, _⟩ := powerPrefixFacts hp
  have hlabels : MiddleLabels
      (history ++ [⟨"construct", none, (constructed, receipt), "selected"⟩,
        ⟨"power", some error, (final, receipt), ""⟩]) =
      List.replicate (history.length + 1) "construct" ++ ["power"] := by
    simpa [MiddleLabels, List.map_append, List.append_assoc,
      ← powerReplicateSnoc] using
      congrArg (fun labels => labels ++ ["construct", "power"]) hl
  constructor
  · change MiddlePrefix _ _ ∧ _
    constructor
    · exact ⟨[], history.length + 1, Nat.zero_lt_succ _, by simpa using hlabels⟩
    · apply Or.inl
      refine ⟨history ++ [⟨"construct", none, (constructed, receipt), "selected"⟩],
        ⟨"power", some error, (final, receipt), ""⟩,
        by simp [List.append_assoc], ?_, rfl, rfl⟩
      intro call hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hf call hm
      · obtain rfl := List.mem_singleton.mp hm
        rfl
  constructor
  · dsimp only [LateIntegerPowerRouting, MiddleOutcomeCheck]
    have hcontains : (MiddleLabels
        (history ++ [⟨"construct", none, (constructed, receipt), "selected"⟩,
          ⟨"power", some error, (final, receipt), ""⟩])).contains "power" = true := by
      simp [MiddleLabels, List.map_append]
    rw [if_pos hcontains]
    refine ⟨history.length, ?_⟩
    simpa [MiddleDetails, List.filter_append, List.map_append] using
      congrArg (fun details => details ++ ["selected"]) hd
  · trivial

private theorem powerSelectedSuccess {E State Result : Type}
    (initial constructed final : State) (receipt : Option Result) (value : Result)
    (history : List (MiddleCall E (State × Option Result)))
    (hp : powerPrefix history) :
    powerAuditResult initial (.ok (value, ((final, some value),
      history ++ [⟨"construct", none, (constructed, receipt), "selected"⟩,
        ⟨"power", none, (final, some value), ""⟩]))) := by
  obtain ⟨hl, hd, hf, _⟩ := powerPrefixFacts hp
  constructor
  · refine ⟨⟨history.length + 1, Nat.zero_lt_succ _, ?_⟩, ?_, ?_⟩
    · simpa [MiddleLabels, List.map_append, List.append_assoc,
        ← powerReplicateSnoc] using
        congrArg (fun labels => labels ++ ["construct", "power"]) hl
    · intro call hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hf call hm
      · rcases List.mem_cons.mp hm with h | h
        · subst call
          rfl
        · obtain rfl := List.mem_singleton.mp h
          rfl
    · simp [MiddleLastState]
  constructor
  · dsimp only [LateIntegerPowerRouting, MiddleOutcomeCheck]
    have hcontains : (MiddleLabels
        (history ++ [⟨"construct", none, (constructed, receipt), "selected"⟩,
          ⟨"power", none, (final, some value), ""⟩])).contains "power" = true := by
      simp [MiddleLabels, List.map_append]
    rw [if_pos hcontains]
    refine ⟨history.length, ?_⟩
    simpa [MiddleDetails, List.filter_append, List.map_append] using
      congrArg (fun details => details ++ ["selected"]) hd
  · rfl

private theorem powerAuditFinite {E State A Integer Other Result : Type}
    (ops : IntegerPowerOps E State A Integer Other Result) (z : Complex A)
    (initial : State) :
    ∀ n world result,
      powerComplexInteger (LateObserveIntegerPower ops) z n world = some result →
      powerPrefix world.2 → powerAuditResult initial result := by
  intro n world result heq
  refine powerComplexInteger.partial_correctness
    (ops := LateObserveIntegerPower ops) (z := z)
    (motive := fun _ world result => powerPrefix world.2 → powerAuditResult initial result)
    ?_ n world result heq
  intro recurse ih n world result heq
  obtain ⟨⟨state, receipt⟩, history⟩ := world
  rw [powerConstructRun] at heq
  cases hc : ops.construct n state with
  | none => simp [hc] at heq
  | some outcome =>
      cases outcome with
      | error pair =>
          obtain ⟨error, final⟩ := pair
          simp only [hc, Option.some.injEq] at heq
          subst result
          exact powerConstructFailure initial final receipt error history
      | ok pair =>
          obtain ⟨exponent, nextState⟩ := pair
          cases exponent with
          | recur next =>
              simp only [hc, LateExponentInfo] at heq
              intro hp
              exact ih next _ result heq (powerPrefixSnoc hp nextState receipt)
          | selectedOther next =>
              simp only [hc, LateExponentInfo] at heq
              rw [powerOtherRun] at heq
              cases hd : ops.powerOther z next nextState with
              | none => simp [hd] at heq
              | some out =>
                  cases out with
                  | error pair =>
                      obtain ⟨error, final⟩ := pair
                      simp only [hd, Option.some.injEq] at heq
                      subst result
                      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                        powerSelectedFailure initial nextState final receipt error history
                  | ok pair =>
                      obtain ⟨value, final⟩ := pair
                      simp only [hd, Option.some.injEq] at heq
                      subst result
                      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                        powerSelectedSuccess initial nextState final receipt value history

private theorem powerAuditAll : LateIntegerPowerAudit := by
  intro E State A Integer Other Result ops z n state
  dsimp only
  cases h : powerComplexInteger (LateObserveIntegerPower ops) z n ((state, none), []) with
  | none => simp [MiddleAudit, LateIntegerPowerRouting, MiddleOutcomeCheck, LateFinalResult]
  | some result =>
      exact powerAuditFinite ops z state n ((state, none), []) result h (by simp [powerPrefix])

private theorem powerLoop : LateIntegerPowerDivergence := by
  intro E State A Integer Other Result power z n state
  let ops : IntegerPowerOps E State A Integer Other Result :=
    { construct := fun value current => some (.ok (.recur value, current))
      powerOther := power }
  change powerComplexInteger ops z n state = none
  have impossible : ∀ exponent current result,
      powerComplexInteger ops z exponent current = some result → False := by
    intro exponent current result heq
    refine powerComplexInteger.partial_correctness (ops := ops) (z := z)
      (motive := fun _ _ _ => False) ?_ exponent current result heq
    intro recurse ih exponent current result heq
    exact ih exponent current result heq
  cases h : powerComplexInteger ops z n state with
  | none => rfl
  | some result => exact (impossible n state result h).elim

private theorem powerChains : LateIntegerPowerFiniteChains := by
  intro E A Integer z n depth ticks
  dsimp only
  induction depth generalizing ticks with
  | zero => rw [powerComplexInteger.eq_def]
  | succ depth ih =>
      rw [powerComplexInteger.eq_def]
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (ticks + 1)

private theorem powerErrors : LateIntegerPowerFiniteErrors := by
  intro E A Integer Result error z n depth ticks
  dsimp only
  induction depth generalizing ticks with
  | zero => rw [powerComplexInteger.eq_def]
  | succ depth ih =>
      rw [powerComplexInteger.eq_def]
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (ticks + 1)

theorem LateIntegerPower_proven : LateIntegerPower :=
  ⟨powerAuditAll, powerLoop, powerChains, powerErrors⟩

private theorem lateRuntimeBindRun {E State A B : Type}
    (action : MiddleRuntime E State A) (next : A → MiddleRuntime E State B)
    (state : State) :
    (action >>= next) state =
      match action state with
      | none => none
      | some (.error error, after) => some (.error error, after)
      | some (.ok value, after) => next value after := by
  change (action state).bind (fun p => (ExceptT.bindCont next p.1) p.2) = _
  cases action state with
  | none => rfl
  | some pair =>
      obtain ⟨outcome, after⟩ := pair
      cases outcome <;> rfl

private theorem lateRuntimePureRun {E State A : Type} (value : A) (state : State) :
    (pure value : MiddleRuntime E State A) state = some (.ok value, state) := rfl

private theorem lateRunRuntime_eq {E State A : Type}
    (action : MiddleRuntime E State A) (state : State) :
    MiddleRunRuntime action state =
      match action state with
      | none => none
      | some (.error error, final) => some (.error (error, final))
      | some (.ok value, final) => some (.ok (value, final)) := rfl

private theorem lateRunToRuntime {E State A : Type}
    (action : MiddleM E State A) (state : State) :
    MiddleRunRuntime (MiddleToRuntime action) state = action.run state := by
  rw [lateRunRuntime_eq]
  unfold MiddleToRuntime
  cases action.run state with
  | none => rfl
  | some outcome => cases outcome <;> rename_i pair <;> cases pair <;> rfl

private theorem lateRuntimeObserveRun {E State A : Type} (label : String) (info : A → String)
    (action : MiddleM E State A) (state : State) (history : List (MiddleCall E State)) :
    (MiddleToRuntime (MiddleObserveInfo label info action)) (state, history) =
      match action.run state with
      | none => none
      | some (.error (error, after)) =>
          some (.error error, (after, history ++ [⟨label, some error, after, ""⟩]))
      | some (.ok (value, after)) =>
          some (.ok value, (after, history ++ [⟨label, none, after, info value⟩])) := by
  unfold MiddleToRuntime
  rw [middleObserveInfoRun]
  cases action.run state with
  | none => rfl
  | some outcome => cases outcome <;> rename_i pair <;> cases pair <;> rfl

private def traceConcat (left right : List String → Prop) (word : List String) : Prop :=
  ∃ a b, word = a ++ b ∧ left a ∧ right b


private def traceSegment {E State A : Type} (allowed : List String → Prop)
    (initial : State) (outcome : Except E A) (final : State)
    (history : List (MiddleCall E State)) : Prop :=
  match outcome with
  | .ok _ => allowed (MiddleLabels history) ∧
      (∀ call ∈ history, call.failure = none) ∧ MiddleLastState initial final history
  | .error error => MiddlePrefix allowed (MiddleLabels history) ∧
      ∃ earlier last, history = earlier ++ [last] ∧
        (∀ call ∈ earlier, call.failure = none) ∧
        last.failure = some error ∧ final = last.after

private def traceSuffixResult {E State A : Type} (allowed : List String → Prop)
    (world : MiddleWorld E State)
    (result : Except E A × MiddleWorld E State) : Prop :=
  ∃ suffix, result.2.2 = world.2 ++ suffix ∧
    traceSegment allowed world.1 result.1 result.2.1 suffix

private def traceSuffix {E State A : Type} (allowed : List String → Prop)
    (action : MiddleRuntime E (MiddleWorld E State) A) : Prop :=
  ∀ world result, action world = some result → traceSuffixResult allowed world result

private theorem traceSuffix_admissible {E State A : Type} (allowed : List String → Prop) :
    Lean.Order.admissible (traceSuffix (E := E) (State := State) (A := A) allowed) := by
  exact Lean.Order.admissible_pi_apply
    (P := fun (world : MiddleWorld E State) (out : Option (Except E A × MiddleWorld E State)) =>
      ∀ result, out = some result → traceSuffixResult allowed world result)
    (fun world => Lean.Order.admissible_pi
      (fun out result => out = some result → traceSuffixResult allowed world result)
      (fun result => Lean.Order.Option.admissible_eq_some _ result))

private theorem traceSegment_mono {E State A : Type}
    {left right : List String → Prop} (h : ∀ labels, left labels → right labels)
    {initial final : State} {outcome : Except E A} {history : List (MiddleCall E State)}
    (ha : traceSegment left initial outcome final history) :
    traceSegment right initial outcome final history := by
  cases outcome with
  | ok value => exact ⟨h _ ha.1, ha.2⟩
  | error error =>
      obtain ⟨suffix, hsuffix⟩ := ha.1
      exact ⟨⟨suffix, h _ hsuffix⟩, ha.2⟩

private theorem traceSuffix_mono {E State A : Type}
    {left right : List String → Prop} (h : ∀ labels, left labels → right labels)
    {action : MiddleRuntime E (MiddleWorld E State) A}
    (ha : traceSuffix left action) : traceSuffix right action := by
  intro world result hrun
  obtain ⟨suffix, hhistory, hsegment⟩ := ha world result hrun
  exact ⟨suffix, hhistory, traceSegment_mono h hsegment⟩

private theorem traceLastState_append {E State : Type} {initial middle final : State}
    {left right : List (MiddleCall E State)}
    (hleft : MiddleLastState initial middle left)
    (hright : MiddleLastState middle final right) :
    MiddleLastState initial final (left ++ right) := by
  cases hlast : right.getLast? with
  | none =>
      have hnil : right = [] := List.getLast?_eq_none_iff.mp hlast
      subst right
      have hfinal : final = middle := hright
      subst final
      simpa using hleft
  | some receipt =>
      simpa [MiddleLastState, List.getLast?_append, hlast] using hright

private theorem traceSegment_after_success {E State A B : Type}
    {left right : List String → Prop} {initial middle final : State}
    {a : A} {outcome : Except E B} {xs ys : List (MiddleCall E State)}
    (hx : traceSegment left initial (.ok a) middle xs)
    (hy : traceSegment right middle outcome final ys) :
    traceSegment (traceConcat left right) initial outcome final (xs ++ ys) := by
  cases outcome with
  | ok value =>
      refine ⟨⟨MiddleLabels xs, MiddleLabels ys, ?_, hx.1, hy.1⟩, ?_,
        traceLastState_append hx.2.2 hy.2.2⟩
      · simp [MiddleLabels]
      · intro receipt hreceipt
        rcases List.mem_append.mp hreceipt with hreceipt | hreceipt
        · exact hx.2.1 receipt hreceipt
        · exact hy.2.1 receipt hreceipt
  | error error =>
      rcases hy with ⟨⟨completion, hcompletion⟩, earlier, last, hhistory, hgood, herror, hstate⟩
      refine ⟨⟨completion, MiddleLabels xs, MiddleLabels ys ++ completion, ?_, hx.1, hcompletion⟩,
        xs ++ earlier, last, ?_, ?_, herror, hstate⟩
      · simp [MiddleLabels, List.append_assoc]
      · simp only [hhistory, List.append_assoc]
      · intro receipt hreceipt
        rcases List.mem_append.mp hreceipt with hreceipt | hreceipt
        · exact hx.2.1 receipt hreceipt
        · exact hgood receipt hreceipt

private theorem traceSegment_error_left {E State A B : Type}
    {left right : List String → Prop} {initial final : State} {error : E}
    {history : List (MiddleCall E State)} (inhabitedRight : ∃ word, right word)
    (h : traceSegment (A := A) left initial (.error error) final history) :
    traceSegment (A := B) (traceConcat left right) initial (.error error) final history := by
  rcases h with ⟨⟨completion, hcompletion⟩, herror⟩
  obtain ⟨word, hword⟩ := inhabitedRight
  refine ⟨⟨completion ++ word, MiddleLabels history ++ completion, word, ?_, hcompletion, hword⟩,
    herror⟩
  simp only [List.append_assoc]

private theorem traceSuffix_bind {E State A B : Type}
    (left right : List String → Prop)
    (action : MiddleRuntime E (MiddleWorld E State) A)
    (next : A → MiddleRuntime E (MiddleWorld E State) B)
    (hleft : traceSuffix left action)
    (hright : ∀ value, traceSuffix right (next value))
    (inhabitedRight : ∃ word, right word) :
    traceSuffix (traceConcat left right) (action >>= next) := by
  intro world result hrun
  rw [lateRuntimeBindRun] at hrun
  cases hfirst : action world with
  | none => simp [hfirst] at hrun
  | some firstResult =>
      obtain ⟨xs, hxs, hleftSegment⟩ := hleft world firstResult hfirst
      rcases firstResult with ⟨firstOutcome, middle, middleHistory⟩
      dsimp only at hxs hleftSegment
      cases firstOutcome with
      | error error =>
          simp only [hfirst, Option.some.injEq] at hrun
          subst result
          exact ⟨xs, hxs, traceSegment_error_left inhabitedRight hleftSegment⟩
      | ok value =>
          simp only [hfirst] at hrun
          obtain ⟨ys, hys, hrightSegment⟩ := hright value _ _ hrun
          refine ⟨xs ++ ys, ?_, traceSegment_after_success hleftSegment hrightSegment⟩
          simpa only [hxs, List.append_assoc] using hys

private theorem traceSuffix_map {E State A B : Type} (allowed : List String → Prop)
    (action : MiddleRuntime E (MiddleWorld E State) A) (f : A → B)
    (h : traceSuffix allowed action) :
    traceSuffix allowed (do let value ← action; pure (f value)) := by
  intro world result hrun
  rw [lateRuntimeBindRun] at hrun
  cases ha : action world with
  | none => simp [ha] at hrun
  | some oldResult =>
      obtain ⟨suffix, hhistory, hsegment⟩ := h world oldResult ha
      rcases oldResult with ⟨outcome, after⟩
      cases outcome <;> simp only [ha, lateRuntimePureRun, Option.some.injEq] at hrun <;>
        subst result <;> exact ⟨suffix, hhistory, hsegment⟩

private theorem traceSuffix_observe {E State A : Type} (label : String)
    (info : A → String) (action : MiddleM E State A) :
    traceSuffix (fun labels => labels = [label])
      (MiddleToRuntime (MiddleObserveInfo label info action)) := by
  intro world result hrun
  rcases world with ⟨state, initialHistory⟩
  rw [lateRuntimeObserveRun] at hrun
  cases ha : action.run state with
  | none => simp [ha] at hrun
  | some oldResult =>
      cases oldResult with
      | error error =>
          rcases error with ⟨error, after⟩
          simp only [ha, Option.some.injEq] at hrun
          subst result
          refine ⟨[⟨label, some error, after, ""⟩], rfl, ?_⟩
          refine ⟨⟨[], rfl⟩, [], ⟨label, some error, after, ""⟩, rfl, ?_, rfl, rfl⟩
          simp
      | ok value =>
          rcases value with ⟨value, after⟩
          simp only [ha, Option.some.injEq] at hrun
          subst result
          refine ⟨[⟨label, none, after, info value⟩], rfl, ?_⟩
          simp [traceSegment, MiddleLabels, MiddleLastState]

private theorem traceSuffix_audit {E State A : Type} (allowed : List String → Prop)
    (action : MiddleRuntime E (MiddleWorld E State) A)
    (state : State) (h : traceSuffix allowed action) :
    MiddleAudit allowed MiddleNoLocalError state (MiddleRunRuntime action (state, [])) := by
  cases hr : action (state, []) with
  | none => simp [lateRunRuntime_eq, hr, MiddleAudit]
  | some result =>
      obtain ⟨suffix, hhistory, hsegment⟩ := h (state, []) result hr
      simp only [List.nil_append] at hhistory
      rcases result with ⟨outcome, final, history⟩
      dsimp only at hhistory hsegment
      subst history
      cases outcome with
      | ok value => simpa [lateRunRuntime_eq, hr, MiddleAudit, traceSegment] using hsegment
      | error error =>
          change MiddlePrefix allowed (MiddleLabels suffix) ∧ _ at hsegment
          have haudit : MiddleAudit (A := A) allowed MiddleNoLocalError state
              (some (.error (error, (final, suffix)))) :=
            ⟨hsegment.1, Or.inl hsegment.2⟩
          simpa [lateRunRuntime_eq, hr] using haudit

private def unaryScalarPath (scalar terminal : String) (labels : List String) : Prop :=
  ∃ tree, labels = MiddleUnaryHistory scalar terminal tree

private theorem unaryScalarPath_nonempty (scalar terminal : String) :
    ∃ labels, unaryScalarPath scalar terminal labels :=
  ⟨[scalar], .leaf, rfl⟩

private theorem unaryComplete_to_scalar (scalar terminal : String) :
    ∀ labels, MiddleUnaryCompletePath scalar terminal labels →
      unaryScalarPath scalar terminal labels := by
  intro labels h
  obtain ⟨left, right, h⟩ := h
  exact ⟨.node left right, h⟩

private theorem unaryRecursive_suffix {E State A Scalar Result : Type}
    (scalar terminal : String)
    (ops : UnaryConstructOps (MiddleM E State) A Scalar Result)
    (dispatch : UnaryRecursiveDispatch A Scalar Result)
    (parts : ComponentOps (MiddleM E State) A) :
    ∀ z, traceSuffix (MiddleUnaryCompletePath scalar terminal)
      (unaryComplexRecursive
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld E State) Option) (ε := E))
        ({ scalar := fun value => MiddleRuntimeObserve scalar (ops.scalar value)
           construct := fun r i => MiddleRuntimeObserve terminal (ops.construct r i) } :
          UnaryConstructOps (MiddleRuntime E (MiddleWorld E State)) A Scalar Result)
        dispatch z (MiddleRuntimeParts parts)) := by
  refine unaryComplexRecursive.fixpoint_induct
    (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT (MiddleWorld E State) Option) (ε := E))
    _ dispatch (MiddleRuntimeParts parts)
    (fun recursive => ∀ z, traceSuffix (MiddleUnaryCompletePath scalar terminal) (recursive z)) ?_ ?_
  · apply Lean.Order.admissible_pi_apply
    intro z
    exact traceSuffix_admissible _
  · intro recursive ih z
    have hreal := traceSuffix_observe "real" (fun _ => "") (parts.real z)
    have himag := traceSuffix_observe "imag" (fun _ => "") (parts.imag z)
    have hconstruct : ∀ r i, traceSuffix (fun labels => labels = [terminal])
        (MiddleRuntimeObserve terminal (ops.construct r i)) := by
      intro r i
      exact traceSuffix_observe terminal (fun _ => "") (ops.construct r i)
    let scalarPath := unaryScalarPath scalar terminal
    let lastPath := traceConcat scalarPath (fun labels => labels = [terminal])
    let imagPath := traceConcat (fun labels => labels = ["imag"]) lastPath
    let bodyPath := traceConcat scalarPath imagPath
    have hlastInhabited : ∃ labels, lastPath labels :=
      ⟨[scalar] ++ [terminal], [scalar], [terminal], rfl, ⟨.leaf, rfl⟩, rfl⟩
    have himagInhabited : ∃ labels, imagPath labels :=
      ⟨["imag"] ++ ([scalar] ++ [terminal]), ["imag"], [scalar] ++ [terminal],
        rfl, rfl, [scalar], [terminal], rfl, ⟨.leaf, rfl⟩, rfl⟩
    have hbodyInhabited : ∃ labels, bodyPath labels := by
      obtain ⟨labels, hlabels⟩ := himagInhabited
      exact ⟨[scalar] ++ labels, [scalar], labels, rfl, ⟨.leaf, rfl⟩, hlabels⟩
    have hpath : ∀ labels, traceConcat (fun labels => labels = ["real"]) bodyPath labels →
        MiddleUnaryCompletePath scalar terminal labels := by
      intro labels hlabels
      obtain ⟨realWord, bodyWord, hwords, hrealWord, hbody⟩ := hlabels
      obtain ⟨realSub, imagTail, hbodyEq, hrealTree, himagTail⟩ := hbody
      obtain ⟨imagWord, lastWord, himagEq, himagWord, hlast⟩ := himagTail
      obtain ⟨imagSub, terminalWord, hlastEq, himagTree, hterminal⟩ := hlast
      obtain ⟨left, hleft⟩ := hrealTree
      obtain ⟨right, hright⟩ := himagTree
      refine ⟨left, right, ?_⟩
      simp only [hwords, hrealWord, hbodyEq, hleft, himagEq, himagWord, hlastEq, hright,
        hterminal, MiddleUnaryHistory, List.append_assoc]
    have hscalar (value : A) :
        traceSuffix scalarPath (MiddleRuntimeObserve scalar (ops.scalar value)) :=
      traceSuffix_mono (fun _ h => ⟨.leaf, h⟩)
        (traceSuffix_observe scalar (fun _ => "") (ops.scalar value))
    have hrecursive (next : Complex A) :
        traceSuffix scalarPath (recursive next >>= fun result => pure (dispatch.embed result)) :=
      traceSuffix_mono (unaryComplete_to_scalar scalar terminal)
        (traceSuffix_map _ (recursive next) dispatch.embed (ih next))
    simp only [MiddleRuntimeParts]
    apply traceSuffix_mono hpath
    apply traceSuffix_bind _ _ _ _ hreal _ hbodyInhabited
    intro real
    split <;> first
    | rw [← bind_assoc]
      apply traceSuffix_bind scalarPath imagPath _ _ (hrecursive _) _ himagInhabited
    | apply traceSuffix_bind scalarPath imagPath _ _ (hscalar real) _ himagInhabited
    all_goals
      intro r
      apply traceSuffix_bind _ _ _ _ himag _ hlastInhabited
      intro imag
      split
      · rw [← bind_assoc]
        apply traceSuffix_bind scalarPath (fun labels => labels = [terminal])
          _ _ (hrecursive _) (hconstruct r) ⟨[terminal], rfl⟩
      · apply traceSuffix_bind scalarPath (fun labels => labels = [terminal])
          _ _ (hscalar imag) (hconstruct r) ⟨[terminal], rfl⟩

private def runtimeTotal {E State A : Type} (action : MiddleRuntime E State A) : Prop :=
  ∀ state, ∃ result, action state = some result

private theorem runtimeTotal_bind {E State A B : Type}
    (action : MiddleRuntime E State A) (next : A → MiddleRuntime E State B)
    (ha : runtimeTotal action) (hb : ∀ value, runtimeTotal (next value)) :
    runtimeTotal (action >>= next) := by
  intro state
  obtain ⟨⟨outcome, after⟩, hrun⟩ := ha state
  cases outcome with
  | error error => exact ⟨(.error error, after), by simp only [lateRuntimeBindRun, hrun]⟩
  | ok value =>
      obtain ⟨result, hnext⟩ := hb value after
      exact ⟨result, by simp only [lateRuntimeBindRun, hrun, hnext]⟩

private theorem runtimeTotal_observe {E State A : Type} (label : String)
    (action : MiddleM E State A) (h : MiddleTotal action) :
    runtimeTotal (MiddleRuntimeObserve label action) := by
  rintro ⟨state, history⟩
  obtain ⟨outcome, hrun⟩ := h state
  simp only [MiddleRuntimeObserve, MiddleObserve, lateRuntimeObserveRun, hrun]
  cases outcome <;> rename_i pair <;> cases pair <;> exact ⟨_, rfl⟩

private theorem unaryRecursive_total {E State A Scalar Result : Type}
    (scalar terminal : String)
    (ops : UnaryConstructOps (MiddleM E State) A Scalar Result)
    (dispatch : UnaryRecursiveDispatch A Scalar Result)
    (parts : ComponentOps (MiddleM E State) A)
    (hdispatch : ∀ a, dispatch.same a = none)
    (hparts : MiddlePartsTotal parts)
    (hscalar : ∀ a, MiddleTotal (ops.scalar a))
    (hconstruct : ∀ r i, MiddleTotal (ops.construct r i)) (z : Complex A) :
    runtimeTotal
      (unaryComplexRecursive
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld E State) Option) (ε := E))
        ({ scalar := fun value => MiddleRuntimeObserve scalar (ops.scalar value)
           construct := fun r i => MiddleRuntimeObserve terminal (ops.construct r i) } :
          UnaryConstructOps (MiddleRuntime E (MiddleWorld E State)) A Scalar Result)
        dispatch z (MiddleRuntimeParts parts)) := by
  rw [unaryComplexRecursive.eq_def (monotoneBind := Lean.Order.instMonoBindExceptT
    (m := StateT (MiddleWorld E State) Option) (ε := E))]
  simp only [hdispatch, MiddleRuntimeParts]
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "real" _ (hparts.1 z))
  intro real
  apply runtimeTotal_bind _ _ (runtimeTotal_observe scalar _ (hscalar real))
  intro r
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "imag" _ (hparts.2 z))
  intro imag
  apply runtimeTotal_bind _ _ (runtimeTotal_observe scalar _ (hscalar imag))
  intro i
  exact runtimeTotal_observe terminal _ (hconstruct r i)

private theorem unaryRecursive_no_new_divergence {E State A Scalar Result : Type}
    (scalar terminal : String)
    (ops : UnaryConstructOps (MiddleM E State) A Scalar Result)
    (dispatch : UnaryRecursiveDispatch A Scalar Result)
    (parts : ComponentOps (MiddleM E State) A) (z : Complex A) (state : State) :
    MiddleNoNewDivergence ((∀ a, dispatch.same a = none) ∧ MiddlePartsTotal parts ∧
      (∀ a, MiddleTotal (ops.scalar a)) ∧ (∀ r i, MiddleTotal (ops.construct r i)))
      (MiddleRunRuntime
        (unaryComplexRecursive
          (monotoneBind := Lean.Order.instMonoBindExceptT
            (m := StateT (MiddleWorld E State) Option) (ε := E))
          ({ scalar := fun value => MiddleRuntimeObserve scalar (ops.scalar value)
             construct := fun r i => MiddleRuntimeObserve terminal (ops.construct r i) } :
            UnaryConstructOps (MiddleRuntime E (MiddleWorld E State)) A Scalar Result)
          dispatch z (MiddleRuntimeParts parts)) (state, [])) := by
  intro hnone hfinite
  obtain ⟨outcome, hsome⟩ := unaryRecursive_total scalar terminal ops dispatch parts
    hfinite.1 hfinite.2.1 hfinite.2.2.1 hfinite.2.2.2 z (state, [])
  rcases outcome with ⟨outcome, world⟩
  cases outcome <;> simp [lateRunRuntime_eq, hsome] at hnone

private theorem unaryRecursive_loop_none {E State Scalar Result : Type}
    (ops : UnaryConstructOps (MiddleRuntime E State) MiddleRecursiveValue Scalar Result)
    (embed : Result → Scalar) (state : State) :
    unaryComplexRecursive
      (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := E))
      ops { same := MiddleDecodeComplex, embed := embed }
      MiddleLoopValue MiddleLoopParts state = none := by
  have hbad :
      ∀ z, z = MiddleLoopValue → ∀ state result,
        unaryComplexRecursive
          (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := E))
          ops { same := MiddleDecodeComplex, embed := embed } z MiddleLoopParts state =
            some result → False := by
    refine unaryComplexRecursive.fixpoint_induct
      (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := E))
      ops { same := MiddleDecodeComplex, embed := embed } MiddleLoopParts
      (fun recursive => ∀ z, z = MiddleLoopValue →
        ∀ state result, recursive z state = some result → False) ?_ ?_
    · exact Lean.Order.admissible_pi_apply
        (P := fun (z : Complex MiddleRecursiveValue) (action : MiddleRuntime E State Result) =>
          z = MiddleLoopValue → ∀ initial result, action initial = some result → False)
        (fun z => Lean.Order.admissible_pi
          (fun (action : MiddleRuntime E State Result) (_ : z = MiddleLoopValue) =>
            ∀ initial result, action initial = some result → False)
          (fun _ => Lean.Order.admissible_pi_apply
            (P := fun (initial : State) (out : Option (Except E Result × State)) =>
              ∀ result, out = some result → False)
            (fun _ => Lean.Order.admissible_pi (fun out result => out = some result → False)
              (fun result => Lean.Order.Option.admissible_eq_some False result))))
    · intro recursive ih z hz initial result hrun
      subst z
      cases hrecursive : recursive MiddleLoopValue initial with
      | none =>
          dsimp only at hrun
          rw [lateRuntimeBindRun] at hrun
          have hget : (MiddleLoopParts (m := MiddleRuntime E State)).real MiddleLoopValue initial =
              some (.ok (.complexValue .realAtom .realAtom), initial) := rfl
          rw [hget] at hrun
          change (recursive MiddleLoopValue >>= _) initial = some result at hrun
          simp only [lateRuntimeBindRun, hrecursive] at hrun
          cases hrun
      | some recursiveResult => exact ih MiddleLoopValue rfl initial recursiveResult hrecursive
  cases hrun : unaryComplexRecursive
      (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := E))
      ops { same := MiddleDecodeComplex, embed := embed }
      MiddleLoopValue MiddleLoopParts state with
  | none => rfl
  | some result => exact False.elim (hbad MiddleLoopValue rfl state result hrun)

private def lateLiftParts {E State A Result : Type}
    (parts : ComponentOps (MiddleM E State) A) :
    ComponentOps (MiddleM E (State × Option Result)) A where
  real := fun z => LateCarry (parts.real z)
  imag := fun z => LateCarry (parts.imag z)

private def lateLiftUnary {E State A B Result : Type}
    (ops : UnaryConstructOps (MiddleM E State) A B Result) :
    UnaryConstructOps (MiddleM E (State × Option Result)) A B Result where
  scalar := fun a => LateCarry (ops.scalar a)
  construct := fun r i => LateCapture (ops.construct r i)

private theorem lateCarryTotal {E State A Result : Type}
    (action : MiddleM E State A) (h : MiddleTotal action) :
    MiddleTotal (LateCarry (Result := Result) action) := by
  intro world
  obtain ⟨state, receipt⟩ := world
  obtain ⟨outcome, hrun⟩ := h state
  cases outcome with
  | error pair =>
      obtain ⟨error, final⟩ := pair
      exact ⟨.error (error, (final, receipt)), by simp [LateCarry, hrun]⟩
  | ok pair =>
      obtain ⟨value, final⟩ := pair
      exact ⟨.ok (value, (final, receipt)), by simp [LateCarry, hrun]⟩

private theorem lateCaptureTotal {E State Result : Type}
    (action : MiddleM E State Result) (h : MiddleTotal action) :
    MiddleTotal (LateCapture action) := by
  intro world
  obtain ⟨state, receipt⟩ := world
  obtain ⟨outcome, hrun⟩ := h state
  cases outcome with
  | error pair =>
      obtain ⟨error, final⟩ := pair
      exact ⟨.error (error, (final, receipt)), by simp [LateCapture, hrun]⟩
  | ok pair =>
      obtain ⟨value, final⟩ := pair
      exact ⟨.ok (value, (final, some value)), by simp [LateCapture, hrun]⟩

private theorem lateFinalBind {E State A Result : Type}
    (action : MiddleRuntime E (MiddleWorld E (State × Option Result)) A)
    (next : A → MiddleRuntime E (MiddleWorld E (State × Option Result)) Result)
    (h : ∀ value world, LateFinalResult (MiddleRunRuntime (next value) world))
    (world : MiddleWorld E (State × Option Result)) :
    LateFinalResult (MiddleRunRuntime (action >>= next) world) := by
  rw [lateRunRuntime_eq, lateRuntimeBindRun]
  cases action world with
  | none => trivial
  | some outcome =>
      obtain ⟨outcome, after⟩ := outcome
      cases outcome with
      | error error => trivial
      | ok value => simpa only [lateRunRuntime_eq] using h value after

private theorem lateFinalCaptured {E State Result : Type}
    (label : String) (action : MiddleM E State Result)
    (world : MiddleWorld E (State × Option Result)) :
    LateFinalResult
      (MiddleRunRuntime (MiddleRuntimeObserve label (LateCapture action)) world) := by
  simp only [MiddleRuntimeObserve, MiddleObserve, lateRunToRuntime, lateCaptureRun]
  split <;> first | trivial | rfl

private theorem lateUnaryFinal {E State A B Result : Type}
    (scalar terminal : String) (ops : UnaryConstructOps (MiddleM E State) A B Result)
    (dispatch : UnaryRecursiveDispatch A B Result)
    (parts : ComponentOps (MiddleM E State) A) (z : Complex A)
    (world : MiddleWorld E (State × Option Result)) :
    LateFinalResult
      (MiddleRunRuntime
        (unaryComplexRecursive
          (monotoneBind := Lean.Order.instMonoBindExceptT
            (m := StateT (MiddleWorld E (State × Option Result)) Option) (ε := E))
          ({ scalar := fun value => MiddleRuntimeObserve scalar (LateCarry (ops.scalar value))
             construct := fun r i => MiddleRuntimeObserve terminal (LateCapture (ops.construct r i)) } :
            UnaryConstructOps (MiddleRuntime E (MiddleWorld E (State × Option Result))) A B Result)
          dispatch z (MiddleRuntimeParts (lateLiftParts parts))) world) := by
  rw [unaryComplexRecursive.eq_def (monotoneBind := Lean.Order.instMonoBindExceptT
    (m := StateT (MiddleWorld E (State × Option Result)) Option) (ε := E))]
  apply lateFinalBind
  intro real world
  split <;> first
  | rw [← bind_assoc]
    apply lateFinalBind
  | apply lateFinalBind
  all_goals
    intro r world
    apply lateFinalBind
    intro imag world
    split
    · rw [← bind_assoc]
      apply lateFinalBind
      intro i world
      exact lateFinalCaptured terminal (ops.construct r i) world
    · apply lateFinalBind
      intro i world
      exact lateFinalCaptured terminal (ops.construct r i) world

private theorem lateUnaryNoDivergence {E State A B Result : Type}
    (scalar terminal : String) (ops : UnaryConstructOps (MiddleM E State) A B Result)
    (dispatch : UnaryRecursiveDispatch A B Result)
    (parts : ComponentOps (MiddleM E State) A) (z : Complex A) (state : State) :
    MiddleNoNewDivergence ((∀ a, dispatch.same a = none) ∧ MiddlePartsTotal parts ∧
      (∀ a, MiddleTotal (ops.scalar a)) ∧ (∀ r i, MiddleTotal (ops.construct r i)))
      (MiddleRunRuntime
        (unaryComplexRecursive
          (monotoneBind := Lean.Order.instMonoBindExceptT
            (m := StateT (MiddleWorld E (State × Option Result)) Option) (ε := E))
          ({ scalar := fun value => MiddleRuntimeObserve scalar (LateCarry (ops.scalar value))
             construct := fun r i => MiddleRuntimeObserve terminal (LateCapture (ops.construct r i)) } :
            UnaryConstructOps (MiddleRuntime E (MiddleWorld E (State × Option Result))) A B Result)
          dispatch z (MiddleRuntimeParts (lateLiftParts parts))) ((state, none), [])) := by
  intro hnone hfinite
  apply unaryRecursive_no_new_divergence scalar terminal (lateLiftUnary ops) dispatch
    (lateLiftParts parts) z (state, none) hnone
  refine ⟨hfinite.1, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro value
    exact lateCarryTotal (parts.real value) (hfinite.2.1.1 value)
  · intro value
    exact lateCarryTotal (parts.imag value) (hfinite.2.1.2 value)
  · intro value
    exact lateCarryTotal (ops.scalar value) (hfinite.2.2.1 value)
  · intro r i
    exact lateCaptureTotal (ops.construct r i) (hfinite.2.2.2 r i)

private theorem lateFloatBody : LateFloatAudit := by
  intro E State A B Result ops parts z state
  unfold LateAudit floatComplex
  dsimp only [LateObserveParts, LateObserved, LateReturned, MiddleObserve]
  repeat' ((first | rw [lateCarryBindRun] | rw [lateCaptureRun]) <;> split)
  all_goals simp only [LateFinalResult, and_true]
  all_goals finish_middle_audit

private theorem lateFloatRecursive : LateFloatRecursiveAudit := by
  intro E State A B Result ops dispatch parts z state
  have haudit := traceSuffix_audit (MiddleUnaryCompletePath "float" "construct") _ (state, none)
    (unaryRecursive_suffix "float" "construct" (lateLiftUnary ops) dispatch (lateLiftParts parts) z)
  exact ⟨haudit, lateUnaryFinal "float" "construct" ops dispatch parts z ((state, none), []),
    lateUnaryNoDivergence "float" "construct" ops dispatch parts z state⟩

private theorem lateFloatLoop : LateFloatRecursiveDivergence := by
  intro E State B Result ops embed state
  have hnone := unaryRecursive_loop_none ops embed state
  unfold floatComplexFull
  rw [lateRunRuntime_eq, hnone]

open JuliaLean.Float JuliaLean.Derived.Topic10.Group1 Scalar.ProofsBits Scalar.ProofMisc in
private theorem lateIntegerFloatClass {t : IntTy} (x : JInt t) :
    F64.isfinite (F64.ofJInt x) = true ∧
    (F64.iszero (F64.ofJInt x) = true ↔ x.val = 0) ∧
    F64.signbit (F64.ofJInt x) = decide (x.val < 0) := by
  have hb : floatCheckRatBounds 0 128 x.val 1 := by
    refine ⟨by decide, ?_, ?_⟩
    · simpa only [Nat.one_mul] using Nat.le_of_lt (intInvInputBound x)
    · intro hn
      simp only [Nat.pow_zero, Nat.mul_one]
      omega
  have hz := (intInvRoundBounded x.val 1 0 128 false hb (by decide) (by decide)).2
  refine ⟨(intInvIntegerBounds x).1, ?_, intInvIntegerSign x⟩
  simpa only [intNearestOfJInt_eq, F64.ofInt] using hz

open JuliaLean.Float in
private theorem lateFloatNative : LateFloatNative := by
  intro t z
  change
    F64.isfinite (F64.ofJInt z.re) = true ∧
    F64.isfinite (F64.ofJInt z.im) = true ∧
    (F64.iszero (F64.ofJInt z.re) = true ↔ z.re.val = 0) ∧
    (F64.iszero (F64.ofJInt z.im) = true ↔ z.im.val = 0) ∧
    F64.signbit (F64.ofJInt z.re) = decide (z.re.val < 0) ∧
    F64.signbit (F64.ofJInt z.im) = decide (z.im.val < 0)
  have hr := lateIntegerFloatClass z.re
  have hi := lateIntegerFloatClass z.im
  exact ⟨hr.1, hi.1, hr.2.1, hi.2.1, hr.2.2, hi.2.2⟩

theorem LateFloatComplete_proven : LateFloatComplete :=
  ⟨⟨lateFloatBody, lateFloatNative⟩, lateFloatRecursive, lateFloatLoop⟩

private theorem lateEpsilonBody : LateEpsilonValueAudit := by
  intro E State A Epsilon Result ops parts z state
  unfold LateAudit epsilonComplex
  dsimp only [LateObserveParts, LateObserved, LateReturned, MiddleObserve]
  repeat' ((first | rw [lateCarryBindRun] | rw [lateCaptureRun]) <;> split)
  all_goals simp only [LateFinalResult, and_true]
  all_goals finish_middle_audit

private theorem lateEpsilonRecursive : LateEpsilonRecursiveAudit := by
  intro E State A Epsilon Result ops dispatch parts z state
  let unary : UnaryConstructOps (MiddleM E State) A Epsilon Result :=
    { scalar := ops.epsilon, construct := ops.hypot }
  have haudit := traceSuffix_audit (MiddleUnaryCompletePath "epsilon" "hypot") _ (state, none)
    (unaryRecursive_suffix "epsilon" "hypot" (lateLiftUnary unary) dispatch (lateLiftParts parts) z)
  exact ⟨haudit, lateUnaryFinal "epsilon" "hypot" unary dispatch parts z ((state, none), []),
    lateUnaryNoDivergence "epsilon" "hypot" unary dispatch parts z state⟩

private theorem lateEpsilonLoop : LateEpsilonRecursiveDivergence := by
  intro E State Epsilon Result ops embed state
  have hnone := unaryRecursive_loop_none
    ({ scalar := ops.epsilon, construct := ops.hypot } :
      UnaryConstructOps (MiddleRuntime E State) MiddleRecursiveValue Epsilon Result) embed state
  unfold epsilonComplexFull
  rw [lateRunRuntime_eq, hnone]

theorem LateEpsilonComplete_proven : LateEpsilonComplete :=
  ⟨lateEpsilonBody, lateEpsilonRecursive, lateEpsilonLoop⟩

open JuliaLean.Float JuliaLean.Reasonable

def LateIntegerPowerReasonable : Prop :=
  LateIntegerPowerAudit ∧ LateIntegerPowerDivergence ∧
  (∀ (E A Integer : Type) (z : Complex A) (n : Integer) (depth ticks : Nat),
    ReasonableInt (depth : Int) → ReasonableInt (ticks : Int) →
    let ops : IntegerPowerOps E (Nat × Nat) A Integer Integer (Complex A × Integer) :=
      { construct := fun value (remaining, count) =>
          match remaining with
          | 0 => some (.ok (.selectedOther value, (0, count + 1)))
          | k + 1 => some (.ok (.recur value, (k, count + 1)))
        powerOther := fun base exponent state => some (.ok ((base, exponent), state)) }
    powerComplexInteger ops z n (depth, ticks) = some (.ok ((z, n), (0, ticks + depth + 1)))) ∧
  (∀ (E A Integer Result : Type) (error : E) (z : Complex A) (n : Integer) (depth ticks : Nat),
    ReasonableInt (depth : Int) → ReasonableInt (ticks : Int) →
    let ops : IntegerPowerOps E (Nat × Nat) A Integer Integer Result :=
      { construct := fun value (remaining, count) =>
          match remaining with
          | 0 => some (.ok (.selectedOther value, (0, count + 1)))
          | k + 1 => some (.ok (.recur value, (k, count + 1)))
        powerOther := fun _ _ (remaining, count) => some (.error (error, (remaining, count + 1))) }
    powerComplexInteger ops z n (depth, ticks) = some (.error (error, (0, ticks + depth + 2))))

theorem LateIntegerPowerReasonable_weaken :
    LateIntegerPower → LateIntegerPowerReasonable := by
  intro h
  apply And.intro
  · apply h.1
  · apply And.intro
    · apply h.2.1
    · apply And.intro
      · intro E A Integer z n depth ticks _ _
        apply h.2.2.1 E A Integer z n depth ticks
      · intro E A Integer Result error z n depth ticks _ _
        apply h.2.2.2 E A Integer Result error z n depth ticks

theorem LateIntegerPowerReasonable_proven : LateIntegerPowerReasonable := by
  refine ⟨powerAuditAll, powerLoop, ?_, ?_⟩
  · intro E A Integer z n depth ticks _ _
    exact powerChains E A Integer z n depth ticks
  · intro E A Integer Result error z n depth ticks _ _
    exact powerErrors E A Integer Result error z n depth ticks

def LateEpsilonCompleteReasonable : Prop := LateEpsilonComplete

theorem LateEpsilonCompleteReasonable_weaken :
    LateEpsilonComplete → LateEpsilonCompleteReasonable := by
  intro h
  apply h

theorem LateEpsilonCompleteReasonable_proven : LateEpsilonCompleteReasonable := by
  exact ⟨lateEpsilonBody, lateEpsilonRecursive, lateEpsilonLoop⟩

def LateFloatCompleteReasonable : Prop :=
  (LateFloatAudit ∧
    ∀ (t : IntTy) (z : Complex (JInt t)),
      ReasonableJInt z.re → ReasonableJInt z.im →
      let ops : UnaryConstructOps Jl (JInt t) F64 ComplexF64 :=
        { scalar := fun value => .ok (F64.ofJInt value)
          construct := fun r i => Complex_Real_Real (fun a b => .ok (a, b)) r i }
      match floatComplex ops z with
      | .ok value =>
          F64.isfinite value.re = true ∧ F64.isfinite value.im = true ∧
          (F64.iszero value.re = true ↔ z.re.val = 0) ∧
          (F64.iszero value.im = true ↔ z.im.val = 0) ∧
          F64.signbit value.re = decide (z.re.val < 0) ∧
          F64.signbit value.im = decide (z.im.val < 0)
      | .error _ => False) ∧
    LateFloatRecursiveAudit ∧ LateFloatRecursiveDivergence

theorem LateFloatCompleteReasonable_weaken :
    LateFloatComplete → LateFloatCompleteReasonable := by
  intro h
  apply And.intro
  · apply And.intro
    · apply h.1.1
    · intro t z _ _
      apply h.1.2 t z
  · apply h.2

theorem LateFloatCompleteReasonable_proven : LateFloatCompleteReasonable := by
  refine ⟨⟨lateFloatBody, ?_⟩, lateFloatRecursive, lateFloatLoop⟩
  intro t z _ _
  exact lateFloatNative t z

def LateRoundCompleteReasonable : Prop := LateRoundComplete

theorem LateRoundCompleteReasonable_weaken :
    LateRoundComplete → LateRoundCompleteReasonable := by
  intro h
  apply h

private theorem middleUnaryBodyAudit : MiddleUnaryAudit := by
  intro E State A B Result ops parts z state
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    dsimp only [byteSwapComplex, positiveComplex, negativeComplex, negativeWrapComplex,
      MiddleObserveUnary, MiddleObserveParts]
    middle_observe_steps
    all_goals finish_middle_audit

private theorem middleUnaryRecursiveAudit : MiddleUnaryRecursiveAudit := by
  intro E State A Scalar Result ops dispatch parts z state
  have haudit := traceSuffix_audit (MiddleUnaryCompletePath "scalar" "construct") _ state
    (unaryRecursive_suffix "scalar" "construct" ops dispatch parts z)
  have htotal := unaryRecursive_no_new_divergence "scalar" "construct" ops dispatch parts z state
  exact ⟨⟨haudit, htotal⟩, ⟨haudit, htotal⟩, ⟨haudit, htotal⟩, ⟨haudit, htotal⟩⟩

private theorem middleUnaryRecursiveDivergence : MiddleUnaryRecursiveDivergence := by
  intro E State Scalar Result ops embed state
  have hnone := unaryRecursive_loop_none ops embed state
  simp [byteSwapComplexFull, positiveComplexFull, negativeComplexFull, negativeWrapComplexFull,
    lateRunRuntime_eq, hnone]


theorem MiddleUnaryCompleteReasonable_proven : MiddleUnaryCompleteReasonable :=
  ⟨middleUnaryBodyAudit, middleUnaryRecursiveAudit, middleUnaryRecursiveDivergence⟩

theorem MiddleUnaryComplete_proven : MiddleUnaryComplete :=
  MiddleUnaryCompleteReasonable_proven

private theorem traceConcat_inhabited {left right : List String → Prop}
    (hl : ∃ word, left word) (hr : ∃ word, right word) :
    ∃ word, traceConcat left right word := by
  obtain ⟨a, ha⟩ := hl
  obtain ⟨b, hb⟩ := hr
  exact ⟨a ++ b, a, b, rfl, ha, hb⟩

private theorem lateRoundBody : LateRoundAudit := by
  intro E State A Mode Keywords Rounded Result ops parts modeInfo keywordInfo z rr ri keywords state
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try unfold LateAudit
    unfold roundComplex
    dsimp only [LateObserveRound, LateObserveParts, LateObserved, LateObservedInfo,
      LateReturned, MiddleObserve]
    repeat' ((first | rw [lateCarryBindRun] | rw [lateCaptureRun]) <;> split)
  all_goals solve
  | simp only [LateFinalResult, and_true]; finish_middle_audit
  | simp [LateRoundArguments, MiddleOutcomeCheck, LateRoundInfo]

private def roundRuntimeOps {E State A Mode Keywords Rounded Result : Type}
    (ops : RoundOps (MiddleM E State) A Mode Keywords Rounded Result)
    (modeInfo : Mode → String) (keywordInfo : Keywords → String) :
    RoundOps (MiddleRuntime E (MiddleWorld E (State × Option Result)))
      A Mode Keywords Rounded Result where
  nearest := ops.nearest
  round := fun a mode keywords => MiddleToRuntime
    (LateObservedInfo "round" (fun _ => LateRoundInfo modeInfo keywordInfo mode keywords)
      (ops.round a mode keywords))
  construct := fun r i => MiddleToRuntime (LateReturned "construct" (ops.construct r i))

private theorem roundBody_eq {E W A Mode Keywords Rounded Result : Type}
    (ops : RoundOps (MiddleRuntime E W) A Mode Keywords Rounded Result)
    (dispatch : RoundRecursiveDispatch A Mode Keywords Rounded Result)
    (parts : ComponentOps (MiddleRuntime E W) A)
    (recur : Complex A → Mode → Mode → MiddleRuntime E W Result)
    (z : Complex A) (rr ri : Mode) (keywords : Keywords) :
    (do
      let real ← parts.real z
      let r : Rounded ← match dispatch.same real rr keywords with
        | some next => do
            let result ← recur next rr rr
            pure (dispatch.embed result)
        | none => ops.round real rr keywords
      let imag ← parts.imag z
      let i : Rounded ← match dispatch.same imag ri keywords with
        | some next => do
            let result ← recur next ri ri
            pure (dispatch.embed result)
        | none => ops.round imag ri keywords
      ops.construct r i) =
    (let leaf := fun value mode =>
      match dispatch.same value mode keywords with
      | some next => recur next mode mode >>= fun result => pure (dispatch.embed result)
      | none => ops.round value mode keywords
     parts.real z >>= fun real =>
      leaf real rr >>= fun r =>
      parts.imag z >>= fun imag =>
      leaf imag ri >>= fun i => ops.construct r i) := by
  apply congrArg (fun next => parts.real z >>= next)
  funext real
  have hright (r : Rounded) :
      (do
        let imag ← parts.imag z
        let i : Rounded ← match dispatch.same imag ri keywords with
          | some next => do
              let result ← recur next ri ri
              pure (dispatch.embed result)
          | none => ops.round imag ri keywords
        ops.construct r i) =
      (parts.imag z >>= fun imag =>
        (match dispatch.same imag ri keywords with
         | some next => recur next ri ri >>= fun result => pure (dispatch.embed result)
         | none => ops.round imag ri keywords) >>= fun i => ops.construct r i) := by
    apply congrArg (fun next => parts.imag z >>= next)
    funext imag
    cases hs : dispatch.same imag ri keywords <;> simp only [hs, bind_assoc]
  cases hs : dispatch.same real rr keywords <;> simp only [hs, bind_assoc, hright]

private theorem roundRecursiveSuffix {E State A Mode Keywords Rounded Result : Type}
    (ops : RoundOps (MiddleM E State) A Mode Keywords Rounded Result)
    (dispatch : RoundRecursiveDispatch A Mode Keywords Rounded Result)
    (parts : ComponentOps (MiddleM E State) A)
    (modeInfo : Mode → String) (keywordInfo : Keywords → String) (keywords : Keywords) :
    ∀ z rr ri, traceSuffix (MiddleUnaryCompletePath "round" "construct")
      (roundComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld E (State × Option Result)) Option) (ε := E))
        (roundRuntimeOps ops modeInfo keywordInfo) dispatch z rr ri keywords (LateRuntimeParts parts)) := by
  apply roundComplexFull.fixpoint_induct
    (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT (MiddleWorld E (State × Option Result)) Option) (ε := E))
    (motive := fun recursive => ∀ z rr ri,
      traceSuffix (MiddleUnaryCompletePath "round" "construct") (recursive z rr ri))
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : Complex A) (f : Mode → Mode → MiddleRuntime E (MiddleWorld E (State × Option Result)) Result) =>
        ∀ rr ri, traceSuffix (MiddleUnaryCompletePath "round" "construct") (f rr ri))
      (fun z => Lean.Order.admissible_pi_apply
        (P := fun (rr : Mode) (f : Mode → MiddleRuntime E (MiddleWorld E (State × Option Result)) Result) =>
          ∀ ri, traceSuffix (MiddleUnaryCompletePath "round" "construct") (f ri))
        (fun rr => Lean.Order.admissible_pi_apply
          (P := fun (ri : Mode) (f : MiddleRuntime E (MiddleWorld E (State × Option Result)) Result) =>
            traceSuffix (MiddleUnaryCompletePath "round" "construct") (f))
          (fun ri => traceSuffix_admissible _)))
  · intro recursive ih z rr ri
    let leaf := fun value mode =>
      match dispatch.same value mode keywords with
      | some next => do
          let result ← recursive next mode mode
          pure (dispatch.embed result)
      | none => (roundRuntimeOps ops modeInfo keywordInfo).round value mode keywords
    have hleaf : ∀ value mode, traceSuffix (unaryScalarPath "round" "construct")
        (leaf value mode) := by
      intro value mode
      dsimp only [leaf]
      cases hs : dispatch.same value mode keywords with
      | none =>
          apply traceSuffix_mono (fun labels h => ⟨.leaf, h⟩)
          exact traceSuffix_observe "round"
            (fun _ => LateRoundInfo modeInfo keywordInfo mode keywords)
            (LateCarry (ops.round value mode keywords))
      | some next =>
          exact traceSuffix_mono (unaryComplete_to_scalar "round" "construct")
            (traceSuffix_map _ (recursive next mode mode) dispatch.embed (ih next mode mode))
    let scalarPath := unaryScalarPath "round" "construct"
    let lastPath := traceConcat scalarPath (fun labels => labels = ["construct"])
    let imagPath := traceConcat (fun labels => labels = ["imag"]) lastPath
    let bodyPath := traceConcat scalarPath imagPath
    have hiLast : ∃ labels, lastPath labels :=
      traceConcat_inhabited (unaryScalarPath_nonempty "round" "construct") ⟨["construct"], rfl⟩
    have hiImag : ∃ labels, imagPath labels :=
      traceConcat_inhabited ⟨["imag"], rfl⟩ hiLast
    have hiBody : ∃ labels, bodyPath labels :=
      traceConcat_inhabited (unaryScalarPath_nonempty "round" "construct") hiImag
    have hbody : traceSuffix
        (traceConcat (fun labels => labels = ["real"]) bodyPath)
        (do
          let real ← (LateRuntimeParts parts).real z
          let r ← leaf real rr
          let imag ← (LateRuntimeParts parts).imag z
          let i ← leaf imag ri
          (roundRuntimeOps ops modeInfo keywordInfo).construct r i) := by
      apply traceSuffix_bind _ _ _ _
        (traceSuffix_observe "real" (fun _ => "") (LateCarry (parts.real z))) _ hiBody
      intro real
      apply traceSuffix_bind _ _ _ _ (hleaf real rr) _ hiImag
      intro r
      apply traceSuffix_bind _ _ _ _
        (traceSuffix_observe "imag" (fun _ => "") (LateCarry (parts.imag z))) _ hiLast
      intro imag
      exact traceSuffix_bind _ _ (leaf imag ri)
        ((roundRuntimeOps ops modeInfo keywordInfo).construct r) (hleaf imag ri)
        (fun i => traceSuffix_observe "construct" (fun _ => "") (LateCapture (ops.construct r i)))
        ⟨["construct"], rfl⟩
    dsimp only
    erw [roundBody_eq (roundRuntimeOps ops modeInfo keywordInfo) dispatch
      (LateRuntimeParts parts) recursive z rr ri keywords]
    apply traceSuffix_mono _ hbody
    intro labels hlabels
    obtain ⟨realWord, bodyWord, heq, hreal, hbodyWord⟩ := hlabels
    obtain ⟨leftWord, imagTail, hbodyEq, hleft, himagTail⟩ := hbodyWord
    obtain ⟨imagWord, lastWord, himagEq, himag, hlast⟩ := himagTail
    obtain ⟨rightWord, constructWord, hlastEq, hright, hconstruct⟩ := hlast
    obtain ⟨left, hleft⟩ := hleft
    obtain ⟨right, hright⟩ := hright
    refine ⟨left, right, ?_⟩
    simp only [heq, hreal, hbodyEq, hleft, himagEq, himag, hlastEq, hright,
      hconstruct, MiddleUnaryHistory, List.append_assoc]

private def receiptSuffix {E State A : Type} (valid : MiddleCall E State → Prop)
    (action : MiddleRuntime E (MiddleWorld E State) A) : Prop :=
  ∀ world result, action world = some result →
    ∃ suffix, result.2.2 = world.2 ++ suffix ∧ ∀ call ∈ suffix, valid call

private theorem receiptSuffixAdmissible {E State A : Type}
    (valid : MiddleCall E State → Prop) :
    Lean.Order.admissible (receiptSuffix (A := A) valid) := by
  exact Lean.Order.admissible_pi_apply
    (P := fun (world : MiddleWorld E State) (out : Option (Except E A × MiddleWorld E State)) =>
      ∀ result, out = some result →
        ∃ suffix, result.2.2 = world.2 ++ suffix ∧ ∀ call ∈ suffix, valid call)
    (fun _ => Lean.Order.admissible_pi _ (fun result => Lean.Order.Option.admissible_eq_some _ result))

private theorem receiptSuffixBind {E State A B : Type}
    (valid : MiddleCall E State → Prop)
    (action : MiddleRuntime E (MiddleWorld E State) A)
    (next : A → MiddleRuntime E (MiddleWorld E State) B)
    (ha : receiptSuffix valid action) (hn : ∀ value, receiptSuffix valid (next value)) :
    receiptSuffix valid (action >>= next) := by
  intro world result hrun
  rw [lateRuntimeBindRun] at hrun
  cases hfirst : action world with
  | none => simp [hfirst] at hrun
  | some first =>
      obtain ⟨xs, hxs, hx⟩ := ha world first hfirst
      obtain ⟨outcome, after⟩ := first
      cases outcome with
      | error error =>
          simp only [hfirst, Option.some.injEq] at hrun
          subst result
          exact ⟨xs, hxs, hx⟩
      | ok value =>
          simp only [hfirst] at hrun
          obtain ⟨ys, hys, hy⟩ := hn value after result hrun
          refine ⟨xs ++ ys, ?_, ?_⟩
          · change after.2 = world.2 ++ xs at hxs
            simpa only [hxs, List.append_assoc] using hys
          · intro call hm
            rcases List.mem_append.mp hm with hm | hm
            · exact hx call hm
            · exact hy call hm

private theorem receiptSuffixMap {E State A B : Type}
    (valid : MiddleCall E State → Prop)
    (action : MiddleRuntime E (MiddleWorld E State) A) (f : A → B)
    (h : receiptSuffix valid action) :
    receiptSuffix valid (do let value ← action; pure (f value)) := by
  intro world result hrun
  rw [lateRuntimeBindRun] at hrun
  cases ha : action world with
  | none => simp [ha] at hrun
  | some old =>
      obtain ⟨suffix, hhistory, hvalid⟩ := h world old ha
      obtain ⟨outcome, after⟩ := old
      cases outcome <;> simp only [ha, lateRuntimePureRun, Option.some.injEq] at hrun <;>
        subst result <;> exact ⟨suffix, hhistory, hvalid⟩

private theorem receiptSuffixObserve {E State A : Type}
    (valid : MiddleCall E State → Prop) (label : String) (info : A → String)
    (action : MiddleM E State A)
    (goodError : ∀ error final, valid ⟨label, some error, final, ""⟩)
    (goodValue : ∀ value final, valid ⟨label, none, final, info value⟩) :
    receiptSuffix valid (MiddleToRuntime (MiddleObserveInfo label info action)) := by
  intro world result hrun
  obtain ⟨state, prior⟩ := world
  rw [lateRuntimeObserveRun] at hrun
  cases ha : action.run state with
  | none => simp [ha] at hrun
  | some old =>
      cases old with
      | error pair =>
          obtain ⟨error, final⟩ := pair
          simp only [ha, Option.some.injEq] at hrun
          subst result
          exact ⟨[⟨label, some error, final, ""⟩], rfl, by simpa using goodError error final⟩
      | ok pair =>
          obtain ⟨value, final⟩ := pair
          simp only [ha, Option.some.injEq] at hrun
          subst result
          exact ⟨[⟨label, none, final, info value⟩], rfl, by simpa using goodValue value final⟩

private def roundReceiptGood {E State : Type} (keys : String → Prop)
    (call : MiddleCall E State) : Prop :=
  call.label = "round" → call.failure = none → keys call.detail

private theorem roundRecursiveReceipts {E State A Mode Keywords Rounded Result : Type}
    (ops : RoundOps (MiddleM E State) A Mode Keywords Rounded Result)
    (dispatch : RoundRecursiveDispatch A Mode Keywords Rounded Result)
    (parts : ComponentOps (MiddleM E State) A)
    (modeInfo : Mode → String) (keywordInfo : Keywords → String) (keywords : Keywords) :
    ∀ z rr ri keys,
      keys (LateRoundInfo modeInfo keywordInfo rr keywords) →
      keys (LateRoundInfo modeInfo keywordInfo ri keywords) →
      receiptSuffix (roundReceiptGood keys)
        (roundComplexFull
          (monotoneBind := Lean.Order.instMonoBindExceptT
            (m := StateT (MiddleWorld E (State × Option Result)) Option) (ε := E))
          (roundRuntimeOps ops modeInfo keywordInfo) dispatch z rr ri keywords (LateRuntimeParts parts)) := by
  apply roundComplexFull.fixpoint_induct
    (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT (MiddleWorld E (State × Option Result)) Option) (ε := E))
    (motive := fun recursive => ∀ z rr ri keys,
      keys (LateRoundInfo modeInfo keywordInfo rr keywords) →
      keys (LateRoundInfo modeInfo keywordInfo ri keywords) →
      receiptSuffix (roundReceiptGood keys) (recursive z rr ri))
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : Complex A) (f : Mode → Mode → MiddleRuntime E (MiddleWorld E (State × Option Result)) Result) =>
        ∀ rr ri, ∀ keys, keys (LateRoundInfo modeInfo keywordInfo rr keywords) → keys (LateRoundInfo modeInfo keywordInfo ri keywords) → receiptSuffix (roundReceiptGood keys) (f rr ri))
      (fun z => Lean.Order.admissible_pi_apply
        (P := fun (rr : Mode) (f : Mode → MiddleRuntime E (MiddleWorld E (State × Option Result)) Result) =>
          ∀ ri, ∀ keys, keys (LateRoundInfo modeInfo keywordInfo rr keywords) → keys (LateRoundInfo modeInfo keywordInfo ri keywords) → receiptSuffix (roundReceiptGood keys) (f ri))
        (fun rr => Lean.Order.admissible_pi_apply
          (P := fun (ri : Mode) (f : MiddleRuntime E (MiddleWorld E (State × Option Result)) Result) =>
            ∀ keys, keys (LateRoundInfo modeInfo keywordInfo rr keywords) → keys (LateRoundInfo modeInfo keywordInfo ri keywords) → receiptSuffix (roundReceiptGood keys) (f))
          (fun ri => Lean.Order.admissible_pi _ (fun keys => Lean.Order.admissible_pi _ (fun _ => Lean.Order.admissible_pi _ (fun _ => receiptSuffixAdmissible _))))))
  · intro recursive ih z rr ri keys hr hi
    let leaf := fun value mode =>
      match dispatch.same value mode keywords with
      | some next => do
          let result ← recursive next mode mode
          pure (dispatch.embed result)
      | none => (roundRuntimeOps ops modeInfo keywordInfo).round value mode keywords
    have hleaf : ∀ value mode, keys (LateRoundInfo modeInfo keywordInfo mode keywords) →
        receiptSuffix (roundReceiptGood keys) (leaf value mode) := by
      intro value mode hkey
      dsimp only [leaf]
      cases hs : dispatch.same value mode keywords with
      | none =>
          apply receiptSuffixObserve _ "round"
            (fun _ => LateRoundInfo modeInfo keywordInfo mode keywords)
            (LateCarry (ops.round value mode keywords))
          · intro error final
            simp [roundReceiptGood]
          · intro answer final
            exact fun _ _ => hkey
      | some next =>
          exact receiptSuffixMap _ (recursive next mode mode) dispatch.embed
            (ih next mode mode keys hkey hkey)
    dsimp only
    erw [roundBody_eq (roundRuntimeOps ops modeInfo keywordInfo) dispatch
      (LateRuntimeParts parts) recursive z rr ri keywords]
    refine receiptSuffixBind _ _ _ ?_ ?_
    · apply receiptSuffixObserve _ "real" (fun _ => "") (LateCarry (parts.real z))
      all_goals intro value final; simp [roundReceiptGood]
    · intro real
      apply receiptSuffixBind _ _ _ (hleaf real rr hr)
      intro r
      refine receiptSuffixBind _ _ _ ?_ ?_
      · apply receiptSuffixObserve _ "imag" (fun _ => "") (LateCarry (parts.imag z))
        all_goals intro value final; simp [roundReceiptGood]
      · intro imag
        apply receiptSuffixBind _ _ _ (hleaf imag ri hi)
        intro i
        apply receiptSuffixObserve _ "construct" (fun _ => "") (LateCapture (ops.construct r i))
        all_goals intro value final; simp [roundReceiptGood]

private theorem roundLeafCount (tree : MiddlePairCallTree) :
    ((MiddleUnaryHistory "round" "construct" tree).filter (fun label => label == "round")).length =
      LateLeafCount tree := by
  induction tree with
  | leaf => rfl
  | node left right hl hr =>
      simp [MiddleUnaryHistory, LateLeafCount, List.filter_append, hl, hr]

private theorem roundDetailsRepeat {E State : Type}
    (key : String) (history : List (MiddleCall E State))
    (h : ∀ call ∈ history, call.label = "round" → call.detail = key) :
    MiddleDetails "round" history =
      List.replicate ((MiddleLabels history).filter (fun label => label == "round")).length key := by
  induction history with
  | nil => rfl
  | cons call rest ih =>
      have hr : ∀ c ∈ rest, c.label = "round" → c.detail = key := by
        intro c hm
        exact h c (by simp [hm])
      by_cases hc : call.label = "round"
      · have hd := h call (by simp) hc
        simpa [MiddleDetails, MiddleLabels, hc, hd, List.replicate_succ] using
          congrArg (List.cons key) (ih hr)
      · simpa [MiddleDetails, MiddleLabels, hc] using ih hr

private theorem roundCancelAppend {A : Type} (prior xs ys : List A)
    (h : prior ++ xs = prior ++ ys) : xs = ys := by
  revert h
  induction prior with
  | nil => intro h; exact h
  | cons head tail ih =>
      intro h
      apply ih
      simpa only [List.cons_append, List.cons.injEq, true_and, eq_self] using h

private theorem roundSlotSuccess {E State A : Type}
    (key : String) (action : MiddleRuntime E (MiddleWorld E State) A)
    (ht : traceSuffix (unaryScalarPath "round" "construct") action)
    (hg : receiptSuffix (roundReceiptGood (fun detail => detail = key)) action)
    (world final : MiddleWorld E State) (value : A)
    (hrun : action world = some (.ok value, final)) :
    ∃ suffix tree, final.2 = world.2 ++ suffix ∧
      MiddleLabels suffix = MiddleUnaryHistory "round" "construct" tree ∧
      MiddleDetails "round" suffix = List.replicate (LateLeafCount tree) key := by
  obtain ⟨suffix, hhistory, ⟨tree, hlabels⟩, hsuccess, hstate⟩ := ht world _ hrun
  obtain ⟨suffix', hhistory', hgood⟩ := hg world _ hrun
  have heq : suffix = suffix' :=
    roundCancelAppend world.2 suffix suffix' (hhistory.symm.trans hhistory')
  subst suffix'
  refine ⟨suffix, tree, hhistory, hlabels, ?_⟩
  rw [roundDetailsRepeat key suffix (fun call hm hlabel => hgood call hm hlabel (hsuccess call hm)),
    hlabels, roundLeafCount]

private theorem runtimeBindSuccess {E State A B : Type}
    (action : MiddleRuntime E State A) (next : A → MiddleRuntime E State B)
    (world final : State) (value : B)
    (hrun : (action >>= next) world = some (.ok value, final)) :
    ∃ first after, action world = some (.ok first, after) ∧
      next first after = some (.ok value, final) := by
  rw [lateRuntimeBindRun] at hrun
  cases hfirst : action world with
  | none => simp [hfirst] at hrun
  | some result =>
      obtain ⟨outcome, after⟩ := result
      cases outcome with
      | error error => simp [hfirst] at hrun
      | ok first => exact ⟨first, after, rfl, by simpa only [hfirst] using hrun⟩

private theorem runtimeObserveHistory {E State A : Type}
    (label : String) (info : A → String) (action : MiddleM E State A)
    (world final : MiddleWorld E State) (value : A)
    (hrun : MiddleToRuntime (MiddleObserveInfo label info action) world =
      some (.ok value, final)) :
    final.2 = world.2 ++ [⟨label, none, final.1, info value⟩] := by
  obtain ⟨initial, prior⟩ := world
  rw [lateRuntimeObserveRun] at hrun
  cases hfirst : action.run initial with
  | none => simp [hfirst] at hrun
  | some result =>
      cases result with
      | error pair =>
          obtain ⟨error, after⟩ := pair
          simp [hfirst] at hrun
      | ok pair =>
          obtain ⟨actual, after⟩ := pair
          have heq : (some (Except.ok actual, (after, prior ++ [⟨label, none, after, info actual⟩])) :
              Option (Except E A × MiddleWorld E State)) = some (.ok value, final) := by
            simpa only [hfirst] using hrun
          cases heq
          rfl

private def roundLeaf {E State A Mode Keywords Rounded Result : Type}
    (ops : RoundOps (MiddleM E State) A Mode Keywords Rounded Result)
    (dispatch : RoundRecursiveDispatch A Mode Keywords Rounded Result)
    (parts : ComponentOps (MiddleM E State) A)
    (modeInfo : Mode → String) (keywordInfo : Keywords → String)
    (keywords : Keywords) (value : A) (mode : Mode) :
    MiddleRuntime E (MiddleWorld E (State × Option Result)) Rounded :=
  match dispatch.same value mode keywords with
  | none => (roundRuntimeOps ops modeInfo keywordInfo).round value mode keywords
  | some next => do
      let result ← roundComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld E (State × Option Result)) Option) (ε := E))
        (roundRuntimeOps ops modeInfo keywordInfo) dispatch next mode mode keywords (LateRuntimeParts parts)
      pure (dispatch.embed result)

private theorem roundLeafTrace {E State A Mode Keywords Rounded Result : Type}
    (ops : RoundOps (MiddleM E State) A Mode Keywords Rounded Result)
    (dispatch : RoundRecursiveDispatch A Mode Keywords Rounded Result)
    (parts : ComponentOps (MiddleM E State) A)
    (modeInfo : Mode → String) (keywordInfo : Keywords → String)
    (keywords : Keywords) (value : A) (mode : Mode) :
    traceSuffix (unaryScalarPath "round" "construct")
      (roundLeaf ops dispatch parts modeInfo keywordInfo keywords value mode) := by
  unfold roundLeaf
  cases h : dispatch.same value mode keywords with
  | none =>
      apply traceSuffix_mono (fun labels hlabels => ⟨.leaf, hlabels⟩)
      exact traceSuffix_observe "round"
        (fun _ => LateRoundInfo modeInfo keywordInfo mode keywords)
        (LateCarry (ops.round value mode keywords))
  | some next =>
      apply traceSuffix_mono (unaryComplete_to_scalar "round" "construct")
      apply traceSuffix_map
      exact roundRecursiveSuffix ops dispatch parts modeInfo keywordInfo keywords next mode mode

private theorem roundLeafReceipts {E State A Mode Keywords Rounded Result : Type}
    (ops : RoundOps (MiddleM E State) A Mode Keywords Rounded Result)
    (dispatch : RoundRecursiveDispatch A Mode Keywords Rounded Result)
    (parts : ComponentOps (MiddleM E State) A)
    (modeInfo : Mode → String) (keywordInfo : Keywords → String)
    (keywords : Keywords) (value : A) (mode : Mode) :
    receiptSuffix (roundReceiptGood (fun detail =>
      detail = LateRoundInfo modeInfo keywordInfo mode keywords))
      (roundLeaf ops dispatch parts modeInfo keywordInfo keywords value mode) := by
  unfold roundLeaf
  cases h : dispatch.same value mode keywords with
  | none =>
      apply receiptSuffixObserve _ "round"
        (fun _ => LateRoundInfo modeInfo keywordInfo mode keywords)
        (LateCarry (ops.round value mode keywords))
      · intro error final
        simp [roundReceiptGood]
      · intro answer final
        exact fun _ _ => rfl
  | some next =>
      apply receiptSuffixMap
      exact roundRecursiveReceipts ops dispatch parts modeInfo keywordInfo keywords next mode mode
        (fun detail => detail = LateRoundInfo modeInfo keywordInfo mode keywords) rfl rfl

private theorem roundRecursiveSuccess {E State A Mode Keywords Rounded Result : Type}
    (ops : RoundOps (MiddleM E State) A Mode Keywords Rounded Result)
    (dispatch : RoundRecursiveDispatch A Mode Keywords Rounded Result)
    (parts : ComponentOps (MiddleM E State) A)
    (modeInfo : Mode → String) (keywordInfo : Keywords → String)
    (keywords : Keywords) (z : Complex A) (rr ri : Mode) (state : State)
    (result : Result) (final : MiddleWorld E (State × Option Result))
    (hrun : roundComplexFull
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT (MiddleWorld E (State × Option Result)) Option) (ε := E))
      (roundRuntimeOps ops modeInfo keywordInfo) dispatch z rr ri keywords (LateRuntimeParts parts)
        ((state, none), []) = some (.ok result, final)) :
    ∃ left right,
      MiddleLabels final.2 = MiddleUnaryHistory "round" "construct" (.node left right) ∧
      MiddleDetails "round" final.2 =
        List.replicate (LateLeafCount left) (LateRoundInfo modeInfo keywordInfo rr keywords) ++
        List.replicate (LateLeafCount right) (LateRoundInfo modeInfo keywordInfo ri keywords) := by
  letI : Lean.Order.MonoBind (MiddleRuntime E (MiddleWorld E (State × Option Result))) :=
    Lean.Order.instMonoBindExceptT (m := StateT _ Option) (ε := E)
  rw [roundComplexFull.eq_def] at hrun
  erw [roundBody_eq (roundRuntimeOps ops modeInfo keywordInfo) dispatch (LateRuntimeParts parts)
    (fun z rr ri => roundComplexFull (roundRuntimeOps ops modeInfo keywordInfo)
      dispatch z rr ri keywords (LateRuntimeParts parts)) z rr ri keywords] at hrun
  obtain ⟨real, w1, hreal, hrest⟩ := runtimeBindSuccess _ _ _ _ _ hrun
  obtain ⟨r, w2, hr, hrest⟩ := runtimeBindSuccess _ _ _ _ _ hrest
  obtain ⟨imag, w3, himag, hrest⟩ := runtimeBindSuccess _ _ _ _ _ hrest
  obtain ⟨i, w4, hi, hconstruct⟩ := runtimeBindSuccess _ _ _ _ _ hrest
  have hrealHistory := runtimeObserveHistory "real" (fun _ => "")
    (LateCarry (parts.real z)) ((state, none), []) w1 real hreal
  have himagHistory := runtimeObserveHistory "imag" (fun _ => "")
    (LateCarry (parts.imag z)) w2 w3 imag himag
  have hconstructHistory := runtimeObserveHistory "construct" (fun _ => "")
    (LateCapture (ops.construct r i)) w4 final result hconstruct
  obtain ⟨leftHistory, left, hleftHistory, hleftLabels, hleftDetails⟩ :=
    roundSlotSuccess (LateRoundInfo modeInfo keywordInfo rr keywords) _
      (roundLeafTrace ops dispatch parts modeInfo keywordInfo keywords real rr)
      (roundLeafReceipts ops dispatch parts modeInfo keywordInfo keywords real rr) w1 w2 r
      (by cases hs : dispatch.same real rr keywords <;> simpa only [roundLeaf, hs] using hr)
  obtain ⟨rightHistory, right, hrightHistory, hrightLabels, hrightDetails⟩ :=
    roundSlotSuccess (LateRoundInfo modeInfo keywordInfo ri keywords) _
      (roundLeafTrace ops dispatch parts modeInfo keywordInfo keywords imag ri)
      (roundLeafReceipts ops dispatch parts modeInfo keywordInfo keywords imag ri) w3 w4 i
      (by cases hs : dispatch.same imag ri keywords <;> simpa only [roundLeaf, hs] using hi)
  rw [hrightHistory, himagHistory, hleftHistory, hrealHistory] at hconstructHistory
  refine ⟨left, right, ?_, ?_⟩
  · simp only [MiddleLabels] at hleftLabels hrightLabels
    simp [hconstructHistory, MiddleLabels, hleftLabels, hrightLabels, MiddleUnaryHistory,
      List.append_assoc]
  · simp only [MiddleDetails] at hleftDetails hrightDetails
    simp [hconstructHistory, MiddleDetails, hleftDetails, hrightDetails, List.filter_append,
      List.append_assoc]

private theorem roundRecursiveArguments {E State A Mode Keywords Rounded Result : Type}
    (ops : RoundOps (MiddleM E State) A Mode Keywords Rounded Result)
    (dispatch : RoundRecursiveDispatch A Mode Keywords Rounded Result)
    (parts : ComponentOps (MiddleM E State) A)
    (modeInfo : Mode → String) (keywordInfo : Keywords → String)
    (keywords : Keywords) (z : Complex A) (rr ri : Mode) (state : State) :
    LateRecursiveRoundArguments modeInfo keywordInfo rr ri keywords
      (MiddleRunRuntime
        (roundComplexFull
          (monotoneBind := Lean.Order.instMonoBindExceptT
            (m := StateT (MiddleWorld E (State × Option Result)) Option) (ε := E))
          (roundRuntimeOps ops modeInfo keywordInfo) dispatch z rr ri keywords (LateRuntimeParts parts))
        ((state, none), [])) := by
  cases hrun : roundComplexFull
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT (MiddleWorld E (State × Option Result)) Option) (ε := E))
      (roundRuntimeOps ops modeInfo keywordInfo) dispatch z rr ri keywords (LateRuntimeParts parts)
      ((state, none), []) with
  | none => simp [lateRunRuntime_eq, hrun, LateRecursiveRoundArguments]
  | some answer =>
      obtain ⟨outcome, final⟩ := answer
      cases outcome with
      | ok result =>
          simpa only [lateRunRuntime_eq, hrun, LateRecursiveRoundArguments] using
            roundRecursiveSuccess ops dispatch parts modeInfo keywordInfo keywords z rr ri state
              result final hrun
      | error error =>
          let keys := fun detail => detail = LateRoundInfo modeInfo keywordInfo rr keywords ∨
            detail = LateRoundInfo modeInfo keywordInfo ri keywords
          obtain ⟨suffix, hhistory, hgood⟩ :=
            roundRecursiveReceipts ops dispatch parts modeInfo keywordInfo keywords z rr ri keys
              (Or.inl rfl) (Or.inr rfl) ((state, none), []) _ hrun
          change final.2 = [] ++ suffix at hhistory
          simpa [lateRunRuntime_eq, hrun, LateRecursiveRoundArguments, hhistory,
            roundReceiptGood, keys] using hgood

private theorem roundRecursiveFinal {E State A Mode Keywords Rounded Result : Type}
    (ops : RoundOps (MiddleM E State) A Mode Keywords Rounded Result)
    (dispatch : RoundRecursiveDispatch A Mode Keywords Rounded Result)
    (parts : ComponentOps (MiddleM E State) A)
    (modeInfo : Mode → String) (keywordInfo : Keywords → String)
    (keywords : Keywords) (z : Complex A) (rr ri : Mode)
    (world : MiddleWorld E (State × Option Result)) :
    LateFinalResult
      (MiddleRunRuntime
        (roundComplexFull
          (monotoneBind := Lean.Order.instMonoBindExceptT
            (m := StateT (MiddleWorld E (State × Option Result)) Option) (ε := E))
          (roundRuntimeOps ops modeInfo keywordInfo) dispatch z rr ri keywords (LateRuntimeParts parts))
        world) := by
  letI : Lean.Order.MonoBind (MiddleRuntime E (MiddleWorld E (State × Option Result))) :=
    Lean.Order.instMonoBindExceptT (m := StateT _ Option) (ε := E)
  rw [roundComplexFull.eq_def]
  erw [roundBody_eq (roundRuntimeOps ops modeInfo keywordInfo) dispatch (LateRuntimeParts parts)
    (fun z rr ri => roundComplexFull (roundRuntimeOps ops modeInfo keywordInfo)
      dispatch z rr ri keywords (LateRuntimeParts parts)) z rr ri keywords]
  apply lateFinalBind
  intro real world
  apply lateFinalBind
  intro r world
  apply lateFinalBind
  intro imag world
  apply lateFinalBind
  intro i world
  exact lateFinalCaptured "construct" (ops.construct r i) world

private theorem runtimeTotalObserveInfo {E State A : Type}
    (label : String) (info : A → String) (action : MiddleM E State A)
    (h : MiddleTotal action) :
    runtimeTotal (MiddleToRuntime (MiddleObserveInfo label info action)) := by
  rintro ⟨state, prior⟩
  obtain ⟨outcome, hrun⟩ := h state
  cases outcome with
  | error pair =>
      obtain ⟨error, after⟩ := pair
      exact ⟨(.error error, (after, prior ++ [⟨label, some error, after, ""⟩])),
        by simp only [lateRuntimeObserveRun, hrun]⟩
  | ok pair =>
      obtain ⟨value, after⟩ := pair
      exact ⟨(.ok value, (after, prior ++ [⟨label, none, after, info value⟩])),
        by simp only [lateRuntimeObserveRun, hrun]⟩

private theorem roundRecursiveTotal {E State A Mode Keywords Rounded Result : Type}
    (ops : RoundOps (MiddleM E State) A Mode Keywords Rounded Result)
    (dispatch : RoundRecursiveDispatch A Mode Keywords Rounded Result)
    (parts : ComponentOps (MiddleM E State) A)
    (modeInfo : Mode → String) (keywordInfo : Keywords → String)
    (keywords : Keywords) (z : Complex A) (rr ri : Mode)
    (hdispatch : ∀ a mode kw, dispatch.same a mode kw = none)
    (hparts : MiddlePartsTotal parts)
    (hround : ∀ a mode kw, MiddleTotal (ops.round a mode kw))
    (hconstruct : ∀ r i, MiddleTotal (ops.construct r i)) :
    runtimeTotal
      (roundComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld E (State × Option Result)) Option) (ε := E))
        (roundRuntimeOps ops modeInfo keywordInfo) dispatch z rr ri keywords (LateRuntimeParts parts)) := by
  letI : Lean.Order.MonoBind (MiddleRuntime E (MiddleWorld E (State × Option Result))) :=
    Lean.Order.instMonoBindExceptT (m := StateT _ Option) (ε := E)
  rw [roundComplexFull.eq_def]
  simp only [hdispatch]
  apply runtimeTotal_bind _ _
    (runtimeTotal_observe "real" (LateCarry (parts.real z)) (lateCarryTotal _ (hparts.1 z)))
  intro real
  apply runtimeTotal_bind _ _
    (runtimeTotalObserveInfo "round" (fun _ => LateRoundInfo modeInfo keywordInfo rr keywords)
      (LateCarry (ops.round real rr keywords)) (lateCarryTotal _ (hround real rr keywords)))
  intro r
  apply runtimeTotal_bind _ _
    (runtimeTotal_observe "imag" (LateCarry (parts.imag z)) (lateCarryTotal _ (hparts.2 z)))
  intro imag
  apply runtimeTotal_bind _ _
    (runtimeTotalObserveInfo "round" (fun _ => LateRoundInfo modeInfo keywordInfo ri keywords)
      (LateCarry (ops.round imag ri keywords)) (lateCarryTotal _ (hround imag ri keywords)))
  intro i
  exact runtimeTotal_observe "construct" (LateCapture (ops.construct r i))
    (lateCaptureTotal _ (hconstruct r i))

private theorem roundRecursiveNoDivergence {E State A Mode Keywords Rounded Result : Type}
    (ops : RoundOps (MiddleM E State) A Mode Keywords Rounded Result)
    (dispatch : RoundRecursiveDispatch A Mode Keywords Rounded Result)
    (parts : ComponentOps (MiddleM E State) A)
    (modeInfo : Mode → String) (keywordInfo : Keywords → String)
    (keywords : Keywords) (z : Complex A) (rr ri : Mode) (state : State) :
    MiddleNoNewDivergence
      ((∀ a mode kw, dispatch.same a mode kw = none) ∧ MiddlePartsTotal parts ∧
        (∀ a mode kw, MiddleTotal (ops.round a mode kw)) ∧
        (∀ r i, MiddleTotal (ops.construct r i)))
      (MiddleRunRuntime
        (roundComplexFull
          (monotoneBind := Lean.Order.instMonoBindExceptT
            (m := StateT (MiddleWorld E (State × Option Result)) Option) (ε := E))
          (roundRuntimeOps ops modeInfo keywordInfo) dispatch z rr ri keywords (LateRuntimeParts parts))
        ((state, none), [])) := by
  intro hnone hfinite
  obtain ⟨outcome, hsome⟩ := roundRecursiveTotal ops dispatch parts modeInfo keywordInfo keywords
    z rr ri hfinite.1 hfinite.2.1 hfinite.2.2.1 hfinite.2.2.2 ((state, none), [])
  obtain ⟨outcome, world⟩ := outcome
  cases outcome <;> simp [lateRunRuntime_eq, hsome] at hnone

private theorem roundRecursiveAudit : LateRoundRecursiveAudit := by
  intro E State A Mode Keywords Rounded Result ops dispatch parts modeInfo keywordInfo
    z rr ri keywords state
  have hcheck : ∀ leftMode rightMode,
      MiddleAudit (MiddleUnaryCompletePath "round" "construct") MiddleNoLocalError (state, none)
        (MiddleRunRuntime
          (roundComplexFull
            (monotoneBind := Lean.Order.instMonoBindExceptT
              (m := StateT (MiddleWorld E (State × Option Result)) Option) (ε := E))
            (roundRuntimeOps ops modeInfo keywordInfo) dispatch z leftMode rightMode keywords
            (LateRuntimeParts parts)) ((state, none), [])) ∧
      LateFinalResult
        (MiddleRunRuntime
          (roundComplexFull
            (monotoneBind := Lean.Order.instMonoBindExceptT
              (m := StateT (MiddleWorld E (State × Option Result)) Option) (ε := E))
            (roundRuntimeOps ops modeInfo keywordInfo) dispatch z leftMode rightMode keywords
            (LateRuntimeParts parts)) ((state, none), [])) ∧
      MiddleNoNewDivergence
        ((∀ a mode kw, dispatch.same a mode kw = none) ∧ MiddlePartsTotal parts ∧
          (∀ a mode kw, MiddleTotal (ops.round a mode kw)) ∧
          (∀ r i, MiddleTotal (ops.construct r i)))
        (MiddleRunRuntime
          (roundComplexFull
            (monotoneBind := Lean.Order.instMonoBindExceptT
              (m := StateT (MiddleWorld E (State × Option Result)) Option) (ε := E))
            (roundRuntimeOps ops modeInfo keywordInfo) dispatch z leftMode rightMode keywords
            (LateRuntimeParts parts)) ((state, none), [])) := by
    intro leftMode rightMode
    exact ⟨traceSuffix_audit _ _ (state, none)
        (roundRecursiveSuffix ops dispatch parts modeInfo keywordInfo keywords z leftMode rightMode),
      roundRecursiveFinal ops dispatch parts modeInfo keywordInfo keywords z leftMode rightMode
        ((state, none), []),
      roundRecursiveNoDivergence ops dispatch parts modeInfo keywordInfo keywords z leftMode rightMode state⟩
  exact ⟨hcheck rr ri,
    roundRecursiveArguments ops dispatch parts modeInfo keywordInfo keywords z rr ri state,
    hcheck rr rr,
    roundRecursiveArguments ops dispatch parts modeInfo keywordInfo keywords z rr rr state,
    hcheck ops.nearest ops.nearest,
    roundRecursiveArguments ops dispatch parts modeInfo keywordInfo keywords z ops.nearest ops.nearest state⟩

private theorem roundRecursiveLoop : LateRoundRecursiveDivergence := by
  intro E State Mode Keywords Rounded Result ops embed rr ri keywords state
  have hbad : ∀ z rmode imode, z = MiddleLoopValue → ∀ state result,
      roundComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := E))
        ops { same := fun value _ _ => MiddleDecodeComplex value, embed := embed }
        z rmode imode keywords MiddleLoopParts state = some result → False := by
    apply roundComplexFull.fixpoint_induct
      (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := E))
      (motive := fun recursive => ∀ z rmode imode, z = MiddleLoopValue →
        ∀ initial result, recursive z rmode imode initial = some result → False)
    · exact Lean.Order.admissible_pi_apply
        (P := fun (z : Complex MiddleRecursiveValue) (f : Mode → Mode → MiddleRuntime E (State) Result) =>
          ∀ rr ri, z = MiddleLoopValue → ∀ initial result, (f rr ri) initial = some result → False)
        (fun z => Lean.Order.admissible_pi_apply
          (P := fun (rr : Mode) (f : Mode → MiddleRuntime E (State) Result) =>
            ∀ ri, z = MiddleLoopValue → ∀ initial result, (f ri) initial = some result → False)
          (fun rr => Lean.Order.admissible_pi_apply
            (P := fun (ri : Mode) (f : MiddleRuntime E (State) Result) =>
              z = MiddleLoopValue → ∀ initial result, (f) initial = some result → False)
            (fun ri => Lean.Order.admissible_pi _ (fun _ =>
              Lean.Order.admissible_pi_apply
                (P := fun (_ : State) (out : Option (Except E Result × State)) =>
                  ∀ result, out = some result → False)
                (fun _ => Lean.Order.admissible_pi _ (fun result =>
                  Lean.Order.Option.admissible_eq_some False result))))))
    · intro recursive ih z rmode imode hz initial result hrun
      subst z
      cases hrecursive : recursive MiddleLoopValue rmode rmode initial with
      | none =>
          dsimp only at hrun
          simp [lateRuntimeBindRun, lateRuntimePureRun, MiddleLoopParts, MiddleLoopValue,
            MiddleDecodeComplex, show recursive ⟨.realAtom, .realAtom⟩ rmode rmode initial = none from hrecursive] at hrun
      | some result => exact ih MiddleLoopValue rmode rmode rfl initial result hrecursive
  cases hrun : roundComplexFull
      (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := E))
      ops { same := fun value _ _ => MiddleDecodeComplex value, embed := embed }
      MiddleLoopValue rr ri keywords MiddleLoopParts state with
  | none => simp [lateRunRuntime_eq, hrun]
  | some result => exact False.elim (hbad MiddleLoopValue rr ri rfl state result hrun)

theorem LateRoundCompleteReasonable_proven : LateRoundCompleteReasonable :=
  ⟨lateRoundBody, roundRecursiveAudit, roundRecursiveLoop⟩


theorem LateRoundComplete_proven : LateRoundComplete :=
  LateRoundCompleteReasonable_proven
end JuliaLean.Proofs.base.complex.Models2Group9
