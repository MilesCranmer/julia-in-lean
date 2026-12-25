import JuliaLean.Proofs.base.complex.evaluation.field_destructuring
import JuliaLean.Proofs.base.complex.evaluation.exponential
import JuliaLean.Proofs.base.complex.evaluation.exp_log_bases

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.base.complex JuliaLean.base.complex.Models2Group9

structure ArcSineReceipt (E Ref A V State : Type) where
  call : ArcSineCall A V
  outcome : Except (Error E) V
  before : FieldHeap Ref V × State
  after : FieldHeap Ref V × State

abbrev ArcSineWorld (E Ref A V State : Type) :=
  State × List (ArcSineReceipt E Ref A V State)

/-- Instrument actual selected calls without exposing observation history to
them; native field reads and callees continue to share the actual heap. -/
def arcSineObservedOps {E Ref A V State : Type}
    (ops : ArcSineOps (FieldM E Ref V State) A V) :
    ArcSineOps (FieldM E Ref V (ArcSineWorld E Ref A V State)) A V where
  boolValue := ops.boolValue
  selected := fun call heap (state, history) =>
    match (ops.selected call).run heap state with
    | none => none
    | some ((outcome, nextHeap), nextState) =>
        let receipt : ArcSineReceipt E Ref A V State :=
          { call, outcome, before := (heap, state), after := (nextHeap, nextState) }
        some ((outcome, nextHeap), (nextState, history ++ [receipt]))

def ArcSineBaseLabel {A V : Type} : ArcSineCall A V → String
  | .reim _ => "reim"
  | .indexedFirst _ _ => "iterate1"
  | .indexedNext _ _ _ => "iterate2"
  | .isinf _ => "inf"
  | .isnan _ => "nan"
  | .isfinite _ => "finite"
  | .equalInt _ _ => "equal"
  | .notOther _ => "not"
  | .oftypePi _ => "pi"
  | .oftypeFloat _ _ => "oftypeFloat"
  | .divideInt _ _ => "divideInt"
  | .sign _ => "sign"
  | .copysign _ _ => "copysign"
  | .multiply _ _ => "multiply"
  | .subtractOriginal _ _ => "subtract"
  | .addOriginal _ _ => "add"
  | .squareRoot _ => "sqrt"
  | .conjugate _ => "conj"
  | .real _ => "real"
  | .imag _ => "imag"
  | .imagOriginal _ => "imagOriginal"
  | .atan _ _ => "atan"
  | .asinh _ => "asinh"
  | .construct _ _ => "construct"

def ArcSineIsTest {A V : Type} : ArcSineCall A V → Bool
  | .isinf _ | .isnan _ | .isfinite _ | .equalInt _ _ | .notOther _ => true
  | _ => false

def ArcSineLabel {E Ref A V State : Type} (boolValue : V → Option Bool)
    (receipt : ArcSineReceipt E Ref A V State) : String :=
  let label := ArcSineBaseLabel receipt.call
  if ArcSineIsTest receipt.call then
    match receipt.outcome with
    | .error _ => label ++ ":failed"
    | .ok value => match boolValue value with
      | some true => label ++ ":T"
      | some false => label ++ ":F"
      | none => label ++ ":other"
  else label

def ArcSineEraseTest : String → String
  | "inf:T" | "inf:F" | "inf:other" => "inf"
  | "nan:T" | "nan:F" | "nan:other" => "nan"
  | "finite:T" | "finite:F" | "finite:other" => "finite"
  | "equal:T" | "equal:F" | "equal:other" => "equal"
  | "not:T" | "not:F" | "not:other" => "not"
  | label => label

/-- A finite language of legal source call histories, with actual observed
Bool results selecting the early-return and real-coordinate paths.  It only
constrains calls and control flow; no expected numerical implementation or
callee correctness law is supplied. -/
def ArcSineCompleteWord (word : List String) : Prop :=
  let opening := ["reim", "iterate1", "iterate2"]
  let imaginary := ["subtract", "conj", "sqrt", "add", "sqrt", "multiply",
    "imag", "imagOriginal", "copysign", "asinh", "construct"]
  word = opening ++ ["inf:T", "inf:T", "pi", "divideInt", "copysign", "construct"] ∨
  ∃ firstCheck : List String,
    (firstCheck = ["inf:F"] ∨ firstCheck = ["inf:T", "inf:F"]) ∧
    (word = opening ++ firstCheck ++ ["nan:T", "inf:T", "oftypeFloat", "construct"] ∨
      ∃ secondCheck realPart : List String,
        (secondCheck = ["nan:F"] ∨ secondCheck = ["nan:T", "inf:F"]) ∧
        (realPart = ["equal:T"] ∨
          (∃ test, (test = ["finite:F"] ∨ test = ["finite:other", "not:T"]) ∧
            realPart = ["equal:F"] ++ test ++ ["pi", "divideInt", "sign", "multiply"]) ∨
          (∃ test, (test = ["finite:T"] ∨ test = ["finite:other", "not:F"]) ∧
            realPart = ["equal:F"] ++ test ++
              ["subtract", "sqrt", "add", "sqrt", "multiply", "real", "atan"])) ∧
        word = opening ++ firstCheck ++ secondCheck ++ realPart ++ imaginary)

/-- Native iteration and arithmetic literals retain their actual Julia types
and source values.  Repeated calls using the original argument retain exactly
that argument; in particular imag(z) is not replaced by the earlier reim result.
The two divide sites are independently separated by their surrounding calls. -/
def ArcSineArguments {E Ref A V State : Type} (z : Complex A)
    (history : List (ArcSineReceipt E Ref A V State)) : Prop :=
  (∀ receipt ∈ history, match receipt.call with
    | .reim original | .imagOriginal original => original = z
    | .subtractOriginal literal original | .addOriginal literal original =>
        original = z ∧ literal = JInt.lit .i64 1
    | .indexedFirst _ index => index = JInt.lit .i64 1
    | .indexedNext _ index _ => index = JInt.lit .i64 2
    | .equalInt _ literal => literal = JInt.lit .i64 0
    | .oftypeFloat _ literal => literal = JuliaLean.Float.F64.inf false
    | .divideInt _ literal => literal = JInt.lit .i64 2 ∨ literal = JInt.lit .i64 4
    | _ => True) ∧
  (∀ before call after, history = before ++ [call] ++ after →
    match call.call with
    | .divideInt _ literal =>
        (literal = JInt.lit .i64 4 →
          (before.map (fun receipt => ArcSineBaseLabel receipt.call)).count "nan" = 0) ∧
        (literal = JInt.lit .i64 2 →
          (before.map (fun receipt => ArcSineBaseLabel receipt.call)).count "equal" = 1)
    | _ => True)

def ArcSineStateChain {E Ref A V State : Type}
    (initial final : FieldHeap Ref V × State) : List (ArcSineReceipt E Ref A V State) → Prop
  | [] => final = initial
  | receipt :: rest => receipt.before = initial ∧ ArcSineStateChain receipt.after final rest

/-- Only primitive field failures or an actual failed Bool assertion can be
introduced by this finite caller; selected errors retain their exact identity. -/
def ArcSineLocalError {E Ref A V State : Type} (boolValue : V → Option Bool)
    (error : Error E) (last : ArcSineReceipt E Ref A V State) : Prop :=
  match last.call with
  | .indexedFirst _ _ | .indexedNext _ _ _ => FieldLocalError error
  | .isinf _ | .isnan _ | .equalInt _ _ | .notOther _ =>
      error = .typeError "if" ∧ ∃ value, last.outcome = .ok value ∧ boolValue value = none
  | _ => False

/-- Full-domain independent branch/effect/error/result invariant.  Actual
predicate results gate the permitted successful history; failures retain their
post-call heap and stop at the first error or exact native throw site.  The
final return must be the actual constructor result.  Every selected target is
unrestricted, including all custom reim and indexed_iterate behavior.
Invariant: base/complex.jl:949-961. -/
def ArcSineCompleteEffects : Prop :=
  ∀ (E Ref A V State : Type) (view : V → FieldDescriptor Ref V)
      (ops : ArcSineOps (FieldM E Ref V State) A V) (z : Complex A)
      (heap : FieldHeap Ref V) (state : State),
    (match (arcSineComplex (E := E) view (arcSineObservedOps ops) z).run heap (state, []) with
      | none => True
      | some ((outcome, finalHeap), (finalState, history)) =>
          ArcSineStateChain (heap, state) (finalHeap, finalState) history ∧
          ArcSineArguments z history ∧
          match outcome with
          | .ok value =>
              ArcSineCompleteWord (history.map (ArcSineLabel ops.boolValue)) ∧
              (∀ receipt ∈ history, ∃ result, receipt.outcome = .ok result) ∧
              ∃ real imag last, history.getLast? = some last ∧
                last.call = .construct real imag ∧ last.outcome = .ok value
          | .error error =>
              (∃ word suffix, ArcSineCompleteWord word ∧
                history.map (fun receipt => ArcSineBaseLabel receipt.call) ++ suffix =
                  word.map ArcSineEraseTest) ∧
              ∃ earlier last, history = earlier ++ [last] ∧
                (∀ receipt ∈ earlier, ∃ result, receipt.outcome = .ok result) ∧
                (last.outcome = .error error ∨
                  (∃ result, last.outcome = .ok result ∧ ArcSineLocalError ops.boolValue error last))) ∧
    ((∀ call h s, (ops.selected call).run h s ≠ none) →
      (arcSineComplex (E := E) view ops z).run heap state ≠ none)

end JuliaLean.Proofs.base.complex.Models2Group9


namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.Float JuliaLean.base.complex
open JuliaLean.base.complex.Models2Group9

/-- Observer-only native zero classification uses the installed IEEE zero/sign
queries.  It is independent of identicalFloat64's bit-equality implementation. -/
inductive AcosZeroClass where
  | positive
  | negative
  | other
  deriving DecidableEq

def AcosClassifyZero {V : Type} (asFloat64 : V → Option F64) (value : V) : AcosZeroClass :=
  match asFloat64 value with
  | none => .other
  | some actual =>
      if F64.iszero actual then if F64.signbit actual then .negative else .positive
      else .other

def AcosNaNLabel : AcosZeroClass → String
  | .positive => "isnanPositiveZero"
  | .negative => "isnanNegativeZero"
  | .other => "isnanOther"

/-- The isnan receipt records both its actual predicate result and an independent
classification of its argument's native type and sign.  Thus later identity
branch gates cannot silently treat Float32 zero as Float64 zero. -/
def AcosObserve {E Ref V State : Type}
    (ops : ArccosineOps (ReopenedBase E Ref V State) V) :
    ArccosineOps (ReopenedObserved E Ref V State) V where
  floatValue := fun z => LateObserved "float" (ops.floatValue z)
  reim := fun z => LateObserved "reim" (ops.reim z)
  iteration := ReopenedObserveIteration ops.iteration
  isnan := fun value => LateObservedInfo
    (AcosNaNLabel (AcosClassifyZero ops.asFloat64 value)) MiddlePredicateInfo (ops.isnan value)
  isinf := fun value => LateObservedInfo "isinf" MiddlePredicateInfo (ops.isinf value)
  equalSame := fun a b => LateObservedInfo "equalSame" MiddlePredicateInfo (ops.equalSame a b)
  equalZero := fun value literal => LateObservedInfo
    (if literal.val = 0 then "equalZero" else "badZeroLiteral") MiddlePredicateInfo
    (ops.equalZero value literal)
  equalFloat := fun value literal => LateObservedInfo (ExpFloatLabel literal)
    MiddlePredicateInfo (ops.equalFloat value literal)
  asFloat64 := ops.asFloat64
  negate := fun value => LateObserved "negate" (ops.negate value)
  abs := fun value => LateObserved "abs" (ops.abs value)
  oftypePi := fun value => LateObserved "oftypePi" (ops.oftypePi value)
  divideInt := fun value literal => LateObserved
    (if literal.val = 2 then "divideTwo" else if literal.val = 4 then "divideFour" else "badDivisor")
    (ops.divideInt value literal)
  subtractFromOne := fun literal value => LateObserved
    (if literal.val = 1 then "oneMinus" else "badOneLiteral") (ops.subtractFromOne literal value)
  addToOne := fun literal value => LateObserved
    (if literal.val = 1 then "onePlus" else "badOneLiteral") (ops.addToOne literal value)
  sqrt := fun value => LateObserved "sqrt" (ops.sqrt value)
  real := fun value => LateObserved "real" (ops.real value)
  atan := fun a b => LateObserved "atan" (ops.atan a b)
  multiplyInt := fun literal value => LateObserved
    (if literal.val = 2 then "multiplyTwo" else "badMultiplier") (ops.multiplyInt literal value)
  conjugate := fun value => LateObserved "conj" (ops.conjugate value)
  multiply := fun a b => LateObserved "multiply" (ops.multiply a b)
  imag := fun value => LateObserved "imag" (ops.imag value)
  inverseHyperbolicSine := fun value => LateObserved "asinh" (ops.inverseHyperbolicSine value)
  sign := fun value => LateObserved "sign" (ops.sign value)
  subtract := fun a b => LateObserved "subtract" (ops.subtract a b)
  construct := fun a b => LateReturned "construct" (ops.construct a b)

/-- The two independently observable ways the scalar equality chain fails. -/
inductive AcosZeroFailure where
  | different
  | sameNonzero

def AcosFailedZeroTokens : AcosZeroFailure → List ExpToken
  | .different => [("equalSame", "false")]
  | .sameNonzero => [("equalSame", "true"), ("equalZero", "false")]

def AcosEntry : List ExpToken := ExpOrdinary ["float", "reim"] ++ ExpIteration

def AcosNonNaNEntry (real imag : AcosZeroClass) : List ExpToken :=
  AcosEntry ++ [(AcosNaNLabel real, "false"), (AcosNaNLabel imag, "false")]

/-- A normal-return branch witness records predicate decisions and actual
native zero classes.  No numerical result or callee-correctness law is supplied. -/
inductive AcosTrace where
  | nanReal (real : AcosZeroClass) (imagInfinite : Bool)
  | nanImagInfinite (real imag : AcosZeroClass)
  | nanImagZero (real imag : AcosZeroClass)
  | nanImagOther (real imag : AcosZeroClass)
  | bothZero (real imag : AcosZeroClass)
  | positiveInfinite (real : AcosZeroClass) (failedZero : AcosZeroFailure)
  | negativeInfinite (real : AcosZeroClass) (failedZero : AcosZeroFailure) (positiveEquality : Bool)
  | regular (real imag : AcosZeroClass) (failedZero : AcosZeroFailure)
      (positiveEquality negativeEquality realInfinite imagInfinite : Bool)

/-- The regular branch excludes precisely the two native identity early returns.
Only the actual Float64 zero class may satisfy either identity test. -/
def AcosTraceValid : AcosTrace → Prop
  | .regular _ imag _ positive negative _ _ =>
      (positive = false ∨ imag ≠ .positive) ∧ (negative = false ∨ imag ≠ .negative)
  | _ => True

def AcosRegularWork : List ExpToken :=
  ExpOrdinary ["oneMinus", "sqrt", "real", "onePlus", "sqrt", "real", "atan", "multiplyTwo",
    "onePlus", "conj", "sqrt", "oneMinus", "sqrt", "multiply", "imag", "asinh"]

def AcosTraceTokens : AcosTrace → List ExpToken
  | .nanReal real infinite => AcosEntry ++
      [(AcosNaNLabel real, "true"), ("isinf", ExpBool infinite)] ++
      (if infinite then ExpOrdinary ["negate", "construct"] else ExpOrdinary ["construct"])
  | .nanImagInfinite real imag => AcosEntry ++
      [(AcosNaNLabel real, "false"), (AcosNaNLabel imag, "true"), ("isinf", "true")] ++
      ExpOrdinary ["abs", "construct"]
  | .nanImagZero real imag => AcosEntry ++
      [(AcosNaNLabel real, "false"), (AcosNaNLabel imag, "true"), ("isinf", "false"),
        ("equalZero", "true")] ++ ExpOrdinary ["oftypePi", "divideTwo", "construct"]
  | .nanImagOther real imag => AcosEntry ++
      [(AcosNaNLabel real, "false"), (AcosNaNLabel imag, "true"), ("isinf", "false"),
        ("equalZero", "false")] ++ ExpOrdinary ["construct"]
  | .bothZero real imag => AcosNonNaNEntry real imag ++
      [("equalSame", "true"), ("equalZero", "true")] ++
      ExpOrdinary ["oftypePi", "divideTwo", "negate", "construct"]
  | .positiveInfinite real zeroFailure => AcosNonNaNEntry real .positive ++
      AcosFailedZeroTokens zeroFailure ++ [("equalInf", "true")] ++
      ExpOrdinary ["negate", "construct"]
  | .negativeInfinite real zeroFailure positive => AcosNonNaNEntry real .negative ++
      AcosFailedZeroTokens zeroFailure ++ [("equalInf", ExpBool positive), ("equalNInf", "true")] ++
      ExpOrdinary ["oftypePi", "negate", "construct"]
  | .regular real imag zeroFailure positive negative realInfinite imagInfinite =>
      AcosNonNaNEntry real imag ++ AcosFailedZeroTokens zeroFailure ++
      [("equalInf", ExpBool positive), ("equalNInf", ExpBool negative)] ++ AcosRegularWork ++
      [("isinf", ExpBool realInfinite)] ++
      (if realInfinite then [("isinf", ExpBool imagInfinite)] else []) ++
      (if realInfinite && imagInfinite then
        ExpOrdinary ["oftypePi", "divideFour", "sign", "multiply", "subtract"] else []) ++
      ExpOrdinary ["construct"]

def AcosPaths (tokens : List ExpToken) : Prop :=
  ∃ trace, AcosTraceValid trace ∧ tokens = AcosTraceTokens trace

/-- On error, already-recorded branch decisions must still form a valid prefix.
A local Bool error is tied to an actual non-Bool predicate return; a native Core
error is tied to the immediately preceding indexed-iteration result. -/
def AcosTraceAudit {E State Result : Type}
    (observation : Option (Except (Error E × MiddleWorld (Error E) State)
      (Result × MiddleWorld (Error E) State))) : Prop :=
  match observation with
  | none => True
  | some (.ok (_, (_, history))) => AcosPaths (ExpReceiptTokens history)
  | some (.error (error, (_, history))) =>
      (∃ earlier last expected detail after,
        history = earlier ++ [last] ∧ last.failure = some error ∧
        AcosPaths expected ∧ expected = ExpReceiptTokens earlier ++ [(last.label, detail)] ++ after) ∨
      ((error = .typeError "getglobal" ∨ error = .jl .boundsError ∨ error = .undefRefError) ∧
        (∃ last, history.getLast? = some last ∧
          (last.label = "indexedFirst" ∨ last.label = "indexedNext")) ∧
        ∃ expected, AcosPaths expected ∧ ExpTokenPrefix (ExpReceiptTokens history) expected) ∨
      (error = .typeError "if" ∧
        ∃ earlier last expected detail after,
          history = earlier ++ [last] ∧ last.failure = none ∧ last.detail = "other" ∧
          last.label ∈ ["isnanPositiveZero", "isnanNegativeZero", "isnanOther", "isinf",
            "equalSame", "equalZero", "equalInf", "equalNInf"] ∧
          AcosPaths expected ∧ expected = ExpReceiptTokens earlier ++ [(last.label, detail)] ++ after ∧
          (detail = "true" ∨ detail = "false"))

def AcosOperationsTotal {E Ref V State : Type}
    (ops : ArccosineOps (ReopenedBase E Ref V State) V) : Prop :=
  (∀ z, MiddleTotal (ops.floatValue z)) ∧ (∀ value, MiddleTotal (ops.reim value)) ∧
  ReopenedIterationTotal ops.iteration ∧
  (∀ value, MiddleTotal (ops.isnan value)) ∧ (∀ value, MiddleTotal (ops.isinf value)) ∧
  (∀ a b, MiddleTotal (ops.equalSame a b)) ∧
  (∀ value literal, MiddleTotal (ops.equalZero value literal)) ∧
  (∀ value literal, MiddleTotal (ops.equalFloat value literal)) ∧
  (∀ value, MiddleTotal (ops.negate value)) ∧ (∀ value, MiddleTotal (ops.abs value)) ∧
  (∀ value, MiddleTotal (ops.oftypePi value)) ∧
  (∀ value literal, MiddleTotal (ops.divideInt value literal)) ∧
  (∀ literal value, MiddleTotal (ops.subtractFromOne literal value)) ∧
  (∀ literal value, MiddleTotal (ops.addToOne literal value)) ∧
  (∀ value, MiddleTotal (ops.sqrt value)) ∧ (∀ value, MiddleTotal (ops.real value)) ∧
  (∀ a b, MiddleTotal (ops.atan a b)) ∧
  (∀ literal value, MiddleTotal (ops.multiplyInt literal value)) ∧
  (∀ value, MiddleTotal (ops.conjugate value)) ∧ (∀ a b, MiddleTotal (ops.multiply a b)) ∧
  (∀ value, MiddleTotal (ops.imag value)) ∧
  (∀ value, MiddleTotal (ops.inverseHyperbolicSine value)) ∧
  (∀ value, MiddleTotal (ops.sign value)) ∧ (∀ a b, MiddleTotal (ops.subtract a b)) ∧
  (∀ a b, MiddleTotal (ops.construct a b))

/-- Full-domain acos invariant: actual predicate results and independently
observed Float64 type/zero classes control all short circuits; chained equality
cannot skip or eagerly add a comparison; all four roots and repeated 1±z calls
remain visible.  Native literals, exact selected errors/heap states, local
condition/Core errors, final constructor values and finite-call termination are
retained, with no correctness assumptions about any selected callee.
Invariant: base/complex.jl:963-984. -/
def AcosCompleteAudit : Prop :=
  ∀ (E Ref V State : Type) (view : V → FieldDescriptor Ref V)
      (ops : ArccosineOps (ReopenedBase E Ref V State) V)
      (z : Complex V) (heap : FieldHeap Ref V) (state : State),
    let observation := (arccosineComplex (E := E) view (AcosObserve ops) z).run
      (((heap, state), none), [])
    MiddleAudit (fun labels => ∃ trace, AcosTraceValid trace ∧
        labels = (AcosTraceTokens trace).map Prod.fst)
      ExpLocalError ((heap, state), none) observation ∧
    AcosTraceAudit observation ∧ LateFinalResult observation ∧
    ReopenedIndexArguments observation ∧
    MiddleNoNewDivergence (AcosOperationsTotal ops) observation

/-- Exact-type exclusion and signed-zero separation are independent native
identity invariants.  The first clause includes every non-Float64 type, such as
Float32 signed zero, without converting it to Float64.  Native Float64 identity
is reflexive and symmetric over all bit patterns, including NaNs.
Invariant: base/complex.jl:975,977; src/julia.h:2094-2101. -/
def NativeFloat64Identity : Prop :=
  (∀ (V : Type) (view : V → Option F64) (value : V) (literal : F64),
    view value = none → identicalFloat64 view value literal = false) ∧
  (∀ value : F64, identicalFloat64 some value value = true) ∧
  (∀ a b : F64, identicalFloat64 some a b = identicalFloat64 some b a) ∧
  identicalFloat64 some Fl64.pzero Fl64.nzero = false ∧
  identicalFloat64 some Fl64.nzero Fl64.pzero = false


private theorem arcIndexCons {A : Type} (head : A) (tail : List A) (P : Nat → A → Prop) :
    (∀ i a, (head :: tail)[i]? = some a → P i a) ↔
      P 0 head ∧ ∀ i a, tail[i]? = some a → P (i + 1) a := by
  constructor
  · intro h
    exact ⟨h 0 head rfl, fun i a hi => h (i + 1) a hi⟩
  · intro h i a hi
    cases i with
    | zero =>
        have he : head = a := Option.some.inj hi
        cases he
        exact h.1
    | succ i => exact h.2 i a hi

private theorem arcIndexNil {A : Type} (P : Nat → A → Prop) :
    (∀ i a, ([] : List A)[i]? = some a → P i a) ↔ True := by
  simp


private theorem nov21FieldBindRun {E Ref V S A B : Type}
    (action : FieldM E Ref V S A) (next : A → FieldM E Ref V S B)
    (heap : FieldHeap Ref V) (state : S) :
    (action >>= next).run heap state =
      match action.run heap state with
      | none => none
      | some ((.error error, afterHeap), afterState) =>
          some ((.error error, afterHeap), afterState)
      | some ((.ok value, afterHeap), afterState) =>
          (next value).run afterHeap afterState := by
  cases h : action heap state with
  | none => simp [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run,
      StateT.bind, Option.bind, h]
  | some result =>
    obtain ⟨⟨outcome, afterHeap⟩, afterState⟩ := result
    cases outcome <;> simp [bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
      ExceptT.run, StateT.bind, StateT.pure, Option.bind, h]

private theorem nov21FieldBindAssocRun {E Ref V S A B C : Type}
    (action : FieldM E Ref V S A) (next : A → FieldM E Ref V S B)
    (last : B → FieldM E Ref V S C) (heap : FieldHeap Ref V) (state : S) :
    ((action >>= next) >>= last).run heap state =
      (action >>= fun value => next value >>= last).run heap state := by
  cases h : action.run heap state with
  | none => simp [nov21FieldBindRun, h]
  | some result =>
      obtain ⟨⟨outcome, afterHeap⟩, afterState⟩ := result
      cases outcome <;> simp [nov21FieldBindRun, h]

private theorem nov21FieldPureBindRun {E Ref V S A B : Type}
    (value : A) (next : A → FieldM E Ref V S B)
    (heap : FieldHeap Ref V) (state : S) :
    ((pure value : FieldM E Ref V S A) >>= next).run heap state =
      (next value).run heap state := rfl

private theorem nov21FieldIteRun {E Ref V S A : Type}
    (condition : Prop) [Decidable condition]
    (yes no : FieldM E Ref V S A) (heap : FieldHeap Ref V) (state : S) :
    (if condition then yes else no).run heap state =
      if condition then yes.run heap state else no.run heap state := by
  by_cases h : condition <;> simp [h]

private def arcFieldIndex : FieldIndex → Nat
  | .first => 0
  | .second => 1

private theorem nov21FieldNativeReadBindRun {E Ref V S A : Type}
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex)
    (next : V → FieldM E Ref V S A) (heap : FieldHeap Ref V) (state : S) :
    (getfieldFixed (E := E) view value index >>= next).run heap state =
      match view value with
      | .moduleValue => some ((.error (.typeError "getglobal"), heap), state)
      | .immutableValue storage =>
          match storage.slots[arcFieldIndex index]? with
          | none => some ((.error (.jl .boundsError), heap), state)
          | some .nullReference => some ((.error .undefRefError, heap), state)
          | some (.value actual) => (next actual).run heap state
      | .mutableValue ref =>
          match (heap.objects ref).slots[arcFieldIndex index]? with
          | none => some ((.error (.jl .boundsError), heap), state)
          | some .nullReference => some ((.error .undefRefError, heap), state)
          | some (.value actual) => (next actual).run heap state := by
  rw [nov21FieldBindRun]
  cases hv : view value with
  | moduleValue => simp only [getfieldFixed, hv]; rfl
  | immutableValue storage =>
      cases index <;> simp only [getfieldFixed, hv, arcFieldIndex, nov21FieldPureBindRun]
      · cases hs : storage.slots[0]? with
        | none => simp only [hs]; rfl
        | some slot => cases slot <;> simp only [hs] <;> rfl
      · cases hs : storage.slots[1]? with
        | none => simp only [hs]; rfl
        | some slot => cases slot <;> simp only [hs] <;> rfl
  | mutableValue ref =>
      have hg : (getThe (FieldHeap Ref V) : FieldM E Ref V S (FieldHeap Ref V)).run heap state =
        some ((.ok heap, heap), state) := rfl
      have hp (a : FieldStorage V) :
          (pure a : FieldM E Ref V S (FieldStorage V)).run heap state = some ((.ok a, heap), state) := rfl
      cases index <;> simp only [getfieldFixed, hv, arcFieldIndex, nov21FieldBindRun, hg,
        nov21FieldPureBindRun, hp]
      · cases hs : (heap.objects ref).slots[0]? with
        | none => simp only [hs]; rfl
        | some slot => cases slot <;> simp only [hs] <;> rfl
      · cases hs : (heap.objects ref).slots[1]? with
        | none => simp only [hs]; rfl
        | some slot => cases slot <;> simp only [hs] <;> rfl

private def nov21ArcSineAudit {E Ref A V State : Type}
    (decode : V → Option Bool) (z : Complex A) (heap : FieldHeap Ref V) (state : State)
    (observed : Option ((Except (Error E) V × FieldHeap Ref V) ×
      (State × List (ArcSineReceipt E Ref A V State)))) : Prop :=
  match observed with
  | none => True
  | some ((outcome, finalHeap), (finalState, history)) =>
      ArcSineStateChain (heap, state) (finalHeap, finalState) history ∧
      ArcSineArguments z history ∧
      match outcome with
      | .ok value =>
          ArcSineCompleteWord (history.map (ArcSineLabel decode)) ∧
          (∀ receipt ∈ history, ∃ result, receipt.outcome = .ok result) ∧
          ∃ real imag last, history.getLast? = some last ∧
            last.call = .construct real imag ∧ last.outcome = .ok value
      | .error error =>
          (∃ word suffix, ArcSineCompleteWord word ∧
            history.map (fun receipt => ArcSineBaseLabel receipt.call) ++ suffix =
              word.map ArcSineEraseTest) ∧
          ∃ earlier last, history = earlier ++ [last] ∧
            (∀ receipt ∈ earlier, ∃ result, receipt.outcome = .ok result) ∧
            (last.outcome = .error error ∨
              (∃ result, last.outcome = .ok result ∧ ArcSineLocalError decode error last))

private theorem nov21FieldPureRun {E Ref V S A : Type}
    (value : A) (heap : FieldHeap Ref V) (state : S) :
    (pure value : FieldM E Ref V S A).run heap state = some ((.ok value, heap), state) := rfl

private theorem nov21FieldThrowRun {E Ref V S A : Type}
    (error : Error E) (heap : FieldHeap Ref V) (state : S) :
    (throwThe (Error E) error : FieldM E Ref V S A).run heap state =
      some ((.error error, heap), state) := rfl

private theorem nov21FieldThrowBindRun {E Ref V S A B : Type}
    (error : Error E) (next : A → FieldM E Ref V S B)
    (heap : FieldHeap Ref V) (state : S) :
    ((throwThe (Error E) error : FieldM E Ref V S A) >>= next).run heap state =
      some ((.error error, heap), state) := rfl

private theorem nov21CutRead {A : Type} (before : List A) (value : A) (after : List A) :
    (before ++ [value] ++ after)[before.length]? = some value := by
  induction before with
  | nil => rfl
  | cons head tail ih => simpa using ih

private theorem nov21CutTake {A : Type} (before : List A) (value : A) (after : List A) :
    (before ++ [value] ++ after).take before.length = before := by
  induction before with
  | nil => rfl
  | cons head tail ih => simpa using ih

private theorem nov21CutsFromIndexed {A : Type} (history : List A) (P : List A → A → Prop)
    (h : ∀ index value, history[index]? = some value → P (history.take index) value) :
    ∀ before value after, history = before ++ [value] ++ after → P before value := by
  intro before value after hcut
  have hr : history[before.length]? = some value := by
    rw [hcut]
    exact nov21CutRead before value after
  have ht : history.take before.length = before := by
    rw [hcut]
    exact nov21CutTake before value after
  have hp := h before.length value hr
  rw [ht] at hp
  exact hp

private theorem nov21TwoNeFour : (JInt.lit .i64 2) ≠ (JInt.lit .i64 4) := by decide

private theorem nov21FourNeTwo : (JInt.lit .i64 4) ≠ (JInt.lit .i64 2) := by decide

private theorem nov21ArcSineDecode {E Ref A V S : Type}
    (ops : ArcSineOps (FieldM E Ref V S) A V) (value : V) :
    (arcSineObservedOps ops).boolValue value = ops.boolValue value := rfl

private theorem nov21ArcSineCallRun {E Ref A V S : Type}
    (ops : ArcSineOps (FieldM E Ref V S) A V) (call : ArcSineCall A V)
    (heap : FieldHeap Ref V) (state : S) (history : List (ArcSineReceipt E Ref A V S)) :
    ((arcSineObservedOps ops).selected call).run heap (state, history) =
      match (ops.selected call).run heap state with
      | none => none
      | some ((outcome, afterHeap), afterState) =>
          some ((outcome, afterHeap), (afterState,
            history ++ [⟨call, outcome, (heap, state), (afterHeap, afterState)⟩])) := rfl

private theorem nov21ArcSineCallBindRun {E Ref A V S B : Type}
    (ops : ArcSineOps (FieldM E Ref V S) A V) (call : ArcSineCall A V)
    (next : V → FieldM E Ref V (ArcSineWorld E Ref A V S) B)
    (heap : FieldHeap Ref V) (state : S) (history : List (ArcSineReceipt E Ref A V S)) :
    ((arcSineObservedOps ops).selected call >>= next).run heap (state, history) =
      match (ops.selected call).run heap state with
      | none => none
      | some ((.error error, afterHeap), afterState) =>
          some ((.error error, afterHeap), (afterState,
            history ++ [⟨call, .error error, (heap, state), (afterHeap, afterState)⟩]))
      | some ((.ok value, afterHeap), afterState) =>
          (next value).run afterHeap (afterState,
            history ++ [⟨call, .ok value, (heap, state), (afterHeap, afterState)⟩]) := by
  rw [nov21FieldBindRun]
  cases h : (ops.selected call).run heap state with
  | none => simp only [nov21ArcSineCallRun, h]
  | some result =>
      obtain ⟨⟨outcome, afterHeap⟩, afterState⟩ := result
      cases outcome <;> simp only [nov21ArcSineCallRun, h]

private def arcSlotResult {E V : Type} : Option (FieldSlot V) → Except (Error E) V
  | none => .error (.jl .boundsError)
  | some .nullReference => .error .undefRefError
  | some (.value value) => .ok value

private def arcFieldResult {E Ref V : Type} (heap : FieldHeap Ref V)
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex) : Except (Error E) V :=
  match view value with
  | .moduleValue => .error (.typeError "getglobal")
  | .immutableValue storage => arcSlotResult storage.slots[arcFieldIndex index]?
  | .mutableValue ref => arcSlotResult (heap.objects ref).slots[arcFieldIndex index]?

private theorem arcFieldResultError {E Ref V : Type} (heap : FieldHeap Ref V)
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex) (error : Error E)
    (h : arcFieldResult heap view value index = .error error) : FieldLocalError error := by
  unfold arcFieldResult at h
  split at h
  · cases h; simp [FieldLocalError]
  all_goals
    unfold arcSlotResult at h
    split at h
    · cases h; simp [FieldLocalError]
    · cases h; simp [FieldLocalError]
    · cases h

private theorem arcFieldResultBind {E Ref V S A : Type}
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex)
    (next : V → FieldM E Ref V S A) (heap : FieldHeap Ref V) (state : S) :
    (getfieldFixed (E := E) view value index >>= next).run heap state =
      match arcFieldResult (E := E) heap view value index with
      | .error error => some ((.error error, heap), state)
      | .ok actual => (next actual).run heap state := by
  rw [nov21FieldNativeReadBindRun]
  unfold arcFieldResult
  split
  · rfl
  all_goals
    unfold arcSlotResult
    split <;> rfl

local macro "nov21_asin_steps" : tactic => `(tactic|
  (repeat' (first
    | rw [nov21FieldBindAssocRun]
    | rw [nov21FieldPureBindRun]
    | rw [nov21FieldPureRun]
    | rw [nov21FieldThrowBindRun]
    | rw [nov21FieldThrowRun]
    | (rw [nov21ArcSineCallBindRun]; split)
    | (rw [nov21ArcSineCallRun]; split)
    | (rw [arcFieldResultBind]; split)
    | rw [nov21FieldIteRun]
    | split
    | (rename Bool => flag; cases flag <;> simp only [Bool.false_eq_true, Bool.true_eq_false,
        Bool.not_true, Bool.not_false, ite_true, ite_false, eq_self]))))

private theorem nov21ArcSineWord0 :
    ArcSineCompleteWord ["reim", "iterate1", "iterate2", "inf:T", "inf:T", "pi", "divideInt", "copysign", "construct"] :=
  Or.inl rfl

private theorem nov21ArcSineWord1 :
    ArcSineCompleteWord ["reim", "iterate1", "iterate2", "inf:F", "nan:T", "inf:T", "oftypeFloat", "construct"] :=
  Or.inr ⟨["inf:F"], Or.inl rfl, Or.inl rfl⟩

private theorem nov21ArcSineWord2 :
    ArcSineCompleteWord ["reim", "iterate1", "iterate2", "inf:F", "nan:F", "equal:T", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"] :=
  Or.inr ⟨["inf:F"], Or.inl rfl, Or.inr ⟨["nan:F"], ["equal:T"], Or.inl rfl, Or.inl rfl, rfl⟩⟩

private theorem nov21ArcSineWord3 :
    ArcSineCompleteWord ["reim", "iterate1", "iterate2", "inf:F", "nan:F", "equal:F", "finite:F", "pi", "divideInt", "sign", "multiply", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"] :=
  Or.inr ⟨["inf:F"], Or.inl rfl, Or.inr ⟨["nan:F"], ["equal:F", "finite:F", "pi", "divideInt", "sign", "multiply"], Or.inl rfl, Or.inr (Or.inl ⟨["finite:F"], Or.inl rfl, rfl⟩), rfl⟩⟩

private theorem nov21ArcSineWord4 :
    ArcSineCompleteWord ["reim", "iterate1", "iterate2", "inf:F", "nan:F", "equal:F", "finite:other", "not:T", "pi", "divideInt", "sign", "multiply", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"] :=
  Or.inr ⟨["inf:F"], Or.inl rfl, Or.inr ⟨["nan:F"], ["equal:F", "finite:other", "not:T", "pi", "divideInt", "sign", "multiply"], Or.inl rfl, Or.inr (Or.inl ⟨["finite:other", "not:T"], Or.inr rfl, rfl⟩), rfl⟩⟩

private theorem nov21ArcSineWord5 :
    ArcSineCompleteWord ["reim", "iterate1", "iterate2", "inf:F", "nan:F", "equal:F", "finite:T", "subtract", "sqrt", "add", "sqrt", "multiply", "real", "atan", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"] :=
  Or.inr ⟨["inf:F"], Or.inl rfl, Or.inr ⟨["nan:F"], ["equal:F", "finite:T", "subtract", "sqrt", "add", "sqrt", "multiply", "real", "atan"], Or.inl rfl, Or.inr (Or.inr ⟨["finite:T"], Or.inl rfl, rfl⟩), rfl⟩⟩

private theorem nov21ArcSineWord6 :
    ArcSineCompleteWord ["reim", "iterate1", "iterate2", "inf:F", "nan:F", "equal:F", "finite:other", "not:F", "subtract", "sqrt", "add", "sqrt", "multiply", "real", "atan", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"] :=
  Or.inr ⟨["inf:F"], Or.inl rfl, Or.inr ⟨["nan:F"], ["equal:F", "finite:other", "not:F", "subtract", "sqrt", "add", "sqrt", "multiply", "real", "atan"], Or.inl rfl, Or.inr (Or.inr ⟨["finite:other", "not:F"], Or.inr rfl, rfl⟩), rfl⟩⟩

private theorem nov21ArcSineWord7 :
    ArcSineCompleteWord ["reim", "iterate1", "iterate2", "inf:F", "nan:T", "inf:F", "equal:T", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"] :=
  Or.inr ⟨["inf:F"], Or.inl rfl, Or.inr ⟨["nan:T", "inf:F"], ["equal:T"], Or.inr rfl, Or.inl rfl, rfl⟩⟩

private theorem nov21ArcSineWord8 :
    ArcSineCompleteWord ["reim", "iterate1", "iterate2", "inf:F", "nan:T", "inf:F", "equal:F", "finite:F", "pi", "divideInt", "sign", "multiply", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"] :=
  Or.inr ⟨["inf:F"], Or.inl rfl, Or.inr ⟨["nan:T", "inf:F"], ["equal:F", "finite:F", "pi", "divideInt", "sign", "multiply"], Or.inr rfl, Or.inr (Or.inl ⟨["finite:F"], Or.inl rfl, rfl⟩), rfl⟩⟩

private theorem nov21ArcSineWord9 :
    ArcSineCompleteWord ["reim", "iterate1", "iterate2", "inf:F", "nan:T", "inf:F", "equal:F", "finite:other", "not:T", "pi", "divideInt", "sign", "multiply", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"] :=
  Or.inr ⟨["inf:F"], Or.inl rfl, Or.inr ⟨["nan:T", "inf:F"], ["equal:F", "finite:other", "not:T", "pi", "divideInt", "sign", "multiply"], Or.inr rfl, Or.inr (Or.inl ⟨["finite:other", "not:T"], Or.inr rfl, rfl⟩), rfl⟩⟩

private theorem nov21ArcSineWord10 :
    ArcSineCompleteWord ["reim", "iterate1", "iterate2", "inf:F", "nan:T", "inf:F", "equal:F", "finite:T", "subtract", "sqrt", "add", "sqrt", "multiply", "real", "atan", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"] :=
  Or.inr ⟨["inf:F"], Or.inl rfl, Or.inr ⟨["nan:T", "inf:F"], ["equal:F", "finite:T", "subtract", "sqrt", "add", "sqrt", "multiply", "real", "atan"], Or.inr rfl, Or.inr (Or.inr ⟨["finite:T"], Or.inl rfl, rfl⟩), rfl⟩⟩

private theorem nov21ArcSineWord11 :
    ArcSineCompleteWord ["reim", "iterate1", "iterate2", "inf:F", "nan:T", "inf:F", "equal:F", "finite:other", "not:F", "subtract", "sqrt", "add", "sqrt", "multiply", "real", "atan", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"] :=
  Or.inr ⟨["inf:F"], Or.inl rfl, Or.inr ⟨["nan:T", "inf:F"], ["equal:F", "finite:other", "not:F", "subtract", "sqrt", "add", "sqrt", "multiply", "real", "atan"], Or.inr rfl, Or.inr (Or.inr ⟨["finite:other", "not:F"], Or.inr rfl, rfl⟩), rfl⟩⟩

private theorem nov21ArcSineWord12 :
    ArcSineCompleteWord ["reim", "iterate1", "iterate2", "inf:T", "inf:F", "nan:T", "inf:T", "oftypeFloat", "construct"] :=
  Or.inr ⟨["inf:T", "inf:F"], Or.inr rfl, Or.inl rfl⟩

private theorem nov21ArcSineWord13 :
    ArcSineCompleteWord ["reim", "iterate1", "iterate2", "inf:T", "inf:F", "nan:F", "equal:T", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"] :=
  Or.inr ⟨["inf:T", "inf:F"], Or.inr rfl, Or.inr ⟨["nan:F"], ["equal:T"], Or.inl rfl, Or.inl rfl, rfl⟩⟩

private theorem nov21ArcSineWord14 :
    ArcSineCompleteWord ["reim", "iterate1", "iterate2", "inf:T", "inf:F", "nan:F", "equal:F", "finite:F", "pi", "divideInt", "sign", "multiply", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"] :=
  Or.inr ⟨["inf:T", "inf:F"], Or.inr rfl, Or.inr ⟨["nan:F"], ["equal:F", "finite:F", "pi", "divideInt", "sign", "multiply"], Or.inl rfl, Or.inr (Or.inl ⟨["finite:F"], Or.inl rfl, rfl⟩), rfl⟩⟩

private theorem nov21ArcSineWord15 :
    ArcSineCompleteWord ["reim", "iterate1", "iterate2", "inf:T", "inf:F", "nan:F", "equal:F", "finite:other", "not:T", "pi", "divideInt", "sign", "multiply", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"] :=
  Or.inr ⟨["inf:T", "inf:F"], Or.inr rfl, Or.inr ⟨["nan:F"], ["equal:F", "finite:other", "not:T", "pi", "divideInt", "sign", "multiply"], Or.inl rfl, Or.inr (Or.inl ⟨["finite:other", "not:T"], Or.inr rfl, rfl⟩), rfl⟩⟩

private theorem nov21ArcSineWord16 :
    ArcSineCompleteWord ["reim", "iterate1", "iterate2", "inf:T", "inf:F", "nan:F", "equal:F", "finite:T", "subtract", "sqrt", "add", "sqrt", "multiply", "real", "atan", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"] :=
  Or.inr ⟨["inf:T", "inf:F"], Or.inr rfl, Or.inr ⟨["nan:F"], ["equal:F", "finite:T", "subtract", "sqrt", "add", "sqrt", "multiply", "real", "atan"], Or.inl rfl, Or.inr (Or.inr ⟨["finite:T"], Or.inl rfl, rfl⟩), rfl⟩⟩

private theorem nov21ArcSineWord17 :
    ArcSineCompleteWord ["reim", "iterate1", "iterate2", "inf:T", "inf:F", "nan:F", "equal:F", "finite:other", "not:F", "subtract", "sqrt", "add", "sqrt", "multiply", "real", "atan", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"] :=
  Or.inr ⟨["inf:T", "inf:F"], Or.inr rfl, Or.inr ⟨["nan:F"], ["equal:F", "finite:other", "not:F", "subtract", "sqrt", "add", "sqrt", "multiply", "real", "atan"], Or.inl rfl, Or.inr (Or.inr ⟨["finite:other", "not:F"], Or.inr rfl, rfl⟩), rfl⟩⟩

private theorem nov21ArcSineWord18 :
    ArcSineCompleteWord ["reim", "iterate1", "iterate2", "inf:T", "inf:F", "nan:T", "inf:F", "equal:T", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"] :=
  Or.inr ⟨["inf:T", "inf:F"], Or.inr rfl, Or.inr ⟨["nan:T", "inf:F"], ["equal:T"], Or.inr rfl, Or.inl rfl, rfl⟩⟩

private theorem nov21ArcSineWord19 :
    ArcSineCompleteWord ["reim", "iterate1", "iterate2", "inf:T", "inf:F", "nan:T", "inf:F", "equal:F", "finite:F", "pi", "divideInt", "sign", "multiply", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"] :=
  Or.inr ⟨["inf:T", "inf:F"], Or.inr rfl, Or.inr ⟨["nan:T", "inf:F"], ["equal:F", "finite:F", "pi", "divideInt", "sign", "multiply"], Or.inr rfl, Or.inr (Or.inl ⟨["finite:F"], Or.inl rfl, rfl⟩), rfl⟩⟩

private theorem nov21ArcSineWord20 :
    ArcSineCompleteWord ["reim", "iterate1", "iterate2", "inf:T", "inf:F", "nan:T", "inf:F", "equal:F", "finite:other", "not:T", "pi", "divideInt", "sign", "multiply", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"] :=
  Or.inr ⟨["inf:T", "inf:F"], Or.inr rfl, Or.inr ⟨["nan:T", "inf:F"], ["equal:F", "finite:other", "not:T", "pi", "divideInt", "sign", "multiply"], Or.inr rfl, Or.inr (Or.inl ⟨["finite:other", "not:T"], Or.inr rfl, rfl⟩), rfl⟩⟩

private theorem nov21ArcSineWord21 :
    ArcSineCompleteWord ["reim", "iterate1", "iterate2", "inf:T", "inf:F", "nan:T", "inf:F", "equal:F", "finite:T", "subtract", "sqrt", "add", "sqrt", "multiply", "real", "atan", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"] :=
  Or.inr ⟨["inf:T", "inf:F"], Or.inr rfl, Or.inr ⟨["nan:T", "inf:F"], ["equal:F", "finite:T", "subtract", "sqrt", "add", "sqrt", "multiply", "real", "atan"], Or.inr rfl, Or.inr (Or.inr ⟨["finite:T"], Or.inl rfl, rfl⟩), rfl⟩⟩

private theorem nov21ArcSineWord22 :
    ArcSineCompleteWord ["reim", "iterate1", "iterate2", "inf:T", "inf:F", "nan:T", "inf:F", "equal:F", "finite:other", "not:F", "subtract", "sqrt", "add", "sqrt", "multiply", "real", "atan", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"] :=
  Or.inr ⟨["inf:T", "inf:F"], Or.inr rfl, Or.inr ⟨["nan:T", "inf:F"], ["equal:F", "finite:other", "not:F", "subtract", "sqrt", "add", "sqrt", "multiply", "real", "atan"], Or.inr rfl, Or.inr (Or.inr ⟨["finite:other", "not:F"], Or.inr rfl, rfl⟩), rfl⟩⟩

private theorem nov21ArcSinePrefixCompletion (beforeLog word : List String)
    (hw : ArcSineCompleteWord word)
    (hp : beforeLog = (word.map ArcSineEraseTest).take beforeLog.length) :
    ∃ complete suffix, ArcSineCompleteWord complete ∧
      beforeLog ++ suffix = complete.map ArcSineEraseTest := by
  refine ⟨word, (word.map ArcSineEraseTest).drop beforeLog.length, hw, ?_⟩
  calc
    beforeLog ++ (word.map ArcSineEraseTest).drop beforeLog.length =
        (word.map ArcSineEraseTest).take beforeLog.length ++
          (word.map ArcSineEraseTest).drop beforeLog.length :=
      congrArg (fun beginning => beginning ++ (word.map ArcSineEraseTest).drop beforeLog.length) hp
    _ = word.map ArcSineEraseTest := List.take_append_drop _ _

private def arcSineWords : List (List String) :=
  [["reim", "iterate1", "iterate2", "inf:T", "inf:T", "pi", "divideInt", "copysign", "construct"],
   ["reim", "iterate1", "iterate2", "inf:F", "nan:T", "inf:T", "oftypeFloat", "construct"],
   ["reim", "iterate1", "iterate2", "inf:F", "nan:F", "equal:T", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"],
   ["reim", "iterate1", "iterate2", "inf:F", "nan:F", "equal:F", "finite:F", "pi", "divideInt", "sign", "multiply", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"],
   ["reim", "iterate1", "iterate2", "inf:F", "nan:F", "equal:F", "finite:other", "not:T", "pi", "divideInt", "sign", "multiply", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"],
   ["reim", "iterate1", "iterate2", "inf:F", "nan:F", "equal:F", "finite:T", "subtract", "sqrt", "add", "sqrt", "multiply", "real", "atan", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"],
   ["reim", "iterate1", "iterate2", "inf:F", "nan:F", "equal:F", "finite:other", "not:F", "subtract", "sqrt", "add", "sqrt", "multiply", "real", "atan", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"],
   ["reim", "iterate1", "iterate2", "inf:F", "nan:T", "inf:F", "equal:T", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"],
   ["reim", "iterate1", "iterate2", "inf:F", "nan:T", "inf:F", "equal:F", "finite:F", "pi", "divideInt", "sign", "multiply", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"],
   ["reim", "iterate1", "iterate2", "inf:F", "nan:T", "inf:F", "equal:F", "finite:other", "not:T", "pi", "divideInt", "sign", "multiply", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"],
   ["reim", "iterate1", "iterate2", "inf:F", "nan:T", "inf:F", "equal:F", "finite:T", "subtract", "sqrt", "add", "sqrt", "multiply", "real", "atan", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"],
   ["reim", "iterate1", "iterate2", "inf:F", "nan:T", "inf:F", "equal:F", "finite:other", "not:F", "subtract", "sqrt", "add", "sqrt", "multiply", "real", "atan", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"],
   ["reim", "iterate1", "iterate2", "inf:T", "inf:F", "nan:T", "inf:T", "oftypeFloat", "construct"],
   ["reim", "iterate1", "iterate2", "inf:T", "inf:F", "nan:F", "equal:T", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"],
   ["reim", "iterate1", "iterate2", "inf:T", "inf:F", "nan:F", "equal:F", "finite:F", "pi", "divideInt", "sign", "multiply", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"],
   ["reim", "iterate1", "iterate2", "inf:T", "inf:F", "nan:F", "equal:F", "finite:other", "not:T", "pi", "divideInt", "sign", "multiply", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"],
   ["reim", "iterate1", "iterate2", "inf:T", "inf:F", "nan:F", "equal:F", "finite:T", "subtract", "sqrt", "add", "sqrt", "multiply", "real", "atan", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"],
   ["reim", "iterate1", "iterate2", "inf:T", "inf:F", "nan:F", "equal:F", "finite:other", "not:F", "subtract", "sqrt", "add", "sqrt", "multiply", "real", "atan", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"],
   ["reim", "iterate1", "iterate2", "inf:T", "inf:F", "nan:T", "inf:F", "equal:T", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"],
   ["reim", "iterate1", "iterate2", "inf:T", "inf:F", "nan:T", "inf:F", "equal:F", "finite:F", "pi", "divideInt", "sign", "multiply", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"],
   ["reim", "iterate1", "iterate2", "inf:T", "inf:F", "nan:T", "inf:F", "equal:F", "finite:other", "not:T", "pi", "divideInt", "sign", "multiply", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"],
   ["reim", "iterate1", "iterate2", "inf:T", "inf:F", "nan:T", "inf:F", "equal:F", "finite:T", "subtract", "sqrt", "add", "sqrt", "multiply", "real", "atan", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"],
   ["reim", "iterate1", "iterate2", "inf:T", "inf:F", "nan:T", "inf:F", "equal:F", "finite:other", "not:F", "subtract", "sqrt", "add", "sqrt", "multiply", "real", "atan", "subtract", "conj", "sqrt", "add", "sqrt", "multiply", "imag", "imagOriginal", "copysign", "asinh", "construct"]]

private theorem arcSineWordsValid (word : List String) (member : word ∈ arcSineWords) :
    ArcSineCompleteWord word := by
  simp only [arcSineWords, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
  | exact nov21ArcSineWord0
  | exact nov21ArcSineWord1
  | exact nov21ArcSineWord2
  | exact nov21ArcSineWord3
  | exact nov21ArcSineWord4
  | exact nov21ArcSineWord5
  | exact nov21ArcSineWord6
  | exact nov21ArcSineWord7
  | exact nov21ArcSineWord8
  | exact nov21ArcSineWord9
  | exact nov21ArcSineWord10
  | exact nov21ArcSineWord11
  | exact nov21ArcSineWord12
  | exact nov21ArcSineWord13
  | exact nov21ArcSineWord14
  | exact nov21ArcSineWord15
  | exact nov21ArcSineWord16
  | exact nov21ArcSineWord17
  | exact nov21ArcSineWord18
  | exact nov21ArcSineWord19
  | exact nov21ArcSineWord20
  | exact nov21ArcSineWord21
  | exact nov21ArcSineWord22

private theorem arcSineWordPrefix (labels : List String)
    (found : arcSineWords.any (fun word => decide (labels = (word.map ArcSineEraseTest).take labels.length)) = true) :
    ∃ complete suffix, ArcSineCompleteWord complete ∧
      labels ++ suffix = complete.map ArcSineEraseTest := by
  obtain ⟨word, member, hword⟩ := List.any_eq_true.mp found
  exact nov21ArcSinePrefixCompletion labels word (arcSineWordsValid word member)
    (of_decide_eq_true hword)

local macro "nov21_asin_prefix" : tactic => `(tactic|
  (apply arcSineWordPrefix
   simp only [List.nil_append, List.cons_append, List.map_cons, List.map_nil, ArcSineBaseLabel]
   decide))

private theorem arcSineErrorFromLast {E Ref A V State : Type}
    (decode : V → Option Bool) (error : Error E)
    (history : List (ArcSineReceipt E Ref A V State)) (hne : history ≠ [])
    (hprior : ∀ receipt ∈ history.dropLast, ∃ result, receipt.outcome = .ok result)
    (hlast : (history.getLast hne).outcome = .error error ∨
      ∃ result, (history.getLast hne).outcome = .ok result ∧
        ArcSineLocalError decode error (history.getLast hne)) :
    ∃ earlier last, history = earlier ++ [last] ∧
      (∀ receipt ∈ earlier, ∃ result, receipt.outcome = .ok result) ∧
      (last.outcome = .error error ∨
        ∃ result, last.outcome = .ok result ∧ ArcSineLocalError decode error last) :=
  ⟨history.dropLast, history.getLast hne, (List.dropLast_concat_getLast hne).symm,
    hprior, hlast⟩

local macro "nov21_asin_last" : tactic => `(tactic|
  (refine arcSineErrorFromLast _ _ _ ?_ ?_ ?_
   · simp
   · simp [List.mem_cons]
   · first
     | (solve | simp [ArcSineLocalError, FieldLocalError])
     | (apply Or.inr; refine ⟨_, rfl, ?_⟩;
        simp only [ArcSineLocalError];
        first | (apply arcFieldResultError; assumption) | assumption | simp_all)))

private def arcSineState {E Ref A V State : Type}
    (heap : FieldHeap Ref V) (state : State)
    (observed : Option ((Except (Error E) V × FieldHeap Ref V) ×
      (State × List (ArcSineReceipt E Ref A V State)))) : Prop :=
  match observed with
  | none => True
  | some ((_, finalHeap), (finalState, history)) =>
      ArcSineStateChain (heap, state) (finalHeap, finalState) history

local macro "finish_arcSineState" : tactic => `(tactic|
  simp [arcSineState, ArcSineStateChain])

private def arcSineArgumentAudit {E Ref A V State : Type}
    (z : Complex A)
    (observed : Option ((Except (Error E) V × FieldHeap Ref V) ×
      (State × List (ArcSineReceipt E Ref A V State)))) : Prop :=
  match observed with
  | none => True
  | some (_, (_, history)) =>
      ArcSineArguments z history

local macro "finish_arcSineArgumentAudit" : tactic => `(tactic|
  (dsimp only [arcSineArgumentAudit] <;>
   (first
   | exact True.intro
   | (unfold ArcSineArguments
      constructor
      · simp [List.mem_cons]
      · apply nov21CutsFromIndexed <;>
          simp [List.nil_append, List.cons_append, List.append_assoc, arcIndexCons, arcIndexNil,
            ArcSineBaseLabel, nov21TwoNeFour, nov21FourNeTwo]))))

private def arcSineOutcome {E Ref A V State : Type}
    (decode : V → Option Bool)
    (observed : Option ((Except (Error E) V × FieldHeap Ref V) ×
      (State × List (ArcSineReceipt E Ref A V State)))) : Prop :=
  match observed with
  | none => True
  | some ((outcome, _), (_, history)) =>
      match outcome with
      | .ok value =>
            ArcSineCompleteWord (history.map (ArcSineLabel decode)) ∧
            (∀ receipt ∈ history, ∃ result, receipt.outcome = .ok result) ∧
            ∃ real imag last, history.getLast? = some last ∧
              last.call = .construct real imag ∧ last.outcome = .ok value
      | .error error =>
            (∃ word suffix, ArcSineCompleteWord word ∧
              history.map (fun receipt => ArcSineBaseLabel receipt.call) ++ suffix =
                word.map ArcSineEraseTest) ∧
            ∃ earlier last, history = earlier ++ [last] ∧
              (∀ receipt ∈ earlier, ∃ result, receipt.outcome = .ok result) ∧
              (last.outcome = .error error ∨
                (∃ result, last.outcome = .ok result ∧ ArcSineLocalError decode error last))

private theorem arcSineNotTrue (value : Bool) : ((!value) = true) ↔ value = false := by
  cases value <;> decide

private theorem arcSineNotFalse (value : Bool) : (¬ ((!value) = true)) ↔ value = true := by
  cases value <;> decide

local macro "finish_arcSineOutcome" : tactic => `(tactic|
  (dsimp only [arcSineOutcome] <;>
   (first | exact True.intro | (first
   | (refine ⟨?_, ?_, ?_⟩
      · apply arcSineWordsValid
        simp_all only [arcSineNotTrue, arcSineNotFalse, Bool.not_eq_true,
          Bool.not_eq_false, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
          ArcSineLabel, ArcSineIsTest, ArcSineBaseLabel, ite_true, ite_false,
          Bool.false_eq_true, Bool.true_eq_false] <;> decide
      · simp [List.mem_cons]
      · simp)
   | (constructor
      · nov21_asin_prefix
      · nov21_asin_last)))))

private theorem arcSineState_verified {E Ref A V State : Type}
    (view : V → FieldDescriptor Ref V) (ops : ArcSineOps (FieldM E Ref V State) A V)
    (z : Complex A) (heap : FieldHeap Ref V) (state : State) :
    arcSineState heap state ((arcSineComplex (E := E) view (arcSineObservedOps ops) z).run heap (state, [])) := by
  unfold arcSineComplex
  dsimp only [destructureTwo, arcSineCondition]
  simp only [nov21ArcSineDecode]
  nov21_asin_steps
  all_goals try contradiction
  all_goals finish_arcSineState

private theorem arcSineArgumentAudit_verified {E Ref A V State : Type}
    (view : V → FieldDescriptor Ref V) (ops : ArcSineOps (FieldM E Ref V State) A V)
    (z : Complex A) (heap : FieldHeap Ref V) (state : State) :
    arcSineArgumentAudit z ((arcSineComplex (E := E) view (arcSineObservedOps ops) z).run heap (state, [])) := by
  unfold arcSineComplex
  dsimp only [destructureTwo, arcSineCondition]
  simp only [nov21ArcSineDecode]
  nov21_asin_steps
  all_goals try contradiction
  all_goals finish_arcSineArgumentAudit

private theorem arcSineOutcome_verified {E Ref A V State : Type}
    (view : V → FieldDescriptor Ref V) (ops : ArcSineOps (FieldM E Ref V State) A V)
    (z : Complex A) (heap : FieldHeap Ref V) (state : State) :
    arcSineOutcome ops.boolValue ((arcSineComplex (E := E) view (arcSineObservedOps ops) z).run heap (state, [])) := by
  unfold arcSineComplex
  dsimp only [destructureTwo, arcSineCondition]
  simp only [nov21ArcSineDecode]
  nov21_asin_steps
  all_goals try contradiction
  all_goals try (rename (Except (Error E) V) => returned; cases returned)
  all_goals finish_arcSineOutcome

private theorem nov21FieldNativeReadCases {E Ref V S : Type}
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex)
    (heap : FieldHeap Ref V) (state : S) :
    ((getfieldFixed (m := FieldM E Ref V S) (E := E) view value index).run heap state =
      some ((.error (.typeError "getglobal"), heap), state)) ∨
    ((getfieldFixed (m := FieldM E Ref V S) (E := E) view value index).run heap state =
      some ((.error (.jl .boundsError), heap), state)) ∨
    ((getfieldFixed (m := FieldM E Ref V S) (E := E) view value index).run heap state =
      some ((.error .undefRefError, heap), state)) ∨
    (∃ actual,
      (getfieldFixed (m := FieldM E Ref V S) (E := E) view value index).run heap state =
        some ((.ok actual, heap), state)) := by
  have hp (a : FieldStorage V) :
      (pure a : FieldM E Ref V S (FieldStorage V)).run heap state = some ((.ok a, heap), state) := rfl
  have hg : (getThe (FieldHeap Ref V) : FieldM E Ref V S (FieldHeap Ref V)).run heap state =
      some ((.ok heap, heap), state) := rfl
  cases hv : view value with
  | moduleValue => left; simp only [getfieldFixed, hv]; rfl
  | immutableValue storage =>
      cases index <;> simp only [getfieldFixed, hv, nov21FieldBindRun, hp] <;>
        split <;> first
        | right; left; rfl
        | right; right; left; rfl
        | exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
  | mutableValue ref =>
      cases index <;> simp only [getfieldFixed, hv, nov21FieldBindRun, hg, hp] <;>
        split <;> first
        | right; left; rfl
        | right; right; left; rfl
        | exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))

private theorem logTotal_pure {E Ref V State A : Type} (value : A) :
    LogTotal (pure value : FieldM E Ref V State A) := by
  intro heap state
  exact ⟨((.ok value, heap), state), rfl⟩

private theorem logTotal_throw {E Ref V State A : Type} (error : Error E) :
    LogTotal (throwThe (Error E) error : FieldM E Ref V State A) := by
  intro heap state
  exact ⟨((.error error, heap), state), rfl⟩

private theorem logTotal_bind {E Ref V State A B : Type}
    (action : FieldM E Ref V State A) (next : A → FieldM E Ref V State B)
    (hfirst : LogTotal action) (hnext : ∀ value, LogTotal (next value)) :
    LogTotal (action >>= next) := by
  intro heap state
  obtain ⟨⟨⟨outcome, afterHeap⟩, afterState⟩, hrun⟩ := hfirst heap state
  cases outcome with
  | error error =>
      exact ⟨((.error error, afterHeap), afterState), by
        simp only [nov21FieldBindRun, hrun]⟩
  | ok value =>
      obtain ⟨result, hresult⟩ := hnext value afterHeap afterState
      exact ⟨result, by simp only [nov21FieldBindRun, hrun, hresult]⟩

private theorem logTotal_read {E Ref V State : Type}
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex) :
    LogTotal (getfieldFixed (m := FieldM E Ref V State) (E := E) view value index) := by
  intro heap state
  rcases nov21FieldNativeReadCases (E := E) view value index heap state with
    h | h | h | ⟨actual, h⟩
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩

private theorem arcSineCondition_total {E Ref A V S : Type}
    (ops : ArcSineOps (FieldM E Ref V S) A V) (value : V) :
    LogTotal (arcSineCondition (E := E) ops value) := by
  unfold arcSineCondition
  cases ops.boolValue value
  · exact logTotal_throw (.typeError "if")
  · exact logTotal_pure _

private theorem logTotal_ite {E Ref V State A : Type} (p : Prop) [Decidable p]
    (yes no : FieldM E Ref V State A) (hy : LogTotal yes) (hn : LogTotal no) :
    LogTotal (if p then yes else no) := by
  by_cases h : p
  · simpa only [if_pos h] using hy
  · simpa only [if_neg h] using hn

private theorem arcSine_total {E Ref A V State : Type}
    (ops : ArcSineOps (FieldM E Ref V State) A V)
    (view : V → FieldDescriptor Ref V) (z : Complex A)
    (h : ∀ call, LogTotal (ops.selected call)) :
    LogTotal (arcSineComplex (E := E) view ops z) := by
  unfold arcSineComplex
  dsimp only [destructureTwo]
  repeat' first
  | apply arcSineCondition_total
  | apply logTotal_read
  | apply logTotal_pure
  | apply logTotal_throw
  | exact h _
  | apply logTotal_bind
  | apply logTotal_ite
  | split
  | intro

theorem ArcSineCompleteEffectsReasonable_proven : ArcSineCompleteEffects := by
  intro E Ref A V State view ops z heap state
  change nov21ArcSineAudit ops.boolValue z heap state
      ((arcSineComplex (E := E) view (arcSineObservedOps ops) z).run heap (state, [])) ∧
    ((∀ call h s, (ops.selected call).run h s ≠ none) →
      (arcSineComplex (E := E) view ops z).run heap state ≠ none)
  constructor
  · have hs := arcSineState_verified view ops z heap state
    have ha := arcSineArgumentAudit_verified view ops z heap state
    have ho := arcSineOutcome_verified view ops z heap state
    cases hrun : ((arcSineComplex (E := E) view (arcSineObservedOps ops) z).run heap (state, [])) with
    | none => exact True.intro
    | some result =>
        rcases result with ⟨⟨outcome, finalHeap⟩, finalState, history⟩
        rw [hrun] at hs ha ho
        exact ⟨hs, ha, ho⟩
  · intro htotal hnone
    have hselected (call : ArcSineCall A V) : LogTotal (ops.selected call) := by
      intro h s
      cases hr : (ops.selected call).run h s with
      | none => exact False.elim (htotal call h s hr)
      | some result => exact ⟨result, rfl⟩
    obtain ⟨result, hresult⟩ := arcSine_total ops view z hselected heap state
    rw [hnone] at hresult
    cases hresult

theorem ArcSineCompleteEffects_proven : ArcSineCompleteEffects :=
  ArcSineCompleteEffectsReasonable_proven


end JuliaLean.Proofs.base.complex.Models2Group9
