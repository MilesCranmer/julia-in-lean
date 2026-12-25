import JuliaLean.Proofs.base.rational.UnaryEffects

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError)
open JuliaLean.base.abstractarray.Models1Group1 (TypeAssertion)

/-- Observer-only call identities, shared by checked and wrapping addition.
Source: base/rational.jl:415-422,424-431. -/
inductive RationalAdditionStage where
  | promotion
  | infinite
  | equality
  | denominatorPromotion
  | reduction
  | leftProduct
  | rightProduct
  | addition
  | constructor
  deriving DecidableEq, BEq, Repr

/-- Private evidence of original operands, actual intermediate returns and
first failure. Only world is visible to arbitrary selected implementations.
Source: base/rational.jl:415-422,424-431. -/
structure RationalAdditionObservation (World X Y P Other Q DX DY Left Right Num NotPair NotBool : Type) where
  world : World
  trace : List RationalAdditionStage
  promotionArguments : Option (Rational X × Rational Y)
  promotedRationals : Option (Rational P × Rational P)
  infiniteArgument : Option (Rational X)
  infiniteResult : Option Bool
  equalityArguments : Option (Rational X × Rational Y)
  equalityResult : Option Bool
  equalityWorld : Option (World × Nat)
  denominatorArguments : Option (X × Y)
  promotedDenominators : Option (Q × Q)
  divgcdArguments : Option (Q × Q)
  reducedDenominators : Option (DX × DY)
  leftArguments : List (X × DY)
  leftReturned : List Left
  leftSumWitnesses : List (Option Num)
  rightArguments : Option (Y × DX)
  rightPriorLeft : List Left
  rightReturned : Option Right
  additionArguments : Option (Left × Right)
  additionReturned : Option Num
  constructorArguments : Option (Num × Left)
  constructorReturned : Option (RationalArithmeticValue P Other × World × Nat)
  firstFailure : Option (ArrayError × World × Nat)
  firstRejected : Option (World × Nat)

/-- Observe the actual selected call, including throwing attempts and the
mutated world they leave; never overwrite the first exception.
Source: base/rational.jl:415-422,424-431. -/
def observeRationalAdditionStep {World X Y P Other Q DX DY Left Right Num NotPair NotBool A : Type}
    (stage : RationalAdditionStage) (action : EStateM ArrayError World A)
    (record : A → RationalAdditionObservation World X Y P Other Q DX DY Left Right Num NotPair NotBool → RationalAdditionObservation World X Y P Other Q DX DY Left Right Num NotPair NotBool) :
    EStateM ArrayError (RationalAdditionObservation World X Y P Other Q DX DY Left Right Num NotPair NotBool) A :=
  fun observed =>
    let trace := observed.trace ++ [stage]
    match action observed.world with
    | .ok value after =>
        .ok value (record value { observed with world := after, trace := trace })
    | .error error after =>
        .error error { observed with world := after, trace := trace, firstFailure := match observed.firstFailure with
            | none => some (error, after, trace.length)
            | some first => some first }

/-- Observe an explicit pair or Bool assertion without performing the check
inside the observer. The actual model retains responsibility for TypeError.
Source: base/rational.jl:416-417,425-426. -/
def observeRationalAdditionAssertion {World X Y P Other Q DX DY Left Right Num NotPair NotBool A Bad : Type}
    (record : A → RationalAdditionObservation World X Y P Other Q DX DY Left Right Num NotPair NotBool → RationalAdditionObservation World X Y P Other Q DX DY Left Right Num NotPair NotBool)
    (value : TypeAssertion A Bad) (observed : RationalAdditionObservation World X Y P Other Q DX DY Left Right Num NotPair NotBool) :
    RationalAdditionObservation World X Y P Other Q DX DY Left Right Num NotPair NotBool :=
  match value with
  | .accepted actual => record actual observed
  | .rejected _ =>
      { observed with firstRejected := match observed.firstRejected with
          | none => some (observed.world, observed.trace.length)
          | some first => some first }

/-- Independent original-operand, intermediate-result and demand invariants.
The first promotion is mandatory, guards use original x/y, and arithmetic
uses original fields plus actual reduced denominators. The sum-witness
condition forbids the denominator multiplication before numerator addition.
Source: base/rational.jl:415-422,424-431. -/
def RationalAdditionProvenance {World X Y P Other Q DX DY Left Right Num NotPair NotBool : Type}
    (x : Rational X) (y : Rational Y) (observed : RationalAdditionObservation World X Y P Other Q DX DY Left Right Num NotPair NotBool) : Prop :=
  observed.trace.head? = some .promotion ∧ observed.trace.count .promotion = 1 ∧
  (∀ stage, observed.trace.count stage ≤ if stage = .leftProduct then 2 else 1) ∧
  observed.promotionArguments = some (x, y) ∧
  (observed.infiniteArgument = none ∨ observed.infiniteArgument = some x) ∧
  (observed.equalityArguments = none ∨ observed.equalityArguments = some (x, y)) ∧
  (observed.denominatorArguments = none ∨ observed.denominatorArguments = some (x.den, y.den)) ∧
  (match observed.promotedRationals with
   | none => observed.trace.count .infinite = 0 ∧ observed.trace.count .equality = 0 ∧
       observed.trace.count .denominatorPromotion = 0
   | some _ => observed.trace.count .infinite = 1) ∧
  (match observed.infiniteResult with
   | none => observed.trace.count .equality = 0 ∧ observed.trace.count .denominatorPromotion = 0
   | some false => observed.trace.count .equality = 0 ∧ observed.trace.count .denominatorPromotion = 1
   | some true => observed.trace.count .equality = 1 ∧
       match observed.equalityResult with
       | none => observed.trace.count .denominatorPromotion = 0
       | some true => observed.trace.count .denominatorPromotion = 0 ∧
           observed.trace.count .reduction = 0 ∧ observed.trace.count .leftProduct = 0 ∧
           observed.trace.count .rightProduct = 0 ∧ observed.trace.count .addition = 0 ∧
           observed.trace.count .constructor = 0
       | some false => observed.trace.count .denominatorPromotion = 1) ∧
  (match observed.divgcdArguments with
   | none => True
   | some actual => observed.promotedDenominators = some actual) ∧
  (match observed.reducedDenominators with
   | none => observed.leftArguments = [] ∧ observed.rightArguments = none
   | some (xd, yd) =>
       (∃ tail, observed.leftArguments ++ tail = [(x.num, yd), (x.den, yd)]) ∧
       (observed.rightArguments = none ∨ observed.rightArguments = some (y.num, xd))) ∧
  (observed.rightArguments.isSome = true → observed.rightPriorLeft.length = 1) ∧
  (match observed.leftSumWitnesses with
   | [] => True
   | [none] => True
   | [none, some sum] => observed.additionReturned = some sum
   | _ => False) ∧
  (match observed.additionArguments with
   | none => True
   | some (left, right) => observed.leftReturned.head? = some left ∧
       observed.rightReturned = some right) ∧
  (match observed.constructorArguments with
   | none => True
   | some (numerator, denominator) => observed.additionReturned = some numerator ∧
       (observed.leftReturned.drop 1).head? = some denominator)

/-- Outcome provenance for either actual arithmetic family. The early
Rational result must be the exact first promoted value and equality-call
world. A constructor result uses the same runtime carrier and may itself be
Rational. Failures preserve the first selected error or explicit assertion
world/index, without any later selected call or rollback.
Source: base/rational.jl:415-422,424-431. -/
def RationalAdditionOutcome {World X Y P Other Q DX DY Left Right Num NotPair NotBool : Type}
    (x : Rational X) (y : Rational Y) :
    EStateM.Result ArrayError (RationalAdditionObservation World X Y P Other Q DX DY Left Right Num NotPair NotBool) (RationalArithmeticValue P Other) → Prop
  | .ok result observed =>
      RationalAdditionProvenance x y observed ∧
      observed.firstFailure = none ∧ observed.firstRejected = none ∧
      (match observed.constructorReturned with
       | some (actual, after, index) =>
           result = actual ∧ observed.world = after ∧ observed.trace.length = index
       | none =>
           ∃ xp yp, observed.promotedRationals = some (xp, yp) ∧
             observed.infiniteResult = some true ∧ observed.equalityResult = some true ∧
             result = .rational xp ∧
             observed.equalityWorld = some (observed.world, observed.trace.length))
  | .error error observed =>
      RationalAdditionProvenance x y observed ∧ observed.constructorReturned = none ∧
      (match observed.firstFailure with
       | some (first, after, index) =>
           error = first ∧ observed.world = after ∧ observed.trace.length = index
       | none => ∃ after index, observed.firstRejected = some (after, index) ∧
           error = .showError .typeError ∧ observed.world = after ∧ observed.trace.length = index)

/-- Empty private evidence with the original real world. This is specification
instrumentation, not a runtime initialization performed by the Julia method.
Source: base/rational.jl:415-422,424-431. -/
def initialRationalAdditionObservation {World X Y P Other Q DX DY Left Right Num NotPair NotBool : Type}
    (initial : World) : RationalAdditionObservation World X Y P Other Q DX DY Left Right Num NotPair NotBool := {
  world := initial, trace := [], promotionArguments := none, promotedRationals := none, infiniteArgument := none, infiniteResult := none, equalityArguments := none, equalityResult := none, equalityWorld := none, denominatorArguments := none, promotedDenominators := none, divgcdArguments := none, reducedDenominators := none, leftArguments := [], leftReturned := [], leftSumWitnesses := [], rightArguments := none, rightPriorLeft := [], rightReturned := none, additionArguments := none, additionReturned := none, constructorArguments := none, constructorReturned := none, firstFailure := none, firstRejected := none }

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError)

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError)
open JuliaLean.base.abstractarray.Models1Group1 (TypeAssertion)

/-- Private call categories. Ordinary early negation is distinct from the
later wrapping arithmetic. Source: base/rational.jl:442-449. -/
inductive RationalWrappingSubtractionStage where
  | promote | infinite | negate | equal | denominators | reduce
  | leftProduct | rightProduct | subtract | construct
  deriving DecidableEq, BEq, Repr

/-- Private original arguments, actual returned intermediates and failure
worlds, hidden from selected operations. Source: base/rational.jl:442-449. -/
structure RationalWrappingSubtractionObservation
    (World X Y P Other Negated Q DX DY Left Right Num : Type) where
  world : World
  lastWorld : Option World
  trace : List RationalWrappingSubtractionStage
  promotionArguments : Option (Rational X × Rational Y)
  promoted : Option (Rational P × Rational P)
  infiniteArgument : Option (Rational X)
  infinite : Option Bool
  negateArgument : Option (Rational Y)
  negated : Option Negated
  equalityArguments : Option (Rational X × Negated)
  equal : Option Bool
  denominatorArguments : Option (X × Y)
  denominators : Option (Q × Q)
  reductionArguments : Option (Q × Q)
  reduced : Option (DX × DY)
  leftArguments : List (X × DY)
  leftProducts : List Left
  rightArguments : Option (Y × DX)
  rightProduct : Option Right
  subtractionArguments : Option (Left × Right)
  numerator : Option Num
  constructorArguments : Option (Num × Left)
  returned : Option (RationalArithmeticValue P Other × World)
  firstFailure : Option (ArrayError × World × Nat)
  firstRejected : Option (World × Nat)

/-- Observe an actual selected operation once, retaining its completed world
on success and failure. No expected execution is replayed.
Source: base/rational.jl:442-449. -/
def observeRationalWrappingSubtractionStep
    {World X Y P Other Negated Q DX DY Left Right Num A : Type}
    (stage : RationalWrappingSubtractionStage) (action : EStateM ArrayError World A)
    (record : A → RationalWrappingSubtractionObservation
      World X Y P Other Negated Q DX DY Left Right Num →
      RationalWrappingSubtractionObservation World X Y P Other Negated Q DX DY Left Right Num) :
    EStateM ArrayError
      (RationalWrappingSubtractionObservation World X Y P Other Negated Q DX DY Left Right Num) A :=
  fun observed =>
    let trace := observed.trace ++ [stage]
    match action observed.world with
    | .ok result after =>
        .ok result (record result { observed with world := after, lastWorld := some after, trace := trace })
    | .error error after =>
        .error error { observed with world := after, lastWorld := some after, trace := trace, firstFailure := match observed.firstFailure with
            | none => some (error, after, trace.length)
            | some first => some first }

/-- Record a tagged return before its actual source assertion. This handles
both the promoted tuple and conditional Bool assertions without performing
either assertion inside the observer. Source: base/rational.jl:442-449. -/
def observeRationalWrappingSubtractionTag
    {World X Y P Other Negated Q DX DY Left Right Num A NotA : Type}
    (record : A → RationalWrappingSubtractionObservation
      World X Y P Other Negated Q DX DY Left Right Num →
      RationalWrappingSubtractionObservation World X Y P Other Negated Q DX DY Left Right Num)
    (value : TypeAssertion A NotA)
    (observed : RationalWrappingSubtractionObservation
      World X Y P Other Negated Q DX DY Left Right Num) :=
  match value with
  | .accepted result => record result observed
  | .rejected _ =>
      { observed with firstRejected := match observed.firstRejected with
          | none => some (observed.world, observed.trace.length)
          | some first => some first }

/-- Independent operand and actual-result links, bounded calls and partial
order. Prefix constraints forbid construction or denominator multiplication
before the numerator arithmetic completes. They also forbid ordinary
negation when the first condition is false. No full expected trace or
arithmetic/promotion law is supplied. Source: base/rational.jl:442-449. -/
def RationalWrappingSubtractionProvenance
    {World X Y P Other Negated Q DX DY Left Right Num : Type}
    (x : Rational X) (y : Rational Y)
    (observed : RationalWrappingSubtractionObservation
      World X Y P Other Negated Q DX DY Left Right Num) : Prop :=
  observed.trace.head? = some .promote ∧
  observed.promotionArguments = some (x, y) ∧
  observed.lastWorld = some observed.world ∧
  (∀ stage, observed.trace.count stage ≤
    (if stage = .leftProduct then 2 else 1)) ∧
  (∀ value ∈ observed.infiniteArgument.toList, value = x) ∧
  (∀ value ∈ observed.negateArgument.toList, value = y) ∧
  (∀ pair ∈ observed.equalityArguments.toList,
    pair.1 = x ∧ observed.negated = some pair.2) ∧
  (∀ pair ∈ observed.denominatorArguments.toList, pair = (x.den, y.den)) ∧
  (∀ pair ∈ observed.reductionArguments.toList, observed.denominators = some pair) ∧
  (match observed.reduced with
    | none => observed.leftArguments = [] ∧ observed.rightArguments = none
    | some (xd, yd) =>
        (∃ tail, observed.leftArguments ++ tail = [(x.num, yd), (x.den, yd)]) ∧
        (∀ pair ∈ observed.rightArguments.toList, pair = (y.num, xd))) ∧
  (∀ pair ∈ observed.subtractionArguments.toList,
    observed.leftProducts.head? = some pair.1 ∧ observed.rightProduct = some pair.2) ∧
  (∀ pair ∈ observed.constructorArguments.toList,
    observed.numerator = some pair.1 ∧ observed.leftProducts[1]? = some pair.2) ∧
  (observed.infinite = some false → observed.trace.count .negate = 0 ∧
    observed.trace.count .equal = 0) ∧
  (observed.equal = some true → observed.trace.count .denominators = 0 ∧
    observed.trace.count .reduce = 0 ∧ observed.trace.count .leftProduct = 0 ∧
    observed.trace.count .rightProduct = 0 ∧ observed.trace.count .subtract = 0 ∧
    observed.trace.count .construct = 0) ∧
  (∀ (before afterTrace : List RationalWrappingSubtractionStage) stage,
    observed.trace = before ++ stage :: afterTrace →
      match stage with
      | .promote => before = []
      | .infinite => before.count .promote = 1 ∧ observed.promoted.isSome = true
      | .negate => before.count .infinite = 1 ∧ observed.infinite = some true
      | .equal => before.count .negate = 1 ∧ observed.negated.isSome = true
      | .denominators => before.count .infinite = 1 ∧
          (observed.infinite = some false ∨ observed.equal = some false)
      | .reduce => before.count .denominators = 1 ∧ observed.denominators.isSome = true
      | .leftProduct => before.count .reduce = 1 ∧
          (before.count .leftProduct = 0 ∨
            (before.count .leftProduct = 1 ∧ before.count .subtract = 1))
      | .rightProduct => before.count .leftProduct = 1
      | .subtract => before.count .leftProduct = 1 ∧ before.count .rightProduct = 1
      | .construct => before.count .leftProduct = 2 ∧ before.count .rightProduct = 1 ∧
          before.count .subtract = 1)

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- Private operation categories for both generated instances.
Source: base/rational.jl:451-458. -/
inductive RationalRemainderStage where
  | promote | reduce | leftProduct | rightProduct | remainder | construct
  deriving DecidableEq, BEq, Repr

/-- Private observed operands, actual results and first-failure world.
The record is never exposed to the selected implementations.
Source: base/rational.jl:451-458. -/
structure RationalRemainderObservation (Error World X Y Q DX DY Left Right Num R : Type) where
  world : World
  lastWorld : Option World
  trace : List RationalRemainderStage
  promotionArguments : Option (X × Y)
  promoted : Option (Q × Q)
  reductionArguments : Option (Q × Q)
  reduced : Option (DX × DY)
  leftArguments : List (X × DY)
  leftProducts : List Left
  rightArguments : Option (Y × DX)
  rightProduct : Option Right
  operation : Option RationalRemainderOperator
  remainderArguments : Option (Left × Right)
  numerator : Option Num
  constructorArguments : Option (Num × Left)
  returned : Option (R × World)
  firstFailure : Option (Error × World × Nat)

/-- Record one actual selected call, preserving its completed world and
immutable first failure. No callback is replayed as an expected value.
Source: base/rational.jl:451-458. -/
def observeRationalRemainderStep
    {Error World X Y Q DX DY Left Right Num R A : Type}
    (stage : RationalRemainderStage) (action : EStateM Error World A)
    (record : A → RationalRemainderObservation Error World X Y Q DX DY Left Right Num R →
      RationalRemainderObservation Error World X Y Q DX DY Left Right Num R) :
    EStateM Error (RationalRemainderObservation Error World X Y Q DX DY Left Right Num R) A :=
  fun observed =>
    let trace := observed.trace ++ [stage]
    match action observed.world with
    | .ok result after =>
        .ok result (record result { observed with world := after, lastWorld := some after, trace := trace })
    | .error error after =>
        .error error { observed with world := after, lastWorld := some after, trace := trace, firstFailure := match observed.firstFailure with
            | none => some (error, after, trace.length)
            | some first => some first }

/-- Independently constrain fixed operator identity, original denominators,
actual promotion/reduction results and multiplication/remainder data flow.
Counts and prefix partial order forbid premature denominator multiplication
or construction without listing a complete expected execution trace.
Source: base/rational.jl:451-458. -/
def RationalRemainderProvenance {Error World X Y Q DX DY Left Right Num R : Type}
    (operation : RationalRemainderOperator) (x : Rational X) (y : Rational Y)
    (observed : RationalRemainderObservation Error World X Y Q DX DY Left Right Num R) : Prop :=
  observed.trace.head? = some .promote ∧
  observed.promotionArguments = some (x.den, y.den) ∧
  observed.lastWorld = some observed.world ∧
  (∀ stage, observed.trace.count stage ≤ (if stage = .leftProduct then 2 else 1)) ∧
  (∀ pair ∈ observed.reductionArguments.toList, observed.promoted = some pair) ∧
  (match observed.reduced with
    | none => observed.leftArguments = [] ∧ observed.rightArguments = none
    | some (xd, yd) =>
        (∃ tail, observed.leftArguments ++ tail = [(x.num, yd), (x.den, yd)]) ∧
        (∀ pair ∈ observed.rightArguments.toList, pair = (y.num, xd))) ∧
  (∀ selected ∈ observed.operation.toList, selected = operation) ∧
  (∀ pair ∈ observed.remainderArguments.toList,
    observed.leftProducts.head? = some pair.1 ∧ observed.rightProduct = some pair.2) ∧
  (∀ pair ∈ observed.constructorArguments.toList,
    observed.numerator = some pair.1 ∧ observed.leftProducts[1]? = some pair.2) ∧
  (∀ (before afterTrace : List RationalRemainderStage) stage,
    observed.trace = before ++ stage :: afterTrace →
      match stage with
      | .promote => before = []
      | .reduce => before.count .promote = 1 ∧ observed.promoted.isSome = true
      | .leftProduct => before.count .reduce = 1 ∧ observed.reduced.isSome = true ∧
          (before.count .leftProduct = 0 ∨
            (before.count .leftProduct = 1 ∧ before.count .remainder = 1))
      | .rightProduct => before.count .leftProduct = 1
      | .remainder => before.count .leftProduct = 1 ∧ before.count .rightProduct = 1
      | .construct => before.count .leftProduct = 2 ∧ before.count .rightProduct = 1 ∧
          before.count .remainder = 1)

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10
open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- Private actual-call observations. Source: base/rational.jl:460-466. -/
structure RationalIntegerScalarObservation
    (Error World S Y Product Numerator R : Type) where
  world : World
  calls : Nat
  multiplyCalls : Nat
  combineCalls : Nat
  storageCalls : Nat
  multiplyArguments : Option (S × Y)
  product : Option Product
  combineArguments : Option (RationalIntegerOperation × S × Product)
  combined : Option Numerator
  storageArguments : Option (Numerator × S)
  returned : Option (R × World)
  firstFailure : Option (Error × World × Nat)

/-- Observe a selected action and immutable first failure, with no callee
law. Only world reaches user dispatch. Source: base/rational.jl:460-466. -/
def observeRationalIntegerScalarStep
    {Error World S Y Product Numerator R A : Type}
    (action : EStateM Error World A)
    (record : A → RationalIntegerScalarObservation Error World S Y Product Numerator R →
      RationalIntegerScalarObservation Error World S Y Product Numerator R) :
    EStateM Error (RationalIntegerScalarObservation Error World S Y Product Numerator R) A :=
  fun observed =>
    let index := observed.calls + 1
    match action observed.world with
    | .ok value after =>
        .ok value (record value { observed with world := after, calls := index })
    | .error error after =>
        .error error { observed with world := after, calls := index, firstFailure := match observed.firstFailure with
            | none => some (error, after, index)
            | some earlier => some earlier }

/-- Instrument actual arguments and returns. Source: base/rational.jl:460-466. -/
def observeRationalIntegerScalar {Error World S Y Product Numerator R : Type}
    (ops : RationalIntegerScalarOps (EStateM Error World) S Y Product Numerator R) :
    RationalIntegerScalarOps
      (EStateM Error (RationalIntegerScalarObservation Error World S Y Product Numerator R))
      S Y Product Numerator R where
  checkedMul denominator scalar := fun observed =>
    observeRationalIntegerScalarStep (ops.checkedMul denominator scalar)
      (fun product after => { after with product := some product })
      { observed with multiplyCalls := observed.multiplyCalls + 1, multiplyArguments := some (denominator, scalar) }
  combine operation numerator product := fun observed =>
    observeRationalIntegerScalarStep (ops.combine operation numerator product)
      (fun result after => { after with combined := some result })
      { observed with combineCalls := observed.combineCalls + 1, combineArguments := some (operation, numerator, product) }
  unsafeRational numerator denominator := fun observed =>
    observeRationalIntegerScalarStep (ops.unsafeRational numerator denominator)
      (fun result after => { after with returned := some (result, after.world) })
      { observed with storageCalls := observed.storageCalls + 1, storageArguments := some (numerator, denominator) }

/-- Independent field/operator identities, stage counts and actual-result
links. Source: base/rational.jl:460-466. -/
def RationalIntegerScalarInvariant {Error World S Y Product Numerator R : Type}
    (operation : RationalIntegerOperation) (x : Rational S) (y : Y)
    (observed : RationalIntegerScalarObservation Error World S Y Product Numerator R) : Prop :=
  observed.calls = observed.multiplyCalls + observed.combineCalls + observed.storageCalls ∧
  observed.multiplyCalls = 1 ∧ observed.multiplyArguments = some (x.den, y) ∧
  observed.combineCalls ≤ 1 ∧ observed.storageCalls ≤ 1 ∧
  (match observed.product with
  | none => observed.combineCalls = 0 ∧ observed.storageCalls = 0
  | some product => observed.combineCalls = 1 ∧
      observed.combineArguments = some (operation, x.num, product)) ∧
  (match observed.combined with
  | none => observed.storageCalls = 0
  | some numerator => observed.storageCalls = 1 ∧
      observed.storageArguments = some (numerator, x.den))

/-- All four generated operators, raw Rational fields, Integer families,
selected implementations, return types and worlds are admitted. Success
preserves the actual constructor result/world; failure preserves the first
selected exception/world/index with no later call. No promotion, arithmetic,
normalization, purity or callee law is assumed. Source: base/rational.jl:460-466. -/
def RationalIntegerScalarEffects : Prop :=
  ∀ (Error World S Y Product Numerator R : Type)
    (ops : RationalIntegerScalarOps (EStateM Error World) S Y Product Numerator R)
    (operation : RationalIntegerOperation) (x : Rational S) (y : Y) (initial : World),
    let observation : RationalIntegerScalarObservation Error World S Y Product Numerator R := {
      world := initial, calls := 0, multiplyCalls := 0, combineCalls := 0, storageCalls := 0, multiplyArguments := none, product := none, combineArguments := none, combined := none, storageArguments := none, returned := none, firstFailure := none }
    match rationalIntegerScalar (observeRationalIntegerScalar ops)
        operation x y observation with
    | .ok result observed =>
        RationalIntegerScalarInvariant operation x y observed ∧
        observed.storageCalls = 1 ∧ observed.returned = some (result, observed.world) ∧
        observed.firstFailure = none
    | .error error observed =>
        RationalIntegerScalarInvariant operation x y observed ∧ observed.returned = none ∧
        observed.firstFailure = some (error, observed.world, observed.calls)

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- Private observations shared by generated Integer/Rational operations.
Actual selected values and operator tokens are retained separately from
World, which is the only state visible to selected implementations.
Source: base/rational.jl:469-471,476-478. -/
structure IntegerRationalOperationObservation
    (Error World Operator X Y Product Num R : Type) where
  world : World
  calls : Nat
  multiplyCalls : Nat
  combineCalls : Nat
  constructorCalls : Nat
  multiplyArguments : Option (X × Y)
  product : Option Product
  combineArguments : Option (Operator × Product × X)
  productsAtCombine : Option Nat
  numerator : Option Num
  constructorArguments : Option (Num × X)
  countsAtConstruction : Option (Nat × Nat)
  returned : Option (R × World)
  firstFailure : Option (Error × World × Nat)

/-- Observe one selected operation without knowing its arithmetic or the
generated body. Throwing attempts count and the first failure stays fixed.
Source: base/rational.jl:469-471,476-478. -/
def observeIntegerRationalOperationStep
    {Error World Operator X Y Product Num R A : Type}
    (action : EStateM Error World A)
    (record : A → IntegerRationalOperationObservation Error World Operator X Y Product Num R →
      IntegerRationalOperationObservation Error World Operator X Y Product Num R) :
    EStateM Error
      (IntegerRationalOperationObservation Error World Operator X Y Product Num R) A :=
  fun observed =>
    let index := observed.calls + 1
    match action observed.world with
    | .ok value after =>
        .ok value (record value { observed with world := after, calls := index })
    | .error error after =>
        .error error { observed with world := after, calls := index, firstFailure := match observed.firstFailure with
            | none => some (error, after, index)
            | some first => some first }

/-- Independent field/operand identities, actual-result links, call limits
and prerequisite counts. Product is the first combine operand; the original
numerator is second, and construction retains the original raw denominator.
No common promoted type, numeric law or expected execution is supplied.
Source: base/rational.jl:469-471,476-478. -/
def IntegerRationalOperationProvenance
    {Error World Operator X Y Product Num R : Type}
    (operator : Operator) (y : Y) (x : Rational X)
    (observed : IntegerRationalOperationObservation Error World Operator X Y Product Num R) : Prop :=
  observed.calls = observed.multiplyCalls + observed.combineCalls + observed.constructorCalls ∧
  observed.multiplyCalls = 1 ∧ observed.multiplyArguments = some (x.den, y) ∧
  observed.combineCalls ≤ 1 ∧ observed.constructorCalls ≤ 1 ∧
  (match observed.product with
   | none => observed.combineCalls = 0 ∧ observed.combineArguments = none
   | some product => observed.combineCalls = 1 ∧
       observed.combineArguments = some (operator, product, x.num) ∧
       observed.productsAtCombine = some 1) ∧
  (match observed.numerator with
   | none => observed.constructorCalls = 0 ∧ observed.constructorArguments = none
   | some numerator => observed.constructorCalls = 1 ∧
       observed.constructorArguments = some (numerator, x.den) ∧
       observed.countsAtConstruction = some (1, 1))

/-- Instrument selected checked multiplication, fixed-token checked
addition/subtraction and unsafe construction, retaining all actual effects.
Source: base/rational.jl:469-471; generator467-473. -/
def observeIntegerRationalChecked
    {Error World X Y Product Num R : Type}
    (ops : IntegerRationalCheckedOps (EStateM Error World) X Y Product Num R) :
    IntegerRationalCheckedOps
      (EStateM Error
        (IntegerRationalOperationObservation Error World IntegerRationalCheckedOperator X Y Product Num R))
      X Y Product Num R where
  checkedMultiply denominator integer := fun observed =>
    observeIntegerRationalOperationStep (ops.checkedMultiply denominator integer)
      (fun result after => { after with product := some result })
      { observed with multiplyCalls := observed.multiplyCalls + 1, multiplyArguments := some (denominator, integer) }
  checkedCombine operator product numerator := fun observed =>
    observeIntegerRationalOperationStep (ops.checkedCombine operator product numerator)
      (fun result after => { after with numerator := some result })
      { observed with combineCalls := observed.combineCalls + 1, combineArguments := some (operator, product, numerator), productsAtCombine := some observed.multiplyCalls }
  unsafeRational numerator denominator := fun observed =>
    observeIntegerRationalOperationStep (ops.unsafeRational numerator denominator)
      (fun result after => { after with returned := some (result, after.world) })
      { observed with constructorCalls := observed.constructorCalls + 1, constructorArguments := some (numerator, denominator), countsAtConstruction := some (observed.multiplyCalls, observed.combineCalls) }

/-- Both generated operators, all raw Rational/Integer inputs and every
selected implementation are admitted. Actual operand/token provenance,
ordered prerequisites and final selected result/world are preserved, and
first errors stop at their exact world/index. No arithmetic, native-only,
normalization, promotion or callee-correctness premise is assumed.
Source: base/rational.jl:469-471; generator467-473. -/
def IntegerRationalCheckedEffects : Prop :=
  ∀ (Error World X Y Product Num R : Type)
    (ops : IntegerRationalCheckedOps (EStateM Error World) X Y Product Num R)
    (operator : IntegerRationalCheckedOperator) (y : Y) (x : Rational X) (initial : World),
    let observation : IntegerRationalOperationObservation
        Error World IntegerRationalCheckedOperator X Y Product Num R := {
      world := initial, calls := 0, multiplyCalls := 0, combineCalls := 0, constructorCalls := 0, multiplyArguments := none, product := none, combineArguments := none, productsAtCombine := none, numerator := none, constructorArguments := none, countsAtConstruction := none, returned := none, firstFailure := none }
    let execution := match operator with
      | .add => addIntegerRationalChecked (observeIntegerRationalChecked ops) y x observation
      | .sub => subtractIntegerRationalChecked (observeIntegerRationalChecked ops) y x observation
    match execution with
    | .ok result observed =>
        IntegerRationalOperationProvenance operator y x observed ∧
        observed.constructorCalls = 1 ∧
        observed.returned = some (result, observed.world) ∧ observed.firstFailure = none
    | .error error observed =>
        IntegerRationalOperationProvenance operator y x observed ∧ observed.returned = none ∧
        observed.firstFailure = some (error, observed.world, observed.calls)

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- Observe the actual checked product, fixed-token heterogeneous rem/mod
and normal Rational constructor using private shared operand observations.
No common promoted type or unsafe-constructor substitution is introduced.
Source: base/rational.jl:476-478; generator474-480. -/
def observeIntegerRationalRemainder {Error World X Y Product Num R : Type}
    (ops : IntegerRationalRemainderOps (EStateM Error World) X Y Product Num R) :
    IntegerRationalRemainderOps
      (EStateM Error
        (IntegerRationalOperationObservation Error World RationalRemainderOperator X Y Product Num R))
      X Y Product Num R where
  checkedMultiply denominator integer := fun observed =>
    observeIntegerRationalOperationStep (ops.checkedMultiply denominator integer)
      (fun result after => { after with product := some result })
      { observed with multiplyCalls := observed.multiplyCalls + 1, multiplyArguments := some (denominator, integer) }
  remainder operator product numerator := fun observed =>
    observeIntegerRationalOperationStep (ops.remainder operator product numerator)
      (fun result after => { after with numerator := some result })
      { observed with combineCalls := observed.combineCalls + 1, combineArguments := some (operator, product, numerator), productsAtCombine := some observed.multiplyCalls }
  rational numerator denominator := fun observed =>
    observeIntegerRationalOperationStep (ops.rational numerator denominator)
      (fun result after => { after with returned := some (result, after.world) })
      { observed with constructorCalls := observed.constructorCalls + 1, constructorArguments := some (numerator, denominator), countsAtConstruction := some (observed.multiplyCalls, observed.combineCalls) }

/-- Both generated rem/mod bodies retain their distinct fixed tokens,
actual heterogeneous checked-product/remainder types, original raw fields,
normal constructor result/world and first-error stopping index. All selected
implementations and runtime carriers are quantified without a numeric law,
normalization premise, assumed promotion or native-only restriction.
Source: base/rational.jl:476-478; generator474-480. -/
def IntegerRationalRemainderEffects : Prop :=
  ∀ (Error World X Y Product Num R : Type)
    (ops : IntegerRationalRemainderOps (EStateM Error World) X Y Product Num R)
    (operator : RationalRemainderOperator) (y : Y) (x : Rational X) (initial : World),
    let observation : IntegerRationalOperationObservation
        Error World RationalRemainderOperator X Y Product Num R := {
      world := initial, calls := 0, multiplyCalls := 0, combineCalls := 0, constructorCalls := 0, multiplyArguments := none, product := none, combineArguments := none, productsAtCombine := none, numerator := none, constructorArguments := none, countsAtConstruction := none, returned := none, firstFailure := none }
    let execution := match operator with
      | .rem => remIntegerRational (observeIntegerRationalRemainder ops) y x observation
      | .mod => modIntegerRational (observeIntegerRationalRemainder ops) y x observation
    match execution with
    | .ok result observed =>
        IntegerRationalOperationProvenance operator y x observed ∧
        observed.constructorCalls = 1 ∧
        observed.returned = some (result, observed.world) ∧ observed.firstFailure = none
    | .error error observed =>
        IntegerRationalOperationProvenance operator y x observed ∧ observed.returned = none ∧
        observed.firstFailure = some (error, observed.world, observed.calls)

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10
open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- Private evidence of both cross-cancellations and ordered products.
Only the real world is visible to selected implementations.
Source: base/rational.jl:482-486. -/
structure RationalMultiplyObservation (Error World X Y P A B Product R : Type) where
  world : World
  calls : Nat
  promotionArguments : List (X × Y)
  promotionReductionWitnesses : List Nat
  promoted : List (P × P)
  reductionArguments : List (P × P)
  reductionPromotionWitnesses : List Nat
  reduced : List (A × B)
  productArguments : List (A × B)
  productReductionWitnesses : List Nat
  productProductWitnesses : List Nat
  products : List Product
  constructorCalls : Nat
  constructorArguments : Option (Product × Product)
  constructorProducts : List Product
  returned : Option (R × World × Nat)
  firstFailure : Option (Error × World × Nat)

/-- Execute an actual selected call, retaining its first error/world/index.
Source: base/rational.jl:482-486. -/
def observeRationalMultiplyStep {Error World X Y P A B Product R Value : Type}
    (action : EStateM Error World Value)
    (record : Value → RationalMultiplyObservation Error World X Y P A B Product R → RationalMultiplyObservation Error World X Y P A B Product R) :
    EStateM Error (RationalMultiplyObservation Error World X Y P A B Product R) Value :=
  fun observed =>
    let index := observed.calls + 1
    match action observed.world with
    | .ok value after =>
        .ok value (record value { observed with world := after, calls := index })
    | .error error after =>
        .error error { observed with world := after, calls := index, firstFailure := match observed.firstFailure with
            | none => some (error, after, index)
            | some first => some first }

/-- Independent cross-operand and actual-return provenance, source call
budgets and prerequisite order. No expected callback execution is replayed.
Source: base/rational.jl:482-486. -/
def RationalMultiplyInvariant {Error World X Y P A B Product R : Type}
    (x : Rational X) (y : Rational Y) (observed : RationalMultiplyObservation Error World X Y P A B Product R) : Prop :=
  observed.calls = observed.promotionArguments.length + observed.reductionArguments.length +
    observed.productArguments.length + observed.constructorCalls ∧
  observed.promotionArguments.head? = some (x.num, y.den) ∧
  (∃ tail, observed.promotionArguments ++ tail = [(x.num, y.den), (x.den, y.num)]) ∧
  (∃ tail, observed.promotionReductionWitnesses ++ tail = [0, 1]) ∧
  (∃ tail, observed.reductionPromotionWitnesses ++ tail = [1, 2]) ∧
  (∃ tail, observed.reductionArguments ++ tail = observed.promoted) ∧
  observed.reductionArguments.length ≤ 2 ∧ observed.productArguments.length ≤ 2 ∧
  observed.constructorCalls ≤ 1 ∧
  (∀ count ∈ observed.productReductionWitnesses, count = 2) ∧
  (∃ tail, observed.productProductWitnesses ++ tail = [0, 1]) ∧
  (match observed.reduced with
   | [(xn, yd), (xd, yn)] =>
       ∃ tail, observed.productArguments ++ tail = [(xn, yn), (xd, yd)]
   | [] | [_] => observed.productArguments = []
   | _ => False) ∧
  (match observed.constructorArguments with
   | none => observed.constructorCalls = 0
   | some (numerator, denominator) => observed.constructorCalls = 1 ∧
       observed.constructorProducts = [numerator, denominator] ∧
       observed.products = [numerator, denominator])

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10
open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- Private original-field, selected-result and first-failure observations.
Source: base/rational.jl:487-490. -/
structure RationalIntegerMultiplyObservation (Error World X Y P A B Product R : Type) where
  world : World
  calls : Nat
  promotionCalls : Nat
  reductionCalls : Nat
  productCalls : Nat
  constructorCalls : Nat
  promotionArguments : Option (X × Y)
  promoted : Option (P × P)
  reductionArguments : Option (P × P)
  reduced : Option (A × B)
  productArguments : Option (X × B)
  product : Option Product
  constructorArguments : Option (Product × A)
  returned : Option (R × World)
  firstFailure : Option (Error × World × Nat)

/-- Retain an actual selected action's result or first error/world/index.
Source: base/rational.jl:487-490. -/
def observeRationalIntegerMultiplyStep {Error World X Y P A B Product R Value : Type}
    (action : EStateM Error World Value)
    (record : Value → RationalIntegerMultiplyObservation Error World X Y P A B Product R → RationalIntegerMultiplyObservation Error World X Y P A B Product R) :
    EStateM Error (RationalIntegerMultiplyObservation Error World X Y P A B Product R) Value :=
  fun observed =>
    let index := observed.calls + 1
    match action observed.world with
    | .ok value after =>
        .ok value (record value { observed with world := after, calls := index })
    | .error error after =>
        .error error { observed with world := after, calls := index, firstFailure := match observed.firstFailure with
            | none => some (error, after, index)
            | some first => some first }

/-- Independent original numerator/denominator and scalar identities, actual
reduction/product links and single-attempt counts. No expected body replay.
Source: base/rational.jl:487-490. -/
def RationalIntegerMultiplyInvariant {Error World X Y P A B Product R : Type}
    (x : Rational X) (y : Y) (observed : RationalIntegerMultiplyObservation Error World X Y P A B Product R) : Prop :=
  observed.calls = observed.promotionCalls + observed.reductionCalls +
    observed.productCalls + observed.constructorCalls ∧
  observed.promotionCalls = 1 ∧ observed.promotionArguments = some (x.den, y) ∧
  observed.reductionCalls ≤ 1 ∧ observed.productCalls ≤ 1 ∧ observed.constructorCalls ≤ 1 ∧
  (match observed.promoted with
   | none => observed.reductionCalls = 0 ∧ observed.productCalls = 0 ∧ observed.constructorCalls = 0
   | some pair => observed.reductionCalls = 1 ∧ observed.reductionArguments = some pair) ∧
  (match observed.reduced with
   | none => observed.productCalls = 0 ∧ observed.constructorCalls = 0
   | some (denominator, scalar) => observed.productCalls = 1 ∧
       observed.productArguments = some (x.num, scalar) ∧
       match observed.product with
       | none => observed.constructorCalls = 0
       | some numerator => observed.constructorCalls = 1 ∧
           observed.constructorArguments = some (numerator, denominator))

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- Private actual arguments/results and prerequisites. Only world is visible
to selected code. Source: base/rational.jl:491-494. -/
structure IntegerRationalMultiplicationObservation
    (Error World X Y Q YN XD Num R : Type) where
  world : World
  calls : Nat
  promotionCalls : Nat
  reductionCalls : Nat
  multiplyCalls : Nat
  storageCalls : Nat
  promotionArguments : Option (Y × X)
  promoted : Option (Q × Q)
  reductionArguments : Option (Q × Q)
  reduced : Option (YN × XD)
  multiplyArguments : Option (YN × X)
  product : Option Num
  storageArguments : Option (Num × XD)
  promotionsAtReduction : Option Nat
  reductionsAtMultiply : Option Nat
  productsAtStorage : Option Nat
  returned : Option (R × World)
  firstFailure : Option (Error × World × Nat)

/-- Record one actual selected result/error and its completed world. The first
exception and its call index remain immutable. Source: base/rational.jl:491-494. -/
def observeIntegerRationalMultiplicationStep
    {Error World X Y Q YN XD Num R A : Type}
    (action : EStateM Error World A)
    (record : A → IntegerRationalMultiplicationObservation Error World X Y Q YN XD Num R →
      IntegerRationalMultiplicationObservation Error World X Y Q YN XD Num R) :
    EStateM Error (IntegerRationalMultiplicationObservation Error World X Y Q YN XD Num R) A :=
  fun observed =>
    let index := observed.calls + 1
    match action observed.world with
    | .ok result after => .ok result (record result { observed with world := after, calls := index })
    | .error error after => .error error { observed with world := after, calls := index, firstFailure := match observed.firstFailure with
          | none => some (error, after, index)
          | some first => some first }

/-- Independent original operand identities, actual-result dependencies,
bounded attempts and prerequisite counts. Source: base/rational.jl:491-494. -/
def IntegerRationalMultiplicationProvenance
    {Error World X Y Q YN XD Num R : Type} (y : Y) (x : Rational X)
    (observed : IntegerRationalMultiplicationObservation Error World X Y Q YN XD Num R) : Prop :=
  observed.calls = observed.promotionCalls + observed.reductionCalls +
    observed.multiplyCalls + observed.storageCalls ∧
  observed.promotionCalls = 1 ∧ observed.promotionArguments = some (y, x.den) ∧
  observed.reductionCalls ≤ 1 ∧ observed.multiplyCalls ≤ 1 ∧ observed.storageCalls ≤ 1 ∧
  (match observed.promoted with
   | none => observed.reductionCalls = 0 ∧ observed.reductionArguments = none
   | some pair => observed.reductionCalls = 1 ∧ observed.reductionArguments = some pair ∧
       observed.promotionsAtReduction = some 1) ∧
  (match observed.reduced with
   | none => observed.multiplyCalls = 0 ∧ observed.multiplyArguments = none
   | some (yn, _) => observed.multiplyCalls = 1 ∧
       observed.multiplyArguments = some (yn, x.num) ∧ observed.reductionsAtMultiply = some 1) ∧
  (match observed.product with
   | none => observed.storageCalls = 0 ∧ observed.storageArguments = none
   | some numerator => observed.storageCalls = 1 ∧ observed.productsAtStorage = some 1 ∧
       ∃ yn xd, observed.reduced = some (yn, xd) ∧ observed.storageArguments = some (numerator, xd))

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- Independent original-argument/order, exactly-once and selected-outcome
provenance over all admitted values and implementations. Private observations
are shared with source383; callees see only World, never the ghost records.
No numerical, purity, successful-call or callee-correctness law is assumed.
Julia source: base/rational.jl:500. -/
def RationalBoolRightEffects : Prop :=
  ∀ (Error World T R : Type)
    (ops : RationalBoolRightOps (EStateM Error World) T R)
    (y : Rational T) (x : Bool) (initial : World),
    let observation : SingleSelectedObservation Error World (Bool × Rational T) R := {
      world := initial, calls := 0, argument := none, returned := none, firstFailure := none }
    let observedOps : RationalBoolRightOps
        (EStateM Error (SingleSelectedObservation Error World (Bool × Rational T) R)) T R := {
      multiply := fun first second =>
        observeSingleSelectedCall
          (fun pair : Bool × Rational T => ops.multiply pair.1 pair.2) (first, second) }
    match multiplyRationalBoolRight observedOps y x observation with
    | .ok result observed => SingleSelectedSuccess (x, y) result observed
    | .error error observed => SingleSelectedFailure (x, y) error observed

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- Independent original-argument/order, exactly-once and selected-outcome
provenance over all admitted values and implementations. Private observations
are shared with source383; callees see only World, never the ghost records.
No numerical, purity, successful-call or callee-correctness law is assumed.
Julia source: base/rational.jl:501. -/
def RationalSlashUnionEffects : Prop :=
  ∀ (Error World T Divisor R : Type)
    (ops : RationalSlashUnionOps (EStateM Error World) T Divisor R)
    (x : Rational T) (y : Divisor) (initial : World),
    let observation : SingleSelectedObservation Error World (Rational T × Divisor) R := {
      world := initial, calls := 0, argument := none, returned := none, firstFailure := none }
    let observedOps : RationalSlashUnionOps
        (EStateM Error (SingleSelectedObservation Error World (Rational T × Divisor) R)) T Divisor R := {
      exactDivide := fun first second =>
        observeSingleSelectedCall
          (fun pair : Rational T × Divisor => ops.exactDivide pair.1 pair.2) (first, second) }
    match slashRationalUnion observedOps x y observation with
    | .ok result observed => SingleSelectedSuccess (x, y) result observed
    | .error error observed => SingleSelectedFailure (x, y) error observed

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- Independent original-argument/order, exactly-once and selected-outcome
provenance over all admitted values and implementations. Private observations
are shared with source383; callees see only World, never the ghost records.
No numerical, purity, successful-call or callee-correctness law is assumed.
Julia source: base/rational.jl:502. -/
def IntegerRationalSlashEffects : Prop :=
  ∀ (Error World X T R : Type)
    (ops : IntegerRationalSlashOps (EStateM Error World) X T R)
    (x : X) (y : Rational T) (initial : World),
    let observation : SingleSelectedObservation Error World (X × Rational T) R := {
      world := initial, calls := 0, argument := none, returned := none, firstFailure := none }
    let observedOps : IntegerRationalSlashOps
        (EStateM Error (SingleSelectedObservation Error World (X × Rational T) R)) X T R := {
      exactDivide := fun first second =>
        observeSingleSelectedCall
          (fun pair : X × Rational T => ops.exactDivide pair.1 pair.2) (first, second) }
    match slashIntegerRational observedOps x y observation with
    | .ok result observed => SingleSelectedSuccess (x, y) result observed
    | .error error observed => SingleSelectedFailure (x, y) error observed

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- Independent original-argument/order, exactly-once and selected-outcome
provenance over all admitted values and implementations. Private observations
are shared with source383; callees see only World, never the ghost records.
No numerical, purity, successful-call or callee-correctness law is assumed.
Julia source: base/rational.jl:503. -/
def RationalInverseEffects : Prop :=
  ∀ (Error World T R : Type)
    (ops : RationalInverseOps (EStateM Error World) T R)
    (x : Rational T) (initial : World),
    let observation : SingleSelectedObservation Error World (T × T) R := {
      world := initial, calls := 0, argument := none, returned := none, firstFailure := none }
    let observedOps : RationalInverseOps
        (EStateM Error (SingleSelectedObservation Error World (T × T) R)) T R := {
      checkedDen := fun first second =>
        observeSingleSelectedCall
          (fun pair : T × T => ops.checkedDen pair.1 pair.2) (first, second) }
    match inverseRational observedOps x observation with
    | .ok result observed => SingleSelectedSuccess (x.den, x.num) result observed
    | .error error observed => SingleSelectedFailure (x.den, x.num) error observed

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- Private original-operand and actual-product observations. Only world is
visible to selected implementations. Source: base/rational.jl:505. -/
structure RationalFmaObservation (Error World X Y Z Product R : Type) where
  world : World
  calls : Nat
  multiplyCalls : Nat
  addCalls : Nat
  multiplyArguments : Option (Rational X × Rational Y)
  product : Option Product
  addArguments : Option (Product × Rational Z)
  productAtAddition : Option (Option Product)
  returned : Option (R × World)
  firstFailure : Option (Error × World × Nat)

/-- Retain actual result/effects and immutable first exception/world/index.
This helper does not supply expected arithmetic behavior.
Source: base/rational.jl:505. -/
def observeRationalFmaStep {Error World X Y Z Product R A : Type}
    (action : EStateM Error World A)
    (record : A → RationalFmaObservation Error World X Y Z Product R →
      RationalFmaObservation Error World X Y Z Product R) :
    EStateM Error (RationalFmaObservation Error World X Y Z Product R) A :=
  fun observed =>
    let index := observed.calls + 1
    match action observed.world with
    | .ok result after =>
        .ok result (record result { observed with world := after, calls := index })
    | .error error after =>
        .error error { observed with world := after, calls := index, firstFailure := match observed.firstFailure with
            | none => some (error, after, index)
            | some first => some first }

/-- Observe actual selected arguments, including throwing attempts. The
addition records which multiplication result already existed at call time,
so its dependency/order cannot be supplied retrospectively.
Source: base/rational.jl:505. -/
def observeRationalFma {Error World X Y Z Product R : Type}
    (ops : RationalFmaOps (EStateM Error World) X Y Z Product R) :
    RationalFmaOps
      (EStateM Error (RationalFmaObservation Error World X Y Z Product R))
      X Y Z Product R where
  multiply x y := fun observed =>
    observeRationalFmaStep (ops.multiply x y)
      (fun result after => { after with product := some result })
      { observed with multiplyCalls := observed.multiplyCalls + 1, multiplyArguments := some (x, y) }
  add product z := fun observed =>
    observeRationalFmaStep (ops.add product z)
      (fun result after => { after with returned := some (result, after.world) })
      { observed with addCalls := observed.addCalls + 1, addArguments := some (product, z), productAtAddition := some observed.product }

/-- Independent original operands, one-attempt counts and actual product
provenance, including the product present before addition begins.
Source: base/rational.jl:505. -/
def RationalFmaInvariant {Error World X Y Z Product R : Type}
    (x : Rational X) (y : Rational Y) (z : Rational Z)
    (observed : RationalFmaObservation Error World X Y Z Product R) : Prop :=
  observed.calls = observed.multiplyCalls + observed.addCalls ∧
  observed.multiplyCalls = 1 ∧ observed.multiplyArguments = some (x, y) ∧
  observed.addCalls ≤ 1 ∧
  (match observed.product with
   | none => observed.addCalls = 0 ∧ observed.addArguments = none ∧
       observed.productAtAddition = none
   | some product => observed.addCalls = 1 ∧ observed.addArguments = some (product, z) ∧
       observed.productAtAddition = some (some product))

/-- Every raw Rational triple and selected multiplication/addition, including
arbitrary changing intermediate/final types, state changes and errors. The
actual product of original x/y reaches addition with original z exactly once.
Success preserves actual addition result/world; multiplication failure prevents
addition, and either failure preserves its first error/world/index with no
retry or rollback. No numerical, fused-operation, normalization, purity or
callee-correctness law is assumed, and no whole execution is replayed.
Source: base/rational.jl:505. -/
def RationalFmaEffects : Prop :=
  ∀ (Error World X Y Z Product R : Type)
    (ops : RationalFmaOps (EStateM Error World) X Y Z Product R)
    (x : Rational X) (y : Rational Y) (z : Rational Z) (initial : World),
    let observation : RationalFmaObservation Error World X Y Z Product R := {
      world := initial, calls := 0, multiplyCalls := 0, addCalls := 0, multiplyArguments := none, product := none, addArguments := none, productAtAddition := none, returned := none, firstFailure := none }
    match fmaRationals (observeRationalFma ops) x y z observation with
    | .ok result observed =>
        RationalFmaInvariant x y z observed ∧ observed.calls = 2 ∧
        observed.returned = some (result, observed.world) ∧ observed.firstFailure = none
    | .error error observed =>
        RationalFmaInvariant x y z observed ∧ observed.returned = none ∧
        observed.firstFailure = some (error, observed.world, observed.calls)

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- Private actual argument pairs, comparison returns and final outcome.
Only world is visible to selected implementations. Source: base/rational.jl:507. -/
structure RationalEqualityObservation (Error World X Y Compared R : Type) where
  world : World
  calls : Nat
  equalityCalls : Nat
  andCalls : Nat
  equalityArguments : List (X × Y)
  comparisonResults : List Compared
  andArguments : Option (Compared × Compared)
  equalitiesAtAnd : Option Nat
  returned : Option (R × World)
  firstFailure : Option (Error × World × Nat)

/-- Record actual selected results and immutable first exception/world/index.
No predicate is re-executed as an expected result. Source: base/rational.jl:507. -/
def observeRationalEqualityStep {Error World X Y Compared R A : Type}
    (action : EStateM Error World A)
    (record : A → RationalEqualityObservation Error World X Y Compared R →
      RationalEqualityObservation Error World X Y Compared R) :
    EStateM Error (RationalEqualityObservation Error World X Y Compared R) A :=
  fun observed =>
    let index := observed.calls + 1
    match action observed.world with
    | .ok result after => .ok result (record result { observed with world := after, calls := index })
    | .error error after => .error error { observed with world := after, calls := index, firstFailure := match observed.firstFailure with
          | none => some (error, after, index)
          | some first => some first }

/-- Observe the real two-argument equality and selected &, retaining actual
runtime handles, changed return types and user-world effects unchanged.
Source: base/rational.jl:507. -/
def observeRationalEquality {Error World X Y Compared R : Type}
    (ops : RationalEqualityOps (EStateM Error World) X Y Compared R) :
    RationalEqualityOps
      (EStateM Error (RationalEqualityObservation Error World X Y Compared R)) X Y Compared R where
  equal x y := fun observed =>
    observeRationalEqualityStep (ops.equal x y)
      (fun result after => { after with comparisonResults := after.comparisonResults ++ [result] })
      { observed with equalityCalls := observed.equalityCalls + 1, equalityArguments := observed.equalityArguments ++ [(x, y)] }
  bitAnd denominators numerators := fun observed =>
    observeRationalEqualityStep (ops.bitAnd denominators numerators)
      (fun result after => { after with returned := some (result, after.world) })
      { observed with andCalls := observed.andCalls + 1, andArguments := some (denominators, numerators), equalitiesAtAnd := some observed.equalityCalls }

/-- Independent original-field pairs, bounded attempts and actual-return
provenance. Any first returned comparison value demands the second equality,
and two returned values demand & on exactly those values. This is independent
of Boolean truth and contains no normalization or comparison-correctness law.
Source: base/rational.jl:507. -/
def RationalEqualityInvariant {Error World X Y Compared R : Type}
    (x : Rational X) (y : Rational Y)
    (observed : RationalEqualityObservation Error World X Y Compared R) : Prop :=
  observed.calls = observed.equalityCalls + observed.andCalls ∧
  observed.equalityCalls = observed.equalityArguments.length ∧
  observed.equalityArguments.head? = some (x.den, y.den) ∧
  (∃ tail, observed.equalityArguments ++ tail = [(x.den, y.den), (x.num, y.num)]) ∧
  observed.equalityCalls ≤ 2 ∧ observed.andCalls ≤ 1 ∧
  (match observed.comparisonResults with
   | [] => observed.equalityCalls = 1 ∧ observed.andCalls = 0 ∧ observed.andArguments = none
   | [_] => observed.equalityCalls = 2 ∧ observed.andCalls = 0 ∧ observed.andArguments = none
   | [denominators, numerators] => observed.equalityCalls = 2 ∧ observed.andCalls = 1 ∧
       observed.andArguments = some (denominators, numerators) ∧ observed.equalitiesAtAnd = some 2
   | _ => False)

/-- Every raw Rational pair, arbitrary selected equality/& implementation,
comparison/result/error carrier and mutable world is admitted. Denominator
comparison precedes numerator comparison even when its result is false or
non-Bool. Success is the actual selected & result/world after all three calls;
failure is exactly the first selected exception at its completed world/index.
No invented Bool TypeError, numeric equality, normalization, success or callee
correctness premise is supplied. Source: base/rational.jl:507. -/
def RationalEqualityEffects : Prop :=
  ∀ (Error World X Y Compared R : Type)
    (ops : RationalEqualityOps (EStateM Error World) X Y Compared R)
    (x : Rational X) (y : Rational Y) (initial : World),
    let observation : RationalEqualityObservation Error World X Y Compared R := {
      world := initial, calls := 0, equalityCalls := 0, andCalls := 0, equalityArguments := [], comparisonResults := [], andArguments := none, equalitiesAtAnd := none, returned := none, firstFailure := none }
    match equalRationals (observeRationalEquality ops) x y observation with
    | .ok result observed =>
        RationalEqualityInvariant x y observed ∧ observed.calls = 3 ∧
        observed.returned = some (result, observed.world) ∧ observed.firstFailure = none
    | .error error observed =>
        RationalEqualityInvariant x y observed ∧ observed.returned = none ∧
        observed.firstFailure = some (error, observed.world, observed.calls)

end JuliaLean.Proofs.base.rational.Models2Group10
