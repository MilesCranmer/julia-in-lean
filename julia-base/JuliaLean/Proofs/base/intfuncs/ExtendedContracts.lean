import JuliaLean.Proofs.base.intfuncs
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.intfuncs.ExtendedContracts

open JuliaLean JuliaLean.base.intfuncs JuliaLean.Registry
open JuliaLean.Reasonable (ReasonableInt)

private def FactorialAt (n : Int) : Prop :=
  if n < 0 then domainError (factorial_Integer id pure (fun x y => pure (x * y)) n)
  else factorial_Integer id pure (fun x y => pure (x * y)) n = .ok (factorialMath n.toNat : Int)

def GenericFactorial : Prop := ∀ n, FactorialAt n
def GenericFactorialReasonable : Prop := ∀ n : Int, ReasonableInt n → FactorialAt n

theorem genericFactorial_proven : GenericFactorial := factorialGenericBig_proven
theorem genericFactorial_weaken : GenericFactorial → GenericFactorialReasonable := fun h n _ => h n
theorem genericFactorial_reasonable : GenericFactorialReasonable := genericFactorial_weaken genericFactorial_proven

private def PowermodAt {t : IntTy} {X P B : Type} (big : JInt t → B)
    (kernel : X → P → B → Jl B) (convert : B → Jl (JInt t))
    (x : X) (p : P) (m : JInt t) : Prop :=
  let out := powermod_128 big kernel convert x p m
  (∀ e, kernel x p (big m) = .error e → out = .error e) ∧
  (∀ value e, kernel x p (big m) = .ok value → convert value = .error e → out = .error e) ∧
  (∀ y, out = .ok y → ∃ value, kernel x p (big m) = .ok value ∧ convert value = .ok y)

def WideModularPower : Prop := ∀ {t : IntTy} {X P B : Type} (big : JInt t → B)
    (kernel : X → P → B → Jl B) convert x p m, PowermodAt big kernel convert x p m

def WideModularPowerReasonable : Prop := ∀ {t : IntTy} {X P B : Type} (big : JInt t → B)
    (kernel : X → P → B → Jl B) convert x p (m : JInt t),
  ReasonableInt m.val → PowermodAt big kernel convert x p m

theorem wideModularPower_proven : WideModularPower := by
  intro t X P B big kernel convert x p m
  refine ⟨?_, ?_, ?_⟩
  · intro e h; simp [powermod_128, bind, Except.bind, h]
  · intro v e h k; simp [powermod_128, bind, Except.bind, h, k]
  · intro y h
    cases hk : kernel x p (big m) with
    | error e => simp [powermod_128, bind, Except.bind, hk] at h
    | ok v => exact ⟨v, rfl, by simpa [powermod_128, bind, Except.bind, hk] using h⟩

theorem wideModularPower_weaken : WideModularPower → WideModularPowerReasonable := by
  intro h t X P B big kernel convert x p m _
  exact h big kernel convert x p m

theorem wideModularPower_reasonable : WideModularPowerReasonable :=
  wideModularPower_weaken wideModularPower_proven

private def NaryAt (a b : Int) (cs : List Int) : Prop :=
  let args := a :: b :: cs
  ∃ d u v rest,
    gcdx_Nary (gcdx_Integer bigOps)
      (gcdx_Unary (gcd_Unary_Integer bigOps.checkedAbs)
        (fun x => decide (x < 0)) (fun _ => 1) Int.neg)
      Int.mul a b cs = .ok (d, u, v, rest) ∧
    let us := u :: v :: rest
    us.length = cs.length + 2 ∧
    d = ((args.foldl (fun (g : Nat) x => Nat.gcd g x.natAbs) 0 : Nat) : Int) ∧
    (args.zip us).foldl (fun z pair => z + pair.1 * pair.2) 0 = d

def NaryBezout : Prop := ∀ a b cs, NaryAt a b cs

def NaryBezoutReasonable : Prop := ∀ a b (cs : List Int),
  ReasonableInt a → ReasonableInt b → (∀ c ∈ cs, ReasonableInt c) → NaryAt a b cs

theorem naryBezout_proven : NaryBezout := JuliaLean.Derived.Topic4.Group12.IntfuncsGcdxNary_proven.1

theorem naryBezout_weaken : NaryBezout → NaryBezoutReasonable := fun h a b cs _ _ _ => h a b cs

theorem naryBezout_reasonable : NaryBezoutReasonable := naryBezout_weaken naryBezout_proven

open approvedLayer3.Concrete (primitiveByte)

private def BitstringAt (layout : BitstringLayout) (x : BitVec layout.bits) : Prop :=
  let out := bitstringFromLayout layout primitiveByte primitiveByte primitiveByte
    (fun w k => JuliaLean.C.jlLshrInt w (BitVec.ofNat 64 k)) x
  (layout.primitive = false → out = .error (.argumentError (layout.typename ++ " not a primitive type"))) ∧
  (layout.primitive = true → ∃ s, out = .ok s ∧ s.bytes.length = layout.bits ∧
    ∀ j : Nat, j < layout.bits → s.bytes[j]? =
      some (if x.toNat.testBit (layout.bits - 1 - j) then 49 else 48))

def BitstringWidth : Prop := ∀ layout x, BitstringAt layout x

def BitstringWidthReasonable : Prop := ∀ (layout : BitstringLayout) x,
  ReasonableInt layout.bits → BitstringAt layout x

theorem bitstringWidth_proven : BitstringWidth := by
  intro layout x
  constructor
  · intro h; simp [bitstringFromLayout, h]
  · intro h
    have hbits : (layout.bits : Int) ≤ IntTy.max .u64 := by
      have hw := UInt32.toNat_lt (layout.bytes * 8 - layout.unusedBits)
      change (layout.bytes * 8 - layout.unusedBits).toNat < 2 ^ 32 at hw
      change ((layout.bytes * 8 - layout.unusedBits).toNat : Int) ≤ 2 ^ 64 - 1
      omega
    simpa only [bitstringFromLayout, h, if_true, approvedLayer3.Concrete.primitiveBitstring] using
      JuliaLean.Derived.Topic4.Group12.PrimitiveBitstringWork.primitiveBitstring_bounded layout.bits x hbits

theorem bitstringWidth_weaken : BitstringWidth → BitstringWidthReasonable := fun h layout x _ => h layout x

theorem bitstringWidth_reasonable : BitstringWidthReasonable := bitstringWidth_weaken bitstringWidth_proven

def entries : List Entry := [
  { id := "intfuncs-generic-factorial-exact-product", juliaFile := "base/intfuncs.jl",
    juliaFns := ["factorial(::Integer)"], source := "base/intfuncs.jl:1330-1337",
    statement := "The unbounded integer fallback rejects negative inputs and computes the factorial product for every nonnegative input.",
    status := .proven, prop := ``GenericFactorial, thm := some ``genericFactorial_proven,
    rprop := some ``GenericFactorialReasonable, rstatus := .proven,
    rweaken := some ``genericFactorial_weaken, rthm := some ``genericFactorial_reasonable },
  { id := "intfuncs-wide-powermod-error-and-conversion-order", juliaFile := "base/intfuncs.jl",
    juliaFns := ["powermod(::Integer, ::Integer, ::Union{Int128,UInt128})"], source := "base/intfuncs.jl:587",
    statement := "A successful wide modular power has a successful unbounded computation and conversion back to the modulus type; either failure propagates unchanged.",
    status := .proven, prop := ``WideModularPower, thm := some ``wideModularPower_proven,
    rprop := some ``WideModularPowerReasonable, rstatus := .proven,
    rweaken := some ``wideModularPower_weaken, rthm := some ``wideModularPower_reasonable },
  { id := "intfuncs-variadic-gcdx-unbounded-bezout", juliaFile := "base/intfuncs.jl",
    juliaFns := ["gcdx(::Real, ::Real, ::Real...)"], source := "base/intfuncs.jl:264-274",
    statement := "For unbounded integers, the variadic method returns one coefficient per input, and the resulting linear combination equals the nonnegative common divisor.",
    status := .proven, prop := ``NaryBezout, thm := some ``naryBezout_proven,
    rprop := some ``NaryBezoutReasonable, rstatus := .proven,
    rweaken := some ``naryBezout_weaken, rthm := some ``naryBezout_reasonable },
  { id := "intfuncs-bitstring-layout-width-and-bit-order", juliaFile := "base/intfuncs.jl",
    juliaFns := ["bitstring(x::T)"], source := "base/intfuncs.jl:1140-1167; src/builtins.c:680-691",
    statement := "The generic method rejects a nonprimitive datatype. For a primitive it emits exactly the layout's bit width, excluding unused padding bits and preserving most-significant-bit-first order.",
    status := .proven, prop := ``BitstringWidth, thm := some ``bitstringWidth_proven,
    rprop := some ``BitstringWidthReasonable, rstatus := .proven,
    rweaken := some ``bitstringWidth_weaken, rthm := some ``bitstringWidth_reasonable }
]

end JuliaLean.Proofs.base.intfuncs.ExtendedContracts
