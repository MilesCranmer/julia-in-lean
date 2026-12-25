import JuliaLean.base.deprecated
import JuliaLean.Registry.Types
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.deprecated.ExtendedContracts

open JuliaLean.MiscCov JuliaLean.MiscCov.Deprecated JuliaLean.Registry
open JuliaLean.Reasonable (ReasonableInt)

private def WrapperAt (render : Ex → String) (old replacement : String) (exportOld : Bool) : Prop :=
  ∃ prefixExpr declBody headArgs warnArgs forwardArgs,
    deprecate render (.sym old) (.sym replacement) exportOld = .ok
      (.expr "toplevel" [prefixExpr, .expr "function" [.expr "call" headArgs, declBody]]) ∧
    declBody = .expr "block" [.expr "meta" [.sym "noinline"], .expr "call" warnArgs,
      .expr "call" forwardArgs] ∧
    warnArgs.head? = some (.sym "depwarn") ∧
    headArgs.head? = some (Ex.esc (.sym old)) ∧
    forwardArgs.head? = some (Ex.esc (.sym replacement)) ∧
    headArgs.drop 1 = forwardArgs.drop 1 ∧
    headArgs.length = 3 ∧
    prefixExpr = if exportOld then .expr "export" [Ex.esc (.sym old)] else .nothing

def DeprecationWrapper : Prop := ∀ f a b e, WrapperAt f a b e
def DeprecationWrapperReasonable : Prop := ∀ f (a b : String) e,
  ReasonableInt a.utf8ByteSize → ReasonableInt b.utf8ByteSize → WrapperAt f a b e

theorem deprecationWrapper_proven : DeprecationWrapper := by
  intro f a b e
  let args : List Ex := [.expr "parameters" [.expr "..." [.sym "kwargs"]], .expr "..." [.sym "args"]]
  let h := Ex.esc (.sym a) :: args
  let forward := Ex.esc (.sym b) :: args
  let warn := [Ex.sym "depwarn", .str ("`" ++ f (.sym a) ++ "` is deprecated, use `" ++ f (.sym b) ++ "` instead."),
    singletonName (.sym a)]
  let block := Ex.expr "block" [.expr "meta" [.sym "noinline"], .expr "call" warn, .expr "call" forward]
  cases e
  · refine ⟨.nothing, block, h, warn, forward, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [deprecate, deprecate.deprecateOther, replaceLinenums, h, block, warn, forward, args, singletonName, Ex.esc]
  · refine ⟨.expr "export" [Ex.esc (.sym a)], block, h, warn, forward, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [deprecate, deprecate.deprecateOther, replaceLinenums, h, block, warn, forward, args, singletonName, Ex.esc]

theorem deprecationWrapper_weaken : DeprecationWrapper → DeprecationWrapperReasonable :=
  fun h f a b e _ _ => h f a b e

theorem deprecationWrapper_reasonable : DeprecationWrapperReasonable :=
  deprecationWrapper_weaken deprecationWrapper_proven

def entries : List Entry := [
  { id := "deprecated-generated-wrapper-forwards-both-splats", juliaFile := "base/deprecated.jl",
    juliaFns := ["$(esc(old))(args...; kwargs...)"], source := "base/deprecated.jl:222-226",
    statement := "The generated method issues its warning first, calls the replacement with both original splats, and exports the old name only when requested.",
    status := .proven, prop := ``DeprecationWrapper, thm := some ``deprecationWrapper_proven,
    rprop := some ``DeprecationWrapperReasonable, rstatus := .proven,
    rweaken := some ``deprecationWrapper_weaken, rthm := some ``deprecationWrapper_reasonable }
]

end JuliaLean.Proofs.base.deprecated.ExtendedContracts
