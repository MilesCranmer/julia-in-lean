import JuliaLean.Proofs.base.complex.evaluation.recursive_conversions

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.base.complex JuliaLean.base.complex.Models2Group9

def rootPromotedParameterInfo {Tag Rejected : Type} : TypeParameter Tag Rejected → String
  | .admissible _ => "accepted"
  | .rejected _ => "rejected"

def rootObservedPromotedPower {E State V Tag Rejected : Type}
    (ops : PromotedPowerOps (RootM E State) V Tag Rejected) :
    PromotedPowerOps (RootM E (RootWorld E State)) V Tag Rejected where
  promote := fun t s => rootObserveInfo "promote" rootPromotedParameterInfo (ops.promote t s)
  scalarConstruct := fun parameter value => rootObserveInfo "scalar"
    (fun _ => rootPromotedParameterInfo parameter) (ops.scalarConstruct parameter value)
  complexConstruct := fun target value => rootObserve "complex" (ops.complexConstruct target value)
  powerTarget := ops.powerTarget
  powerOther := fun base exponent => rootObserve "power" (ops.powerOther base exponent)

end JuliaLean.Proofs.base.complex.Models2Group9
