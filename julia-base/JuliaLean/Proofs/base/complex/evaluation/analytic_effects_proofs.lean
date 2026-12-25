import JuliaLean.Proofs.base.complex.evaluation.inverse
import JuliaLean.Proofs.base.complex.evaluation.log1p
import JuliaLean.Proofs.base.complex.evaluation.sine_cosine
import JuliaLean.Proofs.base.complex.evaluation.hyperbolic_tangent

namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.Float
open JuliaLean.base.complex JuliaLean.base.complex.Models2Group9

def InverseReopenedEvaluationAuditReasonable : Prop := InverseReopenedEvaluationAudit

theorem InverseReopenedEvaluationAuditReasonable_weaken :
    InverseReopenedEvaluationAudit → InverseReopenedEvaluationAuditReasonable := by
  intro h
  apply h

def Log1pReopenedEvaluationAuditReasonable : Prop := Log1pReopenedEvaluationAudit

theorem Log1pReopenedEvaluationAuditReasonable_weaken :
    Log1pReopenedEvaluationAudit → Log1pReopenedEvaluationAuditReasonable := by
  intro h
  apply h

def SineReopenedEvaluationAuditReasonable : Prop := SineReopenedEvaluationAudit

theorem SineReopenedEvaluationAuditReasonable_weaken :
    SineReopenedEvaluationAudit → SineReopenedEvaluationAuditReasonable := by
  intro h
  apply h

def CosineReopenedEvaluationAuditReasonable : Prop := CosineReopenedEvaluationAudit

theorem CosineReopenedEvaluationAuditReasonable_weaken :
    CosineReopenedEvaluationAudit → CosineReopenedEvaluationAuditReasonable := by
  intro h
  apply h

def TanhReopenedEvaluationAuditReasonable : Prop := TanhReopenedEvaluationAudit

theorem TanhReopenedEvaluationAuditReasonable_weaken :
    TanhReopenedEvaluationAudit → TanhReopenedEvaluationAuditReasonable := by
  intro h
  apply h

end JuliaLean.Proofs.base.complex.Models2Group9
