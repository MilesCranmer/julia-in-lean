import JuliaLean.Proofs.base.precompilation.DisplayContracts
import JuliaLean.Proofs.base.precompilation.JobServerContracts
import JuliaLean.Proofs.base.precompilation.GraphContracts
import JuliaLean.Proofs.base.precompilation.DriverContracts
import JuliaLean.Proofs.base.precompilation.WorkerContracts
import JuliaLean.Proofs.base.precompilation.EnvironmentContracts
import JuliaLean.Proofs.base.precompilation.ScheduleContracts
import JuliaLean.Proofs.base.precompilation.CacheContracts
import JuliaLean.Proofs.base.precompilation.BackgroundContracts
import JuliaLean.Proofs.base.precompilation.VersionContracts
import JuliaLean.Proofs.base.precompilation.OrchestrationContracts

namespace JuliaLean.Proofs.base.precompilation.ExtendedContracts

def entries : List JuliaLean.Registry.Entry :=
  DisplayContracts.entries ++ JobServerContracts.entries ++ GraphContracts.entries ++ DriverContracts.entries
    ++ WorkerContracts.entries ++ EnvironmentContracts.entries
    ++ ScheduleContracts.entries ++ CacheContracts.entries ++ BackgroundContracts.entries
    ++ VersionContracts.entries ++ OrchestrationContracts.entries

end JuliaLean.Proofs.base.precompilation.ExtendedContracts
