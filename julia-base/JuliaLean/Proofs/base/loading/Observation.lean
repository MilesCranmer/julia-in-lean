import JuliaLean.base.loading

namespace JuliaLean.Proofs.base.loading.Models2Group4

open JuliaLean JuliaLean.base.loading JuliaLean.base.loading.Models2Group4

/-- ExceptT outside StateT retains mutations on failure; none is divergence. -/
abbrev ObservationM (E W : Type) (A : Type) := ExceptT (DispatchError E) (StateT W Option) A

def observe {E W A : Type} (action : ObservationM E W A) (world : W) :
    Option (Except (DispatchError E) A × W) :=
  StateT.run (ExceptT.run action) world

/-- Observe one arbitrary action and retain its input world, outcome and output
world. This instrumentation changes neither the action nor its error/divergence;
the caller cannot forge records because it receives only W.
Julia source: base/loading.jl:851-864 @ fde6b21ac586989298989da029d63d1825c4ae6a. -/
-- Source: base/loading.jl:851-864 @ 66a914b83c971861d1ff169732955a965a517586
-- function package_get_here(project_file, name::String)
--     # if `where` matches the project, use [deps] section as manifest, and stop searching
--     pkg_uuid = explicit_project_deps_get(project_file, name)
--     pkg_uuid === nothing && return PkgId(name)
--     return PkgId(pkg_uuid, name)
-- end
-- 
-- function package_get(project_file, where::Union{Nothing, PkgId}, name::String)
--     if where !== nothing
--         proj = project_file_name_uuid(project_file, where.name)
--         proj != where && return nothing
--     end
--     return package_get_here(project_file, name)
-- end
-- /Source
def recordPackageStep {E W A Event : Type}
    (event : W → Except (DispatchError E) A → W → Event)
    (action : ObservationM E W A) : ObservationM E (W × List Event) A :=
  ExceptT.mk (StateT.mk (fun initial => do
    let (outcome, finalWorld) ← observe action initial.1
    pure (outcome, (finalWorld, initial.2 ++ [event initial.1 outcome finalWorld]))))

end JuliaLean.Proofs.base.loading.Models2Group4
