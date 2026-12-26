# `Base.deprecate` on an imported name is undone by a `using` that does not change the name.
module Lib
export old_name
const old_name = 42
end

module Other
export old_name   # exported, but not defined
end

module Pkg; using ..Lib; end

@assert Pkg.old_name === 42
Base.deprecate(Pkg, :old_name)
before = Base.isdeprecated(Pkg, :old_name)
@eval Pkg using ..Other
after = Base.isdeprecated(Pkg, :old_name)
println("deprecated before `using Other`: ", before)
println("deprecated after `using Other`:  ", after)
println("Pkg.old_name = ", Pkg.old_name)

# An `import` in another module does the same. A debug build of Julia fails an `assert` here:
# "Missed an invalidation or bad resolution bounds".
module Unrelated end
module Owner end
Base.deprecate(Owner, :future_name)
@eval Owner using ..Unrelated
before_import = Base.isdeprecated(Owner, :future_name)
module Importer; import ..Owner: future_name; end
after_import = Base.isdeprecated(Owner, :future_name)
println("deprecated before `import Owner: future_name`: ", before_import)
println("deprecated after `import Owner: future_name`:  ", after_import)

if before && !after && Pkg.old_name === 42 && before_import && !after_import
    println("REPRODUCED module-deprecation-lost-on-reresolve")
end
