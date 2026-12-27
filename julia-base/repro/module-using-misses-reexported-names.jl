# `using Facade` does not make a reexported name visible if the name was looked up before.
module Lib
export answer
const answer = 42
end

module Facade
Base.Experimental.@reexport using ..Lib
end

module Asked end
module NotAsked end

@assert !isdefined(Asked, :answer)
@eval Asked using ..Facade
@eval NotAsked using ..Facade

# `Asked` goes first, because reading the name in `NotAsked` would change the answer.
asked = isdefined(Asked, :answer)
not_asked = isdefined(NotAsked, :answer)
println("using Facade after a lookup:  isdefined = ", asked)
println("using Facade without a lookup: isdefined = ", not_asked)

if !asked && not_asked
    println("REPRODUCED module-using-misses-reexported-names")
end
