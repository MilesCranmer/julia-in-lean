# Reading a name in one module changes what the name means in another module.
module Lib
export answer
const answer = 42
end

module Facade
Base.Experimental.@reexport using ..Lib
end

module User1; using ..Facade; end
module User2; using ..Facade; end

first_read = User1.answer
second_read = try
    User2.answer
catch err
    err
end
println("User1.answer = ", repr(first_read))
println("User2.answer = ", repr(second_read))

if first_read === 42 && second_read isa UndefVarError
    println("REPRODUCED module-reexport-lookup-order")
end
