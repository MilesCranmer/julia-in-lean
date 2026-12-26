# `kill_edge_terminator!` throws a BoundsError at index -2 if a dead block is reached twice.
# The optimizer then fails for code whose constant branch cuts off a loop.
#
# Known: JuliaLang/julia#66042 (an open PR) fixes this.

const CC = Base.Compiler
using Core: SSAValue, Argument, GotoIfNot, ReturnNode

# The IR: block 1 always goes to 3, and block 2 is a loop.
ci = copy(code_lowered(() -> 1, ())[1])
call = Expr(:call, GlobalRef(Core, :typeof), Argument(1))
ci.code = Any[call, GotoIfNot(false, 5), copy(call), GotoIfNot(SSAValue(3), 3), ReturnNode(nothing)]
n = length(ci.code)
ci.ssaflags = zeros(UInt32, n)
ci.ssavaluetypes = Any[Any for _ in 1:n]
ci.debuginfo = Core.DebugInfo(:none)
ir = CC.inflate_ir(ci, Any[Any])
CC.verify_ir(ir)
iserr(e) = e isa BoundsError && e.i == (-2,)
fails = try
    CC.compact!(ir, true)
    println("compact!(ir, true): ok")
    false
catch e
    println("compact!(ir, true): ", sprint(showerror, e))
    iserr(e)
end

# The same from ordinary source: a jump into a loop that is dead after inlining.
function f(x::Bool)
    a = Ref(false)
    a[] && @goto inside
    a[] || @goto done
    @label again
    if x
        @label done
        return
    end
    @label inside
    @goto again
end
try
    Base.code_ircode(f, (Bool,))
    println("code_ircode(f): ok")
catch e
    println("code_ircode(f): ", first(sprint(showerror, e), 120))
end

fails && println("REPRODUCED compact-kill-edge-dead-block-twice")
