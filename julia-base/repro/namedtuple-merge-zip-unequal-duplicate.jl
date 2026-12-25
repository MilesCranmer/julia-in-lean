dup_ref = merge((a=1,), collect(zip([:b, :b], [2, 3])))
println("merge((a=1,), collect(zip([:b, :b], [2, 3]))) => ", repr(dup_ref))
dup_err = try
    merge((a=1,), zip([:b, :b], [2, 3]))
    nothing
catch e
    e
end
println("merge((a=1,), zip([:b, :b], [2, 3])) => ", typeof(dup_err), ": ", sprint(showerror, dup_err))

short_val_ref = merge((a=1,), collect(zip([:b, :c], [2])))
println("merge((a=1,), collect(zip([:b, :c], [2]))) => ", repr(short_val_ref))
short_val_err = try
    merge((a=1,), zip([:b, :c], [2]))
    nothing
catch e
    e
end
println("merge((a=1,), zip([:b, :c], [2])) => ", typeof(short_val_err), ": ", sprint(showerror, short_val_err))

short_key_ref = merge((a=1,), collect(zip([:b], [2, 3])))
println("merge((a=1,), collect(zip([:b], [2, 3]))) => ", repr(short_key_ref))
short_key_err = try
    merge((a=1,), zip([:b], [2, 3]))
    nothing
catch e
    e
end
println("merge((a=1,), zip([:b], [2, 3])) => ", typeof(short_key_err), ": ", sprint(showerror, short_key_err))

if dup_ref == (a=1, b=3) && dup_err isa ErrorException &&
   short_val_ref == (a=1, b=2) && short_val_err isa ErrorException &&
   short_key_ref == (a=1, b=2) && short_key_err isa ErrorException
    println("REPRODUCED namedtuple-merge-zip-unequal-duplicate")
end
