function acquire_many(gate, n)
    for _ in UInt64(1):n
        lock(gate)
    end
end

let gate = ReentrantLock()
    acquire_many(gate, (UInt64(1) << 32) + UInt64(1))
    unlock(gate)
    another_task_acquired = fetch(@async begin
        acquired = trylock(gate)
        acquired && unlock(gate)
        acquired
    end)
    @show another_task_acquired
    @assert another_task_acquired
    println("REPRODUCED extbase-lock-mutual-exclusion")
end
