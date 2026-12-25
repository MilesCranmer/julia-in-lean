let id = "bitarray-split-rest-u64-partition"
    ok = try
        input = UInt64[]
        before_length = length(input)
        prefix, suffix = Base.split_rest(input, -1)
        before_length == 0 && length(prefix) == 1 && isempty(suffix)
    catch
        false
    end
    let confirmed = ok
    println(confirmed ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
    confirmed
end
end
