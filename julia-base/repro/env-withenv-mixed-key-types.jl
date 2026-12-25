key_parent = "xxWITHENV_DEMO_B"
key_sub = SubString(key_parent, 3)

control = withenv("WITHENV_DEMO_A" => "one", "WITHENV_DEMO_B" => "two") do
    (ENV["WITHENV_DEMO_A"], ENV["WITHENV_DEMO_B"])
end
println("String key control = ", control)

try
    withenv("WITHENV_DEMO_A" => "one", key_sub => "two") do
        println("mixed key values = ", (ENV["WITHENV_DEMO_A"], ENV[key_sub]))
    end
catch err
    println("mixed key error type = ", nameof(typeof(err)))
    err isa MethodError && println("REPRODUCED env-withenv-mixed-key-types")
end
