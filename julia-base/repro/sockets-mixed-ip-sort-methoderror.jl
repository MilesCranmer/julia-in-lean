using Sockets

addresses = IPAddr[ip"2001:db8::1", ip"192.0.2.1", ip"::1", ip"127.0.0.1"]

println("addresses = ", addresses)
println("IPv4 order control = ", sort(IPv4[ip"192.0.2.1", ip"127.0.0.1"]))
println("IPv6 order control = ", sort(IPv6[ip"2001:db8::1", ip"::1"]))

try
    println("mixed order = ", sort(addresses))
catch err
    println("mixed order error = ", nameof(typeof(err)))
    err isa MethodError && println("REPRODUCED sockets-mixed-ip-sort-methoderror")
end
