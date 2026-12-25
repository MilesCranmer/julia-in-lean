source = Base.SecretBuffer("abcdef")
try
    read(source, 2)
    destination = IOBuffer()
    written = write(destination, source)
    got = String(take!(destination))

    control = IOBuffer("abcdef")
    read(control, 2)
    control_destination = IOBuffer()
    control_written = write(control_destination, control)
    expected = String(take!(control_destination))

    println("SecretBuffer output   = ", repr(got))
    println("SecretBuffer bytes    = ", written)
    println("SecretBuffer position = ", position(source), "; eof = ", eof(source))
    println("IOBuffer output       = ", repr(expected))
    println("IOBuffer bytes        = ", control_written)
    println("IOBuffer position     = ", position(control), "; eof = ", eof(control))

    if got != expected && position(source) == 2 && !eof(source) && eof(control)
        println("REPRODUCED secretbuffer-write-ignores-position")
    end
finally
    Base.shred!(source)
end
