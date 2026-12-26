package main
import "core:fmt"
main :: proc() {
    x := Integer(123456789012345678901234567890)
    defer delete(x)
    fmt.println(f"{x} | {x:,} | {x:#X}")
    fmt.println(f"{x:T} {x:w} {x:s} {x:G}")
}
