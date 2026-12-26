package main
import "core:fmt"

pick :: proc(use_alt: bool) {
    base :> 3.5
    x := use_alt ? 0.1 : base
    fmt.println(x)
    defer fmt.println(1.25)
    fmt.println(999999.0)
    fmt.println(1000000.0)
    fmt.println(0.0001)
    fmt.println(0.00001)
    fmt.println(1.2345678901234567)
    fmt.println(9007199254740993.0)
}

main :: proc() {
    pick(false)
    pick(true)
}
