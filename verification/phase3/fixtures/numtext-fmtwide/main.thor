package main
import "core:fmt"
main :: proc() {
    w := u16(7)
    y := u128(340282366920938463463374607431768211455)
    x := i8(-13)
    fmt.println(f"{y:T} {y:,} {y:#x} {y:.4g}")
    fmt.println(f"{x:T} {x:w} {x:0{w}d} {x:#x}")
}
