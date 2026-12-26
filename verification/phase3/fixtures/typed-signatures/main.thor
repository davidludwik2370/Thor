package main
import "core:fmt"

choose :: fn(b: bool, x: f64, y: f64) -> f64 {
    b ? x : y
}

show :: proc(b: bool, x: f64) {
    n: f64 = 3
    k: int = 2.0
    fmt.println(k)
    fmt.println(n)
    defer fmt.println(x)
    fmt.println(choose(b, 0.1 + 0.2, 4))
}
main :: proc() {
    show(true, 0.25)
    show(false, 5)
}
