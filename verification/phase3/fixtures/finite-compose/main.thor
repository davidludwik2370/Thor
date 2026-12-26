package main
import "core:fmt"
import alias "core:math"
inner :: proc(n: f64) -> f64 { return alias.sqrt(n) }
outer :: fn(x: f64, y: f64) -> f64 { inner(x*x + y*y) }
C :: outer(6.0, 8.0)
#assert(C == 10)
main :: proc() {
    y := 4.0
    fmt.println(C, outer(3, y))
}
