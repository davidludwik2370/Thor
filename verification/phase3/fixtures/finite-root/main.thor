package main
import "core:fmt"
import "core:math"
root :: fn(x: f64) -> f64 { math.sqrt(x) }
C :: root(2.0)
#assert(C > 1.41)
main :: proc() {
    x := 9.0
    fmt.println(root(x), C, math.sqrt(0.125))
}
