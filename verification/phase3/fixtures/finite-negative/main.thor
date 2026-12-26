package main
import "core:fmt"
import "core:math"
root :: fn(x:f64) -> f64 {math.sqrt(x)}
A :: root(-0.0)
main :: proc() {
    n: f64 = -0.0
    fmt.println(root(n), A, -0.0, f64(-0.0))
}
