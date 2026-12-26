package main
import "core:fmt"
import "core:math"
compute :: proc(x:f64) -> f64 { return math.sqrt(x) }
K :: #run compute(9.0)
main :: proc() {
    fmt.println(K)
}
