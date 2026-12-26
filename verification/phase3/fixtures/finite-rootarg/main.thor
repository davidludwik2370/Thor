package main
import "core:fmt"
import "core:math"
squared :: proc(x:f64) -> f64 { return x*x }
K :: #run math.sqrt(squared(4.0))
main :: proc() {
    fmt.println(K)
}
