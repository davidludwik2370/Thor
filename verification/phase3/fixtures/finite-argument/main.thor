package main
import "core:fmt"
import "core:math"
id :: proc(x:f64) -> f64 {return x}
K :: #run id(math.sqrt(4.0))
main :: proc() {
    fmt.println(K)
}
