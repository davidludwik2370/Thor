package main
import "core:fmt"
import "core:math"
main :: proc() {
    x: f32 = 1e-40
    y: f64 = 1e-300
    fmt.println(math.sqrt(x), math.sqrt(y))
}
