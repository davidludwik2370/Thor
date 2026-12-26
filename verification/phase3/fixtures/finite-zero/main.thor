package main
import "core:fmt"
import "core:math"
main :: proc() {
    a: f32
    b: f64
    fmt.println(a,b,a == -a, math.sqrt(-b), a * -2, -b - b)
}
