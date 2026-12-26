package main
import "core:fmt"
import "core:math"
scale :: fn(x:f32) -> f32 { x/3 }
A :: scale(5)
B :: #run scale(2)
main :: proc() {
    n: f32 = 5
    fmt.println(A, B, A == scale(n), B*3)
}
