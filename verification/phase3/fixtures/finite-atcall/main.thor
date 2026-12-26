package main
import "core:fmt"
import "core:math"
f :: fn(x:f16) -> f16 { math.sqrt(x) * 2 }
g :: fn(x:f32) -> f32 { math.sqrt(x) * 2 }
main :: proc() {
    n := 9.0
    fmt.println(f(f16(n)), g(f32(n)))
}
