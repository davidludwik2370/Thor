package main
import "core:fmt"

main :: proc() {
    x: f32 = 1.0e-30
    fmt.println(x*x, -(x*x), x/2, -x * x, -x / x)
}
