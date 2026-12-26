package main
import "core:fmt"

main :: proc() {
    a: f32 = 1
    b: f64 = 1
    fmt.println(a / 3, b / 3, 1.0/3.0, 5/2, -5/2, 5/(-2))
}
