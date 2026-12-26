package main
import "core:fmt"

main :: proc() {
    xs := []f32{1.5, 3}
    x := min(2, ..xs)
    fmt.println(type_of(x) == f32, x, min(-2, **[2]f64{1.5, 4}))
}
