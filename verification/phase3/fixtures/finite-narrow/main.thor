package main
import "core:fmt"

main :: proc() {
    x := 2.2
    fmt.println(f32(x), f16(x),f64(f32(x)),f64(42), -3/2, 3/(-2))
}
