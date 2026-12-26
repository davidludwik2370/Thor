package main
import "core:fmt"

main :: proc() {
    x := 9
    y := 2.0
    fmt.println(f32(x), f64(x)/y, f16(2.5)*2, +y)
}
