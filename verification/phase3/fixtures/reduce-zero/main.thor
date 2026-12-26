package main
import "core:fmt"

main :: proc() {
    a := []f32{0, -0.0}
    b := []f32{-0.0, 0}
    fmt.println(min(..a), max(..a), min(..b), max(..b))
}
