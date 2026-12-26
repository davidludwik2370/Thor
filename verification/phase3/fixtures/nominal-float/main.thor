package main
import "core:fmt"
Radians :: distinct f32
main :: proc() {
    v := Radians(1.5)
    v += 0.75
    v *= 4
    fmt.println(v, type_of(v)==Radians)
}
