package main
import "core:fmt"
D :: distinct f32
main :: proc() {
    x := D(16777216) + D(1)
    fmt.println(x-D(16777216))
}
