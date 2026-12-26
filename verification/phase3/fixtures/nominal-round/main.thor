package main
import "core:fmt"
D :: distinct f32
main :: proc() {
    x := D(16777216)
    fmt.println(x+1-x)
}
