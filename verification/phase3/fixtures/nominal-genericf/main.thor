package main
import "core:fmt"
D :: distinct f32
square :: fn(x:$T)->T {x * x}
main :: proc() {
    fmt.println(square(D(1.5)))
}
