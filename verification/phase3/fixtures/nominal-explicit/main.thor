package main
import "core:fmt"
A :: distinct f32
B :: distinct f64
main :: proc() {
    v := A(1.25)
    b := B(v)
    fmt.println(b+1.5, type_of(b+1)==B)
}
