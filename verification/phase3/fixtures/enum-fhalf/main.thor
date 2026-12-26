package main
import "core:fmt"
R :: struct {a: f16,b: f32,c: f64}
main :: proc() {
    r:=R{0.5, 1.5, 2.5}
    fmt.println(r.a,r.b,r.c)
}
