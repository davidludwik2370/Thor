package main
import "core:fmt"
Angle :: distinct f64
add :: fn(a:Angle,b:Angle)->Angle { a + b }
main :: proc() {
    v := Angle(1.5)
    fmt.println(add(v, 2.25)==3.75, f64(v))
}
