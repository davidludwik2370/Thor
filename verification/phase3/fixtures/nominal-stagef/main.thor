package main
import "core:fmt"
Degrees :: distinct f64
half :: fn(x:Degrees)->Degrees { x/2 }
main :: proc() {
    a:= #run half(7)
    fmt.println(a, type_of(a)==Degrees)
}
