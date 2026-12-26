package main
import "core:fmt"
Degrees :: distinct f64
choose :: proc(which:bool) -> (x:Degrees, y:Degrees) {return switch {case which: 1, 2;case: 3, 4}}
main :: proc() {
    a,b:=choose(false)
    fmt.println(a,b)
}
