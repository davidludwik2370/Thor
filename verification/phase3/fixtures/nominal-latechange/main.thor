package main
import "core:fmt"
D :: distinct f64
produce :: proc() -> (v:D) {v=5; defer v+=2; return}
main :: proc() {
    fmt.println(produce())
}
