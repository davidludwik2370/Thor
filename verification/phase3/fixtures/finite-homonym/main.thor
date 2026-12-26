package main
import "core:fmt"
sqrt :: proc(value: f64) -> f64 { return value + 1 }
main :: proc() {
    n := 4.0
    fmt.println(sqrt(n))
}
