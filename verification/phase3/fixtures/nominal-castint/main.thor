package main
import "core:fmt"
Id :: distinct i8
main :: proc() {
    v := 256
    n := Id(v+2)
    fmt.println(n, i16(n), f64(n))
}
