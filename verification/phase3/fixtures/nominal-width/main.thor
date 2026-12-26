package main
import "core:fmt"
Id :: distinct i64
main :: proc() {
    a := Id(8)
    fmt.println(int(a+2), a == Id(8), int(-a))
}
