package main
import "core:fmt"

main :: proc() {
    x := 9
    outer :: proc() -> int {x:=4
    return x}
    fmt.println(x,outer())
}
