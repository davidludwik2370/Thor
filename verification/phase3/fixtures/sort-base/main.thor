package main
import "core:fmt"
import "thor:basic"

main :: proc() {
    x,ok := basic._int("-0b11")
    y,ok2 := basic._int("Ab_C",16)
    fmt.println(x, ok, y, ok2)
}
