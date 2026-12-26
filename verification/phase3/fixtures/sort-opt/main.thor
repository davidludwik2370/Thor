package main
import "core:fmt"
import "thor:basic"

main :: proc() {
    x := basic._int("12x")
    y := basic._int("12x") or_else 99
    fmt.println(x,y)
}
