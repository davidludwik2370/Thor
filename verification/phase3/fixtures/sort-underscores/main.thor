package main
import "core:fmt"
import "thor:basic"

main :: proc() {
    a,b := basic._int("-__")
    c,d := basic._int("_1__8_")
    fmt.println(a,b,c,d)
}
