package main
import "core:fmt"
import "thor:basic"

main :: proc() {
    a, b := basic._int("0Xff")
    c, d := basic._int("-0d42")
    fmt.println(a,b,c,d)
}
