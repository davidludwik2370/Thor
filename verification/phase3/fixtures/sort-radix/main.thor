package main
import "core:fmt"
import "thor:basic"

main :: proc() {
    a,b := basic._int("0o22")
    c,d := basic._int("0zBb")
    fmt.println(a,b,c,d)
}
