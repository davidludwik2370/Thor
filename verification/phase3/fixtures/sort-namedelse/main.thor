package main
import "core:fmt"
import "thor:basic"

main :: proc() {
    a := basic._int(base=2,s="11") or_else 97
    b := basic._int("2",base=2) or_else 71
    fmt.println(a,b)
}
