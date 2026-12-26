package main
import "core:fmt"
import "thor:basic"

main :: proc() {
    a,b := basic._int("-9223372036854775809")
    c,d := basic._int("9223372036854775807")
    fmt.println(a,b,c,d)
}
