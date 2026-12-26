package main
import "core:fmt"
import "thor:basic"

main :: proc() {
    a,b := basic._int("9223372036854775808")
    c,d := basic._int("-9223372036854775808")
    fmt.println(a,b,c,d)
}
