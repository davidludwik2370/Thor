package main
import "core:fmt"
import "thor:basic"

main :: proc() {
    a,b := basic._int("0x1f",16)
    c,d := basic._int("1ø")
    fmt.println(a,b,c,d)
}
