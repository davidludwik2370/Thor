package main
import "core:fmt"
import "thor:basic"

main :: proc() {
    a,b := basic._int("")
    c,d := basic._int(" +1")
    fmt.println(a,b,c,d)
}
