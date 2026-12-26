package main
import "core:fmt"
import "thor:basic"

main :: proc() {
    a,b := basic._int(base=12,s="b0")
    c,d := basic._int(s="1_2")
    fmt.println(a,b,c,d)
}
