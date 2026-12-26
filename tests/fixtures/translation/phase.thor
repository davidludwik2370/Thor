package main
import "core:fmt"
twice :: fn(n:int) -> int { n*2 }
CHOICE :: #switch 2 {case 1: 40;case: 7}
main :: proc() {
    a := #run twice(CHOICE)
    b := twice(5)
    c := #runtime twice(6)
    fmt.println(a,b,c)
}
