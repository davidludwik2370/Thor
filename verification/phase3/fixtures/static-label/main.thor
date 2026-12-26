package main
import "core:fmt"
A,B :: #switch 4 {case 4,unknown: 4,5
case: missing,missing}
main :: proc() {
    fmt.println(A,B)
}
