package main
import "core:fmt"
A :: 9
B :: 3
main :: proc() {
    A,B :: #switch {case true:4,A
    case:missing}
    fmt.println(A,B)
}
