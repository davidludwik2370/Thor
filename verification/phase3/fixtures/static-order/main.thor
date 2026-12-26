package main
import "core:fmt"

main :: proc() {
    fmt.println(A,B)
    A,B :: #switch {case true:3,4
    case:missing}
}
