package main
import "core:fmt"

main :: proc() {
    A,B :: #switch {case true:B+1,7
    case:missing}
    fmt.println(A,B)
}
