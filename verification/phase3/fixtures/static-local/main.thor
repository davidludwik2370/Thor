package main
import "core:fmt"

main :: proc() {
    A,B :: #switch {case true: 3,"three"
    case: missing,missing}
    fmt.println(A,B)
}
