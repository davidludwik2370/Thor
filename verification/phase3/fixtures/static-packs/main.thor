package main
import "core:fmt"

main :: proc() {
    a,b:=#switch 2 {case 1:missing,missing
    case 2:7,"yes"
    case:missing,missing}
    fmt.println(a,b)
}
