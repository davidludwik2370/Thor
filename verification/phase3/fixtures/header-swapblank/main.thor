package main
import "core:fmt"

main :: proc() {
    s:="first"
    _,s=switch {case true:set[int]{4},"second"
    case:set[int]{3},"no"}
    fmt.println(s)
}
