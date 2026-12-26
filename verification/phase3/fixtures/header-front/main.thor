package main
import "core:fmt"

main :: proc() {
    _,a:=switch{case false:set[int]{1,2},3
    case:set[int]{3},4}
    fmt.println(a)
}
