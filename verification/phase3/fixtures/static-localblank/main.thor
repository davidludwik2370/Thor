package main
import "core:fmt"

main :: proc() {
    _,B :: #switch {case true:2,9
case:1,2}
    fmt.println(B)
}
