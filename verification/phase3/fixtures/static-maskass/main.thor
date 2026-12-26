package main
import "core:fmt"

main :: proc() {
    a:=0
    a,_ = #switch {case true:7,8
    case:1}
    fmt.println(a)
}
