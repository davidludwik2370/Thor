package main
import "core:fmt"

main :: proc() {
    a,b:=1,"first"
    a,b = switch {case a==1: 8,"eight"
    case:unreachable()}
    fmt.println(a,b)
}
