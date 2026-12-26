package main
import "core:fmt"

main :: proc() {
    a,b:=1,0
    a,b = switch {case a==1: 8,11
case:unreachable()}
    fmt.println(a,b)
}
