package main
import "core:fmt"

main :: proc() {
    n:=3
    x:=switch n {case 1:unreachable()
case: n+2}
    fmt.println(x)
}
