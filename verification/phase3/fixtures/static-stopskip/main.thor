package main
import "core:fmt"

main :: proc() {
    n:=3
    n=switch n {case 3:break
case 2:4
case:unreachable()}
    fmt.println(n)
}
