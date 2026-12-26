package main
import "core:fmt"

main :: proc() {
    n:=2
    a,b:=switch n {case 0:panic("zero")
case 1:unreachable()
case:3,4}
    fmt.println(a,b)
}
