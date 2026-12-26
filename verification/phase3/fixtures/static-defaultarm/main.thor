package main
import "core:fmt"

main :: proc() {
    x:=switch 1 {case:panic("bad")
case 1:7}
    fmt.println(x)
}
