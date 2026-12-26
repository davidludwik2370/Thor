package main
import "core:fmt"

main :: proc() {
    defer fmt.println(9)
    a:=switch {case false:panic("bad")
case:6}
    fmt.println(a)
}
