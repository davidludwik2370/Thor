package main
import "core:fmt"

main :: proc() {
    s:=f"one {1}"
    t:=f"two {2}"
    defer delete(s)
    defer delete(t)
    s,t=switch{case true:t,s
    case:break}
    fmt.println(s,t)
}
