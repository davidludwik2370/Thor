package main
import "core:fmt"

main :: proc() {
    named:=f"named {6}"
    defer delete(named)
    _,a:=switch{case true:named,7
    case:f"unselected {2}",8}
    fmt.println(a,named)
}
