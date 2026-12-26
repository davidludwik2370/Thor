package main
import "core:fmt"

main :: proc() {
    s:=""
    s=switch{case true:f"item {1}"
    case:f"no {2}"}
    fmt.println(s)
    delete(s)
}
