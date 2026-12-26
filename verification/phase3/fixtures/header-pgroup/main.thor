package main
import "core:fmt"

main :: proc() {
    s,t:=switch {case true:f"n {1}",f"m {2}"
    case:f"s {3}",f"o {4}"}
    fmt.println(s,t)
    delete(s)
    delete(t)
}
