package main
import "core:fmt"

main :: proc() {
    s:=f"first {7}"
    t:=s
    _,t=switch {case true:s,f"second {9}"
    case:break}
    fmt.println(s,t)
    delete(t)
    delete(s)
}
