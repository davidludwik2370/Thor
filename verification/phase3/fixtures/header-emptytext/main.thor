package main
import "core:fmt"

main :: proc() {
    s:=""
    t:=s
    s="😀"
    fmt.println(len(t),len(s))
}
