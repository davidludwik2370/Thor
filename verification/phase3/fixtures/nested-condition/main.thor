package main
import "core:fmt"
flag :: proc(v:int)->bool {return bool(v)}
main :: proc() {
    fmt.println(flag(0),flag(1),flag(-1),flag(2))
}
