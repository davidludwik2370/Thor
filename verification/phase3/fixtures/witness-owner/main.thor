package main
import "core:fmt"
bind :: fn($T:typeid,x:T)->string { return f"value {x}" }
main :: proc() {
    a := bind(int,4)
    defer delete(a)
    b := bind(bool,false)
    defer delete(b)
    fmt.println(a,b)
}
