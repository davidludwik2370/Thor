package main
import "core:fmt"
switcher :: proc($A:typeid, a:A, b:$B) -> (B,A) {return b,a}
main :: proc() {
    v,w:=switcher(int,4,true)
    fmt.println(v,w)
}
