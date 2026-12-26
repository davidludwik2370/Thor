package main
import "core:fmt"
f :: proc($T:typeid, n:int)->int {return n+1}
main :: proc() {
    fmt.println(f(bool,8),f(int,4))
}
