package main
import "core:fmt"
f :: proc($T:typeid, x:T)->T { y: T = x; return y }
main :: proc() {
    fmt.println(f(int,3),f(bool,false),f(i16,-4))
}
