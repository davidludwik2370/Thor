package main
import "core:fmt"
f :: proc($T:typeid,v:int)->T {return T(v)}
main :: proc() {
    fmt.println(f(bool,0),f(bool,-1))
}
