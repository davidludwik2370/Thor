package main
import "core:fmt"
show :: proc(x:int, $U:typeid) -> int { when U == int {return x+1} else {return x} }
main :: proc() {
    fmt.println(show(2,int),show(3,bool))
}
