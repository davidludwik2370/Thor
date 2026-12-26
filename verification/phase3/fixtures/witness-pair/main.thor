package main
import "core:fmt"
pair :: proc($A: typeid, a: A, $B: typeid, b: B) -> (A,B) { return a,b }
main :: proc() {
    x,y := pair(int,3,bool,false)
    fmt.println(x,y)
}
