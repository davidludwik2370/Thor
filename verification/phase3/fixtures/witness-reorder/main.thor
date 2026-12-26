package main
import "core:fmt"
pair :: proc($A: typeid, a: A, $B: typeid, b: B) -> (A,B) { return a,b }
observe :: proc(n:int)->int {fmt.println(n); return n}
main :: proc() {
    x,y := pair(int,observe(5),int,observe(2))
    fmt.println(x,y)
}
