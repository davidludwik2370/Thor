package main
import "core:fmt"
outer :: proc($T:typeid,x:int) -> int { inner :: proc(v:int)->int {return int(T(v))}; return inner(x) }
main :: proc() {
    fmt.println(outer(f64,5),outer(f32,16777217))
}
