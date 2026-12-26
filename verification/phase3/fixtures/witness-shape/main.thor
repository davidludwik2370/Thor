package main
import "core:fmt"
Pair :: struct { a:int, b:int }
Box :: struct { a:int, b:int }
kind :: proc($T:typeid, x:T) -> int { when T == Pair { return x.a } else { return x.b } }
main :: proc() {
    fmt.println(kind(Pair,{1,2}),kind(Box,{3,4}))
}
