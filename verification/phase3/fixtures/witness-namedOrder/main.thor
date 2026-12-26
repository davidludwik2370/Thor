package main
import "core:fmt"
order :: proc($T:typeid, first,second:T) -> T {return first+second}
observe :: proc(n:int)->int {fmt.println(n); return n}
main :: proc() {
    fmt.println(order(int,second=observe(5),first=observe(2)))
}
