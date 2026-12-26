package main
import "core:fmt"
log :: proc(n:int)->int {fmt.println(n); return n}
total :: proc($T:typeid, value:T, n:int=7) -> int { return value*10+n }
main :: proc() {
    fmt.println(total(int,n=log(2),value=log(3)),total(int,4))
}
