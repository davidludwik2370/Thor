package main
import "core:fmt"
next :: proc(n:^int)->int{n^+=1;return n^}
main :: proc() {
    n:=0
    a,b:=switch next(&n) {case 1:next(&n),next(&n)
case:unreachable()}
    fmt.println(a,b,n)
}
