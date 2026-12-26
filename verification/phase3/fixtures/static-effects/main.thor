package main
import "core:fmt"
next :: proc(n:^int)->int {n^+=1;return n^}
main :: proc() {
    n:=0
    a,_,c := #switch {case true:next(&n),next(&n),next(&n)
case:0,0,0}
    fmt.println(a,c,n)
}
