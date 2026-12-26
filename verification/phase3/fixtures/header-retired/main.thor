package main
import "core:fmt"

next :: proc(n:^int)->int {n^+=1;return n^}
main :: proc() {
    n:=0
    _,a,_,b:=set[int]{next(&n)},next(&n),f"x {next(&n)}",next(&n)
    fmt.println(a,b,n)
}
