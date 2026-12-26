package main
import "core:fmt"

next :: proc(n:^int)->int {n^+=1;return n^}
main :: proc() {
    n:=0
    s:="old"
    _,s=switch next(&n){case 1:set[int]{next(&n),next(&n)},f"id {next(&n)}"
    case:break}
    fmt.println(s,n)
    delete(s)
}
