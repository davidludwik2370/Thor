package main
import "core:fmt"

next :: proc(n:^int)->int {n^+=1;return n^}
main :: proc() {
    i:=0
    _,n:=switch next(&i){case 1:f"left {next(&i)}", next(&i)
    case:f"right {next(&i)}", 8}
    fmt.println(n,i)
}
