package main
import "core:fmt"

next :: proc(n:^int)->int {n^+=1;return n^}
main :: proc() {
    i:=0
    _,n,_:=f"left {next(&i)}",next(&i),set[int]{next(&i),next(&i)}
    fmt.println(n,i)
}
