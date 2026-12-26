package main
import "core:fmt"

next :: proc(n:^int)->int {n^+=1;return n^}
main :: proc() {
    i:=0
    s:=set[int]{next(&i),next(&i),2}
    fmt.println(i,len(s),1 in s,2 in s)
    delete(s)
}
