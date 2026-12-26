package main
import "core:fmt"

main :: proc() {
    s:=set[int]{1,1,2,3,3}
    defer delete(s)
    fmt.println(len(s),3 in s,4 not_in s)
}
