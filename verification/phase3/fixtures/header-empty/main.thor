package main
import "core:fmt"

main :: proc() {
    s:=set[int]{}
    fmt.println(len(s),2 in s)
    delete(s)
}
