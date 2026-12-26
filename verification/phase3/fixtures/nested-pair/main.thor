package main
import "core:fmt"

main :: proc() {
    swap :: proc(a,b:int) -> (first,second:int) {first=b
    second=a
    return}
    l,r := swap(7,4)
    fmt.println(l,r)
}
