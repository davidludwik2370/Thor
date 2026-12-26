package main
import "core:fmt"
take :: proc(a: []int) -> (int,bool) { return min(..a) }
main :: proc() {
    a := []int{3}
    v, ok := take(a)
    fmt.println(v,ok)
}
