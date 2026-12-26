package main
import "core:fmt"

main :: proc() {
    shift :: proc(v:[dynamic]int) {v[0]=42}
    v ~:= make([dynamic]int,1,3)
    shift(v)
    fmt.println(v,cap(v))
}
