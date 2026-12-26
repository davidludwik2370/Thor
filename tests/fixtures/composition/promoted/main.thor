package main
import "core:fmt"
Inner :: struct {n:int}
Outer :: struct {using inner:Inner, m:int}
Alias :: Outer
add :: proc(using v:Alias)->int {
    return n + m
}
get :: proc(v:Outer) -> int {
    using v
    return n
}
main :: proc() {
    row := Outer{{8},2}
    fmt.println(add(row),get(row))
}
