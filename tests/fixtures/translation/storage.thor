package main
import "core:fmt"
import "thor:pure"
duplicate :: fn(xs: []int) -> []int {
    return pure.clone(xs)
}
emit :: proc(x:int) { fmt.println(f"item {x}") }
main :: proc(){
    a ~:= make([]int,2)
    a[0]=3
    b ~:= duplicate(a)
    fmt.println(b)
    emit(b[0])
}
