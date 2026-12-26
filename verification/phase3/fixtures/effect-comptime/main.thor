package main
import "core:fmt"
compute :: fn(n:int) -> int { a ~:= make([]int,n); return len(a) }
@(no_alloc) use :: proc() -> int { x := #run compute(4); return x }
main :: proc() {
    fmt.println(use())
}
