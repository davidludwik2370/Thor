package main
import "core:fmt"

step :: proc(n:int) -> int { return n + 2 }
main :: proc() {
    a ~:= make([]int,2)
    fmt.println(work(len(a)))
}
