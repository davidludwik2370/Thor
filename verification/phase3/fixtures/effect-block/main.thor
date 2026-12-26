package main
import "core:fmt"
@(no_alloc) work :: proc(x:int) -> int { y := x; for i in 0..<4 { if i == 2 {continue}; y += i }; return y }
main :: proc() {
    fmt.println(work(3))
}
