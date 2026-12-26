package main
import "core:fmt"
@(no_alloc) count :: proc(n:int) -> int { if n==0 { return 0 }; return 1+count(n-1) }
main :: proc() {
    fmt.println(count(4))
}
