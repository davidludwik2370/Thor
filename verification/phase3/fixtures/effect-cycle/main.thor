package main
import "core:fmt"
@(no_alloc) a :: proc(n:int) -> int { if n==0 {return 3}; return b(n-1) }
b :: proc(n:int) -> int { if n==0 {return 2}; return a(n-1) }
main :: proc() {
    fmt.println(a(3),a(4))
}
