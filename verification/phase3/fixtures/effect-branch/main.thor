package main
import "core:fmt"
@(no_alloc) kind :: fn(n:int) -> int { switch n { case < 1: 0; case: 2 } }
main :: proc() {
    fmt.println(kind(-5),kind(6))
}
