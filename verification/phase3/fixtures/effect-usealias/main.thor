package main
import "core:fmt"
inc :: proc(v:int) -> int {return v+1}
@(no_alloc) f :: proc(n:int) -> int { k :: inc; j :: k; return j(n) }
main :: proc() {
    fmt.println(f(10))
}
