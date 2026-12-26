package main
import "core:fmt"
@(no_alloc) run :: proc(x:int) -> int { if x==0 { panic("zero") }; return x }
main :: proc() {
    fmt.println(run(5))
}
