package main
import "core:fmt"
inc :: proc(p:^int) { p^ += 1 }
@(no_alloc) run :: proc(p:^int) { defer inc(p); inc(p) }
main :: proc() {
    x := 1
    run(&x)
    fmt.println(x)
}
