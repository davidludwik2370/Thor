package main
import "core:fmt"
attempt :: proc(ok: bool) -> (int,int,bool) { fmt.println(ok); return 1,2,ok }
main :: proc() {
    _, _ = attempt(true) or_else (_, _)
    _, _ = attempt(false) or_else (_, _)
    x := 0
    _, x = attempt(false) or_else (_, 77)
    fmt.println(x)
}
