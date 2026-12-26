package main
import "core:fmt"
use :: proc($N:int) -> int { when N==3 { return 6 } else { x ~:= make([]int, N); return len(x) } }
@(no_alloc) run :: proc() -> int { return use(3) }
main :: proc() {
    fmt.println(run(),use(5))
}
