package main
import "core:fmt"
offer :: proc(live: bool) -> (int, bool) { return 7, live }
main :: proc() {
    x := offer(true) or_panic
    fmt.println(x)
    fmt.println((offer(false) or_else 4) + 10)
    fmt.println(3 + offer(true) or_panic)
}
