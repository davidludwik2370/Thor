package main
import "core:fmt"

choose :: proc(a, b: $T, less := proc(x, y: T) -> bool { return x + 1 < y }) -> T {
    if less(a, b) { return a }
    return b
}

prefer :: proc(x, y: bool) -> bool { return x && !y }

main :: proc() {
    if choose(true, false, prefer) { fmt.println(11) }
}
