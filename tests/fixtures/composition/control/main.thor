package main
import "core:fmt"
ready :: proc() -> bool { fmt.println(1); return true }
next :: proc() -> int { fmt.println(2); return 3 }
low :: proc() -> int { fmt.println(3); return 1 }
high :: proc() -> int { fmt.println(4); return 7 }
cleanup :: proc() { fmt.println(5) }
calculate :: proc() -> int { fmt.println(6); return 9 }
run :: proc() -> int {
    if ready() && (next() in low()..<high()) {
        defer cleanup()
        return calculate()
    }
    return 0
}
main :: proc() { fmt.println(run()) }
