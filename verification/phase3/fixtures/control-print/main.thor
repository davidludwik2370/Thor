package main
import "core:fmt"
tap :: proc(n: int) -> int { fmt.println(n); return n }
main :: proc() {
    title ~:= f"n={tap(1)}"
    fmt.println(title, tap(2), tap(3), true)
    if false { panic("skipped") }
}
