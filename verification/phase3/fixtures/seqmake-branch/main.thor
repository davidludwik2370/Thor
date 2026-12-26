package main
import "core:fmt"
count :: proc(n: int) -> int { fmt.println(n); return n }
show :: proc(active: bool, n: int) {
    if !active { return }
    a ~:> make([]int, count(n))
    fmt.println(len(a))
}
main :: proc() {
    show(false, 8)
    show(true, 2)
}
