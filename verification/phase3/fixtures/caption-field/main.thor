package main
import "core:fmt"
Entry :: struct { title: string, n: int }
first :: proc(t: string) -> Entry { return {t, 1} }
main :: proc() {
    x := first("first")
    fmt.println(x.title, x.n)
    y := first("second")
    fmt.println(y.title, y.n)
}
