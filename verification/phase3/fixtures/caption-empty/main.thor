package main
import "core:fmt"
Box :: struct { title, note: string, n: int }
main :: proc() {
    b := Box{title = "used", n = 6}
    fmt.println(b)
    b.title = ""
    b.note = "ok"
    fmt.println(b)
}
