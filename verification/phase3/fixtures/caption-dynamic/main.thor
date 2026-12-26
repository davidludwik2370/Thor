package main
import "core:fmt"
Entry :: struct { title: string, n: int }
main :: proc() {
    i := 7
    label := f"entry {i}"
    defer delete(label)
    x := Entry{label, i}
    y := x
    x.title = "new"
    fmt.println(x)
    fmt.println(y)
    fmt.println(y.title == label, len(y.title))
}
