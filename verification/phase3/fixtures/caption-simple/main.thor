package main
import "core:fmt"
Card :: struct { live: bool, title: string, count: int }
main :: proc() {
    c := Card{title = "Ada", count = 3, live = true}
    fmt.println(c)
    fmt.println(c.title, len(c.title), c.count, c.live)
}
