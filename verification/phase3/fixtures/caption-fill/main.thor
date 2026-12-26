package main
import "core:fmt"
Card :: struct { tag: string }
with_name :: proc(s: string) -> Card { return Card{s} }
main :: proc() {
    a := with_name("first")
    b := with_name("second")
    fmt.println(a.tag, b.tag)
}
