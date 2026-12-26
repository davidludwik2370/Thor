package main
import "core:fmt"
Part :: struct { tag: string, amount: int }
Box :: struct { title: string, item: Part }
get :: proc(b: Box) -> string { return b.item.tag }
main :: proc() {
    box := Box{"x", Part{"café", 19}}
    copy :> box
    box.item.tag = "old"
    fmt.println(box)
    fmt.println(copy)
    fmt.println(get(copy), len(get(copy)))
}
