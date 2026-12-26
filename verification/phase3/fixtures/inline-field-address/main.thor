package main
import "core:fmt"

Pair :: struct { x, y: int }
Box :: struct { flag: bool, left, right: [2]Pair }

last :: proc(p: ^Box) -> ^int {
    return &p.right[-1].y
}

main :: proc() {
    box := Box{}
    q := last(&box)
    before := box
    box = Box{left = {{1,2},{3,4}}, right = {{5,6},{7,8}}}
    fmt.println(q^)
    q^ = 42
    fmt.println(box.left[1].y, box.right[1].x, box.right[1].y, before.right[1].y)
}
