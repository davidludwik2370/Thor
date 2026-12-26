package main
import "core:fmt"
import "thor:basic"
Link :: struct {value: int, next: ^Link}
main :: proc() {
    a := Link{value=7}
    a.next = &a
    c, e := basic.deepclone(&a)
    if e != .None { panic("clone") }
    h := c.next
    f := basic.deepfree(c)
    if f != .None { panic("free") }
    x := h.value
    fmt.println(x)
}
