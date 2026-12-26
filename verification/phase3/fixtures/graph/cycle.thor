package main
import "core:fmt"
import "thor:basic"
Node :: struct {value: int, left, right: ^Node}
main :: proc() {
    a := Node{value=3}
    b := Node{value=8}
    a.left = &b
    a.right = &b
    b.left = &a
    c, e := basic.deepclone(&a)
    if e != .None { panic("clone") }
    d := a
    d.left.value = 5
    h := c.left
    h.value = 12
    c.right.left.value = 7
    i := c.right.value
    j := c.value
    k := b.value
    n := a.value
    fmt.println(i)
    fmt.println(j)
    fmt.println(k)
    fmt.println(n)
    f := basic.deepfree(c)
    if f != .None { panic("free") }
}
