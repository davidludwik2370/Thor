package main

import "core:fmt"
import b "thor:basic"

main :: proc() {
    x ~:= make([]int, 4)
    y ~:> make([]int, 2)
    x[1] = 7
    z := b.zip(left=x[1:], right=y, other=x)
    fmt.println(len(z))
    fmt.println(z[0].left)
    z.left[0] = 31
    fmt.println(z[1].other)
    z[1].left = 42
    fmt.println(z.right[1])
    fmt.println(x)
    x[2] = 99
    fmt.println(z.left[1])
    e := b.zip(a=x, b=y[:0])
    fmt.println(len(e))
}
