package main

import "core:fmt"
import b "thor:basic"

twice :: proc(x: $T) -> T {
    fmt.println(x)
    return x+x
}

positive :: proc(x: int) -> bool {
    fmt.println(x)
    return x > 0
}

main :: proc() {
    a ~:= make([]int, 4)
    a[0] = 4
    a[1] = -3
    a[2] = 4
    a[3] = 1
    m ~:= b.fmap(a, twice)
    s ~:= b.sorted(m)
    keep := positive
    f ~:= b.filter(f=keep, vals=s)
    fmt.println(f)
    fmt.println(b.sum(f[1:]))
    b.print(m)
    fmt.println(a)
}
