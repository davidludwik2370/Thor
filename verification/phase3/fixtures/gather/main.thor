package main

import "core:fmt"

mark :: proc(x: int) -> int {
    fmt.println(x)
    return x
}

adjust :: proc(row: []int, x: int) -> int {
    row[2] = 19
    fmt.println(x)
    return x+x
}

main :: proc() {
    x ~:= make([]int, 3)
    x[0] = 4
    x[1] = 1
    copy ~:= [adjust(x, v) for v in x if mark(v) > 1]
    fmt.println(copy)
    shifted ~:> []int{x+int(i) for x,(i:i8) in x}
    fmt.println(shifted)
    a ~:= [i*i for i in mark(-2)..=mark(1)]
    fmt.println(a)
}
