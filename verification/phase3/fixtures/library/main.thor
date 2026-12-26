package main

import * "thor:basic"
import f "thor:format"

mark :: proc(x: int) -> int {
    print(x)
    return x
}

main :: proc() {
    text := f.format(1234567, grouping=true)
    defer delete(text)
    basic.print(text)
    a ~:= f.format(width=mark(6), value=mark(42))
    print(a)
    b ~:= f.format(mark(-17), width=mark(7), fill='_', align=.Left)
    print(b)
    c ~:= f.format(34055, true, 11, .Center, '.')
    print(c)
    print(true)
    print(f"length={len(text)}")
}
