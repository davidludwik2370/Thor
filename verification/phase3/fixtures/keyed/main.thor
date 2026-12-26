package main

import "core:fmt"

mark :: proc(x: int) -> int {
    fmt.println(x)
    return x
}

main :: proc() {
    nums ~:= [dynamic]int{i*i for i in -1..=1}
    s ~:= set[int]{n for n in nums}
    fmt.println(len(s))
    fmt.println(1 in s)
    fmt.println(2 not_in s)
    d ~:= map[int]int{mark(n)=mark(i+10) for n,i in nums}
    fmt.println(len(d))
    fmt.println(d[1])
    fmt.println(d[8])
    fmt.println(0 in d)
    fmt.println(nums[-1])
}
