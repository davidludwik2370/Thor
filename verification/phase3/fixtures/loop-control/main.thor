package main
import "core:fmt"

mark :: proc(n: int) -> int {
    fmt.println(n)
    return n
}

find :: proc(wanted: int) -> int {
    for x in [1,2,3] {
        defer fmt.println(x)
        if x == wanted { return x }
    }
    return 0
}

main :: proc() {
    data := [2, 3]
    data[mark(0)] += mark(4)
    fmt.println(data)
    i := 0
    for i < 2 {
        i += 1
        for x in data {
            if x == 6 { continue }
            fmt.println(i * 10 + x)
        }
    }
    fmt.println(find(2))
    fmt.println(find(0))
    for k in data[1:1] { fmt.println(k) }
}
