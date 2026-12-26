package main
import "core:fmt"

rows :: proc() -> [3]int {
    fmt.println(60)
    return [1, 2, 3]
}

main :: proc() {
    a := [1,2,3]
    for v, i in a {
        if i == 0 { a[1] = 5 }
        fmt.println(v)
    }
    fmt.println(a)
    for x in rows() {
        defer fmt.println(x)
        if x == 1 { continue }
        if x == 3 { break }
        fmt.println(42)
    }
    for v, i in a[:] {
        if i == 0 { a[1] = 8 }
        fmt.println(v)
    }
}
