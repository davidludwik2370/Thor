package main
import "core:fmt"

change :: proc(view: []int) -> int {
    view[0] = 42
    return 0
}
small :: proc(pair: [2]int, v: []int) {
    v[0] = 9
    fmt.println(pair)
}
large :: proc(row: [3]int, v: []int) {
    fmt.println(row[change(v)])
    fmt.println(row)
}
relay :: proc(row: [3]int, v: []int) {
    large((row), v)
}

main :: proc() {
    a := [1, 2]
    small(a, a[:])
    fmt.println(a)
    b := [1, 2, 3]
    relay(((b)), b[:])
    fmt.println(b)
    relay([4, 5, 6], b[:])
    fmt.println([1, 2] ++ [3])
}
