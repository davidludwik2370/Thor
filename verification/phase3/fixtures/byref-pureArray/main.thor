package main
import "core:fmt"
bump :: proc(dst: ^int, n: int) { dst^ += n }
calc :: fn(n: int) -> int { a := [2]int{n,8}; bump(&a[0],4); return a[0] }
main :: proc() {
    x := 2
    fmt.println(calc(x))
}
