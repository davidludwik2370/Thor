package main
import "core:fmt"
f :: proc(n: int) {
    data :> []int{n, n + 1}
    defer fmt.println(data)
    if n == 0 { return }
    f(n - 1)
}
main :: proc() { f(2) }
