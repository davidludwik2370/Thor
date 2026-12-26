package main
import "core:fmt"
record :: proc(p: ^int, n: int) -> int { p^ = p^*10+n; return n }
main :: proc() {
    x := 0
    n := record(&x, 1) + record(&x, 2)
    fmt.println(n, x)
}
