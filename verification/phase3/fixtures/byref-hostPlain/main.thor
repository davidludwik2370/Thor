package main
import "core:fmt"
apply :: proc(dst: ^int) { dst^ += 3 }
cal :: proc(n: int) -> int { y := n; apply(&y); return y }
C :: #run cal(4)
main :: proc() {
    n := 9
    fmt.println(C, cal(n))
}
