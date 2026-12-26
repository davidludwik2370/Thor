package main
import "core:fmt"

main :: proc() {
    bump :: proc(p:^int) -> int {p^+=1
    return p^}
    x := 1
    y := bump(&x)
    fmt.println(y,x)
}
