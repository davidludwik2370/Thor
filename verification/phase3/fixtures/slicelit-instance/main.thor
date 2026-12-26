package main
import "core:fmt"
f :: proc($v: int) {
    a :> []int{v, v + 1}
    fmt.println(a)
}
main :: proc() {
    f(1)
    f(3)
    f(1)
}
