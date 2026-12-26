package main
import "core:fmt"
@(no_alloc) check :: fn(a: []int) -> int { len(a) }
main :: proc() {
    x :> []int{9,8,7}
    fmt.println(check(x))
}
