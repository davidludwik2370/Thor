package main
import "core:fmt"
import "thor:basic"

main :: proc() {
    a := []int{4, -1, 0, -1}
    x := basic.sorted(a)
    defer delete(x)
    a[0] = 2
    fmt.println(a,x)
}
