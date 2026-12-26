package main
import "core:fmt"
import "thor:basic"
ordered :: proc(s:[]int) -> []int { return basic.sorted(s) }
main :: proc() {
    a := []int{2, 3, 1}
    x ~:> ordered(a)
    fmt.println(x)
}
