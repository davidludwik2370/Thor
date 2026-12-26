package main
import "core:fmt"

replace :: proc(xs: []int, i: int) -> bool { xs[0] = i; return true }

main :: proc() {
    xs := []int{2,3}
    flat ~:= [..xs for i in 1..=2 if replace(xs,i)]
    fmt.println(flat)
}
