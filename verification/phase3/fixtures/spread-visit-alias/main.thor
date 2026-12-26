package main
import "core:fmt"

main :: proc() {
    xs := []int{2,3}
    flat ~:= [..xs for i in 1..=2]
    xs[0] = 9
    fmt.println(flat)
}
