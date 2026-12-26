package main
import "core:fmt"

get :: proc(xs: []int) -> []int { fmt.println(0); return xs }

main :: proc() {
    xs := []int{2,3}
    flat ~:= [..get(xs) for i in 1..=2 if i == 0]
    fmt.println(len(flat))
}
