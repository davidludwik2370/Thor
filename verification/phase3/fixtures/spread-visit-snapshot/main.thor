package main
import "core:fmt"

get :: proc(xs: []int, i: int) -> []int { xs[0] = i; return xs }

main :: proc() {
    row := []int{2,3}
    a ~:= [..get(row,i) for i in 1..=3]
    fmt.println(a)
    fmt.println(row[0])
}
