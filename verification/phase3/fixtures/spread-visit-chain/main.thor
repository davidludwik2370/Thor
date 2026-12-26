package main
import "core:fmt"

main :: proc() {
    xs := []int{1,2}
    flat ~:= [..xs for _ in 1..=2]
    tags ~:= set[int]{..flat for _ in 1..=2}
    fmt.println(len(tags))
}
