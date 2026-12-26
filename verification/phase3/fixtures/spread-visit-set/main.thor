package main
import "core:fmt"

main :: proc() {
    tags ~:= set[int]{2, 2, 3}
    unique ~:= set[int]{..tags for _ in 1..=2}
    fmt.println(len(unique))
    fmt.println(3 in unique)
}
