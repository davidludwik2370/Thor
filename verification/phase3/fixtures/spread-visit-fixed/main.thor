package main
import "core:fmt"

main :: proc() {
    a := [2]int{2,5}
    flat ~:= [..a for _ in 1..=2]
    fmt.println(flat)
}
