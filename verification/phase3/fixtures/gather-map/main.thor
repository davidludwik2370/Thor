package main
import "core:fmt"
main :: proc() {
    xs := [3, 5, 3]
    entries ~:= map[int]int{x=x*x for x in xs}
    fmt.println(entries[5])
}
