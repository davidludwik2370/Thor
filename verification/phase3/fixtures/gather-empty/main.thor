package main
import "core:fmt"
main :: proc() {
    xs := [4, 6, 9]
    empty ~:= [xs[20+x] for x in xs if x < 0]
    other ~:= [x for x in empty]
    fmt.println(len(empty), len(other), 4 in other)
}
