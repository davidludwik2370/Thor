package main
import "core:fmt"
main :: proc() {
    n := 0
    xs := [3]int{1,2,3}
    for _, _ in xs { n += 1 }
    fmt.println(n)
}
