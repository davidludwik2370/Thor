package main
import "core:fmt"

main :: proc() {
    a :> []int{4, 1}
    x, ok := min(..a)
    fmt.println(x, ok)
}
