package main
import "core:fmt"
main :: proc() {
    zero := []int{}
    also :> []int{}
    fmt.println(len(zero))
    fmt.println(len(also))
}
