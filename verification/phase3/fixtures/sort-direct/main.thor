package main
import "core:fmt"
import "thor:basic"

main :: proc() {
    x ~:= basic.sorted([]int{5,3,-4,-4})
    x[2] = 0
    fmt.println(x)
}
