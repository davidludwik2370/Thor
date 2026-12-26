package main
import "core:fmt"
import "thor:basic"

main :: proc() {
    a :> []int{5,3,-4,-4}
    x ~:= basic.sorted(a)
    fmt.println(x)
}
