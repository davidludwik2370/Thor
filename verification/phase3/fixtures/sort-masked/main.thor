package main
import "core:fmt"
import "thor:basic"

main :: proc() {
    a := []int{1,2}
    x ~:= basic.sorted(a[1:1])
    fmt.println(len(x))
}
