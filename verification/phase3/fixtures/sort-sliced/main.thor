package main
import "core:fmt"
import "thor:basic"

main :: proc() {
    a := []int{1, 7, 4, 2}
    x ~:> basic.sorted(a[1:3])
    fmt.println(a,x)
}
