package main
import "core:fmt"
import "thor:basic"

main :: proc() {
    a := []int{2, 3, 1}
    x ~:> basic.sorted(a)
    y ~:= basic.sorted(x)
    y[0] = 9
    fmt.println(x,y)
}
