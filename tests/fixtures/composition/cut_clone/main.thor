package main
import "core:fmt"
import "thor:pure"

duplicate :: fn(values: []int) -> []int { return pure.clone(values) }

main :: proc() {
    a ~:= make([]int, 5)
    a[2] = 6
    b := a[1:4]
    c := b[1:2]
    copied ~:= duplicate(c)
    c[0] = 7
    fmt.println(copied[0])
    fmt.println(a[2])
}
