package main
import "core:fmt"
import b "thor:basic"
main :: proc() {
    a,ok := b._int("9")
    x ~:= b.sorted([]int{a,-3})
    fmt.println(x,ok)
}
