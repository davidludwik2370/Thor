package main
import "thor:basic"
main :: proc() {
    a := [3]int{9223372036854775807,1,5}
    view :> a[:]
    basic.print(basic.sum(view))
    basic.print(basic.sum(a[1:]))
}
