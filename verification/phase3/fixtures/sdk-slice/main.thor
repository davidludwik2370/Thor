package main
import "core:slice" / reverse
import t "thor:basic"
main :: proc() {
    a := [5]int{1,2,3,4,5}
    view := a[1:4]
    reverse(view)
    t.print(a)
    slice.reverse(a[:])
    t.print(a)
    t.print(t.sum(view))
}
