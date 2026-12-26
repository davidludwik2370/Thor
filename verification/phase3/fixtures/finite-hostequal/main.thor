package main
import "core:fmt"
all :: fn(a: [2]int) -> bool { a == [2,3] }
A :: all([2,3])
#assert(A)
main :: proc() {
    x := [2,4]
    fmt.println(A,all(x))
}
