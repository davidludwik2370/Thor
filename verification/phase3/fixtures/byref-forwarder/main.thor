package main
import "core:fmt"
bump :: proc(x: ^int) { x^ += 2 }
all :: proc(xs: []int) { for &v in xs { bump(&v) } }
adjusted :: fn(n: int) -> int { a := [2]int{n,4}; all(a[:]); return a[0]+a[1] }
main :: proc() {
    x := 7
    fmt.println(adjusted(x))
}
