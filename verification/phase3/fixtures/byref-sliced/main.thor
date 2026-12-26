package main
import "core:fmt"
mark :: proc(x: ^int, n: int) { x^ += n }
shift :: proc(xs: []int) { for &v,i in xs { mark(&v,i+4) } }
main :: proc() {
    a := []int{1,4,5,2}
    shift(a[1:-1])
    fmt.println(a)
}
