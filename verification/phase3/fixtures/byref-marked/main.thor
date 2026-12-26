package main
import "core:fmt"
mark :: proc(p: ^int, x: int) -> int { p^ = p^*10+x; return x }
form :: proc(xs: []int, n: int) -> int { return xs[0]+n }
main :: proc() {
    x := 0
    y := form([]int{mark(&x,1),mark(&x,2)}, mark(&x,3))
    fmt.println(x,y)
}
