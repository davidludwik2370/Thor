package main
import "core:fmt"
import "core:math"
mark :: proc(p: ^int, n: int) -> f64 { p^ = p^*10+n; return f64(n) }
main :: proc() {
    order := 0
    x := math.sqrt(mark(&order,1) + mark(&order,2)*mark(&order,4))
    fmt.println(order, x)
}
