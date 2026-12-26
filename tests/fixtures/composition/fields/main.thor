package main
import "core:fmt"

Pair :: struct { first: i8, second: int }
combine :: proc(x, y: Pair) -> Pair { return x+y }

main :: proc() {
    a := Pair{100, 8}
    b := Pair{60, 2}
    sum := combine(a, b)
    product := sum * b
    product -= b
    fmt.println(sum.first, sum.second, product.first, product.second)
}
