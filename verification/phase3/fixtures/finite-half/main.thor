package main
import "core:fmt"
import "core:math"
root :: fn(x:f16) -> f16 {math.sqrt(x)}
A :: root(2.0)
main :: proc() {
    n: f16 = 2
    fmt.println(root(n),A,A == root(n))
}
