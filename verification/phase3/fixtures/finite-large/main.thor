package main
import "core:fmt"
import "core:math"
main :: proc() {
    x := 1.0e200
    y := 1.0e-200
    fmt.println(math.sqrt(x), math.sqrt(y), x*y)
}
