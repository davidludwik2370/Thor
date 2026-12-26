package main
import "core:fmt"
import "core:math"
main :: proc() {
    x := 0.0
    fmt.println(x == 0 || math.sqrt(1/x) > 2, x != 0 && math.sqrt(-1.0) > 2)
}
