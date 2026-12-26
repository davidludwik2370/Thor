package main
import "core:fmt"

main :: proc() {
    x: f64 = 1
    fmt.println(x, x/2 == 0.5, 3.0/2.0, 3/2, 1 / 3.0, 9.9 - 3.3 - 3.3 - 3.3)
}
