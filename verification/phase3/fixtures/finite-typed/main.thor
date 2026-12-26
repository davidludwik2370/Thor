package main
import "core:fmt"
import "core:math"
main :: proc() {
    x: f32 = 2
    y: f16 = 16
    fmt.println(math.sqrt(x), math.sqrt(y), x / 4, 3/x, y+1)
}
