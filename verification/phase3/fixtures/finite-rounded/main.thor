package main
import "core:fmt"

main :: proc() {
    x: f32 = 16777216
    fmt.println(x+1 == x, x+3-x, x/3, x == 16777217, x < 16777217, 16777217 <= x)
}
