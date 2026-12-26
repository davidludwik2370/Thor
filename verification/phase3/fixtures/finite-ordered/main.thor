package main
import "core:fmt"

main :: proc() {
    x := -1.5
    y := 0.5
    fmt.println(x < y, x <= -1.5, x == -1.5, x != 0, 2 > y, 1 >= x)
}
