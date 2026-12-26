package main
import "core:fmt"
main :: proc() {
    x := [3, 5, 7]
    y ~:= [x + i for x, i in x[1:]]
    fmt.println(y[0], y[-1], x[2])
}
