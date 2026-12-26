package main
import "core:fmt"

main :: proc() {
    a := [2, 3]
    b := a
    a[0] = 5
    fmt.println(a == b, b == [2,3], a != [2,3], a == [5,3])
}
