package main
import "core:fmt"

main :: proc() {
    x := [1,2,3]
    a := [true, false]
    b := [3.0, 0.0]
    fmt.println(x == [1,2,3], a != [true,true], b == [3.0,-0.0])
}
