package main
import "core:fmt"

main :: proc() {
    a := 0.1
    b := 0.2
    c := 0.3
    fmt.println(a+b, a+b == c, (a+b)-c, 0.1+0.2 == 0.3)
}
